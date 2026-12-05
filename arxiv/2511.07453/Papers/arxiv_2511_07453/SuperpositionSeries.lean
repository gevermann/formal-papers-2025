module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_07453.ModalDuhamel
public import Papers.arxiv_2511_07453.NondimEquivalence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Finite and Infinite Superposition Series and Dimensional Lifting

Formalizes the finite-sum and convergent infinite-series superposition theorems for the shifted
and dimensional 2D bilayer CDRS systems (`\eqref{SepVar1}`, `\eqref{SolNoHomegeneo2}`), together
with dimensional solution lifting from `IsShiftedBilayerSolution` back to
`IsBilayerCDRSSolution`, in Section 3.3 of Umbricht, Rubio, and Tarzia (`arXiv:2511.07453v1`).

## Main declarations

* `Papers.arxiv_2511_07453.isShiftedBilayerSolution_sum`,
  `Papers.arxiv_2511_07453.isBilayerCDRSSolution_sum`,
  `Papers.arxiv_2511_07453.homogModes_sum_isShiftedBilayerSolution`,
  `Papers.arxiv_2511_07453.nonhomogModes_sum_isShiftedBilayerSolution`: finite-sum linear
  superposition for general and separated-variable shifted/dimensional solutions.
* `Papers.arxiv_2511_07453.isShiftedBilayerSolution_tsum`: convergent infinite-series
  superposition under Weierstrass M-test bounds on spatial `iteratedFDeriv` (order `≤ 2`) and
  temporal derivatives.
* `Papers.arxiv_2511_07453.isBilayerCDRSSolution_of_shifted`,
  `Papers.arxiv_2511_07453.nonhomogMode_isBilayerCDRSSolution`,
  `Papers.arxiv_2511_07453.homogModes_sum_isBilayerCDRSSolution`,
  `Papers.arxiv_2511_07453.nonhomogModes_sum_isBilayerCDRSSolution`,
  `Papers.arxiv_2511_07453.isBilayerCDRSSolution_tsum`: dimensional lifting from shifted
  solutions and series back to `IsBilayerCDRSSolution`.

## Source correspondence

- `Paper_GUDRDT_5NOV2025.tex`, Section 3.2–3.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter InnerProductSpace Laplacian Set
open scoped Gradient

/-! ### 1. Finite-Sum Linear Superposition -/

private theorem isRegularLayerField_sum {ι : Type*} (s : Finset ι) {xL xR w : ℝ}
    {T : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hT : ∀ k ∈ s, IsRegularLayerField xL xR w (T k)) :
    IsRegularLayerField xL xR w (fun q ↦ ∑ k ∈ s, T k q) := by
  refine ⟨fun t ht ↦ ContDiffOn.sum fun k hk ↦ (hT k hk).1 t ht,
    fun p hp ↦ ContDiffOn.sum fun k hk ↦ (hT k hk).2.1 p hp,
    fun y hy t ht ↦ ⟨DifferentiableWithinAt.fun_sum fun k hk ↦ ((hT k hk).2.2.1 y hy t ht).1,
      DifferentiableWithinAt.fun_sum fun k hk ↦ ((hT k hk).2.2.1 y hy t ht).2⟩,
    fun x hx t ht ↦ ⟨DifferentiableWithinAt.fun_sum fun k hk ↦ ((hT k hk).2.2.2 x hx t ht).1,
      DifferentiableWithinAt.fun_sum fun k hk ↦ ((hT k hk).2.2.2 x hx t ht).2⟩⟩

private theorem laplacian_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) p) :
    Δ (fun q ↦ ∑ k ∈ s, f k q) p = ∑ k ∈ s, Δ (f k) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha2 : ContDiffAt ℝ 2 (f a) p := hf a (Finset.mem_insert_self a s)
      have hs2 : ContDiffAt ℝ 2 (fun q ↦ ∑ k ∈ s, f k q) p :=
        ContDiffAt.sum fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      have hfun : (fun q ↦ ∑ k ∈ insert a s, f k q) = f a + fun q ↦ ∑ k ∈ s, f k q :=
        funext fun q ↦ by simp [Finset.sum_insert ha]
      rw [hfun, ha2.laplacian_add hs2, Finset.sum_insert ha,
        ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private theorem gradient_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) p) :
    ∇ (fun q ↦ ∑ k ∈ s, f k q) p = ∑ k ∈ s, ∇ (f k) p := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, fderiv_fun_sum hf, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [toDual_gradient]

private theorem deriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) t) :
    deriv (fun τ ↦ ∑ k ∈ s, f k τ) t = ∑ k ∈ s, deriv (f k) t :=
  (HasDerivAt.fun_sum fun k hk ↦ (hf k hk).hasDerivAt).deriv

private theorem derivWithin_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hf : ∀ k ∈ s, DifferentiableWithinAt ℝ (f k) (Set.Icc a b) x) :
    derivWithin (fun ξ ↦ ∑ k ∈ s, f k ξ) (Set.Icc a b) x =
      ∑ k ∈ s, derivWithin (f k) (Set.Icc a b) x :=
  (HasDerivWithinAt.fun_sum fun k hk ↦ (hf k hk).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hab x hx)

private theorem robin_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b x₀ c : ℝ} (hab : a < b) (hx : x₀ ∈ Set.Icc a b)
    (hd : ∀ k ∈ s, DifferentiableWithinAt ℝ (f k) (Set.Icc a b) x₀)
    (hbc : ∀ k ∈ s, derivWithin (f k) (Set.Icc a b) x₀ = c * f k x₀) :
    derivWithin (fun ξ ↦ ∑ k ∈ s, f k ξ) (Set.Icc a b) x₀ = c * ∑ k ∈ s, f k x₀ := by
  rw [derivWithin_finset_sum s hab hx hd, Finset.sum_congr rfl hbc, Finset.mul_sum]

/-- **Finite-Sum Linear Superposition (`IsShiftedBilayerSolution`)**: any finite sum of solutions
to the shifted bilayer CDRS system solves the system for the summed sources and initial data. -/
theorem isShiftedBilayerSolution_sum {ι : Type*} (s : Finset ι)
    (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (hpe : d.pe1 1 = d.alphaBar * d.pe2 1)
    (sHat1 sHat2 : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (Theta10 Theta20 : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Theta1 Theta2 : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hsol : ∀ k ∈ s, IsShiftedBilayerSolution d sp
      (sHat1 k) (sHat2 k) (Theta10 k) (Theta20 k) (Theta1 k) (Theta2 k)) :
    IsShiftedBilayerSolution d sp
      (fun q ↦ ∑ k ∈ s, sHat1 k q) (fun q ↦ ∑ k ∈ s, sHat2 k q)
      (fun p ↦ ∑ k ∈ s, Theta10 k p) (fun p ↦ ∑ k ∈ s, Theta20 k p)
      (fun q ↦ ∑ k ∈ s, Theta1 k q) (fun q ↦ ∑ k ∈ s, Theta2 k q) := by
  have hd_t1 : ∀ p ∈ layer1Box d.x1Bar d.wBar, ∀ tau > 0, ∀ k ∈ s,
      DifferentiableAt ℝ (fun τ ↦ Theta1 k (p, τ)) tau := fun p hp tau htau k hk ↦
    (((hsol k hk).1.2.1 p hp).contDiffAt (isOpen_Ioi.mem_nhds htau)).differentiableAt (by simp)
  have hd_t2 : ∀ p ∈ layer2Box d.x1Bar 1 d.wBar, ∀ tau > 0, ∀ k ∈ s,
      DifferentiableAt ℝ (fun τ ↦ Theta2 k (p, τ)) tau := fun p hp tau htau k hk ↦
    (((hsol k hk).2.1.2.1 p hp).contDiffAt (isOpen_Ioi.mem_nhds htau)).differentiableAt (by simp)
  have hcd1 : ∀ p ∈ layer1Box d.x1Bar d.wBar, ∀ tau > 0, ∀ k ∈ s,
      ContDiffAt ℝ 2 (fun q ↦ Theta1 k (q, tau)) p := fun p hp tau htau k hk ↦
    ((hsol k hk).1.1 tau htau).contDiffAt ((layer1Box d.x1Bar d.wBar).isOpen.mem_nhds hp)
  have hcd2 : ∀ p ∈ layer2Box d.x1Bar 1 d.wBar, ∀ tau > 0, ∀ k ∈ s,
      ContDiffAt ℝ 2 (fun q ↦ Theta2 k (q, tau)) p := fun p hp tau htau k hk ↦
    ((hsol k hk).2.1.1 tau htau).contDiffAt ((layer2Box d.x1Bar 1 d.wBar).isOpen.mem_nhds hp)
  refine ⟨isRegularLayerField_sum s fun k hk ↦ (hsol k hk).1,
    isRegularLayerField_sum s fun k hk ↦ (hsol k hk).2.1,
    fun p hp tau htau ↦ ?_, fun p hp tau htau ↦ ?_, fun y hy tau htau ↦ ?_,
    fun y hy tau htau ↦ ?_, fun x hx tau htau ↦ ?_, fun x hx tau htau ↦ ?_,
    fun x hx tau htau ↦ ?_, fun x hx tau htau ↦ ?_, fun y hy tau htau ↦ ?_,
    fun y hy tau htau ↦ ?_, hpe, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [deriv_finset_sum s (hd_t1 p hp tau htau), laplacian_finset_sum s (hcd1 p hp tau htau),
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.1 p hp tau htau]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  · rw [deriv_finset_sum s (hd_t2 p hp tau htau), laplacian_finset_sum s (hcd2 p hp tau htau),
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.1 p hp tau htau]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  · exact robin_finset_sum s d.x1Bar_pos (left_mem_Icc.2 d.x1Bar_pos.le)
      (fun k hk ↦ ((hsol k hk).1.2.2.1 y hy tau htau).1)
      fun k hk ↦ (hsol k hk).2.2.2.2.1 y hy tau htau
  · exact robin_finset_sum s d.x1Bar_lt_one (right_mem_Icc.2 d.x1Bar_lt_one.le)
      (fun k hk ↦ ((hsol k hk).2.1.2.2.1 y hy tau htau).2)
      fun k hk ↦ (hsol k hk).2.2.2.2.2.1 y hy tau htau
  · exact robin_finset_sum s d.wBar_pos (left_mem_Icc.2 d.wBar_pos.le)
      (fun k hk ↦ ((hsol k hk).1.2.2.2 x hx tau htau).1)
      fun k hk ↦ (hsol k hk).2.2.2.2.2.2.1 x hx tau htau
  · exact robin_finset_sum s d.wBar_pos (right_mem_Icc.2 d.wBar_pos.le)
      (fun k hk ↦ ((hsol k hk).1.2.2.2 x hx tau htau).2)
      fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.1 x hx tau htau
  · exact robin_finset_sum s d.wBar_pos (left_mem_Icc.2 d.wBar_pos.le)
      (fun k hk ↦ ((hsol k hk).2.1.2.2.2 x hx tau htau).1)
      fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.1 x hx tau htau
  · exact robin_finset_sum s d.wBar_pos (right_mem_Icc.2 d.wBar_pos.le)
      (fun k hk ↦ ((hsol k hk).2.1.2.2.2 x hx tau htau).2)
      fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.1 x hx tau htau
  · dsimp only
    rw [derivWithin_finset_sum s d.x1Bar_pos (right_mem_Icc.2 d.x1Bar_pos.le)
        fun k hk ↦ ((hsol k hk).1.2.2.1 y hy tau htau).2,
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.2.1 y hy tau htau,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  · rw [derivWithin_finset_sum s d.x1Bar_pos (right_mem_Icc.2 d.x1Bar_pos.le)
        fun k hk ↦ ((hsol k hk).1.2.2.1 y hy tau htau).2,
      derivWithin_finset_sum s d.x1Bar_lt_one (left_mem_Icc.2 d.x1Bar_lt_one.le)
        fun k hk ↦ ((hsol k hk).2.1.2.2.1 y hy tau htau).1,
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.2.2.1 y hy tau htau,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx y hy
  · exact Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx y hy

/-- **Finite-Sum Linear Superposition (`IsBilayerCDRSSolution`)**: any finite sum of dimensional
bilayer CDRS solutions solves the dimensional CDRS system for the summed sources and initial data.
-/
theorem isBilayerCDRSSolution_sum {ι : Type*} (s : Finset ι)
    (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (hbeta : L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha)
    (s1 s2 : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (T10 T20 : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (sol1 sol2 : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hsol : ∀ k ∈ s, IsBilayerCDRSSolution g L1 L2 bc
      (s1 k) (s2 k) (T10 k) (T20 k) (sol1 k) (sol2 k)) :
    IsBilayerCDRSSolution g L1 L2 bc
      (fun q ↦ ∑ k ∈ s, s1 k q) (fun q ↦ ∑ k ∈ s, s2 k q)
      (fun p ↦ ∑ k ∈ s, T10 k p) (fun p ↦ ∑ k ∈ s, T20 k p)
      (fun q ↦ ∑ k ∈ s, sol1 k q) (fun q ↦ ∑ k ∈ s, sol2 k q) := by
  have hd_t1 : ∀ p ∈ layer1Box g.x1 g.w, ∀ t > 0, ∀ k ∈ s,
      DifferentiableAt ℝ (fun τ ↦ sol1 k (p, τ)) t := fun p hp t ht k hk ↦
    (((hsol k hk).1.2.1 p hp).contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)
  have hd_t2 : ∀ p ∈ layer2Box g.x1 g.x2 g.w, ∀ t > 0, ∀ k ∈ s,
      DifferentiableAt ℝ (fun τ ↦ sol2 k (p, τ)) t := fun p hp t ht k hk ↦
    (((hsol k hk).2.1.2.1 p hp).contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)
  have hcd1 : ∀ p ∈ layer1Box g.x1 g.w, ∀ t > 0, ∀ k ∈ s,
      ContDiffAt ℝ 2 (fun q ↦ sol1 k (q, t)) p := fun p hp t ht k hk ↦
    ((hsol k hk).1.1 t ht).contDiffAt ((layer1Box g.x1 g.w).isOpen.mem_nhds hp)
  have hcd2 : ∀ p ∈ layer2Box g.x1 g.x2 g.w, ∀ t > 0, ∀ k ∈ s,
      ContDiffAt ℝ 2 (fun q ↦ sol2 k (q, t)) p := fun p hp t ht k hk ↦
    ((hsol k hk).2.1.1 t ht).contDiffAt ((layer2Box g.x1 g.x2 g.w).isOpen.mem_nhds hp)
  refine ⟨isRegularLayerField_sum s fun k hk ↦ (hsol k hk).1,
    isRegularLayerField_sum s fun k hk ↦ (hsol k hk).2.1,
    fun p hp t ht ↦ ?_, fun p hp t ht ↦ ?_, fun y hy t ht ↦ ?_, fun y hy t ht ↦ ?_,
    fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_,
    fun y hy t ht ↦ ?_, fun y hy t ht ↦ ?_, hbeta, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simp only [cdrsOp_apply]
    rw [deriv_finset_sum s (hd_t1 p hp t ht), laplacian_finset_sum s (hcd1 p hp t ht),
      gradient_finset_sum s fun k hk ↦ (hcd1 p hp t ht k hk).differentiableAt (by simp),
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.1 p hp t ht]
    simp only [cdrsOp_apply, inner_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
  · simp only [cdrsOp_apply]
    rw [deriv_finset_sum s (hd_t2 p hp t ht), laplacian_finset_sum s (hcd2 p hp t ht),
      gradient_finset_sum s fun k hk ↦ (hcd2 p hp t ht k hk).differentiableAt (by simp),
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.1 p hp t ht]
    simp only [cdrsOp_apply, inner_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
  · rw [derivWithin_finset_sum s g.x1_pos (left_mem_Icc.2 g.x1_pos.le)
        fun k hk ↦ ((hsol k hk).1.2.2.1 y hy t ht).1, Finset.mul_sum,
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.1 y hy t ht, Finset.mul_sum]
  · rw [derivWithin_finset_sum s g.x1_lt_x2 (right_mem_Icc.2 g.x1_lt_x2.le)
        fun k hk ↦ ((hsol k hk).2.1.2.2.1 y hy t ht).2, Finset.mul_sum,
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.1 y hy t ht, Finset.mul_sum]
  · rw [derivWithin_finset_sum s g.w_pos (left_mem_Icc.2 g.w_pos.le)
        fun k hk ↦ ((hsol k hk).1.2.2.2 x hx t ht).1, Finset.mul_sum,
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.1 x hx t ht, Finset.mul_sum]
  · rw [derivWithin_finset_sum s g.w_pos (right_mem_Icc.2 g.w_pos.le)
        fun k hk ↦ ((hsol k hk).1.2.2.2 x hx t ht).2, Finset.mul_sum,
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.1 x hx t ht, Finset.mul_sum]
  · rw [derivWithin_finset_sum s g.w_pos (left_mem_Icc.2 g.w_pos.le)
        fun k hk ↦ ((hsol k hk).2.1.2.2.2 x hx t ht).1, Finset.mul_sum,
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.1 x hx t ht, Finset.mul_sum]
  · rw [derivWithin_finset_sum s g.w_pos (right_mem_Icc.2 g.w_pos.le)
        fun k hk ↦ ((hsol k hk).2.1.2.2.2 x hx t ht).2, Finset.mul_sum,
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.1 x hx t ht, Finset.mul_sum]
  · dsimp only
    rw [derivWithin_finset_sum s g.x1_pos (right_mem_Icc.2 g.x1_pos.le)
        fun k hk ↦ ((hsol k hk).1.2.2.1 y hy t ht).2,
      Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.2.1 y hy t ht,
      Finset.sum_add_distrib, Finset.mul_sum]
  · rw [derivWithin_finset_sum s g.x1_pos (right_mem_Icc.2 g.x1_pos.le)
        fun k hk ↦ ((hsol k hk).1.2.2.1 y hy t ht).2,
      derivWithin_finset_sum s g.x1_lt_x2 (left_mem_Icc.2 g.x1_lt_x2.le)
        fun k hk ↦ ((hsol k hk).2.1.2.2.1 y hy t ht).1,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.2.2.1 y hy t ht
  · exact Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx y hy
  · exact Finset.sum_congr rfl fun k hk ↦ (hsol k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx y hy

/-- Finite-sum homogeneous separated-variable solution (`\eqref{SepVar1}` partial sums). -/
theorem homogModes_sum_isShiftedBilayerSolution {ι : Type*} (s : Finset ι)
    (d : DimlessCoefficients) (hpe : d.pe1 1 = d.alphaBar * d.pe2 1)
    (hcomp : hasCompatibleLateralBiot d) (eps lam K : ι → ℝ)
    (heps : ∀ k ∈ s, 0 < eps k)
    (hlat : ∀ k ∈ s, lateralEigenEq (mkShiftedCoefficients d).bi10Bar
      (mkShiftedCoefficients d).bi1wBar d.wBar (eps k) = 0)
    (hlam1 : ∀ k ∈ s,
      0 < (lam k ^ 2 + (mkShiftedCoefficients d).psi1) / d.alphaBar - eps k ^ 2)
    (hlam2 : ∀ k ∈ s, 0 < lam k ^ 2 + (mkShiftedCoefficients d).psi2 - eps k ^ 2)
    (hlon : ∀ k ∈ s,
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
      let w1 := omega1 d sp (lam k) (eps k); let w2 := omega2 sp (lam k) (eps k)
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0) :
    let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
    let w1 := fun k ↦ omega1 d sp (lam k) (eps k)
    let w2 := fun k ↦ omega2 sp (lam k) (eps k)
    let j1 := fun k ↦ interfaceValJ1 si sp.biABar (w1 k) d.x1Bar
    let j2 := fun k ↦ interfaceFluxJ2 si sp.biABar (w1 k) d.x1Bar
    let a2 := fun k ↦ a2Coeff (w2 k) d.x1Bar (j1 k) (j2 k)
    let b2 := fun k ↦ b2Coeff (w2 k) d.x1Bar (j1 k) (j2 k)
    let u := fun k ↦ uMode sp.bi10Bar (eps k)
    let f1 := fun k ↦ f1Mode sp.biABar (w1 k)
    let f2 := fun k ↦ f2Mode (a2 k) (b2 k) (w2 k)
    let Theta1H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ ∑ k ∈ s, K k * f1 k (q.1 0) * u k (q.1 1) * Real.exp (-lam k ^ 2 * q.2)
    let Theta2H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ ∑ k ∈ s, K k * f2 k (q.1 0) * u k (q.1 1) * Real.exp (-lam k ^ 2 * q.2)
    IsShiftedBilayerSolution d sp 0 0
      (fun p ↦ Theta1H (p, 0)) (fun p ↦ Theta2H (p, 0)) Theta1H Theta2H := by
  intro sp si w1 w2 j1 j2 a2 b2 u f1 f2 Theta1H Theta2H
  convert isShiftedBilayerSolution_sum s d sp hpe (fun _ ↦ 0) (fun _ ↦ 0)
    (fun k p ↦ K k * f1 k (p 0) * u k (p 1) * Real.exp (-lam k ^ 2 * 0))
    (fun k p ↦ K k * f2 k (p 0) * u k (p 1) * Real.exp (-lam k ^ 2 * 0))
    (fun k q ↦ K k * f1 k (q.1 0) * u k (q.1 1) * Real.exp (-lam k ^ 2 * q.2))
    (fun k q ↦ K k * f2 k (q.1 0) * u k (q.1 1) * Real.exp (-lam k ^ 2 * q.2))
    fun k hk ↦ homogMode_isShiftedBilayerSolution d hpe hcomp (heps k hk) (hlat k hk)
      (hlam1 k hk) (hlam2 k hk) (hlon k hk) <;> simp

/-- Finite-sum nonhomogeneous separated-variable solution (`\eqref{SolNoHomegeneo2}` partial sums).
-/
theorem nonhomogModes_sum_isShiftedBilayerSolution {ι : Type*} (s : Finset ι)
    (d : DimlessCoefficients) (hpe : d.pe1 1 = d.alphaBar * d.pe2 1)
    (hcomp : hasCompatibleLateralBiot d) (eps lam K : ι → ℝ) (S : ι → ℝ → ℝ)
    (heps : ∀ k ∈ s, 0 < eps k)
    (hlat : ∀ k ∈ s, lateralEigenEq (mkShiftedCoefficients d).bi10Bar
      (mkShiftedCoefficients d).bi1wBar d.wBar (eps k) = 0)
    (hlam1 : ∀ k ∈ s,
      0 < (lam k ^ 2 + (mkShiftedCoefficients d).psi1) / d.alphaBar - eps k ^ 2)
    (hlam2 : ∀ k ∈ s, 0 < lam k ^ 2 + (mkShiftedCoefficients d).psi2 - eps k ^ 2)
    (hlon : ∀ k ∈ s,
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
      let w1 := omega1 d sp (lam k) (eps k); let w2 := omega2 sp (lam k) (eps k)
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0)
    (hS : ∀ k ∈ s, Continuous (S k)) :
    let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
    let w1 := fun k ↦ omega1 d sp (lam k) (eps k)
    let w2 := fun k ↦ omega2 sp (lam k) (eps k)
    let j1 := fun k ↦ interfaceValJ1 si sp.biABar (w1 k) d.x1Bar
    let j2 := fun k ↦ interfaceFluxJ2 si sp.biABar (w1 k) d.x1Bar
    let a2 := fun k ↦ a2Coeff (w2 k) d.x1Bar (j1 k) (j2 k)
    let b2 := fun k ↦ b2Coeff (w2 k) d.x1Bar (j1 k) (j2 k)
    let u := fun k ↦ uMode sp.bi10Bar (eps k)
    let f1 := fun k ↦ f1Mode sp.biABar (w1 k)
    let f2 := fun k ↦ f2Mode (a2 k) (b2 k) (w2 k)
    let A := fun k ↦ modalTimeCoeff (lam k) (S k) (K k)
    let Theta1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ ∑ k ∈ s, f1 k (q.1 0) * u k (q.1 1) * A k q.2
    let Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ ∑ k ∈ s, f2 k (q.1 0) * u k (q.1 1) * A k q.2
    IsShiftedBilayerSolution d sp
      (fun q ↦ ∑ k ∈ s, S k q.2 * f1 k (q.1 0) * u k (q.1 1))
      (fun q ↦ ∑ k ∈ s, S k q.2 * f2 k (q.1 0) * u k (q.1 1))
      (fun p ↦ ∑ k ∈ s, K k * f1 k (p 0) * u k (p 1))
      (fun p ↦ ∑ k ∈ s, K k * f2 k (p 0) * u k (p 1))
      Theta1 Theta2 := by
  intro sp si w1 w2 j1 j2 a2 b2 u f1 f2 A Theta1 Theta2
  exact isShiftedBilayerSolution_sum s d sp hpe
    (fun k q ↦ S k q.2 * f1 k (q.1 0) * u k (q.1 1))
    (fun k q ↦ S k q.2 * f2 k (q.1 0) * u k (q.1 1))
    (fun k p ↦ K k * f1 k (p 0) * u k (p 1))
    (fun k p ↦ K k * f2 k (p 0) * u k (p 1))
    (fun k q ↦ f1 k (q.1 0) * u k (q.1 1) * A k q.2)
    (fun k q ↦ f2 k (q.1 0) * u k (q.1 1) * A k q.2)
    fun k hk ↦ nonhomogMode_isShiftedBilayerSolution d hpe hcomp (heps k hk) (hlat k hk)
      (hlam1 k hk) (hlam2 k hk) (hlon k hk) (hS k hk) (K k)

/-! ### 2. Convergent Infinite-Series Superposition (`\eqref{SolNoHomegeneo2}`) -/

private theorem pt_eq_add_smul_x (x y : ℝ) : pt x y = pt 0 y + x • pt 1 0 := by
  ext i; fin_cases i <;> simp

private theorem pt_eq_add_smul_y (x y : ℝ) : pt x y = pt x 0 + y • pt 0 1 := by
  ext i; fin_cases i <;> simp

private theorem laplacian_tsum_apply {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : ℕ → ι → ℝ} (hf : ∀ k, ContDiff ℝ 2 (f k))
    (hv : ∀ m : ℕ, (m : ℕ∞) ≤ 2 → Summable (v m))
    (hbound : ∀ m : ℕ, ∀ k x, (m : ℕ∞) ≤ 2 → ‖iteratedFDeriv ℝ m (f k) x‖ ≤ v m k)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y ↦ ∑' k, f k y) x = ∑' k, Δ (f k) x ∧ Summable fun k ↦ Δ (f k) x := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
  let L := ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ
    ![b i, b i]
  have h2 : iteratedFDeriv ℝ 2 (fun y ↦ ∑' k, f k y) x = ∑' k, iteratedFDeriv ℝ 2 (f k) x :=
    iteratedFDeriv_tsum_apply hf hv hbound le_rfl x
  have hsum2 : Summable fun k ↦ iteratedFDeriv ℝ 2 (f k) x :=
    Summable.of_norm_bounded (hv 2 le_rfl) fun k ↦ hbound 2 k x le_rfl
  have heq : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ, Δ g x = L (iteratedFDeriv ℝ 2 g x) :=
    fun g ↦ TauCeti.laplacian_eq_traceL_iteratedFDeriv g x
  rw [heq, h2, L.map_tsum hsum2]
  exact ⟨tsum_congr fun k ↦ (heq (f k)).symm, (L.summable hsum2).congr fun k ↦ (heq (f k)).symm⟩

private theorem derivWithin_tsum_line {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : ℕ → ι → ℝ} (hf : ∀ k, ContDiff ℝ 2 (f k))
    (hv : ∀ m : ℕ, (m : ℕ∞) ≤ 2 → Summable (v m))
    (hbound : ∀ m : ℕ, ∀ k x, (m : ℕ∞) ≤ 2 → ‖iteratedFDeriv ℝ m (f k) x‖ ≤ v m k)
    {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (p₀ dir : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableWithinAt ℝ (fun t ↦ ∑' k, f k (p₀ + t • dir)) (Set.Icc a b) x ∧
      derivWithin (fun t ↦ ∑' k, f k (p₀ + t • dir)) (Set.Icc a b) x =
        ∑' k, derivWithin (fun t ↦ f k (p₀ + t • dir)) (Set.Icc a b) x ∧
      Summable fun k ↦ derivWithin (fun t ↦ f k (p₀ + t • dir)) (Set.Icc a b) x := by
  have hf_sum_diff : DifferentiableAt ℝ (fun q ↦ ∑' k, f k q) (p₀ + x • dir) :=
    ((contDiff_tsum hf hv hbound).differentiable (by simp)) _
  have hline : HasDerivAt (fun t : ℝ ↦ p₀ + t • dir) dir x := by
    simpa using ((hasDerivAt_id x).smul_const dir).const_add p₀
  have hcomp_sum : HasDerivAt (fun t ↦ ∑' k, f k (p₀ + t • dir))
      (fderiv ℝ (fun q ↦ ∑' k, f k q) (p₀ + x • dir) dir) x := by
    simpa [Function.comp_def] using hf_sum_diff.hasFDerivAt.comp_hasDerivAt x hline
  have hf0 : Summable fun k ↦ f k 0 := Summable.of_norm_bounded (hv 0 (by norm_num)) fun k ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hbound 0 k 0 (by norm_num)
  have hf' : ∀ k q, ‖fderiv ℝ (f k) q‖ ≤ v 1 k := fun k q ↦ by
    simpa only [norm_iteratedFDeriv_one] using hbound 1 k q (by norm_num)
  have hsum_fd : Summable fun k ↦ fderiv ℝ (f k) (p₀ + x • dir) :=
    Summable.of_norm_bounded (hv 1 (by norm_num)) fun k ↦ hf' k (p₀ + x • dir)
  have hfd_eq : fderiv ℝ (fun q ↦ ∑' k, f k q) (p₀ + x • dir) =
      ∑' k, fderiv ℝ (f k) (p₀ + x • dir) :=
    fderiv_tsum_apply (hv 1 (by norm_num)) (fun k ↦ (hf k).differentiable (by simp))
      hf' hf0 (p₀ + x • dir)
  have hk_dw : ∀ k, derivWithin (fun t ↦ f k (p₀ + t • dir)) (Set.Icc a b) x =
      fderiv ℝ (f k) (p₀ + x • dir) dir := fun k ↦
    (((hf k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hline
      |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx))
  refine ⟨hcomp_sum.differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · rw [hcomp_sum.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx), hfd_eq]
    change ContinuousLinearMap.apply ℝ ℝ dir (∑' k, fderiv ℝ (f k) (p₀ + x • dir)) = _
    rw [(ContinuousLinearMap.apply ℝ ℝ dir).map_tsum hsum_fd]
    exact tsum_congr fun k ↦ (hk_dw k).symm
  · exact ((ContinuousLinearMap.apply ℝ ℝ dir).summable hsum_fd).congr fun k ↦ (hk_dw k).symm

private theorem derivWithin_tsum_x {ι : Type*} {Theta : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {v : ℕ → ι → ℝ} {a b x y tau : ℝ}
    (hcd : ∀ k, ContDiff ℝ 2 fun q ↦ Theta k (q, tau))
    (hv : ∀ m : ℕ, (m : ℕ∞) ≤ 2 → Summable (v m))
    (hbound : ∀ m : ℕ, ∀ k q, (m : ℕ∞) ≤ 2 →
      ‖iteratedFDeriv ℝ m (fun p ↦ Theta k (p, tau)) q‖ ≤ v m k)
    (hab : a < b) (hx : x ∈ Set.Icc a b) :
    DifferentiableWithinAt ℝ (fun ξ ↦ ∑' k, Theta k (pt ξ y, tau)) (Set.Icc a b) x ∧
      derivWithin (fun ξ ↦ ∑' k, Theta k (pt ξ y, tau)) (Set.Icc a b) x =
        ∑' k, derivWithin (fun ξ ↦ Theta k (pt ξ y, tau)) (Set.Icc a b) x ∧
      Summable fun k ↦ derivWithin (fun ξ ↦ Theta k (pt ξ y, tau)) (Set.Icc a b) x := by
  simpa only [← pt_eq_add_smul_x] using derivWithin_tsum_line hcd hv hbound hab hx (pt 0 y) (pt 1 0)

private theorem derivWithin_tsum_y {ι : Type*} {Theta : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {v : ℕ → ι → ℝ} {w x y tau : ℝ}
    (hcd : ∀ k, ContDiff ℝ 2 fun q ↦ Theta k (q, tau))
    (hv : ∀ m : ℕ, (m : ℕ∞) ≤ 2 → Summable (v m))
    (hbound : ∀ m : ℕ, ∀ k q, (m : ℕ∞) ≤ 2 →
      ‖iteratedFDeriv ℝ m (fun p ↦ Theta k (p, tau)) q‖ ≤ v m k)
    (hw : 0 < w) (hy : y ∈ Set.Icc 0 w) :
    DifferentiableWithinAt ℝ (fun η ↦ ∑' k, Theta k (pt x η, tau)) (Set.Icc 0 w) y ∧
      derivWithin (fun η ↦ ∑' k, Theta k (pt x η, tau)) (Set.Icc 0 w) y =
        ∑' k, derivWithin (fun η ↦ Theta k (pt x η, tau)) (Set.Icc 0 w) y ∧
      Summable fun k ↦ derivWithin (fun η ↦ Theta k (pt x η, tau)) (Set.Icc 0 w) y := by
  simpa only [← pt_eq_add_smul_y] using derivWithin_tsum_line hcd hv hbound hw hy (pt x 0) (pt 0 1)

private theorem isRegularLayerField_tsum_time {ι : Type*} {xL xR w : ℝ}
    {Theta : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hreg : ∀ k, IsRegularLayerField xL xR w (Theta k))
    (hcd : ∀ tau > 0, ∀ k, ContDiff ℝ 2 fun q ↦ Theta k (q, tau))
    (hv : ∀ tau > 0, ∃ v : ℕ → ι → ℝ, (∀ m : ℕ, (m : ℕ∞) ≤ 2 → Summable (v m)) ∧
      ∀ m : ℕ, ∀ k q, (m : ℕ∞) ≤ 2 → ‖iteratedFDeriv ℝ m (fun p ↦ Theta k (p, tau)) q‖ ≤ v m k)
    (hdt : ∀ p ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, w], ∀ tau0 > 0, ∃ u : ι → ℝ, Summable u ∧
      ∀ k, ∀ s ∈ Set.Ioi tau0, ‖deriv (fun τ ↦ Theta k (p, τ)) s‖ ≤ u k)
    (hxLR : xL < xR) (hw : 0 < w) :
    IsRegularLayerField xL xR w (fun q ↦ ∑' k, Theta k q) ∧
      ∀ p ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, w], ∀ tau > 0,
        deriv (fun s ↦ ∑' k, Theta k (p, s)) tau =
          ∑' k, deriv (fun s ↦ Theta k (p, s)) tau := by
  have hsp : ∀ tau > 0, ContDiffOn ℝ 2 (fun q ↦ ∑' k, Theta k (q, tau))
      (TauCeti.PDE.openBox ![xL, 0] ![xR, w]) := fun tau htau ↦ by
    obtain ⟨v, hv_sum, hv_b⟩ := hv tau htau
    exact (contDiff_tsum (N := (2 : ℕ∞)) (hcd tau htau) hv_sum hv_b).contDiffOn
  have htime_deriv : ∀ p ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, w], ∀ tau0 > 0,
      ∀ s ∈ Set.Ioi tau0, HasDerivAt (fun τ ↦ ∑' k, Theta k (p, τ))
        (∑' k, deriv (fun τ ↦ Theta k (p, τ)) s) s := fun p hp tau0 htau0 s hs ↦ by
    obtain ⟨u, hu_sum, hu_b⟩ := hdt p hp tau0 htau0
    obtain ⟨v, hv_sum, hv_b⟩ := hv (tau0 + 1) (by positivity)
    have hsum0 : Summable fun k ↦ Theta k (p, tau0 + 1) :=
      Summable.of_norm_bounded (hv_sum 0 (by norm_num)) fun k ↦ by
        simpa only [norm_iteratedFDeriv_zero] using hv_b 0 k p (by norm_num)
    have hderiv_k : ∀ k, ∀ t ∈ Set.Ioi tau0,
        HasDerivAt (fun τ ↦ Theta k (p, τ)) (deriv (fun τ ↦ Theta k (p, τ)) t) t :=
      fun k t ht ↦ (((hreg k).2.1 p hp).contDiffAt
        (isOpen_Ioi.mem_nhds (htau0.trans ht))).differentiableAt (by simp) |>.hasDerivAt
    exact hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioi isPreconnected_Ioi
      hderiv_k hu_b (by simp [Set.mem_Ioi]) hsum0 hs
  have htime_cd : ∀ p ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, w],
      ContDiffOn ℝ 1 (fun s ↦ ∑' k, Theta k (p, s)) (Set.Ioi 0) := fun p hp tau htau ↦ by
    rw [Set.mem_Ioi] at htau
    have htau0 : 0 < tau / 2 := by positivity
    obtain ⟨u, hu_sum, hu_b⟩ := hdt p hp (tau / 2) htau0
    have hcont_deriv : ContinuousOn (fun s ↦ ∑' k, deriv (fun τ ↦ Theta k (p, τ)) s)
        (Set.Ioi (tau / 2)) :=
      continuousOn_tsum (fun k ↦ (((hreg k).2.1 p hp).continuousOn_deriv_of_isOpen isOpen_Ioi
        le_rfl).mono (Set.Ioi_subset_Ioi htau0.le)) hu_sum hu_b
    have hcd_ioi : ContDiffOn ℝ 1 (fun τ ↦ ∑' k, Theta k (p, τ)) (Set.Ioi (tau / 2)) := by
      rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
      exact ⟨fun s hs ↦ (htime_deriv p hp (tau / 2) htau0 s hs).differentiableAt
          |>.differentiableWithinAt,
        hcont_deriv.congr fun s hs ↦
          (derivWithin_of_isOpen isOpen_Ioi hs).trans (htime_deriv p hp (tau / 2) htau0 s hs).deriv⟩
    exact (hcd_ioi.contDiffAt (isOpen_Ioi.mem_nhds (by simp [Set.mem_Ioi]; linarith)))
      |>.contDiffWithinAt
  refine ⟨⟨hsp, htime_cd, fun y _ tau htau ↦ ?_, fun x _ tau htau ↦ ?_⟩,
    fun p hp tau htau ↦ ?_⟩
  · obtain ⟨v, hv_sum, hv_b⟩ := hv tau htau
    exact ⟨(derivWithin_tsum_x (y := y) (hcd tau htau) hv_sum hv_b hxLR
        (left_mem_Icc.2 hxLR.le)).1,
      (derivWithin_tsum_x (y := y) (hcd tau htau) hv_sum hv_b hxLR
        (right_mem_Icc.2 hxLR.le)).1⟩
  · obtain ⟨v, hv_sum, hv_b⟩ := hv tau htau
    exact ⟨(derivWithin_tsum_y (x := x) (hcd tau htau) hv_sum hv_b hw (left_mem_Icc.2 hw.le)).1,
      (derivWithin_tsum_y (x := x) (hcd tau htau) hv_sum hv_b hw (right_mem_Icc.2 hw.le)).1⟩
  · exact (htime_deriv p hp (tau / 2) (by positivity) tau (by simp; linarith)).deriv

/-- **Infinite-Series Superposition Theorem (`\eqref{SolNoHomegeneo2}`)**: under Weierstrass
M-test `Summable` bounds on spatial `iteratedFDeriv` up to order 2 (`ContDiff ℝ 2`) and on
time derivatives, plus pointwise source summability, the `tsum` of shifted bilayer solutions solves
the shifted bilayer system for the summed sources and initial data. -/
theorem isShiftedBilayerSolution_tsum {ι : Type*}
    (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (hpe : d.pe1 1 = d.alphaBar * d.pe2 1)
    (sHat1 sHat2 : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (Theta10 Theta20 : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Theta1 Theta2 : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hsol : ∀ k, IsShiftedBilayerSolution d sp
      (sHat1 k) (sHat2 k) (Theta10 k) (Theta20 k) (Theta1 k) (Theta2 k))
    (hs1 : ∀ p ∈ layer1Box d.x1Bar d.wBar, ∀ tau > 0, Summable fun k ↦ sHat1 k (p, tau))
    (hs2 : ∀ p ∈ layer2Box d.x1Bar 1 d.wBar, ∀ tau > 0, Summable fun k ↦ sHat2 k (p, tau))
    (hcd1 : ∀ tau > 0, ∀ k, ContDiff ℝ 2 fun q ↦ Theta1 k (q, tau))
    (hcd2 : ∀ tau > 0, ∀ k, ContDiff ℝ 2 fun q ↦ Theta2 k (q, tau))
    (hv1 : ∀ tau > 0, ∃ v : ℕ → ι → ℝ, (∀ m : ℕ, (m : ℕ∞) ≤ 2 → Summable (v m)) ∧
      ∀ m : ℕ, ∀ k q, (m : ℕ∞) ≤ 2 →
        ‖iteratedFDeriv ℝ m (fun p ↦ Theta1 k (p, tau)) q‖ ≤ v m k)
    (hv2 : ∀ tau > 0, ∃ v : ℕ → ι → ℝ, (∀ m : ℕ, (m : ℕ∞) ≤ 2 → Summable (v m)) ∧
      ∀ m : ℕ, ∀ k q, (m : ℕ∞) ≤ 2 →
        ‖iteratedFDeriv ℝ m (fun p ↦ Theta2 k (p, tau)) q‖ ≤ v m k)
    (hdt1 : ∀ p ∈ layer1Box d.x1Bar d.wBar, ∀ tau0 > 0, ∃ u : ι → ℝ, Summable u ∧
      ∀ k, ∀ s ∈ Set.Ioi tau0, ‖deriv (fun τ ↦ Theta1 k (p, τ)) s‖ ≤ u k)
    (hdt2 : ∀ p ∈ layer2Box d.x1Bar 1 d.wBar, ∀ tau0 > 0, ∃ u : ι → ℝ, Summable u ∧
      ∀ k, ∀ s ∈ Set.Ioi tau0, ‖deriv (fun τ ↦ Theta2 k (p, τ)) s‖ ≤ u k) :
    IsShiftedBilayerSolution d sp
      (fun q ↦ ∑' k, sHat1 k q) (fun q ↦ ∑' k, sHat2 k q)
      (fun p ↦ ∑' k, Theta10 k p) (fun p ↦ ∑' k, Theta20 k p)
      (fun q ↦ ∑' k, Theta1 k q) (fun q ↦ ∑' k, Theta2 k q) := by
  obtain ⟨hr1, hdt_eq1⟩ := isRegularLayerField_tsum_time
    (fun k ↦ (hsol k).1) hcd1 hv1 hdt1 d.x1Bar_pos d.wBar_pos
  obtain ⟨hr2, hdt_eq2⟩ := isRegularLayerField_tsum_time
    (fun k ↦ (hsol k).2.1) hcd2 hv2 hdt2 d.x1Bar_lt_one d.wBar_pos
  have hsum1 : ∀ tau > 0, ∀ q, Summable fun k ↦ Theta1 k (q, tau) := fun tau htau q ↦ by
    obtain ⟨v, hv_sum, hv_b⟩ := hv1 tau htau
    exact Summable.of_norm_bounded (hv_sum 0 (by norm_num)) fun k ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hv_b 0 k q (by norm_num)
  have hsum2 : ∀ tau > 0, ∀ q, Summable fun k ↦ Theta2 k (q, tau) := fun tau htau q ↦ by
    obtain ⟨v, hv_sum, hv_b⟩ := hv2 tau htau
    exact Summable.of_norm_bounded (hv_sum 0 (by norm_num)) fun k ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hv_b 0 k q (by norm_num)
  refine ⟨hr1, hr2, fun p hp tau htau ↦ ?_, fun p hp tau htau ↦ ?_, fun y hy tau htau ↦ ?_,
    fun y hy tau htau ↦ ?_, fun x hx tau htau ↦ ?_, fun x hx tau htau ↦ ?_,
    fun x hx tau htau ↦ ?_, fun x hx tau htau ↦ ?_, fun y hy tau htau ↦ ?_,
    fun y hy tau htau ↦ ?_, hpe, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨v, hv_sum, hv_b⟩ := hv1 tau htau
    obtain ⟨hlap, hsum_lap⟩ := laplacian_tsum_apply (hcd1 tau htau) hv_sum hv_b p
    rw [hdt_eq1 p hp tau htau, hlap, tsum_congr fun k ↦ (hsol k).2.2.1 p hp tau htau,
      Summable.tsum_add ((hsum_lap.mul_left _).add ((hsum1 tau htau p).mul_left _))
        (hs1 p hp tau htau),
      Summable.tsum_add (hsum_lap.mul_left _) ((hsum1 tau htau p).mul_left _),
      tsum_mul_left, tsum_mul_left]
  · obtain ⟨v, hv_sum, hv_b⟩ := hv2 tau htau
    obtain ⟨hlap, hsum_lap⟩ := laplacian_tsum_apply (hcd2 tau htau) hv_sum hv_b p
    rw [hdt_eq2 p hp tau htau, hlap, tsum_congr fun k ↦ (hsol k).2.2.2.1 p hp tau htau,
      Summable.tsum_add (hsum_lap.add ((hsum2 tau htau p).mul_left _)) (hs2 p hp tau htau),
      Summable.tsum_add hsum_lap ((hsum2 tau htau p).mul_left _), tsum_mul_left]
  · obtain ⟨v, hv_sum, hv_b⟩ := hv1 tau htau
    rw [(derivWithin_tsum_x (y := y) (hcd1 tau htau) hv_sum hv_b d.x1Bar_pos
        (left_mem_Icc.2 d.x1Bar_pos.le)).2.1,
      tsum_congr fun k ↦ (hsol k).2.2.2.2.1 y hy tau htau, tsum_mul_left]
  · obtain ⟨v, hv_sum, hv_b⟩ := hv2 tau htau
    rw [(derivWithin_tsum_x (y := y) (hcd2 tau htau) hv_sum hv_b d.x1Bar_lt_one
        (right_mem_Icc.2 d.x1Bar_lt_one.le)).2.1,
      tsum_congr fun k ↦ (hsol k).2.2.2.2.2.1 y hy tau htau, tsum_mul_left]
  · obtain ⟨v, hv_sum, hv_b⟩ := hv1 tau htau
    rw [(derivWithin_tsum_y (x := x) (hcd1 tau htau) hv_sum hv_b d.wBar_pos
        (left_mem_Icc.2 d.wBar_pos.le)).2.1,
      tsum_congr fun k ↦ (hsol k).2.2.2.2.2.2.1 x hx tau htau, tsum_mul_left]
  · obtain ⟨v, hv_sum, hv_b⟩ := hv1 tau htau
    rw [(derivWithin_tsum_y (x := x) (hcd1 tau htau) hv_sum hv_b d.wBar_pos
        (right_mem_Icc.2 d.wBar_pos.le)).2.1,
      tsum_congr fun k ↦ (hsol k).2.2.2.2.2.2.2.1 x hx tau htau, tsum_mul_left]
  · obtain ⟨v, hv_sum, hv_b⟩ := hv2 tau htau
    rw [(derivWithin_tsum_y (x := x) (hcd2 tau htau) hv_sum hv_b d.wBar_pos
        (left_mem_Icc.2 d.wBar_pos.le)).2.1,
      tsum_congr fun k ↦ (hsol k).2.2.2.2.2.2.2.2.1 x hx tau htau, tsum_mul_left]
  · obtain ⟨v, hv_sum, hv_b⟩ := hv2 tau htau
    rw [(derivWithin_tsum_y (x := x) (hcd2 tau htau) hv_sum hv_b d.wBar_pos
        (right_mem_Icc.2 d.wBar_pos.le)).2.1,
      tsum_congr fun k ↦ (hsol k).2.2.2.2.2.2.2.2.2.1 x hx tau htau, tsum_mul_left]
  · obtain ⟨v, hv_sum, hv_b⟩ := hv1 tau htau
    have hx := derivWithin_tsum_x (y := y) (hcd1 tau htau) hv_sum hv_b d.x1Bar_pos
      (right_mem_Icc.2 d.x1Bar_pos.le)
    dsimp only
    rw [hx.2.1, tsum_congr fun k ↦ (hsol k).2.2.2.2.2.2.2.2.2.2.1 y hy tau htau,
      Summable.tsum_add ((hsum1 tau htau _).mul_left _) (hx.2.2.mul_left _),
      tsum_mul_left, tsum_mul_left]
  · obtain ⟨v1, hv1_sum, hv1_b⟩ := hv1 tau htau
    obtain ⟨v2, hv2_sum, hv2_b⟩ := hv2 tau htau
    have hx1 := derivWithin_tsum_x (y := y) (hcd1 tau htau) hv1_sum hv1_b d.x1Bar_pos
      (right_mem_Icc.2 d.x1Bar_pos.le)
    have hx2 := derivWithin_tsum_x (y := y) (hcd2 tau htau) hv2_sum hv2_b d.x1Bar_lt_one
      (left_mem_Icc.2 d.x1Bar_lt_one.le)
    rw [hx1.2.1, hx2.2.1, tsum_congr fun k ↦ (hsol k).2.2.2.2.2.2.2.2.2.2.2.1 y hy tau htau,
      Summable.tsum_add ((hsum1 tau htau _).mul_left _) (hx1.2.2.mul_left _),
      tsum_mul_left, tsum_mul_left]
  · exact tsum_congr fun k ↦ (hsol k).2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx y hy
  · exact tsum_congr fun k ↦ (hsol k).2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx y hy

/-! ### 3. Dimensional Lifting from Shifted Solutions to `IsBilayerCDRSSolution` -/

/-- Lift any shifted bilayer solution `(Θ₁, Θ₂)` for shifted dimensionless sources and initial
data back to a classical dimensional `IsBilayerCDRSSolution g L1 L2 bc`. -/
theorem isBilayerCDRSSolution_of_shifted (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) {Tr : ℝ} (hTr : Tr ≠ 0)
    (s1 s2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (T10 T20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Theta1 Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hsol :
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d
      IsShiftedBilayerSolution d sp
        (shiftedSource sp.chi1 (dimlessSource g L2 Tr s1))
        (shiftedSource sp.chi2 (dimlessSource g L2 Tr s2))
        (shiftedInit sp.chi1 (dimlessInit g Tr T10))
        (shiftedInit sp.chi2 (dimlessInit g Tr T20)) Theta1 Theta2) :
    let sp := mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)
    let sol1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * shiftedField sp.chi1 Theta1 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    let sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * shiftedField sp.chi2 Theta2 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    IsBilayerCDRSSolution g L1 L2 bc s1 s2 T10 T20 sol1 sol2 := by
  intro sp sol1 sol2
  let d := mkDimlessCoefficients g L1 L2 bc
  let theta1 := shiftedField sp.chi1 Theta1
  let theta2 := shiftedField sp.chi2 Theta2
  have hdt1 : dimlessField g L2 Tr sol1 = theta1 := by
    ext ⟨pBar, tau⟩; simp only [dimlessField_apply, sol1]
    rw [smul_smul, inv_mul_cancel₀ g.x2_ne_zero, one_smul,
      show L2.alpha / g.x2 ^ 2 * (g.x2 ^ 2 / L2.alpha * tau) = tau by
        field_simp [g.x2_ne_zero, L2.alpha_ne_zero], mul_div_cancel_left₀ _ hTr]
  have hdt2 : dimlessField g L2 Tr sol2 = theta2 := by
    ext ⟨pBar, tau⟩; simp only [dimlessField_apply, sol2]
    rw [smul_smul, inv_mul_cancel₀ g.x2_ne_zero, one_smul,
      show L2.alpha / g.x2 ^ 2 * (g.x2 ^ 2 / L2.alpha * tau) = tau by
        field_simp [g.x2_ne_zero, L2.alpha_ne_zero], mul_div_cancel_left₀ _ hTr]
  have hsh : IsShiftedBilayerSolution d sp
      (shiftedSource sp.chi1 (dimlessSource g L2 Tr s1))
      (shiftedSource sp.chi2 (dimlessSource g L2 Tr s2))
      (shiftedInit sp.chi1 (dimlessInit g Tr T10))
      (shiftedInit sp.chi2 (dimlessInit g Tr T20))
      (unshiftedField sp.chi1 theta1) (unshiftedField sp.chi2 theta2) := by
    rw [unshiftedField_shiftedField, unshiftedField_shiftedField]; exact hsol
  have hdim := (isShiftedBilayerSolution_iff d (dimlessSource g L2 Tr s1)
    (dimlessSource g L2 Tr s2) (dimlessInit g Tr T10) (dimlessInit g Tr T20)
    theta1 theta2).mp hsh
  rw [← hdt1, ← hdt2] at hdim
  exact (isDimlessBilayerSolution_iff g L1 L2 bc hTr s1 s2 T10 T20 sol1 sol2).mp hdim

private def unshiftSource (g : BilayerGeometry) (L2 : ThermalLayer) (Tr : ℝ)
    (chi : EuclideanSpace ℝ (Fin 2)) (sHat : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  (Tr * L2.alpha / g.x2 ^ 2) *
    (sHat (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2) * Real.exp ⟪chi, g.x2⁻¹ • q.1⟫_ℝ)

private def unshiftInit (g : BilayerGeometry) (Tr : ℝ) (chi : EuclideanSpace ℝ (Fin 2))
    (Theta0 : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Tr * (Theta0 (g.x2⁻¹ • p) * Real.exp ⟪chi, g.x2⁻¹ • p⟫_ℝ)

private lemma shiftedSource_dimless_unshift (g : BilayerGeometry) (L2 : ThermalLayer) {Tr : ℝ}
    (hTr : Tr ≠ 0) (chi : EuclideanSpace ℝ (Fin 2)) (sHat : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    shiftedSource chi (dimlessSource g L2 Tr (unshiftSource g L2 Tr chi sHat)) = sHat := by
  ext ⟨pBar, tau⟩
  simp only [shiftedSource_apply, dimlessSource_apply, unshiftSource, smul_smul,
    inv_mul_cancel₀ g.x2_ne_zero, one_smul]
  rw [show L2.alpha / g.x2 ^ 2 * (g.x2 ^ 2 / L2.alpha * tau) = tau by
    field_simp [g.x2_ne_zero, L2.alpha_ne_zero]]
  have hmul : g.x2 ^ 2 / (Tr * L2.alpha) * (Tr * L2.alpha / g.x2 ^ 2) = 1 := by
    field_simp [g.x2_ne_zero, L2.alpha_ne_zero, hTr]
  calc (g.x2 ^ 2 / (Tr * L2.alpha)) *
        ((Tr * L2.alpha / g.x2 ^ 2) * (sHat (pBar, tau) * Real.exp ⟪chi, pBar⟫_ℝ)) *
        Real.exp (-⟪chi, pBar⟫_ℝ)
      = ((g.x2 ^ 2 / (Tr * L2.alpha)) * (Tr * L2.alpha / g.x2 ^ 2)) * sHat (pBar, tau) *
          (Real.exp ⟪chi, pBar⟫_ℝ * Real.exp (-⟪chi, pBar⟫_ℝ)) := by ring
    _ = 1 * sHat (pBar, tau) * 1 := by rw [hmul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ = sHat (pBar, tau) := by ring

private lemma shiftedInit_dimless_unshift (g : BilayerGeometry) {Tr : ℝ} (hTr : Tr ≠ 0)
    (chi : EuclideanSpace ℝ (Fin 2)) (Theta0 : EuclideanSpace ℝ (Fin 2) → ℝ) :
    shiftedInit chi (dimlessInit g Tr (unshiftInit g Tr chi Theta0)) = Theta0 := by
  ext pBar
  simp only [shiftedInit_apply, dimlessInit_apply, unshiftInit, smul_smul,
    inv_mul_cancel₀ g.x2_ne_zero, one_smul, mul_div_cancel_left₀ _ hTr]
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma pe1_eq_alphaBar_mul_pe2 (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hbeta : L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha) :
    (mkDimlessCoefficients g L1 L2 bc).pe1 1 =
      (mkDimlessCoefficients g L1 L2 bc).alphaBar * (mkDimlessCoefficients g L1 L2 bc).pe2 1 := by
  simp only [mkDimlessCoefficients_pe1, mkDimlessCoefficients_pe2,
    mkDimlessCoefficients_alphaBar, PiLp.smul_apply, smul_eq_mul]
  field_simp [L1.alpha_ne_zero, L2.alpha_ne_zero]
  rw [show g.x2 * L2.alpha * L1.beta 1 = g.x2 * (L1.beta 1 * L2.alpha) by ring, hbeta]; ring

/-- Single-mode nonhomogeneous dimensional solution (`IsBilayerCDRSSolution`) induced by
`nonhomogMode_isShiftedBilayerSolution`. -/
theorem nonhomogMode_isBilayerCDRSSolution (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hbeta : L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha)
    (hlatComp : bc.h1 / L1.kappa = bc.h2 / L2.kappa) {Tr : ℝ} (hTr : Tr ≠ 0) {eps lam : ℝ}
    (heps : 0 < eps)
    (hlat : lateralEigenEq (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).bi10Bar
      (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).bi1wBar
      (mkDimlessCoefficients g L1 L2 bc).wBar eps = 0)
    (hlam1 : 0 < (lam ^ 2 + (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).psi1) /
      (mkDimlessCoefficients g L1 L2 bc).alphaBar - eps ^ 2)
    (hlam2 : 0 < lam ^ 2 + (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).psi2 -
      eps ^ 2)
    (hlon :
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
      let w1 := omega1 d sp lam eps; let w2 := omega2 sp lam eps
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0)
    {S : ℝ → ℝ} (hS : Continuous S) (K : ℝ) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
    let w1 := omega1 d sp lam eps; let w2 := omega2 sp lam eps
    let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
    let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
    let a2 := a2Coeff w2 d.x1Bar j1 j2; let b2 := b2Coeff w2 d.x1Bar j1 j2
    let u := uMode sp.bi10Bar eps; let f1 := f1Mode sp.biABar w1; let f2 := f2Mode a2 b2 w2
    let A := modalTimeCoeff lam S K
    let Theta1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ f1 (q.1 0) * u (q.1 1) * A q.2
    let Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ f2 (q.1 0) * u (q.1 1) * A q.2
    let s1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (Tr * L2.alpha / g.x2 ^ 2) *
      (S (L2.alpha / g.x2 ^ 2 * q.2) * f1 ((g.x2⁻¹ • q.1) 0) * u ((g.x2⁻¹ • q.1) 1) *
        Real.exp ⟪sp.chi1, g.x2⁻¹ • q.1⟫_ℝ)
    let s2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (Tr * L2.alpha / g.x2 ^ 2) *
      (S (L2.alpha / g.x2 ^ 2 * q.2) * f2 ((g.x2⁻¹ • q.1) 0) * u ((g.x2⁻¹ • q.1) 1) *
        Real.exp ⟪sp.chi2, g.x2⁻¹ • q.1⟫_ℝ)
    let T10 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      Tr * (K * f1 ((g.x2⁻¹ • p) 0) * u ((g.x2⁻¹ • p) 1) * Real.exp ⟪sp.chi1, g.x2⁻¹ • p⟫_ℝ)
    let T20 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      Tr * (K * f2 ((g.x2⁻¹ • p) 0) * u ((g.x2⁻¹ • p) 1) * Real.exp ⟪sp.chi2, g.x2⁻¹ • p⟫_ℝ)
    let sol1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * shiftedField sp.chi1 Theta1 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    let sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * shiftedField sp.chi2 Theta2 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    IsBilayerCDRSSolution g L1 L2 bc s1 s2 T10 T20 sol1 sol2 := by
  intro d sp si w1 w2 j1 j2 a2 b2 u f1 f2 A Theta1 Theta2 s1 s2 T10 T20 sol1 sol2
  have hpe : d.pe1 1 = d.alphaBar * d.pe2 1 := pe1_eq_alphaBar_mul_pe2 g L1 L2 bc hbeta
  have hcomp : hasCompatibleLateralBiot d :=
    (hasCompatibleLateralBiot_iff_dim g L1 L2 bc).mpr hlatComp
  have hs1' : shiftedSource sp.chi1 (dimlessSource g L2 Tr s1) =
      fun q ↦ S q.2 * f1 (q.1 0) * u (q.1 1) :=
    shiftedSource_dimless_unshift g L2 hTr sp.chi1 (fun q ↦ S q.2 * f1 (q.1 0) * u (q.1 1))
  have hs2' : shiftedSource sp.chi2 (dimlessSource g L2 Tr s2) =
      fun q ↦ S q.2 * f2 (q.1 0) * u (q.1 1) :=
    shiftedSource_dimless_unshift g L2 hTr sp.chi2 (fun q ↦ S q.2 * f2 (q.1 0) * u (q.1 1))
  have hi1' : shiftedInit sp.chi1 (dimlessInit g Tr T10) = fun p ↦ K * f1 (p 0) * u (p 1) :=
    shiftedInit_dimless_unshift g hTr sp.chi1 (fun p ↦ K * f1 (p 0) * u (p 1))
  have hi2' : shiftedInit sp.chi2 (dimlessInit g Tr T20) = fun p ↦ K * f2 (p 0) * u (p 1) :=
    shiftedInit_dimless_unshift g hTr sp.chi2 (fun p ↦ K * f2 (p 0) * u (p 1))
  refine isBilayerCDRSSolution_of_shifted g L1 L2 bc hTr s1 s2 T10 T20 Theta1 Theta2 ?_
  dsimp only [d, sp]; rw [hs1', hs2', hi1', hi2']
  exact nonhomogMode_isShiftedBilayerSolution d hpe hcomp heps hlat hlam1 hlam2 hlon hS K

/-- Finite-sum homogeneous separated-variable dimensional solution (`IsBilayerCDRSSolution`)
induced by `homogModes_sum_isShiftedBilayerSolution` (`\eqref{SepVar1}`). -/
theorem homogModes_sum_isBilayerCDRSSolution {ι : Type*} (s : Finset ι)
    (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (hbeta : L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha)
    (hlatComp : bc.h1 / L1.kappa = bc.h2 / L2.kappa) {Tr : ℝ} (hTr : Tr ≠ 0)
    (eps lam K : ι → ℝ) (heps : ∀ k ∈ s, 0 < eps k)
    (hlat : ∀ k ∈ s,
      lateralEigenEq (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).bi10Bar
        (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).bi1wBar
        (mkDimlessCoefficients g L1 L2 bc).wBar (eps k) = 0)
    (hlam1 : ∀ k ∈ s, 0 < (lam k ^ 2 +
      (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).psi1) /
      (mkDimlessCoefficients g L1 L2 bc).alphaBar - eps k ^ 2)
    (hlam2 : ∀ k ∈ s, 0 < lam k ^ 2 +
      (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).psi2 - eps k ^ 2)
    (hlon : ∀ k ∈ s,
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
      let w1 := omega1 d sp (lam k) (eps k); let w2 := omega2 sp (lam k) (eps k)
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0) :
    let d := mkDimlessCoefficients g L1 L2 bc; let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp 1
    let w1 k := omega1 d sp (lam k) (eps k); let w2 k := omega2 sp (lam k) (eps k)
    let j1 k := interfaceValJ1 si sp.biABar (w1 k) d.x1Bar
    let j2 k := interfaceFluxJ2 si sp.biABar (w1 k) d.x1Bar
    let u k := uMode sp.bi10Bar (eps k); let f1 k := f1Mode sp.biABar (w1 k)
    let f2 k :=
      f2Mode (a2Coeff (w2 k) d.x1Bar (j1 k) (j2 k)) (b2Coeff (w2 k) d.x1Bar (j1 k) (j2 k)) (w2 k)
    let Theta1H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ ∑ k ∈ s, K k * f1 k (q.1 0) * u k (q.1 1) * Real.exp (-lam k ^ 2 * q.2)
    let Theta2H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ ∑ k ∈ s, K k * f2 k (q.1 0) * u k (q.1 1) * Real.exp (-lam k ^ 2 * q.2)
    let T10 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Tr *
      (Theta1H (g.x2⁻¹ • p, 0) * Real.exp ⟪sp.chi1, g.x2⁻¹ • p⟫_ℝ)
    let T20 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Tr *
      (Theta2H (g.x2⁻¹ • p, 0) * Real.exp ⟪sp.chi2, g.x2⁻¹ • p⟫_ℝ)
    let sol1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * shiftedField sp.chi1 Theta1H (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    let sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * shiftedField sp.chi2 Theta2H (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    IsBilayerCDRSSolution g L1 L2 bc 0 0 T10 T20 sol1 sol2 := by
  intro d sp si w1 w2 j1 j2 u f1 f2 Theta1H Theta2H T10 T20 sol1 sol2
  have hpe : d.pe1 1 = d.alphaBar * d.pe2 1 := pe1_eq_alphaBar_mul_pe2 g L1 L2 bc hbeta
  have hcomp : hasCompatibleLateralBiot d :=
    (hasCompatibleLateralBiot_iff_dim g L1 L2 bc).mpr hlatComp
  have hs1' : shiftedSource sp.chi1 (dimlessSource g L2 Tr 0) = 0 := by ext ⟨p, tau⟩; simp
  have hs2' : shiftedSource sp.chi2 (dimlessSource g L2 Tr 0) = 0 := by ext ⟨p, tau⟩; simp
  have hi1' : shiftedInit sp.chi1 (dimlessInit g Tr T10) = fun p ↦ Theta1H (p, 0) :=
    shiftedInit_dimless_unshift g hTr sp.chi1 (fun p ↦ Theta1H (p, 0))
  have hi2' : shiftedInit sp.chi2 (dimlessInit g Tr T20) = fun p ↦ Theta2H (p, 0) :=
    shiftedInit_dimless_unshift g hTr sp.chi2 (fun p ↦ Theta2H (p, 0))
  refine isBilayerCDRSSolution_of_shifted g L1 L2 bc hTr 0 0 T10 T20 Theta1H Theta2H ?_
  dsimp only [d, sp]; rw [hs1', hs2', hi1', hi2']
  exact homogModes_sum_isShiftedBilayerSolution s d hpe hcomp eps lam K heps hlat hlam1 hlam2 hlon

/-- Finite-sum nonhomogeneous separated-variable dimensional solution (`IsBilayerCDRSSolution`)
induced by `nonhomogModes_sum_isShiftedBilayerSolution` (`\eqref{SolNoHomegeneo2}`). -/
theorem nonhomogModes_sum_isBilayerCDRSSolution {ι : Type*} (s : Finset ι)
    (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (hbeta : L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha)
    (hlatComp : bc.h1 / L1.kappa = bc.h2 / L2.kappa) {Tr : ℝ} (hTr : Tr ≠ 0)
    (eps lam K : ι → ℝ) (S : ι → ℝ → ℝ) (heps : ∀ k ∈ s, 0 < eps k)
    (hlat : ∀ k ∈ s,
      lateralEigenEq (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).bi10Bar
        (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).bi1wBar
        (mkDimlessCoefficients g L1 L2 bc).wBar (eps k) = 0)
    (hlam1 : ∀ k ∈ s, 0 < (lam k ^ 2 +
      (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).psi1) /
      (mkDimlessCoefficients g L1 L2 bc).alphaBar - eps k ^ 2)
    (hlam2 : ∀ k ∈ s, 0 < lam k ^ 2 +
      (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).psi2 - eps k ^ 2)
    (hlon : ∀ k ∈ s,
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
      let w1 := omega1 d sp (lam k) (eps k); let w2 := omega2 sp (lam k) (eps k)
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0)
    (hS : ∀ k ∈ s, Continuous (S k)) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    let w1 := fun k ↦ omega1 d sp (lam k) (eps k)
    let w2 := fun k ↦ omega2 sp (lam k) (eps k)
    let u k := uMode sp.bi10Bar (eps k)
    let f1 k := f1Mode sp.biABar (w1 k)
    let f2 k :=
      let si := mkScaledInterface sp 1
      let j1 := interfaceValJ1 si sp.biABar (w1 k) d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar (w1 k) d.x1Bar
      f2Mode (a2Coeff (w2 k) d.x1Bar j1 j2) (b2Coeff (w2 k) d.x1Bar j1 j2) (w2 k)
    let A := fun k ↦ modalTimeCoeff (lam k) (S k) (K k)
    let Theta1N : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ ∑ k ∈ s, f1 k (q.1 0) * u k (q.1 1) * A k q.2
    let Theta2N : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ ∑ k ∈ s, f2 k (q.1 0) * u k (q.1 1) * A k q.2
    let s1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (Tr * L2.alpha / g.x2 ^ 2) *
      ((∑ k ∈ s, S k (L2.alpha / g.x2 ^ 2 * q.2) * f1 k ((g.x2⁻¹ • q.1) 0) *
          u k ((g.x2⁻¹ • q.1) 1)) * Real.exp ⟪sp.chi1, g.x2⁻¹ • q.1⟫_ℝ)
    let s2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (Tr * L2.alpha / g.x2 ^ 2) *
      ((∑ k ∈ s, S k (L2.alpha / g.x2 ^ 2 * q.2) * f2 k ((g.x2⁻¹ • q.1) 0) *
          u k ((g.x2⁻¹ • q.1) 1)) * Real.exp ⟪sp.chi2, g.x2⁻¹ • q.1⟫_ℝ)
    let T10 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Tr *
      ((∑ k ∈ s, K k * f1 k ((g.x2⁻¹ • p) 0) * u k ((g.x2⁻¹ • p) 1)) *
        Real.exp ⟪sp.chi1, g.x2⁻¹ • p⟫_ℝ)
    let T20 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Tr *
      ((∑ k ∈ s, K k * f2 k ((g.x2⁻¹ • p) 0) * u k ((g.x2⁻¹ • p) 1)) *
        Real.exp ⟪sp.chi2, g.x2⁻¹ • p⟫_ℝ)
    let sol1 q := Tr * shiftedField sp.chi1 Theta1N (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    let sol2 q := Tr * shiftedField sp.chi2 Theta2N (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    IsBilayerCDRSSolution g L1 L2 bc s1 s2 T10 T20 sol1 sol2 := by
  intro d sp w1 w2 u f1 f2 A Theta1N Theta2N s1 s2 T10 T20 sol1 sol2
  have hpe : d.pe1 1 = d.alphaBar * d.pe2 1 := pe1_eq_alphaBar_mul_pe2 g L1 L2 bc hbeta
  have hcomp : hasCompatibleLateralBiot d :=
    (hasCompatibleLateralBiot_iff_dim g L1 L2 bc).mpr hlatComp
  have hs1' : shiftedSource sp.chi1 (dimlessSource g L2 Tr s1) =
      fun q ↦ ∑ k ∈ s, S k q.2 * f1 k (q.1 0) * u k (q.1 1) :=
    shiftedSource_dimless_unshift g L2 hTr sp.chi1
      (fun q ↦ ∑ k ∈ s, S k q.2 * f1 k (q.1 0) * u k (q.1 1))
  have hs2' : shiftedSource sp.chi2 (dimlessSource g L2 Tr s2) =
      fun q ↦ ∑ k ∈ s, S k q.2 * f2 k (q.1 0) * u k (q.1 1) :=
    shiftedSource_dimless_unshift g L2 hTr sp.chi2
      (fun q ↦ ∑ k ∈ s, S k q.2 * f2 k (q.1 0) * u k (q.1 1))
  have hi1' : shiftedInit sp.chi1 (dimlessInit g Tr T10) =
      fun p ↦ ∑ k ∈ s, K k * f1 k (p 0) * u k (p 1) :=
    shiftedInit_dimless_unshift g hTr sp.chi1 (fun p ↦ ∑ k ∈ s, K k * f1 k (p 0) * u k (p 1))
  have hi2' : shiftedInit sp.chi2 (dimlessInit g Tr T20) =
      fun p ↦ ∑ k ∈ s, K k * f2 k (p 0) * u k (p 1) :=
    shiftedInit_dimless_unshift g hTr sp.chi2 (fun p ↦ ∑ k ∈ s, K k * f2 k (p 0) * u k (p 1))
  refine isBilayerCDRSSolution_of_shifted g L1 L2 bc hTr s1 s2 T10 T20 Theta1N Theta2N ?_
  dsimp only [d, sp]; rw [hs1', hs2', hi1', hi2']
  exact nonhomogModes_sum_isShiftedBilayerSolution s d hpe hcomp eps lam K S
    heps hlat hlam1 hlam2 hlon hS

/-- **Dimensional Infinite-Series Superposition**: convergent infinite-series lifting from
`IsShiftedBilayerSolution` back to `IsBilayerCDRSSolution` for the summed physical sources,
initial data, and temperature fields. -/
theorem isBilayerCDRSSolution_tsum {ι : Type*} (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hbeta : L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha)
    {Tr : ℝ} (hTr : Tr ≠ 0)
    (sHat1 sHat2 : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (Theta10 Theta20 : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Theta1 Theta2 : ι → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hsol : ∀ k,
      let d := mkDimlessCoefficients g L1 L2 bc; let sp := mkShiftedCoefficients d
      IsShiftedBilayerSolution d sp (sHat1 k) (sHat2 k) (Theta10 k) (Theta20 k)
        (Theta1 k) (Theta2 k))
    (hs1 : ∀ p ∈ layer1Box (mkDimlessCoefficients g L1 L2 bc).x1Bar
        (mkDimlessCoefficients g L1 L2 bc).wBar,
      ∀ tau > 0, Summable fun k ↦ sHat1 k (p, tau))
    (hs2 : ∀ p ∈ layer2Box (mkDimlessCoefficients g L1 L2 bc).x1Bar 1
        (mkDimlessCoefficients g L1 L2 bc).wBar,
      ∀ tau > 0, Summable fun k ↦ sHat2 k (p, tau))
    (hcd1 : ∀ tau > 0, ∀ k, ContDiff ℝ 2 fun q ↦ Theta1 k (q, tau))
    (hcd2 : ∀ tau > 0, ∀ k, ContDiff ℝ 2 fun q ↦ Theta2 k (q, tau))
    (hv1 : ∀ tau > 0, ∃ v : ℕ → ι → ℝ, (∀ m : ℕ, (m : ℕ∞) ≤ 2 → Summable (v m)) ∧
      ∀ m : ℕ, ∀ k q, (m : ℕ∞) ≤ 2 →
        ‖iteratedFDeriv ℝ m (fun p ↦ Theta1 k (p, tau)) q‖ ≤ v m k)
    (hv2 : ∀ tau > 0, ∃ v : ℕ → ι → ℝ, (∀ m : ℕ, (m : ℕ∞) ≤ 2 → Summable (v m)) ∧
      ∀ m : ℕ, ∀ k q, (m : ℕ∞) ≤ 2 →
        ‖iteratedFDeriv ℝ m (fun p ↦ Theta2 k (p, tau)) q‖ ≤ v m k)
    (hdt1 : ∀ p ∈ layer1Box (mkDimlessCoefficients g L1 L2 bc).x1Bar
        (mkDimlessCoefficients g L1 L2 bc).wBar,
      ∀ tau0 > 0, ∃ u : ι → ℝ, Summable u ∧
        ∀ k, ∀ s ∈ Set.Ioi tau0, ‖deriv (fun τ ↦ Theta1 k (p, τ)) s‖ ≤ u k)
    (hdt2 : ∀ p ∈ layer2Box (mkDimlessCoefficients g L1 L2 bc).x1Bar 1
        (mkDimlessCoefficients g L1 L2 bc).wBar,
      ∀ tau0 > 0, ∃ u : ι → ℝ, Summable u ∧
        ∀ k, ∀ s ∈ Set.Ioi tau0, ‖deriv (fun τ ↦ Theta2 k (p, τ)) s‖ ≤ u k) :
    let d := mkDimlessCoefficients g L1 L2 bc; let sp := mkShiftedCoefficients d
    let s1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (Tr * L2.alpha / g.x2 ^ 2) *
      ((∑' k, sHat1 k (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)) *
        Real.exp ⟪sp.chi1, g.x2⁻¹ • q.1⟫_ℝ)
    let s2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (Tr * L2.alpha / g.x2 ^ 2) *
      ((∑' k, sHat2 k (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)) *
        Real.exp ⟪sp.chi2, g.x2⁻¹ • q.1⟫_ℝ)
    let T10 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      Tr * ((∑' k, Theta10 k (g.x2⁻¹ • p)) * Real.exp ⟪sp.chi1, g.x2⁻¹ • p⟫_ℝ)
    let T20 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      Tr * ((∑' k, Theta20 k (g.x2⁻¹ • p)) * Real.exp ⟪sp.chi2, g.x2⁻¹ • p⟫_ℝ)
    let sol1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ Tr * shiftedField sp.chi1
      (fun r ↦ ∑' k, Theta1 k r) (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    let sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ Tr * shiftedField sp.chi2
      (fun r ↦ ∑' k, Theta2 k r) (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    IsBilayerCDRSSolution g L1 L2 bc s1 s2 T10 T20 sol1 sol2 := by
  intro d sp s1 s2 T10 T20 sol1 sol2
  have hpe : d.pe1 1 = d.alphaBar * d.pe2 1 := pe1_eq_alphaBar_mul_pe2 g L1 L2 bc hbeta
  refine isBilayerCDRSSolution_of_shifted g L1 L2 bc hTr s1 s2 T10 T20
    (fun r ↦ ∑' k, Theta1 k r) (fun r ↦ ∑' k, Theta2 k r) ?_
  have hs1' : s1 = unshiftSource g L2 Tr sp.chi1 (fun q ↦ ∑' k, sHat1 k q) := rfl
  have hs2' : s2 = unshiftSource g L2 Tr sp.chi2 (fun q ↦ ∑' k, sHat2 k q) := rfl
  have hi1' : T10 = unshiftInit g Tr sp.chi1 (fun p ↦ ∑' k, Theta10 k p) := rfl
  have hi2' : T20 = unshiftInit g Tr sp.chi2 (fun p ↦ ∑' k, Theta20 k p) := rfl
  dsimp only [d, sp]
  rw [hs1', hs2', hi1', hi2',
    shiftedSource_dimless_unshift g L2 hTr sp.chi1 _,
    shiftedSource_dimless_unshift g L2 hTr sp.chi2 _,
    shiftedInit_dimless_unshift g hTr sp.chi1 _, shiftedInit_dimless_unshift g hTr sp.chi2 _]
  exact isShiftedBilayerSolution_tsum d sp hpe sHat1 sHat2 Theta10 Theta20 Theta1 Theta2
    hsol hs1 hs2 hcd1 hcd2 hv1 hv2 hdt1 hdt2

end Papers.arxiv_2511_07453
