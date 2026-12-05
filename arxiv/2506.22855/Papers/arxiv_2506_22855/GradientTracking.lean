module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Hamid R.
   Rabiee, "Momentum-based Accelerated Algorithm for Distributed Optimization under Sector-Bound
   Nonlinearity", arXiv:2506.22855 (v1), https://arxiv.org/abs/2506.22855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2506_22855.ProblemDefs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Gradient-Tracking Conservation and Section 4 Model Bounds (`arXiv:2506.22855v1`)

Formalization of Lemma 2 (Eq. (10)), invariant equilibrium properties, and
Section 4 analytical claims (locally non-convex cost Hessian bounds and
logarithmic quantization sector bounds) from Doostmohammadian and Rabiee (2025),
*Momentum-based Accelerated Algorithm for Distributed Optimization under Sector-Bound
Nonlinearity* (`arXiv:2506.22855v1`).

## Main declarations

- Lemma 2 (Eq. (10)) and equilibrium invariance:
  `lemma2_literal_counterexample`, `hbnpGt_gradient_sum_conservation`, `lemma2_repaired`,
  `constantConsensus_isHbnpGtTraj`, `equilibrium_invariant_of_sum_grad_eq_zero`,
  `stationary_of_equilibrium_repaired`.
- Section 4.1 cost (Eqs. (39)–(40)): `simNonconvCost`, `simNonconvCost_hasDerivAt`,
  `simNonconvCost_secondDeriv_hasDerivAt`, `simNonconvCost_secondDeriv`,
  `simNonconvCost_secondDeriv_le_eleven`, `simNonconvCost_secondDeriv_ge_seven_sixteenths`,
  `simNonconvCost_secondDeriv_pos`, `simNonconvCost_assumpNonconv`.
- Section 4.1 log-quantization (Eqs. (41)–(42)): `logQuant`, `logQuant_odd`,
  `logQuant_monotone`, `logQuant_sectorBound`, `logQuant_lower_linear`, `logQuant_isSectorBound`,
  `logQuant_linear_upper_counterexample`.

## Source correspondence

- `elsarticle_MomentOpt_rev1.tex` (`arXiv:2506.22855v1`):
  - Algorithm 1, Lemma 2 (Eq. (10)): `lemma2_literal_counterexample`,
    `hbnpGt_gradient_sum_conservation`, `lemma2_repaired`,
    `equilibrium_invariant_of_sum_grad_eq_zero`.
  - Eqs. (39)–(40): `simNonconvCost`, `simNonconvCost_hasDerivAt`,
    `simNonconvCost_secondDeriv`, `simNonconvCost_secondDeriv_le_eleven`,
    `simNonconvCost_secondDeriv_pos`, `simNonconvCost_assumpNonconv`.
  - Eqs. (41)–(42): `logQuant`, `logQuant_sectorBound`,
    `logQuant_isSectorBound`, `logQuant_linear_upper_counterexample`.

See `README.md` (`## Formalization Notes`) for detailed notes on statement discrepancies and
repaired formulations.
-/

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2506_22855

public section

private lemma hasFDerivAt_comp_coord0 {g : ℝ → ℝ} {g' : ℝ} {x : Fin 1 → ℝ}
    (hg : HasDerivAt g g' (x 0)) :
    HasFDerivAt (fun z : Fin 1 → ℝ ↦ g (z 0))
      (g' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hcomp : HasFDerivAt (g ∘ p0) (g' • p0) x := hg.comp_hasFDerivAt x p0.hasFDerivAt
  exact hcomp

private lemma avg_coord0_fderiv_single {ι : Type*} [Fintype ι] (c : ℝ) (g : ι → ℝ → ℝ)
    (g' : ι → ℝ) (y : Fin 1 → ℝ) (hg : ∀ j : ι, HasDerivAt (g j) (g' j) (y 0)) :
    fderiv ℝ (fun z : Fin 1 → ℝ ↦ c * ∑ j : ι, g j (z 0)) y (Pi.single 0 1) =
      c * ∑ j : ι, g' j := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hasFDerivAt_comp_coord0 (hg j)
  have hf : HasFDerivAt (fun z : Fin 1 → ℝ ↦ c * ∑ j : ι, g j (z 0))
      (c • ∑ j : ι, g' j • p0) y := hsum.const_smul c
  rw [hf.fderiv]
  simp [p0, sum_apply]

/-! ### 1. Lemma 2 (`eq_sumxdot2`): Counterexample, Conservation Law, and Repair -/

section GradientTrackingLemma2

private lemma quad1d_grad (x : Fin 1 → ℝ) :
    euclideanGrad (fun y : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2) x 0 = x 0 - 1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2) (x 0 - 1) (x 0) := by
    refine (((((hasDerivAt_id' (x 0)).sub_const 1).pow 2).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
  rw [euclideanGrad_apply, (hasFDerivAt_comp_coord0 hd).fderiv]
  simp [ContinuousLinearMap.proj_apply]

private lemma quad1d_hessian (x : Fin 1 → ℝ) :
    euclideanHessian (fun y : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2) x = 1 := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  ext a b
  have ha : a = 0 := Subsingleton.elim a 0
  have hb : b = 0 := Subsingleton.elim b 0
  subst ha; subst hb
  have hfun : (fun y : Fin 1 → ℝ ↦
      euclideanGrad (fun z : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (z 0 - 1) ^ 2) y 0) =
      fun y ↦ p0 y - 1 := by ext y; exact quad1d_grad y
  rw [euclideanHessian_apply, hfun, (p0.hasFDerivAt.sub_const 1).fderiv]
  simp [p0]

/-- Literal counterexample to Lemma 2: on the 2-node complete symmetric
graph `W` and convex costs `fᵢ(x) = (1/2)(x - 1)²` with `g = id`, `α = 1`, `β = 0`, the constant
trajectory `x(t) ≡ 0, z(t) ≡ 0` satisfies `AssumpNet`, `AssumpNonconv`,
`IsOddSignPreservingSectorBound`, `IsHbnpGtTraj`, and Algorithm 1's initialization `z(0) = 0`,
yet both claimed equalities in `\eqref{eq_sumxdot2}` fail at `t = 0`. -/
theorem lemma2_literal_counterexample :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → (Fin 1 → ℝ) → ℝ)
      (x z x' z' gradDot : ℝ → Fin 2 → Fin 1 → ℝ),
      AssumpNet W ∧ AssumpNonconv 1 f ∧ IsOddSignPreservingSectorBound 1 1 id ∧
      IsHbnpGtTraj W id f 1 0 x z x' z' gradDot ∧ (∀ i k, z 0 i k = 0) ∧
      (∑ i : Fin 2, z 0 i 0) ≠ (∑ i : Fin 2, euclideanGrad (f i) (x 0 i) 0) ∧
      (∑ i : Fin 2, x' 0 i 0) ≠
        -((1 : ℝ) / (1 - 0)) * (∑ i : Fin 2, euclideanGrad (f i) (x 0 i) 0) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let f : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0 - 1) ^ 2
  let zeroTraj : ℝ → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  have hgrad : ∑ i : Fin 2, euclideanGrad (f i) (zeroTraj 0 i) 0 = -2 := by
    simp only [Fin.sum_univ_two, f, zeroTraj, quad1d_grad]; norm_num
  refine ⟨W, f, zeroTraj, zeroTraj, zeroTraj, zeroTraj, zeroTraj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnn : W.IsNonnegWeightMatrix := fun i j ↦ by
      simp only [W, Matrix.of_apply]; split_ifs <;> norm_num
    have hsym : W.IsSymm := by ext i j; simp [W, eq_comm]
    have hconn : W.IsStronglyConnected := fun i j ↦ by
      have h01 : W.supportDigraph.Adj 0 1 := by simp [supportDigraph_adj, W]
      have h10 : W.supportDigraph.Adj 1 0 := by simp [supportDigraph_adj, W]
      fin_cases i <;> fin_cases j
      · exact .refl
      · exact .single h01
      · exact .single h10
      · exact .refl
    exact ⟨hnn, hsym.isWeightBalanced, hconn⟩
  · rw [assumpNonconv_def]
    intro y
    have hblk : ∀ i : Fin 2, euclideanHessian (f i) (y i) = 1 := fun i ↦ quad1d_hessian (y i)
    refine ⟨?_, ?_⟩
    · rw [show (1 : ℝ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) -
          hessianBlockDiag (fun i ↦ euclideanHessian (f i) (y i)) = 0 by
        ext p q; rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩; fin_cases a; fin_cases b
        by_cases hij : i = j <;> simp [hessianBlockDiag_apply, hij, hblk]]
      exact Matrix.PosSemidef.zero
    · rw [onesKronId_transpose_mul_hessianBlockDiag_mul_onesKronId,
        show (∑ i : Fin 2, euclideanHessian (f i) (y i)) = (2 : ℝ) • 1 by simp [hblk, two_smul]]
      exact Matrix.PosDef.one.smul (by norm_num)
  · exact ⟨by norm_num, le_rfl, fun _ ↦ rfl, fun _ hx ↦ hx, monotone_id,
      fun x _ ↦ ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  · refine ⟨fun t _ _ ↦ hasDerivAt_const t (0 : ℝ), fun t _ _ ↦ hasDerivAt_const t (0 : ℝ),
      fun t i k ↦ by
        simpa [zeroTraj] using hasDerivAt_const t (euclideanGrad (f i) (fun _ ↦ 0) k),
      fun _ _ _ ↦ by simp [zeroTraj], fun _ _ _ ↦ by simp [zeroTraj]⟩
  · exact fun _ _ ↦ rfl
  · rw [hgrad]; simp [zeroTraj]
  · rw [hgrad]; simp [zeroTraj]

/-- Exact gradient-sum conservation along any HBNP-GT trajectory over a weight-balanced matrix
`W`: for every time `t` and coordinate `k`, `(∑ i, z t i k) - ∑ i, z 0 i k` equals
`(∑ i, ∇fᵢ(x t i)_k) - ∑ i, ∇fᵢ(x 0 i)_k`, and `(1 - β) * ∑ i, x' t i k = -α * ∑ i, z t i k`.
-/
theorem hbnpGt_gradient_sum_conservation {V : Type*} [Fintype V] {m : ℕ}
    {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) {g : ℝ → ℝ}
    {f : V → (Fin m → ℝ) → ℝ} {α β : ℝ} {x z x' z' gradDot : ℝ → V → Fin m → ℝ}
    (htraj : IsHbnpGtTraj W g f α β x z x' z' gradDot) (t : ℝ) (k : Fin m) :
    ((∑ i : V, z t i k) - ∑ i : V, z 0 i k =
      (∑ i : V, euclideanGrad (f i) (x t i) k) - ∑ i : V, euclideanGrad (f i) (x 0 i) k) ∧
    (1 - β) * ∑ i : V, x' t i k = -α * ∑ i : V, z t i k := by
  let φ : ℝ → ℝ := fun s ↦ (∑ i : V, z s i k) - ∑ i : V, euclideanGrad (f i) (x s i) k
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have hz_sum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ htraj.z_deriv s i k
    have hgrad_sum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ htraj.grad_deriv s i k
    have hbal_z : ∑ i : V, ∑ j : V, W i j * (g (z s i k) - g (z s j k)) = 0 := by
      simpa [smul_eq_mul] using sum_weighted_diff_eq_zero hbal (fun i ↦ g (z s i k))
    have hz_eq : ∑ i : V, z' s i k = ∑ i : V, gradDot s i k := by
      simp_rw [htraj.z_ode s _ k, Finset.sum_add_distrib, Finset.sum_neg_distrib, hbal_z,
        neg_zero, zero_add]
    rw [hz_eq] at hz_sum
    simpa [φ] using hz_sum.fun_sub hgrad_sum
  have hconst : φ t = φ 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hφ_deriv s).differentiableAt) (fun s ↦ (hφ_deriv s).deriv) t 0
  refine ⟨by linarith [show φ t = φ 0 from hconst], ?_⟩
  have hbal_x : ∑ i : V, ∑ j : V, W i j * (g (x t i k) - g (x t j k)) = 0 := by
    simpa [smul_eq_mul] using sum_weighted_diff_eq_zero hbal (fun i ↦ g (x t i k))
  rw [Finset.mul_sum]
  simp_rw [htraj.x_ode t _ k, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hbal_x,
    neg_zero, zero_sub, ← Finset.mul_sum]
  ring

/-- Repaired Lemma 2: assuming weight balance `W.IsWeightBalanced`,
`β ≠ 1`, and matched gradient-sum initialization `∑ i, z 0 i k = ∑ i, ∇fᵢ(x 0 i)_k`, both
identities `∑ i, z t i k = ∑ i, ∇fᵢ(x t i)_k` and
`∑ i, x' t i k = -(α / (1 - β)) * ∑ i, ∇fᵢ(x t i)_k` hold for all `t` and `k`. -/
theorem lemma2_repaired {V : Type*} [Fintype V] {m : ℕ}
    {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) {g : ℝ → ℝ}
    {f : V → (Fin m → ℝ) → ℝ} {α β : ℝ} (hβ : β ≠ 1)
    {x z x' z' gradDot : ℝ → V → Fin m → ℝ}
    (htraj : IsHbnpGtTraj W g f α β x z x' z' gradDot)
    (hinit : ∀ k : Fin m, ∑ i : V, z 0 i k = ∑ i : V, euclideanGrad (f i) (x 0 i) k)
    (t : ℝ) (k : Fin m) :
    ∑ i : V, z t i k = ∑ i : V, euclideanGrad (f i) (x t i) k ∧
    ∑ i : V, x' t i k = -(α / (1 - β)) * ∑ i : V, euclideanGrad (f i) (x t i) k := by
  obtain ⟨_, hx⟩ := hbnpGt_gradient_sum_conservation hbal htraj t k
  have hz : ∑ i : V, z t i k = ∑ i : V, euclideanGrad (f i) (x t i) k := by linarith [hinit k]
  refine ⟨hz, ?_⟩
  rw [hz] at hx
  rw [show -(α / (1 - β)) * ∑ i : V, euclideanGrad (f i) (x t i) k =
      (-α * ∑ i : V, euclideanGrad (f i) (x t i) k) / (1 - β) by ring,
    eq_div_iff (sub_ne_zero.mpr hβ.symm)]
  linarith [hx]

/-- Any constant consensus state `(x(t) ≡ xBar, z(t) ≡ 0)` satisfies the HBNP-GT ODE
`IsHbnpGtTraj` with zero velocities. -/
theorem constantConsensus_isHbnpGtTraj {V : Type*} [Fintype V] {m : ℕ}
    (W : Matrix V V ℝ) (g : ℝ → ℝ) (f : V → (Fin m → ℝ) → ℝ) (α β : ℝ) (xBar : Fin m → ℝ) :
    IsHbnpGtTraj W g f α β (fun _ _ ↦ xBar) (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) where
  x_deriv t _ k := hasDerivAt_const t (xBar k)
  z_deriv t _ _ := hasDerivAt_const t (0 : ℝ)
  grad_deriv t i k := hasDerivAt_const t (euclideanGrad (f i) xBar k)
  x_ode _ _ _ := by simp
  z_ode _ _ _ := by simp

/-- Equilibrium invariance: if `xBar` is a global stationary point (`∑ i, ∇fᵢ(xBar) = 0`), then
the constant consensus trajectory `[1_V ⊗ xBar; 0]` satisfies `IsHbnpGtTraj` and realizes the
repaired gradient-tracking initialization `∑ i, z 0 i k = ∑ i, ∇fᵢ(x 0 i)_k`. -/
theorem equilibrium_invariant_of_sum_grad_eq_zero {V : Type*} [Fintype V] {m : ℕ}
    (W : Matrix V V ℝ) (g : ℝ → ℝ) (f : V → (Fin m → ℝ) → ℝ) (α β : ℝ)
    (xBar : Fin m → ℝ) (hstat : ∑ i : V, euclideanGrad (f i) xBar = 0) :
    let x : ℝ → V → Fin m → ℝ := fun _ _ ↦ xBar
    let z : ℝ → V → Fin m → ℝ := fun _ _ _ ↦ 0
    let zero3 : ℝ → V → Fin m → ℝ := fun _ _ _ ↦ 0
    IsHbnpGtTraj W g f α β x z zero3 zero3 zero3 ∧
      ∀ k : Fin m, ∑ i : V, z 0 i k = ∑ i : V, euclideanGrad (f i) (x 0 i) k := by
  refine ⟨constantConsensus_isHbnpGtTraj W g f α β xBar, fun k ↦ ?_⟩
  simpa [Finset.sum_apply] using (congrFun hstat k).symm

/-- Converse equilibrium stationarity under repaired initialization: if `z(t) ≡ 0` (or
`x'(t) ≡ 0` when `α ≠ 0` and `β ≠ 1`), then `∑ i, ∇fᵢ(x t i) = 0`. -/
theorem stationary_of_equilibrium_repaired {V : Type*} [Fintype V] {m : ℕ}
    {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) {g : ℝ → ℝ}
    {f : V → (Fin m → ℝ) → ℝ} {α β : ℝ} (hβ : β ≠ 1) (hα : α ≠ 0)
    {x z x' z' gradDot : ℝ → V → Fin m → ℝ}
    (htraj : IsHbnpGtTraj W g f α β x z x' z' gradDot)
    (hinit : ∀ k : Fin m, ∑ i : V, z 0 i k = ∑ i : V, euclideanGrad (f i) (x 0 i) k)
    {t : ℝ} (heq : (∀ i : V, z t i = 0) ∨ (∀ i : V, x' t i = 0)) :
    ∑ i : V, euclideanGrad (f i) (x t i) = 0 := by
  ext k
  obtain ⟨hz, hx⟩ := lemma2_repaired hbal hβ htraj hinit t k
  rw [Finset.sum_apply, Pi.zero_apply]
  rcases heq with hz0 | hx0
  · rw [← hz]; simp [hz0]
  · have hsum_x' : ∑ i : V, x' t i k = 0 := by simp [hx0]
    rw [hsum_x'] at hx
    have hcoef : -(α / (1 - β)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hα (sub_ne_zero.mpr hβ.symm))
    exact (mul_eq_zero.mp hx.symm).resolve_left hcoef

end GradientTrackingLemma2

/-! ### 2. Section 4.1 Locally Non-Convex Cost Bounds (`eq_fij_sim`, `eq_dfij_sim`) -/

section Section4SimCost

/-- Section 4.1 per-datum cost function `\eqref{eq_fij_sim}`:
`f_{i,j}(x) = 2x² + cos²(x) + a sin(x) + b x`. -/
noncomputable def simNonconvCost (a b x : ℝ) : ℝ :=
  2 * x ^ 2 + Real.cos x ^ 2 + a * Real.sin x + b * x

theorem simNonconvCost_def :
    simNonconvCost = fun a b x ↦ 2 * x ^ 2 + Real.cos x ^ 2 + a * Real.sin x + b * x := by rfl

@[simp] theorem simNonconvCost_apply (a b x : ℝ) :
    simNonconvCost a b x = 2 * x ^ 2 + Real.cos x ^ 2 + a * Real.sin x + b * x := by rfl

/-- First derivative of `simNonconvCost a b`: `4x - sin(2x) + a cos(x) + b`. -/
theorem simNonconvCost_hasDerivAt (a b x : ℝ) :
    HasDerivAt (simNonconvCost a b) (4 * x - Real.sin (2 * x) + a * Real.cos x + b) x := by
  have h1 := ((hasDerivAt_id' x).pow 2).const_mul 2
  have h2 := (Real.hasDerivAt_cos x).pow 2
  have h3 := (Real.hasDerivAt_sin x).const_mul a
  have h4 := (hasDerivAt_id' x).const_mul b
  refine (((h1.add h2).add h3).add h4).congr_deriv ?_
  rw [Real.sin_two_mul]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring

/-- Derivative of `deriv (simNonconvCost a b)` (`\eqref{eq_dfij_sim}`):
`4 - 2 cos(2x) - a sin(x)`. -/
theorem simNonconvCost_secondDeriv_hasDerivAt (a b x : ℝ) :
    HasDerivAt (deriv (simNonconvCost a b)) (4 - 2 * Real.cos (2 * x) - a * Real.sin x) x := by
  have hfun : deriv (simNonconvCost a b) =
      fun y ↦ 4 * y - Real.sin (2 * y) + a * Real.cos y + b := by
    ext y; exact (simNonconvCost_hasDerivAt a b y).deriv
  rw [hfun]
  have h1 := (hasDerivAt_id' x).const_mul 4
  have h2 := (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id' x).const_mul 2)
  have h3 := (Real.hasDerivAt_cos x).const_mul a
  exact (((h1.sub h2).add h3).add (hasDerivAt_const x b)).congr_deriv (by ring)

/-- Exact second derivative formula `\eqref{eq_dfij_sim}`:
`f''_{i,j}(x) = 4 - 2 cos(2x) - a sin(x)`. -/
theorem simNonconvCost_secondDeriv (a b x : ℝ) :
    deriv (deriv (simNonconvCost a b)) x = 4 - 2 * Real.cos (2 * x) - a * Real.sin x :=
  (simNonconvCost_secondDeriv_hasDerivAt a b x).deriv

/-- Upper Hessian bound in Section 4.1: for `|a| ≤ 5`,
`4 - 2 cos(2x) - a sin(x) ≤ 11`. -/
theorem simNonconvCost_secondDeriv_le_eleven {a : ℝ} (ha : |a| ≤ 5) (x : ℝ) :
    4 - 2 * Real.cos (2 * x) - a * Real.sin x ≤ 11 := by
  have hcos : -1 ≤ Real.cos (2 * x) := Real.neg_one_le_cos (2 * x)
  have hsin : |a * Real.sin x| ≤ 5 := by
    rw [abs_mul]
    calc |a| * |Real.sin x| ≤ 5 * 1 :=
          mul_le_mul ha (Real.abs_sin_le_one x) (abs_nonneg _) (by norm_num)
      _ = 5 := mul_one 5
  linarith [(abs_le.mp hsin).1]

/-- Lower curvature bound for `simNonconvCost`: for `|a| ≤ 5`,
`7 / 16 ≤ 4 - 2 cos(2x) - a sin(x)`. -/
theorem simNonconvCost_secondDeriv_ge_seven_sixteenths {a : ℝ} (ha : |a| ≤ 5) (x : ℝ) :
    7 / 16 ≤ 4 - 2 * Real.cos (2 * x) - a * Real.sin x := by
  have ha2 : a ^ 2 ≤ 25 := by have h := abs_le.mp ha; nlinarith
  have hid : 4 - 2 * Real.cos (2 * x) - a * Real.sin x =
      (2 * Real.sin x - a / 4) ^ 2 + (2 - a ^ 2 / 16) := by
    rw [Real.cos_two_mul_eq_one_sub]; ring
  rw [hid]; linarith [sq_nonneg (2 * Real.sin x - a / 4)]

/-- Strict positivity of the second derivative (`\eqref{eq_ass2}`): for `|a| ≤ 5`,
`0 < 4 - 2 cos(2x) - a sin(x)`, showing each `f_{i,j}` is strictly convex. -/
theorem simNonconvCost_secondDeriv_pos {a : ℝ} (ha : |a| ≤ 5) (x : ℝ) :
    0 < 4 - 2 * Real.cos (2 * x) - a * Real.sin x :=
  lt_of_lt_of_le (by norm_num) (simNonconvCost_secondDeriv_ge_seven_sixteenths ha x)

/-- Verification of Assumption 1 (`AssumpNonconv 11`) for the Section 4.1 local cost averages
`f i (x : Fin 1 → ℝ) = (card ι)⁻¹ * ∑ j, simNonconvCost (a i j) (b i j) (x 0)` whenever
`|a i j| ≤ 5` and `V`, `ι` are nonempty. -/
theorem simNonconvCost_assumpNonconv {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] (a b : V → ι → ℝ) (ha : ∀ i j, |a i j| ≤ 5) :
    let f : V → (Fin 1 → ℝ) → ℝ :=
      fun i x ↦ localCost (fun j y ↦ simNonconvCost (a i j) (b i j) (y 0)) x
    AssumpNonconv 11 f := by
  intro f x
  have hgrad : ∀ (i : V) (y : Fin 1 → ℝ),
      euclideanGrad (f i) y 0 = (Fintype.card ι : ℝ)⁻¹ *
        ∑ j : ι, (4 * y 0 - Real.sin (2 * y 0) + a i j * Real.cos (y 0) + b i j) := by
    intro i y
    rw [euclideanGrad_apply]
    exact avg_coord0_fderiv_single (Fintype.card ι : ℝ)⁻¹ (fun j ↦ simNonconvCost (a i j) (b i j))
      _ y fun j ↦ simNonconvCost_hasDerivAt (a i j) (b i j) (y 0)
  have hhess : ∀ i : V, euclideanHessian (f i) (x i) = Matrix.of (fun _ _ ↦
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ j : ι, (4 - 2 * Real.cos (2 * x i 0) - a i j * Real.sin (x i 0))) := by
    intro i
    ext c d
    obtain rfl : c = 0 := Subsingleton.elim c 0
    obtain rfl : d = 0 := Subsingleton.elim d 0
    rw [euclideanHessian_apply, show (fun y : Fin 1 → ℝ ↦ euclideanGrad (f i) y 0) = fun y ↦
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ j : ι, (4 * y 0 - Real.sin (2 * y 0) + a i j * Real.cos (y 0) + b i j) from
      funext (hgrad i)]
    refine avg_coord0_fderiv_single (Fintype.card ι : ℝ)⁻¹
      (fun j t ↦ 4 * t - Real.sin (2 * t) + a i j * Real.cos t + b i j) _ (x i) fun j ↦ ?_
    have hderiv_eq : deriv (simNonconvCost (a i j) (b i j)) =
        fun t ↦ 4 * t - Real.sin (2 * t) + a i j * Real.cos t + b i j :=
      funext fun t ↦ (simNonconvCost_hasDerivAt (a i j) (b i j) t).deriv
    rw [← hderiv_eq]; exact simNonconvCost_secondDeriv_hasDerivAt (a i j) (b i j) (x i 0)
  have hcardι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hbounds : ∀ i : V,
      0 < euclideanHessian (f i) (x i) 0 0 ∧ euclideanHessian (f i) (x i) 0 0 ≤ 11 := by
    intro i; rw [hhess i, Matrix.of_apply]
    refine ⟨mul_pos (inv_pos.mpr hcardι) (Finset.sum_pos
      (fun j _ ↦ simNonconvCost_secondDeriv_pos (ha i j) (x i 0)) Finset.univ_nonempty), ?_⟩
    have hsum11 : ∑ j : ι, (4 - 2 * Real.cos (2 * x i 0) - a i j * Real.sin (x i 0)) ≤
        (Fintype.card ι : ℝ) * 11 := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
        fun j _ ↦ simNonconvCost_secondDeriv_le_eleven (ha i j) (x i 0)
    calc (Fintype.card ι : ℝ)⁻¹ *
          ∑ j : ι, (4 - 2 * Real.cos (2 * x i 0) - a i j * Real.sin (x i 0))
        ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * 11) :=
          mul_le_mul_of_nonneg_left hsum11 (inv_nonneg.mpr hcardι.le)
      _ = 11 := by rw [← mul_assoc, inv_mul_cancel₀ hcardι.ne', one_mul]
  refine ⟨?_, ?_⟩
  · rw [show (11 : ℝ) • (1 : Matrix (V × Fin 1) (V × Fin 1) ℝ) -
        hessianBlockDiag (fun i ↦ euclideanHessian (f i) (x i)) =
        Matrix.diagonal (fun p : V × Fin 1 ↦ 11 - euclideanHessian (f p.1) (x p.1) 0 0) by
      ext ⟨i, c⟩ ⟨j, d⟩; fin_cases c; fin_cases d
      by_cases hij : i = j <;> simp [hessianBlockDiag_apply, hij], posSemidef_diagonal_iff]
    exact fun p ↦ sub_nonneg.mpr (hbounds p.1).2
  · rw [onesKronId_transpose_mul_hessianBlockDiag_mul_onesKronId,
      show (∑ i : V, euclideanHessian (f i) (x i)) =
        (∑ i : V, euclideanHessian (f i) (x i) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        ext c d; fin_cases c; fin_cases d; simp [Matrix.sum_apply]]
    exact Matrix.PosDef.one.smul (Finset.sum_pos (fun i _ ↦ (hbounds i).1) Finset.univ_nonempty)

end Section4SimCost

/-! ### 3. Section 4.1 Logarithmic Quantization (`eq_hl_qlog`, `eq_sectorq`) -/

section LogarithmicQuantization

/-- Logarithmic quantization map `\eqref{eq_hl_qlog}`:
`h_l(z) = sgn(z) * exp(ρ * round(log(|z|) / ρ))` for `z ≠ 0`, and `h_l(0) = 0`. -/
noncomputable def logQuant (ρ z : ℝ) : ℝ :=
  if z = 0 then 0
  else (if 0 < z then (1 : ℝ) else -1) * Real.exp (ρ * (round (Real.log |z| / ρ) : ℝ))

theorem logQuant_def : logQuant = fun ρ z ↦ if z = 0 then 0
    else (if 0 < z then (1 : ℝ) else -1) * Real.exp (ρ * (round (Real.log |z| / ρ) : ℝ)) := by
  rfl

@[simp] theorem logQuant_apply (ρ z : ℝ) : logQuant ρ z = if z = 0 then 0
    else (if 0 < z then (1 : ℝ) else -1) * Real.exp (ρ * (round (Real.log |z| / ρ) : ℝ)) := by
  rfl

/-- Evaluation of `logQuant` at `0`. -/
theorem logQuant_zero (ρ : ℝ) : logQuant ρ 0 = 0 := by simp

/-- Evaluation of `logQuant` on positive inputs `z > 0`. -/
theorem logQuant_of_pos {ρ z : ℝ} (hz : 0 < z) :
    logQuant ρ z = Real.exp (ρ * (round (Real.log z / ρ) : ℝ)) := by
  simp [hz.ne', hz, abs_of_pos hz]

/-- Evaluation of `logQuant` on negative inputs `z < 0`. -/
theorem logQuant_of_neg {ρ z : ℝ} (hz : z < 0) :
    logQuant ρ z = -Real.exp (ρ * (round (Real.log (-z) / ρ) : ℝ)) := by
  simp [hz.ne, hz.not_gt, abs_of_neg hz]

/-- Odd symmetry of logarithmic quantization: `logQuant ρ (-z) = -logQuant ρ z`. -/
theorem logQuant_odd (ρ z : ℝ) : logQuant ρ (-z) = -logQuant ρ z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [logQuant_of_neg hz, logQuant_of_pos (neg_pos.mpr hz)]; ring
  · simp
  · rw [logQuant_of_pos hz, logQuant_of_neg (neg_neg_of_pos hz), neg_neg]

/-- Monotonicity of logarithmic quantization for `ρ > 0`. -/
theorem logQuant_monotone {ρ : ℝ} (hρ : 0 < ρ) : Monotone (logQuant ρ) := by
  have round_mono : Monotone (round : ℝ → ℤ) := fun a b hab ↦ by
    rw [round_eq, round_eq]; exact Int.floor_mono (by linarith)
  have mono_pos : ∀ {a b : ℝ}, 0 < a → a ≤ b → logQuant ρ a ≤ logQuant ρ b := fun ha hab ↦ by
    rw [logQuant_of_pos ha, logQuant_of_pos (lt_of_lt_of_le ha hab), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left
      (Int.cast_le.mpr (round_mono (div_le_div_of_nonneg_right (Real.log_le_log ha hab) hρ.le)))
      hρ.le
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hneg := mono_pos (neg_pos.mpr hb) (neg_le_neg hab)
      rw [logQuant_odd, logQuant_odd] at hneg; linarith
    · rw [logQuant_of_neg ha, logQuant_zero]; exact neg_nonpos.mpr (Real.exp_pos _).le
    · rw [logQuant_of_neg ha, logQuant_of_pos hb]
      exact le_trans (neg_nonpos.mpr (Real.exp_pos _).le) (Real.exp_pos _).le
  · rcases eq_or_lt_of_le hab with rfl | hb
    · rfl
    · rw [logQuant_zero, logQuant_of_pos hb]; exact (Real.exp_pos _).le
  · exact mono_pos ha hab

/-- Exact exponential sector bounds for logarithmic quantization (`\eqref{eq_hl_qlog}`):
for `ρ > 0` and `z ≥ 0`, `exp(-ρ / 2) * z ≤ logQuant ρ z ≤ exp(ρ / 2) * z`. -/
theorem logQuant_sectorBound {ρ z : ℝ} (hρ : 0 < ρ) (hz : 0 ≤ z) :
    Real.exp (-ρ / 2) * z ≤ logQuant ρ z ∧ logQuant ρ z ≤ Real.exp (ρ / 2) * z := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp
  · rw [logQuant_of_pos hz_pos]
    set u : ℝ := Real.log z / ρ
    have habs := abs_le.mp (abs_sub_round u)
    have hρu : ρ * u = Real.log z := mul_div_cancel₀ (Real.log z) hρ.ne'
    have h1 := Real.exp_le_exp.mpr (show Real.log z + (-ρ / 2) ≤ ρ * (round u : ℝ) by
      linarith [mul_le_mul_of_nonneg_left habs.2 hρ.le])
    have h2 := Real.exp_le_exp.mpr (show ρ * (round u : ℝ) ≤ Real.log z + ρ / 2 by
      linarith [mul_le_mul_of_nonneg_left habs.1 hρ.le])
    rw [Real.exp_add, Real.exp_log hz_pos] at h1 h2
    exact ⟨by linarith [mul_comm (Real.exp (-ρ / 2)) z],
      by linarith [mul_comm (Real.exp (ρ / 2)) z]⟩

/-- The lower linear bound `(1 - ρ / 2) * z ≤ logQuant ρ z` in `\eqref{eq_sectorq}` holds for
all `ρ > 0` and `z ≥ 0`. -/
theorem logQuant_lower_linear {ρ z : ℝ} (hρ : 0 < ρ) (hz : 0 ≤ z) :
    (1 - ρ / 2) * z ≤ logQuant ρ z := by
  have hexp : 1 - ρ / 2 ≤ Real.exp (-ρ / 2) := by linarith [Real.add_one_le_exp (-ρ / 2)]
  exact le_trans (mul_le_mul_of_nonneg_right hexp hz) (logQuant_sectorBound hρ hz).1

/-- Logarithmic quantization `logQuant ρ` satisfies Assumption 3
(`IsOddSignPreservingSectorBound`) with sharp exponential sector constants `exp(-ρ / 2)` and
`exp(ρ / 2)`. -/
theorem logQuant_isSectorBound {ρ : ℝ} (hρ : 0 < ρ) :
    IsOddSignPreservingSectorBound (Real.exp (-ρ / 2)) (Real.exp (ρ / 2)) (logQuant ρ) where
  lower_pos := Real.exp_pos _
  lower_le_upper := Real.exp_le_exp.mpr (by linarith)
  odd := logQuant_odd ρ
  signPreserving _ hx := by rw [logQuant_of_pos hx]; exact Real.exp_pos _
  monotone := logQuant_monotone hρ
  sectorNonneg _ hz := logQuant_sectorBound hρ hz

/-- Counterexample to the linear upper sector bound in `\eqref{eq_sectorq}`: for every `ρ > 0`
(including the paper's `ρ = 1/64` and `ρ = 1/128`), there exists `z > 0` strictly inside the
round-to-zero window (`-1/2 < log z / ρ < 0`) with `logQuant ρ z = 1 > (1 + ρ / 2) * z`. -/
theorem logQuant_linear_upper_counterexample {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : ℝ, 0 < z ∧ (1 + ρ / 2) * z < logQuant ρ z := by
  have h1ρ : 0 < 1 + ρ / 2 := by linarith
  have hexp : 1 + ρ / 2 < Real.exp (ρ / 2) := by
    linarith [Real.add_one_lt_exp (div_ne_zero hρ.ne' two_ne_zero)]
  have hlog_pos : 0 < Real.log (1 + ρ / 2) := Real.log_pos (by linarith)
  have hlog_lt : Real.log (1 + ρ / 2) < ρ / 2 := (Real.log_lt_iff_lt_exp h1ρ).mpr hexp
  let t : ℝ := (Real.log (1 + ρ / 2) + ρ / 2) / 2
  have ht_low : Real.log (1 + ρ / 2) < t := by dsimp [t]; linarith
  have ht_high : t < ρ / 2 := by dsimp [t]; linarith
  have ht_pos : 0 < t := lt_trans hlog_pos ht_low
  refine ⟨Real.exp (-t), Real.exp_pos (-t), ?_⟩
  have hround : round (Real.log (Real.exp (-t)) / ρ) = 0 := by
    rw [Real.log_exp, round_eq_zero_iff]
    exact ⟨(le_div_iff₀ hρ).mpr (by linarith), (div_lt_iff₀ hρ).mpr (by linarith)⟩
  rw [logQuant_of_pos (Real.exp_pos (-t)), hround]
  simp only [Int.cast_zero, mul_zero, Real.exp_zero]
  have hlt_exp : 1 + ρ / 2 < Real.exp t := (Real.log_lt_iff_lt_exp h1ρ).mp ht_low
  calc (1 + ρ / 2) * Real.exp (-t)
      < Real.exp t * Real.exp (-t) := mul_lt_mul_of_pos_right hlt_exp (Real.exp_pos (-t))
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end LogarithmicQuantization

end

end Papers.arxiv_2506_22855
