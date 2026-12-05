module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani,
   "On a conjecture with implications for multicriteria decision making" (cataloged on arXiv as
   "Proof of Soland's conjecture on the efficient solutions to a multicriteria optimization
   problem"), arXiv:2502.05180, https://arxiv.org/abs/2502.05180.
   Original paper copyright (c) Anas Mifrani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Continuous

/-!
# Nonsmooth Convex KKT Necessity under LICQ

Nonsmooth convex Karush–Kuhn–Tucker first-order necessary optimality conditions under the linear
independence constraint qualification (LICQ) on `Optimization.NonlinearProgram`, together with
Hilbert-space and finite-dimensional concave maximization specializations matching the KKT system
used in `main.tex` (lines 174–202).

## Main declarations

- `Optimization.NonlinearProgram.rightDirDeriv_obj_nonneg_of_isLocalMinOn_hasLICQ`: nonnegativity
  of the right directional derivative `TauCeti.rightDirDeriv P.obj x d` along every linearized
  feasible direction `d ∈ P.linearizedFeasibleCone x` at a local minimizer under LICQ.
- `Optimization.NonlinearProgram.exists_subgradient_kkt_of_isLocalMinOn_hasLICQ`: nonsmooth convex
  KKT necessity on a Banach space, producing a subgradient `z ∈ ∂(P.obj)(x)` in `StrongDual ℝ E`
  and nonnegative complementary multipliers for active constraints.
- `Optimization.NonlinearProgram.exists_inner_subgradient_kkt_of_isLocalMinOn_contDiffAt_hasLICQ`:
  complete real inner product space specialization with `C^1` constraints and gradient multipliers.
- `Optimization.exists_inner_subgradient_kkt_max_of_isMaxOn_contDiffAt`: finite-dimensional
  concave maximization corollary (with automatic continuity of global finite concave functions)
  for constraints `h i y = 0` and `g j y ≤ 0`.
- `Optimization.le_sub_inner_of_mem_subdifferential_neg` and
  `Optimization.lt_sub_inner_of_strictConcaveOn_mem_subdifferential_neg`: concave and strictly
  concave subdifferential inequalities for `∂(-v)(y₀)`.
- `Optimization.exists_nonsmooth_concave_kkt_fin2`: concrete nonsmooth witness on
  `EuclideanSpace ℝ (Fin 2)` showing the finite-dimensional KKT hypotheses are jointly inhabited.

## Source correspondence

Supports the KKT and subdifferential step in `main.tex`:

- `main.tex`, lines 174–192 (equations `(3)`–`(5)`):
  `Optimization.exists_inner_subgradient_kkt_max_of_isMaxOn_contDiffAt`.
- `main.tex`, lines 196 and 201 (concave and strictly concave subdifferential bounds):
  `Optimization.le_sub_inner_of_mem_subdifferential_neg` and
  `Optimization.lt_sub_inner_of_strictConcaveOn_mem_subdifferential_neg`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization

private lemma locallyLipschitz_of_convexOn_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : ConvexOn ℝ Set.univ f)
    (hcont : ContinuousAt f x) :
    ∃ L r : ℝ, 0 < r ∧ 0 ≤ L ∧
      ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, |f y - f z| ≤ L * ‖y - z‖ := by
  have hloc : LocallyLipschitzOn Set.univ f := by
    refine ((hf.continuousOn_tfae isOpen_univ univ_nonempty).out 3 1).mp ?_
    exact ⟨x, mem_univ x, hcont⟩
  obtain ⟨K, s, hs, hKs⟩ := hloc (mem_univ x)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (by simpa [nhdsWithin_univ] using hs)
  refine ⟨K, r, hr, K.coe_nonneg, fun y hy z hz ↦ ?_⟩
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
    hKs.dist_le_mul y (hball hy) z (hball hz)

namespace NonlinearProgram

private lemma convex_linearizedFeasibleCone {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    Convex ℝ (P.linearizedFeasibleCone x) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  rw [P.mem_linearizedFeasibleCone_iff] at hd₁ hd₂ ⊢
  refine ⟨fun i ↦ by rw [map_add, map_smul, map_smul, hd₁.1 i, hd₂.1 i, smul_zero, smul_zero,
      add_zero], fun j hj ↦ ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hd₁.2 j hj)) (mul_nonneg hb (hd₂.2 j hj))

private lemma sum_active_eq_sum {M ιEq ιIneq : Type*} {E : Type*} [AddCommMonoid M] [Module ℝ M]
    [Fintype ιIneq] (P : NonlinearProgram E ιEq ιIneq) (x : E)
    [DecidablePred fun j : ιIneq ↦ P.ineqCon j x = 0]
    (lam : ιIneq → ℝ) (v : ιIneq → M) (hzero : ∀ j, j ∉ P.activeSet x → lam j = 0) :
    (∑ j : {j : ιIneq // P.ineqCon j x = 0}, lam j.1 • v j.1) = ∑ j : ιIneq, lam j • v j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ P.ineqCon j x = 0)]
  have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ P.ineqCon j x = 0), lam j • v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero j (by simpa [P.mem_activeSet_iff] using (Finset.mem_filter.1 hj).2), zero_smul]
  rw [hinact, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter (fun j : ιIneq ↦ P.ineqCon j x = 0))
    (p := fun j : ιIneq ↦ P.ineqCon j x = 0) (fun _ ↦ by simp) (fun j ↦ lam j • v j)).symm

section BanachKKT

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- First-order directional derivative optimality condition for a convex objective at a local
minimizer on `P.feasibleSet` under LICQ: `0 ≤ TauCeti.rightDirDeriv P.obj x d` for every
`d ∈ P.linearizedFeasibleCone x`. -/
theorem rightDirDeriv_obj_nonneg_of_isLocalMinOn_hasLICQ [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hConv : ConvexOn ℝ Set.univ P.obj)
    (hCont : ContinuousAt P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) :
    ∀ d ∈ P.linearizedFeasibleCone x, 0 ≤ TauCeti.rightDirDeriv P.obj x d := by
  intro d hd
  obtain ⟨γ, hγ0, hγ_deriv, hfeas⟩ := P.exists_feasible_curve_of_hasLICQ hx hEq hIneq hlicq hd
  obtain ⟨L, r, hr_pos, hL_nonneg, hLip⟩ := locallyLipschitz_of_convexOn_continuousAt hConv hCont
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h0 : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by simpa [hγ0] using hγ_deriv.continuousAt.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hlin_tend : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • d) 0 := by fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by simpa using hcont.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hslope_err : Tendsto (fun t : ℝ ↦ L * (‖γ t - (x + t • d)‖ / t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x) - d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (slope γ 0) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
        (hasDerivAt_iff_tendsto_slope.1 hγ_deriv).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      have h2 := h1.sub (tendsto_const_nhds (x := d))
      rw [sub_self] at h2
      refine h2.congr' (Eventually.of_forall fun t ↦ ?_)
      simp [slope_def_module, hγ0]
    have hnorm : Tendsto (fun t : ℝ ↦ L * ‖t⁻¹ • (γ t - x) - d‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hslope.norm
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hrewrite : t⁻¹ • (γ t - x) - d = t⁻¹ • (γ t - (x + t • d)) := by
      calc t⁻¹ • (γ t - x) - d
          = t⁻¹ • (γ t - x) - t⁻¹ • (t • d) := by rw [inv_smul_smul₀ ht.ne']
        _ = t⁻¹ • ((γ t - x) - t • d) := (smul_sub _ _ _).symm
        _ = t⁻¹ • (γ t - (x + t • d)) := by rw [sub_sub]
    rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_eq_div]
  have hγ_feas : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[P.feasibleSet] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ_tend, hfeas.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)⟩
  have hrhs : Tendsto (fun t : ℝ ↦ (P.obj (x + t • d) - P.obj x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.rightDirDeriv P.obj x d)) := by
    rw [TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ]
    exact TauCeti.tendsto_rightDirDerivOn hConv (mem_univ x)
      ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
  refine le_of_tendsto_of_tendsto (by simpa only [neg_zero] using hslope_err.neg) hrhs ?_
  filter_upwards [hγ_tend.eventually (Metric.ball_mem_nhds x hr_pos),
    hlin_tend.eventually (Metric.ball_mem_nhds x hr_pos),
    hγ_feas.eventually hmin, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hγb hlb hmin_t ht_pos
  have hdiff : |P.obj (γ t) - P.obj (x + t • d)| ≤ L * ‖γ t - (x + t • d)‖ :=
    hLip (γ t) hγb (x + t • d) hlb
  have h1 : P.obj (γ t) - P.obj (x + t • d) ≤ L * ‖γ t - (x + t • d)‖ :=
    (le_abs_self _).trans hdiff
  have h2 : -(L * ‖γ t - (x + t • d)‖) ≤ P.obj (x + t • d) - P.obj (γ t) := by linarith
  have h3 : P.obj x ≤ P.obj (γ t) := hmin_t
  have h4 : -(L * ‖γ t - (x + t • d)‖) ≤ P.obj (x + t • d) - P.obj x := by linarith
  have hdiv := div_le_div_of_nonneg_right h4 ht_pos.le
  simpa [neg_div, mul_div_assoc] using hdiv

/-- **Nonsmooth convex KKT first-order necessity under LICQ (Banach spaces)**: at a local
minimizer `x` on `P.feasibleSet` of a convex objective continuous at `x`, with strictly
differentiable constraints satisfying `P.HasLICQ x`, there exist a continuous linear subgradient
`z ∈ ∂(P.obj)(x)` and multipliers `(μ, lam)` satisfying dual feasibility, complementary slackness,
and `z = ∑ i, μ i • fderiv ℝ (P.eqCon i) x + ∑ j, lam j • fderiv ℝ (P.ineqCon j) x`. -/
theorem exists_subgradient_kkt_of_isLocalMinOn_hasLICQ [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hConv : ConvexOn ℝ Set.univ P.obj)
    (hCont : ContinuousAt P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) :
    ∃ (z : StrongDual ℝ E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      z ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun y ↦ (P.obj y : EReal)) x ∧
      (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
      z = (∑ i, μ i • fderiv ℝ (P.eqCon i) x) + (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) := by
  classical
  let K := P.linearizedFeasibleCone x
  let indK : E → EReal := TauCeti.erealIndicator K
  let u : E → ℝ := TauCeti.rightDirDeriv P.obj x
  have hK0 : (0 : E) ∈ K := P.zero_mem_linearizedFeasibleCone x
  have hprop : TauCeti.IsProper indK := TauCeti.isProper_erealIndicator_iff.2 ⟨0, hK0⟩
  have hepi : Convex ℝ {p : E × ℝ | indK p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 (P.convex_linearizedFeasibleCone x)
  have hu_eq : u = TauCeti.rightDirDerivOn P.obj Set.univ x :=
    funext fun v ↦ TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ P.obj x v
  have hu_conv : ConvexOn ℝ Set.univ u :=
    hu_eq ▸ TauCeti.convexOn_rightDirDerivOn (S := Set.univ) (x := x) hConv
      (fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ mem_univ _⟩)
  have hu_cont : Continuous u :=
    hu_eq ▸ TauCeti.continuous_rightDirDerivOn (S := Set.univ) hConv
      (by simp : x ∈ interior (Set.univ : Set E)) hCont
  have hsum_rule :=
    TauCeti.subdifferential_add_coe_of_continuous hprop hepi hu_conv hu_cont (0 : E)
  have h0_mem : (0 : StrongDual ℝ E) ∈
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun d ↦ indK d + (u d : EReal)) 0 := by
    rw [TauCeti.mem_subdifferential_iff]
    have h0_val : indK 0 + (u 0 : EReal) = 0 := by
      simp [indK, u, TauCeti.erealIndicator_of_mem hK0, TauCeti.rightDirDeriv_zero_right]
    refine ⟨by simp [h0_val], by simp [h0_val], fun d ↦ ?_⟩
    rw [h0_val, zero_add, LinearMap.flip_apply, topDualPairing_apply,
      zero_apply, EReal.coe_zero]
    by_cases hd : d ∈ K
    · rw [show indK d = 0 from TauCeti.erealIndicator_of_mem hd, zero_add, EReal.coe_nonneg]
      exact P.rightDirDeriv_obj_nonneg_of_isLocalMinOn_hasLICQ hx hmin hConv hCont hEq hIneq hlicq
        d hd
    · rw [show indK d = ⊤ from TauCeti.erealIndicator_of_notMem hd,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  rw [hsum_rule] at h0_mem
  obtain ⟨ℓ₁, hℓ₁, z, hz_u, hsum0⟩ := h0_mem
  have hz_eq_neg : z = -ℓ₁ := eq_neg_of_add_eq_zero_right hsum0
  have hz_sub : z ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun y ↦ (P.obj y : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff_forall_le_rightDirDeriv hConv]
    intro v
    have hv := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip u).1 hz_u v
    simpa [u, TauCeti.rightDirDeriv_zero_right, LinearMap.flip_apply, topDualPairing_apply] using hv
  have hz_cone : ∀ d ∈ K, 0 ≤ z d := by
    intro d hd
    have hd_ind := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ E).flip hℓ₁ d
    rw [show indK 0 = 0 from TauCeti.erealIndicator_of_mem hK0,
      show indK d = 0 from TauCeti.erealIndicator_of_mem hd, zero_add, sub_zero,
      LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hd_ind
    have hzd : z d = -(ℓ₁ d) := by rw [hz_eq_neg]; rfl
    linarith
  let A := {j : ιIneq // P.ineqCon j x = 0}
  let f : (ιEq ⊕ ιEq) ⊕ A → StrongDual ℝ E := Sum.elim
    (Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) x) (fun i ↦ -fderiv ℝ (P.eqCon i) x))
    (fun j ↦ fderiv ℝ (P.ineqCon j.1) x)
  obtain ⟨c, hc_nonneg, hcsum⟩ := exists_nonneg_sum_smul_eq_of_forall_nonneg f z
    fun d hd ↦ hz_cone d ((P.mem_linearizedFeasibleCone_iff).2
      ⟨fun i ↦ by linarith [show 0 ≤ fderiv ℝ (P.eqCon i) x d from hd (Sum.inl (Sum.inl i)),
          show 0 ≤ -(fderiv ℝ (P.eqCon i) x d) from hd (Sum.inl (Sum.inr i))],
        fun j hj ↦ hd (Sum.inr ⟨j, hj⟩)⟩)
  let μ : ιEq → ℝ := fun i ↦ c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i))
  let lam : ιIneq → ℝ := fun j ↦ if h : P.ineqCon j x = 0 then c (Sum.inr ⟨j, h⟩) else 0
  have hsum_lam : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : A, c (Sum.inr j) • fderiv ℝ (P.ineqCon j.1) x := by
    rw [← P.sum_active_eq_sum x lam (fun j ↦ fderiv ℝ (P.ineqCon j) x)
      fun j hj ↦ by simp [lam, show ¬ P.ineqCon j x = 0 from hj]]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [lam, j.2]
  have hsum_eq : ∑ i : ιEq, μ i • fderiv ℝ (P.eqCon i) x =
      (∑ i : ιEq, c (Sum.inl (Sum.inl i)) • fderiv ℝ (P.eqCon i) x) +
      (∑ i : ιEq, c (Sum.inl (Sum.inr i)) • (-fderiv ℝ (P.eqCon i) x)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ]; rw [sub_smul, smul_neg, sub_eq_add_neg]
  have hsplit : (∑ i : ιEq, μ i • fderiv ℝ (P.eqCon i) x) +
      (∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x) = z := by
    rw [hsum_eq, hsum_lam]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hcsum
    simpa [f] using hcsum
  refine ⟨z, μ, lam, hz_sub, fun j ↦ ?_, fun j ↦ by dsimp only [lam]; split_ifs with h <;> simp [h],
    hsplit.symm⟩
  dsimp only [lam]; split_ifs with h
  · exact hc_nonneg (Sum.inr ⟨j, h⟩)
  · exact le_rfl

end BanachKKT

section HilbertKKT

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Hilbert-space nonsmooth convex KKT necessity under LICQ with `C^1` constraints, returning
an inner-product subgradient `z ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (P.obj y : EReal)) x`
and constraint gradients. -/
theorem exists_inner_subgradient_kkt_of_isLocalMinOn_contDiffAt_hasLICQ
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hConv : ConvexOn ℝ Set.univ P.obj)
    (hCont : ContinuousAt P.obj x) (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) x) (hlicq : P.HasLICQ x) :
    ∃ (z : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      z ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (P.obj y : EReal)) x ∧
      (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j x = 0) ∧
      z = (∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x) := by
  obtain ⟨zDual, μ, lam, hzDual, hlam_nonneg, hlam_slack, hzDual_eq⟩ :=
    P.exists_subgradient_kkt_of_isLocalMinOn_hasLICQ hx hmin hConv hCont
      (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero)
      (fun j ↦ (hIneq j).hasStrictFDerivAt_fderiv one_ne_zero) hlicq
  let z : E := (∑ i, μ i • ∇ (P.eqCon i) x) + (∑ j, lam j • ∇ (P.ineqCon j) x)
  have htoDual : InnerProductSpace.toDual ℝ E z = zDual := by
    rw [hzDual_eq]
    simp [z, map_add, map_sum, map_smul]
  refine ⟨z, μ, lam, ?_, hlam_nonneg, hlam_slack, rfl⟩
  rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff, htoDual]
  exact hzDual

end HilbertKKT

end NonlinearProgram

section ConcaveMaxKKT

/-- Finite-dimensional nonsmooth concave maximization KKT necessity under gradient LICQ, matching
the constraint convention `h i y = 0`, `g j y ≤ 0`, and
`z + ∑ j, μ j • ∇ (g j) y₀ + ∑ i, lam i • ∇ (h i) y₀ = 0` with `z ∈ ∂(-v)(y₀)`. Continuity of
`v` holds automatically from global concavity on a finite-dimensional normed space. -/
theorem exists_inner_subgradient_kkt_max_of_isMaxOn_contDiffAt {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (v : E → ℝ) (hv : ConcaveOn ℝ Set.univ v)
    (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ) (y₀ : E)
    (hy₀ : (∀ i, h i y₀ = 0) ∧ (∀ j, g j y₀ ≤ 0))
    (hmax : IsMaxOn v {y | (∀ i, h i y = 0) ∧ (∀ j, g j y ≤ 0)} y₀)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) y₀) (hg : ∀ j, ContDiffAt ℝ 1 (g j) y₀)
    (hlicq : LinearIndependent ℝ (Sum.elim (fun i ↦ ∇ (h i) y₀)
      (fun j : {j : ιIneq // g j y₀ = 0} ↦ ∇ (g j.1) y₀))) :
    ∃ z ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (-v y : EReal)) y₀,
      ∃ (μ : ιIneq → ℝ) (lam : ιEq → ℝ),
        (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * g j y₀ = 0) ∧
        z + (∑ j, μ j • ∇ (g j) y₀) + (∑ i, lam i • ∇ (h i) y₀) = 0 := by
  let P : NonlinearProgram E ιEq ιIneq := ⟨fun y ↦ -v y, h, fun j y ↦ -g j y⟩
  have hfeas_eq : P.feasibleSet = {y | (∀ i, h i y = 0) ∧ (∀ j, g j y ≤ 0)} := by
    ext y
    simp only [P.mem_feasibleSet_iff, P.isFeasible_iff, Set.mem_ofPred_eq, P]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ neg_nonneg
  have hy₀_feas : P.IsFeasible y₀ := by
    rw [P.isFeasible_iff]
    exact ⟨hy₀.1, fun j ↦ neg_nonneg.2 (hy₀.2 j)⟩
  have hmin : IsLocalMinOn P.obj P.feasibleSet y₀ := by
    have hglob : IsMinOn P.obj P.feasibleSet y₀ := fun y hy ↦ by
      rw [hfeas_eq] at hy
      exact neg_le_neg (hmax hy)
    exact hglob.isLocalMinOn
  have hConv : ConvexOn ℝ Set.univ P.obj := hv.neg
  have hCont : ContinuousAt P.obj y₀ := hv.locallyLipschitz.continuous.neg.continuousAt
  have hgrad_neg : ∀ j, ∇ (fun y ↦ -g j y) y₀ = -∇ (g j) y₀ := fun j ↦ by
    have h1 : HasGradientAt (fun y ↦ -g j y) (-∇ (g j) y₀) y₀ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact ((hg j).differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt.fun_neg
    exact h1.gradient
  have hlicqP : P.HasLICQ y₀ := by
    rw [P.hasLICQ_iff_gradient]
    rw [Fintype.linearIndependent_iff] at hlicq ⊢
    intro c hcsum
    let A := {j : ιIneq // g j y₀ = 0}
    let A' := {j : ιIneq // P.ineqCon j y₀ = 0}
    let e : A ≃ A' := Equiv.subtypeEquivRight fun j ↦ by simp [P]
    let c' : ιEq ⊕ A → ℝ := Sum.elim (fun i ↦ c (Sum.inl i)) (fun j ↦ -c (Sum.inr (e j)))
    have hc'_sum : ∑ k : ιEq ⊕ A, c' k • Sum.elim (fun i ↦ ∇ (h i) y₀)
        (fun j : A ↦ ∇ (g j.1) y₀) k = 0 := by
      rw [Fintype.sum_sum_type] at hcsum ⊢
      simp only [Sum.elim_inl, Sum.elim_inr, c']
      have hsub : ∑ j : A, (-c (Sum.inr (e j))) • ∇ (g j.1) y₀ =
          ∑ j : A', c (Sum.inr j) • ∇ (P.ineqCon j.1) y₀ := by
        refine Fintype.sum_equiv e _ _ fun j ↦ ?_
        change (-c (Sum.inr (e j))) • ∇ (g j.1) y₀ = c (Sum.inr (e j)) • ∇ (fun y ↦ -g j.1 y) y₀
        rw [hgrad_neg j.1, neg_smul, smul_neg]
      rw [hsub]
      simpa [P] using hcsum
    have hc'0 := hlicq c' hc'_sum
    rintro (i | j)
    · exact hc'0 (Sum.inl i)
    · have hj0 := hc'0 (Sum.inr (e.symm j))
      simp only [c', Sum.elim_inr, Equiv.apply_symm_apply, neg_eq_zero] at hj0
      exact hj0
  obtain ⟨z, μ₀, lam₀, hz, hlam₀_nonneg, hlam₀_slack, hz_eq⟩ :=
    P.exists_inner_subgradient_kkt_of_isLocalMinOn_contDiffAt_hasLICQ hy₀_feas hmin hConv hCont hh
      (fun j ↦ (hg j).neg) hlicqP
  refine ⟨z, hz, lam₀, fun i ↦ -μ₀ i, hlam₀_nonneg, fun j ↦ ?_, ?_⟩
  · have h := hlam₀_slack j
    change lam₀ j * (-g j y₀) = 0 at h
    linarith
  · rw [hz_eq]
    have hneg_sum : ∑ j, lam₀ j • ∇ (fun y ↦ -g j y) y₀ = -(∑ j, lam₀ j • ∇ (g j) y₀) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrad_neg j, smul_neg]
    have hneg_eq : ∑ i, (-μ₀ i) • ∇ (h i) y₀ = -(∑ i, μ₀ i • ∇ (h i) y₀) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_smul]
    simp only [P] at hneg_sum ⊢
    rw [hneg_sum, hneg_eq]
    abel

end ConcaveMaxKKT

section SubdifferentialInequalities

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Concave subdifferential inequality: if `z ∈ ∂(-v)(y₀)`, then
`v y ≤ v y₀ - ⟪z, y - y₀⟫_ℝ` for every `y : E`. -/
theorem le_sub_inner_of_mem_subdifferential_neg {v : E → ℝ} {y₀ z : E}
    (hz : z ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (-v y : EReal)) y₀) :
    ∀ y, v y ≤ v y₀ - ⟪z, y - y₀⟫_ℝ := by
  intro y
  have hz' : z ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ ((-v w : ℝ) : EReal)) y₀ := by
    simpa only [EReal.coe_neg] using hz
  have h := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) (fun y ↦ -v y)).1 hz' y
  rw [innerₗ_apply_apply, real_inner_comm] at h
  linarith

/-- Strictly concave subdifferential inequality: if `v` is strictly concave on `Set.univ` and
`z ∈ ∂(-v)(y₀)`, then `v y < v y₀ - ⟪z, y - y₀⟫_ℝ` for every `y ≠ y₀`. -/
theorem lt_sub_inner_of_strictConcaveOn_mem_subdifferential_neg {v : E → ℝ}
    (hv : StrictConcaveOn ℝ Set.univ v) {y₀ z : E}
    (hz : z ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (-v y : EReal)) y₀)
    {y : E} (hy : y ≠ y₀) :
    v y < v y₀ - ⟪z, y - y₀⟫_ℝ := by
  have hle := le_sub_inner_of_mem_subdifferential_neg hz y
  by_contra hnot
  have heq : v y = v y₀ - ⟪z, y - y₀⟫_ℝ := le_antisymm hle (not_lt.1 hnot)
  have hz' : z ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ ((-v w : ℝ) : EReal)) y₀ := by
    simpa only [EReal.coe_neg] using hz
  have hzy : z ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ ((-v w : ℝ) : EReal)) y := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ E) (fun w ↦ -v w)]
    intro w
    have hw := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) (fun w ↦ -v w)).1 hz' w
    rw [innerₗ_apply_apply, real_inner_comm] at hw ⊢
    have hsplit : ⟪z, w - y₀⟫_ℝ = ⟪z, y - y₀⟫_ℝ + ⟪z, w - y⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    linarith
  exact hy ((hv.neg.eq_of_mem_subdifferential (innerₗ E) (mem_univ y₀) (mem_univ y) hz' hzy).symm)

end SubdifferentialInequalities

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]
private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]
private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma gradient_coord (i : Fin 2) (x : R2) :
    ∇ (fun y : R2 ↦ y i) x = (InnerProductSpace.toDual ℝ R2).symm (proj2 i) := by
  have hf : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i := (proj2 i).hasFDerivAt.fderiv
  rw [gradient, hf]

private lemma gradient_neg_coord (i : Fin 2) (x : R2) :
    ∇ (fun y : R2 ↦ -(y i)) x = -(InnerProductSpace.toDual ℝ R2).symm (proj2 i) := by
  have hf : fderiv ℝ (fun y : R2 ↦ -(y i)) x = -proj2 i :=
    (proj2 i).hasFDerivAt.fun_neg.fderiv
  rw [gradient, hf, map_neg]

private lemma toDual_symm_proj2_apply (i j : Fin 2) :
    ((InnerProductSpace.toDual ℝ R2).symm (proj2 i)) j = if i = j then 1 else 0 := by
  let ej : R2 := WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin 2 → ℝ)
  have h : (InnerProductSpace.toDual ℝ R2) ((InnerProductSpace.toDual ℝ R2).symm (proj2 i)) ej =
      ⟪(InnerProductSpace.toDual ℝ R2).symm (proj2 i), ej⟫_ℝ :=
    InnerProductSpace.toDual_apply_apply
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  have hlhs : ⟪(InnerProductSpace.toDual ℝ R2).symm (proj2 i), ej⟫_ℝ =
      ((InnerProductSpace.toDual ℝ R2).symm (proj2 i)) j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hkj; simp [ej, hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hrhs : proj2 i ej = if i = j then 1 else 0 := by
    change (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i = _; simp [Pi.single_apply]
  rw [hlhs, hrhs] at h
  exact h.symm

/-- Concrete nonsmooth witness on `EuclideanSpace ℝ (Fin 2)`: maximizing the nonsmooth concave
objective `v(y) = -|y₀| - y₁` subject to `y₁ = 0` and `-y₀ ≤ 0` at `y = (0, 0)` simultaneously
satisfies all hypotheses of `exists_inner_subgradient_kkt_max_of_isMaxOn_contDiffAt` and exhibits
an explicit subgradient KKT multiplier pair. -/
theorem exists_nonsmooth_concave_kkt_fin2 :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (y₀ z : EuclideanSpace ℝ (Fin 2)) (μ lam : Fin 1 → ℝ),
      ConcaveOn ℝ Set.univ v ∧ ¬ DifferentiableAt ℝ v y₀ ∧
      ((∀ i, h i y₀ = 0) ∧ (∀ j, g j y₀ ≤ 0)) ∧
      IsMaxOn v {y | (∀ i, h i y = 0) ∧ (∀ j, g j y ≤ 0)} y₀ ∧
      (∀ i, ContDiffAt ℝ 1 (h i) y₀) ∧ (∀ j, ContDiffAt ℝ 1 (g j) y₀) ∧
      LinearIndependent ℝ (Sum.elim (fun i ↦ ∇ (h i) y₀)
        (fun j : {j : Fin 1 // g j y₀ = 0} ↦ ∇ (g j.1) y₀)) ∧
      z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (-v y : EReal)) y₀ ∧
      (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * g j y₀ = 0) ∧
      z + (∑ j, μ j • ∇ (g j) y₀) + (∑ i, lam i • ∇ (h i) y₀) = 0 := by
  let v : R2 → ℝ := fun y ↦ -|y 0| - y 1
  let g : Fin 1 → R2 → ℝ := fun _ y ↦ -y 0
  let h : Fin 1 → R2 → ℝ := fun _ y ↦ y 1
  let y₀ : R2 := 0
  have hv_conc : ConcaveOn ℝ Set.univ v := by
    have h1 : ConvexOn ℝ Set.univ (fun y : R2 ↦ |y 0|) :=
      convexOn_univ_norm.comp_linearMap (proj2 0).toLinearMap
    have h2 : ConvexOn ℝ Set.univ (fun y : R2 ↦ y 1) := (proj2 1).toLinearMap.convexOn convex_univ
    have hv_eq : v = -(fun y : R2 ↦ |y 0| + y 1) := by
      ext y; simp [v]; ring
    rw [hv_eq]
    exact (h1.add h2).neg
  have hv_ndiff : ¬ DifferentiableAt ℝ v y₀ := by
    intro hdiff
    have hline : HasDerivAt (fun t : ℝ ↦ y₀ + t • e0) e0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add y₀
    have h1d : HasDerivAt (fun t : ℝ ↦ v (y₀ + t • e0)) (fderiv ℝ v y₀ e0) 0 := by
      have hfd : HasFDerivAt v (fderiv ℝ v y₀) (y₀ + (0 : ℝ) • e0) := by
        simpa using hdiff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hline
    have hval : (fun t : ℝ ↦ v (y₀ + t • e0)) = fun t : ℝ ↦ -|t| := by
      ext t; simp [v, y₀, e0]
    rw [hval] at h1d
    have h1d_abs : HasDerivAt (fun t : ℝ ↦ |t|) (-(fderiv ℝ v y₀ e0)) 0 := by
      simpa only [neg_neg] using h1d.fun_neg
    exact not_differentiableAt_abs_zero ⟨_, h1d_abs⟩
  have hy₀_feas : (∀ i, h i y₀ = 0) ∧ (∀ j, g j y₀ ≤ 0) :=
    ⟨fun _ ↦ by simp [h, y₀], fun _ ↦ by simp [g, y₀]⟩
  have hmax : IsMaxOn v {y | (∀ i, h i y = 0) ∧ (∀ j, g j y ≤ 0)} y₀ := by
    intro y hy
    have hy1 : y 1 = 0 := hy.1 0
    change -|y 0| - y 1 ≤ -|y₀ 0| - y₀ 1
    rw [hy1]
    simp only [y₀, PiLp.zero_apply, abs_zero, neg_zero, sub_zero, neg_nonpos]
    exact abs_nonneg _
  have hh_c1 : ∀ i, ContDiffAt ℝ 1 (h i) y₀ := fun _ ↦ (proj2 1).contDiff.contDiffAt
  have hg_c1 : ∀ j, ContDiffAt ℝ 1 (g j) y₀ := fun _ ↦ (-proj2 0).contDiff.contDiffAt
  have hlicq : LinearIndependent ℝ (Sum.elim (fun i ↦ ∇ (h i) y₀)
      (fun j : {j : Fin 1 // g j y₀ = 0} ↦ ∇ (g j.1) y₀)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum k
    rw [Fintype.sum_sum_type] at hsum
    have hsum' : c (Sum.inl 0) • (InnerProductSpace.toDual ℝ R2).symm (proj2 1) +
        c (Sum.inr ⟨0, by simp [g, y₀]⟩) • (-(InnerProductSpace.toDual ℝ R2).symm (proj2 0)) =
        0 := by
      have h1_eq : (∑ a₁ : Fin 1, c (Sum.inl a₁) • ∇ (h a₁) y₀) =
          c (Sum.inl 0) • (InnerProductSpace.toDual ℝ R2).symm (proj2 1) := by
        simp [h, gradient_coord]
      have h2_eq : (∑ a₂ : {j : Fin 1 // g j y₀ = 0}, c (Sum.inr a₂) • ∇ (g a₂.1) y₀) =
          c (Sum.inr ⟨0, by simp [g, y₀]⟩) • (-(InnerProductSpace.toDual ℝ R2).symm (proj2 0)) := by
        rw [Fintype.sum_eq_single (⟨0, by simp [g, y₀]⟩ : {j : Fin 1 // g j y₀ = 0})
          (fun a ha ↦ absurd (Subtype.ext (Fin.eq_zero a.1)) ha)]
        simp [g, gradient_neg_coord]
      simpa only [Sum.elim_inl, Sum.elim_inr, h1_eq, h2_eq] using hsum
    have h0 := congr_arg (fun u : R2 ↦ u 0) hsum'
    have h1 := congr_arg (fun u : R2 ↦ u 1) hsum'
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul,
      toDual_symm_proj2_apply] at h0 h1
    norm_num at h0 h1
    rcases k with i | j
    · fin_cases i; exact h1
    · rcases j with ⟨j, hj⟩; have hj0 : j = 0 := Fin.eq_zero j; subst hj0; exact h0
  obtain ⟨z, hz, μ, lam, hμ_nonneg, hμ_slack, hkkt⟩ :=
    exists_inner_subgradient_kkt_max_of_isMaxOn_contDiffAt v hv_conc g h y₀ hy₀_feas hmax
      hh_c1 hg_c1 hlicq
  exact ⟨v, g, h, y₀, z, μ, lam, hv_conc, hv_ndiff, hy₀_feas, hmax, hh_c1, hg_c1, hlicq,
    hz, hμ_nonneg, hμ_slack, hkkt⟩

end Witnesses

end Optimization
