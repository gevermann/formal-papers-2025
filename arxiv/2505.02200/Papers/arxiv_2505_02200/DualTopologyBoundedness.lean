module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "Automatic boundedness of
   some operators between ordered and topological vector spaces", arXiv:2505.02200,
   https://arxiv.org/abs/2505.02200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02200.AutomaticBoundedness

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Order-to-Topology Continuous Operators into Banach Spaces with Dual Topologies

Formalization of Proposition 2.15 and Corollaries 1 and 2 to Proposition 2.15
from Emelyanov (`arXiv:2505.02200`, Section 2), together with a counterexample showing that the
positive cone of the normal ordered Banach space `X` must be closed in Proposition 2.15 and its
Corollary 1:

- Every order-to-topology continuous linear operator from a normal ordered Banach space `X` with
  a closed cone into a Banach space `(Y, τ)` equipped with a dual topology is order-to-norm
  bounded (`isOrderToTopBounded_of_isOrderToTopContinuous_of_dualTopology`), with explicit
  specializations to the weak topology `σ(Y, Y*)` (`WeakSpace ℝ Y`) and the weak-* topology
  `σ(E*, E)` (`WeakDual ℝ E`).
- Every order-to-topology continuous linear operator from an ordered Banach space `X` with a
  closed generating normal cone into a Banach space `(Y, τ)` equipped with a dual topology is
  norm-bounded and continuous (`exists_norm_apply_le_of_isOrderToTopContinuous_of_dualTopology`,
  `continuous_of_isOrderToTopContinuous_of_dualTopology`).
- Explicit counterexample (`exists_normal_obs_isOrderToTopContinuous_not_isOrderToTopBounded`): on
  `lp (fun _ : ℕ ↦ ℝ) 1` ordered by the non-closed normal cone `{0} ∪ {x | ∀ n, 0 < x n}`, there
  exists an `ℝ`-linear functional `T : X →ₗ[ℝ] ℝ` that is order-to-topology continuous (and hence
  also order-to-weak continuous into `WeakSpace ℝ ℝ`), yet fails to be order-to-norm bounded.

## Main declarations

- `isOrderToTopBounded_of_isOrderToTopContinuous_of_dualTopology`
- `isOrderToTopBounded_of_isOrderToWeakContinuous`,
  `isOrderToTopBounded_of_isOrderToWeakStarContinuous`
- `exists_norm_apply_le_of_isOrderToTopContinuous_of_dualTopology`,
  `continuous_of_isOrderToTopContinuous_of_dualTopology`
- `exists_normal_obs_isOrderToTopContinuous_not_isOrderToTopBounded`

## Source correspondence

- Proposition 2.15 (`\label{last}`, `autho-cont-in-OBS-arXiv-11-03-2026.tex`, lines 336–351):
  repaired with closedness of `{x : X | 0 ≤ x}`.
- Corollary 1 to Proposition 2.15 (`\label{cor 1 to last}`, lines 353–355): repaired with
  closedness of `{x : X | 0 ≤ x}`.
- Corollary 2 to Proposition 2.15 (`\label{cor 2 to last}`, lines 360–362): holds as stated
  (since closedness of the generating normal cone is assumed).

## Formalization Notes

- In Proposition 2.15 and Corollary 1, the source omits
  closedness of the positive cone `X_+` when invoking Aliprantis–Tourky Theorem 2.23 (`y_n ↓ 0`).
  Both statements require `IsClosed {x : X | 0 ≤ x}`, as witnessed by
  `exists_normal_obs_isOrderToTopContinuous_not_isOrderToTopBounded`.
-/

public section

namespace Papers.arxiv_2505_02200

open Bornology Filter Metric Set Topology

/-! ### Order-to-Topology Continuity into Banach Spaces with Dual Topologies -/

section PropositionLast

universe u v

private lemma exists_orderTendsto_zero_unbounded_of_not_isOrderToTopBounded
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hnorm : IsNormalCone X)
    {T : X →ₗ[ℝ] Y} (hnot : ¬ IsOrderToTopBounded T) :
    ∃ y : ℕ → X, OrderTendsto y 0 ∧ ∀ n : ℕ, ((n : ℝ) + 1) ≤ ‖T (y n) - T (y (n + 1))‖ := by
  rw [isOrderToTopBounded_iff_isBounded] at hnot
  push Not at hnot
  obtain ⟨a, b, hab, hnot_ab⟩ := hnot
  have hsub : T '' Icc a b ⊆ (T a +ᵥ ·) '' (T '' Icc (0 : X) (b - a)) := by
    rintro _ ⟨x, ⟨hax, hxb⟩, rfl⟩
    refine ⟨T (x - a), ⟨x - a, ⟨sub_nonneg.mpr hax, sub_le_sub_right hxb a⟩, rfl⟩, ?_⟩
    change T a + T (x - a) = T x
    rw [map_sub, add_sub_cancel]
  have hu : 0 ≤ b - a := sub_nonneg.mpr hab
  have hunb : ¬ IsBounded (T '' Icc (0 : X) (b - a)) := fun hbdd ↦
    hnot_ab ((hbdd.vadd (T a)).subset hsub)
  let u : X := b - a
  obtain ⟨M, _, hXnorm⟩ := hnorm
  have hMu : ∀ x ∈ Icc (0 : X) u, ‖x‖ ≤ M * ‖u‖ := fun x hx ↦ hXnorm x u hx.1 hx.2
  have hex : ∀ n : ℕ, ∃ x ∈ Icc (0 : X) u, ((n : ℝ) + 1) * (2 : ℝ) ^ n ≤ ‖T x‖ := fun n ↦ by
    by_contra! hall
    apply hunb
    rw [isBounded_iff_forall_norm_le]
    refine ⟨((n : ℝ) + 1) * (2 : ℝ) ^ n, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hall x hx).le
  choose w hw_mem hw_norm using hex
  let term : ℕ → X := fun n ↦ ((1 / 2 : ℝ) ^ n) • w n
  have hhalf_nonneg : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := fun n ↦ pow_nonneg (by norm_num) n
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦
    smul_nonneg (hhalf_nonneg n) (hw_mem n).1
  have hterm_norm : ∀ n : ℕ, ‖term n‖ ≤ (M * ‖u‖) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hhalf_nonneg n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hMu (w n) (hw_mem n)) (hhalf_nonneg n)
  have hgeom : Summable (fun n : ℕ ↦ (M * ‖u‖) * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left (M * ‖u‖)
  have hsummable : Summable term := Summable.of_norm_bounded hgeom hterm_norm
  let y : ℕ → X := fun n ↦ ∑' k : ℕ, term (n + k)
  have hsummable_shift : ∀ n : ℕ, Summable (fun k : ℕ ↦ term (n + k)) := fun n ↦
    hsummable.comp_injective (add_right_injective n)
  have hy_nonneg : ∀ n : ℕ, 0 ≤ y n := fun n ↦
    hclosed.mem_of_tendsto (hsummable_shift n).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg (n + k))
  have hy_step : ∀ n : ℕ, y n - y (n + 1) = term n := fun n ↦ by
    have hsplit := (hsummable_shift n).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, add_zero] at hsplit
    have hshift : (∑' k : ℕ, term (n + (k + 1))) = y (n + 1) := by
      dsimp only [y]
      refine tsum_congr fun k ↦ ?_
      ring_nf
    rw [hshift] at hsplit
    exact sub_eq_of_eq_add hsplit.symm
  have hy_anti : Antitone y := antitone_nat_of_succ_le fun n ↦ by
    have hdiff : 0 ≤ y n - y (n + 1) := by rw [hy_step n]; exact hterm_nonneg n
    exact sub_nonneg.mp hdiff
  have hy_le_u : ∀ n : ℕ, y n ≤ ((2 : ℝ) * (1 / 2 : ℝ) ^ n) • u := fun n ↦ by
    have hlim_seq : Tendsto (fun N : ℕ ↦
        ((∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + k)) • u) -
          ∑ k ∈ Finset.range N, term (n + k))
        atTop (𝓝 (((2 : ℝ) * (1 / 2 : ℝ) ^ n) • u - y n)) := by
      have hgeom_n : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (n + k)) ((2 : ℝ) * (1 / 2 : ℝ) ^ n) := by
        have h1 : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (n + k)) =
            (fun k : ℕ ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k) := by
          ext k; rw [pow_add]
        rw [h1]
        convert hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ n) using 1
        ring
      exact (hgeom_n.tendsto_sum_nat.smul_const u).sub (hsummable_shift n).hasSum.tendsto_sum_nat
    have hmem : ∀ N : ℕ,
        ((∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + k)) • u) -
          ∑ k ∈ Finset.range N, term (n + k) ∈ {z : X | 0 ≤ z} := fun N ↦ by
      change 0 ≤ _
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      dsimp only [term]
      rw [← smul_sub]
      exact smul_nonneg (hhalf_nonneg (n + k)) (sub_nonneg.mpr (hw_mem (n + k)).2)
    exact sub_nonneg.mp (hclosed.mem_of_tendsto hlim_seq (Eventually.of_forall hmem))
  have hy_glb : IsGLB (Set.range y) 0 := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact hy_nonneg n, fun z hz ↦ ?_⟩
    have hlim_z : Tendsto (fun n : ℕ ↦ ((2 : ℝ) * (1 / 2 : ℝ) ^ n) • u - z) atTop (𝓝 (-z)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) * (1 / 2 : ℝ) ^ n) • u) atTop (𝓝 0) := by
        have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 : ℝ)
        simpa using hpow.smul_const u
      simpa [sub_eq_add_neg] using h0.sub tendsto_const_nhds
    have hmem_z : ∀ n : ℕ, ((2 : ℝ) * (1 / 2 : ℝ) ^ n) • u - z ∈ {w : X | 0 ≤ w} := fun n ↦ by
      change 0 ≤ _
      exact sub_nonneg.mpr ((hz ⟨n, rfl⟩).trans (hy_le_u n))
    exact neg_nonneg.mp (hclosed.mem_of_tendsto hlim_z (Eventually.of_forall hmem_z))
  have hy_ord : OrderTendsto y 0 :=
    OrderTendsto.of_net ⟨hy_anti, hy_glb⟩ fun n ↦ ⟨n, fun m hm ↦ by
      rw [sub_zero]
      exact ⟨(neg_nonpos.mpr (hy_nonneg n)).trans (hy_nonneg m), hy_anti hm⟩⟩
  refine ⟨y, hy_ord, fun n ↦ ?_⟩
  rw [← map_sub, hy_step n]
  dsimp only [term]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hhalf_nonneg n), one_div, inv_pow]
  exact (le_inv_mul_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hw_norm n)

/-- Every `oτ`-continuous `ℝ`-linear operator from a normal ordered Banach space `X` with a
closed positive cone into a normed (in particular, Banach) space `(Y, τ)` whose topology `τ`
makes every norm-continuous linear functional `φ : StrongDual ℝ Y` continuous (in particular, any
topology compatible with the duality `⟨Y, Y*⟩`) is order-to-norm bounded. -/
theorem isOrderToTopBounded_of_isOrderToTopContinuous_of_dualTopology
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (τ : TopologicalSpace Y)
    (hdual : ∀ φ : @StrongDual ℝ _ _ Y UniformSpace.toTopologicalSpace _ _,
      @Continuous Y ℝ τ _ φ)
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hnorm : IsNormalCone X)
    {T : X →ₗ[ℝ] Y}
    (hT : @IsOrderToTopContinuous X Y _ _ _ _ _ τ T) :
    @IsOrderToTopBounded X Y _ _ _ _ _ UniformSpace.toTopologicalSpace T := by
  by_contra hnot
  obtain ⟨y, hy_ord, hy_diff⟩ :=
    exists_orderTendsto_zero_unbounded_of_not_isOrderToTopBounded hclosed hnorm hnot
  have hTy_tau : @Tendsto ℕ Y (fun n ↦ T (y n)) atTop (@nhds Y τ 0) :=
    @IsOrderToTopContinuous.tendsto X Y ℕ _ _ _ _ _ _ τ _ _ _ T hT y hy_ord
  have hTy_eval_bdd :
      ∀ φ : @StrongDual ℝ _ _ Y UniformSpace.toTopologicalSpace _ _,
        ∃ C : ℝ, ∀ n : ℕ, ‖NormedSpace.inclusionInDoubleDual ℝ Y (T (y n)) φ‖ ≤ C := fun φ ↦ by
    have hphi : Tendsto (fun n ↦ φ (T (y n))) atTop (𝓝 (φ 0)) :=
      ((hdual φ).tendsto 0).comp hTy_tau
    rw [map_zero] at hphi
    obtain ⟨R, hR⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp (hphi.isVonNBounded_range ℝ)
    exact ⟨max R 0, fun n ↦ (hR _ ⟨n, rfl⟩).trans (le_max_left R 0)⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hTy_eval_bdd
  have hTy_norm : ∀ n : ℕ, ‖T (y n)‖ ≤ C' := fun n ↦ by
    rw [← (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).norm_map (T (y n))]
    exact hC' n
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max C' 0)
  have htri : ‖T (y N) - T (y (N + 1))‖ ≤ 2 * max C' 0 := by
    calc ‖T (y N) - T (y (N + 1))‖ ≤ ‖T (y N)‖ + ‖T (y (N + 1))‖ := norm_sub_le _ _
      _ ≤ C' + C' := add_le_add (hTy_norm N) (hTy_norm (N + 1))
      _ ≤ max C' 0 + max C' 0 := add_le_add (le_max_left C' 0) (le_max_left C' 0)
      _ = 2 * max C' 0 := by ring
  linarith [hy_diff N]

/-- Specialization to the weak topology `σ(Y, Y*)`: every order-to-weak continuous `ℝ`-linear
operator from a normal ordered Banach space `X` with a closed positive cone into a normed (in
particular, Banach) space `Y` is order-to-norm bounded. -/
theorem isOrderToTopBounded_of_isOrderToWeakContinuous
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hnorm : IsNormalCone X)
    {T : X →ₗ[ℝ] Y}
    (hT : IsOrderToTopContinuous ((toWeakSpace ℝ Y).toLinearMap.comp T)) :
    IsOrderToTopBounded T := by
  have hdual : ∀ φ : @StrongDual ℝ _ _ Y UniformSpace.toTopologicalSpace _ _,
      @Continuous Y ℝ (TopologicalSpace.induced (toWeakSpace ℝ Y) inferInstance) _ φ := fun φ ↦ by
    let ψ : WeakSpace ℝ Y →L[ℝ] ℝ :=
      { toLinearMap := φ.toLinearMap.comp (toWeakSpace ℝ Y).symm.toLinearMap
        cont := by
          have h1 : (fun w : WeakSpace ℝ Y ↦ φ ((toWeakSpace ℝ Y).symm w)) =
              (fun f : WeakDual ℝ (StrongDual ℝ Y) ↦ f φ) ∘
                NormedSpace.inclusionInDoubleDualWeak ℝ Y := by
            ext w
            simp [NormedSpace.inclusionInDoubleDualWeak_apply]
          change Continuous fun w : WeakSpace ℝ Y ↦ φ ((toWeakSpace ℝ Y).symm w)
          rw [h1]
          exact (WeakDual.eval_continuous φ).comp
            (NormedSpace.inclusionInDoubleDualWeak ℝ Y).continuous }
    have hcomp : (φ : Y → ℝ) = fun y : Y ↦ ψ (toWeakSpace ℝ Y y) := by
      ext y
      simp [ψ]
    rw [hcomp]
    exact @Continuous.comp Y (WeakSpace ℝ Y) ℝ
      (TopologicalSpace.induced (toWeakSpace ℝ Y) inferInstance) _ _ (toWeakSpace ℝ Y) ψ
      ψ.continuous (@continuous_induced_dom Y (WeakSpace ℝ Y) (toWeakSpace ℝ Y) inferInstance)
  have hT_tau : @IsOrderToTopContinuous X Y _ _ _ _ _
      (TopologicalSpace.induced (toWeakSpace ℝ Y) inferInstance) T := by
    refine (@isOrderToTopContinuous_iff X Y _ _ _ _ _
      (TopologicalSpace.induced (toWeakSpace ℝ Y) inferInstance) T).mpr fun {A} _ _ _ x hx ↦ ?_
    rw [nhds_induced, Filter.tendsto_comap_iff]
    simpa only [Function.comp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_zero]
      using (isOrderToTopContinuous_iff.mp hT) x hx
  exact isOrderToTopBounded_of_isOrderToTopContinuous_of_dualTopology _ hdual hclosed hnorm hT_tau

/-- Specialization to the weak-* topology `σ(E*, E)`: every order-to-weak-* continuous `ℝ`-linear
operator from a normal ordered Banach space `X` with a closed positive cone into a dual Banach
space `StrongDual ℝ E` (with `E` Banach) is order-to-norm bounded. -/
theorem isOrderToTopBounded_of_isOrderToWeakStarContinuous
    {X : Type u} {E : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hnorm : IsNormalCone X)
    {T : X →ₗ[ℝ] StrongDual ℝ E}
    (hT : IsOrderToTopContinuous (StrongDual.toWeakDual.toLinearMap.comp T)) :
    IsOrderToTopBounded T := by
  by_contra hnot
  obtain ⟨y, hy_ord, hy_diff⟩ :=
    exists_orderTendsto_zero_unbounded_of_not_isOrderToTopBounded hclosed hnorm hnot
  have hTy_wstar : Tendsto (fun n ↦ StrongDual.toWeakDual (T (y n))) atTop (𝓝 0) :=
    hT.tendsto hy_ord
  have hTy_vb : IsVonNBounded ℝ (Set.range (fun n ↦ StrongDual.toWeakDual (T (y n)))) :=
    hTy_wstar.isVonNBounded_range ℝ
  have hTy_bdd_w : IsBounded (Set.range (fun n ↦ StrongDual.toWeakDual (T (y n)))) :=
    (WeakDual.isBounded_iff_isVonNBounded (𝕜 := ℝ) (E := E)).mpr hTy_vb
  have hTy_bdd : IsBounded (Set.range (fun n ↦ T (y n))) := by
    have hpre : Set.range (fun n ↦ T (y n)) ⊆
        StrongDual.toWeakDual ⁻¹' Set.range (fun n ↦ StrongDual.toWeakDual (T (y n))) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    exact ((WeakDual.isBounded_toWeakDual_preimage_iff_isBounded (𝕜 := ℝ) (E := E)).mpr
      hTy_bdd_w).subset hpre
  obtain ⟨C', hC'⟩ := isBounded_iff_forall_norm_le.mp hTy_bdd
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max C' 0)
  have htri : ‖T (y N) - T (y (N + 1))‖ ≤ 2 * max C' 0 := by
    calc ‖T (y N) - T (y (N + 1))‖ ≤ ‖T (y N)‖ + ‖T (y (N + 1))‖ := norm_sub_le _ _
      _ ≤ C' + C' := add_le_add (hC' _ ⟨N, rfl⟩) (hC' _ ⟨N + 1, rfl⟩)
      _ ≤ max C' 0 + max C' 0 := add_le_add (le_max_left C' 0) (le_max_left C' 0)
      _ = 2 * max C' 0 := by ring
  linarith [hy_diff N]

/-- Every `oτ`-continuous `ℝ`-linear operator from an ordered Banach space `X` with a closed
generating normal cone into a normed (in particular, Banach) space `(Y, τ)` equipped with a dual
topology is norm-bounded. -/
theorem exists_norm_apply_le_of_isOrderToTopContinuous_of_dualTopology
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (τ : TopologicalSpace Y)
    (hdual : ∀ φ : @StrongDual ℝ _ _ Y UniformSpace.toTopologicalSpace _ _,
      @Continuous Y ℝ τ _ φ)
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone X)
    {T : X →ₗ[ℝ] Y}
    (hT : @IsOrderToTopContinuous X Y _ _ _ _ _ τ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖T x‖ ≤ C * ‖x‖ :=
  exists_norm_apply_le_of_isOrderToTopBounded hclosed hgen
    (isOrderToTopBounded_of_isOrderToTopContinuous_of_dualTopology τ hdual hclosed hnorm hT)

/-- Every `oτ`-continuous `ℝ`-linear operator from an ordered Banach space `X` with a closed
generating normal cone into a normed (in particular, Banach) space `(Y, τ)` equipped with a dual
topology is norm-continuous. -/
theorem continuous_of_isOrderToTopContinuous_of_dualTopology
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (τ : TopologicalSpace Y)
    (hdual : ∀ φ : @StrongDual ℝ _ _ Y UniformSpace.toTopologicalSpace _ _,
      @Continuous Y ℝ τ _ φ)
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone X)
    {T : X →ₗ[ℝ] Y}
    (hT : @IsOrderToTopContinuous X Y _ _ _ _ _ τ T) :
    @Continuous X Y _ UniformSpace.toTopologicalSpace T :=
  continuous_of_isOrderToTopBounded hclosed hgen
    (isOrderToTopBounded_of_isOrderToTopContinuous_of_dualTopology τ hdual hclosed hnorm hT)

end PropositionLast

/-! ### Counterexample for Unclosed Normal Cones -/

section UnclosedConeCounterexample

/-- Counterexample showing that closedness of the positive cone `X_+` cannot be omitted in
Proposition 2.15 or Corollary 1: on the Banach space
`X = lp (fun _ : ℕ ↦ ℝ) 1` ordered by the non-closed normal cone `{0} ∪ {x : X | ∀ n, 0 < x n}`,
there exists an `ℝ`-linear functional `T : X →ₗ[ℝ] ℝ` into the Banach space `ℝ` that is both
order-to-norm continuous and order-to-weak continuous (into `WeakSpace ℝ ℝ`), yet fails to be
order-to-norm bounded. -/
theorem exists_normal_obs_isOrderToTopContinuous_not_isOrderToTopBounded :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : PartialOrder X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X)
      (T : X →ₗ[ℝ] ℝ),
      IsNormalCone X ∧ ¬ IsClosed {x : X | 0 ≤ x} ∧
        IsOrderToTopContinuous T ∧
        IsOrderToTopContinuous ((toWeakSpace ℝ ℝ).toLinearMap.comp T) ∧
        ¬ IsOrderToTopBounded T := by
  classical
  let X := lp (fun _ : ℕ ↦ ℝ) 1
  let K : Set X := {0} ∪ {x : X | ∀ n : ℕ, 0 < x n}
  have hK0 : (0 : X) ∈ K := Or.inl rfl
  have hK_add : ∀ {x y : X}, x ∈ K → y ∈ K → x + y ∈ K := by
    intro x y hx hy
    rcases hx with rfl | hx
    · simpa using hy
    · rcases hy with rfl | hy
      · rw [add_zero]
        exact Or.inr hx
      · exact Or.inr fun n ↦ add_pos (hx n) (hy n)
  have hK_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ {x : X}, x ∈ K → r • x ∈ K := by
    intro r hr x hx
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp [hK0]
    · rcases hx with rfl | hx
      · simp [hK0]
      · exact Or.inr fun n ↦ mul_pos hrpos (hx n)
  have hK_pointed : ∀ {x : X}, x ∈ K → -x ∈ K → x = 0 := by
    intro x hx hnx
    rcases hx with rfl | hx
    · rfl
    · rcases hnx with h0 | hnx
      · exact neg_eq_zero.mp h0
      · exfalso
        have h1 : 0 < x 0 := hx 0
        have h2 : 0 < (-x) 0 := hnx 0
        rw [lp.coeFn_neg, Pi.neg_apply] at h2
        linarith
  let instPO : PartialOrder X :=
    { le := fun x y ↦ y - x ∈ K
      le_refl := fun x ↦ by simpa using hK0
      le_trans := fun x y z hxy hyz ↦ by
        have heq : z - x = (z - y) + (y - x) := by abel
        rw [heq]
        exact hK_add hyz hxy
      le_antisymm := fun x y hxy hyx ↦ by
        have hneg : -(y - x) = x - y := neg_sub y x
        have hzero : y - x = 0 := hK_pointed hxy (hneg.symm ▸ hyx)
        exact (sub_eq_zero.mp hzero).symm }
  let instOAM : IsOrderedAddMonoid X :=
    { add_le_add_left := fun a b hab c ↦ by
        change b - a ∈ K at hab
        change (b + c) - (a + c) ∈ K
        simpa [add_sub_add_right_eq_sub] using hab }
  let instPSM : PosSMulMono ℝ X :=
    { smul_le_smul_of_nonneg_left := fun r hr a b hab ↦ by
        change r • b - r • a ∈ K
        rw [← smul_sub]
        exact hK_smul hr hab }
  have hnormal : IsNormalCone X := by
    refine ⟨1, zero_lt_one, fun x y hx0 hxy ↦ ?_⟩
    rw [one_mul]
    have hx_nonneg : ∀ n : ℕ, 0 ≤ x n := fun n ↦ by
      have hxK : x ∈ K := by
        change x - 0 ∈ K at hx0
        rwa [sub_zero] at hx0
      rcases hxK with rfl | hxpos
      · simp
      · exact (hxpos n).le
    have hxy_le : ∀ n : ℕ, x n ≤ y n := fun n ↦ by
      have hdiffK : y - x ∈ K := hxy
      rcases hdiffK with h0 | hdiffpos
      · have heq : y = x := sub_eq_zero.mp h0
        rw [heq]
      · exact sub_nonneg.mp (hdiffpos n).le
    have hp : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hx_nonneg n),
        abs_of_nonneg ((hx_nonneg n).trans (hxy_le n))]
      exact hxy_le n
    · simpa only [ENNReal.toReal_one, Real.rpow_one] using (lp.hasSum_norm hp x).summable
    · simpa only [ENNReal.toReal_one, Real.rpow_one] using (lp.hasSum_norm hp y).summable
  have hnot_closed : ¬ IsClosed {x : X | 0 ≤ x} := by
    intro hcl
    let e0 : X := lp.single 1 0 (1 : ℝ)
    have hmem_u : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 1 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
      exact summable_geometric_two
    let u : X := ⟨fun n : ℕ ↦ (1 / 2 : ℝ) ^ n, hmem_u⟩
    let seq : ℕ → X := fun k ↦ e0 + ((1 / 2 : ℝ) ^ k) • u
    have hseq_mem : ∀ k : ℕ, seq k ∈ {x : X | 0 ≤ x} := fun k ↦ by
      change seq k - 0 ∈ K
      rw [sub_zero]
      refine Or.inr fun n ↦ ?_
      dsimp only [seq]
      rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have he0_n : 0 ≤ e0 n := by
        by_cases hn : n = 0
        · subst hn
          dsimp only [e0]
          rw [lp.single_apply, Pi.single_eq_same]
          norm_num
        · dsimp only [e0]
          rw [lp.single_apply, Pi.single_eq_of_ne hn]
      have hu_n : 0 < (1 / 2 : ℝ) ^ k * u n :=
        mul_pos (pow_pos (by norm_num) k) (pow_pos (by norm_num) n)
      linarith
    have hseq_tendsto : Tendsto seq atTop (𝓝 e0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • u) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).smul_const u
      simpa [seq] using tendsto_const_nhds.add h0
    have he0_mem : e0 ∈ {x : X | 0 ≤ x} :=
      hcl.mem_of_tendsto hseq_tendsto (Eventually.of_forall hseq_mem)
    have he0K : e0 ∈ K := by
      change e0 - 0 ∈ K at he0_mem
      rwa [sub_zero] at he0_mem
    rcases he0K with h0 | hpos
    · have hval : e0 0 = (0 : X) 0 := congr_arg (fun z : X ↦ z 0) h0
      dsimp only [e0] at hval
      rw [lp.single_apply, Pi.single_eq_same, lp.coeFn_zero, Pi.zero_apply] at hval
      norm_num at hval
    · have hval := hpos 1
      dsimp only [e0] at hval
      rw [lp.single_apply, Pi.single_eq_of_ne one_ne_zero] at hval
      linarith
  have hzero_mem_glb : ∀ {S : Set X}, S.Nonempty → IsGLB S 0 → (0 : X) ∈ S := by
    intro S _ hglb
    by_contra h0not
    let w : X := -lp.single 1 0 (1 : ℝ)
    have hw_lb : w ∈ lowerBounds S := by
      intro s hs
      have hs0 : (0 : X) ≤ s := hglb.1 hs
      have hsK : s ∈ K := by
        change s - 0 ∈ K at hs0
        rwa [sub_zero] at hs0
      have hsne : s ≠ 0 := fun h ↦ h0not (h ▸ hs)
      rcases hsK with rfl | hspos
      · exact absurd rfl hsne
      · change s - w ∈ K
        refine Or.inr fun n ↦ ?_
        dsimp only [w]
        rw [sub_neg_eq_add, lp.coeFn_add, Pi.add_apply]
        by_cases hn : n = 0
        · subst hn
          rw [lp.single_apply, Pi.single_eq_same]
          linarith [hspos 0]
        · rw [lp.single_apply, Pi.single_eq_of_ne hn, add_zero]
          exact hspos n
    have hw_le_0 : w ≤ (0 : X) := hglb.2 hw_lb
    have h0wK : (0 : X) - w ∈ K := hw_le_0
    dsimp only [w] at h0wK
    rw [zero_sub, neg_neg] at h0wK
    rcases h0wK with h0 | hpos
    · have hval : (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)) 0 = (0 : X) 0 :=
        congr_arg (fun z : X ↦ z 0) h0
      rw [lp.single_apply, Pi.single_eq_same, lp.coeFn_zero, Pi.zero_apply] at hval
      norm_num at hval
    · have hval := hpos 1
      rw [lp.single_apply, Pi.single_eq_of_ne one_ne_zero] at hval
      linarith
  have hmem_u : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
    exact summable_geometric_two
  let u : X := ⟨fun n : ℕ ↦ (1 / 2 : ℝ) ^ n, hmem_u⟩
  let v : ℕ → X := fun k ↦
    (1 / 2 : ℝ) • u + ((1 / 2 : ℝ) ^ (k + 2)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (1 : ℝ)
  have hv_coord : ∀ j i : ℕ, (v j) i =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i + if i = j then (1 / 2 : ℝ) ^ (j + 2) else 0 := by
    intro j i
    dsimp only [v, u]
    rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, lp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, mul_one, ↓reduceIte]
    · simp only [Pi.single_eq_of_ne hij, hij, mul_zero, ↓reduceIte]
  have hv_icc : ∀ k : ℕ, v k ∈ Icc (0 : X) u := fun k ↦ by
    constructor
    · change v k - 0 ∈ K
      rw [sub_zero]
      refine Or.inr fun n ↦ ?_
      rw [hv_coord k n]
      have h1 : 0 < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
      have h2 : 0 ≤ if n = k then (1 / 2 : ℝ) ^ (k + 2) else 0 := by split_ifs <;> positivity
      linarith
    · change u - v k ∈ K
      refine Or.inr fun n ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, hv_coord k n]
      change 0 < (1 / 2 : ℝ) ^ n - ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n +
        if n = k then (1 / 2 : ℝ) ^ (k + 2) else 0)
      by_cases hn : n = k
      · subst hn
        simp only [↓reduceIte]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
        have heq : (1 / 2 : ℝ) ^ n - ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ (n + 2)) =
            (1 / 2 : ℝ) ^ (n + 2) := by
          rw [pow_add]; ring
        linarith
      · simp only [hn, ↓reduceIte, add_zero]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
        have heq : (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]; ring
        linarith
  have hv_inj : Function.Injective v := fun m n hmn ↦ by
    by_contra hne
    have h1 : (v m) m - (v m) n = (v n) m - (v n) n := by rw [hmn]
    rw [hv_coord m m, hv_coord m n, hv_coord n m, hv_coord n n] at h1
    simp only [↓reduceIte, hne, Ne.symm hne] at h1
    have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
    have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    linarith
  have hv_linind : LinearIndepOn ℝ id (Set.range v) := by
    rw [linearIndepOn_iff]
    intro l hl hsum
    have hsupp : ∀ q ∈ l.support, q ∈ Set.range v := fun q hq ↦
      (Finsupp.mem_supported ℝ l).mp hl hq
    have hfin_eval : ∀ (m : ℕ) (s : Finset X) (g : X → X),
        (∑ q ∈ s, g q) m = ∑ q ∈ s, (g q) m := fun m s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert has]
    let F : Finset ℕ := l.support.attach.image fun q ↦ Classical.choose (hsupp q.1 q.2)
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset F
    have hsum_m : (Finsupp.linearCombination ℝ id l) m = 0 := by
      rw [hsum]; rfl
    rw [Finsupp.linearCombination_apply, Finsupp.sum, hfin_eval m] at hsum_m
    have hsum_m0 : (∑ q ∈ l.support, (l q • q) m) = 0 := by
      simpa only [id_eq] using hsum_m
    have hcoeff_sum : (∑ q ∈ l.support, l q) = 0 := by
      have hexpr : (∑ q ∈ l.support, (l q • q) m) =
          (∑ q ∈ l.support, l q) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by
        rw [Finset.sum_mul, ← Finset.sum_attach l.support (fun q ↦ (l q • q) m),
          ← Finset.sum_attach l.support (fun q ↦ l q * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m))]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hq_eq := (Classical.choose_spec (hsupp q.1 q.2)).symm
        have hne : m ≠ Classical.choose (hsupp q.1 q.2) := fun h ↦
          hm (Finset.mem_image.mpr ⟨⟨q.1, q.2⟩, Finset.mem_attach _ _, h.symm⟩)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hq_eq, hv_coord]
        simp only [hne, ↓reduceIte, add_zero]
      rw [hexpr] at hsum_m0
      have hpow_ne : ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hsum_m0).resolve_right hpow_ne
    refine Finsupp.ext fun p ↦ ?_
    by_cases hp : p ∈ l.support
    · obtain ⟨k, rfl⟩ := hsupp p hp
      have hsum_k : (Finsupp.linearCombination ℝ id l) k = 0 := by
        rw [hsum]; rfl
      rw [Finsupp.linearCombination_apply, Finsupp.sum, hfin_eval k] at hsum_k
      have hsum_k0 : (∑ q ∈ l.support, (l q • q) k) = 0 := by
        simpa only [id_eq] using hsum_k
      have hexpr_k : (∑ q ∈ l.support, (l q • q) k) =
          (∑ q ∈ l.support, l q) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) +
            l (v k) * (1 / 2 : ℝ) ^ (k + 2) := by
        have hsplit : ∀ q ∈ l.support.attach, (l q.1 • q.1) k =
            l q.1 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) +
              (if q.1 = v k then l q.1 * (1 / 2 : ℝ) ^ (k + 2) else 0) := by
          intro q _
          have hq_eq : q.1 = v (Classical.choose (hsupp q.1 q.2)) :=
            (Classical.choose_spec (hsupp q.1 q.2)).symm
          have hidx_iff : Classical.choose (hsupp q.1 q.2) = k ↔ q.1 = v k :=
            ⟨fun h ↦ hq_eq.trans (congrArg v h),
             fun h ↦ hv_inj ((Classical.choose_spec (hsupp q.1 q.2)).trans h)⟩
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hq_eq, hv_coord]
          by_cases hpk : q.1 = v k
          · have hck : Classical.choose (hsupp q.1 q.2) = k := hidx_iff.mpr hpk
            rw [hck]
            simp only [↓reduceIte, mul_add]
          · have hck : k ≠ Classical.choose (hsupp q.1 q.2) := fun h ↦ hpk (hidx_iff.mp h.symm)
            have hvk : v (Classical.choose (hsupp q.1 q.2)) ≠ v k := fun h ↦ hpk (hq_eq.trans h)
            simp only [hck, hvk, ↓reduceIte, add_zero]
        rw [← Finset.sum_attach l.support (fun q ↦ (l q • q) k),
          Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
          Finset.sum_attach l.support (fun q ↦ l q * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)),
          Finset.sum_attach l.support (fun q ↦ if q = v k then l q * (1 / 2 : ℝ) ^ (k + 2) else 0),
          ← Finset.sum_mul, Finset.sum_ite_eq' l.support (v k)]
        simp only [hp, ↓reduceIte]
      rw [hexpr_k, hcoeff_sum, zero_mul, zero_add] at hsum_k0
      have hpow_ne : (1 / 2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
      rw [Finsupp.zero_apply]
      exact (mul_eq_zero.mp hsum_k0).resolve_right hpow_ne
    · exact Finsupp.notMem_support_iff.mp hp
  let b := Module.Basis.extend hv_linind
  let T : X →ₗ[ℝ] ℝ := b.constr ℝ fun i ↦
    if h : ∃ k : ℕ, (i : X) = v k then ((Classical.choose h : ℕ) : ℝ) else 0
  have hT_vk : ∀ k : ℕ, T (v k) = k := fun k ↦ by
    have hmem : v k ∈ Set.range v := ⟨k, rfl⟩
    let idx : hv_linind.extend (Set.subset_univ _) := ⟨v k, hv_linind.subset_extend _ hmem⟩
    have hb_eq : b idx = v k := Module.Basis.extend_apply_self hv_linind idx
    have hcalc : T (b idx) =
        if h : ∃ m : ℕ, (idx : X) = v m then ((Classical.choose h : ℕ) : ℝ) else 0 :=
      Module.Basis.constr_basis b ℝ _ idx
    rw [hb_eq] at hcalc
    rw [hcalc]
    have hex : ∃ m : ℕ, (idx : X) = v m := ⟨k, rfl⟩
    rw [dite_eq_left hex]
    exact congr_arg Nat.cast (hv_inj (Classical.choose_spec hex)).symm
  have hT_cont : IsOrderToTopContinuous T := by
    refine isOrderToTopContinuous_iff.mpr fun {A} _ _ _ x hx ↦ ?_
    obtain ⟨S, hne, _, hglb, hdom⟩ := orderTendsto_iff.mp hx
    have h0S : (0 : X) ∈ S := hzero_mem_glb hne hglb
    obtain ⟨α₀, hα₀⟩ := hdom 0 h0S
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨α₀, fun α hα ↦ ?_⟩)
    have hle := hα₀ α hα
    rw [sub_zero, neg_zero] at hle
    have hx0 : x α = 0 := le_antisymm hle.2 hle.1
    dsimp only
    rw [hx0, map_zero]
  have hT_weak : IsOrderToTopContinuous ((toWeakSpace ℝ ℝ).toLinearMap.comp T) := by
    refine isOrderToTopContinuous_iff.mpr fun {A} _ _ _ x hx ↦ ?_
    have htend : Tendsto (fun α ↦ T (x α)) atTop (𝓝 0) :=
      (isOrderToTopContinuous_iff.mp hT_cont) x hx
    have hweak : Tendsto (fun α ↦ toWeakSpaceCLM ℝ ℝ (T (x α))) atTop (𝓝 (toWeakSpaceCLM ℝ ℝ 0)) :=
      ((toWeakSpaceCLM ℝ ℝ).continuous.tendsto 0).comp htend
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      toWeakSpaceCLM_eq_toWeakSpace, map_zero] using hweak
  refine ⟨X, inferInstance, inferInstance, inferInstance, instPO, instOAM, instPSM, T,
    hnormal, hnot_closed, hT_cont, hT_weak, ?_⟩
  intro hbdd
  have hu0 : (0 : X) ≤ u := (hv_icc 0).1.trans (hv_icc 0).2
  obtain ⟨R, hR⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp ((isOrderToTopBounded_iff.mp hbdd) hu0)
  obtain ⟨k, hk⟩ := exists_nat_gt (max R 0)
  have hmem : T (v k) ∈ T '' Icc (0 : X) u := ⟨v k, hv_icc k, rfl⟩
  have hle := hR (T (v k)) hmem
  rw [hT_vk k, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)] at hle
  linarith [le_max_left R 0]

end UnclosedConeCounterexample

end Papers.arxiv_2505_02200
