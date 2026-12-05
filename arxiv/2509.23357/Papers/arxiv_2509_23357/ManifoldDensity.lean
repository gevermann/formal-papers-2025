module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.MongeChart

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Regularity Class Membership, Surface Densities in Monge Charts, and Unit Circle Witnesses

This module proves under standard Lean axioms that every nonempty compact boundaryless
$k$-dimensional $C^r$ ($2 \le r$) embedded submanifold $\mathcal{M} \subseteq \mathbb{R}^d$
belongs to Divol's manifold regularity class $\mathbf{\mathcal{M}}_r(\tau, M_{\mathrm{bound}})$
for every $0 \le \tau < \tau_{\mathcal{M}}$, develops the submanifold area and smooth Radon–Nikodym
density pullback formulas in Monge coordinates together with the origin gradient identity
$\nabla\tilde\rho_p(0) = \mathrm{grad}_{\mathcal{M}}\rho(p)$, and instantiates these geometric
structures on the unit circle $\mathbb{S}^1 \subseteq \mathbb{R}^2$.

## Main declarations

- `exists_inManifoldClass_of_isCompact`: compactness and $C^r$ embeddedness ($2 \le r$) with
  $\tau < \tau_{\mathcal{M}}$ imply $\mathcal{M} \in
  \mathbf{\mathcal{M}}_r(\tau, M_{\mathrm{bound}})$ for some $M_{\mathrm{bound}} > 0$.
- `manifoldVolume_mongeChart_image`, `integral_manifoldVolume_mongeChart`, `mongePullbackDensity`,
  `integral_mongeChart_of_hasSmoothManifoldDensity`, `contDiffOn_mongePullbackDensity`,
  `pullbackDensity_eq_zero_and_grad`: surface area and smooth-density pullback formulas and origin
  gradient identity $\nabla \tilde\rho_p(0) = \mathrm{grad}_{\mathcal{M}}\rho(p)$.
- `isEmbeddedSubmanifold_unitCircle`, `tangentSubspace_unitCircle`,
  `mem_tangentSubspace_unitCircle_iff`, `nearestPointProj_unitCircle`,
  `exists_inManifoldClass_unitCircle`: concrete curved submanifold witnesses on $\mathbb{S}^1$.

## Source correspondence

- Section 2.1 (`sec:manifoldsDistanceFunctions`), Appendix B.1 (`sec:manifoldConcepts`), and
  Appendix B.2 (`sec:densityOnManifold`, eq. `eq:densityGradientAtZero`) of `arXiv:2509.23357v2`.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function Manifold MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Gradient Manifold Nat NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Regularity Class Membership of Compact Embedded Submanifolds -/

/-- Uniform bound on `iteratedFDeriv` of a `ContDiffOn` map on a nonempty compact subset of an open
domain. -/
private theorem exists_bound_iteratedFDeriv_on_compact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hKU : K ⊆ U) (n : ℕ) (hf : ContDiffOn ℝ n f U) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
  have hpt : ∀ i ≤ n, ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ C := fun i hi ↦ by
    have hcont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ i f x‖) K := fun x hx ↦ by
      have hcd_at : ContDiffAt ℝ n f x := hf.contDiffAt (hU.mem_nhds (hKU hx))
      exact (hcd_at.continuousAt_iteratedFDeriv (by exact_mod_cast hi)).norm.continuousWithinAt
    obtain ⟨x_max, _, hx_max⟩ := hK.exists_isMaxOn hK_ne hcont
    exact ⟨‖iteratedFDeriv ℝ i f x_max‖, fun x hx ↦ hx_max hx⟩
  choose C hC using fun i : Fin (n + 1) ↦ hpt i.1 (Nat.lt_succ_iff.mp i.2)
  refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty C), le_max_left _ _, fun i hi x hx ↦ ?_⟩
  let idx : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  exact (hC idx x hx).trans
    ((Finset.le_sup' C (Finset.mem_univ idx)).trans (le_max_right _ _))

/-- Positive finite reach setup for local Monge chart bounds. -/
private lemma reach_scale_setup {d r : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hr : 2 ≤ r) (hreach_pos : 0 < Metric.federerReachEdist M)
    (htop : Metric.federerReachEdist M ≠ ⊤) :
    0 < Metric.federerReach M ∧
      ENNReal.ofReal (Metric.federerReach M) ≤ Metric.federerReachEdist M ∧
      (2 : ℕ∞ω) ≤ (r : ℕ∞ω) :=
  ⟨by rw [Metric.federerReach_def]; exact ENNReal.toReal_pos hreach_pos.ne' htop,
    (Metric.ofReal_federerReach htop).le, by exact_mod_cast hr⟩

/-- Operator-norm closeness to the identity for the differential of the Monge chart transition
map between nearby points $p_0, q \in \mathcal{M}$. -/
private theorem norm_fderiv_mongeTransition_sub_id_le {d k r : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_closed : IsClosed M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 2 ≤ r) (hreach_pos : 0 < Metric.federerReachEdist M)
    (htop : Metric.federerReachEdist M ≠ ⊤)
    {p₀ q : EuclideanSpace ℝ (Fin d)} (hp₀ : p₀ ∈ M) (hqM : q ∈ M)
    (hq_ball : q ∈ Metric.ball p₀ (Metric.federerReach M / 100))
    {ξ : tangentSubspace M p₀} (hξ : ξ ∈ Metric.ball (0 : tangentSubspace M p₀)
      (3 * Metric.federerReach M / 10)) :
    let proj_q : EuclideanSpace ℝ (Fin d) →L[ℝ] tangentSubspace M p₀ :=
      (tangentSubspace M p₀).orthogonalProjectionOnto.comp (tangentProj M q)
    let id₀ : tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀ := ContinuousLinearMap.id ℝ _
    ‖proj_q.comp (fderiv ℝ (mongeChart M p₀) ξ) - id₀‖ ≤ 1 / 2 := by
  intro proj_q id₀
  set R := Metric.federerReach M
  obtain ⟨hR_pos, hR_reach, hr'⟩ := reach_scale_setup hr hreach_pos htop
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := le_trans (by norm_num) hr'
  have hM2 := Manifold.isEmbeddedSubmanifold_mono_regularity hr' hM
  obtain ⟨hψ₀_cd, hψ₀_pt⟩ :=
    mongeChart_local_props hM_closed hM hr' hreach_pos hR_pos hR_reach (fun _ ↦ rfl) hp₀
  obtain ⟨-, hξM, hξ_proj, -, -, hξ_ang⟩ := hψ₀_pt ξ hξ
  have hξ_lt : ‖ξ‖ < 3 * R / 10 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
  have hang_ξ : ‖tangentProj M p₀ - tangentProj M (mongeChart M p₀ ξ)‖ ≤ 3 / 8 := by
    have : ‖ξ‖ / R < 3 / 10 := (div_lt_iff₀ hR_pos).mpr (by linarith)
    linarith
  have hq_dist : ‖q - p₀‖ < R / 100 := by simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
  have hang_q : ‖tangentProj M p₀ - tangentProj M q‖ ≤ 1 / 80 := by
    have h1 := norm_tangentProj_sub_le hM_closed hM2 hR_pos hR_reach hp₀
      ⟨hqM, by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
    have : ‖q - p₀‖ / R < 1 / 100 := (div_lt_iff₀ hR_pos).mpr (by linarith)
    linarith
  have hang_qξ : ‖tangentProj M q - tangentProj M (mongeChart M p₀ ξ)‖ ≤ 31 / 80 := by
    calc ‖tangentProj M q - tangentProj M (mongeChart M p₀ ξ)‖
        = ‖(tangentProj M p₀ - tangentProj M (mongeChart M p₀ ξ)) -
            (tangentProj M p₀ - tangentProj M q)‖ := by congr 1; abel
      _ ≤ ‖tangentProj M p₀ - tangentProj M (mongeChart M p₀ ξ)‖ +
          ‖tangentProj M p₀ - tangentProj M q‖ := norm_sub_le _ _
      _ ≤ 31 / 80 := by linarith
  have hψ_d : DifferentiableAt ℝ (mongeChart M p₀) ξ :=
    (hψ₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).differentiableAt
      (ENat.one_le_iff_ne_zero_withTop.mp hr1)
  have hleft_id :
      (tangentSubspace M p₀).orthogonalProjectionOnto.comp (fderiv ℝ (mongeChart M p₀) ξ) =
        id₀ := by
    have hc := (tangentSubspace M p₀).orthogonalProjectionOnto.hasFDerivAt.comp ξ
      (hψ_d.hasFDerivAt.sub_const p₀)
    have hev : (fun ξ' : tangentSubspace M p₀ ↦
        mongeProj M p₀ (mongeChart M p₀ ξ')) =ᶠ[𝓝 ξ] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hξ] with ξ' hξ'
      exact (hψ₀_pt ξ' hξ').2.2.1
    exact (hc.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id ξ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  set w := fderiv ℝ (mongeChart M p₀) ξ v
  have hw_Tξ : w ∈ tangentSubspace M (mongeChart M p₀ ξ) := by
    have hbilat := isBilateralTangentSubspace_of_isEmbeddedSubmanifold hM hr1 hξM
    rw [← SetLike.mem_coe, ← Metric.isBilateralTangentSubspace_iff.mp hbilat]
    refine Metric.range_fderiv_subset_posTangentConeAt hψ_d.hasFDerivAt rfl ?_ ⟨v, rfl⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hξ] with ξ' hξ'
    exact (hψ₀_pt ξ' hξ').2.1
  have hw_Tp₀_orth : (tangentSubspace M p₀).orthogonalProjectionOnto w = v :=
    DFunLike.congr_fun hleft_id v
  have hw_Tp₀ : tangentProj M p₀ w = v.1 := by
    have hc := congrArg (Subtype.val : tangentSubspace M p₀ → EuclideanSpace ℝ (Fin d))
      hw_Tp₀_orth
    simpa [tangentProj_def, Submodule.coe_orthogonalProjectionOnto_apply] using hc
  have hw_Np₀ : ‖normalProj M p₀ w‖ ≤ (3 / 8 : ℝ) * ‖w‖ := by
    have heq' : normalProj M p₀ w =
        -(tangentProj M p₀ - tangentProj M (mongeChart M p₀ ξ)) w := by
      calc normalProj M p₀ w
          = (tangentProj M p₀ w + normalProj M p₀ w) - tangentProj M p₀ w := by abel
        _ = w - tangentProj M p₀ w := by rw [tangentProj_add_normalProj_apply]
        _ = tangentProj M (mongeChart M p₀ ξ) w - tangentProj M p₀ w := by
              rw [tangentProj_def M (mongeChart M p₀ ξ),
                Submodule.starProjection_eq_self_iff.mpr hw_Tξ]
        _ = -(tangentProj M p₀ - tangentProj M (mongeChart M p₀ ξ)) w := by simp [sub_apply]
    rw [heq', norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right hang_ξ (norm_nonneg w))
  set nw : ℝ := ‖w‖
  set nv : ℝ := ‖v‖
  have hnw0 : 0 ≤ nw := norm_nonneg w
  have hnv0 : 0 ≤ nv := norm_nonneg v
  have hpyth : nw ^ 2 = nv ^ 2 + ‖normalProj M p₀ w‖ ^ 2 := by
    dsimp [nw]
    nth_rw 1 [← tangentProj_add_normalProj_apply M p₀ w]
    have horth : ⟪tangentProj M p₀ w, normalProj M p₀ w⟫ = 0 := by
      rw [real_inner_comm, tangentProj_def, normalProj_def, normalSubspace_def]
      exact (Submodule.mem_orthogonal' _ _).mp (Submodule.starProjection_apply_mem _ w) _
        (Submodule.starProjection_apply_mem _ w)
    rw [norm_add_sq_real, horth, mul_zero, add_zero, hw_Tp₀]
    rfl
  have hw_Np₀_sq : ‖normalProj M p₀ w‖ ^ 2 ≤ (9 / 64 : ℝ) * nw ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hw_Np₀
    nlinarith
  have hw_le_v : nw ≤ (6 / 5 : ℝ) * nv := by
    have hsq : ((5 / 6 : ℝ) * nw) ^ 2 ≤ nv ^ 2 := by nlinarith [sq_nonneg nw]
    nlinarith
  have hdiff_v : (proj_q.comp (fderiv ℝ (mongeChart M p₀) ξ) - id₀) v =
      (tangentSubspace M p₀).orthogonalProjectionOnto
        ((tangentProj M q - tangentProj M (mongeChart M p₀ ξ)) w) := by
    have hw_tan_eq : tangentProj M (mongeChart M p₀ ξ) w = w := by
      rw [tangentProj_def]
      exact Submodule.starProjection_eq_self_iff.mpr hw_Tξ
    have h1 : (proj_q.comp (fderiv ℝ (mongeChart M p₀) ξ)) v =
        (tangentSubspace M p₀).orthogonalProjectionOnto (tangentProj M q w) := rfl
    rw [sub_apply, h1, ContinuousLinearMap.id_apply, ← hw_Tp₀_orth, ← map_sub]
    congr 1
    rw [sub_apply, hw_tan_eq]
  rw [hdiff_v]
  calc ‖(tangentSubspace M p₀).orthogonalProjectionOnto
          ((tangentProj M q - tangentProj M (mongeChart M p₀ ξ)) w)‖
      = ‖(tangentSubspace M p₀).starProjection
          ((tangentProj M q - tangentProj M (mongeChart M p₀ ξ)) w)‖ := rfl
    _ ≤ ‖(tangentProj M q - tangentProj M (mongeChart M p₀ ξ)) w‖ :=
        Submodule.norm_starProjection_apply_le _ _
    _ ≤ ‖tangentProj M q - tangentProj M (mongeChart M p₀ ξ)‖ * nw :=
        ContinuousLinearMap.le_opNorm _ w
    _ ≤ (31 / 80 : ℝ) * ((6 / 5 : ℝ) * nv) :=
        mul_le_mul hang_qξ hw_le_v hnw0 (by norm_num)
    _ = (93 / 200 : ℝ) * nv := by ring
    _ ≤ (1 / 2 : ℝ) * nv := by linarith

/-- Quantitative derivative bound on a nearby Monge chart `mongeChart M q` pulled back through
`mongeChart M p₀`. -/
private theorem mongeChart_iteratedFDeriv_bound_of_near {d k r : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_closed : IsClosed M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 2 ≤ r) (hreach_pos : 0 < Metric.federerReachEdist M)
    (htop : Metric.federerReachEdist M ≠ ⊤)
    {p₀ : EuclideanSpace ℝ (Fin d)} (hp₀ : p₀ ∈ M)
    {B_ψ B_inv : ℝ} (hB_ψ1 : 1 ≤ B_ψ) (hB_inv1 : 1 ≤ B_inv)
    (hB_ψ : ∀ i ≤ r, ∀ ξ ∈ Metric.closedBall (0 : tangentSubspace M p₀)
      (209 * Metric.federerReach M / 700),
      ‖iteratedFDeriv ℝ i (mongeChart M p₀) ξ‖ ≤ B_ψ)
    (hB_inv : ∀ i ≤ r - 1, ∀ A ∈ Metric.closedBall
      (ContinuousLinearMap.id ℝ (tangentSubspace M p₀)) (1 / 2 : ℝ),
      ‖iteratedFDeriv ℝ i (fun X : tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀ ↦ X.inverse) A‖
        ≤ B_inv)
    {q : EuclideanSpace ℝ (Fin d)} (hqM : q ∈ M)
    (hq_ball : q ∈ Metric.ball p₀ (Metric.federerReach M / 100)) :
    let B_H : ℝ := ((r - 1)! : ℝ) * B_inv * B_ψ ^ (r - 1)
    let D_seq : ℕ → ℝ := fun j ↦ Nat.rec 2 (fun i d_i ↦ max d_i ((i ! : ℝ) * B_H * d_i ^ i)) j
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
      ∀ z ∈ Metric.ball (0 : tangentSubspace M q) (Metric.federerReach M / 4),
        ‖iteratedFDeriv ℝ m (mongeChart M q) z‖ ≤ (r ! : ℝ) * B_ψ * (D_seq r) ^ r := by
  intro B_H D_seq
  set R := Metric.federerReach M
  obtain ⟨hR_pos, hR_reach, hr'⟩ := reach_scale_setup hr hreach_pos htop
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := le_trans (by norm_num) hr'
  let U₀ : Set (tangentSubspace M p₀) := Metric.ball 0 (3 * R / 10)
  let K₀ : Set (tangentSubspace M p₀) := Metric.closedBall 0 (209 * R / 700)
  have hK₀_sub : K₀ ⊆ U₀ := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨hψ₀_cd, hψ₀_pt⟩ :=
    mongeChart_local_props hM_closed hM hr' hreach_pos hR_pos hR_reach (fun _ ↦ rfl) hp₀
  have hinj₀ := injOn_mongeProj_mongeSourceSet hM_closed hM hr' hreach_pos hp₀
  let id₀ : tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀ := ContinuousLinearMap.id ℝ _
  let Ω_inv : Set (tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀) := Metric.ball id₀ (3 / 4)
  let K_inv : Set (tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀) :=
    Metric.closedBall id₀ (1 / 2)
  have hid₀_inv : id₀.IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ (tangentSubspace M p₀), rfl⟩
  have hid₀_norm : ‖id₀.inverse‖ ≤ 1 := by
    have heq : id₀.inverse = id₀ := by
      change (ContinuousLinearEquiv.refl ℝ (tangentSubspace M p₀) :
        tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀).inverse = id₀
      rw [ContinuousLinearMap.inverse_equiv]; rfl
    rw [heq]; exact ContinuousLinearMap.norm_id_le
  have hΩ_inv_good : ∀ A ∈ Ω_inv, A.IsInvertible := fun A hA ↦ by
    have hlt : 1 * ‖A - id₀‖ < 1 := by
      have hdist : dist A id₀ < 3 / 4 := hA
      rw [dist_eq_norm] at hdist
      linarith
    exact hid₀_inv.of_mul_norm_sub_lt hid₀_norm hlt
  have hK_inv_norm : ∀ A ∈ K_inv, ‖A.inverse‖ ≤ 2 := fun A hA ↦ by
    have hdist : dist A id₀ ≤ 1 / 2 := hA
    rw [dist_eq_norm] at hdist
    have hlt : 1 * ‖A - id₀‖ < 1 := by linarith
    have hb := hid₀_inv.norm_inverse_le_of_mul_norm_sub_lt hid₀_norm hlt
    exact hb.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  let invMap :
      (tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀) →
        (tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀) := fun A ↦ A.inverse
  have hinv_cd : ContDiffOn ℝ (r - 1 : ℕ) invMap Ω_inv :=
    contDiffOn_id.clm_inverse hΩ_inv_good
  have hD_ge2 : ∀ j, 2 ≤ D_seq j := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (le_max_left _ _)
  have hD_mono : Monotone D_seq := monotone_nat_of_le_succ fun i ↦ le_max_left _ _
  have hD_r1 : 1 ≤ D_seq r := by linarith [hD_ge2 r]
  let U_q : Set (tangentSubspace M q) := Metric.ball 0 (R / 4)
  obtain ⟨hψq_cd_big, hψq_pt_big⟩ :=
    mongeChart_local_props hM_closed hM hr' hreach_pos hR_pos hR_reach (fun _ ↦ rfl) hqM
  have hUq_sub_big : U_q ⊆ Metric.ball (0 : tangentSubspace M q) (3 * R / 10) :=
    Metric.ball_subset_ball (by linarith)
  have hψq_cd : ContDiffOn ℝ r (mongeChart M q) U_q := hψq_cd_big.mono hUq_sub_big
  let proj_q : EuclideanSpace ℝ (Fin d) →L[ℝ] tangentSubspace M p₀ :=
    (tangentSubspace M p₀).orthogonalProjectionOnto.comp (tangentProj M q)
  let L_q : tangentSubspace M q →L[ℝ] tangentSubspace M p₀ :=
    (tangentSubspace M p₀).orthogonalProjectionOnto.comp (tangentSubspace M q).subtypeL
  have hproj_q_norm : ‖proj_q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    calc ‖(tangentSubspace M p₀).orthogonalProjectionOnto (tangentProj M q x)‖
        = ‖(tangentSubspace M p₀).starProjection (tangentProj M q x)‖ := rfl
      _ ≤ ‖tangentProj M q x‖ := Submodule.norm_starProjection_apply_le _ _
      _ ≤ 1 * ‖x‖ := by
          rw [one_mul, tangentProj_def]
          exact Submodule.norm_starProjection_apply_le _ _
  have hL_norm : ‖L_q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    calc ‖(tangentSubspace M p₀).orthogonalProjectionOnto z.1‖
        = ‖(tangentSubspace M p₀).starProjection z.1‖ := rfl
      _ ≤ ‖z.1‖ := Submodule.norm_starProjection_apply_le _ _
      _ = 1 * ‖z‖ := (one_mul ‖z‖).symm
  let g_q : tangentSubspace M p₀ → tangentSubspace M p₀ :=
    fun ξ ↦ proj_q (mongeChart M p₀ ξ - q)
  let φ_q : tangentSubspace M q → tangentSubspace M p₀ :=
    fun z ↦ mongeProj M p₀ (mongeChart M q z)
  have hφ_cd : ContDiffOn ℝ r φ_q U_q := by
    have hmp_cd : ContDiff ℝ r (mongeProj M p₀) := by
      have heq : mongeProj M p₀ =
          fun y ↦ (tangentSubspace M p₀).orthogonalProjectionOnto (y - p₀) :=
        funext (mongeProj_def M p₀)
      rw [heq]
      exact (tangentSubspace M p₀).orthogonalProjectionOnto.contDiff.comp
        (contDiff_id.sub contDiff_const)
    exact hmp_cd.comp_contDiffOn hψq_cd
  have hq_dist : ‖q - p₀‖ < R / 100 := by simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
  have hφ_maps : ∀ z ∈ U_q,
      φ_q z ∈ K₀ ∧ mongeChart M q z = mongeChart M p₀ (φ_q z) ∧ g_q (φ_q z) = L_q z := by
    intro z hz
    obtain ⟨-, hyM, hy_proj_q, -, hy_87, -⟩ := hψq_pt_big z (hUq_sub_big hz)
    set y := mongeChart M q z
    have hz_lt : ‖z‖ < R / 4 := by simpa [U_q, Metric.mem_ball, dist_zero_right] using hz
    have hy_q : ‖y - q‖ < 2 * R / 7 := by linarith
    have hy_p₀ : ‖y - p₀‖ < 207 * R / 700 := by
      rw [show y - p₀ = (y - q) + (q - p₀) by abel]
      linarith [norm_add_le (y - q) (q - p₀)]
    have hφz_K₀ : φ_q z ∈ K₀ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_mongeProj_le M p₀ y).trans (by linarith)
    have hy_src₀ : y ∈ mongeSourceSet M p₀ := by
      rw [mongeSourceSet_of_ne_top htop]
      exact ⟨hyM, by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
    have hy_eq : y = mongeChart M p₀ (φ_q z) := by
      dsimp [φ_q]
      rw [mongeChart_apply]
      exact (hinj₀.leftInvOn_invFunOn hy_src₀).symm
    have hgφ : g_q (φ_q z) = L_q z := by
      dsimp [g_q, proj_q, L_q]
      rw [← hy_eq, ← coe_mongeProj_apply, hy_proj_q]
    exact ⟨hφz_K₀, hy_eq, hgφ⟩
  have hdg_eq : ∀ ξ ∈ U₀, fderiv ℝ g_q ξ = proj_q.comp (fderiv ℝ (mongeChart M p₀) ξ) :=
    fun ξ hξ ↦ by
    have hψ_d : DifferentiableAt ℝ (mongeChart M p₀) ξ :=
      (hψ₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).differentiableAt
        (ENat.one_le_iff_ne_zero_withTop.mp hr1)
    exact (proj_q.hasFDerivAt.comp ξ (hψ_d.hasFDerivAt.sub_const q)).fderiv
  have hdg_K_inv : ∀ ξ ∈ U₀, fderiv ℝ g_q ξ ∈ K_inv := fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, hdg_eq ξ hξ]
    exact norm_fderiv_mongeTransition_sub_id_le hM_closed hM hr hreach_pos htop hp₀ hqM hq_ball hξ
  let preCompProj : (tangentSubspace M p₀ →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀) :=
    ContinuousLinearMap.compL ℝ (tangentSubspace M p₀) (EuclideanSpace ℝ (Fin d))
      (tangentSubspace M p₀) proj_q
  have hpreComp_norm : ‖preCompProj‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun S ↦ ?_
    rw [one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le proj_q S).trans
      (mul_le_of_le_one_left (norm_nonneg S) hproj_q_norm)
  have hdψ₀_cd : ContDiffOn ℝ (r - 1 : ℕ) (fderiv ℝ (mongeChart M p₀)) U₀ := by
    have h1 := hψ₀_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn
      (m := (r - 1 : ℕ)) (by exact_mod_cast (show (r - 1) + 1 ≤ r by omega))
    exact h1.congr fun ξ hξ ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hξ).symm
  have hdg_cd : ContDiffOn ℝ (r - 1 : ℕ) (fderiv ℝ g_q) U₀ :=
    (preCompProj.contDiff.comp_contDiffOn hdψ₀_cd).congr fun ξ hξ ↦ hdg_eq ξ hξ
  have hdg_iter :
      ∀ i, 1 ≤ i → i ≤ r - 1 → ∀ ξ ∈ K₀, ‖iteratedFDeriv ℝ i (fderiv ℝ g_q) ξ‖ ≤ B_ψ ^ i := by
    intro i hi1 hi ξ hξ
    have hξU : ξ ∈ U₀ := hK₀_sub hξ
    have hev : fderiv ℝ g_q =ᶠ[𝓝 ξ] preCompProj ∘ fderiv ℝ (mongeChart M p₀) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hξU] with ξ' hξ'
      exact hdg_eq ξ' hξ'
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev i).eq_of_nhds]
    have hcd_at : ContDiffAt ℝ (r - 1 : ℕ) (fderiv ℝ (mongeChart M p₀)) ξ :=
      hdψ₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hξU)
    have hcomp_le := preCompProj.norm_iteratedFDeriv_comp_left hcd_at (by exact_mod_cast hi)
    have hstep1 : ‖iteratedFDeriv ℝ i (fderiv ℝ (mongeChart M p₀)) ξ‖ ≤ B_ψ := by
      rw [norm_iteratedFDeriv_fderiv]
      exact hB_ψ (i + 1) (by omega) ξ hξ
    have hpow : B_ψ ≤ B_ψ ^ i := by
      simpa using pow_le_pow_right₀ hB_ψ1 hi1
    exact ((hcomp_le.trans (mul_le_of_le_one_left (norm_nonneg _) hpreComp_norm)).trans
      hstep1).trans hpow
  let H_q : tangentSubspace M p₀ → (tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀) :=
    invMap ∘ fderiv ℝ g_q
  have hK_inv_sub : K_inv ⊆ Ω_inv := Metric.closedBall_subset_ball (by norm_num)
  have hmaps_dg : MapsTo (fderiv ℝ g_q) U₀ Ω_inv := fun ξ hξ ↦ hK_inv_sub (hdg_K_inv ξ hξ)
  have hH_cd : ContDiffOn ℝ (r - 1 : ℕ) H_q U₀ := hinv_cd.comp hdg_cd hmaps_dg
  have hH_iter : ∀ i ≤ r - 1, ∀ ξ ∈ K₀, ‖iteratedFDeriv ℝ i H_q ξ‖ ≤ B_H := by
    intro i hi ξ hξ
    have hξU : ξ ∈ U₀ := hK₀_sub hξ
    rw [← iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hξU]
    have hle := norm_iteratedFDerivWithin_comp_le (N := (r - 1 : ℕ))
      hinv_cd hdg_cd (by exact_mod_cast hi)
      Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hmaps_dg hξU
      (C := B_inv) (D := B_ψ)
      (fun j hj ↦ by
        rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball (hmaps_dg hξU)]
        exact hB_inv j (hj.trans hi) _ (hdg_K_inv ξ hξU))
      (fun j hj1 hj ↦ by
        rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hξU]
        exact hdg_iter j hj1 (hj.trans hi) ξ hξ)
    have hfac_le : (i ! : ℝ) ≤ ((r - 1)! : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hi)
    have hpow_le : B_ψ ^ i ≤ B_ψ ^ (r - 1) := pow_le_pow_right₀ hB_ψ1 hi
    refine hle.trans ?_
    dsimp [B_H]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hfac_le (by positivity)) hpow_le
      (by positivity) (by positivity)
  let postCompL : (tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀) →L[ℝ]
      (tangentSubspace M q →L[ℝ] tangentSubspace M p₀) :=
    (ContinuousLinearMap.compL ℝ (tangentSubspace M q) (tangentSubspace M p₀)
      (tangentSubspace M p₀)).flip L_q
  have hpostComp_norm : ‖postCompL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    calc ‖B.comp L_q‖ ≤ ‖B‖ * ‖L_q‖ := ContinuousLinearMap.opNorm_comp_le B L_q
      _ ≤ ‖B‖ * 1 := mul_le_mul_of_nonneg_left hL_norm (norm_nonneg B)
      _ = 1 * ‖B‖ := by ring
  have hdφ_eq : ∀ z ∈ U_q, fderiv ℝ φ_q z = postCompL (H_q (φ_q z)) := fun z hz ↦ by
    obtain ⟨hφz_K₀, -, -⟩ := hφ_maps z hz
    have hφz_U₀ : φ_q z ∈ U₀ := hK₀_sub hφz_K₀
    have hψ_d : DifferentiableAt ℝ (mongeChart M p₀) (φ_q z) :=
      (hψ₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hφz_U₀)).differentiableAt
        (ENat.one_le_iff_ne_zero_withTop.mp hr1)
    have hg_d : HasFDerivAt g_q (fderiv ℝ g_q (φ_q z)) (φ_q z) := by
      rw [hdg_eq (φ_q z) hφz_U₀]
      exact proj_q.hasFDerivAt.comp (φ_q z) (hψ_d.hasFDerivAt.sub_const q)
    have hφ_d : DifferentiableAt ℝ φ_q z :=
      (hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt
        (ENat.one_le_iff_ne_zero_withTop.mp hr1)
    have hcomp := hg_d.comp z hφ_d.hasFDerivAt
    have hev : g_q ∘ φ_q =ᶠ[𝓝 z] L_q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact (hφ_maps w hw).2.2
    have hchain : (fderiv ℝ g_q (φ_q z)).comp (fderiv ℝ φ_q z) = L_q :=
      (hcomp.congr_of_eventuallyEq hev.symm).unique L_q.hasFDerivAt
    have hinv_A : (fderiv ℝ g_q (φ_q z)).IsInvertible :=
      hΩ_inv_good _ (hK_inv_sub (hdg_K_inv _ hφz_U₀))
    change fderiv ℝ φ_q z = ((fderiv ℝ g_q (φ_q z)).inverse).comp L_q
    rw [← hchain, ← ContinuousLinearMap.comp_assoc, hinv_A.inverse_comp_self,
      ContinuousLinearMap.id_comp]
  have hmaps_φ : MapsTo φ_q U_q U₀ := fun z hz ↦ hK₀_sub (hφ_maps z hz).1
  have hφ_ind : ∀ n ≤ r, ∀ j, 1 ≤ j → j ≤ n → ∀ z ∈ U_q,
      ‖iteratedFDeriv ℝ j φ_q z‖ ≤ (D_seq n) ^ j := by
    intro n
    induction n with
    | zero => intro _ j hj1 hj0; omega
    | succ s ih =>
      intro hs_le j hj1 hj_le z hz
      have hs_lt : s ≤ r := Nat.le_of_succ_le hs_le
      have hd_le : D_seq s ≤ D_seq (s + 1) := hD_mono (Nat.le_succ s)
      have hd_s0 : 0 ≤ D_seq s := by linarith [hD_ge2 s]
      rcases lt_or_eq_of_le hj_le with hj_lt | rfl
      · exact (ih hs_lt j hj1 (Nat.lt_succ_iff.mp hj_lt) z hz).trans
          (pow_le_pow_left₀ hd_s0 hd_le j)
      · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · rw [Nat.zero_add, pow_one, ← norm_iteratedFDeriv_fderiv (n := 0),
            norm_iteratedFDeriv_zero, hdφ_eq z hz]
          have hinv_le2 : ‖H_q (φ_q z)‖ ≤ 2 :=
            hK_inv_norm _ (hdg_K_inv _ (hmaps_φ hz))
          calc ‖postCompL (H_q (φ_q z))‖
              ≤ ‖postCompL‖ * ‖H_q (φ_q z)‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * 2 := mul_le_mul hpostComp_norm hinv_le2 (norm_nonneg _) zero_le_one
            _ ≤ D_seq 1 := by linarith [hD_ge2 1]
        · have hs_r1 : s ≤ r - 1 := by omega
          rw [← norm_iteratedFDeriv_fderiv]
          have hev_dφ : fderiv ℝ φ_q =ᶠ[𝓝 z] postCompL ∘ (H_q ∘ φ_q) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
            exact hdφ_eq w hw
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev_dφ s).eq_of_nhds]
          have hHφ_cd : ContDiffOn ℝ (r - 1 : ℕ) (H_q ∘ φ_q) U_q :=
            hH_cd.comp (hφ_cd.of_le (by exact_mod_cast (show r - 1 ≤ r by omega))) hmaps_φ
          have hHφ_at : ContDiffAt ℝ (r - 1 : ℕ) (H_q ∘ φ_q) z :=
            hHφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
          have hpost := postCompL.norm_iteratedFDeriv_comp_left hHφ_at (by exact_mod_cast hs_r1)
          have hcomp_Hφ : ‖iteratedFDeriv ℝ s (H_q ∘ φ_q) z‖ ≤
              (s ! : ℝ) * B_H * (D_seq s) ^ s := by
            rw [← iteratedFDerivWithin_of_isOpen s Metric.isOpen_ball hz]
            exact norm_iteratedFDerivWithin_comp_le (N := (r - 1 : ℕ))
              hH_cd (hφ_cd.of_le (by exact_mod_cast (show r - 1 ≤ r by omega)))
              (by exact_mod_cast hs_r1)
              Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hmaps_φ hz
              (C := B_H) (D := D_seq s)
              (fun i hi ↦ by
                rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball (hmaps_φ hz)]
                exact hH_iter i (hi.trans hs_r1) _ (hφ_maps z hz).1)
              (fun i hi1 hi ↦ by
                rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hz]
                exact ih hs_lt i hi1 hi z hz)
          have hle_step : (s ! : ℝ) * B_H * (D_seq s) ^ s ≤ D_seq (s + 1) := le_max_right _ _
          have hd_succ1 : 1 ≤ D_seq (s + 1) := by linarith [hD_ge2 (s + 1)]
          have hpow1 : D_seq (s + 1) ≤ (D_seq (s + 1)) ^ (s + 1) := by
            simpa using pow_le_pow_right₀ hd_succ1 (Nat.succ_pos s)
          exact (((hpost.trans (mul_le_of_le_one_left (norm_nonneg _) hpostComp_norm)).trans
            hcomp_Hφ).trans hle_step).trans hpow1
  intro m hm1 hm_le z hz
  have hev_ψq : mongeChart M q =ᶠ[𝓝 z] (mongeChart M p₀) ∘ φ_q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact (hφ_maps w hw).2.1
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev_ψq m).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen m Metric.isOpen_ball hz]
  have hcomp_ψφ := norm_iteratedFDerivWithin_comp_le (N := (r : ℕ))
    hψ₀_cd hφ_cd (by exact_mod_cast hm_le)
    Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hmaps_φ hz
    (C := B_ψ) (D := D_seq r)
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball (hmaps_φ hz)]
      exact hB_ψ i (hi.trans hm_le) _ (hφ_maps z hz).1)
    (fun i hi1 hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hz]
      exact hφ_ind r le_rfl i hi1 (hi.trans hm_le) z hz)
  have hfac_le : (m ! : ℝ) ≤ (r ! : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hm_le)
  have hpow_le : D_seq r ^ m ≤ D_seq r ^ r := pow_le_pow_right₀ hD_r1 hm_le
  refine hcomp_ψφ.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right hfac_le (by positivity)) hpow_le
    (by positivity) (by positivity)

/-- Auxiliary bound on iterated derivatives of nearby Monge charts around a base point `p₀`. -/
private theorem exists_local_mongeChart_iteratedFDeriv_bound {d k r : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_closed : IsClosed M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 2 ≤ r) (hreach_pos : 0 < Metric.federerReachEdist M)
    (htop : Metric.federerReachEdist M ≠ ⊤)
    {p₀ : EuclideanSpace ℝ (Fin d)} (hp₀ : p₀ ∈ M) :
    ∃ C₀ > 0, ∀ q ∈ M ∩ Metric.ball p₀ (Metric.federerReach M / 100),
      ∀ m : ℕ, 1 ≤ m → m ≤ r →
        ∀ z ∈ Metric.ball (0 : tangentSubspace M q) (Metric.federerReach M / 4),
          ‖iteratedFDeriv ℝ m (mongeChart M q) z‖ ≤ C₀ := by
  set R := Metric.federerReach M
  obtain ⟨hR_pos, hR_reach, hr'⟩ := reach_scale_setup hr hreach_pos htop
  obtain ⟨hψ₀_cd, -⟩ :=
    mongeChart_local_props hM_closed hM hr' hreach_pos hR_pos hR_reach (fun _ ↦ rfl) hp₀
  obtain ⟨B_ψ, hB_ψ1, hB_ψ⟩ := exists_bound_iteratedFDeriv_on_compact
    Metric.isOpen_ball (isCompact_closedBall (0 : tangentSubspace M p₀) (209 * R / 700))
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (Metric.closedBall_subset_ball (by linarith)) r hψ₀_cd
  let id₀ : tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀ := ContinuousLinearMap.id ℝ _
  have hid₀_inv : id₀.IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ (tangentSubspace M p₀), rfl⟩
  have hid₀_norm : ‖id₀.inverse‖ ≤ 1 := by
    have heq : id₀.inverse = id₀ := by
      change (ContinuousLinearEquiv.refl ℝ (tangentSubspace M p₀) :
        tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀).inverse = id₀
      rw [ContinuousLinearMap.inverse_equiv]; rfl
    rw [heq]; exact ContinuousLinearMap.norm_id_le
  have hΩ_inv_good : ∀ A ∈ Metric.ball id₀ (3 / 4 : ℝ), A.IsInvertible := fun A hA ↦ by
    have hdist : dist A id₀ < 3 / 4 := hA
    rw [dist_eq_norm] at hdist
    exact hid₀_inv.of_mul_norm_sub_lt hid₀_norm (by linarith)
  have hinv_cd : ContDiffOn ℝ (r - 1 : ℕ)
      (fun X : tangentSubspace M p₀ →L[ℝ] tangentSubspace M p₀ ↦ X.inverse)
      (Metric.ball id₀ (3 / 4 : ℝ)) :=
    contDiffOn_id.clm_inverse hΩ_inv_good
  obtain ⟨B_inv, hB_inv1, hB_inv⟩ := exists_bound_iteratedFDeriv_on_compact
    Metric.isOpen_ball (isCompact_closedBall id₀ (1 / 2 : ℝ))
    ⟨id₀, Metric.mem_closedBall_self (by norm_num)⟩
    (Metric.closedBall_subset_ball (by norm_num)) (r - 1) hinv_cd
  let B_H : ℝ := ((r - 1)! : ℝ) * B_inv * B_ψ ^ (r - 1)
  have hB_H_pos : 0 < B_H := by
    have hfac : (0 : ℝ) < ((r - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  let D_seq : ℕ → ℝ := fun j ↦ Nat.rec 2 (fun i d_i ↦ max d_i ((i ! : ℝ) * B_H * d_i ^ i)) j
  have hD_ge2 : ∀ j, 2 ≤ D_seq j := fun j ↦ by
    induction j with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (le_max_left _ _)
  let C₀ : ℝ := (r ! : ℝ) * B_ψ * (D_seq r) ^ r
  have hC₀_pos : 0 < C₀ := by
    have hfac : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have hD_r1 : 1 ≤ D_seq r := by linarith [hD_ge2 r]
    positivity
  refine ⟨C₀, hC₀_pos, fun q ⟨hqM, hq_ball⟩ ↦ ?_⟩
  exact mongeChart_iteratedFDeriv_bound_of_near hM_closed hM hr hreach_pos htop hp₀
    hB_ψ1 hB_inv1 hB_ψ hB_inv hqM hq_ball

/-- Every nonempty compact boundaryless $k$-dimensional $C^r$ ($2 \le r$) embedded submanifold
$\mathcal{M} \subseteq \mathbb{R}^d$ with $0 \le \tau$ and $\mathrm{ENNReal.ofReal}\,\tau <
\mathrm{reach}_{\mathrm{e}}(\mathcal{M})$ belongs to the regularity class
`InManifoldClass k r τ M_bound M` for some $M_{\mathrm{bound}} > 0$. -/
theorem exists_inManifoldClass_of_isCompact {d k r : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M)
    (hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 2 ≤ r) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) :
    ∃ M_bound > 0, InManifoldClass k r τ M_bound M := by
  have hM_closed : IsClosed M := hM_comp.isClosed
  have hr' : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hM2 := Manifold.isEmbeddedSubmanifold_mono_regularity hr' hM_sub
  have hreach_pos : 0 < Metric.federerReachEdist M :=
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hτ_lt
  rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
  · obtain ⟨p₀, hp₀⟩ := hM_ne
    obtain ⟨B₀, hB₀_sub⟩ := hM_comp.isBounded.subset_closedBall p₀
    set B : ℝ := max B₀ 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM_bdd : ∀ q ∈ M, ‖q - p₀‖ ≤ B := fun q hq ↦ by
      have h1 : ‖q - p₀‖ ≤ B₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hB₀_sub hq
      exact h1.trans (le_max_left _ _)
    have hT0_trivial : ∀ v : tangentSubspace M p₀, v = 0 := by
      intro v
      by_contra hv0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      set z : tangentSubspace M p₀ := ((B + 1) / ‖v‖) • v
      have hz_norm : ‖z‖ = B + 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hv_pos.ne']
      set R : ℝ := 4 * (B + 1)
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have hz_lt : ‖z‖ < R / 3 := by rw [hz_norm]; dsimp [R]; linarith
      obtain ⟨q, ⟨hqM, -⟩, hproj, -⟩ :=
        mongeCurve_lift hM_closed hM2 hR_pos (htop ▸ le_top) hp₀ hz_lt
      have hle : ‖z‖ ≤ B := by
        rw [← hproj]
        exact (norm_mongeProj_le M p₀ q).trans (hM_bdd q hqM)
      linarith [hz_norm]
    have hM_sing : ∀ q ∈ M, q = p₀ := fun q hq ↦ by
      have htan0 : tangentProj M p₀ (q - p₀) = 0 := by
        have h1 := hT0_trivial ((tangentSubspace M p₀).orthogonalProjectionOnto (q - p₀))
        have h2 := congrArg (Subtype.val : tangentSubspace M p₀ → EuclideanSpace ℝ (Fin d)) h1
        simpa [tangentProj_def, Submodule.coe_orthogonalProjectionOnto_apply] using h2
      have hnorm0 : normalProj M p₀ (q - p₀) = 0 := by
        refine norm_le_zero_iff.mp (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
        rw [zero_add]
        set R : ℝ := (‖q - p₀‖ ^ 2 + 1) / ε
        have hR_pos : 0 < R := div_pos (by positivity) hε
        have hfed := norm_normalProj_sub_le hM2 (by norm_num) hR_pos (htop ▸ le_top) hp₀ hq
        have hlt : ‖q - p₀‖ ^ 2 / (2 * R) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : ε * (2 * R) = 2 * (‖q - p₀‖ ^ 2 + 1) := by dsimp [R]; field_simp [hε.ne']
          linarith [sq_nonneg ‖q - p₀‖]
        exact hfed.trans_lt hlt
      have hsum := tangentProj_add_normalProj_apply M p₀ (q - p₀)
      rw [htan0, hnorm0, add_zero] at hsum
      exact sub_eq_zero.mp hsum.symm
    refine ⟨1, zero_lt_one, ⟨p₀, hp₀⟩, hM_comp, hM_sub, hτ0, hτ_lt, zero_lt_one, fun p hp ↦ ?_⟩
    have hp_eq : p = p₀ := hM_sing p hp
    subst hp_eq
    have hconst : mongeChart M p = fun _ ↦ p := by
      ext z
      have hz0 : z = 0 := hT0_trivial z
      subst hz0
      have hex : ∃ q' ∈ mongeSourceSet M p, mongeProj M p q' = 0 := by
        rw [mongeSourceSet_of_eq_top htop]
        exact ⟨p, hp₀, by simp [mongeProj_def]⟩
      have hmem : mongeChart M p 0 ∈ mongeSourceSet M p := by
        rw [mongeChart_apply]; exact Function.invFunOn_mem hex
      rw [mongeSourceSet_of_eq_top htop] at hmem
      exact congrFun (congrArg _ (hM_sing _ hmem)) _
    rw [hconst]
    refine ⟨contDiffOn_const, fun m hm1 _ z _ ↦ ?_⟩
    simp [iteratedFDeriv_const_of_ne (by omega : m ≠ 0) p]
  · set R := Metric.federerReach M
    have hR_pos : 0 < R := by
      dsimp [R]; rw [Metric.federerReach_def]; exact ENNReal.toReal_pos hreach_pos.ne' htop
    have hR_reach : ENNReal.ofReal R ≤ Metric.federerReachEdist M :=
      (Metric.ofReal_federerReach htop).le
    choose C hC using fun p : M ↦
      exists_local_mongeChart_iteratedFDeriv_bound hM_closed hM_sub hr hreach_pos htop p.2
    classical
    let C_ext : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ if hp : p ∈ M then C ⟨p, hp⟩ else 0
    have hcov : M ⊆ ⋃ p ∈ M, Metric.ball p (R / 100) := fun q hq ↦
      mem_iUnion₂.mpr ⟨q, hq, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨b, hbM, hb_fin, hb_cov⟩ :=
      hM_comp.elim_finite_subcover_image (fun p _ ↦ Metric.isOpen_ball) hcov
    set M_bound : ℝ := 1 + ∑ p ∈ hb_fin.toFinset, C_ext p
    have hC_ext_nonneg : ∀ p ∈ hb_fin.toFinset, 0 ≤ C_ext p := fun p hp ↦ by
      have hpM : p ∈ M := hbM (hb_fin.mem_toFinset.mp hp)
      have heq : C_ext p = C ⟨p, hpM⟩ := by dsimp [C_ext]; split_ifs; rfl
      rw [heq]
      exact (hC ⟨p, hpM⟩).1.le
    have hMb_pos : 0 < M_bound := by
      have : 0 ≤ ∑ p ∈ hb_fin.toFinset, C_ext p := Finset.sum_nonneg hC_ext_nonneg
      dsimp [M_bound]; linarith
    have hrad_le : mongeRadius M M_bound ≤ R / 4 := by
      dsimp [R]
      rw [mongeRadius_def, Metric.federerReach_def]
      exact div_le_div_of_nonneg_right (ENNReal.toReal_mono htop (min_le_left _ _)) (by norm_num)
    refine ⟨M_bound, hMb_pos, hM_ne, hM_comp, hM_sub, hτ0, hτ_lt, hMb_pos, fun q hq ↦ ?_⟩
    obtain ⟨hψq_cd_big, -⟩ :=
      mongeChart_local_props hM_closed hM_sub hr' hreach_pos hR_pos hR_reach (fun _ ↦ rfl) hq
    refine ⟨hψq_cd_big.mono (Metric.ball_subset_ball (hrad_le.trans (by linarith))),
      fun m hm1 hm_le z hz ↦ ?_⟩
    obtain ⟨p₀, hp₀_b, hq_ball⟩ := mem_iUnion₂.mp (hb_cov hq)
    have hp₀M : p₀ ∈ M := hbM hp₀_b
    have hz_R4 : z ∈ Metric.ball 0 (R / 4) := Metric.ball_subset_ball hrad_le hz
    have hle_C := (hC ⟨p₀, hp₀M⟩).2 q ⟨hq, hq_ball⟩ m hm1 hm_le z hz_R4
    have hC_le_sum : C ⟨p₀, hp₀M⟩ ≤ ∑ p ∈ hb_fin.toFinset, C_ext p := by
      have hmem : p₀ ∈ hb_fin.toFinset := hb_fin.mem_toFinset.mpr hp₀_b
      have heq : C_ext p₀ = C ⟨p₀, hp₀M⟩ := by dsimp [C_ext]; split_ifs; rfl
      rw [← heq]
      exact Finset.single_le_sum hC_ext_nonneg hmem
    dsimp [M_bound]
    linarith

/-! ### 2. Surface Area Pullback, Smooth Densities, and Origin Gradient Identity -/

/-- Exact characterization of `mongeChart M p '' A` as a relative preimage in `mongeSourceSet M p`
for any subset $A \subseteq B_{\mathrm{mongeRadius}}(0)$. -/
private theorem image_mongeChart_eq_inter_preimage {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {A : Set (tangentSubspace M p)} (hA_sub : A ⊆ Metric.ball 0 (mongeRadius M M_bound)) :
    mongeChart M p '' A = mongeSourceSet M p ∩ (mongeProj M p) ⁻¹' A := by
  have hr' : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hreach_pos : 0 < Metric.federerReachEdist M :=
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hM.2.2.2.2.1
  have hinj := injOn_mongeProj_mongeSourceSet hM.2.1.isClosed hM.2.2.1 hr' hreach_pos hp
  ext q
  simp only [mem_image, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨z, hzA, rfl⟩
    exact ⟨(mongeChart_ball_props hM hr hp (hA_sub hzA)).1,
      (mongeProj_mongeChart hM hr hp (hA_sub hzA)).symm ▸ hzA⟩
  · rintro ⟨hq_src, hprojA⟩
    refine ⟨mongeProj M p q, hprojA, ?_⟩
    have hz_ball := hA_sub hprojA
    exact hinj ((mongeChart_ball_props hM hr hp hz_ball).1) hq_src
      (mongeProj_mongeChart hM hr hp hz_ball)

/-- Measurability of `mongeChart M p '' A` for measurable $A \subseteq
B_{\mathrm{mongeRadius}}(0)$. -/
private theorem measurableSet_image_mongeChart {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {A : Set (tangentSubspace M p)} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Metric.ball 0 (mongeRadius M M_bound)) :
    MeasurableSet (mongeChart M p '' A) := by
  rw [image_mongeChart_eq_inter_preimage hM hr hp hA_sub]
  have hsrc_meas : MeasurableSet (mongeSourceSet M p) := by
    rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
    · rw [mongeSourceSet_of_eq_top htop]
      exact hM.2.1.isClosed.measurableSet
    · rw [mongeSourceSet_of_ne_top htop]
      exact hM.2.1.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hproj_cont : Continuous (mongeProj M p) := by
    have heq : mongeProj M p = fun q ↦ (tangentSubspace M p).orthogonalProjectionOnto (q - p) :=
      funext (mongeProj_def M p)
    rw [heq]
    exact (tangentSubspace M p).orthogonalProjectionOnto.continuous.comp
      (continuous_id.sub continuous_const)
  exact hsrc_meas.inter (hproj_cont.measurable hA_meas)

/-- Submanifold volume of a Monge-chart image: for measurable $A \subseteq
B_{\mathrm{mongeRadius}}(0)$,
$\mathrm{Vol}_{\mathcal{M}}(\psi_p(A)) = \int_A J_p(z)\,\mathrm{d}z$. -/
theorem manifoldVolume_mongeChart_image {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {A : Set (tangentSubspace M p)} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Metric.ball 0 (mongeRadius M M_bound)) :
    manifoldVolume k M (mongeChart M p '' A) =
      ∫⁻ z in A, ENNReal.ofReal (mongeAreaFactor M p z) ∂volume := by
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hr)
  have hdim : Module.finrank ℝ (tangentSubspace M p) = k := by
    rw [tangentSubspace_def]
    exact hM.2.2.1.finrank_submanifoldTangentSubspace hr1 hp
  have hsub_M : mongeChart M p '' A ⊆ M := by
    rintro _ ⟨z, hzA, rfl⟩
    exact mongeChart_mem hM hr hp (hA_sub hzA)
  have hd : ∀ z ∈ A, DifferentiableAt ℝ (mongeChart M p) z := fun z hz ↦
    (((hM.2.2.2.2.2.2 p hp).1).contDiffAt
      (Metric.isOpen_ball.mem_nhds (hA_sub hz))).differentiableAt
      (ENat.one_le_iff_ne_zero_withTop.mp hr1)
  have hinj_d : ∀ z ∈ A, Injective (fderiv ℝ (mongeChart M p) z) :=
    fun z hz ↦ injective_fderiv_mongeChart hM hr hp (hA_sub hz)
  have hinj_f : Set.InjOn (mongeChart M p) A := (injOn_mongeChart_ball hM hr hp).mono hA_sub
  rw [manifoldVolume_def, Measure.restrict_apply' hM.2.1.isClosed.measurableSet,
    inter_eq_left.mpr hsub_M, ← MeasureTheory.setLIntegral_one (mongeChart M p '' A), ← hdim,
    TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hA_meas hd hinj_d hinj_f]
  refine setLIntegral_congr_fun hA_meas fun z _ ↦ ?_
  rw [mul_one, ← mongeAreaFactor_def]

/-- Bochner change-of-variables formula on $\mathrm{Vol}_{\mathcal{M}}$ in Monge coordinates:
for measurable $A \subseteq B_{\mathrm{mongeRadius}}(0)$ and any $g : \mathbb{R}^d \to F$,
$\int_{\psi_p(A)} g(y)\,\mathrm{d}\mathrm{Vol}_{\mathcal{M}}(y) =
\int_A J_p(z) \cdot g(\psi_p(z))\,\mathrm{d}z$. -/
theorem integral_manifoldVolume_mongeChart {d k r : ℕ} {τ M_bound : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {A : Set (tangentSubspace M p)} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Metric.ball 0 (mongeRadius M M_bound))
    (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ y in mongeChart M p '' A, g y ∂(manifoldVolume k M) =
      ∫ z in A, mongeAreaFactor M p z • g (mongeChart M p z) ∂volume := by
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hr)
  have hdim : Module.finrank ℝ (tangentSubspace M p) = k := by
    rw [tangentSubspace_def]
    exact hM.2.2.1.finrank_submanifoldTangentSubspace hr1 hp
  have hsub_M : mongeChart M p '' A ⊆ M := by
    rintro _ ⟨z, hzA, rfl⟩
    exact mongeChart_mem hM hr hp (hA_sub hzA)
  have himg_meas := measurableSet_image_mongeChart hM hr hp hA_meas hA_sub
  have hd : ∀ z ∈ A, DifferentiableAt ℝ (mongeChart M p) z := fun z hz ↦
    (((hM.2.2.2.2.2.2 p hp).1).contDiffAt
      (Metric.isOpen_ball.mem_nhds (hA_sub hz))).differentiableAt
      (ENat.one_le_iff_ne_zero_withTop.mp hr1)
  have hinj_d : ∀ z ∈ A, Injective (fderiv ℝ (mongeChart M p) z) :=
    fun z hz ↦ injective_fderiv_mongeChart hM hr hp (hA_sub hz)
  have hinj_f : Set.InjOn (mongeChart M p) A := (injOn_mongeChart_ball hM hr hp).mono hA_sub
  rw [manifoldVolume_def, Measure.restrict_restrict himg_meas, inter_eq_left.mpr hsub_M, ← hdim,
    TauCeti.integral_image_eq_integral_normDet_fderiv_smul hA_meas hd hinj_d hinj_f]
  refine setIntegral_congr_fun hA_meas fun z _ ↦ ?_
  rw [← mongeAreaFactor_def]

/-- Pullback surface density $\tilde\rho_p(z) := J_p(z)\,\rho(\psi_p(z))$ of a submanifold density
$\rho$ in the Monge chart $\psi_p$ at $p \in \mathcal{M}$. -/
def mongePullbackDensity {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d))
    (z : tangentSubspace M p) : ℝ :=
  mongeAreaFactor M p z * ρ (mongeChart M p z)

/-- Definitional unfolding of `mongePullbackDensity`. -/
theorem mongePullbackDensity_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d))
    (z : tangentSubspace M p) :
    mongePullbackDensity M ρ p z = mongeAreaFactor M p z * ρ (mongeChart M p z) := by
  rfl

/-- Continuity of any density $\rho$ satisfying `HasSmoothManifoldDensity` along $\mathcal{M}$. -/
private theorem continuousOn_of_hasSmoothManifoldDensity {d k : ℕ} {r_ρ : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hμ : HasSmoothManifoldDensity k r_ρ M μ ρ) :
    ContinuousOn ρ M := by
  intro y hy
  obtain ⟨U, hU_open, hyU, g_loc, hg_cd, heq⟩ := hμ.2.2 y hy
  have hg_cont : ContinuousWithinAt g_loc M y :=
    (hg_cd.continuousOn.continuousAt (hU_open.mem_nhds hyU)).continuousWithinAt
  refine hg_cont.congr_of_eventuallyEq ?_ (heq ⟨hy, hyU⟩)
  filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hyU), self_mem_nhdsWithin] with w hwU hwM
  exact heq ⟨hwM, hwU⟩

/-- Bochner change-of-variables formula for a measure $\mu$ with smooth manifold density $\rho$ in
Monge coordinates: for measurable $A \subseteq B_{\mathrm{mongeRadius}}(0)$ and any
$g : \mathbb{R}^d \to F$,
$\int_{\psi_p(A)} g(y)\,\mathrm{d}\mu(y) =
\int_A \tilde\rho_p(z) \cdot g(\psi_p(z))\,\mathrm{d}z$. -/
theorem integral_mongeChart_of_hasSmoothManifoldDensity {d k r : ℕ} {r_ρ : ℕ∞ω} {τ M_bound : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    (hμ : HasSmoothManifoldDensity k r_ρ M μ ρ)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {A : Set (tangentSubspace M p)} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Metric.ball 0 (mongeRadius M M_bound))
    (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ y in mongeChart M p '' A, g y ∂μ =
      ∫ z in A, mongePullbackDensity M ρ p z • g (mongeChart M p z) ∂volume := by
  have himg_meas := measurableSet_image_mongeChart hM hr hp hA_meas hA_sub
  have hρ_cont := continuousOn_of_hasSmoothManifoldDensity hμ
  have hρ_aemeas : AEMeasurable (fun y ↦ ENNReal.ofReal (ρ y)) (manifoldVolume k M) := by
    rw [manifoldVolume_def]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hρ_cont).aemeasurable
      hM.2.1.isClosed.measurableSet
  rw [hμ.1, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρ_aemeas.restrict
    (ae_of_all _ fun y ↦ ENNReal.ofReal_lt_top) g himg_meas,
    integral_manifoldVolume_mongeChart hM hr hp hA_meas hA_sub]
  refine setIntegral_congr_fun hA_meas fun z hz ↦ ?_
  have hyM : mongeChart M p z ∈ M := mongeChart_mem hM hr hp (hA_sub hz)
  rw [ENNReal.toReal_ofReal (hμ.2.1 _ hyM), smul_smul, ← mongePullbackDensity_def]

/-- Local $C^{r_{\mathrm{out}}}$ regularity of `mongePullbackDensity M ρ p` near the origin
whenever $r_{\mathrm{out}} \le \min(r_M - 1, r_\rho)$. -/
theorem contDiffOn_mongePullbackDensity {d k r_M : ℕ} {r_ρ r_out : ℕ∞ω} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : InManifoldClass k r_M τ M_bound M) (hr : 2 ≤ r_M)
    (hμ : HasSmoothManifoldDensity k r_ρ M μ ρ)
    (hr_out : r_out ≤ min ((r_M - 1 : ℕ) : ℕ∞ω) r_ρ)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    ∃ δ > 0, δ ≤ mongeRadius M M_bound ∧
      ContDiffOn ℝ r_out (mongePullbackDensity M ρ p) (Metric.ball 0 δ) := by
  obtain ⟨V, hV_open, hpV, g_loc, hg_cd, heq⟩ := hμ.2.2 p hp
  obtain ⟨ε_V, hε_V_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open p hpV
  set δ : ℝ := min (mongeRadius M M_bound) ((7 / 8 : ℝ) * ε_V)
  have hδ_pos : 0 < δ := lt_min (mongeRadius_pos hM) (by positivity)
  have hδ_le : δ ≤ mongeRadius M M_bound := min_le_left _ _
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  let B_δ := Metric.ball (0 : tangentSubspace M p) δ
  have hB_sub : B_δ ⊆ Metric.ball 0 (mongeRadius M M_bound) := Metric.ball_subset_ball hδ_le
  have hmaps_V : MapsTo (mongeChart M p) B_δ V := fun z hz ↦ by
    apply hball_V
    rw [Metric.mem_ball, dist_eq_norm]
    have h87 := ((lem_divolManifold_part1 hM hr hp).2 z (hB_sub hz)).2
    have hdist : dist z 0 < δ := hz
    rw [dist_zero_right] at hdist
    have hz_lt : ‖z‖ < (7 / 8 : ℝ) * ε_V := hdist.trans_le (min_le_right _ _)
    linarith
  have hr_J : r_out ≤ ((r_M - 1 : ℕ) : ℕ∞ω) := hr_out.trans (min_le_left _ _)
  have hr_ρ' : r_out ≤ r_ρ := hr_out.trans (min_le_right _ _)
  have hr_ψ : r_out ≤ (r_M : ℕ∞ω) :=
    hr_J.trans (by exact_mod_cast (Nat.sub_le r_M 1))
  have hJ_cd : ContDiffOn ℝ r_out (mongeAreaFactor M p) B_δ :=
    (((contDiffOn_mongeAreaFactor hM hr hp).1).of_le hr_J).mono hB_sub
  have hψ_cd : ContDiffOn ℝ r_out (mongeChart M p) B_δ :=
    (((hM.2.2.2.2.2.2 p hp).1).of_le hr_ψ).mono hB_sub
  have hgψ_cd : ContDiffOn ℝ r_out (fun z ↦ g_loc (mongeChart M p z)) B_δ :=
    (hg_cd.of_le hr_ρ').comp hψ_cd hmaps_V
  refine (hJ_cd.mul hgψ_cd).congr fun z hz ↦ ?_
  rw [mongePullbackDensity_def]
  congr 1
  exact heq ⟨mongeChart_mem hM hr hp (hB_sub hz), hmaps_V hz⟩

/-- Value and gradient of the pullback surface density $\tilde\rho_p$ at the origin:
$\tilde\rho_p(0) = \rho(p)$, and for any ambient $C^1$ extension $g$ agreeing with $\rho$ on
$\mathcal{M} \cap U$ around $p$, $\nabla \tilde\rho_p(0) =
\mathrm{pr}_p(\nabla g(p) + p)$ as an orthogonal tangent projection, whose ambient coercion equals
$\mathrm{grad}_{\mathcal{M}} g(p)$. -/
theorem pullbackDensity_eq_zero_and_grad {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    mongePullbackDensity M ρ p 0 = ρ p ∧
    ∀ {U : Set (EuclideanSpace ℝ (Fin d))}, IsOpen U → p ∈ U →
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffAt ℝ 1 g p → Set.EqOn ρ g (M ∩ U) →
        HasGradientAt (mongePullbackDensity M ρ p)
          ((tangentSubspace M p).orthogonalProjectionOnto (∇ g p)) 0 ∧
        ((∇ (mongePullbackDensity M ρ p) 0 : tangentSubspace M p) :
          EuclideanSpace ℝ (Fin d)) = riemannianGrad M g p := by
  obtain ⟨hJ0, hdJ0, -⟩ := lem_divolManifold_part3 hM hr hp
  have hρ0 : mongePullbackDensity M ρ p 0 = ρ p := by
    rw [mongePullbackDensity_def, hJ0, one_mul, mongeChart_apply_zero hM hr hp]
  refine ⟨hρ0, fun {U} hU_open hpU {g} hg_cd heq ↦ ?_⟩
  have h0_ball : (0 : tangentSubspace M p) ∈ Metric.ball 0 (mongeRadius M M_bound) :=
    Metric.mem_ball_self (mongeRadius_pos hM)
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hr)
  have hψ_diff0 : DifferentiableAt ℝ (mongeChart M p) 0 :=
    (((hM.2.2.2.2.2.2 p hp).1).contDiffAt
      (Metric.isOpen_ball.mem_nhds h0_ball)).differentiableAt
      (ENat.one_le_iff_ne_zero_withTop.mp hr1)
  have hψ_hd0 : HasFDerivAt (mongeChart M p) (tangentSubspace M p).subtypeL 0 :=
    (fderiv_mongeChart_zero hM hr hp) ▸ hψ_diff0.hasFDerivAt
  have hg_diff : DifferentiableAt ℝ g p := hg_cd.differentiableAt one_ne_zero
  have hg_hd : HasFDerivAt g (innerSL ℝ (∇ g p)) p :=
    hasGradientAt_iff_hasFDerivAt.mp hg_diff.hasGradientAt
  have hgψ_hd : HasFDerivAt (fun z : tangentSubspace M p ↦ g (mongeChart M p z))
      ((innerSL ℝ (∇ g p)).comp (tangentSubspace M p).subtypeL) 0 := by
    have hψ0 : mongeChart M p 0 = p := mongeChart_apply_zero hM hr hp
    have hg_at : HasFDerivAt g (innerSL ℝ (∇ g p)) (mongeChart M p 0) := by rwa [hψ0]
    exact hg_at.comp 0 hψ_hd0
  have hρψ_ev : (fun z : tangentSubspace M p ↦ ρ (mongeChart M p z)) =ᶠ[𝓝 0]
      fun z : tangentSubspace M p ↦ g (mongeChart M p z) := by
    have hpre_U : (mongeChart M p) ⁻¹' U ∈ 𝓝 (0 : tangentSubspace M p) := by
      refine hψ_diff0.continuousAt.preimage_mem_nhds ?_
      rw [mongeChart_apply_zero hM hr hp]
      exact hU_open.mem_nhds hpU
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_ball, hpre_U] with z hz_ball hz_U
    exact heq ⟨mongeChart_mem hM hr hp hz_ball, hz_U⟩
  have hρψ_hd : HasFDerivAt (fun z : tangentSubspace M p ↦ ρ (mongeChart M p z))
      ((innerSL ℝ (∇ g p)).comp (tangentSubspace M p).subtypeL) 0 :=
    hgψ_hd.congr_of_eventuallyEq hρψ_ev
  have hJ_diff0 : DifferentiableAt ℝ (mongeAreaFactor M p) 0 :=
    (((contDiffOn_mongeAreaFactor hM hr hp).1).contDiffAt
      (Metric.isOpen_ball.mem_nhds h0_ball)).differentiableAt
      (by
        have : (1 : ℕ) ≤ r - 1 := by omega
        exact ENat.one_le_iff_ne_zero_withTop.mp (by exact_mod_cast this))
  have hJ_hd0 : HasFDerivAt (mongeAreaFactor M p) (0 : tangentSubspace M p →L[ℝ] ℝ) 0 :=
    hdJ0 ▸ hJ_diff0.hasFDerivAt
  have hprod_hd := hJ_hd0.mul hρψ_hd
  rw [hJ0, one_smul, smul_zero, add_zero] at hprod_hd
  have hlin_eq : (innerSL ℝ (∇ g p)).comp (tangentSubspace M p).subtypeL =
      InnerProductSpace.toDual ℝ (tangentSubspace M p)
        ((tangentSubspace M p).orthogonalProjectionOnto (∇ g p)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply,
      InnerProductSpace.toDual_apply_apply]
    change ⟪∇ g p, v.1⟫ =
      ⟪((tangentSubspace M p).orthogonalProjectionOnto (∇ g p) : EuclideanSpace ℝ (Fin d)), v.1⟫
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    have hperp := (tangentSubspace M p).starProjection_inner_eq_zero (∇ g p) v.1 v.2
    rw [inner_sub_left] at hperp
    exact sub_eq_zero.mp hperp
  have hgrad_at :
      HasGradientAt (mongePullbackDensity M ρ p)
        ((tangentSubspace M p).orthogonalProjectionOnto (∇ g p)) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hlin_eq]
    exact hprod_hd
  refine ⟨hgrad_at, ?_⟩
  rw [hgrad_at.gradient, Submodule.coe_orthogonalProjectionOnto_apply,
    riemannianGrad_def, tangentProj_def]

/-! ### 3. Concrete Submanifold Instances on the Unit Circle -/

/-- The unit circle $\mathbb{S}^1 \subseteq \mathbb{R}^2$ is a $1$-dimensional $C^r$ embedded
submanifold for every smoothness order $r \in \mathbb{N}_\infty^\omega$. -/
theorem isEmbeddedSubmanifold_unitCircle (r : ℕ∞ω) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) r 1 unitCircle := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let f : E2 → ℝ := fun x ↦ ‖x‖ ^ 2
  have hpre : unitCircle = f ⁻¹' {(1 : ℝ)} := by
    ext x
    simp only [unitCircle_def, Metric.mem_sphere, dist_zero_right, mem_preimage, mem_singleton_iff,
      f]
    exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg x]⟩
  have hf_mdiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ⊤ f :=
    (contDiff_norm_sq (𝕜 := ℝ) (n := ⊤)).contMDiff
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f 1 := by
    rw [TauCeti.isRegularValue_iff]
    intro x hx
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    have hdf : HasFDerivAt f ((2 : ℝ) • innerSL ℝ x) x := by
      have h0 := TauCeti.hasFDerivAt_norm_sq_sub (0 : E2) x
      simp only [sub_zero] at h0
      exact h0.congr_fderiv (by ext v; simp)
    rw [hdf.fderiv]
    intro t
    refine ⟨(t / 2) • x, ?_⟩
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change 2 * (t / 2 * f x) = t
    rw [hx]
    ring
  have hdim_le : Module.finrank ℝ ℝ ≤ Module.finrank ℝ E2 := by
    simp [E2]
  have hdim_sub : Module.finrank ℝ E2 - Module.finrank ℝ ℝ = 1 := by
    simp [E2]
  have htop_emb := Manifold.isEmbeddedSubmanifold_preimage_regularValue
    (I := 𝓘(ℝ, E2)) (J := 𝓘(ℝ, ℝ)) (r := ⊤) (by simp) hf_mdiff
    BoundarylessManifold.isInteriorPoint hreg hdim_le
  rw [hpre, ← hdim_sub]
  exact Manifold.isEmbeddedSubmanifold_mono_regularity le_top htop_emb

/-- At any $p \in \mathbb{S}^1$, `tangentSubspace unitCircle p` equals $(\mathbb{R}\cdot p)^\perp$.
-/
theorem tangentSubspace_unitCircle {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitCircle) :
    tangentSubspace unitCircle p = (ℝ ∙ p)ᗮ := by
  have h1 := isBilateralTangentSubspace_of_isEmbeddedSubmanifold
    (isEmbeddedSubmanifold_unitCircle 2) (by norm_num) hp
  have h2 := Metric.isBilateralTangentSubspace_sphere
    (c := (0 : EuclideanSpace ℝ (Fin 2))) zero_lt_one (by simpa [unitCircle_def] using hp)
  rw [sub_zero] at h2
  have h1' := (Metric.isBilateralTangentSubspace_iff.mp h1).symm
  have h2' := Metric.isBilateralTangentSubspace_iff.mp h2
  rw [unitCircle_def] at h1'
  exact SetLike.coe_injective (h1'.trans h2')

/-- Membership in `tangentSubspace unitCircle p` at $p \in \mathbb{S}^1$ is equivalent to
$\langle p, v\rangle = 0$. -/
@[simp]
theorem mem_tangentSubspace_unitCircle_iff {p v : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ unitCircle) :
    v ∈ tangentSubspace unitCircle p ↔ ⟪p, v⟫ = 0 := by
  rw [tangentSubspace_unitCircle hp, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Explicit closest-point projection onto $\mathbb{S}^1$: for every nonzero
$x \in \mathbb{R}^2$, `Metric.nearestPointProj unitCircle x = ‖x‖⁻¹ • x`. -/
theorem nearestPointProj_unitCircle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Metric.nearestPointProj unitCircle x = ‖x‖⁻¹ • x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set p : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
  have hp_norm : ‖p‖ = 1 := norm_smul_inv_norm hx
  have hp_mem : p ∈ unitCircle := by
    rw [unitCircle_def, Metric.mem_sphere, dist_zero_right]
    exact hp_norm
  have hxp_eq : x - p = (‖x‖ - 1) • p := by
    have hxp : ‖x‖ • p = x := smul_inv_smul₀ hx_pos.ne' x
    calc x - p = ‖x‖ • p - (1 : ℝ) • p := by rw [hxp, one_smul]
      _ = (‖x‖ - 1) • p := (sub_smul ‖x‖ 1 p).symm
  have hxp_norm : ‖x - p‖ = |‖x‖ - 1| := by
    rw [hxp_eq, norm_smul, hp_norm, mul_one, Real.norm_eq_abs]
  have hp_proj : p ∈ Metric.metricProjSet unitCircle x := by
    rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨hp_mem, fun q hq ↦ ?_⟩
    have hq_norm : ‖q‖ = 1 := by
      simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hq
    rw [hxp_norm, ← hq_norm]
    exact abs_norm_sub_norm_le x q
  have huniq : Metric.metricProjSet unitCircle x = {p} := by
    refine Subset.antisymm (fun q hq_proj ↦ ?_) (singleton_subset_iff.mpr hp_proj)
    rw [mem_singleton_iff]
    obtain ⟨hq_mem, hq_min⟩ := Metric.mem_metricProjSet_iff_norm.mp hq_proj
    have hq_norm : ‖q‖ = 1 := by
      simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hq_mem
    have hle : ‖x - q‖ ≤ |‖x‖ - 1| := (hq_min p hp_mem).trans_eq hxp_norm
    have hsq_le : ‖x - q‖ ^ 2 ≤ (‖x‖ - 1) ^ 2 := by
      rw [← sq_abs (‖x‖ - 1)]
      exact sq_le_sq' (by linarith [norm_nonneg (x - q), abs_nonneg (‖x‖ - 1)]) hle
    have hexp_xq : ‖x - q‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, q⟫ + 1 := by
      rw [norm_sub_sq_real, hq_norm, one_pow]
    have hx_eq : x = ‖x‖ • p := (smul_inv_smul₀ hx_pos.ne' x).symm
    have hinner_ge : 1 ≤ ⟪p, q⟫ := by
      have h2x : 2 * ‖x‖ ≤ 2 * ⟪x, q⟫ := by nlinarith
      have hinner_eq : ⟪x, q⟫ = ‖x‖ * ⟪p, q⟫ := by
        conv_lhs => rw [hx_eq, real_inner_smul_left]
      rw [hinner_eq] at h2x
      exact le_of_mul_le_mul_left (by linarith [mul_one ‖x‖]) hx_pos
    have hpq_sq : ‖p - q‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hp_norm, hq_norm]
      linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm hpq_sq (sq_nonneg _))))).symm
  have hx_unp : x ∈ Metric.unpSet unitCircle := by
    rw [Metric.mem_unpSet_iff]
    exact Metric.hasUniqueNearestPoint_iff.mpr ⟨p, hp_proj, fun q hq ↦ by
      rw [huniq] at hq; exact hq⟩
  exact mem_singleton_iff.mp
    (huniq ▸ Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hx_unp)

/-- For every smoothness order $r \ge 2$ and radius $0 \le \tau < 1$, the unit circle belongs to
`InManifoldClass 1 r τ M_bound unitCircle` for some $M_{\mathrm{bound}} > 0$. -/
theorem exists_inManifoldClass_unitCircle (r : ℕ) (hr : 2 ≤ r) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    ∃ M_bound > 0, InManifoldClass 1 r τ M_bound unitCircle := by
  refine exists_inManifoldClass_of_isCompact unitCircle_nonempty isCompact_unitCircle
    (isEmbeddedSubmanifold_unitCircle r) hr hτ0 ?_
  rw [federerReachEdist_unitCircle]
  exact ENNReal.ofReal_lt_one.mpr hτ1

end

end Papers.arxiv_2509_23357

