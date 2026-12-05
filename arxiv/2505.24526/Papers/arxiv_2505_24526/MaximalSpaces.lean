module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.DualBallSandwich
public import Papers.arxiv_2505_24526.MeasureQuotientHelpers

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Characterization of Spaces with the Maximal Projection Constant (Theorem 1.2)

This module proves the necessity half (`⟹`) and assembles all three complete `iff` formulations of
Theorem 1.2 from Tomasz Kobos, *Spaces with the maximal
projection constant revisited* (`arXiv:2505.24526v2`), proved under standard Lean axioms.

We prove the necessity direction unconditionally for every `n`-dimensional `𝕜`-normed space `X`
(`2 ≤ n`) attaining `(NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n` by:
1. Constructing `(1 - τ_m)`-near-isometric embeddings of `X` into `PiLp ∞ (Fin N_m)` (`τ_m → 0`)
   containing a dense sequence `(ψ_r)` of the compact dual unit ball `Ω = B_{X^*}`, together with
   finite-dimensional Chalmers–Metcalf operators `E_m` (`exists_discrete_cm_approx`).
2. Extracting a Prokhorov weak-convergent subsequence `(L_∞, μ_∞)` on `(X →L[𝕜] X) ×
   ProbabilityMeasure Ω`, constructing an `L^2(μ_∞)`-orthonormal quotient basis, and applying the
   measure-theoretic König–Tomczak-Jaegermann rigidity theorem (`MeasureFrameBound.lean`) plus the
   continuous scalar-sign cutoff (`MeasureQuotientHelpers.lean`) to prove `q = n`,
   `absconv(w) ⊆ T '' B_{X^*}`, and `L_∞ = (δ / n) • id_X`
   (`exists_prokhorov_etf_and_id`).
3. Passing to a Prokhorov limit on `Ω × D₁` for each dense functional `ψ_r` to obtain the upper
   zonotope inclusion `T '' B_{X^*} ⊆ (n / (d * δ_𝕜(n))) • balancedZonotope 𝕜 w`.

## Main declarations

- `Papers.arxiv_2505_24526.strongDual_sandwich_of_projectionConstant_eq_konigTomczakBound`:
  necessity half (`⟹`) of Theorem 1.2.
- `Papers.arxiv_2505_24526.projectionConstant_eq_konigTomczakBound_iff_strongDual_sandwich`:
  Theorem 1.2 in intrinsic `StrongDual 𝕜 X` form.
- `Papers.arxiv_2505_24526.projectionConstant_eq_konigTomczakBound_iff_euclideanDualBall`:
  Theorem 1.2 in coordinate `euclideanDualBall 𝕜 e` form.
- `Papers.arxiv_2505_24526.projectionConstant_eq_konigTomczakBound_iff_exists_norm_eq`:
  Theorem 1.2 in explicit norm-representation form.

## Source correspondence

Corresponds to Theorem 1.2 (`\label{twrchar}`, lines 135–139), `\label{normateza}` (line 502),
and Sections 3–4 of `MaxProjConstRevised.tex`
(`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Topology Pointwise

universe u

/-! ### 1. Finite-$N_m$ Chalmers–Metcalf Approximation Sequence -/

section DiscreteApproximation

private lemma exists_discrete_cm_approx {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : Module.finrank 𝕜 X = n)
    (hX_lam : (NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n)
    (ψ_seq : ℕ → Metric.closedBall (0 : StrongDual 𝕜 X) 1) :
    let Ω := Metric.closedBall (0 : StrongDual 𝕜 X) 1
    let τ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
    ∃ (K_seq N_seq : ℕ → ℕ) (f_seq : ∀ m : ℕ, Fin (N_seq m) → Ω)
      (p_seq : ∀ m : ℕ, Fin (N_seq m) → ℝ) (L_seq : ℕ → (X →L[𝕜] X))
      (c_mat : ∀ m : ℕ, Fin (N_seq m) → Fin (N_seq m) → 𝕜),
      (∀ m, N_seq m = K_seq m + (m + 1)) ∧
      (∀ (m r : ℕ) (h : K_seq m + r < N_seq m), f_seq m ⟨K_seq m + r, h⟩ = ψ_seq r) ∧
      (∀ m k, 0 ≤ p_seq m k) ∧
      (∀ m, ∑ k : Fin (N_seq m), p_seq m k = 1) ∧
      (∀ m j k, ‖c_mat m j k‖ ≤ 1) ∧
      (∀ m, ‖L_seq m‖ ≤ 2) ∧
      Filter.Tendsto (fun m ↦ LinearMap.trace 𝕜 X (L_seq m).toLinearMap) Filter.atTop
        (𝓝 (konigTomczakBound 𝕜 n : 𝕜)) ∧
      (∀ m x, ((1 - τ m) * ‖L_seq m x‖) ^ 2 ≤
        ∑ k : Fin (N_seq m), p_seq m k * ‖(f_seq m k).1 x‖ ^ 2) ∧
      (∀ m j z, (f_seq m j).1 (L_seq m z) =
        ∑ k : Fin (N_seq m), (p_seq m k : 𝕜) * c_mat m j k * (f_seq m k).1 z) := by
  classical
  intro Ω τ
  let δ : ℝ := konigTomczakBound 𝕜 n
  have _ : Nontrivial X := (Module.finrank_pos_iff (R := 𝕜) (M := X)).mp (by omega)
  have hΩ_norm : ∀ (ω : Ω) (x : X), ‖ω.1 x‖ ≤ ‖x‖ := fun ω x ↦
    (ω.1.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp ω.2))
  have hτ_pos (m : ℕ) : 0 < τ m := by dsimp [τ]; positivity
  have h1τ_half (m : ℕ) : 1 / 2 ≤ 1 - τ m := by
    dsimp [τ]
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hm
    linarith
  have hnet (m : ℕ) := exists_finite_sphere_net (𝕜 := 𝕜) X (hτ_pos m)
  choose K_seq hK_ne s_pts hs_unit hs_cov using hnet
  have hs_nz (m : ℕ) (k : Fin (K_seq m)) : ‖s_pts m k‖ ≠ 0 := by
    rw [hs_unit m k]; exact one_ne_zero
  have hdual_ex (m : ℕ) (k : Fin (K_seq m)) := exists_dual_vector 𝕜 (s_pts m k) (hs_nz m k)
  choose φ_net hφ_net_norm hφ_net_val using hdual_ex
  let N_seq : ℕ → ℕ := fun m ↦ K_seq m + (m + 1)
  let f_seq : ∀ m : ℕ, Fin (N_seq m) → Ω := fun m k ↦
    if hk : k.1 < K_seq m then
      ⟨φ_net m ⟨k.1, hk⟩, mem_closedBall_zero_iff.mpr (hφ_net_norm m ⟨k.1, hk⟩).le⟩
    else ψ_seq (k.1 - K_seq m)
  let J_seq : ∀ m : ℕ, X →L[𝕜] PiLp ∞ (fun _ : Fin (N_seq m) ↦ 𝕜) := fun m ↦
    { toFun := fun x ↦ WithLp.toLp ∞ fun k ↦ (f_seq m k).1 x
      map_add' := fun _ _ ↦ by ext k; simp
      map_smul' := fun _ _ ↦ by ext k; simp
      cont := (PiLp.continuous_toLp ∞ (fun _ : Fin (N_seq m) ↦ 𝕜)).comp
        (continuous_pi fun k ↦ (f_seq m k).1.continuous) }
  have hJ_apply (m : ℕ) (x : X) (k : Fin (N_seq m)) : (J_seq m x).ofLp k = (f_seq m k).1 x := rfl
  have hJ_ub (m : ℕ) (x : X) : ‖J_seq m x‖ ≤ ‖x‖ := by
    have _ : Nonempty (Fin (N_seq m)) := ⟨⟨0, by dsimp [N_seq]; omega⟩⟩
    rw [PiLp.norm_eq_ciSup]
    exact ciSup_le fun k ↦ by rw [hJ_apply]; exact hΩ_norm (f_seq m k) x
  have hJ_lb (m : ℕ) (x : X) : (1 - τ m) * ‖x‖ ≤ ‖J_seq m x‖ := by
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let z : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hz_norm : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      obtain ⟨j, hjz⟩ := hs_cov m z hz_norm
      have h1 : ‖φ_net m j (s_pts m j)‖ = 1 := by
        rw [hφ_net_val m j, hs_unit m j, RCLike.ofReal_one, norm_one]
      have h2 : ‖φ_net m j (s_pts m j - z)‖ ≤ τ m :=
        ((φ_net m j).le_opNorm _).trans
          (by rw [hφ_net_norm m j, one_mul, norm_sub_rev]; exact hjz.le)
      have hsub := norm_sub_norm_le (φ_net m j (s_pts m j)) (φ_net m j (s_pts m j - z))
      rw [← (φ_net m j).map_sub, sub_sub_cancel, h1] at hsub
      let k : Fin (N_seq m) := ⟨j.1, by dsimp [N_seq]; omega⟩
      have hfk : (J_seq m z).ofLp k = φ_net m j z := by
        rw [hJ_apply]; simp [f_seq, k, j.2]
      have hnz : 1 - τ m ≤ ‖J_seq m z‖ :=
        (by linarith [show ‖(J_seq m z).ofLp k‖ = ‖φ_net m j z‖ by rw [hfk]] :
          1 - τ m ≤ ‖(J_seq m z).ofLp k‖).trans (PiLp.norm_apply_le (J_seq m z) k)
      have hJz : ‖J_seq m z‖ = ‖x‖⁻¹ * ‖J_seq m x‖ := by
        dsimp [z]
        rw [(J_seq m).map_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      rw [hJz, le_inv_mul_iff₀ hx_pos, mul_comm] at hnz
      exact hnz
  have hJ_inj (m : ℕ) : Function.Injective (J_seq m).toLinearMap := fun x₁ x₂ h ↦ by
    have h0 : (1 - τ m) * ‖x₁ - x₂‖ ≤ 0 := (hJ_lb m (x₁ - x₂)).trans (by
      change ‖(J_seq m).toLinearMap (x₁ - x₂)‖ ≤ 0
      rw [map_sub, h, sub_self, norm_zero])
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - x₂), h1τ_half m]))
  let Y_seq : ∀ m : ℕ, Submodule 𝕜 (PiLp ∞ (fun _ : Fin (N_seq m) ↦ 𝕜)) :=
    fun m ↦ LinearMap.range (J_seq m).toLinearMap
  let eY_seq : ∀ m : ℕ, X ≃ₗ[𝕜] Y_seq m :=
    fun m ↦ LinearEquiv.ofInjective (J_seq m).toLinearMap (hJ_inj m)
  have hY_dim (m : ℕ) : Module.finrank 𝕜 (Y_seq m) = n := (eY_seq m).finrank_eq.symm.trans hdim
  have hCM (m : ℕ) :
      ∃ (E : PiLp ∞ (fun _ : Fin (N_seq m) ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin (N_seq m) ↦ 𝕜))
        (hE : ∀ z ∈ Y_seq m, E z ∈ Y_seq m),
        (∑ k : Fin (N_seq m), ‖E (PiLp.single ∞ k (1 : 𝕜))‖ = 1) ∧
        LinearMap.trace 𝕜 (Y_seq m) (E.restrict hE) =
          (((Y_seq m).relativeProjectionConstant.toReal : ℝ) : 𝕜) := by
    have _ : Nonempty (Fin (N_seq m)) := ⟨⟨0, by dsimp [N_seq]; omega⟩⟩
    exact Submodule.exists_chalmersMetcalf_piLp_top (Y_seq m)
  choose E_seq hE_inv hp_sum hE_trace using hCM
  let p_seq : ∀ m : ℕ, Fin (N_seq m) → ℝ :=
    fun m k ↦ ‖E_seq m (PiLp.single ∞ k (1 : 𝕜))‖
  have hp_nonneg (m : ℕ) (k : Fin (N_seq m)) : 0 ≤ p_seq m k := norm_nonneg _
  let lam_seq : ℕ → ℝ := fun m ↦ (Y_seq m).relativeProjectionConstant.toReal
  have hlam_bounds (m : ℕ) : (1 - τ m) * δ ≤ lam_seq m ∧ lam_seq m ≤ δ := by
    refine ⟨?_, (le_maxRelProjectionConstant (Y_seq m) (hY_dim m)).trans
      (maxRelProjectionConstant_le_konigTomczakBound 𝕜 n (N_seq m))⟩
    have _ : FiniteDimensional 𝕜 (Y_seq m) := Module.Finite.equiv (eY_seq m)
    have hpcY : NormedSpace.projectionConstant 𝕜 (Y_seq m) =
        (Y_seq m).relativeProjectionConstant := by
      simpa [Submodule.range_subtype] using
        NormedSpace.projectionConstant_eq_relativeProjectionConstant_piLp_top (Y_seq m).subtypeₗᵢ
    have h1τ_pos : 0 < 1 - τ m := by linarith [h1τ_half m]
    have hcle := projectionConstant_toReal_le_of_bounds (eY_seq m).symm
      (C_to := (1 - τ m)⁻¹) (C_inv := 1) (by positivity) zero_le_one
      (fun y ↦ by
        have h := hJ_lb m ((eY_seq m).symm y)
        have heqJ : J_seq m ((eY_seq m).symm y) = y.1 :=
          congrArg Subtype.val ((eY_seq m).apply_symm_apply y)
        rw [heqJ] at h
        change ‖(eY_seq m).symm y‖ ≤ (1 - τ m)⁻¹ * ‖y.1‖
        rwa [inv_mul_eq_div, le_div_iff₀' h1τ_pos])
      (fun x ↦ by
        change ‖J_seq m x‖ ≤ 1 * ‖x‖
        rw [one_mul]; exact hJ_ub m x)
    rw [hpcY, mul_one, hX_lam] at hcle
    calc (1 - τ m) * δ ≤ (1 - τ m) * ((1 - τ m)⁻¹ * lam_seq m) :=
          mul_le_mul_of_nonneg_left hcle h1τ_pos.le
      _ = lam_seq m := by field_simp [h1τ_pos.ne']
  have hlam_tendsto : Filter.Tendsto lam_seq Filter.atTop (𝓝 δ) := by
    have hτ0 : Filter.Tendsto τ Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have h1 : Filter.Tendsto (fun m ↦ 1 - τ m) Filter.atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub hτ0
    have hlow : Filter.Tendsto (fun m ↦ (1 - τ m) * δ) Filter.atTop (𝓝 δ) := by
      simpa using h1.mul_const δ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun m ↦ (hlam_bounds m).1) (fun m ↦ (hlam_bounds m).2)
  let L_seq : ℕ → (X →L[𝕜] X) := fun m ↦
    LinearMap.toContinuousLinearMap
      ((eY_seq m).symm.toLinearMap.comp (((E_seq m).restrict (hE_inv m)).comp
        (eY_seq m).toLinearMap))
  have hJL (m : ℕ) (x : X) : J_seq m (L_seq m x) = E_seq m (J_seq m x) := by
    change ((eY_seq m) ((eY_seq m).symm (((E_seq m).restrict (hE_inv m)) (eY_seq m x)))).1 = _
    rw [(eY_seq m).apply_symm_apply]; rfl
  have hL_trace (m : ℕ) : LinearMap.trace 𝕜 X (L_seq m).toLinearMap = (lam_seq m : 𝕜) := by
    change LinearMap.trace 𝕜 X ((eY_seq m).symm.conj ((E_seq m).restrict (hE_inv m))) = _
    rw [LinearMap.trace_conj', hE_trace m]
  have hJ_decomp (m : ℕ) (x : X) :
      J_seq m x = ∑ k : Fin (N_seq m), ((f_seq m k).1 x) • PiLp.single ∞ k (1 : 𝕜) := by
    ext i
    simp [hJ_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply]
  have hJL_sq_le (m : ℕ) (x : X) :
      ((1 - τ m) * ‖L_seq m x‖) ^ 2 ≤
        ∑ k : Fin (N_seq m), p_seq m k * ‖(f_seq m k).1 x‖ ^ 2 := by
    have hcoord_le (j : Fin (N_seq m)) :
        ‖(J_seq m (L_seq m x)).ofLp j‖ ≤ ∑ k : Fin (N_seq m), p_seq m k * ‖(f_seq m k).1 x‖ := by
      rw [hJL m x]
      conv_lhs => rw [hJ_decomp m x, map_sum]
      have hsum_j :
          (∑ k : Fin (N_seq m), E_seq m (((f_seq m k).1 x) • PiLp.single ∞ k 1)).ofLp j =
            ∑ k : Fin (N_seq m), (f_seq m k).1 x * (E_seq m (PiLp.single ∞ k 1)).ofLp j := by
        simp_rw [map_smul]
        simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum_j]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ j) (norm_nonneg _)
    have _ : Nonempty (Fin (N_seq m)) := ⟨⟨0, by dsimp [N_seq]; omega⟩⟩
    have hJ_le : (1 - τ m) * ‖L_seq m x‖ ≤
        ∑ k : Fin (N_seq m), p_seq m k * ‖(f_seq m k).1 x‖ := by
      refine (hJ_lb m (L_seq m x)).trans ?_
      rw [PiLp.norm_eq_ciSup]
      exact ciSup_le hcoord_le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin (N_seq m) ↦ √(p_seq m k))
      (fun k : Fin (N_seq m) ↦ √(p_seq m k) * ‖(f_seq m k).1 x‖)
    have hcs_lhs : (∑ k : Fin (N_seq m), √(p_seq m k) * (√(p_seq m k) * ‖(f_seq m k).1 x‖)) =
        ∑ k : Fin (N_seq m), p_seq m k * ‖(f_seq m k).1 x‖ :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hp_nonneg m k)]
    have hcs_rhs1 : ∑ k : Fin (N_seq m), √(p_seq m k) ^ 2 = 1 :=
      (Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hp_nonneg m k)).trans (hp_sum m)
    have hcs_rhs2 : ∑ k : Fin (N_seq m), (√(p_seq m k) * ‖(f_seq m k).1 x‖) ^ 2 =
        ∑ k : Fin (N_seq m), p_seq m k * ‖(f_seq m k).1 x‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nonneg m k)]
    rw [hcs_lhs, hcs_rhs1, one_mul, hcs_rhs2] at hcs
    have h0 : 0 ≤ (1 - τ m) * ‖L_seq m x‖ := by nlinarith [h1τ_half m, norm_nonneg (L_seq m x)]
    exact (pow_le_pow_left₀ h0 hJ_le 2).trans hcs
  have hL_opNorm (m : ℕ) : ‖L_seq m‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ two_pos.le fun x ↦ ?_
    have hsum_le : ∑ k : Fin (N_seq m), p_seq m k * ‖(f_seq m k).1 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      calc ∑ k : Fin (N_seq m), p_seq m k * ‖(f_seq m k).1 x‖ ^ 2
          ≤ ∑ k : Fin (N_seq m), p_seq m k * ‖x‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hΩ_norm (f_seq m k) x) 2) (hp_nonneg m k)
        _ = ‖x‖ ^ 2 := by rw [← Finset.sum_mul, hp_sum m, one_mul]
    have hsq := (hJL_sq_le m x).trans hsum_le
    have h1 : (1 - τ m) * ‖L_seq m x‖ ≤ ‖x‖ :=
      (sq_le_sq₀ (by nlinarith [h1τ_half m, norm_nonneg (L_seq m x)]) (norm_nonneg x)).mp hsq
    nlinarith [h1τ_half m, norm_nonneg (L_seq m x)]
  let c_mat : ∀ m : ℕ, Fin (N_seq m) → Fin (N_seq m) → 𝕜 := fun m j k ↦
    if p_seq m k = 0 then 0
    else (E_seq m (PiLp.single ∞ k (1 : 𝕜))).ofLp j / (p_seq m k : 𝕜)
  have hc_mat_norm (m : ℕ) (j k : Fin (N_seq m)) : ‖c_mat m j k‖ ≤ 1 := by
    dsimp [c_mat]
    split_ifs with h0
    · simp
    · have hp_pos : 0 < p_seq m k := lt_of_le_of_ne (hp_nonneg m k) (Ne.symm h0)
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos hp_pos, div_le_one hp_pos]
      exact PiLp.norm_apply_le _ j
  have hc_mat_mul (m : ℕ) (j k : Fin (N_seq m)) :
      (p_seq m k : 𝕜) * c_mat m j k = (E_seq m (PiLp.single ∞ k (1 : 𝕜))).ofLp j := by
    dsimp [c_mat]
    split_ifs with h0
    · have hE0 : E_seq m (PiLp.single ∞ k (1 : 𝕜)) = 0 := norm_eq_zero.mp h0
      simp [h0, hE0]
    · have hp_ne : (p_seq m k : 𝕜) ≠ 0 := by exact_mod_cast h0
      exact mul_div_cancel₀ _ hp_ne
  have hJL_expand (m : ℕ) (j : Fin (N_seq m)) (z : X) :
      (f_seq m j).1 (L_seq m z) =
        ∑ k : Fin (N_seq m), (p_seq m k : 𝕜) * c_mat m j k * (f_seq m k).1 z := by
    rw [← hJ_apply m (L_seq m z) j, hJL m z]
    conv_lhs => rw [hJ_decomp m z, map_sum]
    simp_rw [map_smul]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hc_mat_mul m j k]; ring
  have htr_tendsto : Filter.Tendsto (fun m ↦ LinearMap.trace 𝕜 X (L_seq m).toLinearMap)
      Filter.atTop (𝓝 (δ : 𝕜)) :=
    ((RCLike.continuous_ofReal (K := 𝕜)).tendsto δ).comp hlam_tendsto |>.congr
      fun m ↦ (hL_trace m).symm
  refine ⟨K_seq, N_seq, f_seq, p_seq, L_seq, c_mat, fun _ ↦ rfl, fun m r h ↦ ?_,
    hp_nonneg, hp_sum, hc_mat_norm, hL_opNorm, htr_tendsto, hJL_sq_le, hJL_expand⟩
  dsimp [f_seq]
  have hnot : ¬ (K_seq m + r < K_seq m) := by omega
  simp [hnot]

end DiscreteApproximation

/-! ### 2. Prokhorov Limit Measure, Maximal ETF Rigidity, and `L_∞ = (δ / n) • id` -/

section ProkhorovRigidity

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  suffices h : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ from h.2
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i₀ s hi₀ ih =>
    obtain ⟨hint, heq⟩ := ih fun i hi ↦ hf i (by simp [hi])
    have hf₀ := hf i₀ (by simp)
    simp_rw [Finset.sum_cons]
    exact ⟨hf₀.add hint, by rw [integral_add hf₀ hint, heq]⟩

private lemma exists_prokhorov_etf_and_id {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : Module.finrank 𝕜 X = n) {Ω : Type u} [MetricSpace Ω] [CompactSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {evalΩ : Ω → StrongDual 𝕜 X}
    (hΩ_eval : ∀ x : X, Continuous fun ω : Ω ↦ evalΩ ω x)
    (hΩ_norm : ∀ (ω : Ω) (x : X), ‖evalΩ ω x‖ ≤ ‖x‖)
    (hΩ_mem : ∀ ω : Ω, evalΩ ω ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1)
    {N_seq : ℕ → ℕ} {f_seq : ∀ m : ℕ, Fin (N_seq m) → Ω}
    {p_seq : ∀ m : ℕ, Fin (N_seq m) → ℝ} {L_seq : ℕ → (X →L[𝕜] X)}
    {c_mat : ∀ m : ℕ, Fin (N_seq m) → Fin (N_seq m) → 𝕜}
    (hp_nonneg : ∀ m k, 0 ≤ p_seq m k)
    (hp_sum : ∀ m, ∑ k : Fin (N_seq m), p_seq m k = 1)
    (hc_mat_norm : ∀ m j k, ‖c_mat m j k‖ ≤ 1)
    (hL_opNorm : ∀ m, ‖L_seq m‖ ≤ 2)
    (htr_tendsto : Filter.Tendsto (fun m ↦ LinearMap.trace 𝕜 X (L_seq m).toLinearMap)
      Filter.atTop (𝓝 (konigTomczakBound 𝕜 n : 𝕜)))
    (hJL_sq_le : ∀ (m : ℕ) (x : X), ((1 - 1 / ((m : ℝ) + 2)) * ‖L_seq m x‖) ^ 2 ≤
      ∑ k : Fin (N_seq m), p_seq m k * ‖evalΩ (f_seq m k) x‖ ^ 2)
    (hJL_expand : ∀ (m : ℕ) (j : Fin (N_seq m)) (z : X), evalΩ (f_seq m j) (L_seq m z) =
      ∑ k : Fin (N_seq m), (p_seq m k : 𝕜) * c_mat m j k * evalΩ (f_seq m k) z) :
    let d := Matrix.gerzonBound 𝕜 n
    let δ := konigTomczakBound 𝕜 n
    ∃ (φ_sub : ℕ → ℕ) (μ_inf : ProbabilityMeasure Ω) (y_bas : Fin n → X)
      (w : Fin d → EuclideanSpace 𝕜 (Fin n))
      (T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n))
      (η_fn : Fin d → Ω → 𝕜) (A_fib : Fin d → Set Ω),
      StrictMono φ_sub ∧
      Filter.Tendsto (fun m ↦ discreteProbMeasure (p_seq (φ_sub m)) (hp_nonneg _) (hp_sum _)
        (f_seq (φ_sub m))) Filter.atTop (𝓝 μ_inf) ∧
      Filter.Tendsto (fun m ↦ L_seq (φ_sub m)) Filter.atTop
        (𝓝 (((δ / (n : ℝ) : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 X)) ∧
      IsMaximalETF 𝕜 w ∧
      (∀ ψ : StrongDual 𝕜 X, T ψ = (√(n : ℝ))⁻¹ • WithLp.toLp 2 fun r : Fin n ↦ ψ (y_bas r)) ∧
      convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
        T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ∧
      (∀ j : Fin d, Continuous (η_fn j)) ∧
      (∀ j : Fin d, MeasurableSet (A_fib j)) ∧
      Set.Pairwise (↑(Finset.univ : Finset (Fin d))) (Function.onFun Disjoint A_fib) ∧
      (⋃ j ∈ (Finset.univ : Finset (Fin d)), A_fib j) = (μ_inf : Measure Ω).support ∧
      (∀ (j : Fin d) {ω : Ω}, ω ∈ A_fib j → ‖η_fn j ω‖ = 1) ∧
      (∀ (j : Fin d) {ω : Ω}, ω ∈ A_fib j →
        (WithLp.toLp 2 fun r : Fin n ↦ evalΩ ω (y_bas r) : EuclideanSpace 𝕜 (Fin n)) =
          √(n : ℝ) • (η_fn j ω • w j)) ∧
      (∀ j : Fin d, (μ_inf : Measure Ω) (A_fib j) = ENNReal.ofReal (1 / (d : ℝ))) := by
  classical
  intro d δ
  let τ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hδ_gt1 : 1 < δ := one_lt_konigTomczakBound 𝕜 hn
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ_gt1
  have hφ_pos : 0 < Matrix.welchMaxCoherence 𝕜 n := Matrix.welchMaxCoherence_pos 𝕜 n
  have hφ_lt1 : Matrix.welchMaxCoherence 𝕜 n < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  -- Prokhorov subsequence on `(X →L[𝕜] X) × ProbabilityMeasure Ω`:
  let μ_seq : ℕ → ProbabilityMeasure Ω :=
    fun m ↦ discreteProbMeasure (p_seq m) (hp_nonneg m) (hp_sum m) (f_seq m)
  have _ : FiniteDimensional 𝕜 (X →L[𝕜] X) := ContinuousLinearMap.finiteDimensional
  have _ : ProperSpace (X →L[𝕜] X) := FiniteDimensional.proper_rclike 𝕜 (X →L[𝕜] X)
  let K_prod : Set ((X →L[𝕜] X) × ProbabilityMeasure Ω) := Metric.closedBall 0 2 ×ˢ Set.univ
  have hK_prod_comp : IsCompact K_prod :=
    (ProperSpace.isCompact_closedBall 0 2).prod isCompact_univ
  obtain ⟨⟨L_inf, μ_inf⟩, _, φ_sub, hφ_mono, hpair_lim⟩ :=
    hK_prod_comp.tendsto_subseq (x := fun m ↦ (L_seq m, μ_seq m)) fun m ↦
      ⟨mem_closedBall_zero_iff.mpr (hL_opNorm m), Set.mem_univ _⟩
  have hL_lim : Filter.Tendsto (fun m ↦ L_seq (φ_sub m)) Filter.atTop (𝓝 L_inf) :=
    (continuous_fst.tendsto _).comp hpair_lim
  have hμ_lim : Filter.Tendsto (fun m ↦ μ_seq (φ_sub m)) Filter.atTop (𝓝 μ_inf) :=
    (continuous_snd.tendsto _).comp hpair_lim
  have hL_inf_trace : LinearMap.trace 𝕜 X L_inf.toLinearMap = (δ : 𝕜) := by
    let trCLM : (X →L[𝕜] X) →L[𝕜] 𝕜 :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace 𝕜 X).comp (ContinuousLinearMap.coeLM 𝕜))
    have h1 := (trCLM.continuous.tendsto L_inf).comp hL_lim
    have h2 := htr_tendsto.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hL_inf_l2 (x : X) :
      ‖L_inf x‖ ^ 2 ≤ ∫ ω : Ω, ‖evalΩ ω x‖ ^ 2 ∂(μ_inf : Measure Ω) := by
    have hlhs : Filter.Tendsto (fun m ↦ ((1 - τ (φ_sub m)) * ‖L_seq (φ_sub m) x‖) ^ 2)
        Filter.atTop (𝓝 (‖L_inf x‖ ^ 2)) := by
      have hτ_sub : Filter.Tendsto (fun m ↦ 1 - τ (φ_sub m)) Filter.atTop (𝓝 (1 : ℝ)) := by
        have hτ0 : Filter.Tendsto (fun m ↦ τ (φ_sub m)) Filter.atTop (𝓝 0) :=
          (tendsto_const_nhds.div_atTop
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)).comp
            hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub hτ0
      have hLx : Filter.Tendsto (fun m ↦ ‖L_seq (φ_sub m) x‖) Filter.atTop (𝓝 ‖L_inf x‖) :=
        (((ContinuousLinearMap.apply 𝕜 X x).continuous.norm).tendsto L_inf).comp hL_lim
      simpa using (hτ_sub.mul hLx).pow 2
    have hrhs : Filter.Tendsto (fun m ↦ ∫ ω : Ω, ‖evalΩ ω x‖ ^ 2 ∂(μ_seq (φ_sub m) : Measure Ω))
        Filter.atTop (𝓝 (∫ ω : Ω, ‖evalΩ ω x‖ ^ 2 ∂(μ_inf : Measure Ω))) :=
      tendsto_integral_real_of_tendsto_prob hμ_lim (((hΩ_eval x).norm).pow 2)
    refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp only [μ_seq]
    rw [integral_discreteProbMeasure]
    simpa [τ, one_div, smul_eq_mul] using hJL_sq_le (φ_sub m) x
  -- `L^2(μ_inf)` quotient basis, tight frame `u₀`, and equality `q = n`:
  obtain ⟨V_inf, q, y_bas, hq_rk, hq_add, hV_mem, hy_orth, htr_y⟩ :=
    exists_l2_quotient_orthonormal_trace hΩ_eval hΩ_norm μ_inf L_inf.toLinearMap fun x hx0 ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ((hL_inf_l2 x).trans_eq hx0) (sq_nonneg _)))
  clear hq_rk
  have hq_le_n : q ≤ n := by omega
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hq_zero : q = 0 := by omega
    subst hq_zero
    rw [hL_inf_trace, Finset.univ_eq_empty, Finset.sum_empty] at htr_y
    exact hδ_pos.ne' (RCLike.ofReal_eq_zero.mp htr_y)
  let u₀ : Ω → EuclideanSpace 𝕜 (Fin q) := fun ω ↦ WithLp.toLp 2 fun r : Fin q ↦ evalΩ ω (y_bas r)
  have hu₀_cont : Continuous u₀ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ 𝕜)).comp (continuous_pi fun r ↦ hΩ_eval (y_bas r))
  have hu₀_tight : HasIntegralTightFrame 𝕜 μ_inf u₀ := by
    rw [hasIntegralTightFrame_iff]; intro z; ext r
    have hg_cont : Continuous (fun ω : Ω ↦ ⟪u₀ ω, z⟫_𝕜 • u₀ ω) :=
      (Continuous.inner (𝕜 := 𝕜) hu₀_cont continuous_const).smul hu₀_cont
    rw [integral_euclidean_apply hg_cont r]
    have hcoord_eq : (fun ω : Ω ↦ (⟪u₀ ω, z⟫_𝕜 • u₀ ω) r) =
        fun ω : Ω ↦ ∑ s : Fin q, z s * (conj (evalΩ ω (y_bas s)) * evalΩ ω (y_bas r)) := by
      ext ω
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp [u₀]; ring
    rw [hcoord_eq, integral_finset_sum']
    · have hterm (s : Fin q) :
          (∫ ω : Ω, z s * (conj (evalΩ ω (y_bas s)) * evalΩ ω (y_bas r)) ∂(μ_inf : Measure Ω)) =
            if s = r then z s else 0 := by
        rw [integral_const_mul, hy_orth s r]; split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr]) (by simp)]; simp
    · intro s _
      exact (integrable_of_continuous_compact'
        ((continuous_star.comp (hΩ_eval (y_bas s))).mul (hΩ_eval (y_bas r)))).const_mul (z s)
  have hdisc_pair_tendsto (x z : X) :
      Filter.Tendsto
        (fun m ↦ ∑ j : Fin (N_seq (φ_sub m)),
          (p_seq (φ_sub m) j : 𝕜) * conj (evalΩ (f_seq (φ_sub m) j) x) *
            evalΩ (f_seq (φ_sub m) j) (L_seq (φ_sub m) z))
        Filter.atTop
        (𝓝 (∫ ω : Ω, conj (evalΩ ω x) * evalΩ ω (L_inf z) ∂(μ_inf : Measure Ω))) := by
    let main_seq : ℕ → 𝕜 := fun m ↦
      ∫ ω : Ω, conj (evalΩ ω x) * evalΩ ω (L_inf z) ∂(μ_seq (φ_sub m) : Measure Ω)
    have hmain_lim := tendsto_integral_rclike_of_tendsto_prob hμ_lim
      ((continuous_star.comp (hΩ_eval x)).mul (hΩ_eval (L_inf z)))
    let rem_seq : ℕ → 𝕜 := fun m ↦
      ∑ j : Fin (N_seq (φ_sub m)),
        (p_seq (φ_sub m) j : 𝕜) * conj (evalΩ (f_seq (φ_sub m) j) x) *
          evalΩ (f_seq (φ_sub m) j) (L_seq (φ_sub m) z - L_inf z)
    have hrem_lim : Filter.Tendsto rem_seq Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hLz_lim : Filter.Tendsto (fun m ↦ ‖x‖ * ‖L_seq (φ_sub m) z - L_inf z‖)
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun m ↦ L_seq (φ_sub m) z - L_inf z) Filter.atTop (𝓝 0) := by
          simpa using (((ContinuousLinearMap.apply 𝕜 X z).continuous.tendsto L_inf).comp
            hL_lim).sub_const (L_inf z)
        simpa using h1.norm.const_mul ‖x‖
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hLz_lim
      dsimp [rem_seq]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin (N_seq (φ_sub m)),
            ‖(p_seq (φ_sub m) j : 𝕜) * conj (evalΩ (f_seq (φ_sub m) j) x) *
              evalΩ (f_seq (φ_sub m) j) (L_seq (φ_sub m) z - L_inf z)‖
          ≤ ∑ j : Fin (N_seq (φ_sub m)),
              p_seq (φ_sub m) j * (‖x‖ * ‖L_seq (φ_sub m) z - L_inf z‖) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hp_nonneg _ _),
                RCLike.norm_conj, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hΩ_norm _ x) (hΩ_norm _ _)
                (norm_nonneg _) (norm_nonneg _)) (hp_nonneg _ _)
        _ = ‖x‖ * ‖L_seq (φ_sub m) z - L_inf z‖ := by
            rw [← Finset.sum_mul, hp_sum (φ_sub m), one_mul]
    have hsplit (m : ℕ) :
        (∑ j : Fin (N_seq (φ_sub m)),
          (p_seq (φ_sub m) j : 𝕜) * conj (evalΩ (f_seq (φ_sub m) j) x) *
            evalΩ (f_seq (φ_sub m) j) (L_seq (φ_sub m) z)) = main_seq m + rem_seq m := by
      dsimp [main_seq, rem_seq]
      rw [integral_discreteProbMeasure, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.real_smul_eq_coe_mul, map_sub]; ring
    simpa [hsplit] using hmain_lim.add hrem_lim
  have hdisc_expand (m : ℕ) (x z : X) :
      (∑ j : Fin (N_seq m),
        (p_seq m j : 𝕜) * conj (evalΩ (f_seq m j) x) * evalΩ (f_seq m j) (L_seq m z)) =
      ∑ j : Fin (N_seq m), ∑ k : Fin (N_seq m),
        (p_seq m j : 𝕜) * (p_seq m k : 𝕜) * c_mat m j k *
          (conj (evalΩ (f_seq m j) x) * evalΩ (f_seq m k) z) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hJL_expand m j z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have htrace_disc_expand (m : ℕ) :
      (∑ r : Fin q, ∑ j : Fin (N_seq m),
        (p_seq m j : 𝕜) * conj (evalΩ (f_seq m j) (y_bas r)) *
          evalΩ (f_seq m j) (L_seq m (y_bas r))) =
      ∑ j : Fin (N_seq m), ∑ k : Fin (N_seq m),
        (p_seq m j : 𝕜) * (p_seq m k : 𝕜) * c_mat m j k *
          ⟪u₀ (f_seq m j), u₀ (f_seq m k)⟫_𝕜 := by
    simp_rw [hdisc_expand m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, PiLp.inner_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hg_pair_cont : Continuous (fun p : Ω × Ω ↦ ‖⟪u₀ p.2, u₀ p.1⟫_𝕜‖) :=
    (Continuous.inner (𝕜 := 𝕜) (hu₀_cont.comp continuous_snd) (hu₀_cont.comp continuous_fst)).norm
  have hprod_lim : Filter.Tendsto (fun m ↦ (μ_seq (φ_sub m)).prod (μ_seq (φ_sub m))) Filter.atTop
      (𝓝 (μ_inf.prod μ_inf)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ_inf, μ_inf)).comp (hμ_lim.prodMk_nhds hμ_lim)
  have hcoh_prod_lim := tendsto_integral_real_of_tendsto_prob hprod_lim hg_pair_cont
  have hre_trace_lim :
      Filter.Tendsto
        (fun m ↦ RCLike.re (∑ j : Fin (N_seq (φ_sub m)), ∑ k : Fin (N_seq (φ_sub m)),
          (p_seq (φ_sub m) j : 𝕜) * (p_seq (φ_sub m) k : 𝕜) * c_mat (φ_sub m) j k *
            ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜))
        Filter.atTop (𝓝 δ) := by
    have hsum_lim := tendsto_finset_sum (Finset.univ : Finset (Fin q)) fun r _ ↦
      hdisc_pair_tendsto (y_bas r) (y_bas r)
    have htr_y' : (∑ r : Fin q, ∫ ω : Ω,
        conj (evalΩ ω (y_bas r)) * evalΩ ω (L_inf (y_bas r)) ∂(μ_inf : Measure Ω)) = (δ : 𝕜) :=
      htr_y.symm.trans hL_inf_trace
    rw [htr_y'] at hsum_lim
    have hre := (RCLike.continuous_re.tendsto (δ : 𝕜)).comp hsum_lim
    rw [RCLike.ofReal_re] at hre
    exact hre.congr fun m ↦ congrArg RCLike.re (htrace_disc_expand (φ_sub m))
  have hδ_le_coh : δ ≤ ∫ p : Ω × Ω, ‖⟪u₀ p.2, u₀ p.1⟫_𝕜‖
      ∂((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) := by
    refine le_of_tendsto_of_tendsto hre_trace_lim hcoh_prod_lim
      (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp only [μ_seq]
    rw [integral_prod_discreteProbMeasure _ _ _ _ hg_pair_cont, map_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    dsimp only
    rw [smul_eq_mul, ← mul_assoc, show (p_seq (φ_sub m) j : 𝕜) * (p_seq (φ_sub m) k : 𝕜) *
        c_mat (φ_sub m) j k * ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜 =
      ((p_seq (φ_sub m) j * p_seq (φ_sub m) k : ℝ) : 𝕜) *
        (c_mat (φ_sub m) j k * ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜) by
        push_cast; ring, RCLike.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp_nonneg _ _) (hp_nonneg _ _))
    calc RCLike.re (c_mat (φ_sub m) j k * ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜)
        ≤ ‖c_mat (φ_sub m) j k * ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜‖ :=
          RCLike.re_le_norm _
      _ = ‖c_mat (φ_sub m) j k‖ * ‖⟪u₀ (f_seq (φ_sub m) k), u₀ (f_seq (φ_sub m) j)⟫_𝕜‖ := by
          rw [norm_mul, norm_inner_symm]
      _ ≤ 1 * ‖⟪u₀ (f_seq (φ_sub m) k), u₀ (f_seq (φ_sub m) j)⟫_𝕜‖ :=
          mul_le_mul_of_nonneg_right (hc_mat_norm _ j k) (norm_nonneg _)
      _ = ‖⟪u₀ (f_seq (φ_sub m) k), u₀ (f_seq (φ_sub m) j)⟫_𝕜‖ := one_mul _
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt2
    have hq1 : q = 1 := by omega
    have hcoh_le1 : ∫ p : Ω × Ω, ‖⟪u₀ p.2, u₀ p.1⟫_𝕜‖
        ∂((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) ≤ 1 := by
      have hprod_bound : ∫ p : Ω × Ω, ‖⟪u₀ p.2, u₀ p.1⟫_𝕜‖
          ∂((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) ≤
          ∫ p : Ω × Ω, ‖u₀ p.1‖ * ‖u₀ p.2‖
            ∂((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) :=
        integral_mono (integrable_of_continuous_compact' hg_pair_cont)
          (integrable_of_continuous_compact'
            ((hu₀_cont.norm.comp continuous_fst).mul (hu₀_cont.norm.comp continuous_snd)))
          fun p ↦ (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
      have hmul_eq : ∫ p : Ω × Ω, ‖u₀ p.1‖ * ‖u₀ p.2‖
          ∂((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) =
          (∫ ω : Ω, ‖u₀ ω‖ ∂(μ_inf : Measure Ω)) ^ 2 := by
        rw [ProbabilityMeasure.toMeasure_prod,
          integral_prod_mul (fun ω : Ω ↦ ‖u₀ ω‖) (fun ω : Ω ↦ ‖u₀ ω‖), sq]
      have hsq_le := hu₀_tight.sq_integral_norm_le hu₀_cont
      have hq1_real : (q : ℝ) = 1 := by exact_mod_cast hq1
      linarith
    linarith [hδ_gt1]
  have hcoh_le_q : ∫ p : Ω × Ω, ‖⟪u₀ p.2, u₀ p.1⟫_𝕜‖
      ∂((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) ≤
      konigTomczakBound 𝕜 q :=
    integral_frame_coherence_le_konigTomczakBound hq_ge2 hu₀_tight hu₀_cont
  have hq_eq_n : q = n := by
    by_contra hne
    have hlt : q < n := lt_of_le_of_ne hq_le_n hne
    linarith [konigTomczakBound_strictMono 𝕜 hq_pos hlt, hδ_le_coh, hcoh_le_q]
  subst q
  have hV_bot : V_inf = ⊥ := by
    have hfin0 : Module.finrank 𝕜 V_inf = 0 := by omega
    have _ : Subsingleton V_inf := Module.finrank_zero_iff.mp hfin0
    exact (Submodule.eq_bot_iff V_inf).mpr fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : V_inf) 0)
  have hcoh_eq_δ : (∫ p : Ω × Ω, ‖⟪u₀ p.2, u₀ p.1⟫_𝕜‖
      ∂((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))) = δ :=
    le_antisymm hcoh_le_q hδ_le_coh
  obtain ⟨_, hnorm_supp, w, hw_etf, hphase_supp, hfiber_meas⟩ :=
    integral_frame_coherence_eq_konigTomczakBound_imp hn hu₀_tight hu₀_cont hcoh_eq_δ
  let K₀ : Set Ω := (μ_inf : Measure Ω).support
  have hK₀_closed : IsClosed K₀ := Measure.isClosed_support
  have hK₀_ae : (μ_inf : Measure Ω) K₀ᶜ = 0 := Measure.measure_compl_support
  -- Define `T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` and prove lower inclusion:
  let T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    { toFun := fun ψ ↦ (√(n : ℝ))⁻¹ • WithLp.toLp 2 fun r : Fin n ↦ ψ (y_bas r)
      map_add' := fun _ _ ↦ by rw [← smul_add]; congr 1
      map_smul' := fun _ _ ↦ by rw [smul_comm]; congr 1 }
  have hT_ω (ω : Ω) : T (evalΩ ω) = (√(n : ℝ))⁻¹ • u₀ ω := rfl
  have hlow : convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
      T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
    have hrange : Set.range w ⊆ T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
      rintro _ ⟨j, rfl⟩
      let F_j : Set Ω :=
        {ω : Ω | u₀ ω ≠ 0 ∧ ∃ η : 𝕜, ‖η‖ = 1 ∧ (‖u₀ ω‖⁻¹ : ℝ) • u₀ ω = η • w j}
      have hmeas_pos : 0 < (μ_inf : Measure Ω) F_j := by
        rw [hfiber_meas j]; exact ENNReal.ofReal_pos.mpr (by positivity)
      have hne_inter : (F_j ∩ K₀).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : F_j ⊆ K₀ᶜ := fun ω hω hωK ↦ by
          have : ω ∈ F_j ∩ K₀ := ⟨hω, hωK⟩; rw [hemp] at this; exact this
        exact hmeas_pos.ne' (measure_mono_null hsub hK₀_ae)
      rcases hne_inter with ⟨ω_j, ⟨_, η_j, hη_j, hv_eq⟩, hω_K₀⟩
      have hT_eq : T (evalΩ ω_j) = η_j • w j := by
        rw [hT_ω, ← hnorm_supp ω_j hω_K₀]; exact hv_eq
      have hη_ne : η_j ≠ 0 := norm_ne_zero_iff.mp (by rw [hη_j]; exact one_ne_zero)
      refine ⟨η_j⁻¹ • evalΩ ω_j, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, hη_j, inv_one, one_mul]
        exact mem_closedBall_zero_iff.mp (hΩ_mem ω_j)
      · rw [map_smul, hT_eq, inv_smul_smul₀ hη_ne]
    have hconv_img : Convex ℝ (T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1) :=
      (convex_closedBall (0 : StrongDual 𝕜 X) 1).linear_image (T.restrictScalars ℝ)
    have hbal_img : Balanced 𝕜 (T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
      rintro c hc _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
      refine ⟨c • ψ, ?_, map_smul T c ψ⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      calc ‖c‖ * ‖ψ‖ ≤ 1 * 1 :=
            mul_le_mul hc (mem_closedBall_zero_iff.mp hψ) (norm_nonneg ψ) zero_le_one
        _ = 1 := one_mul 1
    exact convexHull_min (hbal_img.balancedHull_subset_of_subset hrange) hconv_img
  -- Fiber decomposition of `K₀` and proof that `L_inf = (δ / n) • id`:
  let C₀ : ℝ := (n : ℝ) / ((d : ℝ) * δ)
  let φ_w : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let η_fn : Fin d → Ω → 𝕜 := fun j ω ↦ ⟪w j, (√(n : ℝ))⁻¹ • u₀ ω⟫_𝕜
  have hη_cont (j : Fin d) : Continuous (η_fn j) :=
    Continuous.inner (𝕜 := 𝕜) continuous_const
      ((continuous_const : Continuous fun _ : Ω ↦ (√(n : ℝ))⁻¹).smul hu₀_cont)
  let A_fib : Fin d → Set Ω := fun j ↦ K₀ ∩ {ω : Ω | ‖η_fn j ω‖ = 1}
  have hA_meas (j : Fin d) : MeasurableSet (A_fib j) :=
    (hK₀_closed.inter (isClosed_eq (hη_cont j).norm continuous_const)).measurableSet
  have hA_char (j : Fin d) {ω : Ω} (hω : ω ∈ K₀) :
      ω ∈ A_fib j ↔ ∃ η : 𝕜, ‖η‖ = 1 ∧ (√(n : ℝ))⁻¹ • u₀ ω = η • w j := by
    let vω := (√(n : ℝ))⁻¹ • u₀ ω
    have hv_norm : ‖vω‖ = 1 := by
      dsimp [vω]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)),
        hnorm_supp ω hω, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne']
    constructor
    · rintro ⟨_, hnorm1⟩
      refine ⟨η_fn j ω, hnorm1, ?_⟩
      have hsq0 : ‖vω - η_fn j ω • w j‖ ^ 2 = 0 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_sub_left, inner_sub_right, inner_sub_right]
        simp only [map_sub, inner_self_eq_norm_sq, hv_norm, norm_smul, hw_etf.norm_eq_one j,
          one_pow]
        have h1 : ⟪vω, η_fn j ω • w j⟫_𝕜 = ((‖η_fn j ω‖ ^ 2 : ℝ) : 𝕜) := by
          rw [inner_smul_right, show ⟪vω, w j⟫_𝕜 = conj (η_fn j ω) from
            (inner_conj_symm _ _).symm, mul_comm, RCLike.conj_mul, RCLike.ofReal_pow]
        have h2 : ⟪η_fn j ω • w j, vω⟫_𝕜 = ((‖η_fn j ω‖ ^ 2 : ℝ) : 𝕜) := by
          rw [inner_smul_left]; change conj (η_fn j ω) * η_fn j ω = _
          rw [RCLike.conj_mul, RCLike.ofReal_pow]
        rw [h1, h2, hnorm1]; simp
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    · rintro ⟨η, hη, hv_eq⟩
      refine ⟨hω, ?_⟩
      dsimp [η_fn]
      rw [hv_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hw_etf.norm_eq_one j,
        RCLike.ofReal_one, one_pow, mul_one, hη]
  have hu_on_A (j : Fin d) {ω : Ω} (hω : ω ∈ A_fib j) :
      u₀ ω = √(n : ℝ) • (η_fn j ω • w j) := by
    rcases (hA_char j hω.1).mp hω with ⟨η, _, hv_eq⟩
    have hη_eq : η_fn j ω = η := by
      change ⟪w j, (√(n : ℝ))⁻¹ • u₀ ω⟫_𝕜 = η
      rw [hv_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hw_etf.norm_eq_one j,
        RCLike.ofReal_one, one_pow, mul_one]
    rw [hη_eq, ← hv_eq, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_smul]
  have hA_disj :
      Set.Pairwise (↑(Finset.univ : Finset (Fin d))) (Function.onFun Disjoint A_fib) := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h₁ h₂
    rcases (hA_char j₁ h₁.1).mp h₁ with ⟨η₁, hη₁, hv₁⟩
    rcases (hA_char j₂ h₂.1).mp h₂ with ⟨η₂, hη₂, hv₂⟩
    have heq : η₁ • w j₁ = η₂ • w j₂ := hv₁.symm.trans hv₂
    have hcoh : ‖⟪η₁ • w j₁, η₂ • w j₂⟫_𝕜‖ = φ_w := by
      rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hη₁, hη₂,
        one_mul, one_mul, hw_etf.norm_inner_of_ne hne]
    rw [heq, inner_self_eq_norm_sq_to_K, norm_smul, hη₂, hw_etf.norm_eq_one j₂, one_mul,
      RCLike.ofReal_one, one_pow, norm_one] at hcoh
    linarith [hφ_lt1]
  have hA_union : (⋃ j ∈ (Finset.univ : Finset (Fin d)), A_fib j) = K₀ := by
    ext ω; refine ⟨fun h ↦ ?_, fun hω ↦ ?_⟩
    · obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp h; exact hj.1
    · obtain ⟨j, η, hη, hv_eq⟩ := hphase_supp ω hω
      rw [hnorm_supp ω hω] at hv_eq
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, (hA_char j hω).mpr ⟨η, hη, hv_eq⟩⟩
  have hA_meas_eq (j : Fin d) :
      (μ_inf : Measure Ω) (A_fib j) = ENNReal.ofReal (1 / (d : ℝ)) := by
    let F_j : Set Ω := {ω : Ω | u₀ ω ≠ 0 ∧ ∃ η : 𝕜, ‖η‖ = 1 ∧ (‖u₀ ω‖⁻¹ : ℝ) • u₀ ω = η • w j}
    have hinter : F_j ∩ K₀ = A_fib j := by
      ext ω; simp only [Set.mem_inter_iff]
      refine ⟨fun ⟨⟨_, η, hη, hv⟩, hωK⟩ ↦ ?_, fun hωA ↦ ?_⟩
      · rw [hnorm_supp ω hωK] at hv; exact (hA_char j hωK).mpr ⟨η, hη, hv⟩
      · rcases (hA_char j hωA.1).mp hωA with ⟨η, hη, hv⟩
        have hnz : u₀ ω ≠ 0 := by
          rw [← norm_ne_zero_iff, hnorm_supp ω hωA.1]; exact (Real.sqrt_pos.mpr hn_pos).ne'
        exact ⟨⟨hnz, η, hη, by rwa [hnorm_supp ω hωA.1]⟩, hωA.1⟩
    have hdiff0 : (μ_inf : Measure Ω) (F_j \ (F_j ∩ K₀)) = 0 :=
      measure_mono_null (by intro ω h hK; exact h.2 ⟨h.1, hK⟩) hK₀_ae
    have hmeq : (μ_inf : Measure Ω) F_j = (μ_inf : Measure Ω) (A_fib j) := by
      rw [← hinter]
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc (μ_inf : Measure Ω) F_j
          ≤ (μ_inf : Measure Ω) ((F_j ∩ K₀) ∪ (F_j \ (F_j ∩ K₀))) :=
            measure_mono fun ω hω ↦ by
              by_cases hK : ω ∈ K₀
              · exact Or.inl ⟨hω, hK⟩
              · exact Or.inr ⟨hω, fun h ↦ hK h.2⟩
        _ ≤ (μ_inf : Measure Ω) (F_j ∩ K₀) + (μ_inf : Measure Ω) (F_j \ (F_j ∩ K₀)) :=
            measure_union_le _ _
        _ = (μ_inf : Measure Ω) (F_j ∩ K₀) := by rw [hdiff0, add_zero]
    rw [← hmeq, hfiber_meas j]
  have hA_real_eq (j : Fin d) : (μ_inf : Measure Ω).real (A_fib j) = 1 / (d : ℝ) := by
    rw [Measure.real, hA_meas_eq j, ENNReal.toReal_ofReal (by positivity)]
  let r₀ : ℝ := (n : ℝ) * φ_w
  have hr₀_pos : 0 < r₀ := mul_pos hn_pos hφ_pos
  have hr₀_on_K₀ {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ K₀) (h₂ : ω₂ ∈ K₀) : r₀ ≤ ‖⟪u₀ ω₂, u₀ ω₁⟫_𝕜‖ := by
    have hmem₁ : ω₁ ∈ ⋃ j ∈ (Finset.univ : Finset (Fin d)), A_fib j := by rwa [hA_union]
    have hmem₂ : ω₂ ∈ ⋃ j ∈ (Finset.univ : Finset (Fin d)), A_fib j := by rwa [hA_union]
    obtain ⟨j₁, _, hj₁⟩ := Set.mem_iUnion₂.mp hmem₁
    obtain ⟨j₂, _, hj₂⟩ := Set.mem_iUnion₂.mp hmem₂
    have hη₁ : ‖η_fn j₁ ω₁‖ = 1 := hj₁.2
    have hη₂ : ‖η_fn j₂ ω₂‖ = 1 := hj₂.2
    rw [hu_on_A j₁ hj₁, hu_on_A j₂ hj₂,
      ← algebraMap_smul 𝕜 √(n : ℝ), ← algebraMap_smul 𝕜 √(n : ℝ),
      RCLike.algebraMap_eq_ofReal, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    simp only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg n),
      RCLike.norm_conj, hη₁, hη₂, one_mul]
    rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le]
    by_cases hjj : j₂ = j₁
    · subst hjj
      rw [inner_self_eq_norm_sq_to_K, hw_etf.norm_eq_one j₂, RCLike.ofReal_one, one_pow,
        norm_one, mul_one]
      dsimp [r₀]; nlinarith [hφ_lt1]
    · rw [hw_etf.norm_inner_of_ne hjj]
  let χ_cut : Ω × Ω → ℝ := fun p ↦ min 1 (max 0 (2 * ‖⟪u₀ p.2, u₀ p.1⟫_𝕜‖ / r₀ - 1))
  have hχ_cont : Continuous χ_cut :=
    continuous_const.min (continuous_const.max
      (((continuous_const.mul hg_pair_cont).div_const r₀).sub continuous_const))
  have hχ_eq_one_K₀ {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ K₀) (h₂ : ω₂ ∈ K₀) : χ_cut (ω₁, ω₂) = 1 := by
    have hge1 : 1 ≤ 2 * ‖⟪u₀ ω₂, u₀ ω₁⟫_𝕜‖ / r₀ - 1 := by
      rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hr₀_pos]
      linarith [hr₀_on_K₀ h₁ h₂]
    dsimp [χ_cut]; rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
  have h1χ_int_zero : ∫ p : Ω × Ω, (1 - χ_cut p)
      ∂((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) = 0 := by
    have hcompl0 : ((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))
        (K₀ ×ˢ K₀)ᶜ = 0 := by
      have hsub : (K₀ ×ˢ K₀)ᶜ ⊆ (K₀ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ K₀ᶜ) := by
        rintro ⟨ω₁, ω₂⟩ hnot
        by_cases h₁ : ω₁ ∈ K₀
        · exact Or.inr ⟨trivial, fun h₂ ↦ hnot ⟨h₁, h₂⟩⟩
        · exact Or.inl ⟨h₁, trivial⟩
      refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq ?_))
      rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod, Measure.prod_prod, hK₀_ae]; simp
    have hae : (fun p : Ω × Ω ↦ 1 - χ_cut p) =ᵐ[((μ_inf.prod μ_inf :
        ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω))] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (by
        intro p hp hmem; apply hp
        change 1 - χ_cut (p.1, p.2) = 0
        rw [hχ_eq_one_K₀ hmem.1 hmem.2, sub_self]) hcompl0
    exact integral_eq_zero_of_ae hae
  have hdef_sq_tendsto :
      Filter.Tendsto
        (fun m ↦ ∑ j : Fin (N_seq (φ_sub m)), ∑ k : Fin (N_seq (φ_sub m)),
          p_seq (φ_sub m) j * p_seq (φ_sub m) k *
            ‖c_mat (φ_sub m) j k -
              cutoffScalarSign u₀ r₀ (f_seq (φ_sub m) j, f_seq (φ_sub m) k)‖ ^ 2)
        Filter.atTop (𝓝 0) := by
    let err_seq : ℕ → ℝ := fun m ↦
      (8 / r₀) *
        ((∫ p : Ω × Ω, ‖⟪u₀ p.2, u₀ p.1⟫_𝕜‖
            ∂(((μ_seq (φ_sub m)).prod (μ_seq (φ_sub m)) : ProbabilityMeasure (Ω × Ω)) :
              Measure (Ω × Ω))) -
          RCLike.re (∑ j : Fin (N_seq (φ_sub m)), ∑ k : Fin (N_seq (φ_sub m)),
            (p_seq (φ_sub m) j : 𝕜) * (p_seq (φ_sub m) k : 𝕜) * c_mat (φ_sub m) j k *
              ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜)) +
        4 * ∫ p : Ω × Ω, (1 - χ_cut p)
          ∂(((μ_seq (φ_sub m)).prod (μ_seq (φ_sub m)) : ProbabilityMeasure (Ω × Ω)) :
            Measure (Ω × Ω))
    have h1χ_cont : Continuous (fun p : Ω × Ω ↦ 1 - χ_cut p) :=
      (continuous_const : Continuous fun _ : Ω × Ω ↦ (1 : ℝ)).sub hχ_cont
    have herr_lim : Filter.Tendsto err_seq Filter.atTop (𝓝 0) := by
      have h1χ_lim := tendsto_integral_real_of_tendsto_prob hprod_lim h1χ_cont
      rw [h1χ_int_zero] at h1χ_lim
      have hsub_lim := hcoh_prod_lim.sub hre_trace_lim
      rw [hcoh_eq_δ, sub_self] at hsub_lim
      simpa [err_seq] using (hsub_lim.const_mul (8 / r₀)).add (h1χ_lim.const_mul 4)
    refine squeeze_zero (fun m ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hp_nonneg _ _) (hp_nonneg _ _)) (sq_nonneg _)) (fun m ↦ ?_) herr_lim
    dsimp only [err_seq, μ_seq]
    rw [integral_prod_discreteProbMeasure _ _ _ _ hg_pair_cont,
      integral_prod_discreteProbMeasure _ _ _ _ h1χ_cont,
      map_sum]
    simp_rw [map_sum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have hpt := norm_sub_cutoffScalarSign_sq_le u₀ hr₀_pos
      (f_seq (φ_sub m) j, f_seq (φ_sub m) k) (hc_mat_norm (φ_sub m) j k)
    have hre_pull :
        RCLike.re ((p_seq (φ_sub m) j : 𝕜) * (p_seq (φ_sub m) k : 𝕜) * c_mat (φ_sub m) j k *
          ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜) =
        p_seq (φ_sub m) j * p_seq (φ_sub m) k *
          RCLike.re (c_mat (φ_sub m) j k *
            ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜) := by
      rw [show (p_seq (φ_sub m) j : 𝕜) * (p_seq (φ_sub m) k : 𝕜) * c_mat (φ_sub m) j k *
          ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜 =
        ((p_seq (φ_sub m) j * p_seq (φ_sub m) k : ℝ) : 𝕜) *
          (c_mat (φ_sub m) j k * ⟪u₀ (f_seq (φ_sub m) j), u₀ (f_seq (φ_sub m) k)⟫_𝕜) by
          push_cast; ring, RCLike.re_ofReal_mul]
    rw [hre_pull]
    dsimp only [χ_cut] at hpt ⊢
    have hmul_pt := mul_le_mul_of_nonneg_left hpt
      (mul_nonneg (hp_nonneg (φ_sub m) j) (hp_nonneg (φ_sub m) k))
    linarith
  have hdef_l1_tendsto :
      Filter.Tendsto
        (fun m ↦ ∑ j : Fin (N_seq (φ_sub m)), ∑ k : Fin (N_seq (φ_sub m)),
          p_seq (φ_sub m) j * p_seq (φ_sub m) k *
            ‖c_mat (φ_sub m) j k -
              cutoffScalarSign u₀ r₀ (f_seq (φ_sub m) j, f_seq (φ_sub m) k)‖)
        Filter.atTop (𝓝 0) := by
    have hsqrt := hdef_sq_tendsto.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine squeeze_zero (fun m ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hp_nonneg _ _) (hp_nonneg _ _)) (norm_nonneg _))
      (fun m ↦ Real.le_sqrt_of_sq_le ?_) hsqrt
    let idx := Fin (N_seq (φ_sub m)) × Fin (N_seq (φ_sub m))
    let wt : idx → ℝ := fun q ↦ p_seq (φ_sub m) q.1 * p_seq (φ_sub m) q.2
    let err : idx → ℝ := fun q ↦
      ‖c_mat (φ_sub m) q.1 q.2 -
        cutoffScalarSign u₀ r₀ (f_seq (φ_sub m) q.1, f_seq (φ_sub m) q.2)‖
    have hwt0 (q : idx) : 0 ≤ wt q := mul_nonneg (hp_nonneg _ _) (hp_nonneg _ _)
    have hwt1 : ∑ q : idx, wt q = 1 := by
      dsimp [wt]
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hp_sum (φ_sub m), one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun q : idx ↦ √(wt q)) (fun q : idx ↦ √(wt q) * err q)
    have hlhs : (∑ q : idx, √(wt q) * (√(wt q) * err q)) = ∑ q : idx, wt q * err q :=
      Finset.sum_congr rfl fun q _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hwt0 q)]
    have hrhs1 : ∑ q : idx, √(wt q) ^ 2 = 1 :=
      (Finset.sum_congr rfl fun q _ ↦ Real.sq_sqrt (hwt0 q)).trans hwt1
    have hrhs2 : ∑ q : idx, (√(wt q) * err q) ^ 2 = ∑ q : idx, wt q * (err q) ^ 2 :=
      Finset.sum_congr rfl fun q _ ↦ by rw [mul_pow, Real.sq_sqrt (hwt0 q)]
    rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
    dsimp [idx, wt, err] at hcs
    simpa [Fintype.sum_prod_type] using hcs
  have hsign_int_K₀ {ω₁ : Ω} (hω₁ : ω₁ ∈ K₀) :
      (∫ ω₂ : Ω, cutoffScalarSign u₀ r₀ (ω₁, ω₂) • u₀ ω₂ ∂(μ_inf : Measure Ω)) =
        ((δ / (n : ℝ) : ℝ) : 𝕜) • u₀ ω₁ := by
    have hmem₁ : ω₁ ∈ ⋃ s₁ ∈ (Finset.univ : Finset (Fin d)), A_fib s₁ := by rwa [hA_union]
    obtain ⟨s₁, _, hs₁⟩ := Set.mem_iUnion₂.mp hmem₁
    have hf_cont : Continuous (fun ω₂ : Ω ↦ cutoffScalarSign u₀ r₀ (ω₁, ω₂) • u₀ ω₂) :=
      ((continuous_cutoffScalarSign hu₀_cont hr₀_pos).comp
        (continuous_const.prodMk continuous_id)).smul hu₀_cont
    have hf_int : Integrable (fun ω₂ : Ω ↦ cutoffScalarSign u₀ r₀ (ω₁, ω₂) • u₀ ω₂)
        (μ_inf : Measure Ω) := integrable_of_continuous_compact' hf_cont
    have hK₀_mem_ae : ∀ᵐ ω ∂(μ_inf : Measure Ω), ω ∈ K₀ := Measure.support_mem_ae
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
      (by filter_upwards [hK₀_mem_ae] with ω hω hnot; exact (hnot hω).elim),
      ← hA_union,
      integral_biUnion_finset Finset.univ (fun s₂ _ ↦ hA_meas s₂) hA_disj
        fun _ _ ↦ hf_int.integrableOn]
    have hterm (s₂ : Fin d) :
        (∫ ω₂ in A_fib s₂, cutoffScalarSign u₀ r₀ (ω₁, ω₂) • u₀ ω₂ ∂(μ_inf : Measure Ω)) =
          ((1 / (d : ℝ) : ℝ) : 𝕜) •
            (√(n : ℝ) • (η_fn s₁ ω₁ • (scalarSign ⟪w s₁, w s₂⟫_𝕜 • w s₂))) := by
      have hcongr :
          (∫ ω₂ in A_fib s₂, cutoffScalarSign u₀ r₀ (ω₁, ω₂) • u₀ ω₂ ∂(μ_inf : Measure Ω)) =
            ∫ _ω₂ in A_fib s₂,
              (√(n : ℝ) • (η_fn s₁ ω₁ • (scalarSign ⟪w s₁, w s₂⟫_𝕜 • w s₂)))
                ∂(μ_inf : Measure Ω) := by
        refine setIntegral_congr_fun (hA_meas s₂) fun ω₂ hω₂ ↦ ?_
        have hcut1 : cutoffScalarSign u₀ r₀ (ω₁, ω₂) = scalarSign ⟪u₀ ω₁, u₀ ω₂⟫_𝕜 := by
          rw [cutoffScalarSign_apply]
          change ((χ_cut (ω₁, ω₂) : ℝ) : 𝕜) * _ = _
          rw [hχ_eq_one_K₀ hω₁ hω₂.1, RCLike.ofReal_one, one_mul]
        rw [hcut1, hu_on_A s₁ hs₁, hu_on_A s₂ hω₂]
        have hinner : ⟪√(n : ℝ) • (η_fn s₁ ω₁ • w s₁), √(n : ℝ) • (η_fn s₂ ω₂ • w s₂)⟫_𝕜 =
            ((n : ℝ) : 𝕜) * ((conj (η_fn s₁ ω₁) * η_fn s₂ ω₂) * ⟪w s₁, w s₂⟫_𝕜) := by
          rw [← algebraMap_smul 𝕜 √(n : ℝ), ← algebraMap_smul 𝕜 √(n : ℝ),
            RCLike.algebraMap_eq_ofReal, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
          have hnsq : (√(n : ℝ) : 𝕜) * (√(n : ℝ) : 𝕜) = ((n : ℝ) : 𝕜) := by
            rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hn_pos.le]
          linear_combination ((conj (η_fn s₁ ω₁) * η_fn s₂ ω₂) * ⟪w s₁, w s₂⟫_𝕜) * hnsq
        have hunit_prod : ‖conj (η_fn s₁ ω₁) * η_fn s₂ ω₂‖ = 1 := by
          rw [norm_mul, RCLike.norm_conj, hs₁.2, hω₂.2, mul_one]
        have hw_ne : ⟪w s₁, w s₂⟫_𝕜 ≠ 0 := by
          by_cases h12 : s₁ = s₂
          · subst h12
            rw [inner_self_eq_norm_sq_to_K, hw_etf.norm_eq_one s₁]
            simp
          · intro h0
            have hnorm0 := hw_etf.norm_inner_of_ne h12
            rw [h0, norm_zero] at hnorm0
            linarith [Matrix.welchMaxCoherence_pos 𝕜 n]
        have hsgn : scalarSign ⟪√(n : ℝ) • (η_fn s₁ ω₁ • w s₁),
            √(n : ℝ) • (η_fn s₂ ω₂ • w s₂)⟫_𝕜 =
            (conj (η_fn s₂ ω₂) * η_fn s₁ ω₁) * scalarSign ⟪w s₁, w s₂⟫_𝕜 := by
          rw [hinner, scalarSign_mul_ofReal_pos hn_pos,
            scalarSign_mul_of_norm_eq_one hunit_prod hw_ne, star_mul', ← RCLike.star_def,
            star_star, RCLike.star_def]
          ring
        have hη2_cancel : conj (η_fn s₂ ω₂) * η_fn s₂ ω₂ = 1 := by
          rw [RCLike.conj_mul, hω₂.2, RCLike.ofReal_one, one_pow]
        rw [hsgn]
        simp only [← algebraMap_smul 𝕜 √(n : ℝ), RCLike.algebraMap_eq_ofReal, smul_smul]
        congr 1
        linear_combination ((√(n : ℝ) : ℝ) : 𝕜) * (η_fn s₁ ω₁ * scalarSign ⟪w s₁, w s₂⟫_𝕜) *
          hη2_cancel
      rw [hcongr, setIntegral_const, hA_real_eq s₂, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
    simp_rw [hterm, ← Finset.smul_sum]
    have hsign_w : (C₀ : 𝕜) • ∑ s₂ : Fin d, scalarSign ⟪w s₁, w s₂⟫_𝕜 • w s₂ = w s₁ :=
      (hw_etf.eq_smul_sum_scalarSign hn s₁).symm
    have hsum_w : ∑ s₂ : Fin d, scalarSign ⟪w s₁, w s₂⟫_𝕜 • w s₂ =
        ((((d : ℝ) * δ / (n : ℝ) : ℝ) : 𝕜)) • w s₁ := by
      have hinv : (((d : ℝ) * δ / (n : ℝ) : ℝ) : 𝕜) * (C₀ : 𝕜) = 1 := by
        rw [← RCLike.ofReal_mul]
        have hr : ((d : ℝ) * δ / (n : ℝ)) * C₀ = 1 := by
          dsimp [C₀]; field_simp [hn_pos.ne', hd_pos.ne', hδ_pos.ne']
        rw [hr, RCLike.ofReal_one]
      calc ∑ s₂ : Fin d, scalarSign ⟪w s₁, w s₂⟫_𝕜 • w s₂
          = ((((d : ℝ) * δ / (n : ℝ) : ℝ) : 𝕜) * (C₀ : 𝕜)) •
              ∑ s₂ : Fin d, scalarSign ⟪w s₁, w s₂⟫_𝕜 • w s₂ := by rw [hinv, one_smul]
        _ = (((d : ℝ) * δ / (n : ℝ) : ℝ) : 𝕜) • w s₁ := by rw [mul_smul, hsign_w]
    simp only [hsum_w, hu_on_A s₁ hs₁, ← algebraMap_smul 𝕜 √(n : ℝ),
      RCLike.algebraMap_eq_ofReal, smul_smul]
    congr 1
    have hd_k : ((1 / (d : ℝ) : ℝ) : 𝕜) * (((d : ℝ) * δ / (n : ℝ) : ℝ) : 𝕜) =
        ((δ / (n : ℝ) : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul]; congr 1; field_simp [hd_pos.ne', hn_pos.ne']
    linear_combination ((√(n : ℝ) : ℝ) : 𝕜) * η_fn s₁ ω₁ * hd_k
  have hL_inf_eq : L_inf = ((δ / (n : ℝ) : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 X := by
    have hmat_elem (r₁ r₂ : Fin n) :
        (∫ ω : Ω, conj (evalΩ ω (y_bas r₁)) * evalΩ ω (L_inf (y_bas r₂)) ∂(μ_inf : Measure Ω)) =
          ((δ / (n : ℝ) : ℝ) : 𝕜) * if r₁ = r₂ then 1 else 0 := by
      let F_ker : Ω × Ω → 𝕜 := fun p ↦
        cutoffScalarSign u₀ r₀ p * (conj ((u₀ p.1) r₁) * (u₀ p.2) r₂)
      have hF_cont : Continuous F_ker :=
        (continuous_cutoffScalarSign hu₀_cont hr₀_pos).mul
          ((continuous_star.comp ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) r₁).comp
            (hu₀_cont.comp continuous_fst))).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) r₂).comp
              (hu₀_cont.comp continuous_snd)))
      have hcut_lim := tendsto_integral_rclike_of_tendsto_prob hprod_lim hF_cont
      have hdiff_lim :
          Filter.Tendsto
            (fun m ↦
              (∑ j : Fin (N_seq (φ_sub m)),
                (p_seq (φ_sub m) j : 𝕜) * conj (evalΩ (f_seq (φ_sub m) j) (y_bas r₁)) *
                  evalΩ (f_seq (φ_sub m) j) (L_seq (φ_sub m) (y_bas r₂))) -
              ∫ p : Ω × Ω, F_ker p
                ∂(((μ_seq (φ_sub m)).prod (μ_seq (φ_sub m)) : ProbabilityMeasure (Ω × Ω)) :
                  Measure (Ω × Ω)))
            Filter.atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound_lim := hdef_l1_tendsto.const_mul (‖y_bas r₁‖ * ‖y_bas r₂‖)
        rw [mul_zero] at hbound_lim
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hbound_lim
        rw [hdisc_expand (φ_sub m), integral_prod_discreteProbMeasure _ _ _ _ hF_cont]
        simp_rw [Finset.smul_sum, RCLike.real_smul_eq_coe_mul, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin (N_seq (φ_sub m)),
              ‖∑ k : Fin (N_seq (φ_sub m)),
                ((p_seq (φ_sub m) j : 𝕜) * (p_seq (φ_sub m) k : 𝕜) * c_mat (φ_sub m) j k *
                  (conj (evalΩ (f_seq (φ_sub m) j) (y_bas r₁)) *
                    evalΩ (f_seq (φ_sub m) k) (y_bas r₂)) -
                (p_seq (φ_sub m) j : 𝕜) * ((p_seq (φ_sub m) k : 𝕜) *
                  F_ker (f_seq (φ_sub m) j, f_seq (φ_sub m) k)))‖
            ≤ ∑ j : Fin (N_seq (φ_sub m)), ∑ k : Fin (N_seq (φ_sub m)),
                ‖y_bas r₁‖ * ‖y_bas r₂‖ *
                  (p_seq (φ_sub m) j * p_seq (φ_sub m) k *
                    ‖c_mat (φ_sub m) j k -
                      cutoffScalarSign u₀ r₀ (f_seq (φ_sub m) j, f_seq (φ_sub m) k)‖) := by
              refine Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun k _ ↦ ?_)
              have halg :
                  (p_seq (φ_sub m) j : 𝕜) * (p_seq (φ_sub m) k : 𝕜) * c_mat (φ_sub m) j k *
                      (conj (evalΩ (f_seq (φ_sub m) j) (y_bas r₁)) *
                        evalΩ (f_seq (φ_sub m) k) (y_bas r₂)) -
                    (p_seq (φ_sub m) j : 𝕜) * ((p_seq (φ_sub m) k : 𝕜) *
                      F_ker (f_seq (φ_sub m) j, f_seq (φ_sub m) k)) =
                  (p_seq (φ_sub m) j : 𝕜) * (p_seq (φ_sub m) k : 𝕜) *
                    (c_mat (φ_sub m) j k -
                      cutoffScalarSign u₀ r₀ (f_seq (φ_sub m) j, f_seq (φ_sub m) k)) *
                    (conj (evalΩ (f_seq (φ_sub m) j) (y_bas r₁)) *
                      evalΩ (f_seq (φ_sub m) k) (y_bas r₂)) := by
                dsimp [F_ker, u₀]; ring
              rw [halg, norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal,
                RCLike.norm_ofReal, abs_of_nonneg (hp_nonneg _ _), abs_of_nonneg (hp_nonneg _ _),
                RCLike.norm_conj]
              have hyb : ‖evalΩ (f_seq (φ_sub m) j) (y_bas r₁)‖ *
                  ‖evalΩ (f_seq (φ_sub m) k) (y_bas r₂)‖ ≤ ‖y_bas r₁‖ * ‖y_bas r₂‖ :=
                mul_le_mul (hΩ_norm _ _) (hΩ_norm _ _) (norm_nonneg _) (norm_nonneg _)
              calc p_seq (φ_sub m) j * p_seq (φ_sub m) k *
                    ‖c_mat (φ_sub m) j k -
                      cutoffScalarSign u₀ r₀ (f_seq (φ_sub m) j, f_seq (φ_sub m) k)‖ *
                    (‖evalΩ (f_seq (φ_sub m) j) (y_bas r₁)‖ *
                      ‖evalΩ (f_seq (φ_sub m) k) (y_bas r₂)‖)
                  ≤ p_seq (φ_sub m) j * p_seq (φ_sub m) k *
                    ‖c_mat (φ_sub m) j k -
                      cutoffScalarSign u₀ r₀ (f_seq (φ_sub m) j, f_seq (φ_sub m) k)‖ *
                    (‖y_bas r₁‖ * ‖y_bas r₂‖) :=
                    mul_le_mul_of_nonneg_left hyb
                      (mul_nonneg (mul_nonneg (hp_nonneg _ _) (hp_nonneg _ _)) (norm_nonneg _))
                _ = ‖y_bas r₁‖ * ‖y_bas r₂‖ *
                    (p_seq (φ_sub m) j * p_seq (φ_sub m) k *
                      ‖c_mat (φ_sub m) j k -
                        cutoffScalarSign u₀ r₀ (f_seq (φ_sub m) j, f_seq (φ_sub m) k)‖) := by
                    ring
          _ = ‖y_bas r₁‖ * ‖y_bas r₂‖ *
              ∑ j : Fin (N_seq (φ_sub m)), ∑ k : Fin (N_seq (φ_sub m)),
                p_seq (φ_sub m) j * p_seq (φ_sub m) k *
                  ‖c_mat (φ_sub m) j k -
                    cutoffScalarSign u₀ r₀ (f_seq (φ_sub m) j, f_seq (φ_sub m) k)‖ := by
              simp_rw [← Finset.mul_sum]
      have h1 := hdisc_pair_tendsto (y_bas r₁) (y_bas r₂)
      have h2 := hcut_lim.add hdiff_lim
      rw [add_zero] at h2
      have heq_int :
          (∫ ω : Ω, conj (evalΩ ω (y_bas r₁)) * evalΩ ω (L_inf (y_bas r₂)) ∂(μ_inf : Measure Ω)) =
          ∫ p : Ω × Ω, F_ker p
            ∂((μ_inf.prod μ_inf : ProbabilityMeasure (Ω × Ω)) : Measure (Ω × Ω)) :=
        tendsto_nhds_unique h1 (h2.congr fun _ ↦ by simp)
      rw [heq_int, ProbabilityMeasure.toMeasure_prod,
        integral_prod F_ker (integrable_of_continuous_compact' hF_cont)]
      have hK₀_mem_ae : ∀ᵐ ω₁ ∂(μ_inf : Measure Ω), ω₁ ∈ K₀ := Measure.support_mem_ae
      have hae_eval :
          (fun ω₁ : Ω ↦ ∫ ω₂ : Ω, F_ker (ω₁, ω₂) ∂(μ_inf : Measure Ω)) =ᵐ[(μ_inf : Measure Ω)]
            fun ω₁ : Ω ↦ ((δ / (n : ℝ) : ℝ) : 𝕜) *
              (conj (evalΩ ω₁ (y_bas r₁)) * evalΩ ω₁ (y_bas r₂)) := by
        filter_upwards [hK₀_mem_ae] with ω₁ hω₁
        have hf_vec_cont : Continuous (fun ω₂ : Ω ↦ cutoffScalarSign u₀ r₀ (ω₁, ω₂) • u₀ ω₂) :=
          ((continuous_cutoffScalarSign hu₀_cont hr₀_pos).comp
            (continuous_const.prodMk continuous_id)).smul hu₀_cont
        have hf_r2 := integral_euclidean_apply (μ := (μ_inf : Measure Ω)) hf_vec_cont r₂
        rw [hsign_int_K₀ hω₁] at hf_r2
        have hF_pull : (fun ω₂ : Ω ↦ F_ker (ω₁, ω₂)) =
            fun ω₂ : Ω ↦ conj ((u₀ ω₁) r₁) * (cutoffScalarSign u₀ r₀ (ω₁, ω₂) • u₀ ω₂) r₂ := by
          ext ω₂; simp only [F_ker, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hF_pull, integral_const_mul, ← hf_r2]
        simp only [PiLp.smul_apply, smul_eq_mul, u₀]; ring
      rw [integral_congr_ae hae_eval, integral_const_mul, hy_orth r₁ r₂]
    have hy_li : LinearIndependent 𝕜 y_bas := by
      rw [Fintype.linearIndependent_iff]; intro c hc r
      have horth_sum :
          (∫ ω : Ω, conj (evalΩ ω (y_bas r)) * evalΩ ω (∑ s : Fin n, c s • y_bas s)
            ∂(μ_inf : Measure Ω)) = c r := by
        have heq : (fun ω : Ω ↦ conj (evalΩ ω (y_bas r)) * evalΩ ω (∑ s : Fin n, c s • y_bas s)) =
            fun ω : Ω ↦ ∑ s : Fin n, c s * (conj (evalΩ ω (y_bas r)) * evalΩ ω (y_bas s)) := by
          ext ω; simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [heq, integral_finset_sum']
        · simp_rw [integral_const_mul, hy_orth r]
          rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm]) (by simp)]; simp
        · intro s _
          exact (integrable_of_continuous_compact'
            ((continuous_star.comp (hΩ_eval (y_bas r))).mul (hΩ_eval (y_bas s)))).const_mul (c s)
      rw [hc] at horth_sum; simpa using horth_sum.symm
    let B_X : Module.Basis (Fin n) 𝕜 X := basisOfLinearIndependentOfCardEqFinrank' y_bas hy_li
      (by rw [Fintype.card_fin, hdim])
    ext x
    have hdiff_bas (r₂ : Fin n) :
        L_inf (y_bas r₂) - ((δ / (n : ℝ) : ℝ) : 𝕜) • y_bas r₂ = 0 := by
      let z := L_inf (y_bas r₂) - ((δ / (n : ℝ) : ℝ) : 𝕜) • y_bas r₂
      have hz_orth (r₁ : Fin n) :
          (∫ ω : Ω, conj (evalΩ ω (y_bas r₁)) * evalΩ ω z ∂(μ_inf : Measure Ω)) = 0 := by
        have heq : (fun ω : Ω ↦ conj (evalΩ ω (y_bas r₁)) * evalΩ ω z) =
            fun ω : Ω ↦ conj (evalΩ ω (y_bas r₁)) * evalΩ ω (L_inf (y_bas r₂)) -
              ((δ / (n : ℝ) : ℝ) : 𝕜) * (conj (evalΩ ω (y_bas r₁)) * evalΩ ω (y_bas r₂)) := by
          ext ω; dsimp [z]; rw [map_sub, map_smul, smul_eq_mul]; ring
        rw [heq, integral_sub]
        · rw [integral_const_mul, hmat_elem r₁ r₂, hy_orth r₁ r₂, sub_self]
        · exact integrable_of_continuous_compact'
            ((continuous_star.comp (hΩ_eval (y_bas r₁))).mul (hΩ_eval (L_inf (y_bas r₂))))
        · exact (integrable_of_continuous_compact'
            ((continuous_star.comp (hΩ_eval (y_bas r₁))).mul (hΩ_eval (y_bas r₂)))).const_mul _
      have hz_sq0 : ∫ ω : Ω, ‖evalΩ ω z‖ ^ 2 ∂(μ_inf : Measure Ω) = 0 := by
        have hz_exp : z = ∑ r₁ : Fin n, B_X.repr z r₁ • y_bas r₁ := by
          conv_lhs => rw [← B_X.sum_repr z]
          simp [B_X, coe_basisOfLinearIndependentOfCardEqFinrank']
        have h0 : (∫ ω : Ω, conj (evalΩ ω z) * evalΩ ω z ∂(μ_inf : Measure Ω)) = 0 := by
          conv_lhs => enter [2, ω, 1]; rw [hz_exp]
          have heq : (fun ω : Ω ↦
              conj (evalΩ ω (∑ r₁ : Fin n, B_X.repr z r₁ • y_bas r₁)) * evalΩ ω z) =
              fun ω : Ω ↦ ∑ r₁ : Fin n,
                conj (B_X.repr z r₁) * (conj (evalΩ ω (y_bas r₁)) * evalΩ ω z) := by
            ext ω; simp [map_sum, map_smul, Finset.sum_mul, mul_assoc]
          rw [heq, integral_finset_sum']
          · simp_rw [integral_const_mul, hz_orth, mul_zero, Finset.sum_const_zero]
          · intro r₁ _
            exact (integrable_of_continuous_compact'
              ((continuous_star.comp (hΩ_eval (y_bas r₁))).mul (hΩ_eval z))).const_mul _
        have hreal : (∫ ω : Ω, conj (evalΩ ω z) * evalΩ ω z ∂(μ_inf : Measure Ω)) =
            ((∫ ω : Ω, ‖evalΩ ω z‖ ^ 2 ∂(μ_inf : Measure Ω) : ℝ) : 𝕜) := by
          have heq : (fun ω : Ω ↦ conj (evalΩ ω z) * evalΩ ω z) =
              fun ω : Ω ↦ ((‖evalΩ ω z‖ ^ 2 : ℝ) : 𝕜) := by
            ext ω; rw [RCLike.conj_mul, RCLike.ofReal_pow]
          rw [heq]
          exact (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm
            (integrable_of_continuous_compact' (((hΩ_eval z).norm).pow 2))
        rw [hreal] at h0; exact RCLike.ofReal_eq_zero.mp h0
      have hzV : z ∈ V_inf := (hV_mem z).mpr hz_sq0
      rwa [hV_bot, Submodule.mem_bot] at hzV
    have hx_exp : x = ∑ r : Fin n, B_X.repr x r • y_bas r := by
      conv_lhs => rw [← B_X.sum_repr x]
      simp [B_X, coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [hx_exp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      sub_eq_zero.mp (hdiff_bas r), smul_comm]
  rw [hL_inf_eq] at hL_lim
  exact ⟨φ_sub, μ_inf, y_bas, w, T, η_fn, A_fib, hφ_mono, hμ_lim, hL_lim, hw_etf, fun _ ↦ rfl,
    hlow, hη_cont, hA_meas, hA_disj, hA_union, fun _ {_} hω ↦ hω.2, hu_on_A, hA_meas_eq⟩

end ProkhorovRigidity

/-! ### 3. Necessity (`⟹`) and Complete Characterizations of Theorem 1.2 -/

section NecessityAndMainTheorems

/-- Necessity half (`⟹`) of Theorem 1.2: if `2 ≤ n` and an `n`-dimensional
`𝕜`-normed space `X` satisfies
`(NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n`, then there exist a
maximal ETF `w` in `EuclideanSpace 𝕜 (Fin n)` and a `𝕜`-linear map
`T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` sandwiching the dual unit ball between
`convexHull ℝ (balancedHull 𝕜 (Set.range w))` and
`((n : ℝ) / (d * konigTomczakBound 𝕜 n)) • balancedZonotope 𝕜 w`. -/
theorem strongDual_sandwich_of_projectionConstant_eq_konigTomczakBound
    {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : Module.finrank 𝕜 X = n)
    (hlam : (NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n) :
    ∃ (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n))
      (T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
      IsMaximalETF 𝕜 w ∧
      convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
        T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ∧
      T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ⊆
        ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
          balancedZonotope 𝕜 w := by
  classical
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let δ : ℝ := konigTomczakBound 𝕜 n
  let C₀ : ℝ := (n : ℝ) / ((d : ℝ) * δ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := konigTomczakBound_pos 𝕜 (by omega)
  have hX_lam : (NormedSpace.projectionConstant 𝕜 X).toReal = δ := hlam
  have _ : FiniteDimensional 𝕜 (StrongDual 𝕜 X) := ContinuousLinearMap.finiteDimensional
  have _ : ProperSpace (StrongDual 𝕜 X) := FiniteDimensional.proper_rclike 𝕜 (StrongDual 𝕜 X)
  have _ : SecondCountableTopology (StrongDual 𝕜 X) :=
    (Module.finBasis 𝕜 (StrongDual 𝕜 X)).equivFunL.toHomeomorph.secondCountableTopology
  let Ω : Type u := Metric.closedBall (0 : StrongDual 𝕜 X) 1
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall 0 1)
  have _ : Nonempty Ω := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Ω := ⟨rfl⟩
  have hΩ_eval : ∀ x : X, Continuous (fun ω : Ω ↦ ω.1 x) :=
    fun x ↦ (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous.comp continuous_subtype_val
  have hΩ_norm : ∀ (ω : Ω) (x : X), ‖ω.1 x‖ ≤ ‖x‖ := fun ω x ↦
    (ω.1.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp ω.2))
  let ψ_seq : ℕ → Ω := TopologicalSpace.denseSeq Ω
  have hψ_dense : DenseRange ψ_seq := TopologicalSpace.denseRange_denseSeq Ω
  -- Apply Helper 1 (discrete Chalmers–Metcalf approximations) and Helper 2 (Prokhorov rigidity):
  obtain ⟨K_seq, N_seq, f_seq, p_seq, L_seq, c_mat, hN_def, hf_tail, hp_nonneg, hp_sum,
    hc_mat_norm, hL_opNorm, htr_tendsto, hJL_sq_le, hJL_expand⟩ :=
    exists_discrete_cm_approx hn X hdim hX_lam ψ_seq
  obtain ⟨φ_sub, μ_inf, y_bas, w, T, η_fn, A_fib, hφ_mono, hμ_lim, hL_lim, hw_etf, hT_def, hlow,
    hη_cont, hA_meas, hA_disj, hA_union, hη_norm_on_A, hu_on_A, hA_meas_eq⟩ :=
    exists_prokhorov_etf_and_id hn X hdim hΩ_eval hΩ_norm (fun ω ↦ ω.2)
      hp_nonneg hp_sum hc_mat_norm hL_opNorm htr_tendsto hJL_sq_le hJL_expand
  let u₀ : Ω → EuclideanSpace 𝕜 (Fin n) :=
    fun ω ↦ WithLp.toLp 2 fun r : Fin n ↦ ω.1 (y_bas r)
  have hu₀_cont : Continuous u₀ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ 𝕜)).comp (continuous_pi fun r ↦ hΩ_eval (y_bas r))
  let K₀ : Set Ω := (μ_inf : Measure Ω).support
  have hK₀_closed : IsClosed K₀ := Measure.isClosed_support
  have hK₀_ae : (μ_inf : Measure Ω) K₀ᶜ = 0 := Measure.measure_compl_support
  -- Upper inclusion `T '' Ω ⊆ C₀ • balancedZonotope 𝕜 w` via `Ω × D₁` Prokhorov coupling:
  have _ : SecondCountableTopology 𝕜 :=
    (Module.finBasis 𝕜 𝕜).equivFunL.toHomeomorph.secondCountableTopology
  let D₁ : Type u := Metric.closedBall (0 : 𝕜) 1
  have _ : CompactSpace D₁ := isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall 0 1)
  let _ : MeasurableSpace D₁ := borel D₁
  have _ : BorelSpace D₁ := ⟨rfl⟩
  let μ_seq : ℕ → ProbabilityMeasure Ω :=
    fun m ↦ discreteProbMeasure (p_seq m) (hp_nonneg m) (hp_sum m) (f_seq m)
  have hT_dense (r : ℕ) : T (ψ_seq r).1 ∈ C₀ • balancedZonotope 𝕜 w := by
    have hidx_lt (m : ℕ) : K_seq (φ_sub (m + r)) + r < N_seq (φ_sub (m + r)) := by
      have hrm : r ≤ φ_sub (m + r) := (Nat.le_add_left r m).trans (hφ_mono.id_le _)
      rw [hN_def]; omega
    let idx_r : ∀ m : ℕ, Fin (N_seq (φ_sub (m + r))) :=
      fun m ↦ ⟨K_seq (φ_sub (m + r)) + r, hidx_lt m⟩
    have hf_idx (m : ℕ) : f_seq (φ_sub (m + r)) (idx_r m) = ψ_seq r :=
      hf_tail (φ_sub (m + r)) r (hidx_lt m)
    let c_r : ∀ m : ℕ, Fin (N_seq (φ_sub (m + r))) → D₁ := fun m k ↦
      ⟨c_mat (φ_sub (m + r)) (idx_r m) k,
        mem_closedBall_zero_iff.mpr (hc_mat_norm (φ_sub (m + r)) (idx_r m) k)⟩
    let lam_meas : ℕ → ProbabilityMeasure (Ω × D₁) := fun m ↦
      discreteProbMeasure (p_seq (φ_sub (m + r))) (hp_nonneg _) (hp_sum _)
        fun k ↦ (f_seq (φ_sub (m + r)) k, c_r m k)
    obtain ⟨ν_inf, _, θ_sub, hθ_mono, hν_lim⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure (Ω × D₁)))).tendsto_subseq
        fun m ↦ Set.mem_univ (lam_meas m)
    have hfst_eq : ν_inf.map Prod.fst = μ_inf := by
      have h1 : Filter.Tendsto (fun l ↦ (lam_meas (θ_sub l)).map Prod.fst)
          Filter.atTop (𝓝 (ν_inf.map Prod.fst)) :=
        ((ProbabilityMeasure.continuous_map continuous_fst).tendsto ν_inf).comp hν_lim
      have hsub_atTop : Filter.Tendsto (fun l ↦ θ_sub l + r) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun l ↦ Nat.le_add_right (θ_sub l) r) hθ_mono.tendsto_atTop
      have h2 : Filter.Tendsto (fun l ↦ μ_seq (φ_sub (θ_sub l + r))) Filter.atTop (𝓝 μ_inf) :=
        hμ_lim.comp hsub_atTop
      exact tendsto_nhds_unique h1 (h2.congr fun _ ↦
        (map_fst_discreteProbMeasure _ _ _ _ _).symm)
    have hν_fst_apply {S : Set Ω} (hS : MeasurableSet S) :
        (ν_inf : Measure (Ω × D₁)) (Prod.fst ⁻¹' S) = (μ_inf : Measure Ω) S := by
      rw [← ν_inf.map_apply' measurable_fst.aemeasurable hS, hfst_eq]
    let g_vec : Ω × D₁ → EuclideanSpace 𝕜 (Fin n) := fun q ↦ q.2.1 • u₀ q.1
    have hg_cont : Continuous g_vec :=
      (continuous_subtype_val.comp continuous_snd).smul (hu₀_cont.comp continuous_fst)
    have hint_lim := tendsto_integral_euclidean_of_tendsto_prob hν_lim hg_cont
    have hint_step (m : ℕ) :
        (∫ q : Ω × D₁, g_vec q ∂(lam_meas m : Measure (Ω × D₁))) =
          WithLp.toLp 2 fun i : Fin n ↦
            (ψ_seq r).1 (L_seq (φ_sub (m + r)) (y_bas i)) := by
      rw [integral_discreteProbMeasure]
      ext i
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, g_vec, u₀]
      have hψ_eval : (ψ_seq r).1 (L_seq (φ_sub (m + r)) (y_bas i)) =
          (f_seq (φ_sub (m + r)) (idx_r m)).1 (L_seq (φ_sub (m + r)) (y_bas i)) := by
        rw [hf_idx m]
      rw [hψ_eval, hJL_expand (φ_sub (m + r)) (idx_r m) (y_bas i)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp [c_r]; rw [RCLike.real_smul_eq_coe_mul, ← mul_assoc]
    have hrhs_lim :
        Filter.Tendsto
          (fun l ↦ WithLp.toLp 2 fun i : Fin n ↦
            (ψ_seq r).1 (L_seq (φ_sub (θ_sub l + r)) (y_bas i)))
          Filter.atTop (𝓝 ((δ / √(n : ℝ)) • T (ψ_seq r).1)) := by
      let L_target : X →L[𝕜] X := ((δ / (n : ℝ) : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 X
      have hsub_atTop : Filter.Tendsto (fun l ↦ θ_sub l + r) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun l ↦ Nat.le_add_right (θ_sub l) r) hθ_mono.tendsto_atTop
      have hL_sub : Filter.Tendsto (fun l ↦ L_seq (φ_sub (θ_sub l + r)))
          Filter.atTop (𝓝 L_target) := hL_lim.comp hsub_atTop
      have hvec_cont : Continuous (fun S : X →L[𝕜] X ↦
          (WithLp.toLp 2 fun i : Fin n ↦ (ψ_seq r).1 (S (y_bas i)) :
            EuclideanSpace 𝕜 (Fin n))) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ 𝕜)).comp (continuous_pi fun i ↦
          (ψ_seq r).1.continuous.comp (ContinuousLinearMap.apply 𝕜 X (y_bas i)).continuous)
      have hlim0 := (hvec_cont.tendsto L_target).comp hL_sub
      have htarget : (WithLp.toLp 2 fun i : Fin n ↦ (ψ_seq r).1 (L_target (y_bas i)) :
          EuclideanSpace 𝕜 (Fin n)) = (δ / √(n : ℝ)) • T (ψ_seq r).1 := by
        rw [hT_def]
        ext i
        simp only [L_target, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
          map_smul, smul_eq_mul, PiLp.smul_apply]
        rw [← RCLike.real_smul_eq_coe_mul, smul_smul]
        congr 1
        have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
        rw [hsq]
      rwa [htarget] at hlim0
    have hint_eq : (∫ q : Ω × D₁, g_vec q ∂(ν_inf : Measure (Ω × D₁))) =
        (δ / √(n : ℝ)) • T (ψ_seq r).1 :=
      tendsto_nhds_unique hint_lim (hrhs_lim.congr fun l ↦ (hint_step (θ_sub l)).symm)
    have hcompl0 : (ν_inf : Measure (Ω × D₁)) (Prod.fst ⁻¹' K₀)ᶜ = 0 := by
      rw [← Set.preimage_compl, hν_fst_apply hK₀_closed.measurableSet.compl, hK₀_ae]
    let B_fib : Fin d → Set (Ω × D₁) := fun j ↦ Prod.fst ⁻¹' A_fib j
    have hB_meas (j : Fin d) : MeasurableSet (B_fib j) := measurable_fst (hA_meas j)
    have hB_disj : Set.Pairwise ((Finset.univ : Finset (Fin d)) : Set (Fin d))
        (Function.onFun Disjoint B_fib) :=
      fun j₁ _ j₂ _ hne ↦ (hA_disj (by simp) (by simp) hne).preimage Prod.fst
    have hB_union : (⋃ j ∈ (Finset.univ : Finset (Fin d)), B_fib j) = Prod.fst ⁻¹' K₀ := by
      dsimp [d, K₀, B_fib]; rw [← hA_union]; ext q; simp
    have hg_int : Integrable g_vec (ν_inf : Measure (Ω × D₁)) :=
      integrable_of_continuous_compact' hg_cont
    have hsum_B :
        (∫ q : Ω × D₁, g_vec q ∂(ν_inf : Measure (Ω × D₁))) =
          ∑ j : Fin d, ∫ q in B_fib j, g_vec q ∂(ν_inf : Measure (Ω × D₁)) := by
      have hK₀_fst_ae : ∀ᵐ q ∂(ν_inf : Measure (Ω × D₁)), q ∈ Prod.fst ⁻¹' K₀ := by
        rw [ae_iff]; exact hcompl0
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
        (by filter_upwards [hK₀_fst_ae] with q hq hnot; exact (hnot hq).elim), ← hB_union]
      exact integral_biUnion_finset Finset.univ (fun j _ ↦ hB_meas j) hB_disj
        fun _ _ ↦ hg_int.integrableOn
    let α_coeff : Fin d → 𝕜 := fun j ↦
      ∫ q in B_fib j, q.2.1 * η_fn j q.1 ∂(ν_inf : Measure (Ω × D₁))
    have hα_bound (j : Fin d) : ‖α_coeff j‖ ≤ 1 / (d : ℝ) := by
      calc ‖α_coeff j‖
          ≤ ∫ q in B_fib j, ‖q.2.1 * η_fn j q.1‖ ∂(ν_inf : Measure (Ω × D₁)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _q in B_fib j, (1 : ℝ) ∂(ν_inf : Measure (Ω × D₁)) := by
            refine setIntegral_mono_on
              (integrable_of_continuous_compact'
                (((continuous_subtype_val.comp continuous_snd).mul
                  ((hη_cont j).comp continuous_fst)).norm)).integrableOn
              (integrable_const 1).integrableOn (hB_meas j) fun q hq ↦ ?_
            rw [norm_mul, hη_norm_on_A j hq, mul_one]
            exact mem_closedBall_zero_iff.mp q.2.2
        _ = (ν_inf : Measure (Ω × D₁)).real (B_fib j) := by simp
        _ = 1 / (d : ℝ) := by
            rw [Measure.real, hν_fst_apply (hA_meas j), hA_meas_eq j,
              ENNReal.toReal_ofReal (by positivity)]
    have hterm_B (j : Fin d) :
        (∫ q in B_fib j, g_vec q ∂(ν_inf : Measure (Ω × D₁))) =
          √(n : ℝ) • (α_coeff j • w j) := by
      have hcongr :
          (∫ q in B_fib j, g_vec q ∂(ν_inf : Measure (Ω × D₁))) =
            ∫ q in B_fib j, ((q.2.1 * η_fn j q.1) • (√(n : ℝ) • w j))
              ∂(ν_inf : Measure (Ω × D₁)) := by
        refine setIntegral_congr_fun (hB_meas j) fun q hq ↦ ?_
        dsimp [g_vec, u₀]
        rw [hu_on_A j hq, ← algebraMap_smul 𝕜 √(n : ℝ), ← algebraMap_smul 𝕜 √(n : ℝ),
          RCLike.algebraMap_eq_ofReal, smul_smul, smul_smul, smul_smul]
        congr 1; ring
      let smulCLM : 𝕜 →L[ℝ] EuclideanSpace 𝕜 (Fin n) :=
        ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (√(n : ℝ) • w j)).restrictScalars ℝ
      have hf_B : IntegrableOn (fun q : Ω × D₁ ↦ q.2.1 * η_fn j q.1) (B_fib j)
          (ν_inf : Measure (Ω × D₁)) :=
        (integrable_of_continuous_compact' (μ := (ν_inf : Measure (Ω × D₁)))
          ((continuous_subtype_val.comp continuous_snd).mul
            ((hη_cont j).comp continuous_fst))).integrableOn
      have hcomm := smulCLM.integral_comp_comm hf_B
      rw [hcongr]
      refine hcomm.trans ?_
      change α_coeff j • (√(n : ℝ) • w j) = √(n : ℝ) • (α_coeff j • w j)
      rw [← algebraMap_smul 𝕜 √(n : ℝ), ← algebraMap_smul 𝕜 √(n : ℝ),
        RCLike.algebraMap_eq_ofReal, smul_comm]
    rw [hsum_B] at hint_eq
    simp_rw [hterm_B, ← Finset.smul_sum] at hint_eq
    have hT_solve : T (ψ_seq r).1 =
        C₀ • ∑ j : Fin d, ((d : 𝕜) * α_coeff j) • w j := by
      have hpos_div : 0 < δ / √(n : ℝ) := div_pos hδ_pos (Real.sqrt_pos.mpr hn_pos)
      have h1 := congrArg ((δ / √(n : ℝ))⁻¹ • ·) hint_eq.symm
      rw [inv_smul_smul₀ hpos_div.ne', smul_smul] at h1
      have hscale : (δ / √(n : ℝ))⁻¹ * √(n : ℝ) = C₀ * (d : ℝ) := by
        dsimp [C₀]
        field_simp [hδ_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hd_pos.ne']
        exact Real.sq_sqrt hn_pos.le
      rw [h1, hscale, mul_smul, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← algebraMap_smul 𝕜 (d : ℝ), RCLike.algebraMap_eq_ofReal, RCLike.ofReal_natCast,
        smul_smul]
    rw [hT_solve]
    refine Set.smul_mem_smul_set (mem_balancedZonotope_iff.mpr ⟨fun j ↦ (d : 𝕜) * α_coeff j,
      fun j ↦ ?_, rfl⟩)
    rw [norm_mul, show ‖(d : 𝕜)‖ = (d : ℝ) by simp]
    calc (d : ℝ) * ‖α_coeff j‖ ≤ (d : ℝ) * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (hα_bound j) hd_pos.le
      _ = 1 := by field_simp [hd_pos.ne']
  have hhigh : T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ⊆
      C₀ • balancedZonotope 𝕜 w := by
    rintro _ ⟨ψ, hψ, rfl⟩
    let Z_set := C₀ • balancedZonotope 𝕜 w
    have hZ_closed : IsClosed Z_set := ((isCompact_balancedZonotope w).smul C₀).isClosed
    have hT_cont : Continuous (fun ω : Ω ↦ T ω.1) :=
      T.continuous_of_finiteDimensional.comp continuous_subtype_val
    have hsub_pre : Set.range ψ_seq ⊆ (fun ω : Ω ↦ T ω.1) ⁻¹' Z_set := by
      rintro _ ⟨r, rfl⟩; exact hT_dense r
    have hcl := closure_minimal hsub_pre (hZ_closed.preimage hT_cont)
    rw [hψ_dense.closure_range] at hcl
    exact hcl (Set.mem_univ ⟨ψ, hψ⟩)
  exact ⟨w, T, hw_etf, hlow, hhigh⟩

/-- **Theorem 1.2 (`\label{twrchar}`, intrinsic `StrongDual` formulation)**: for `2 ≤ n`, an
`n`-dimensional `𝕜`-normed space `X` satisfies
`(NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n` if and only if there
exist a maximal ETF `w` in `EuclideanSpace 𝕜 (Fin n)` and a `𝕜`-linear map
`T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` sandwiching the dual unit ball between
`convexHull ℝ (balancedHull 𝕜 (Set.range w))` and
`((n : ℝ) / (d * konigTomczakBound 𝕜 n)) • balancedZonotope 𝕜 w`. -/
theorem projectionConstant_eq_konigTomczakBound_iff_strongDual_sandwich
    {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : Module.finrank 𝕜 X = n) :
    (NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n ↔
      ∃ (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n))
        (T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
        IsMaximalETF 𝕜 w ∧
        convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
          T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ∧
        T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ⊆
          ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
            balancedZonotope 𝕜 w :=
  ⟨strongDual_sandwich_of_projectionConstant_eq_konigTomczakBound hn X hdim,
    fun ⟨_, _, hw, hlow, hhigh⟩ ↦
      projectionConstant_eq_konigTomczakBound_of_strongDual_sandwich hn X hdim hw hlow hhigh⟩

/-- **Theorem 1.2 (`\label{twrchar}`, coordinate `euclideanDualBall` formulation)**: for `2 ≤ n`
and any `𝕜`-normed space `X` identified linearly with `EuclideanSpace 𝕜 (Fin n)` via
`e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)`,
`(NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n` if and only if there
exist a maximal ETF `w` in `EuclideanSpace 𝕜 (Fin n)` and a `𝕜`-linear transformation
`T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` such that
`convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆ T '' euclideanDualBall 𝕜 e` and
`T '' euclideanDualBall 𝕜 e ⊆ ((n : ℝ) / (d * konigTomczakBound 𝕜 n)) • balancedZonotope 𝕜 w`. -/
theorem projectionConstant_eq_konigTomczakBound_iff_euclideanDualBall
    {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    (NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n ↔
      ∃ (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n))
        (T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
        IsMaximalETF 𝕜 w ∧
        convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆ T '' euclideanDualBall 𝕜 e ∧
        T '' euclideanDualBall 𝕜 e ⊆
          ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
            balancedZonotope 𝕜 w := by
  have _ : FiniteDimensional 𝕜 X := Module.Finite.equiv e.symm
  have hdim : Module.finrank 𝕜 X = n := e.finrank_eq.trans finrank_euclideanSpace_fin
  rw [projectionConstant_eq_konigTomczakBound_iff_strongDual_sandwich hn X hdim,
    strongDual_sandwich_iff_euclideanDualBall_sandwich (by omega) e]

/-- **Theorem 1.2 (`\label{normateza}`, explicit norm-representation formulation)**: for `2 ≤ n`,
an `n`-dimensional `𝕜`-normed space `X` satisfies
`(NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n` if and only if there
exist a maximal ETF `w` in `EuclideanSpace 𝕜 (Fin n)`, a subset `K ⊆ EuclideanSpace 𝕜 (Fin n)`
between `convexHull ℝ (balancedHull 𝕜 (Set.range w))` and
`((n : ℝ) / (d * konigTomczakBound 𝕜 n)) • balancedZonotope 𝕜 w`, and a `𝕜`-linear equivalence
`S : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` such that
`∀ x : X, ‖x‖ = sSup ((fun v ↦ ‖⟪v, S x⟫_𝕜‖) '' K)`. -/
theorem projectionConstant_eq_konigTomczakBound_iff_exists_norm_eq
    {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : Module.finrank 𝕜 X = n) :
    (NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n ↔
      ∃ (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n))
        (K : Set (EuclideanSpace 𝕜 (Fin n)))
        (S : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
        IsMaximalETF 𝕜 w ∧
        convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆ K ∧
        K ⊆ ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
          balancedZonotope 𝕜 w ∧
        ∀ x : X, ‖x‖ = sSup ((fun v ↦ ‖⟪v, S x⟫_𝕜‖) '' K) := by
  rw [projectionConstant_eq_konigTomczakBound_iff_strongDual_sandwich hn X hdim,
    strongDual_sandwich_iff_exists_norm_eq (by omega) hdim]

end NecessityAndMainTheorems

end Papers.arxiv_2505_24526
