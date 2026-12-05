module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debdas Ghosh, Anshika, Jen-Chih Yao, and
   Xiaopeng Zhao, "Quasi-Newton Method for Set Optimization Problems with Set-Valued Mapping Given
   by Finitely Many Vector-Valued Functions", arXiv:2501.04711, https://arxiv.org/abs/2501.04711.
   Original paper copyright (c) 2024 the author(s), licensed under CC-BY-4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_04711.Convergence
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Section 5 (Part 2): Taylor/BFGS Approximation Bounds and Local Superlinear Convergence

This module formalizes the second half of Section 5 (`Revision_Paper.tex`, lines 1058–1214) of
`arXiv:2501.04711`:

1. **Continuous bilinear lift `hessianCLM`**: embeds `B : HessianApprox n m` as a continuous
   bilinear operator `EuclidVec n →L[ℝ] (EuclidVec n →L[ℝ] EuclidVec m)` matching `quadEval B`.
2. **First- and second-order Taylor & BFGS model bounds (Lemmas 5.4–5.5,
`Revision_Paper.tex:1071-1122`)**: `taylor_fderiv_and_value_bounds`
   and `bfgs_linear_and_quadratic_approx_bounds` with exact constants `ε/2`, `ε/4`, `ε`, and `ε/2`.
3. **KKT dual-weight optimality (`exists_dualWeights_kkt_of_isMin`)**: proves existence of dual
   weights `w_j ∈ K*` with `∑_j ⟪e, w_j⟫ = 1` and vanishing combined model gradient at `uStar` for
   arbitrary dimension `m ≥ 1` and regular cone `K`.
4. **Unit step length and Q-superlinear convergence (Theorem 5.6,
   `Revision_Paper.tex:1126-1213`)**: under `β ∈ (0, 1/2)`, uniform `K`-coercivity `p_min > 0`,
   stabilized active branch `run.a k = aBar`, and the Dennis–Moré condition, proves eventual unit
   step length `t_k = 1`, `‖u_{k+1}‖ / ‖u_k‖ → 0`, and `‖x_{k+1} - xBar‖ / ‖x_k - xBar‖ → 0`
   (`eventually_unit_step_and_superlinear`; see `Counterexamples.lean` for fixed-`ε` sharpness).
-/

@[expose] public section

open Filter Topology Matrix
open scoped Pointwise NNReal BigOperators

namespace Papers.arxiv_2501_04711

/-! ### Continuous Bilinear Lift `hessianCLM` and Taylor / BFGS Bounds (Lemmas 5.4 & 5.5) -/

section TaylorAndBFGSBounds

variable {n m p : ℕ}

/-- Linear map `v ↦ (vᵀ B^ℓ u)_ℓ` associated with `B : HessianApprox n m` and `u ∈ ℝ^n`. -/
def hessianLin1 (B : HessianApprox n m) (u : EuclidVec n) :
    EuclidVec n →ₗ[ℝ] EuclidVec m where
  toFun v := WithLp.toLp 2 (fun l : Fin m ↦ dotProduct v.ofLp (B l *ᵥ u.ofLp))
  map_add' v₁ v₂ := by
    ext l
    simp [add_dotProduct]
  map_smul' c v := by
    ext l
    simp [smul_dotProduct]

/-- Continuous bilinear operator `EuclidVec n →L[ℝ] (EuclidVec n →L[ℝ] EuclidVec m)` induced by
`B : HessianApprox n m`. -/
noncomputable def hessianCLM (B : HessianApprox n m) :
    EuclidVec n →L[ℝ] (EuclidVec n →L[ℝ] EuclidVec m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (hessianLin1 B u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by
        ext v l
        simp [hessianLin1, mulVec_add, dotProduct_add]
      map_smul' := fun c u ↦ by
        ext v l
        simp [hessianLin1, mulVec_smul, dotProduct_smul] }

@[simp]
theorem hessianCLM_apply_ofLp (B : HessianApprox n m) (u v : EuclidVec n) (l : Fin m) :
    (hessianCLM B u v).ofLp l = dotProduct v.ofLp (B l *ᵥ u.ofLp) := by
  simp [hessianCLM, hessianLin1]

@[simp]
theorem hessianCLM_self (B : HessianApprox n m) (u : EuclidVec n) :
    hessianCLM B u u = quadEval B u := by
  ext l
  simp [hessianCLM_apply_ofLp, quadEval_ofLp]

theorem hessianCLM_symm {B : HessianApprox n m} (hSymm : ∀ l, (B l).IsSymm)
    (u v : EuclidVec n) :
    hessianCLM B u v = hessianCLM B v u := by
  ext l
  simp only [hessianCLM_apply_ofLp]
  rw [dotProduct_comm, ← (hSymm l).dotProduct_mulVec_comm, dotProduct_comm]

/-- Exact quadratic expansion of `quadEval B (u + v)` for symmetric `B`. -/
theorem quadEval_add {B : HessianApprox n m} (hSymm : ∀ l, (B l).IsSymm)
    (u v : EuclidVec n) :
    quadEval B (u + v) = quadEval B u + (2 : ℝ) • hessianCLM B u v + quadEval B v := by
  ext l
  have hsym : dotProduct u.ofLp (B l *ᵥ v.ofLp) = dotProduct v.ofLp (B l *ᵥ u.ofLp) := by
    rw [dotProduct_comm, ← (hSymm l).dotProduct_mulVec_comm, dotProduct_comm]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, quadEval_ofLp,
    hessianCLM_apply_ofLp, mulVec_add, add_dotProduct, dotProduct_add, smul_eq_mul, hsym]
  ring

/-- **Lemma 5.4 (`\label{lipschitz}`, `Revision_Paper.tex:1071-1087`)**:
Let `V ⊆ ℝ^n` be convex and `g : ℝ^n → ℝ^m` be `C²`. If `‖D²g(z) - D²g(x)‖ < ε / 2` for every
`z ∈ V` with `‖z - x‖ < δ`, then for every `y ∈ V` with `0 < ‖y - x‖ < δ`:
- `(ii)` `‖Dg(y) - (Dg(x) + D²g(x)(y - x))‖ < (ε / 2) * ‖y - x‖`, and
- `(iii)` `‖g(y) - (g(x) + Dg(x)(y - x) + (1/2) D²g(x)(y - x)(y - x))‖ < (ε / 4) * ‖y - x‖^2`. -/
theorem taylor_fderiv_and_value_bounds {g : EuclidVec n → EuclidVec m} (hg : ContDiff ℝ 2 g)
    {V : Set (EuclidVec n)} (hV : Convex ℝ V) {ε δ : ℝ}
    {x y : EuclidVec n} (hx : x ∈ V) (hy : y ∈ V) (hxy_pos : 0 < ‖y - x‖)
    (hxy_lt : ‖y - x‖ < δ)
    (hH : ∀ z ∈ V, ‖z - x‖ < δ →
      ‖fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ g) x‖ < ε / 2) :
    ‖fderiv ℝ g y - (fderiv ℝ g x + fderiv ℝ (fderiv ℝ g) x (y - x))‖ <
        (ε / 2) * ‖y - x‖ ∧
      ‖g y - (g x + fderiv ℝ g x (y - x) +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ g) x (y - x) (y - x))‖ <
        (ε / 4) * ‖y - x‖ ^ 2 := by
  have hg_c1 : ContDiff ℝ 1 (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp hg).2.2
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have hDg_diff : Differentiable ℝ (fderiv ℝ g) := hg_c1.differentiable (by decide)
  have hD2g_cont : Continuous (fderiv ℝ (fderiv ℝ g)) := hg_c1.continuous_fderiv (by decide)
  let seg : Set (EuclidVec n) := (fun t : ℝ ↦ x + t • (y - x)) '' Set.Icc (0 : ℝ) 1
  have hseg_comp : IsCompact seg :=
    isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hseg_ne : seg.Nonempty := ⟨x, 0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  have hseg_conv : Convex ℝ seg := by
    rintro _ ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩ _ ⟨t₂, ⟨ht₂0, ht₂1⟩, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ⟨by positivity, by nlinarith⟩, ?_⟩
    dsimp only
    calc
      x + (a * t₁ + b * t₂) • (y - x)
        = (a + b) • x + (a * t₁ + b * t₂) • (y - x) := by rw [hab, one_smul]
      _ = a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by module
  have hseg_sub : seg ⊆ V := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [hpt]
    exact hV hx hy (sub_nonneg.mpr ht1) ht0 (by ring)
  have hseg_dist : ∀ z ∈ seg, ‖z - x‖ < δ := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans_lt hxy_lt
  obtain ⟨z_m, hz_m, hmax⟩ := hseg_comp.exists_isMaxOn hseg_ne
    (hD2g_cont.sub continuous_const).norm.continuousOn
  let M : ℝ := ‖fderiv ℝ (fderiv ℝ g) z_m - fderiv ℝ (fderiv ℝ g) x‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hM_lt : M < ε / 2 := hH z_m (hseg_sub hz_m) (hseg_dist z_m hz_m)
  -- Helper: Part (ii) with constant `M` at any `x + t • (y - x)` for `t ∈ [0, 1]`.
  have hDg_bound_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ g (x + t • (y - x)) - fderiv ℝ g x -
        fderiv ℝ (fderiv ℝ g) x (t • (y - x))‖ ≤ M * ‖t • (y - x)‖ := by
    intro t ht
    have hx_seg : x ∈ seg := ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
    have hxt_seg : x + t • (y - x) ∈ seg := ⟨t, ht, rfl⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (𝕜 := ℝ) (s := seg) (f := fderiv ℝ g) (φ := fderiv ℝ (fderiv ℝ g) x) (C := M)
      (fun z _ ↦ hDg_diff z) (fun z hz ↦ hmax hz) hseg_conv hx_seg hxt_seg
    simpa [add_sub_cancel_left] using hmvt
  have hpart2 :
      ‖fderiv ℝ g y - (fderiv ℝ g x + fderiv ℝ (fderiv ℝ g) x (y - x))‖ <
        (ε / 2) * ‖y - x‖ := by
    have h1 := hDg_bound_seg 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_smul, add_sub_cancel, sub_add_eq_sub_sub] at h1 ⊢
    exact h1.trans_lt (mul_lt_mul_of_pos_right hM_lt hxy_pos)
  -- Part (iii): scalar derivative comparison along `t ∈ [0, 1]`.
  let d : EuclidVec n := y - x
  let rem : EuclidVec m :=
    g y - (g x + fderiv ℝ g x d + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ g) x d d)
  have hrem_le : ‖rem‖ ≤ M / 2 * ‖d‖ ^ 2 := by
    rcases eq_or_ne rem 0 with hrem0 | hrem_ne
    · rw [hrem0, norm_zero]
      positivity
    · have hn_rem : 0 < ‖rem‖ := norm_pos_iff.mpr hrem_ne
      let v : EuclidVec m := ‖rem‖⁻¹ • rem
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_rem.le), inv_mul_cancel₀ hn_rem.ne']
      let L_v : EuclidVec m →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (EuclidVec m) v
      let φ : ℝ → EuclidVec m := fun t ↦
        g (x + t • d) - g x - t • fderiv ℝ g x d -
          (2⁻¹ * t ^ 2) • fderiv ℝ (fderiv ℝ g) x d d
      let ψ : ℝ → ℝ := fun t ↦ (M / 2 * ‖d‖ ^ 2) * t ^ 2 - L_v (φ t)
      have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
          (M * ‖d‖ ^ 2 * t -
            L_v ((fderiv ℝ g (x + t • d) - fderiv ℝ g x -
              fderiv ℝ (fderiv ℝ g) x (t • d)) d)) t := by
        intro t
        have hd_line : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
          simpa using ((hasDerivAt_id t).smul_const d).const_add x
        have hd_g : HasDerivAt (fun s : ℝ ↦ g (x + s • d)) (fderiv ℝ g (x + t • d) d) t :=
          (hg_diff (x + t • d)).hasFDerivAt.comp_hasDerivAt t hd_line
        have hd_lin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ g x d) (fderiv ℝ g x d) t := by
          simpa using (hasDerivAt_id t).smul_const (fderiv ℝ g x d)
        have hd_quad : HasDerivAt (fun s : ℝ ↦ (2⁻¹ * s ^ 2) • fderiv ℝ (fderiv ℝ g) x d d)
            (t • fderiv ℝ (fderiv ℝ g) x d d) t := by
          have hp : HasDerivAt (fun s : ℝ ↦ 2⁻¹ * s ^ 2) t t := by
            have hp2 := (hasDerivAt_pow 2 t).const_mul (2⁻¹ : ℝ)
            convert hp2 using 1
            ring
          exact hp.smul_const (fderiv ℝ (fderiv ℝ g) x d d)
        have hd_φ : HasDerivAt φ
            ((fderiv ℝ g (x + t • d) - fderiv ℝ g x -
              fderiv ℝ (fderiv ℝ g) x (t • d)) d) t := by
          have hsub := ((hd_g.sub_const (g x)).sub hd_lin).sub hd_quad
          convert hsub using 1
          simp [sub_apply, map_smul]
        have hd_t2 : HasDerivAt (fun s : ℝ ↦ (M / 2 * ‖d‖ ^ 2) * s ^ 2)
            (M * ‖d‖ ^ 2 * t) t := by
          have hp2 := (hasDerivAt_pow 2 t).const_mul (M / 2 * ‖d‖ ^ 2)
          convert hp2 using 1
          ring
        exact hd_t2.sub (L_v.hasFDerivAt.comp_hasDerivAt t hd_φ)
      have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (Differentiable.continuous fun t ↦ (hψ_deriv t).differentiableAt).continuousOn
          (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [(hψ_deriv t).deriv]
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
        have h1 : |L_v ((fderiv ℝ g (x + t • d) - fderiv ℝ g x -
            fderiv ℝ (fderiv ℝ g) x (t • d)) d)| ≤
            ‖(fderiv ℝ g (x + t • d) - fderiv ℝ g x -
              fderiv ℝ (fderiv ℝ g) x (t • d)) d‖ := by
          dsimp [L_v]
          have hcs := abs_real_inner_le_norm v
            ((fderiv ℝ g (x + t • d) - fderiv ℝ g x - fderiv ℝ (fderiv ℝ g) x (t • d)) d)
          rwa [hv_norm, one_mul] at hcs
        have h2 : ‖(fderiv ℝ g (x + t • d) - fderiv ℝ g x -
            fderiv ℝ (fderiv ℝ g) x (t • d)) d‖ ≤ M * ‖d‖ ^ 2 * t := by
          calc
            ‖(fderiv ℝ g (x + t • d) - fderiv ℝ g x -
                fderiv ℝ (fderiv ℝ g) x (t • d)) d‖
              ≤ ‖fderiv ℝ g (x + t • d) - fderiv ℝ g x -
                  fderiv ℝ (fderiv ℝ g) x (t • d)‖ * ‖d‖ :=
                ContinuousLinearMap.le_opNorm _ d
            _ ≤ (M * ‖t • d‖) * ‖d‖ :=
                mul_le_mul_of_nonneg_right (hDg_bound_seg t ht_icc) (norm_nonneg d)
            _ = M * ‖d‖ ^ 2 * t := by
                rw [norm_smul, Real.norm_of_nonneg ht_icc.1]
                ring
        linarith [(abs_le.mp h1).2]
      have h01 : ψ 0 ≤ ψ 1 :=
        hψ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
      have hψ0 : ψ 0 = 0 := by
        simp [ψ, φ]
      have hφ1 : φ 1 = rem := by
        dsimp [φ, rem, d]
        rw [one_smul, one_smul, one_pow, mul_one, add_sub_cancel]
        abel
      have hinner_rem : L_v rem = ‖rem‖ := by
        dsimp [L_v, v]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hn_rem.ne']
      rw [hψ0, show ψ 1 = M / 2 * ‖d‖ ^ 2 - ‖rem‖ by
        dsimp [ψ]
        rw [one_pow, mul_one, hφ1, hinner_rem]] at h01
      linarith
  refine ⟨hpart2, hrem_le.trans_lt ?_⟩
  have hsq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hxy_pos
  have hlt_half : M / 2 < ε / 4 := by linarith
  exact mul_lt_mul_of_pos_right hlt_half hsq_pos

/-- **Lemma 5.5 (`\label{bfgs_assumption}`, `Revision_Paper.tex:1090-1122`)**:
Combining Lemma 5.4 with the BFGS Hessian-approximation accuracy
`‖(D²f^i(x_k) - B^i_k)(y - x_k)‖ / ‖y - x_k‖ < ε / 2` yields the linear and quadratic model
error bounds `< ε * ‖y - x_k‖` (`\eqref{assump_1}`) and `< (ε / 2) * ‖y - x_k‖^2`
(`\eqref{assump_2}`). -/
theorem bfgs_linear_and_quadratic_approx_bounds {F : FiniteSetObj n m p}
    {V : Set (EuclidVec n)} (hV : Convex ℝ V) {ε δ : ℝ}
    {x_k y : EuclidVec n} (hx_k : x_k ∈ V) (hy : y ∈ V)
    (hyx_pos : 0 < ‖y - x_k‖) (hyx_lt : ‖y - x_k‖ < δ)
    {i : Fin p} {B_i : HessianApprox n m}
    (hH : ∀ z ∈ V, ‖z - x_k‖ < δ →
      ‖fderiv ℝ (fderiv ℝ (F.f i)) z - fderiv ℝ (fderiv ℝ (F.f i)) x_k‖ < ε / 2)
    (hBFGS :
      ‖(fderiv ℝ (fderiv ℝ (F.f i)) x_k - hessianCLM B_i) (y - x_k)‖ / ‖y - x_k‖ < ε / 2) :
    ‖fderiv ℝ (F.f i) y - (fderiv ℝ (F.f i) x_k + hessianCLM B_i (y - x_k))‖ <
        ε * ‖y - x_k‖ ∧
      ‖F.f i y - (F.f i x_k + fderiv ℝ (F.f i) x_k (y - x_k) +
        (2⁻¹ : ℝ) • quadEval B_i (y - x_k))‖ <
        (ε / 2) * ‖y - x_k‖ ^ 2 := by
  obtain ⟨htay1, htay2⟩ :=
    taylor_fderiv_and_value_bounds (F.contDiff_two i) hV hx_k hy hyx_pos hyx_lt hH
  have hdm : ‖(fderiv ℝ (fderiv ℝ (F.f i)) x_k - hessianCLM B_i) (y - x_k)‖ <
      (ε / 2) * ‖y - x_k‖ :=
    (div_lt_iff₀ hyx_pos).mp hBFGS
  refine ⟨?_, ?_⟩
  · have htri : ‖fderiv ℝ (F.f i) y - (fderiv ℝ (F.f i) x_k + hessianCLM B_i (y - x_k))‖ ≤
        ‖fderiv ℝ (F.f i) y -
          (fderiv ℝ (F.f i) x_k + fderiv ℝ (fderiv ℝ (F.f i)) x_k (y - x_k))‖ +
        ‖(fderiv ℝ (fderiv ℝ (F.f i)) x_k - hessianCLM B_i) (y - x_k)‖ := by
      have hrew : fderiv ℝ (F.f i) y - (fderiv ℝ (F.f i) x_k + hessianCLM B_i (y - x_k)) =
          (fderiv ℝ (F.f i) y -
            (fderiv ℝ (F.f i) x_k + fderiv ℝ (fderiv ℝ (F.f i)) x_k (y - x_k))) +
          (fderiv ℝ (fderiv ℝ (F.f i)) x_k - hessianCLM B_i) (y - x_k) := by
        rw [sub_apply]
        abel
      rw [hrew]
      exact norm_add_le _ _
    linarith
  · have hquad_diff : ‖(2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (F.f i)) x_k (y - x_k) (y - x_k) -
        (2⁻¹ : ℝ) • quadEval B_i (y - x_k)‖ < (ε / 4) * ‖y - x_k‖ ^ 2 := by
      rw [← hessianCLM_self B_i (y - x_k), ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      have hop : ‖((fderiv ℝ (fderiv ℝ (F.f i)) x_k - hessianCLM B_i) (y - x_k)) (y - x_k)‖ ≤
          ‖(fderiv ℝ (fderiv ℝ (F.f i)) x_k - hessianCLM B_i) (y - x_k)‖ * ‖y - x_k‖ :=
        ContinuousLinearMap.le_opNorm _ (y - x_k)
      have hlt_prod : ‖(fderiv ℝ (fderiv ℝ (F.f i)) x_k - hessianCLM B_i) (y - x_k)‖ *
          ‖y - x_k‖ < (ε / 2) * ‖y - x_k‖ ^ 2 := by
        calc
          ‖(fderiv ℝ (fderiv ℝ (F.f i)) x_k - hessianCLM B_i) (y - x_k)‖ * ‖y - x_k‖
            < ((ε / 2) * ‖y - x_k‖) * ‖y - x_k‖ := mul_lt_mul_of_pos_right hdm hyx_pos
          _ = (ε / 2) * ‖y - x_k‖ ^ 2 := by ring
      change 2⁻¹ * ‖((fderiv ℝ (fderiv ℝ (F.f i)) x_k - hessianCLM B_i) (y - x_k)) (y - x_k)‖ < _
      linarith
    have htri : ‖F.f i y - (F.f i x_k + fderiv ℝ (F.f i) x_k (y - x_k) +
          (2⁻¹ : ℝ) • quadEval B_i (y - x_k))‖ ≤
        ‖F.f i y - (F.f i x_k + fderiv ℝ (F.f i) x_k (y - x_k) +
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (F.f i)) x_k (y - x_k) (y - x_k))‖ +
        ‖(2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (F.f i)) x_k (y - x_k) (y - x_k) -
          (2⁻¹ : ℝ) • quadEval B_i (y - x_k)‖ := by
      have hrew : F.f i y - (F.f i x_k + fderiv ℝ (F.f i) x_k (y - x_k) +
            (2⁻¹ : ℝ) • quadEval B_i (y - x_k)) =
          (F.f i y - (F.f i x_k + fderiv ℝ (F.f i) x_k (y - x_k) +
            (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (F.f i)) x_k (y - x_k) (y - x_k))) +
          ((2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (F.f i)) x_k (y - x_k) (y - x_k) -
            (2⁻¹ : ℝ) • quadEval B_i (y - x_k)) := by abel
      rw [hrew]
      exact norm_add_le _ _
    linarith

end TaylorAndBFGSBounds

/-! ### KKT Dual Weights and Theorem 5.6 (Superlinear Convergence) -/

section SuperlinearConvergence

variable {n m p : ℕ}

private theorem continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Compact convex dual-weight simplex
`W_e = {w : Fin w_len → ℝ^m | (∀ j, w_j ∈ K*) ∧ ∑_j ⟪e, w_j⟫ = 1}`. -/
def dualWeightSimplex (K : ProperCone ℝ (EuclidVec m)) (e : EuclidVec m) (w_len : ℕ) :
    Set (Fin w_len → EuclidVec m) :=
  {w | (∀ j : Fin w_len, w j ∈ dualCone K) ∧ ∑ j : Fin w_len, inner ℝ e (w j) = 1}

theorem isCompact_dualWeightSimplex [NeZero m] {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m))) (w_len : ℕ) :
    IsCompact (dualWeightSimplex K e w_len) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨L, _, hLip⟩ := ProperCone.lipschitzWith_gerstewitz htop he
  have hclosed : IsClosed (dualWeightSimplex K e w_len) := by
    have h1 : IsClosed {w : Fin w_len → EuclidVec m | ∀ j, w j ∈ dualCone K} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ (dualCone K).isClosed.preimage (continuous_apply j)
    have h2 : IsClosed {w : Fin w_len → EuclidVec m | ∑ j, inner ℝ e (w j) = 1} :=
      isClosed_eq (continuous_sum_finset _ fun j _ ↦
        continuous_const.inner (𝕜 := ℝ) (continuous_apply j)) continuous_const
    exact h1.inter h2
  have hsub : dualWeightSimplex K e w_len ⊆
      Set.univ.pi (fun _ : Fin w_len ↦ Metric.closedBall (0 : EuclidVec m) (L : ℝ)) := by
    intro w hw j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnn_j : ∀ j', 0 ≤ inner ℝ e (w j') := fun j' ↦ hw.1 j' (interior_subset he)
    have hle_1 : inner ℝ e (w j) ≤ 1 := by
      rw [← hw.2]
      exact Finset.single_le_sum (fun j' _ ↦ hnn_j j') (Finset.mem_univ j)
    calc
      ‖w j‖ ≤ (L : ℝ) * inner ℝ e (w j) :=
        norm_le_mul_inner_of_mem_dualCone hK he hLip (hw.1 j)
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left hle_1 (NNReal.coe_nonneg L)
      _ = (L : ℝ) := mul_one _
  exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (L : ℝ)).of_isClosed_subset hclosed hsub

theorem convex_dualWeightSimplex (K : ProperCone ℝ (EuclidVec m)) (e : EuclidVec m)
    (w_len : ℕ) : Convex ℝ (dualWeightSimplex K e w_len) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun j ↦ (dualCone K).add_mem ((dualCone K).smul_mem (hw₁.1 j) ha)
    ((dualCone K).smul_mem (hw₂.1 j) hb), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right,
    Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2, hw₂.2]
  linarith

/-- First-order KKT dual-weight optimality for `uStar` minimizing `ξ_x(a, ·)`
(`\eqref{super_2}`, `Revision_Paper.tex:1147-1148`):
there exists `w ∈ dualWeightSimplex K e a.length` attaining `ξ_x(a, uStar)` such that for every
direction `d ∈ ℝ^n`, `∑_j ⟪Df^{a_j}(x)[d] + B^{a_j}(uStar)[d], w_j⟫ = 0`. -/
theorem exists_dualWeights_kkt_of_isMin [NeZero m] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hSymm : ∀ i l, (B i l).IsSymm)
    {x : EuclidVec n} {a : List (Fin p)} (ha : a ≠ [])
    {uStar : EuclidVec n} (hmin : ∀ u, xiFunc F K e B x a uStar ≤ xiFunc F K e B x a u) :
    ∃ w ∈ dualWeightSimplex K e a.length,
      ∑ j : Fin a.length,
        inner ℝ (fderiv ℝ (F.f a[j]) x uStar + (2⁻¹ : ℝ) • quadEval (B a[j]) uStar) (w j) =
        xiFunc F K e B x a uStar ∧
      (∀ d : EuclidVec n,
        ∑ j : Fin a.length,
          inner ℝ (fderiv ℝ (F.f a[j]) x d + hessianCLM (B a[j]) uStar d) (w j) = 0) := by
  let Ψ : (Fin a.length → EuclidVec m) → EuclidVec n → ℝ := fun w u ↦
    ∑ j : Fin a.length,
      inner ℝ (fderiv ℝ (F.f a[j]) x u + (2⁻¹ : ℝ) • quadEval (B a[j]) u) (w j)
  -- `Ψ(w, u) ≤ ξ_x(a, u)` for every `w ∈ dualWeightSimplex`, with equality for some `w`.
  have hΨ_le_xi : ∀ w ∈ dualWeightSimplex K e a.length, ∀ u : EuclidVec n,
      Ψ w u ≤ xiFunc F K e B x a u := by
    intro w hw u
    have hterm_le : ∀ j : Fin a.length,
        inner ℝ (fderiv ℝ (F.f a[j]) x u + (2⁻¹ : ℝ) • quadEval (B a[j]) u) (w j) ≤
          inner ℝ e (w j) * xiFunc F K e B x a u := by
      intro j
      rcases eq_or_ne (w j) 0 with hw0 | hw_ne
      · simp [hw0]
      · have hew : 0 < inner ℝ e (w j) :=
          ProperCone.inner_pos_of_mem_interior_of_mem_innerDual he (hw.1 j) hw_ne
        let v_j : EuclidVec m := (inner ℝ e (w j))⁻¹ • w j
        have hv_j : v_j ∈ dualSlice K e := by
          refine ⟨(dualCone K).smul_mem (hw.1 j) (inv_nonneg.mpr hew.le), ?_⟩
          rw [inner_smul_right, inv_mul_cancel₀ hew.ne']
        have h1 := inner_le_gerstewitz_of_mem_dualSlice hK he hv_j
          (fderiv ℝ (F.f a[j]) x u + (2⁻¹ : ℝ) • quadEval (B a[j]) u)
        have h2 := le_xiFunc_of_mem (F := F) (K := K) (e := e) (B := B) (x := x)
          (List.getElem_mem j.2) u
        have h2' : K.gerstewitz e (fderiv ℝ (F.f a[j]) x u + (2⁻¹ : ℝ) • quadEval (B a[j]) u) ≤
            xiFunc F K e B x a u := h2
        have h3 := h1.trans h2'
        dsimp [v_j] at h3
        rw [inner_smul_right] at h3
        have hm := mul_le_mul_of_nonneg_left h3 hew.le
        rwa [← mul_assoc, mul_inv_cancel₀ hew.ne', one_mul] at hm
    calc
      Ψ w u ≤ ∑ j : Fin a.length, inner ℝ e (w j) * xiFunc F K e B x a u :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (∑ j : Fin a.length, inner ℝ e (w j)) * xiFunc F K e B x a u :=
        (Finset.sum_mul _ _ _).symm
      _ = xiFunc F K e B x a u := by rw [hw.2, one_mul]
  have hex_att : ∀ u : EuclidVec n, ∃ w ∈ dualWeightSimplex K e a.length,
      Ψ w u = xiFunc F K e B x a u := by
    intro u
    rw [xiFunc_eq_sup' ha]
    obtain ⟨i_m, hi_m, hmax_i⟩ := Finset.exists_mem_eq_sup' (toFinset_nonempty_of_ne_nil ha)
      (fun i ↦ K.gerstewitz e (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B i) u))
    have hi_a : i_m ∈ a := List.mem_toFinset.mp hi_m
    rw [List.mem_iff_get] at hi_a
    obtain ⟨j₀, hj₀⟩ := hi_a
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := exists_mem_dualSlice_gerstewitz hK he
      (fderiv ℝ (F.f i_m) x u + (2⁻¹ : ℝ) • quadEval (B i_m) u)
    let w : Fin a.length → EuclidVec m := fun j ↦ if j = j₀ then v₀ else 0
    have hw_mem : w ∈ dualWeightSimplex K e a.length := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp [w]
        split_ifs
        · exact hv₀.1
        · exact (dualCone K).zero_mem
      · rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [w, hj])
          (fun h ↦ False.elim (h (Finset.mem_univ j₀)))]
        simp [w, hv₀.2]
    refine ⟨w, hw_mem, ?_⟩
    simp only [Ψ, w]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
      (fun h ↦ False.elim (h (Finset.mem_univ j₀)))]
    have hj₀' : a[j₀] = i_m := by simpa [List.get_eq_getElem] using hj₀
    simp only [↓reduceIte, hj₀', hv₀_eq, hmax_i]
  -- Active dual set `W_act` at `uStar` is nonempty, convex, and compact.
  let xi_star : ℝ := xiFunc F K e B x a uStar
  let W_act : Set (Fin a.length → EuclidVec m) :=
    {w ∈ dualWeightSimplex K e a.length | Ψ w uStar = xi_star}
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hex_att uStar
  have hW_act_ne : W_act.Nonempty := ⟨w₀, hw₀_mem, hw₀_eq⟩
  have hΨ_cont_w : ∀ u : EuclidVec n, Continuous (fun w ↦ Ψ w u) := fun u ↦
    continuous_sum_finset _ fun j _ ↦ continuous_const.inner (𝕜 := ℝ) (continuous_apply j)
  have hW_act_comp : IsCompact W_act :=
    (isCompact_dualWeightSimplex hK he a.length).inter_right
      (isClosed_eq (hΨ_cont_w uStar) continuous_const)
  have hW_act_conv : Convex ℝ W_act := by
    intro w₁ hw₁ w₂ hw₂ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨convex_dualWeightSimplex K e a.length hw₁.1 hw₂.1 hc₁ hc₂ hsum, ?_⟩
    have hΨ_lin : Ψ (c₁ • w₁ + c₂ • w₂) uStar = c₁ * Ψ w₁ uStar + c₂ * Ψ w₂ uStar := by
      dsimp only [Ψ]
      simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : Ψ w₁ uStar = xi_star := hw₁.2
    have h2 : Ψ w₂ uStar = xi_star := hw₂.2
    rw [hΨ_lin, h1, h2, ← add_mul, hsum, one_mul]
  -- Continuous linear Riesz gradient map `G : (Fin a.length → EuclidVec m) →L[ℝ] EuclidVec n`.
  let G_lin : (Fin a.length → EuclidVec m) →ₗ[ℝ] EuclidVec n :=
    { toFun := fun w ↦
        (InnerProductSpace.toDual ℝ (EuclidVec n)).symm
          (∑ j : Fin a.length,
            (InnerProductSpace.toDual ℝ (EuclidVec m) (w j)).comp
              (fderiv ℝ (F.f a[j]) x + hessianCLM (B a[j]) uStar))
      map_add' := fun w₁ w₂ ↦ by
        rw [← map_add]
        congr 1
        ext d
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
          add_apply, Pi.add_apply, map_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply, ← map_smul]
        congr 1
        ext d
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
          smul_apply, Pi.smul_apply, map_smul, Finset.smul_sum] }
  let G : (Fin a.length → EuclidVec m) →L[ℝ] EuclidVec n := G_lin.toContinuousLinearMap
  have hG_inner : ∀ (w : Fin a.length → EuclidVec m) (d : EuclidVec n),
      inner ℝ (G w) d = ∑ j : Fin a.length,
        inner ℝ (fderiv ℝ (F.f a[j]) x d + hessianCLM (B a[j]) uStar d) (w j) := by
    intro w d
    dsimp [G, G_lin]
    rw [InnerProductSpace.toDual_symm_apply]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      add_apply, InnerProductSpace.toDual_apply_apply]
    exact Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
  -- Minimum-norm element `g₀` of the compact convex image `G '' W_act`.
  let C : Set (EuclidVec n) := G '' W_act
  have hC_comp : IsCompact C := hW_act_comp.image G.continuous
  have hC_conv : Convex ℝ C := hW_act_conv.linear_image G.toLinearMap
  obtain ⟨g₀, hg₀_mem, hg₀_min⟩ :=
    hC_comp.exists_isMinOn (hW_act_ne.image G) (continuous_norm.pow 2).continuousOn
  -- Show `g₀ = 0`; otherwise `d = -g₀` strictly decreases `ξ_x(a, uStar + t • d)` for small `t`.
  have hg₀_zero : g₀ = 0 := by
    by_contra hg₀_ne
    have hnorm_sq_pos : 0 < ‖g₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg₀_ne)
    have hsep : ∀ g ∈ C, ‖g₀‖ ^ 2 ≤ inner ℝ g g₀ := by
      intro g hg
      by_contra! hlt
      let diff : ℝ := inner ℝ g₀ (g - g₀)
      have hdiff_neg : diff < 0 := by
        dsimp [diff]
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm g g₀]
        linarith
      let θ : ℝ := min (2⁻¹ : ℝ) (-diff / (‖g - g₀‖ ^ 2 + 1))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (neg_pos.mpr hdiff_neg) (by positivity))
      have hθ_le : θ ≤ 2⁻¹ := min_le_left _ _
      have hcomb_mem : (1 - θ) • g₀ + θ • g ∈ C :=
        hC_conv hg₀_mem hg (by linarith) hθ_pos.le (by ring)
      have hmin_ineq : ‖g₀‖ ^ 2 ≤ ‖(1 - θ) • g₀ + θ • g‖ ^ 2 :=
        isMinOn_iff.mp hg₀_min _ hcomb_mem
      have hrew : (1 - θ) • g₀ + θ • g = g₀ + θ • (g - g₀) := by module
      rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hθ_pos.le, mul_pow,
        inner_smul_right] at hmin_ineq
      have hθ_bound : θ * ‖g - g₀‖ ^ 2 < -diff := by
        have h1 : θ ≤ -diff / (‖g - g₀‖ ^ 2 + 1) := min_le_right _ _
        have h2 : (-diff / (‖g - g₀‖ ^ 2 + 1)) * ‖g - g₀‖ ^ 2 < -diff := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [sq_nonneg ‖g - g₀‖]
        exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_lt h2
      nlinarith [mul_lt_mul_of_pos_left hθ_bound hθ_pos]
    let d : EuclidVec n := -g₀
    have hexp : ∀ (w : Fin a.length → EuclidVec m) (t : ℝ),
        Ψ w (uStar + t • d) = Ψ w uStar + t * inner ℝ (G w) d +
          (t ^ 2 / 2) * ∑ j : Fin a.length, inner ℝ (quadEval (B a[j]) d) (w j) := by
      intro w t
      simp only [Ψ, hG_inner]
      have hterm : ∀ j : Fin a.length,
          inner ℝ (fderiv ℝ (F.f a[j]) x (uStar + t • d) +
              (2⁻¹ : ℝ) • quadEval (B a[j]) (uStar + t • d)) (w j) =
            inner ℝ (fderiv ℝ (F.f a[j]) x uStar + (2⁻¹ : ℝ) • quadEval (B a[j]) uStar) (w j) +
            t * inner ℝ (fderiv ℝ (F.f a[j]) x d + hessianCLM (B a[j]) uStar d) (w j) +
            (t ^ 2 / 2) * inner ℝ (quadEval (B a[j]) d) (w j) := by
        intro j
        rw [map_add, map_smul, quadEval_add (hSymm a[j]), quadEval_smul,
          hessianCLM (B a[j]) uStar |>.map_smul]
        have hvec : fderiv ℝ (F.f a[j]) x uStar + t • fderiv ℝ (F.f a[j]) x d +
            (2⁻¹ : ℝ) • (quadEval (B a[j]) uStar + (2 : ℝ) • (t • hessianCLM (B a[j]) uStar d) +
              (t ^ 2) • quadEval (B a[j]) d) =
            (fderiv ℝ (F.f a[j]) x uStar + (2⁻¹ : ℝ) • quadEval (B a[j]) uStar) +
            t • (fderiv ℝ (F.f a[j]) x d + hessianCLM (B a[j]) uStar d) +
            (t ^ 2 / 2) • quadEval (B a[j]) d := by module
        rw [hvec, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real]
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Uniform bounds on compact `dualWeightSimplex`.
    let S_w := dualWeightSimplex K e a.length
    have hSw_comp := isCompact_dualWeightSimplex hK he a.length
    have hSw_ne : S_w.Nonempty := ⟨w₀, hw₀_mem⟩
    let q_sum : (Fin a.length → EuclidVec m) → ℝ :=
      fun w ↦ ∑ j : Fin a.length, @inner ℝ (EuclidVec m) _ (quadEval (B a[j]) d) (w j)
    let q_fn : (Fin a.length → EuclidVec m) → ℝ := fun w ↦ |q_sum w|
    have hq_cont : Continuous q_fn :=
      continuous_abs.comp (continuous_sum_finset _ fun j _ ↦
        continuous_const.inner (𝕜 := ℝ) (continuous_apply j))
    obtain ⟨w_Q, _, hmax_Q⟩ := hSw_comp.exists_isMaxOn hSw_ne hq_cont.continuousOn
    let M_Q : ℝ := q_fn w_Q + 1
    have hM_Q_pos : 0 < M_Q := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    let g_fn : (Fin a.length → EuclidVec m) → ℝ := fun w ↦ |inner ℝ (G w) d|
    have hg_cont : Continuous g_fn :=
      continuous_abs.comp (G.continuous.inner (𝕜 := ℝ) continuous_const)
    obtain ⟨w_G, _, hmax_G⟩ := hSw_comp.exists_isMaxOn hSw_ne hg_cont.continuousOn
    let M_G : ℝ := g_fn w_G + 1
    have hM_G_pos : 0 < M_G := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    let K_bad : Set (Fin a.length → EuclidVec m) :=
      {w ∈ S_w | -(‖g₀‖ ^ 2 / 2) ≤ inner ℝ (G w) d}
    have hK_bad_comp : IsCompact K_bad := hSw_comp.inter_right
      (isClosed_le continuous_const (G.continuous.inner (𝕜 := ℝ) continuous_const))
    -- Gap `δ_gap > 0` on `K_bad` (vacuously `1` when `K_bad = ∅`).
    have hgap_ex : ∃ δ_gap > 0, ∀ w ∈ K_bad, Ψ w uStar ≤ xi_star - δ_gap := by
      rcases K_bad.eq_empty_or_nonempty with hemp | hbad_ne
      · exact ⟨1, zero_lt_one, fun w hw ↦ by rw [hemp] at hw; exact False.elim hw⟩
      · obtain ⟨w_b, hw_b, hmax_b⟩ :=
          hK_bad_comp.exists_isMaxOn hbad_ne (hΨ_cont_w uStar).continuousOn
        have hlt_b : Ψ w_b uStar < xi_star := by
          refine lt_of_le_of_ne (hΨ_le_xi w_b hw_b.1 uStar) fun heq ↦ ?_
          have hw_act : w_b ∈ W_act := ⟨hw_b.1, heq⟩
          have hge := hsep (G w_b) ⟨w_b, hw_act, rfl⟩
          have hbad_ineq : -(‖g₀‖ ^ 2 / 2) ≤ inner ℝ (G w_b) d := hw_b.2
          dsimp [d] at hbad_ineq
          rw [inner_neg_right] at hbad_ineq
          linarith
        exact ⟨xi_star - Ψ w_b uStar, sub_pos.mpr hlt_b, fun w hw ↦ by
          have h : Ψ w uStar ≤ Ψ w_b uStar := isMaxOn_iff.mp hmax_b w hw
          linarith⟩
    obtain ⟨δ_gap, hδ_gap, hbad_le⟩ := hgap_ex
    let t : ℝ := min (‖g₀‖ ^ 2 / (2 * M_Q)) (min 1 (δ_gap / (2 * (M_G + M_Q))))
    have ht_pos : 0 < t :=
      lt_min (div_pos hnorm_sq_pos (by positivity))
        (lt_min zero_lt_one (div_pos hδ_gap (by positivity)))
    have ht_le1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨w_t, hw_t, hw_t_eq⟩ := hex_att (uStar + t • d)
    have hstrict_w : Ψ w_t (uStar + t • d) < xi_star := by
      have hexp_wt : Ψ w_t (uStar + t • d) =
          Ψ w_t uStar + t * inner ℝ (G w_t) d + (t ^ 2 / 2) * q_sum w_t := hexp w_t t
      rw [hexp_wt]
      have hQ_le : q_sum w_t ≤ M_Q := by
        have hm : q_fn w_t ≤ q_fn w_Q := isMaxOn_iff.mp hmax_Q w_t hw_t
        have hle : q_sum w_t ≤ q_fn w_t := le_abs_self _
        exact (hle.trans hm).trans (lt_add_one (q_fn w_Q)).le
      by_cases hbad : w_t ∈ K_bad
      · have hΨ_le := hbad_le w_t hbad
        have hG_le : inner ℝ (G w_t) d ≤ M_G := by
          have hm : g_fn w_t ≤ g_fn w_G := isMaxOn_iff.mp hmax_G w_t hw_t
          have hle : inner ℝ (G w_t) d ≤ g_fn w_t := le_abs_self _
          exact (hle.trans hm).trans (lt_add_one (g_fn w_G)).le
        have ht_gap : t * (M_G + M_Q) ≤ δ_gap / 2 := by
          have h1 : t ≤ δ_gap / (2 * (M_G + M_Q)) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ M_G + M_Q)
          calc
            t * (M_G + M_Q) ≤ δ_gap / (2 * (M_G + M_Q)) * (M_G + M_Q) := hm
            _ = δ_gap / 2 := by field_simp [(add_pos hM_G_pos hM_Q_pos).ne']
        have ht2 : t ^ 2 / 2 ≤ t := by nlinarith [ht_pos, ht_le1]
        have ht2_le : t ^ 2 / 2 * M_Q ≤ t * M_Q :=
          mul_le_mul_of_nonneg_right ht2 hM_Q_pos.le
        have hG_t : t * inner ℝ (G w_t) d ≤ t * M_G :=
          mul_le_mul_of_nonneg_left hG_le ht_pos.le
        have hQ_t : (t ^ 2 / 2) * q_sum w_t ≤ t * M_Q :=
          (mul_le_mul_of_nonneg_left hQ_le (by positivity : 0 ≤ t ^ 2 / 2)).trans ht2_le
        have hadd_t : t * M_G + t * M_Q = t * (M_G + M_Q) := by ring
        linarith
      · have hgood : inner ℝ (G w_t) d < -(‖g₀‖ ^ 2 / 2) := by
          by_contra! hge
          exact hbad ⟨hw_t, hge⟩
        have hΨ_le := hΨ_le_xi w_t hw_t uStar
        have ht_q : t * M_Q ≤ ‖g₀‖ ^ 2 / 2 := by
          have h1 : t ≤ ‖g₀‖ ^ 2 / (2 * M_Q) := min_le_left _ _
          have hm := mul_le_mul_of_nonneg_right h1 hM_Q_pos.le
          calc
            t * M_Q ≤ ‖g₀‖ ^ 2 / (2 * M_Q) * M_Q := hm
            _ = ‖g₀‖ ^ 2 / 2 := by field_simp [hM_Q_pos.ne']
        have hmul_lt := mul_lt_mul_of_pos_left hgood ht_pos
        have hmul_q := mul_le_mul_of_nonneg_left ht_q ht_pos.le
        have hQ_t : (t ^ 2 / 2) * q_sum w_t ≤ (t * (t * M_Q)) / 2 := by
          calc
            (t ^ 2 / 2) * q_sum w_t ≤ (t ^ 2 / 2) * M_Q :=
                mul_le_mul_of_nonneg_left hQ_le (by positivity : 0 ≤ t ^ 2 / 2)
            _ = (t * (t * M_Q)) / 2 := by ring
        have hhalf_g : t * -(‖g₀‖ ^ 2 / 2) + (t * (‖g₀‖ ^ 2 / 2)) / 2 < 0 := by
          have hp : 0 < t * (‖g₀‖ ^ 2 / 2) := mul_pos ht_pos (half_pos hnorm_sq_pos)
          linarith
        linarith
    rw [hw_t_eq] at hstrict_w
    exact (not_lt_of_ge (hmin (uStar + t • d))) hstrict_w
  rw [hg₀_zero] at hg₀_mem
  obtain ⟨wStar, hwStar, hGw0⟩ := hg₀_mem
  exact ⟨wStar, hwStar.1, hwStar.2, fun d ↦ by rw [← hG_inner, hGw0, inner_zero_left]⟩

/-- Optimal-value quadratic upper bound at the minimizer `uStar` of `ξ_x(a, ·)`:
if every `B i` has `K`-coercivity modulus `p_min`, then
`ξ_x(a, uStar) ≤ -(p_min / 2) * ‖uStar‖^2`. -/
theorem xiFunc_min_le_neg_half_mul_norm_sq [NeZero m] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hSymm : ∀ i l, (B i l).IsSymm)
    {p_min : ℝ} (hcoerc : ∀ i u, ConeLe K ((p_min * ‖u‖ ^ 2) • e) (quadEval (B i) u))
    {x : EuclidVec n} {a : List (Fin p)} (ha : a ≠ [])
    {uStar : EuclidVec n} (hmin : ∀ u, xiFunc F K e B x a uStar ≤ xiFunc F K e B x a u) :
    xiFunc F K e B x a uStar ≤ -(p_min / 2) * ‖uStar‖ ^ 2 := by
  obtain ⟨w, hw, hval, hkkt⟩ := exists_dualWeights_kkt_of_isMin hK he hSymm ha hmin
  have hk0 := hkkt uStar
  simp only [hessianCLM_self] at hk0
  have hval_q : xiFunc F K e B x a uStar =
      -(2⁻¹ : ℝ) * ∑ j : Fin a.length, inner ℝ (quadEval (B a[j]) uStar) (w j) := by
    have hsplit : ∑ j : Fin a.length,
        inner ℝ (fderiv ℝ (F.f a[j]) x uStar + (2⁻¹ : ℝ) • quadEval (B a[j]) uStar) (w j) =
        (∑ j : Fin a.length,
          inner ℝ (fderiv ℝ (F.f a[j]) x uStar + quadEval (B a[j]) uStar) (w j)) -
        (2⁻¹ : ℝ) * ∑ j : Fin a.length, inner ℝ (quadEval (B a[j]) uStar) (w j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← real_inner_smul_left, ← inner_sub_left]
      congr 1
      module
    rw [← hval, hsplit, hk0, zero_sub, neg_mul]
  have hq_ge : p_min * ‖uStar‖ ^ 2 ≤
      ∑ j : Fin a.length, inner ℝ (quadEval (B a[j]) uStar) (w j) := by
    have hterm : ∀ j : Fin a.length,
        (p_min * ‖uStar‖ ^ 2) * inner ℝ e (w j) ≤
          inner ℝ (quadEval (B a[j]) uStar) (w j) := by
      intro j
      have hmem : quadEval (B a[j]) uStar - (p_min * ‖uStar‖ ^ 2) • e ∈ K :=
        hcoerc a[j] uStar
      have hdual : 0 ≤ inner ℝ (quadEval (B a[j]) uStar - (p_min * ‖uStar‖ ^ 2) • e) (w j) :=
        (mem_dualCone_iff.mp (hw.1 j)) _ hmem
      rw [inner_sub_left, real_inner_smul_left] at hdual
      linarith
    calc
      p_min * ‖uStar‖ ^ 2
        = (p_min * ‖uStar‖ ^ 2) * ∑ j : Fin a.length, inner ℝ e (w j) := by
            rw [hw.2, mul_one]
      _ = ∑ j : Fin a.length, (p_min * ‖uStar‖ ^ 2) * inner ℝ e (w j) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin a.length, inner ℝ (quadEval (B a[j]) uStar) (w j) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
  rw [hval_q]
  linarith

/-- **Repaired Theorem 5.6 (Unit Step Acceptance & Local Q-Superlinear Convergence,
`Revision_Paper.tex:1126-1213`)**:
Let `run` be an Algorithm 1 trajectory with `β ∈ (0, 1)` and `ν ∈ (0, 1)` converging
(`run.x → xBar`) such that:
1. `B^i_k` satisfies Assumption `(i)` (`p_min • e ≤_K quadEval ≤_K q_max • e`, `p_min > 0`) with
   `β * q_max < (1 - β) * p_min` (which equals `β < 1 / 2` in the isotropic/single-modulus case
   `p_min = q_max = q` of `Revision_Paper.tex:1150, 1162-1166`),
2. the active partition branch stabilizes (`∀ᶠ k in atTop, run.a k = aBar`), and
3. the Dennis–Moré condition holds along `aBar`:
   `Tendsto (fun k ↦ ‖(D²f^i(x_k) - B^i_k)(u_k)‖ / ‖u_k‖) atTop (𝓝 0)` for every `i ∈ aBar`.
Then:
- for sufficiently large `k`, the unit step `t_k = 1` (`run.q k = 0`) is accepted,
- `Tendsto (fun k ↦ ‖run.u (k + 1)‖ / ‖run.u k‖) atTop (𝓝 0)`, and
- `{x_k}` converges **Q-superlinearly** to `xBar`:
  `∀ τ > 0, ∀ᶠ k in atTop, ‖run.x (k + 1) - xBar‖ ≤ τ * ‖run.x k - xBar‖`
  (and `Tendsto (fun k ↦ ‖run.x (k + 1) - xBar‖ / ‖run.x k - xBar‖) atTop (𝓝 0)`). -/
theorem eventually_unit_step_and_superlinear [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {β ν : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (run : QuasiNewtonRun F K e β ν)
    {xBar : EuclidVec n} (hx : Tendsto run.x atTop (𝓝 xBar))
    {p_min q_max : ℝ} (hp_min : 0 < p_min)
    (hcoerc : ∀ k i u, ConeLe K ((p_min * ‖u‖ ^ 2) • e) (quadEval (run.B k i) u))
    (hq_bdd : ∀ k i u, ConeLe K (quadEval (run.B k i) u) ((q_max * ‖u‖ ^ 2) • e))
    (hβ_cond : β * q_max < (1 - β) * p_min)
    {aBar : List (Fin p)} (ha_ev : ∀ᶠ k in atTop, run.a k = aBar)
    (hDM : ∀ i ∈ aBar, Tendsto
      (fun k ↦ ‖(fderiv ℝ (fderiv ℝ (F.f i)) (run.x k) -
        hessianCLM (run.B k i)) (run.u k)‖ / ‖run.u k‖)
      atTop (𝓝 0)) :
    (∀ᶠ k in atTop, run.q k = 0 ∧ run.stepLength k = 1) ∧
      Tendsto (fun k ↦ ‖run.u (k + 1)‖ / ‖run.u k‖) atTop (𝓝 0) ∧
      (∀ τ : ℝ, 0 < τ → ∀ᶠ k in atTop, ‖run.x (k + 1) - xBar‖ ≤ τ * ‖run.x k - xBar‖) ∧
      Tendsto (fun k ↦ ‖run.x (k + 1) - xBar‖ / ‖run.x k - xBar‖) atTop (𝓝 0) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨L, hL_pos, hLip⟩ := ProperCone.lipschitzWith_gerstewitz htop he
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL_pos
  have hμ_pos : 0 < (1 - β) * p_min - β * q_max := sub_pos.mpr hβ_cond
  have hβ01 : β ∈ Set.Ioo (0 : ℝ) 1 := hβ
  -- Step 1: Show `run.u k → 0` via boundedness of `run.u`, `x_{k+1} - x_k → 0`, and
  -- Armijo-backtracking failure along any subsequence bounded away from `0`.
  have hu_zero : Tendsto run.u atTop (𝓝 0) := by
    by_contra hu_not_zero
    have hfreq_ex : ∃ c > (0 : ℝ), ∃ᶠ k in atTop, c ≤ ‖run.u k‖ := by
      rw [Metric.tendsto_nhds] at hu_not_zero
      by_contra! hall
      refine hu_not_zero fun c hc ↦ ?_
      filter_upwards [hall c hc] with k hk
      rwa [dist_zero_right]
    obtain ⟨c, hc_pos, hfreq_c⟩ := hfreq_ex
    have hu_bdd := isBounded_u_of_tendsto_of_unif_coercive hK he run hx hp_min hcoerc
    rw [isBounded_iff_forall_norm_le] at hu_bdd
    obtain ⟨R_u, hR_u⟩ := hu_bdd
    obtain ⟨φ₀, hφ₀_mono, hφ₀_c⟩ := Filter.extraction_of_frequently_atTop hfreq_c
    have hmem_ball : ∀ r, run.u (φ₀ r) ∈ Metric.closedBall (0 : EuclidVec n) (max 0 R_u) := by
      intro r
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR_u _ ⟨φ₀ r, rfl⟩).trans (le_max_right 0 R_u)
    obtain ⟨uBar, _, φ₁, hφ₁_mono, hφ₁_u⟩ :=
      (isCompact_closedBall (0 : EuclidVec n) (max 0 R_u)).tendsto_subseq hmem_ball
    let ψ : ℕ → ℕ := φ₀ ∘ φ₁
    have hψ_mono : StrictMono ψ := hφ₀_mono.comp hφ₁_mono
    have hψ_x : Tendsto (run.x ∘ ψ) atTop (𝓝 xBar) := hx.comp hψ_mono.tendsto_atTop
    have huBar_ge : c ≤ ‖uBar‖ := by
      have hn_lim : Tendsto (fun r ↦ ‖run.u (ψ r)‖) atTop (𝓝 ‖uBar‖) :=
        continuous_norm.continuousAt.tendsto.comp hφ₁_u
      exact ge_of_tendsto hn_lim (Filter.Eventually.of_forall fun r ↦ hφ₀_c (φ₁ r))
    -- Since `x_{k+1} - x_k = stepLength k • u_k → 0` and `‖u (ψ r)‖ ≥ c > 0`, `stepLength → 0`.
    have hdiff_x : Tendsto (fun k ↦ run.x (k + 1) - run.x k) atTop (𝓝 0) := by
      simpa [sub_self] using (hx.comp (tendsto_add_atTop_nat 1)).sub hx
    have hψ_t : Tendsto (fun r ↦ run.stepLength (ψ r)) atTop (𝓝 0) := by
      have hnorm_step : Tendsto (fun r ↦ ‖run.x (ψ r + 1) - run.x (ψ r)‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, norm_zero] using
          (continuous_norm.continuousAt.tendsto.comp (hdiff_x.comp hψ_mono.tendsto_atTop))
      refine squeeze_zero (fun r ↦ (run.stepLength_pos hν.1 (ψ r)).le) (fun r ↦ ?_)
        (by simpa [ zero_div ] using hnorm_step.div_const c)
      have heq_s : run.x (ψ r + 1) - run.x (ψ r) = run.stepLength (ψ r) • run.u (ψ r) := by
        rw [run.x_succ (ψ r), add_sub_cancel_left]
        rfl
      rw [heq_s, norm_smul, Real.norm_of_nonneg (run.stepLength_pos hν.1 (ψ r)).le,
        le_div_iff₀ hc_pos]
      exact mul_le_mul_of_nonneg_left (hφ₀_c (φ₁ r)) (run.stepLength_pos hν.1 (ψ r)).le
    have haBar_ne : aBar ≠ [] := by
      obtain ⟨k₀, hk₀⟩ := ha_ev.exists
      intro hnil
      have hlen := length_of_mem_partitionSet (hk₀ ▸ run.a_mem k₀)
      rw [hnil, List.length_nil] at hlen
      exact (minCard_pos hK (run.x k₀)).ne hlen
    have hev_a_ψ : ∀ᶠ r in atTop, run.a (ψ r) = aBar := hψ_mono.tendsto_atTop.eventually ha_ev
    have hex_i_κ : ∀ κ : ℕ, ∃ i ∈ aBar,
        (ν ^ (κ + 1))⁻¹ • (F.f i (xBar + (ν ^ (κ + 1)) • uBar) - F.f i xBar) -
          β • fderiv ℝ (F.f i) xBar uBar ∉ -interior (K : Set (EuclidVec m)) := by
      intro κ
      have hν_pos : 0 < ν ^ (κ + 1) := pow_pos hν.1 (κ + 1)
      have hev_lt : ∀ᶠ r in atTop, run.stepLength (ψ r) < ν ^ (κ + 1) :=
        hψ_t.eventually (gt_mem_nhds hν_pos)
      have hfail : ∀ᶠ r in atTop,
          ¬ IsArmijoStep F K β (run.x (ψ r)) aBar (run.u (ψ r)) (ν ^ (κ + 1)) := by
        filter_upwards [hev_lt, hev_a_ψ] with r hlt ha_r harm_κ
        have hq_le : run.q (ψ r) ≤ κ + 1 := (run.isLeast_q (ψ r)).2 (ha_r ▸ harm_κ)
        exact (not_lt_of_ge (pow_le_pow_of_le_one hν.1.le hν.2.le hq_le)) hlt
      have hfreq_i : ∃ i ∈ aBar.toFinset, ∃ᶠ r in atTop,
          ¬ ConeLe K (F.f i (run.x (ψ r) + (ν ^ (κ + 1)) • run.u (ψ r)))
            (F.f i (run.x (ψ r)) +
              (β * ν ^ (κ + 1)) • fderiv ℝ (F.f i) (run.x (ψ r)) (run.u (ψ r))) := by
        by_contra! hall_ev
        have hev_ok := (Finset.eventually_all _).mpr hall_ev
        obtain ⟨r, hr_f, hr_ok⟩ := (hfail.and hev_ok).exists
        exact hr_f fun i hi ↦ hr_ok i (List.mem_toFinset.mpr hi)
      obtain ⟨i, hi_fin, hfreq⟩ := hfreq_i
      refine ⟨i, List.mem_toFinset.mp hi_fin, ?_⟩
      let diff_fn : ℕ → EuclidVec m := fun r ↦
        (ν ^ (κ + 1))⁻¹ • (F.f i (run.x (ψ r) + (ν ^ (κ + 1)) • run.u (ψ r)) -
          F.f i (run.x (ψ r))) - β • fderiv ℝ (F.f i) (run.x (ψ r)) (run.u (ψ r))
      have hdiff_lim : Tendsto diff_fn atTop
          (𝓝 ((ν ^ (κ + 1))⁻¹ • (F.f i (xBar + (ν ^ (κ + 1)) • uBar) - F.f i xBar) -
            β • fderiv ℝ (F.f i) xBar uBar)) := by
        have hf1 := (F.continuous i).continuousAt.tendsto.comp
          (hψ_x.add (hφ₁_u.const_smul (ν ^ (κ + 1))))
        have hf2 := (F.continuous i).continuousAt.tendsto.comp hψ_x
        have hD :=
          (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
            (((F.continuous_fderiv i).continuousAt.tendsto.comp hψ_x).prodMk_nhds hφ₁_u)
        exact ((hf1.sub hf2).const_smul (ν ^ (κ + 1))⁻¹).sub (hD.const_smul β)
      obtain ⟨χ, hχ_mono, hχ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
      refine isOpen_interior.neg.isClosed_compl.mem_of_tendsto
        (hdiff_lim.comp hχ_mono.tendsto_atTop)
        (Filter.Eventually.of_forall fun m_idx hm_int ↦ hχ_not m_idx ?_)
      rw [Set.mem_neg] at hm_int
      have hsm := K.smul_mem (interior_subset hm_int) hν_pos.le
      dsimp only [Function.comp_def, diff_fn] at hsm
      rw [coneLe_iff]
      rwa [neg_sub, smul_sub, smul_smul, mul_comm (ν ^ (κ + 1)) β, smul_inv_smul₀ hν_pos.ne',
        show (β * ν ^ (κ + 1)) • fderiv ℝ (F.f i) (run.x (ψ (χ m_idx))) (run.u (ψ (χ m_idx))) -
            (F.f i (run.x (ψ (χ m_idx)) + (ν ^ (κ + 1)) • run.u (ψ (χ m_idx))) -
              F.f i (run.x (ψ (χ m_idx)))) =
            (F.f i (run.x (ψ (χ m_idx))) +
              (β * ν ^ (κ + 1)) • fderiv ℝ (F.f i) (run.x (ψ (χ m_idx))) (run.u (ψ (χ m_idx)))) -
              F.f i (run.x (ψ (χ m_idx)) + (ν ^ (κ + 1)) • run.u (ψ (χ m_idx))) by
                module] at hsm
    have hfreq_κ : ∃ i ∈ aBar.toFinset, ∃ᶠ κ in atTop,
        (ν ^ (κ + 1))⁻¹ • (F.f i (xBar + (ν ^ (κ + 1)) • uBar) - F.f i xBar) -
          β • fderiv ℝ (F.f i) xBar uBar ∉ -interior (K : Set (EuclidVec m)) := by
      by_contra! hall_ev_κ
      have hev_all := (Finset.eventually_all _).mpr hall_ev_κ
      obtain ⟨κ, hκ⟩ := hev_all.exists
      obtain ⟨i, hi, hnot⟩ := hex_i_κ κ
      exact hnot (hκ i (List.mem_toFinset.mpr hi))
    obtain ⟨iBar, hiBar_fin, hfreq_bar⟩ := hfreq_κ
    obtain ⟨ω, hω_mono, hω_not⟩ := Filter.extraction_of_frequently_atTop hfreq_bar
    have hν_tend : Tendsto (fun r ↦ ν ^ (ω r + 1)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one hν.1.le hν.2).comp
        ((tendsto_add_atTop_nat 1).comp hω_mono.tendsto_atTop),
        Filter.Eventually.of_forall fun _ ↦ pow_pos hν.1 _⟩
    have hslope_lim : Tendsto
        (fun r ↦ (ν ^ (ω r + 1))⁻¹ •
          (F.f iBar (xBar + (ν ^ (ω r + 1)) • uBar) - F.f iBar xBar) -
            β • fderiv ℝ (F.f iBar) xBar uBar)
        atTop (𝓝 ((1 - β) • fderiv ℝ (F.f iBar) xBar uBar)) := by
      have h0 := (tendsto_pos_slope_fderiv (F.differentiable iBar xBar) uBar).comp hν_tend
      have h1 := h0.sub (tendsto_const_nhds (x := β • fderiv ℝ (F.f iBar) xBar uBar))
      rwa [show fderiv ℝ (F.f iBar) xBar uBar - β • fderiv ℝ (F.f iBar) xBar uBar =
        (1 - β) • fderiv ℝ (F.f iBar) xBar uBar by module] at h1
    have hnot_1mβ := isOpen_interior.neg.isClosed_compl.mem_of_tendsto hslope_lim
      (Filter.Eventually.of_forall hω_not)
    have h1mβ : 0 < 1 - β := sub_pos.mpr hβ01.2
    have hnot_D : fderiv ℝ (F.f iBar) xBar uBar ∉ -interior (K : Set (EuclidVec m)) := by
      intro hint
      rw [Set.mem_neg] at hint
      refine hnot_1mβ (Set.mem_neg.mpr ?_)
      rw [← smul_neg]
      have hsub : (1 - β) • (K : Set (EuclidVec m)) ⊆ (K : Set (EuclidVec m)) := by
        rintro _ ⟨y, hy, rfl⟩
        exact K.smul_mem hy h1mβ.le
      exact interior_mono hsub
        (by rw [interior_smul₀ h1mβ.ne']; exact Set.smul_mem_smul_set hint)
    have hge0 : 0 ≤ K.gerstewitz e (fderiv ℝ (F.f iBar) xBar uBar) := by
      rw [Set.mem_neg, ← zero_sub, ← zero_smul ℝ e, ← ProperCone.gerstewitz_lt_iff htop he,
        not_lt] at hnot_D
      exact hnot_D
    -- Contradict `G_e(Df^{iBar}(x_{ψ r})[u_{ψ r}]) + p_min / 2 * c^2 ≤ 0` as `r → ∞`!
    have hle_neg : ∀ᶠ r in atTop,
        K.gerstewitz e (fderiv ℝ (F.f iBar) (run.x (ψ r)) (run.u (ψ r))) +
          p_min / 2 * c ^ 2 ≤ 0 := by
      filter_upwards [hev_a_ψ] with r ha_r
      have hiBar_a : iBar ∈ run.a (ψ r) := ha_r.symm ▸ List.mem_toFinset.mp hiBar_fin
      have h1 := le_xiFunc_of_mem (F := F) (K := K) (e := e)
        (B := run.B (ψ r)) (x := run.x (ψ r)) hiBar_a (run.u (ψ r))
      have h2 := (run.eq_phi (ψ r)).trans_lt (run.phiFunc_lt_zero hK he (ψ r))
      have hmono : K.gerstewitz e (fderiv ℝ (F.f iBar) (run.x (ψ r)) (run.u (ψ r))) +
          p_min / 2 * ‖run.u (ψ r)‖ ^ 2 ≤
          K.gerstewitz e (fderiv ℝ (F.f iBar) (run.x (ψ r)) (run.u (ψ r)) +
            (2⁻¹ : ℝ) • quadEval (run.B (ψ r) iBar) (run.u (ψ r))) := by
        rw [← ProperCone.gerstewitz_add_smul htop he]
        refine ProperCone.gerstewitz_mono htop he ?_
        have hc := K.smul_mem (hcoerc (ψ r) iBar (run.u (ψ r))) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        rwa [show (fderiv ℝ (F.f iBar) (run.x (ψ r)) (run.u (ψ r)) +
            (2⁻¹ : ℝ) • quadEval (run.B (ψ r) iBar) (run.u (ψ r))) -
            (fderiv ℝ (F.f iBar) (run.x (ψ r)) (run.u (ψ r)) +
              (p_min / 2 * ‖run.u (ψ r)‖ ^ 2) • e) =
            (2⁻¹ : ℝ) • (quadEval (run.B (ψ r) iBar) (run.u (ψ r)) -
              (p_min * ‖run.u (ψ r)‖ ^ 2) • e) by module]
      have hc_sq : c ^ 2 ≤ ‖run.u (ψ r)‖ ^ 2 :=
        pow_le_pow_left₀ hc_pos.le (hφ₀_c (φ₁ r)) 2
      nlinarith [mul_le_mul_of_nonneg_left hc_sq (by positivity : 0 ≤ p_min / 2)]
    have hlim_G : Tendsto
        (fun r ↦ K.gerstewitz e (fderiv ℝ (F.f iBar) (run.x (ψ r)) (run.u (ψ r))) +
          p_min / 2 * c ^ 2)
        atTop (𝓝 (K.gerstewitz e (fderiv ℝ (F.f iBar) xBar uBar) + p_min / 2 * c ^ 2)) := by
      refine Tendsto.add ?_ tendsto_const_nhds
      refine (ProperCone.continuous_gerstewitz htop he).continuousAt.tendsto.comp ?_
      exact (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
        (((F.continuous_fderiv iBar).continuousAt.tendsto.comp hψ_x).prodMk_nhds hφ₁_u)
    have hlim_le := le_of_tendsto hlim_G hle_neg
    nlinarith [mul_pos hp_min (sq_pos_of_pos hc_pos)]
  -- Step 2: Uniform local Lemma 5.5 error bound for any `ε > 0`!
  have hev_approx : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i ∈ aBar,
      ‖fderiv ℝ (F.f i) (run.x k + run.u k) -
          (fderiv ℝ (F.f i) (run.x k) + hessianCLM (run.B k i) (run.u k))‖ <
        ε * ‖run.u k‖ ∧
      ‖F.f i (run.x k + run.u k) -
          (F.f i (run.x k) + fderiv ℝ (F.f i) (run.x k) (run.u k) +
            (2⁻¹ : ℝ) • quadEval (run.B k i) (run.u k))‖ <
        (ε / 2) * ‖run.u k‖ ^ 2 := by
    intro ε hε
    -- Continuity of `D²f^i` at `xBar` gives a ball on which `‖D²f^i(z) - D²f^i(x_k)‖ < ε / 2`.
    have hev_i : ∀ i ∈ aBar.toFinset, ∀ᶠ k in atTop,
        ‖fderiv ℝ (F.f i) (run.x k + run.u k) -
            (fderiv ℝ (F.f i) (run.x k) + hessianCLM (run.B k i) (run.u k))‖ <
          ε * ‖run.u k‖ ∧
        ‖F.f i (run.x k + run.u k) -
            (F.f i (run.x k) + fderiv ℝ (F.f i) (run.x k) (run.u k) +
              (2⁻¹ : ℝ) • quadEval (run.B k i) (run.u k))‖ <
          (ε / 2) * ‖run.u k‖ ^ 2 := by
      intro i hi_fin
      have hi : i ∈ aBar := List.mem_toFinset.mp hi_fin
      have h_c1 : ContDiff ℝ 1 (fderiv ℝ (F.f i)) :=
        (contDiff_succ_iff_fderiv.mp (F.contDiff_two i)).2.2
      have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ (F.f i))) :=
        h_c1.continuous_fderiv (by decide)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.continuousAt_iff.mp hD2_cont.continuousAt (ε / 4) (by positivity)
      let V : Set (EuclidVec n) := Metric.ball xBar (δ / 3)
      have hV_conv : Convex ℝ V := convex_ball xBar (δ / 3)
      have hx_in_V : ∀ᶠ k in atTop, run.x k ∈ V :=
        hx.eventually (Metric.ball_mem_nhds xBar (by positivity))
      have hx_plus_u : Tendsto (fun k ↦ run.x k + run.u k) atTop (𝓝 xBar) := by
        simpa using hx.add hu_zero
      have hy_in_V : ∀ᶠ k in atTop, run.x k + run.u k ∈ V :=
        hx_plus_u.eventually (Metric.ball_mem_nhds xBar (by positivity))
      have hu_small : ∀ᶠ k in atTop, ‖run.u k‖ < δ :=
        hu_zero.eventually (by
          have h := Metric.ball_mem_nhds (0 : EuclidVec n) hδ_pos
          filter_upwards [h] with u hu
          simpa [Metric.mem_ball, dist_zero_right] using hu)
      have hdm_ev := (hDM i hi).eventually (gt_mem_nhds (half_pos hε))
      filter_upwards [hx_in_V, hy_in_V, hu_small, hdm_ev] with k hxk hyk huk hdmk
      have hyx_eq : (run.x k + run.u k) - run.x k = run.u k := add_sub_cancel_left _ _
      have hyx_pos : 0 < ‖(run.x k + run.u k) - run.x k‖ := by
        rw [hyx_eq]
        exact norm_pos_iff.mpr (run.u_ne_zero k)
      have hyx_lt : ‖(run.x k + run.u k) - run.x k‖ < δ := by rwa [hyx_eq]
      have hH_ball : ∀ z ∈ V, ‖z - run.x k‖ < δ →
          ‖fderiv ℝ (fderiv ℝ (F.f i)) z - fderiv ℝ (fderiv ℝ (F.f i)) (run.x k)‖ < ε / 2 := by
        intro z hz _
        have hz_dist : dist z xBar < δ := by
          rw [Metric.mem_ball] at hz
          linarith
        have hxk_dist : dist (run.x k) xBar < δ := by
          rw [Metric.mem_ball] at hxk
          linarith
        have h1 := hδ_ball hz_dist
        have h2 := hδ_ball hxk_dist
        rw [dist_eq_norm] at h1 h2
        calc
          ‖fderiv ℝ (fderiv ℝ (F.f i)) z - fderiv ℝ (fderiv ℝ (F.f i)) (run.x k)‖
            ≤ ‖fderiv ℝ (fderiv ℝ (F.f i)) z - fderiv ℝ (fderiv ℝ (F.f i)) xBar‖ +
                ‖fderiv ℝ (fderiv ℝ (F.f i)) (run.x k) - fderiv ℝ (fderiv ℝ (F.f i)) xBar‖ := by
              rw [norm_sub_rev (fderiv ℝ (fderiv ℝ (F.f i)) (run.x k))]
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ε / 4 + ε / 4 := add_lt_add h1 h2
          _ = ε / 2 := by ring
      have hdm_k :
          ‖(fderiv ℝ (fderiv ℝ (F.f i)) (run.x k) - hessianCLM (run.B k i))
            ((run.x k + run.u k) - run.x k)‖ / ‖(run.x k + run.u k) - run.x k‖ < ε / 2 := by
        rwa [hyx_eq]
      have hres := bfgs_linear_and_quadratic_approx_bounds hV_conv hxk hyk hyx_pos hyx_lt
        hH_ball hdm_k
      simpa only [hyx_eq] using hres
    have hall := (Finset.eventually_all _).mpr hev_i
    filter_upwards [hall] with k hk i hi
    exact hk i (List.mem_toFinset.mpr hi)
  -- Step 3: Eventual unit step length `run.q k = 0` and `run.stepLength k = 1`!
  let ε₀ : ℝ := ((1 - β) * p_min - β * q_max) / (L : ℝ)
  have hε₀ : 0 < ε₀ := div_pos hμ_pos hL_real
  have hev_unit : ∀ᶠ k in atTop, run.q k = 0 ∧ run.stepLength k = 1 := by
    filter_upwards [ha_ev, hev_approx ε₀ hε₀] with k ha_k happrox_k
    have harm1 : IsArmijoStep F K β (run.x k) (run.a k) (run.u k) (ν ^ 0) := by
      rw [pow_zero]
      intro i hi_ak
      have hi : i ∈ aBar := ha_k ▸ hi_ak
      have hR_lt := (happrox_k i hi).2
      let R_i : EuclidVec m := F.f i (run.x k + run.u k) -
        (F.f i (run.x k) + fderiv ℝ (F.f i) (run.x k) (run.u k) +
          (2⁻¹ : ℝ) • quadEval (run.B k i) (run.u k))
      rw [coneLe_iff, one_smul, mul_one]
      have hrew_c : (F.f i (run.x k) + β • fderiv ℝ (F.f i) (run.x k) (run.u k)) -
          F.f i (run.x k + run.u k) =
          (0 : ℝ) • e -
            (F.f i (run.x k + run.u k) -
              (F.f i (run.x k) + β • fderiv ℝ (F.f i) (run.x k) (run.u k))) := by
        rw [zero_smul, zero_sub, neg_sub]
      rw [hrew_c, ← ProperCone.gerstewitz_le_iff htop he]
      have hid : F.f i (run.x k + run.u k) -
          (F.f i (run.x k) + β • fderiv ℝ (F.f i) (run.x k) (run.u k)) =
          (1 - β) • (fderiv ℝ (F.f i) (run.x k) (run.u k) +
            (2⁻¹ : ℝ) • quadEval (run.B k i) (run.u k)) +
          ((β / 2) • quadEval (run.B k i) (run.u k) + R_i) := by
        dsimp [R_i]
        module
      rw [hid]
      have h1mβ : 0 ≤ 1 - β := by linarith [hβ01.2]
      have hβ2 : 0 ≤ β / 2 := by positivity [hβ01.1]
      have hsub1 := ProperCone.gerstewitz_add_le htop he
        ((1 - β) • (fderiv ℝ (F.f i) (run.x k) (run.u k) +
          (2⁻¹ : ℝ) • quadEval (run.B k i) (run.u k)))
        ((β / 2) • quadEval (run.B k i) (run.u k) + R_i)
      rw [ProperCone.gerstewitz_smul_of_nonneg htop he h1mβ] at hsub1
      have hak_ne : run.a k ≠ [] := List.ne_nil_of_mem hi_ak
      have hu_min_k : ∀ u, xiFunc F K e (run.B k) (run.x k) (run.a k) (run.u k) ≤
          xiFunc F K e (run.B k) (run.x k) (run.a k) u := by
        intro u
        rw [run.eq_phi k]
        exact phiFunc_le_xiFunc hK he (run.posDef_B k) (run.a_mem k) u
      have hxi_quad := xiFunc_min_le_neg_half_mul_norm_sq hK he
        (fun j l ↦ (run.posDef_B k j).1 l) (hcoerc k) hak_ne hu_min_k
      have hphi_le : K.gerstewitz e
          (fderiv ℝ (F.f i) (run.x k) (run.u k) +
            (2⁻¹ : ℝ) • quadEval (run.B k i) (run.u k)) ≤ -(p_min / 2) * ‖run.u k‖ ^ 2 :=
        (le_xiFunc_of_mem (B := run.B k) (x := run.x k) hi_ak (run.u k)).trans hxi_quad
      have hsub2 := ProperCone.gerstewitz_add_le htop he
        ((β / 2) • quadEval (run.B k i) (run.u k)) R_i
      rw [ProperCone.gerstewitz_smul_of_nonneg htop he hβ2] at hsub2
      have hQ_upper : K.gerstewitz e (quadEval (run.B k i) (run.u k)) ≤
          q_max * ‖run.u k‖ ^ 2 := by
        have hm := ProperCone.gerstewitz_mono htop he (hq_bdd k i (run.u k))
        have he1 : K.gerstewitz e ((0 : EuclidVec m) + (q_max * ‖run.u k‖ ^ 2) • e) =
            q_max * ‖run.u k‖ ^ 2 := by
          rw [ProperCone.gerstewitz_add_smul htop he, ProperCone.gerstewitz_zero htop he, zero_add]
        rw [zero_add] at he1
        exact hm.trans_eq he1
      have hR_ge : K.gerstewitz e R_i ≤ (L : ℝ) * (ε₀ / 2) * ‖run.u k‖ ^ 2 := by
        have hd := hLip.dist_le_mul R_i 0
        rw [ProperCone.gerstewitz_zero htop he, dist_zero_right, dist_zero_right] at hd
        have h1 : K.gerstewitz e R_i ≤ (L : ℝ) * ‖R_i‖ := (le_abs_self _).trans hd
        have h2 : (L : ℝ) * ‖R_i‖ ≤ (L : ℝ) * ((ε₀ / 2) * ‖run.u k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hR_lt.le hL_real.le
        linarith
      have hcancel : (L : ℝ) * (ε₀ / 2) = ((1 - β) * p_min - β * q_max) / 2 := by
        dsimp [ε₀]
        field_simp [hL_real.ne']
      have hm1 := mul_le_mul_of_nonneg_left hphi_le h1mβ
      have hm2 := mul_le_mul_of_nonneg_left hQ_upper hβ2
      have hzero_id : (1 - β) * (-(p_min / 2) * ‖run.u k‖ ^ 2) +
          (β / 2) * (q_max * ‖run.u k‖ ^ 2) +
          (((1 - β) * p_min - β * q_max) / 2) * ‖run.u k‖ ^ 2 = 0 := by ring
      have hR_ge' : K.gerstewitz e R_i ≤
          (((1 - β) * p_min - β * q_max) / 2) * ‖run.u k‖ ^ 2 := by
        rw [← hcancel]
        exact hR_ge
      linarith
    have hq0 : run.q k = 0 := Nat.eq_zero_of_le_zero ((run.isLeast_q k).2 harm1)
    exact ⟨hq0, by simp [QuasiNewtonRun.stepLength_def, hq0]⟩
  -- Step 4: Superlinear step-ratio `‖u_{k+1}‖ / ‖u_k‖ → 0`!
  have hratio_u : Tendsto (fun k ↦ ‖run.u (k + 1)‖ / ‖run.u k‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let ε : ℝ := p_min * η / (4 * (L : ℝ))
    have hε : 0 < ε := div_pos (mul_pos hp_min hη) (by positivity)
    have ha_succ : ∀ᶠ k in atTop, run.a (k + 1) = aBar :=
      (tendsto_add_atTop_nat 1).eventually ha_ev
    filter_upwards [ha_ev, ha_succ, hev_unit, hev_approx ε hε] with k ha_k ha_k1 hunit_k happrox_k
    have hx_step : run.x (k + 1) = run.x k + run.u k := by
      have h1 := run.x_succ k
      have hq0 : run.q k = 0 := hunit_k.1
      rw [hq0, pow_zero, one_smul] at h1
      exact h1
    have haBar_ne : aBar ≠ [] := by
      intro hnil
      have hlen := length_of_mem_partitionSet (ha_k ▸ run.a_mem k)
      rw [hnil, List.length_nil] at hlen
      exact (minCard_pos hK (run.x k)).ne hlen
    have hu_k_min : ∀ u, xiFunc F K e (run.B k) (run.x k) aBar (run.u k) ≤
        xiFunc F K e (run.B k) (run.x k) aBar u := by
      intro u
      rw [← ha_k, run.eq_phi k]
      exact phiFunc_le_xiFunc hK he (run.posDef_B k) (run.a_mem k) u
    obtain ⟨w_k, hw_k, _, hkkt⟩ := exists_dualWeights_kkt_of_isMin hK he
      (fun i l ↦ (run.posDef_B k i).1 l) haBar_ne hu_k_min
    -- Evaluate lower bound on `0 ≥ ξ_{k+1}(aBar, u_{k+1})` using `w_k ∈ dualWeightSimplex`!
    have hxi_k1_le : xiFunc F K e (run.B (k + 1)) (run.x (k + 1)) aBar (run.u (k + 1)) ≤ 0 := by
      rw [← ha_k1, run.eq_phi (k + 1)]
      exact (run.phiFunc_lt_zero hK he (k + 1)).le
    have hterm_le : ∀ j : Fin aBar.length,
        inner ℝ (fderiv ℝ (F.f aBar[j]) (run.x (k + 1)) (run.u (k + 1))) (w_k j) +
          inner ℝ e (w_k j) * (p_min / 2 * ‖run.u (k + 1)‖ ^ 2) ≤
          inner ℝ e (w_k j) *
            xiFunc F K e (run.B (k + 1)) (run.x (k + 1)) aBar (run.u (k + 1)) := by
      intro j
      rcases eq_or_ne (w_k j) 0 with hw0 | hw_ne
      · simp [hw0]
      · have hew : 0 < inner ℝ e (w_k j) :=
          ProperCone.inner_pos_of_mem_interior_of_mem_innerDual he (hw_k.1 j) hw_ne
        let v_j : EuclidVec m := (inner ℝ e (w_k j))⁻¹ • w_k j
        have hv_j : v_j ∈ dualSlice K e := by
          refine ⟨(dualCone K).smul_mem (hw_k.1 j) (inv_nonneg.mpr hew.le), ?_⟩
          rw [inner_smul_right, inv_mul_cancel₀ hew.ne']
        have h1 := inner_le_gerstewitz_of_mem_dualSlice hK he hv_j
          (fderiv ℝ (F.f aBar[j]) (run.x (k + 1)) (run.u (k + 1)))
        have h2 : K.gerstewitz e (fderiv ℝ (F.f aBar[j]) (run.x (k + 1)) (run.u (k + 1))) +
            p_min / 2 * ‖run.u (k + 1)‖ ^ 2 ≤
            K.gerstewitz e (fderiv ℝ (F.f aBar[j]) (run.x (k + 1)) (run.u (k + 1)) +
              (2⁻¹ : ℝ) • quadEval (run.B (k + 1) aBar[j]) (run.u (k + 1))) := by
          rw [← ProperCone.gerstewitz_add_smul htop he]
          refine ProperCone.gerstewitz_mono htop he ?_
          have hc := K.smul_mem (hcoerc (k + 1) aBar[j] (run.u (k + 1)))
            (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          rwa [show (fderiv ℝ (F.f aBar[j]) (run.x (k + 1)) (run.u (k + 1)) +
              (2⁻¹ : ℝ) • quadEval (run.B (k + 1) aBar[j]) (run.u (k + 1))) -
              (fderiv ℝ (F.f aBar[j]) (run.x (k + 1)) (run.u (k + 1)) +
                (p_min / 2 * ‖run.u (k + 1)‖ ^ 2) • e) =
              (2⁻¹ : ℝ) • (quadEval (run.B (k + 1) aBar[j]) (run.u (k + 1)) -
                (p_min * ‖run.u (k + 1)‖ ^ 2) • e) by module]
        have h3 := le_xiFunc_of_mem (F := F) (K := K) (e := e)
          (B := run.B (k + 1)) (x := run.x (k + 1)) (List.getElem_mem j.2) (run.u (k + 1))
        have h3' : K.gerstewitz e
            (fderiv ℝ (F.f aBar[j]) (run.x (k + 1)) (run.u (k + 1)) +
              (2⁻¹ : ℝ) • quadEval (run.B (k + 1) aBar[j]) (run.u (k + 1))) ≤
            xiFunc F K e (run.B (k + 1)) (run.x (k + 1)) aBar (run.u (k + 1)) := h3
        have hcomb : inner ℝ (fderiv ℝ (F.f aBar[j]) (run.x (k + 1)) (run.u (k + 1))) v_j +
            p_min / 2 * ‖run.u (k + 1)‖ ^ 2 ≤
            xiFunc F K e (run.B (k + 1)) (run.x (k + 1)) aBar (run.u (k + 1)) := by linarith
        dsimp [v_j] at hcomb
        rw [inner_smul_right] at hcomb
        have hm := mul_le_mul_of_nonneg_left hcomb hew.le
        rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hew.ne', one_mul] at hm
    have hsum_ineq := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_le j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw_k.2, one_mul, one_mul]
      at hsum_ineq
    -- Subtract `hkkt (run.u (k + 1)) = 0` via typed `modCLM` and `remCLM`!
    let cur_j : Fin aBar.length → ℝ := fun j ↦
      @inner ℝ (EuclidVec m) _ (fderiv ℝ (F.f (aBar.get j)) (run.x (k + 1)) (run.u (k + 1)))
        (w_k j)
    let modCLM : Fin aBar.length → (EuclidVec n →L[ℝ] EuclidVec m) := fun j ↦
      fderiv ℝ (F.f (aBar.get j)) (run.x k) + hessianCLM (run.B k (aBar.get j)) (run.u k)
    let mod_j : Fin aBar.length → ℝ := fun j ↦
      @inner ℝ (EuclidVec m) _ (modCLM j (run.u (k + 1))) (w_k j)
    let remCLM : Fin aBar.length → (EuclidVec n →L[ℝ] EuclidVec m) := fun j ↦
      fderiv ℝ (F.f (aBar.get j)) (run.x (k + 1)) - modCLM j
    let term_j : Fin aBar.length → ℝ := fun j ↦
      @inner ℝ (EuclidVec m) _ (remCLM j (run.u (k + 1))) (w_k j)
    have hrem_sum : p_min / 2 * ‖run.u (k + 1)‖ ^ 2 ≤ -(∑ j : Fin aBar.length, term_j j) := by
      have hk0 : ∑ j : Fin aBar.length, mod_j j = 0 := by
        simpa only [mod_j, modCLM, List.get_eq_getElem, Fin.getElem_fin, add_apply] using
          hkkt (run.u (k + 1))
      have hcur_eq : ∀ j : Fin aBar.length, cur_j j = term_j j + mod_j j := by
        intro j
        dsimp only [cur_j, term_j, mod_j, remCLM]
        rw [← inner_add_left]
        congr 1
        rw [sub_apply, sub_add_cancel]
      have hdiff_id : ∑ j : Fin aBar.length, cur_j j =
          (∑ j : Fin aBar.length, term_j j) + ∑ j : Fin aBar.length, mod_j j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ hcur_eq j
      rw [hk0, add_zero] at hdiff_id
      have hsum_cur : ∑ j : Fin aBar.length, cur_j j + p_min / 2 * ‖run.u (k + 1)‖ ^ 2 ≤
          xiFunc F K e (run.B (k + 1)) (run.x (k + 1)) aBar (run.u (k + 1)) := by
        simpa only [cur_j, List.get_eq_getElem, Fin.getElem_fin] using hsum_ineq
      linarith [hsum_cur, hxi_k1_le]
    have hsum_norm : -(∑ j : Fin aBar.length, term_j j) ≤
        (L : ℝ) * ε * ‖run.u k‖ * ‖run.u (k + 1)‖ := by
      calc
        -(∑ j : Fin aBar.length, term_j j)
          ≤ ∑ j : Fin aBar.length, |term_j j| :=
            (neg_le_abs (∑ j, term_j j)).trans (Finset.abs_sum_le_sum_abs term_j Finset.univ)
        _ ≤ ∑ j : Fin aBar.length,
              ((ε * ‖run.u k‖ * ‖run.u (k + 1)‖) * ((L : ℝ) * inner ℝ e (w_k j))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hcs := abs_real_inner_le_norm (remCLM j (run.u (k + 1))) (w_k j)
            have hop : ‖remCLM j (run.u (k + 1))‖ ≤
                ε * ‖run.u k‖ * ‖run.u (k + 1)‖ := by
              dsimp only [remCLM, modCLM]
              rw [hx_step]
              have hmem_j : aBar.get j ∈ aBar := List.mem_iff_get.mpr ⟨j, rfl⟩
              have hlt_j := (happrox_k (aBar.get j) hmem_j).1
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hlt_j.le (norm_nonneg _))
            have hwn := norm_le_mul_inner_of_mem_dualCone hK he hLip (hw_k.1 j)
            exact hcs.trans (mul_le_mul hop hwn (norm_nonneg _) (by positivity))
        _ = (L : ℝ) * ε * ‖run.u k‖ * ‖run.u (k + 1)‖ := by
            simp only [mul_left_comm (ε * ‖run.u k‖ * ‖run.u (k + 1)‖) (L : ℝ),
              ← Finset.mul_sum, hw_k.2, mul_one]
            ring
    have hu_k1_pos : 0 < ‖run.u (k + 1)‖ := norm_pos_iff.mpr (run.u_ne_zero (k + 1))
    have hu_k_pos : 0 < ‖run.u k‖ := norm_pos_iff.mpr (run.u_ne_zero k)
    have hlin : p_min / 2 * ‖run.u (k + 1)‖ ≤ (L : ℝ) * ε * ‖run.u k‖ := by
      have hcomb := hrem_sum.trans hsum_norm
      rw [sq, ← mul_assoc] at hcomb
      exact le_of_mul_le_mul_right hcomb hu_k1_pos
    have hdiv : ‖run.u (k + 1)‖ / ‖run.u k‖ ≤ 2 * (L : ℝ) * ε / p_min := by
      rw [div_le_div_iff₀ hu_k_pos hp_min]
      linarith
    have hcalc : 2 * (L : ℝ) * ε / p_min = η / 2 := by
      dsimp [ε]
      field_simp [hp_min.ne', hL_real.ne']
      ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hu_k1_pos.le hu_k_pos.le)]
    linarith
  -- Step 5: Deduce iterate Q-superlinear convergence (`Revision_Paper.tex:1188-1212`)!
  have hsuper_τ : ∀ τ : ℝ, 0 < τ → ∀ᶠ k in atTop,
      ‖run.x (k + 1) - xBar‖ ≤ τ * ‖run.x k - xBar‖ := by
    intro τ hτ
    let r : ℝ := min (2⁻¹ : ℝ) (τ / (1 + 2 * τ))
    have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hτ (by positivity))
    have hr_lt1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hev_r : ∀ᶠ k in atTop, ‖run.u (k + 1)‖ ≤ r * ‖run.u k‖ := by
      filter_upwards [hratio_u.eventually (gt_mem_nhds hr_pos)] with k hk
      have hu_pos : 0 < ‖run.u k‖ := norm_pos_iff.mpr (run.u_ne_zero k)
      exact (div_le_iff₀ hu_pos).mp hk.le
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hev_unit.and hev_r)
    refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
    -- Induction: for all `d : ℕ`, `‖run.u (k + d)‖ ≤ r ^ d * ‖u_k‖`.
    have hu_pow : ∀ d : ℕ, ‖run.u (k + d)‖ ≤ r ^ d * ‖run.u k‖ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hk_d : K₀ ≤ k + d := by omega
        calc
          ‖run.u (k + d + 1)‖ ≤ r * ‖run.u (k + d)‖ := (hK₀ (k + d) hk_d).2
          _ ≤ r * (r ^ d * ‖run.u k‖) := mul_le_mul_of_nonneg_left ih hr_pos.le
          _ = r ^ (d + 1) * ‖run.u k‖ := by ring
    -- Telescoping `‖run.x (k + 1 + N) - run.x (k + 1)‖ ≤ (r / (1 - r)) * ‖u_k‖` for all `N : ℕ`.
    have htail_N : ∀ N : ℕ, ‖run.x (k + 1 + N) - run.x (k + 1)‖ ≤
        (r / (1 - r)) * ‖run.u k‖ := by
      intro N
      induction N with
      | zero =>
        simp only [Nat.add_zero, sub_self, norm_zero]
        exact mul_nonneg (div_nonneg hr_pos.le (sub_nonneg.mpr hr_lt1.le)) (norm_nonneg _)
      | succ N ih =>
        -- Actually bound partial geometric sum directly!
        clear ih
        have htel_norm : ∀ M : ℕ, ‖run.x (k + 1 + M) - run.x (k + 1)‖ ≤
            ∑ j ∈ Finset.range M, ‖run.u (k + 1 + j)‖ := by
          intro M
          induction M with
          | zero => simp
          | succ M ihM =>
            have hstep_M : run.x (k + 1 + (M + 1)) - run.x (k + 1 + M) =
                run.u (k + 1 + M) := by
              have h1 := run.x_succ (k + 1 + M)
              have hq0 := (hK₀ (k + 1 + M) (by omega)).1.1
              rw [hq0, pow_zero, one_smul] at h1
              calc
                run.x (k + 1 + (M + 1)) - run.x (k + 1 + M)
                  = run.x (k + 1 + M + 1) - run.x (k + 1 + M) := rfl
                _ = run.u (k + 1 + M) := by rw [h1, add_sub_cancel_left]
            calc
              ‖run.x (k + 1 + (M + 1)) - run.x (k + 1)‖
                ≤ ‖run.x (k + 1 + M) - run.x (k + 1)‖ +
                    ‖run.x (k + 1 + (M + 1)) - run.x (k + 1 + M)‖ := by
                  have hrew : run.x (k + 1 + (M + 1)) - run.x (k + 1) =
                      (run.x (k + 1 + M) - run.x (k + 1)) +
                      (run.x (k + 1 + (M + 1)) - run.x (k + 1 + M)) := by abel
                  rw [hrew]
                  exact norm_add_le _ _
              _ ≤ (∑ j ∈ Finset.range M, ‖run.u (k + 1 + j)‖) + ‖run.u (k + 1 + M)‖ := by
                  rw [hstep_M]
                  exact add_le_add ihM le_rfl
              _ = ∑ j ∈ Finset.range (M + 1), ‖run.u (k + 1 + j)‖ :=
                  (Finset.sum_range_succ _ M).symm
        calc
          ‖run.x (k + 1 + (N + 1)) - run.x (k + 1)‖
            ≤ ∑ j ∈ Finset.range (N + 1), ‖run.u (k + 1 + j)‖ := htel_norm (N + 1)
          _ ≤ ∑ j ∈ Finset.range (N + 1), (r ^ (j + 1) * ‖run.u k‖) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj_eq : k + 1 + j = k + (j + 1) := by omega
              rw [hj_eq]
              exact hu_pow (j + 1)
          _ = (r * ∑ j ∈ Finset.range (N + 1), r ^ j) * ‖run.u k‖ := by
              rw [← Finset.sum_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ (r / (1 - r)) * ‖run.u k‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [geom_sum_eq hr_lt1.ne]
              have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
              have hrew_g : r * ((r ^ (N + 1) - 1) / (r - 1)) =
                  (r * (1 - r ^ (N + 1))) / (1 - r) := by
                have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
                field_simp [hrm1, h1mr.ne']
                ring
              rw [hrew_g, div_le_div_iff_of_pos_right h1mr]
              have hr_pow_nn : 0 ≤ r ^ (N + 1) := pow_nonneg hr_pos.le _
              nlinarith
    -- Pass to the limit as `N → ∞`: `‖xBar - run.x (k + 1)‖ ≤ (r / (1 - r)) * ‖u_k‖`.
    have htail_lim : Tendsto (fun N ↦ ‖run.x (k + 1 + N) - run.x (k + 1)‖) atTop
        (𝓝 ‖xBar - run.x (k + 1)‖) := by
      have hx_shift : Tendsto (fun N ↦ run.x (k + 1 + N)) atTop (𝓝 xBar) :=
        (hx.comp (tendsto_add_atTop_nat (k + 1))).congr fun N ↦ by
          dsimp
          congr 1
          omega
      exact continuous_norm.continuousAt.tendsto.comp
        (hx_shift.sub (tendsto_const_nhds (x := run.x (k + 1))))
    have hx_k1_bound : ‖run.x (k + 1) - xBar‖ ≤ (r / (1 - r)) * ‖run.u k‖ := by
      rw [norm_sub_rev]
      exact le_of_tendsto htail_lim (Filter.Eventually.of_forall htail_N)
    -- Triangle inequality (`Revision_Paper.tex:1209`): `‖run.x k - xBar‖ ≥ (1 - r/(1-r)) * ‖u_k‖`.
    have hx_step_k : run.x (k + 1) - run.x k = run.u k := by
      have h1 := run.x_succ k
      have hq0 := (hK₀ k hk).1.1
      rw [hq0, pow_zero, one_smul] at h1
      rw [h1, add_sub_cancel_left]
    have htri_lower : ‖run.u k‖ - ‖run.x (k + 1) - xBar‖ ≤ ‖run.x k - xBar‖ := by
      have hrew : run.u k = (run.x (k + 1) - xBar) - (run.x k - xBar) := by
        rw [← hx_step_k]
        abel
      have hn := norm_sub_le (run.x (k + 1) - xBar) (run.x k - xBar)
      rw [← hrew] at hn
      linarith
    have hr_le_τ : r ≤ τ / (1 + 2 * τ) := min_le_right _ _
    have h1m2r_pos : 0 < 1 - 2 * r := by
      have hden : 0 < 1 + 2 * τ := by positivity
      have hlt : τ / (1 + 2 * τ) < 2⁻¹ := by
        rw [div_lt_iff₀ hden]
        linarith
      linarith [hr_le_τ.trans_lt hlt]
    have h1mr_pos : 0 < 1 - r := by linarith
    have hx_k_lower : ((1 - 2 * r) / (1 - r)) * ‖run.u k‖ ≤ ‖run.x k - xBar‖ := by
      have h1 : ‖run.u k‖ - (r / (1 - r)) * ‖run.u k‖ =
          ((1 - 2 * r) / (1 - r)) * ‖run.u k‖ := by
        field_simp [h1mr_pos.ne']
        ring
      linarith [hx_k1_bound, htri_lower]
    have hratio_r : r / (1 - 2 * r) ≤ τ := by
      rw [div_le_iff₀ h1m2r_pos]
      have hden : 0 < 1 + 2 * τ := by positivity
      have hm := mul_le_mul_of_nonneg_right hr_le_τ hden.le
      rw [div_mul_cancel₀ τ hden.ne'] at hm
      linarith
    calc
      ‖run.x (k + 1) - xBar‖ ≤ (r / (1 - r)) * ‖run.u k‖ := hx_k1_bound
      _ = (r / (1 - 2 * r)) * (((1 - 2 * r) / (1 - r)) * ‖run.u k‖) := by
          rw [← mul_assoc, div_mul_div_cancel₀ h1m2r_pos.ne']
      _ ≤ τ * ‖run.x k - xBar‖ :=
          mul_le_mul hratio_r hx_k_lower (by positivity) hτ.le
  refine ⟨hev_unit, hratio_u, hsuper_τ, ?_⟩
  -- Finally, `‖run.x (k + 1) - xBar‖ / ‖run.x k - xBar‖ → 0`!
  rw [Metric.tendsto_nhds]
  intro τ hτ
  filter_upwards [hsuper_τ (τ / 2) (half_pos hτ)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  rcases eq_or_ne ‖run.x k - xBar‖ 0 with hx0 | hx_ne
  · rw [hx0, div_zero]
    exact hτ
  · have hx_pos : 0 < ‖run.x k - xBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx_ne)
    exact ((div_le_iff₀ hx_pos).mpr hk).trans_lt (half_lt_self hτ)

end SuperlinearConvergence

end Papers.arxiv_2501_04711
