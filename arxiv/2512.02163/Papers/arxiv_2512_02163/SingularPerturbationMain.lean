module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Bao, Jorge Cortes, Sonia Martinez,
   "Distributed Time-Varying Coverage Control via Singular Perturbations", arXiv:2512.02163,
   https://arxiv.org/abs/2512.02163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02163.SingularPerturbationUniform

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Trajectory-Free Main Singular Perturbation Theorem and Nonlinear Witness

Self-contained trajectory-hypothesis-free formulation of Theorem `th: main result`
(`arxiv.tex` lines 512–523) and a concrete 2-agent 1D (`d = 1, n = 2`) nonlinear, genuinely
time-varying coverage control witness (`tvd_nonlinear_witness`) for Brandon Bao, Jorge Cortés,
and Sonia Martínez, *Distributed Time-Varying Coverage Control via Singular Perturbations*
(`arXiv:2512.02163`).

## Main declarations

* `Papers.arxiv_2512_02163.tvdSP_main_result`: trajectory-hypothesis-free statement of
  Theorem `th: main result`, deriving Part 1 (`TVD-C` global existence, uniqueness, and
  exponential tracking convergence to `c` for every `p₀`) and Part 2 (uniform `ε_star > 0` such
  that for every `(p₀, u₀)` and `0 < ε < ε_star`, `TVD-SP_ε` admits a unique global trajectory
  `(p, u)` with uniform `O(ε)` position tracking on `[0, ∞)`, boundary-layer + `O(ε)` control
  tracking on `[0, ∞)`, and uniform `O(ε)` control tracking on `[t_b, ∞)` for `t_b > 0`)
  solely from vector-field hypotheses on `(c, Jp, Jt)`.
* `Papers.arxiv_2512_02163.tvd_nonlinear_witness`: explicit 2-agent 1D (`d = 1, n = 2`)
  nonlinear, genuinely time-varying coverage system satisfying every hypothesis of
  `tvdSP_main_result` with concrete constants `κ = 1`, `ρ = 1/4`, `M_J = 1/4`, `L_h = 7/3`,
  `B_t = 2/3`, `B_Jt = 1/2`.

## Source correspondence

* `arxiv.tex`:
  - Theorem `th: main result` (lines 512–581): `tvdSP_main_result`, `tvd_nonlinear_witness`.

## Formalization notes

Both `TVD-C` and `TVD-SP_ε` well-posedness and uniform $O(\epsilon)$ tracking bounds are derived
directly from the vector-field coercivity, operator-norm, continuity, local Lipschitz, and
Fréchet differentiability assumptions on `(c, Jp, Jt)`, without trajectory binders in the
hypotheses. See `SingularPerturbationCounterexamples` for counterexamples showing that omitting
these uniform bounds allows uniform tracking to fail.
-/

public section

open Filter Matrix MeasureTheory Metric Real Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2512_02163

section MainResult

variable {d n : ℕ}

private lemma mul_toEuclideanLin_apply' {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun m ℝ).toBasis), LinearMap.comp_apply]

private lemma one_toEuclideanLin_apply' {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) :
    (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma sub_toEuclideanLin_apply' {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_sub, LinearMap.sub_apply]

private lemma isUnit_det_one_sub_of_coerc {J : JointMatrix d n} {ρ : ℝ} (h1ρ : 0 < 1 - ρ)
    (hcoerc : ∀ v : JointState d n, (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - J).toEuclideanLin v, v⟫) :
    IsUnit (1 - J).det := by
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hlin : (1 - J).toEuclideanLin (WithLp.toLp 2 v) = 0 := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    change (Matrix.toEuclideanCLM (n := Fin n × Fin d) (𝕜 := ℝ) (1 - J)) (WithLp.toLp 2 v) = 0
    rw [Matrix.toEuclideanCLM_toLp, hv_eq]; rfl
  have hco := hcoerc (WithLp.toLp 2 v)
  rw [hlin, inner_zero_left] at hco
  have hnorm0 : ‖WithLp.toLp 2 v‖ = 0 := by
    by_contra hne
    linarith [mul_pos h1ρ (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))]
  exact hv_ne (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0))

private lemma one_sub_inv_opNorm_le {J : JointMatrix d n} {ρ : ℝ} (h1ρ : 0 < 1 - ρ)
    (hinv : IsUnit (1 - J).det)
    (hcoerc : ∀ v : JointState d n, (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - J).toEuclideanLin v, v⟫) :
    ∀ v : JointState d n, ‖(1 - J)⁻¹.toEuclideanLin v‖ ≤ (1 - ρ)⁻¹ * ‖v‖ := fun v ↦ by
  set w := (1 - J)⁻¹.toEuclideanLin v
  have hmw : (1 - J).toEuclideanLin w = v := by
    dsimp [w]
    rw [← mul_toEuclideanLin_apply', Matrix.mul_nonsing_inv _ hinv, one_toEuclideanLin_apply']
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : (1 - ρ) * ‖w‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
      calc (1 - ρ) * ‖w‖ ^ 2 ≤ ⟪(1 - J).toEuclideanLin w, w⟫ := hcoerc w
        _ = ⟪v, w⟫ := by rw [hmw]
        _ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
    have h2 : (1 - ρ) * ‖w‖ ≤ ‖v‖ := le_of_mul_le_mul_right (by nlinarith) hpos
    rw [← div_eq_inv_mul, le_div_iff₀ h1ρ]; linarith

private lemma one_sub_clm_eq_id_sub (J : JointMatrix d n) :
    (1 - J).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (JointState d n) - J.toEuclideanLin.toContinuousLinearMap := by
  ext v i
  change ((1 - J).toEuclideanLin v) i = v i - (J.toEuclideanLin v) i
  rw [sub_toEuclideanLin_apply', one_toEuclideanLin_apply', PiLp.sub_apply]

private lemma one_sub_clm_norm_le {J : JointMatrix d n} {M_J : ℝ} (hM_J : 0 ≤ M_J)
    (hJp_op : ∀ v : JointState d n, ‖J.toEuclideanLin v‖ ≤ M_J * ‖v‖) :
    ‖(1 - J).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 + M_J := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
  change ‖(1 - J).toEuclideanLin v‖ ≤ (1 + M_J) * ‖v‖
  rw [sub_toEuclideanLin_apply', one_toEuclideanLin_apply']
  exact (norm_sub_le v (J.toEuclideanLin v)).trans (by linarith [hJp_op v])

private lemma one_sub_opNorm_le {J : JointMatrix d n} {M_J : ℝ}
    (hJp_op : ∀ v : JointState d n, ‖J.toEuclideanLin v‖ ≤ M_J * ‖v‖) (v : JointState d n) :
    ‖(1 - J).toEuclideanLin v‖ ≤ (1 + M_J) * ‖v‖ := by
  rw [sub_toEuclideanLin_apply', one_toEuclideanLin_apply']
  exact (norm_sub_le v (J.toEuclideanLin v)).trans (by linarith [hJp_op v])

private lemma one_sub_transpose_opNorm_le {J : JointMatrix d n} {M_J : ℝ} (hM_J : 0 ≤ M_J)
    (hJp_op : ∀ v : JointState d n, ‖J.toEuclideanLin v‖ ≤ M_J * ‖v‖) (v : JointState d n) :
    ‖(1 - J)ᵀ.toEuclideanLin v‖ ≤ (1 + M_J) * ‖v‖ := by
  have hct : (1 - J)ᴴ = (1 - J)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
  have hclm : (1 - J)ᵀ.toEuclideanLin.toContinuousLinearMap =
      ((1 - J).toEuclideanLin.toContinuousLinearMap).adjoint := by
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hlin : (1 - J)ᵀ.toEuclideanLin = (1 - J).toEuclideanLin.adjoint := by
      rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪(1 - J)ᵀ.toEuclideanLin x, y⟫ = ⟪x, (1 - J).toEuclideanLin y⟫
    rw [hlin, LinearMap.adjoint_inner_left]
  have hnorm : ‖(1 - J)ᵀ.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 + M_J := by
    rw [hclm, ContinuousLinearMap.adjoint.norm_map]
    exact one_sub_clm_norm_le hM_J hJp_op
  exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hnorm
    (norm_nonneg v))

private lemma continuousOn_toCLM_sub {Jp : JointState d n → ℝ → JointMatrix d n}
    (hJp_cont : ∀ p, ContinuousOn (fun t ↦ (Jp p t).toEuclideanLin.toContinuousLinearMap)
      (Set.Ici 0)) (p : JointState d n) :
    ContinuousOn (fun t ↦ (1 - Jp p t).toEuclideanLin.toContinuousLinearMap) (Set.Ici 0) := by
  simp_rw [one_sub_clm_eq_id_sub]
  exact continuousOn_const.sub (hJp_cont p)

private lemma c_continuousOn_of_fderiv {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    (hc_fderiv : ∀ x t,
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t))
    (p : JointState d n) :
    ContinuousOn (fun t ↦ c p t) (Set.Ici 0) := fun t _ ↦
  ((hc_fderiv p t).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

private lemma c_sub_norm_le_of_fderiv {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {M_J : ℝ} (hM_J : 0 ≤ M_J)
    (hc_fderiv : ∀ x t,
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t))
    (hJp_op : ∀ p t, 0 ≤ t → ∀ v : JointState d n, ‖(Jp p t).toEuclideanLin v‖ ≤ M_J * ‖v‖)
    {t : ℝ} (ht : 0 ≤ t) (p₁ p₂ : JointState d n) :
    ‖c p₁ t - c p₂ t‖ ≤ M_J * ‖p₁ - p₂‖ := by
  have hf : ∀ x ∈ (Set.univ : Set (JointState d n)),
      HasFDerivWithinAt (fun y ↦ c y t) (Jp x t).toEuclideanLin.toContinuousLinearMap Set.univ x :=
    fun x _ ↦ by
      have hcomp := HasFDerivAt.comp (f := fun e : JointState d n ↦ (e, t)) x
        (hc_fderiv x t) (hasFDerivAt_prodMk_left x t)
      have hlin : (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))).comp
          (ContinuousLinearMap.inl ℝ (JointState d n) ℝ) =
          (Jp x t).toEuclideanLin.toContinuousLinearMap :=
        ContinuousLinearMap.coprod_comp_inl _ _
      rw [hlin] at hcomp
      exact hcomp.hasFDerivWithinAt
  have hbd : ∀ x ∈ (Set.univ : Set (JointState d n)),
      ‖(Jp x t).toEuclideanLin.toContinuousLinearMap‖ ≤ M_J := fun x _ ↦
    ContinuousLinearMap.opNorm_le_bound _ hM_J (hJp_op x t ht)
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hbd (Set.mem_univ p₂)
    (Set.mem_univ p₁)

private lemma c_norm_le_of_fderiv {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {M_J B_Jt : ℝ} (hM_J : 0 ≤ M_J)
    (hc_fderiv : ∀ x t,
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t))
    (hJp_op : ∀ p t, 0 ≤ t → ∀ v : JointState d n, ‖(Jp p t).toEuclideanLin v‖ ≤ M_J * ‖v‖)
    (hJt_bd : ∀ p t, 0 ≤ t → ‖Jt p t‖ ≤ B_Jt)
    {t : ℝ} (ht : 0 ≤ t) (p : JointState d n) :
    ‖c p t‖ ≤ ‖c 0 0‖ + M_J * ‖p‖ + B_Jt * t := by
  have hc0_t : ‖c 0 t - c 0 0‖ ≤ B_Jt * t := by
    have hf : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt (fun τ ↦ c 0 τ) (Jt 0 s) (Set.Ici s) s := fun s _ ↦ by
      have hcomp := HasFDerivAt.comp (f := fun τ : ℝ ↦ ((0 : JointState d n), τ)) s
        (hc_fderiv 0 s) (hasFDerivAt_prodMk_right (0 : JointState d n) s)
      have hlin : (((Jp 0 s).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt 0 s))).comp
          (ContinuousLinearMap.inr ℝ (JointState d n) ℝ) =
          ContinuousLinearMap.toSpanSingleton ℝ (Jt 0 s) :=
        ContinuousLinearMap.coprod_comp_inr _ _
      rw [hlin] at hcomp
      have hd : HasDerivAt (fun τ ↦ c 0 τ) (Jt 0 s) s := by
        simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using hcomp.hasDerivAt
      exact hd.hasDerivWithinAt
    have hcont : ContinuousOn (fun τ ↦ c 0 τ) (Set.Icc 0 t) :=
      (c_continuousOn_of_fderiv hc_fderiv 0).mono Set.Icc_subset_Ici_self
    have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment hcont
      (fun s hs ↦ hf s (Set.Ico_subset_Icc_self hs))
      (fun s hs ↦ hJt_bd 0 s hs.1) t ⟨ht, le_rfl⟩
    simpa [sub_zero] using hseg
  have hcp0 : ‖c p t - c 0 t‖ ≤ M_J * ‖p‖ := by
    simpa [sub_zero] using c_sub_norm_le_of_fderiv hM_J hc_fderiv hJp_op ht p 0
  calc ‖c p t‖ = ‖(c p t - c 0 t) + (c 0 t - c 0 0) + c 0 0‖ := by congr 1; abel
    _ ≤ ‖c p t - c 0 t‖ + ‖c 0 t - c 0 0‖ + ‖c 0 0‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M_J * ‖p‖ + B_Jt * t + ‖c 0 0‖ := add_le_add (add_le_add hcp0 hc0_t) le_rfl
    _ = ‖c 0 0‖ + M_J * ‖p‖ + B_Jt * t := by ring

private lemma hh_lip_of_fderiv {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n} {Jt : JointState d n → ℝ → JointState d n}
    {κ L_h : ℝ}
    (hh_fderiv : ∀ x t, 0 ≤ t → ∃ (hp : JointState d n →L[ℝ] JointState d n) (ht : JointState d n),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ tvdCField c Jp Jt κ q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t) ∧ ‖hp‖ ≤ L_h)
    (t : ℝ) (ht : 0 ≤ t) (p₁ p₂ : JointState d n) :
    ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ ≤ L_h * ‖p₁ - p₂‖ := by
  have hf : ∀ x : JointState d n, ∃ hp : JointState d n →L[ℝ] JointState d n,
      HasFDerivWithinAt (fun y ↦ tvdCField c Jp Jt κ t y) hp Set.univ x ∧ ‖hp‖ ≤ L_h := fun x ↦ by
    obtain ⟨hp, ht_vec, hh_d, hhp_norm⟩ := hh_fderiv x t ht
    have hcomp := HasFDerivAt.comp (f := fun e : JointState d n ↦ (e, t)) x
      hh_d (hasFDerivAt_prodMk_left x t)
    have hlin : (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht_vec)).comp
        (ContinuousLinearMap.inl ℝ (JointState d n) ℝ) = hp :=
      ContinuousLinearMap.coprod_comp_inl _ _
    rw [hlin] at hcomp
    exact ⟨hp, hcomp.hasFDerivWithinAt, hhp_norm⟩
  choose f' hf' using hf
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ ↦ (hf' x).1) (fun x _ ↦ (hf' x).2) (Set.mem_univ p₂) (Set.mem_univ p₁)

private lemma existsUnique_tvdCSolution_of_hyp
    {c : JointState d n → ℝ → JointState d n} {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ ρ L_h : ℝ}
    (h1ρ : 0 < 1 - ρ)
    (hJp_coerc : ∀ p t, 0 ≤ t → ∀ v : JointState d n,
      (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫)
    (hh_fderiv : ∀ x t, 0 ≤ t → ∃ (hp : JointState d n →L[ℝ] JointState d n) (ht : JointState d n),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ tvdCField c Jp Jt κ q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t) ∧ ‖hp‖ ≤ L_h)
    (p₀ : JointState d n) :
    ∃ p_bar : ℝ → JointState d n,
      IsTvdCSolution c Jp Jt κ p₀ p_bar ∧
      ∀ q : ℝ → JointState d n, IsTvdCSolution c Jp Jt κ p₀ q → Set.EqOn q p_bar (Set.Ici 0) := by
  have hinv : ∀ p t, 0 ≤ t → IsUnit (1 - Jp p t).det :=
    fun p t ht ↦ isUnit_det_one_sub_of_coerc h1ρ (hJp_coerc p t ht)
  have hf_cont : ∀ p : JointState d n, ContinuousOn (fun t ↦ tvdCField c Jp Jt κ t p)
      (Set.Ici 0) := fun p t ht ↦ by
    obtain ⟨_, _, hh_d, _⟩ := hh_fderiv p t ht
    exact (hh_d.continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hf_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ p₁ p₂ : JointState d n,
      ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ ≤ L_h * ‖p₁ - p₂‖ :=
    fun t ht p₁ p₂ ↦ hh_lip_of_fderiv hh_fderiv t ht p₁ p₂
  exact existsUnique_tvdCSolution hinv continuousOn_const hf_cont hf_lip p₀

private lemma leastSquaresGrad_continuousOn_of_hyp'
    {c : JointState d n → ℝ → JointState d n} {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ ρ : ℝ} (h1ρ : 0 < 1 - ρ)
    (hJp_coerc : ∀ p t, 0 ≤ t → ∀ v : JointState d n,
      (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫)
    (hJp_cont : ∀ p, ContinuousOn (fun t ↦ (Jp p t).toEuclideanLin.toContinuousLinearMap)
      (Set.Ici 0))
    (hh_fderiv : ∀ x t, 0 ≤ t → ∃ (hp : JointState d n →L[ℝ] JointState d n) (ht : JointState d n),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ tvdCField c Jp Jt κ q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t))
    (p u : JointState d n) :
    ContinuousOn (fun t ↦ leastSquaresGrad (1 - Jp p t) (-κ • (p - c p t) + Jt p t) u)
      (Set.Ici 0) := by
  let M_clm : ℝ → JointState d n →L[ℝ] JointState d n :=
    fun t ↦ (1 - Jp p t).toEuclideanLin.toContinuousLinearMap
  have hM_cont : ContinuousOn M_clm (Set.Ici 0) := continuousOn_toCLM_sub hJp_cont p
  have hMt_cont : ContinuousOn (fun t ↦ (M_clm t).adjoint) (Set.Ici 0) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hM_cont
  have hh_cont : ContinuousOn (fun t ↦ tvdCField c Jp Jt κ t p) (Set.Ici 0) := fun t ht ↦ by
    obtain ⟨_, _, hh_d⟩ := hh_fderiv p t ht
    exact (hh_d.continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hdiff_cont : ContinuousOn (fun t ↦ u - tvdCField c Jp Jt κ t p) (Set.Ici 0) :=
    continuousOn_const.sub hh_cont
  have hprod_cont : ContinuousOn (fun t ↦ (M_clm t).adjoint (M_clm t (u - tvdCField c Jp Jt κ t p)))
      (Set.Ici 0) :=
    hMt_cont.clm_apply (hM_cont.clm_apply hdiff_cont)
  refine hprod_cont.congr fun t ht ↦ ?_
  have hinv := isUnit_det_one_sub_of_coerc h1ρ (hJp_coerc p t ht)
  rw [leastSquaresGrad_eq_transpose_mul_self_sub hinv, ← tvdCField_apply, mul_toEuclideanLin_apply']
  have hct : (1 - Jp p t)ᴴ = (1 - Jp p t)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
  have hadj : (M_clm t).adjoint (M_clm t (u - tvdCField c Jp Jt κ t p)) =
      (1 - Jp p t)ᵀ.toEuclideanLin ((1 - Jp p t).toEuclideanLin (u - tvdCField c Jp Jt κ t p)) := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hlin : (1 - Jp p t)ᵀ.toEuclideanLin = (1 - Jp p t).toEuclideanLin.adjoint := by
      rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hlin, LinearMap.adjoint_inner_left]; rfl
  exact hadj.symm

private lemma transpose_sub_toEuclideanLin_opNorm_le
    {A B : JointMatrix d n} {C : ℝ} (hC : 0 ≤ C)
    (hdiff : ∀ w : JointState d n, ‖(A - B).toEuclideanLin w‖ ≤ C * ‖w‖) :
    ∀ w : JointState d n, ‖(Aᵀ - Bᵀ).toEuclideanLin w‖ ≤ C * ‖w‖ := fun w ↦ by
  have hct : (A - B)ᴴ = (A - B)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
  have hclm_adj : (Aᵀ - Bᵀ).toEuclideanLin.toContinuousLinearMap =
      ((A - B).toEuclideanLin.toContinuousLinearMap).adjoint := by
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hlin : (A - B)ᵀ.toEuclideanLin = (A - B).toEuclideanLin.adjoint := by
      rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪(Aᵀ - Bᵀ).toEuclideanLin x, y⟫ = ⟪x, (A - B).toEuclideanLin y⟫
    rw [← Matrix.transpose_sub, hlin, LinearMap.adjoint_inner_left]
  have hnorm : ‖(Aᵀ - Bᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ C := by
    rw [hclm_adj, ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ hC hdiff
  exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg w))

private lemma transpose_mul_sub_decomp (M₁ M₂ : JointMatrix d n) (v₁ v₂ : JointState d n) :
    M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin v₁) - M₂ᵀ.toEuclideanLin (M₂.toEuclideanLin v₂) =
      (M₁ᵀ - M₂ᵀ).toEuclideanLin (M₂.toEuclideanLin v₂) +
      M₁ᵀ.toEuclideanLin ((M₁ - M₂).toEuclideanLin v₂) +
      M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin (v₁ - v₂)) := by
  have h1 : M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin v₁) -
      M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin v₂) =
      M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin (v₁ - v₂)) := by
    rw [← map_sub, ← map_sub]
  have h2 : M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin v₂) -
      M₁ᵀ.toEuclideanLin (M₂.toEuclideanLin v₂) =
      M₁ᵀ.toEuclideanLin ((M₁ - M₂).toEuclideanLin v₂) := by
    rw [sub_toEuclideanLin_apply', map_sub]
  have h3 : M₁ᵀ.toEuclideanLin (M₂.toEuclideanLin v₂) -
      M₂ᵀ.toEuclideanLin (M₂.toEuclideanLin v₂) =
      (M₁ᵀ - M₂ᵀ).toEuclideanLin (M₂.toEuclideanLin v₂) := by
    rw [sub_toEuclideanLin_apply']
  rw [← sub_add_sub_cancel (M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin v₁))
    (M₁ᵀ.toEuclideanLin (M₂.toEuclideanLin v₂)) (M₂ᵀ.toEuclideanLin (M₂.toEuclideanLin v₂)),
    ← sub_add_sub_cancel (M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin v₁))
    (M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin v₂)) (M₁ᵀ.toEuclideanLin (M₂.toEuclideanLin v₂)),
    h1, h2, h3]
  abel

private lemma tvdCField_norm_le_of_hyp
    {c : JointState d n → ℝ → JointState d n} {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ ρ M_J L_h B_Jt : ℝ}
    (hκ : 0 < κ) (h1ρ : 0 < 1 - ρ) (hM_J : 0 ≤ M_J)
    (hc_fderiv : ∀ x t,
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t))
    (hJp_coerc : ∀ p t, 0 ≤ t → ∀ v : JointState d n,
      (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫)
    (hJp_op : ∀ p t, 0 ≤ t → ∀ v : JointState d n, ‖(Jp p t).toEuclideanLin v‖ ≤ M_J * ‖v‖)
    (hJt_bd : ∀ p t, 0 ≤ t → ‖Jt p t‖ ≤ B_Jt)
    (hh_fderiv : ∀ x t, 0 ≤ t → ∃ (hp : JointState d n →L[ℝ] JointState d n) (ht : JointState d n),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ tvdCField c Jp Jt κ q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t) ∧ ‖hp‖ ≤ L_h)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (p : JointState d n) :
    ‖tvdCField c Jp Jt κ t p‖ ≤
      L_h * ‖p‖ + (1 - ρ)⁻¹ * (κ * (‖c 0 0‖ + B_Jt * t) + B_Jt) := by
  have hh0_bd : ‖tvdCField c Jp Jt κ t 0‖ ≤ (1 - ρ)⁻¹ * (κ * (‖c 0 0‖ + B_Jt * t) + B_Jt) := by
    rw [tvdCField_apply]
    have hinv := isUnit_det_one_sub_of_coerc h1ρ (hJp_coerc 0 t ht)
    have h1 := one_sub_inv_opNorm_le h1ρ hinv (hJp_coerc 0 t ht) (-κ • (0 - c 0 t) + Jt 0 t)
    have hc0 := c_norm_le_of_fderiv hM_J hc_fderiv hJp_op hJt_bd ht 0
    rw [norm_zero, mul_zero, add_zero] at hc0
    have hr : ‖-κ • (0 - c 0 t) + Jt 0 t‖ ≤ κ * (‖c 0 0‖ + B_Jt * t) + B_Jt := by
      calc ‖-κ • (0 - c 0 t) + Jt 0 t‖ ≤ ‖-κ • (0 - c 0 t)‖ + ‖Jt 0 t‖ := norm_add_le _ _
        _ = κ * ‖c 0 t‖ + ‖Jt 0 t‖ := by
            rw [zero_sub, smul_neg, neg_smul, neg_neg, norm_smul, Real.norm_of_nonneg hκ.le]
        _ ≤ κ * (‖c 0 0‖ + B_Jt * t) + B_Jt := by gcongr; exact hJt_bd 0 t ht
    exact h1.trans (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr h1ρ.le))
  have h1 : ‖tvdCField c Jp Jt κ t p - tvdCField c Jp Jt κ t 0‖ ≤ L_h * ‖p‖ := by
    simpa [sub_zero] using hh_lip_of_fderiv hh_fderiv t ht p 0
  have htri : ‖tvdCField c Jp Jt κ t p‖ ≤
      ‖tvdCField c Jp Jt κ t p - tvdCField c Jp Jt κ t 0‖ + ‖tvdCField c Jp Jt κ t 0‖ :=
    (norm_le_norm_sub_add _ _).trans_eq (by ring)
  exact htri.trans (add_le_add h1 hh0_bd)

private lemma leastSquaresGrad_lip_step
    {c : JointState d n → ℝ → JointState d n} {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ ρ M_J L_h B_Jt : ℝ}
    (hκ : 0 < κ) (h1ρ : 0 < 1 - ρ) (hM_J : 0 ≤ M_J)
    (hL_h : 0 ≤ L_h) (hB_Jt : 0 ≤ B_Jt)
    (hc_fderiv : ∀ x t,
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t))
    (hJp_coerc : ∀ p t, 0 ≤ t → ∀ v : JointState d n,
      (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫)
    (hJp_op : ∀ p t, 0 ≤ t → ∀ v : JointState d n, ‖(Jp p t).toEuclideanLin v‖ ≤ M_J * ‖v‖)
    (hJt_bd : ∀ p t, 0 ≤ t → ‖Jt p t‖ ≤ B_Jt)
    (hJp_lip : ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ p₁ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ p₂ ∈ Metric.closedBall (0 : JointState d n) R,
          ‖(Jp p₁ t).toEuclideanLin.toContinuousLinearMap -
            (Jp p₂ t).toEuclideanLin.toContinuousLinearMap‖ ≤ L * ‖p₁ - p₂‖)
    (hh_fderiv : ∀ x t, 0 ≤ t → ∃ (hp : JointState d n →L[ℝ] JointState d n) (ht : JointState d n),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ tvdCField c Jp Jt κ q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t) ∧ ‖hp‖ ≤ L_h)
    {T : ℝ} (hT : T ≥ 0) {R : ℝ} (hR : R ≥ 0) :
    ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ p₁ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ p₂ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ u₁ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ u₂ ∈ Metric.closedBall (0 : JointState d n) R,
          ‖leastSquaresGrad (1 - Jp p₁ t) (-κ • (p₁ - c p₁ t) + Jt p₁ t) u₁ -
            leastSquaresGrad (1 - Jp p₂ t) (-κ • (p₂ - c p₂ t) + Jt p₂ t) u₂‖ ≤
            L * (‖p₁ - p₂‖ + ‖u₁ - u₂‖) := by
  obtain ⟨L_J, hLJ, hJLip⟩ := hJp_lip T hT R hR
  let C_h : ℝ := L_h * R + (1 - ρ)⁻¹ * (κ * (‖c 0 0‖ + B_Jt * T) + B_Jt)
  have hC_h : 0 ≤ C_h := by positivity
  let L : ℝ := L_J * (1 + M_J) * (R + C_h) + (1 + M_J) * L_J * (R + C_h) +
    (1 + M_J) ^ 2 * (1 + L_h)
  refine ⟨L, by positivity, fun t ht p₁ hp₁ p₂ hp₂ u₁ _ u₂ hu₂ ↦ ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have hinv₁ := isUnit_det_one_sub_of_coerc h1ρ (hJp_coerc p₁ t ht0)
  have hinv₂ := isUnit_det_one_sub_of_coerc h1ρ (hJp_coerc p₂ t ht0)
  rw [leastSquaresGrad_eq_transpose_mul_self_sub hinv₁,
    leastSquaresGrad_eq_transpose_mul_self_sub hinv₂,
    ← tvdCField_apply, ← tvdCField_apply, mul_toEuclideanLin_apply', mul_toEuclideanLin_apply']
  let M₁ := 1 - Jp p₁ t
  let M₂ := 1 - Jp p₂ t
  let v₁ := u₁ - tvdCField c Jp Jt κ t p₁
  let v₂ := u₂ - tvdCField c Jp Jt κ t p₂
  have hv₂_bd : ‖v₂‖ ≤ R + C_h := by
    have hu₂_bd : ‖u₂‖ ≤ R := mem_closedBall_zero_iff.mp hu₂
    have hp₂_bd : ‖p₂‖ ≤ R := mem_closedBall_zero_iff.mp hp₂
    have hh₂_bd : ‖tvdCField c Jp Jt κ t p₂‖ ≤ C_h := by
      refine (tvdCField_norm_le_of_hyp hκ h1ρ hM_J hc_fderiv hJp_coerc hJp_op hJt_bd hh_fderiv
        ht0 p₂).trans ?_
      have h1 : L_h * ‖p₂‖ ≤ L_h * R := mul_le_mul_of_nonneg_left hp₂_bd hL_h
      have h2 : B_Jt * t ≤ B_Jt * T := mul_le_mul_of_nonneg_left ht.2 hB_Jt
      dsimp [C_h]; gcongr
    exact (norm_sub_le _ _).trans (add_le_add hu₂_bd hh₂_bd)
  have hMdiff : ∀ w : JointState d n,
      ‖(M₁ - M₂).toEuclideanLin w‖ ≤ L_J * ‖p₁ - p₂‖ * ‖w‖ := fun w ↦ by
    have heq : (M₁ - M₂).toEuclideanLin w =
        -((Jp p₁ t).toEuclideanLin.toContinuousLinearMap -
          (Jp p₂ t).toEuclideanLin.toContinuousLinearMap) w := by
      dsimp [M₁, M₂]
      rw [sub_toEuclideanLin_apply', sub_toEuclideanLin_apply', sub_toEuclideanLin_apply',
        one_toEuclideanLin_apply']
      change (w - (Jp p₁ t).toEuclideanLin w) - (w - (Jp p₂ t).toEuclideanLin w) =
        -((Jp p₁ t).toEuclideanLin w - (Jp p₂ t).toEuclideanLin w)
      abel
    rw [heq, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
      (hJLip t ht p₁ hp₁ p₂ hp₂) (norm_nonneg w))
  have hMtdiff : ∀ w : JointState d n,
      ‖(M₁ᵀ - M₂ᵀ).toEuclideanLin w‖ ≤ L_J * ‖p₁ - p₂‖ * ‖w‖ :=
    transpose_sub_toEuclideanLin_opNorm_le (mul_nonneg hLJ (norm_nonneg _)) hMdiff
  have hterm1 : ‖(M₁ᵀ - M₂ᵀ).toEuclideanLin (M₂.toEuclideanLin v₂)‖ ≤
      L_J * (1 + M_J) * (R + C_h) * ‖p₁ - p₂‖ := by
    calc ‖(M₁ᵀ - M₂ᵀ).toEuclideanLin (M₂.toEuclideanLin v₂)‖
      _ ≤ L_J * ‖p₁ - p₂‖ * ‖M₂.toEuclideanLin v₂‖ := hMtdiff _
      _ ≤ L_J * ‖p₁ - p₂‖ * ((1 + M_J) * ‖v₂‖) :=
          mul_le_mul_of_nonneg_left (one_sub_opNorm_le (hJp_op p₂ t ht0) v₂)
            (mul_nonneg hLJ (norm_nonneg _))
      _ ≤ L_J * ‖p₁ - p₂‖ * ((1 + M_J) * (R + C_h)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv₂_bd (by linarith))
            (mul_nonneg hLJ (norm_nonneg _))
      _ = L_J * (1 + M_J) * (R + C_h) * ‖p₁ - p₂‖ := by ring
  have hterm2 : ‖M₁ᵀ.toEuclideanLin ((M₁ - M₂).toEuclideanLin v₂)‖ ≤
      (1 + M_J) * L_J * (R + C_h) * ‖p₁ - p₂‖ := by
    calc ‖M₁ᵀ.toEuclideanLin ((M₁ - M₂).toEuclideanLin v₂)‖
      _ ≤ (1 + M_J) * ‖(M₁ - M₂).toEuclideanLin v₂‖ :=
          one_sub_transpose_opNorm_le hM_J (hJp_op p₁ t ht0) _
      _ ≤ (1 + M_J) * (L_J * ‖p₁ - p₂‖ * ‖v₂‖) :=
          mul_le_mul_of_nonneg_left (hMdiff v₂) (by linarith)
      _ ≤ (1 + M_J) * (L_J * ‖p₁ - p₂‖ * (R + C_h)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv₂_bd
            (mul_nonneg hLJ (norm_nonneg _))) (by linarith)
      _ = (1 + M_J) * L_J * (R + C_h) * ‖p₁ - p₂‖ := by ring
  have hvdiff : ‖v₁ - v₂‖ ≤ (1 + L_h) * (‖p₁ - p₂‖ + ‖u₁ - u₂‖) := by
    have heq : v₁ - v₂ = (u₁ - u₂) - (tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂) := by
      dsimp [v₁, v₂]; abel
    rw [heq]
    have htri : ‖(u₁ - u₂) - (tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂)‖ ≤
        ‖u₁ - u₂‖ + ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ := norm_sub_le _ _
    have h1 := htri.trans (add_le_add le_rfl (hh_lip_of_fderiv hh_fderiv t ht0 p₁ p₂))
    nlinarith [norm_nonneg (p₁ - p₂), norm_nonneg (u₁ - u₂)]
  have hterm3 : ‖M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin (v₁ - v₂))‖ ≤
      (1 + M_J) ^ 2 * (1 + L_h) * (‖p₁ - p₂‖ + ‖u₁ - u₂‖) := by
    calc ‖M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin (v₁ - v₂))‖
      _ ≤ (1 + M_J) * ‖M₁.toEuclideanLin (v₁ - v₂)‖ :=
          one_sub_transpose_opNorm_le hM_J (hJp_op p₁ t ht0) _
      _ ≤ (1 + M_J) * ((1 + M_J) * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left (one_sub_opNorm_le (hJp_op p₁ t ht0) _) (by linarith)
      _ ≤ (1 + M_J) * ((1 + M_J) * ((1 + L_h) * (‖p₁ - p₂‖ + ‖u₁ - u₂‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvdiff (by linarith)) (by linarith)
      _ = (1 + M_J) ^ 2 * (1 + L_h) * (‖p₁ - p₂‖ + ‖u₁ - u₂‖) := by ring
  have hnp : ‖p₁ - p₂‖ ≤ ‖p₁ - p₂‖ + ‖u₁ - u₂‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h12 : L_J * (1 + M_J) * (R + C_h) * ‖p₁ - p₂‖ ≤
      L_J * (1 + M_J) * (R + C_h) * (‖p₁ - p₂‖ + ‖u₁ - u₂‖) :=
    mul_le_mul_of_nonneg_left hnp (by positivity)
  have h22 : (1 + M_J) * L_J * (R + C_h) * ‖p₁ - p₂‖ ≤
      (1 + M_J) * L_J * (R + C_h) * (‖p₁ - p₂‖ + ‖u₁ - u₂‖) :=
    mul_le_mul_of_nonneg_left hnp (by positivity)
  rw [transpose_mul_sub_decomp M₁ M₂ v₁ v₂]
  calc ‖(M₁ᵀ - M₂ᵀ).toEuclideanLin (M₂.toEuclideanLin v₂) +
        M₁ᵀ.toEuclideanLin ((M₁ - M₂).toEuclideanLin v₂) +
        M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin (v₁ - v₂))‖
    _ ≤ ‖(M₁ᵀ - M₂ᵀ).toEuclideanLin (M₂.toEuclideanLin v₂)‖ +
        ‖M₁ᵀ.toEuclideanLin ((M₁ - M₂).toEuclideanLin v₂)‖ +
        ‖M₁ᵀ.toEuclideanLin (M₁.toEuclideanLin (v₁ - v₂))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (hterm1.trans h12) (hterm2.trans h22)) hterm3
    _ = L * (‖p₁ - p₂‖ + ‖u₁ - u₂‖) := by dsimp [L]; ring

private lemma leastSquaresGrad_growth_step
    {c : JointState d n → ℝ → JointState d n} {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ ρ M_J L_h B_Jt : ℝ}
    (hκ : 0 < κ) (h1ρ : 0 < 1 - ρ) (hM_J : 0 ≤ M_J) (hB_Jt : 0 ≤ B_Jt)
    (hc_fderiv : ∀ x t,
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t))
    (hJp_coerc : ∀ p t, 0 ≤ t → ∀ v : JointState d n,
      (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫)
    (hJp_op : ∀ p t, 0 ≤ t → ∀ v : JointState d n, ‖(Jp p t).toEuclideanLin v‖ ≤ M_J * ‖v‖)
    (hJt_bd : ∀ p t, 0 ≤ t → ‖Jt p t‖ ≤ B_Jt)
    (hh_fderiv : ∀ x t, 0 ≤ t → ∃ (hp : JointState d n →L[ℝ] JointState d n) (ht : JointState d n),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ tvdCField c Jp Jt κ q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t) ∧ ‖hp‖ ≤ L_h) :
    ∃ a b : ℝ → ℝ,
      ContinuousOn a (Set.Ici 0) ∧ ContinuousOn b (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ a t ∧ 0 ≤ b t) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ p u : JointState d n,
        ‖leastSquaresGrad (1 - Jp p t) (-κ • (p - c p t) + Jt p t) u‖ ≤
          a t * (‖p‖ + ‖u‖) + b t := by
  let a : ℝ → ℝ := fun _ ↦ (1 + M_J) ^ 2 * max 1 L_h
  let b : ℝ → ℝ := fun t ↦ (1 + M_J) ^ 2 * ((1 - ρ)⁻¹ * (κ * (‖c 0 0‖ + B_Jt * t) + B_Jt))
  refine ⟨a, b, continuousOn_const, Continuous.continuousOn (by fun_prop), fun t ht ↦ ?_,
    fun t ht p u ↦ ?_⟩
  · have ht0 : 0 ≤ t := ht
    have ha0 : 0 ≤ a t := by dsimp [a]; positivity
    have hb0 : 0 ≤ b t := by
      dsimp [b]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr h1ρ.le)
        (add_nonneg (mul_nonneg hκ.le (add_nonneg (norm_nonneg _) (mul_nonneg hB_Jt ht0))) hB_Jt))
    exact ⟨ha0, hb0⟩
  have hinv := isUnit_det_one_sub_of_coerc h1ρ (hJp_coerc p t ht)
  rw [leastSquaresGrad_eq_transpose_mul_self_sub hinv, ← tvdCField_apply, mul_toEuclideanLin_apply']
  have h1 := one_sub_transpose_opNorm_le hM_J (hJp_op p t ht)
    ((1 - Jp p t).toEuclideanLin (u - tvdCField c Jp Jt κ t p))
  have h2 := one_sub_opNorm_le (hJp_op p t ht) (u - tvdCField c Jp Jt κ t p)
  have hh := tvdCField_norm_le_of_hyp hκ h1ρ hM_J hc_fderiv hJp_coerc hJp_op hJt_bd hh_fderiv ht p
  have h3 : ‖u - tvdCField c Jp Jt κ t p‖ ≤
      max 1 L_h * (‖p‖ + ‖u‖) + (1 - ρ)⁻¹ * (κ * (‖c 0 0‖ + B_Jt * t) + B_Jt) := by
    have htri := (norm_sub_le u (tvdCField c Jp Jt κ t p)).trans (add_le_add le_rfl hh)
    have h4 : ‖u‖ + L_h * ‖p‖ ≤ max 1 L_h * (‖p‖ + ‖u‖) := by
      nlinarith [le_max_left (1 : ℝ) L_h, le_max_right (1 : ℝ) L_h, norm_nonneg u, norm_nonneg p]
    linarith
  calc ‖(1 - Jp p t)ᵀ.toEuclideanLin
        ((1 - Jp p t).toEuclideanLin (u - tvdCField c Jp Jt κ t p))‖
    _ ≤ (1 + M_J) * ‖(1 - Jp p t).toEuclideanLin (u - tvdCField c Jp Jt κ t p)‖ := h1
    _ ≤ (1 + M_J) * ((1 + M_J) * ‖u - tvdCField c Jp Jt κ t p‖) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ (1 + M_J) * ((1 + M_J) * (max 1 L_h * (‖p‖ + ‖u‖) +
          (1 - ρ)⁻¹ * (κ * (‖c 0 0‖ + B_Jt * t) + B_Jt))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by linarith)) (by linarith)
    _ = a t * (‖p‖ + ‖u‖) + b t := by dsimp [a, b]; ring

private lemma existsUnique_tvdSPSolution_of_hyp
    {c : JointState d n → ℝ → JointState d n} {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n} {κ ρ M_J L_h B_Jt ε : ℝ}
    (hε : 0 < ε) (hκ : 0 < κ) (h1ρ : 0 < 1 - ρ) (hM_J : 0 ≤ M_J)
    (hL_h : 0 ≤ L_h) (hB_Jt : 0 ≤ B_Jt)
    (hc_fderiv : ∀ x t,
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t))
    (hJp_coerc : ∀ p t, 0 ≤ t → ∀ v : JointState d n,
      (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫)
    (hJp_op : ∀ p t, 0 ≤ t → ∀ v : JointState d n, ‖(Jp p t).toEuclideanLin v‖ ≤ M_J * ‖v‖)
    (hJt_bd : ∀ p t, 0 ≤ t → ‖Jt p t‖ ≤ B_Jt)
    (hJp_cont : ∀ p, ContinuousOn (fun t ↦ (Jp p t).toEuclideanLin.toContinuousLinearMap)
      (Set.Ici 0))
    (hJp_lip : ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ p₁ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ p₂ ∈ Metric.closedBall (0 : JointState d n) R,
          ‖(Jp p₁ t).toEuclideanLin.toContinuousLinearMap -
            (Jp p₂ t).toEuclideanLin.toContinuousLinearMap‖ ≤ L * ‖p₁ - p₂‖)
    (hh_fderiv : ∀ x t, 0 ≤ t → ∃ (hp : JointState d n →L[ℝ] JointState d n) (ht : JointState d n),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ tvdCField c Jp Jt κ q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t) ∧ ‖hp‖ ≤ L_h)
    (p₀ u₀ : JointState d n) :
    ∃ p u : ℝ → JointState d n,
      IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u ∧
      ∀ p' u' : ℝ → JointState d n,
        IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p' u' →
        Set.EqOn p' p (Set.Ici 0) ∧ Set.EqOn u' u (Set.Ici 0) :=
  existsUnique_tvdSPSolution_of_locallyLipschitz hε
    (leastSquaresGrad_continuousOn_of_hyp' h1ρ hJp_coerc hJp_cont
      fun x t ht ↦ let ⟨hp, ht', hd, _⟩ := hh_fderiv x t ht; ⟨hp, ht', hd⟩)
    (fun _ hT _ hR ↦ leastSquaresGrad_lip_step hκ h1ρ hM_J hL_h hB_Jt hc_fderiv hJp_coerc hJp_op
      hJt_bd hJp_lip hh_fderiv hT hR)
    (leastSquaresGrad_growth_step hκ h1ρ hM_J hB_Jt hc_fderiv hJp_coerc hJp_op hJt_bd
      hh_fderiv)
    p₀ u₀

/-- **Main Trajectory-Free Singular Perturbation Theorem** (`arxiv.tex` lines 512–523, Theorem
`th: main result`): solely from vector-field hypotheses on `(c, Jp, Jt)`—joint Fréchet
differentiability of `c`, uniform one-sided coercivity `⟪(I - Jp) v, v⟫ ≥ (1 - ρ) ‖v‖^2`
(`ρ < 1`), operator-norm bound `‖Jp‖ ≤ M_J`, bounded time derivative `‖Jt‖ ≤ B_Jt`, continuity
and local Lipschitzness of `Jp`, and joint Fréchet differentiability of `tvdCField` with bounds
`‖∂_p h‖ ≤ L_h` and `‖∂_t h‖ ≤ B_t`:
1. For every `p₀`, there exists a unique global `TVD-C` trajectory `p_bar` on `[0, ∞)` from `p₀`,
   and `‖p_bar t - c (p_bar t) t‖ → 0` exponentially fast (`‖p_bar t - c (p_bar t) t‖ =
   exp (-κ * t) * ‖p₀ - c p₀ 0‖`).
2. There exists `ε_star > 0` such that for all `(p₀, u₀)` there exist `C_p ≥ 0` and `C_u ≥ 0`
   (and for every `ε ∈ (0, ε_star)` a unique global `TVD-SP_ε` trajectory `(p, u)` on `[0, ∞)`
   from `(p₀, u₀)`) satisfying:
   - uniform `O(ε)` position tracking `‖p t - p_bar t‖ ≤ C_p * ε` for all `t ≥ 0`,
   - boundary-layer + `O(ε)` fast tracking
     `‖u t - tvdCField c Jp Jt κ t (p t)‖ ≤ ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖ *
       exp (-((1 - ρ)^2 / (2 * ε)) * t) + C_u * ε` for all `t ≥ 0`, and
   - uniform `O(ε)` control tracking `‖u t - tvdCField c Jp Jt κ t (p_bar t)‖ = O(ε)` on
     `[t_b, ∞)` for every `t_b > 0`. -/
theorem tvdSP_main_result
    {c : JointState d n → ℝ → JointState d n}
    {Jp : JointState d n → ℝ → JointMatrix d n}
    {Jt : JointState d n → ℝ → JointState d n}
    {κ ρ M_J L_h B_t B_Jt : ℝ}
    (hκ : 0 < κ) (hρ_lt : ρ < 1) (hM_J : 0 ≤ M_J)
    (hL_h : 0 ≤ L_h) (hB_t : 0 ≤ B_t) (hB_Jt : 0 ≤ B_Jt)
    (hc_fderiv : ∀ x t,
      HasFDerivAt (fun q : JointState d n × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t))
    (hJp_coerc : ∀ p t, 0 ≤ t → ∀ v : JointState d n,
      (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫)
    (hJp_op : ∀ p t, 0 ≤ t → ∀ v : JointState d n, ‖(Jp p t).toEuclideanLin v‖ ≤ M_J * ‖v‖)
    (hJt_bd : ∀ p t, 0 ≤ t → ‖Jt p t‖ ≤ B_Jt)
    (hJp_cont : ∀ p, ContinuousOn (fun t ↦ (Jp p t).toEuclideanLin.toContinuousLinearMap)
      (Set.Ici 0))
    (hJp_lip : ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ p₁ ∈ Metric.closedBall (0 : JointState d n) R,
        ∀ p₂ ∈ Metric.closedBall (0 : JointState d n) R,
          ‖(Jp p₁ t).toEuclideanLin.toContinuousLinearMap -
            (Jp p₂ t).toEuclideanLin.toContinuousLinearMap‖ ≤ L * ‖p₁ - p₂‖)
    (hh_fderiv : ∀ x t, 0 ≤ t → ∃ (hp : JointState d n →L[ℝ] JointState d n) (ht : JointState d n),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ tvdCField c Jp Jt κ q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t) ∧ ‖hp‖ ≤ L_h ∧ ‖ht‖ ≤ B_t) :
    (∀ p₀ : JointState d n, ∃ p_bar : ℝ → JointState d n,
      IsTvdCSolution c Jp Jt κ p₀ p_bar ∧
      (∀ q : ℝ → JointState d n, IsTvdCSolution c Jp Jt κ p₀ q → Set.EqOn q p_bar (Set.Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), ‖p_bar t - c (p_bar t) t‖ = Real.exp (-κ * t) * ‖p₀ - c p₀ 0‖) ∧
      Tendsto (fun t ↦ ‖p_bar t - c (p_bar t) t‖) atTop (𝓝 0)) ∧
    (∃ ε_star > (0 : ℝ), ∀ p₀ u₀ : JointState d n, ∃ C_p ≥ (0 : ℝ), ∃ C_u ≥ (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_star,
        ∃ p u : ℝ → JointState d n,
          IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u ∧
          (∀ p' u' : ℝ → JointState d n,
            IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p' u' →
            Set.EqOn p' p (Set.Ici 0) ∧ Set.EqOn u' u (Set.Ici 0)) ∧
          ∀ p_bar : ℝ → JointState d n, IsTvdCSolution c Jp Jt κ p₀ p_bar →
            (∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ C_p * ε) ∧
            (∀ t ≥ (0 : ℝ),
              ‖u t - tvdCField c Jp Jt κ t (p t)‖ ≤
                ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖ *
                  Real.exp (-((1 - ρ) ^ 2 / (2 * ε)) * t) + C_u * ε) ∧
            (∀ t_b > (0 : ℝ), ∀ t ≥ t_b,
              ‖u t - tvdCField c Jp Jt κ t (p_bar t)‖ ≤
                ((2 * ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖) / ((1 - ρ) ^ 2 * t_b) +
                  C_u + L_h * C_p) * ε)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hh_fd3 : ∀ x t, 0 ≤ t → ∃ (hp : JointState d n →L[ℝ] JointState d n) (ht : JointState d n),
      HasFDerivAt (fun q : JointState d n × ℝ ↦ tvdCField c Jp Jt κ q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t) ∧ ‖hp‖ ≤ L_h :=
    fun x t ht ↦ let ⟨hp, ht', hd, hhp, _⟩ := hh_fderiv x t ht; ⟨hp, ht', hd, hhp⟩
  have hpart1 : ∀ p₀ : JointState d n, ∃ p_bar : ℝ → JointState d n,
      IsTvdCSolution c Jp Jt κ p₀ p_bar ∧
      (∀ q : ℝ → JointState d n, IsTvdCSolution c Jp Jt κ p₀ q → Set.EqOn q p_bar (Set.Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), ‖p_bar t - c (p_bar t) t‖ = Real.exp (-κ * t) * ‖p₀ - c p₀ 0‖) ∧
      Tendsto (fun t ↦ ‖p_bar t - c (p_bar t) t‖) atTop (𝓝 0) := fun p₀ ↦ by
    obtain ⟨p_bar, hp_bar_sol, hp_bar_uniq⟩ :=
      existsUnique_tvdCSolution_of_hyp h1ρ hJp_coerc hh_fd3 p₀
    refine ⟨p_bar, hp_bar_sol, hp_bar_uniq, fun t ht ↦ ?_, ?_⟩
    · rw [tvdC_error_eq_exp_smul_of_hasFDerivAt hp_bar_sol hc_fderiv ht, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    · exact tvdC_error_tendsto_zero_of_hasFDerivAt hp_bar_sol hc_fderiv hκ
  have hh_lip : ∀ t : ℝ, 0 ≤ t → ∀ p₁ p₂ : JointState d n,
      ‖tvdCField c Jp Jt κ t p₁ - tvdCField c Jp Jt κ t p₂‖ ≤ L_h * ‖p₁ - p₂‖ :=
    hh_lip_of_fderiv hh_fd3
  obtain ⟨ε_star, hε_star, happrox⟩ :=
    tvdSP_uniform_approx_of_jacobian_lt_one hκ hρ_lt hM_J hL_h hB_t hc_fderiv
      hJp_coerc hJp_op hh_lip
  refine ⟨hpart1, ε_star, hε_star, fun p₀ u₀ ↦ ?_⟩
  let B_h : ℝ := (1 - ρ)⁻¹ * (κ * ‖p₀ - c p₀ 0‖ + B_Jt)
  have hB_h : 0 ≤ B_h := by positivity
  obtain ⟨C_p, hCp, C_u, hCu, happrox⟩ := happrox hB_h p₀ u₀
  refine ⟨C_p, hCp, C_u, hCu, fun ε hε ↦ ?_⟩
  obtain ⟨p, u, hsp_sol, hsp_uniq⟩ := existsUnique_tvdSPSolution_of_hyp hε.1 hκ h1ρ hM_J hL_h
    hB_Jt hc_fderiv hJp_coerc hJp_op hJt_bd hJp_cont hJp_lip hh_fd3 p₀ u₀
  refine ⟨p, u, hsp_sol, hsp_uniq, fun q_bar hq_bar ↦ ?_⟩
  have hq_Bh : ∀ t ≥ (0 : ℝ), ‖tvdCField c Jp Jt κ t (q_bar t)‖ ≤ B_h := fun t ht ↦ by
    rw [tvdCField_apply]
    have hinv_t := isUnit_det_one_sub_of_coerc h1ρ (hJp_coerc (q_bar t) t ht)
    have h1 := one_sub_inv_opNorm_le h1ρ hinv_t (hJp_coerc (q_bar t) t ht)
      (-κ • (q_bar t - c (q_bar t) t) + Jt (q_bar t) t)
    have herr : ‖q_bar t - c (q_bar t) t‖ ≤ ‖p₀ - c p₀ 0‖ := by
      rw [tvdC_error_eq_exp_smul_of_hasFDerivAt hq_bar hc_fderiv ht, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_of_le_one_left (norm_nonneg _) hexp
    have hr : ‖-κ • (q_bar t - c (q_bar t) t) + Jt (q_bar t) t‖ ≤ κ * ‖p₀ - c p₀ 0‖ + B_Jt := by
      calc ‖-κ • (q_bar t - c (q_bar t) t) + Jt (q_bar t) t‖
        _ ≤ ‖-κ • (q_bar t - c (q_bar t) t)‖ + ‖Jt (q_bar t) t‖ := norm_add_le _ _
        _ = κ * ‖q_bar t - c (q_bar t) t‖ + ‖Jt (q_bar t) t‖ := by
            rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hκ.le]
        _ ≤ κ * ‖p₀ - c p₀ 0‖ + B_Jt := add_le_add
            (mul_le_mul_of_nonneg_left herr hκ.le) (hJt_bd (q_bar t) t ht)
    exact h1.trans (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr h1ρ.le))
  have hdh : ∃ dh_dt : ℝ → JointState d n, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ tvdCField c Jp Jt κ s (p s)) (dh_dt t) (Set.Ici 0) t ∧
      ‖dh_dt t‖ ≤ L_h * ‖u t‖ + B_t := by
    have hstep : ∀ t : ℝ, ∃ dh : JointState d n,
        t ∈ Set.Ici (0 : ℝ) →
          HasDerivWithinAt (fun s ↦ tvdCField c Jp Jt κ s (p s)) dh (Set.Ici 0) t ∧
          ‖dh‖ ≤ L_h * ‖u t‖ + B_t := by
      intro t
      by_cases ht : t ∈ Set.Ici (0 : ℝ)
      · obtain ⟨hp, ht_vec, hh_d, hhp_bd, hht_bd⟩ := hh_fderiv (p t) t ht
        rcases isTvdSPSolution_iff.mp hsp_sol with ⟨_, _, _, _, hsp_ode⟩
        have hpair : HasDerivWithinAt (fun s ↦ (p s, s)) (u t, (1 : ℝ)) (Set.Ici 0) t :=
          (hsp_ode t ht).1.prodMk (hasDerivWithinAt_id t (Set.Ici 0))
        have hcomp := hh_d.comp_hasDerivWithinAt (f := fun s ↦ (p s, s)) t hpair
        rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
          one_smul] at hcomp
        refine ⟨hp (u t) + ht_vec, fun _ ↦ ⟨hcomp, ?_⟩⟩
        calc ‖hp (u t) + ht_vec‖ ≤ ‖hp (u t)‖ + ‖ht_vec‖ := norm_add_le _ _
          _ ≤ ‖hp‖ * ‖u t‖ + ‖ht_vec‖ := add_le_add (hp.le_opNorm _) le_rfl
          _ ≤ L_h * ‖u t‖ + B_t := add_le_add
              (mul_le_mul_of_nonneg_right hhp_bd (norm_nonneg _)) hht_bd
      · exact ⟨0, fun h ↦ absurd h ht⟩
    choose dh_dt hdh using hstep
    exact ⟨dh_dt, fun t ht ↦ hdh t ht⟩
  exact happrox ε hε q_bar p u hq_bar hq_Bh hsp_sol hdh

end MainResult

section NonlinearWitness

private noncomputable def witnessC (p : JointState 1 2) (t : ℝ) : JointState 1 2 :=
  WithLp.toLp 2 fun i : Fin 2 × Fin 1 ↦ (1 / 4 : ℝ) * Real.arctan (p i) + (1 / 4 : ℝ) * Real.sin t

private noncomputable def witnessJp (p : JointState 1 2) (_t : ℝ) : JointMatrix 1 2 :=
  Matrix.diagonal fun i : Fin 2 × Fin 1 ↦ (1 / 4 : ℝ) / (1 + p i ^ 2)

private noncomputable def witnessJt (_p : JointState 1 2) (t : ℝ) : JointState 1 2 :=
  WithLp.toLp 2 fun _ : Fin 2 × Fin 1 ↦ (1 / 4 : ℝ) * Real.cos t

private lemma diag_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (w : m → ℝ) (v : EuclideanSpace ℝ m) (i : m) :
    ((Matrix.diagonal w).toEuclideanLin v) i = w i * v i := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  change (Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) (Matrix.diagonal w) v) i = _
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp [Matrix.diagonal_apply]

private lemma scalar_witness_bounds (x t : ℝ) :
    let cx : ℝ → ℝ → ℝ := fun y s ↦ (1 / 4 : ℝ) * Real.arctan y + (1 / 4 : ℝ) * Real.sin s
    let jpx : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) / (1 + y ^ 2)
    let jtx : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) * Real.cos s
    let den : ℝ := 1 - jpx x
    let dx := ((-1 + jpx x) * den - (-(x - cx x t) + jtx t) *
      (2 * (1 / 4 : ℝ) * x / (1 + x ^ 2) ^ 2)) / den ^ 2
    let dt := (jtx t - (1 / 4 : ℝ) * Real.sin t) / den
    0 < den ∧ |dx| ≤ 7 / 3 ∧ dt ^ 2 ≤ 2 / 9 := by
  intro cx jpx jtx den dx dt
  have h1x : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hden_lo : 3 / 4 ≤ den := by
    have hle : (1 / 4 : ℝ) / (1 + x ^ 2) ≤ 1 / 4 := div_le_self (by norm_num) h1x
    dsimp [den, jpx]; linarith
  have hden_hi : den ≤ 1 := by
    have hnn : 0 ≤ (1 / 4 : ℝ) / (1 + x ^ 2) := by positivity
    dsimp [den, jpx]; linarith
  have hden_pos : 0 < den := by linarith
  have hden_sq : 9 / 16 ≤ den ^ 2 := by nlinarith
  have hjpx_pos : 0 ≤ jpx x := by dsimp [jpx]; positivity
  have hjpx_le : jpx x ≤ 1 / 4 := div_le_self (by norm_num) h1x
  have hterm1 : |(-1 + jpx x) * den| ≤ 1 := by
    rw [abs_mul, abs_of_pos hden_pos]
    have h1 : |-1 + jpx x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hnum_bd : |-(x - cx x t) + jtx t| ≤ |x| + 1 := by
    have harctan : |Real.arctan x| ≤ 2 := by
      have h1 : |Real.arctan x| < π / 2 := abs_lt.mpr (Real.arctan_mem_Ioo x)
      linarith [Real.pi_le_four]
    have hcx_bd : |cx x t| ≤ 3 / 4 := by
      calc |cx x t| ≤ |(1 / 4 : ℝ) * Real.arctan x| + |(1 / 4 : ℝ) * Real.sin t| := abs_add_le _ _
        _ = (1 / 4 : ℝ) * |Real.arctan x| + (1 / 4 : ℝ) * |Real.sin t| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        _ ≤ (1 / 4 : ℝ) * 2 + (1 / 4 : ℝ) * 1 := by
            gcongr; exact Real.abs_sin_le_one t
        _ = 3 / 4 := by norm_num
    have hjtx_bd : |jtx t| ≤ 1 / 4 := by
      dsimp [jtx]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      nlinarith [Real.abs_cos_le_one t]
    calc |-(x - cx x t) + jtx t| ≤ |-(x - cx x t)| + |jtx t| := abs_add_le _ _
      _ = |x - cx x t| + |jtx t| := by rw [abs_neg]
      _ ≤ (|x| + |cx x t|) + |jtx t| := add_le_add (abs_sub x (cx x t)) le_rfl
      _ ≤ |x| + 3 / 4 + 1 / 4 := by linarith
      _ = |x| + 1 := by ring
  have hprod_bd : |-(x - cx x t) + jtx t| *
      |2 * (1 / 4 : ℝ) * x / (1 + x ^ 2) ^ 2| ≤ 5 / 16 := by
    have hx_bd1 : (|x| + 1) * |2 * (1 / 4 : ℝ) * x / (1 + x ^ 2) ^ 2| ≤ 5 / 16 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2),
        show |2 * (1 / 4 : ℝ) * x| = (1 / 2 : ℝ) * |x| by
          rw [show 2 * (1 / 4 : ℝ) * x = (1 / 2 : ℝ) * x by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)],
        mul_div_assoc', div_le_iff₀ (by positivity)]
      have hs : 8 * |x| * (|x| + 1) ≤ 5 * (1 + x ^ 2) ^ 2 := by
        rw [← sq_abs x]
        nlinarith [sq_nonneg (|x| - 1), sq_nonneg (|x| ^ 2 - 1), sq_nonneg (|x|)]
      linarith
    exact (mul_le_mul_of_nonneg_right hnum_bd (abs_nonneg _)).trans hx_bd1
  have hdx_num : |(-1 + jpx x) * den - (-(x - cx x t) + jtx t) *
      (2 * (1 / 4 : ℝ) * x / (1 + x ^ 2) ^ 2)| ≤ 21 / 16 := by
    calc |(-1 + jpx x) * den - (-(x - cx x t) + jtx t) *
          (2 * (1 / 4 : ℝ) * x / (1 + x ^ 2) ^ 2)|
      _ ≤ |(-1 + jpx x) * den| + |(-(x - cx x t) + jtx t) *
          (2 * (1 / 4 : ℝ) * x / (1 + x ^ 2) ^ 2)| := abs_sub _ _
      _ = |(-1 + jpx x) * den| + |-(x - cx x t) + jtx t| *
          |2 * (1 / 4 : ℝ) * x / (1 + x ^ 2) ^ 2| := by
          rw [abs_mul (-(x - cx x t) + jtx t)]
      _ ≤ 1 + 5 / 16 := add_le_add hterm1 hprod_bd
      _ = 21 / 16 := by norm_num
  have hdx : |dx| ≤ 7 / 3 := by
    dsimp [dx]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hden_pos), div_le_iff₀ (sq_pos_of_pos hden_pos)]
    linarith [hdx_num, hden_sq]
  have hdt_sq : dt ^ 2 ≤ 2 / 9 := by
    dsimp [dt, jtx]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hden_pos)]
    have hnum_sq : ((1 / 4 : ℝ) * Real.cos t - (1 / 4 : ℝ) * Real.sin t) ^ 2 ≤ 1 / 8 := by
      have hid : ((1 / 4 : ℝ) * Real.cos t - (1 / 4 : ℝ) * Real.sin t) ^ 2 +
          ((1 / 4 : ℝ) * Real.cos t + (1 / 4 : ℝ) * Real.sin t) ^ 2 =
          (1 / 8 : ℝ) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      rw [Real.sin_sq_add_cos_sq] at hid
      nlinarith [sq_nonneg ((1 / 4 : ℝ) * Real.cos t + (1 / 4 : ℝ) * Real.sin t)]
    nlinarith [hden_sq]
  exact ⟨hden_pos, hdx, hdt_sq⟩

private lemma witness_coord_hasFDerivAt (x : JointState 1 2) (t : ℝ) (i : Fin 2 × Fin 1) :
    HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ q.1 i)
      ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ)) (x, t) :=
  ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ)).hasFDerivAt

private lemma witness_snd_hasFDerivAt (x : JointState 1 2) (t : ℝ) :
    HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ q.2)
      (ContinuousLinearMap.snd ℝ (JointState 1 2) ℝ) (x, t) :=
  hasFDerivAt_snd (𝕜 := ℝ) (E := JointState 1 2) (F := ℝ) (p := (x, t))

private lemma witness_c_fderiv (x : JointState 1 2) (t : ℝ) :
    HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ witnessC q.1 q.2)
      (((witnessJp x t).toEuclideanLin.toContinuousLinearMap).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (witnessJt x t))) (x, t) := by
  let L : JointState 1 2 × ℝ →L[ℝ] JointState 1 2 :=
    ((witnessJp x t).toEuclideanLin.toContinuousLinearMap).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (witnessJt x t))
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 × Fin 1 ↦ ℝ)
  have hcoord : ∀ i : Fin 2 × Fin 1,
      HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ (witnessC q.1 q.2) i)
        ((ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp L)) (x, t) := by
    intro i
    have hq1 := witness_coord_hasFDerivAt x t i
    have hq2 := witness_snd_hasFDerivAt x t
    have h1 : HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ (1 / 4 : ℝ) * Real.arctan (q.1 i))
        (((1 / 4 : ℝ) / (1 + x i ^ 2)) •
          ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ))) (x, t) := by
      have ha := ((Real.hasDerivAt_arctan (x i)).comp_hasFDerivAt (x, t) hq1).const_mul (1 / 4 : ℝ)
      refine ha.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_eq_mul]; ring
    have h2 : HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ (1 / 4 : ℝ) * Real.sin q.2)
        (((1 / 4 : ℝ) * Real.cos t) • ContinuousLinearMap.snd ℝ (JointState 1 2) ℝ) (x, t) := by
      have hs := ((Real.hasDerivAt_sin t).comp_hasFDerivAt (x, t) hq2).const_mul (1 / 4 : ℝ)
      refine hs.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_eq_mul]; ring
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hL : ((ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp L)) v =
        (1 / 4 : ℝ) / (1 + x i ^ 2) * v.1 i + v.2 * ((1 / 4 : ℝ) * Real.cos t) := by
      change ((witnessJp x t).toEuclideanLin v.1) i + v.2 * (witnessJt x t) i = _
      dsimp only [witnessJp]
      rw [diag_toEuclideanLin_apply]; rfl
    rw [hL]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul]
    ring
  exact (e.comp_hasFDerivAt_iff).mp (hasFDerivAt_pi'.mpr hcoord)

private lemma witness_Jp_coerc (p : JointState 1 2) (t : ℝ) (_ : 0 ≤ t) (v : JointState 1 2) :
    (1 - (1 / 4 : ℝ)) * ‖v‖ ^ 2 ≤ ⟪(1 - witnessJp p t).toEuclideanLin v, v⟫ := by
  have h1J : 1 - witnessJp p t = Matrix.diagonal fun i : Fin 2 × Fin 1 ↦
      1 - (1 / 4 : ℝ) / (1 + p i ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [witnessJp]
    · simp [witnessJp, hij]
  have hinner : ⟪(1 - witnessJp p t).toEuclideanLin v, v⟫ =
      ∑ i : Fin 2 × Fin 1, ‖v i‖ ^ 2 * (1 - (1 / 4 : ℝ) / (1 + p i ^ 2)) := by
    rw [h1J]
    simpa using Matrix.re_inner_toEuclideanLin_diagonal_apply_self
      (𝕜 := ℝ) (fun i ↦ 1 - (1 / 4 : ℝ) / (1 + p i ^ 2)) v
  rw [hinner, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1x : 1 ≤ 1 + p i ^ 2 := by linarith [sq_nonneg (p i)]
  have hle : (1 / 4 : ℝ) / (1 + p i ^ 2) ≤ 1 / 4 := div_le_self (by norm_num) h1x
  have h34 : 1 - (1 / 4 : ℝ) ≤ 1 - (1 / 4 : ℝ) / (1 + p i ^ 2) := by linarith
  calc (1 - (1 / 4 : ℝ)) * ‖v i‖ ^ 2 = ‖v i‖ ^ 2 * (1 - (1 / 4 : ℝ)) := mul_comm _ _
    _ ≤ ‖v i‖ ^ 2 * (1 - (1 / 4 : ℝ) / (1 + p i ^ 2)) :=
        mul_le_mul_of_nonneg_left h34 (sq_nonneg _)

private lemma witness_Jp_op (p : JointState 1 2) (t : ℝ) (_ : 0 ≤ t) (v : JointState 1 2) :
    ‖(witnessJp p t).toEuclideanLin v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖((witnessJp p t).toEuclideanLin v) i‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * ‖v i‖ ^ 2
  have hdiag : ((witnessJp p t).toEuclideanLin v) i =
      (1 / 4 : ℝ) / (1 + p i ^ 2) * v i := diag_toEuclideanLin_apply _ v i
  rw [hdiag, Real.norm_eq_abs, abs_mul, mul_pow]
  have h1x : 1 ≤ 1 + p i ^ 2 := by linarith [sq_nonneg (p i)]
  have hle : |(1 / 4 : ℝ) / (1 + p i ^ 2)| ≤ 1 / 4 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_self (by norm_num) h1x
  have hsq : |(1 / 4 : ℝ) / (1 + p i ^ 2)| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

private lemma witness_Jt_bd (p : JointState 1 2) (t : ℝ) (_ : 0 ≤ t) :
    ‖witnessJt p t‖ ≤ (1 / 2 : ℝ) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin 2 × Fin 1, ‖(witnessJt 0 t) i‖ ^ 2 =
      2 * ((1 / 4 : ℝ) * Real.cos t) ^ 2 := by
    have hconst : ∀ i : Fin 2 × Fin 1, ‖(witnessJt 0 t) i‖ ^ 2 = ((1 / 4 : ℝ) * Real.cos t) ^ 2 :=
      fun _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ]
    norm_num
  change ∑ i : Fin 2 × Fin 1, ‖(witnessJt 0 t) i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2
  rw [hsum]
  have hcos : Real.cos t ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  nlinarith

private lemma witness_Jp_lip :
    ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ p₁ ∈ Metric.closedBall (0 : JointState 1 2) R,
        ∀ p₂ ∈ Metric.closedBall (0 : JointState 1 2) R,
          ‖(witnessJp p₁ t).toEuclideanLin.toContinuousLinearMap -
            (witnessJp p₂ t).toEuclideanLin.toContinuousLinearMap‖ ≤ L * ‖p₁ - p₂‖ := by
  intro _ _ _ _
  refine ⟨1 / 2, by norm_num, fun t _ p₁ _ p₂ _ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hcoord_sq : ∀ i : Fin 2 × Fin 1,
      ‖(((witnessJp p₁ t).toEuclideanLin.toContinuousLinearMap -
        (witnessJp p₂ t).toEuclideanLin.toContinuousLinearMap) v) i‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖p₁ - p₂‖ * ‖v i‖) ^ 2 := by
    intro i
    have hcomp : (((witnessJp p₁ t).toEuclideanLin.toContinuousLinearMap -
        (witnessJp p₂ t).toEuclideanLin.toContinuousLinearMap) v) i =
        ((1 / 4 : ℝ) / (1 + p₁ i ^ 2) - (1 / 4 : ℝ) / (1 + p₂ i ^ 2)) * v i := by
      change ((witnessJp p₁ t).toEuclideanLin v) i - ((witnessJp p₂ t).toEuclideanLin v) i = _
      dsimp only [witnessJp]
      rw [diag_toEuclideanLin_apply, diag_toEuclideanLin_apply]; ring
    rw [hcomp, Real.norm_eq_abs, abs_mul, mul_pow]
    have hdiff_le : |(1 / 4 : ℝ) / (1 + p₁ i ^ 2) - (1 / 4 : ℝ) / (1 + p₂ i ^ 2)| ≤
        (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by
      have hid : (1 / 4 : ℝ) / (1 + p₁ i ^ 2) - (1 / 4 : ℝ) / (1 + p₂ i ^ 2) =
          (1 / 4 : ℝ) * (p₂ i - p₁ i) * (p₂ i + p₁ i) / ((1 + p₁ i ^ 2) * (1 + p₂ i ^ 2)) := by
        field_simp [show (1 + p₁ i ^ 2) ≠ 0 by positivity, show (1 + p₂ i ^ 2) ≠ 0 by positivity]
        ring
      rw [hid, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (1 / 4 : ℝ)),
        abs_of_pos (by positivity : 0 < (1 + p₁ i ^ 2) * (1 + p₂ i ^ 2))]
      have hden : |p₂ i + p₁ i| ≤ 2 * ((1 + p₁ i ^ 2) * (1 + p₂ i ^ 2)) := by
        have h1 : |p₁ i| ≤ 1 + p₁ i ^ 2 := by
          nlinarith [sq_abs (p₁ i), sq_nonneg (|p₁ i| - 1 / 2)]
        have h2 : |p₂ i| ≤ 1 + p₂ i ^ 2 := by
          nlinarith [sq_abs (p₂ i), sq_nonneg (|p₂ i| - 1 / 2)]
        have h1ge : 1 ≤ 1 + p₁ i ^ 2 := by linarith [sq_nonneg (p₁ i)]
        have h2ge : 1 ≤ 1 + p₂ i ^ 2 := by linarith [sq_nonneg (p₂ i)]
        calc |p₂ i + p₁ i| ≤ |p₂ i| + |p₁ i| := abs_add_le _ _
          _ ≤ (1 + p₂ i ^ 2) + (1 + p₁ i ^ 2) := add_le_add h2 h1
          _ ≤ 2 * ((1 + p₁ i ^ 2) * (1 + p₂ i ^ 2)) := by nlinarith
      have hcoord : |p₂ i - p₁ i| ≤ ‖p₁ - p₂‖ := by
        rw [abs_sub_comm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p₁ - p₂) i
      rw [div_le_iff₀ (by positivity)]
      calc (1 / 4 : ℝ) * |p₂ i - p₁ i| * |p₂ i + p₁ i|
        _ ≤ (1 / 4 : ℝ) * ‖p₁ - p₂‖ * (2 * ((1 + p₁ i ^ 2) * (1 + p₂ i ^ 2))) := by
            have h1 : (1 / 4 : ℝ) * |p₂ i - p₁ i| ≤ (1 / 4 : ℝ) * ‖p₁ - p₂‖ :=
              mul_le_mul_of_nonneg_left hcoord (by norm_num)
            exact mul_le_mul h1 hden (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * ‖p₁ - p₂‖ * ((1 + p₁ i ^ 2) * (1 + p₂ i ^ 2)) := by ring
    have hsq : |(1 / 4 : ℝ) / (1 + p₁ i ^ 2) - (1 / 4 : ℝ) / (1 + p₂ i ^ 2)| ^ 2 ≤
        ((1 / 2 : ℝ) * ‖p₁ - p₂‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    rw [Real.norm_eq_abs]
    calc |(1 / 4 : ℝ) / (1 + p₁ i ^ 2) - (1 / 4 : ℝ) / (1 + p₂ i ^ 2)| ^ 2 * |v i| ^ 2
      _ ≤ ((1 / 2 : ℝ) * ‖p₁ - p₂‖) ^ 2 * |v i| ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ((1 / 2 : ℝ) * ‖p₁ - p₂‖ * |v i|) ^ 2 := by ring
  have hsum_le : ∑ i : Fin 2 × Fin 1,
      ‖(((witnessJp p₁ t).toEuclideanLin.toContinuousLinearMap -
        (witnessJp p₂ t).toEuclideanLin.toContinuousLinearMap) v) i‖ ^ 2 ≤
      ∑ i : Fin 2 × Fin 1, ((1 / 2 : ℝ) * ‖p₁ - p₂‖ * ‖v i‖) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hcoord_sq i
  have hsum_eq : ∑ i : Fin 2 × Fin 1, ((1 / 2 : ℝ) * ‖p₁ - p₂‖ * ‖v i‖) ^ 2 =
      ((1 / 2 : ℝ) * ‖p₁ - p₂‖ * ‖v‖) ^ 2 := by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, ← mul_pow, ← mul_pow]
  have hnorm_sq : ‖((witnessJp p₁ t).toEuclideanLin.toContinuousLinearMap -
      (witnessJp p₂ t).toEuclideanLin.toContinuousLinearMap) v‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖p₁ - p₂‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact hsum_le.trans_eq hsum_eq
  exact le_of_sq_le_sq hnorm_sq (by positivity)

private lemma witness_h_fderiv (x : JointState 1 2) (t : ℝ) (_ : 0 ≤ t) :
    ∃ (hp : JointState 1 2 →L[ℝ] JointState 1 2) (ht : JointState 1 2),
      HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ tvdCField witnessC witnessJp witnessJt 1 q.2 q.1)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (x, t) ∧
      ‖hp‖ ≤ (7 / 3 : ℝ) ∧ ‖ht‖ ≤ (2 / 3 : ℝ) := by
  let cx : ℝ → ℝ → ℝ := fun y s ↦ (1 / 4 : ℝ) * Real.arctan y + (1 / 4 : ℝ) * Real.sin s
  let jpx : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) / (1 + y ^ 2)
  let jtx : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) * Real.cos s
  let hx : ℝ → ℝ → ℝ := fun y s ↦ (-(y - cx y s) + jtx s) / (1 - jpx y)
  let den : ℝ → ℝ := fun y ↦ 1 - jpx y
  let dx := fun y s ↦ ((-1 + jpx y) * den y - (-(y - cx y s) + jtx s) *
    (2 * (1 / 4 : ℝ) * y / (1 + y ^ 2) ^ 2)) / (den y) ^ 2
  let dt := fun y s ↦ (jtx s - (1 / 4 : ℝ) * Real.sin s) / den y
  let hp : JointState 1 2 →L[ℝ] JointState 1 2 :=
    (Matrix.diagonal fun i ↦ dx (x i) t).toEuclideanLin.toContinuousLinearMap
  let ht_vec : JointState 1 2 := WithLp.toLp 2 fun i ↦ dt (x i) t
  have htvd_coord : ∀ (q : JointState 1 2 × ℝ) (i : Fin 2 × Fin 1),
      (tvdCField witnessC witnessJp witnessJt 1 q.2 q.1) i = hx (q.1 i) q.2 := fun q i ↦ by
    rw [tvdCField_apply]
    have h1J : 1 - witnessJp q.1 q.2 = Matrix.diagonal fun j ↦ 1 - jpx (q.1 j) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [witnessJp, jpx]
      · simp [witnessJp, jpx, hab]
    have hinv_mat : (1 - witnessJp q.1 q.2)⁻¹ =
        Matrix.diagonal fun j ↦ (1 - jpx (q.1 j))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h1J, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        have hden_ne : 1 - jpx (q.1 a) ≠ 0 := (scalar_witness_bounds (q.1 a) q.2).1.ne'
        simp [hden_ne]
      · simp [hab]
    rw [hinv_mat, diag_toEuclideanLin_apply]
    have hvec_i : (-(1 : ℝ) • (q.1 - witnessC q.1 q.2) + witnessJt q.1 q.2) i =
        -(q.1 i - cx (q.1 i) q.2) + jtx q.2 := by
      simp [witnessC, witnessJt, cx, jtx]
    rw [hvec_i]
    simp only [hx, jpx, div_eq_mul_inv, mul_comm]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 × Fin 1 ↦ ℝ)
  have hcomp : HasFDerivAt
      (fun q : JointState 1 2 × ℝ ↦ tvdCField witnessC witnessJp witnessJt 1 q.2 q.1)
      (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht_vec)) (x, t) := by
    have hcoord : ∀ i : Fin 2 × Fin 1,
        HasFDerivAt
          (fun q : JointState 1 2 × ℝ ↦ (tvdCField witnessC witnessJp witnessJt 1 q.2 q.1) i)
          ((ContinuousLinearMap.proj i).comp
            (e.toContinuousLinearMap.comp
              (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht_vec)))) (x, t) := by
      intro i
      have hden_pos : 0 < den (x i) := (scalar_witness_bounds (x i) t).1
      have heq_f : (fun q : JointState 1 2 × ℝ ↦
          (tvdCField witnessC witnessJp witnessJt 1 q.2 q.1) i) =
          fun q ↦ hx (q.1 i) q.2 := funext fun q ↦ htvd_coord q i
      rw [heq_f]
      have hq1 := witness_coord_hasFDerivAt x t i
      have hq2 := witness_snd_hasFDerivAt x t
      have hnum_fd : HasFDerivAt (fun q : JointState 1 2 × ℝ ↦
          -(q.1 i - cx (q.1 i) q.2) + jtx q.2)
          (((-1 + jpx (x i)) • ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ))) +
            ((jtx t - (1 / 4 : ℝ) * Real.sin t) •
              ContinuousLinearMap.snd ℝ (JointState 1 2) ℝ)) (x, t) := by
        have hcx_fd : HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ cx (q.1 i) q.2)
            ((jpx (x i) • ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
              (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ))) +
              (jtx t • ContinuousLinearMap.snd ℝ (JointState 1 2) ℝ)) (x, t) := by
          have ha := ((Real.hasDerivAt_arctan (x i)).comp_hasFDerivAt (x,
            t) hq1).const_mul (1 / 4 : ℝ)
          have hs := ((Real.hasDerivAt_sin t).comp_hasFDerivAt (x, t) hq2).const_mul (1 / 4 : ℝ)
          refine (ha.add hs).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
          simp [jpx, jtx, smul_eq_mul]; ring
        have hjtx_fd : HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ jtx q.2)
            ((-(1 / 4 : ℝ) * Real.sin t) • ContinuousLinearMap.snd ℝ (JointState 1 2) ℝ) (x,
              t) := by
          have hs := ((Real.hasDerivAt_cos t).comp_hasFDerivAt (x, t) hq2).const_mul (1 / 4 : ℝ)
          refine hs.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
          simp [smul_eq_mul]; ring
        refine (((hq1.sub hcx_fd).neg).add hjtx_fd).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [smul_eq_mul]; ring
      have hden_fd : HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ den (q.1 i))
          ((2 * (1 / 4 : ℝ) * (x i) / (1 + x i ^ 2) ^ 2) •
            ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
              (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ))) (x, t) := by
        have hquad : HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ 1 + q.1 i ^ 2)
            ((2 * x i) • ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
              (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ))) (x, t) := by
          have hsq := ((hasDerivAt_pow 2 (x i)).comp_hasFDerivAt (x, t) hq1).const_add (1 : ℝ)
          refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
          simp [smul_eq_mul]
        have hinv_d : HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ (1 / 4 : ℝ) * (1 + q.1 i ^ 2)⁻¹)
            ((-(1 / 4 : ℝ) * (2 * x i) / (1 + x i ^ 2) ^ 2) •
              ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
                (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ))) (x, t) := by
          have hinv0 := (hasDerivAt_inv (by positivity : (1 + x i ^ 2) ≠ 0)).comp_hasFDerivAt
            (x, t) hquad
          refine (hinv0.const_mul (1 / 4 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
          simp [smul_eq_mul]; ring
        have hden0 := (hasFDerivAt_const (1 : ℝ) (x, t)).sub hinv_d
        refine hden0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', PiLp.proj_apply, smul_eq_mul]
        ring
      have hdiv_fd : HasFDerivAt (fun q : JointState 1 2 × ℝ ↦
          (-(q.1 i - cx (q.1 i) q.2) + jtx q.2) * (den (q.1 i))⁻¹)
          ((-(x i - cx (x i) t) + jtx t) •
              ((-(den (x i) ^ 2)⁻¹) •
                ((2 * (1 / 4 : ℝ) * (x i) / (1 + x i ^ 2) ^ 2) •
                  ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
                    (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ)))) +
            (den (x i))⁻¹ • (((-1 + jpx (x i)) •
              ((PiLp.proj 2 (fun _ : Fin 2 × Fin 1 ↦ ℝ) i).comp
                (ContinuousLinearMap.fst ℝ (JointState 1 2) ℝ))) +
              ((jtx t - (1 / 4 : ℝ) * Real.sin t) •
                ContinuousLinearMap.snd ℝ (JointState 1 2) ℝ))) (x, t) :=
        hnum_fd.mul ((hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt (x, t) hden_fd)
      refine hdiv_fd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      have hrhs : ((ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp
          (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht_vec)))) v =
          dx (x i) t * v.1 i + v.2 * dt (x i) t := by
        change ((Matrix.diagonal fun j ↦ dx (x j) t).toEuclideanLin v.1) i + v.2 * dt (x i) t = _
        rw [diag_toEuclideanLin_apply]
      have hden_ne : den (x i) ≠ 0 := hden_pos.ne'
      have hinv_den : (den (x i))⁻¹ = den (x i) * (den (x i) ^ 2)⁻¹ := by
        rw [sq, mul_inv, mul_comm (den (x i))⁻¹, ← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul]
      rw [hrhs]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul]
      rw [show dx (x i) t = ((-1 + jpx (x i)) * den (x i) - (-(x i - cx (x i) t) + jtx t) *
          (2 * (1 / 4 : ℝ) * x i / (1 + x i ^ 2) ^ 2)) * (den (x i) ^ 2)⁻¹ from
          div_eq_mul_inv _ _,
        show dt (x i) t = (jtx t - (1 / 4 : ℝ) * Real.sin t) * (den (x i))⁻¹ from
          div_eq_mul_inv _ _]
      rw [hinv_den]
      ring
    exact (e.comp_hasFDerivAt_iff).mp (hasFDerivAt_pi'.mpr hcoord)
  have hhp_bd : ‖hp‖ ≤ (7 / 3 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖(hp v) i‖ ^ 2 ≤ (7 / 3 : ℝ) ^ 2 * ‖v i‖ ^ 2
    have hv_eq : (hp v) i = dx (x i) t * v i := diag_toEuclideanLin_apply _ v i
    rw [hv_eq, Real.norm_eq_abs, abs_mul, mul_pow]
    have hbd_i := (scalar_witness_bounds (x i) t).2.1
    have hsq : |dx (x i) t| ^ 2 ≤ (7 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd_i 2
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hht_bd : ‖ht_vec‖ ≤ (2 / 3 : ℝ) := by
    have hle : ∀ i : Fin 2 × Fin 1, ‖ht_vec i‖ ^ 2 ≤ (2 / 9 : ℝ) := fun i ↦ by
      change |dt (x i) t| ^ 2 ≤ (2 / 9 : ℝ)
      rw [sq_abs]
      exact (scalar_witness_bounds (x i) t).2.2
    have hsq : ‖ht_vec‖ ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq ht_vec]
      calc ∑ i : Fin 2 × Fin 1, ‖ht_vec i‖ ^ 2
        _ ≤ ∑ _i : Fin 2 × Fin 1, (2 / 9 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle i
        _ = (2 / 3 : ℝ) ^ 2 := by norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  exact ⟨hp, ht_vec, hcomp, hhp_bd, hht_bd⟩

/-- Concrete 2-agent 1D (`d = 1, n = 2`) nonlinear, genuinely time-varying coverage control witness
satisfying all hypotheses—and therefore all Part 1 and Part 2 conclusions—of `tvdSP_main_result`:
`c(p, t)_i = (1/4) * arctan(p_i) + (1/4) * sin t`,
`Jp(p, t) = diag(1 / (4 * (1 + p_i^2)))`, `Jt(p, t)_i = (1/4) * cos t`, with `κ = 1`, `ρ = 1/4`,
`M_J = 1/4`, `L_h = 7/3`, `B_t = 2/3`, and `B_Jt = 1/2`. -/
theorem tvd_nonlinear_witness :
    let c : JointState 1 2 → ℝ → JointState 1 2 := fun p t ↦
      WithLp.toLp 2 fun i : Fin 2 × Fin 1 ↦ (1 / 4 : ℝ) * Real.arctan (p i) +
        (1 / 4 : ℝ) * Real.sin t
    let Jp : JointState 1 2 → ℝ → JointMatrix 1 2 := fun p _ ↦
      Matrix.diagonal fun i : Fin 2 × Fin 1 ↦ (1 / 4 : ℝ) / (1 + p i ^ 2)
    let Jt : JointState 1 2 → ℝ → JointState 1 2 := fun _ t ↦
      WithLp.toLp 2 fun _ : Fin 2 × Fin 1 ↦ (1 / 4 : ℝ) * Real.cos t
    let κ : ℝ := 1
    let ρ : ℝ := 1 / 4
    let M_J : ℝ := 1 / 4
    let L_h : ℝ := 7 / 3
    let _B_t : ℝ := 2 / 3
    let B_Jt : ℝ := 1 / 2
    (∀ x t,
      HasFDerivAt (fun q : JointState 1 2 × ℝ ↦ c q.1 q.2)
        (((Jp x t).toEuclideanLin.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (Jt x t))) (x, t)) ∧
    (∀ p t, 0 ≤ t → ∀ v : JointState 1 2,
      (1 - ρ) * ‖v‖ ^ 2 ≤ ⟪(1 - Jp p t).toEuclideanLin v, v⟫) ∧
    (∀ p t, 0 ≤ t → ∀ v : JointState 1 2, ‖(Jp p t).toEuclideanLin v‖ ≤ M_J * ‖v‖) ∧
    (∀ p t, 0 ≤ t → ‖Jt p t‖ ≤ B_Jt) ∧
    (∀ p₀ : JointState 1 2, ∃ p_bar : ℝ → JointState 1 2,
      IsTvdCSolution c Jp Jt κ p₀ p_bar ∧
      (∀ q : ℝ → JointState 1 2, IsTvdCSolution c Jp Jt κ p₀ q → Set.EqOn q p_bar (Set.Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), ‖p_bar t - c (p_bar t) t‖ = Real.exp (-κ * t) * ‖p₀ - c p₀ 0‖) ∧
      Tendsto (fun t ↦ ‖p_bar t - c (p_bar t) t‖) atTop (𝓝 0)) ∧
    (∃ ε_star > (0 : ℝ), ∀ p₀ u₀ : JointState 1 2, ∃ C_p ≥ (0 : ℝ), ∃ C_u ≥ (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_star,
        ∃ p u : ℝ → JointState 1 2,
          IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p u ∧
          (∀ p' u' : ℝ → JointState 1 2,
            IsTvdSPSolution c Jp Jt κ ε p₀ u₀ p' u' →
            Set.EqOn p' p (Set.Ici 0) ∧ Set.EqOn u' u (Set.Ici 0)) ∧
          ∀ p_bar : ℝ → JointState 1 2, IsTvdCSolution c Jp Jt κ p₀ p_bar →
            (∀ t ≥ (0 : ℝ), ‖p t - p_bar t‖ ≤ C_p * ε) ∧
            (∀ t ≥ (0 : ℝ),
              ‖u t - tvdCField c Jp Jt κ t (p t)‖ ≤
                ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖ *
                  Real.exp (-((1 - ρ) ^ 2 / (2 * ε)) * t) + C_u * ε) ∧
            (∀ t_b > (0 : ℝ), ∀ t ≥ t_b,
              ‖u t - tvdCField c Jp Jt κ t (p_bar t)‖ ≤
                ((2 * ‖u₀ - tvdCField c Jp Jt κ 0 p₀‖) / ((1 - ρ) ^ 2 * t_b) +
                  C_u + L_h * C_p) * ε)) := by
  have hmain := tvdSP_main_result (c := witnessC) (Jp := witnessJp) (Jt := witnessJt)
    (κ := 1) (ρ := 1 / 4) (M_J := 1 / 4) (L_h := 7 / 3) (B_t := 2 / 3) (B_Jt := 1 / 2)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    witness_c_fderiv witness_Jp_coerc witness_Jp_op witness_Jt_bd
    (fun p ↦ continuousOn_const (c := (witnessJp p 0).toEuclideanLin.toContinuousLinearMap))
    witness_Jp_lip witness_h_fderiv
  exact ⟨witness_c_fderiv, witness_Jp_coerc, witness_Jp_op, witness_Jt_bd, hmain.1, hmain.2⟩

end NonlinearWitness

end Papers.arxiv_2512_02163
