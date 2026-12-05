module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhui Zhang, Patrick Jaillet,
   "Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization",
   arXiv:2506.15387, https://arxiv.org/abs/2506.15387. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15387.AcceleratedPDHGCorollaries
public import Papers.arxiv_2506_15387.DistributedAlgorithm

/-!
# Strongly Convex Distributed Convergence and Good Initialization

Formalization of `Section 4.6` of `arXiv:2506.15387v2`:
* Good initialization via local strongly-convex gradient sliding (`Corollary 4.3`).
* Strongly convex accelerated distributed convergence (`Corollary 4.4`).

## Main declarations

* `Papers.arxiv_2506_15387.good_init_gradientSliding`,
  `Papers.arxiv_2506_15387.good_init_gradientSliding_global`: `Corollary 4.3`.
* `Papers.arxiv_2506_15387.distributed_strongly_convex_convergence_global`,
  `Papers.arxiv_2506_15387.distributed_strongly_convex_convergence_block`:
  `Corollary 4.4`.

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Section 4.6:
* `\label{cor:good_init_CS}` (lines 1288–1301):
  `good_init_gradientSliding`, `good_init_gradientSliding_global`.
* `\label{cor:main1_acc}` (lines 1314–1332):
  `distributed_strongly_convex_convergence_global`, `distributed_strongly_convex_convergence_block`.

## Formalization notes

* In `Corollary 4.4(2)` (`main_v2.tex` lines 1326–1330), `a_s > 0` for all `s` is required for
  both (2a) and (2b) as stated on line 1326, and `ρ_s` uses the repaired `‖K_s‖`-weighted
  distribution `ρ_s = ‖K_s‖ √(D_s^y) / ∑_{s'} ‖K_{s'}‖ √(D_{s'}^y)` (see
  `cor_main1_block_literal_rho_counterexample` in `DistributedAlgorithm.lean`).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_15387

/-! ### 1. Good Initialization via Local GS (`Corollary 4.3`) -/

section Corollary43

variable {S V Ebar : Type*} [Fintype S] [Fintype V] [Nonempty V]
  [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
  [∀ s, FiniteDimensional ℝ (Y s)]

omit [FiniteDimensional ℝ Ebar] in
private lemma local_gs_init_bound {Xbar : Set Ebar} {μ M_f D_x0 ε₀ η₀ : ℝ} {T₀ : ℕ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    {x₀ xInit : V → Ebar} {u_v : V → ℕ → Ebar}
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M_f (f v) (f' v))
    (hμ : 0 < μ) (_hM : 0 ≤ M_f) (hDx0 : 0 < D_x0) (hT0 : 1 ≤ T₀)
    (hx₀ : ∀ v, x₀ v ∈ Xbar)
    (hx₀_diam : ∀ v, ∀ x ∈ Xbar, bregmanDivergence (halfNormSq : Ebar → ℝ) x (x₀ v) ≤ D_x0)
    (hε₀ : 0 < ε₀)
    (hT0_low : 8 * M_f ^ 2 * (Fintype.card V : ℝ) / (ε₀ * μ) ≤ (T₀ : ℝ))
    (hη₀ : η₀ = (ε₀ / 2) / ((Fintype.card V : ℝ) * D_x0))
    (hgs : ∀ v : V,
      IsGradientSlidingSeq Xbar (halfNormSq : Ebar → ℝ) (f' v) {()} (fun _ ↦ η₀)
        (0 : Ebar) (fun _ ↦ x₀ v) (x₀ v) T₀
        (fun t ↦ ((t : ℝ) + 1) * μ / (2 * η₀ * 1) + ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u_v v) (xInit v)) :
    let Xinit : PiLp 2 (fun _ : V ↦ Ebar) := (WithLp.equiv 2 (∀ _ : V, Ebar)).symm xInit
    Xinit ∈ liftedConvexSet (V := V) Xbar ∧
      ∀ X' ∈ liftedConvexSet (V := V) Xbar, liftedObj f Xinit ≤ liftedObj f X' + ε₀ := by
  intro Xinit
  have hη₀_pos : 0 < η₀ := by
    rw [hη₀]
    have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    positivity
  have hxInit_mem : Xinit ∈ liftedConvexSet (V := V) Xbar := fun v ↦ by
    have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T₀, (t : ℝ) :=
      Finset.sum_pos (fun t ht ↦ Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1)
        ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT0⟩⟩
    exact (hgs v).mem_domain (hf v).convexOn.1 (fun t _ ↦ Nat.cast_nonneg t) hlam_pos
  refine ⟨hxInit_mem, fun X' hX' ↦ ?_⟩
  have hterm : ∀ v : V, f v (xInit v) - f v (X' v) ≤ ε₀ / (Fintype.card V : ℝ) := by
    intro v
    have hgs' : IsGradientSlidingSeq Xbar (halfNormSq : Ebar → ℝ) (f' v) ({()} : Finset Unit)
        (fun _ ↦ η₀) (0 : Ebar) (fun _ ↦ x₀ v) (x₀ v) T₀
        (fun t ↦ ((t : ℝ) + 1) * μ / (2 * (∑ _ ∈ ({()} : Finset Unit), η₀) * 1) +
          ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u_v v) (xInit v) := by
      simpa only [Finset.sum_singleton] using hgs v
    have hsc := gradientSliding_bound_stronglyConvex (s := ({()} : Finset Unit)) (hf v) hμ
      (isDistanceGeneratingFun_halfNormSq (hf v).convexOn.1)
      (isBregmanQuadBounded_halfNormSq Xbar)
      (fun _ _ ↦ hη₀_pos.le) (by simp [hη₀_pos]) (hx₀ v) hT0 hgs' (hX' v)
    dsimp only at hsc
    have herr := gradientSliding_stronglyConvex_err_le (μ := μ) (M := M_f) (C := 1) (η := η₀)
      hμ zero_lt_one hη₀_pos hT0
    dsimp only at herr
    have hbd_prev : 0 ≤ bregmanDivergence (halfNormSq : Ebar → ℝ) (X' v) (x₀ v) :=
      (isDistanceGeneratingFun_halfNormSq (hf v).convexOn.1).bregmanDivergence_nonneg
        (hX' v) (hx₀ v)
    have hbd_u : 0 ≤ bregmanDivergence (halfNormSq : Ebar → ℝ) (X' v) (u_v v T₀) :=
      (isDistanceGeneratingFun_halfNormSq (hf v).convexOn.1).bregmanDivergence_nonneg
        (hX' v) ((hgs v).iter_mem (hx₀ v) le_rfl)
    have hbd_xInit : 0 ≤ bregmanDivergence (halfNormSq : Ebar → ℝ) (xInit v) (x₀ v) :=
      (isDistanceGeneratingFun_halfNormSq (hf v).convexOn.1).bregmanDivergence_nonneg
        (hxInit_mem v) (hx₀ v)
    simp only [Finset.sum_singleton, inner_zero_left, zero_add] at hsc
    have h_eta_bd : η₀ * bregmanDivergence (halfNormSq : Ebar → ℝ) (X' v) (x₀ v) ≤
        (ε₀ / 2) / (Fintype.card V : ℝ) := by
      rw [hη₀]
      have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
      calc ((ε₀ / 2) / ((Fintype.card V : ℝ) * D_x0)) *
            bregmanDivergence (halfNormSq : Ebar → ℝ) (X' v) (x₀ v)
          ≤ ((ε₀ / 2) / ((Fintype.card V : ℝ) * D_x0)) * D_x0 :=
            mul_le_mul_of_nonneg_left (hx₀_diam v (X' v) (hX' v)) (by positivity)
        _ = (ε₀ / 2) / (Fintype.card V : ℝ) := by
            have hDx_ne : D_x0 ≠ 0 := hDx0.ne'
            have hm_ne : (Fintype.card V : ℝ) ≠ 0 := hm_pos.ne'
            field_simp
    have h_err_bd : 4 * 1 * M_f ^ 2 / (μ * ((T₀ : ℝ) + 1)) ≤
        (ε₀ / 2) / (Fintype.card V : ℝ) := by
      have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
      have hT_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.2 (by omega)
      have hT1_pos : (0 : ℝ) < (T₀ : ℝ) + 1 := by linarith
      have h1 : 8 * M_f ^ 2 * (Fintype.card V : ℝ) ≤ (T₀ : ℝ) * (ε₀ * μ) := by
        rwa [div_le_iff₀ (by positivity)] at hT0_low
      have h2 : 8 * M_f ^ 2 * (Fintype.card V : ℝ) ≤ ((T₀ : ℝ) + 1) * (ε₀ * μ) := by
        nlinarith [mul_pos hε₀ hμ]
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      linarith
    have hpos_coef :
        0 ≤ (μ / 1 + η₀) * bregmanDivergence (halfNormSq : Ebar → ℝ) (X' v) (u_v v T₀) :=
      mul_nonneg (by positivity) hbd_u
    have hpos_init : 0 ≤ η₀ * bregmanDivergence (halfNormSq : Ebar → ℝ) (xInit v) (x₀ v) :=
      mul_nonneg hη₀_pos.le hbd_xInit
    have hhalf : ε₀ / 2 / (Fintype.card V : ℝ) + ε₀ / 2 / (Fintype.card V : ℝ) =
        ε₀ / (Fintype.card V : ℝ) := by ring
    linarith [hsc, herr, h_eta_bd, h_err_bd, hpos_coef, hpos_init, hhalf]
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hterm v
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hm_ne : ((Fintype.card V : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  rw [mul_div_cancel₀ _ hm_ne] at hsum
  change liftedObj f Xinit - liftedObj f X' ≤ ε₀ at hsum
  linarith

/-- **Corollary 4.3 (`\label{cor:good_init_CS}`, `main_v2.tex` lines 1288–1301, block
`{(a_s, K_s)}`-similar case)**:
running `T₀ ≥ 8 M_f^2 m / (ε₀ μ)` (`ε₀ = aTilde^2 / μ`, `aTilde = (∑ s, a_s^2)^{1/2} > 0`) local
steps of strongly-convex GS (`C = 1`, `w_x = \frac{1}{2}\|x\|^2`, `η₀ = (ε₀/2)/(m D_{x,0})`)
produces `X^{init} = (x_v^{init})_{v ∈ V} ∈ 𝒳` satisfying
`D(X^*, X^{init}) = \frac{1}{2} \|X^* - X^{init}\|^2 ≤ 4 aTilde^2 / μ^2`. -/
theorem good_init_gradientSliding {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {μ M_f D_x0 η₀ : ℝ} {T₀ : ℕ} {a : S → ℝ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    {Xstar : PiLp 2 (fun _ : V ↦ Ebar)} {x₀ xInit : V → Ebar} {u_v : V → ℕ → Ebar}
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M_f (f v) (f' v))
    (hμ : 0 < μ) (hM : 0 ≤ M_f) (hDx0 : 0 < D_x0) (hT0 : 1 ≤ T₀)
    (hK : HasConsensusKernel (blockDiagOp K))
    (hsim : IsBlockFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f a K)
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hx₀ : ∀ v, x₀ v ∈ Xbar)
    (hx₀_diam : ∀ v, ∀ x ∈ Xbar, bregmanDivergence (halfNormSq : Ebar → ℝ) x (x₀ v) ≤ D_x0)
    (ha_pos : 0 < Real.sqrt (∑ s : S, a s ^ 2))
    (hT0_low : 8 * M_f ^ 2 * (Fintype.card V : ℝ) / ((∑ s : S, a s ^ 2) / μ * μ) ≤ (T₀ : ℝ))
    (hη₀ : η₀ = ((∑ s : S, a s ^ 2) / μ / 2) / ((Fintype.card V : ℝ) * D_x0))
    (hgs : ∀ v : V,
      IsGradientSlidingSeq Xbar (halfNormSq : Ebar → ℝ) (f' v) {()} (fun _ ↦ η₀)
        (0 : Ebar) (fun _ ↦ x₀ v) (x₀ v) T₀
        (fun t ↦ ((t : ℝ) + 1) * μ / (2 * η₀ * 1) + ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u_v v) (xInit v)) :
    let aTilde := Real.sqrt (∑ s : S, a s ^ 2)
    let Xinit : PiLp 2 (fun _ : V ↦ Ebar) := (WithLp.equiv 2 (∀ _ : V, Ebar)).symm xInit
    Xinit ∈ liftedConvexSet (V := V) Xbar ∧
      bregmanDivergence (piSumPotential (fun _ : V ↦ halfNormSq)) Xstar Xinit ≤
        4 * aTilde ^ 2 / μ ^ 2 := by
  intro aTilde Xinit
  set ε₀ : ℝ := aTilde ^ 2 / μ
  have hε₀_pos : 0 < ε₀ := div_pos (sq_pos_of_pos ha_pos) hμ
  have ha_sq : aTilde ^ 2 = ∑ s : S, a s ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg (a s))
  have hT0' : 8 * M_f ^ 2 * (Fintype.card V : ℝ) / (ε₀ * μ) ≤ (T₀ : ℝ) := by
    rwa [show ε₀ = (∑ s : S, a s ^ 2) / μ by rw [← ha_sq]]
  have hη₀' : η₀ = (ε₀ / 2) / ((Fintype.card V : ℝ) * D_x0) := by
    rwa [show ε₀ = (∑ s : S, a s ^ 2) / μ by rw [← ha_sq]]
  obtain ⟨hXinit_mem, hsubopt⟩ := local_gs_init_bound hf hμ hM hDx0 hT0 hx₀ hx₀_diam hε₀_pos
    hT0' hη₀' hgs
  have hnorm_init : ‖Xinit - Xstar‖ ≤ aTilde / μ + Real.sqrt ((aTilde / μ) ^ 2 + 2 * ε₀ / μ) :=
    good_init_norm_sub_le hXbar hμ hf hK hsim hXstar_mem hXstar_ker hXstar_min hXinit_mem
      hε₀_pos.le (hsubopt Xstar hXstar_mem)
  have hrad : (aTilde / μ) ^ 2 + 2 * ε₀ / μ = 3 * (aTilde / μ) ^ 2 := by
    dsimp only [ε₀]; ring
  have hsqrt_rad : Real.sqrt ((aTilde / μ) ^ 2 + 2 * ε₀ / μ) = Real.sqrt 3 * (aTilde / μ) := by
    rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hle_two_sqrt : (1 + Real.sqrt 3) * (aTilde / μ) ≤ 2 * Real.sqrt 2 * (aTilde / μ) := by
    have hs_num : 1 + Real.sqrt 3 ≤ 2 * Real.sqrt 2 := by
      have hsq : (1 + Real.sqrt 3) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs3_le : Real.sqrt 3 ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith
      nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
    exact mul_le_mul_of_nonneg_right hs_num (by positivity)
  have hnorm_le : ‖Xstar - Xinit‖ ≤ 2 * Real.sqrt 2 * (aTilde / μ) := by
    rw [norm_sub_rev]
    rw [hsqrt_rad] at hnorm_init
    linarith
  have hbreg_eq : bregmanDivergence (piSumPotential (fun _ : V ↦ halfNormSq)) Xstar Xinit =
      (1 / 2 : ℝ) * ‖Xstar - Xinit‖ ^ 2 := by
    rw [bregmanDivergence_piSumPotential (fun v ↦ differentiable_halfNormSq _)]
    simp_rw [bregmanDivergence_halfNormSq, ← Finset.mul_sum]
    congr 1
    simpa only [PiLp.sub_apply] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : V ↦ Ebar) (Xstar - Xinit)).symm
  refine ⟨hXinit_mem, ?_⟩
  rw [hbreg_eq]
  have hsq : ‖Xstar - Xinit‖ ^ 2 ≤ (2 * Real.sqrt 2 * (aTilde / μ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : (2 * Real.sqrt 2 * (aTilde / μ)) ^ 2 = 8 * aTilde ^ 2 / μ ^ 2 := by
    have hμ_ne : μ ≠ 0 := hμ.ne'
    calc (2 * Real.sqrt 2 * (aTilde / μ)) ^ 2 = 4 * Real.sqrt 2 ^ 2 * aTilde ^ 2 / μ ^ 2 := by ring
      _ = 4 * 2 * aTilde ^ 2 / μ ^ 2 := by rw [hs2]
      _ = 8 * aTilde ^ 2 / μ ^ 2 := by ring
  calc (1 / 2 : ℝ) * ‖Xstar - Xinit‖ ^ 2
      ≤ (1 / 2 : ℝ) * (8 * aTilde ^ 2 / μ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsq.trans_eq h8) (by norm_num)
    _ = 4 * aTilde ^ 2 / μ ^ 2 := by ring

/-- **Corollary 4.3 (`\label{cor:good_init_CS}`, `main_v2.tex` lines 1288–1301, global
`\widehat{a}_1`-similar case)**:
running `T₀ ≥ 8 M_f^2 m / (\widehat{a}_1^2)` local steps of strongly-convex GS gives
`D(X^*, X^{init}) ≤ 4 \widehat{a}_1^2 / \mu^2`. -/
theorem good_init_gradientSliding_global {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {μ M_f D_x0 η₀ aHat1 : ℝ} {T₀ : ℕ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    {Xstar : PiLp 2 (fun _ : V ↦ Ebar)} {x₀ xInit : V → Ebar} {u_v : V → ℕ → Ebar}
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M_f (f v) (f' v))
    (hμ : 0 < μ) (hM : 0 ≤ M_f) (hDx0 : 0 < D_x0) (hT0 : 1 ≤ T₀)
    (hK : HasConsensusKernel (blockDiagOp K))
    (hsim : IsGlobalFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f aHat1 K)
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hx₀ : ∀ v, x₀ v ∈ Xbar)
    (hx₀_diam : ∀ v, ∀ x ∈ Xbar, bregmanDivergence (halfNormSq : Ebar → ℝ) x (x₀ v) ≤ D_x0)
    (ha_pos : 0 < aHat1)
    (hT0_low : 8 * M_f ^ 2 * (Fintype.card V : ℝ) / (aHat1 ^ 2 / μ * μ) ≤ (T₀ : ℝ))
    (hη₀ : η₀ = (aHat1 ^ 2 / μ / 2) / ((Fintype.card V : ℝ) * D_x0))
    (hgs : ∀ v : V,
      IsGradientSlidingSeq Xbar (halfNormSq : Ebar → ℝ) (f' v) {()} (fun _ ↦ η₀)
        (0 : Ebar) (fun _ ↦ x₀ v) (x₀ v) T₀
        (fun t ↦ ((t : ℝ) + 1) * μ / (2 * η₀ * 1) + ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u_v v) (xInit v)) :
    let Xinit : PiLp 2 (fun _ : V ↦ Ebar) := (WithLp.equiv 2 (∀ _ : V, Ebar)).symm xInit
    Xinit ∈ liftedConvexSet (V := V) Xbar ∧
      bregmanDivergence (piSumPotential (fun _ : V ↦ halfNormSq)) Xstar Xinit ≤
        4 * aHat1 ^ 2 / μ ^ 2 := by
  intro Xinit
  set ε₀ : ℝ := aHat1 ^ 2 / μ
  have hε₀_pos : 0 < ε₀ := div_pos (sq_pos_of_pos ha_pos) hμ
  obtain ⟨hXinit_mem, hsubopt⟩ := local_gs_init_bound hf hμ hM hDx0 hT0 hx₀ hx₀_diam hε₀_pos
    hT0_low hη₀ hgs
  have hnorm_init : ‖Xinit - Xstar‖ ≤ aHat1 / μ + Real.sqrt ((aHat1 / μ) ^ 2 + 2 * ε₀ / μ) :=
    good_init_norm_sub_le_global hXbar hμ hf hK hsim hXstar_mem hXstar_ker hXstar_min hXinit_mem
      hε₀_pos.le (hsubopt Xstar hXstar_mem)
  have hrad : (aHat1 / μ) ^ 2 + 2 * ε₀ / μ = 3 * (aHat1 / μ) ^ 2 := by
    dsimp only [ε₀]; ring
  have hsqrt_rad : Real.sqrt ((aHat1 / μ) ^ 2 + 2 * ε₀ / μ) = Real.sqrt 3 * (aHat1 / μ) := by
    rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hle_two_sqrt : (1 + Real.sqrt 3) * (aHat1 / μ) ≤ 2 * Real.sqrt 2 * (aHat1 / μ) := by
    have hs_num : 1 + Real.sqrt 3 ≤ 2 * Real.sqrt 2 := by
      have hsq : (1 + Real.sqrt 3) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs3_le : Real.sqrt 3 ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith
      nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
    exact mul_le_mul_of_nonneg_right hs_num (by positivity)
  have hnorm_le : ‖Xstar - Xinit‖ ≤ 2 * Real.sqrt 2 * (aHat1 / μ) := by
    rw [norm_sub_rev]
    rw [hsqrt_rad] at hnorm_init
    linarith
  have hbreg_eq : bregmanDivergence (piSumPotential (fun _ : V ↦ halfNormSq)) Xstar Xinit =
      (1 / 2 : ℝ) * ‖Xstar - Xinit‖ ^ 2 := by
    rw [bregmanDivergence_piSumPotential (fun v ↦ differentiable_halfNormSq _)]
    simp_rw [bregmanDivergence_halfNormSq, ← Finset.mul_sum]
    congr 1
    simpa only [PiLp.sub_apply] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : V ↦ Ebar) (Xstar - Xinit)).symm
  refine ⟨hXinit_mem, ?_⟩
  rw [hbreg_eq]
  have hsq : ‖Xstar - Xinit‖ ^ 2 ≤ (2 * Real.sqrt 2 * (aHat1 / μ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : (2 * Real.sqrt 2 * (aHat1 / μ)) ^ 2 = 8 * aHat1 ^ 2 / μ ^ 2 := by
    have hμ_ne : μ ≠ 0 := hμ.ne'
    calc (2 * Real.sqrt 2 * (aHat1 / μ)) ^ 2 = 4 * Real.sqrt 2 ^ 2 * aHat1 ^ 2 / μ ^ 2 := by ring
      _ = 4 * 2 * aHat1 ^ 2 / μ ^ 2 := by rw [hs2]
      _ = 8 * aHat1 ^ 2 / μ ^ 2 := by ring
  calc (1 / 2 : ℝ) * ‖Xstar - Xinit‖ ^ 2
      ≤ (1 / 2 : ℝ) * (8 * aHat1 ^ 2 / μ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsq.trans_eq h8) (by norm_num)
    _ = 4 * aHat1 ^ 2 / μ ^ 2 := by ring

end Corollary43

/-! ### 2. Strongly Convex Distributed Convergence (`Corollary 4.4`) -/

section Corollary44

variable {S V Ebar : Type*} [Fintype S] [Fintype V] [Nonempty S] [Nonempty V]
  [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
  [∀ s, FiniteDimensional ℝ (Y s)]

omit [Nonempty S] [Nonempty V] [FiniteDimensional ℝ Ebar] in
private lemma isBregmanQuadBounded_piSum_halfNormSq_on (Xbar : Set Ebar) :
    IsBregmanQuadBounded (liftedConvexSet (V := V) Xbar)
      (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) 1
      (piSumPotential (fun _ : V ↦ (halfNormSq : Ebar → ℝ))) := by
  refine ⟨zero_lt_one, fun X _ Z _ ↦ ?_⟩
  rw [bregmanDivergence_piSumPotential (fun v ↦ differentiable_halfNormSq (Z v))]
  simp_rw [bregmanDivergence_halfNormSq, ← Finset.mul_sum]
  have hnorm : ∑ v : V, ‖X v - Z v‖ ^ 2 =
      (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar)) (X - Z)) ^ 2 := by
    rw [coe_normSeminorm, PiLp.norm_sq_eq_of_L2]; simp
  rw [hnorm]

omit [Nonempty S] [FiniteDimensional ℝ Ebar] in
private lemma exists_sub_consensusProj_ne_zero_of_nontrivial [Nontrivial Ebar]
    (hcard : 2 ≤ Fintype.card V) :
    ∃ Z : PiLp 2 (fun _ : V ↦ Ebar),
      (1 - consensusProj (V := V) (Ebar := Ebar)) Z ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := exists_ne (0 : Ebar)
  have hlt : 1 < Fintype.card V := by omega
  obtain ⟨v₀, v₁, hne⟩ := Fintype.one_lt_card_iff.1 hlt
  let Z : PiLp 2 (fun _ : V ↦ Ebar) :=
    (WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ if v = v₀ then e else 0)
  refine ⟨Z, fun h0 ↦ he ?_⟩
  have hconst := (sub_consensusProj_eq_zero_iff Z).1 h0 v₀ v₁
  simpa [Z, hne.symm] using hconst

private lemma sqrt_acc_rate_bound {N : ℕ} {μ ε rBar r2Bar r3Bar A₁ A₀ D_X S_κ : ℝ}
    (hN : 1 ≤ N) (hμ : 0 < μ) (hε : 0 < ε) (hrBar : 0 < rBar)
    (hr3 : 0 ≤ r3Bar) (_hr2 : 0 ≤ r2Bar) (hA₁ : 0 ≤ A₁) (hA₀ : 0 ≤ A₀)
    (hDX : D_X ≤ 4 * A₁ ^ 2 / μ ^ 2) (hSκ : S_κ = A₀ / Real.sqrt 2)
    (hN_low : 2 * rBar *
        (Real.sqrt (r3Bar / rBar ^ 3 + 7 * (r2Bar / rBar ^ 2) ^ 2) * A₁ + A₀) /
        Real.sqrt (μ * ε) ≤ (N : ℝ)) :
    (2 / ((N : ℝ) * ((N : ℝ) + 1))) *
        ((μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1)) * D_X +
          (4 * 1 * rBar ^ 2 / μ) * S_κ ^ 2) ≤ ε := by
  set Rfac : ℝ := r3Bar / rBar ^ 3 + 7 * (r2Bar / rBar ^ 2) ^ 2
  have hRfac_nn : 0 ≤ Rfac := by dsimp only [Rfac]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN_lt : (N : ℝ) ^ 2 ≤ (N : ℝ) * ((N : ℝ) + 1) := by nlinarith
  have hA_nn : 0 ≤ Real.sqrt Rfac * A₁ + A₀ := by positivity
  have h_mu_eps : 0 < Real.sqrt (μ * ε) := Real.sqrt_pos.2 (mul_pos hμ hε)
  have hN_mul : 2 * rBar * (Real.sqrt Rfac * A₁ + A₀) ≤ (N : ℝ) * Real.sqrt (μ * ε) := by
    rwa [div_le_iff₀ h_mu_eps] at hN_low
  have hN_sq : 4 * rBar ^ 2 * (Real.sqrt Rfac * A₁ + A₀) ^ 2 ≤ (N : ℝ) ^ 2 * (μ * ε) := by
    have hsq := pow_le_pow_left₀ (by positivity) hN_mul 2
    have h4 : (2 * rBar * (Real.sqrt Rfac * A₁ + A₀)) ^ 2 =
        4 * rBar ^ 2 * (Real.sqrt Rfac * A₁ + A₀) ^ 2 := by ring
    have hrhs : ((N : ℝ) * Real.sqrt (μ * ε)) ^ 2 = (N : ℝ) ^ 2 * (μ * ε) := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hμ hε).le]
    linarith [hsq, h4, hrhs]
  have h_sum_sq : Rfac * A₁ ^ 2 + A₀ ^ 2 ≤ (Real.sqrt Rfac * A₁ + A₀) ^ 2 := by
    have h1 : (Real.sqrt Rfac * A₁ + A₀) ^ 2 =
        Real.sqrt Rfac ^ 2 * A₁ ^ 2 + A₀ ^ 2 + 2 * (Real.sqrt Rfac * A₁) * A₀ := by ring
    rw [h1, Real.sq_sqrt hRfac_nn]
    have h2 : 0 ≤ 2 * (Real.sqrt Rfac * A₁) * A₀ := by positivity
    linarith
  have hinner_term1 :
      (μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1)) * D_X ≤
        2 * rBar ^ 2 * (Rfac * A₁ ^ 2) / μ := by
    have h_eq1 : μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1) * (4 * A₁ ^ 2 / μ ^ 2) =
        2 * rBar ^ 2 * (Rfac * A₁ ^ 2) / μ := by
      have hrBar_ne : rBar ≠ 0 := hrBar.ne'
      have hμ_ne : μ ≠ 0 := hμ.ne'
      dsimp only [Rfac]; field_simp; ring
    have hc_nn : 0 ≤ μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1) := by positivity
    exact (mul_le_mul_of_nonneg_left hDX hc_nn).trans_eq h_eq1
  have hinner_term2 : (4 * 1 * rBar ^ 2 / μ) * S_κ ^ 2 = 2 * rBar ^ 2 * A₀ ^ 2 / μ := by
    rw [hSκ, div_pow, Real.sq_sqrt (by norm_num)]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp; ring
  have hinner_total :
      (μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1)) * D_X +
        (4 * 1 * rBar ^ 2 / μ) * S_κ ^ 2 ≤
      2 * rBar ^ 2 * (Real.sqrt Rfac * A₁ + A₀) ^ 2 / μ := by
    calc (μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1)) * D_X +
          (4 * 1 * rBar ^ 2 / μ) * S_κ ^ 2
        ≤ 2 * rBar ^ 2 * (Rfac * A₁ ^ 2) / μ + 2 * rBar ^ 2 * A₀ ^ 2 / μ := by linarith
      _ = 2 * rBar ^ 2 * (Rfac * A₁ ^ 2 + A₀ ^ 2) / μ := by ring
      _ ≤ 2 * rBar ^ 2 * (Real.sqrt Rfac * A₁ + A₀) ^ 2 / μ := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_sum_sq (by positivity)) hμ.le
  have hnum_le :
      2 * ((μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1)) * D_X +
        (4 * 1 * rBar ^ 2 / μ) * S_κ ^ 2) ≤ ε * ((N : ℝ) * ((N : ℝ) + 1)) := by
    calc 2 * ((μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1)) * D_X +
          (4 * 1 * rBar ^ 2 / μ) * S_κ ^ 2)
        ≤ 2 * (2 * rBar ^ 2 * (Real.sqrt Rfac * A₁ + A₀) ^ 2 / μ) := by linarith
      _ = (4 * rBar ^ 2 * (Real.sqrt Rfac * A₁ + A₀) ^ 2) / μ := by ring
      _ ≤ ((N : ℝ) ^ 2 * (μ * ε)) / μ := div_le_div_of_nonneg_right hN_sq hμ.le
      _ = ε * (N : ℝ) ^ 2 := by have hμ_ne : μ ≠ 0 := hμ.ne'; field_simp
      _ ≤ ε * ((N : ℝ) * ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hN_lt hε.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact hnum_le

/-- **Corollary 4.4, part (1) (`\label{cor:main1_acc}`, `main_v2.tex` lines 1314–1325, global
`\widehat{a}_1`-similar case)**:
combining `Corollary 3.5` with `Corollary 4.3`
for Euclidean `l_2` norms (`C = 1`, `w_x = \frac{1}{2}\|x\|^2`, `w_{y_s} = \frac{1}{2}\|y_s\|^2`,
`y_s^{init} = 0`, `D^X = 4 \widehat{a}_1^2 / \mu^2`, `\rho_s = \|K_s\| / \sum_{s'} \|K_{s'}\|`)
and `N \ge \frac{2 \overline{r} A}{\sqrt{\mu \epsilon}}` where
`A = \sqrt{\overline{r^3}/\overline{r}^3 + 7(\overline{r^2}/\overline{r}^2)^2} \widehat{a}_1 + A_0`:
* **(1a)** `X^{erg}` is an `(\epsilon, \epsilon / \xi)`-solution;
* **(1b)** `\Pi X^{erg}` is an `(\epsilon(1 + 1/\xi), 0)`-solution. -/
theorem distributed_strongly_convex_convergence_global [Nontrivial Ebar]
    (hcardV : 2 ≤ Fintype.card V)
    {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {μ M_f D_x0 η₀ aHat1 ε ξ lam : ℝ} {N T T₀ : ℕ} {r N_s : S → ℕ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    {Xstar : PiLp 2 (fun _ : V ↦ Ebar)} {x₀ xInit : V → Ebar} {u₀ : V → ℕ → Ebar}
    {u_gs : ℕ → ℕ → PiLp 2 (fun _ : V ↦ Ebar)}
    {X Xhat : ℤ → PiLp 2 (fun _ : V ↦ Ebar)} {y : ∀ s, ℤ → Y s}
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M_f (f v) (f' v))
    (hμ : 0 < μ) (hM_pos : 0 < M_f) (hDx0 : 0 < D_x0)
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hT0 : 1 ≤ T₀)
    (hK : HasConsensusKernel (blockDiagOp K))
    (hsim : IsGlobalFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f aHat1 K)
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hx₀ : ∀ v, x₀ v ∈ Xbar)
    (hx₀_diam : ∀ v, ∀ x ∈ Xbar, bregmanDivergence (halfNormSq : Ebar → ℝ) x (x₀ v) ≤ D_x0)
    (ha_pos : 0 < aHat1)
    (hT0_low : 8 * M_f ^ 2 * (Fintype.card V : ℝ) / (aHat1 ^ 2 / μ * μ) ≤ (T₀ : ℝ))
    (hη₀ : η₀ = (aHat1 ^ 2 / μ / 2) / ((Fintype.card V : ℝ) * D_x0))
    (hgs₀ : ∀ v : V,
      IsGradientSlidingSeq Xbar (halfNormSq : Ebar → ℝ) (f' v) {()} (fun _ ↦ η₀)
        (0 : Ebar) (fun _ ↦ x₀ v) (x₀ v) T₀
        (fun t ↦ ((t : ℝ) + 1) * μ / (2 * η₀ * 1) + ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u₀ v) (xInit v))
    (hε : 0 < ε) (hξ : 0 < ξ) (hlam : 0 ≤ lam)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hK_pos : ∀ s, 0 < ‖K s‖)
    (hT_low :
      let ρ : S → ℝ := fun s ↦ ‖K s‖ / ∑ s' : S, ‖K s'‖
      let rBar : ℝ := weightedRateMoment r ρ 1
      let r2Bar : ℝ := weightedRateMoment r ρ 2
      let D_X : ℝ := 4 * aHat1 ^ 2 / μ ^ 2
      let M := Real.sqrt (Fintype.card V) * M_f
      let D_1 : ℝ := μ ^ 2 * (r2Bar / rBar) ^ 2 / (2 * M ^ 2 * 1 ^ 2) * D_X
      max (5 / Real.sqrt D_1) (64 * rBar / D_1) ≤ (T : ℝ) / (N : ℝ))
    (hinitX : ∀ k' : ℤ, k' < 0 →
      X k' = (WithLp.equiv 2 (∀ _ : V, Ebar)).symm xInit ∧
      Xhat k' = (WithLp.equiv 2 (∀ _ : V, Ebar)).symm xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = (0 : Y s))
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let ρ : S → ℝ := fun s' ↦ ‖K s'‖ / ∑ s'' : S, ‖K s''‖
      let τ_s : ℝ := ‖K s‖ ^ 2 / ρ s * (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * 1 / μ)
      let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
      let g_s : Y s := -(Θ_s⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s))
      let Rstar_s := TauCeti.fenchelConjugate (innerₗ (Y s))
        (scaledDualNormEReal (normSeminorm ℝ (Y s)) lam)
      y s (i_s : ℤ) ∈ erealEffDom Rstar_s ∧
        ∀ y_s ∈ erealEffDom Rstar_s,
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar_s (y s (i_s : ℤ))).toReal +
            (τ_s / Θ_s) * bregmanDivergence halfNormSq (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar_s y_s).toReal +
            (τ_s / Θ_s) * bregmanDivergence halfNormSq y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      let ρ : S → ℝ := fun s' ↦ ‖K s'‖ / ∑ s'' : S, ‖K s''‖
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq (liftedConvexSet (V := V) Xbar)
          (piSumPotential (fun _ : V ↦ halfNormSq)) (liftedSubgrad f') Finset.univ
          (accEtaBlock r ρ μ 1 k) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ ((t : ℝ) + 1) * μ / (2 * accEta r ρ μ 1 k * 1) + ((t : ℝ) - 1) / 2)
          (fun t ↦ (t : ℝ)) (u_gs k) (Xhat (k : ℤ))) :
    let pE := normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))
    let σ_K := minNonzeroSingularVal pE (normSeminorm ℝ (PiLp 2 Y)) (blockDiagOp K)
    let ρ : S → ℝ := fun s ↦ ‖K s‖ / ∑ s' : S, ‖K s'‖
    let rBar : ℝ := weightedRateMoment r ρ 1
    let r2Bar : ℝ := weightedRateMoment r ρ 2
    let r3Bar : ℝ := weightedRateMoment r ρ 3
    let rFac : ℝ := Real.sqrt (r3Bar / rBar ^ 3 + 7 * (r2Bar / rBar ^ 2) ^ 2)
    let xErg := (ergodicOutput N r (accTheta r ρ) Xhat y).1
    (lam = (ξ + aHat1) / σ_K →
      2 * rBar * (rFac * aHat1 + (∑ s : S, ‖K s‖) / σ_K * (ξ + aHat1)) /
        Real.sqrt (μ * ε) ≤ (N : ℝ) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        ε (ε / ξ) xErg) ∧
    (lam = (1 + ξ) * aHat1 / σ_K →
      2 * rBar * (rFac * aHat1 + (1 + ξ) * (∑ s : S, ‖K s‖) * aHat1 / σ_K) /
        Real.sqrt (μ * ε) ≤ (N : ℝ) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        (ε * (1 + 1 / ξ)) 0 (consensusProj (V := V) (Ebar := Ebar) xErg)) := by
  intro pE σ_K ρ rBar r2Bar r3Bar rFac xErg
  have h1_ne := exists_sub_consensusProj_ne_zero_of_nontrivial (Ebar := Ebar) hcardV
  let wX := piSumPotential (fun _ : V ↦ (halfNormSq : Ebar → ℝ))
  let R : ∀ s, Y s → EReal := fun s ↦ scaledDualNormEReal (normSeminorm ℝ (Y s)) lam
  let Rstar : ∀ s, Y s → EReal := fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)
  let Xinit : PiLp 2 (fun _ : V ↦ Ebar) := (WithLp.equiv 2 (∀ _ : V, Ebar)).symm xInit
  let D_X : ℝ := 4 * aHat1 ^ 2 / μ ^ 2
  let D_y : S → ℝ := fun _ ↦ (1 / 2 : ℝ) * lam ^ 2
  have hpE : IsDefiniteSeminorm pE := isDefiniteSeminorm_normSeminorm
  have hpF : ∀ s, IsDefiniteSeminorm (normSeminorm ℝ (Y s)) :=
    fun _ ↦ isDefiniteSeminorm_normSeminorm
  have hpF_all : IsDefiniteSeminorm (normSeminorm ℝ (PiLp 2 Y)) :=
    isDefiniteSeminorm_normSeminorm
  have hwX : IsDistanceGeneratingFun (liftedConvexSet (V := V) Xbar) pE 1 wX := by
    change IsDistanceGeneratingFun {X : PiLp 2 (fun _ : V ↦ Ebar) | ∀ v, X v ∈ Xbar}
      (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) 1 (piSumPotential (fun _ : V ↦ halfNormSq))
    exact isDistanceGeneratingFun_piSumPotential fun _ ↦ isDistanceGeneratingFun_halfNormSq hXbar
  have hwX_up : IsBregmanQuadBounded (liftedConvexSet (V := V) Xbar) pE 1 wX :=
    isBregmanQuadBounded_piSum_halfNormSq_on Xbar
  have hF := isSubgradBregmanBounded_liftedObj hf
  have hR : ∀ s, IsProperConvexLsc (R s) :=
    fun s ↦ isProperConvexLsc_scaledDualNormEReal (hpF s) hlam
  have hR0 : ∀ s, R s 0 = 0 := fun s ↦ by
    simp [R, scaledDualNormEReal_apply, innerDualNorm_zero]
  have hRstar : ∀ s, IsProperConvexLsc (Rstar s) := fun s ↦ (hR s).fenchelConjugate
  have hRstar_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal) := by
    intro s
    have hcongr : Set.EqOn (fun _ ↦ (0 : ℝ)) (fun u ↦ (Rstar s u).toReal)
        (erealEffDom (Rstar s)) := by
      intro u hu
      rw [erealEffDom_fenchelConjugate_scaledDualNormEReal (hpF s) hlam] at hu
      dsimp only [Rstar, R]
      rw [fenchelConjugate_scaledDualNormEReal (hpF s) hlam]
      split_ifs with hnot
      · simp
      · exact False.elim (hnot hu)
    exact (convexOn_const (0 : ℝ) (convex_erealEffDom (hRstar s).2.1 (hRstar s).1.2)).congr hcongr
  have hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s))
      (normSeminorm ℝ (Y s)) 1 (halfNormSq : Y s → ℝ) := fun s ↦
    isDistanceGeneratingFun_halfNormSq (convex_erealEffDom (hRstar s).2.1 (hRstar s).1.2)
  have hyInit : ∀ s, (0 : Y s) ∈ erealEffDom (Rstar s) := fun s ↦ by
    rw [erealEffDom_fenchelConjugate_scaledDualNormEReal (hpF s) hlam]; simp [hlam]
  have ⟨hxInit, hDX⟩ := good_init_gradientSliding_global hXbar hf hμ hM_pos.le hDx0 hT0 hK hsim
    hXstar_mem hXstar_ker hXstar_min hx₀ hx₀_diam ha_pos hT0_low hη₀ hgs₀
  have hDX_pos : 0 < D_X := by dsimp only [D_X]; positivity
  have hS_K_pos : 0 < ∑ s' : S, ‖K s'‖ :=
    Finset.sum_pos (fun s _ ↦ hK_pos s) Finset.univ_nonempty
  have hρ_pos : ∀ s, 0 < ρ s := fun s ↦ div_pos (hK_pos s) hS_K_pos
  have hρ_sum : ∑ s : S, ρ s = 1 := by
    dsimp only [ρ]; rw [← Finset.sum_div, div_self hS_K_pos.ne']
  have hr_ge1 : ∀ s, 1 ≤ r s := fun s ↦ (hrNs s).1
  have hrBar_pos : 0 < rBar := by
    linarith [weightedRateMoment_one_ge_one hr_ge1 (fun s ↦ (hρ_pos s).le) hρ_sum]
  have hr2Bar_nn : 0 ≤ r2Bar :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (hρ_pos s).le
  have hr3Bar_nn : 0 ≤ r3Bar :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (hρ_pos s).le
  have hDy_nn : ∀ s, 0 ≤ D_y s := fun _ ↦ by dsimp only [D_y]; positivity
  have hDy : ∀ s, ∀ y_s ∈ erealEffDom (Rstar s),
      bregmanDivergence (halfNormSq : Y s → ℝ) y_s 0 ≤ D_y s :=
    fun s y_s hy_s ↦ sup_bregmanDivergence_halfNormSq_scaledDualNorm hlam hy_s
  have hM_lifted_pos : 0 < Real.sqrt (Fintype.card V) * M_f := by positivity
  have hgap_of_bound : ∀ {A₀ : ℝ}, 0 < lam →
      (∑ s' : S, ‖K s'‖) * lam = A₀ →
      2 * rBar * (rFac * aHat1 + A₀) / Real.sqrt (μ * ε) ≤ (N : ℝ) →
      (⨆ Y' : {Y' : PiLp 2 Y // ∀ s, Y' s ∈ erealEffDom (Rstar s)},
        (realDualityGap (liftedObj f) K Rstar
          (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal) ∧
        xErg ∈ liftedConvexSet (V := V) Xbar ∧
        ∀ s, (ergodicOutput N r (accTheta r ρ) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
    intro A₀ hlam_p hA_eq hN_low
    have hsqrt_dy : Real.sqrt ((1 / 2 : ℝ) * lam ^ 2) = lam / Real.sqrt 2 := by
      rw [show (1 / 2 : ℝ) * lam ^ 2 = (lam / Real.sqrt 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring]
      exact Real.sqrt_sq (by positivity)
    have hS_eq :
        (∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') * Real.sqrt (D_y s')) =
          A₀ / Real.sqrt 2 := by
      dsimp only [pE, D_y]
      simp_rw [dualAdjointOpNorm_normSeminorm, hsqrt_dy, ← Finset.sum_mul, ← mul_div_assoc, hA_eq]
    have hρ_eq : ∀ s,
        let S_κ := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')
        ρ s = dualAdjointOpNorm pE (normSeminorm ℝ (Y s)) (K s) * Real.sqrt (D_y s) / S_κ := by
      intro s
      dsimp only
      rw [hS_eq]
      dsimp only [pE, D_y, ρ]
      rw [dualAdjointOpNorm_normSeminorm, hsqrt_dy,
        show A₀ / Real.sqrt 2 = (∑ s' : S, ‖K s'‖) * lam / Real.sqrt 2 by rw [hA_eq],
        mul_div_assoc', ← mul_div_mul_right _ _ (by positivity : lam / Real.sqrt 2 ≠ 0)]
      ring
    have hdual' : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
        let τ_s : ℝ := dualAdjointOpNorm pE (normSeminorm ℝ (Y s)) (K s) ^ 2 / ρ s *
          (4 * (r s : ℝ) * rBar * 1 / μ)
        let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
        let g_s : Y s := -(Θ_s⁻¹ •
          K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s))
        y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
          ∀ y_s ∈ erealEffDom (Rstar s),
            ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
              (τ_s / Θ_s) * bregmanDivergence (halfNormSq : Y s → ℝ) (y s (i_s : ℤ))
                (y s ((i_s : ℤ) - 1)) ≤
            ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
              (τ_s / Θ_s) * bregmanDivergence (halfNormSq : Y s → ℝ) y_s (y s ((i_s : ℤ) - 1)) := by
      intro s i_s hi_s
      dsimp only [pE, Rstar, R, ρ, rBar]
      simpa only [dualAdjointOpNorm_normSeminorm] using hdual s i_s hi_s
    have hacc := mtpdhg_acc_sup_dualityGap_bound hpE hpF hF hwX hwX_up
      hRstar_conv (fun s ↦ (hRstar s).1.2) hwY hxInit hyInit hXstar_mem hμ
      hM_lifted_pos le_rfl hDX_pos hDX hDy_nn hDy hN hT hρ_pos hρ_eq hrNs hT_low hinitX hinitY
      hdual' hgs_primal
    dsimp only at hacc
    have hr2Bar_pos : 0 < r2Bar :=
      Finset.sum_pos (fun s _ ↦ mul_pos (pow_pos (Nat.cast_pos.2 (hrNs s).1) 2) (hρ_pos s))
        Finset.univ_nonempty
    have hrate_le_eps :
        (2 / ((N : ℝ) * ((N : ℝ) + 1))) *
          ((μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1)) * D_X +
            (4 * 1 * rBar ^ 2 / μ) *
              (∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
                Real.sqrt (D_y s')) ^ 2) ≤ ε :=
      sqrt_acc_rate_bound hN hμ hε hrBar_pos hr3Bar_nn hr2Bar_nn ha_pos.le
        (by rw [← hA_eq]; positivity) le_rfl hS_eq hN_low
    have hθ_pos : ∀ k : ℕ, 0 < accTheta r ρ (k : ℤ) := fun k ↦ by
      rw [accTheta_def]
      have hk_nn : (0 : ℝ) ≤ ((k : ℤ) : ℝ) := Int.cast_nonneg (Int.natCast_nonneg k)
      change 0 < ((k : ℤ) : ℝ) + 2 * r2Bar / rBar
      exact add_pos_of_nonneg_of_pos hk_nn (by positivity)
    have hΘ_pos : 0 < ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) :=
      Finset.sum_pos (fun k _ ↦ hθ_pos k) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    have herg := mul_realDualityGap_ergodic_le_sum (N := N) hF.convexOn K
      (fun s ↦ (hRstar s).2.1) (fun s ↦ (hRstar s).1.2)
      (xHat := fun k ↦ Xhat (k : ℤ)) (yBar := fun k ↦ dualGlobalVec r y k)
      (θ := fun k ↦ accTheta r ρ (k : ℤ)) (fun k _ ↦ (hθ_pos k).le) hΘ_pos
      (fun k hk ↦ by
        obtain ⟨-, hgs⟩ := hgs_primal k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))
        have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, (t : ℝ) :=
          Finset.sum_pos (fun t ht ↦ Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1)
            ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
        exact hgs.mem_domain hF.convexOn.1 (fun t _ ↦ Nat.cast_nonneg t) hlam_pos)
      (fun k hk s ↦ by
        obtain ⟨hr, -, hEq⟩ := hrNs s
        have hdiv : k / r s < N_s s :=
          (Nat.div_lt_iff_lt_mul hr).2 (by rw [mul_comm, ← hEq]; omega)
        simpa only [dualGlobalVec_apply, dualBlockGlobalVal_apply] using
          (hdual' s (k / r s) (Finset.mem_range.2 hdiv)).1)
    have hxErg_mem : xErg ∈ liftedConvexSet (V := V) Xbar := by
      simpa only [xErg, ergodicOutput_def] using herg.1
    have hyErg_dom :
        ∀ s, (ergodicOutput N r (accTheta r ρ) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
      intro s; simpa only [ergodicOutput_def] using herg.2.1 s
    have hgap_ereal :
        (⨆ Y' : {Y' : PiLp 2 Y // ∀ s, Y' s ∈ erealEffDom (Rstar s)},
          (realDualityGap (liftedObj f) K Rstar
            (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal) := by
      refine iSup_le fun Y' ↦ ?_
      have hY' := le_iSup (fun U' : PiLp 2 Y ↦
        erealDualityGap (liftedObj f) K Rstar
          (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, U')) Y'.1
      have heq_real :
          (realDualityGap (liftedObj f) K Rstar
            (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, Y'.1) : EReal) =
            erealDualityGap (liftedObj f) K Rstar
              (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, Y'.1) :=
        (erealDualityGap_eq_coe_realDualityGap (liftedObj f) K Rstar
          (fun s ↦ (hRstar s).1.2 _) hyErg_dom (fun s ↦ (hRstar s).1.2 _) Y'.2).symm
      rw [heq_real]
      exact hY'.trans (hacc.trans (EReal.coe_le_coe_iff.2 hrate_le_eps))
    exact ⟨hgap_ereal, hxErg_mem, hyErg_dom⟩
  have hσ_pos : 0 < σ_K :=
    minNonzeroSingularVal_pos hpE hpF_all (let ⟨Z, hZ⟩ := h1_ne; ⟨Z, by
      change (((blockDiagOp K).adjoint ∘L _ ∘L blockDiagOp K) Z) ≠ 0
      rw [hK.adjoint_comp_moorePenrose_comp_self]; exact hZ⟩)
  obtain ⟨g', hg', ha_bound⟩ := hsim
  refine ⟨fun hlam1 hN1 ↦ ?_, fun hlam2 hN2 ↦ ?_⟩
  · have hlam_p : 0 < lam := by rw [hlam1]; positivity
    have hA_eq : (∑ s' : S, ‖K s'‖) * lam = (∑ s : S, ‖K s‖) / σ_K * (ξ + aHat1) := by
      rw [hlam1]; ring
    obtain ⟨hgap, hxErg_mem, hyErg_dom⟩ := hgap_of_bound hlam_p hA_eq hN1
    have hgen := isEpsDeltaSolution_of_general_penalty hXbar hg'
      hpE hpF_all (innerDualNorm_normSeminorm_piLp_le_sum) hK h1_ne hR hR0 ha_bound
      hXstar_mem hXstar_ker hXstar_min hxErg_mem hyErg_dom hξ hgap
    refine hgen.1 fun s y_s ↦ ?_
    dsimp only [R]; rw [hlam1, scaledDualNormEReal_apply]
  · have hlam_p : 0 < lam := by rw [hlam2]; positivity
    have hA_eq : (∑ s' : S, ‖K s'‖) * lam = (1 + ξ) * (∑ s : S, ‖K s‖) * aHat1 / σ_K := by
      rw [hlam2]; ring
    obtain ⟨hgap, hxErg_mem, hyErg_dom⟩ := hgap_of_bound hlam_p hA_eq hN2
    have hgen := isEpsDeltaSolution_of_general_penalty hXbar hg'
      hpE hpF_all (innerDualNorm_normSeminorm_piLp_le_sum) hK h1_ne hR hR0 ha_bound
      hXstar_mem hXstar_ker hXstar_min hxErg_mem hyErg_dom hξ hgap
    refine hgen.2 ha_pos fun s y_s ↦ ?_
    dsimp only [R]; rw [hlam2, scaledDualNormEReal_apply]

/-- **Corollary 4.4, part (2) (`\label{cor:main1_acc}`, `main_v2.tex` lines 1326–1331, orthogonal
`\{(a_s, K_s)\}`-similar case where `a_s > 0` for all `s`)**:
combining `Corollary 3.5` with `Corollary 4.3`
for Euclidean `l_2` norms (`C = 1`, `w_x = \frac{1}{2}\|x\|^2`, `w_{y_s} = \frac{1}{2}\|y_s\|^2`,
`y_s^{init} = 0`, `D^X = 4 (∑_s a_s^2) / \mu^2`, `\rho_s` proportional to `\|K_s\| lam_s`)
and `N \ge \frac{2 \overline{r} A}{\sqrt{\mu \epsilon}}` where
`A = \sqrt{\overline{r^3}/\overline{r}^3 + 7(\overline{r^2}/\overline{r}^2)^2} (\sum_s a_s^2)^{1/2}
+ A_0`:
* **(2a)** `X^{erg}` is an `(\epsilon, \epsilon / \xi)`-solution;
* **(2b)** `\Pi X^{erg}` is an `(\epsilon(1 + 1/\xi), 0)`-solution. -/
theorem distributed_strongly_convex_convergence_block
    {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {μ M_f D_x0 η₀ ε ξ : ℝ} {a lam : S → ℝ} {N T T₀ : ℕ} {r N_s : S → ℕ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    {Xstar : PiLp 2 (fun _ : V ↦ Ebar)} {x₀ xInit : V → Ebar} {u₀ : V → ℕ → Ebar}
    {u_gs : ℕ → ℕ → PiLp 2 (fun _ : V ↦ Ebar)}
    {X Xhat : ℤ → PiLp 2 (fun _ : V ↦ Ebar)} {y : ∀ s, ℤ → Y s}
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M_f (f v) (f' v))
    (hμ : 0 < μ) (hM_pos : 0 < M_f) (hDx0 : 0 < D_x0)
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hT0 : 1 ≤ T₀)
    (hK : HasConsensusKernel (blockDiagOp K))
    (hK_ne : ∀ s, ∃ Z : PiLp 2 (fun _ : V ↦ Ebar),
      ((K s).adjoint ∘L (K s ∘L (K s).adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L K s) Z ≠ 0)
    (hsim : IsBlockFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f a K)
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hx₀ : ∀ v, x₀ v ∈ Xbar)
    (hx₀_diam : ∀ v, ∀ x ∈ Xbar, bregmanDivergence (halfNormSq : Ebar → ℝ) x (x₀ v) ≤ D_x0)
    (ha_pos : ∀ s, 0 < a s)
    (hT0_low : 8 * M_f ^ 2 * (Fintype.card V : ℝ) / ((∑ s : S, a s ^ 2) / μ * μ) ≤ (T₀ : ℝ))
    (hη₀ : η₀ = ((∑ s : S, a s ^ 2) / μ / 2) / ((Fintype.card V : ℝ) * D_x0))
    (hgs₀ : ∀ v : V,
      IsGradientSlidingSeq Xbar (halfNormSq : Ebar → ℝ) (f' v) {()} (fun _ ↦ η₀)
        (0 : Ebar) (fun _ ↦ x₀ v) (x₀ v) T₀
        (fun t ↦ ((t : ℝ) + 1) * μ / (2 * η₀ * 1) + ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u₀ v) (xInit v))
    (hε : 0 < ε) (hξ : 0 < ξ) (hlam : ∀ s, 0 ≤ lam s)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hK_pos : ∀ s, 0 < ‖K s‖)
    (hT_low :
      let D_y : S → ℝ := fun s ↦ (1 / 2 : ℝ) * lam s ^ 2
      let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
      let ρ : S → ℝ := fun s ↦ ‖K s‖ * Real.sqrt (D_y s) / S_κ
      let rBar : ℝ := weightedRateMoment r ρ 1
      let r2Bar : ℝ := weightedRateMoment r ρ 2
      let D_X : ℝ := 4 * (∑ s : S, a s ^ 2) / μ ^ 2
      let M := Real.sqrt (Fintype.card V) * M_f
      let D_1 : ℝ := μ ^ 2 * (r2Bar / rBar) ^ 2 / (2 * M ^ 2 * 1 ^ 2) * D_X
      max (5 / Real.sqrt D_1) (64 * rBar / D_1) ≤ (T : ℝ) / (N : ℝ))
    (hinitX : ∀ k' : ℤ, k' < 0 →
      X k' = (WithLp.equiv 2 (∀ _ : V, Ebar)).symm xInit ∧
      Xhat k' = (WithLp.equiv 2 (∀ _ : V, Ebar)).symm xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = (0 : Y s))
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let D_y : S → ℝ := fun s' ↦ (1 / 2 : ℝ) * lam s' ^ 2
      let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
      let ρ : S → ℝ := fun s' ↦ ‖K s'‖ * Real.sqrt (D_y s') / S_κ
      let τ_s : ℝ := ‖K s‖ ^ 2 / ρ s * (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * 1 / μ)
      let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
      let g_s : Y s := -(Θ_s⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s))
      let Rstar_s := TauCeti.fenchelConjugate (innerₗ (Y s))
        (scaledDualNormEReal (normSeminorm ℝ (Y s)) (lam s))
      y s (i_s : ℤ) ∈ erealEffDom Rstar_s ∧
        ∀ y_s ∈ erealEffDom Rstar_s,
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar_s (y s (i_s : ℤ))).toReal +
            (τ_s / Θ_s) * bregmanDivergence halfNormSq (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar_s y_s).toReal +
            (τ_s / Θ_s) * bregmanDivergence halfNormSq y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      let D_y : S → ℝ := fun s' ↦ (1 / 2 : ℝ) * lam s' ^ 2
      let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
      let ρ : S → ℝ := fun s' ↦ ‖K s'‖ * Real.sqrt (D_y s') / S_κ
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq (liftedConvexSet (V := V) Xbar)
          (piSumPotential (fun _ : V ↦ halfNormSq)) (liftedSubgrad f') Finset.univ
          (accEtaBlock r ρ μ 1 k) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ ((t : ℝ) + 1) * μ / (2 * accEta r ρ μ 1 k * 1) + ((t : ℝ) - 1) / 2)
          (fun t ↦ (t : ℝ)) (u_gs k) (Xhat (k : ℤ))) :
    let pE := normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))
    let σ_s : S → ℝ := fun s ↦ minNonzeroSingularVal pE (normSeminorm ℝ (Y s)) (K s)
    let D_y : S → ℝ := fun s ↦ (1 / 2 : ℝ) * lam s ^ 2
    let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
    let ρ : S → ℝ := fun s ↦ ‖K s‖ * Real.sqrt (D_y s) / S_κ
    let rBar : ℝ := weightedRateMoment r ρ 1
    let r2Bar : ℝ := weightedRateMoment r ρ 2
    let r3Bar : ℝ := weightedRateMoment r ρ 3
    let rFac : ℝ := Real.sqrt (r3Bar / rBar ^ 3 + 7 * (r2Bar / rBar ^ 2) ^ 2)
    let aTilde : ℝ := Real.sqrt (∑ s : S, a s ^ 2)
    let xErg := (ergodicOutput N r (accTheta r ρ) Xhat y).1
    ((∀ s, lam s = (ξ + a s) / σ_s s) →
      2 * rBar * (rFac * aTilde + ∑ s : S, (ξ + a s) * (‖K s‖ / σ_s s)) /
        Real.sqrt (μ * ε) ≤ (N : ℝ) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        ε (ε / ξ) xErg) ∧
    ((∀ s, lam s = (1 + ξ) * a s / σ_s s) →
      2 * rBar * (rFac * aTilde + (1 + ξ) * ∑ s : S, a s * (‖K s‖ / σ_s s)) /
        Real.sqrt (μ * ε) ≤ (N : ℝ) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        (ε * (1 + 1 / ξ)) 0 (consensusProj (V := V) (Ebar := Ebar) xErg)) := by
  intro pE σ_s D_y S_κ ρ rBar r2Bar r3Bar rFac aTilde xErg
  let wX := piSumPotential (fun _ : V ↦ (halfNormSq : Ebar → ℝ))
  let R : ∀ s, Y s → EReal := fun s ↦ scaledDualNormEReal (normSeminorm ℝ (Y s)) (lam s)
  let Rstar : ∀ s, Y s → EReal := fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)
  let Xinit : PiLp 2 (fun _ : V ↦ Ebar) := (WithLp.equiv 2 (∀ _ : V, Ebar)).symm xInit
  let D_X : ℝ := 4 * aTilde ^ 2 / μ ^ 2
  have hpE : IsDefiniteSeminorm pE := isDefiniteSeminorm_normSeminorm
  have hpF : ∀ s, IsDefiniteSeminorm (normSeminorm ℝ (Y s)) :=
    fun _ ↦ isDefiniteSeminorm_normSeminorm
  have hwX : IsDistanceGeneratingFun (liftedConvexSet (V := V) Xbar) pE 1 wX := by
    change IsDistanceGeneratingFun {X : PiLp 2 (fun _ : V ↦ Ebar) | ∀ v, X v ∈ Xbar}
      (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) 1 (piSumPotential (fun _ : V ↦ halfNormSq))
    exact isDistanceGeneratingFun_piSumPotential fun _ ↦ isDistanceGeneratingFun_halfNormSq hXbar
  have hwX_up : IsBregmanQuadBounded (liftedConvexSet (V := V) Xbar) pE 1 wX :=
    isBregmanQuadBounded_piSum_halfNormSq_on Xbar
  have hF := isSubgradBregmanBounded_liftedObj hf
  have hR : ∀ s, IsProperConvexLsc (R s) :=
    fun s ↦ isProperConvexLsc_scaledDualNormEReal (hpF s) (hlam s)
  have hR0 : ∀ s, R s 0 = 0 := fun s ↦ by
    simp [R, scaledDualNormEReal_apply, innerDualNorm_zero]
  have hRstar : ∀ s, IsProperConvexLsc (Rstar s) := fun s ↦ (hR s).fenchelConjugate
  have hRstar_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal) := by
    intro s
    have hcongr : Set.EqOn (fun _ ↦ (0 : ℝ)) (fun u ↦ (Rstar s u).toReal)
        (erealEffDom (Rstar s)) := by
      intro u hu
      rw [erealEffDom_fenchelConjugate_scaledDualNormEReal (hpF s) (hlam s)] at hu
      dsimp only [Rstar, R]
      rw [fenchelConjugate_scaledDualNormEReal (hpF s) (hlam s)]
      split_ifs with hnot
      · simp
      · exact False.elim (hnot hu)
    exact (convexOn_const (0 : ℝ) (convex_erealEffDom (hRstar s).2.1 (hRstar s).1.2)).congr hcongr
  have hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s))
      (normSeminorm ℝ (Y s)) 1 (halfNormSq : Y s → ℝ) := fun s ↦
    isDistanceGeneratingFun_halfNormSq (convex_erealEffDom (hRstar s).2.1 (hRstar s).1.2)
  have hyInit : ∀ s, (0 : Y s) ∈ erealEffDom (Rstar s) := fun s ↦ by
    rw [erealEffDom_fenchelConjugate_scaledDualNormEReal (hpF s) (hlam s)]; simp [hlam s]
  have haTilde_pos : 0 < aTilde := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have ha0 : 0 < a s₀ ^ 2 := sq_pos_of_pos (ha_pos s₀)
    have hsum : 0 < ∑ s : S, a s ^ 2 :=
      lt_of_lt_of_le ha0 (Finset.single_le_sum (fun s _ ↦ sq_nonneg (a s)) (Finset.mem_univ s₀))
    exact Real.sqrt_pos.2 hsum
  have ⟨hxInit, hDX⟩ := good_init_gradientSliding hXbar hf hμ hM_pos.le hDx0 hT0 hK hsim
    hXstar_mem hXstar_ker hXstar_min hx₀ hx₀_diam haTilde_pos hT0_low hη₀ hgs₀
  have hDX_pos : 0 < D_X := by dsimp only [D_X]; positivity
  have haTilde_sq : aTilde ^ 2 = ∑ s : S, a s ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg (a s))
  have hDX_eq : D_X = 4 * (∑ s : S, a s ^ 2) / μ ^ 2 := by
    dsimp only [D_X]; rw [haTilde_sq]
  have hDy_nn : ∀ s, 0 ≤ D_y s := fun _ ↦ by dsimp only [D_y]; positivity
  have hDy : ∀ s, ∀ y_s ∈ erealEffDom (Rstar s),
      bregmanDivergence (halfNormSq : Y s → ℝ) y_s 0 ≤ D_y s :=
    fun s y_s hy_s ↦ sup_bregmanDivergence_halfNormSq_scaledDualNorm (hlam s) hy_s
  have hM_lifted_pos : 0 < Real.sqrt (Fintype.card V) * M_f := by positivity
  have hσ_pos : ∀ s, 0 < σ_s s := fun s ↦ minNonzeroSingularVal_pos hpE (hpF s) (hK_ne s)
  obtain ⟨horth, g', hg', ha_bound⟩ := hsim
  have hgap_of_bound : ∀ {A₀ : ℝ}, (∀ s, 0 < lam s) →
      (∑ s : S, ‖K s‖ * lam s) = A₀ →
      2 * rBar * (rFac * aTilde + A₀) / Real.sqrt (μ * ε) ≤ (N : ℝ) →
      (⨆ Y' : {Y' : PiLp 2 Y // ∀ s, Y' s ∈ erealEffDom (Rstar s)},
        (realDualityGap (liftedObj f) K Rstar
          (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal) ∧
        xErg ∈ liftedConvexSet (V := V) Xbar ∧
        ∀ s, (ergodicOutput N r (accTheta r ρ) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
    intro A₀ hlam_p hA_eq hN_low
    have hsqrt_dy : ∀ s, Real.sqrt (D_y s) = lam s / Real.sqrt 2 := fun s ↦ by
      dsimp only [D_y]
      rw [show (1 / 2 : ℝ) * lam s ^ 2 = (lam s / Real.sqrt 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring]
      exact Real.sqrt_sq (div_nonneg (hlam s) (Real.sqrt_nonneg 2))
    have hS_eq : S_κ = A₀ / Real.sqrt 2 := by
      dsimp only [S_κ]
      simp_rw [hsqrt_dy, ← mul_div_assoc, ← Finset.sum_div, hA_eq]
    have hS_pos : 0 < S_κ := by
      refine Finset.sum_pos (fun s _ ↦ ?_) Finset.univ_nonempty
      rw [hsqrt_dy]; exact mul_pos (hK_pos s) (div_pos (hlam_p s) (Real.sqrt_pos.2 (by norm_num)))
    have hρ_pos : ∀ s, 0 < ρ s := fun s ↦ by
      dsimp only [ρ]; rw [hsqrt_dy]
      exact div_pos (mul_pos (hK_pos s) (div_pos (hlam_p s) (Real.sqrt_pos.2 (by norm_num)))) hS_pos
    have hρ_sum : ∑ s : S, ρ s = 1 := by
      dsimp only [ρ]; rw [← Finset.sum_div, div_self hS_pos.ne']
    have hρ_eq : ∀ s,
        let S_κ' := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')
        ρ s = dualAdjointOpNorm pE (normSeminorm ℝ (Y s)) (K s) * Real.sqrt (D_y s) / S_κ' := by
      intro s; dsimp only [pE, ρ]; simp only [dualAdjointOpNorm_normSeminorm]; rfl
    have hT_low' :
        let rBar' : ℝ := weightedRateMoment r ρ 1
        let r2Bar' : ℝ := weightedRateMoment r ρ 2
        let M := Real.sqrt (Fintype.card V) * M_f
        let D_1 : ℝ := μ ^ 2 * (r2Bar' / rBar') ^ 2 / (2 * M ^ 2 * 1 ^ 2) * D_X
        max (5 / Real.sqrt D_1) (64 * rBar' / D_1) ≤ (T : ℝ) / (N : ℝ) := by
      simpa only [hDX_eq] using hT_low
    have hdual' : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
        let τ_s : ℝ := dualAdjointOpNorm pE (normSeminorm ℝ (Y s)) (K s) ^ 2 / ρ s *
          (4 * (r s : ℝ) * rBar * 1 / μ)
        let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
        let g_s : Y s := -(Θ_s⁻¹ •
          K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s))
        y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
          ∀ y_s ∈ erealEffDom (Rstar s),
            ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
              (τ_s / Θ_s) * bregmanDivergence (halfNormSq : Y s → ℝ) (y s (i_s : ℤ))
                (y s ((i_s : ℤ) - 1)) ≤
            ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
              (τ_s / Θ_s) * bregmanDivergence (halfNormSq : Y s → ℝ) y_s (y s ((i_s : ℤ) - 1)) := by
      intro s i_s hi_s
      dsimp only [pE, Rstar, R, D_y, ρ, rBar]
      simpa only [dualAdjointOpNorm_normSeminorm] using hdual s i_s hi_s
    have hacc := mtpdhg_acc_sup_dualityGap_bound hpE hpF hF hwX hwX_up
      hRstar_conv (fun s ↦ (hRstar s).1.2) hwY hxInit hyInit hXstar_mem hμ
      hM_lifted_pos le_rfl hDX_pos hDX hDy_nn hDy hN hT hρ_pos hρ_eq hrNs hT_low' hinitX hinitY
      hdual' hgs_primal
    dsimp only at hacc
    have hrBar_pos : 0 < rBar :=
      lt_of_lt_of_le zero_lt_one
        (weightedRateMoment_one_ge_one (fun s ↦ (hrNs s).1) (fun s ↦ (hρ_pos s).le) hρ_sum)
    have hr2Bar_pos : 0 < r2Bar :=
      Finset.sum_pos (fun s _ ↦ mul_pos (pow_pos (Nat.cast_pos.2 (hrNs s).1) 2) (hρ_pos s))
        Finset.univ_nonempty
    have hr2Bar_nn : 0 ≤ r2Bar := hr2Bar_pos.le
    have hr3Bar_nn : 0 ≤ r3Bar :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (hρ_pos s).le
    have hS_eq' :
        (∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') * Real.sqrt (D_y s')) =
          A₀ / Real.sqrt 2 := by
      dsimp only [pE]; simp_rw [dualAdjointOpNorm_normSeminorm]; exact hS_eq
    have hrate_le_eps :
        (2 / ((N : ℝ) * ((N : ℝ) + 1))) *
          ((μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * 1)) * D_X +
            (4 * 1 * rBar ^ 2 / μ) *
              (∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
                Real.sqrt (D_y s')) ^ 2) ≤ ε :=
      sqrt_acc_rate_bound hN hμ hε hrBar_pos hr3Bar_nn hr2Bar_nn haTilde_pos.le
        (by
          rw [← hA_eq]
          exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (norm_nonneg _) (hlam_p s).le)
        le_rfl hS_eq' hN_low
    have hθ_pos : ∀ k : ℕ, 0 < accTheta r ρ (k : ℤ) := fun k ↦ by
      rw [accTheta_def]
      have hk_nn : (0 : ℝ) ≤ ((k : ℤ) : ℝ) := Int.cast_nonneg (Int.natCast_nonneg k)
      change 0 < ((k : ℤ) : ℝ) + 2 * r2Bar / rBar
      exact add_pos_of_nonneg_of_pos hk_nn (by positivity)
    have hΘ_pos : 0 < ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) :=
      Finset.sum_pos (fun k _ ↦ hθ_pos k) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    have herg := mul_realDualityGap_ergodic_le_sum (N := N) hF.convexOn K
      (fun s ↦ (hRstar s).2.1) (fun s ↦ (hRstar s).1.2)
      (xHat := fun k ↦ Xhat (k : ℤ)) (yBar := fun k ↦ dualGlobalVec r y k)
      (θ := fun k ↦ accTheta r ρ (k : ℤ)) (fun k _ ↦ (hθ_pos k).le) hΘ_pos
      (fun k hk ↦ by
        obtain ⟨-, hgs⟩ := hgs_primal k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))
        have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, (t : ℝ) :=
          Finset.sum_pos (fun t ht ↦ Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1)
            ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
        exact hgs.mem_domain hF.convexOn.1 (fun t _ ↦ Nat.cast_nonneg t) hlam_pos)
      (fun k hk s ↦ by
        obtain ⟨hr, -, hEq⟩ := hrNs s
        have hdiv : k / r s < N_s s :=
          (Nat.div_lt_iff_lt_mul hr).2 (by rw [mul_comm, ← hEq]; omega)
        simpa only [dualGlobalVec_apply, dualBlockGlobalVal_apply] using
          (hdual' s (k / r s) (Finset.mem_range.2 hdiv)).1)
    have hxErg_mem : xErg ∈ liftedConvexSet (V := V) Xbar := by
      simpa only [xErg, ergodicOutput_def] using herg.1
    have hyErg_dom :
        ∀ s, (ergodicOutput N r (accTheta r ρ) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
      intro s; simpa only [ergodicOutput_def] using herg.2.1 s
    have hgap_ereal :
        (⨆ Y' : {Y' : PiLp 2 Y // ∀ s, Y' s ∈ erealEffDom (Rstar s)},
          (realDualityGap (liftedObj f) K Rstar
            (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal) := by
      refine iSup_le fun Y' ↦ ?_
      have hY' := le_iSup (fun U' : PiLp 2 Y ↦
        erealDualityGap (liftedObj f) K Rstar
          (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, U')) Y'.1
      have heq_real :
          (realDualityGap (liftedObj f) K Rstar
            (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, Y'.1) : EReal) =
            erealDualityGap (liftedObj f) K Rstar
              (ergodicOutput N r (accTheta r ρ) Xhat y) (Xstar, Y'.1) :=
        (erealDualityGap_eq_coe_realDualityGap (liftedObj f) K Rstar
          (fun s ↦ (hRstar s).1.2 _) hyErg_dom (fun s ↦ (hRstar s).1.2 _) Y'.2).symm
      rw [heq_real]
      exact hY'.trans (hacc.trans (EReal.coe_le_coe_iff.2 hrate_le_eps))
    exact ⟨hgap_ereal, hxErg_mem, hyErg_dom⟩
  refine ⟨fun hlam1 hN1 ↦ ?_, fun hlam2 hN2 ↦ ?_⟩
  · have hlam_p : ∀ s, 0 < lam s := fun s ↦ by
      rw [hlam1 s]; have := hσ_pos s; have := ha_pos s; positivity
    have hA_eq : ∑ s : S, ‖K s‖ * lam s = ∑ s : S, (ξ + a s) * (‖K s‖ / σ_s s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hlam1 s]; ring
    obtain ⟨hgap, hxErg_mem, hyErg_dom⟩ := hgap_of_bound hlam_p hA_eq hN1
    have horth_pen := isEpsDeltaSolution_of_orthogonal_penalty hXbar hg' hpE hpF hK horth hK_ne
      hR hR0 ha_bound hXstar_mem hXstar_ker hXstar_min hxErg_mem hyErg_dom hξ hgap
    refine horth_pen.1 fun s y_s ↦ ?_
    dsimp only [R]; rw [hlam1 s, scaledDualNormEReal_apply]
  · have hlam_p : ∀ s, 0 < lam s := fun s ↦ by
      rw [hlam2 s]; have := hσ_pos s; have := ha_pos s; positivity
    have hA_eq : ∑ s : S, ‖K s‖ * lam s = (1 + ξ) * ∑ s : S, a s * (‖K s‖ / σ_s s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hlam2 s]; ring
    obtain ⟨hgap, hxErg_mem, hyErg_dom⟩ := hgap_of_bound hlam_p hA_eq hN2
    have horth_pen := isEpsDeltaSolution_of_orthogonal_penalty hXbar hg' hpE hpF hK horth hK_ne
      hR hR0 ha_bound hXstar_mem hXstar_ker hXstar_min hxErg_mem hyErg_dom hξ hgap
    refine horth_pen.2 ha_pos fun s y_s ↦ ?_
    dsimp only [R]; rw [hlam2 s, scaledDualNormEReal_apply]

end Corollary44

end Papers.arxiv_2506_15387
