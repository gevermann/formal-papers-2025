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

public import Papers.arxiv_2506_15387.DistributedConvergence

/-!
# Extended-Real Duality-Gap Bounds, Sharpness Counterexample, and Joint Non-Vacuity

This module completes the formalization of `arXiv:2506.15387v2` with four components:
1. Full-domain `EReal` duality-gap bounds (`Theorem 3.1`, `Corollary 3.2`, and `Theorem 3.2`
   unconditional and divided forms) valid for all `Z : E × PiLp 2 Y` with `Z.1 ∈ 𝒳`.
2. Concrete 1D strongly convex sharpness counterexample showing that the divided `2 / (N(N+1))`
   form of `Theorem 3.2` fails when `δ_k(X) < 0` makes the bracketed RHS negative.
3. Existence of coupled `Algorithm 1` + `Algorithm 2` (generalized gradient sliding) trajectories
   from exact primal and dual proximal solvability (`Assumption 2.1`).
4. Non-degenerate 3-agent, 2-block multi-timescale (`r = ![1, 2]`) joint-hypothesis non-vacuity
   witnesses for `Corollary 4.2(1)–(2)` and `Corollary 4.4(1)–(2)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_15387

/-! ### 1. Full-Domain `EReal` Duality-Gap Bounds -/

section FullDomainERealBounds

private lemma ergodicOutput_dual_mem_effDom {S E : Type*} [Finite S] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)]
    [∀ s, InnerProductSpace ℝ (Y s)] {𝒳 : Set E} {F : E → ℝ} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {yInit : ∀ s, Y s} {N : ℕ} {r N_s : S → ℕ} {θ : ℤ → ℝ}
    {Xhat : ℤ → E} {y : ∀ s, ℤ → Y s} (hF_conv : ConvexOn ℝ 𝒳 F)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hθ_nn : ∀ k ≤ N, 0 ≤ θ (k : ℤ)) (hΘ_pos : 0 < ∑ k ∈ Finset.range (N + 1), θ (k : ℤ))
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s)
    (hy_step : ∀ s, ∀ i_s ∈ Finset.range (N_s s), y s (i_s : ℤ) ∈ erealEffDom (Rstar s))
    (hXhat_mem : ∀ k ≤ N, Xhat (k : ℤ) ∈ 𝒳) :
    ∀ s, (ergodicOutput N r θ Xhat y).2 s ∈ erealEffDom (Rstar s) := by
  have : Fintype S := Fintype.ofFinite S
  have hy_dom : ∀ s, ∀ i' : ℤ, i' < (N_s s : ℤ) → y s i' ∈ erealEffDom (Rstar s) := by
    intro s i' hi'
    by_cases hneg : i' < 0
    · rw [hinitY s i' hneg]; exact hyInit s
    · lift i' to ℕ using (by omega); exact hy_step s i' (Finset.mem_range.2 (by omega))
  have hyBar_dom : ∀ k ≤ N, ∀ s, (dualGlobalVec r y k).ofLp s ∈ erealEffDom (Rstar s) := by
    intro k hk s; obtain ⟨hr, -, hEq⟩ := hrNs s
    have hdiv : k / r s < N_s s := (Nat.div_lt_iff_lt_mul hr).2 (by rw [mul_comm, ← hEq]; omega)
    exact hy_dom s ((k / r s : ℕ) : ℤ) (Nat.cast_lt.2 hdiv)
  have herg := mul_realDualityGap_ergodic_le_sum hF_conv K
    (fun s ↦ convex_epigraph_of_convexOn_toReal (hR_conv s) (hR_bot s)) hR_bot
    (θ := fun k ↦ θ (k : ℤ)) hθ_nn hΘ_pos hXhat_mem hyBar_dom
  intro s; simpa only [ergodicOutput_def] using herg.2.1 s

private lemma accTheta_pos_nat {S : Type*} [Fintype S] {r : S → ℕ} {ρ : S → ℝ}
    (hr : ∀ s, 1 ≤ r s) (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_sum : ∑ s : S, ρ s = 1) (k : ℕ) :
    0 < accTheta r ρ (k : ℤ) := by
  have hr1 : 0 < weightedRateMoment r ρ 1 := by
    linarith [weightedRateMoment_one_ge_one hr hρ_nn hρ_sum]
  have hr2 : 0 < weightedRateMoment r ρ 2 :=
    lt_of_lt_of_le hr1 (weightedRateMoment_one_le_two hr hρ_nn)
  rw [accTheta_def]
  exact add_pos_of_nonneg_of_pos (Int.cast_nonneg (Int.natCast_nonneg k)) (by positivity)

variable {S : Type*} [Fintype S] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
  [FiniteDimensional ℝ E] [∀ s, FiniteDimensional ℝ (Y s)]
  {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)} {μ M : ℝ} {F wX : E → ℝ}
  {F' : E → E} {K : ∀ s, E →L[ℝ] Y s} {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
  {xInit : E} {yInit : ∀ s, Y s} {N : ℕ} {r N_s : S → ℕ} {ρ : S → ℝ}
  {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}

/-- Full-domain `EReal` form of `Theorem 3.1` (`\label{thm:main}`, `main_v2.tex` lines 425–431),
valid for every `Z : E × PiLp 2 Y` with `Z.1 ∈ 𝒳` without restricting `Z.2` to `dom(R^*)`. -/
theorem mtpdhg_erealDualityGap_bound {η : ℝ} {δ : ℕ → E → ℝ}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F') (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hη : 0 < η) (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ s ↦ η * ρ s)
      (fun s _ ↦ 2 * (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / (ρ s * η)) 0 δ X Xhat y)
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) :
    let rBar : ℝ := ∑ s : S, (r s : ℝ) * ρ s
    let τ : S → ℝ := fun s ↦ 2 * (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / (ρ s * η)
    ((N + 1 : ℝ) : EReal) * erealDualityGap F K Rstar
        (ergodicOutput N r (fun _ ↦ 1) Xhat y) Z ≤
      ((η * rBar * bregmanDivergence wX Z.1 xInit - η * bregmanDivergence wX Z.1 (X (N : ℤ)) +
        ∑ k ∈ Finset.range (N + 1), δ k Z.1 +
        ∑ s : S, τ s * (r s : ℝ) *
          ((3 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (yInit s) -
            (1 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1))) : ℝ) :
        EReal) := by
  have hΘ_pos : (0 : ℝ) < ∑ k ∈ Finset.range (N + 1), (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; positivity
  have hyErg := ergodicOutput_dual_mem_effDom (K := K) (θ := fun _ ↦ 1) hF.convexOn hR_conv hR_bot
    hyInit (fun _ _ ↦ zero_le_one) hΘ_pos hseq.1 hseq.2.2.1
    (fun s i_s hi_s ↦ (hseq.2.2.2.1 s i_s hi_s).1)
    (fun k hk ↦ (hseq.2.2.2.2 k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))).2.1)
  exact mul_erealDualityGap_le_coe_of_mem_effDom (by positivity) hyErg hR_bot fun hZY ↦
    mtpdhg_dualityGap_bound hpE hpF hF hwX hR_conv hR_bot hwY hxInit hyInit
      hη hρ_pos hρ_sum hseq hZX hZY

/-- Full-domain `EReal` form of `Corollary 3.2` (`\label{cor:main-cs}`, `main_v2.tex` lines
517–525), valid for every `Z : E × PiLp 2 Y` with `Z.1 ∈ 𝒳`. -/
theorem mtpdhg_gradientSliding_erealDualityGap_bound {η : ℝ} {T : ℕ} {u_gs : ℕ → ℕ → E}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F') (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hη : 0 < η) (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1) (hT : 1 ≤ T)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hinitX : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s)
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let τ_s : ℝ := 2 * (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / (ρ s * η)
      let g_s : Y s := -(((r s : ℝ))⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s))
      y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
        ∀ y_s ∈ erealEffDom (Rstar s),
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
            τ_s * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
            τ_s * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq 𝒳 wX F' Finset.univ (fun s ↦ η * ρ s)
          ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ)))
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) :
    let rBar : ℝ := ∑ s : S, (r s : ℝ) * ρ s
    ((N + 1 : ℝ) : EReal) * erealDualityGap F K Rstar
        (ergodicOutput N r (fun _ ↦ 1) Xhat y) Z ≤
      ((η * ((3 / 2 : ℝ) * rBar * bregmanDivergence wX Z.1 xInit -
          bregmanDivergence wX Z.1 (X (N : ℤ))) +
        η⁻¹ * ((∑ s : S, ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
            (3 * bregmanDivergence (wY s) (Z.2 s) (yInit s) -
              bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)))) +
          4 * M ^ 2 * (N + 1 : ℝ) / ((T : ℝ) + 3)) : ℝ) : EReal) := by
  have hΘ_pos : (0 : ℝ) < ∑ k ∈ Finset.range (N + 1), (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; positivity
  have hyErg := ergodicOutput_dual_mem_effDom (K := K) (θ := fun _ ↦ 1) hF.convexOn hR_conv hR_bot
    hyInit (fun _ _ ↦ zero_le_one) hΘ_pos hrNs hinitY (fun s i_s hi_s ↦ (hdual s i_s hi_s).1)
    (fun k hk ↦ (hgs_primal k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))).2.mem_domain
      hF.convexOn.1 (fun _ _ ↦ by positivity)
      (Finset.sum_pos (fun _ _ ↦ by positivity) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩))
  exact mul_erealDualityGap_le_coe_of_mem_effDom (by positivity) hyErg hR_bot fun hZY ↦
    mtpdhg_gradientSliding_bound hpE hpF hF hwX hR_conv hR_bot hwY hxInit hyInit
      hη hρ_pos hρ_sum hT hrNs hinitX hinitY hdual hgs_primal hZX hZY

/-- Full-domain `EReal` unconditional weighted duality-gap bound (`Theorem 3.2`, `main_v2.tex`
line 674), requiring zero sign assumptions on `δ` and zero `1 ≤ N`. -/
theorem sum_accTheta_mul_erealDualityGap_le_of_tau_ge {C : ℝ} {τ : S → ℝ} {δ : ℕ → E → ℝ}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F') (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hμ : 0 < μ) (hC : 1 ≤ C) (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hτ_ge : ∀ s, (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
        (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ) ≤ τ s)
    (hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
      (fun s i_s ↦
        τ s / (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
      (μ / C) δ X Xhat y)
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) :
    let rBar : ℝ := weightedRateMoment r ρ 1
    let r2Bar : ℝ := weightedRateMoment r ρ 2
    let r3Bar : ℝ := weightedRateMoment r ρ 3
    ((∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) : ℝ) : EReal) *
        erealDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      (((μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
          bregmanDivergence wX Z.1 xInit +
        (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
        ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s) : ℝ) : EReal) := by
  have hθ_pos := accTheta_pos_nat (fun s ↦ (hseq.1 s).1) (fun s ↦ (hρ_pos s).le) hρ_sum
  have hΘ_pos : 0 < ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) :=
    Finset.sum_pos (fun k _ ↦ hθ_pos k) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  have hyErg := ergodicOutput_dual_mem_effDom (K := K) hF.convexOn hR_conv hR_bot hyInit
    (fun k _ ↦ (hθ_pos k).le) hΘ_pos hseq.1 hseq.2.2.1
    (fun s i_s hi_s ↦ (hseq.2.2.2.1 s i_s hi_s).1)
    (fun k hk ↦ (hseq.2.2.2.2 k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))).2.1)
  exact mul_erealDualityGap_le_coe_of_mem_effDom hΘ_pos hyErg hR_bot fun hZY ↦
    sum_accTheta_mul_realDualityGap_le_of_tau_ge hpE hpF hF hwX hR_conv hR_bot hwY
      hxInit hyInit hμ hC hρ_pos hρ_sum hτ_ge hseq hZX hZY

/-- Full-domain `EReal` form of `mtpdhg_acc_dualityGap_bound_of_tau_ge` (`Theorem 3.2`), valid
for every `Z : E × PiLp 2 Y` with `Z.1 ∈ 𝒳`. -/
theorem mtpdhg_acc_erealDualityGap_bound_of_tau_ge {C : ℝ} {τ : S → ℝ} {δ : ℕ → E → ℝ}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F') (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hμ : 0 < μ) (hC : 1 ≤ C) (hN : 1 ≤ N) (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hτ_ge : ∀ s, (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
        (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ) ≤ τ s)
    (hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
      (fun s i_s ↦
        τ s / (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
      (μ / C) δ X Xhat y)
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳)
    (hRHS_nn : (∀ s, Z.2 s ∈ erealEffDom (Rstar s)) →
      let rBar := weightedRateMoment r ρ 1; let r2Bar := weightedRateMoment r ρ 2
      let r3Bar := weightedRateMoment r ρ 3
      0 ≤ (μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
          bregmanDivergence wX Z.1 xInit +
        (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
        ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) :
    let rBar := weightedRateMoment r ρ 1; let r2Bar := weightedRateMoment r ρ 2
    let r3Bar := weightedRateMoment r ρ 3
    erealDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      (((2 / ((N : ℝ) * ((N : ℝ) + 1))) *
        ((μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
            bregmanDivergence wX Z.1 xInit +
          (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
          ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) : ℝ) : EReal) := by
  have hθ_pos := accTheta_pos_nat (fun s ↦ (hseq.1 s).1) (fun s ↦ (hρ_pos s).le) hρ_sum
  have hΘ_pos : 0 < ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) :=
    Finset.sum_pos (fun k _ ↦ hθ_pos k) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  have hyErg := ergodicOutput_dual_mem_effDom (K := K) hF.convexOn hR_conv hR_bot hyInit
    (fun k _ ↦ (hθ_pos k).le) hΘ_pos hseq.1 hseq.2.2.1
    (fun s i_s hi_s ↦ (hseq.2.2.2.1 s i_s hi_s).1)
    (fun k hk ↦ (hseq.2.2.2.2 k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))).2.1)
  by_cases hZY : ∀ s, Z.2 s ∈ erealEffDom (Rstar s)
  · rw [erealDualityGap_eq_coe_realDualityGap F K Rstar (fun s ↦ hR_bot s _) hyErg
      (fun s ↦ hR_bot s _) hZY, EReal.coe_le_coe_iff]
    exact mtpdhg_acc_dualityGap_bound_of_tau_ge hpE hpF hF hwX hR_conv hR_bot hwY
      hxInit hyInit hμ hC hN hρ_pos hρ_sum hτ_ge hseq hZX hZY (hRHS_nn hZY)
  · push Not at hZY
    rw [erealDualityGap_eq_bot_of_not_mem_effDom F K Rstar (fun s ↦ hR_bot s _) hyErg
      (fun s ↦ hR_bot s _) hZY]
    exact bot_le

/-- Full-domain `EReal` form of `mtpdhg_acc_dualityGap_bound` (`Theorem 3.2`, repaired) with
`τ_s = accTau pE pF K r ρ μ C s`, valid for every `Z : E × PiLp 2 Y` with `Z.1 ∈ 𝒳`. -/
theorem mtpdhg_acc_erealDualityGap_bound {C : ℝ} {δ : ℕ → E → ℝ}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F') (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hμ : 0 < μ) (hC : 1 ≤ C) (hN : 1 ≤ N) (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
      (fun s i_s ↦ accTau pE pF K r ρ μ C s /
        (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
      (μ / C) δ X Xhat y)
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳)
    (hRHS_nn : (∀ s, Z.2 s ∈ erealEffDom (Rstar s)) →
      let rBar := weightedRateMoment r ρ 1; let r2Bar := weightedRateMoment r ρ 2
      let r3Bar := weightedRateMoment r ρ 3
      0 ≤ (μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
          bregmanDivergence wX Z.1 xInit +
        (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
        ∑ s : S, accTau pE pF K r ρ μ C s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) :
    let rBar := weightedRateMoment r ρ 1; let r2Bar := weightedRateMoment r ρ 2
    let r3Bar := weightedRateMoment r ρ 3
    erealDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      (((2 / ((N : ℝ) * ((N : ℝ) + 1))) *
        ((μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
            bregmanDivergence wX Z.1 xInit +
          (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
          ∑ s : S, accTau pE pF K r ρ μ C s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) : ℝ) :
        EReal) := by
  have hτ_ge : ∀ s, (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
      (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ) ≤ accTau pE pF K r ρ μ C s := fun s ↦ by
    rw [accTau_def]
    have h12 := weightedRateMoment_one_le_two (fun s' ↦ (hseq.1 s').1) (fun s' ↦ (hρ_pos s').le)
    have hκ2 : 0 ≤ (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s := by
      have := (hρ_pos s).le; positivity
    have hmul : 4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ ≤
        4 * (r s : ℝ) * weightedRateMoment r ρ 2 * C / μ := by
      calc 4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ
          = (4 * (r s : ℝ) * C / μ) * weightedRateMoment r ρ 1 := by ring
        _ ≤ (4 * (r s : ℝ) * C / μ) * weightedRateMoment r ρ 2 :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = 4 * (r s : ℝ) * weightedRateMoment r ρ 2 * C / μ := by ring
    exact mul_le_mul_of_nonneg_left hmul hκ2
  exact mtpdhg_acc_erealDualityGap_bound_of_tau_ge hpE hpF hF hwX hR_conv hR_bot hwY
    hxInit hyInit hμ hC hN hρ_pos hρ_sum hτ_ge hseq hZX hRHS_nn

end FullDomainERealBounds

/-! ### 2. Sharpness Counterexample for Negative `δ_k(X)` in Theorem 3.2 -/

section NegDeltaCounterexample

/-- Concrete 1D strongly convex instance (`S = Unit`, `E = ℝ`, `𝒳 = [0, 1]`, `F x = 1000 x^2`,
`μ = 10`, `M = 1000`, `C = 1`, `K = 0`, `R^* = 0`, `N = 1`, `r = 1`, `ρ = 1`, `δ _ u = -993 u^2`,
`X = Xhat = 0`, `y = 0`, `Z = (1, 0)`) satisfying all hypotheses of `Theorem 3.2` where the
divided `2 / (N(N+1))` RHS with the true leading coefficient equals `-4950`, strictly smaller than
`realDualityGap = -1000`. -/
theorem thm_acc_convergence_neg_delta_counterexample :
    let 𝒳 : Set ℝ := Set.Icc 0 1
    let pE : Seminorm ℝ ℝ := normSeminorm ℝ ℝ; let pF : Unit → Seminorm ℝ ℝ := fun _ ↦ pE
    let μ : ℝ := 10; let M : ℝ := 1000; let C : ℝ := 1
    let F : ℝ → ℝ := fun x ↦ 1000 * x ^ 2; let F' : ℝ → ℝ := fun x ↦ 2000 * x
    let K : Unit → ℝ →L[ℝ] ℝ := fun _ ↦ 0; let Rstar : Unit → ℝ → EReal := fun _ _ ↦ 0
    let wX : ℝ → ℝ := halfNormSq; let wY : Unit → ℝ → ℝ := fun _ ↦ halfNormSq
    let xInit : ℝ := 0; let yInit : Unit → ℝ := fun _ ↦ 0
    let N : ℕ := 1; let r : Unit → ℕ := fun _ ↦ 1; let N_s : Unit → ℕ := fun _ ↦ 2
    let ρ : Unit → ℝ := fun _ ↦ 1; let δ : ℕ → ℝ → ℝ := fun _ u ↦ -993 * u ^ 2
    let X : ℤ → ℝ := fun _ ↦ 0; let Xhat : ℤ → ℝ := fun _ ↦ 0
    let y : Unit → ℤ → ℝ := fun _ _ ↦ 0; let Z : ℝ × PiLp 2 (fun _ : Unit ↦ ℝ) := (1, 0)
    let rBar := weightedRateMoment r ρ 1; let r2Bar := weightedRateMoment r ρ 2
    let r3Bar := weightedRateMoment r ρ 3
    let rhsDiv : ℝ := (2 / ((N : ℝ) * ((N : ℝ) + 1))) *
      ((μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
          bregmanDivergence wX Z.1 xInit +
        (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
        ∑ s : Unit, accTau pE pF K r ρ μ C s * bregmanDivergence (wY s) (Z.2 s) (yInit s))
    IsDefiniteSeminorm pE ∧ (∀ s, IsDefiniteSeminorm (pF s)) ∧
      IsSubgradBregmanBounded 𝒳 pE μ M F F' ∧ IsDistanceGeneratingFun 𝒳 pE 1 wX ∧
      IsBregmanQuadBounded 𝒳 pE C wX ∧
      (∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal)) ∧
      (∀ s u, Rstar s u ≠ ⊥) ∧
      (∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s)) ∧
      xInit ∈ 𝒳 ∧ (∀ s, yInit s ∈ erealEffDom (Rstar s)) ∧
      0 < μ ∧ 1 ≤ C ∧ 1 ≤ N ∧ (∀ s, 0 < ρ s) ∧ ∑ s : Unit, ρ s = 1 ∧
      IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
        (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
        (fun s i_s ↦ accTau pE pF K r ρ μ C s /
          (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
        (μ / C) δ X Xhat y ∧
      Z.1 ∈ 𝒳 ∧ (∀ s, Z.2 s ∈ erealEffDom (Rstar s)) ∧
      rhsDiv = -4950 ∧
      realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z = -1000 ∧
      rhsDiv < realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z := by
  intro 𝒳 pE pF μ M C F F' K Rstar wX wY xInit yInit N r N_s ρ δ X Xhat y Z rBar r2Bar r3Bar
    rhsDiv
  have hpE : IsDefiniteSeminorm pE := fun x hx ↦ norm_eq_zero.1 hx
  have hpF : ∀ s, IsDefiniteSeminorm (pF s) := fun _ x hx ↦ norm_eq_zero.1 hx
  have hF : IsSubgradBregmanBounded 𝒳 pE μ M F F' := by
    refine ⟨convex_Icc 0 1, by norm_num [μ], by norm_num [M], fun x hx x' hx' ↦ ?_⟩
    have hdiff : F x - F x' - ⟪F' x', x - x'⟫_ℝ = 1000 * (x - x') ^ 2 := by
      dsimp only [F, F']; simp only [RCLike.inner_apply, conj_trivial]; ring
    have habs : |x - x'| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩
    rw [hdiff, show pE (x - x') = |x - x'| by simp [pE], sq_abs]
    refine ⟨?_, ?_⟩
    · dsimp only [μ]; nlinarith [sq_nonneg (x - x')]
    · dsimp only [M]; nlinarith [abs_nonneg (x - x'), sq_abs (x - x')]
  have hdomR : ∀ s : Unit, erealEffDom (Rstar s) = Set.univ := fun _ ↦ by
    ext u; simp [erealEffDom_def, Rstar]
  have hr1 : weightedRateMoment r ρ 1 = 1 := by rw [weightedRateMoment_def]; simp [r, ρ]
  have hr2 : weightedRateMoment r ρ 2 = 1 := by rw [weightedRateMoment_def]; simp [r, ρ]
  have hr3 : weightedRateMoment r ρ 3 = 1 := by rw [weightedRateMoment_def]; simp [r, ρ]
  have hθ0 : accTheta r ρ 0 = 2 := by rw [accTheta_def, hr1, hr2]; norm_num
  have hθ1 : accTheta r ρ 1 = 3 := by rw [accTheta_def, hr1, hr2]; norm_num
  have hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
      (fun s i_s ↦ accTau pE pF K r ρ μ C s /
        (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
      (μ / C) δ X Xhat y := by
    refine ⟨fun _ ↦ by simp [N, r, N_s], fun _ _ ↦ by simp [X, Xhat, xInit],
      fun _ _ _ ↦ by simp [y, yInit], fun s i_s _ ↦ ?_, fun k _ ↦ ?_⟩
    · rw [hdomR s]; refine ⟨Set.mem_univ _, fun y_s _ ↦ ?_⟩
      have hτ_nn : 0 ≤ accTau pE pF K r ρ μ C s /
          ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) :=
        div_nonneg (by rw [accTau_def, hr2]; have := dualAdjointOpNorm_nonneg hpE (hpF s) (K s)
                       norm_num [r, C, μ, ρ]; positivity)
          (Finset.sum_nonneg fun i _ ↦ by rw [accTheta_def, hr1, hr2]; positivity)
      simp only [K, Rstar, EReal.toReal_zero, zero_apply, smul_zero, neg_zero, inner_zero_left,
        zero_add, wY, y, bregmanDivergence_halfNormSq, sub_zero]
      simpa using mul_nonneg hτ_nn (show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖y_s‖ ^ 2 by positivity)
    · have hKadj : ∀ (v : PiLp 2 (fun _ : Unit ↦ ℝ)) (z : ℝ),
          ⟪(blockDiagOp K).adjoint v, z⟫_ℝ = 0 := fun v z ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left]
        have hz : blockDiagOp K z = 0 := by ext s; simp [blockDiagOp_apply, K]
        change ⟪v, blockDiagOp K z⟫_ℝ = 0; rw [hz, inner_zero_right]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun u _ ↦ ?_⟩
      change primalSubproblemObj F wX K (dualGlobalVec r y k) (accEtaBlock r ρ μ C k)
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (Xhat (k : ℤ)) ≤
        primalSubproblemObj F wX K (dualGlobalVec r y k) (accEtaBlock r ρ μ C k)
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) u -
          (μ / C + ∑ s : Unit, accEtaBlock r ρ μ C k s) * bregmanDivergence wX u (X (k : ℤ)) +
          δ k u
      rw [primalSubproblemObj_apply, primalSubproblemObj_apply]
      simp only [hKadj, Fintype.sum_unique, X, Xhat, wX, bregmanDivergence_halfNormSq, F, μ, C, δ,
        sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg u]
  have hrhs_val : rhsDiv = -4950 := by
    simp only [rhsDiv, rBar, r2Bar, r3Bar, N, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.cast_zero, Nat.cast_one, hθ0, hθ1, hr1, hr2, hr3, μ, C, wX,
      bregmanDivergence_halfNormSq, Z, xInit, δ, Fintype.univ_punit, Finset.sum_singleton, wY,
      yInit, PiLp.zero_apply, sub_zero, norm_zero]
    norm_num
  have hgap_val :
      realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z = -1000 := by
    have herg_x : (ergodicOutput N r (accTheta r ρ) Xhat y).1 = 0 := by
      simp [ergodicOutput_def, Xhat]
    have hK1 : blockDiagOp K 1 = 0 := by ext s; simp [blockDiagOp_apply, K]
    simp only [realDualityGap_def, herg_x, hK1, F, Rstar, EReal.toReal_zero,
      Fintype.univ_punit, Finset.sum_singleton, Z, map_zero, inner_zero_left]
    norm_num
  refine ⟨hpE, hpF, hF, isDistanceGeneratingFun_halfNormSq (convex_Icc 0 1),
    by simpa only [C] using isBregmanQuadBounded_halfNormSq 𝒳,
    fun s ↦ by rw [hdomR s]; exact convexOn_const 0 convex_univ,
    fun _ _ ↦ by simp [Rstar],
    fun s ↦ by rw [hdomR s]; exact isDistanceGeneratingFun_halfNormSq convex_univ,
    ⟨by norm_num [xInit], by norm_num [xInit]⟩,
    fun s ↦ by rw [hdomR s]; exact Set.mem_univ _, by norm_num [μ], by norm_num [C],
    by norm_num [N], fun _ ↦ by norm_num [ρ], by simp [ρ], hseq,
    ⟨by norm_num [Z], by norm_num [Z]⟩,
    fun s ↦ by rw [hdomR s]; exact Set.mem_univ _, hrhs_val, hgap_val, ?_⟩
  rw [hrhs_val, hgap_val]; norm_num

end NegDeltaCounterexample

/-! ### 3. Algorithm 1 + Gradient Sliding Trajectory Existence -/

section TrajectoryExistence

private lemma multiTimescaleExtrap_congr_lt {S E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : S → ℕ} {α : S → ℕ → ℝ} {θ : ℤ → ℝ}
    {X₁ X₂ Xhat₁ Xhat₂ : ℤ → E} {s : S} {i_s m : ℕ} (hrm : r s * i_s ≤ m)
    (hX : ∀ k' : ℤ, k' < (m : ℤ) → X₁ k' = X₂ k')
    (hXhat : ∀ k' : ℤ, k' < (m : ℤ) → Xhat₁ k' = Xhat₂ k') :
    multiTimescaleExtrap r α θ X₁ Xhat₁ s i_s = multiTimescaleExtrap r α θ X₂ Xhat₂ s i_s := by
  simp only [multiTimescaleExtrap_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.1 hi; rw [hXhat _ (by omega), hX _ (by omega)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.1 hi; rw [hX _ (by omega)]

/-- Existence of a coupled `Algorithm 1` + `Algorithm 2` (generalized gradient sliding) trajectory
`(u_gs, X, Xhat, y)` whenever primal mirror steps and dual scaled Bregman steps are solvable. -/
theorem exists_mtpdhg_gs_seq {S E : Type*} [Fintype S] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Y : S → Type*}
    [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)] [∀ s, CompleteSpace (Y s)]
    {𝒳 : Set E} {wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit : E} {yInit : ∀ s, Y s} {N T : ℕ} {r N_s : S → ℕ}
    {α : S → ℕ → ℝ} {θ : ℤ → ℝ} {η_ks : ℕ → S → ℝ} {τ_s : S → ℕ → ℝ} {β lam : ℕ → ℕ → ℝ}
    (hwX : HasExactPrimalMirrorStep 𝒳 wX)
    (hdual_sol : ∀ s, ∀ i_s ∈ Finset.range (N_s s), ∀ yBar ∈ erealEffDom (Rstar s), ∀ g : Y s,
      ∃ yStar ∈ erealEffDom (Rstar s), ∀ y_s ∈ erealEffDom (Rstar s),
        ⟪g, yStar⟫_ℝ + (Rstar s yStar).toReal + τ_s s i_s * bregmanDivergence (wY s) yStar yBar ≤
        ⟪g, y_s⟫_ℝ + (Rstar s y_s).toReal + τ_s s i_s * bregmanDivergence (wY s) y_s yBar)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hη_pos : ∀ k ∈ Finset.range (N + 1), 0 < ∑ s : S, η_ks k s)
    (hβ_pos : ∀ k ∈ Finset.range (N + 1), ∀ t ∈ Finset.Icc 1 T, 0 < β k t)
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s)) :
    ∃ (u_gs : ℕ → ℕ → E) (X Xhat : ℤ → E) (y : ∀ s, ℤ → Y s),
      (∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit) ∧
      (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s) ∧
      (∀ s, ∀ i_s ∈ Finset.range (N_s s),
        let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), θ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
        let g_s : Y s := -(Θ_s⁻¹ • K s (multiTimescaleExtrap r α θ X Xhat s i_s))
        y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
          ∀ y_s ∈ erealEffDom (Rstar s),
            ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
              τ_s s i_s * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
            ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
              τ_s s i_s * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1))) ∧
      (∀ k ∈ Finset.range (N + 1),
        X (k : ℤ) ∈ 𝒳 ∧ X (k : ℤ) = u_gs k T ∧
          IsGradientSlidingSeq 𝒳 wX F' Finset.univ (η_ks k)
            ((blockDiagOp K).adjoint (dualGlobalVec r y k))
            (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
            (β k) (lam k) (u_gs k) (Xhat (k : ℤ))) := by
  classical
  let dualAt (X Xhat : ℤ → E) (y : ∀ s, ℤ → Y s) (s : S) (i_s : ℕ) (v : Y s) : Prop :=
    let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), θ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
    let g_s : Y s := -(Θ_s⁻¹ • K s (multiTimescaleExtrap r α θ X Xhat s i_s))
    v ∈ erealEffDom (Rstar s) ∧ ∀ y_s ∈ erealEffDom (Rstar s),
      ⟪g_s, v⟫_ℝ + (Rstar s v).toReal + τ_s s i_s * bregmanDivergence (wY s) v (y s ((i_s : ℤ) - 1))
        ≤ ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
          τ_s s i_s * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1))
  have hprefix : ∀ m ≤ N + 1,
      ∃ (u_gs : ℕ → ℕ → E) (X Xhat : ℤ → E) (y : ∀ s, ℤ → Y s),
        (∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit) ∧
        (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s) ∧
        (∀ s, ∀ i_s : ℕ, r s * i_s < m → dualAt X Xhat y s i_s (y s (i_s : ℤ))) ∧
        (∀ k : ℕ, k < m → X (k : ℤ) ∈ 𝒳 ∧ X (k : ℤ) = u_gs k T ∧
          IsGradientSlidingSeq 𝒳 wX F' Finset.univ (η_ks k)
            ((blockDiagOp K).adjoint (dualGlobalVec r y k))
            (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
            (β k) (lam k) (u_gs k) (Xhat (k : ℤ))) := by
    intro m; induction m with
    | zero =>
      intro _
      exact ⟨fun _ _ ↦ xInit, fun _ ↦ xInit, fun _ ↦ xInit, fun s _ ↦ yInit s,
        fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ rfl, fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
        fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm1
      obtain ⟨u_gs, X, Xhat, y, hinitX, hinitY, hdual_m, hgs_m⟩ := ih (Nat.le_of_succ_le hm1)
      have hstep_dual : ∀ s : S, ∃ yStar : Y s, r s ∣ m → dualAt X Xhat y s (m / r s) yStar := by
        intro s; by_cases hdvd : r s ∣ m
        · obtain ⟨hr, -, hEq⟩ := hrNs s
          have hmul_j : r s * (m / r s) = m := Nat.mul_div_cancel' hdvd
          have hj_lt : m / r s < N_s s := Nat.lt_of_mul_lt_mul_left (by omega : r s * (m / r s) < _)
          have hyPrev : y s (((m / r s : ℕ) : ℤ) - 1) ∈ erealEffDom (Rstar s) := by
            cases hj : m / r s with
            | zero => rw [hinitY s _ (by omega)]; exact hyInit s
            | succ p =>
              rw [show (((p + 1 : ℕ) : ℤ) - 1) = (p : ℤ) by push_cast; ring]
              exact (hdual_m s p (by have : r s * (p + 1) = m := by rw [← hj]; exact hmul_j
                                     nlinarith)).1
          let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), θ ((r s : ℤ) * ((m / r s : ℕ) : ℤ) + (i : ℤ))
          obtain ⟨yStar, hyStar, hmin⟩ := hdual_sol s (m / r s) (Finset.mem_range.2 hj_lt) _ hyPrev
            (-(Θ_s⁻¹ • K s (multiTimescaleExtrap r α θ X Xhat s (m / r s))))
          exact ⟨yStar, fun _ ↦ ⟨hyStar, hmin⟩⟩
        · exact ⟨yInit s, fun h ↦ absurd h hdvd⟩
      choose yStar hyStar using hstep_dual
      let y' : ∀ s, ℤ → Y s := fun s i' ↦
        if r s ∣ m ∧ i' = ((m / r s : ℕ) : ℤ) then yStar s else y s i'
      have hy'_eq : ∀ s, ∀ i' : ℤ, (∀ hd : r s ∣ m, i' ≠ ((m / r s : ℕ) : ℤ)) →
          y' s i' = y s i' := fun s i' hne ↦ by
        dsimp only [y']; split_ifs with h
        · exact absurd h.2 (hne h.1)
        · rfl
      have hdualVec_lt : ∀ k < m, dualGlobalVec r y' k = dualGlobalVec r y k := fun k hk ↦ by
        ext s; simp only [dualGlobalVec_apply, dualBlockGlobalVal_apply]
        refine hy'_eq s _ fun hd heq ↦ ?_
        have h1 : r s * (m / r s) = m := Nat.mul_div_cancel' hd
        have h2 : r s * (k / r s) ≤ k := Nat.mul_div_le k (r s)
        rw [Int.ofNat.inj heq, h1] at h2; omega
      have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.2 hm1
      obtain ⟨u_m, xHat_m, hgs_step⟩ := exists_isGradientSlidingSeq hwX F' Finset.univ
        (hη_pos m hm_mem) ((blockDiagOp K).adjoint (dualGlobalVec r y' m))
        (fun s ↦ X ((m : ℤ) - (r s : ℤ))) (X ((m : ℤ) - 1)) T (hβ_pos m hm_mem) (lam m)
      let u_gs' : ℕ → ℕ → E := fun k ↦ if k = m then u_m else u_gs k
      let X' : ℤ → E := fun k' ↦ if k' = (m : ℤ) then u_m T else X k'
      let Xhat' : ℤ → E := fun k' ↦ if k' = (m : ℤ) then xHat_m else Xhat k'
      have hX'_lt : ∀ k' : ℤ, k' < (m : ℤ) → X' k' = X k' := fun k' hk' ↦ by
        dsimp only [X']; split_ifs with h
        · omega
        · rfl
      have hXhat'_lt : ∀ k' : ℤ, k' < (m : ℤ) → Xhat' k' = Xhat k' := fun k' hk' ↦ by
        dsimp only [Xhat']; split_ifs with h
        · omega
        · rfl
      refine ⟨u_gs', X', Xhat', y',
        fun k' hk' ↦ by rw [hX'_lt k' (by omega), hXhat'_lt k' (by omega)]; exact hinitX k' hk',
        fun s i' hi' ↦ by
          rw [hy'_eq s i' (fun _ ↦ by have : (0 : ℤ) ≤ ((m / r s : ℕ) : ℤ) := Int.natCast_nonneg _
                                      omega)]
          exact hinitY s i' hi',
        fun s i_s hi_s ↦ ?_, fun k hk ↦ ?_⟩
      · have hextrap := multiTimescaleExtrap_congr_lt (α := α) (θ := θ) (Nat.le_of_lt_succ hi_s)
          hX'_lt hXhat'_lt
        by_cases hlt : r s * i_s < m
        · have hne1 : ∀ hd : r s ∣ m, (i_s : ℤ) ≠ ((m / r s : ℕ) : ℤ) := fun hd heq ↦ by
            have h1 := Int.ofNat.inj heq; have h2 := Nat.mul_div_cancel' hd; rw [h1, h2] at hlt
            omega
          have hne2 : ∀ hd : r s ∣ m, (i_s : ℤ) - 1 ≠ ((m / r s : ℕ) : ℤ) := fun hd heq ↦ by
            have h1 : i_s = m / r s + 1 := by omega
            have h2 := Nat.mul_div_cancel' hd; have h3 := (hrNs s).1; nlinarith
          dsimp only [dualAt]; rw [hextrap, hy'_eq s _ hne1,
            hy'_eq s _ hne2]; exact hdual_m s i_s hlt
        · have heq_m : r s * i_s = m := by omega
          have hdvd : r s ∣ m := ⟨i_s, heq_m.symm⟩
          have hi_eq : i_s = m / r s := by rw [← heq_m, Nat.mul_div_cancel_left _ (hrNs s).1]
          dsimp only [dualAt]
          rw [hextrap, show y' s (i_s : ℤ) = yStar s by simp [y', hdvd, hi_eq],
            hy'_eq s _ (fun _ ↦ by omega)]
          simpa only [← hi_eq] using hyStar s hdvd
      · by_cases hk_lt : k < m
        · have hdel : (fun s ↦ X' ((k : ℤ) - (r s : ℤ))) = fun s ↦ X ((k : ℤ) - (r s : ℤ)) :=
            funext fun s ↦ hX'_lt _ (by have := (hrNs s).1; omega)
          rw [hX'_lt (k : ℤ) (by omega), hXhat'_lt (k : ℤ) (by omega), hdel,
            hX'_lt _ (by omega), hdualVec_lt k hk_lt]
          simpa only [u_gs', Nat.ne_of_lt hk_lt, ↓reduceIte] using hgs_m k hk_lt
        · have hkm : k = m := by omega
          subst hkm
          have hprev_mem : X ((k : ℤ) - 1) ∈ 𝒳 := by
            cases k with
            | zero =>
              rw [show ((0 : ℕ) : ℤ) - 1 = -1 by ring, (hinitX (-1) (by omega)).1]; exact hxInit
            | succ p =>
              rw [show ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) by push_cast; ring]
              exact (hgs_m p (Nat.lt_succ_self p)).1
          have hdel : (fun s ↦ X' ((k : ℤ) - (r s : ℤ))) = fun s ↦ X ((k : ℤ) - (r s : ℤ)) :=
            funext fun s ↦ hX'_lt _ (by have := (hrNs s).1; omega)
          refine ⟨by simp only [X', ↓reduceIte]; exact hgs_step.iter_mem hprev_mem le_rfl,
            by simp only [X', u_gs', ↓reduceIte], ?_⟩
          rw [hdel, hX'_lt _ (by omega)]; simpa only [u_gs', Xhat', ↓reduceIte] using hgs_step
  obtain ⟨u_gs, X, Xhat, y, hinitX, hinitY, hdual_all, hgs_all⟩ := hprefix (N + 1) le_rfl
  exact ⟨u_gs, X, Xhat, y, hinitX, hinitY, fun s i_s hi_s ↦
    hdual_all s i_s (by obtain ⟨hr, -, hEq⟩ := hrNs s
                        rw [hEq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hi_s) hr),
    fun k hk ↦ hgs_all k (Finset.mem_range.1 hk)⟩

end TrajectoryExistence

/-! ### 4. Shared 3-Agent 2-Block Multi-Timescale Concrete Setup & Non-Vacuity Witnesses -/

section DistributedNonVacuity

private def wU0 : PiLp 2 (fun _ : Fin 3 ↦ ℝ) :=
  (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]
private def wU1 : PiLp 2 (fun _ : Fin 3 ↦ ℝ) :=
  (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)]
private def wK : Fin 2 → PiLp 2 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] ℝ := ![innerSL ℝ wU0, innerSL ℝ wU1]
private def wXbar : Set ℝ := Set.Icc (-1 : ℝ) 1
private def wF : Fin 3 → ℝ → ℝ := fun v x ↦ (1 / 2 : ℝ) * x ^ 2 + (wU0 v + 2 * wU1 v) * x
private def wF' : Fin 3 → ℝ → ℝ := fun v x ↦ x + (wU0 v + 2 * wU1 v)
private def wR : Fin 2 → ℕ := ![1, 2]
private def wA : Fin 2 → ℝ := ![1, 2]
private def wX0 : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm ![1, 0, -1]
private def wRstar (m : ℝ) : ℝ → EReal :=
  TauCeti.fenchelConjugate (innerₗ ℝ) (scaledDualNormEReal (normSeminorm ℝ ℝ) m)

private lemma wU0_norm : ‖wU0‖ = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ‖wU0‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [wU0, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs, neg_sq, div_pow, hs2]; norm_num
  nlinarith [norm_nonneg wU0]

private lemma wU1_norm : ‖wU1‖ = 1 := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq : ‖wU1‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [wU1, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs, neg_sq, div_pow, hs6]; norm_num
  nlinarith [norm_nonneg wU1]

private lemma wU0_inner_wU1 : ⟪wU0, wU1⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [wU0, wU1, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial]; ring

private lemma wU0_inner_eval (X : PiLp 2 (fun _ : Fin 3 ↦ ℝ)) :
    ⟪wU0, X⟫_ℝ = (X 0 - X 1) / Real.sqrt 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [wU0, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial]; ring

private lemma wU1_inner_eval (X : PiLp 2 (fun _ : Fin 3 ↦ ℝ)) :
    ⟪wU1, X⟫_ℝ = (X 0 + X 1 - 2 * X 2) / Real.sqrt 6 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [wU1, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial]; ring

private lemma innerSL_adjoint_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E) (y : ℝ) : (innerSL ℝ u).adjoint y = y • u :=
  ext_inner_left ℝ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial, inner_smul_right, real_inner_comm]

private lemma innerSL_norm_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) : ‖innerSL ℝ u‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [innerSL_apply_apply, Real.norm_eq_abs, one_mul]
    exact (abs_real_inner_le_norm u x).trans_eq (by rw [hu, one_mul])
  · have h := ContinuousLinearMap.le_opNorm (innerSL ℝ u) u
    rw [hu, mul_one, innerSL_apply_apply, real_inner_self_eq_norm_sq, hu, one_pow,
      Real.norm_eq_abs, abs_of_pos zero_lt_one] at h; exact h

private lemma innerSL_blockProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E} (hu : ‖u‖ = 1) (x : E) :
    ((innerSL ℝ u).adjoint ∘L
      ((innerSL ℝ u) ∘L (innerSL ℝ u).adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L (innerSL ℝ u)) x = ⟪u, x⟫_ℝ • u := by
  have hA : (innerSL ℝ u) ∘L (innerSL ℝ u).adjoint = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [innerSL_adjoint_apply, hu]
  have hmp : ((innerSL ℝ u) ∘L (innerSL ℝ u).adjoint).moorePenrose
      (Submodule.isClosed_of_finiteDimensional _) = ContinuousLinearMap.id ℝ ℝ := by
    rw [hA]
    exact (((ContinuousLinearMap.id ℝ ℝ).eq_moorePenrose_iff_isMoorePenroseInverse
      (Submodule.isClosed_of_finiteDimensional _) (ContinuousLinearMap.id ℝ ℝ)).1
      ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩).symm
  change (innerSL ℝ u).adjoint (((innerSL ℝ u) ∘L (innerSL ℝ u).adjoint).moorePenrose
    (Submodule.isClosed_of_finiteDimensional _) (innerSL ℝ u x)) = ⟪u, x⟫_ℝ • u
  rw [hmp, ContinuousLinearMap.id_apply, innerSL_apply_apply, innerSL_adjoint_apply]

private lemma wK_hasConsensusKernel : HasConsensusKernel (blockDiagOp wK) := by
  intro X
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro hX
    have hk0 : wK 0 X = 0 := by
      simpa only [blockDiagOp_apply, PiLp.zero_apply] using
        congrArg (fun W : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ W 0) hX
    have hk1 : wK 1 X = 0 := by
      simpa only [blockDiagOp_apply, PiLp.zero_apply] using
        congrArg (fun W : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ W 1) hX
    simp only [wK, Matrix.cons_val_zero, Matrix.cons_val_one, innerSL_apply_apply] at hk0 hk1
    rw [wU0_inner_eval, div_eq_zero_iff] at hk0; rw [wU1_inner_eval, div_eq_zero_iff] at hk1
    have h01 : X 0 = X 1 := by
      rcases hk0 with h | h
      · linarith
      · exact absurd h hs2.ne'
    have h12 : X 1 = X 2 := by
      rcases hk1 with h | h
      · linarith
      · exact absurd h hs6.ne'
    intro v v'; fin_cases v <;> fin_cases v' <;> simp [h01, h12]
  · intro hconst; ext s; fin_cases s
    · change innerSL ℝ wU0 X = 0
      rw [innerSL_apply_apply, wU0_inner_eval, hconst 0 1, sub_self, zero_div]
    · change innerSL ℝ wU1 X = 0
      rw [innerSL_apply_apply, wU1_inner_eval, hconst 0 2, hconst 1 2]; ring

private lemma wK_orth : ∀ s s' : Fin 2, s ≠ s' → wK s ∘L (wK s').adjoint = 0 := by
  intro s s' hne; fin_cases s <;> fin_cases s'
  · exact absurd rfl hne
  · ext; change innerSL ℝ wU0 ((innerSL ℝ wU1).adjoint 1) = 0
    rw [innerSL_adjoint_apply, innerSL_apply_apply, one_smul, wU0_inner_wU1]
  · ext; change innerSL ℝ wU1 ((innerSL ℝ wU0).adjoint 1) = 0
    rw [innerSL_adjoint_apply, innerSL_apply_apply, one_smul, real_inner_comm, wU0_inner_wU1]
  · exact absurd rfl hne

private lemma wK_norm_pos : ∀ s : Fin 2, 0 < ‖wK s‖ := fun s ↦ by
  fin_cases s
  · change 0 < ‖innerSL ℝ wU0‖; rw [innerSL_norm_one wU0_norm]; exact zero_lt_one
  · change 0 < ‖innerSL ℝ wU1‖; rw [innerSL_norm_one wU1_norm]; exact zero_lt_one

private lemma wK_ne : ∀ s : Fin 2, ∃ Z : PiLp 2 (fun _ : Fin 3 ↦ ℝ),
    ((wK s).adjoint ∘L (wK s ∘L (wK s).adjoint).moorePenrose
      (Submodule.isClosed_of_finiteDimensional _) ∘L wK s) Z ≠ 0 := fun s ↦ by
  fin_cases s
  · refine ⟨wU0, ?_⟩
    change ((innerSL ℝ wU0).adjoint ∘L ((innerSL ℝ wU0) ∘L (innerSL ℝ wU0).adjoint).moorePenrose
      (Submodule.isClosed_of_finiteDimensional _) ∘L innerSL ℝ wU0) wU0 ≠ 0
    rw [innerSL_blockProj_apply wU0_norm, real_inner_self_eq_norm_sq, wU0_norm, one_pow, one_smul]
    intro h0; have h := wU0_norm; rw [h0, norm_zero] at h; norm_num at h
  · refine ⟨wU1, ?_⟩
    change ((innerSL ℝ wU1).adjoint ∘L ((innerSL ℝ wU1) ∘L (innerSL ℝ wU1).adjoint).moorePenrose
      (Submodule.isClosed_of_finiteDimensional _) ∘L innerSL ℝ wU1) wU1 ≠ 0
    rw [innerSL_blockProj_apply wU1_norm, real_inner_self_eq_norm_sq, wU1_norm, one_pow, one_smul]
    intro h0; have h := wU1_norm; rw [h0, norm_zero] at h; norm_num at h

private lemma wF_subgradBregman :
    ∀ v : Fin 3, IsSubgradBregmanBounded wXbar (normSeminorm ℝ ℝ) 1 6 (wF v) (wF' v) := fun v ↦ by
  refine ⟨convex_Icc (-1) 1, by norm_num, by norm_num, fun x hx x' hx' ↦ ?_⟩
  have hdiff : wF v x - wF v x' - ⟪wF' v x', x - x'⟫_ℝ = (1 / 2 : ℝ) * (x - x') ^ 2 := by
    dsimp only [wF, wF']; simp only [RCLike.inner_apply, conj_trivial]; ring
  have habs : |x - x'| ≤ 2 := abs_le.2 ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩
  rw [hdiff, coe_normSeminorm, Real.norm_eq_abs, sq_abs]
  exact ⟨le_rfl, by nlinarith [abs_nonneg (x - x'), sq_abs (x - x')]⟩

private lemma wF_hetero : wF 0 1 ≠ wF 1 1 := by
  intro h
  simp only [wF, wU0, wU1, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]

private lemma wXstar_min : ∀ X' ∈ liftedConvexSet (V := Fin 3) wXbar,
    (∀ s : Fin 2, wK s X' = 0) → liftedObj wF 0 ≤ liftedObj wF X' := by
  intro X' _ hker
  have hconst := (wK_hasConsensusKernel X').1 (by ext s; simp [blockDiagOp_apply, hker s])
  have h01 : X' 1 = X' 0 := (hconst 0 1).symm; have h02 : X' 2 = X' 0 := (hconst 0 2).symm
  rw [show liftedObj wF 0 = 0 by simp [wF], liftedObj_def, Fin.sum_univ_three, h01, h02]
  simp only [wF, wU0, wU1, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hsimp : (1 / 2 * X' 0 ^ 2 + (1 / Real.sqrt 2 + 2 * (1 / Real.sqrt 6)) * X' 0) +
      (1 / 2 * X' 0 ^ 2 + (-(1 / Real.sqrt 2) + 2 * (1 / Real.sqrt 6)) * X' 0) +
      (1 / 2 * X' 0 ^ 2 + (0 + 2 * -(2 / Real.sqrt 6)) * X' 0) = 3 / 2 * X' 0 ^ 2 := by ring
  rw [hsimp]; positivity

private lemma wF_isBlockFunctionSimilar :
    IsBlockFunctionSimilar wXbar (normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))) wF wA wK := by
  refine ⟨wK_orth, wF', fun v ↦ (wF_subgradBregman v).isSubgradOracleOn, fun s X' _ hker ↦ ?_⟩
  have hconst := (wK_hasConsensusKernel X').1 (by ext s'; simp [blockDiagOp_apply, hker s'])
  have h01 : X' 1 = X' 0 := (hconst 0 1).symm; have h02 : X' 2 = X' 0 := (hconst 0 2).symm
  let ones : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm (fun _ ↦ X' 0)
  have hgrad : liftedSubgrad wF' X' = ones + wU0 + (2 : ℝ) • wU1 := by
    ext v; fin_cases v <;>
      simp [liftedSubgrad_apply, wF', ones, h01, h02, PiLp.add_apply, PiLp.smul_apply] <;> ring
  have h0_ones : ⟪wU0, ones⟫_ℝ = 0 := by rw [wU0_inner_eval]; simp [ones]
  have h1_ones : ⟪wU1, ones⟫_ℝ = 0 := by rw [wU1_inner_eval]; simp [ones]; ring
  have hwU10 : ⟪wU1, wU0⟫_ℝ = 0 := by rw [real_inner_comm]; exact wU0_inner_wU1
  rw [hgrad]; fin_cases s
  · change innerDualNorm (normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ)))
      (((innerSL ℝ wU0).adjoint ∘L ((innerSL ℝ wU0) ∘L (innerSL ℝ wU0).adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L innerSL ℝ wU0)
        (ones + wU0 + (2 : ℝ) • wU1)) ≤ wA 0
    rw [innerSL_blockProj_apply wU0_norm, innerDualNorm_normSeminorm, inner_add_right,
      inner_add_right, h0_ones, real_inner_self_eq_norm_sq, wU0_norm, inner_smul_right,
      wU0_inner_wU1]; simp [wU0_norm, wA]
  · change innerDualNorm (normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ)))
      (((innerSL ℝ wU1).adjoint ∘L ((innerSL ℝ wU1) ∘L (innerSL ℝ wU1).adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L innerSL ℝ wU1)
        (ones + wU0 + (2 : ℝ) • wU1)) ≤ wA 1
    rw [innerSL_blockProj_apply wU1_norm, innerDualNorm_normSeminorm, inner_add_right,
      inner_add_right, h1_ones, hwU10, inner_smul_right, real_inner_self_eq_norm_sq, wU1_norm]
    simp [wU1_norm, wA, norm_smul]

private lemma wF_isGlobalFunctionSimilar :
    IsGlobalFunctionSimilar wXbar (normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))) wF 3 wK := by
  refine ⟨wF', fun v ↦ (wF_subgradBregman v).isSubgradOracleOn, fun X' _ hker ↦ ?_⟩
  have hconst := (wK_hasConsensusKernel X').1 (by ext s'; simp [blockDiagOp_apply, hker s'])
  have h01 : X' 1 = X' 0 := (hconst 0 1).symm; have h02 : X' 2 = X' 0 := (hconst 0 2).symm
  have hproj : (1 - consensusProj (V := Fin 3) (Ebar := ℝ)) (liftedSubgrad wF' X') =
      wU0 + (2 : ℝ) • wU1 := by
    ext v
    have hsum : ∑ i : Fin 3, liftedSubgrad wF' X' i = 3 * X' 0 := by
      rw [Fin.sum_univ_three]
      simp only [liftedSubgrad_apply, wF', h01, h02, wU0, wU1, WithLp.equiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    simp only [sub_apply, one_apply_eq_self, consensusProj_apply, Fintype.card_fin, Nat.cast_ofNat,
      smul_eq_mul, hsum, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    fin_cases v <;> simp [liftedSubgrad_apply, wF', h01, h02]
  rw [hproj, innerDualNorm_normSeminorm]
  calc ‖wU0 + (2 : ℝ) • wU1‖ ≤ ‖wU0‖ + ‖(2 : ℝ) • wU1‖ := norm_add_le _ _
    _ = 3 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), wU0_norm, wU1_norm]; norm_num

private lemma wSigmaK_pos :
    0 < minNonzeroSingularVal (normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ)))
      (normSeminorm ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ))) (blockDiagOp wK) := by
  refine minNonzeroSingularVal_pos isDefiniteSeminorm_normSeminorm
    isDefiniteSeminorm_normSeminorm ⟨wU0, ?_⟩
  change (((blockDiagOp wK).adjoint ∘L _ ∘L blockDiagOp wK) wU0) ≠ 0
  rw [wK_hasConsensusKernel.adjoint_comp_moorePenrose_comp_self]; intro h0
  have hconst := (sub_consensusProj_eq_zero_iff wU0).1 h0 0 2
  simp only [wU0, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val] at hconst
  linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]

private lemma wX0_mem : wX0 ∈ liftedConvexSet (V := Fin 3) wXbar := fun v ↦ by
  fin_cases v <;> simp [wX0, wXbar]

private lemma wX0_DX :
    bregmanDivergence (piSumPotential (fun _ : Fin 3 ↦ halfNormSq)) 0 wX0 ≤ 1 := by
  rw [bregmanDivergence_piSumPotential (fun _ ↦ differentiable_halfNormSq _), Fin.sum_univ_three]
  simp only [bregmanDivergence_halfNormSq, PiLp.zero_apply, zero_sub, norm_neg, wX0,
    WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma wX0_diam : ∀ v : Fin 3, ∀ x ∈ wXbar,
    bregmanDivergence (halfNormSq : ℝ → ℝ) x ((![1, 0, -1] : Fin 3 → ℝ) v) ≤ 2 := fun v x hx ↦ by
  rw [bregmanDivergence_halfNormSq, Real.norm_eq_abs, sq_abs]
  have hv : (![1, 0, -1] : Fin 3 → ℝ) v ∈ wXbar := wX0_mem v
  have habs : |x - (![1, 0, -1] : Fin 3 → ℝ) v| ≤ 2 :=
    abs_le.2 ⟨by linarith [hx.1, hv.2], by linarith [hx.2, hv.1]⟩
  nlinarith [abs_nonneg (x - (![1, 0, -1] : Fin 3 → ℝ) v),
    sq_abs (x - (![1, 0, -1] : Fin 3 → ℝ) v)]

private lemma wPrimal_exact : HasExactPrimalMirrorStep (liftedConvexSet (V := Fin 3) wXbar)
    (piSumPotential (fun _ : Fin 3 ↦ (halfNormSq : ℝ → ℝ))) := by
  have hpot : piSumPotential (fun _ : Fin 3 ↦ (halfNormSq : ℝ → ℝ)) =
      (halfNormSq : PiLp 2 (fun _ : Fin 3 ↦ ℝ) → ℝ) := by
    ext X; rw [piSumPotential_apply, halfNormSq_def, PiLp.norm_sq_eq_of_L2]
    simp only [halfNormSq_def, Finset.mul_sum]
  rw [hpot]
  have hcpt : IsCompact (liftedConvexSet (V := Fin 3) wXbar) := by
    have heq : liftedConvexSet (V := Fin 3) wXbar =
        (WithLp.toLp 2 (V := ∀ _ : Fin 3, ℝ)) '' (Set.pi Set.univ fun _ : Fin 3 ↦ wXbar) := by
      ext X; exact ⟨fun hX ↦ ⟨X.ofLp, fun v _ ↦ hX v, rfl⟩,
        fun ⟨x, hx, h⟩ ↦ h ▸ fun v ↦ hx v (Set.mem_univ v)⟩
    rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  exact hasExactPrimalMirrorStep_halfNormSq_of_isCompact
    ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩ hcpt

private lemma wDual_step_sol {lam : Fin 2 → ℝ} (hlam : ∀ s, 0 ≤ lam s) {N_s : Fin 2 → ℕ}
    {τ_s : Fin 2 → ℕ → ℝ} (hτ_pos : ∀ s, ∀ i_s ∈ Finset.range (N_s s), 0 < τ_s s i_s) :
    ∀ s, ∀ i_s ∈ Finset.range (N_s s), ∀ yBar ∈ erealEffDom (wRstar (lam s)), ∀ g : ℝ,
      ∃ yStar ∈ erealEffDom (wRstar (lam s)), ∀ y_s ∈ erealEffDom (wRstar (lam s)),
        ⟪g, yStar⟫_ℝ + (wRstar (lam s) yStar).toReal +
          τ_s s i_s * bregmanDivergence halfNormSq yStar yBar ≤
        ⟪g, y_s⟫_ℝ + (wRstar (lam s) y_s).toReal +
          τ_s s i_s * bregmanDivergence halfNormSq y_s yBar := by
  intro s i_s hi_s yBar hyBar g
  have hstep := hasExactDualBregmanStep_fenchelConjugate_scaledDualNormEReal
    (isDefiniteSeminorm_normSeminorm (E := ℝ)) (hlam s)
  have hzero : ∀ y : ℝ, wRstar (lam s) y < ⊤ → (wRstar (lam s) y).toReal = 0 := fun y hy ↦ by
    have hy' : normSeminorm ℝ ℝ y ≤ lam s := by
      have hm : y ∈ erealEffDom (wRstar (lam s)) := hy
      rwa [wRstar, erealEffDom_fenchelConjugate_scaledDualNormEReal isDefiniteSeminorm_normSeminorm
        (hlam s)] at hm
    rw [wRstar, fenchelConjugate_scaledDualNormEReal isDefiniteSeminorm_normSeminorm (hlam s),
      ite_eq_left_iff.mpr (fun h ↦ absurd hy' h), EReal.toReal_zero]
  obtain ⟨yStar, hyStar, hmin⟩ :=
    hstep.exists_scaled_of_toReal_eq_zero hzero (hτ_pos s i_s hi_s) hyBar g
  exact ⟨yStar, hyStar, fun y_s hy_s ↦ by dsimp only [wRstar]; linarith [hmin y_s hy_s]⟩

private lemma exists_even_horizon (B : ℝ) :
    ∃ (N : ℕ) (N_s : Fin 2 → ℕ), 1 ≤ N ∧ B ≤ (N : ℝ) ∧
      ∀ s : Fin 2, 1 ≤ wR s ∧ 1 ≤ N_s s ∧ N + 1 = wR s * N_s s := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 1)
  have hm1 : 1 ≤ m := by exact_mod_cast (lt_of_le_of_lt (le_max_right B 1) hm).le
  refine ⟨2 * m - 1, ![2 * m, m], by omega, ?_, fun s ↦ by fin_cases s <;> simp [wR] <;> omega⟩
  have hBm : B < (m : ℝ) := lt_of_le_of_lt (le_max_left B 1) hm
  rw [Nat.cast_sub (by omega)]; push_cast
  linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1]

private lemma wGenConvex_traj {lam ρ : Fin 2 → ℝ} {D_X : ℝ} {xInit : PiLp 2 (fun _ : Fin 3 ↦ ℝ)}
    {N : ℕ} {N_s : Fin 2 → ℕ} (hlam : ∀ s, 0 < lam s) (hρ_pos : ∀ s, 0 < ρ s)
    (hρ_sum : ∑ s : Fin 2, ρ s = 1) (hDX_pos : 0 < D_X)
    (hxInit : xInit ∈ liftedConvexSet (V := Fin 3) wXbar)
    (hrNs : ∀ s, 1 ≤ wR s ∧ 1 ≤ N_s s ∧ N + 1 = wR s * N_s s) (T_req : ℝ) :
    let S_κ := ∑ s' : Fin 2, ‖wK s'‖ * Real.sqrt ((1 / 2 : ℝ) * lam s' ^ 2)
    let η := S_κ * Real.sqrt (8 / (3 * D_X))
    ∃ (T : ℕ) (u_gs : ℕ → ℕ → PiLp 2 (fun _ : Fin 3 ↦ ℝ))
      (X Xhat : ℤ → PiLp 2 (fun _ : Fin 3 ↦ ℝ)) (y : Fin 2 → ℤ → ℝ),
      1 ≤ T ∧ ⌊T_req⌋ ≤ (T : ℤ) ∧ (∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit) ∧
      (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = 0) ∧
      (∀ s, ∀ i_s ∈ Finset.range (N_s s),
        let τ_s : ℝ := 2 * ‖wK s‖ ^ 2 / (ρ s * η)
        let g_s : ℝ := -(((wR s : ℝ))⁻¹ •
          wK s (multiTimescaleExtrap wR (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s))
        y s (i_s : ℤ) ∈ erealEffDom (wRstar (lam s)) ∧
          ∀ y_s ∈ erealEffDom (wRstar (lam s)),
            ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (wRstar (lam s) (y s (i_s : ℤ))).toReal +
              τ_s * bregmanDivergence halfNormSq (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
            ⟪g_s, y_s⟫_ℝ + (wRstar (lam s) y_s).toReal +
              τ_s * bregmanDivergence halfNormSq y_s (y s ((i_s : ℤ) - 1))) ∧
      (∀ k ∈ Finset.range (N + 1), X (k : ℤ) = u_gs k T ∧
          IsGradientSlidingSeq (liftedConvexSet (V := Fin 3) wXbar)
            (piSumPotential (fun _ : Fin 3 ↦ halfNormSq)) (liftedSubgrad wF') Finset.univ
            (fun s ↦ η * ρ s) ((blockDiagOp wK).adjoint (dualGlobalVec wR y k))
            (fun s ↦ X ((k : ℤ) - (wR s : ℤ))) (X ((k : ℤ) - 1)) T
            (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ))) := by
  intro S_κ η
  obtain ⟨T, hT_gt⟩ := exists_nat_gt (max T_req 1)
  have hT1 : 1 ≤ T := by exact_mod_cast (lt_of_le_of_lt (le_max_right T_req 1) hT_gt).le
  have hS_pos : 0 < S_κ := Finset.sum_pos (fun s _ ↦
    mul_pos (wK_norm_pos s) (Real.sqrt_pos.2 (by have := hlam s; positivity))) Finset.univ_nonempty
  have hη_pos : 0 < η := mul_pos hS_pos (Real.sqrt_pos.2 (by positivity))
  obtain ⟨u_gs, X, Xhat, y, hinitX, hinitY, hdual, hgs⟩ := exists_mtpdhg_gs_seq
    (𝒳 := liftedConvexSet (V := Fin 3) wXbar)
    (wX := piSumPotential (fun _ : Fin 3 ↦ (halfNormSq : ℝ → ℝ))) (F' := liftedSubgrad wF')
    (K := wK) (Rstar := fun s ↦ wRstar (lam s)) (wY := fun _ ↦ halfNormSq)
    (xInit := xInit) (yInit := fun _ ↦ (0 : ℝ)) (N := N) (T := T) (r := wR) (N_s := N_s)
    (α := fun _ _ ↦ 1) (θ := fun _ ↦ 1) (η_ks := fun _ s ↦ η * ρ s)
    (τ_s := fun s _ ↦ 2 * ‖wK s‖ ^ 2 / (ρ s * η)) (β := fun _ t ↦ (t : ℝ) / 2)
    (lam := fun _ t ↦ (t : ℝ) + 1) wPrimal_exact
    (wDual_step_sol (fun s ↦ (hlam s).le) fun s _ _ ↦ by
      have := wK_norm_pos s; have := hρ_pos s; positivity) hrNs
    (fun _ _ ↦ by rw [← Finset.mul_sum, hρ_sum, mul_one]; exact hη_pos)
    (fun _ _ t ht ↦ by have : 1 ≤ t := (Finset.mem_Icc.1 ht).1; positivity) hxInit
    (fun s ↦ by
      rw [wRstar, erealEffDom_fenchelConjugate_scaledDualNormEReal isDefiniteSeminorm_normSeminorm
        (hlam s).le]; simp [(hlam s).le])
  refine ⟨T, u_gs, X, Xhat, y, hT1, Int.floor_le_iff.2 (by
      have := (le_max_left T_req 1).trans hT_gt.le; exact_mod_cast (by linarith : T_req < (T : ℝ) +
        1)),
    hinitX, hinitY, fun s i_s hi_s ↦ ?_, fun k hk ↦ (hgs k hk).2⟩
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hdual s i_s hi_s

private lemma wStrongConvex_traj {lam ρ : Fin 2 → ℝ} {xInit : PiLp 2 (fun _ : Fin 3 ↦ ℝ)}
    {N : ℕ} {N_s : Fin 2 → ℕ} (hlam : ∀ s, 0 < lam s) (hρ_pos : ∀ s, 0 < ρ s)
    (hρ_sum : ∑ s : Fin 2, ρ s = 1) (hxInit : xInit ∈ liftedConvexSet (V := Fin 3) wXbar)
    (hrNs : ∀ s, 1 ≤ wR s ∧ 1 ≤ N_s s ∧ N + 1 = wR s * N_s s) (hN1 : 1 ≤ N) (T_div_req : ℝ) :
    ∃ (T : ℕ) (u_gs : ℕ → ℕ → PiLp 2 (fun _ : Fin 3 ↦ ℝ))
      (X Xhat : ℤ → PiLp 2 (fun _ : Fin 3 ↦ ℝ)) (y : Fin 2 → ℤ → ℝ),
      1 ≤ T ∧ T_div_req ≤ (T : ℝ) / (N : ℝ) ∧
      (∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit) ∧
      (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = 0) ∧
      (∀ s, ∀ i_s ∈ Finset.range (N_s s),
        let τ_s : ℝ := ‖wK s‖ ^ 2 / ρ s * (4 * (wR s : ℝ) * weightedRateMoment wR ρ 1 * 1 / 1)
        let Θ_s : ℝ := ∑ i ∈ Finset.range (wR s),
          accTheta wR ρ ((wR s : ℤ) * (i_s : ℤ) + (i : ℤ))
        let g_s : ℝ := -(Θ_s⁻¹ •
          wK s (multiTimescaleExtrap wR (fun _ _ ↦ 1) (accTheta wR ρ) X Xhat s i_s))
        y s (i_s : ℤ) ∈ erealEffDom (wRstar (lam s)) ∧
          ∀ y_s ∈ erealEffDom (wRstar (lam s)),
            ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (wRstar (lam s) (y s (i_s : ℤ))).toReal +
              (τ_s / Θ_s) * bregmanDivergence halfNormSq (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
            ⟪g_s, y_s⟫_ℝ + (wRstar (lam s) y_s).toReal +
              (τ_s / Θ_s) * bregmanDivergence halfNormSq y_s (y s ((i_s : ℤ) - 1))) ∧
      (∀ k ∈ Finset.range (N + 1), X (k : ℤ) = u_gs k T ∧
          IsGradientSlidingSeq (liftedConvexSet (V := Fin 3) wXbar)
            (piSumPotential (fun _ : Fin 3 ↦ halfNormSq)) (liftedSubgrad wF') Finset.univ
            (accEtaBlock wR ρ 1 1 k) ((blockDiagOp wK).adjoint (dualGlobalVec wR y k))
            (fun s ↦ X ((k : ℤ) - (wR s : ℤ))) (X ((k : ℤ) - 1)) T
            (fun t ↦ ((t : ℝ) + 1) * 1 / (2 * accEta wR ρ 1 1 k * 1) + ((t : ℝ) - 1) / 2)
            (fun t ↦ (t : ℝ)) (u_gs k) (Xhat (k : ℤ))) := by
  obtain ⟨T, hT_gt⟩ := exists_nat_gt (max (T_div_req * (N : ℝ)) 1)
  have hT1 : 1 ≤ T := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ 1) hT_gt).le
  have hr_ge1 : ∀ s, 1 ≤ wR s := fun s ↦ (hrNs s).1
  have hr1_pos : 0 < weightedRateMoment wR ρ 1 := by
    linarith [weightedRateMoment_one_ge_one hr_ge1 (fun s ↦ (hρ_pos s).le) hρ_sum]
  have hr2_pos : 0 < weightedRateMoment wR ρ 2 :=
    lt_of_lt_of_le hr1_pos (weightedRateMoment_one_le_two hr_ge1 (fun s ↦ (hρ_pos s).le))
  have hη_k_pos : ∀ k : ℕ, 0 < accEta wR ρ 1 1 k := fun k ↦ by rw [accEta_def]; positivity
  have hΘ_pos : ∀ s (i_s : ℕ),
      0 < ∑ i ∈ Finset.range (wR s), accTheta wR ρ ((wR s : ℤ) * (i_s : ℤ) + (i : ℤ)) := by
    intro s i_s; refine Finset.sum_pos (fun i _ ↦ ?_) ⟨0, Finset.mem_range.2 (hr_ge1 s)⟩
    rw [show (wR s : ℤ) * (i_s : ℤ) + (i : ℤ) = ((wR s * i_s + i : ℕ) : ℤ) by push_cast; ring]
    exact accTheta_pos_nat hr_ge1 (fun s' ↦ (hρ_pos s').le) hρ_sum (wR s * i_s + i)
  obtain ⟨u_gs, X, Xhat, y, hinitX, hinitY, hdual, hgs⟩ := exists_mtpdhg_gs_seq
    (𝒳 := liftedConvexSet (V := Fin 3) wXbar)
    (wX := piSumPotential (fun _ : Fin 3 ↦ (halfNormSq : ℝ → ℝ))) (F' := liftedSubgrad wF')
    (K := wK) (Rstar := fun s ↦ wRstar (lam s)) (wY := fun _ ↦ halfNormSq)
    (xInit := xInit) (yInit := fun _ ↦ (0 : ℝ)) (N := N) (T := T) (r := wR) (N_s := N_s)
    (α := fun _ _ ↦ 1) (θ := accTheta wR ρ) (η_ks := accEtaBlock wR ρ 1 1)
    (τ_s := fun s i_s ↦ ‖wK s‖ ^ 2 / ρ s * (4 * (wR s : ℝ) * weightedRateMoment wR ρ 1 * 1 / 1) /
      ∑ i ∈ Finset.range (wR s), accTheta wR ρ ((wR s : ℤ) * (i_s : ℤ) + (i : ℤ)))
    (β := fun k t ↦ ((t : ℝ) + 1) * 1 / (2 * accEta wR ρ 1 1 k * 1) + ((t : ℝ) - 1) / 2)
    (lam := fun _ t ↦ (t : ℝ)) wPrimal_exact
    (wDual_step_sol (fun s ↦ (hlam s).le) fun s i_s _ ↦ by
      have := wK_norm_pos s; have := hρ_pos s; have := hr_ge1 s; have := hΘ_pos s i_s; positivity)
    hrNs
    (fun k _ ↦ by simp only [accEtaBlock_def, ← Finset.mul_sum, hρ_sum, mul_one]; exact hη_k_pos k)
    (fun k _ t ht ↦ by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 (Finset.mem_Icc.1 ht).1
      have := hη_k_pos k
      linarith [show 0 < ((t : ℝ) + 1) * 1 / (2 * accEta wR ρ 1 1 k * 1) by positivity])
    hxInit (fun s ↦ by
      rw [wRstar, erealEffDom_fenchelConjugate_scaledDualNormEReal isDefiniteSeminorm_normSeminorm
        (hlam s).le]; simp [(hlam s).le])
  exact ⟨T, u_gs, X, Xhat, y, hT1,
    (le_div_iff₀ (Nat.cast_pos.2 (by omega))).2 ((le_max_left _ 1).trans hT_gt.le),
    hinitX, hinitY, hdual, fun k hk ↦ (hgs k hk).2⟩

private lemma wLocal_gs_init {η₀ : ℝ} (hη₀ : 0 < η₀) (T0_req : ℝ) :
    ∃ (T₀ : ℕ) (u₀ : Fin 3 → ℕ → ℝ) (xInit : Fin 3 → ℝ),
      1 ≤ T₀ ∧ T0_req ≤ (T₀ : ℝ) ∧
      (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm xInit ∈ liftedConvexSet (V := Fin 3) wXbar ∧
      ∀ v : Fin 3, IsGradientSlidingSeq wXbar (halfNormSq : ℝ → ℝ) (wF' v) {()} (fun _ ↦ η₀)
        (0 : ℝ) (fun _ ↦ (![1, 0, -1] : Fin 3 → ℝ) v) ((![1, 0, -1] : Fin 3 → ℝ) v) T₀
        (fun t ↦ ((t : ℝ) + 1) * 1 / (2 * η₀ * 1) + ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u₀ v) (xInit v) := by
  obtain ⟨T₀, hT0_gt⟩ := exists_nat_gt (max T0_req 1)
  have hT01 : 1 ≤ T₀ := by exact_mod_cast (lt_of_le_of_lt (le_max_right T0_req 1) hT0_gt).le
  have hwXbar : HasExactPrimalMirrorStep wXbar (halfNormSq : ℝ → ℝ) :=
    hasExactPrimalMirrorStep_halfNormSq_of_isCompact ⟨0, ⟨by norm_num, by norm_num⟩⟩ isCompact_Icc
  choose u₀ xInit hgs₀ using fun v : Fin 3 ↦ exists_isGradientSlidingSeq hwXbar (wF' v) {()}
    (η_i := fun _ ↦ η₀) (by simp [hη₀]) 0
    (fun _ ↦ (![1, 0, -1] : Fin 3 → ℝ) v) ((![1, 0, -1] : Fin 3 → ℝ) v) T₀
    (β := fun t ↦ ((t : ℝ) + 1) * 1 / (2 * η₀ * 1) + ((t : ℝ) - 1) / 2)
    (fun t ht ↦ by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 (Finset.mem_Icc.1 ht).1
      linarith [show 0 < ((t : ℝ) + 1) * 1 / (2 * η₀ * 1) by positivity]) (fun t ↦ (t : ℝ))
  refine ⟨T₀, u₀, xInit, hT01, (le_max_left T0_req 1).trans hT0_gt.le, fun v ↦ ?_, hgs₀⟩
  exact (hgs₀ v).mem_domain (convex_Icc (-1) 1) (fun t _ ↦ Nat.cast_nonneg t)
    (Finset.sum_pos (fun t ht ↦ Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1)
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT01⟩⟩)

/-- Non-degenerate 3-agent (`V = Fin 3`), 2-block (`S = Fin 2`), multi-timescale (`r = ![1, 2]`)
joint-hypothesis non-vacuity witness for `distributed_general_convex_convergence_global`
(`Corollary 4.2(1)`, both `(1a)` and `(1b)` with `ε = 1`, `ξ = 1`, `aHat1 = 3`, `μ = 1`,
`M_f = 6`, `D_X = 1`). -/
theorem nonvacuity_distributed_general_convex_global :
    let Xbar : Set ℝ := Set.Icc (-1 : ℝ) 1
    let pE := normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))
    let r : Fin 2 → ℕ := ![1, 2]
    ∃ (f f' : Fin 3 → ℝ → ℝ) (K : Fin 2 → PiLp 2 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] ℝ)
      (xInit : PiLp 2 (fun _ : Fin 3 ↦ ℝ)),
      f 0 1 ≠ f 1 1 ∧ xInit ≠ 0 ∧ (∀ s, 0 < ‖K s‖) ∧
      (∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ ℝ) 1 6 (f v) (f' v)) ∧
      HasConsensusKernel (blockDiagOp K) ∧ IsGlobalFunctionSimilar Xbar pE f 3 K ∧
      xInit ∈ liftedConvexSet (V := Fin 3) Xbar ∧
      bregmanDivergence (piSumPotential (fun _ : Fin 3 ↦ halfNormSq)) 0 xInit ≤ 1 ∧
      let σ_K := minNonzeroSingularVal pE (normSeminorm ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
        (blockDiagOp K)
      let ρ : Fin 2 → ℝ := fun s ↦ ‖K s‖ / ∑ s' : Fin 2, ‖K s'‖
      ∀ lam : ℝ, (lam = (1 + 3) / σ_K ∨ lam = (1 + 1) * 3 / σ_K) →
        ∃ (N T : ℕ) (N_s : Fin 2 → ℕ) (u_gs : ℕ → ℕ → PiLp 2 (fun _ : Fin 3 ↦ ℝ))
          (X Xhat : ℤ → PiLp 2 (fun _ : Fin 3 ↦ ℝ)) (y : Fin 2 → ℤ → ℝ),
          (∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s) ∧ 1 ≤ T ∧
          (∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit) ∧
          (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = 0) ∧
          (∀ k ∈ Finset.range (N + 1),
            let η := (∑ s' : Fin 2, ‖K s'‖ * Real.sqrt ((1 / 2 : ℝ) * lam ^ 2)) *
              Real.sqrt (8 / (3 * 1))
            X (k : ℤ) = u_gs k T ∧ IsGradientSlidingSeq (liftedConvexSet (V := Fin 3) Xbar)
              (piSumPotential (fun _ : Fin 3 ↦ halfNormSq)) (liftedSubgrad f') Finset.univ
              (fun s ↦ η * ρ s) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
              (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
              (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ))) ∧
          (lam = (1 + 3) / σ_K →
            IsEpsDeltaSolution (liftedConvexSet (V := Fin 3) Xbar) (liftedObj f) pE 0 1 (1 / 1)
              (ergodicOutput N r (fun _ ↦ 1) Xhat y).1) ∧
          (lam = (1 + 1) * 3 / σ_K →
            IsEpsDeltaSolution (liftedConvexSet (V := Fin 3) Xbar) (liftedObj f) pE 0
              (1 * (1 + 1 / 1)) 0
              (consensusProj (V := Fin 3) (Ebar := ℝ)
                (ergodicOutput N r (fun _ ↦ 1) Xhat y).1)) := by
  let pE := normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))
  let σ_K := minNonzeroSingularVal pE (normSeminorm ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
    (blockDiagOp wK)
  let ρ : Fin 2 → ℝ := fun s ↦ ‖wK s‖ / ∑ s' : Fin 2, ‖wK s'‖
  let rBar : ℝ := ∑ s : Fin 2, (wR s : ℝ) * ρ s
  have hS_pos : 0 < ∑ s' : Fin 2, ‖wK s'‖ :=
    Finset.sum_pos (fun s _ ↦ wK_norm_pos s) Finset.univ_nonempty
  have hρ_pos : ∀ s : Fin 2, 0 < ρ s := fun s ↦ div_pos (wK_norm_pos s) hS_pos
  have hρ_sum : ∑ s : Fin 2, ρ s = 1 := by
    dsimp only [ρ]; rw [← Finset.sum_div, div_self hS_pos.ne']
  have hX0_ne : wX0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun Z : PiLp 2 (fun _ : Fin 3 ↦ ℝ) ↦ Z 0) h; simp [wX0] at h0
  refine ⟨wF, wF', wK, wX0, wF_hetero, hX0_ne, wK_norm_pos, wF_subgradBregman,
    wK_hasConsensusKernel, wF_isGlobalFunctionSimilar, wX0_mem, wX0_DX, fun lam hlam_eq ↦ ?_⟩
  have hlam : 0 < lam := by
    rcases hlam_eq with rfl | rfl <;> exact div_pos (by norm_num) wSigmaK_pos
  let B1 := 2 * Real.sqrt 3 * rBar * ((∑ s : Fin 2, ‖wK s‖) / σ_K * (1 + 3)) * Real.sqrt 1 / 1
  let B2 := 2 * Real.sqrt 3 * rBar * ((1 + 1) * (∑ s : Fin 2, ‖wK s‖) * 3 / σ_K) * Real.sqrt 1 / 1
  obtain ⟨N, N_s, -, hBN, hrNs⟩ := exists_even_horizon (max B1 B2)
  let S_κ := ∑ s' : Fin 2, ‖wK s'‖ * Real.sqrt ((1 / 2 : ℝ) * lam ^ 2)
  let T_req := 4 * (Real.sqrt (Fintype.card (Fin 3)) * 6) ^ 2 * (N + 1 : ℝ) / (rBar * S_κ ^ 2)
  obtain ⟨T, u_gs, X, Xhat, y, hT1, hT_fl, hinitX, hinitY, hdual, hgs⟩ :=
    wGenConvex_traj (lam := fun _ ↦ lam) (fun _ ↦ hlam) hρ_pos hρ_sum zero_lt_one wX0_mem hrNs T_req
  have hconv := distributed_general_convex_convergence_global (V := Fin 3) (S := Fin 2)
    (by norm_num) (convex_Icc (-1) 1) (μ := 1) (M_f := 6) (D_X := 1) (aHat1 := 3) (ε := 1)
    (ξ := 1) (lam := lam) (xInit := wX0) (Xstar := 0) (N := N) (T := T) (r := wR) (N_s := N_s)
    wF_subgradBregman wK_hasConsensusKernel wF_isGlobalFunctionSimilar
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun s ↦ map_zero (wK s)) wXstar_min wX0_mem
    zero_lt_one wX0_DX zero_lt_one zero_lt_one hlam.le hrNs wK_norm_pos hT1 hT_fl hinitX hinitY
    hdual hgs
  exact ⟨N, T, N_s, u_gs, X, Xhat, y, hrNs, hT1, hinitX, hinitY, hgs,
    fun h1 ↦ hconv.1 h1 ((le_max_left B1 B2).trans hBN),
    fun h2 ↦ hconv.2 (by norm_num) h2 ((le_max_right B1 B2).trans hBN)⟩

/-- Non-degenerate 3-agent (`V = Fin 3`), 2-block (`S = Fin 2`), multi-timescale (`r = ![1, 2]`)
joint-hypothesis non-vacuity witness for `distributed_general_convex_convergence_block`
(`Corollary 4.2(2)`, both `(2a)` and `(2b)` with `ε = 1`, `ξ = 1`, `a = ![1, 2]`, `μ = 1`,
`M_f = 6`, `D_X = 1`). -/
theorem nonvacuity_distributed_general_convex_block :
    let Xbar : Set ℝ := Set.Icc (-1 : ℝ) 1
    let pE := normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))
    let r : Fin 2 → ℕ := ![1, 2]; let a : Fin 2 → ℝ := ![1, 2]
    ∃ (f f' : Fin 3 → ℝ → ℝ) (K : Fin 2 → PiLp 2 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] ℝ)
      (xInit : PiLp 2 (fun _ : Fin 3 ↦ ℝ)),
      f 0 1 ≠ f 1 1 ∧ xInit ≠ 0 ∧ (∀ s, 0 < ‖K s‖) ∧
      (∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ ℝ) 1 6 (f v) (f' v)) ∧
      HasConsensusKernel (blockDiagOp K) ∧ IsBlockFunctionSimilar Xbar pE f a K ∧
      xInit ∈ liftedConvexSet (V := Fin 3) Xbar ∧
      bregmanDivergence (piSumPotential (fun _ : Fin 3 ↦ halfNormSq)) 0 xInit ≤ 1 ∧
      let σ_s : Fin 2 → ℝ := fun s ↦ minNonzeroSingularVal pE (normSeminorm ℝ ℝ) (K s)
      ∀ lam : Fin 2 → ℝ, ((∀ s, lam s = (1 + a s) / σ_s s) ∨
          (∀ s, lam s = (1 + 1) * a s / σ_s s)) →
        ∃ (N T : ℕ) (N_s : Fin 2 → ℕ) (u_gs : ℕ → ℕ → PiLp 2 (fun _ : Fin 3 ↦ ℝ))
          (X Xhat : ℤ → PiLp 2 (fun _ : Fin 3 ↦ ℝ)) (y : Fin 2 → ℤ → ℝ),
          (∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s) ∧ 1 ≤ T ∧
          (∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit) ∧
          (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = 0) ∧
          (∀ k ∈ Finset.range (N + 1),
            let S_κ := ∑ s' : Fin 2, ‖K s'‖ * Real.sqrt ((1 / 2 : ℝ) * lam s' ^ 2)
            let ρ : Fin 2 → ℝ := fun s' ↦ ‖K s'‖ * Real.sqrt ((1 / 2 : ℝ) * lam s' ^ 2) / S_κ
            let η := S_κ * Real.sqrt (8 / (3 * 1))
            X (k : ℤ) = u_gs k T ∧ IsGradientSlidingSeq (liftedConvexSet (V := Fin 3) Xbar)
              (piSumPotential (fun _ : Fin 3 ↦ halfNormSq)) (liftedSubgrad f') Finset.univ
              (fun s ↦ η * ρ s) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
              (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
              (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ))) ∧
          ((∀ s, lam s = (1 + a s) / σ_s s) →
            IsEpsDeltaSolution (liftedConvexSet (V := Fin 3) Xbar) (liftedObj f) pE 0 1 (1 / 1)
              (ergodicOutput N r (fun _ ↦ 1) Xhat y).1) ∧
          ((∀ s, lam s = (1 + 1) * a s / σ_s s) →
            IsEpsDeltaSolution (liftedConvexSet (V := Fin 3) Xbar) (liftedObj f) pE 0
              (1 * (1 + 1 / 1)) 0
              (consensusProj (V := Fin 3) (Ebar := ℝ)
                (ergodicOutput N r (fun _ ↦ 1) Xhat y).1)) := by
  let pE := normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))
  let σ_s : Fin 2 → ℝ := fun s ↦ minNonzeroSingularVal pE (normSeminorm ℝ ℝ) (wK s)
  have hσ_pos : ∀ s : Fin 2, 0 < σ_s s := fun s ↦
    minNonzeroSingularVal_pos isDefiniteSeminorm_normSeminorm isDefiniteSeminorm_normSeminorm
      (wK_ne s)
  have ha_pos : ∀ s : Fin 2, 0 < wA s := fun s ↦ by fin_cases s <;> norm_num [wA]
  have hX0_ne : wX0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun Z : PiLp 2 (fun _ : Fin 3 ↦ ℝ) ↦ Z 0) h; simp [wX0] at h0
  refine ⟨wF, wF', wK, wX0, wF_hetero, hX0_ne, wK_norm_pos, wF_subgradBregman,
    wK_hasConsensusKernel, wF_isBlockFunctionSimilar, wX0_mem, wX0_DX, fun lam hlam_eq ↦ ?_⟩
  have hlam : ∀ s, 0 < lam s := fun s ↦ by
    rcases hlam_eq with h | h
    · rw [h s]; exact div_pos (add_pos zero_lt_one (ha_pos s)) (hσ_pos s)
    · rw [h s]; exact div_pos (mul_pos (by norm_num) (ha_pos s)) (hσ_pos s)
  let S_κ := ∑ s' : Fin 2, ‖wK s'‖ * Real.sqrt ((1 / 2 : ℝ) * lam s' ^ 2)
  let ρ : Fin 2 → ℝ := fun s ↦ ‖wK s‖ * Real.sqrt ((1 / 2 : ℝ) * lam s ^ 2) / S_κ
  let rBar : ℝ := ∑ s : Fin 2, (wR s : ℝ) * ρ s
  have hS_pos : 0 < S_κ := Finset.sum_pos (fun s _ ↦
    mul_pos (wK_norm_pos s) (Real.sqrt_pos.2 (by have := hlam s; positivity))) Finset.univ_nonempty
  have hρ_pos : ∀ s, 0 < ρ s := fun s ↦ div_pos
    (mul_pos (wK_norm_pos s) (Real.sqrt_pos.2 (by have := hlam s; positivity))) hS_pos
  have hρ_sum : ∑ s : Fin 2, ρ s = 1 := by
    dsimp only [ρ]; rw [← Finset.sum_div, div_self hS_pos.ne']
  let B1 := 2 * Real.sqrt 3 * rBar * (∑ s : Fin 2, (1 + wA s) * (‖wK s‖ / σ_s s)) * Real.sqrt 1 / 1
  let B2 := 2 * Real.sqrt 3 * rBar * ((1 + 1) * ∑ s : Fin 2, wA s * (‖wK s‖ / σ_s s)) *
    Real.sqrt 1 / 1
  obtain ⟨N, N_s, -, hBN, hrNs⟩ := exists_even_horizon (max B1 B2)
  let T_req := 4 * (Real.sqrt (Fintype.card (Fin 3)) * 6) ^ 2 * (N + 1 : ℝ) / (rBar * S_κ ^ 2)
  obtain ⟨T, u_gs, X, Xhat, y, hT1, hT_fl, hinitX, hinitY, hdual, hgs⟩ :=
    wGenConvex_traj hlam hρ_pos hρ_sum zero_lt_one wX0_mem hrNs T_req
  have hconv := distributed_general_convex_convergence_block (V := Fin 3) (S := Fin 2)
    (convex_Icc (-1) 1) (μ := 1) (M_f := 6) (D_X := 1) (a := wA) (ε := 1) (ξ := 1) (lam := lam)
    (xInit := wX0) (Xstar := 0) (N := N) (T := T) (r := wR) (N_s := N_s) wF_subgradBregman
    wK_hasConsensusKernel wK_ne wF_isBlockFunctionSimilar (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun s ↦ map_zero (wK s)) wXstar_min wX0_mem zero_lt_one wX0_DX zero_lt_one zero_lt_one
    (fun s ↦ (hlam s).le) hrNs wK_norm_pos hT1 hT_fl hinitX hinitY hdual hgs
  exact ⟨N, T, N_s, u_gs, X, Xhat, y, hrNs, hT1, hinitX, hinitY, hgs,
    fun h1 ↦ hconv.1 h1 ((le_max_left B1 B2).trans hBN),
    fun h2 ↦ hconv.2 ha_pos h2 ((le_max_right B1 B2).trans hBN)⟩

/-- Non-degenerate 3-agent (`V = Fin 3`), 2-block (`S = Fin 2`), multi-timescale (`r = ![1, 2]`)
joint-hypothesis non-vacuity witness for `distributed_strongly_convex_convergence_global`
(`Corollary 4.4(1)`, witnessing local GS initialization `hgs₀` and both `(1a)` and `(1b)` with
`ε = 1`, `ξ = 1`, `aHat1 = 3`, `μ = 1`, `M_f = 6`, `D_x0 = 2`). -/
theorem nonvacuity_distributed_strongly_convex_global :
    let Xbar : Set ℝ := Set.Icc (-1 : ℝ) 1
    let pE := normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))
    let r : Fin 2 → ℕ := ![1, 2]
    let η₀ : ℝ := ((3 : ℝ) ^ 2 / 1 / 2) / ((Fintype.card (Fin 3) : ℝ) * 2)
    ∃ (f f' : Fin 3 → ℝ → ℝ) (K : Fin 2 → PiLp 2 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] ℝ)
      (T₀ : ℕ) (u₀_init : Fin 3 → ℕ → ℝ) (xInit : Fin 3 → ℝ),
      f 0 1 ≠ f 1 1 ∧ 1 ≤ T₀ ∧ (∀ s, 0 < ‖K s‖) ∧
      (∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ ℝ) 1 6 (f v) (f' v)) ∧
      HasConsensusKernel (blockDiagOp K) ∧ IsGlobalFunctionSimilar Xbar pE f 3 K ∧
      (∀ v : Fin 3, IsGradientSlidingSeq Xbar (halfNormSq : ℝ → ℝ) (f' v) {()} (fun _ ↦ η₀)
        (0 : ℝ) (fun _ ↦ (![1, 0, -1] : Fin 3 → ℝ) v) ((![1, 0, -1] : Fin 3 → ℝ) v) T₀
        (fun t ↦ ((t : ℝ) + 1) * 1 / (2 * η₀ * 1) + ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u₀_init v) (xInit v)) ∧
      let σ_K := minNonzeroSingularVal pE (normSeminorm ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
        (blockDiagOp K)
      let ρ : Fin 2 → ℝ := fun s ↦ ‖K s‖ / ∑ s' : Fin 2, ‖K s'‖
      ∀ lam : ℝ, (lam = (1 + 3) / σ_K ∨ lam = (1 + 1) * 3 / σ_K) →
        ∃ (N T : ℕ) (N_s : Fin 2 → ℕ) (u_gs : ℕ → ℕ → PiLp 2 (fun _ : Fin 3 ↦ ℝ))
          (X Xhat : ℤ → PiLp 2 (fun _ : Fin 3 ↦ ℝ)) (y : Fin 2 → ℤ → ℝ),
          1 ≤ N ∧ 1 ≤ T ∧ (∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s) ∧
          (∀ k' : ℤ, k' < 0 → X k' = (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm xInit ∧
            Xhat k' = (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm xInit) ∧
          (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = 0) ∧
          (∀ k ∈ Finset.range (N + 1), X (k : ℤ) = u_gs k T ∧
            IsGradientSlidingSeq (liftedConvexSet (V := Fin 3) Xbar)
              (piSumPotential (fun _ : Fin 3 ↦ halfNormSq)) (liftedSubgrad f') Finset.univ
              (accEtaBlock r ρ 1 1 k) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
              (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
              (fun t ↦ ((t : ℝ) + 1) * 1 / (2 * accEta r ρ 1 1 k * 1) + ((t : ℝ) - 1) / 2)
              (fun t ↦ (t : ℝ)) (u_gs k) (Xhat (k : ℤ))) ∧
          (lam = (1 + 3) / σ_K →
            IsEpsDeltaSolution (liftedConvexSet (V := Fin 3) Xbar) (liftedObj f) pE 0 1 (1 / 1)
              (ergodicOutput N r (accTheta r ρ) Xhat y).1) ∧
          (lam = (1 + 1) * 3 / σ_K →
            IsEpsDeltaSolution (liftedConvexSet (V := Fin 3) Xbar) (liftedObj f) pE 0
              (1 * (1 + 1 / 1)) 0
              (consensusProj (V := Fin 3) (Ebar := ℝ)
                (ergodicOutput N r (accTheta r ρ) Xhat y).1)) := by
  let pE := normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))
  let σ_K := minNonzeroSingularVal pE (normSeminorm ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
    (blockDiagOp wK)
  let ρ : Fin 2 → ℝ := fun s ↦ ‖wK s‖ / ∑ s' : Fin 2, ‖wK s'‖
  let rBar := weightedRateMoment wR ρ 1; let r2Bar := weightedRateMoment wR ρ 2
  let r3Bar := weightedRateMoment wR ρ 3
  let rFac := Real.sqrt (r3Bar / rBar ^ 3 + 7 * (r2Bar / rBar ^ 2) ^ 2)
  have hS_pos : 0 < ∑ s' : Fin 2, ‖wK s'‖ :=
    Finset.sum_pos (fun s _ ↦ wK_norm_pos s) Finset.univ_nonempty
  have hρ_pos : ∀ s : Fin 2, 0 < ρ s := fun s ↦ div_pos (wK_norm_pos s) hS_pos
  have hρ_sum : ∑ s : Fin 2, ρ s = 1 := by
    dsimp only [ρ]; rw [← Finset.sum_div, div_self hS_pos.ne']
  let η₀ : ℝ := ((3 : ℝ) ^ 2 / 1 / 2) / ((Fintype.card (Fin 3) : ℝ) * 2)
  obtain ⟨T₀, u₀_init, xInit, hT01, hT0_low, hxInit_mem, hgs₀⟩ := wLocal_gs_init
    (show 0 < η₀ by positivity)
    (8 * (6 : ℝ) ^ 2 * (Fintype.card (Fin 3) : ℝ) / ((3 : ℝ) ^ 2 / 1 * 1))
  refine ⟨wF, wF', wK, T₀, u₀_init, xInit, wF_hetero, hT01, wK_norm_pos, wF_subgradBregman,
    wK_hasConsensusKernel, wF_isGlobalFunctionSimilar, hgs₀, fun lam hlam_eq ↦ ?_⟩
  have hlam : 0 < lam := by
    rcases hlam_eq with rfl | rfl <;> exact div_pos (by norm_num) wSigmaK_pos
  let B1 := 2 * rBar * (rFac * 3 + (∑ s : Fin 2, ‖wK s‖) / σ_K * (1 + 3)) / Real.sqrt (1 * 1)
  let B2 := 2 * rBar * (rFac * 3 + (1 + 1) * (∑ s : Fin 2, ‖wK s‖) * 3 / σ_K) / Real.sqrt (1 * 1)
  obtain ⟨N, N_s, hN1, hBN, hrNs⟩ := exists_even_horizon (max B1 B2)
  let D_1 := 1 ^ 2 * (r2Bar / rBar) ^ 2 / (2 * (Real.sqrt (Fintype.card (Fin 3)) * 6) ^ 2 * 1 ^ 2) *
    (4 * (3 : ℝ) ^ 2 / 1 ^ 2)
  obtain ⟨T, u_gs, X, Xhat, y, hT1, hT_div, hinitX, hinitY, hdual, hgs⟩ :=
    wStrongConvex_traj (lam := fun _ ↦ lam) (fun _ ↦ hlam) hρ_pos hρ_sum hxInit_mem hrNs hN1
      (max (5 / Real.sqrt D_1) (64 * rBar / D_1))
  have hconv := distributed_strongly_convex_convergence_global (V := Fin 3) (S := Fin 2)
    (by norm_num) (convex_Icc (-1) 1) (μ := 1) (M_f := 6) (D_x0 := 2) (η₀ := η₀) (aHat1 := 3)
    (ε := 1) (ξ := 1) (lam := lam) (N := N) (T := T) (T₀ := T₀) (r := wR) (N_s := N_s)
    (Xstar := 0) (x₀ := ![1, 0, -1]) (xInit := xInit) (u₀ := u₀_init) wF_subgradBregman zero_lt_one
    (by norm_num) (by norm_num) hN1 hT1 hT01 wK_hasConsensusKernel wF_isGlobalFunctionSimilar
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun s ↦ map_zero (wK s)) wXstar_min wX0_mem wX0_diam
    (by norm_num) hT0_low rfl hgs₀ zero_lt_one zero_lt_one hlam.le hrNs wK_norm_pos hT_div hinitX
    hinitY hdual hgs
  exact ⟨N, T, N_s, u_gs, X, Xhat, y, hN1, hT1, hrNs, hinitX, hinitY, hgs,
    fun h1 ↦ hconv.1 h1 ((le_max_left B1 B2).trans hBN),
    fun h2 ↦ hconv.2 h2 ((le_max_right B1 B2).trans hBN)⟩

/-- Non-degenerate 3-agent (`V = Fin 3`), 2-block (`S = Fin 2`), multi-timescale (`r = ![1, 2]`)
joint-hypothesis non-vacuity witness for `distributed_strongly_convex_convergence_block`
(`Corollary 4.4(2)`, witnessing local GS initialization `hgs₀` and both `(2a)` and `(2b)` with
`ε = 1`, `ξ = 1`, `a = ![1, 2]`, `μ = 1`, `M_f = 6`, `D_x0 = 2`). -/
theorem nonvacuity_distributed_strongly_convex_block :
    let Xbar : Set ℝ := Set.Icc (-1 : ℝ) 1
    let pE := normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))
    let r : Fin 2 → ℕ := ![1, 2]; let a : Fin 2 → ℝ := ![1, 2]
    let η₀ : ℝ := ((∑ s : Fin 2, a s ^ 2) / 1 / 2) / ((Fintype.card (Fin 3) : ℝ) * 2)
    ∃ (f f' : Fin 3 → ℝ → ℝ) (K : Fin 2 → PiLp 2 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] ℝ)
      (T₀ : ℕ) (u₀_init : Fin 3 → ℕ → ℝ) (xInit : Fin 3 → ℝ),
      f 0 1 ≠ f 1 1 ∧ 1 ≤ T₀ ∧ (∀ s, 0 < ‖K s‖) ∧
      (∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ ℝ) 1 6 (f v) (f' v)) ∧
      HasConsensusKernel (blockDiagOp K) ∧ IsBlockFunctionSimilar Xbar pE f a K ∧
      (∀ v : Fin 3, IsGradientSlidingSeq Xbar (halfNormSq : ℝ → ℝ) (f' v) {()} (fun _ ↦ η₀)
        (0 : ℝ) (fun _ ↦ (![1, 0, -1] : Fin 3 → ℝ) v) ((![1, 0, -1] : Fin 3 → ℝ) v) T₀
        (fun t ↦ ((t : ℝ) + 1) * 1 / (2 * η₀ * 1) + ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u₀_init v) (xInit v)) ∧
      let σ_s : Fin 2 → ℝ := fun s ↦ minNonzeroSingularVal pE (normSeminorm ℝ ℝ) (K s)
      ∀ lam : Fin 2 → ℝ, ((∀ s, lam s = (1 + a s) / σ_s s) ∨
          (∀ s, lam s = (1 + 1) * a s / σ_s s)) →
        let S_κ := ∑ s' : Fin 2, ‖K s'‖ * Real.sqrt ((1 / 2 : ℝ) * lam s' ^ 2)
        let ρ : Fin 2 → ℝ := fun s ↦ ‖K s‖ * Real.sqrt ((1 / 2 : ℝ) * lam s ^ 2) / S_κ
        ∃ (N T : ℕ) (N_s : Fin 2 → ℕ) (u_gs : ℕ → ℕ → PiLp 2 (fun _ : Fin 3 ↦ ℝ))
          (X Xhat : ℤ → PiLp 2 (fun _ : Fin 3 ↦ ℝ)) (y : Fin 2 → ℤ → ℝ),
          1 ≤ N ∧ 1 ≤ T ∧ (∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s) ∧
          (∀ k' : ℤ, k' < 0 → X k' = (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm xInit ∧
            Xhat k' = (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm xInit) ∧
          (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = 0) ∧
          (∀ k ∈ Finset.range (N + 1), X (k : ℤ) = u_gs k T ∧
            IsGradientSlidingSeq (liftedConvexSet (V := Fin 3) Xbar)
              (piSumPotential (fun _ : Fin 3 ↦ halfNormSq)) (liftedSubgrad f') Finset.univ
              (accEtaBlock r ρ 1 1 k) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
              (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
              (fun t ↦ ((t : ℝ) + 1) * 1 / (2 * accEta r ρ 1 1 k * 1) + ((t : ℝ) - 1) / 2)
              (fun t ↦ (t : ℝ)) (u_gs k) (Xhat (k : ℤ))) ∧
          ((∀ s, lam s = (1 + a s) / σ_s s) →
            IsEpsDeltaSolution (liftedConvexSet (V := Fin 3) Xbar) (liftedObj f) pE 0 1 (1 / 1)
              (ergodicOutput N r (accTheta r ρ) Xhat y).1) ∧
          ((∀ s, lam s = (1 + 1) * a s / σ_s s) →
            IsEpsDeltaSolution (liftedConvexSet (V := Fin 3) Xbar) (liftedObj f) pE 0
              (1 * (1 + 1 / 1)) 0
              (consensusProj (V := Fin 3) (Ebar := ℝ)
                (ergodicOutput N r (accTheta r ρ) Xhat y).1)) := by
  let pE := normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))
  let σ_s : Fin 2 → ℝ := fun s ↦ minNonzeroSingularVal pE (normSeminorm ℝ ℝ) (wK s)
  have hσ_pos : ∀ s : Fin 2, 0 < σ_s s := fun s ↦
    minNonzeroSingularVal_pos isDefiniteSeminorm_normSeminorm isDefiniteSeminorm_normSeminorm
      (wK_ne s)
  have ha_pos : ∀ s : Fin 2, 0 < wA s := fun s ↦ by fin_cases s <;> norm_num [wA]
  let η₀ : ℝ := ((∑ s : Fin 2, wA s ^ 2) / 1 / 2) / ((Fintype.card (Fin 3) : ℝ) * 2)
  have hη₀_pos : 0 < η₀ := by
    change 0 < ((∑ s : Fin 2, wA s ^ 2) / 1 / 2) / ((Fintype.card (Fin 3) : ℝ) * 2)
    rw [Fin.sum_univ_two]; norm_num [wA]
  obtain ⟨T₀, u₀_init, xInit, hT01, hT0_low, hxInit_mem, hgs₀⟩ := wLocal_gs_init hη₀_pos
    (8 * (6 : ℝ) ^ 2 * (Fintype.card (Fin 3) : ℝ) / ((∑ s : Fin 2, wA s ^ 2) / 1 * 1))
  refine ⟨wF, wF', wK, T₀, u₀_init, xInit, wF_hetero, hT01, wK_norm_pos, wF_subgradBregman,
    wK_hasConsensusKernel, wF_isBlockFunctionSimilar, hgs₀, fun lam hlam_eq ↦ ?_⟩
  have hlam : ∀ s, 0 < lam s := fun s ↦ by
    rcases hlam_eq with h | h
    · rw [h s]; exact div_pos (add_pos zero_lt_one (ha_pos s)) (hσ_pos s)
    · rw [h s]; exact div_pos (mul_pos (by norm_num) (ha_pos s)) (hσ_pos s)
  let S_κ := ∑ s' : Fin 2, ‖wK s'‖ * Real.sqrt ((1 / 2 : ℝ) * lam s' ^ 2)
  let ρ : Fin 2 → ℝ := fun s ↦ ‖wK s‖ * Real.sqrt ((1 / 2 : ℝ) * lam s ^ 2) / S_κ
  let rBar := weightedRateMoment wR ρ 1; let r2Bar := weightedRateMoment wR ρ 2
  let r3Bar := weightedRateMoment wR ρ 3
  let rFac := Real.sqrt (r3Bar / rBar ^ 3 + 7 * (r2Bar / rBar ^ 2) ^ 2)
  let aTilde := Real.sqrt (∑ s : Fin 2, wA s ^ 2)
  have hS_pos : 0 < S_κ := Finset.sum_pos (fun s _ ↦
    mul_pos (wK_norm_pos s) (Real.sqrt_pos.2 (by have := hlam s; positivity))) Finset.univ_nonempty
  have hρ_pos : ∀ s, 0 < ρ s := fun s ↦ div_pos
    (mul_pos (wK_norm_pos s) (Real.sqrt_pos.2 (by have := hlam s; positivity))) hS_pos
  have hρ_sum : ∑ s : Fin 2, ρ s = 1 := by
    dsimp only [ρ]; rw [← Finset.sum_div, div_self hS_pos.ne']
  let B1 := 2 * rBar * (rFac * aTilde + ∑ s : Fin 2, (1 + wA s) * (‖wK s‖ / σ_s s)) /
    Real.sqrt (1 * 1)
  let B2 := 2 * rBar * (rFac * aTilde + (1 + 1) * ∑ s : Fin 2, wA s * (‖wK s‖ / σ_s s)) /
    Real.sqrt (1 * 1)
  obtain ⟨N, N_s, hN1, hBN, hrNs⟩ := exists_even_horizon (max B1 B2)
  let D_1 := 1 ^ 2 * (r2Bar / rBar) ^ 2 / (2 * (Real.sqrt (Fintype.card (Fin 3)) * 6) ^ 2 * 1 ^ 2) *
    (4 * (∑ s : Fin 2, wA s ^ 2) / 1 ^ 2)
  obtain ⟨T, u_gs, X, Xhat, y, hT1, hT_div, hinitX, hinitY, hdual, hgs⟩ :=
    wStrongConvex_traj hlam hρ_pos hρ_sum hxInit_mem hrNs hN1
      (max (5 / Real.sqrt D_1) (64 * rBar / D_1))
  have hconv := distributed_strongly_convex_convergence_block (V := Fin 3) (S := Fin 2)
    (convex_Icc (-1) 1) (μ := 1) (M_f := 6) (D_x0 := 2) (η₀ := η₀) (ε := 1) (ξ := 1) (a := wA)
    (lam := lam) (N := N) (T := T) (T₀ := T₀) (r := wR) (N_s := N_s) (Xstar := 0) (x₀ :=
      ![1, 0, -1])
    (xInit := xInit) (u₀ := u₀_init) wF_subgradBregman zero_lt_one (by norm_num) (by norm_num) hN1
    hT1 hT01 wK_hasConsensusKernel wK_ne wF_isBlockFunctionSimilar
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun s ↦ map_zero (wK s)) wXstar_min wX0_mem wX0_diam
    ha_pos hT0_low rfl hgs₀ zero_lt_one zero_lt_one (fun s ↦ (hlam s).le) hrNs wK_norm_pos hT_div
    hinitX hinitY hdual hgs
  exact ⟨N, T, N_s, u_gs, X, Xhat, y, hN1, hT1, hrNs, hinitX, hinitY, hgs,
    fun h1 ↦ hconv.1 h1 ((le_max_left B1 B2).trans hBN),
    fun h2 ↦ hconv.2 h2 ((le_max_right B1 B2).trans hBN)⟩

end DistributedNonVacuity

end Papers.arxiv_2506_15387
