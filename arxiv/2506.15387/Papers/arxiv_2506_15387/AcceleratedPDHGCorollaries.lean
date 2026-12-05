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

public import Papers.arxiv_2506_15387.AcceleratedPDHG

/-!
# Accelerated Multi-Timescale PDHG: Gradient Sliding and Supremum Gap Corollaries

`Corollary 3.4` (`\label{cor:acc_convergence}`, `main_v2.tex` lines 694–732) and
`Corollary 3.5` (`\label{cor:main_acc}`, `main_v2.tex` lines 737–746) for Accelerated
Multi-Timescale Primal-Dual Hybrid Gradient (`Section 3.3`).

## Main declarations

* `Papers.arxiv_2506_15387.mtpdhg_acc_gradientSliding_bound`,
  `mtpdhg_acc_gradientSliding_erealDualityGap_bound`: `Corollary 3.4`, on `effDom` and on the
  full product `𝒳 × PiLp 2 Y`.
* `Papers.arxiv_2506_15387.mtpdhg_acc_sup_dualityGap_bound`: `Corollary 3.5`.

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Section 3.3:
* `\label{cor:acc_convergence}` (lines 694–732): `mtpdhg_acc_gradientSliding_bound` and
  `mtpdhg_acc_gradientSliding_erealDualityGap_bound`.
* `\label{cor:main_acc}` (lines 737–746): `mtpdhg_acc_sup_dualityGap_bound`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_15387

/-! ### Corollary 3.4 & Corollary 3.5: Accelerated Gradient Sliding & Supremum Gap -/

section AcceleratedCorollaries

variable {S : Type*} [Fintype S] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]

private lemma accTheta_pos_of_pos {r : S → ℕ} {ρ : S → ℝ}
    (hr : ∀ s, 1 ≤ r s) (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_sum : ∑ s : S, ρ s = 1) (k : ℕ) :
    0 < accTheta r ρ (k : ℤ) := by
  have hr1 : 0 < weightedRateMoment r ρ 1 := by
    linarith [weightedRateMoment_one_ge_one hr hρ_nn hρ_sum]
  have hr2 : 0 < weightedRateMoment r ρ 2 :=
    lt_of_lt_of_le hr1 (weightedRateMoment_one_le_two hr hρ_nn)
  rw [accTheta_def]
  exact add_pos_of_nonneg_of_pos (Int.cast_nonneg (Int.natCast_nonneg k)) (by positivity)

private lemma ergodicOutput_dual_mem_effDom_acc
    {𝒳 : Set E} {F : E → ℝ} {K : ∀ s, E →L[ℝ] Y s} {Rstar : ∀ s, Y s → EReal}
    {yInit : ∀ s, Y s} {N : ℕ} {r N_s : S → ℕ} {ρ : S → ℝ}
    {Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hF_conv : ConvexOn ℝ 𝒳 F)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s)
    (hy_step : ∀ s, ∀ i_s ∈ Finset.range (N_s s), y s (i_s : ℤ) ∈ erealEffDom (Rstar s))
    (hXhat_mem : ∀ k ≤ N, Xhat (k : ℤ) ∈ 𝒳) :
    ∀ s, (ergodicOutput N r (accTheta r ρ) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
  have hθ_pos : ∀ k : ℕ, 0 < accTheta r ρ (k : ℤ) :=
    accTheta_pos_of_pos (fun s ↦ (hrNs s).1) hρ_nn hρ_sum
  have hy_dom : ∀ s, ∀ i' : ℤ, i' < (N_s s : ℤ) → y s i' ∈ erealEffDom (Rstar s) := by
    intro s i' hi'
    by_cases hneg : i' < 0
    · rw [hinitY s i' hneg]; exact hyInit s
    · lift i' to ℕ using (by omega)
      exact hy_step s i' (Finset.mem_range.2 (by omega))
  have hyBar_dom : ∀ k ≤ N, ∀ s, (dualGlobalVec r y k).ofLp s ∈ erealEffDom (Rstar s) := by
    intro k hk s
    obtain ⟨hr, -, hEq⟩ := hrNs s
    have hdiv_lt : k / r s < N_s s :=
      (Nat.div_lt_iff_lt_mul hr).2 (by rw [mul_comm, ← hEq]; omega)
    exact hy_dom s ((k / r s : ℕ) : ℤ) (Nat.cast_lt.2 hdiv_lt)
  have hΘ_pos : 0 < ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) :=
    Finset.sum_pos (fun k _ ↦ hθ_pos k) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  have herg := mul_realDualityGap_ergodic_le_sum hF_conv K
    (fun s ↦ convex_epigraph_of_convexOn_toReal (hR_conv s) (hR_bot s))
    hR_bot (θ := fun k ↦ accTheta r ρ (k : ℤ)) (fun k _ ↦ (hθ_pos k).le) hΘ_pos
    hXhat_mem hyBar_dom
  intro s; simpa only [ergodicOutput_def] using herg.2.1 s

/-- **Corollary 3.4 (`\label{cor:acc_convergence}`, `main_v2.tex` lines 694–732)**:
instantiating AMT-PDHG with `T ≥ 1` inner steps of generalized gradient sliding (`Corollary 3.1`)
using `\lambda_t = t`, `\beta_t^k = \frac{(t+1)\mu}{2\eta_k C} + \frac{t-1}{2}`, and
`T / N ≥ \max(5 / \sqrt{D_1}, 64 \overline{r} / D_1)` where
`D_1 = \frac{\mu^2 (\overline{r^2}/\overline{r})^2}{2 M^2 C^2} D_0`, yields
`G(Z^N; Z) ≤ \frac{2}{N(N+1)} \left\{ \frac{\mu(\overline{r^3}/\overline{r} +
5(\overline{r^2}/\overline{r})^2)}{2C} D(X, X^{init}) + \frac{\mu(\overline{r^2}/\overline{r})^2}
{C} D_0 + \frac{4 \overline{r} C}{\mu} \sum_{s=1}^S \frac{\widetilde{\kappa}_s^2 r_s}{\rho_s}
D(y_s, y_s^{init}) \right\}`. -/
theorem mtpdhg_acc_gradientSliding_bound [FiniteDimensional ℝ E] [∀ s, FiniteDimensional ℝ (Y s)]
    {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)}
    {μ M C D_0 : ℝ} {F wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit : E} {yInit : ∀ s, Y s} {N T : ℕ} {r N_s : S → ℕ} {ρ : S → ℝ}
    {u_gs : ℕ → ℕ → E} {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F')
    (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hwX_upper : IsBregmanQuadBounded 𝒳 pE C wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hμ : 0 < μ) (hM : 0 < M) (hC : 1 ≤ C) (hD0 : 0 < D_0) (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hT_low :
      let rBar : ℝ := weightedRateMoment r ρ 1
      let r2Bar : ℝ := weightedRateMoment r ρ 2
      let D_1 : ℝ := μ ^ 2 * (r2Bar / rBar) ^ 2 / (2 * M ^ 2 * C ^ 2) * D_0
      max (5 / Real.sqrt D_1) (64 * rBar / D_1) ≤ (T : ℝ) / (N : ℝ))
    (hinitX : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s)
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let τ_s : ℝ := (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
        (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ)
      let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
      let g_s : Y s := -(Θ_s⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s))
      y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
        ∀ y_s ∈ erealEffDom (Rstar s),
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
            (τ_s / Θ_s) * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
            (τ_s / Θ_s) * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq 𝒳 wX F' Finset.univ (accEtaBlock r ρ μ C k)
          ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ ((t : ℝ) + 1) * μ / (2 * accEta r ρ μ C k * C) + ((t : ℝ) - 1) / 2)
          (fun t ↦ (t : ℝ)) (u_gs k) (Xhat (k : ℤ)))
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) (hZY : ∀ s, Z.2 s ∈ erealEffDom (Rstar s)) :
    let rBar : ℝ := weightedRateMoment r ρ 1
    let r2Bar : ℝ := weightedRateMoment r ρ 2
    let r3Bar : ℝ := weightedRateMoment r ρ 3
    realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      (2 / ((N : ℝ) * ((N : ℝ) + 1))) *
        ((μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
            bregmanDivergence wX Z.1 xInit +
          (μ * (r2Bar / rBar) ^ 2 / C) * D_0 +
          (4 * rBar * C / μ) * ∑ s : S,
            ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
              bregmanDivergence (wY s) (Z.2 s) (yInit s)) := by
  intro rBar r2Bar r3Bar
  have hρ_nn : ∀ s, 0 ≤ ρ s := fun s ↦ (hρ_pos s).le
  have hr_ge1 : ∀ s, 1 ≤ r s := fun s ↦ (hrNs s).1
  have hrBar_ge1 : 1 ≤ rBar := weightedRateMoment_one_ge_one hr_ge1 hρ_nn hρ_sum
  have hrBar_pos : 0 < rBar := by linarith
  have hr2Bar_ge1 : 1 ≤ r2Bar := le_trans hrBar_ge1 (weightedRateMoment_one_le_two hr_ge1 hρ_nn)
  have hr2Bar_pos : 0 < r2Bar := by linarith
  have hC_pos : 0 < C := by linarith
  set q : ℝ := r2Bar / rBar
  have hq_pos : 0 < q := div_pos hr2Bar_pos hrBar_pos
  have hη_pos : ∀ k : ℕ, 0 < accEta r ρ μ C k := fun k ↦ by
    rw [accEta_def]; change 0 < μ / (2 * rBar * C) * ((k : ℝ) + q); positivity
  have hθ_pos : ∀ k : ℕ, 0 < accTheta r ρ (k : ℤ) := accTheta_pos_of_pos hr_ge1 hρ_nn hρ_sum
  let β_fn : ℕ → ℕ → ℝ := fun k t ↦
    ((t : ℝ) + 1) * μ / (2 * accEta r ρ μ C k * C) + ((t : ℝ) - 1) / 2
  let δ : ℕ → E → ℝ := fun k _ ↦
    (2 * M ^ 2 / accEta r ρ μ C k) / ((T : ℝ) * ((T : ℝ) + 1)) *
      ∑ t ∈ Finset.Icc 1 T, (t : ℝ) / β_fn k t
  have hx_nat_mem : ∀ k ≤ N, X (k : ℤ) ∈ 𝒳 := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨hxEq, hgs⟩ := hgs_primal 0 (Finset.mem_range.2 (Nat.succ_pos N))
      have hprev : X ((0 : ℤ) - 1) ∈ 𝒳 := by
        rw [(hinitX ((0 : ℤ) - 1) (by omega)).1]; exact hxInit
      exact hxEq ▸ hgs.iter_mem hprev le_rfl
    | succ m ih =>
      obtain ⟨hxEq, hgs⟩ := hgs_primal (m + 1) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      have hprev : X (((m + 1 : ℕ) : ℤ) - 1) ∈ 𝒳 := by
        have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
        rw [hcast]; exact ih (Nat.le_of_succ_le hk)
      exact hxEq ▸ hgs.iter_mem hprev le_rfl
  let τ : S → ℝ := fun s ↦
    (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s * (4 * (r s : ℝ) * rBar * C / μ)
  have hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
      (fun s i_s ↦
        τ s / (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
      (μ / C) δ X Xhat y := by
    refine ⟨hrNs, hinitX, hinitY, fun s i_s hi_s ↦ hdual s i_s hi_s, fun k hk ↦ ?_⟩
    have hk_le : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    obtain ⟨hxEq, hgs⟩ := hgs_primal k hk
    have hprev : X ((k : ℤ) - 1) ∈ 𝒳 := by
      cases k with
      | zero => rw [(hinitX (((0 : ℕ) : ℤ) - 1) (by omega)).1]; exact hxInit
      | succ m =>
        have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
        rw [hcast]; exact hx_nat_mem m (by omega)
    have hsum_ηk : ∑ s : S, accEtaBlock r ρ μ C k s = accEta r ρ μ C k := by
      simp only [accEtaBlock_def, ← Finset.mul_sum, hρ_sum, mul_one]
    have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, (t : ℝ) :=
      Finset.sum_pos (fun t ht ↦ Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1)
        ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
    have hxHat_mem : Xhat (k : ℤ) ∈ 𝒳 :=
      hgs.mem_domain hF.convexOn.1 (fun t ht ↦ Nat.cast_nonneg t) hlam_pos
    have hgs' := hgs
    rw [← hsum_ηk] at hgs'
    have happrox := satisfiesPrimalApproxProp_of_gradientSliding_stronglyConvex K
      (dualGlobalVec r y k) (fun s ↦ X ((k : ℤ) - (r s : ℤ))) hF hμ hwX hwX_upper
      (fun s ↦ by rw [accEtaBlock_def]; exact mul_nonneg (hη_pos k).le (hρ_nn s))
      (by rw [hsum_ηk]; exact hη_pos k) hprev hT hgs'
    dsimp only at happrox
    rw [hsum_ηk, ← hxEq] at happrox
    exact ⟨hx_nat_mem k hk_le, hxHat_mem, happrox⟩
  have hβ_pos : ∀ k t, 1 ≤ t → 0 < β_fn k t := by
    intro k t ht
    dsimp only [β_fn]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
    have hη_p : 0 < accEta r ρ μ C k := hη_pos k
    have h1 : 0 < ((t : ℝ) + 1) * μ / (2 * accEta r ρ μ C k * C) := by positivity
    linarith
  have hδ_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1 := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hθ_pos k).le ?_
    dsimp only [δ]
    have hη_p : 0 < accEta r ρ μ C k := hη_pos k
    have hT_p : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦ ?_)
    exact div_nonneg (Nat.cast_nonneg t) (hβ_pos k t (Finset.mem_Icc.1 ht).1).le
  have hRHS_nn :
      0 ≤ (μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
          bregmanDivergence wX Z.1 xInit +
        (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
        ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s) := by
    have hr3_nn : 0 ≤ r3Bar / rBar :=
      div_nonneg (Finset.sum_nonneg fun s _ ↦
        mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (hρ_nn s)) hrBar_pos.le
    have hc1_nn : 0 ≤ μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C) := by positivity
    have hdgX_nn : 0 ≤ bregmanDivergence wX Z.1 xInit := hwX.bregmanDivergence_nonneg hZX hxInit
    have hdual_nn : 0 ≤ ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s) :=
      Finset.sum_nonneg fun s _ ↦
        mul_nonneg (by dsimp only [τ]; have := (hρ_pos s).le; positivity)
          ((hwY s).bregmanDivergence_nonneg (hZY s) (hyInit s))
    exact add_nonneg (add_nonneg (mul_nonneg hc1_nn hdgX_nn) hδ_nn) hdual_nn
  have hmain := mtpdhg_acc_dualityGap_bound_of_tau_ge hpE hpF hF hwX hR_conv hR_bot hwY
    hxInit hyInit hμ hC hN hρ_pos hρ_sum (fun _ ↦ le_rfl) hseq hZX hZY hRHS_nn
  dsimp only at hmain
  -- Bound ∑_{k=0}^N θ_k δ_k ≤ (μ q^2 / C) D_0 (main_v2.tex lines 714-728)
  have hinner_k : ∀ k : ℕ,
      (1 / accEta r ρ μ C k) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) / β_fn k t ≤
        (C / μ) * (1 + 4 * ((T : ℝ) - 1) / (1 + ((k : ℝ) + q) / (2 * rBar))) := by
    intro k
    set a_k : ℝ := ((k : ℝ) + q) / (2 * rBar)
    have ha_pos : 0 < a_k := by dsimp only [a_k]; positivity
    have hη_eq : accEta r ρ μ C k = (μ / C) * a_k := by
      rw [accEta_def]
      change (μ / (2 * rBar * C)) * ((k : ℝ) + q) = (μ / C) * (((k : ℝ) + q) / (2 * rBar))
      have hrBar_ne : rBar ≠ 0 := hrBar_pos.ne'
      have hC_ne : C ≠ 0 := hC_pos.ne'
      field_simp
    have hterm_t : ∀ t ∈ Finset.Icc 1 T,
        (1 / accEta r ρ μ C k) * ((t : ℝ) / β_fn k t) =
          (2 * C / μ) * ((t : ℝ) / (((t : ℝ) + 1) + ((t : ℝ) - 1) * a_k)) := by
      intro t ht
      have hβ_ne : β_fn k t ≠ 0 := (hβ_pos k t (Finset.mem_Icc.1 ht).1).ne'
      have hden_pos : 0 < ((t : ℝ) + 1) + ((t : ℝ) - 1) * a_k := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 (Finset.mem_Icc.1 ht).1
        nlinarith
      have hη_ne : accEta r ρ μ C k ≠ 0 := (hη_pos k).ne'
      have ha_ne : a_k ≠ 0 := ha_pos.ne'
      have hμ_ne : μ ≠ 0 := hμ.ne'
      have hC_ne : C ≠ 0 := hC_pos.ne'
      have hβ_eq : β_fn k t = (((t : ℝ) + 1) + ((t : ℝ) - 1) * a_k) / (2 * a_k) := by
        dsimp only [β_fn]; rw [hη_eq]; field_simp
      rw [hη_eq, hβ_eq]; field_simp
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm_t, ← Finset.mul_sum]
    have hsplit_1 : ∑ t ∈ Finset.Icc 1 T,
          ((t : ℝ) / (((t : ℝ) + 1) + ((t : ℝ) - 1) * a_k)) =
        (1 / 2 : ℝ) +
          ∑ t ∈ Finset.Icc 2 T, ((t : ℝ) / (((t : ℝ) + 1) + ((t : ℝ) - 1) * a_k)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
      have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      norm_num
    have htail_t : ∑ t ∈ Finset.Icc 2 T,
          ((t : ℝ) / (((t : ℝ) + 1) + ((t : ℝ) - 1) * a_k)) ≤
        ((T : ℝ) - 1) * (2 / (1 + a_k)) := by
      have hle_t : ∀ t ∈ Finset.Icc 2 T,
          (t : ℝ) / (((t : ℝ) + 1) + ((t : ℝ) - 1) * a_k) ≤ 2 / (1 + a_k) := by
        intro t ht
        have ht2 : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.2 (Finset.mem_Icc.1 ht).1
        have hden1 : 0 < ((t : ℝ) + 1) + ((t : ℝ) - 1) * a_k := by nlinarith
        have hden2 : 0 < 1 + a_k := by linarith
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith
      have hs := Finset.sum_le_sum hle_t
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hs
      have hcard : ((T + 1 - 2 : ℕ) : ℝ) = (T : ℝ) - 1 := by
        have h1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
        have hcast : T + 1 - 2 = T - 1 := by omega
        rw [hcast, Nat.cast_sub hT, Nat.cast_one]
      rw [hcard] at hs
      exact hs
    rw [hsplit_1]
    have hfac_nn : 0 ≤ 2 * C / μ := by positivity
    have halg : (2 * C / μ) * ((1 / 2 : ℝ) + ((T : ℝ) - 1) * (2 / (1 + a_k))) =
        (C / μ) * (1 + 4 * ((T : ℝ) - 1) / (1 + a_k)) := by
      have h1a : 1 + a_k ≠ 0 := by linarith
      field_simp; ring
    nlinarith
  have hδ_sum_le : ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1 ≤
      (μ * q ^ 2 / C) * D_0 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hN1_le_2N : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN; linarith
    have hq_le_2N : q ≤ 2 * (N : ℝ) :=
      weightedRateMoment_two_div_one_le_two_mul hr_ge1
        (fun s ↦ by obtain ⟨-, hNs_p, hEq⟩ := hrNs s; nlinarith) hρ_nn hρ_sum hN
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have hstep_k : ∀ k ∈ Finset.range (N + 1),
        accTheta r ρ (k : ℤ) * δ k Z.1 ≤
          (2 * M ^ 2 * C / μ) *
            (((k : ℝ) + 2 * q) / ((T : ℝ) * ((T : ℝ) + 1)) +
              4 * ((k : ℝ) + 2 * q) /
                ((1 + ((k : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1))) := by
      intro k _
      have hθ_nn : 0 ≤ accTheta r ρ (k : ℤ) := (hθ_pos k).le
      have hM_nn : 0 ≤ 2 * M ^ 2 / ((T : ℝ) * ((T : ℝ) + 1)) := by positivity
      have hik := hinner_k k
      have heq_δ : δ k Z.1 = (2 * M ^ 2 / ((T : ℝ) * ((T : ℝ) + 1))) *
          ((1 / accEta r ρ μ C k) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) / β_fn k t) := by
        dsimp only [δ]
        have hη_ne : accEta r ρ μ C k ≠ 0 := (hη_pos k).ne'
        have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
        have hT1_ne : (T : ℝ) + 1 ≠ 0 := by linarith
        field_simp
      have hmul1 : δ k Z.1 ≤ (2 * M ^ 2 / ((T : ℝ) * ((T : ℝ) + 1))) *
          ((C / μ) * (1 + 4 * ((T : ℝ) - 1) / (1 + ((k : ℝ) + q) / (2 * rBar)))) := by
        rw [heq_δ]; exact mul_le_mul_of_nonneg_left hik hM_nn
      have hT_ratio : ((T : ℝ) - 1) / (T : ℝ) ≤ 1 := by
        rw [div_le_one hT_pos]; linarith
      have ha_pos : 0 < 1 + ((k : ℝ) + q) / (2 * rBar) := by positivity
      have hT1_pos : 0 < (T : ℝ) + 1 := by linarith
      have hbound2 : (2 * M ^ 2 / ((T : ℝ) * ((T : ℝ) + 1))) *
          ((C / μ) * (1 + 4 * ((T : ℝ) - 1) / (1 + ((k : ℝ) + q) / (2 * rBar)))) ≤
          (2 * M ^ 2 * C / μ) *
            (1 / ((T : ℝ) * ((T : ℝ) + 1)) +
              4 / ((1 + ((k : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1))) := by
        have hpre : 0 ≤ 2 * M ^ 2 * C / μ := by positivity
        have h1 : (2 * M ^ 2 / ((T : ℝ) * ((T : ℝ) + 1))) *
            ((C / μ) * (1 + 4 * ((T : ℝ) - 1) / (1 + ((k : ℝ) + q) / (2 * rBar)))) =
            (2 * M ^ 2 * C / μ) *
              (1 / ((T : ℝ) * ((T : ℝ) + 1)) +
                (4 / ((1 + ((k : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1))) *
                  (((T : ℝ) - 1) / (T : ℝ))) := by
          have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
          have hT1_ne : (T : ℝ) + 1 ≠ 0 := hT1_pos.ne'
          have ha_ne : 1 + ((k : ℝ) + q) / (2 * rBar) ≠ 0 := ha_pos.ne'
          have hμ_ne : μ ≠ 0 := hμ.ne'
          field_simp
        rw [h1]
        have h4_nn : 0 ≤ 4 / ((1 + ((k : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1)) := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_of_le_one_right h4_nn hT_ratio) _) hpre
      calc accTheta r ρ (k : ℤ) * δ k Z.1
          ≤ accTheta r ρ (k : ℤ) *
              ((2 * M ^ 2 * C / μ) *
                (1 / ((T : ℝ) * ((T : ℝ) + 1)) +
                  4 / ((1 + ((k : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (le_trans hmul1 hbound2) hθ_nn
        _ = (2 * M ^ 2 * C / μ) *
              (((k : ℝ) + 2 * q) / ((T : ℝ) * ((T : ℝ) + 1)) +
                4 * ((k : ℝ) + 2 * q) /
                  ((1 + ((k : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1))) := by
            rw [accTheta_def]
            change (((k : ℤ) : ℝ) + 2 * r2Bar / rBar) * _ = _
            push_cast
            rw [mul_div_assoc]
            change ((k : ℝ) + 2 * q) * _ = _
            ring
    have hsum_k := Finset.sum_le_sum hstep_k
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_k
    have hsum1_le : ∑ k ∈ Finset.range (N + 1),
          ((k : ℝ) + 2 * q) / ((T : ℝ) * ((T : ℝ) + 1)) ≤
        10 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2 := by
      have hterm1 : ∀ k ∈ Finset.range (N + 1),
          ((k : ℝ) + 2 * q) / ((T : ℝ) * ((T : ℝ) + 1)) ≤ 5 * (N : ℝ) / (T : ℝ) ^ 2 := by
        intro k hk
        have hk_le : (k : ℝ) ≤ (N : ℝ) :=
          Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
        have hnum : (k : ℝ) + 2 * q ≤ 5 * (N : ℝ) := by linarith
        have hden_le : (T : ℝ) ^ 2 ≤ (T : ℝ) * ((T : ℝ) + 1) := by nlinarith
        calc ((k : ℝ) + 2 * q) / ((T : ℝ) * ((T : ℝ) + 1))
            ≤ (5 * (N : ℝ)) / ((T : ℝ) * ((T : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (5 * (N : ℝ)) / (T : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      have hs := Finset.sum_le_sum hterm1
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at hs
      have h5N_nn : 0 ≤ 5 * (N : ℝ) / (T : ℝ) ^ 2 := by positivity
      exact hs.trans ((mul_le_mul_of_nonneg_right hN1_le_2N h5N_nn).trans_eq (by ring))
    have hsum2_le : ∑ k ∈ Finset.range (N + 1),
          4 * ((k : ℝ) + 2 * q) /
            ((1 + ((k : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1)) ≤
        32 * (N : ℝ) * rBar / (T : ℝ) := by
      have hterm2 : ∀ k ∈ Finset.range (N + 1),
          4 * ((k : ℝ) + 2 * q) /
            ((1 + ((k : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1)) ≤ 16 * rBar / (T : ℝ) := by
        intro k _
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have ha_pos : 0 < 1 + ((k : ℝ) + q) / (2 * rBar) := by positivity
        have hratio_k : ((k : ℝ) + 2 * q) / (1 + ((k : ℝ) + q) / (2 * rBar)) ≤ 4 * rBar := by
          rw [div_le_iff₀ ha_pos]
          have hmul_eq : 4 * rBar * (1 + ((k : ℝ) + q) / (2 * rBar)) =
              4 * rBar + 2 * ((k : ℝ) + q) := by
            have hrBar_ne : rBar ≠ 0 := hrBar_pos.ne'; field_simp; ring
          linarith
        have hT1_pos : 0 < (T : ℝ) + 1 := by linarith
        calc 4 * ((k : ℝ) + 2 * q) /
              ((1 + ((k : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1))
            = (4 * (((k : ℝ) + 2 * q) / (1 + ((k : ℝ) + q) / (2 * rBar)))) / ((T : ℝ) + 1) := by
                have ha_ne : 1 + ((k : ℝ) + q) / (2 * rBar) ≠ 0 := ha_pos.ne'
                have hT1_ne : (T : ℝ) + 1 ≠ 0 := hT1_pos.ne'
                field_simp
          _ ≤ (4 * (4 * rBar)) / ((T : ℝ) + 1) :=
                div_le_div_of_nonneg_right (by linarith) hT1_pos.le
          _ = (16 * rBar) / ((T : ℝ) + 1) := by ring
          _ ≤ (16 * rBar) / (T : ℝ) := by
                rw [div_le_div_iff_of_pos_left (by positivity) hT1_pos hT_pos]; linarith
      have hs := Finset.sum_le_sum hterm2
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at hs
      have h16_nn : 0 ≤ 16 * rBar / (T : ℝ) := by positivity
      exact hs.trans ((mul_le_mul_of_nonneg_right hN1_le_2N h16_nn).trans_eq (by ring))
    set D_1 : ℝ := μ ^ 2 * q ^ 2 / (2 * M ^ 2 * C ^ 2) * D_0
    have hD1_pos : 0 < D_1 := by dsimp only [D_1]; positivity
    dsimp only at hT_low
    have hT_ge1 : 5 / Real.sqrt D_1 ≤ (T : ℝ) / (N : ℝ) := le_trans (le_max_left _ _) hT_low
    have hT_ge2 : 64 * rBar / D_1 ≤ (T : ℝ) / (N : ℝ) := le_trans (le_max_right _ _) hT_low
    have hsq_D1 : Real.sqrt D_1 ^ 2 = D_1 := Real.sq_sqrt hD1_pos.le
    have h10_le : 10 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2 ≤ D_1 / 2 := by
      have hT_lower : 5 * (N : ℝ) ≤ (T : ℝ) * Real.sqrt D_1 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.2 hD1_pos) hN_pos] at hT_ge1
        linarith
      have hT_sq : 25 * (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 * D_1 := by
        have hsq := pow_le_pow_left₀ (by positivity) hT_lower 2
        calc 25 * (N : ℝ) ^ 2 = (5 * (N : ℝ)) ^ 2 := by ring
          _ ≤ ((T : ℝ) * Real.sqrt D_1) ^ 2 := hsq
          _ = (T : ℝ) ^ 2 * Real.sqrt D_1 ^ 2 := by ring
          _ = (T : ℝ) ^ 2 * D_1 := by rw [hsq_D1]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hN2_nn : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
      linarith
    have h32_le : 32 * (N : ℝ) * rBar / (T : ℝ) ≤ D_1 / 2 := by
      rw [div_le_div_iff₀ hD1_pos hN_pos] at hT_ge2
      rw [div_le_div_iff₀ hT_pos (by norm_num)]
      linarith
    have hMC_nn : 0 ≤ 2 * M ^ 2 * C / μ := by positivity
    have hD1_eq : (2 * M ^ 2 * C / μ) * D_1 = μ * q ^ 2 / C * D_0 := by
      dsimp only [D_1]
      have hM_ne : M ≠ 0 := hM.ne'
      have hC_ne : C ≠ 0 := hC_pos.ne'
      have hμ_ne : μ ≠ 0 := hμ.ne'
      field_simp
    calc ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1
        ≤ (2 * M ^ 2 * C / μ) *
            (∑ x ∈ Finset.range (N + 1), ((x : ℝ) + 2 * q) / ((T : ℝ) * ((T : ℝ) + 1)) +
              ∑ x ∈ Finset.range (N + 1), 4 * ((x : ℝ) + 2 * q) /
                ((1 + ((x : ℝ) + q) / (2 * rBar)) * ((T : ℝ) + 1))) := hsum_k
      _ ≤ (2 * M ^ 2 * C / μ) * (D_1 / 2 + D_1 / 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (hsum1_le.trans h10_le) (hsum2_le.trans h32_le))
              hMC_nn
      _ = (2 * M ^ 2 * C / μ) * D_1 := by ring
      _ = (μ * q ^ 2 / C) * D_0 := hD1_eq
  have hdual_rewrite : ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s) =
      (4 * rBar * C / μ) * ∑ s : S,
        ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
          bregmanDivergence (wY s) (Z.2 s) (yInit s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [τ]; ring
  rw [hdual_rewrite] at hmain
  have hpref_nn : 0 ≤ 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by positivity
  have hc1 := mul_le_mul_of_nonneg_left hδ_sum_le hpref_nn
  change _ ≤ 2 / ((N : ℝ) * ((N : ℝ) + 1)) * _ at hmain
  linarith [hmain, hc1]

/-- **Corollary 3.4 (`\label{cor:acc_convergence}`, `main_v2.tex` lines 694–732, full product
domain `𝒳 × PiLp 2 Y`)**: extended-real duality-gap bound valid for every `Z ∈ 𝒳 × PiLp 2 Y`
without restricting `Z.2` to `effDom (Rstar s)`. -/
theorem mtpdhg_acc_gradientSliding_erealDualityGap_bound [FiniteDimensional ℝ E]
    [∀ s, FiniteDimensional ℝ (Y s)]
    {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)}
    {μ M C D_0 : ℝ} {F wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit : E} {yInit : ∀ s, Y s} {N T : ℕ} {r N_s : S → ℕ} {ρ : S → ℝ}
    {u_gs : ℕ → ℕ → E} {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F')
    (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hwX_upper : IsBregmanQuadBounded 𝒳 pE C wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hμ : 0 < μ) (hM : 0 < M) (hC : 1 ≤ C) (hD0 : 0 < D_0) (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hT_low :
      let rBar : ℝ := weightedRateMoment r ρ 1
      let r2Bar : ℝ := weightedRateMoment r ρ 2
      let D_1 : ℝ := μ ^ 2 * (r2Bar / rBar) ^ 2 / (2 * M ^ 2 * C ^ 2) * D_0
      max (5 / Real.sqrt D_1) (64 * rBar / D_1) ≤ (T : ℝ) / (N : ℝ))
    (hinitX : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s)
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let τ_s : ℝ := (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
        (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ)
      let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
      let g_s : Y s := -(Θ_s⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s))
      y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
        ∀ y_s ∈ erealEffDom (Rstar s),
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
            (τ_s / Θ_s) * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
            (τ_s / Θ_s) * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq 𝒳 wX F' Finset.univ (accEtaBlock r ρ μ C k)
          ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ ((t : ℝ) + 1) * μ / (2 * accEta r ρ μ C k * C) + ((t : ℝ) - 1) / 2)
          (fun t ↦ (t : ℝ)) (u_gs k) (Xhat (k : ℤ)))
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) :
    let rBar : ℝ := weightedRateMoment r ρ 1
    let r2Bar : ℝ := weightedRateMoment r ρ 2
    let r3Bar : ℝ := weightedRateMoment r ρ 3
    erealDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      (((2 / ((N : ℝ) * ((N : ℝ) + 1))) *
          ((μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
              bregmanDivergence wX Z.1 xInit +
            (μ * (r2Bar / rBar) ^ 2 / C) * D_0 +
            (4 * rBar * C / μ) * ∑ s : S,
              ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
                bregmanDivergence (wY s) (Z.2 s) (yInit s)) : ℝ) : EReal) := by
  intro rBar r2Bar r3Bar
  have hyErg_dom := ergodicOutput_dual_mem_effDom_acc (K := K) hF.convexOn hR_conv hR_bot hyInit
    (fun s ↦ (hρ_pos s).le) hρ_sum hrNs hinitY (fun s i_s hi_s ↦ (hdual s i_s hi_s).1)
    (fun k hk ↦ by
      obtain ⟨-, hgs⟩ := hgs_primal k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))
      have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, (t : ℝ) :=
        Finset.sum_pos (fun t ht ↦ Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1)
          ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
      exact hgs.mem_domain hF.convexOn.1 (fun t ht ↦ Nat.cast_nonneg t) hlam_pos)
  by_cases hZY : ∀ s, Z.2 s ∈ erealEffDom (Rstar s)
  · rw [erealDualityGap_eq_coe_realDualityGap F K Rstar (fun s ↦ hR_bot s _) hyErg_dom
      (fun s ↦ hR_bot s _) hZY, EReal.coe_le_coe_iff]
    exact mtpdhg_acc_gradientSliding_bound hpE hpF hF hwX hwX_upper hR_conv hR_bot hwY hxInit
      hyInit hμ hM hC hD0 hN hT hρ_pos hρ_sum hrNs hT_low hinitX hinitY hdual hgs_primal hZX hZY
  · push Not at hZY
    rw [erealDualityGap_eq_bot_of_not_mem_effDom F K Rstar (fun s ↦ hR_bot s _) hyErg_dom
      (fun s ↦ hR_bot s _) hZY]
    exact bot_le

/-- **Corollary 3.5 (`\label{cor:main_acc}`, `main_v2.tex` lines 737–746)**:
taking `\rho_s = \frac{\widetilde{\kappa}_s \sqrt{D_s^y}}{\sum_{s'} \widetilde{\kappa}_{s'}
\sqrt{D_{s'}^y}}` and `D_0 = D^X` in `Corollary 3.4` yields
`\sup_{Y' ∈ PiLp 2 Y} G(Z^N; \widehat{X}, Y') ≤ \frac{2}{N(N+1)} \left\{
\frac{\mu(\overline{r^3}/\overline{r} + 7(\overline{r^2}/\overline{r})^2)}{2C} D^X +
\frac{4 C (\overline{r})^2}{\mu} \left(\sum_{s'=1}^S \widetilde{\kappa}_{s'}
\sqrt{D_{s'}^y}\right)^2 \right\}`. -/
theorem mtpdhg_acc_sup_dualityGap_bound [Nonempty S] [FiniteDimensional ℝ E]
    [∀ s, FiniteDimensional ℝ (Y s)]
    {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)}
    {μ M C D_X : ℝ} {D_y : S → ℝ} {F wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit XhatStar : E} {yInit : ∀ s, Y s} {N T : ℕ} {r N_s : S → ℕ} {ρ : S → ℝ}
    {u_gs : ℕ → ℕ → E} {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F')
    (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hwX_upper : IsBregmanQuadBounded 𝒳 pE C wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hXhatStar : XhatStar ∈ 𝒳) (hμ : 0 < μ) (hM : 0 < M) (hC : 1 ≤ C)
    (hDX_pos : 0 < D_X) (hDX : bregmanDivergence wX XhatStar xInit ≤ D_X)
    (hDy_nn : ∀ s, 0 ≤ D_y s)
    (hDy : ∀ s, ∀ y_s ∈ erealEffDom (Rstar s), bregmanDivergence (wY s) y_s (yInit s) ≤ D_y s)
    (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hρ_pos : ∀ s, 0 < ρ s)
    (hρ_eq : ∀ s,
      let S_κ := ∑ s' : S, dualAdjointOpNorm pE (pF s') (K s') * Real.sqrt (D_y s')
      ρ s = dualAdjointOpNorm pE (pF s) (K s) * Real.sqrt (D_y s) / S_κ)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hT_low :
      let rBar : ℝ := weightedRateMoment r ρ 1
      let r2Bar : ℝ := weightedRateMoment r ρ 2
      let D_1 : ℝ := μ ^ 2 * (r2Bar / rBar) ^ 2 / (2 * M ^ 2 * C ^ 2) * D_X
      max (5 / Real.sqrt D_1) (64 * rBar / D_1) ≤ (T : ℝ) / (N : ℝ))
    (hinitX : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s)
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let τ_s : ℝ := (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
        (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ)
      let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
      let g_s : Y s := -(Θ_s⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s))
      y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
        ∀ y_s ∈ erealEffDom (Rstar s),
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
            (τ_s / Θ_s) * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
            (τ_s / Θ_s) * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq 𝒳 wX F' Finset.univ (accEtaBlock r ρ μ C k)
          ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ ((t : ℝ) + 1) * μ / (2 * accEta r ρ μ C k * C) + ((t : ℝ) - 1) / 2)
          (fun t ↦ (t : ℝ)) (u_gs k) (Xhat (k : ℤ))) :
    let rBar : ℝ := weightedRateMoment r ρ 1
    let r2Bar : ℝ := weightedRateMoment r ρ 2
    let r3Bar : ℝ := weightedRateMoment r ρ 3
    let S_κ : ℝ := ∑ s' : S, dualAdjointOpNorm pE (pF s') (K s') * Real.sqrt (D_y s')
    (⨆ Y' : PiLp 2 Y,
      erealDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) (XhatStar, Y')) ≤
      (((2 / ((N : ℝ) * ((N : ℝ) + 1))) *
          ((μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * C)) * D_X +
            (4 * C * rBar ^ 2 / μ) * S_κ ^ 2) : ℝ) : EReal) := by
  intro rBar r2Bar r3Bar S_κ
  have hS_pos : 0 < S_κ := by
    obtain ⟨s0⟩ := ‹Nonempty S›
    have hρ0 := hρ_pos s0
    rw [hρ_eq s0] at hρ0
    have hnum_nn : 0 ≤ dualAdjointOpNorm pE (pF s0) (K s0) * Real.sqrt (D_y s0) :=
      mul_nonneg (dualAdjointOpNorm_nonneg hpE (hpF s0) (K s0)) (Real.sqrt_nonneg _)
    by_contra hle; push Not at hle
    have := div_nonpos_of_nonneg_of_nonpos hnum_nn hle
    linarith
  have hρ_sum : ∑ s : S, ρ s = 1 := by
    simp_rw [hρ_eq]
    rw [← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hρ_nn : ∀ s, 0 ≤ ρ s := fun s ↦ (hρ_pos s).le
  have hr_ge1 : ∀ s, 1 ≤ r s := fun s ↦ (hrNs s).1
  have hrBar_ge1 : 1 ≤ rBar := weightedRateMoment_one_ge_one hr_ge1 hρ_nn hρ_sum
  have hrBar_pos : 0 < rBar := by linarith
  have hC_pos : 0 < C := by linarith
  have hyErg_dom := ergodicOutput_dual_mem_effDom_acc (K := K) hF.convexOn hR_conv hR_bot hyInit
    hρ_nn hρ_sum hrNs hinitY (fun s i_s hi_s ↦ (hdual s i_s hi_s).1)
    (fun k hk ↦ by
      obtain ⟨-, hgs⟩ := hgs_primal k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))
      have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, (t : ℝ) :=
        Finset.sum_pos (fun t ht ↦ Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1)
          ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
      exact hgs.mem_domain hF.convexOn.1 (fun t ht ↦ Nat.cast_nonneg t) hlam_pos)
  refine iSup_le fun Y' ↦ ?_
  have hmul_gap : (1 : EReal) *
      erealDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) (XhatStar, Y') ≤
      (((2 / ((N : ℝ) * ((N : ℝ) + 1))) *
          ((μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * C)) * D_X +
            (4 * C * rBar ^ 2 / μ) * S_κ ^ 2) : ℝ) : EReal) := by
    refine mul_erealDualityGap_le_coe_of_mem_effDom zero_lt_one hyErg_dom hR_bot fun hY'_dom ↦ ?_
    have hcs := mtpdhg_acc_gradientSliding_bound hpE hpF hF hwX hwX_upper hR_conv hR_bot hwY
      hxInit hyInit hμ hM hC hDX_pos hN hT hρ_pos hρ_sum hrNs hT_low hinitX hinitY hdual
      hgs_primal hXhatStar hY'_dom
    dsimp only at hcs
    have hdual_sum : ∑ s : S,
          ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
            bregmanDivergence (wY s) (Y' s) (yInit s) ≤
        rBar * S_κ ^ 2 := by
      have hterm : ∀ s : S,
          ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
            bregmanDivergence (wY s) (Y' s) (yInit s) ≤
          S_κ ^ 2 * ((r s : ℝ) * ρ s) := by
        intro s
        set κ_s := dualAdjointOpNorm pE (pF s) (K s)
        have hdy_s := hDy s (Y' s) (hY'_dom s)
        have hsq_dy : Real.sqrt (D_y s) ^ 2 = D_y s := Real.sq_sqrt (hDy_nn s)
        have hcoef_nn : 0 ≤ κ_s ^ 2 * (r s : ℝ) / ρ s := by
          have := (hρ_pos s).le; positivity
        have h1 : (κ_s ^ 2 * (r s : ℝ) / ρ s) * bregmanDivergence (wY s) (Y' s) (yInit s) ≤
            (κ_s ^ 2 * (r s : ℝ) / ρ s) * Real.sqrt (D_y s) ^ 2 := by
          rw [hsq_dy]; exact mul_le_mul_of_nonneg_left hdy_s hcoef_nn
        have hρ_s : ρ s = κ_s * Real.sqrt (D_y s) / S_κ := hρ_eq s
        have heq_term : (κ_s ^ 2 * (r s : ℝ) / ρ s) * Real.sqrt (D_y s) ^ 2 =
            S_κ ^ 2 * ((r s : ℝ) * ρ s) := by
          have hρ_ne : ρ s ≠ 0 := (hρ_pos s).ne'
          have hκsq_ne : κ_s * Real.sqrt (D_y s) ≠ 0 := by
            intro h0
            rw [h0, zero_div] at hρ_s
            exact hρ_ne hρ_s
          have hκ_ne : κ_s ≠ 0 := left_ne_zero_of_mul hκsq_ne
          have hsq_ne : Real.sqrt (D_y s) ≠ 0 := right_ne_zero_of_mul hκsq_ne
          have hS_ne : S_κ ≠ 0 := hS_pos.ne'
          rw [hρ_s]; field_simp
        linarith
      calc ∑ s : S, ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
              bregmanDivergence (wY s) (Y' s) (yInit s)
          ≤ ∑ s : S, S_κ ^ 2 * ((r s : ℝ) * ρ s) :=
            Finset.sum_le_sum fun s _ ↦ hterm s
        _ = S_κ ^ 2 * ∑ s : S, (r s : ℝ) ^ 1 * ρ s := by
            rw [← Finset.mul_sum]; simp only [pow_one]
        _ = rBar * S_κ ^ 2 := by
            change S_κ ^ 2 * rBar = rBar * S_κ ^ 2; ring
    have hcomb : (μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
          bregmanDivergence wX XhatStar xInit +
        (μ * (r2Bar / rBar) ^ 2 / C) * D_X +
        (4 * rBar * C / μ) * ∑ s : S,
          ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
            bregmanDivergence (wY s) (Y' s) (yInit s) ≤
        (μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * C)) * D_X +
          (4 * C * rBar ^ 2 / μ) * S_κ ^ 2 := by
      have hr3_nn : 0 ≤ r3Bar / rBar :=
        div_nonneg (Finset.sum_nonneg fun s _ ↦
          mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (hρ_nn s)) hrBar_pos.le
      have hc1_nn : 0 ≤ μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C) := by positivity
      have hc2_nn : 0 ≤ 4 * rBar * C / μ := by positivity
      have halg : (μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) * D_X +
          (μ * (r2Bar / rBar) ^ 2 / C) * D_X +
          (4 * rBar * C / μ) * (rBar * S_κ ^ 2) =
          (μ * (r3Bar / rBar + 7 * (r2Bar / rBar) ^ 2) / (2 * C)) * D_X +
            (4 * C * rBar ^ 2 / μ) * S_κ ^ 2 := by
        have hC_ne : C ≠ 0 := hC_pos.ne'
        have hμ_ne : μ ≠ 0 := hμ.ne'
        field_simp; ring
      have hterm1 := mul_le_mul_of_nonneg_left hDX hc1_nn
      have hterm2 := mul_le_mul_of_nonneg_left hdual_sum hc2_nn
      linarith
    have hpref_nn : 0 ≤ 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hcomb hpref_nn
    linarith [hcs, hscaled]
  simpa only [EReal.coe_one, one_mul] using hmul_gap

end AcceleratedCorollaries

end Papers.arxiv_2506_15387
