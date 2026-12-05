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

public import Papers.arxiv_2506_15387.MultiTimescalePDHG

/-!
# Accelerated Multi-Timescale Primal-Dual Hybrid Gradient (AMT-PDHG)

Accelerated convergence rate `O(1/N^2)` under strong convexity (`μ > 0`) for
Multi-Timescale PDHG (`Section 3.3`, `Theorem 3.2`; see
`Papers.arxiv_2506_15387.AcceleratedPDHGCorollaries` for `Corollary 3.4` and `Corollary 3.5`).

## Main declarations

* `Papers.arxiv_2506_15387.weightedRateMoment`, `Papers.arxiv_2506_15387.accTheta`,
  `Papers.arxiv_2506_15387.accEta`, `Papers.arxiv_2506_15387.accEtaBlock`,
  `Papers.arxiv_2506_15387.accTau`: moments `\overline{r^p} = \sum_s r_s^p \rho_s` and
  accelerated parameter schedules (`main_v2.tex` lines 612–615).
* `mtpdhg_acc_dualityGap_bound`: `Theorem 3.2`, repaired with the exact initial primal coefficient
  `\mu (\overline{r^3}/\overline{r} + 5(\overline{r^2}/\overline{r})^2) / (2C)` derived on line
  639 of `main_v2.tex`.
* `Papers.arxiv_2506_15387.thm_acc_convergence_literal_counterexample`: explicit 1D strongly
  convex instance refuting the literal printed coefficient `5(\overline{r^2}/\overline{r})^2 / (2C)`
  on line 616 of `main_v2.tex` (where `\mu` and `\overline{r^3}/\overline{r}` were dropped).

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Section 3.3:
* `\label{thm:acc_convergence}` (lines 611–684): `mtpdhg_acc_dualityGap_bound` (repaired) and
  `thm_acc_convergence_literal_counterexample`.

## Formalization notes

In `Theorem 3.2` (`\label{thm:acc_convergence}`, `main_v2.tex` lines 616, 629, 671, 674), the
initial primal term is printed as `\frac{5(\overline{r^2}/\overline{r})^2}{2C} D(X, X^{init})`,
dropping `\mu` and `\overline{r^3}/\overline{r}` from the exact bound
`\frac{\mu(\overline{r^3}/\overline{r} + 5(\overline{r^2}/\overline{r})^2)}{2C} D(X, X^{init})`
derived on line 639 of the proof and used in Corollaries 3.4 and 3.5. Also line 614 sets
`\tau_s = \frac{\widetilde{\kappa}_s^2}{\rho_s}\frac{4 r_s \overline{r^2} C}{\mu}`, whereas line
678 and Corollary 3.4 use `\frac{\widetilde{\kappa}_s^2}{\rho_s}\frac{4 r_s \overline{r} C}{\mu}`
(valid since `\overline{r} \le \overline{r^2}`). See `Papers/arxiv_2506_15387/README.md`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_15387

/-! ### 1. Rate moments and accelerated parameter schedules -/

section AcceleratedSchedules

variable {S : Type*} [Fintype S]

/-- `p`-th moment `\overline{r^p} = \sum_{s ∈ S} r_s^p \rho_s` of the dual update periods
(`main_v2.tex` line 612). -/
def weightedRateMoment (r : S → ℕ) (ρ : S → ℝ) (p : ℕ) : ℝ :=
  ∑ s : S, (r s : ℝ) ^ p * ρ s

/-- Defining formula of `weightedRateMoment`. -/
theorem weightedRateMoment_def (r : S → ℕ) (ρ : S → ℝ) (p : ℕ) :
    weightedRateMoment r ρ p = ∑ s : S, (r s : ℝ) ^ p * ρ s := rfl

/-- Accelerated weight `\theta_k = k + 2 \overline{r^2} / \overline{r}` (`main_v2.tex` line 614). -/
def accTheta (r : S → ℕ) (ρ : S → ℝ) (k : ℤ) : ℝ :=
  (k : ℝ) + 2 * weightedRateMoment r ρ 2 / weightedRateMoment r ρ 1

/-- Defining formula of `accTheta`. -/
theorem accTheta_def (r : S → ℕ) (ρ : S → ℝ) (k : ℤ) :
    accTheta r ρ k = (k : ℝ) + 2 * weightedRateMoment r ρ 2 / weightedRateMoment r ρ 1 := rfl

/-- Accelerated global primal stepsize `\eta_k = \frac{\mu}{2 \overline{r} C}(k +
\overline{r^2}/\overline{r})` (`main_v2.tex` line 614). -/
def accEta (r : S → ℕ) (ρ : S → ℝ) (μ C : ℝ) (k : ℕ) : ℝ :=
  (μ / (2 * weightedRateMoment r ρ 1 * C)) *
    ((k : ℝ) + weightedRateMoment r ρ 2 / weightedRateMoment r ρ 1)

/-- Defining formula of `accEta`. -/
theorem accEta_def (r : S → ℕ) (ρ : S → ℝ) (μ C : ℝ) (k : ℕ) :
    accEta r ρ μ C k =
      (μ / (2 * weightedRateMoment r ρ 1 * C)) *
        ((k : ℝ) + weightedRateMoment r ρ 2 / weightedRateMoment r ρ 1) := rfl

/-- Accelerated block primal stepsize `\eta_{k,s} = \eta_k \rho_s` (`main_v2.tex` line 614). -/
def accEtaBlock (r : S → ℕ) (ρ : S → ℝ) (μ C : ℝ) (k : ℕ) (s : S) : ℝ :=
  accEta r ρ μ C k * ρ s

/-- Defining formula of `accEtaBlock`. -/
theorem accEtaBlock_def (r : S → ℕ) (ρ : S → ℝ) (μ C : ℝ) (k : ℕ) (s : S) :
    accEtaBlock r ρ μ C k s = accEta r ρ μ C k * ρ s := rfl

/-- Accelerated dual proximal parameter `\tau_s = \frac{\widetilde{\kappa}_s^2}{\rho_s} \cdot
\frac{4 r_s \overline{r^2} C}{\mu}` (`main_v2.tex` line 614). -/
def accTau {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    [∀ s, CompleteSpace (Y s)]
    (pE : Seminorm ℝ E) (pF : ∀ s, Seminorm ℝ (Y s)) (K : ∀ s, E →L[ℝ] Y s)
    (r : S → ℕ) (ρ : S → ℝ) (μ C : ℝ) (s : S) : ℝ :=
  (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
    (4 * (r s : ℝ) * weightedRateMoment r ρ 2 * C / μ)

/-- Defining formula of `accTau`. -/
theorem accTau_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
    [∀ s, CompleteSpace (Y s)]
    (pE : Seminorm ℝ E) (pF : ∀ s, Seminorm ℝ (Y s)) (K : ∀ s, E →L[ℝ] Y s)
    (r : S → ℕ) (ρ : S → ℝ) (μ C : ℝ) (s : S) :
    accTau pE pF K r ρ μ C s =
      (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
        (4 * (r s : ℝ) * weightedRateMoment r ρ 2 * C / μ) := rfl

lemma weightedRateMoment_one_ge_one {r : S → ℕ} {ρ : S → ℝ}
    (hr : ∀ s, 1 ≤ r s) (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_sum : ∑ s : S, ρ s = 1) :
    1 ≤ weightedRateMoment r ρ 1 := by
  calc (1 : ℝ) = ∑ s : S, 1 * ρ s := by simp [hρ_sum]
    _ ≤ ∑ s : S, (r s : ℝ) ^ 1 * ρ s := Finset.sum_le_sum fun s _ ↦ by
        simp only [pow_one]
        exact mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 (hr s)) (hρ_nn s)

lemma weightedRateMoment_one_le_two {r : S → ℕ} {ρ : S → ℝ}
    (hr : ∀ s, 1 ≤ r s) (hρ_nn : ∀ s, 0 ≤ ρ s) :
    weightedRateMoment r ρ 1 ≤ weightedRateMoment r ρ 2 := by
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hr1 : (1 : ℝ) ≤ (r s : ℝ) := Nat.one_le_cast.2 (hr s)
  have hpow : (r s : ℝ) ^ 1 ≤ (r s : ℝ) ^ 2 := by
    simp only [pow_one, sq]; nlinarith
  exact mul_le_mul_of_nonneg_right hpow (hρ_nn s)

lemma weightedRateMoment_one_sq_le_two {r : S → ℕ} {ρ : S → ℝ}
    (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_sum : ∑ s : S, ρ s = 1) :
    (weightedRateMoment r ρ 1) ^ 2 ≤ weightedRateMoment r ρ 2 := by
  set r1 := weightedRateMoment r ρ 1
  set r2 := weightedRateMoment r ρ 2
  have hvar : 0 ≤ ∑ s : S, ρ s * ((r s : ℝ) - r1) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hρ_nn s) (sq_nonneg _)
  have hexp : ∑ s : S, ρ s * ((r s : ℝ) - r1) ^ 2 = r2 - r1 ^ 2 := by
    have hterm : ∀ s : S, ρ s * ((r s : ℝ) - r1) ^ 2 =
        (r s : ℝ) ^ 2 * ρ s - 2 * r1 * ((r s : ℝ) ^ 1 * ρ s) + r1 ^ 2 * ρ s := fun s ↦ by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change r2 - 2 * r1 * r1 + r1 ^ 2 * (∑ s : S, ρ s) = r2 - r1 ^ 2
    rw [hρ_sum]; ring
  linarith

lemma weightedRateMoment_one_mul_two_le_three {r : S → ℕ} {ρ : S → ℝ}
    (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_sum : ∑ s : S, ρ s = 1) :
    weightedRateMoment r ρ 1 * weightedRateMoment r ρ 2 ≤ weightedRateMoment r ρ 3 := by
  set r1 := weightedRateMoment r ρ 1
  set r2 := weightedRateMoment r ρ 2
  set r3 := weightedRateMoment r ρ 3
  have hvar : 0 ≤ ∑ s : S, ∑ s' : S, ρ s * ρ s' * (r s : ℝ) * ((r s : ℝ) - (r s' : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hρ_nn s) (hρ_nn s')) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hexp : ∑ s : S, ∑ s' : S, ρ s * ρ s' * (r s : ℝ) * ((r s : ℝ) - (r s' : ℝ)) ^ 2 =
      r3 - r1 * r2 := by
    have hinner : ∀ s : S,
        ∑ s' : S, ρ s * ρ s' * (r s : ℝ) * ((r s : ℝ) - (r s' : ℝ)) ^ 2 =
          ((r s : ℝ) ^ 3 * ρ s) * (∑ s' : S, ρ s') -
          2 * ((r s : ℝ) ^ 2 * ρ s) * (∑ s' : S, (r s' : ℝ) ^ 1 * ρ s') +
          ((r s : ℝ) ^ 1 * ρ s) * (∑ s' : S, (r s' : ℝ) ^ 2 * ρ s') := fun s ↦ by
      have ht : ∀ s' : S, ρ s * ρ s' * (r s : ℝ) * ((r s : ℝ) - (r s' : ℝ)) ^ 2 =
          ((r s : ℝ) ^ 3 * ρ s) * ρ s' -
          2 * ((r s : ℝ) ^ 2 * ρ s) * ((r s' : ℝ) ^ 1 * ρ s') +
          ((r s : ℝ) ^ 1 * ρ s) * ((r s' : ℝ) ^ 2 * ρ s') := fun s' ↦ by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hinner, hρ_sum]
    simp only [mul_one, pow_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    dsimp only [r1, r2, r3, weightedRateMoment]
    simp only [pow_one]
    ring
  linarith

lemma weightedRateMoment_two_div_one_le_two_mul {r : S → ℕ} {ρ : S → ℝ} {N : ℕ}
    (hr : ∀ s, 1 ≤ r s) (hr_le : ∀ s, r s ≤ N + 1) (hρ_nn : ∀ s, 0 ≤ ρ s)
    (hρ_sum : ∑ s : S, ρ s = 1) (hN : 1 ≤ N) :
    weightedRateMoment r ρ 2 / weightedRateMoment r ρ 1 ≤ 2 * (N : ℝ) := by
  have hr1_pos : 0 < weightedRateMoment r ρ 1 := by
    linarith [weightedRateMoment_one_ge_one hr hρ_nn hρ_sum]
  have hr2_le : weightedRateMoment r ρ 2 ≤ (N + 1 : ℝ) * weightedRateMoment r ρ 1 := by
    rw [weightedRateMoment_def, weightedRateMoment_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hrs : (r s : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hr_le s
    have hpow : (r s : ℝ) ^ 2 ≤ (N + 1 : ℝ) * (r s : ℝ) ^ 1 := by
      simp only [pow_one, sq]; nlinarith [show (0 : ℝ) ≤ (r s : ℝ) from Nat.cast_nonneg _]
    have hmul := mul_le_mul_of_nonneg_right hpow (hρ_nn s)
    linarith
  rw [div_le_iff₀ hr1_pos]
  have hN1 : (N + 1 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN
    linarith
  nlinarith

end AcceleratedSchedules

/-! ### 2. Theorem 3.2 (repaired) & Literal Counterexample -/

section Theorem32

variable {S : Type*} [Fintype S] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]

/-- Unconditional weighted duality-gap bound (`Theorem 3.2`,
`main_v2.tex` line 674) prior to dividing by `\sum_{k=0}^N \theta_k \ge N(N+1)/2`, valid for any
`τ_s ≥ (κ̃_s^2 / ρ_s) * (4 r_s rBar C / μ)` without sign assumptions on `δ` or `1 ≤ N`. -/
theorem sum_accTheta_mul_realDualityGap_le_of_tau_ge [FiniteDimensional ℝ E]
    [∀ s, FiniteDimensional ℝ (Y s)]
    {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)}
    {μ M C : ℝ} {F wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit : E} {yInit : ∀ s, Y s} {N : ℕ} {r N_s : S → ℕ} {ρ τ : S → ℝ}
    {δ : ℕ → E → ℝ} {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F')
    (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hμ : 0 < μ) (hC : 1 ≤ C)
    (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hτ_ge : ∀ s,
      (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
        (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ) ≤ τ s)
    (hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
      (fun s i_s ↦
        τ s / (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
      (μ / C) δ X Xhat y)
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) (hZY : ∀ s, Z.2 s ∈ erealEffDom (Rstar s)) :
    let rBar : ℝ := weightedRateMoment r ρ 1
    let r2Bar : ℝ := weightedRateMoment r ρ 2
    let r3Bar : ℝ := weightedRateMoment r ρ 3
    (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ)) *
        realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      (μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
          bregmanDivergence wX Z.1 xInit +
        (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
        ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s) := by
  intro rBar r2Bar r3Bar
  obtain ⟨hrNs, hinitX, hinitY, hdual, hprimal⟩ := hseq
  have hρ_nn : ∀ s, 0 ≤ ρ s := fun s ↦ (hρ_pos s).le
  have hr_ge1 : ∀ s, 1 ≤ r s := fun s ↦ (hrNs s).1
  have hrBar_ge1 : 1 ≤ rBar := weightedRateMoment_one_ge_one hr_ge1 hρ_nn hρ_sum
  have hrBar_pos : 0 < rBar := by linarith
  have hr2Bar_ge1 : 1 ≤ r2Bar := le_trans hrBar_ge1 (weightedRateMoment_one_le_two hr_ge1 hρ_nn)
  have hr2Bar_pos : 0 < r2Bar := by linarith
  have hC_pos : 0 < C := by linarith
  set q : ℝ := r2Bar / rBar
  have hq_pos : 0 < q := div_pos hr2Bar_pos hrBar_pos
  have hθ_pos : ∀ k : ℕ, 0 < accTheta r ρ (k : ℤ) := fun k ↦ by
    dsimp only [accTheta, q]; positivity
  have hη_pos : ∀ k : ℕ, 0 < accEta r ρ μ C k := fun k ↦ by
    dsimp only [accEta, q]; positivity
  -- Domain memberships for dual iterates
  have hy_dom : ∀ s, ∀ i' : ℤ, i' < (N_s s : ℤ) → y s i' ∈ erealEffDom (Rstar s) := by
    intro s i' hi'
    by_cases hneg : i' < 0
    · rw [hinitY s i' hneg]; exact hyInit s
    · lift i' to ℕ using (by omega)
      exact (hdual s i' (Finset.mem_range.2 (by omega))).1
  have hyBar_dom : ∀ k ≤ N, ∀ s, (dualGlobalVec r y k).ofLp s ∈ erealEffDom (Rstar s) := by
    intro k hk s
    obtain ⟨hr, -, hEq⟩ := hrNs s
    have hdiv_lt : k / r s < N_s s :=
      (Nat.div_lt_iff_lt_mul hr).2 (by rw [mul_comm, ← hEq]; omega)
    exact hy_dom s ((k / r s : ℕ) : ℤ) (Nat.cast_lt.2 hdiv_lt)
  -- Ergodic Jensen inequality with weights θ_k
  have hΘ_pos : 0 < ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) :=
    Finset.sum_pos (fun k _ ↦ hθ_pos k) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  have herg := mul_realDualityGap_ergodic_le_sum hF.convexOn K
    (fun s ↦ convex_epigraph_of_convexOn_toReal (hR_conv s) (hR_bot s))
    hR_bot (θ := fun k ↦ accTheta r ρ (k : ℤ)) (fun k _ ↦ (hθ_pos k).le) hΘ_pos
    (fun k hk ↦ (hprimal k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))).2.1)
    hyBar_dom
  have hergZ : (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ)) *
      realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      ∑ k ∈ Finset.range (N + 1),
        accTheta r ρ (k : ℤ) * realDualityGap F K Rstar (Xhat (k : ℤ), dualGlobalVec r y k) Z := by
    simpa only [ergodicOutput_def] using herg.2.2 Z
  -- 1. Primal weighted sum bound (main_v2.tex lines 626-640)
  have hprimal_sum : ∑ k ∈ Finset.range (N + 1),
        accTheta r ρ (k : ℤ) *
          (⟪(blockDiagOp K).adjoint (dualGlobalVec r y k), Xhat (k : ℤ) - Z.1⟫_ℝ +
            F (Xhat (k : ℤ)) - F Z.1) ≤
      (μ * (r3Bar / rBar + 5 * q ^ 2) / (2 * C)) * bregmanDivergence wX Z.1 xInit -
        (∑ k ∈ Finset.range (N + 1), ∑ s : S,
          (accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
            bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))) +
        ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1 := by
    have hpt : ∀ k ∈ Finset.range (N + 1),
        accTheta r ρ (k : ℤ) *
          (⟪(blockDiagOp K).adjoint (dualGlobalVec r y k), Xhat (k : ℤ) - Z.1⟫_ℝ +
            F (Xhat (k : ℤ)) - F Z.1) ≤
        (∑ s : S, (accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
            bregmanDivergence wX Z.1 (X ((k : ℤ) - (r s : ℤ)))) -
          (∑ s : S, (accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
            bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))) -
          accTheta r ρ (k : ℤ) * (μ / C + accEta r ρ μ C k) *
            bregmanDivergence wX Z.1 (X (k : ℤ)) +
          accTheta r ρ (k : ℤ) * δ k Z.1 := by
      intro k hk
      obtain ⟨-, -, happrox⟩ := hprimal k hk
      have hsum_ηk : ∑ s : S, accEtaBlock r ρ μ C k s = accEta r ρ μ C k := by
        simp only [accEtaBlock, ← Finset.mul_sum, hρ_sum, mul_one]
      have happroxZ := happrox Z.1 hZX
      rw [hsum_ηk] at happroxZ
      have hmul := mul_le_mul_of_nonneg_left happroxZ (hθ_pos k).le
      simp only [primalSubproblemObj_apply, mul_add, mul_sub] at hmul ⊢
      have hsum_blk : accTheta r ρ (k : ℤ) * ∑ s : S, accEtaBlock r ρ μ C k s *
            bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ))) =
          ∑ s : S, accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s *
            bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hsum_blkZ : accTheta r ρ (k : ℤ) * ∑ s : S, accEtaBlock r ρ μ C k s *
            bregmanDivergence wX Z.1 (X ((k : ℤ) - (r s : ℤ))) =
          ∑ s : S, accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s *
            bregmanDivergence wX Z.1 (X ((k : ℤ) - (r s : ℤ))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsum_blk, hsum_blkZ] at hmul
      rw [inner_sub_right]
      linarith
    have hsum1 := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum1
    -- Split delay sum over k and s
    have hdelay_split : ∑ k ∈ Finset.range (N + 1), ∑ s : S,
          (accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
            bregmanDivergence wX Z.1 (X ((k : ℤ) - (r s : ℤ))) =
        (∑ s : S, (∑ k ∈ Finset.range (r s),
            accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
          bregmanDivergence wX Z.1 xInit) +
        ∑ s : S, ∑ k ∈ Finset.range (N + 1 - r s),
          (accTheta r ρ ((k + r s : ℕ) : ℤ) * accEtaBlock r ρ μ C (k + r s) s) *
            bregmanDivergence wX Z.1 (X (k : ℤ)) := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      obtain ⟨hr, hNs_pos, hEq⟩ := hrNs s
      have hrN : r s ≤ N + 1 := by
        have : r s * 1 ≤ r s * N_s s := Nat.mul_le_mul_left (r s) hNs_pos
        linarith
      exact sum_primal_delay_bregman wX xInit Z.1 X (fun k' hk' ↦ (hinitX k' hk').1)
        hr hrN (fun k ↦ accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s)
    -- Bound initial coefficient ∑_s ∑_{k < r_s} θ_k η_{k,s} ≤ μ (r3Bar / rBar + 5 q^2) / (2 C)
    have hinit_coef : ∑ s : S, ∑ k ∈ Finset.range (r s),
          accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s ≤
        μ * (r3Bar / rBar + 5 * q ^ 2) / (2 * C) := by
      have hterm_s : ∀ s : S, ∑ k ∈ Finset.range (r s),
            accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s ≤
          (μ / (2 * rBar * C)) *
            ((r s : ℝ) ^ 3 * ρ s + 3 * q * ((r s : ℝ) ^ 2 * ρ s) +
              2 * q ^ 2 * ((r s : ℝ) ^ 1 * ρ s)) := by
        intro s
        have hle_k : ∀ k ∈ Finset.range (r s),
            accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s ≤
              (μ / (2 * rBar * C)) * ρ s *
                (((r s : ℝ) + 2 * q) * ((r s : ℝ) + q)) := by
          intro k hk
          have hk_lt : (k : ℝ) ≤ (r s : ℝ) := (Nat.cast_lt.2 (Finset.mem_range.1 hk)).le
          have h1 : 0 ≤ (k : ℝ) + 2 * q := by positivity
          have h2 : 0 ≤ (k : ℝ) + q := by positivity
          have hprod_le : ((k : ℝ) + 2 * q) * ((k : ℝ) + q) ≤
              ((r s : ℝ) + 2 * q) * ((r s : ℝ) + q) := by nlinarith
          have hc_nn : 0 ≤ (μ / (2 * rBar * C)) * ρ s := by have := hρ_pos s; positivity
          have heq : accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s =
              ((μ / (2 * rBar * C)) * ρ s) * (((k : ℝ) + 2 * q) * ((k : ℝ) + q)) := by
            dsimp only [accTheta, accEtaBlock, accEta, q, rBar, r2Bar]; push_cast; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hprod_le hc_nn
        calc ∑ k ∈ Finset.range (r s), accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s
            ≤ ∑ _k ∈ Finset.range (r s),
                (μ / (2 * rBar * C)) * ρ s * (((r s : ℝ) + 2 * q) * ((r s : ℝ) + q)) :=
              Finset.sum_le_sum hle_k
          _ = (μ / (2 * rBar * C)) *
                ((r s : ℝ) ^ 3 * ρ s + 3 * q * ((r s : ℝ) ^ 2 * ρ s) +
                  2 * q ^ 2 * ((r s : ℝ) ^ 1 * ρ s)) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      calc ∑ s : S, ∑ k ∈ Finset.range (r s), accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s
          ≤ ∑ s : S, (μ / (2 * rBar * C)) *
              ((r s : ℝ) ^ 3 * ρ s + 3 * q * ((r s : ℝ) ^ 2 * ρ s) +
                2 * q ^ 2 * ((r s : ℝ) ^ 1 * ρ s)) := Finset.sum_le_sum fun s _ ↦ hterm_s s
        _ = (μ / (2 * rBar * C)) * (r3Bar + 3 * q * r2Bar + 2 * q ^ 2 * rBar) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib]
            rfl
        _ = μ * (r3Bar / rBar + 5 * q ^ 2) / (2 * C) := by
            dsimp only [q]
            have hrBar_ne : rBar ≠ 0 := hrBar_pos.ne'
            have hC_ne : C ≠ 0 := hC_pos.ne'
            field_simp; ring
    -- Bound tail delay sum by ∑_{k=0}^N θ_k (μ / C + η_k) D(Z.1, X^k)
    have htail_le : (∑ s : S, ∑ k ∈ Finset.range (N + 1 - r s),
          (accTheta r ρ ((k + r s : ℕ) : ℤ) * accEtaBlock r ρ μ C (k + r s) s) *
            bregmanDivergence wX Z.1 (X (k : ℤ))) ≤
        ∑ k ∈ Finset.range (N + 1),
          accTheta r ρ (k : ℤ) * (μ / C + accEta r ρ μ C k) *
            bregmanDivergence wX Z.1 (X (k : ℤ)) := by
      have hterm_s : ∀ s : S, ∑ k ∈ Finset.range (N + 1 - r s),
            (accTheta r ρ ((k + r s : ℕ) : ℤ) * accEtaBlock r ρ μ C (k + r s) s) *
              bregmanDivergence wX Z.1 (X (k : ℤ)) ≤
          ∑ k ∈ Finset.range (N + 1),
            (accTheta r ρ ((k + r s : ℕ) : ℤ) * accEtaBlock r ρ μ C (k + r s) s) *
              bregmanDivergence wX Z.1 (X (k : ℤ)) := by
        intro s
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) ?_
        intro k hk _
        have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hxk_mem : X (k : ℤ) ∈ 𝒳 := (hprimal k (Finset.mem_range.2 (Nat.lt_succ_of_le hkN))).1
        have hdg_nn : 0 ≤ bregmanDivergence wX Z.1 (X (k : ℤ)) :=
          hwX.bregmanDivergence_nonneg hZX hxk_mem
        have hcoef_nn : 0 ≤ accTheta r ρ ((k + r s : ℕ) : ℤ) * accEtaBlock r ρ μ C (k + r s) s :=
          mul_nonneg (hθ_pos _).le (mul_nonneg (hη_pos _).le (hρ_nn s))
        exact mul_nonneg hcoef_nn hdg_nn
      calc (∑ s : S, ∑ k ∈ Finset.range (N + 1 - r s),
              (accTheta r ρ ((k + r s : ℕ) : ℤ) * accEtaBlock r ρ μ C (k + r s) s) *
                bregmanDivergence wX Z.1 (X (k : ℤ)))
          ≤ ∑ s : S, ∑ k ∈ Finset.range (N + 1),
              (accTheta r ρ ((k + r s : ℕ) : ℤ) * accEtaBlock r ρ μ C (k + r s) s) *
                bregmanDivergence wX Z.1 (X (k : ℤ)) := Finset.sum_le_sum fun s _ ↦ hterm_s s
        _ = ∑ k ∈ Finset.range (N + 1),
              (∑ s : S, accTheta r ρ ((k + r s : ℕ) : ℤ) * accEtaBlock r ρ μ C (k + r s) s) *
                bregmanDivergence wX Z.1 (X (k : ℤ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ∑ k ∈ Finset.range (N + 1),
              accTheta r ρ (k : ℤ) * (μ / C + accEta r ρ μ C k) *
                bregmanDivergence wX Z.1 (X (k : ℤ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1
            have hid : ∀ s : S,
                accTheta r ρ ((k + r s : ℕ) : ℤ) * accEtaBlock r ρ μ C (k + r s) s =
                  (μ / (2 * rBar * C)) *
                    (((k : ℝ) + 2 * q) * ((k : ℝ) + q) * ρ s +
                      (2 * (k : ℝ) + 3 * q) * ((r s : ℝ) ^ 1 * ρ s) +
                      ((r s : ℝ) ^ 2 * ρ s)) := fun s ↦ by
              dsimp only [accTheta, accEtaBlock, accEta, q, rBar, r2Bar]
              push_cast; ring
            simp_rw [hid, ← Finset.mul_sum]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hρ_sum, mul_one, pow_one]
            dsimp only [accTheta, accEta, q, rBar, r2Bar, weightedRateMoment]
            simp only [pow_one]
            push_cast
            have hrBar_ne : (∑ s : S, (r s : ℝ) * ρ s) ≠ 0 := by
              have h1 := hrBar_pos.ne'
              dsimp only [rBar, weightedRateMoment] at h1
              simp only [pow_one] at h1
              exact h1
            have hC_ne : C ≠ 0 := hC_pos.ne'
            field_simp; ring
    have hdgX_init : 0 ≤ bregmanDivergence wX Z.1 xInit := hwX.bregmanDivergence_nonneg hZX hxInit
    have hinit_term : (∑ s : S, (∑ k ∈ Finset.range (r s),
          accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
        bregmanDivergence wX Z.1 xInit) ≤
        (μ * (r3Bar / rBar + 5 * q ^ 2) / (2 * C)) * bregmanDivergence wX Z.1 xInit := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hinit_coef hdgX_init
    rw [hdelay_split] at hsum1
    linarith [hsum1, hinit_term, htail_le]
  -- 2. Dual weighted sum bound (main_v2.tex lines 644-648)
  have hdual_sum : ∀ s : S,
      ∑ i_s ∈ Finset.range (N_s s),
        (⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s),
            Z.2 s - y s (i_s : ℤ)⟫_ℝ +
          (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) *
            ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal)) ≤
      τ s * (bregmanDivergence (wY s) (Z.2 s) (yInit s) -
        bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) -
        ∑ i_s ∈ Finset.range (N_s s),
          bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) := by
    intro s
    obtain ⟨hr, hNs_pos, _⟩ := hrNs s
    have hτ_nn : 0 ≤ τ s :=
      le_trans (by have := (hρ_pos s).le; positivity) (hτ_ge s)
    have hstep_i : ∀ i_s ∈ Finset.range (N_s s),
        ⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s),
            Z.2 s - y s (i_s : ℤ)⟫_ℝ +
          (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) *
            ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) ≤
        τ s * (bregmanDivergence (wY s) (Z.2 s) (y s ((i_s : ℤ) - 1)) -
          bregmanDivergence (wY s) (Z.2 s) (y s (i_s : ℤ)) -
          bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) := by
      intro i_s hi_s
      set Θ_s : ℝ := ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
      have hΘ_s_pos : 0 < Θ_s := Finset.sum_pos
        (fun i _ ↦ by
          have hcast : ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) = ((r s * i_s + i : ℕ) : ℤ) := by
            push_cast; ring
          rw [hcast]; exact hθ_pos _)
        ⟨0, Finset.mem_range.2 hr⟩
      obtain ⟨hy_mem, hmin_i⟩ := hdual s i_s hi_s
      dsimp only at hy_mem hmin_i
      have := Finset.mem_range.1 hi_s
      have hprox := dual_bregman_prox_le (hR_conv s) (hwY s) (div_nonneg hτ_nn hΘ_s_pos.le)
        (hy_dom s _ (by omega)) hy_mem (hZY s) hmin_i
      have hmul := mul_le_mul_of_nonneg_left hprox hΘ_s_pos.le
      have hΘ_ne : Θ_s ≠ 0 := hΘ_s_pos.ne'
      have hlin_lhs : Θ_s *
          (⟪-(Θ_s⁻¹ • K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s)),
              y s (i_s : ℤ) - Z.2 s⟫_ℝ +
            (Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) =
          ⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s),
              Z.2 s - y s (i_s : ℤ)⟫_ℝ +
            Θ_s * ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) := by
        rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
          inner_sub_right (𝕜 := ℝ)]
        field_simp; ring
      rw [hlin_lhs] at hmul
      calc ⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s),
              Z.2 s - y s (i_s : ℤ)⟫_ℝ +
            Θ_s * ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal)
          ≤ Θ_s * ((τ s / Θ_s) *
              (bregmanDivergence (wY s) (Z.2 s) (y s ((i_s : ℤ) - 1)) -
                bregmanDivergence (wY s) (Z.2 s) (y s (i_s : ℤ)) -
                bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)))) := hmul
        _ = τ s * (bregmanDivergence (wY s) (Z.2 s) (y s ((i_s : ℤ) - 1)) -
              bregmanDivergence (wY s) (Z.2 s) (y s (i_s : ℤ)) -
              bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) := by
            field_simp
    have hsum_i := Finset.sum_le_sum hstep_i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_i
    have htel : (∑ i_s ∈ Finset.range (N_s s),
          bregmanDivergence (wY s) (Z.2 s) (y s ((i_s : ℤ) - 1))) -
        (∑ i_s ∈ Finset.range (N_s s),
          bregmanDivergence (wY s) (Z.2 s) (y s (i_s : ℤ))) =
        bregmanDivergence (wY s) (Z.2 s) (yInit s) -
          bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNs_pos)
      rw [hm]; clear hm
      induction m with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
          zero_sub, hinitY s (-1) (by omega), Nat.cast_one, sub_self]
      | succ k ih =>
        rw [Finset.sum_range_succ (n := k.succ), Finset.sum_range_succ (n := k.succ)]
        have hcast2 : ((k.succ : ℕ) : ℤ) - 1 = (k : ℤ) := by
          rw [Nat.cast_succ, add_sub_cancel_right]
        have hcast3 : ((k.succ.succ : ℕ) : ℤ) - 1 = ((k.succ : ℕ) : ℤ) := by
          rw [Nat.cast_succ, add_sub_cancel_right]
        rw [hcast2] at ih
        rw [hcast2, hcast3]
        linarith
    rw [htel] at hsum_i
    simp only [Finset.sum_add_distrib]
    linarith
  -- 3. Multi-timescale extrapolation cross-term bound (main_v2.tex lines 658-679)
  have hmix_bound : ∀ s : S,
      ∑ i_s ∈ Finset.range (N_s s),
        ⟪(∑ i ∈ Finset.range (r s),
            accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) •
              Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
          multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s,
          (K s).adjoint (Z.2 s - y s (i_s : ℤ))⟫_ℝ ≤
      (∑ k ∈ Finset.range (N + 1),
          (accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
            bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))) +
        τ s * (bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) +
          ∑ i_s ∈ Finset.range (N_s s),
            bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) := by
    intro s
    obtain ⟨hr, hNs_pos, hEq⟩ := hrNs s
    have habel := sum_multiTimescaleExtrap_inner (fun s' ↦ (hrNs s').1)
      (fun k' hk' ↦ hinitX k' hk') K (accTheta r ρ) y s hNs_pos (Z.2 s)
    dsimp only at habel
    rw [habel]
    set κ_s := dualAdjointOpNorm pE (pF s) (K s)
    have hκ_nn : 0 ≤ κ_s := dualAdjointOpNorm_nonneg hpE (hpF s) (K s)
    -- Ratio bound: θ_k / η_k ≤ 4 rBar C / μ for every k ≥ 0
    have hratio : ∀ k : ℕ,
        accTheta r ρ (k : ℤ) / accEta r ρ μ C k ≤ 4 * rBar * C / μ := by
      intro k
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnum_le : (k : ℝ) + 2 * q ≤ 2 * ((k : ℝ) + q) := by linarith
      have hden_pos : 0 < (k : ℝ) + q := by positivity
      have hdiv_le : ((k : ℝ) + 2 * q) / ((k : ℝ) + q) ≤ 2 := by
        rw [div_le_iff₀ hden_pos]; linarith
      have heq_r : accTheta r ρ (k : ℤ) / accEta r ρ μ C k =
          (2 * rBar * C / μ) * (((k : ℝ) + 2 * q) / ((k : ℝ) + q)) := by
        dsimp only [accTheta, accEta, q, rBar, r2Bar]
        have hrBar_ne : weightedRateMoment r ρ 1 ≠ 0 := hrBar_pos.ne'
        have hC_ne : C ≠ 0 := hC_pos.ne'
        have hμ_ne : μ ≠ 0 := hμ.ne'
        have hkq_ne : (k : ℝ) + weightedRateMoment r ρ 2 / weightedRateMoment r ρ 1 ≠ 0 := by
          change (k : ℝ) + r2Bar / rBar ≠ 0; positivity
        push_cast
        field_simp
      have hfac_nn : 0 ≤ 2 * rBar * C / μ := by positivity
      calc accTheta r ρ (k : ℤ) / accEta r ρ μ C k
          = (2 * rBar * C / μ) * (((k : ℝ) + 2 * q) / ((k : ℝ) + q)) := heq_r
        _ ≤ (2 * rBar * C / μ) * 2 := mul_le_mul_of_nonneg_left hdiv_le hfac_nn
        _ = 4 * rBar * C / μ := by ring
    -- Block Young inequality for block j ∈ {1, ..., N_s}
    have hblock_young : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N_s s) (v : Y s)
        (hv : v ∈ erealEffDom (Rstar s)),
        ⟪∑ i ∈ Finset.range (r s),
            accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) •
              (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) -
                X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ))),
          (K s).adjoint (v - y s ((j : ℤ) - 1))⟫_ℝ ≤
        (∑ i ∈ Finset.range (r s),
            (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) *
              accEtaBlock r ρ μ C (r s * (j - 1) + i) s) *
              bregmanDivergence wX
                (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)))
                (X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ)))) +
          τ s * bregmanDivergence (wY s) v (y s ((j : ℤ) - 1)) := by
      intro j hj1 hjN v hv
      have hstep_i : ∀ i ∈ Finset.range (r s),
          ⟪accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) •
              (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) -
                X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ))),
            (K s).adjoint (v - y s ((j : ℤ) - 1))⟫_ℝ ≤
          (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) *
              accEtaBlock r ρ μ C (r s * (j - 1) + i) s) *
            bregmanDivergence wX
              (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)))
              (X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ))) +
          (κ_s ^ 2 / (2 * ρ s)) *
            (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) /
              accEta r ρ μ C (r s * (j - 1) + i)) *
            (pF s (v - y s ((j : ℤ) - 1))) ^ 2 := by
        intro i hi
        set k_idx : ℕ := r s * (j - 1) + i
        have hk_cast : ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) = (k_idx : ℤ) := by
          dsimp only [k_idx]; push_cast [hj1]; ring
        have hk_le_N : k_idx ≤ N := by
          have hi_lt : i < r s := Finset.mem_range.1 hi
          have hmul_le : r s * (j - 1) + r s ≤ r s * N_s s := by
            have : j - 1 + 1 ≤ N_s s := by omega
            calc r s * (j - 1) + r s = r s * (j - 1 + 1) := by ring
              _ ≤ r s * N_s s := Nat.mul_le_mul_left (r s) this
          omega
        have hk_range : k_idx ∈ Finset.range (N + 1) :=
          Finset.mem_range.2 (Nat.lt_succ_of_le hk_le_N)
        have hxHat_mem : Xhat (k_idx : ℤ) ∈ 𝒳 := (hprimal k_idx hk_range).2.1
        have hxDelay_mem : X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ)) ∈ 𝒳 := by
          have hdel : ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ)) = (k_idx : ℤ) - (r s : ℤ) := by
            rw [← hk_cast]; ring
          rw [hdel]
          by_cases hneg : (k_idx : ℤ) - (r s : ℤ) < 0
          · rw [(hinitX _ hneg).1]; exact hxInit
          · have hnat : k_idx - r s ≤ N := by omega
            have hcast2 : (k_idx : ℤ) - (r s : ℤ) = ((k_idx - r s : ℕ) : ℤ) := by omega
            rw [hcast2]
            exact (hprimal (k_idx - r s) (Finset.mem_range.2 (Nat.lt_succ_of_le hnat))).1
        have hdgX := hwX.bregmanDivergence_ge hxHat_mem hxDelay_mem
        have hcs := inner_apply_le_dualAdjointOpNorm hpE (hpF s) (K s)
          (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) -
            X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ)))
          (v - y s ((j : ℤ) - 1))
        rw [inner_smul_left, RCLike.conj_to_real]
        have hθ_nn : 0 ≤ accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) := by
          rw [hk_cast]; exact (hθ_pos k_idx).le
        have hη_p : 0 < accEta r ρ μ C k_idx := hη_pos k_idx
        have hρ_p : 0 < ρ s := hρ_pos s
        set a := pE (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) -
          X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ)))
        set b := pF s (v - y s ((j : ℤ) - 1))
        have hyoung : κ_s * (a * b) ≤ (accEtaBlock r ρ μ C k_idx s / 2) * a ^ 2 +
            (κ_s ^ 2 / (2 * accEtaBlock r ρ μ C k_idx s)) * b ^ 2 := by
          have heta_b_pos : 0 < accEtaBlock r ρ μ C k_idx s := mul_pos hη_p hρ_p
          have hsq : 0 ≤ (Real.sqrt (accEtaBlock r ρ μ C k_idx s) * a -
              (κ_s / Real.sqrt (accEtaBlock r ρ μ C k_idx s)) * b) ^ 2 := sq_nonneg _
          have hsq_e : Real.sqrt (accEtaBlock r ρ μ C k_idx s) ^ 2 =
              accEtaBlock r ρ μ C k_idx s := Real.sq_sqrt heta_b_pos.le
          have hne_sq : Real.sqrt (accEtaBlock r ρ μ C k_idx s) ≠ 0 :=
            (Real.sqrt_pos.2 heta_b_pos).ne'
          have hid : (Real.sqrt (accEtaBlock r ρ μ C k_idx s) * a -
              (κ_s / Real.sqrt (accEtaBlock r ρ μ C k_idx s)) * b) ^ 2 =
              2 * ((accEtaBlock r ρ μ C k_idx s / 2) * a ^ 2 +
                (κ_s ^ 2 / (2 * accEtaBlock r ρ μ C k_idx s)) * b ^ 2 - κ_s * a * b) := by
            calc (Real.sqrt (accEtaBlock r ρ μ C k_idx s) * a -
                  (κ_s / Real.sqrt (accEtaBlock r ρ μ C k_idx s)) * b) ^ 2
                = Real.sqrt (accEtaBlock r ρ μ C k_idx s) ^ 2 * a ^ 2 -
                    2 * κ_s * a * b +
                    κ_s ^ 2 / Real.sqrt (accEtaBlock r ρ μ C k_idx s) ^ 2 * b ^ 2 := by
                  field_simp; ring
              _ = accEtaBlock r ρ μ C k_idx s * a ^ 2 - 2 * κ_s * a * b +
                    κ_s ^ 2 / accEtaBlock r ρ μ C k_idx s * b ^ 2 := by rw [hsq_e]
              _ = 2 * ((accEtaBlock r ρ μ C k_idx s / 2) * a ^ 2 +
                    (κ_s ^ 2 / (2 * accEtaBlock r ρ μ C k_idx s)) * b ^ 2 - κ_s * a * b) := by
                  field_simp; ring
          linarith
        have hcoef_eq : accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) *
            (κ_s ^ 2 / (2 * accEtaBlock r ρ μ C k_idx s)) =
            (κ_s ^ 2 / (2 * ρ s)) *
              (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) /
                accEta r ρ μ C (r s * (j - 1) + i)) := by
          dsimp only [accEtaBlock, k_idx]
          have hη_ne : accEta r ρ μ C (r s * (j - 1) + i) ≠ 0 := hη_p.ne'
          have hρ_ne : ρ s ≠ 0 := hρ_p.ne'
          field_simp
        have hcs_assoc :
            ⟪K s (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) -
              X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ))),
              v - y s ((j : ℤ) - 1)⟫_ℝ ≤ κ_s * (a * b) := by
          simpa only [mul_assoc] using hcs
        have hmul_θ := mul_le_mul_of_nonneg_left (le_trans hcs_assoc hyoung) hθ_nn
        rw [mul_add, ← mul_assoc, ← mul_assoc, hcoef_eq] at hmul_θ
        rw [← hk_cast] at hdgX
        have hdgX_mul : 0 ≤ (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) *
            (accEtaBlock r ρ μ C k_idx s / 2)) *
            (2 * bregmanDivergence wX
              (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)))
              (X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ))) - a ^ 2) :=
          mul_nonneg (mul_nonneg hθ_nn (div_nonneg (mul_nonneg hη_p.le hρ_p.le) (by norm_num)))
            (by linarith)
        rw [ContinuousLinearMap.adjoint_inner_right]
        linarith
      have hsum_blk := Finset.sum_le_sum hstep_i
      rw [← sum_inner, Finset.sum_add_distrib] at hsum_blk
      have hdual_blk : ∑ i ∈ Finset.range (r s),
            (κ_s ^ 2 / (2 * ρ s)) *
              (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) /
                accEta r ρ μ C (r s * (j - 1) + i)) *
              (pF s (v - y s ((j : ℤ) - 1))) ^ 2 ≤
          τ s * bregmanDivergence (wY s) v (y s ((j : ℤ) - 1)) := by
        have hterm_le : ∀ i ∈ Finset.range (r s),
            (κ_s ^ 2 / (2 * ρ s)) *
              (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) /
                accEta r ρ μ C (r s * (j - 1) + i)) *
              (pF s (v - y s ((j : ℤ) - 1))) ^ 2 ≤
            (κ_s ^ 2 / (2 * ρ s)) * (4 * rBar * C / μ) *
              (pF s (v - y s ((j : ℤ) - 1))) ^ 2 := by
          intro i _
          have hk_cast : ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) =
              ((r s * (j - 1) + i : ℕ) : ℤ) := by
            push_cast [hj1]; ring
          have hr_i := hratio (r s * (j - 1) + i)
          rw [← hk_cast] at hr_i
          have hpre : 0 ≤ (κ_s ^ 2 / (2 * ρ s)) := by
            have := (hρ_pos s).le; positivity
          have hb2 : 0 ≤ (pF s (v - y s ((j : ℤ) - 1))) ^ 2 := sq_nonneg _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_i hpre) hb2
        have hsum_le := Finset.sum_le_sum hterm_le
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
        have hy_prev : y s ((j : ℤ) - 1) ∈ erealEffDom (Rstar s) :=
          hy_dom s ((j : ℤ) - 1) (by omega)
        have hdgY := (hwY s).bregmanDivergence_ge hv hy_prev
        have hdgY_nn : 0 ≤ bregmanDivergence (wY s) v (y s ((j : ℤ) - 1)) :=
          (hwY s).bregmanDivergence_nonneg hv hy_prev
        have hτ_s := hτ_ge s
        have hρ_ne : ρ s ≠ 0 := (hρ_pos s).ne'
        have hrewrite : (r s : ℝ) * ((κ_s ^ 2 / (2 * ρ s)) * (4 * rBar * C / μ) *
              (pF s (v - y s ((j : ℤ) - 1))) ^ 2) =
            (κ_s ^ 2 / ρ s * (4 * (r s : ℝ) * rBar * C / μ)) *
              ((1 / 2 : ℝ) * (pF s (v - y s ((j : ℤ) - 1))) ^ 2) := by
          field_simp
        have hfac_nn : 0 ≤ κ_s ^ 2 / ρ s * (4 * (r s : ℝ) * rBar * C / μ) := by
          have := (hρ_pos s).le; positivity
        calc ∑ i ∈ Finset.range (r s),
              (κ_s ^ 2 / (2 * ρ s)) *
                (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) /
                  accEta r ρ μ C (r s * (j - 1) + i)) *
                (pF s (v - y s ((j : ℤ) - 1))) ^ 2
            ≤ (r s : ℝ) * ((κ_s ^ 2 / (2 * ρ s)) * (4 * rBar * C / μ) *
                (pF s (v - y s ((j : ℤ) - 1))) ^ 2) := hsum_le
          _ = (κ_s ^ 2 / ρ s * (4 * (r s : ℝ) * rBar * C / μ)) *
                ((1 / 2 : ℝ) * (pF s (v - y s ((j : ℤ) - 1))) ^ 2) := hrewrite
          _ ≤ (κ_s ^ 2 / ρ s * (4 * (r s : ℝ) * rBar * C / μ)) *
                bregmanDivergence (wY s) v (y s ((j : ℤ) - 1)) :=
              mul_le_mul_of_nonneg_left hdgY hfac_nn
          _ ≤ τ s * bregmanDivergence (wY s) v (y s ((j : ℤ) - 1)) :=
              mul_le_mul_of_nonneg_right hτ_s hdgY_nn
      exact le_trans hsum_blk (add_le_add_right hdual_blk _)
    have hlast := hblock_young (N_s s) hNs_pos le_rfl (Z.2 s) (hZY s)
    have hmid : ∑ j ∈ Finset.Ico 1 (N_s s),
          ⟪∑ i ∈ Finset.range (r s),
              accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) •
                (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) -
                  X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ))),
            (K s).adjoint (y s (j : ℤ) - y s ((j : ℤ) - 1))⟫_ℝ ≤
        (∑ j ∈ Finset.Ico 1 (N_s s), ∑ i ∈ Finset.range (r s),
            (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) *
              accEtaBlock r ρ μ C (r s * (j - 1) + i) s) *
              bregmanDivergence wX
                (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)))
                (X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ)))) +
          τ s * ∑ i_s ∈ Finset.range (N_s s),
            bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) := by
      have hterm_j : ∀ j ∈ Finset.Ico 1 (N_s s),
          ⟪∑ i ∈ Finset.range (r s),
              accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) •
                (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) -
                  X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ))),
            (K s).adjoint (y s (j : ℤ) - y s ((j : ℤ) - 1))⟫_ℝ ≤
          (∑ i ∈ Finset.range (r s),
              (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) *
                accEtaBlock r ρ μ C (r s * (j - 1) + i) s) *
                bregmanDivergence wX
                  (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)))
                  (X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ)))) +
            τ s * bregmanDivergence (wY s) (y s (j : ℤ)) (y s ((j : ℤ) - 1)) := by
        intro j hj
        obtain ⟨hj1, hjN⟩ := Finset.mem_Ico.1 hj
        exact hblock_young j hj1 hjN.le (y s (j : ℤ)) (hy_dom s (j : ℤ) (Nat.cast_lt.2 hjN))
      have hsum_j := Finset.sum_le_sum hterm_j
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_j
      have hIco_sub : ∑ j ∈ Finset.Ico 1 (N_s s),
            bregmanDivergence (wY s) (y s (j : ℤ)) (y s ((j : ℤ) - 1)) ≤
          ∑ i_s ∈ Finset.range (N_s s),
            bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
          (fun i_s hi_s _ ↦ (hwY s).bregmanDivergence_nonneg
            (hy_dom s (i_s : ℤ) (Nat.cast_lt.2 (Finset.mem_range.1 hi_s)))
            (hy_dom s ((i_s : ℤ) - 1) (by have := Finset.mem_range.1 hi_s; omega)))
      have hτ_nn : 0 ≤ τ s :=
        le_trans (by have := (hρ_pos s).le; positivity) (hτ_ge s)
      nlinarith
    have hgroup_N : (∑ i ∈ Finset.range (r s),
          (accTheta r ρ ((r s : ℤ) * ((N_s s : ℤ) - 1) + (i : ℤ)) *
            accEtaBlock r ρ μ C (r s * (N_s s - 1) + i) s) *
            bregmanDivergence wX
              (Xhat ((r s : ℤ) * ((N_s s : ℤ) - 1) + (i : ℤ)))
              (X ((r s : ℤ) * ((N_s s : ℤ) - 2) + (i : ℤ)))) +
        (∑ j ∈ Finset.Ico 1 (N_s s), ∑ i ∈ Finset.range (r s),
          (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) *
            accEtaBlock r ρ μ C (r s * (j - 1) + i) s) *
            bregmanDivergence wX
              (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)))
              (X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ)))) =
        ∑ k ∈ Finset.range (N + 1),
          (accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
            bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ))) := by
      have hterm_eq : ∀ (m : ℕ),
          (∑ i ∈ Finset.range (r s),
            (accTheta r ρ ((r s : ℤ) * ((m + 1 : ℕ) : ℤ) - (r s : ℤ) + (i : ℤ)) *
              accEtaBlock r ρ μ C (r s * (m + 1 - 1) + i) s) *
              bregmanDivergence wX
                (Xhat ((r s : ℤ) * ((m + 1 : ℕ) : ℤ) - (r s : ℤ) + (i : ℤ)))
                (X ((r s : ℤ) * ((m + 1 : ℕ) : ℤ) - 2 * (r s : ℤ) + (i : ℤ)))) =
          ∑ i ∈ Finset.range (r s),
            (accTheta r ρ (((r s * m + i : ℕ) : ℤ)) *
              accEtaBlock r ρ μ C (r s * m + i) s) *
              bregmanDivergence wX
                (Xhat (((r s * m + i : ℕ) : ℤ)))
                (X (((r s * m + i : ℕ) : ℤ) - (r s : ℤ))) := fun m ↦ by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : (r s : ℤ) * ((m + 1 : ℕ) : ℤ) - (r s : ℤ) + (i : ℤ) =
            ((r s * m + i : ℕ) : ℤ) := by push_cast; ring
        have h2 : (r s : ℤ) * ((m + 1 : ℕ) : ℤ) - 2 * (r s : ℤ) + (i : ℤ) =
            ((r s * m + i : ℕ) : ℤ) - (r s : ℤ) := by push_cast; ring
        have h3 : r s * (m + 1 - 1) + i = r s * m + i := by simp
        rw [h1, h2, h3]
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNs_pos)
      rw [hEq, hp, sum_range_mul_eq_sum_sum, Finset.sum_range_succ]
      have hIco_shift : ∑ j ∈ Finset.Ico 1 (p + 1),
            ∑ i ∈ Finset.range (r s),
              (accTheta r ρ ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) *
                accEtaBlock r ρ μ C (r s * (j - 1) + i) s) *
                bregmanDivergence wX
                  (Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)))
                  (X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ))) =
          ∑ m ∈ Finset.range p,
            ∑ i ∈ Finset.range (r s),
              (accTheta r ρ ((r s : ℤ) * ((m + 1 : ℕ) : ℤ) - (r s : ℤ) + (i : ℤ)) *
                accEtaBlock r ρ μ C (r s * (m + 1 - 1) + i) s) *
                bregmanDivergence wX
                  (Xhat ((r s : ℤ) * ((m + 1 : ℕ) : ℤ) - (r s : ℤ) + (i : ℤ)))
                  (X ((r s : ℤ) * ((m + 1 : ℕ) : ℤ) - 2 * (r s : ℤ) + (i : ℤ))) := by
        have hbij : Finset.Ico 1 (p + 1) = (Finset.range p).image (· + 1) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
          · rintro ⟨hx1, hxp⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨m, hmp, rfl⟩; omega
        rw [hbij, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : (r s : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) + (i : ℤ) =
            (r s : ℤ) * ((m + 1 : ℕ) : ℤ) - (r s : ℤ) + (i : ℤ) := by push_cast; ring
        have h2 : (r s : ℤ) * (((m + 1 : ℕ) : ℤ) - 2) + (i : ℤ) =
            (r s : ℤ) * ((m + 1 : ℕ) : ℤ) - 2 * (r s : ℤ) + (i : ℤ) := by push_cast; ring
        rw [h1, h2]
      have htop_eq : (∑ i ∈ Finset.range (r s),
            (accTheta r ρ ((r s : ℤ) * (((p + 1 : ℕ) : ℤ) - 1) + (i : ℤ)) *
              accEtaBlock r ρ μ C (r s * (p + 1 - 1) + i) s) *
              bregmanDivergence wX
                (Xhat ((r s : ℤ) * (((p + 1 : ℕ) : ℤ) - 1) + (i : ℤ)))
                (X ((r s : ℤ) * (((p + 1 : ℕ) : ℤ) - 2) + (i : ℤ)))) =
          ∑ i ∈ Finset.range (r s),
            (accTheta r ρ (((r s * p + i : ℕ) : ℤ)) *
              accEtaBlock r ρ μ C (r s * p + i) s) *
              bregmanDivergence wX
                (Xhat (((r s * p + i : ℕ) : ℤ)))
                (X (((r s * p + i : ℕ) : ℤ) - (r s : ℤ))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : (r s : ℤ) * (((p + 1 : ℕ) : ℤ) - 1) + (i : ℤ) =
            ((r s * p + i : ℕ) : ℤ) := by push_cast; ring
        have h2 : (r s : ℤ) * (((p + 1 : ℕ) : ℤ) - 2) + (i : ℤ) =
            ((r s * p + i : ℕ) : ℤ) - (r s : ℤ) := by push_cast; ring
        have h3 : r s * (p + 1 - 1) + i = r s * p + i := by simp
        rw [h1, h2, h3]
      rw [hIco_shift, htop_eq]
      simp_rw [hterm_eq]
      ring
    refine le_trans (add_le_add hlast hmid) ?_
    rw [← hgroup_N]
    ring_nf
    exact le_rfl
  -- 4. Combine primal, dual, and cross-term bounds (main_v2.tex lines 670-681)
  have hgap_sum : ∑ k ∈ Finset.range (N + 1),
        accTheta r ρ (k : ℤ) * realDualityGap F K Rstar (Xhat (k : ℤ), dualGlobalVec r y k) Z =
      (∑ k ∈ Finset.range (N + 1),
        accTheta r ρ (k : ℤ) *
          (⟪(blockDiagOp K).adjoint (dualGlobalVec r y k), Xhat (k : ℤ) - Z.1⟫_ℝ +
            F (Xhat (k : ℤ)) - F Z.1)) +
      ∑ s : S, ((∑ i_s ∈ Finset.range (N_s s),
          ⟪(∑ i ∈ Finset.range (r s),
              accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) •
                Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
            multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s,
            (K s).adjoint (Z.2 s - y s (i_s : ℤ))⟫_ℝ) +
        ∑ i_s ∈ Finset.range (N_s s),
          (⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s),
              Z.2 s - y s (i_s : ℤ)⟫_ℝ +
            (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) *
              ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal))) := by
    have h1 : ∀ k ∈ Finset.range (N + 1),
        accTheta r ρ (k : ℤ) * realDualityGap F K Rstar (Xhat (k : ℤ), dualGlobalVec r y k) Z =
        accTheta r ρ (k : ℤ) *
          (⟪(blockDiagOp K).adjoint (dualGlobalVec r y k), Xhat (k : ℤ) - Z.1⟫_ℝ +
            F (Xhat (k : ℤ)) - F Z.1) +
        ∑ s : S,
          ((accTheta r ρ (k : ℤ) *
              (⟪K s (Xhat (k : ℤ)), Z.2 s⟫_ℝ - ⟪K s Z.1, y s ((k / r s : ℕ) : ℤ)⟫_ℝ)) -
            accTheta r ρ (k : ℤ) *
              ⟪K s (Xhat (k : ℤ) - Z.1), y s ((k / r s : ℕ) : ℤ)⟫_ℝ +
            accTheta r ρ (k : ℤ) *
              ((Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal - (Rstar s (Z.2 s)).toReal)) := by
      intro k _
      simp only [realDualityGap_def, blockDiagOp_adjoint_apply,
        dualGlobalVec_apply, dualBlockGlobalVal_apply, inner_sub_left,
        ← ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_right]
      have hsum_eq :
          accTheta r ρ (k : ℤ) *
            (⟪Xhat (k : ℤ), ∑ s : S, (K s).adjoint (Z.2 s)⟫_ℝ + F (Xhat (k : ℤ)) -
                ∑ s : S, (Rstar s (Z.2 s)).toReal -
              (⟪Z.1, ∑ s : S, (K s).adjoint (y s ((k / r s : ℕ) : ℤ))⟫_ℝ + F Z.1 -
                ∑ s : S, (Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal)) =
          accTheta r ρ (k : ℤ) *
            (⟪∑ s : S, (K s).adjoint (y s ((k / r s : ℕ) : ℤ)), Xhat (k : ℤ)⟫_ℝ -
              ⟪∑ s : S, (K s).adjoint (y s ((k / r s : ℕ) : ℤ)), Z.1⟫_ℝ +
              F (Xhat (k : ℤ)) - F Z.1) +
            accTheta r ρ (k : ℤ) *
              (⟪Xhat (k : ℤ), ∑ s : S, (K s).adjoint (Z.2 s)⟫_ℝ -
                ⟪Xhat (k : ℤ), ∑ s : S, (K s).adjoint (y s ((k / r s : ℕ) : ℤ))⟫_ℝ +
                ∑ s : S, ((Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal -
                  (Rstar s (Z.2 s)).toReal)) := by
        simp only [Finset.sum_sub_distrib, real_inner_comm Z.1, real_inner_comm (Xhat (k : ℤ))]
        ring
      rw [hsum_eq, inner_sum, inner_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    obtain ⟨hr, -, hEq⟩ := hrNs s
    have hsplit_s : ∑ k ∈ Finset.range (N + 1),
          ((accTheta r ρ (k : ℤ) *
              (⟪K s (Xhat (k : ℤ)), Z.2 s⟫_ℝ - ⟪K s Z.1, y s ((k / r s : ℕ) : ℤ)⟫_ℝ)) -
            accTheta r ρ (k : ℤ) *
              ⟪K s (Xhat (k : ℤ) - Z.1), y s ((k / r s : ℕ) : ℤ)⟫_ℝ +
            accTheta r ρ (k : ℤ) *
              ((Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal - (Rstar s (Z.2 s)).toReal)) =
        (∑ k ∈ Finset.range (r s * N_s s),
          accTheta r ρ (k : ℤ) *
            (⟪K s (Xhat (k : ℤ)), Z.2 s⟫_ℝ - ⟪K s Z.1, y s ((k / r s : ℕ) : ℤ)⟫_ℝ)) -
        (∑ k ∈ Finset.range (r s * N_s s),
          accTheta r ρ (k : ℤ) *
            ⟪K s (Xhat (k : ℤ) - Z.1), y s ((k / r s : ℕ) : ℤ)⟫_ℝ) +
        ∑ k ∈ Finset.range (r s * N_s s),
          accTheta r ρ (k : ℤ) *
            ((Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) := by
      rw [← hEq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hpair := sum_global_dual_pairing (K s) (N_s := N_s s) hr (accTheta r ρ) Xhat
      (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s) (y s)
      (Z.1, Z.2 s) (Z.1, Z.2 s)
    dsimp only at hpair
    rw [hsplit_s, hpair]
    have hR_block : ∑ k ∈ Finset.range (r s * N_s s),
          accTheta r ρ (k : ℤ) *
            ((Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) =
        ∑ i_s ∈ Finset.range (N_s s),
          (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) *
            ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) := by
      rw [sum_range_mul_eq_sum_sum]
      refine Finset.sum_congr rfl fun i_s _ ↦ ?_
      have hconst : ∀ i ∈ Finset.range (r s),
          accTheta r ρ (((r s * i_s + i : ℕ) : ℤ)) *
            ((Rstar s (y s (((r s * i_s + i) / r s : ℕ) : ℤ))).toReal -
              (Rstar s (Z.2 s)).toReal) =
          accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) *
            ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) := fun i hi ↦ by
        have hdiv : (r s * i_s + i) / r s = i_s := by
          rw [Nat.mul_add_div hr, Nat.div_eq_of_lt (Finset.mem_range.1 hi), add_zero]
        rw [hdiv]; push_cast; ring
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    rw [hR_block]
    have hcancel : ∀ a k b c : ℝ, a + k + b - k + c = a + b + c := fun _ _ _ _ ↦ by ring
    rw [hcancel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    funext i_s
    ring
  have hS_bound : ∑ s : S, ((∑ i_s ∈ Finset.range (N_s s),
          ⟪(∑ i ∈ Finset.range (r s),
              accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) •
                Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
            multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s,
            (K s).adjoint (Z.2 s - y s (i_s : ℤ))⟫_ℝ) +
        ∑ i_s ∈ Finset.range (N_s s),
          (⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s),
              Z.2 s - y s (i_s : ℤ)⟫_ℝ +
            (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) *
              ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal))) ≤
      (∑ k ∈ Finset.range (N + 1), ∑ s : S,
        (accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
          bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))) +
      ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s) := by
    have hterm_s : ∀ s : S,
        ((∑ i_s ∈ Finset.range (N_s s),
            ⟪(∑ i ∈ Finset.range (r s),
                accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) •
                  Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
              multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s,
              (K s).adjoint (Z.2 s - y s (i_s : ℤ))⟫_ℝ) +
          ∑ i_s ∈ Finset.range (N_s s),
            (⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (accTheta r ρ) X Xhat s i_s),
                Z.2 s - y s (i_s : ℤ)⟫_ℝ +
              (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) *
                ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal))) ≤
        (∑ k ∈ Finset.range (N + 1),
          (accTheta r ρ (k : ℤ) * accEtaBlock r ρ μ C k s) *
            bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))) +
          τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s) := by
      intro s
      linarith [hmix_bound s, hdual_sum s]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ hterm_s s
    rw [Finset.sum_add_distrib] at hsum
    conv_rhs at hsum => rw [Finset.sum_add_distrib, Finset.sum_comm]
    simpa only [Finset.sum_add_distrib] using hsum
  change _ ≤ (μ * (r3Bar / rBar + 5 * q ^ 2) / (2 * C)) * bregmanDivergence wX Z.1 xInit +
    (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
    ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s)
  linarith [hergZ, hgap_sum, hprimal_sum, hS_bound]

/-- Core `O(1/N^2)` duality-gap bound (`Theorem 3.2`,
`main_v2.tex` lines 611–684) for any dual proximal weights `τ_s ≥ (κ̃_s^2 / ρ_s) *
(4 r_s rBar C / μ)`, under the sharp nonnegativity condition `hRHS_nn` on the RHS bracket. -/
theorem mtpdhg_acc_dualityGap_bound_of_tau_ge [FiniteDimensional ℝ E]
    [∀ s, FiniteDimensional ℝ (Y s)]
    {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)}
    {μ M C : ℝ} {F wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit : E} {yInit : ∀ s, Y s} {N : ℕ} {r N_s : S → ℕ} {ρ τ : S → ℝ}
    {δ : ℕ → E → ℝ} {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F')
    (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hμ : 0 < μ) (hC : 1 ≤ C) (hN : 1 ≤ N)
    (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hτ_ge : ∀ s,
      (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
        (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ) ≤ τ s)
    (hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
      (fun s i_s ↦
        τ s / (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
      (μ / C) δ X Xhat y)
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) (hZY : ∀ s, Z.2 s ∈ erealEffDom (Rstar s))
    (hRHS_nn :
      let rBar : ℝ := weightedRateMoment r ρ 1
      let r2Bar : ℝ := weightedRateMoment r ρ 2
      let r3Bar : ℝ := weightedRateMoment r ρ 3
      0 ≤ (μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
          bregmanDivergence wX Z.1 xInit +
        (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
        ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) :
    let rBar : ℝ := weightedRateMoment r ρ 1
    let r2Bar : ℝ := weightedRateMoment r ρ 2
    let r3Bar : ℝ := weightedRateMoment r ρ 3
    realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      (2 / ((N : ℝ) * ((N : ℝ) + 1))) *
        ((μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
            bregmanDivergence wX Z.1 xInit +
          (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
          ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) := by
  intro rBar r2Bar r3Bar
  have htot := sum_accTheta_mul_realDualityGap_le_of_tau_ge hpE hpF hF hwX hR_conv hR_bot hwY
    hxInit hyInit hμ hC hρ_pos hρ_sum hτ_ge hseq hZX hZY
  dsimp only at htot hRHS_nn
  have hρ_nn : ∀ s, 0 ≤ ρ s := fun s ↦ (hρ_pos s).le
  have hr_ge1 : ∀ s, 1 ≤ r s := fun s ↦ (hseq.1 s).1
  have hrBar_pos : 0 < rBar := by
    linarith [weightedRateMoment_one_ge_one hr_ge1 hρ_nn hρ_sum]
  have hr2Bar_pos : 0 < r2Bar :=
    lt_of_lt_of_le hrBar_pos (weightedRateMoment_one_le_two hr_ge1 hρ_nn)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hΘ_ge : (N : ℝ) * ((N : ℝ) + 1) / 2 ≤
      ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) := by
    have hsum_nat : ∀ M_n : ℕ, ∑ k ∈ Finset.range (M_n + 1), (k : ℝ) =
        (M_n : ℝ) * ((M_n : ℝ) + 1) / 2 := by
      intro M_n
      induction M_n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hle : ∑ k ∈ Finset.range (N + 1), (k : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [accTheta_def]; push_cast
        exact le_add_of_nonneg_right
          (div_nonneg (mul_nonneg (by norm_num) hr2Bar_pos.le) hrBar_pos.le)
    linarith [hsum_nat N]
  set Θ : ℝ := ∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ)
  set RHS : ℝ := (μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
      bregmanDivergence wX Z.1 xInit +
      (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
      ∑ s : S, τ s * bregmanDivergence (wY s) (Z.2 s) (yInit s)
  change Θ * realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤ RHS at htot
  change 0 ≤ RHS at hRHS_nn
  have hhalf_pos : 0 < (N : ℝ) * ((N : ℝ) + 1) / 2 := by positivity
  have hΘ_pos : 0 < Θ := lt_of_lt_of_le hhalf_pos hΘ_ge
  have hinv_le : Θ⁻¹ ≤ 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by
    calc Θ⁻¹ ≤ ((N : ℝ) * ((N : ℝ) + 1) / 2)⁻¹ := inv_anti₀ hhalf_pos hΘ_ge
      _ = 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by field_simp
  have hgap_le1 : realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      Θ⁻¹ * RHS := by
    have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hΘ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hΘ_pos.ne', one_mul] at hmul
    exact hmul
  exact le_trans hgap_le1 (mul_le_mul_of_nonneg_right hinv_le hRHS_nn)

/-- **Theorem 3.2 (`\label{thm:acc_convergence}`, `main_v2.tex` lines 611–684, repaired)**:
accelerated `O(1/N^2)` duality-gap bound with `τ_s = accTau pE pF K r ρ μ C s =
(\widetilde{\kappa}_s^2 / \rho_s) \cdot (4 r_s \overline{r^2} C / \mu)` and the proof-derived
initial primal coefficient `\mu(\overline{r^3}/\overline{r} + 5(\overline{r^2}/\overline{r})^2) /
(2C)`, under the sharp nonnegativity condition `hRHS_nn` on the RHS bracket. -/
theorem mtpdhg_acc_dualityGap_bound [FiniteDimensional ℝ E] [∀ s, FiniteDimensional ℝ (Y s)]
    {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)}
    {μ M C : ℝ} {F wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit : E} {yInit : ∀ s, Y s} {N : ℕ} {r N_s : S → ℕ} {ρ : S → ℝ}
    {δ : ℕ → E → ℝ} {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F')
    (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hμ : 0 < μ) (hC : 1 ≤ C) (hN : 1 ≤ N)
    (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
      (fun s i_s ↦
        accTau pE pF K r ρ μ C s /
          (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
      (μ / C) δ X Xhat y)
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) (hZY : ∀ s, Z.2 s ∈ erealEffDom (Rstar s))
    (hRHS_nn :
      let rBar : ℝ := weightedRateMoment r ρ 1
      let r2Bar : ℝ := weightedRateMoment r ρ 2
      let r3Bar : ℝ := weightedRateMoment r ρ 3
      0 ≤ (μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
          bregmanDivergence wX Z.1 xInit +
        (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
        ∑ s : S, accTau pE pF K r ρ μ C s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) :
    let rBar : ℝ := weightedRateMoment r ρ 1
    let r2Bar : ℝ := weightedRateMoment r ρ 2
    let r3Bar : ℝ := weightedRateMoment r ρ 3
    realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z ≤
      (2 / ((N : ℝ) * ((N : ℝ) + 1))) *
        ((μ * (r3Bar / rBar + 5 * (r2Bar / rBar) ^ 2) / (2 * C)) *
            bregmanDivergence wX Z.1 xInit +
          (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
          ∑ s : S, accTau pE pF K r ρ μ C s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) := by
  have hτ_ge : ∀ s,
      (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s *
        (4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ) ≤
      accTau pE pF K r ρ μ C s := by
    intro s
    dsimp only [accTau]
    have h12 := weightedRateMoment_one_le_two (fun s' ↦ (hseq.1 s').1) (fun s' ↦ (hρ_pos s').le)
    have hκ2 : 0 ≤ (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / ρ s := by
      have := (hρ_pos s).le; positivity
    have hrCμ : 0 ≤ 4 * (r s : ℝ) * C / μ := by positivity
    have hmul : 4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ ≤
        4 * (r s : ℝ) * weightedRateMoment r ρ 2 * C / μ := by
      calc 4 * (r s : ℝ) * weightedRateMoment r ρ 1 * C / μ
          = (4 * (r s : ℝ) * C / μ) * weightedRateMoment r ρ 1 := by ring
        _ ≤ (4 * (r s : ℝ) * C / μ) * weightedRateMoment r ρ 2 :=
            mul_le_mul_of_nonneg_left h12 hrCμ
        _ = 4 * (r s : ℝ) * weightedRateMoment r ρ 2 * C / μ := by ring
    exact mul_le_mul_of_nonneg_left hmul hκ2
  exact mtpdhg_acc_dualityGap_bound_of_tau_ge hpE hpF hF hwX hR_conv hR_bot hwY hxInit hyInit
    hμ hC hN hρ_pos hρ_sum hτ_ge hseq hZX hZY hRHS_nn

end Theorem32

/-! ### 3. Compiling Counterexample to Literal Printed Formula of Theorem 3.2 -/

section CounterexampleTheorem32

/-- Explicit 1D strongly convex instance (`S = Unit`, `E = ℝ`, `𝒳 = Set.Icc 0 1`, `r () = 1`,
`ρ () = 1`, `N = 1`, `F(x) = 50 x^2`, `μ = 100`, `M = 50`, `w_X(x) = x^2 / 2`, `C = 1`,
`K () = 0`, `R^* () = 0`, `x^{init} = 1`, `y^{init} () = 0`, `Z = (0, 0)`) satisfying all
hypotheses of `Theorem 3.2` where `G(Z^1; Z) = 49 / 18 > 5 / 4`,
strictly violating the literal printed bound
`\frac{2}{N(N+1)} \frac{5(\overline{r^2}/\overline{r})^2}{2C} D(X, X^{init})` on line 616 of
`main_v2.tex`. -/
theorem thm_acc_convergence_literal_counterexample :
    let 𝒳 : Set ℝ := Set.Icc 0 1
    let pE : Seminorm ℝ ℝ := normSeminorm ℝ ℝ
    let pF : Unit → Seminorm ℝ ℝ := fun _ ↦ normSeminorm ℝ ℝ
    let μ : ℝ := 100
    let M : ℝ := 50
    let C : ℝ := 1
    let F : ℝ → ℝ := fun x ↦ 50 * x ^ 2
    let F' : ℝ → ℝ := fun x ↦ 100 * x
    let K : Unit → ℝ →L[ℝ] ℝ := fun _ ↦ 0
    let Rstar : Unit → ℝ → EReal := fun _ _ ↦ 0
    let wX : ℝ → ℝ := halfNormSq
    let wY : Unit → ℝ → ℝ := fun _ ↦ halfNormSq
    let xInit : ℝ := 1
    let yInit : Unit → ℝ := fun _ ↦ 0
    let N : ℕ := 1
    let r : Unit → ℕ := fun _ ↦ 1
    let N_s : Unit → ℕ := fun _ ↦ 2
    let ρ : Unit → ℝ := fun _ ↦ 1
    let δ : ℕ → ℝ → ℝ := fun _ _ ↦ 0
    let X : ℤ → ℝ := fun k ↦ if k < 0 then 1 else if k = 0 then (1 / 3 : ℝ) else (1 / 6 : ℝ)
    let Xhat : ℤ → ℝ := X
    let y : Unit → ℤ → ℝ := fun _ _ ↦ 0
    let Z : ℝ × PiLp 2 (fun _ : Unit ↦ ℝ) := (0, 0)
    IsDefiniteSeminorm pE ∧
      (∀ s, IsDefiniteSeminorm (pF s)) ∧
      IsSubgradBregmanBounded 𝒳 pE μ M F F' ∧
      IsDistanceGeneratingFun 𝒳 pE 1 wX ∧
      IsBregmanQuadBounded 𝒳 pE C wX ∧
      (∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal)) ∧
      (∀ s u, Rstar s u ≠ ⊥) ∧
      (∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s)) ∧
      xInit ∈ 𝒳 ∧
      (∀ s, yInit s ∈ erealEffDom (Rstar s)) ∧
      0 < μ ∧
      1 ≤ C ∧
      1 ≤ N ∧
      (∀ s, 0 < ρ s) ∧
      ∑ s : Unit, ρ s = 1 ∧
      IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
        (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
        (fun s i_s ↦
          accTau pE pF K r ρ μ C s /
            (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
        (μ / C) δ X Xhat y ∧
      Z.1 ∈ 𝒳 ∧
      (∀ s, Z.2 s ∈ erealEffDom (Rstar s)) ∧
      (2 / ((N : ℝ) * ((N : ℝ) + 1))) *
        ((5 * (weightedRateMoment r ρ 2 / weightedRateMoment r ρ 1) ^ 2 / (2 * C)) *
            bregmanDivergence wX Z.1 xInit +
          (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
          ∑ s : Unit, accTau pE pF K r ρ μ C s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) <
        realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z := by
  intro 𝒳 pE pF μ M C F F' K Rstar wX wY xInit yInit N r N_s ρ δ X Xhat y Z
  have hpE : IsDefiniteSeminorm pE := fun x hx ↦ norm_eq_zero.1 hx
  have hpF : ∀ s, IsDefiniteSeminorm (pF s) := fun _ x hx ↦ norm_eq_zero.1 hx
  have hF : IsSubgradBregmanBounded 𝒳 pE μ M F F' := by
    refine ⟨convex_Icc 0 1, by norm_num [μ], by norm_num [M], fun x hx x' hx' ↦ ?_⟩
    have hdiff : F x - F x' - ⟪F' x', x - x'⟫_ℝ = 50 * (x - x') ^ 2 := by
      dsimp only [F, F']
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have habs : |x - x'| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩
    have hpE_eq : pE (x - x') = |x - x'| := by
      dsimp only [pE]; rw [coe_normSeminorm, Real.norm_eq_abs]
    rw [hdiff, hpE_eq, sq_abs]
    refine ⟨by norm_num [μ], ?_⟩
    dsimp only [M]
    nlinarith [abs_nonneg (x - x'), sq_abs (x - x')]
  have hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX :=
    isDistanceGeneratingFun_halfNormSq (convex_Icc 0 1)
  have hwX_up : IsBregmanQuadBounded 𝒳 pE C wX := by
    simpa only [C] using isBregmanQuadBounded_halfNormSq 𝒳
  have hdomR : ∀ s : Unit, erealEffDom (Rstar s) = Set.univ := fun _ ↦ by
    ext u; simp [erealEffDom_def, Rstar]
  have hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal) := by
    intro s; rw [hdomR s]; exact convexOn_const 0 convex_univ
  have hR_bot : ∀ s u, Rstar s u ≠ ⊥ := fun _ _ ↦ by simp [Rstar]
  have hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s) := by
    intro s; rw [hdomR s]; exact isDistanceGeneratingFun_halfNormSq convex_univ
  have hr1 : weightedRateMoment r ρ 1 = 1 := by simp [weightedRateMoment, r, ρ]
  have hr2 : weightedRateMoment r ρ 2 = 1 := by simp [weightedRateMoment, r, ρ]
  have hθ0 : accTheta r ρ 0 = 2 := by simp [accTheta, hr1, hr2]
  have hθ1 : accTheta r ρ 1 = 3 := by simp [accTheta, hr1, hr2]; norm_num
  have hη0 : accEta r ρ μ C 0 = 50 := by simp [accEta, hr1, hr2, μ, C]; norm_num
  have hη1 : accEta r ρ μ C 1 = 100 := by simp [accEta, hr1, hr2, μ, C]; norm_num
  have hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (accTheta r ρ) (accEtaBlock r ρ μ C)
      (fun s i_s ↦
        accTau pE pF K r ρ μ C s /
          (∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))))
      (μ / C) δ X Xhat y := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s; simp [N, r, N_s]
    · intro k' hk'; simp [X, Xhat, xInit, hk']
    · intro s i' hi'; simp [y, yInit]
    · intro s i_s hi_s
      rw [hdomR s]
      refine ⟨Set.mem_univ _, fun y_s _ ↦ ?_⟩
      have hτ_nn : 0 ≤ accTau pE pF K r ρ μ C s /
          ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) := by
        have h1 : 0 ≤ accTau pE pF K r ρ μ C s := by
          dsimp only [accTau]
          have := dualAdjointOpNorm_nonneg hpE (hpF s) (K s)
          have hr2_p : 0 < weightedRateMoment r ρ 2 := by linarith
          norm_num [r, hr2, C, μ, ρ]; positivity
        have h2 : 0 ≤ ∑ i ∈ Finset.range (r s), accTheta r ρ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) :=
          Finset.sum_nonneg fun i _ ↦ by
            dsimp only [accTheta]; rw [hr1, hr2]
            exact add_nonneg (Int.cast_nonneg (by positivity)) (by norm_num)
        exact div_nonneg h1 h2
      simp only [K, Rstar, EReal.toReal_zero, zero_apply, smul_zero, neg_zero,
        inner_zero_left, zero_add, wY, y, bregmanDivergence_halfNormSq, sub_zero]
      have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ‖y_s‖ ^ 2 := by positivity
      simpa using mul_nonneg hτ_nn hsq_nn
    · intro k hk
      have hKadj : ∀ (v : PiLp 2 (fun _ : Unit ↦ ℝ)) (z : ℝ),
          ⟪(blockDiagOp K).adjoint v, z⟫_ℝ = 0 := fun v z ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪v, blockDiagOp K z⟫_ℝ = 0
        have hz : blockDiagOp K z = 0 := by ext s; simp [blockDiagOp_apply, K]
        rw [hz, inner_zero_right]
      have hk2 : k = 0 ∨ k = 1 := by
        have : k < 2 := Finset.mem_range.1 hk; omega
      rcases hk2 with rfl | rfl
      · have hx0 : X (0 : ℤ) = (1 / 3 : ℝ) := by simp [X]
        have hxhat0 : Xhat (0 : ℤ) = (1 / 3 : ℝ) := hx0
        have hx0_mem : X (0 : ℤ) ∈ 𝒳 := by
          rw [hx0]; exact ⟨by norm_num, by norm_num⟩
        refine ⟨hx0_mem, hx0_mem, fun u _ ↦ ?_⟩
        have hηb : ∑ s : Unit, accEtaBlock r ρ μ C 0 s = 50 := by
          simp [accEtaBlock, hη0, ρ]
        have hsum_blk : ∀ z : ℝ,
            ∑ s : Unit, accEtaBlock r ρ μ C 0 s * bregmanDivergence wX z (X ((0 : ℤ) - (r s : ℤ))) =
              50 * ((1 / 2 : ℝ) * (z - 1) ^ 2) := fun z ↦ by
          rw [Fintype.sum_unique]
          have hr_val : r PUnit.unit = 1 := rfl
          have hxdel : X ((0 : ℤ) - (r PUnit.unit : ℤ)) = 1 := by simp [X, hr_val]
          rw [hxdel, accEtaBlock_def, hη0]
          simp [ρ, wX]
        change primalSubproblemObj F wX K (dualGlobalVec r y 0) (fun s ↦ accEtaBlock r ρ μ C 0 s)
            (fun s ↦ X ((0 : ℤ) - (r s : ℤ))) (Xhat (0 : ℤ)) ≤
          primalSubproblemObj F wX K (dualGlobalVec r y 0) (fun s ↦ accEtaBlock r ρ μ C 0 s)
            (fun s ↦ X ((0 : ℤ) - (r s : ℤ))) u -
            (μ / C + ∑ s : Unit, accEtaBlock r ρ μ C 0 s) * bregmanDivergence wX u (X (0 : ℤ)) +
            δ 0 u
        rw [primalSubproblemObj_apply, primalSubproblemObj_apply, hsum_blk, hsum_blk]
        simp only [hKadj, hηb, hx0, hxhat0, wX, bregmanDivergence_halfNormSq,
          F, μ, C, δ, add_zero, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (u - (1 / 3 : ℝ))]
      · have hx1 : X (1 : ℤ) = (1 / 6 : ℝ) := by simp [X]
        have hxhat1 : Xhat (1 : ℤ) = (1 / 6 : ℝ) := hx1
        have hx1_mem : X (1 : ℤ) ∈ 𝒳 := by
          rw [hx1]; exact ⟨by norm_num, by norm_num⟩
        refine ⟨hx1_mem, hx1_mem, fun u _ ↦ ?_⟩
        have hηb : ∑ s : Unit, accEtaBlock r ρ μ C 1 s = 100 := by
          simp [accEtaBlock, hη1, ρ]
        have hsum_blk : ∀ z : ℝ,
            ∑ s : Unit, accEtaBlock r ρ μ C 1 s * bregmanDivergence wX z (X ((1 : ℤ) - (r s : ℤ))) =
              100 * ((1 / 2 : ℝ) * (z - (1 / 3 : ℝ)) ^ 2) := fun z ↦ by
          rw [Fintype.sum_unique]
          have hr_val : r PUnit.unit = 1 := rfl
          have hxdel : X ((1 : ℤ) - (r PUnit.unit : ℤ)) = (1 / 3 : ℝ) := by simp [X, hr_val]
          rw [hxdel, accEtaBlock_def, hη1]
          simp [ρ, wX]
        change primalSubproblemObj F wX K (dualGlobalVec r y 1) (fun s ↦ accEtaBlock r ρ μ C 1 s)
            (fun s ↦ X ((1 : ℤ) - (r s : ℤ))) (Xhat (1 : ℤ)) ≤
          primalSubproblemObj F wX K (dualGlobalVec r y 1) (fun s ↦ accEtaBlock r ρ μ C 1 s)
            (fun s ↦ X ((1 : ℤ) - (r s : ℤ))) u -
            (μ / C + ∑ s : Unit, accEtaBlock r ρ μ C 1 s) * bregmanDivergence wX u (X (1 : ℤ)) +
            δ 1 u
        rw [primalSubproblemObj_apply, primalSubproblemObj_apply, hsum_blk, hsum_blk]
        simp only [hKadj, hηb, hx1, hxhat1, wX, bregmanDivergence_halfNormSq,
          F, μ, C, δ, add_zero, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (u - (1 / 6 : ℝ))]
  have hbound_val : (2 / ((N : ℝ) * ((N : ℝ) + 1))) *
      ((5 * (weightedRateMoment r ρ 2 / weightedRateMoment r ρ 1) ^ 2 / (2 * C)) *
          bregmanDivergence wX Z.1 xInit +
        (∑ k ∈ Finset.range (N + 1), accTheta r ρ (k : ℤ) * δ k Z.1) +
        ∑ s : Unit, accTau pE pF K r ρ μ C s * bregmanDivergence (wY s) (Z.2 s) (yInit s)) =
      5 / 4 := by
    simp only [N, hr1, hr2, C, wX, bregmanDivergence_halfNormSq, Z, xInit, δ,
      Fintype.univ_punit, Finset.sum_singleton, accTau, K, yInit, Finset.sum_const_zero,
      add_zero, mul_zero]
    norm_num
  have hgap_val :
      realDualityGap F K Rstar (ergodicOutput N r (accTheta r ρ) Xhat y) Z = 49 / 18 := by
    have herg_x : (ergodicOutput N r (accTheta r ρ) Xhat y).1 = 7 / 30 := by
      simp only [ergodicOutput_def, N, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.cast_zero, Nat.cast_one, hθ0, hθ1, smul_eq_mul]
      have hx0 : Xhat 0 = (1 / 3 : ℝ) := by simp [Xhat, X]
      have hx1 : Xhat 1 = (1 / 6 : ℝ) := by simp [Xhat, X]
      rw [hx0, hx1]; norm_num
    simp only [realDualityGap_def, herg_x, F, K, Rstar, EReal.toReal_zero,
      Fintype.univ_punit, Finset.sum_singleton, Z]
    norm_num
  refine ⟨hpE, hpF, hF, hwX, hwX_up, hR_conv, hR_bot, hwY,
    ⟨by norm_num [xInit], by norm_num [xInit]⟩,
    fun s ↦ by rw [hdomR s]; exact Set.mem_univ _, by norm_num [μ], by norm_num [C],
    by norm_num [N], fun _ ↦ by norm_num [ρ], by simp [ρ], hseq,
    ⟨by norm_num [Z], by norm_num [Z]⟩,
    fun s ↦ by rw [hdomR s]; exact Set.mem_univ _, ?_⟩
  rw [hbound_val, hgap_val]
  norm_num

end CounterexampleTheorem32

end Papers.arxiv_2506_15387
