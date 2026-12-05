module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Arzuka, Parin Chaipunya, and Poom Kumam,
"A self-adaptive subgradient extragradient method with conjugate gradient-type direction for
pseudomonotone variational inequalities", arXiv:2505.03614 (v1), https://arxiv.org/abs/2505.03614v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2505_03614.Algorithm

import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Strong Convergence of the Self-Adaptive Subgradient Extragradient CG Method

This module formalizes the main strong convergence theorem of Section 3 (lines 529–604) of Arzuka,
Chaipunya, and Kumam, *A self-adaptive subgradient extragradient method with conjugate
gradient-type direction for pseudomonotone variational inequalities* (`arXiv:2505.03614v1`),
together with weak cluster-point characterizations and concrete infinite-dimensional models on
$\ell^2(\mathbb{N}, \mathbb{R})$, proved under standard Lean axioms:

1. **Subsequence step-residual vanishing and asymptotic variational lower bounds**: when
   $\xi_{\varphi(r)} \to 0$, the step residuals $\|x_{\varphi(r)} - w_{\varphi(r)}\|$,
   $\|w_{\varphi(r)} - y_{\varphi(r)}\|$, and $\|x_{\varphi(r)} - y_{\varphi(r)}\|$ tend to $0$,
   and both $\{x_{\varphi(r)}\}$ and $\{w_{\varphi(r)}\}$ satisfy
   $\liminf_{r \to \infty} \langle B(u_r), s - u_r \rangle \ge 0$ for every $s \in C$.
2. **Weak cluster-point inclusion in $\mathrm{VIP}(B, C)$**: weak limits of sequences in $C$
   obeying the asymptotic variational lower bound lie in $\mathrm{VIP}(B, C)$ under global
   pseudomonotonicity, continuity, and `IsWeaklyZeroClosedOn C B`, or under monotonicity and
   continuity on $C$ with no weak continuity hypothesis.
3. **Strong convergence $x_j \to P_{\mathrm{VIP}(B, C)}(\rho)$**: proved under weak
   zero-closedness, sequential weak continuity, monotonicity on $C$ or $H$, and in finite
   dimensions under Assumption 1 alone.
4. **Sequence-space counterexample and non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$**:
   `erratum7Op` separates Assumption 1 from weak cluster-point VIP inclusion on the unit ball of
   $\ell^2(\mathbb{N}, \mathbb{R})$, while `intended_domain_nonvacuity_ell2` certifies all
   hypotheses of `tendsto_algoX_of_isWeaklyZeroClosedOn` jointly for a non-monotone,
   non-sequentially-weakly-continuous operator with nonzero $\Gamma_j = (1 / 2)^j$.

## Main declarations

- `Papers.arxiv_2505_03614.tendsto_norm_algoX_sub_algoW_zero_of_tendsto_algoXi`,
  `Papers.arxiv_2505_03614.tendsto_norm_algoW_sub_algoY_zero_of_tendsto_algoXi`,
  `Papers.arxiv_2505_03614.tendsto_norm_algoX_sub_algoY_zero_of_tendsto_algoXi`: step-residual
  vanishing from $\xi_{\varphi(r)} \to 0$.
- `Papers.arxiv_2505_03614.eventually_neg_lt_inner_algoX_of_tendsto`,
  `Papers.arxiv_2505_03614.eventually_neg_lt_inner_algoW_of_tendsto`,
  `Papers.arxiv_2505_03614.zero_le_liminf_inner_algoX_of_tendsto`,
  `Papers.arxiv_2505_03614.zero_le_liminf_inner_algoW_of_tendsto`: eventual and `EReal` `liminf`
  variational lower bounds.
- `Papers.arxiv_2505_03614.mem_vipSet_of_tendsto_toWeakSpace_of_isWeaklyZeroClosedOn`,
  `Papers.arxiv_2505_03614.mem_vipSet_of_tendsto_toWeakSpace_of_isMonotoneOperatorOn`: weak
  cluster-point inclusion in `vipSet C B`.
- `Papers.arxiv_2505_03614.tendsto_algoX_of_isWeaklyZeroClosedOn`,
  `Papers.arxiv_2505_03614.tendsto_algoX_of_isSeqWeakContinuousOn`,
  `Papers.arxiv_2505_03614.tendsto_algoX_of_isMonotoneOperatorOn`,
  `Papers.arxiv_2505_03614.tendsto_algoX_of_isMonotoneOperator`,
  `Papers.arxiv_2505_03614.tendsto_algoX_of_finiteDimensional`: strong convergence of `algoX` to
  `Metric.nearestPointProj (vipSet C B) ρ`.
- `Papers.arxiv_2505_03614.ell2Real`, `Papers.arxiv_2505_03614.erratum7Op`,
  `Papers.arxiv_2505_03614.erratum7Op_def`, `Papers.arxiv_2505_03614.erratum7Op_apply`,
  `Papers.arxiv_2505_03614.erratum7_weak_cluster_counterexample`,
  `Papers.arxiv_2505_03614.intended_domain_nonvacuity_ell2`: $\ell^2(\mathbb{N}, \mathbb{R})$
  counterexample and infinite-dimensional non-vacuity witness.

## Source correspondence

Anchored to `subgrad-extragrad-cg-draft1.tex` (`arXiv:2505.03614v1`):

- Section 3, step-residual vanishing (`\eqref{TT1}`, lines 539–544):
  `Papers.arxiv_2505_03614.tendsto_norm_algoX_sub_algoW_zero_of_tendsto_algoXi`,
  `Papers.arxiv_2505_03614.tendsto_norm_algoW_sub_algoY_zero_of_tendsto_algoXi`,
  `Papers.arxiv_2505_03614.tendsto_norm_algoX_sub_algoY_zero_of_tendsto_algoXi`.
- Section 3, asymptotic variational lower bound (lines 545–556):
  `Papers.arxiv_2505_03614.eventually_neg_lt_inner_algoX_of_tendsto`,
  `Papers.arxiv_2505_03614.eventually_neg_lt_inner_algoW_of_tendsto`,
  `Papers.arxiv_2505_03614.zero_le_liminf_inner_algoX_of_tendsto`,
  `Papers.arxiv_2505_03614.zero_le_liminf_inner_algoW_of_tendsto`.
- Section 3, weak cluster-point VIP inclusion (`\eqref{cvb}`, `\eqref{cvb1}`, `\eqref{cvb10}`,
  lines 556–579):
  `Papers.arxiv_2505_03614.mem_vipSet_of_tendsto_toWeakSpace_of_isWeaklyZeroClosedOn`,
  `Papers.arxiv_2505_03614.mem_vipSet_of_tendsto_toWeakSpace_of_isMonotoneOperatorOn`,
  `Papers.arxiv_2505_03614.ell2Real`, `Papers.arxiv_2505_03614.erratum7Op`,
  `Papers.arxiv_2505_03614.erratum7Op_def`, `Papers.arxiv_2505_03614.erratum7Op_apply`,
  `Papers.arxiv_2505_03614.erratum7_weak_cluster_counterexample`.
- Section 3, Theorem 3.4 (`\eqref{Tq9}`, `\eqref{ttT9}`, lines 530–603):
  `Papers.arxiv_2505_03614.tendsto_algoX_of_isWeaklyZeroClosedOn`,
  `Papers.arxiv_2505_03614.tendsto_algoX_of_isSeqWeakContinuousOn`,
  `Papers.arxiv_2505_03614.tendsto_algoX_of_isMonotoneOperatorOn`,
  `Papers.arxiv_2505_03614.tendsto_algoX_of_isMonotoneOperator`,
  `Papers.arxiv_2505_03614.tendsto_algoX_of_finiteDimensional`,
  `Papers.arxiv_2505_03614.intended_domain_nonvacuity_ell2`.

## Formalization Notes

1. **Theorem 3.4 statement vs. line 570 weak-continuity hypothesis**: Assumption 1 (lines 347–357)
   and Theorem 3.4 (lines 530–533) state only $(A_1)$–$(A_4)$, while line 570 uses sequential weak
   continuity of $B$ on $C$ to exclude $\|B(x_{j_i})\| \to 0$ when $B(\tau) \ne 0$. On
   $\ell^2(\mathbb{N}, \mathbb{R})$, `Papers.arxiv_2505_03614.erratum7Op` on the closed unit ball
   satisfies $(A_1)$–$(A_3)$ while $u_n = e_{n+1} \in C$ satisfies $u_n \rightharpoonup 0$,
   $\|B(u_n)\| \to 0$, and $\langle B(u_n), s - u_n \rangle \to 0$ for all $s \in C$, yet
   $0 \notin \mathrm{VIP}(B, C)$ (`Papers.arxiv_2505_03614.erratum7_weak_cluster_counterexample`).
   Strong convergence holds under `IsWeaklyZeroClosedOn C B`, `IsSeqWeakContinuousOn C B`,
   monotonicity (`GameTheory.IsMonotoneOperatorOn C B` / `IsMonotoneOperator B`), or
   `[FiniteDimensional ℝ H]`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03614

open Filter Finset Set Topology

/-! ### 1. Subsequence step-residual vanishing and asymptotic variational lower bounds -/

section StepResidualAndAsymptoticVI

private lemma tendsto_norm_zero_of_sq {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (hf : Tendsto (fun r ↦ ‖f r‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ‖f r‖) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hf
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun r ↦ Real.sqrt_sq (norm_nonneg _)

section NormedInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tendsto_sum_sq_zero_of_tendsto_algoXi (C : Set H) {B : H → H} {μ : ℝ} (ψ : ℝ)
    {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ_sum : Summable Γ) (x₀ ρ : H) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hξ : Tendsto (fun r ↦ algoXi C B μ ψ lam₀ α Γ x₀ ρ (φ r)) atTop (𝓝 0)) :
    Tendsto (fun r ↦
      ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ ^ 2 +
        ‖algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r) - algoY C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ ^ 2)
      atTop (𝓝 0) := by
  have h1_sub : Tendsto (fun r ↦ 1 - α (φ r)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hα_lim.comp hφ.tendsto_atTop)
  have hev_α : ∀ᶠ r in atTop, (1 / 2 : ℝ) ≤ 1 - α (φ r) :=
    ((tendsto_order.mp h1_sub).1 (1 / 2) (by norm_num)).mono fun _ hr ↦ hr.le
  let c : ℝ := (1 / 2) * ((1 - μ) / 2)
  have hc_pos : 0 < c := by dsimp only [c]; linarith [hμ.2]
  have hdiv : Tendsto (fun r ↦ algoXi C B μ ψ lam₀ α Γ x₀ ρ (φ r) / c) atTop (𝓝 0) := by
    simpa using hξ.div_const c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  filter_upwards [hev_α,
    (eventually_ge_half_one_sub_algoQ C B ψ hμ hL hlam₀ hB α hΓ_sum.tendsto_atTop_zero
      x₀ ρ).filter_mono hφ.tendsto_atTop] with r hrα hrq
  rw [le_div_iff₀ hc_pos, algoXi_def]
  have hprod : c ≤ (1 - α (φ r)) * algoQ C B μ ψ lam₀ α Γ x₀ ρ (φ r) :=
    mul_le_mul hrα hrq (by linarith [hμ.2]) (by linarith)
  rw [mul_comm _ c]
  exact mul_le_mul_of_nonneg_right hprod (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Along any strictly increasing subsequence $\varphi$ with $\xi_{\varphi(r)} \to 0$, the
predictor residual $\|x_{\varphi(r)} - w_{\varphi(r)}\|$ converges to $0$. -/
theorem tendsto_norm_algoX_sub_algoW_zero_of_tendsto_algoXi (C : Set H) {B : H → H} {μ : ℝ}
    (ψ : ℝ) {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ_sum : Summable Γ) (x₀ ρ : H) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hξ : Tendsto (fun r ↦ algoXi C B μ ψ lam₀ α Γ x₀ ρ (φ r)) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) -
      algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_sq <| squeeze_zero (fun _ ↦ sq_nonneg _)
    (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _))
    (tendsto_sum_sq_zero_of_tendsto_algoXi C ψ hμ hL hlam₀ hB hα_lim hΓ_sum x₀ ρ hφ hξ)

/-- Along any strictly increasing subsequence $\varphi$ with $\xi_{\varphi(r)} \to 0$, the
extragradient residual $\|w_{\varphi(r)} - y_{\varphi(r)}\|$ converges to $0$. -/
theorem tendsto_norm_algoW_sub_algoY_zero_of_tendsto_algoXi (C : Set H) {B : H → H} {μ : ℝ}
    (ψ : ℝ) {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ_sum : Summable Γ) (x₀ ρ : H) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hξ : Tendsto (fun r ↦ algoXi C B μ ψ lam₀ α Γ x₀ ρ (φ r)) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ‖algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r) -
      algoY C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_sq <| squeeze_zero (fun _ ↦ sq_nonneg _)
    (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _))
    (tendsto_sum_sq_zero_of_tendsto_algoXi C ψ hμ hL hlam₀ hB hα_lim hΓ_sum x₀ ρ hφ hξ)

/-- Along any strictly increasing subsequence $\varphi$ with $\xi_{\varphi(r)} \to 0$, the
combined step residual $\|x_{\varphi(r)} - y_{\varphi(r)}\|$ converges to $0$. -/
theorem tendsto_norm_algoX_sub_algoY_zero_of_tendsto_algoXi (C : Set H) {B : H → H} {μ : ℝ}
    (ψ : ℝ) {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ_sum : Summable Γ) (x₀ ρ : H) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hξ : Tendsto (fun r ↦ algoXi C B μ ψ lam₀ α Γ x₀ ρ (φ r)) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) -
      algoY C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0) := by
  have hxw := tendsto_norm_algoX_sub_algoW_zero_of_tendsto_algoXi C ψ hμ hL hlam₀ hB hα_lim
    hΓ_sum x₀ ρ hφ hξ
  have hwy := tendsto_norm_algoW_sub_algoY_zero_of_tendsto_algoXi C ψ hμ hL hlam₀ hB hα_lim
    hΓ_sum x₀ ρ hφ hξ
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _) (by simpa using hxw.add hwy)

end NormedInner

private lemma zero_le_liminf_ereal_of_eventually_neg_lt {f : ℕ → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, -ε < f r) :
    (0 : EReal) ≤ liminf (fun r ↦ (f r : EReal)) atTop := by
  have hle_neg : ∀ ε : ℝ, 0 < ε → ((-ε : ℝ) : EReal) ≤ liminf (fun r ↦ (f r : EReal)) atTop :=
    fun ε hε ↦ le_liminf_of_le (by isBoundedDefault) <|
      (hf ε hε).mono fun _ hr ↦ EReal.coe_le_coe_iff.mpr hr.le
  refine le_of_forall_lt fun b hb ↦ ?_
  induction b using EReal.rec with
  | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe (-1)) (hle_neg 1 zero_lt_one)
  | coe c =>
    have hc : c < 0 := EReal.coe_neg'.mp hb
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (hle_neg (-c / 2) (by linarith))
  | top => exact absurd hb (not_lt_of_ge le_top)

private lemma exists_le_of_tendsto_zero {f : ℕ → ℝ} (hf0 : ∀ r, 0 ≤ f r)
    (hf : Tendsto f atTop (𝓝 0)) : ∃ M : ℝ, ∀ r : ℕ, f r ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hf).2 1 zero_lt_one)
  refine ⟨max 1 (∑ k ∈ range N, f k), fun r ↦ ?_⟩
  by_cases hr : N ≤ r
  · exact (hN r hr).le.trans (le_max_left _ _)
  · exact (Finset.single_le_sum (fun k _ ↦ hf0 k)
      (Finset.mem_range.mpr (Nat.lt_of_not_le hr))).trans (le_max_right _ _)

section CompleteInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma eventually_neg_lt_inner_algoX_sub_algoW_of_tendsto {C : Set H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H} {μ ψ lam₀ : ℝ}
    (hμ : 0 < μ) (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) (α : ℕ → ℝ) {Γ : ℕ → ℝ} (hΓ₀ : ∀ j, 0 ≤ Γ j)
    (hΓ_sum : Summable Γ) (x₀ ρ : H) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hbdd_w : ∃ M : ℝ, ∀ r : ℕ, ‖algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ ≤ M)
    (hxw : Tendsto (fun r ↦ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) -
      algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0))
    {s : H} (hs : s ∈ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, -ε < inner ℝ (B (algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)))
      (s - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)) := by
  obtain ⟨M, hM⟩ := hbdd_w
  let c₀ : ℝ := min (μ / (L : ℝ)) lam₀
  have hc₀_pos : 0 < c₀ := lt_min (div_pos hμ (NNReal.coe_pos.mpr hL)) hlam₀
  let K : ℝ := max 0 M + ‖s‖
  let R : ℕ → ℝ := fun r ↦ ((1 / c₀) * K) *
    ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ + K * Γ (φ r)
  have hR_zero : Tendsto R atTop (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ ((1 / c₀) * K) *
        ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0) := by
      simpa using hxw.const_mul ((1 / c₀) * K)
    have h2 : Tendsto (fun r ↦ K * Γ (φ r)) atTop (𝓝 0) := by
      simpa using (hΓ_sum.tendsto_atTop_zero.comp hφ.tendsto_atTop).const_mul K
    simpa [R] using h1.add h2
  filter_upwards [(tendsto_order.mp hR_zero).2 ε hε] with r hr_lt
  set j := φ r
  set xj := algoX C B μ ψ lam₀ α Γ x₀ ρ j
  set wj := algoW C B μ ψ lam₀ α Γ x₀ ρ j
  set lj := algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j
  set θj := algoTheta C B μ ψ lam₀ α Γ x₀ ρ j
  set dj := algoDir C B μ ψ lam₀ α Γ x₀ ρ j
  have hlj_ge : c₀ ≤ lj := min_div_le_algoStepSize C B ψ lam₀ hμ hL hB α Γ x₀ ρ j
  have hlj_pos : 0 < lj := lt_of_lt_of_le hc₀_pos hlj_ge
  have hproj : inner ℝ (xj + lj • algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - wj) (s - wj) ≤ 0 := by
    simpa only [wj, algoW_eq] using
      inner_sub_nearestPointProj_le_zero ⟨s, hs⟩ hC_closed hC_conv _ hs
  have hvec : xj + lj • algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - wj =
      (xj - wj) - lj • B xj + (lj * θj) • dj := by
    rw [algoDir_succ, smul_add, smul_neg, smul_smul]; abel
  have hdiv : 0 ≤ (1 / lj) * inner ℝ (xj - wj) (wj - s) + θj * inner ℝ dj (wj - s) +
      inner ℝ (B xj) (s - wj) := by
    have hnonneg : 0 ≤ inner ℝ ((xj - wj) - lj • B xj + (lj * θj) • dj) (wj - s) := by
      rw [← hvec, show wj - s = -(s - wj) by abel, inner_neg_right]; linarith
    have hexp : inner ℝ ((xj - wj) - lj • B xj + (lj * θj) • dj) (wj - s) =
        inner ℝ (xj - wj) (wj - s) + (lj * θj) * inner ℝ dj (wj - s) +
          lj * inner ℝ (B xj) (s - wj) := by
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        show wj - s = -(s - wj) by abel, inner_neg_right, inner_neg_right, inner_neg_right]
      ring
    have hmul := mul_nonneg (one_div_pos.mpr hlj_pos).le (hexp ▸ hnonneg)
    have hlj_ne : lj ≠ 0 := hlj_pos.ne'
    have hsimpl : (1 / lj) * (inner ℝ (xj - wj) (wj - s) + (lj * θj) * inner ℝ dj (wj - s) +
        lj * inner ℝ (B xj) (s - wj)) =
        (1 / lj) * inner ℝ (xj - wj) (wj - s) + θj * inner ℝ dj (wj - s) +
          inner ℝ (B xj) (s - wj) := by
      field_simp [hlj_ne]
    linarith
  have hws_norm : ‖wj - s‖ ≤ K :=
    (norm_sub_le wj s).trans (add_le_add ((hM r).trans (le_max_right 0 M)) le_rfl)
  have ht1 : (1 / lj) * inner ℝ (xj - wj) (wj - s) ≤ ((1 / c₀) * K) * ‖xj - wj‖ := by
    calc (1 / lj) * inner ℝ (xj - wj) (wj - s)
        ≤ (1 / lj) * (‖xj - wj‖ * ‖wj - s‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (one_div_pos.mpr hlj_pos).le
      _ ≤ (1 / c₀) * (‖xj - wj‖ * K) :=
          mul_le_mul (one_div_le_one_div_of_le hc₀_pos hlj_ge)
            (mul_le_mul_of_nonneg_left hws_norm (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (one_div_pos.mpr hc₀_pos).le
      _ = ((1 / c₀) * K) * ‖xj - wj‖ := by ring
  have ht2 : θj * inner ℝ dj (wj - s) ≤ K * Γ j := by
    have hθ_nonneg : 0 ≤ θj := algoTheta_nonneg C B μ ψ lam₀ α Γ x₀ ρ (hΓ₀ j) hψ
    calc θj * inner ℝ dj (wj - s)
        ≤ θj * (‖dj‖ * ‖wj - s‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hθ_nonneg
      _ = (θj * ‖dj‖) * ‖wj - s‖ := by ring
      _ ≤ Γ j * K := mul_le_mul
          (algoTheta_mul_norm_algoDir_le C B μ ψ lam₀ α Γ x₀ ρ (hΓ₀ j) hψ) hws_norm
          (norm_nonneg _) (hΓ₀ j)
      _ = K * Γ j := mul_comm _ _
  change -ε < inner ℝ (B xj) (s - wj)
  have hR_def : R r = ((1 / c₀) * K) * ‖xj - wj‖ + K * Γ j := rfl
  linarith

/-- Eventual variational lower bound for $\{w_{\varphi(r)}\}$: along any strictly increasing
subsequence $\varphi$ on which $\{w_{\varphi(r)}\}$ is bounded and
$\|x_{\varphi(r)} - w_{\varphi(r)}\| \to 0$, for every $s \in C$ and $\varepsilon > 0$ one has
$-\varepsilon < \langle B(w_{\varphi(r)}), s - w_{\varphi(r)} \rangle$ eventually. -/
theorem eventually_neg_lt_inner_algoW_of_tendsto {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {B : H → H} {μ ψ lam₀ : ℝ} (hμ : 0 < μ) (hψ : 0 < ψ)
    {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    (α : ℕ → ℝ) {Γ : ℕ → ℝ} (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hbdd : ∃ M : ℝ, ∀ r : ℕ, ‖algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ ≤ M)
    (hxw : Tendsto (fun r ↦ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) -
      algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0))
    {s : H} (hs : s ∈ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, -ε < inner ℝ (B (algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)))
      (s - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)) := by
  have hev := eventually_neg_lt_inner_algoX_sub_algoW_of_tendsto hC_closed hC_conv hμ hψ hL
    hlam₀ hB α hΓ₀ hΓ_sum x₀ ρ hφ hbdd hxw hs (half_pos hε)
  obtain ⟨M, hM⟩ := hbdd
  let K : ℝ := (L : ℝ) * (‖s‖ + max 0 M)
  have hrem_zero : Tendsto (fun r ↦ K *
      ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0) := by
    simpa using hxw.const_mul K
  filter_upwards [hev, (tendsto_order.mp hrem_zero).2 (ε / 2) (half_pos hε)] with r hrxw hrem
  set xj := algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)
  set wj := algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)
  have hdiff : inner ℝ (B xj) (s - wj) - inner ℝ (B wj) (s - wj) ≤ K * ‖xj - wj‖ := by
    rw [← inner_sub_left]
    have hLip : ‖B xj - B wj‖ ≤ (L : ℝ) * ‖xj - wj‖ := by
      simpa only [dist_eq_norm] using hB.dist_le_mul xj wj
    have hsw : ‖s - wj‖ ≤ ‖s‖ + max 0 M :=
      (norm_sub_le s wj).trans (add_le_add le_rfl ((hM r).trans (le_max_right 0 M)))
    calc inner ℝ (B xj - B wj) (s - wj)
        ≤ ‖B xj - B wj‖ * ‖s - wj‖ := real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * ‖xj - wj‖) * (‖s‖ + max 0 M) :=
          mul_le_mul hLip hsw (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg _))
      _ = K * ‖xj - wj‖ := by dsimp only [K]; ring
  have hrxw' : -(ε / 2) < inner ℝ (B xj) (s - wj) := hrxw
  have hrem' : K * ‖xj - wj‖ < ε / 2 := hrem
  linarith

/-- Eventual variational lower bound for $\{x_{\varphi(r)}\}$: along any strictly increasing
subsequence $\varphi$ on which $\{x_{\varphi(r)}\}$ is bounded and
$\|x_{\varphi(r)} - w_{\varphi(r)}\| \to 0$, for every $s \in C$ and $\varepsilon > 0$ one has
$-\varepsilon < \langle B(x_{\varphi(r)}), s - x_{\varphi(r)} \rangle$ eventually. -/
theorem eventually_neg_lt_inner_algoX_of_tendsto {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {B : H → H} {μ ψ lam₀ : ℝ} (hμ : 0 < μ) (hψ : 0 < ψ)
    {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    (α : ℕ → ℝ) {Γ : ℕ → ℝ} (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hbdd : ∃ M : ℝ, ∀ r : ℕ, ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ ≤ M)
    (hxw : Tendsto (fun r ↦ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) -
      algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0))
    {s : H} (hs : s ∈ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, -ε < inner ℝ (B (algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)))
      (s - algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨M_diff, hM_diff⟩ := exists_le_of_tendsto_zero (fun _ ↦ norm_nonneg _) hxw
  have hbdd_w : ∃ Mw : ℝ, ∀ r : ℕ, ‖algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ ≤ Mw := by
    refine ⟨max 0 M + M_diff, fun r ↦ ?_⟩
    calc ‖algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖
        = ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) -
            (algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r))‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ +
            ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ :=
          norm_sub_le _ _
      _ ≤ max 0 M + M_diff := add_le_add ((hM r).trans (le_max_right 0 M)) (hM_diff r)
  have hev := eventually_neg_lt_inner_algoX_sub_algoW_of_tendsto hC_closed hC_conv hμ hψ hL
    hlam₀ hB α hΓ₀ hΓ_sum x₀ ρ hφ hbdd_w hxw hs (half_pos hε)
  let K : ℝ := ‖B 0‖ + (L : ℝ) * max 0 M
  have hrem_zero : Tendsto (fun r ↦ K *
      ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0) := by
    simpa using hxw.const_mul K
  filter_upwards [hev, (tendsto_order.mp hrem_zero).2 (ε / 2) (half_pos hε)] with r hrxw hrem
  set xj := algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)
  set wj := algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)
  have hdiff : inner ℝ (B xj) (s - wj) - inner ℝ (B xj) (s - xj) ≤ K * ‖xj - wj‖ := by
    rw [← inner_sub_right, show (s - wj) - (s - xj) = xj - wj by abel]
    have hLip : ‖B xj - B 0‖ ≤ (L : ℝ) * ‖xj - 0‖ := by
      simpa only [dist_eq_norm] using hB.dist_le_mul xj 0
    have hBx : ‖B xj‖ ≤ K := by
      calc ‖B xj‖ = ‖(B xj - B 0) + B 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖B xj - B 0‖ + ‖B 0‖ := norm_add_le _ _
        _ ≤ (L : ℝ) * ‖xj‖ + ‖B 0‖ := by simpa only [sub_zero] using add_le_add hLip le_rfl
        _ ≤ ‖B 0‖ + (L : ℝ) * max 0 M := by
            linarith [mul_le_mul_of_nonneg_left ((hM r).trans (le_max_right 0 M))
              (NNReal.coe_nonneg L)]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hBx (norm_nonneg _))
  have hrxw' : -(ε / 2) < inner ℝ (B xj) (s - wj) := hrxw
  have hrem' : K * ‖xj - wj‖ < ε / 2 := hrem
  linarith

/-- `EReal` `liminf` form of the asymptotic variational lower bound for $\{x_{\varphi(r)}\}$:
$0 \le \liminf_{r \to \infty} \langle B(x_{\varphi(r)}), s - x_{\varphi(r)} \rangle$ for every
$s \in C$. -/
theorem zero_le_liminf_inner_algoX_of_tendsto {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {B : H → H} {μ ψ lam₀ : ℝ} (hμ : 0 < μ) (hψ : 0 < ψ)
    {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    (α : ℕ → ℝ) {Γ : ℕ → ℝ} (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hbdd : ∃ M : ℝ, ∀ r : ℕ, ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ ≤ M)
    (hxw : Tendsto (fun r ↦ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) -
      algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0))
    {s : H} (hs : s ∈ C) :
    (0 : EReal) ≤ liminf (fun r ↦ ((inner ℝ (B (algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)))
      (s - algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r)) : ℝ) : EReal)) atTop :=
  zero_le_liminf_ereal_of_eventually_neg_lt fun _ hε ↦
    eventually_neg_lt_inner_algoX_of_tendsto hC_closed hC_conv hμ hψ hL hlam₀ hB α hΓ₀ hΓ_sum
      x₀ ρ hφ hbdd hxw hs hε

/-- `EReal` `liminf` form of the asymptotic variational lower bound for $\{w_{\varphi(r)}\}$:
$0 \le \liminf_{r \to \infty} \langle B(w_{\varphi(r)}), s - w_{\varphi(r)} \rangle$ for every
$s \in C$. -/
theorem zero_le_liminf_inner_algoW_of_tendsto {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {B : H → H} {μ ψ lam₀ : ℝ} (hμ : 0 < μ) (hψ : 0 < ψ)
    {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    (α : ℕ → ℝ) {Γ : ℕ → ℝ} (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hbdd : ∃ M : ℝ, ∀ r : ℕ, ‖algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖ ≤ M)
    (hxw : Tendsto (fun r ↦ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (φ r) -
      algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)‖) atTop (𝓝 0))
    {s : H} (hs : s ∈ C) :
    (0 : EReal) ≤ liminf (fun r ↦ ((inner ℝ (B (algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)))
      (s - algoW C B μ ψ lam₀ α Γ x₀ ρ (φ r)) : ℝ) : EReal)) atTop :=
  zero_le_liminf_ereal_of_eventually_neg_lt fun _ hε ↦
    eventually_neg_lt_inner_algoW_of_tendsto hC_closed hC_conv hμ hψ hL hlam₀ hB α hΓ₀ hΓ_sum
      x₀ ρ hφ hbdd hxw hs hε

end CompleteInner

end StepResidualAndAsymptoticVI

/-! ### 2. Weak cluster-point inclusion in `vipSet C B` -/

section WeakClusterVipInclusion

private lemma exists_pos_eventually_le_of_not_exists_subseq_zero {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i)
    (hnot : ¬ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ f (ψ k)) atTop (𝓝 0)) :
    ∃ δ > 0, ∀ᶠ i in atTop, δ ≤ f i := by
  by_contra! hbad
  have hstep : ∀ (k N : ℕ), ∃ i, N ≤ i ∧ f i < 1 / ((k : ℝ) + 1) := fun k N ↦
    (frequently_atTop.mp (hbad (1 / ((k : ℝ) + 1)) (by positivity))) N
  classical
  let ψ : ℕ → ℕ := fun k ↦ Nat.rec (Classical.choose (hstep 0 0))
    (fun m prev ↦ Classical.choose (hstep (m + 1) (prev + 1))) k
  have hψ_lt : ∀ k, ψ k < ψ (k + 1) := fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hstep (k + 1) (ψ k + 1))).1
  have hψ_bound : ∀ k, f (ψ k) ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2.le
    | succ m =>
      have hm := (Classical.choose_spec (hstep (m + 1) (ψ m + 1))).2.le
      simpa only [ψ, Nat.cast_add, Nat.cast_one] using hm
  exact hnot ⟨ψ, strictMono_nat_of_lt_succ hψ_lt,
    squeeze_zero (fun k ↦ hf (ψ k)) hψ_bound tendsto_one_div_add_atTop_nhds_zero_nat⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Weak cluster-point VIP inclusion under weak zero-closedness**: if $C \subseteq H$ is closed
and convex, $B \colon H \to H$ is globally pseudomonotone, continuous, and weakly zero-closed on
$C$, and a bounded sequence $u \colon \mathbb{N} \to H$ in $C$ converges weakly to $\tau$ with
$\liminf_{i \to \infty} \langle B(u_i), s - u_i \rangle \ge 0$ for all $s \in C$, then
$\tau \in \mathrm{VIP}(B, C)$. -/
theorem mem_vipSet_of_tendsto_toWeakSpace_of_isWeaklyZeroClosedOn {C : Set H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : IsPseudoMonotoneOperator B) (hcont : Continuous B)
    (hzero_closed : IsWeaklyZeroClosedOn C B) {u : ℕ → H} {τ : H} (hu : ∀ i, u i ∈ C)
    (hbdd : ∃ M : ℝ, ∀ i : ℕ, ‖u i‖ ≤ M)
    (hu_weak : Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) atTop (𝓝 (toWeakSpace ℝ H τ)))
    (hliminf : ∀ s ∈ C, ∀ ε > 0, ∀ᶠ i in atTop, -ε < inner ℝ (B (u i)) (s - u i)) :
    τ ∈ vipSet C B := by
  obtain ⟨M, hM⟩ := hbdd
  have hτ_mem : τ ∈ C := mem_of_tendsto_toWeakSpace hC_closed hC_conv hu hu_weak
  by_cases hzero : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ ‖B (u (ψ k))‖) atTop (𝓝 0)
  · obtain ⟨ψ, hψ_mono, hψ_norm⟩ := hzero
    have hBτ : B τ = 0 := isWeaklyZeroClosedOn_iff.mp hzero_closed (fun k ↦ u (ψ k)) τ
      (fun k ↦ hu (ψ k)) hτ_mem (hu_weak.comp hψ_mono.tendsto_atTop) hψ_norm
    exact mem_vipSet_iff.mpr ⟨hτ_mem, fun _ _ ↦ by rw [hBτ, inner_zero_left]⟩
  · obtain ⟨δ, hδ_pos, hδ_ev⟩ :=
      exists_pos_eventually_le_of_not_exists_subseq_zero (fun i ↦ norm_nonneg (B (u i))) hzero
    refine (mem_vipSet_iff_minty hC_conv hcont.continuousOn
      (hpseudo.isPseudoMonotoneOperatorOn C)).mpr ⟨hτ_mem, fun s hs ↦ ?_⟩
    let ρk : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hρk_pos : ∀ k, 0 < ρk k := fun _ ↦ Nat.one_div_pos_of_nat
    have hex_idx : ∀ k : ℕ, ∃ i : ℕ, k ≤ i ∧ δ ≤ ‖B (u i)‖ ∧
        -ρk k < inner ℝ (B (u i)) (s - u i) := fun k ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ_ev.and (hliminf s hs (ρk k) (hρk_pos k)))
      exact ⟨max k N, le_max_left k N, hN (max k N) (le_max_right k N)⟩
    classical
    let μ : ℕ → ℕ := fun k ↦ Classical.choose (hex_idx k)
    have hμ_spec : ∀ k : ℕ, k ≤ μ k ∧ δ ≤ ‖B (u (μ k))‖ ∧
        -ρk k < inner ℝ (B (u (μ k))) (s - u (μ k)) :=
      fun k ↦ Classical.choose_spec (hex_idx k)
    have hμ_atTop : Tendsto μ atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hμ_spec k).1) tendsto_id
    let η : ℕ → H := fun k ↦ (ρk k / ‖B (u (μ k))‖ ^ 2) • B (u (μ k))
    have hη_nonneg : ∀ k : ℕ, 0 ≤ inner ℝ (B (s + η k)) ((s + η k) - u (μ k)) := fun k ↦ by
      have hB_sq_pos : 0 < ‖B (u (μ k))‖ ^ 2 :=
        sq_pos_of_pos (lt_of_lt_of_le hδ_pos (hμ_spec k).2.1)
      have hin_u : 0 ≤ inner ℝ (B (u (μ k))) ((s + η k) - u (μ k)) := by
        rw [show (s + η k) - u (μ k) = (s - u (μ k)) + η k by abel, inner_add_right]
        dsimp only [η]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hB_sq_pos.ne']
        linarith [(hμ_spec k).2.2]
      exact isPseudoMonotoneOperator_iff.mp hpseudo (u (μ k)) (s + η k) hin_u
    have hη_norm_zero : Tendsto (fun k ↦ ‖η k‖) atTop (𝓝 0) := by
      have hdiv_zero : Tendsto (fun k : ℕ ↦ ρk k / δ) atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat.div_const δ
        rwa [zero_div] at h
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdiv_zero
      have hB_ne : ‖B (u (μ k))‖ ≠ 0 := (lt_of_lt_of_le hδ_pos (hμ_spec k).2.1).ne'
      dsimp only [η]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hρk_pos k).le (sq_nonneg _)),
        show ρk k / ‖B (u (μ k))‖ ^ 2 * ‖B (u (μ k))‖ = ρk k / ‖B (u (μ k))‖ by
          field_simp [hB_ne]]
      exact div_le_div_of_nonneg_left (hρk_pos k).le hδ_pos (hμ_spec k).2.1
    have hη_zero : Tendsto η atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hη_norm_zero
    have hsη_lim : Tendsto (fun k ↦ s + η k) atTop (𝓝 s) := by
      simpa using tendsto_const_nhds.add hη_zero
    have hBs_diff : Tendsto (fun k ↦ ‖B (s + η k) - B s‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((hcont.tendsto s).comp hsη_lim)
    have ht1 : Tendsto (fun k ↦ inner ℝ (B (s + η k) - B s) ((s + η k) - u (μ k)))
        atTop (𝓝 0) := by
      have hbound : Tendsto (fun k ↦ ‖B (s + η k) - B s‖ * (‖s‖ + ‖η k‖ + max 0 M))
          atTop (𝓝 (0 * (‖s‖ + 0 + max 0 M))) :=
        hBs_diff.mul ((tendsto_const_nhds.add hη_norm_zero).add tendsto_const_nhds)
      rw [zero_mul] at hbound
      refine squeeze_zero_norm (fun k ↦ ?_) hbound
      change ‖inner ℝ (B (s + η k) - B s) ((s + η k) - u (μ k))‖ ≤ _
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_add_le s (η k)) ((hM (μ k)).trans (le_max_right 0 M)))
    have ht2 : Tendsto (fun k ↦ inner ℝ (B s) (η k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B s)).inner hη_zero
    have ht3 : Tendsto (fun k ↦ inner ℝ (B s) (s - u (μ k))) atTop
        (𝓝 (inner ℝ (B s) (s - τ))) := by
      have heval : Tendsto (fun k ↦ inner ℝ (B s) (u (μ k))) atTop (𝓝 (inner ℝ (B s) τ)) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hu_weak.comp hμ_atTop))
          (innerSL ℝ (B s))
      have hsub := (tendsto_const_nhds (x := inner ℝ (B s) s)).sub heval
      rw [← inner_sub_right] at hsub
      exact hsub.congr fun k ↦ (inner_sub_right (B s) s (u (μ k))).symm
    have htot : Tendsto (fun k ↦ inner ℝ (B (s + η k)) ((s + η k) - u (μ k))) atTop
        (𝓝 (inner ℝ (B s) (s - τ))) := by
      have hsum := (ht1.add ht2).add ht3
      rw [zero_add, zero_add] at hsum
      refine hsum.congr fun k ↦ ?_
      calc inner ℝ (B (s + η k) - B s) ((s + η k) - u (μ k)) + inner ℝ (B s) (η k) +
            inner ℝ (B s) (s - u (μ k))
          = inner ℝ (B (s + η k) - B s) ((s + η k) - u (μ k)) +
              inner ℝ (B s) ((s + η k) - u (μ k)) := by
            rw [add_assoc, ← inner_add_right, show η k + (s - u (μ k)) = (s + η k) - u (μ k) by
              abel]
        _ = inner ℝ (B (s + η k)) ((s + η k) - u (μ k)) := by
            rw [← inner_add_left, sub_add_cancel]
    exact ge_of_tendsto' htot hη_nonneg

/-- **Weak cluster-point VIP inclusion under monotonicity on $C$**: if $C \subseteq H$ is closed
and convex, $B \colon H \to H$ is monotone and continuous on $C$, and a sequence
$u \colon \mathbb{N} \to H$ in $C$ converges weakly to $\tau$ with
$\liminf_{i \to \infty} \langle B(u_i), s - u_i \rangle \ge 0$ for all $s \in C$, then
$\tau \in \mathrm{VIP}(B, C)$ without any weak continuity assumption on $B$. -/
theorem mem_vipSet_of_tendsto_toWeakSpace_of_isMonotoneOperatorOn {C : Set H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hmono : GameTheory.IsMonotoneOperatorOn C B) (hcont : ContinuousOn B C)
    {u : ℕ → H} {τ : H} (hu : ∀ i, u i ∈ C)
    (hu_weak : Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) atTop (𝓝 (toWeakSpace ℝ H τ)))
    (hliminf : ∀ s ∈ C, ∀ ε > 0, ∀ᶠ i in atTop, -ε < inner ℝ (B (u i)) (s - u i)) :
    τ ∈ vipSet C B := by
  have hτ_mem : τ ∈ C := mem_of_tendsto_toWeakSpace hC_closed hC_conv hu hu_weak
  refine (mem_vipSet_iff_minty hC_conv hcont hmono.isPseudoMonotoneOperatorOn).mpr
    ⟨hτ_mem, fun s hs ↦ ?_⟩
  have heval : Tendsto (fun i ↦ inner ℝ (B s) (s - u i)) atTop (𝓝 (inner ℝ (B s) (s - τ))) := by
    have hu_eval : Tendsto (fun i ↦ inner ℝ (B s) (u i)) atTop (𝓝 (inner ℝ (B s) τ)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) (innerSL ℝ (B s))
    have hsub := (tendsto_const_nhds (x := inner ℝ (B s) s)).sub hu_eval
    rw [← inner_sub_right] at hsub
    exact hsub.congr fun i ↦ (inner_sub_right (B s) s (u i)).symm
  have hmono_le : ∀ i, inner ℝ (B (u i)) (s - u i) ≤ inner ℝ (B s) (s - u i) := fun i ↦ by
    have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono s hs (u i) (hu i)
    rw [inner_sub_left] at hm
    linarith
  by_contra hlt
  push Not at hlt
  have hε : 0 < -inner ℝ (B s) (s - τ) / 2 := by linarith
  have hev_gt : ∀ᶠ i in atTop, inner ℝ (B s) (s - τ) / 2 < inner ℝ (B s) (s - u i) := by
    filter_upwards [hliminf s hs (-inner ℝ (B s) (s - τ) / 2) hε] with i hi
    linarith [hmono_le i]
  have hge := ge_of_tendsto heval (hev_gt.mono fun _ hi ↦ hi.le)
  linarith

end WeakClusterVipInclusion

/-! ### 3. Main strong convergence theorems -/

section MainConvergenceTheorems

private lemma limsup_ereal_nonpos_of_eventually_le {f : ℕ → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, f r ≤ ε) :
    limsup (fun r ↦ (f r : EReal)) atTop ≤ 0 := by
  have hle_pos : ∀ ε : ℝ, 0 < ε → limsup (fun r ↦ (f r : EReal)) atTop ≤ (ε : EReal) :=
    fun ε hε ↦ limsup_le_of_le (by isBoundedDefault) <|
      (hf ε hε).mono fun _ hr ↦ EReal.coe_le_coe_iff.mpr hr
  refine le_of_forall_gt fun b hb ↦ ?_
  induction b using EReal.rec with
  | bot => exact absurd hb (not_lt_of_ge bot_le)
  | coe ε =>
    have hε : 0 < ε := EReal.coe_pos.mp hb
    exact lt_of_le_of_lt (hle_pos (ε / 2) (half_pos hε))
      (EReal.coe_lt_coe_iff.mpr (half_lt_self hε))
  | top => exact lt_of_le_of_lt (hle_pos 1 zero_lt_one) (EReal.coe_lt_top 1)

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_algoX_of_weak_cluster_vip {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo_on : GameTheory.IsPseudoMonotoneOperatorOn C B) (hvip : (vipSet C B).Nonempty)
    {L : NNReal} (hL : 0 < L) (hB : LipschitzWith L B)
    (hcluster : ∀ (u : ℕ → H) (τ : H), (∀ i, u i ∈ C) → (∃ M : ℝ, ∀ i, ‖u i‖ ≤ M) →
      Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) atTop (𝓝 (toWeakSpace ℝ H τ)) →
      (∀ s ∈ C, ∀ ε > 0, ∀ᶠ i in atTop, -ε < inner ℝ (B (u i)) (s - u i)) →
      τ ∈ vipSet C B)
    {μ ψ lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) (hlam₀ : 0 < lam₀)
    {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Tendsto (algoX C B μ ψ lam₀ α Γ x₀ ρ) atTop
      (𝓝 (Metric.nearestPointProj (vipSet C B) ρ)) := by
  have hvip_closed : IsClosed (vipSet C B) :=
    isClosed_vipSet hC_closed hC_conv hB.continuous.continuousOn hpseudo_on
  have hvip_conv : Convex ℝ (vipSet C B) :=
    convex_vipSet hC_conv hB.continuous.continuousOn hpseudo_on
  set z := Metric.nearestPointProj (vipSet C B) ρ
  have hz : z ∈ vipSet C B := nearestPointProj_mem_of_closed_convex hvip hvip_closed hvip_conv ρ
  obtain ⟨Mw, hMw⟩ := exists_norm_algoW_le hC_ne hC_closed hC_conv hpseudo_on hvip ψ hμ hψ hL
    hlam₀ hB hα hΓ₀ hΓ_sum x₀ ρ
  let S : ℕ → ℝ := fun j ↦ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2
  let V₀ : ℕ → ℝ := fun j ↦ 2 * (α j * ‖ρ - z‖ ^ 2 +
    (1 - α j) * inner ℝ (ρ - z) (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z))
  have hS_zero : Tendsto S atTop (𝓝 0) := by
    refine he_yang_tendsto_zero_of_summable_add
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hα)
      (eventually_algoXi_nonneg C B ψ hμ hL hlam₀ hB hα hΓ_sum.tendsto_atTop_zero x₀ ρ)
      (eventually_norm_algoX_succ_sub_sq_le_summable_add hC_ne hC_closed hC_conv hpseudo_on ψ
        hμ hψ hL hlam₀ hB hα hΓ₀ hΓ_sum x₀ ρ hz)
      (Eventually.of_forall fun j ↦ norm_algoX_succ_sub_sq_le_sub_xi_add_phi hC_ne hC_closed
        hC_conv hpseudo_on hμ.1 hψ hL hlam₀ hB x₀ ρ (hα j) (hΓ₀ j) hz)
      (fun j ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr (hα j).2.le)
        (algoStepSize_pos C B ψ hμ.1 hL hlam₀ hB α Γ x₀ ρ j).le) (hΓ₀ j))
      (summable_one_sub_mul_algoStepSize_mul_gamma C B ψ hμ.1.le hlam₀.le hα hΓ₀ hΓ_sum x₀ ρ)
      hα_div
      (tendsto_algoPhi_zero C B ψ hμ.1.le hlam₀.le hα_lim hΓ_sum.tendsto_atTop_zero x₀ ρ z)
      (fun φ hφ hξ ↦ limsup_ereal_nonpos_of_eventually_le fun ε hε ↦ ?_)
    by_contra hnot
    have hfreq : ∃ᶠ r in atTop, ε < V₀ (φ r) :=
      (Filter.not_eventually.mp hnot).mono fun _ hr ↦ not_le.mp hr
    have hstep : ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ ε < V₀ (φ r) := fun N ↦ (frequently_atTop.mp hfreq) N
    classical
    let ψ₁ : ℕ → ℕ := fun k ↦ Nat.rec (Classical.choose (hstep 0))
      (fun _ prev ↦ Classical.choose (hstep (prev + 1))) k
    have hψ₁_mono : StrictMono ψ₁ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hstep (ψ₁ k + 1))).1
    have hψ₁_gt : ∀ k : ℕ, ε < V₀ (φ (ψ₁ k)) := fun k ↦ by
      cases k with
      | zero => exact (Classical.choose_spec (hstep 0)).2
      | succ m => exact (Classical.choose_spec (hstep (ψ₁ m + 1))).2
    obtain ⟨τ, -, ψ₂, hψ₂_mono, hweak⟩ :=
      TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded
        (u := fun k ↦ algoW C B μ ψ lam₀ α Γ x₀ ρ (φ (ψ₁ k))) (fun k ↦ hMw (φ (ψ₁ k)))
    let θ : ℕ → ℕ := fun i ↦ φ (ψ₁ (ψ₂ i))
    have hθ_mono : StrictMono θ := hφ.comp (hψ₁_mono.comp hψ₂_mono)
    have hξ_θ : Tendsto (fun i ↦ algoXi C B μ ψ lam₀ α Γ x₀ ρ (θ i)) atTop (𝓝 0) :=
      hξ.comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop
    have hxw_θ := tendsto_norm_algoX_sub_algoW_zero_of_tendsto_algoXi C ψ hμ hL hlam₀ hB
      hα_lim hΓ_sum x₀ ρ hθ_mono hξ_θ
    have hwy_θ := tendsto_norm_algoW_sub_algoY_zero_of_tendsto_algoXi C ψ hμ hL hlam₀ hB
      hα_lim hΓ_sum x₀ ρ hθ_mono hξ_θ
    have hτ_vip : τ ∈ vipSet C B := hcluster
      (fun i ↦ algoW C B μ ψ lam₀ α Γ x₀ ρ (θ i)) τ
      (fun i ↦ algoW_mem hC_ne hC_closed hC_conv B μ ψ lam₀ α Γ x₀ ρ (θ i))
      ⟨Mw, fun i ↦ hMw (θ i)⟩ hweak
      (fun s hs δ' hδ' ↦ eventually_neg_lt_inner_algoW_of_tendsto hC_closed hC_conv hμ.1 hψ
        hL hlam₀ hB α hΓ₀ hΓ_sum x₀ ρ hθ_mono ⟨Mw, fun i ↦ hMw (θ i)⟩ hxw_θ hs hδ')
    have hproj_τ : inner ℝ (ρ - z) (τ - z) ≤ 0 :=
      inner_sub_nearestPointProj_le_zero hvip hvip_closed hvip_conv ρ hτ_vip
    have hy_inner : Tendsto (fun i ↦ inner ℝ (ρ - z)
        (algoY C B μ ψ lam₀ α Γ x₀ ρ (θ i) - z)) atTop (𝓝 (inner ℝ (ρ - z) (τ - z))) := by
      have hw0 : Tendsto (fun i ↦ inner ℝ (ρ - z) (algoW C B μ ψ lam₀ α Γ x₀ ρ (θ i)))
          atTop (𝓝 (inner ℝ (ρ - z) τ)) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ (ρ - z))
      have hw_eval : Tendsto (fun i ↦ inner ℝ (ρ - z)
          (algoW C B μ ψ lam₀ α Γ x₀ ρ (θ i) - z)) atTop (𝓝 (inner ℝ (ρ - z) (τ - z))) := by
        have hsub := hw0.sub_const (inner ℝ (ρ - z) z)
        rw [← inner_sub_right] at hsub
        exact hsub.congr fun i ↦ (inner_sub_right (ρ - z) _ z).symm
      have hdiff_zero : Tendsto (fun i ↦ inner ℝ (ρ - z)
          (algoY C B μ ψ lam₀ α Γ x₀ ρ (θ i) - algoW C B μ ψ lam₀ α Γ x₀ ρ (θ i)))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun i ↦ ?_) (by simpa using hwy_θ.const_mul ‖ρ - z‖)
        change ‖inner ℝ (ρ - z) _‖ ≤ _
        rw [norm_sub_rev (algoW C B μ ψ lam₀ α Γ x₀ ρ (θ i))]
        exact norm_inner_le_norm _ _
      have hsum := hdiff_zero.add hw_eval
      rw [zero_add] at hsum
      exact hsum.congr fun i ↦ by rw [← inner_add_right, sub_add_sub_cancel]
    have hV₀_lim : Tendsto (fun i ↦ V₀ (θ i)) atTop (𝓝 (2 * inner ℝ (ρ - z) (τ - z))) := by
      have hα_θ : Tendsto (fun i ↦ α (θ i)) atTop (𝓝 0) := hα_lim.comp hθ_mono.tendsto_atTop
      have h1 : Tendsto (fun i ↦ 2 * (α (θ i) * ‖ρ - z‖ ^ 2 +
          (1 - α (θ i)) * inner ℝ (ρ - z) (algoY C B μ ψ lam₀ α Γ x₀ ρ (θ i) - z)))
          atTop (𝓝 (2 * (0 * ‖ρ - z‖ ^ 2 + (1 - 0) * inner ℝ (ρ - z) (τ - z)))) :=
        tendsto_const_nhds.mul ((hα_θ.mul_const _).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hα_θ).mul hy_inner))
      simpa [V₀] using h1
    have hge_lim : ε ≤ 2 * inner ℝ (ρ - z) (τ - z) :=
      ge_of_tendsto' hV₀_lim fun i ↦ (hψ₁_gt (ψ₂ i)).le
    linarith
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_norm_zero_of_sq hS_zero)

/-- **Strong convergence under weak zero-closedness**: if $C \subseteq H$ is nonempty, closed,
and convex, $\mathrm{VIP}(B, C)$ is nonempty, $B \colon H \to H$ is globally pseudomonotone,
$L$-Lipschitz ($L > 0$), and weakly zero-closed on $C$, and the scalar parameters satisfy
$\mu \in (0, 1)$, $\psi > 0$, $\lambda_0 > 0$, $\alpha_j \in (0, 1)$,
$\sum_{j=0}^\infty \alpha_j = \infty$, $\alpha_j \to 0$, $\Gamma_j \ge 0$, and
$\sum_{j=0}^\infty \Gamma_j < \infty$, then $\{x_j\}$ converges strongly to
$P_{\mathrm{VIP}(B, C)}(\rho)$. -/
theorem tendsto_algoX_of_isWeaklyZeroClosedOn {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : IsPseudoMonotoneOperator B) (hvip : (vipSet C B).Nonempty)
    {L : NNReal} (hL : 0 < L) (hB : LipschitzWith L B)
    (hzero_closed : IsWeaklyZeroClosedOn C B)
    {μ ψ lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) (hlam₀ : 0 < lam₀)
    {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Tendsto (algoX C B μ ψ lam₀ α Γ x₀ ρ) atTop
      (𝓝 (Metric.nearestPointProj (vipSet C B) ρ)) :=
  tendsto_algoX_of_weak_cluster_vip hC_ne hC_closed hC_conv
    (hpseudo.isPseudoMonotoneOperatorOn C) hvip hL hB
    (fun _ _ hu hbdd hweak hlim ↦ mem_vipSet_of_tendsto_toWeakSpace_of_isWeaklyZeroClosedOn
      hC_closed hC_conv hpseudo hB.continuous hzero_closed hu hbdd hweak hlim)
    hμ hψ hlam₀ hα hα_div hα_lim hΓ₀ hΓ_sum x₀ ρ

/-- **Strong convergence under sequential weak continuity**: if $C \subseteq H$ is nonempty,
closed, and convex, $\mathrm{VIP}(B, C)$ is nonempty, $B \colon H \to H$ is globally
pseudomonotone, $L$-Lipschitz ($L > 0$), and sequentially weakly continuous on $C$, and the
algorithm parameters satisfy $\mu \in (0, 1)$, $\psi > 0$, $\lambda_0 > 0$, $\alpha_j \in (0, 1)$,
$\sum_{j=0}^\infty \alpha_j = \infty$, $\alpha_j \to 0$, $\Gamma_j \ge 0$, and
$\sum_{j=0}^\infty \Gamma_j < \infty$, then $\{x_j\}$ converges strongly to
$P_{\mathrm{VIP}(B, C)}(\rho)$. -/
theorem tendsto_algoX_of_isSeqWeakContinuousOn {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : IsPseudoMonotoneOperator B) (hvip : (vipSet C B).Nonempty)
    {L : NNReal} (hL : 0 < L) (hB : LipschitzWith L B) (hB_swc : IsSeqWeakContinuousOn C B)
    {μ ψ lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) (hlam₀ : 0 < lam₀)
    {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Tendsto (algoX C B μ ψ lam₀ α Γ x₀ ρ) atTop
      (𝓝 (Metric.nearestPointProj (vipSet C B) ρ)) :=
  tendsto_algoX_of_isWeaklyZeroClosedOn hC_ne hC_closed hC_conv hpseudo hvip hL hB
    hB_swc.isWeaklyZeroClosedOn hμ hψ hlam₀ hα hα_div hα_lim hΓ₀ hΓ_sum x₀ ρ

/-- **Strong convergence for monotone operators on $C$**: if $C \subseteq H$ is nonempty, closed,
and convex, $\mathrm{VIP}(B, C)$ is nonempty, $B \colon H \to H$ is monotone on $C$ and
$L$-Lipschitz ($L > 0$) without any weak continuity assumption, and the algorithm parameters
satisfy $\mu \in (0, 1)$, $\psi > 0$, $\lambda_0 > 0$, $\alpha_j \in (0, 1)$,
$\sum_{j=0}^\infty \alpha_j = \infty$, $\alpha_j \to 0$, $\Gamma_j \ge 0$, and
$\sum_{j=0}^\infty \Gamma_j < \infty$, then $\{x_j\}$ converges strongly to
$P_{\mathrm{VIP}(B, C)}(\rho)$. -/
theorem tendsto_algoX_of_isMonotoneOperatorOn {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hmono : GameTheory.IsMonotoneOperatorOn C B) (hvip : (vipSet C B).Nonempty)
    {L : NNReal} (hL : 0 < L) (hB : LipschitzWith L B)
    {μ ψ lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) (hlam₀ : 0 < lam₀)
    {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Tendsto (algoX C B μ ψ lam₀ α Γ x₀ ρ) atTop
      (𝓝 (Metric.nearestPointProj (vipSet C B) ρ)) :=
  tendsto_algoX_of_weak_cluster_vip hC_ne hC_closed hC_conv
    hmono.isPseudoMonotoneOperatorOn hvip hL hB
    (fun _ _ hu _ hweak hlim ↦ mem_vipSet_of_tendsto_toWeakSpace_of_isMonotoneOperatorOn
      hC_closed hC_conv hmono hB.continuous.continuousOn hu hweak hlim)
    hμ hψ hlam₀ hα hα_div hα_lim hΓ₀ hΓ_sum x₀ ρ

/-- **Strong convergence for globally monotone operators**: if $C \subseteq H$ is nonempty,
closed, and convex, $\mathrm{VIP}(B, C)$ is nonempty, $B \colon H \to H$ is globally monotone and
$L$-Lipschitz ($L > 0$) without any weak continuity assumption, and the algorithm parameters
satisfy $\mu \in (0, 1)$, $\psi > 0$, $\lambda_0 > 0$, $\alpha_j \in (0, 1)$,
$\sum_{j=0}^\infty \alpha_j = \infty$, $\alpha_j \to 0$, $\Gamma_j \ge 0$, and
$\sum_{j=0}^\infty \Gamma_j < \infty$, then $\{x_j\}$ converges strongly to
$P_{\mathrm{VIP}(B, C)}(\rho)$. -/
theorem tendsto_algoX_of_isMonotoneOperator {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hmono : IsMonotoneOperator B) (hvip : (vipSet C B).Nonempty)
    {L : NNReal} (hL : 0 < L) (hB : LipschitzWith L B)
    {μ ψ lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) (hlam₀ : 0 < lam₀)
    {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Tendsto (algoX C B μ ψ lam₀ α Γ x₀ ρ) atTop
      (𝓝 (Metric.nearestPointProj (vipSet C B) ρ)) :=
  tendsto_algoX_of_isMonotoneOperatorOn hC_ne hC_closed hC_conv
    (GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦
      GameTheory.isMonotoneOperatorOn_iff.mp (isMonotoneOperator_iff_on_univ.mp hmono)
        x (Set.mem_univ x) y (Set.mem_univ y))
    hvip hL hB hμ hψ hlam₀ hα hα_div hα_lim hΓ₀ hΓ_sum x₀ ρ

end CompleteHilbert

section FiniteDimensionalHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Strong convergence in finite-dimensional real inner product spaces**: if $C \subseteq H$ is
nonempty, closed, and convex, $\mathrm{VIP}(B, C)$ is nonempty, $B \colon H \to H$ is globally
pseudomonotone and $L$-Lipschitz ($L > 0$), and the algorithm parameters satisfy $\mu \in (0, 1)$,
$\psi > 0$, $\lambda_0 > 0$, $\alpha_j \in (0, 1)$, $\sum_{j=0}^\infty \alpha_j = \infty$,
$\alpha_j \to 0$, $\Gamma_j \ge 0$, and $\sum_{j=0}^\infty \Gamma_j < \infty$, then $\{x_j\}$
converges strongly to $P_{\mathrm{VIP}(B, C)}(\rho)$. -/
theorem tendsto_algoX_of_finiteDimensional {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : IsPseudoMonotoneOperator B) (hvip : (vipSet C B).Nonempty)
    {L : NNReal} (hL : 0 < L) (hB : LipschitzWith L B)
    {μ ψ lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) (hlam₀ : 0 < lam₀)
    {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Tendsto (algoX C B μ ψ lam₀ α Γ x₀ ρ) atTop
      (𝓝 (Metric.nearestPointProj (vipSet C B) ρ)) :=
  tendsto_algoX_of_isWeaklyZeroClosedOn hC_ne hC_closed hC_conv hpseudo hvip hL hB
    (isWeaklyZeroClosedOn_of_finiteDimensional hB.continuous.continuousOn)
    hμ hψ hlam₀ hα hα_div hα_lim hΓ₀ hΓ_sum x₀ ρ

end FiniteDimensionalHilbert

end MainConvergenceTheorems

/-! ### 4. Counterexample and non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section Ell2CounterexampleAndNonVacuity

/-- The real sequence Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
abbrev ell2Real : Type := lp (fun _ : ℕ ↦ ℝ) 2

private lemma ell2_summable_sq (y : ell2Real) : Summable (fun i : ℕ ↦ (y i) ^ 2) :=
  (lp.summable_inner (𝕜 := ℝ) y y).congr fun _ ↦ by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma ell2_tsum_tail_sq_le (y : ell2Real) :
    (∑' k : ℕ, (y (k + 1)) ^ 2) ≤ ‖y‖ ^ 2 := by
  have htsum : (∑' i : ℕ, (y i) ^ 2) = ‖y‖ ^ 2 := by
    calc (∑' i : ℕ, (y i) ^ 2)
        = ∑' i : ℕ, inner ℝ (y i) (y i) := tsum_congr fun _ ↦ by
            rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ = inner ℝ y y := (lp.inner_eq_tsum y y).symm
      _ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  linarith [(ell2_summable_sq y).tsum_eq_zero_add, sq_nonneg (y 0)]

private lemma ell2_tendsto_single_toWeakSpace :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ ell2Real (lp.single 2 n (1 : ℝ))) atTop
      (𝓝 (toWeakSpace ℝ ell2Real 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let v : ell2Real := (InnerProductSpace.toDual ℝ ell2Real).symm f
  have hfn : ∀ n : ℕ, f (lp.single 2 n (1 : ℝ)) = v n := fun n ↦ by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ell2Real), lp.inner_single_right]
    simp [v]
  have hv_sq : Tendsto (fun n : ℕ ↦ ‖v n‖ ^ 2) atTop (𝓝 0) :=
    (ell2_summable_sq v).tendsto_atTop_zero.congr fun _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hv_sq
  rw [Real.sqrt_zero] at hsqrt
  have hv_norm : Tendsto (fun n : ℕ ↦ ‖v n‖) atTop (𝓝 0) :=
    hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [map_zero]
  exact (tendsto_zero_iff_norm_tendsto_zero.mpr hv_norm).congr fun n ↦ (hfn n).symm

private lemma not_finiteDimensional_ell2Real : ¬ FiniteDimensional ℝ ell2Real := by
  intro hfin
  have : ProperSpace ell2Real := FiniteDimensional.proper ℝ ell2Real
  have hK : IsCompact (Metric.closedBall (0 : ell2Real) 1) := isCompact_closedBall 0 1
  have hmem : ∀ᶠ n : ℕ in atTop,
      (lp.single 2 n (1 : ℝ) : ell2Real) ∈ Metric.closedBall (0 : ell2Real) 1 :=
    Eventually.of_forall fun _ ↦ by simp
  have hstrong := TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK hmem
    ell2_tendsto_single_toWeakSpace
  have hnorm := hstrong.norm
  rw [norm_zero] at hnorm
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hnorm.congr fun _ ↦ by simp
  linarith [tendsto_nhds_unique hconst tendsto_const_nhds]

/-- Pseudomonotone Lipschitz operator on $\ell^2(\mathbb{N}, \mathbb{R})$ defined by
$B(x) = -\min\{\max\{1 - x_0, 0\}, 2\}\bigl(1 - \sum_{k=0}^\infty (1 - \frac{1}{k+2})
((P_{\overline B(0,1)} x)_{k+1})^2\bigr) e_0$, separating global pseudomonotonicity and Lipschitz
continuity from weak zero-closedness on the closed unit ball. -/
noncomputable def erratum7Op (x : ell2Real) : ell2Real :=
  -(min (max (1 - x 0) 0) 2 *
    (1 - ∑' k : ℕ, (1 - 1 / ((k : ℝ) + 2)) *
      ((Metric.nearestPointProj (Metric.closedBall (0 : ell2Real) 1) x) (k + 1)) ^ 2)) •
    lp.single 2 0 (1 : ℝ)

/-- Explicit function-level formula for `Papers.arxiv_2505_03614.erratum7Op`. -/
lemma erratum7Op_def :
    erratum7Op = fun x : ell2Real ↦
      -(min (max (1 - x 0) 0) 2 *
        (1 - ∑' k : ℕ, (1 - 1 / ((k : ℝ) + 2)) *
          ((Metric.nearestPointProj (Metric.closedBall (0 : ell2Real) 1) x) (k + 1)) ^ 2)) •
        lp.single 2 0 (1 : ℝ) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_03614.erratum7Op`. -/
@[simp, grind =]
lemma erratum7Op_apply (x : ell2Real) :
    erratum7Op x =
      -(min (max (1 - x 0) 0) 2 *
        (1 - ∑' k : ℕ, (1 - 1 / ((k : ℝ) + 2)) *
          ((Metric.nearestPointProj (Metric.closedBall (0 : ell2Real) 1) x) (k + 1)) ^ 2)) •
        lp.single 2 0 (1 : ℝ) :=
  rfl

private noncomputable def erratum7Proj (x : ell2Real) : ell2Real :=
  Metric.nearestPointProj (Metric.closedBall (0 : ell2Real) 1) x

private noncomputable def erratum7Q (x : ell2Real) : ℝ :=
  ∑' k : ℕ, (1 - 1 / ((k : ℝ) + 2)) * ((erratum7Proj x) (k + 1)) ^ 2

private noncomputable def erratum7Phi (x : ell2Real) : ℝ :=
  min (max (1 - x 0) 0) 2 * (1 - erratum7Q x)

private lemma erratum7Op_eq_phi (x : ell2Real) :
    erratum7Op x = -(erratum7Phi x • lp.single 2 0 (1 : ℝ)) := by
  rw [erratum7Op_apply, neg_smul]; rfl

private lemma norm_erratum7Proj_le_one (x : ell2Real) : ‖erratum7Proj x‖ ≤ 1 := by
  have hmem : erratum7Proj x ∈ Metric.closedBall (0 : ell2Real) 1 :=
    nearestPointProj_mem_of_closed_convex ⟨0, by simp⟩ Metric.isClosed_closedBall
      (convex_closedBall 0 1) x
  simpa using hmem

private lemma erratum7Q_bounds (x : ell2Real) : 0 ≤ erratum7Q x ∧ erratum7Q x < 1 := by
  set y := erratum7Proj x
  have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_erratum7Proj_le_one x, norm_nonneg y]
  have hw_pos : ∀ k : ℕ, 0 < 1 - 1 / ((k : ℝ) + 2) := fun k ↦ by
    have : 1 / ((k : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hw_le : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 2) ≤ 1 := fun k ↦ by
    linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) by positivity]
  have hsum_y : Summable (fun k : ℕ ↦ (y (k + 1)) ^ 2) :=
    (summable_nat_add_iff 1).mpr (ell2_summable_sq y)
  have hsum_q : Summable (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * (y (k + 1)) ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_pos k).le (sq_nonneg _))
      (fun k ↦ mul_le_of_le_one_left (sq_nonneg _) (hw_le k)) hsum_y
  refine ⟨tsum_nonneg fun k ↦ mul_nonneg (hw_pos k).le (sq_nonneg _), ?_⟩
  by_cases hall : ∀ k : ℕ, y (k + 1) = 0
  · have hzero : erratum7Q x = 0 := by dsimp only [erratum7Q]; simp [y, hall]
    linarith
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hdiff_sum : Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) * (y (k + 1)) ^ 2) :=
      (hsum_y.sub hsum_q).congr fun _ ↦ by ring
    have hpos_term : 0 < (1 / ((k₀ : ℝ) + 2)) * (y (k₀ + 1)) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero hk₀)
    have hle_diff : (1 / ((k₀ : ℝ) + 2)) * (y (k₀ + 1)) ^ 2 ≤
        (∑' k : ℕ, (y (k + 1)) ^ 2) - erratum7Q x := by
      calc (1 / ((k₀ : ℝ) + 2)) * (y (k₀ + 1)) ^ 2
          ≤ ∑' k : ℕ, (1 / ((k : ℝ) + 2)) * (y (k + 1)) ^ 2 :=
            hdiff_sum.le_tsum k₀ fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
        _ = ∑' k : ℕ, ((y (k + 1)) ^ 2 - (1 - 1 / ((k : ℝ) + 2)) * (y (k + 1)) ^ 2) :=
            tsum_congr fun _ ↦ by ring
        _ = (∑' k : ℕ, (y (k + 1)) ^ 2) - erratum7Q x := hsum_y.tsum_sub hsum_q
    linarith [ell2_tsum_tail_sq_le y]

private lemma erratum7Phi_nonneg (x : ell2Real) : 0 ≤ erratum7Phi x :=
  mul_nonneg (le_min (le_max_right _ _) zero_le_two) (by linarith [(erratum7Q_bounds x).2])

private lemma erratum7Phi_eq_zero_iff (x : ell2Real) : erratum7Phi x = 0 ↔ 1 ≤ x 0 := by
  dsimp only [erratum7Phi]
  have h1q : 0 < 1 - erratum7Q x := by linarith [(erratum7Q_bounds x).2]
  rw [mul_eq_zero, or_iff_left h1q.ne']
  refine ⟨fun hmin ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    exact (lt_min (lt_of_lt_of_le (by linarith) (le_max_left _ _)) zero_lt_two).ne' hmin
  · rw [max_eq_right (by linarith), min_eq_left zero_le_two]

private lemma abs_erratum7Q_sub_le (x z : ell2Real) :
    |erratum7Q x - erratum7Q z| ≤ 2 * ‖x - z‖ := by
  set y := erratum7Proj x
  set y' := erratum7Proj z
  have hy_norm : ‖y‖ ≤ 1 := norm_erratum7Proj_le_one x
  have hy'_norm : ‖y'‖ ≤ 1 := norm_erratum7Proj_le_one z
  have hP_lip : ‖y - y'‖ ≤ ‖x - z‖ :=
    norm_nearestPointProj_sub_le ⟨0, by simp⟩ Metric.isClosed_closedBall (convex_closedBall 0 1)
      x z
  have hw_nonneg : ∀ k : ℕ, 0 ≤ 1 - 1 / ((k : ℝ) + 2) := fun k ↦ by
    have : 1 / ((k : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    linarith
  have hw_le : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 2) ≤ 1 := fun k ↦ by
    linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) by positivity]
  have hsum_q : ∀ u : ell2Real,
      Summable (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * (u (k + 1)) ^ 2) := fun u ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nonneg k) (sq_nonneg _))
      (fun k ↦ mul_le_of_le_one_left (sq_nonneg _) (hw_le k))
      ((summable_nat_add_iff 1).mpr (ell2_summable_sq u))
  have hpq : (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal := by
    simpa using Real.HolderConjugate.two_two
  have hmul_full := lp.tsum_mul_le_mul_norm hpq (y - y') (y + y')
  have hmul_tail : Summable (fun k : ℕ ↦ ‖(y - y') (k + 1)‖ * ‖(y + y') (k + 1)‖) :=
    (summable_nat_add_iff 1).mpr hmul_full.1
  have hterm_bound : ∀ k : ℕ,
      ‖(1 - 1 / ((k : ℝ) + 2)) * (y (k + 1)) ^ 2 -
          (1 - 1 / ((k : ℝ) + 2)) * (y' (k + 1)) ^ 2‖ ≤
        ‖(y - y') (k + 1)‖ * ‖(y + y') (k + 1)‖ := fun k ↦ by
    rw [show (1 - 1 / ((k : ℝ) + 2)) * (y (k + 1)) ^ 2 -
          (1 - 1 / ((k : ℝ) + 2)) * (y' (k + 1)) ^ 2 =
        (1 - 1 / ((k : ℝ) + 2)) * ((y (k + 1) - y' (k + 1)) * (y (k + 1) + y' (k + 1))) by ring,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw_nonneg k),
      show |y (k + 1) - y' (k + 1)| = ‖(y - y') (k + 1)‖ by simp [Real.norm_eq_abs],
      show |y (k + 1) + y' (k + 1)| = ‖(y + y') (k + 1)‖ by simp [Real.norm_eq_abs]]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hw_le k)
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound hmul_tail
  rw [← Real.norm_eq_abs]
  dsimp only [erratum7Q]
  rw [← (hsum_q y).tsum_sub (hsum_q y')]
  calc ‖∑' k : ℕ, ((1 - 1 / ((k : ℝ) + 2)) * (y (k + 1)) ^ 2 -
          (1 - 1 / ((k : ℝ) + 2)) * (y' (k + 1)) ^ 2)‖
      ≤ ∑' k : ℕ, ‖(1 - 1 / ((k : ℝ) + 2)) * (y (k + 1)) ^ 2 -
          (1 - 1 / ((k : ℝ) + 2)) * (y' (k + 1)) ^ 2‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ‖(y - y') (k + 1)‖ * ‖(y + y') (k + 1)‖ :=
        Summable.tsum_le_tsum hterm_bound hnorm_sum hmul_tail
    _ ≤ ∑' i : ℕ, ‖(y - y') i‖ * ‖(y + y') i‖ := by
        linarith [hmul_full.1.tsum_eq_zero_add,
          mul_nonneg (norm_nonneg ((y - y') 0)) (norm_nonneg ((y + y') 0))]
    _ ≤ ‖y - y'‖ * ‖y + y'‖ := hmul_full.2
    _ ≤ ‖x - z‖ * 2 := mul_le_mul hP_lip ((norm_add_le y y').trans (by linarith))
        (norm_nonneg _) (norm_nonneg _)
    _ = 2 * ‖x - z‖ := mul_comm _ _

private lemma abs_clamp_zero_two_sub_le (a b : ℝ) :
    |min (max a 0) 2 - min (max b 0) 2| ≤ |a - b| := by
  have h1 := abs_max_sub_max_le_max a 0 b 0
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (a - b))] at h1
  have h2 := abs_min_sub_min_le_max (max a 0) 2 (max b 0) 2
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (max a 0 - max b 0))] at h2
  exact h2.trans h1

private lemma lipschitzWith_five_erratum7Op : LipschitzWith 5 erratum7Op := by
  refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, erratum7Op_eq_phi, erratum7Op_eq_phi,
    show -(erratum7Phi x • (lp.single 2 0 (1 : ℝ) : ell2Real)) -
        -(erratum7Phi z • lp.single 2 0 (1 : ℝ)) =
      (erratum7Phi z - erratum7Phi x) • lp.single 2 0 (1 : ℝ) by rw [sub_smul]; abel,
    norm_smul, show ‖(lp.single 2 0 (1 : ℝ) : ell2Real)‖ = 1 by simp, mul_one,
    Real.norm_eq_abs, abs_sub_comm]
  set cx := min (max (1 - x 0) 0) 2
  set cz := min (max (1 - z 0) 0) 2
  have hcx_diff : |cx - cz| ≤ ‖x - z‖ := by
    have hcoord : |x 0 - z 0| ≤ ‖x - z‖ := by
      simpa only [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply] using
        lp.norm_apply_le_norm (by norm_num) (x - z) 0
    refine (abs_clamp_zero_two_sub_le (1 - x 0) (1 - z 0)).trans ?_
    rwa [show (1 - x 0) - (1 - z 0) = -(x 0 - z 0) by ring, abs_neg]
  have hcz_bound : |cz| ≤ 2 := abs_le.mpr
    ⟨by dsimp only [cz]; linarith [le_min (le_max_right (1 - z 0) 0) zero_le_two],
      min_le_right _ _⟩
  have h1qx_bound : |1 - erratum7Q x| ≤ 1 := by
    obtain ⟨hq0, hq1⟩ := erratum7Q_bounds x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hq_diff : |(1 - erratum7Q x) - (1 - erratum7Q z)| ≤ 2 * ‖x - z‖ := by
    rw [show (1 - erratum7Q x) - (1 - erratum7Q z) = -(erratum7Q x - erratum7Q z) by ring, abs_neg]
    exact abs_erratum7Q_sub_le x z
  rw [show erratum7Phi x - erratum7Phi z =
      (cx - cz) * (1 - erratum7Q x) + cz * ((1 - erratum7Q x) - (1 - erratum7Q z)) by
    dsimp only [erratum7Phi, cx, cz]; ring]
  calc |(cx - cz) * (1 - erratum7Q x) + cz * ((1 - erratum7Q x) - (1 - erratum7Q z))|
      ≤ |(cx - cz) * (1 - erratum7Q x)| + |cz * ((1 - erratum7Q x) - (1 - erratum7Q z))| :=
        abs_add_le _ _
    _ = |cx - cz| * |1 - erratum7Q x| + |cz| * |(1 - erratum7Q x) - (1 - erratum7Q z)| := by
        rw [abs_mul, abs_mul]
    _ ≤ ‖x - z‖ * 1 + 2 * (2 * ‖x - z‖) :=
        add_le_add (mul_le_mul hcx_diff h1qx_bound (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hcz_bound hq_diff (abs_nonneg _) zero_le_two)
    _ = (5 : NNReal) * ‖x - z‖ := by push_cast; ring

private lemma isPseudoMonotoneOperator_erratum7Op : IsPseudoMonotoneOperator erratum7Op := by
  rw [isPseudoMonotoneOperator_iff]
  intro x y hxy
  have hinner : ∀ u : ell2Real,
      inner ℝ (erratum7Op u) (y - x) = erratum7Phi u * (x 0 - y 0) := fun u ↦ by
    rw [erratum7Op_eq_phi, inner_neg_left, real_inner_smul_left, lp.inner_single_left]
    simp only [lp.coeFn_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner x] at hxy
  rw [hinner y]
  rcases le_or_gt 0 (x 0 - y 0) with hge | hlt
  · exact mul_nonneg (erratum7Phi_nonneg y) hge
  · have hx1 : 1 ≤ x 0 := (erratum7Phi_eq_zero_iff x).mp (by nlinarith [erratum7Phi_nonneg x])
    rw [(erratum7Phi_eq_zero_iff y).mpr (by linarith), zero_mul]

/-- **Weak cluster-point counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$**: on the closed unit
ball $C = \overline B(0, 1) \subseteq \ell^2(\mathbb{N}, \mathbb{R})$, `erratum7Op` is globally
pseudomonotone and Lipschitz continuous with $\mathrm{VIP}(B, C) = \{e_0\} \ne \emptyset$, yet fails
both `IsWeaklyZeroClosedOn C erratum7Op` and `IsSeqWeakContinuousOn C erratum7Op`: the sequence
$u_n = e_{n+1} \in C$ satisfies $u_n \rightharpoonup 0$, $\|B(u_n)\| \to 0$, and
$\langle B(u_n), s - u_n \rangle \to 0$ for every $s \in C$, while $0 \in C$ and
$0 \notin \mathrm{VIP}(B, C)$. -/
theorem erratum7_weak_cluster_counterexample :
    let C : Set ell2Real := Metric.closedBall 0 1
    let u : ℕ → ell2Real := fun n ↦ lp.single 2 (n + 1) (1 : ℝ)
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      vipSet C erratum7Op = {lp.single 2 0 (1 : ℝ)} ∧ (vipSet C erratum7Op).Nonempty ∧
      IsPseudoMonotoneOperator erratum7Op ∧
      (∃ L : NNReal, 0 < L ∧ LipschitzWith L erratum7Op) ∧
      ¬ IsWeaklyZeroClosedOn C erratum7Op ∧ ¬ IsSeqWeakContinuousOn C erratum7Op ∧
      (∀ n : ℕ, u n ∈ C) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ ell2Real (u n)) atTop (𝓝 (toWeakSpace ℝ ell2Real 0)) ∧
      Tendsto (fun n ↦ ‖erratum7Op (u n)‖) atTop (𝓝 0) ∧
      (∀ s ∈ C, Tendsto (fun n ↦ inner ℝ (erratum7Op (u n)) (s - u n)) atTop (𝓝 0)) ∧
      (0 : ell2Real) ∈ C ∧ (0 : ell2Real) ∉ vipSet C erratum7Op := by
  intro C u
  let e₀ : ell2Real := lp.single 2 0 (1 : ℝ)
  have he₀_mem : e₀ ∈ C := by simp [C, e₀]
  have hvip : vipSet C erratum7Op = {e₀} := by
    ext z
    simp only [mem_vipSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzC, hz_vi⟩ ↦ ?_, ?_⟩
    · have hz_norm : ‖z‖ ≤ 1 := by simpa [C] using hzC
      have hz0_le : z 0 ≤ 1 := by
        have hcoord : |z 0| ≤ ‖z‖ := by
          simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) z 0
        linarith [(le_abs_self (z 0)).trans hcoord]
      have htest := hz_vi e₀ he₀_mem
      rw [erratum7Op_eq_phi, inner_neg_left, real_inner_smul_left, lp.inner_single_left] at htest
      have he₀0 : e₀ 0 = 1 := by simp [e₀]
      simp only [lp.coeFn_sub, Pi.sub_apply, he₀0, RCLike.inner_apply, conj_trivial] at htest
      have hz0_eq : z 0 = 1 := by
        by_contra hne
        have hlt : z 0 < 1 := lt_of_le_of_ne hz0_le hne
        have hφ_pos : 0 < erratum7Phi z := lt_of_le_of_ne (erratum7Phi_nonneg z)
          (fun h0 ↦ hlt.not_ge ((erratum7Phi_eq_zero_iff z).mp h0.symm))
        nlinarith
      have hexp := norm_sub_sq_real z e₀
      have hin : inner ℝ z e₀ = 1 := by rw [lp.inner_single_right]; simp [hz0_eq]
      rw [hin, show ‖e₀‖ = 1 by simp [e₀]] at hexp
      have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z - e₀)]))
    · rintro rfl
      have hφ0 : erratum7Phi e₀ = 0 := (erratum7Phi_eq_zero_iff e₀).mpr (by simp [e₀])
      refine ⟨he₀_mem, fun _ _ ↦ ?_⟩
      rw [erratum7Op_eq_phi, hφ0, zero_smul, neg_zero, inner_zero_left]
  have hu_mem : ∀ n : ℕ, u n ∈ C := fun n ↦ by simp [C, u]
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ ell2Real (u n)) atTop
      (𝓝 (toWeakSpace ℝ ell2Real 0)) :=
    ell2_tendsto_single_toWeakSpace.comp (tendsto_add_atTop_nat 1)
  have hu_norm_B : ∀ n : ℕ, ‖erratum7Op (u n)‖ = 1 / ((n : ℝ) + 2) := fun n ↦ by
    have hP : erratum7Proj (u n) = u n := nearestPointProj_eq_self_of_mem (hu_mem n)
    have hQ : erratum7Q (u n) = 1 - 1 / ((n : ℝ) + 2) := by
      dsimp only [erratum7Q]; rw [hP]
      have hterm : (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * ((u n) (k + 1)) ^ 2) =
          fun k : ℕ ↦ if k = n then 1 - 1 / ((n : ℝ) + 2) else 0 := by
        ext k
        by_cases hkn : k = n
        · subst hkn; simp [u]
        · simp [u, hkn]
      rw [hterm, tsum_ite_eq]
    have hphi : erratum7Phi (u n) = 1 / ((n : ℝ) + 2) := by
      dsimp only [erratum7Phi]
      rw [show (u n) 0 = 0 by simp [u], hQ, sub_zero, max_eq_left zero_le_one,
        min_eq_left one_le_two]
      ring
    rw [erratum7Op_eq_phi, norm_neg, norm_smul, hphi, show ‖e₀‖ = 1 by simp [e₀], mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hu_B_lim : Tendsto (fun n ↦ ‖erratum7Op (u n)‖) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun n ↦ ?_
    rw [hu_norm_B n]; push_cast; ring
  have hu_inner_lim : ∀ s ∈ C,
      Tendsto (fun n ↦ inner ℝ (erratum7Op (u n)) (s - u n)) atTop (𝓝 0) := fun s _ ↦ by
    have hmul_lim : Tendsto (fun n ↦ ‖erratum7Op (u n)‖ * (‖s‖ + 1)) atTop (𝓝 0) := by
      have h := hu_B_lim.mul_const (‖s‖ + 1); rwa [zero_mul] at h
    refine squeeze_zero_norm (fun n ↦ ?_) hmul_lim
    change ‖inner ℝ (erratum7Op (u n)) (s - u n)‖ ≤ ‖erratum7Op (u n)‖ * (‖s‖ + 1)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le s (u n)).trans (add_le_add le_rfl (by simp [u]))) (norm_nonneg _))
  have h0_mem : (0 : ell2Real) ∈ C := by simp [C]
  have h0_not_vip : (0 : ell2Real) ∉ vipSet C erratum7Op := by
    rw [hvip, Set.mem_singleton_iff]
    intro h0e; have hcoord := congrArg (fun x : ell2Real ↦ x 0) h0e; simp [e₀] at hcoord
  have hB0_ne : erratum7Op 0 ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun x : ell2Real ↦ x 0) h0
    have hQ0 : erratum7Q 0 = 0 := by
      dsimp only [erratum7Q, erratum7Proj]
      rw [nearestPointProj_eq_self_of_mem h0_mem]
      simp
    have hphi0 : erratum7Phi 0 = 1 := by dsimp only [erratum7Phi]; simp [hQ0]
    rw [erratum7Op_eq_phi, hphi0, one_smul] at hcoord
    simp at hcoord
  have hnot_wzc : ¬ IsWeaklyZeroClosedOn C erratum7Op := fun hwzc ↦
    hB0_ne (isWeaklyZeroClosedOn_iff.mp hwzc u 0 hu_mem h0_mem hu_weak hu_B_lim)
  exact ⟨⟨0, h0_mem⟩, Metric.isClosed_closedBall, convex_closedBall 0 1, hvip, ⟨e₀, hvip ▸ rfl⟩,
    isPseudoMonotoneOperator_erratum7Op, ⟨5, by positivity, lipschitzWith_five_erratum7Op⟩,
    hnot_wzc, fun hswc ↦ hnot_wzc hswc.isWeaklyZeroClosedOn,
    hu_mem, hu_weak, hu_B_lim, hu_inner_lim, h0_mem, h0_not_vip⟩

private lemma radialClampThree_lipschitz :
    LipschitzWith 5 (fun x : ell2Real ↦ (3 - min ‖x‖ 2) • x) := by
  have hbound : ∀ x y : ell2Real, ‖x‖ ≤ ‖y‖ →
      ‖(3 - min ‖x‖ 2) • x - (3 - min ‖y‖ 2) • y‖ ≤ 5 * ‖x - y‖ := fun x y hxy ↦ by
    rcases le_or_gt 2 ‖x‖ with hx2 | hx2
    · rw [min_eq_right hx2, min_eq_right (hx2.trans hxy)]
      norm_num
      linarith [norm_nonneg (x - y)]
    · have hdecomp : (3 - min ‖x‖ 2) • x - (3 - min ‖y‖ 2) • y =
          (3 - min ‖y‖ 2) • (x - y) + (min ‖y‖ 2 - min ‖x‖ 2) • x := by module
      have h3_bound : |3 - min ‖y‖ 2| ≤ 3 := abs_le.mpr
        ⟨by linarith [min_le_right ‖y‖ 2], by linarith [le_min (norm_nonneg y) zero_le_two]⟩
      have hmin_diff : |min ‖y‖ 2 - min ‖x‖ 2| ≤ ‖x - y‖ := by
        rw [min_eq_left hx2.le, abs_of_nonneg (by linarith [le_min hxy hx2.le])]
        calc min ‖y‖ 2 - ‖x‖ ≤ ‖y‖ - ‖x‖ := by linarith [min_le_left ‖y‖ 2]
          _ ≤ |‖x‖ - ‖y‖| := by rw [abs_sub_comm]; exact le_abs_self _
          _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
      rw [hdecomp]
      calc ‖(3 - min ‖y‖ 2) • (x - y) + (min ‖y‖ 2 - min ‖x‖ 2) • x‖
          ≤ ‖(3 - min ‖y‖ 2) • (x - y)‖ + ‖(min ‖y‖ 2 - min ‖x‖ 2) • x‖ := norm_add_le _ _
        _ = |3 - min ‖y‖ 2| * ‖x - y‖ + |min ‖y‖ 2 - min ‖x‖ 2| * ‖x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 3 * ‖x - y‖ + ‖x - y‖ * 2 := add_le_add
            (mul_le_mul_of_nonneg_right h3_bound (norm_nonneg _))
            (mul_le_mul hmin_diff hx2.le (norm_nonneg _) (norm_nonneg _))
        _ = 5 * ‖x - y‖ := by ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · simpa only [NNReal.coe_ofNat] using hbound x y hxy
  · rw [norm_sub_rev ((3 - min ‖x‖ 2) • x), norm_sub_rev x y]
    simpa only [NNReal.coe_ofNat] using hbound y x hyx

/-- **Infinite-dimensional intended-domain joint non-vacuity witness**: on the infinite-dimensional
Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ with $C = \overline B(0, 2)$ and
$B(x) = (3 - \min\{\|x\|, 2\}) x$, all hypotheses of `tendsto_algoX_of_isWeaklyZeroClosedOn` hold
jointly with nonzero perturbation $\Gamma_j = (1 / 2)^j$, while $\ell^2(\mathbb{N}, \mathbb{R})$ is
infinite-dimensional, $B$ is neither monotone on $C$ nor sequentially weakly continuous on $C$, and
$\{x_j\}$ converges strongly to $0$. -/
theorem intended_domain_nonvacuity_ell2 :
    let C : Set ell2Real := Metric.closedBall 0 2
    let B : ell2Real → ell2Real := fun x ↦ (3 - min ‖x‖ 2) • x
    let L : NNReal := 5
    let μ : ℝ := 1 / 2
    let ψ : ℝ := 1
    let lam₀ : ℝ := 1
    let α : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let Γ : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j
    let x₀ : ell2Real := lp.single 2 0 (1 : ℝ)
    let ρ : ell2Real := lp.single 2 1 (1 : ℝ)
    ¬ FiniteDimensional ℝ ell2Real ∧
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      vipSet C B = {0} ∧ (vipSet C B).Nonempty ∧
      IsPseudoMonotoneOperator B ∧ (0 : NNReal) < L ∧ LipschitzWith L B ∧
      IsWeaklyZeroClosedOn C B ∧
      ¬ GameTheory.IsMonotoneOperatorOn C B ∧ ¬ IsSeqWeakContinuousOn C B ∧
      μ ∈ Set.Ioo 0 1 ∧ 0 < ψ ∧ 0 < lam₀ ∧
      (∀ j, α j ∈ Set.Ioo 0 1) ∧
      Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop ∧ Tendsto α atTop (𝓝 0) ∧
      (∀ j, 0 ≤ Γ j) ∧ (∀ j, Γ j ≠ 0) ∧ Summable Γ ∧
      Tendsto (algoX C B μ ψ lam₀ α Γ x₀ ρ) atTop (𝓝 0) := by
  intro C B L μ ψ lam₀ α Γ x₀ ρ
  have hC_ne : C.Nonempty := ⟨0, by simp [C]⟩
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 2
  have hg_ge : ∀ x : ell2Real, 1 ≤ 3 - min ‖x‖ 2 := fun x ↦ by linarith [min_le_right ‖x‖ 2]
  have hvip : vipSet C B = {0} := by
    ext z
    simp only [mem_vipSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hz⟩ ↦ ?_, by rintro rfl; exact ⟨by simp [C], fun _ _ ↦ by simp [B]⟩⟩
    have h0 := hz 0 (by simp [C])
    dsimp only [B] at h0
    rw [zero_sub, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (by nlinarith [hg_ge z, sq_nonneg ‖z‖, norm_nonneg z])
  have hpseudo : IsPseudoMonotoneOperator B := by
    rw [isPseudoMonotoneOperator_iff]
    intro x y hxy
    dsimp only [B] at hxy ⊢
    rw [real_inner_smul_left] at hxy ⊢
    have hx_pos : 0 < 3 - min ‖x‖ 2 := lt_of_lt_of_le zero_lt_one (hg_ge x)
    have hy_pos : 0 < 3 - min ‖y‖ 2 := lt_of_lt_of_le zero_lt_one (hg_ge y)
    have hxy_in : 0 ≤ inner ℝ x (y - x) := (mul_nonneg_iff_of_pos_left hx_pos).mp hxy
    have hdiff : inner ℝ y (y - x) - inner ℝ x (y - x) = ‖y - x‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg hy_pos.le (by nlinarith [sq_nonneg ‖y - x‖])
  have hwzc : IsWeaklyZeroClosedOn C B := by
    rw [isWeaklyZeroClosedOn_iff]
    intro u τ _ _ hu_weak hB_norm
    have hu_norm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hB_norm
      dsimp only [B]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hg_ge (u n)])]
      exact le_mul_of_one_le_left (norm_nonneg _) (hg_ge (u n))
    have heval : Tendsto (fun n ↦ inner ℝ τ (u n)) atTop (𝓝 (inner ℝ τ τ)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) (innerSL ℝ τ)
    have hzero : Tendsto (fun n ↦ inner ℝ τ (u n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun _ ↦ norm_inner_le_norm _ _) (by simpa using hu_norm.const_mul ‖τ‖)
    have hτ : τ = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique heval hzero)
    simp [B, hτ]
  have hnot_mono : ¬ GameTheory.IsMonotoneOperatorOn C B := by
    rw [GameTheory.isMonotoneOperatorOn_iff]
    intro hmono
    let p : ell2Real := (3 / 2 : ℝ) • x₀
    let q : ell2Real := (2 : ℝ) • x₀
    have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
    have hp_norm : ‖p‖ = 3 / 2 := by rw [norm_smul, hx₀_norm]; norm_num
    have hq_norm : ‖q‖ = 2 := by rw [norm_smul, hx₀_norm]; norm_num
    have h := hmono p (by simp [C, hp_norm]; norm_num) q (by simp [C, hq_norm])
    have hBp : B p = (9 / 4 : ℝ) • x₀ := by dsimp only [B, p]; rw [hp_norm, smul_smul]; norm_num
    have hBq : B q = (2 : ℝ) • x₀ := by dsimp only [B, q]; rw [hq_norm, smul_smul]; norm_num
    have hdiff_B : (9 / 4 : ℝ) • x₀ - (2 : ℝ) • x₀ = (1 / 4 : ℝ) • x₀ := by
      rw [← sub_smul]; norm_num
    have hdiff_pq : p - q = (-1 / 2 : ℝ) • x₀ := by dsimp only [p, q]; rw [← sub_smul]; norm_num
    rw [hBp, hBq, hdiff_B, hdiff_pq, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx₀_norm] at h
    norm_num at h
  have hnot_swc : ¬ IsSeqWeakContinuousOn C B := by
    rw [isSeqWeakContinuousOn_iff]
    intro hswc
    let v : ℕ → ell2Real := fun n ↦ x₀ + lp.single 2 (n + 1) (1 : ℝ)
    have hv_norm : ∀ n : ℕ, ‖v n‖ = Real.sqrt 2 := fun n ↦ by
      have hsq : ‖v n‖ ^ 2 = 2 := by
        have horth : inner ℝ x₀ (lp.single 2 (n + 1) (1 : ℝ)) = 0 := by
          rw [lp.inner_single_right]; simp [x₀]
        dsimp only [v]
        rw [norm_add_sq_real, show ‖x₀‖ = 1 by simp [x₀],
          show ‖(lp.single 2 (n + 1) (1 : ℝ) : ell2Real)‖ = 1 by simp, horth]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg (v n)), hsq]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hv_mem : ∀ n : ℕ, v n ∈ C := fun n ↦ by
      simp only [C, Metric.mem_closedBall, dist_zero_right, hv_norm n]; exact hsqrt2_le
    have hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ ell2Real (v n)) atTop
        (𝓝 (toWeakSpace ℝ ell2Real x₀)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have hf_shift := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (ell2_tendsto_single_toWeakSpace.comp (tendsto_add_atTop_nat 1))) f
      rw [map_zero] at hf_shift
      have hadd := (tendsto_const_nhds (x := f x₀)).add hf_shift
      rw [add_zero] at hadd
      exact hadd.congr fun n ↦ (map_add f x₀ _).symm
    have heval : Tendsto (fun n ↦ inner ℝ x₀ (B (v n))) atTop (𝓝 (inner ℝ x₀ (B x₀))) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (hswc v x₀ hv_mem (by simp [C, x₀]) hv_weak)) (innerSL ℝ x₀)
    have hBv_in : ∀ n : ℕ, inner ℝ x₀ (B (v n)) = 3 - Real.sqrt 2 := fun n ↦ by
      dsimp only [B, v]
      rw [hv_norm n, min_eq_left hsqrt2_le, real_inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, show ‖x₀‖ = 1 by simp [x₀], lp.inner_single_right]
      simp [x₀]
    have hBx₀_in : inner ℝ x₀ (B x₀) = 2 := by
      dsimp only [B]
      rw [show ‖x₀‖ = 1 by simp [x₀], min_eq_left one_le_two, real_inner_smul_right,
        real_inner_self_eq_norm_sq, show ‖x₀‖ = 1 by simp [x₀]]
      norm_num
    have hconst : Tendsto (fun _ : ℕ ↦ 3 - Real.sqrt 2) atTop (𝓝 (inner ℝ x₀ (B x₀))) :=
      heval.congr fun n ↦ hBv_in n
    rw [hBx₀_in] at hconst
    have hsq1 : Real.sqrt 2 = 1 := by linarith [tendsto_nhds_unique tendsto_const_nhds hconst]
    have h21 := congrArg (· ^ 2) hsq1
    rw [Real.sq_sqrt zero_le_two] at h21
    norm_num at h21
  have hα_mem : ∀ j, α j ∈ Set.Ioo 0 1 := fun j ↦ ⟨by dsimp only [α]; positivity, by
    dsimp only [α]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  have hα_div : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop := by
    have hnsum : ¬ Summable α := by
      rw [show α = fun j ↦ (((j + 2 : ℕ) : ℝ))⁻¹ by
        ext j; simp only [α, one_div, Nat.cast_add, Nat.cast_ofNat],
        summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 2]
      exact Real.not_summable_natCast_inv
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ (hα_mem j).1.le).mp hnsum
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have hshift : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun j ↦ ?_
    simp only [α, Nat.cast_add, Nat.cast_one]; ring
  have hΓ₀ : ∀ j, 0 ≤ Γ j := fun _ ↦ by dsimp only [Γ]; positivity
  have hΓ_ne : ∀ j, Γ j ≠ 0 := fun _ ↦ by dsimp only [Γ]; positivity
  have hΓ_sum : Summable Γ := summable_geometric_two
  have hμ_mem : μ ∈ Set.Ioo 0 1 := ⟨by norm_num [μ], by norm_num [μ]⟩
  have hL_pos : (0 : NNReal) < L := by positivity
  have hψ_pos : 0 < ψ := by norm_num [ψ]
  have hlam₀_pos : 0 < lam₀ := by norm_num [lam₀]
  have hconv_x := tendsto_algoX_of_isWeaklyZeroClosedOn hC_ne hC_closed hC_conv hpseudo
    ⟨0, hvip ▸ rfl⟩ hL_pos radialClampThree_lipschitz hwzc hμ_mem hψ_pos hlam₀_pos hα_mem
    hα_div hα_lim hΓ₀ hΓ_sum x₀ ρ
  have hproj_zero : Metric.nearestPointProj (vipSet C B) ρ = 0 := by
    have hmem := nearestPointProj_mem_of_closed_convex ⟨0, hvip ▸ rfl⟩
      (isClosed_vipSet hC_closed hC_conv radialClampThree_lipschitz.continuous.continuousOn
        (hpseudo.isPseudoMonotoneOperatorOn C))
      (convex_vipSet hC_conv radialClampThree_lipschitz.continuous.continuousOn
        (hpseudo.isPseudoMonotoneOperatorOn C)) ρ
    have hiff : ∀ u, u ∈ vipSet C B ↔ u = 0 := fun u ↦ by rw [hvip, Set.mem_singleton_iff]
    exact (hiff _).mp hmem
  rw [hproj_zero] at hconv_x
  exact ⟨not_finiteDimensional_ell2Real, hC_ne, hC_closed, hC_conv, hvip, ⟨0, hvip ▸ rfl⟩,
    hpseudo, hL_pos, radialClampThree_lipschitz, hwzc, hnot_mono, hnot_swc, hμ_mem, hψ_pos,
    hlam₀_pos, hα_mem, hα_div, hα_lim, hΓ₀, hΓ_ne, hΓ_sum, hconv_x⟩

end Ell2CounterexampleAndNonVacuity

end Papers.arxiv_2505_03614
