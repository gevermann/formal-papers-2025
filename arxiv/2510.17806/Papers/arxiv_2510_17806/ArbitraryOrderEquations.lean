module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "General Fractional
   Dynamics", arXiv:2510.17806 (v1), https://arxiv.org/abs/2510.17806, DOI:
   https://doi.org/10.3390/math9131464. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17806.ArbitraryOrder
public import Papers.arxiv_2510_17806.KickedEquations

import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Kicked General Fractional Equations of Arbitrary Order and Distributional Solvability

Formalizes continuous-time kicked general fractional integral and differential equations of
arbitrary order $n \ge 1$, their momentum reductions, and unconditional distributional solvability
from Section 5.2 ("General Momenta of Arbitrary Orders") of Vasily E. Tarasov, *General Fractional
Dynamics*, arXiv:2510.17806v1, under standard Lean axioms: order-$1$ Luchko-pair uniqueness and
$C^n_{-1}$ trace embedding into $C_{-1, (M)}$; iterated 1D du Bois-Reymond uniqueness and
$L^1(0, s)$ Luchko inversion via `initPoly`; genuine $r$-th order distributional uniqueness for
kicked GFI, Riemann–Liouville GFD, and Caputo GFD equations and momenta ($V_k$, $P_k$, $P^*_k$);
forward causal trajectory solvability; and refutation of the unshifted interval $t < (m + 1) T$.

## Main declarations
- `Papers.«arxiv-2510.17806».eq_of_isLuchkoPair_one`,
  `Papers.«arxiv-2510.17806».MemCmNegOne.memCnegOneKernel`,
  `Papers.«arxiv-2510.17806».iteratedDeriv_genMomPStar`,
  `Papers.«arxiv-2510.17806».IsLuchkoPair.ae_eq_zero_of_laplaceConv_ae_eq_zero`,
  `Papers.«arxiv-2510.17806».ae_eq_initPoly_of_iteratedLineDerivOp_ofFun_eq_zero`,
  `Papers.«arxiv-2510.17806».ae_eq_zero_of_iteratedLineDerivOp_ofFun_eq_zero`.
- `Papers.«arxiv-2510.17806».kickedGFISolutionOrd`,
  `Papers.«arxiv-2510.17806».iteratedDeriv_kickedKernelSum`,
  `Papers.«arxiv-2510.17806».kickedGFIOrd_eq_solution`,
  `Papers.«arxiv-2510.17806».kickedGFIOrd_genMomV_eq_solution`,
  `Papers.«arxiv-2510.17806».kickedGFIOrd_genMomV_eq_solution_of_X_eq`,
  `Papers.«arxiv-2510.17806».kickedPolyKernelSolution`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_eq_solution`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_momP_eq_solution`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_genMomP_eq_solution_of_X_eq`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_eq_solution`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_momPStar_eq_solution`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_genMomPStar_eq_solution_of_X_eq`.
- `Papers.«arxiv-2510.17806».shiftedPowerKernel`,
  `Papers.«arxiv-2510.17806».iteratedLineDerivOp_ofFun_shiftedPowerKernel`,
  `Papers.«arxiv-2510.17806».iteratedLineDerivOp_ofFun_laplaceConv_causalKickedTrajectory`,
  `Papers.«arxiv-2510.17806».causalPolyKickedTrajectory`,
  `Papers.«arxiv-2510.17806».not_kickedOrd_paper_interval`.

## Source correspondence
* `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (Section 5.2,
  lines 1136–1815): Theorem 10 Part 1 (`\label{Theorem-10}`, lines 1289–1390), Theorem 11 Part 1
  (`\label{Theorem-11}`, lines 1436–1572), and Theorem 12 Part 1 (`\label{Theorem-12}`,
  lines 1657–1763).

## Formalization notes
1. **Section 5.2, Theorems 10, 11, and 12 (`\eqref{EQ-Th10-2a}`–`\eqref{EQ-Th12-2b}`, lines 1309,
   1458, 1680 of `arXiv:2510.17806v1`)**:
   With $\epsilon$-shifted kicks at $t_j = j T - \epsilon$ ($0 < \epsilon < T$), the $(m + 1)$-st
   kick lies at $(m + 1) T - \epsilon \in (m T, (m + 1) T)$, so the $m$-term sum formulas fail on
   $((m + 1) T - \epsilon, (m + 1) T) \subset (m T, (m + 1) T)$ (`not_kickedOrd_paper_interval`)
   and hold on $m T - \epsilon < t \le (m + 1) T - \epsilon$ (and $m T - \epsilon < t <
   (m + 1) T - \epsilon$ for Theorem 10). See `ArbitraryOrderMaps.lean` for discrete-mapping and
   auxiliary-kernel index discrepancies in Theorem 12.
-/

public section

open Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Nat Real Topology

namespace Papers.arxiv_2510_17806

/-! ### Luchko-Pair Uniqueness and Initial-Trace Embedding into $C_{-1, (M)}(0, \infty)$ -/
/-- **Uniqueness of the first-order associated Luchko kernel on $C_{-1}(0, \infty)$**: if
$(\mu, K) \in \mathcal{S}_{-1}$ and $(W, K) \in \mathcal{L}_{1, 0}$, then $W(t) = \mu(t)$ for every
$t > 0$. -/
theorem eq_of_isLuchkoPair_one {μ K W : ℝ → ℝ}
    (hμK : IsSoninPair μ K) (hWK : IsLuchkoPair 1 W K) {t : ℝ} (ht : 0 < t) : W t = μ t := by
  have hev : laplaceConv K (gfi μ W) =ᶠ[𝓝 t] laplaceConv K (gfi W μ) :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun _ _ ↦ by
      rw [show gfi μ W = laplaceConv μ W from funext (gfi_def μ W),
        show gfi W μ = laplaceConv W μ from funext (gfi_def W μ),
        show laplaceConv μ W = laplaceConv W μ from funext (laplaceConv_comm μ W)]
  have h1 : gfdRL K (gfi μ W) t = W t := gfdRL_gfi_eq hμK hWK.memCnegOne_left ht
  have h2 : gfdRLOrd 1 K (gfiOrd 1 W μ) t = μ t := gfdRLOrd_gfiOrd_eq hWK hμK.memCnegOne_left ht
  rw [gfdRLOrd_one, show gfiOrd 1 W μ = gfi W μ from funext (gfiOrd_one W μ)] at h2
  rw [← h1, ← h2, gfdRL_def, gfdRL_def, hev.deriv_eq]
/-- If $(M, K) \in \mathcal{L}_{n, 0}$ and $X \in C^n_{-1}(0, \infty)$ satisfies
$X^{(j)}(0) = 0$ for all $j < n - 1$, then $X \in C_{-1, (M)}(0, \infty)$ via
$X = M * (D^{n, *}_{(K)} X + X^{(n - 1)}(0)\,K)$ (generalizing `MemCmNegOne.memCnegOneKernel_one`
from $n = 1$ to arbitrary order $n \ge 1$). -/
theorem MemCmNegOne.memCnegOneKernel {n : ℕ} {M K X : ℝ → ℝ}
    (hMK : IsLuchkoPair n M K) (hX : MemCmNegOne n X)
    (hinit : ∀ j < n - 1, _root_.iteratedDeriv j X 0 = 0) : MemCnegOneKernel M X := by
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hMK.one_le
  let Y : ℝ → ℝ := fun t ↦ gfdCaputoOrd n K X t + _root_.iteratedDeriv (n - 1) X 0 * K t
  have h1 : MemCnegOne (gfdCaputoOrd n K X) := hMK.memCnegOne_right.laplaceConv hX.2.1
  have h2 : MemCnegOne (fun t ↦ _root_.iteratedDeriv (n - 1) X 0 * K t) :=
    hMK.memCnegOne_right.const_mul (_root_.iteratedDeriv (n - 1) X 0)
  refine ⟨Y, h1.add h2, fun t ht ↦ ?_⟩
  have hadd := laplaceConv_add (hMK.memCnegOne_left.integrableOn_laplaceConv h1 ht)
    (hMK.memCnegOne_left.integrableOn_laplaceConv h2 ht)
  have hsum : (∑ j ∈ Finset.range n,
        _root_.iteratedDeriv j X 0 * powerKernel ((j + 1 : ℕ) : ℝ) t) =
      _root_.iteratedDeriv (n - 1) X 0 * powerKernel (n : ℝ) t := by
    conv_lhs => rw [← hn1, Finset.sum_range_succ]
    rw [Finset.sum_eq_zero fun j hj ↦ by rw [hinit j (Finset.mem_range.mp hj), zero_mul],
      zero_add, hn1]
  rw [show laplaceConv M Y t = _ from hadd, ← gfiOrd_def n, gfiOrd_gfdCaputoOrd_eq hMK hX ht,
    hsum, laplaceConv_const_mul, hMK.laplaceConv_eq ht]
  ring
/-- The $j$-th iterated derivative of the generalized differential momentum $P^*_k = X^{(k)}$ is
$X^{(j + k)}$. -/
theorem iteratedDeriv_genMomPStar (j k : ℕ) (X : ℝ → ℝ) :
    iteratedDeriv j (genMomPStar k X) = iteratedDeriv (j + k) X := by
  rw [show genMomPStar k X = iteratedDeriv k X from funext (genMomPStar_def k X),
    iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

/-! ### Iterated 1D du Bois-Reymond Uniqueness and $L^1(0, s)$ Luchko Inversion -/
private lemma ae_restrict_Ioo_neBot_ord {a b : ℝ} (hab : a < b) :
    NeBot (ae (volume.restrict (Ioo a b))) := by
  rw [ae_neBot]; intro h0; have hm : (volume.restrict (Ioo a b)) univ = 0 := by rw [h0]; simp
  rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hm
private lemma continuousOn_sum_finset_ord {β : Type*} (s : Finset β) {A : Set ℝ}
    {f : β → ℝ → ℝ} (h : ∀ k ∈ s, ContinuousOn (f k) A) :
    ContinuousOn (fun t ↦ ∑ k ∈ s, f k t) A := by
  classical induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons k s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (h k (Finset.mem_cons_self k s)).add (ih fun j hj ↦ h j (Finset.mem_cons.mpr (Or.inr hj)))
private lemma ofFun_sub_eq_ord {Ω : Opens ℝ} {f g : ℝ → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hg : LocallyIntegrableOn g Ω volume) :
    Distribution.ofFun Ω (f - g) volume ⊤ =
      Distribution.ofFun Ω f volume ⊤ - Distribution.ofFun Ω g volume ⊤ := by
  rw [sub_eq_add_neg, Distribution.ofFun_add hf hg.neg, Distribution.ofFun_neg, ← sub_eq_add_neg]
private lemma ofFun_finset_sum_smul_luchko {Ω : Opens ℝ} {β : Type*} (s : Finset β)
    (c : β → ℝ) (f : β → ℝ → ℝ) (hf : ∀ k ∈ s, LocallyIntegrableOn (f k) Ω volume) :
    LocallyIntegrableOn (fun x ↦ ∑ k ∈ s, c k * f k x) Ω volume ∧
      Distribution.ofFun Ω (fun x ↦ ∑ k ∈ s, c k * f k x) volume ⊤ =
        ∑ k ∈ s, c k • Distribution.ofFun Ω (f k) volume ⊤ := by
  classical induction s using Finset.cons_induction with
  | empty => exact ⟨by simpa only [Finset.sum_empty] using locallyIntegrableOn_const (0 : ℝ),
      by simpa only [Finset.sum_empty, show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl] using
        (Distribution.ofFun_zero (Ω := Ω) (F := ℝ) (μ := volume) (n := ⊤))⟩
  | cons k s hk ih =>
    rcases ih (fun j hj ↦ hf j (Finset.mem_cons.mpr (Or.inr hj))) with ⟨hfs, heq⟩
    have hfk : LocallyIntegrableOn (fun x ↦ c k * f k x) Ω volume :=
      (hf k (Finset.mem_cons_self k s)).smul (c k)
    have hadd : (fun x ↦ ∑ j ∈ Finset.cons k s hk, c j * f j x) =
        (fun x ↦ c k * f k x) + (fun x ↦ ∑ j ∈ s, c j * f j x) := by
      ext x; rw [Finset.sum_cons]; rfl
    refine ⟨hadd ▸ hfk.add hfs, ?_⟩
    rw [hadd, Distribution.ofFun_add hfk hfs, Finset.sum_cons, ← heq]
    exact congrArg (· + _) (Distribution.ofFun_smul (c k))
private lemma iterate_lineDerivOp_smul {Ω : Opens ℝ} (n : ℕ) (c : ℝ) (u : 𝓓'(Ω, ℝ)) :
    (fun v : 𝓓'(Ω, ℝ) ↦ ∂_{(1 : ℝ)} v)^[n] (c • u) =
      c • (fun v : 𝓓'(Ω, ℝ) ↦ ∂_{(1 : ℝ)} v)^[n] u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Distribution.lineDerivOp_eq_lineDerivCLM, map_smul,
      ← Distribution.lineDerivOp_eq_lineDerivCLM]
private lemma iterate_lineDerivOp_sub {Ω : Opens ℝ} (n : ℕ) (u w : 𝓓'(Ω, ℝ)) :
    (fun v : 𝓓'(Ω, ℝ) ↦ ∂_{(1 : ℝ)} v)^[n] (u - w) =
      (fun v : 𝓓'(Ω, ℝ) ↦ ∂_{(1 : ℝ)} v)^[n] u - (fun v : 𝓓'(Ω, ℝ) ↦ ∂_{(1 : ℝ)} v)^[n] w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih]; simp only [Distribution.lineDerivOp_eq_lineDerivCLM, map_sub]
private lemma iterate_lineDerivOp_zero {Ω : Opens ℝ} (n : ℕ) :
    (fun v : 𝓓'(Ω, ℝ) ↦ ∂_{(1 : ℝ)} v)^[n] (0 : 𝓓'(Ω, ℝ)) = 0 :=
  Function.iterate_fixed (by rw [Distribution.lineDerivOp_eq_lineDerivCLM, map_zero]) n
private lemma iterate_lineDerivOp_sum_smul {Ω : Opens ℝ} {β : Type*} (n : ℕ) (s : Finset β)
    (c : β → ℝ) (d : β → 𝓓'(Ω, ℝ)) :
    (fun v : 𝓓'(Ω, ℝ) ↦ ∂_{(1 : ℝ)} v)^[n] (∑ j ∈ s, c j • d j) =
      ∑ j ∈ s, c j • (fun v : 𝓓'(Ω, ℝ) ↦ ∂_{(1 : ℝ)} v)^[n] (d j) := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hstep : ∂_{(1 : ℝ)} (∑ j ∈ s, c j • d j) = ∑ j ∈ s, c j • ∂_{(1 : ℝ)} (d j) := by
      rw [Distribution.lineDerivOp_eq_lineDerivCLM, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_smul, ← Distribution.lineDerivOp_eq_lineDerivCLM]
    rw [hstep, ih]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Function.iterate_succ_apply]
/-- Causal shifted power-law spline $\Phi_{m, a}(t) = \mathbf{1}_{(a, \infty)}(t)\,
\frac{(t - a)^m}{m!}$ of degree $m \in \mathbb{N}$ anchored at $a \in \mathbb{R}$. -/
noncomputable def shiftedPowerKernel (m : ℕ) (a t : ℝ) : ℝ :=
  (Ioi a).indicator (fun u ↦ (u - a) ^ m / (m.factorial : ℝ)) t
/-- Definitional unfolding of `shiftedPowerKernel`. -/
lemma shiftedPowerKernel_def (m : ℕ) (a t : ℝ) :
    shiftedPowerKernel m a t =
      (Ioi a).indicator (fun u ↦ (u - a) ^ m / (m.factorial : ℝ)) t := by rfl
/-- At degree $m = 0$, `shiftedPowerKernel 0 a` is the Heaviside step $\mathbf{1}_{(a, \infty)}$. -/
@[simp, grind =] theorem shiftedPowerKernel_zero (a : ℝ) :
    shiftedPowerKernel 0 a = (Ioi a).indicator (fun _ ↦ (1 : ℝ)) := by
  ext t; simp [shiftedPowerKernel_def]
private lemma locallyIntegrable_shiftedPowerKernel (m : ℕ) (a : ℝ) :
    LocallyIntegrable (shiftedPowerKernel m a) volume := by
  have hcont : Continuous fun u : ℝ ↦ (u - a) ^ m / (m.factorial : ℝ) :=
    ((continuous_id.sub continuous_const).pow m).div_const _
  rw [show shiftedPowerKernel m a = (Ioi a).indicator (fun u ↦ (u - a) ^ m / (m.factorial : ℝ))
    from funext (shiftedPowerKernel_def m a)]
  exact hcont.locallyIntegrable.indicator measurableSet_Ioi
private lemma tendsto_atTop_zero_of_hasCompactSupport' {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine tendsto_nhds_of_eventually_eq ((eventually_gt_atTop R).mono fun x hx ↦ ?_)
  by_contra hne; have hmem := hR (subset_tsupport g hne)
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hmem; linarith [le_abs_self x]
/-- Distributional derivative step for `shiftedPowerKernel` in $\mathcal{D}'((0, s), \mathbb{R})$:
$\partial_t \Phi_{m + 1, a} = \Phi_{m, a}$. -/
theorem lineDerivOp_ofFun_shiftedPowerKernel_succ (m : ℕ) (s a : ℝ) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s) (shiftedPowerKernel (m + 1) a) volume ⊤) =
      Distribution.ofFun (openIoo 0 s) (shiftedPowerKernel m a) volume ⊤ := by
  have hloc1 := (locallyIntegrable_shiftedPowerKernel (m + 1) a).locallyIntegrableOn (openIoo 0 s)
  have hloc0 := (locallyIntegrable_shiftedPowerKernel m a).locallyIntegrableOn (openIoo 0 s)
  ext ψ; rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hloc1,
    Distribution.ofFun_apply hloc0]
  let P₁ : ℝ → ℝ := fun u ↦ (u - a) ^ (m + 1) / ((m + 1).factorial : ℝ)
  let P₀ : ℝ → ℝ := fun u ↦ (u - a) ^ m / (m.factorial : ℝ)
  have hP_deriv : ∀ u : ℝ, HasDerivAt P₁ (P₀ u) u := fun u ↦ by
    refine (((((hasDerivAt_id u).sub_const a).pow (m + 1)).div_const _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    dsimp only [P₀, id_eq]; rw [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hm1, hmf]
  have hsupp := ψ.hasCompactSupport
  have hg₀_int : IntegrableOn (fun u ↦ P₀ u * ψ u) (Ioi a) volume :=
    ((((continuous_id.sub continuous_const).pow m).div_const _).mul ψ.contDiff.continuous
      |>.integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
  have hg₁_int : IntegrableOn (fun u ↦ P₁ u * deriv (ψ : ℝ → ℝ) u) (Ioi a) volume :=
    ((((continuous_id.sub continuous_const).pow (m + 1)).div_const _).mul
      (ψ.contDiff.continuous_deriv (by simp))
      |>.integrable_of_hasCompactSupport hsupp.deriv.mul_left).integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ ↦ (hP_deriv u).mul (ψ.contDiff.differentiable (by simp) u).hasDerivAt)
    (hg₀_int.add hg₁_int) (tendsto_atTop_zero_of_hasCompactSupport' hsupp.mul_left)
  rw [show (P₁ * ψ) a = 0 by simp [P₁], sub_zero, integral_add hg₀_int hg₁_int] at hftc
  have hL : (∫ x : ℝ, (∂_{(1 : ℝ)} ψ x) • shiftedPowerKernel (m + 1) a x) =
      ∫ u in Ioi a, P₁ u * deriv (ψ : ℝ → ℝ) u := by
    rw [show (fun x : ℝ ↦ (∂_{(1 : ℝ)} ψ x) • shiftedPowerKernel (m + 1) a x) =
        (Ioi a).indicator (fun u ↦ P₁ u * deriv (ψ : ℝ → ℝ) u) from funext fun x ↦ by
      rw [TestFunction.lineDerivOp_one_apply_eq_deriv, shiftedPowerKernel_def]
      by_cases hx : a < x <;> simp [indicator, hx, P₁, mul_comm],
      integral_indicator measurableSet_Ioi]
  have hR : (∫ x : ℝ, (ψ x) • shiftedPowerKernel m a x) = ∫ u in Ioi a, P₀ u * ψ u := by
    rw [show (fun x : ℝ ↦ (ψ x) • shiftedPowerKernel m a x) =
        (Ioi a).indicator (fun u ↦ P₀ u * ψ u) from funext fun x ↦ by
      rw [shiftedPowerKernel_def]; by_cases hx : a < x <;> simp [indicator, hx, P₀, mul_comm],
      integral_indicator measurableSet_Ioi]
  rw [hL, hR]; linarith
private lemma iteratedLineDerivOp_ofFun_shiftedPowerKernel_self (m : ℕ) (s a : ℝ) :
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[m]
        (Distribution.ofFun (openIoo 0 s) (shiftedPowerKernel m a) volume ⊤) =
      Distribution.ofFun (openIoo 0 s) (shiftedPowerKernel 0 a) volume ⊤ := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, lineDerivOp_ofFun_shiftedPowerKernel_succ, ih]
/-- Iterating $\partial_{(1 : \mathbb{R})}$ $n$ times ($n \ge 1$) on $\Phi_{n - 1, a}$ in
$\mathcal{D}'((0, s), \mathbb{R})$ yields the Dirac delta distribution $\delta_a$. -/
theorem iteratedLineDerivOp_ofFun_shiftedPowerKernel {n : ℕ} (hn : 1 ≤ n) (s a : ℝ) :
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
        (Distribution.ofFun (openIoo 0 s) (shiftedPowerKernel (n - 1) a) volume ⊤) =
      (Distribution.delta a : 𝓓'(openIoo 0 s, ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Function.iterate_succ_apply',
    iteratedLineDerivOp_ofFun_shiftedPowerKernel_self, shiftedPowerKernel_zero,
    lineDerivOp_ofFun_indicator_Ioi]
/-- On $(0, s)$, every initial Taylor polynomial `initPoly r init` lies in the kernel of
$\partial_t^r$ in $\mathcal{D}'((0, s), \mathbb{R})$. -/
theorem iteratedLineDerivOp_ofFun_initPoly (r : ℕ) (init : ℕ → ℝ) (s : ℝ) :
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s) (initPoly r init) volume ⊤) = 0 := by
  have hae : initPoly r init =ᵐ[volume.restrict (openIoo 0 s)]
      fun t ↦ ∑ j ∈ Finset.range r, init j * shiftedPowerKernel j 0 t :=
    (ae_restrict_mem isOpen_Ioo.measurableSet).mono fun _ ht ↦ by
      rw [initPoly_def]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [powerKernel_nat_succ j ht.1, shiftedPowerKernel_def, indicator_of_mem ht.1, sub_zero]
  rw [Distribution.ofFun_congr_ae hae, (ofFun_finset_sum_smul_luchko (Finset.range r) init
      (fun j ↦ shiftedPowerKernel j 0)
      (fun j _ ↦ (locallyIntegrable_shiftedPowerKernel j 0).locallyIntegrableOn _)).2,
    iterate_lineDerivOp_sum_smul]
  refine Finset.sum_eq_zero fun j hj ↦ ?_; have hjr : j < r := Finset.mem_range.mp hj
  rw [show r = (r - (j + 1)) + (j + 1) by omega, Function.iterate_add_apply,
    show shiftedPowerKernel j 0 = shiftedPowerKernel ((j + 1) - 1) 0 from rfl,
    iteratedLineDerivOp_ofFun_shiftedPowerKernel (by omega : 1 ≤ j + 1) s 0,
    Distribution.delta_eq_zero_of_notMem _ (fun hmem ↦ (mem_openIoo.mp hmem).1.false),
    iterate_lineDerivOp_zero, smul_zero]
private lemma ae_eq_zero_of_laplaceConv_aux {n : ℕ} {A B U : ℝ → ℝ} {s : ℝ}
    (hn : 1 ≤ n) (hA : MemCnegOne A) (hB : MemCnegOne B)
    (hAB : ∀ t > 0, laplaceConv A B t = powerKernel (n : ℝ) t)
    (hs : 0 < s) (hU : IntegrableOn U (Ioo 0 s))
    (h0 : laplaceConv B U =ᵐ[volume.restrict (Ioo 0 s)] 0) :
    U =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
  refine ae_eq_zero_of_laplaceConv_powerKernel_ae_eq_zero hn hs hU ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, laplaceConv_assoc_ae_Ioo
    (hA.integrableOn_Ioo hs.le) (hB.integrableOn_Ioo hs.le) hU] with t ht ha
  rw [laplaceConv_congr_left (M₂ := laplaceConv A B) (fun u hu ↦ (hAB u hu.1).symm),
    ← ha, eqOn_laplaceConv_of_ae_eq_Ioo EventuallyEq.rfl h0 ht, laplaceConv_zero_right]; rfl
/-- **Injectivity of Luchko-pair Laplace convolution on $L^1(0, s)$** (right-kernel form):
if $(M, K) \in \mathcal{L}_{n, 0}$, $s > 0$, $U \in L^1(0, s)$, and $(K * U) = 0$ a.e. on
$(0, s)$, then $U = 0$ a.e. on $(0, s)$. -/
theorem IsLuchkoPair.ae_eq_zero_of_laplaceConv_ae_eq_zero {n : ℕ} {M K U : ℝ → ℝ} {s : ℝ}
    (hMK : IsLuchkoPair n M K) (hs : 0 < s) (hU : IntegrableOn U (Ioo 0 s))
    (h0 : laplaceConv K U =ᵐ[volume.restrict (Ioo 0 s)] 0) :
    U =ᵐ[volume.restrict (Ioo 0 s)] 0 :=
  ae_eq_zero_of_laplaceConv_aux hMK.one_le hMK.memCnegOne_left hMK.memCnegOne_right
    (fun _ ht ↦ hMK.laplaceConv_eq ht) hs hU h0
/-- **Injectivity of Luchko-pair Laplace convolution on $L^1(0, s)$** (left-kernel form):
if $(M, K) \in \mathcal{L}_{n, 0}$, $s > 0$, $U \in L^1(0, s)$, and $(M * U) = 0$ a.e. on
$(0, s)$, then $U = 0$ a.e. on $(0, s)$. -/
theorem IsLuchkoPair.ae_eq_zero_of_laplaceConv_left_ae_eq_zero {n : ℕ} {M K U : ℝ → ℝ} {s : ℝ}
    (hMK : IsLuchkoPair n M K) (hs : 0 < s) (hU : IntegrableOn U (Ioo 0 s))
    (h0 : laplaceConv M U =ᵐ[volume.restrict (Ioo 0 s)] 0) :
    U =ᵐ[volume.restrict (Ioo 0 s)] 0 :=
  ae_eq_zero_of_laplaceConv_aux hMK.one_le hMK.memCnegOne_right hMK.memCnegOne_left
    (fun _ ht ↦ hMK.laplaceConv_comm_eq ht) hs hU h0
/-- **Iterated 1D du Bois-Reymond polynomial characterization on $(0, s)$**: if
$F \in L^1_{\mathrm{loc}}(0, s)$ satisfies $\partial_t^r F = 0$ in
$\mathcal{D}'((0, s), \mathbb{R})$, then $F = \mathrm{initPoly}\ r\ c$ a.e. on $(0, s)$ for some
coefficient sequence $c : \mathbb{N} \to \mathbb{R}$. -/
theorem ae_eq_initPoly_of_iteratedLineDerivOp_ofFun_eq_zero (r : ℕ) {F : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hF : LocallyIntegrableOn F (Ioo 0 s) volume)
    (hd : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
      (Distribution.ofFun (openIoo 0 s) F volume ⊤) = 0) :
    ∃ c : ℕ → ℝ, F =ᵐ[volume.restrict (Ioo 0 s)] initPoly r c := by
  induction r generalizing F with
  | zero =>
    rw [Function.iterate_zero_apply] at hd
    exact ⟨fun _ ↦ 0, (Distribution.ofFun_injective hF (locallyIntegrableOn_const 0) (by
      rw [hd, show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, Distribution.ofFun_zero])).trans
      (EventuallyEq.of_eq (funext fun t ↦ (initPoly_zero _ t).symm))⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at hd
    obtain ⟨a, ha, _⟩ := Distribution.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero
      ((fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s) F volume ⊤))
      volume (isConnected_Ioo hs) fun v ↦ by
        rw [show v = v • (1 : ℝ) by simp, Distribution.lineDerivOp_eq_lineDerivCLM,
          Distribution.lineDerivCLM_smul, smul_apply, ← Distribution.lineDerivOp_eq_lineDerivCLM,
          hd, smul_zero]
    let G : ℝ → ℝ := fun t ↦ a * shiftedPowerKernel r 0 t
    have hG_loc : LocallyIntegrableOn G (openIoo 0 s) volume :=
      (locallyIntegrable_shiftedPowerKernel r 0).locallyIntegrableOn _ |>.smul a
    have hG_deriv : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s) G volume ⊤) =
          Distribution.ofFun (openIoo 0 s) (fun _ ↦ a) volume ⊤ := by
      have h1 : shiftedPowerKernel 0 0 =ᵐ[volume.restrict (openIoo 0 s)] fun _ ↦ (1 : ℝ) :=
        (ae_restrict_mem isOpen_Ioo.measurableSet).mono fun _ ht ↦ by
          rw [shiftedPowerKernel_zero, indicator_of_mem (mem_Ioi.mpr ht.1)]
      rw [show Distribution.ofFun (openIoo 0 s) G volume ⊤ =
          a • Distribution.ofFun (openIoo 0 s) (shiftedPowerKernel r 0) volume ⊤ from
          Distribution.ofFun_smul a, iterate_lineDerivOp_smul,
        iteratedLineDerivOp_ofFun_shiftedPowerKernel_self, Distribution.ofFun_congr_ae h1,
        ← Distribution.ofFun_smul a]
      congr 1; ext _; simp
    obtain ⟨c', hc'⟩ := ih (hF.sub hG_loc) (by
      rw [ofFun_sub_eq_ord hF hG_loc, iterate_lineDerivOp_sub, ha, hG_deriv, sub_self])
    let c : ℕ → ℝ := fun j ↦ if j < r then c' j else a
    refine ⟨c, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hc'] with t ht hFt
    have hsum : (∑ j ∈ Finset.range r, c j * powerKernel ((j + 1 : ℕ) : ℝ) t) =
        initPoly r c' t := by
      rw [initPoly_def]; exact Finset.sum_congr rfl fun j hj ↦ by simp [c, Finset.mem_range.mp hj]
    have hinit_eq : initPoly (r + 1) c t = initPoly r c' t + G t := by
      rw [initPoly_def, Finset.sum_range_succ, hsum, show c r = a by simp [c],
        show G t = a * powerKernel ((r + 1 : ℕ) : ℝ) t by
          dsimp [G]; rw [shiftedPowerKernel_def, indicator_of_mem (mem_Ioi.mpr ht.1), sub_zero,
            powerKernel_nat_succ r ht.1]]
    rw [Pi.sub_apply] at hFt; linarith
/-- **Iterated 1D du Bois-Reymond uniqueness on $(0, s)$ with vanishing boundary rate at $0^+$**:
if $r \ge 1$, $F \in L^1_{\mathrm{loc}}(0, s)$ satisfies $\partial_t^r F = 0$ in
$\mathcal{D}'((0, s), \mathbb{R})$, and $F(t) / t^{r - 1} \to 0$ as $t \to 0^+$, then $F = 0$
a.e. on $(0, s)$. -/
theorem ae_eq_zero_of_iteratedLineDerivOp_ofFun_eq_zero {r : ℕ} (hr : 1 ≤ r) {F : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hF : LocallyIntegrableOn F (Ioo 0 s) volume)
    (hd : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
      (Distribution.ofFun (openIoo 0 s) F volume ⊤) = 0)
    (h0 : Tendsto (fun t ↦ F t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0)) :
    F =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
  obtain ⟨c, hc⟩ := ae_eq_initPoly_of_iteratedLineDerivOp_ofFun_eq_zero r hs hF hd
  have hcz : ∀ j < r, c j = 0 := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjr
      have hinit_tend : Tendsto (fun t ↦ initPoly r c t / t ^ j) (𝓝[>] 0)
          (𝓝 (c j / (j.factorial : ℝ))) := by
        let g : ℝ → ℝ := fun t ↦ c j / (j.factorial : ℝ) +
          ∑ i ∈ Finset.Ico (j + 1) r, (c i / (i.factorial : ℝ)) * t ^ (i - j)
        have hg_cont : Continuous g := continuousOn_univ.mp (continuousOn_const.add
          (continuousOn_sum_finset_ord _ fun _ _ ↦ continuousOn_const.mul (continuousOn_id.pow _)))
        have hg0 : g 0 = c j / (j.factorial : ℝ) := by
          simp only [g, add_eq_left]; exact Finset.sum_eq_zero fun i hi ↦ by
            rw [zero_pow (by have := (Finset.mem_Ico.mp hi).1; omega : i - j ≠ 0), mul_zero]
        rw [← hg0]; refine (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht; have htj : t ^ j ≠ 0 := pow_ne_zero j ht_pos.ne'
        have hlow : (∑ i ∈ Finset.range (j + 1), c i * powerKernel ((i + 1 : ℕ) : ℝ) t) =
            c j * (t ^ j / (j.factorial : ℝ)) := by
          rw [Finset.sum_range_succ, powerKernel_nat_succ j ht_pos, Finset.sum_eq_zero fun i hi ↦
            by rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).trans hjr), zero_mul],
            zero_add]
        have hhi : (∑ i ∈ Finset.Ico (j + 1) r, c i * powerKernel ((i + 1 : ℕ) : ℝ) t) / t ^ j =
            ∑ i ∈ Finset.Ico (j + 1) r, (c i / (i.factorial : ℝ)) * t ^ (i - j) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hji : j ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
          rw [powerKernel_nat_succ i ht_pos,
            show t ^ i = t ^ (i - j) * t ^ j by rw [← pow_add, Nat.sub_add_cancel hji]]
          field_simp [htj]
        dsimp only [g]; rw [initPoly_def, ← Finset.sum_range_add_sum_Ico
          (fun i ↦ c i * powerKernel ((i + 1 : ℕ) : ℝ) t) (by omega : j + 1 ≤ r), add_div,
          hlow, hhi, show c j * (t ^ j / (j.factorial : ℝ)) / t ^ j = c j / (j.factorial : ℝ) by
            field_simp [htj]]
      have hF_tend : Tendsto (fun t ↦ F t / t ^ j) (𝓝[>] 0) (𝓝 0) := by
        have hmul := (((continuous_pow (r - 1 - j)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds).mul h0; rw [mul_zero] at hmul
        refine hmul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        rw [show t ^ (r - 1) = t ^ (r - 1 - j) * t ^ j by
          rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ r - 1)]]
        field_simp [pow_ne_zero j ht_pos.ne', pow_ne_zero (r - 1) ht_pos.ne']
      by_contra hcj
      have hg_tend : Tendsto (fun t ↦ F t / t ^ j - initPoly r c t / t ^ j)
          (𝓝[>] 0) (𝓝 (-(c j / (j.factorial : ℝ)))) := by simpa using hF_tend.sub hinit_tend
      obtain ⟨δ, hδ, hclose⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hg_tend) _ (abs_pos.mpr
        (neg_ne_zero.mpr (div_ne_zero hcj (Nat.cast_ne_zero.mpr j.factorial_ne_zero))))
      have hne := ae_restrict_Ioo_neBot_ord (lt_min hs hδ)
      obtain ⟨t, ht_mem, hFt⟩ := (ae_restrict_mem measurableSet_Ioo |>.and
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (min_le_left s δ)) hc)).exists
      have h1 := hclose ht_mem.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_mem.1]
        exact ht_mem.2.trans_le (min_le_right s δ))
      rw [hFt, sub_self, Real.dist_eq, zero_sub, abs_neg] at h1; exact lt_irrefl _ h1
  refine hc.trans (EventuallyEq.of_eq (funext fun t ↦ ?_))
  rw [initPoly_def]
  exact Finset.sum_eq_zero fun j hj ↦ by rw [hcz j (Finset.mem_range.mp hj), zero_mul]
/-- Any function vanishing on $(0, \delta)$ for some $\delta > 0$ satisfies
$F(t) / t^k \to 0$ as $t \to 0^+$ for every $k \in \mathbb{N}$. -/
theorem tendsto_div_pow_zero_of_eqOn_zero {F : ℝ → ℝ} {δ : ℝ} (k : ℕ)
    (hδ : 0 < δ) (hF : EqOn F 0 (Ioo 0 δ)) : Tendsto (fun t ↦ F t / t ^ k) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht; rw [hF ht, Pi.zero_apply, zero_div]
private lemma integrableOn_shifted_luchko {M K : ℝ → ℝ} {a : ℝ}
    (hM : MemCnegOne M) (hK : MemCnegOne K) (ha : 0 ≤ a) (t : ℝ) :
    IntegrableOn (fun τ ↦ K (t - τ) * (if a < τ then M (τ - a) else 0)) (Ioo 0 t) := by
  rcases le_or_gt t a with hta | hat
  · exact integrableOn_zero.congr_fun (fun _ hτ ↦ by simp [not_lt.mpr (hτ.2.le.trans hta)])
      measurableSet_Ioo
  · have hsub : 0 < t - a := sub_pos.mpr hat
    have hcomp := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsub.le).mpr
      (hK.integrableOn_laplaceConv hM hsub)).comp_sub_right a
    rw [zero_add, sub_add_cancel] at hcomp
    have hind : IntegrableOn ((Ioo a t).indicator fun τ ↦ K (t - τ) * M (τ - a)) (Ioo 0 t) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ha)]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
        (hcomp.congr fun τ _ ↦ by simp only [sub_sub_sub_cancel_right])
    exact hind.congr_fun (fun τ hτ ↦ by by_cases h : a < τ <;> simp [indicator, h, hτ.2])
      measurableSet_Ioo
private lemma laplaceConv_shifted_luchko_aux {n : ℕ} {A B : ℝ → ℝ} {a : ℝ}
    (hn : 1 ≤ n) (hAB : ∀ u > 0, laplaceConv A B u = powerKernel (n : ℝ) u)
    (ha : 0 ≤ a) (t : ℝ) :
    laplaceConv A (fun τ ↦ if a < τ then B (τ - a) else 0) t =
      shiftedPowerKernel (n - 1) a t := by
  rcases le_or_gt t a with hta | hat
  · rw [shiftedPowerKernel_def, indicator_of_notMem (not_lt.mpr hta), laplaceConv_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦ by simp [not_lt.mpr (hτ.2.le.trans hta)]
  · rw [shiftedPowerKernel_def, indicator_of_mem (show t ∈ Ioi a from hat), laplaceConv_def,
      setIntegral_congr_fun measurableSet_Ioo
        (g := (Ioo a t).indicator fun τ ↦ A (t - τ) * B (τ - a))
        (fun τ hτ ↦ by by_cases h : a < τ <;> simp [indicator, h, hτ.2]),
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_left ha),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat.le]
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u ↦ A ((t - a) - u) * B u) a (a := a) (b := t)
    simp only [sub_self, sub_sub_sub_cancel_right] at hcomp
    have hpow := powerKernel_nat_succ (n - 1) (sub_pos.mpr hat); rw [Nat.sub_add_cancel hn] at hpow
    rw [hcomp, ← laplaceConv_eq_intervalIntegral (sub_pos.mpr hat).le,
      hAB (t - a) (sub_pos.mpr hat), hpow]
/-- Convolution of $K$ with $\tau \mapsto \mathbf{1}_{(a, \infty)}(\tau)\,M(\tau - a)$ ($a \ge 0$)
for a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$ equals $\Phi_{n - 1, a}(t)$. -/
theorem laplaceConv_shifted_luchko {n : ℕ} {M K : ℝ → ℝ} {a : ℝ}
    (hMK : IsLuchkoPair n M K) (ha : 0 ≤ a) (t : ℝ) :
    laplaceConv K (fun τ ↦ if a < τ then M (τ - a) else 0) t =
      shiftedPowerKernel (n - 1) a t :=
  laplaceConv_shifted_luchko_aux hMK.one_le (fun _ hu ↦ hMK.laplaceConv_comm_eq hu) ha t
/-- Symmetric convolution of $M$ with $\tau \mapsto \mathbf{1}_{(a, \infty)}(\tau)\,K(\tau - a)$
($a \ge 0$) for a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$ equals $\Phi_{n - 1, a}(t)$. -/
theorem laplaceConv_shifted_luchko_symm {n : ℕ} {M K : ℝ → ℝ} {a : ℝ}
    (hMK : IsLuchkoPair n M K) (ha : 0 ≤ a) (t : ℝ) :
    laplaceConv M (fun τ ↦ if a < τ then K (τ - a) else 0) t =
      shiftedPowerKernel (n - 1) a t :=
  laplaceConv_shifted_luchko_aux hMK.one_le (fun _ hu ↦ hMK.laplaceConv_eq hu) ha t
private lemma laplaceConv_causalKickedPrimitive_luchko_aux {r : ℕ} {A B X : ℝ → ℝ}
    {s T lam eps t : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ} (hA : MemCnegOne A) (hB : MemCnegOne B)
    (hshift : ∀ {a : ℝ}, 0 ≤ a → ∀ u : ℝ,
      laplaceConv A (fun τ ↦ if a < τ then B (τ - a) else 0) u = shiftedPowerKernel (r - 1) a u)
    (hT : 0 < T) (hepsT : eps < T) (hsm1 : s ≤ kickTime T eps (m + 1)) (ht : t ∈ Ioo 0 s) :
    laplaceConv A (causalKickedPrimitive T lam G B X eps) t = ∑ j ∈ Finset.Icc 1 m,
      (lam * T * G (kickTime T eps j) (X (kickTime T eps j))) *
        shiftedPowerKernel (r - 1) (kickTime T eps j) t := by
  have hcongr : EqOn (fun τ ↦ A (t - τ) * causalKickedPrimitive T lam G B X eps τ)
      (fun τ ↦ ∑ j ∈ Finset.Icc 1 m, (lam * T * G (kickTime T eps j) (X (kickTime T eps j))) *
        (A (t - τ) * (if kickTime T eps j < τ then B (τ - kickTime T eps j) else 0)))
      (Ioo 0 t) := fun τ hτ ↦ by
    dsimp only; rw [causalKickedPrimitive_eq_sum_Icc hT ((hτ.2.trans ht.2).le.trans hsm1),
      ← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [laplaceConv_def, setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_finsetSum (Finset.Icc 1 m) fun j hj ↦ by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      exact (integrableOn_shifted_luchko hB hA (by rw [kickTime_def]; nlinarith) t).const_mul _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  rw [integral_const_mul, ← laplaceConv_def, hshift (by rw [kickTime_def]; nlinarith) t]
private lemma iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_ae {r : ℕ} {F X : ℝ → ℝ}
    {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ} (hr : 1 ≤ r) (hT : 0 < T) (heps0 : 0 < eps)
    (hsm1 : s ≤ kickTime T eps (m + 1))
    (hae : F =ᵐ[volume.restrict (openIoo 0 s)] fun t ↦ ∑ j ∈ Finset.Icc 1 m,
      (lam * T * G (kickTime T eps j) (X (kickTime T eps j))) *
        shiftedPowerKernel (r - 1) (kickTime T eps j) t) :
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s) F volume ⊤) =
      kickedImpulseDist s T lam G X eps := by
  rw [Distribution.ofFun_congr_ae hae, (ofFun_finset_sum_smul_luchko (Finset.Icc 1 m) _ _
      fun _ _ ↦ (locallyIntegrable_shiftedPowerKernel (r - 1) _).locallyIntegrableOn _).2,
    iterate_lineDerivOp_sum_smul, kickedImpulseDist_eq_sum hT heps0 hsm1]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [iteratedLineDerivOp_ofFun_shiftedPowerKernel hr]
/-- **Unconditional $r$-th order distributional solvability for `causalKickedPrimitive`**
(right-kernel form) for $(M, K) \in \mathcal{L}_{r, 0}$ on $(0, s)$. -/
theorem iteratedLineDerivOp_ofFun_laplaceConv_causalKickedPrimitive
    {r : ℕ} {M K X : ℝ → ℝ} {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ}
    (hMK : IsLuchkoPair r M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T)
    (hsm1 : s ≤ kickTime T eps (m + 1)) :
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r] (Distribution.ofFun (openIoo 0 s)
        (laplaceConv K (causalKickedPrimitive T lam G M X eps)) volume ⊤) =
      kickedImpulseDist s T lam G X eps :=
  iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_ae hMK.one_le hT heps0 hsm1
    ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun _ ht ↦
      laplaceConv_causalKickedPrimitive_luchko_aux hMK.memCnegOne_right hMK.memCnegOne_left
        (fun ha u ↦ laplaceConv_shifted_luchko hMK ha u) hT hepsT hsm1 ht)
/-- **Unconditional $r$-th order distributional solvability for `causalKickedPrimitive`**
(symmetric form) for $(M, K) \in \mathcal{L}_{r, 0}$ on $(0, s)$. -/
theorem iteratedLineDerivOp_ofFun_laplaceConv_causalKickedPrimitive_symm
    {r : ℕ} {M K X : ℝ → ℝ} {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ}
    (hMK : IsLuchkoPair r M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T)
    (hsm1 : s ≤ kickTime T eps (m + 1)) :
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r] (Distribution.ofFun (openIoo 0 s)
        (laplaceConv M (causalKickedPrimitive T lam G K X eps)) volume ⊤) =
      kickedImpulseDist s T lam G X eps :=
  iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_ae hMK.one_le hT heps0 hsm1
    ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun _ ht ↦
      laplaceConv_causalKickedPrimitive_luchko_aux hMK.memCnegOne_left hMK.memCnegOne_right
        (fun ha u ↦ laplaceConv_shifted_luchko_symm hMK ha u) hT hepsT hsm1 ht)
/-- **Unconditional $r$-th order distributional solvability for `causalKickedPrimitive`** with
power-law kernel $h_r$ ($r \ge 1$) on $(0, s)$. -/
theorem iteratedLineDerivOp_ofFun_causalKickedPrimitive_powerKernel
    {r : ℕ} (hr : 1 ≤ r) {X : ℝ → ℝ} {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ}
    (hT : 0 < T) (heps0 : 0 < eps) (hsm1 : s ≤ kickTime T eps (m + 1)) :
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r] (Distribution.ofFun (openIoo 0 s)
        (causalKickedPrimitive T lam G (powerKernel (r : ℝ)) X eps) volume ⊤) =
      kickedImpulseDist s T lam G X eps := by
  refine iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_ae hr hT heps0 hsm1 ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
  rw [causalKickedPrimitive_eq_sum_Icc hT (ht.2.le.trans hsm1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [shiftedPowerKernel_def]
  by_cases hj : kickTime T eps j < t
  · have hpow := powerKernel_nat_succ (r - 1) (sub_pos.mpr hj)
    rw [show ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) by exact_mod_cast Nat.sub_add_cancel hr] at hpow
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hj hc, indicator_of_mem (mem_Ioi.mpr hj), hpow]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj, indicator_of_notMem hj, mul_zero, mul_zero]
private lemma eqOn_zero_causalKickedPrimitive_Ioo {T lam eps : ℝ} {G : ℝ → ℝ → ℝ}
    {W X : ℝ → ℝ} (hT : 0 < T) :
    EqOn (causalKickedPrimitive T lam G W X eps) 0 (Ioo 0 (T - eps)) := fun _ ht ↦ by
  rw [causalKickedPrimitive_eq_sum_Icc (n := 0) hT
    (by rw [kickTime_def, zero_add, Nat.cast_one, one_mul]; exact ht.2.le)]; simp
private lemma eqOn_zero_laplaceConv_causalKickedPrimitive_Ioo {T lam eps : ℝ} {G : ℝ → ℝ → ℝ}
    {A W X : ℝ → ℝ} (hT : 0 < T) :
    EqOn (laplaceConv A (causalKickedPrimitive T lam G W X eps)) 0 (Ioo 0 (T - eps)) :=
  fun _ ht ↦ by rw [laplaceConv_congr ((eqOn_zero_causalKickedPrimitive_Ioo hT).mono
    (Ioo_subset_Ioo_right ht.2.le)), laplaceConv_zero_right]; rfl
private lemma continuousOn_causalKickedPrimitive_on_ord {T lam eps : ℝ} {G : ℝ → ℝ → ℝ}
    {W X : ℝ → ℝ} {m : ℕ} (S : Set ℝ) (hW : MemCnegOne W) (hT : 0 < T)
    (hS : ∀ t ∈ S, kickTime T eps m < t ∧ t ≤ kickTime T eps (m + 1)) :
    ContinuousOn (causalKickedPrimitive T lam G W X eps) S := by
  have hcont : ContinuousOn (kickedKernelSum T lam G W X eps m) S := by
    rw [show kickedKernelSum T lam G W X eps m = fun t ↦ lam * T * ∑ k ∈ Finset.Icc 1 m,
      W (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k))
      from funext (kickedKernelSum_def T lam G W X eps m)]
    exact continuousOn_const.mul (continuousOn_sum_finset_ord (Finset.Icc 1 m) fun k hk ↦
      (hW.continuousOn_Ioi.comp (continuousOn_id.sub continuousOn_const)
        fun t ht ↦ sub_kickTime_pos_of_lt hT (hS t ht).1 hk).mul continuousOn_const)
  exact hcont.congr fun t ht ↦ causalKickedPrimitive_eq_kickedKernelSum hT (hS t ht).1 (hS t ht).2
private lemma ae_sub_causalKickedPrimitive_eq_zero_aux {r : ℕ} {A B Z X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} (hr : 1 ≤ r) (hA : MemCnegOne A) (hB : MemCnegOne B)
    (hinv : ∀ U, IntegrableOn U (Ioo 0 s) →
      laplaceConv A U =ᵐ[volume.restrict (Ioo 0 s)] 0 → U =ᵐ[volume.restrict (Ioo 0 s)] 0)
    (hsolv : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r] (Distribution.ofFun (openIoo 0 s)
        (laplaceConv A (causalKickedPrimitive T lam G B X eps)) volume ⊤) =
      kickedImpulseDist s T lam G X eps)
    (hT : 0 < T) (hepsT : eps < T) (hs0 : 0 < s) (hZ_int : IntegrableOn Z (Ioo 0 s))
    (hZ_zero : Tendsto (fun t ↦ laplaceConv A Z t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0))
    (heq : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s) (laplaceConv A Z) volume ⊤) =
      kickedImpulseDist s T lam G X eps) :
    Z - causalKickedPrimitive T lam G B X eps =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
  let P := causalKickedPrimitive T lam G B X eps
  have hA_int := hA.integrableOn_Ioo hs0.le
  have hP_int := integrableOn_causalKickedPrimitive_Ioo hB hT hepsT (s := s) (lam := lam)
    (G := G) (X := X)
  have hF1_loc := (IntegrableOn.laplaceConv_Ioo hA_int hZ_int).locallyIntegrableOn
  have hF2_loc := (IntegrableOn.laplaceConv_Ioo hA_int hP_int).locallyIntegrableOn
  have hF_deriv : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
      (Distribution.ofFun (openIoo 0 s) (laplaceConv A Z - laplaceConv A P) volume ⊤) = 0 := by
    rw [ofFun_sub_eq_ord hF1_loc hF2_loc, iterate_lineDerivOp_sub, heq, hsolv, sub_self]
  have hF_zero : Tendsto (fun t ↦ (laplaceConv A Z - laplaceConv A P) t / t ^ (r - 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.sub_apply, sub_div, sub_zero] using hZ_zero.sub
      (tendsto_div_pow_zero_of_eqOn_zero (r - 1) (sub_pos.mpr hepsT)
        (eqOn_zero_laplaceConv_causalKickedPrimitive_Ioo
          (A := A) (W := B) (X := X) (lam := lam) (G := G) hT))
  exact hinv (Z - P) (hZ_int.sub hP_int) ((laplaceConv_sub_ae_Ioo hA_int hZ_int hP_int).trans
    (ae_eq_zero_of_iteratedLineDerivOp_ofFun_eq_zero hr hs0 (hF1_loc.sub hF2_loc)
      hF_deriv hF_zero))
private lemma ae_sub_causalKickedPrimitive_eq_zero_luchko {r : ℕ} {M K Z X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ} (hMK : IsLuchkoPair r M K) (hT : 0 < T)
    (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s) (hsm1 : s ≤ kickTime T eps (m + 1))
    (hZ_int : IntegrableOn Z (Ioo 0 s))
    (hZ_zero : Tendsto (fun t ↦ laplaceConv K Z t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0))
    (heq : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s) (laplaceConv K Z) volume ⊤) =
      kickedImpulseDist s T lam G X eps) :
    Z - causalKickedPrimitive T lam G M X eps =ᵐ[volume.restrict (Ioo 0 s)] 0 :=
  ae_sub_causalKickedPrimitive_eq_zero_aux hMK.one_le hMK.memCnegOne_right hMK.memCnegOne_left
    (fun _ ↦ hMK.ae_eq_zero_of_laplaceConv_ae_eq_zero hs0)
    (iteratedLineDerivOp_ofFun_laplaceConv_causalKickedPrimitive hMK hT heps0 hepsT hsm1)
    hT hepsT hs0 hZ_int hZ_zero heq
private lemma ae_sub_causalKickedPrimitive_eq_zero_luchko_symm {r : ℕ} {M K Y X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ} (hMK : IsLuchkoPair r M K) (hT : 0 < T)
    (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s) (hsm1 : s ≤ kickTime T eps (m + 1))
    (hY_int : IntegrableOn Y (Ioo 0 s))
    (hY_zero : Tendsto (fun t ↦ laplaceConv M Y t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0))
    (heq : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s) (laplaceConv M Y) volume ⊤) =
      kickedImpulseDist s T lam G X eps) :
    Y - causalKickedPrimitive T lam G K X eps =ᵐ[volume.restrict (Ioo 0 s)] 0 :=
  ae_sub_causalKickedPrimitive_eq_zero_aux hMK.one_le hMK.memCnegOne_left hMK.memCnegOne_right
    (fun _ ↦ hMK.ae_eq_zero_of_laplaceConv_left_ae_eq_zero hs0)
    (iteratedLineDerivOp_ofFun_laplaceConv_causalKickedPrimitive_symm hMK hT heps0 hepsT hsm1)
    hT hepsT hs0 hY_int hY_zero heq
private lemma ae_sub_causalKickedPrimitive_eq_zero_powerKernel {r : ℕ} (hr : 1 ≤ r)
    {Z X : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ} (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hs0 : 0 < s) (hsm1 : s ≤ kickTime T eps (m + 1))
    (hZ_int : IntegrableOn Z (Ioo 0 s))
    (hZ_zero : Tendsto (fun t ↦ Z t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0))
    (heq : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s) Z volume ⊤) = kickedImpulseDist s T lam G X eps) :
    Z - causalKickedPrimitive T lam G (powerKernel (r : ℝ)) X eps
      =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
  let P := causalKickedPrimitive T lam G (powerKernel (r : ℝ)) X eps
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hZ_loc := hZ_int.locallyIntegrableOn
  have hP_loc := (integrableOn_causalKickedPrimitive_Ioo (memCnegOne_powerKernel hr_pos) hT hepsT
    (s := s) (lam := lam) (G := G) (X := X)).locallyIntegrableOn
  have hF_deriv : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
      (Distribution.ofFun (openIoo 0 s) (Z - P) volume ⊤) = 0 := by
    rw [ofFun_sub_eq_ord hZ_loc hP_loc, iterate_lineDerivOp_sub, heq,
      iteratedLineDerivOp_ofFun_causalKickedPrimitive_powerKernel hr hT heps0 hsm1, sub_self]
  have hF_zero : Tendsto (fun t ↦ (Z - P) t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.sub_apply, sub_div, sub_zero] using hZ_zero.sub
      (tendsto_div_pow_zero_of_eqOn_zero (r - 1) (sub_pos.mpr hepsT)
        (eqOn_zero_causalKickedPrimitive_Ioo (lam := lam) (G := G)
          (W := powerKernel (r : ℝ)) (X := X) hT))
  exact ae_eq_zero_of_iteratedLineDerivOp_ofFun_eq_zero hr hs0 (hZ_loc.sub hP_loc) hF_deriv hF_zero
/-- For $(M, K) \in \mathcal{L}_{n, 0}$, convolving $K$ with `causalKickedTrajectory 0 T lam G M
eps` on $t \in (0, s)$ ($s \le (m + 1) T - \epsilon$) yields a spline sum over $1 \le j \le m$. -/
theorem laplaceConv_causalKickedTrajectory_luchko {n : ℕ} {M K : ℝ → ℝ}
    {s T lam eps t : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ} (hMK : IsLuchkoPair n M K) (hT : 0 < T)
    (hepsT : eps < T) (hsm1 : s ≤ ((m + 1 : ℕ) : ℝ) * T - eps) (ht : t ∈ Ioo 0 s) :
    let X := causalKickedTrajectory 0 T lam G M eps
    laplaceConv K X t = ∑ j ∈ Finset.Icc 1 m,
      (lam * T * G (kickTime T eps j) (X (kickTime T eps j))) *
        shiftedPowerKernel (n - 1) (kickTime T eps j) t := by
  intro X
  have hcongr : EqOn X (fun τ ↦ ∑ j ∈ Finset.Icc 1 m,
      (lam * T * G (kickTime T eps j) (X (kickTime T eps j))) *
        (if kickTime T eps j < τ then M (τ - kickTime T eps j) else 0)) (Ioo 0 t) := fun τ hτ ↦ by
    dsimp only [X]; rw [causalKickedTrajectory_eq_sum_Icc hT ((hτ.2.trans ht.2).le.trans hsm1),
      zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hj).1]; split_ifs <;> ring
  rw [laplaceConv_congr hcongr, laplaceConv_def]
  simp_rw [Finset.mul_sum]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        mul_left_comm _ _ _),
    integral_finsetSum (Finset.Icc 1 m) fun j hj ↦ by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      exact (integrableOn_shifted_luchko hMK.memCnegOne_left hMK.memCnegOne_right
        (by rw [kickTime_def]; nlinarith) t).const_mul _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  rw [integral_const_mul, ← laplaceConv_def,
    laplaceConv_shifted_luchko hMK (by rw [kickTime_def]; nlinarith) t]
/-- **Unconditional $n$-th order distributional solvability of the kicked fractional equation** on
$(0, s)$ for $(M, K) \in \mathcal{L}_{n, 0}$, $s \le (m + 1) T - \epsilon$, and
$X = \mathrm{causalKickedTrajectory}\ 0\ T\ \lambda\ \mathcal{G}\ M\ \epsilon$. -/
theorem iteratedLineDerivOp_ofFun_laplaceConv_causalKickedTrajectory
    {n : ℕ} {M K : ℝ → ℝ} {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ}
    (hMK : IsLuchkoPair n M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T)
    (hsm1 : s ≤ ((m + 1 : ℕ) : ℝ) * T - eps) :
    let X := causalKickedTrajectory 0 T lam G M eps
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
        (Distribution.ofFun (openIoo 0 s) (laplaceConv K X) volume ⊤) =
      kickedImpulseDist s T lam G X eps :=
  iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_ae hMK.one_le hT heps0 hsm1
    ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun _ ht ↦
      laplaceConv_causalKickedTrajectory_luchko hMK hT hepsT hsm1 ht)
/-- Second-order specialization of `iteratedLineDerivOp_ofFun_laplaceConv_causalKickedTrajectory`
for $(M, K) \in \mathcal{L}_{2, 0}$ in $\mathcal{D}'((0, s), \mathbb{R})$. -/
theorem lineDerivOp_two_ofFun_laplaceConv_causalKickedTrajectory
    {M K : ℝ → ℝ} {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ}
    (hMK : IsLuchkoPair 2 M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T)
    (hsm1 : s ≤ ((m + 1 : ℕ) : ℝ) * T - eps) :
    let X := causalKickedTrajectory 0 T lam G M eps
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s) (laplaceConv K X) volume ⊤)) =
      kickedImpulseDist s T lam G X eps := by
  simpa only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply] using
    iteratedLineDerivOp_ofFun_laplaceConv_causalKickedTrajectory hMK hT heps0 hepsT hsm1

/-! ### Kicked General Fractional Integral Equations of Arbitrary Order (Theorem 10) -/
/-- Continuous-time solution formula for the kicked general fractional integral equation of order
$r = n - k$ on the interval $m T - \epsilon < t < (m + 1) T - \epsilon$:
$$\lambda\,T \sum_{j=1}^m K^{(r)}(t - (j T - \epsilon))\,
  \mathcal{G}(j T - \epsilon, X(j T - \epsilon)).$$ -/
noncomputable def kickedGFISolutionOrd (r : ℕ) (T lam : ℝ) (G : ℝ → ℝ → ℝ) (K X : ℝ → ℝ)
    (eps : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  kickedKernelSum T lam G (iteratedDeriv r K) X eps m t
/-- Definitional unfolding of `kickedGFISolutionOrd`. -/
lemma kickedGFISolutionOrd_def (r : ℕ) (T lam : ℝ) (G : ℝ → ℝ → ℝ) (K X : ℝ → ℝ)
    (eps : ℝ) (m : ℕ) (t : ℝ) :
    kickedGFISolutionOrd r T lam G K X eps m t = lam * T * ∑ j ∈ Finset.Icc 1 m,
      iteratedDeriv r K (t - kickTime T eps j) * G (kickTime T eps j) (X (kickTime T eps j)) := by
  rw [kickedGFISolutionOrd, kickedKernelSum_def]
/-- Before the first kick ($m = 0$), `kickedGFISolutionOrd` vanishes identically. -/
@[simp, grind =] theorem kickedGFISolutionOrd_zero (r : ℕ) (T lam : ℝ) (G : ℝ → ℝ → ℝ)
    (K X : ℝ → ℝ) (eps t : ℝ) : kickedGFISolutionOrd r T lam G K X eps 0 t = 0 := by
  simp [kickedGFISolutionOrd_def]
/-- At order $r = 1$, `kickedGFISolutionOrd 1` coincides with `kickedGFISolution`. -/
@[simp, grind =] theorem kickedGFISolutionOrd_one (T lam : ℝ) (G : ℝ → ℝ → ℝ)
    (K X : ℝ → ℝ) (eps : ℝ) (m : ℕ) (t : ℝ) :
    kickedGFISolutionOrd 1 T lam G K X eps m t = kickedGFISolution T lam G K X eps m t := by
  rw [kickedGFISolutionOrd_def, kickedGFISolution_def, iteratedDeriv_one]
private lemma contDiffAt_kickedKernelSum {r : ℕ} {s T lam eps : ℝ} {K X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {m : ℕ} (hT : 0 < T) (hsm : kickTime T eps m < s)
    (hK : ∀ u > 0, ContDiffAt ℝ r K u) : ContDiffAt ℝ r (kickedKernelSum T lam G K X eps m) s := by
  rw [show kickedKernelSum T lam G K X eps m = fun t ↦ (lam * T) * ∑ j ∈ Finset.Icc 1 m,
    K (t - kickTime T eps j) * G (kickTime T eps j) (X (kickTime T eps j))
    from funext (kickedKernelSum_def T lam G K X eps m)]
  exact contDiffAt_const.mul (ContDiffAt.sum fun j hj ↦
    ((hK _ (sub_kickTime_pos_of_lt hT hsm hj)).comp s
      ((contDiffAt_id (𝕜 := ℝ)).sub contDiffAt_const)).mul contDiffAt_const)
/-- If $K$ is $C^r$ on $(0, \infty)$, then for $T > 0$ and $s > m T - \epsilon$, the $r$-th
iterated derivative of `kickedKernelSum T lam G K X eps m` at $s$ equals
`kickedGFISolutionOrd r T lam G K X eps m s`. -/
theorem iteratedDeriv_kickedKernelSum {r : ℕ} {s T lam eps : ℝ} {K X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {m : ℕ} (hT : 0 < T) (hsm : kickTime T eps m < s)
    (hK : ∀ u > 0, ContDiffAt ℝ r K u) :
    iteratedDeriv r (kickedKernelSum T lam G K X eps m) s =
      kickedGFISolutionOrd r T lam G K X eps m s := by
  have hfn : kickedKernelSum T lam G K X eps m = fun t ↦ (lam * T) * ∑ j ∈ Finset.Icc 1 m,
      K (t - kickTime T eps j) * G (kickTime T eps j) (X (kickTime T eps j)) :=
    funext (kickedKernelSum_def T lam G K X eps m)
  have hcd : ∀ j ∈ Finset.Icc 1 m, ContDiffAt ℝ r
      (fun t ↦ K (t - kickTime T eps j) * G (kickTime T eps j) (X (kickTime T eps j))) s :=
    fun j hj ↦ ((hK _ (sub_kickTime_pos_of_lt hT hsm hj)).comp s
      ((contDiffAt_id (𝕜 := ℝ)).sub contDiffAt_const)).mul contDiffAt_const
  rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum hcd, kickedGFISolutionOrd_def]
  exact congrArg (lam * T * ·) (Finset.sum_congr rfl fun j _ ↦ by
    rw [iteratedDeriv_mul_const_field,
      congrFun (iteratedDeriv_comp_sub_const r K (kickTime T eps j)) s])
private lemma kickTime_succ_pos {T eps : ℝ} (hT : 0 < T) (hepsT : eps < T) (m : ℕ) :
    0 < kickTime T eps (m + 1) := by
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  rw [kickTime_def]; nlinarith
private lemma max_zero_kickTime_lt_succ {T eps : ℝ} (hT : 0 < T) (hepsT : eps < T) (m : ℕ) :
    max 0 (kickTime T eps m) < kickTime T eps (m + 1) :=
  max_lt (kickTime_succ_pos hT hepsT m)
    (by rw [kickTime_def, kickTime_def, Nat.cast_add, Nat.cast_one]; linarith)
private lemma eqOn_causalKickedPrimitive_of_luchko_symm {r : ℕ} {M K Y X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {T lam eps : ℝ} {m : ℕ} (hMK : IsLuchkoPair r M K) (hT : 0 < T)
    (heps0 : 0 < eps) (hepsT : eps < T) (hY_int : IntegrableOn Y (Ioo 0 (kickTime T eps (m + 1))))
    (hY_zero : Tendsto (fun t ↦ laplaceConv M Y t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0))
    (hY_cont : ContinuousOn Y (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (heq : (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1))) (laplaceConv M Y) volume ⊤) =
      kickedImpulseDist (kickTime T eps (m + 1)) T lam G X eps) :
    EqOn Y (kickedKernelSum T lam G K X eps m)
      (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))) := by
  let b := kickTime T eps (m + 1); let J := Ioo (max 0 (kickTime T eps m)) b
  have hYW := ae_sub_causalKickedPrimitive_eq_zero_luchko_symm hMK hT heps0 hepsT
    (kickTime_succ_pos hT hepsT m) le_rfl hY_int hY_zero heq
  have heq_J := eqOn_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioo (le_max_left 0 _)
    (max_zero_kickTime_lt_succ hT hepsT m)
    (hY_cont.sub (continuousOn_causalKickedPrimitive_on_ord J hMK.memCnegOne_right hT
      fun _ ht ↦ ⟨(le_max_right 0 _).trans_lt ht.1, ht.2.le⟩)) hYW
  intro t ht; have hsub := heq_J ht; rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hsub
  exact hsub.trans
    (causalKickedPrimitive_eq_kickedKernelSum hT ((le_max_right 0 _).trans_lt ht.1) ht.2.le)
/-- **Continuous-time solution theorem for the kicked GFI equation of arbitrary order $r$**
(Theorem 10, Part 1): from $(M, K) \in \mathcal{L}_{r, 0}$, $\partial_t^r (M * Y) =
\mathrm{kickedImpulseDist}$, and $Y^{(r)}(s) = V(s)$, deduce
$V(s) = \mathrm{kickedGFISolutionOrd}\ r\ T\ \lambda\ \mathcal{G}\ K\ X\ \epsilon\ m\ s$. -/
theorem kickedGFIOrd_eq_solution {r : ℕ} {M K Y V X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {s T lam eps : ℝ} {m : ℕ} (hMK : IsLuchkoPair r M K) (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hs0 : 0 < s) (hsm : kickTime T eps m < s) (hsm1 : s < kickTime T eps (m + 1))
    (hK : ∀ u > 0, ContDiffAt ℝ r K u) (hY_int : IntegrableOn Y (Ioo 0 (kickTime T eps (m + 1))))
    (hY_zero : Tendsto (fun t ↦ laplaceConv M Y t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0))
    (hY_cont : ContinuousOn Y (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hY_deriv : iteratedDeriv r Y s = V s)
    (heq : (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1))) (laplaceConv M Y) volume ⊤) =
      kickedImpulseDist (kickTime T eps (m + 1)) T lam G X eps) :
    V s = kickedGFISolutionOrd r T lam G K X eps m s := by
  have hev : Y =ᶠ[𝓝 s] kickedKernelSum T lam G K X eps m :=
    Filter.Eventually.mono (Ioo_mem_nhds (max_lt hs0 hsm) hsm1)
      (eqOn_causalKickedPrimitive_of_luchko_symm hMK hT heps0 hepsT hY_int hY_zero hY_cont heq)
  rw [← hY_deriv, hev.iteratedDeriv_eq r, iteratedDeriv_kickedKernelSum hT hsm hK]
/-- **Continuous-time solution theorem for the generalized integral momenta $V_k(t)$** via the
$(n - k)$-th order distributional GFI equation with kernel `luchkoKernel (n - k) μ`. -/
theorem kickedGFIOrd_genMomV_eq_solution {n k : ℕ} {μ K Y X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {s T lam eps : ℝ} {m : ℕ} (hk : k < n) (hμK : IsSoninPair μ K) (hT : 0 < T)
    (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s) (hsm : kickTime T eps m < s)
    (hsm1 : s < kickTime T eps (m + 1)) (hK : ∀ u > 0, ContDiffAt ℝ (n - k) K u)
    (hY_int : IntegrableOn Y (Ioo 0 (kickTime T eps (m + 1))))
    (hY_zero : Tendsto (fun t ↦ laplaceConv (luchkoKernel (n - k) μ) Y t / t ^ (n - k - 1))
      (𝓝[>] 0) (𝓝 0))
    (hY_cont : ContinuousOn Y (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hY_deriv : iteratedDeriv (n - k) Y s = genMomV k X s)
    (heq : (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n - k]
        (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1)))
          (laplaceConv (luchkoKernel (n - k) μ) Y) volume ⊤) =
      kickedImpulseDist (kickTime T eps (m + 1)) T lam G X eps) :
    genMomV k X s = kickedGFISolutionOrd (n - k) T lam G K X eps m s :=
  kickedGFIOrd_eq_solution (isLuchkoPair_luchkoKernel (by omega) hμK) hT heps0 hepsT hs0 hsm hsm1
    hK hY_int hY_zero hY_cont hY_deriv heq
/-- **Direct reduction of $V_k$ from the $n$-th order distributional $X$-equation**: from
$\partial_t^n (\mathrm{luchkoKernel}\ n\ \mu * Y) = \mathrm{kickedImpulseDist}$ and
$V_k(s) = Y^{(n - k)}(s)$, deduce $V_k(s) = \mathrm{kickedGFISolutionOrd}$. -/
theorem kickedGFIOrd_genMomV_eq_solution_of_X_eq {n k : ℕ} {μ K Y V_k X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ} (hk : k < n) (hμK : IsSoninPair μ K)
    (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s) (hsm : kickTime T eps m < s)
    (hsm1 : s < kickTime T eps (m + 1)) (hK : ∀ u > 0, ContDiffAt ℝ (n - k) K u)
    (hY_int : IntegrableOn Y (Ioo 0 (kickTime T eps (m + 1))))
    (hY_zero : Tendsto (fun t ↦ laplaceConv (luchkoKernel n μ) Y t / t ^ (n - 1)) (𝓝[>] 0) (𝓝 0))
    (hY_cont : ContinuousOn Y (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hV_k : iteratedDeriv (n - k) Y s = V_k s)
    (heqX : (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
        (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1)))
          (laplaceConv (luchkoKernel n μ) Y) volume ⊤) =
      kickedImpulseDist (kickTime T eps (m + 1)) T lam G X eps) :
    V_k s = kickedGFISolutionOrd (n - k) T lam G K X eps m s := by
  have hev : Y =ᶠ[𝓝 s] kickedKernelSum T lam G K X eps m :=
    Filter.Eventually.mono (Ioo_mem_nhds (max_lt hs0 hsm) hsm1)
      (eqOn_causalKickedPrimitive_of_luchko_symm (isLuchkoPair_luchkoKernel (by omega) hμK)
        hT heps0 hepsT hY_int hY_zero hY_cont heqX)
  rw [← hV_k, hev.iteratedDeriv_eq (n - k), iteratedDeriv_kickedKernelSum hT hsm hK]

/-! ### Kicked Riemann–Liouville and Caputo GFD Equations (Theorems 11 and 12) -/
/-- Continuous-time solution formula combining `initPoly r init` with a $W$-kernel periodic kick
response `kickedKernelSum T lam G W X eps m`. -/
noncomputable def kickedPolyKernelSolution (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W X : ℝ → ℝ) (eps : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  initPoly r init t + kickedKernelSum T lam G W X eps m t
/-- Definitional unfolding of `kickedPolyKernelSolution`. -/
lemma kickedPolyKernelSolution_def (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W X : ℝ → ℝ) (eps : ℝ) (m : ℕ) (t : ℝ) :
    kickedPolyKernelSolution r init T lam G W X eps m t =
      (∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) t) +
        lam * T * ∑ j ∈ Finset.Icc 1 m,
          W (t - kickTime T eps j) * G (kickTime T eps j) (X (kickTime T eps j)) := by
  rw [kickedPolyKernelSolution, initPoly_def, kickedKernelSum_def]
/-- When all initial traces vanish (`init = 0`), `kickedPolyKernelSolution` reduces to
`kickedRLSolution`. -/
@[simp, grind =] theorem kickedPolyKernelSolution_zero_init (r : ℕ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W X : ℝ → ℝ) (eps : ℝ) (m : ℕ) (t : ℝ) :
    kickedPolyKernelSolution r (fun _ ↦ 0) T lam G W X eps m t =
      kickedRLSolution T lam G W X eps m t := by
  simp [kickedPolyKernelSolution_def, kickedRLSolution_def]
private lemma iteratedDeriv_powerKernel_nat {n k : ℕ} (hk : k < n) {u : ℝ} (hu : 0 < u) :
    iteratedDeriv k (powerKernel (n : ℝ)) u = powerKernel ((n - k : ℕ) : ℝ) u := by
  let c : ℕ → ℝ := fun j ↦ if j = n - 1 then 1 else 0
  have hfn : powerKernel (n : ℝ) = initPoly n c := by
    ext t; rw [initPoly_def, Finset.sum_eq_single (n - 1)]
    · simp [c, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    · intro j _ hj; simp [c, hj]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega)))
  rw [hfn, iteratedDeriv_initPoly hk.le c hu, initPoly_def, Finset.sum_eq_single (n - k - 1)]
  · simp [c, show n - k - 1 + k = n - 1 by omega, show n - k - 1 + 1 = n - k by omega]
  · intro j _ hj; simp [c, show j + k ≠ n - 1 by omega]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega)))
private lemma iteratedDeriv_kickedKernelSum_powerKernel {n k : ℕ} {X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {s T lam eps : ℝ} {m : ℕ} (hk : k < n) (hT : 0 < T) (hsm : kickTime T eps m < s) :
    iteratedDeriv k (kickedKernelSum T lam G (powerKernel (n : ℝ)) X eps m) s =
      kickedRLSolution T lam G (powerKernel ((n - k : ℕ) : ℝ)) X eps m s := by
  rw [iteratedDeriv_kickedKernelSum hT hsm (fun _ hu ↦
    ((contDiffOn_powerKernel_Ioi (n : ℝ)).contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by simp)),
    kickedGFISolutionOrd_def, kickedRLSolution_def]
  exact congrArg (lam * T * ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [iteratedDeriv_powerKernel_nat hk (sub_kickTime_pos_of_lt hT hsm hj)])
private lemma eq_kickedPolyKernelSolution_of_ae_sub {r : ℕ} {W Z X : ℝ → ℝ} {init : ℕ → ℝ}
    {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ} (hW : MemCnegOne W) (hT : 0 < T) (hs0 : 0 < s)
    (hsm : kickTime T eps m < s) (hsm1 : s ≤ kickTime T eps (m + 1))
    (hZ_cont : ContinuousOn Z (Ioc (max 0 (kickTime T eps m)) s))
    (hZW_ae : (fun τ ↦ Z τ - initPoly r init τ) - causalKickedPrimitive T lam G W X eps
      =ᵐ[volume.restrict (Ioo 0 s)] 0) :
    Z s = kickedPolyKernelSolution r init T lam G W X eps m s := by
  have hzero := eq_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioc (le_max_left 0 _) (max_lt hs0 hsm)
    (hZ_cont.sub (((contDiffOn_initPoly_Ioi r init).continuousOn.mono fun _
        (ht : _ ∈ Ioc (max 0 (kickTime T eps m)) s) ↦ (le_max_left 0 _).trans_lt ht.1).add
      (continuousOn_causalKickedPrimitive_on_ord _ hW hT
        fun _ ht ↦ ⟨(le_max_right 0 _).trans_lt ht.1, ht.2.trans hsm1⟩)))
    (hZW_ae.mono fun τ hτ ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hτ ⊢; linarith)
  simp only [Pi.sub_apply, Pi.add_apply, sub_eq_zero] at hzero
  rw [hzero, kickedPolyKernelSolution, causalKickedPrimitive_eq_kickedKernelSum hT hsm hsm1]
/-- **Continuous-time solution theorem for the $n$-th order kicked Riemann–Liouville GFD equation**
(Theorem 11, Part 1 for $X$): from $(M, K) \in \mathcal{L}_{n, 0}$,
$\partial_t^n (K * X) = \mathrm{kickedImpulseDist}$, and $t^{-(n - 1)}(K * X)(t) \to 0$, deduce
$X(s) = \mathrm{kickedRLSolution}\ T\ \lambda\ \mathcal{G}\ M\ X\ \epsilon\ m\ s$. -/
theorem kickedRLOrd_eq_solution {n : ℕ} {M K X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {s T lam eps : ℝ} {m : ℕ} (hMK : IsLuchkoPair n M K) (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hs0 : 0 < s) (hsm : kickTime T eps m < s) (hsm1 : s ≤ kickTime T eps (m + 1))
    (hX_int : IntegrableOn X (Ioo 0 s))
    (hX_zero : Tendsto (fun t ↦ laplaceConv K X t / t ^ (n - 1)) (𝓝[>] 0) (𝓝 0))
    (hX_cont : ContinuousOn X (Ioc (max 0 (kickTime T eps m)) s))
    (heq : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
        (Distribution.ofFun (openIoo 0 s) (laplaceConv K X) volume ⊤) =
      kickedImpulseDist s T lam G X eps) :
    X s = kickedRLSolution T lam G M X eps m s := by
  have hzero := eq_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioc (le_max_left 0 _) (max_lt hs0 hsm)
    (hX_cont.sub (continuousOn_causalKickedPrimitive_on_ord (Ioc (max 0 (kickTime T eps m)) s)
      hMK.memCnegOne_left hT fun _ ht ↦ ⟨(le_max_right 0 _).trans_lt ht.1, ht.2.trans hsm1⟩))
    (ae_sub_causalKickedPrimitive_eq_zero_luchko hMK hT heps0 hepsT hs0 hsm1 hX_int hX_zero heq)
  rw [Pi.sub_apply, sub_eq_zero] at hzero
  rw [hzero, causalKickedPrimitive_eq_kickedKernelSum hT hsm hsm1, kickedRLSolution_def,
    kickedKernelSum_def]
/-- **Continuous-time solution theorem for the generalized Riemann–Liouville momentum equation**
(Theorem 11, Part 1 for $P_k$): from $\partial_t^{n - k} P_k = \mathrm{kickedImpulseDist}$ and
$t^{-(n - k - 1)}(P_k(t) - \mathrm{initPoly}\ (n - k)\ \mathrm{initP}\ t) \to 0$, deduce
$P_k(s) = \mathrm{kickedPolyKernelSolution}\ (n - k)\ \mathrm{initP}\ T\ \lambda\ \mathcal{G}\
h_{n - k}\ X\ \epsilon\ m\ s$. -/
theorem kickedRLOrd_momP_eq_solution {n k : ℕ} {initP : ℕ → ℝ} {P_k X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ} (hk : k < n) (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hs0 : 0 < s) (hsm : kickTime T eps m < s) (hsm1 : s ≤ kickTime T eps (m + 1))
    (hPk_int : IntegrableOn P_k (Ioo 0 s))
    (hPk_zero : Tendsto (fun t ↦ (P_k t - initPoly (n - k) initP t) / t ^ (n - k - 1))
      (𝓝[>] 0) (𝓝 0))
    (hPk_cont : ContinuousOn P_k (Ioc (max 0 (kickTime T eps m)) s))
    (heq : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n - k]
        (Distribution.ofFun (openIoo 0 s) P_k volume ⊤) = kickedImpulseDist s T lam G X eps) :
    P_k s = kickedPolyKernelSolution (n - k) initP T lam G
      (powerKernel ((n - k : ℕ) : ℝ)) X eps m s := by
  refine eq_kickedPolyKernelSolution_of_ae_sub
    (memCnegOne_powerKernel (by exact_mod_cast (by omega : 0 < n - k))) hT hs0 hsm hsm1
    hPk_cont (ae_sub_causalKickedPrimitive_eq_zero_powerKernel (by omega : 1 ≤ n - k) hT heps0
      hepsT hs0 hsm1 (hPk_int.sub (integrableOn_initPoly_Ioo (n - k) initP s)) hPk_zero ?_)
  rw [show (fun τ ↦ P_k τ - initPoly (n - k) initP τ) = P_k - initPoly (n - k) initP from rfl,
    ofFun_sub_eq_ord hPk_int.locallyIntegrableOn
      (integrableOn_initPoly_Ioo (n - k) initP s).locallyIntegrableOn,
    iterate_lineDerivOp_sub, heq, iteratedLineDerivOp_ofFun_initPoly, sub_zero]
/-- **Direct reduction of $P_k$ from the $n$-th order distributional $X$-equation**: for
$1 \le k < n$, from $\partial_t^n (K * X) = \mathrm{kickedImpulseDist}$ on $(0, t_{m+1})$ and
continuity of $K * X$ on $(\max(0, t_m), t_{m+1})$, deduce $\mathrm{genMomP}\ k\ K\ X\ s =
\mathrm{kickedRLSolution}\ T\ \lambda\ \mathcal{G}\ h_{n - k}\ X\ \epsilon\ m\ s$. -/
theorem kickedRLOrd_genMomP_eq_solution_of_X_eq {n k : ℕ} {K X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {s T lam eps : ℝ} {m : ℕ} (hk1 : 1 ≤ k) (hk : k < n) (hK : MemCnegOne K)
    (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s) (hsm : kickTime T eps m < s)
    (hsm1 : s < kickTime T eps (m + 1)) (hX_int : IntegrableOn X (Ioo 0 (kickTime T eps (m + 1))))
    (hX_zero : Tendsto (fun t ↦ laplaceConv K X t / t ^ (n - 1)) (𝓝[>] 0) (𝓝 0))
    (hKX_cont : ContinuousOn (laplaceConv K X)
      (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (heqX : (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
        (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1))) (laplaceConv K X) volume ⊤) =
      kickedImpulseDist (kickTime T eps (m + 1)) T lam G X eps) :
    genMomP k K X s = kickedRLSolution T lam G (powerKernel ((n - k : ℕ) : ℝ)) X eps m s := by
  let b := kickTime T eps (m + 1); let J := Ioo (max 0 (kickTime T eps m)) b
  have hKX_ae := ae_sub_causalKickedPrimitive_eq_zero_powerKernel (by omega : 1 ≤ n) hT heps0 hepsT
    (kickTime_succ_pos hT hepsT m) le_rfl (IntegrableOn.laplaceConv_Ioo
      (hK.integrableOn_Ioo (kickTime_succ_pos hT hepsT m).le) hX_int) hX_zero heqX
  have heq_J := eqOn_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioo (le_max_left 0 _)
    (max_zero_kickTime_lt_succ hT hepsT m)
    (hKX_cont.sub (continuousOn_causalKickedPrimitive_on_ord J
      (memCnegOne_powerKernel (by exact_mod_cast (by omega : 0 < n))) hT
      fun _ ht ↦ ⟨(le_max_right 0 _).trans_lt ht.1, ht.2.le⟩)) hKX_ae
  have hev : laplaceConv K X =ᶠ[𝓝 s] kickedKernelSum T lam G (powerKernel (n : ℝ)) X eps m :=
    Filter.Eventually.mono (Ioo_mem_nhds (max_lt hs0 hsm) hsm1) fun t ht ↦ by
      have hsub := heq_J ht; rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hsub
      exact hsub.trans
        (causalKickedPrimitive_eq_kickedKernelSum hT ((le_max_right 0 _).trans_lt ht.1) ht.2.le)
  rw [genMomP_of_pos hk1, gfdRLOrd_def, hev.iteratedDeriv_eq k]
  exact iteratedDeriv_kickedKernelSum_powerKernel hk hT hsm
private lemma kickedCaputoOrd_eq_solution_gen {r : ℕ} {M K Z X : ℝ → ℝ} {init : ℕ → ℝ}
    {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ} (hMK : IsLuchkoPair r M K) (hT : 0 < T)
    (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s) (hsm : kickTime T eps m < s)
    (hsm1 : s ≤ kickTime T eps (m + 1)) (hZ_int : IntegrableOn Z (Ioo 0 s))
    (hZ_zero : Tendsto (fun t ↦ laplaceConv K (fun τ ↦ Z τ - initPoly r init τ) t / t ^ (r - 1))
      (𝓝[>] 0) (𝓝 0))
    (hZ_cont : ContinuousOn Z (Ioc (max 0 (kickTime T eps m)) s))
    (heq : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s)
          (laplaceConv K (fun τ ↦ Z τ - initPoly r init τ)) volume ⊤) =
      kickedImpulseDist s T lam G X eps) :
    Z s = kickedPolyKernelSolution r init T lam G M X eps m s :=
  eq_kickedPolyKernelSolution_of_ae_sub hMK.memCnegOne_left hT hs0 hsm hsm1 hZ_cont
    (ae_sub_causalKickedPrimitive_eq_zero_luchko hMK hT heps0 hepsT hs0 hsm1
      (hZ_int.sub (integrableOn_initPoly_Ioo r init s)) hZ_zero heq)
/-- **Continuous-time solution theorem for the $n$-th order kicked Caputo GFD equation**
(Theorem 12, Part 1 for $X$): from $(M, K) \in \mathcal{L}_{n, 0}$,
$\partial_t^n (K * (X - \mathrm{initPoly}\ n\ \mathrm{initX})) = \mathrm{kickedImpulseDist}$,
and vanishing $(n - 1)$-rate at $0^+$, deduce $X(s) = \mathrm{kickedPolyKernelSolution}$. -/
theorem kickedCaputoOrd_eq_solution {n : ℕ} {M K X : ℝ → ℝ} {initX : ℕ → ℝ}
    {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ} (hMK : IsLuchkoPair n M K) (hT : 0 < T)
    (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s) (hsm : kickTime T eps m < s)
    (hsm1 : s ≤ kickTime T eps (m + 1)) (hX_int : IntegrableOn X (Ioo 0 s))
    (hX_zero : Tendsto (fun t ↦ laplaceConv K (fun τ ↦ X τ - initPoly n initX τ) t / t ^ (n - 1))
      (𝓝[>] 0) (𝓝 0))
    (hX_cont : ContinuousOn X (Ioc (max 0 (kickTime T eps m)) s))
    (heq : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
        (Distribution.ofFun (openIoo 0 s)
          (laplaceConv K (fun τ ↦ X τ - initPoly n initX τ)) volume ⊤) =
      kickedImpulseDist s T lam G X eps) :
    X s = kickedPolyKernelSolution n initX T lam G M X eps m s :=
  kickedCaputoOrd_eq_solution_gen hMK hT heps0 hepsT hs0 hsm hsm1 hX_int hX_zero hX_cont heq
/-- **Continuous-time solution theorem for the generalized differential momentum equation**
(Theorem 12, Part 1 for $P^*_k$) with kernel $M_{n - k} = \mathrm{luchkoKernel}\ (n - k)\ \mu$. -/
theorem kickedCaputoOrd_momPStar_eq_solution {n k : ℕ} {μ K PStar_k X : ℝ → ℝ}
    {initPStar : ℕ → ℝ} {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ}
    (hk : k < n) (hμK : IsSoninPair μ K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T)
    (hs0 : 0 < s) (hsm : kickTime T eps m < s) (hsm1 : s ≤ kickTime T eps (m + 1))
    (hPStar_int : IntegrableOn PStar_k (Ioo 0 s))
    (hPStar_zero : Tendsto (fun t ↦
        laplaceConv K (fun τ ↦ PStar_k τ - initPoly (n - k) initPStar τ) t / t ^ (n - k - 1))
      (𝓝[>] 0) (𝓝 0))
    (hPStar_cont : ContinuousOn PStar_k (Ioc (max 0 (kickTime T eps m)) s))
    (heq : (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n - k]
        (Distribution.ofFun (openIoo 0 s)
          (laplaceConv K (fun τ ↦ PStar_k τ - initPoly (n - k) initPStar τ)) volume ⊤) =
      kickedImpulseDist s T lam G X eps) :
    PStar_k s = kickedPolyKernelSolution (n - k) initPStar T lam G
      (luchkoKernel (n - k) μ) X eps m s :=
  kickedCaputoOrd_eq_solution_gen (isLuchkoPair_luchkoKernel (by omega) hμK) hT heps0 hepsT hs0
    hsm hsm1 hPStar_int hPStar_zero hPStar_cont heq
private lemma iteratedDeriv_initPoly_add_kickedKernelSum_luchko {n k : ℕ} {initX : ℕ → ℝ}
    {μ X : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ}
    (hk : k < n) (hμ : MemCnegOne μ) (hT : 0 < T) (hs0 : 0 < s) (hsm : kickTime T eps m < s) :
    iteratedDeriv k (fun t ↦ initPoly n initX t +
        kickedKernelSum T lam G (luchkoKernel n μ) X eps m t) s =
      kickedPolyKernelSolution (n - k) (fun j ↦ initX (j + k)) T lam G
        (luchkoKernel (n - k) μ) X eps m s := by
  rw [iteratedDeriv_fun_add
      (((contDiffOn_initPoly_Ioi n initX).contDiffAt (isOpen_Ioi.mem_nhds hs0)).of_le (by simp))
      (contDiffAt_kickedKernelSum hT hsm fun _ hu ↦ contDiffAt_luchkoKernel hk hμ hu),
    iteratedDeriv_initPoly hk.le initX hs0,
    iteratedDeriv_kickedKernelSum hT hsm (fun _ hu ↦ contDiffAt_luchkoKernel hk hμ hu),
    kickedGFISolutionOrd_def, kickedPolyKernelSolution, kickedKernelSum_def]
  congr 2; exact Finset.sum_congr rfl fun j hj ↦ by
    rw [iteratedDeriv_luchkoKernel hk hμ (sub_kickTime_pos_of_lt hT hsm hj)]
/-- **Direct reduction of $P^*_k$ from the $n$-th order distributional Caputo equation** with
$M_n = \mathrm{luchkoKernel}\ n\ \mu$: for $k < n$, $\mathrm{genMomPStar}\ k\ X\ s =
\mathrm{kickedPolyKernelSolution}\ (n - k)\ (\mathrm{fun}\ j \mapsto \mathrm{initX}\ (j + k))\
T\ \lambda\ \mathcal{G}\ (\mathrm{luchkoKernel}\ (n - k)\ \mu)\ X\ \epsilon\ m\ s$. -/
theorem kickedCaputoOrd_genMomPStar_eq_solution_of_X_eq {n k : ℕ} {μ K X : ℝ → ℝ}
    {initX : ℕ → ℝ} {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {m : ℕ}
    (hk : k < n) (hμK : IsSoninPair μ K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T)
    (hs0 : 0 < s) (hsm : kickTime T eps m < s) (hsm1 : s < kickTime T eps (m + 1))
    (hX_int : IntegrableOn X (Ioo 0 (kickTime T eps (m + 1))))
    (hX_zero : Tendsto (fun t ↦ laplaceConv K (fun τ ↦ X τ - initPoly n initX τ) t / t ^ (n - 1))
      (𝓝[>] 0) (𝓝 0))
    (hX_cont : ContinuousOn X (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (heqX : (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
        (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1)))
          (laplaceConv K (fun τ ↦ X τ - initPoly n initX τ)) volume ⊤) =
      kickedImpulseDist (kickTime T eps (m + 1)) T lam G X eps) :
    genMomPStar k X s = kickedPolyKernelSolution (n - k) (fun j ↦ initX (j + k)) T lam G
      (luchkoKernel (n - k) μ) X eps m s := by
  let b := kickTime T eps (m + 1); let J := Ioo (max 0 (kickTime T eps m)) b
  let M := luchkoKernel n μ; have hMK := isLuchkoPair_luchkoKernel (by omega : 1 ≤ n) hμK
  have heq_J := eqOn_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioo (le_max_left 0 _)
    (max_zero_kickTime_lt_succ hT hepsT m)
    (hX_cont.sub (((contDiffOn_initPoly_Ioi n initX).continuousOn.mono
        fun _ (ht : _ ∈ J) ↦ (le_max_left 0 _).trans_lt ht.1).add
      (continuousOn_causalKickedPrimitive_on_ord J hMK.memCnegOne_left hT
        fun _ ht ↦ ⟨(le_max_right 0 _).trans_lt ht.1, ht.2.le⟩)))
    ((ae_sub_causalKickedPrimitive_eq_zero_luchko hMK hT heps0 hepsT
      (kickTime_succ_pos hT hepsT m) le_rfl (hX_int.sub (integrableOn_initPoly_Ioo n initX b))
      hX_zero heqX).mono fun τ hτ ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hτ ⊢; linarith)
  have hev : X =ᶠ[𝓝 s] fun t ↦ initPoly n initX t + kickedKernelSum T lam G M X eps m t :=
    Filter.Eventually.mono (Ioo_mem_nhds (max_lt hs0 hsm) hsm1) fun t ht ↦ by
      have hsub := heq_J ht
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, sub_eq_zero] at hsub
      rw [hsub, causalKickedPrimitive_eq_kickedKernelSum hT ((le_max_right 0 _).trans_lt ht.1)
        ht.2.le]
  rw [genMomPStar_def, hev.iteratedDeriv_eq k]
  exact iteratedDeriv_initPoly_add_kickedKernelSum_luchko hk hμK.memCnegOne_left hT hs0 hsm

/-! ### Forward Global Causal Trajectories and Solvability for Theorems 10, 11b, and 12 -/
/-- **Unconditional distributional solvability for Theorem 10**: for
$(M, K) \in \mathcal{L}_{n, 0}$,
$X = \mathrm{causalKickedTrajectory}\ 0\ T\ \lambda\ \mathcal{G}\ K^{(n)}\ \epsilon$, and
$Y = \mathrm{causalKickedPrimitive}\ T\ \lambda\ \mathcal{G}\ K\ X\ \epsilon$,
$\partial_t^n (M * Y) = \mathrm{kickedImpulseDist}\ s\ T\ \lambda\ \mathcal{G}\ X\ \epsilon$. -/
theorem iteratedLineDerivOp_ofFun_laplaceConv_causalKickedPrimitive_gfi
    {n : ℕ} {M K : ℝ → ℝ} {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ}
    (hMK : IsLuchkoPair n M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T)
    (hsm1 : s ≤ kickTime T eps (m + 1)) :
    let X := causalKickedTrajectory 0 T lam G (iteratedDeriv n K) eps
    let Y := causalKickedPrimitive T lam G K X eps
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
        (Distribution.ofFun (openIoo 0 s) (laplaceConv M Y) volume ⊤) =
      kickedImpulseDist s T lam G X eps :=
  iteratedLineDerivOp_ofFun_laplaceConv_causalKickedPrimitive_symm hMK hT heps0 hepsT hsm1
/-- On $(t_m, t_{m+1})$, `iteratedDeriv r (causalKickedPrimitive T lam G K X eps) t` equals
`kickedGFISolutionOrd r T lam G K X eps m t`. -/
theorem iteratedDeriv_causalKickedPrimitive_eq {r : ℕ} {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ}
    {K X : ℝ → ℝ} {m : ℕ} (hT : 0 < T) (hK : ∀ u > 0, ContDiffAt ℝ r K u)
    (ht_gt : kickTime T eps m < t) (ht_lt : t < kickTime T eps (m + 1)) :
    iteratedDeriv r (causalKickedPrimitive T lam G K X eps) t =
      kickedGFISolutionOrd r T lam G K X eps m t := by
  have hev : causalKickedPrimitive T lam G K X eps =ᶠ[𝓝 t] kickedKernelSum T lam G K X eps m :=
    Filter.Eventually.mono (Ioo_mem_nhds ht_gt ht_lt) fun _ hu ↦
      causalKickedPrimitive_eq_kickedKernelSum hT hu.1 hu.2.le
  rw [hev.iteratedDeriv_eq r, iteratedDeriv_kickedKernelSum hT ht_gt hK]
/-- On $(t_m, t_{m+1})$, the $n$-th derivative of
$Y = \mathrm{causalKickedPrimitive}\ T\ \lambda\ \mathcal{G}\ K\ X\ \epsilon$ equals $X(t)$. -/
theorem iteratedDeriv_causalKickedPrimitive_gfi_eq {n : ℕ} {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ}
    {K : ℝ → ℝ} {m : ℕ} (hT : 0 < T) (hK : ∀ u > 0, ContDiffAt ℝ n K u)
    (ht_gt : kickTime T eps m < t) (ht_lt : t < kickTime T eps (m + 1)) :
    let X := causalKickedTrajectory 0 T lam G (iteratedDeriv n K) eps
    iteratedDeriv n (causalKickedPrimitive T lam G K X eps) t = X t := by
  intro X; dsimp only [X]
  rw [iteratedDeriv_causalKickedPrimitive_eq hT hK ht_gt ht_lt, kickedGFISolutionOrd_def]
  rw [kickTime_def] at ht_gt ht_lt
  rw [causalKickedTrajectory_eq_sum_of_mem_kickInterval hT ht_gt ht_lt.le, zero_add]
  exact congrArg (lam * T * ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hj).1])
private lemma laplaceConv_causalKickedTrajectory_eq_zero_of_lt {n : ℕ} {M K : ℝ → ℝ}
    {T lam eps u : ℝ} {G : ℝ → ℝ → ℝ} (hMK : IsLuchkoPair n M K) (hT : 0 < T) (hepsT : eps < T)
    (hu : u < T - eps) : laplaceConv K (causalKickedTrajectory 0 T lam G M eps) u = 0 := by
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [laplaceConv_def, Ioo_eq_empty_of_le hu0, Measure.restrict_empty, integral_zero_measure]
  · simpa using laplaceConv_causalKickedTrajectory_luchko hMK hT hepsT (m := 0) (s := T - eps)
      (by rw [zero_add, Nat.cast_one, one_mul]) ⟨hu0, hu⟩
/-- **Forward Theorem 11b inter-kick formula for $P_k$**: for $1 \le k < n$,
$(M, K) \in \mathcal{L}_{n, 0}$, and $X = \mathrm{causalKickedTrajectory}\ 0\ T\ \lambda\
\mathcal{G}\ M\ \epsilon$, on $(t_m, t_{m+1})$ we have
$\mathrm{genMomP}\ k\ K\ X\ t = \mathrm{kickedRLSolution}\ T\ \lambda\ \mathcal{G}\ h_{n - k}\
X\ \epsilon\ m\ t$. -/
theorem genMomP_causalKickedTrajectory_eq {n k : ℕ} {M K : ℝ → ℝ} {T lam eps t : ℝ}
    {G : ℝ → ℝ → ℝ} {m : ℕ} (hMK : IsLuchkoPair n M K) (hk1 : 1 ≤ k) (hk : k < n) (hT : 0 < T)
    (hepsT : eps < T) (ht_gt : kickTime T eps m < t) (ht_lt : t < kickTime T eps (m + 1)) :
    let X := causalKickedTrajectory 0 T lam G M eps
    genMomP k K X t = kickedRLSolution T lam G (powerKernel ((n - k : ℕ) : ℝ)) X eps m t := by
  intro X; cases m with
  | zero =>
    have hev : laplaceConv K X =ᶠ[𝓝 t] 0 :=
      Filter.Eventually.mono (Iio_mem_nhds (by simpa [kickTime_def] using ht_lt)) fun u hu ↦
        laplaceConv_causalKickedTrajectory_eq_zero_of_lt hMK hT hepsT hu
    rw [genMomP_of_pos hk1, gfdRLOrd_def, hev.iteratedDeriv_eq k,
      show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, iteratedDeriv_const, kickedRLSolution_def]; simp
  | succ m =>
    have hev : laplaceConv K X =ᶠ[𝓝 t]
        kickedKernelSum T lam G (powerKernel (n : ℝ)) X eps (m + 1) :=
      Filter.Eventually.mono (Ioo_mem_nhds ht_gt ht_lt) fun u hu ↦ by
        have hlc := laplaceConv_causalKickedTrajectory_luchko hMK hT hepsT (lam := lam) (G := G)
          (m := m + 1) (s := kickTime T eps (m + 2)) (by rw [kickTime_def])
          ⟨(kickTime_succ_pos hT hepsT m).trans hu.1, hu.2⟩
        dsimp only at hlc; rw [hlc, kickedKernelSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hpos := sub_kickTime_pos_of_lt hT hu.1 hj
        have hpow := powerKernel_nat_succ (n - 1) hpos; rw [Nat.sub_add_cancel hMK.one_le] at hpow
        rw [shiftedPowerKernel_def, indicator_of_mem (mem_Ioi.mpr (sub_pos.mp hpos)), ← hpow]; ring
    rw [genMomP_of_pos hk1, gfdRLOrd_def, hev.iteratedDeriv_eq k]
    exact iteratedDeriv_kickedKernelSum_powerKernel hk hT ht_gt
private lemma shiftedPowerKernel_contDiffAt_and_iteratedDeriv {n k : ℕ} (hk : k < n) {a t : ℝ}
    (hne : a ≠ t) : ContDiffAt ℝ k (shiftedPowerKernel (n - 1) a) t ∧
      iteratedDeriv k (shiftedPowerKernel (n - 1) a) t = shiftedPowerKernel (n - k - 1) a t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : shiftedPowerKernel (n - 1) a =ᶠ[𝓝 t] fun u ↦ powerKernel (n : ℝ) (u - a) :=
      Filter.Eventually.mono (Ioi_mem_nhds hlt) fun _ hu ↦ by
        have hp := powerKernel_nat_succ (n - 1) (sub_pos.mpr hu)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hp
        rw [shiftedPowerKernel_def, indicator_of_mem hu, ← hp]
    have hpow := powerKernel_nat_succ (n - k - 1) (sub_pos.mpr hlt)
    rw [show ((n - k - 1 + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) by
      exact_mod_cast (show n - k - 1 + 1 = n - k by omega)] at hpow
    refine ⟨(show ContDiffAt ℝ k (fun u ↦ powerKernel (n : ℝ) (u - a)) t from
      (((contDiffOn_powerKernel_Ioi (n : ℝ)).contDiffAt
        (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt))).of_le (by simp)).comp t
        ((contDiffAt_id (𝕜 := ℝ)).sub contDiffAt_const)).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.iteratedDeriv_eq k, congrFun (iteratedDeriv_comp_sub_const k _ _) t,
      iteratedDeriv_powerKernel_nat hk (sub_pos.mpr hlt), hpow, shiftedPowerKernel_def,
      indicator_of_mem hlt]
  · have hev : shiftedPowerKernel (n - 1) a =ᶠ[𝓝 t] 0 :=
      Filter.Eventually.mono (Iio_mem_nhds hgt) fun _ hu ↦ by
        rw [shiftedPowerKernel_def, indicator_of_notMem (not_lt.mpr (le_of_lt hu))]; rfl
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.iteratedDeriv_eq k, show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, iteratedDeriv_const,
      shiftedPowerKernel_def, indicator_of_notMem (not_lt.mpr hgt.le)]; simp
/-- **Unconditional distributional solvability for Theorem 11b ($P_k$)**: for $1 \le k < n$ and
$(M, K) \in \mathcal{L}_{n, 0}$, $X = \mathrm{causalKickedTrajectory}\ 0\ T\ \lambda\ \mathcal{G}\
M\ \epsilon$ satisfies $\partial_t^{n - k} (\mathrm{genMomP}\ k\ K\ X) =
\mathrm{kickedImpulseDist}\ s\ T\ \lambda\ \mathcal{G}\ X\ \epsilon$. -/
theorem iteratedLineDerivOp_ofFun_genMomP_causalKickedTrajectory {n k : ℕ} {M K : ℝ → ℝ}
    {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ} (hMK : IsLuchkoPair n M K) (hk1 : 1 ≤ k)
    (hk : k < n) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T)
    (hsm1 : s ≤ kickTime T eps (m + 1)) :
    let X := causalKickedTrajectory 0 T lam G M eps
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n - k]
        (Distribution.ofFun (openIoo 0 s) (genMomP k K X) volume ⊤) =
      kickedImpulseDist s T lam G X eps := by
  intro X
  have hcomp : ∀ᵐ t ∂(volume.restrict (openIoo 0 s)),
      t ∉ (((Finset.Icc 1 m).image (kickTime T eps) : Finset ℝ) : Set ℝ) := by
    rw [ae_iff]; exact measure_mono_null (fun _ h ↦ not_not.mp h) (le_zero_iff.mp
      ((Measure.restrict_apply_le _ _).trans_eq ((Finset.finite_toSet _).measure_zero volume)))
  refine iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_ae (by omega : 1 ≤ n - k) hT heps0
    hsm1 ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, hcomp] with t ht hnot
  have hne : ∀ j ∈ Finset.Icc 1 m, t ≠ kickTime T eps j := fun j hj heq ↦
    hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩))
  have hev : laplaceConv K X =ᶠ[𝓝 t] fun u ↦ ∑ j ∈ Finset.Icc 1 m,
      (lam * T * G (kickTime T eps j) (X (kickTime T eps j))) *
        shiftedPowerKernel (n - 1) (kickTime T eps j) u :=
    Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun _ hu ↦
      laplaceConv_causalKickedTrajectory_luchko hMK hT hepsT hsm1 hu
  rw [genMomP_of_pos hk1, gfdRLOrd_def, hev.iteratedDeriv_eq k, iteratedDeriv_fun_sum fun j hj ↦
    contDiffAt_const.mul (shiftedPowerKernel_contDiffAt_and_iteratedDeriv hk (hne j hj).symm).1]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [iteratedDeriv_const_mul_field,
      (shiftedPowerKernel_contDiffAt_and_iteratedDeriv hk (hne j hj).symm).2]
private lemma tsum_kick_eq_sum_Icc_ord {T eps t : ℝ} {n : ℕ} (hT : 0 < T)
    (ht : t ≤ kickTime T eps (n + 1)) (f : ℕ → ℝ) :
    (∑' k : ℕ, if 1 ≤ k ∧ kickTime T eps k < t then f k else 0) =
      ∑ k ∈ Finset.Icc 1 n, if kickTime T eps k < t then f k else 0 := by
  rw [tsum_eq_sum (s := Finset.Icc 1 n)]
  · exact Finset.sum_congr rfl fun _ hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
  · intro k hk; rw [Finset.mem_Icc, not_and_or] at hk; split_ifs with h
    · exact hk.elim (fun hk1 ↦ absurd h.1 hk1) fun hkn ↦ by
        have hkn1 : ((n + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show n + 1 ≤ k by omega)
        have hlt := h.2; rw [kickTime_def] at ht hlt; nlinarith
    · rfl
/-- Recursive pre-kick state sequence for arbitrary-order Caputo trajectories with initial Taylor
polynomial `initPoly r init`. -/
noncomputable def kickedPolyPreKickSeq (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (eps : ℝ) : ℕ → ℝ
  | m => initPoly r init (kickTime T eps m) + lam * T * ∑ k ∈ (Finset.Icc 1 (m - 1)).attach,
      W (((m - k.1 : ℕ) : ℝ) * T) *
        G (kickTime T eps k.1) (kickedPolyPreKickSeq r init T lam G W eps k.1)
decreasing_by have hk := Finset.mem_Icc.mp k.2; omega
/-- Unfolding recurrence for `kickedPolyPreKickSeq`. -/
theorem kickedPolyPreKickSeq_apply (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (eps : ℝ) (m : ℕ) :
    kickedPolyPreKickSeq r init T lam G W eps m =
      initPoly r init (kickTime T eps m) + lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
        W (((m - k : ℕ) : ℝ) * T) *
          G (kickTime T eps k) (kickedPolyPreKickSeq r init T lam G W eps k) := by
  conv_lhs => rw [kickedPolyPreKickSeq]
  rw [Finset.sum_attach (Finset.Icc 1 (m - 1)) fun k ↦ W (((m - k : ℕ) : ℝ) * T) *
    G (kickTime T eps k) (kickedPolyPreKickSeq r init T lam G W eps k)]
/-- Global causal continuous-time kicked trajectory with arbitrary-order initial Taylor polynomial
`initPoly r init` superposing past kick responses. -/
noncomputable def causalPolyKickedTrajectory (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (eps t : ℝ) : ℝ :=
  initPoly r init t + lam * T * ∑' j : ℕ, if 1 ≤ j ∧ kickTime T eps j < t then
    W (t - kickTime T eps j) *
      G (kickTime T eps j) (kickedPolyPreKickSeq r init T lam G W eps j) else 0
/-- Definitional unfolding of `causalPolyKickedTrajectory`. -/
theorem causalPolyKickedTrajectory_def (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (eps t : ℝ) :
    causalPolyKickedTrajectory r init T lam G W eps t =
      initPoly r init t + lam * T * ∑' j : ℕ, if 1 ≤ j ∧ kickTime T eps j < t then
        W (t - kickTime T eps j) *
          G (kickTime T eps j) (kickedPolyPreKickSeq r init T lam G W eps j) else 0 := by rfl
/-- For $T > 0$ and $t \le (m + 1) T - \epsilon$, `causalPolyKickedTrajectory` truncates to
$j \in [1, m]$. -/
theorem causalPolyKickedTrajectory_eq_sum_Icc {r : ℕ} {init : ℕ → ℝ} {T lam eps t : ℝ}
    {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {m : ℕ} (hT : 0 < T) (ht : t ≤ kickTime T eps (m + 1)) :
    causalPolyKickedTrajectory r init T lam G W eps t =
      initPoly r init t + lam * T * ∑ j ∈ Finset.Icc 1 m, if kickTime T eps j < t then
        W (t - kickTime T eps j) *
          G (kickTime T eps j) (kickedPolyPreKickSeq r init T lam G W eps j) else 0 := by
  rw [causalPolyKickedTrajectory_def, tsum_kick_eq_sum_Icc_ord hT ht]
/-- On $m T - \epsilon < t \le (m + 1) T - \epsilon$, `causalPolyKickedTrajectory` sums over
$1 \le j \le m$. -/
theorem causalPolyKickedTrajectory_eq_sum_of_mem_kickInterval {r : ℕ} {init : ℕ → ℝ}
    {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {m : ℕ}
    (hT : 0 < T) (ht_gt : kickTime T eps m < t) (ht_le : t ≤ kickTime T eps (m + 1)) :
    causalPolyKickedTrajectory r init T lam G W eps t =
      initPoly r init t + lam * T * ∑ j ∈ Finset.Icc 1 m, W (t - kickTime T eps j) *
        G (kickTime T eps j) (kickedPolyPreKickSeq r init T lam G W eps j) := by
  rw [causalPolyKickedTrajectory_eq_sum_Icc hT ht_le]
  refine congrArg (initPoly r init t + lam * T * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  simp [show kickTime T eps j < t by rw [kickTime_def] at ht_gt ⊢; nlinarith]
/-- At each kick instant $t = m T - \epsilon$ ($m \ge 1$), `causalPolyKickedTrajectory` equals
`kickedPolyPreKickSeq`. -/
@[simp] theorem causalPolyKickedTrajectory_kickTime {r : ℕ} {init : ℕ → ℝ} {T lam eps : ℝ}
    {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {m : ℕ} (hT : 0 < T) (hm : 1 ≤ m) :
    causalPolyKickedTrajectory r init T lam G W eps (kickTime T eps m) =
      kickedPolyPreKickSeq r init T lam G W eps m := by
  have hgt : kickTime T eps (m - 1) < kickTime T eps m := by
    rw [kickTime_def, kickTime_def, Nat.cast_sub hm, Nat.cast_one]; linarith
  rw [causalPolyKickedTrajectory_eq_sum_of_mem_kickInterval hT hgt
    (by rw [Nat.sub_add_cancel hm]), kickedPolyPreKickSeq_apply]
  exact congrArg (initPoly r init (kickTime T eps m) + lam * T * ·)
    (Finset.sum_congr rfl fun k hk ↦ by
      rw [sub_kickTime_at_preKick ((Finset.mem_Icc.mp hk).2.trans (Nat.sub_le m 1))])
private lemma causalPolyKickedTrajectory_sub_eq_primitive {r : ℕ} {init : ℕ → ℝ} {T lam eps : ℝ}
    {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} (hT : 0 < T) (t : ℝ) :
    causalPolyKickedTrajectory r init T lam G W eps t - initPoly r init t =
      causalKickedPrimitive T lam G W (causalPolyKickedTrajectory r init T lam G W eps) eps t := by
  rw [causalPolyKickedTrajectory_def, add_sub_cancel_left, causalKickedPrimitive_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  by_cases h : 1 ≤ k ∧ kickTime T eps k < t
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
      causalPolyKickedTrajectory_kickTime hT h.1]
  · simp [h]
/-- On $m T - \epsilon < t \le (m + 1) T - \epsilon$, `causalPolyKickedTrajectory` satisfies
`kickedPolyKernelSolution`. -/
theorem causalPolyKickedTrajectory_eq_kickedPolyKernelSolution {r : ℕ} {init : ℕ → ℝ}
    {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {m : ℕ}
    (hT : 0 < T) (ht_gt : kickTime T eps m < t) (ht_le : t ≤ kickTime T eps (m + 1)) :
    causalPolyKickedTrajectory r init T lam G W eps t =
      kickedPolyKernelSolution r init T lam G W
        (causalPolyKickedTrajectory r init T lam G W eps) eps m t := by
  rw [causalPolyKickedTrajectory_eq_sum_of_mem_kickInterval hT ht_gt ht_le,
    kickedPolyKernelSolution_def]
  exact congrArg (_ + lam * T * ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [causalPolyKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hj).1])
/-- **Unconditional distributional solvability for Theorem 12**: for $(M, K) \in \mathcal{L}_{n, 0}$
and $X = \mathrm{causalPolyKickedTrajectory}\ n\ \mathrm{initX}\ T\ \lambda\ \mathcal{G}\ M\
\epsilon$, $\partial_t^n (K * (X - \mathrm{initPoly}\ n\ \mathrm{initX})) =
\mathrm{kickedImpulseDist}$. -/
theorem iteratedLineDerivOp_ofFun_laplaceConv_causalPolyKickedTrajectory_sub {n : ℕ}
    {initX : ℕ → ℝ} {M K : ℝ → ℝ} {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ}
    (hMK : IsLuchkoPair n M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T)
    (hsm1 : s ≤ kickTime T eps (m + 1)) :
    let X := causalPolyKickedTrajectory n initX T lam G M eps
    (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
        (Distribution.ofFun (openIoo 0 s)
          (laplaceConv K (fun τ ↦ X τ - initPoly n initX τ)) volume ⊤) =
      kickedImpulseDist s T lam G X eps := by
  intro X; rw [show (fun τ ↦ X τ - initPoly n initX τ) = causalKickedPrimitive T lam G M X eps
    from funext (causalPolyKickedTrajectory_sub_eq_primitive hT)]
  exact iteratedLineDerivOp_ofFun_laplaceConv_causalKickedPrimitive hMK hT heps0 hepsT hsm1
/-- **Forward Theorem 12 inter-kick formula for $P^*_k$**: for $k < n$, $\mu \in C_{-1}(0, \infty)$,
and $X = \mathrm{causalPolyKickedTrajectory}\ n\ \mathrm{initX}\ T\ \lambda\ \mathcal{G}\
(\mathrm{luchkoKernel}\ n\ \mu)\ \epsilon$, on $(\max(0, t_m), t_{m+1})$ we have
$\mathrm{genMomPStar}\ k\ X\ t = \mathrm{kickedPolyKernelSolution}$. -/
theorem genMomPStar_causalPolyKickedTrajectory_eq {n k : ℕ} {initX : ℕ → ℝ} {μ : ℝ → ℝ}
    {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ} (hk : k < n) (hμ : MemCnegOne μ) (hT : 0 < T)
    (ht0 : 0 < t) (ht_gt : kickTime T eps m < t) (ht_lt : t < kickTime T eps (m + 1)) :
    let X := causalPolyKickedTrajectory n initX T lam G (luchkoKernel n μ) eps
    genMomPStar k X t = kickedPolyKernelSolution (n - k) (fun j ↦ initX (j + k)) T lam G
      (luchkoKernel (n - k) μ) X eps m t := by
  intro X
  have hev : X =ᶠ[𝓝 t] fun u ↦
      initPoly n initX u + kickedKernelSum T lam G (luchkoKernel n μ) X eps m u :=
    Filter.Eventually.mono (Ioo_mem_nhds (max_lt ht0 ht_gt) ht_lt) fun u hu ↦ by
      dsimp only [X]; rw [causalPolyKickedTrajectory_eq_kickedPolyKernelSolution hT
        ((le_max_right 0 _).trans_lt hu.1) hu.2.le, kickedPolyKernelSolution]
  rw [genMomPStar_def, hev.iteratedDeriv_eq k]
  exact iteratedDeriv_initPoly_add_kickedKernelSum_luchko hk hμ hT ht0 ht_gt

/-! ### Genuine-Carrier Counterexample to the Unshifted Interval $m T < t < (m + 1) T$ -/
private lemma sum_Icc_succ_sub_sum_Icc_ord (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 (m + 1), f k) - (∑ k ∈ Finset.Icc 1 m, f k) = f (m + 1) := by
  rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_sub_cancel_right]
/-- **Genuine-carrier counterexample refuting the unshifted interval $m T < t < (m + 1) T$ for
arbitrary-order kicked fractional equations** on $(h_{3/2}, h_{1/2}) \in \mathcal{L}_{2, 0}$. -/
theorem not_kickedOrd_paper_interval {T lam eps s : ℝ} {m : ℕ}
    (hT : 0 < T) (hlam : lam ≠ 0) (heps0 : 0 < eps) (hepsT : eps < T)
    (hs_gt : kickTime T eps (m + 1) < s) (hs_lt : s < ((m + 1 : ℕ) : ℝ) * T) :
    let M := powerKernel (3 / 2); let K := powerKernel (1 / 2)
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1; let X := causalKickedTrajectory 0 T lam G M eps
    IsLuchkoPair 2 M K ∧ ((m : ℝ) * T < s ∧ s < ((m + 1 : ℕ) : ℝ) * T) ∧
      s < kickTime T eps (m + 2) ∧ X 0 = 0 ∧ IntegrableOn X (Ioo 0 s) ∧
      Tendsto (fun t ↦ laplaceConv K X t / t) (𝓝[>] 0) (𝓝 0) ∧
      ContinuousOn X (Ioc (kickTime T eps (m + 1)) s) ∧
      (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 2)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[2]
          (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 2))) (laplaceConv K X) volume ⊤) =
        kickedImpulseDist (kickTime T eps (m + 2)) T lam G X eps ∧
      X s ≠ kickedRLSolution T lam G M X eps m s ∧
      X s ≠ kickedPolyKernelSolution 2 (fun _ ↦ 0) T lam G M X eps m s := by
  intro M K G X
  have hMK : IsLuchkoPair 2 M K := by
    simpa only [show ((2 : ℕ) : ℝ) - 1 + 1 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      isLuchkoPair_powerKernel (n := 2) (α := 1 / 2) (by omega) (by norm_num) (by norm_num)
  have hsm2 : s < kickTime T eps (m + 2) := by
    rw [kickTime_def, show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]; linarith
  have ht1_nn : 0 ≤ kickTime T eps (m + 1) := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    rw [kickTime_def]; nlinarith
  have hXs := causalKickedTrajectory_zero_eq_kickedRLSolution (G := G) (M := M) (lam := lam)
    hT hs_gt hsm2.le
  have hM_pos : 0 < M (s - kickTime T eps (m + 1)) := by
    dsimp [M]; rw [powerKernel_def]
    exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs_gt) _) (Real.Gamma_pos_of_pos (by norm_num))
  have hne_rl : X s ≠ kickedRLSolution T lam G M X eps m s := fun heq ↦ by
    have hdiff : kickedRLSolution T lam G M X eps (m + 1) s -
        kickedRLSolution T lam G M X eps m s = 0 := by
      dsimp [X] at heq; rw [← hXs, heq, sub_self]
    rw [kickedRLSolution_def, kickedRLSolution_def, ← mul_sub, sum_Icc_succ_sub_sum_Icc_ord,
      mul_one] at hdiff
    exact mul_ne_zero (mul_ne_zero hlam hT.ne') hM_pos.ne' hdiff
  refine ⟨hMK, ⟨by simpa using (pred_mul_lt_kickTime (T := T) (eps := eps) (m := m + 1)
      (by omega) hepsT).trans hs_gt, hs_lt⟩, hsm2,
    causalKickedTrajectory_eq_of_le_first_kick hT (by linarith),
    integrableOn_causalKickedTrajectory_Ioo hMK.memCnegOne_left hT hepsT, ?_, ?_,
    iteratedLineDerivOp_ofFun_laplaceConv_causalKickedTrajectory hMK hT heps0 hepsT le_rfl,
    hne_rl, by simpa only [kickedPolyKernelSolution_zero_init] using hne_rl⟩
  · simpa only [pow_one] using tendsto_div_pow_zero_of_eqOn_zero 1 (sub_pos.mpr hepsT)
      (fun t ht ↦ by rw [laplaceConv_causalKickedTrajectory_eq_zero_of_lt hMK hT hepsT ht.2]; rfl)
  · simpa only [max_eq_right ht1_nn] using continuousOn_causalKickedTrajectory_Ioc
      (X0 := 0) (lam := lam) (G := G) hMK.memCnegOne_left hT hs_gt hsm2.le

end Papers.arxiv_2510_17806
