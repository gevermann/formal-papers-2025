module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.HalfLineConjugate
public import PaperLib.Optimization.PiecewiseLinear.Epigraph
public import Papers.arxiv_2512_12081.FlowDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BPR Link Calibration, Link-Space Equilibrium, and Constrained Route-Flow Recovery

This module formalizes Steps 1–3 of the four-step methodology in Section V ("Methodology") of
`2025_version.tex` (`arXiv:2512.12081v1`):
calibration of Bureau of Public Roads (BPR) link travel-time functions from empirical link
observations, link-space Wardrop equilibrium computation and uniqueness under BPR delays, and
constrained least-squares route-flow recovery from equilibrium link and charger flows.

## Main declarations

- **BPR link delay model and nonlinear least-squares calibration**:
  `Papers.arxiv_2512_12081.bprDelay`, `Papers.arxiv_2512_12081.bprLinkDelay`,
  `Papers.arxiv_2512_12081.bprDelay_eq_elasticBprLatency`,
  `Papers.arxiv_2512_12081.bprDelay_four_eq_bprLatency`,
  `Papers.arxiv_2512_12081.bprDelay_zero`, `Papers.arxiv_2512_12081.bprDelay_nonneg`,
  `Papers.arxiv_2512_12081.bprDelay_pos`, `Papers.arxiv_2512_12081.bprDelay_ge_fft`,
  `Papers.arxiv_2512_12081.monotoneOn_bprDelay`,
  `Papers.arxiv_2512_12081.strictMonoOn_bprDelay`,
  `Papers.arxiv_2512_12081.continuous_bprDelay`,
  `Papers.arxiv_2512_12081.continuousOn_bprDelay`,
  `Papers.arxiv_2512_12081.bprFittingLoss`,
  `Papers.arxiv_2512_12081.bprFittingLoss_nonneg`,
  `Papers.arxiv_2512_12081.bprFittingLoss_eq_zero_iff`,
  `Papers.arxiv_2512_12081.bpr_wardrop_linkFlow_unique`,
  `Papers.arxiv_2512_12081.exists_bpr_linkFlow_minimizer_and_wardrop`.
- **Constrained least-squares route-flow recovery**:
  `Papers.arxiv_2512_12081.routeSetOD`, `Papers.arxiv_2512_12081.routeSetCharger`,
  `Papers.arxiv_2512_12081.routeSetOD_disjoint`,
  `Papers.arxiv_2512_12081.biUnion_routeSetOD`, `Papers.arxiv_2512_12081.sum_routeSetOD`,
  `Papers.arxiv_2512_12081.routeSetCharger_subset_routeSetOD`,
  `Papers.arxiv_2512_12081.routeSetCharger_disjoint_of_ne`,
  `Papers.arxiv_2512_12081.routeSetCharger_F1_eq_empty`,
  `Papers.arxiv_2512_12081.biUnion_routeSetCharger_F2`,
  `Papers.arxiv_2512_12081.sum_routeSetCharger_F2`,
  `Papers.arxiv_2512_12081.IsFeasibleRouteRecovery`,
  `Papers.arxiv_2512_12081.routeRecoveryObj`,
  `Papers.arxiv_2512_12081.routeRecoveryObj_eq_norm_sq`,
  `Papers.arxiv_2512_12081.routeRecoveryObj_eq_dist_sq`,
  `Papers.arxiv_2512_12081.routeRecoveryObj_nonneg`,
  `Papers.arxiv_2512_12081.routeRecoveryObj_eq_zero_iff`,
  `Papers.arxiv_2512_12081.convex_isFeasibleRouteRecovery`,
  `Papers.arxiv_2512_12081.convexOn_routeRecoveryObj`,
  `Papers.arxiv_2512_12081.exists_routeRecovery_minimizer`,
  `Papers.arxiv_2512_12081.exists_exact_routeRecovery_of_isMinOn_pos`.

## Source correspondence

Formalizes Sections V-B, V-C, and V-D of `2025_version.tex` (`arXiv:2512.12081v1`):
- BPR link delay law Eq. (15) and nonlinear least-squares parameter calibration
  (Section V-B.2): `Papers.arxiv_2512_12081.bprDelay`,
  `Papers.arxiv_2512_12081.bprLinkDelay`, `Papers.arxiv_2512_12081.bprFittingLoss`.
- Link-space equilibrium optimization with calibrated BPR delays (Section V-C):
  `Papers.arxiv_2512_12081.bpr_wardrop_linkFlow_unique`,
  `Papers.arxiv_2512_12081.exists_bpr_linkFlow_minimizer_and_wardrop`.
- Constrained least-squares route-flow recovery program (Section V-D, unnumbered tagged program):
  `Papers.arxiv_2512_12081.routeSetOD`, `Papers.arxiv_2512_12081.routeSetCharger`,
  `Papers.arxiv_2512_12081.IsFeasibleRouteRecovery`,
  `Papers.arxiv_2512_12081.routeRecoveryObj`,
  `Papers.arxiv_2512_12081.exists_routeRecovery_minimizer`,
  `Papers.arxiv_2512_12081.exists_exact_routeRecovery_of_isMinOn_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

open Finset

/-! ### Section 1: BPR Link Delay Model and Calibration -/

section BPR

/-- Bureau of Public Roads (BPR) link travel-time delay function
`d(x) = fft * (1 + a * (x / cap) ^ b)` (Eq. (15)). -/
noncomputable def bprDelay (fft cap a b x : ℝ) : ℝ :=
  fft * (1 + a * (x / cap) ^ b)

theorem bprDelay_def (fft cap a b x : ℝ) :
    bprDelay fft cap a b x = fft * (1 + a * (x / cap) ^ b) := rfl

/-- Exact correspondence between `bprDelay` and `TauCeti.elasticBprLatency` with elasticity
parameter `μ = 1 / b` (`b ≠ 0`). -/
theorem bprDelay_eq_elasticBprLatency (fft cap a : ℝ) {b : ℝ} (_hb : b ≠ 0) (x : ℝ) :
    bprDelay fft cap a b x = TauCeti.elasticBprLatency fft cap a (1 / b) x := by
  rw [bprDelay_def, TauCeti.elasticBprLatency_def, one_div_one_div]

/-- At the classical quartic exponent `b = 4`, `bprDelay` coincides with
`Optimization.bprLatency`. -/
theorem bprDelay_four_eq_bprLatency (fft cap a x : ℝ) :
    bprDelay fft cap a 4 x = Optimization.bprLatency fft a cap x := by
  rw [bprDelay_eq_elasticBprLatency fft cap a (by norm_num) x,
    TauCeti.elasticBprLatency_one_div_four_eq_bprLatency]

/-- BPR link travel-time delay assignment across all directed links of a road network `Q`. -/
noncomputable def bprLinkDelay {V : Type*} {Q : V → V → Type*}
    (fft cap a b : TauCeti.Assignment Q ℝ) : LinkDelay Q :=
  fun _ _ e x ↦ bprDelay (fft e) (cap e) (a e) (b e) x

theorem bprLinkDelay_def {V : Type*} {Q : V → V → Type*}
    (fft cap a b : TauCeti.Assignment Q ℝ) :
    bprLinkDelay fft cap a b = fun _ _ e x ↦ bprDelay (fft e) (cap e) (a e) (b e) x := rfl

@[simp, grind =] theorem bprLinkDelay_apply {V : Type*} {Q : V → V → Type*}
    (fft cap a b : TauCeti.Assignment Q ℝ) {u v : V} (e : Q u v) (x : ℝ) :
    bprLinkDelay fft cap a b e x = bprDelay (fft e) (cap e) (a e) (b e) x := rfl

/-- At zero link flow, `bprDelay` equals the free-flow travel time `fft` whenever `b ≠ 0`. -/
theorem bprDelay_zero {fft cap a b : ℝ} (hb : b ≠ 0) :
    bprDelay fft cap a b 0 = fft := by
  rw [bprDelay_def, zero_div, Real.zero_rpow hb, mul_zero, add_zero, mul_one]

/-- `bprDelay` is nonnegative on `[0, ∞)` when `0 ≤ fft`, `0 < cap`, and `0 ≤ a`. -/
theorem bprDelay_nonneg {fft cap a b : ℝ} (hfft : 0 ≤ fft) (hcap : 0 < cap) (ha : 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ bprDelay fft cap a b x := by
  rw [bprDelay_def]
  have hpow : 0 ≤ (x / cap) ^ b := Real.rpow_nonneg (div_nonneg hx hcap.le) b
  positivity

/-- `bprDelay` is strictly positive on `[0, ∞)` when `0 < fft`, `0 < cap`, and `0 ≤ a`. -/
theorem bprDelay_pos {fft cap a b : ℝ} (hfft : 0 < fft) (hcap : 0 < cap) (ha : 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) : 0 < bprDelay fft cap a b x := by
  rw [bprDelay_def]
  have hpow : 0 ≤ (x / cap) ^ b := Real.rpow_nonneg (div_nonneg hx hcap.le) b
  positivity

/-- `bprDelay` is bounded below by the free-flow travel time `fft` on `[0, ∞)`. -/
theorem bprDelay_ge_fft {fft cap a b : ℝ} (hfft : 0 ≤ fft) (hcap : 0 < cap) (ha : 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) : fft ≤ bprDelay fft cap a b x := by
  rw [bprDelay_def]
  have hpow : 0 ≤ (x / cap) ^ b := Real.rpow_nonneg (div_nonneg hx hcap.le) b
  calc fft = fft * 1 := (mul_one fft).symm
    _ ≤ fft * (1 + a * (x / cap) ^ b) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg ha hpow)) hfft

/-- `bprDelay` is monotone non-decreasing on `[0, ∞)` when `0 ≤ fft`, `0 < cap`, `0 ≤ a`, and
`0 ≤ b`. -/
theorem monotoneOn_bprDelay {fft cap a b : ℝ} (hfft : 0 ≤ fft) (hcap : 0 < cap) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : MonotoneOn (bprDelay fft cap a b) (Set.Ici 0) := by
  intro x hx y _ hxy; simp only [bprDelay_def]
  refine mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left ?_ ha) 1) hfft
  exact Real.rpow_le_rpow (div_nonneg hx hcap.le) (div_le_div_of_nonneg_right hxy hcap.le) hb

/-- `bprDelay` is strictly increasing on `[0, ∞)` when `0 < fft`, `0 < cap`, `0 < a`, and
`0 < b`. -/
theorem strictMonoOn_bprDelay {fft cap a b : ℝ} (hfft : 0 < fft) (hcap : 0 < cap) (ha : 0 < a)
    (hb : 0 < b) : StrictMonoOn (bprDelay fft cap a b) (Set.Ici 0) := by
  intro x hx y _ hxy; simp only [bprDelay_def]
  refine mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left ?_ ha) 1) hfft
  exact Real.rpow_lt_rpow (div_nonneg hx hcap.le) (div_lt_div_of_pos_right hxy hcap) hb

/-- `bprDelay` is continuous on `ℝ` whenever `0 ≤ b`. -/
theorem continuous_bprDelay {fft cap a b : ℝ} (hb : 0 ≤ b) :
    Continuous (bprDelay fft cap a b) := by
  unfold bprDelay
  have hpow : Continuous (fun x : ℝ ↦ (x / cap) ^ b) :=
    (continuous_id.div_const cap).rpow_const fun _ ↦ Or.inr hb
  exact continuous_const.mul (continuous_const.add (continuous_const.mul hpow))

/-- `bprDelay` is continuous on `[0, ∞)` whenever `0 ≤ b`. -/
theorem continuousOn_bprDelay {fft cap a b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (bprDelay fft cap a b) (Set.Ici 0) :=
  (continuous_bprDelay hb).continuousOn

/-- Nonlinear least-squares BPR parameter-fitting loss over `K` empirical link flow–delay
observations `(x_k, \bar{d}_k)` (Eq. (15), Section V-B.2). -/
noncomputable def bprFittingLoss {K : ℕ} (obs : Fin K → ℝ × ℝ) (fft cap a b : ℝ) : ℝ :=
  ∑ k : Fin K, (bprDelay fft cap a b (obs k).1 - (obs k).2) ^ 2

theorem bprFittingLoss_def {K : ℕ} (obs : Fin K → ℝ × ℝ) (fft cap a b : ℝ) :
    bprFittingLoss obs fft cap a b =
      ∑ k : Fin K, (bprDelay fft cap a b (obs k).1 - (obs k).2) ^ 2 := rfl

/-- The nonlinear least-squares BPR fitting loss is always nonnegative. -/
theorem bprFittingLoss_nonneg {K : ℕ} (obs : Fin K → ℝ × ℝ) (fft cap a b : ℝ) :
    0 ≤ bprFittingLoss obs fft cap a b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The nonlinear least-squares BPR fitting loss vanishes iff `bprDelay` matches every observed
flow–delay pair `(obs k).1 ↦ (obs k).2`. -/
theorem bprFittingLoss_eq_zero_iff {K : ℕ} (obs : Fin K → ℝ × ℝ) (fft cap a b : ℝ) :
    bprFittingLoss obs fft cap a b = 0 ↔
      ∀ k : Fin K, bprDelay fft cap a b (obs k).1 = (obs k).2 := by
  rw [bprFittingLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_imp_iff, sq_eq_zero_iff, sub_eq_zero]

private lemma variational_ineq_wardrop {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {f g : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) (hg : IsFeasibleRouteFlow q g)
    (heq : IsWardropEquilibrium dLink dCharger benefit f) :
    0 ≤ ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (g i t r - f i t r) * routeCost dLink dCharger benefit f i t r := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
  by_cases hpos : ∃ r₁ ∈ feasibleRoutes Q S (O i) (D i) t, 0 < f i t r₁
  · obtain ⟨r₁, hr₁, hpos₁⟩ := hpos
    let c₀ := routeCost dLink dCharger benefit f i t r₁
    have hterm : ∀ r ∈ feasibleRoutes Q S (O i) (D i) t,
        (g i t r - f i t r) * c₀ ≤
          (g i t r - f i t r) * routeCost dLink dCharger benefit f i t r := by
      intro r hr
      have hle : c₀ ≤ routeCost dLink dCharger benefit f i t r := heq i t r₁ hr₁ r hr hpos₁
      rcases eq_or_lt_of_le (hf.nonneg i t r) with hf0 | hfpos
      · exact mul_le_mul_of_nonneg_left hle (by linarith [hg.nonneg i t r])
      · rw [le_antisymm (heq i t r hr r₁ hr₁ hfpos) hle]
    have hsum_c0 : (∑ r ∈ feasibleRoutes Q S (O i) (D i) t, (g i t r - f i t r) * c₀) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hg.sum_eq i t, hf.sum_eq i t, sub_self,
        zero_mul]
    exact hsum_c0 ▸ Finset.sum_le_sum hterm
  · push Not at hpos
    have hf0 : ∀ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r = 0 :=
      fun r hr ↦ le_antisymm (hpos r hr) (hf.nonneg i t r)
    have hq0 : q i t = 0 := (hf.sum_eq i t).symm.trans (Finset.sum_eq_zero hf0)
    have hg0 : ∀ r ∈ feasibleRoutes Q S (O i) (D i) t, g i t r = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hg.nonneg i t r).mp ((hg.sum_eq i t).trans hq0)
    refine le_of_eq (Finset.sum_eq_zero fun r hr ↦ ?_).symm
    rw [hg0 r hr, hf0 r hr, sub_self, zero_mul]

private lemma sum_links_eq_sigma {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (g : LinkId Q → ℝ) :
    (∑ u, ∑ v, ∑ e : Q u v, g ⟨u, v, e⟩) = ∑ l : LinkId Q, g l := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun u _ ↦ (Fintype.sum_sigma (fun y : Σ v, Q u v ↦ g ⟨u, y⟩)).symm

private lemma sum_route_comm {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V} {α : Type*}
    (s : Finset α) (g : α → ℝ)
    (w : ∀ i : Fin N, AgentCategory → Route Q S (O i) (D i) → α → ℝ) :
    (∑ a ∈ s, (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, w i t r a) * g a) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, ∑ a ∈ s, w i t r a * g a := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]

private lemma routeCost_diff_inner_aux {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f₁ f₂ : RouteFlow Q S O D) :
    (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (f₂ i t r - f₁ i t r) *
        (routeCost dLink dCharger benefit f₂ i t r -
          routeCost dLink dCharger benefit f₁ i t r)) =
      (∑ l : LinkId Q,
        (linkFlowOfRoute f₂ l.2.2 - linkFlowOfRoute f₁ l.2.2) *
          (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) +
      (∑ c : ↥S,
        (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) := by
  have hdiff_cost : ∀ (i : Fin N) (t : AgentCategory) (r : Route Q S (O i) (D i)),
      routeCost dLink dCharger benefit f₂ i t r - routeCost dLink dCharger benefit f₁ i t r =
        (∑ l : LinkId Q, r.linkWeight l.2.2 *
          (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) +
        (∑ c : ↥S, r.chargerWeight c *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) := by
    intro i t r
    have hsum :
        ((∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f₂ e)) +
          ∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f₂ c)) -
        ((∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f₁ e)) +
          ∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f₁ c)) =
        (∑ l : LinkId Q, r.linkWeight l.2.2 *
          (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) +
        (∑ c : ↥S, r.chargerWeight c *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) := by
      rw [add_sub_add_comm,
        sum_links_eq_sigma (fun l ↦ r.linkWeight l.2.2 * dLink l.2.2 (linkFlowOfRoute f₂ l.2.2)),
        sum_links_eq_sigma (fun l ↦ r.linkWeight l.2.2 * dLink l.2.2 (linkFlowOfRoute f₁ l.2.2)),
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    cases t
    · rw [routeCost_F1, routeCost_F1]; exact hsum
    · rw [routeCost_F2, routeCost_F2]; exact hsum
    · rw [routeCost_F3, routeCost_F3, sub_sub_sub_cancel_right]; exact hsum
  have h1 : (∑ l : LinkId Q,
        (linkFlowOfRoute f₂ l.2.2 - linkFlowOfRoute f₁ l.2.2) *
          (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
        (f₂ i t r - f₁ i t r) * (∑ l : LinkId Q, r.linkWeight l.2.2 *
          (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) := by
    simp only [linkFlowOfRoute_apply, ← Finset.sum_sub_distrib]
    rw [sum_route_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ c : ↥S,
        (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
        (f₂ i t r - f₁ i t r) * (∑ c : ↥S, r.chargerWeight c *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) := by
    simp only [chargerFlowOfRoute_def, chargerFlowOfRouteByCat_def, ← Finset.sum_sub_distrib]
    rw [sum_route_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hdiff_cost i t r, mul_add]

/-- **Uniqueness of Wardrop equilibrium link flows under calibrated BPR delays**: when every link
has `0 < fft e`, `0 < cap e`, `0 < a e`, and `0 < b e`, and charger delays are monotone
non-decreasing on `[0, ∞)`, all feasible Wardrop equilibria induce the exact same aggregate link
flows. -/
theorem bpr_wardrop_linkFlow_unique {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {fft cap a b : TauCeti.Assignment Q ℝ} {dCharger : V → ℝ → ℝ} (benefit : Fin N → ℝ)
    {q : Fin N → AgentCategory → ℝ}
    (hfft : ∀ ⦃u v : V⦄ (e : Q u v), 0 < fft e)
    (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e)
    (ha : ∀ ⦃u v : V⦄ (e : Q u v), 0 < a e)
    (hb : ∀ ⦃u v : V⦄ (e : Q u v), 0 < b e)
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0))
    {f₁ f₂ : RouteFlow Q S O D}
    (hf₁ : IsFeasibleRouteFlow q f₁) (hf₂ : IsFeasibleRouteFlow q f₂)
    (heq₁ : IsWardropEquilibrium (bprLinkDelay fft cap a b) dCharger benefit f₁)
    (heq₂ : IsWardropEquilibrium (bprLinkDelay fft cap a b) dCharger benefit f₂) :
    linkFlowOfRoute f₁ = linkFlowOfRoute f₂ := by
  let dLink := bprLinkDelay fft cap a b
  have hdLink_smono : ∀ ⦃u v : V⦄ (e : Q u v), StrictMonoOn (dLink e) (Set.Ici 0) :=
    fun _ _ e ↦ strictMonoOn_bprDelay (hfft e) (hcap e) (ha e) (hb e)
  have hvi₁ := variational_ineq_wardrop hf₁ hf₂ heq₁
  have hvi₂ := variational_ineq_wardrop hf₂ hf₁ heq₂
  have hinner_nonpos : (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (f₂ i t r - f₁ i t r) *
        (routeCost dLink dCharger benefit f₂ i t r -
          routeCost dLink dCharger benefit f₁ i t r)) ≤ 0 := by
    have hsum : (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (f₂ i t r - f₁ i t r) * routeCost dLink dCharger benefit f₁ i t r) +
        (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (f₁ i t r - f₂ i t r) * routeCost dLink dCharger benefit f₂ i t r) =
        -(∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (f₂ i t r - f₁ i t r) *
            (routeCost dLink dCharger benefit f₂ i t r -
              routeCost dLink dCharger benefit f₁ i t r)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [routeCost_diff_inner_aux] at hinner_nonpos
  have hlink_nn : ∀ l : LinkId Q,
      0 ≤ (linkFlowOfRoute f₂ l.2.2 - linkFlowOfRoute f₁ l.2.2) *
        (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2)) := by
    intro l
    have hx₁ := linkFlowOfRoute_nonneg hf₁.1 l.1 l.2.1 l.2.2
    have hx₂ := linkFlowOfRoute_nonneg hf₂.1 l.1 l.2.1 l.2.2
    rcases le_total (linkFlowOfRoute f₁ l.2.2) (linkFlowOfRoute f₂ l.2.2) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr ((hdLink_smono l.2.2).monotoneOn hx₁ hx₂ h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr ((hdLink_smono l.2.2).monotoneOn hx₂ hx₁ h))
  have hchg_nn : ∀ c : ↥S,
      0 ≤ (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
        (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c)) := by
    intro c
    have hc₁ := chargerFlowOfRoute_nonneg hf₁.1 c
    have hc₂ := chargerFlowOfRoute_nonneg hf₂.1 c
    rcases le_total (chargerFlowOfRoute f₁ c) (chargerFlowOfRoute f₂ c) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hdCharger_mono c hc₁ hc₂ h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (hdCharger_mono c hc₂ hc₁ h))
  have hsum_chg_nn : 0 ≤ ∑ c : ↥S,
      (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
        (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c)) :=
    Finset.sum_nonneg fun c _ ↦ hchg_nn c
  have hsum_link_zero : (∑ l : LinkId Q,
      (linkFlowOfRoute f₂ l.2.2 - linkFlowOfRoute f₁ l.2.2) *
        (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun l _ ↦ hlink_nn l)
  funext u v e
  have hl := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ hlink_nn l').mp
    hsum_link_zero ⟨u, v, e⟩ (Finset.mem_univ _)
  rcases mul_eq_zero.mp hl with hsub | hdsub
  · linarith
  · exact ((hdLink_smono e).injOn (linkFlowOfRoute_nonneg hf₂.1 u v e)
      (linkFlowOfRoute_nonneg hf₁.1 u v e) (sub_eq_zero.mp hdsub)).symm

/-- **Step 2 link-space equilibrium with calibrated BPR delays** (Section V-C): under positive
free-flow times and capacities, nonnegative BPR parameters `a e, b e ≥ 0`, monotone continuous
charger delays, and nonnegative demands with nonempty feasible route sets, there exist a `(CP)`
global minimizer `lf` and a decomposed Wardrop equilibrium `f` realizing `lf.totalLinkFlow` and
`lf.totalChargerFlow`; moreover, when `a e > 0` and `b e > 0`, `lf.totalLinkFlow` is the unique
link flow across all Wardrop equilibria. -/
theorem exists_bpr_linkFlow_minimizer_and_wardrop {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ}
    {O D : Fin N → V} {fft cap a b : TauCeti.Assignment Q ℝ}
    {dCharger : V → ℝ → ℝ} (benefit : Fin N → ℝ) {q : Fin N → AgentCategory → ℝ}
    (hfft : ∀ ⦃u v : V⦄ (e : Q u v), 0 < fft e)
    (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e)
    (ha : ∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ a e)
    (hb : ∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ b e)
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0))
    (hdCharger_cont : ∀ c : ↥S, ContinuousOn (dCharger c.1) (Set.Ici 0))
    (hq_nonneg : ∀ i t, 0 ≤ q i t)
    (hq_nonempty : ∀ i t, 0 < q i t → (feasibleRoutes Q S (O i) (D i) t).Nonempty) :
    ∃ (lf : LinkFlow Q S N) (f : RouteFlow Q S O D),
      IsFeasibleLinkFlow O D q lf ∧
      IsMinOn (cpObjective (bprLinkDelay fft cap a b) dCharger benefit)
        {lf' | IsFeasibleLinkFlow O D q lf'} lf ∧
      IsFeasibleRouteFlow q f ∧
      IsWardropEquilibrium (bprLinkDelay fft cap a b) dCharger benefit f ∧
      linkFlowOfRoute f = lf.totalLinkFlow ∧
      chargerFlowOfRoute f = lf.totalChargerFlow ∧
      ((∀ ⦃u v : V⦄ (e : Q u v), 0 < a e) →
        (∀ ⦃u v : V⦄ (e : Q u v), 0 < b e) →
        ∀ f' : RouteFlow Q S O D,
          IsFeasibleRouteFlow q f' →
          IsWardropEquilibrium (bprLinkDelay fft cap a b) dCharger benefit f' →
          linkFlowOfRoute f' = lf.totalLinkFlow) := by
  let dLink := bprLinkDelay fft cap a b
  have hdLink_pos : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 < dLink e x :=
    fun _ _ e _ hx ↦ bprDelay_pos (hfft e) (hcap e) (ha e) hx
  have hdLink_nn : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 ≤ dLink e x :=
    fun _ _ e _ hx ↦ (hdLink_pos e hx).le
  have hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0) :=
    fun _ _ e ↦ monotoneOn_bprDelay (hfft e).le (hcap e) (ha e) (hb e)
  have hdLink_cont : ∀ ⦃u v : V⦄ (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0) :=
    fun _ _ e ↦ continuousOn_bprDelay (hb e)
  obtain ⟨lf, hlf_feas, hlf_min⟩ := exists_linkFlow_minimizer benefit
    hdLink_nn hdLink_mono hdLink_cont hdCharger_mono hdCharger_cont hq_nonneg hq_nonempty
  obtain ⟨f, hf_feas, hchg_cat, hchg_tot, hlink_le, hpot_le⟩ :=
    exists_routeFlow_of_isFeasibleLinkFlow hlf_feas
  have hf_min : IsMinOn (extendedPotential dLink dCharger benefit)
      {g | IsFeasibleRouteFlow q g} f := by
    intro g hg
    change extendedPotential dLink dCharger benefit f ≤ extendedPotential dLink dCharger benefit g
    have h2 : cpObjective dLink dCharger benefit lf ≤
        cpObjective dLink dCharger benefit (routeFlowToLinkFlow g) :=
      hlf_min (isFeasibleLinkFlow_routeFlowToLinkFlow hg)
    rw [cpObjective_routeFlowToLinkFlow dLink dCharger benefit hg] at h2
    exact (hpot_le dLink dCharger benefit hdLink_nn hdLink_mono).trans h2
  have hf_eq := isWardropEquilibrium_of_isMinOn hdLink_cont hdCharger_cont hf_feas hf_min
  obtain ⟨hlink_eq, _⟩ := linkFlowOfRoute_eq_of_isMinOn_pos
    hdLink_pos hdLink_mono hdLink_cont hlf_min hf_feas hchg_cat hlink_le
  refine ⟨lf, f, hlf_feas, hlf_min, hf_feas, hf_eq, hlink_eq, hchg_tot, ?_⟩
  intro ha_pos hb_pos f' hf' heq'
  exact (bpr_wardrop_linkFlow_unique benefit hfft hcap ha_pos hb_pos
    hdCharger_mono hf_feas hf' hf_eq heq').symm.trans hlink_eq

end BPR

/-! ### Section 2: Constrained Least-Squares Route-Flow Recovery -/

section RouteRecovery

/-- Subset of candidate library indices belonging to OD pair `i` and agent category `t`
($\mathcal{R}_{i,t}$ in the Section V-D route-flow recovery program). -/
def routeSetOD {V : Type*} {Q : V → V → Type*} {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (i : Fin N) (t : AgentCategory) : Finset (Fin M) :=
  Finset.univ.filter (fun r ↦ (lib r).1 = i ∧ (lib r).2.1 = t)

theorem routeSetOD_def {V : Type*} {Q : V → V → Type*} {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (i : Fin N) (t : AgentCategory) :
    routeSetOD lib i t = Finset.univ.filter (fun r ↦ (lib r).1 = i ∧ (lib r).2.1 = t) := rfl

@[simp, grind =] theorem mem_routeSetOD {V : Type*} {Q : V → V → Type*} {S : Finset V}
    {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (i : Fin N) (t : AgentCategory) (r : Fin M) :
    r ∈ routeSetOD lib i t ↔ (lib r).1 = i ∧ (lib r).2.1 = t := by simp [routeSetOD_def]

/-- Subset of candidate library indices belonging to OD pair `i`, agent category `t`, and
charging station `c` ($\mathcal{R}_{i,t,c}$ in the Section V-D route-flow recovery program). -/
def routeSetCharger {V : Type*} [DecidableEq V] {Q : V → V → Type*} {S : Finset V}
    {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (i : Fin N) (t : AgentCategory) (c : ↥S) : Finset (Fin M) :=
  Finset.univ.filter
    (fun r ↦ (lib r).1 = i ∧ (lib r).2.1 = t ∧ (lib r).2.2.chargerNode = some c)

theorem routeSetCharger_def {V : Type*} [DecidableEq V] {Q : V → V → Type*} {S : Finset V}
    {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (i : Fin N) (t : AgentCategory) (c : ↥S) :
    routeSetCharger lib i t c = Finset.univ.filter
      (fun r ↦ (lib r).1 = i ∧ (lib r).2.1 = t ∧ (lib r).2.2.chargerNode = some c) := rfl

@[simp, grind =] theorem mem_routeSetCharger {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (i : Fin N) (t : AgentCategory) (c : ↥S) (r : Fin M) :
    r ∈ routeSetCharger lib i t c ↔
      (lib r).1 = i ∧ (lib r).2.1 = t ∧ (lib r).2.2.chargerNode = some c := by
  simp [routeSetCharger_def]

/-- Distinct `(i, t)` pairs index pairwise disjoint OD-category route sets. -/
theorem routeSetOD_disjoint {V : Type*} {Q : V → V → Type*} {S : Finset V} {N M : ℕ}
    {O D : Fin N → V} (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    {i₁ i₂ : Fin N} {t₁ t₂ : AgentCategory} (hne : i₁ ≠ i₂ ∨ t₁ ≠ t₂) :
    Disjoint (routeSetOD lib i₁ t₁) (routeSetOD lib i₂ t₂) := by
  rw [Finset.disjoint_left]; intro r hr₁ hr₂; rw [mem_routeSetOD] at hr₁ hr₂
  rcases hne with hi | ht
  · exact hi (hr₁.1.symm.trans hr₂.1)
  · exact ht (hr₁.2.symm.trans hr₂.2)

/-- The OD-category route sets `routeSetOD lib i t` partition the entire candidate library. -/
theorem biUnion_routeSetOD {V : Type*} {Q : V → V → Type*} {S : Finset V} {N M : ℕ}
    {O D : Fin N → V} (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i)) :
    Finset.univ.biUnion
      (fun i : Fin N ↦ Finset.univ.biUnion (fun t : AgentCategory ↦ routeSetOD lib i t)) =
      Finset.univ := by
  ext r; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_routeSetOD, iff_true]
  exact ⟨(lib r).1, (lib r).2.1, rfl, rfl⟩

/-- Any sum over the candidate library decomposes by `(i, t)` into sums over `routeSetOD`. -/
theorem sum_routeSetOD {V : Type*} {Q : V → V → Type*} {S : Finset V} {N M : ℕ}
    {O D : Fin N → V} (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (g : Fin M → ℝ) :
    (∑ i : Fin N, ∑ t : AgentCategory, ∑ r ∈ routeSetOD lib i t, g r) = ∑ r : Fin M, g r := by
  have hinner : ∀ i : Fin N,
      (∑ t : AgentCategory, ∑ r ∈ routeSetOD lib i t, g r) =
        ∑ r ∈ Finset.univ.biUnion (fun t : AgentCategory ↦ routeSetOD lib i t), g r := by
    intro i; symm
    exact Finset.sum_biUnion fun t₁ _ t₂ _ ht ↦ routeSetOD_disjoint lib (Or.inr ht)
  simp_rw [hinner]
  rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hi ↦ ?_), biUnion_routeSetOD]
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_univ,
    true_and, mem_routeSetOD]
  rintro r ⟨_, h1, _⟩ ⟨_, h2, _⟩; exact hi (h1.symm.trans h2)

/-- Every station-specific route set `routeSetCharger lib i t c` is contained in
`routeSetOD lib i t`. -/
theorem routeSetCharger_subset_routeSetOD {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (i : Fin N) (t : AgentCategory) (c : ↥S) :
    routeSetCharger lib i t c ⊆ routeSetOD lib i t := by
  intro r hr; rw [mem_routeSetCharger] at hr; exact (mem_routeSetOD lib i t r).mpr ⟨hr.1, hr.2.1⟩

/-- Distinct charging stations index pairwise disjoint route sets within each `(i, t)`. -/
theorem routeSetCharger_disjoint_of_ne {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (i : Fin N) (t : AgentCategory) {c₁ c₂ : ↥S} (hc : c₁ ≠ c₂) :
    Disjoint (routeSetCharger lib i t c₁) (routeSetCharger lib i t c₂) := by
  rw [Finset.disjoint_left]; intro r hr₁ hr₂; rw [mem_routeSetCharger] at hr₁ hr₂
  exact hc (Option.some.inj (hr₁.2.2.symm.trans hr₂.2.2))

/-- For an admissible candidate library, non-charging agents (`F1`) have no charger-visiting
routes (`routeSetCharger lib i .F1 c = ∅`). -/
theorem routeSetCharger_F1_eq_empty {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (hadm : ∀ r : Fin M, (lib r).2.2.isAllowedFor (lib r).2.1 = true)
    (i : Fin N) (c : ↥S) :
    routeSetCharger lib i .F1 c = ∅ := by
  ext r; simp only [mem_routeSetCharger, Finset.notMem_empty, iff_false, not_and]
  intro _ ht hnode; have hallow := hadm r; rw [ht, Route.isAllowedFor_F1] at hallow
  cases hr : (lib r).2.2 with
  | nonCharging p => rw [hr, Route.chargerNode_nonCharging] at hnode; cases hnode
  | charging v p₁ p₂ => rw [hr, Route.usesCharger_charging] at hallow; simp at hallow

/-- For an admissible candidate library, mandatory-charging routes (`F2`) partition across candidate
charging stations: `⋃_{c ∈ S} routeSetCharger lib i .F2 c = routeSetOD lib i .F2`. -/
theorem biUnion_routeSetCharger_F2 {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (hadm : ∀ r : Fin M, (lib r).2.2.isAllowedFor (lib r).2.1 = true)
    (i : Fin N) :
    Finset.univ.biUnion (fun c : ↥S ↦ routeSetCharger lib i .F2 c) = routeSetOD lib i .F2 := by
  ext r
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_routeSetCharger, mem_routeSetOD]
  constructor
  · rintro ⟨c, hi, ht, _⟩; exact ⟨hi, ht⟩
  · rintro ⟨hi, ht⟩; have hallow := hadm r; rw [ht, Route.isAllowedFor_F2] at hallow
    cases hr : (lib r).2.2 with
    | nonCharging p => rw [hr, Route.usesCharger_nonCharging] at hallow; simp at hallow
    | charging v p₁ p₂ => exact ⟨v, hi, ht, Route.chargerNode_charging v p₁ p₂⟩

/-- For an admissible candidate library, summing over `routeSetCharger lib i .F2 c` across all
stations `c : ↥S` recovers the full `F2` OD route sum over `routeSetOD lib i .F2`. -/
theorem sum_routeSetCharger_F2 {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (hadm : ∀ r : Fin M, (lib r).2.2.isAllowedFor (lib r).2.1 = true)
    (i : Fin N) (g : Fin M → ℝ) :
    (∑ c : ↥S, ∑ r ∈ routeSetCharger lib i .F2 c, g r) = ∑ r ∈ routeSetOD lib i .F2, g r := by
  rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hc ↦ routeSetCharger_disjoint_of_ne lib i .F2 hc),
    biUnion_routeSetCharger_F2 lib hadm i]

/-- Feasibility predicate for the constrained least-squares route-flow recovery problem
(Section V-D): nonnegativity of route flows, OD-category demand conservation over `routeSetOD`,
and station-level charger flow conservation over `routeSetCharger`. -/
def IsFeasibleRouteRecovery {V : Type*} [DecidableEq V] {Q : V → V → Type*} {S : Finset V}
    {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (q : Fin N → AgentCategory → ℝ) (qChg : Fin N → AgentCategory → ↥S → ℝ)
    (fVec : Fin M → ℝ) : Prop :=
  (∀ r : Fin M, 0 ≤ fVec r) ∧
    (∀ (i : Fin N) (t : AgentCategory), ∑ r ∈ routeSetOD lib i t, fVec r = q i t) ∧
    (∀ (i : Fin N) (t : AgentCategory) (c : ↥S),
      ∑ r ∈ routeSetCharger lib i t c, fVec r = qChg i t c)

theorem isFeasibleRouteRecovery_def {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (q : Fin N → AgentCategory → ℝ) (qChg : Fin N → AgentCategory → ↥S → ℝ)
    (fVec : Fin M → ℝ) :
    IsFeasibleRouteRecovery lib q qChg fVec ↔
      (∀ r : Fin M, 0 ≤ fVec r) ∧
        (∀ (i : Fin N) (t : AgentCategory), ∑ r ∈ routeSetOD lib i t, fVec r = q i t) ∧
        (∀ (i : Fin N) (t : AgentCategory) (c : ↥S),
          ∑ r ∈ routeSetCharger lib i t c, fVec r = qChg i t c) := Iff.rfl

theorem isFeasibleRouteRecovery_iff {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (q : Fin N → AgentCategory → ℝ) (qChg : Fin N → AgentCategory → ↥S → ℝ)
    (fVec : Fin M → ℝ) :
    IsFeasibleRouteRecovery lib q qChg fVec ↔
      (∀ r : Fin M, 0 ≤ fVec r) ∧
        (∀ (i : Fin N) (t : AgentCategory), ∑ r ∈ routeSetOD lib i t, fVec r = q i t) ∧
        (∀ (i : Fin N) (t : AgentCategory) (c : ↥S),
          ∑ r ∈ routeSetCharger lib i t c, fVec r = qChg i t c) := Iff.rfl

section RecoveryAccessors

variable {V : Type*} [DecidableEq V] {Q : V → V → Type*} {S : Finset V} {N M : ℕ}
  {O D : Fin N → V} {lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i)}
  {q : Fin N → AgentCategory → ℝ} {qChg : Fin N → AgentCategory → ↥S → ℝ} {fVec : Fin M → ℝ}

theorem IsFeasibleRouteRecovery.nonneg (h : IsFeasibleRouteRecovery lib q qChg fVec)
    (r : Fin M) : 0 ≤ fVec r := h.1 r

theorem IsFeasibleRouteRecovery.sum_od (h : IsFeasibleRouteRecovery lib q qChg fVec)
    (i : Fin N) (t : AgentCategory) : ∑ r ∈ routeSetOD lib i t, fVec r = q i t := h.2.1 i t

theorem IsFeasibleRouteRecovery.sum_charger (h : IsFeasibleRouteRecovery lib q qChg fVec)
    (i : Fin N) (t : AgentCategory) (c : ↥S) :
    ∑ r ∈ routeSetCharger lib i t c, fVec r = qChg i t c := h.2.2 i t c

/-- Under an admissible library, any feasible recovery vector forces zero `F1` charger demand. -/
theorem IsFeasibleRouteRecovery.charger_F1_eq_zero
    (h : IsFeasibleRouteRecovery lib q qChg fVec)
    (hadm : ∀ r : Fin M, (lib r).2.2.isAllowedFor (lib r).2.1 = true)
    (i : Fin N) (c : ↥S) : qChg i .F1 c = 0 := by
  rw [← h.sum_charger i .F1 c, routeSetCharger_F1_eq_empty lib hadm i c, Finset.sum_empty]

/-- Under an admissible library, any feasible recovery vector satisfies
`∑ c, qChg i .F2 c = q i .F2`. -/
theorem IsFeasibleRouteRecovery.sum_charger_F2
    (h : IsFeasibleRouteRecovery lib q qChg fVec)
    (hadm : ∀ r : Fin M, (lib r).2.2.isAllowedFor (lib r).2.1 = true)
    (i : Fin N) : (∑ c : ↥S, qChg i .F2 c) = q i .F2 := by
  simp_rw [← h.sum_charger i .F2]
  rw [sum_routeSetCharger_F2 lib hadm i fVec, h.sum_od i .F2]

/-- Any feasible recovery vector satisfies `∑ c, qChg i t c ≤ q i t` for every `(i, t)`. -/
theorem IsFeasibleRouteRecovery.sum_charger_le
    (h : IsFeasibleRouteRecovery lib q qChg fVec)
    (i : Fin N) (t : AgentCategory) : (∑ c : ↥S, qChg i t c) ≤ q i t := by
  simp_rw [← h.sum_charger i t]
  rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hc ↦ routeSetCharger_disjoint_of_ne lib i t hc)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.biUnion_subset.mpr fun c _ ↦ routeSetCharger_subset_routeSetOD lib i t c)
    (fun r _ _ ↦ h.nonneg r)).trans_eq (h.sum_od i t)

end RecoveryAccessors

/-- Squared `L²` link-flow residual objective `‖R f - x*‖₂²` for route-flow recovery
(Section V-D). -/
def routeRecoveryObj {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {M : ℕ} (R : LinkId Q → Fin M → ℝ) (xStar : LinkId Q → ℝ) (fVec : Fin M → ℝ) : ℝ :=
  ∑ l : LinkId Q, (routeLinkMul R fVec l - xStar l) ^ 2

theorem routeRecoveryObj_def {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {M : ℕ} (R : LinkId Q → Fin M → ℝ) (xStar : LinkId Q → ℝ) (fVec : Fin M → ℝ) :
    routeRecoveryObj R xStar fVec = ∑ l : LinkId Q, (routeLinkMul R fVec l - xStar l) ^ 2 := rfl

/-- `routeRecoveryObj R xStar fVec` equals the squared Euclidean `L²` norm of the residual vector
`R f - x*` in `EuclideanSpace ℝ (LinkId Q)`. -/
theorem routeRecoveryObj_eq_norm_sq {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {M : ℕ} (R : LinkId Q → Fin M → ℝ) (xStar : LinkId Q → ℝ)
    (fVec : Fin M → ℝ) :
    routeRecoveryObj R xStar fVec =
      ‖(WithLp.toLp 2 (fun l ↦ routeLinkMul R fVec l - xStar l) :
        EuclideanSpace ℝ (LinkId Q))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, routeRecoveryObj_def]

/-- `routeRecoveryObj R xStar fVec` equals the squared Euclidean distance between `R f` and `x*`
in `EuclideanSpace ℝ (LinkId Q)`. -/
theorem routeRecoveryObj_eq_dist_sq {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {M : ℕ} (R : LinkId Q → Fin M → ℝ) (xStar : LinkId Q → ℝ)
    (fVec : Fin M → ℝ) :
    routeRecoveryObj R xStar fVec =
      dist (WithLp.toLp 2 (routeLinkMul R fVec) : EuclideanSpace ℝ (LinkId Q))
        (WithLp.toLp 2 xStar) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, routeRecoveryObj_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Real.dist_eq, sq_abs]

/-- The least-squares route-flow recovery objective is always nonnegative. -/
theorem routeRecoveryObj_nonneg {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {M : ℕ} (R : LinkId Q → Fin M → ℝ) (xStar : LinkId Q → ℝ)
    (fVec : Fin M → ℝ) :
    0 ≤ routeRecoveryObj R xStar fVec := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The route-flow recovery objective vanishes iff `R fVec = xStar` on every directed link. -/
theorem routeRecoveryObj_eq_zero_iff {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {M : ℕ} (R : LinkId Q → Fin M → ℝ) (xStar : LinkId Q → ℝ)
    (fVec : Fin M → ℝ) :
    routeRecoveryObj R xStar fVec = 0 ↔ ∀ l : LinkId Q, routeLinkMul R fVec l = xStar l := by
  rw [routeRecoveryObj_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_imp_iff, sq_eq_zero_iff, sub_eq_zero]

/-- The feasible set of the constrained route-flow recovery program (Section V-D) is convex. -/
theorem convex_isFeasibleRouteRecovery {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (q : Fin N → AgentCategory → ℝ) (qChg : Fin N → AgentCategory → ↥S → ℝ) :
    Convex ℝ {fVec : Fin M → ℝ | IsFeasibleRouteRecovery lib q qChg fVec} := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  refine ⟨fun r ↦ add_nonneg (mul_nonneg ha (hf₁.nonneg r)) (mul_nonneg hb (hf₂.nonneg r)),
    fun i t ↦ ?_, fun i t c ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf₁.sum_od i t, hf₂.sum_od i t]
    calc a * q i t + b * q i t = (a + b) * q i t := by ring
      _ = q i t := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf₁.sum_charger i t c, hf₂.sum_charger i t c]
    calc a * qChg i t c + b * qChg i t c = (a + b) * qChg i t c := by ring
      _ = qChg i t c := by rw [hab, one_mul]

/-- The least-squares route-flow recovery objective `fVec ↦ ‖R fVec - x*‖₂²` is convex on `ℝ^M`.
-/
theorem convexOn_routeRecoveryObj {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {M : ℕ} (R : LinkId Q → Fin M → ℝ) (xStar : LinkId Q → ℝ) :
    ConvexOn ℝ Set.univ (routeRecoveryObj R xStar) := by
  refine ⟨convex_univ, fun f₁ _ f₂ _ a b ha hb hab ↦ ?_⟩
  simp only [routeRecoveryObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hmul : routeLinkMul R (a • f₁ + b • f₂) l =
      a * routeLinkMul R f₁ l + b * routeLinkMul R f₂ l := by
    simp only [routeLinkMul_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r _ ↦ by ring) (Finset.sum_congr rfl fun r _ ↦ by ring)
  have hdiff : routeLinkMul R (a • f₁ + b • f₂) l - xStar l =
      a * (routeLinkMul R f₁ l - xStar l) + b * (routeLinkMul R f₂ l - xStar l) := by
    rw [hmul]
    calc a * routeLinkMul R f₁ l + b * routeLinkMul R f₂ l - xStar l
        = a * routeLinkMul R f₁ l + b * routeLinkMul R f₂ l - (a + b) * xStar l := by
            rw [hab, one_mul]
      _ = a * (routeLinkMul R f₁ l - xStar l) + b * (routeLinkMul R f₂ l - xStar l) := by ring
  rw [hdiff]
  set u := routeLinkMul R f₁ l - xStar l; set v := routeLinkMul R f₂ l - xStar l
  have hsq : 0 ≤ a * b * (u - v) ^ 2 := by positivity
  have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
      (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
  linarith [show (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2
    by ring]

private lemma continuous_finset_sum_method {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      convert (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) using 1
      ext x; exact Finset.sum_insert ha

/-- **Existence of an optimal route-flow recovery vector** (Section V-D): whenever the feasible
polytope `{fVec | IsFeasibleRouteRecovery lib q qChg fVec}` is nonempty, it is compact and
`routeRecoveryObj R xStar` attains a global minimum on it. -/
theorem exists_routeRecovery_minimizer {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (q : Fin N → AgentCategory → ℝ) (qChg : Fin N → AgentCategory → ↥S → ℝ)
    (R : LinkId Q → Fin M → ℝ) (xStar : LinkId Q → ℝ)
    (hne : {fVec : Fin M → ℝ | IsFeasibleRouteRecovery lib q qChg fVec}.Nonempty) :
    ∃ fStar : Fin M → ℝ,
      IsFeasibleRouteRecovery lib q qChg fStar ∧
      IsMinOn (routeRecoveryObj R xStar)
        {fVec : Fin M → ℝ | IsFeasibleRouteRecovery lib q qChg fVec} fStar := by
  let box : Set (Fin M → ℝ) := {fVec | ∀ r : Fin M, fVec r ∈ Set.Icc 0 (q (lib r).1 (lib r).2.1)}
  have hbox : IsCompact box := isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hsub : {fVec : Fin M → ℝ | IsFeasibleRouteRecovery lib q qChg fVec} ⊆ box := by
    intro fVec hf r
    exact ⟨hf.nonneg r, (Finset.single_le_sum (fun r' _ ↦ hf.nonneg r')
      ((mem_routeSetOD lib _ _ r).mpr ⟨rfl, rfl⟩)).trans_eq (hf.sum_od (lib r).1 (lib r).2.1)⟩
  have hproj : ∀ r : Fin M, Continuous (fun fVec : Fin M → ℝ ↦ fVec r) := fun r ↦ by fun_prop
  have hclosed : IsClosed {fVec : Fin M → ℝ | IsFeasibleRouteRecovery lib q qChg fVec} := by
    have heq : {fVec : Fin M → ℝ | IsFeasibleRouteRecovery lib q qChg fVec} =
        ((⋂ r : Fin M, {fVec : Fin M → ℝ | 0 ≤ fVec r}) ∩
          (⋂ (i : Fin N) (t : AgentCategory),
            {fVec : Fin M → ℝ | ∑ r ∈ routeSetOD lib i t, fVec r = q i t})) ∩
          (⋂ (i : Fin N) (t : AgentCategory) (c : ↥S),
            {fVec : Fin M → ℝ | ∑ r ∈ routeSetCharger lib i t c, fVec r = qChg i t c}) := by
      ext fVec; simp only [Set.mem_ofPred_eq, isFeasibleRouteRecovery_iff, Set.mem_inter_iff,
        Set.mem_iInter, and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun r ↦ isClosed_le continuous_const (hproj r)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
        isClosed_eq (continuous_finset_sum_method _ fun r _ ↦ hproj r) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ isClosed_iInter fun c ↦
        isClosed_eq (continuous_finset_sum_method _ fun r _ ↦ hproj r) continuous_const)
  have hcont : Continuous (routeRecoveryObj R xStar) := by
    unfold routeRecoveryObj
    refine continuous_finset_sum_method _ fun l _ ↦ ?_
    have hmul : Continuous (fun fVec : Fin M → ℝ ↦ routeLinkMul R fVec l) := by
      simp only [routeLinkMul_def]
      exact continuous_finset_sum_method _ fun r _ ↦ continuous_const.mul (hproj r)
    exact (hmul.sub continuous_const).pow 2
  exact (hbox.of_isClosed_subset hclosed hsub).exists_isMinOn hne hcont.continuousOn

private lemma chargerWeight_eq_ite_chargerNode {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {o d : V} (r : Route Q S o d) (c : ↥S) :
    r.chargerWeight c = if r.chargerNode = some c then 1 else 0 := by
  cases r with | nonCharging p => simp | charging v p₁ p₂ => simp

/-- Auxiliary index-transport identity summing over `routeSetOD` for a bijective route library. -/
theorem sum_routeSetOD_eq {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M ≃ Σ i : Fin N, Σ t : AgentCategory, ↥(feasibleRoutes Q S (O i) (D i) t))
    (i : Fin N) (t : AgentCategory)
    (h : (Σ i : Fin N, Σ _ : AgentCategory, Route Q S (O i) (D i)) → ℝ) :
    (∑ m ∈ routeSetOD (fun m ↦ ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩) i t,
      h ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩) =
      ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, h ⟨i, t, r⟩ := by
  symm; rw [← Finset.sum_coe_sort (feasibleRoutes Q S (O i) (D i) t)]
  refine Finset.sum_nbij (fun r ↦ lib.symm ⟨i, t, r⟩)
    (fun r _ ↦ (mem_routeSetOD _ i t _).mpr (by rw [lib.apply_symm_apply]; exact ⟨rfl, rfl⟩))
    (fun r₁ _ r₂ _ h ↦
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (lib.symm.injective h)).2)).2)
    (fun m hm ↦ ?_) (fun r _ ↦ by rw [lib.apply_symm_apply])
  rw [Finset.mem_coe, mem_routeSetOD] at hm; rcases hm with ⟨hi, ht⟩
  rcases hlib : lib m with ⟨i', t', r'⟩; rw [hlib] at hi ht; dsimp only at hi ht; subst hi ht
  exact ⟨r', Finset.mem_univ _, by dsimp only; rw [← hlib, lib.symm_apply_apply]⟩

/-- Auxiliary index-transport identity summing over `routeSetCharger` for a bijective route
library. -/
theorem sum_routeSetCharger_eq {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M ≃ Σ i : Fin N, Σ t : AgentCategory, ↥(feasibleRoutes Q S (O i) (D i) t))
    (i : Fin N) (t : AgentCategory) (c : ↥S)
    (h : (Σ i : Fin N, Σ _ : AgentCategory, Route Q S (O i) (D i)) → ℝ) :
    (∑ m ∈ routeSetCharger (fun m ↦ ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩) i t c,
      h ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩) =
      ∑ r ∈ (feasibleRoutes Q S (O i) (D i) t).filter (fun r ↦ r.chargerNode = some c),
        h ⟨i, t, r⟩ := by
  have hfilt : routeSetCharger (fun m ↦ ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩) i t c =
      (routeSetOD (fun m ↦ ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩) i t).filter
        (fun m ↦ (lib m).2.2.1.chargerNode = some c) := by
    ext m; simp only [mem_routeSetCharger, Finset.mem_filter, mem_routeSetOD, and_assoc]
  rw [hfilt, Finset.sum_filter, Finset.sum_filter]
  exact sum_routeSetOD_eq lib i t (fun x ↦ if x.2.2.chargerNode = some c then h x else 0)

/-- **Exact zero-residual route-flow recovery from optimal `(CP)` link flows**: when `lib`
bijectively enumerates all feasible `(i, t, r)` triples, any optimal `(CP)` link flow `lf` (under
strictly positive, monotone, continuous link delays) decomposes into a feasible route-recovery
vector `fVec` matching `q` and `lf.chargerDemand` with zero `L²` link-flow residual
(`routeRecoveryObj = 0`). -/
theorem exists_exact_routeRecovery_of_isMinOn_pos
    {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M ≃ Σ i : Fin N, Σ t : AgentCategory, ↥(feasibleRoutes Q S (O i) (D i) t))
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {lf : LinkFlow Q S N}
    (hdLink_pos : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 < dLink e x)
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdLink_cont : ∀ ⦃u v : V⦄ (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0))
    (hlf : IsFeasibleLinkFlow O D q lf)
    (hmin : IsMinOn (cpObjective dLink dCharger benefit) {lf' | IsFeasibleLinkFlow O D q lf'} lf) :
    let libCand : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i) :=
      fun m ↦ ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩
    ∃ fVec : Fin M → ℝ,
      IsFeasibleRouteRecovery libCand q lf.chargerDemand fVec ∧
      routeRecoveryObj (routeLinkMatrix libCand) (fun l ↦ lf.totalLinkFlow l.2.2) fVec = 0 := by
  dsimp only
  let libCand : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i) :=
    fun m ↦ ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩
  obtain ⟨f, hf_feas, hchg_cat, _, hlink_le, _⟩ := exists_routeFlow_of_isFeasibleLinkFlow hlf
  obtain ⟨hlink_eq, _⟩ := linkFlowOfRoute_eq_of_isMinOn_pos
    hdLink_pos hdLink_mono hdLink_cont hmin hf_feas hchg_cat hlink_le
  let fVec : Fin M → ℝ := fun m ↦ f (lib m).1 (lib m).2.1 (lib m).2.2.1
  have hsum_od : ∀ (i : Fin N) (t : AgentCategory), ∑ m ∈ routeSetOD libCand i t, fVec m = q i t :=
    fun i t ↦ (sum_routeSetOD_eq lib i t (fun x ↦ f x.1 x.2.1 x.2.2)).trans (hf_feas.sum_eq i t)
  have hsum_chg : ∀ (i : Fin N) (t : AgentCategory) (c : ↥S),
      ∑ m ∈ routeSetCharger libCand i t c, fVec m = lf.chargerDemand i t c := by
    intro i t c
    rw [sum_routeSetCharger_eq lib i t c (fun x ↦ f x.1 x.2.1 x.2.2), ← hchg_cat i t c,
      chargerFlowOfRouteByCat_def]
    simp_rw [chargerWeight_eq_ite_chargerNode, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hres :
      routeRecoveryObj (routeLinkMatrix libCand) (fun l ↦ lf.totalLinkFlow l.2.2) fVec = 0 := by
    rw [routeRecoveryObj_eq_zero_iff]; intro l
    rw [← hlink_eq, linkFlowOfRoute_eq_routeLinkMul lib f l]
  exact ⟨fVec, ⟨fun m ↦ hf_feas.nonneg _ _ _, hsum_od, hsum_chg⟩, hres⟩

end RouteRecovery

end Papers.arxiv_2512_12081
