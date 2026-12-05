module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng You, "Robust Synchronization of
   Time-Fractional Memristive Hopfield Neural Networks", arXiv:2510.20949v2,
   https://arxiv.org/abs/2510.20949v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20949.EnergyEstimates

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay

/-!
# Global Existence, Uniqueness, and Dissipative Dynamics of fmHHNNs

Formalizes Theorems 3.1 and 3.2 of Yuncheng You, *Robust Synchronization of Time-Fractional
Memristive Hopfield Neural Networks* (`arXiv:2510.20949`):

1. **Theorem 3.1** (`\label{T1}`): global existence and uniqueness of solutions
   $g(t; g^0)$, $t \in [0, \infty)$, for every initial state $g^0 \in X$.
2. **Theorem 3.2** (`\label{T2}`, `\eqref{Br}`, `\eqref{M}`, `\eqref{Mb}`, `\eqref{sb}`):
   explicit absorbing ball $B_\alpha^*$ in the $(u_1, \dots, u_m, \rho)$ state space, full-state
   absorbing set $\widetilde{B}_\alpha^* \subset X$, and global dissipativity.

## Main declarations

- `Papers.«arxiv-2510.20949».existsUnique_global_network_solution`,
  `Papers.«arxiv-2510.20949».globalNetworkSolution`,
  `Papers.«arxiv-2510.20949».globalNetworkSolution_spec`,
  `Papers.«arxiv-2510.20949».globalNetworkSolution_unique`: **Theorem 3.1** (`\label{T1}`), unique
  global solution on $[0, \infty)$ for every initial state $g^0$.
- `Papers.«arxiv-2510.20949».absorbingBall`,
  `Papers.«arxiv-2510.20949».fullStateAbsorbingSet`,
  `Papers.«arxiv-2510.20949».eventually_in_absorbingBall`,
  `Papers.«arxiv-2510.20949».exists_absorbing_set_network`,
  `Papers.«arxiv-2510.20949».exists_full_absorbing_set_network`,
  `Papers.«arxiv-2510.20949».globallyDissipative_network`: **Theorem 3.2** (`\label{T2}`),
  explicit absorbing set $B_\alpha^*$ and global dissipativity.

## Source correspondence

* `arXiv:2510.20949`
  (`arXiv:2510.20949`, compiled lines 385–510):
  - `\label{T1}` (lines 385–477): `existsUnique_global_network_solution`,
    `globalNetworkSolution`, `globalNetworkSolution_spec`, `globalNetworkSolution_unique`.
  - `\label{T2}` (`\eqref{Br}`, `\eqref{M}`, `\eqref{Mb}`, `\eqref{sb}`, lines 481–510):
    `absorbingBall`, `fullStateAbsorbingSet`, `eventually_in_absorbingBall`,
    `exists_absorbing_set_network`, `exists_full_absorbing_set_network`,
    `globallyDissipative_network`.

## Formalization notes

Theorem 3.2 (`\label{T2}`, lines 481–510) establishes uniform ultimate absorption into $B_\alpha^*$
across every bounded set $B \subset X = \mathbb{R}^{m(1+m)+1}$ of full initial states $(u^0, w^0,
\rho^0)$ (so that $W_0(w^0)$ is bounded on $B$). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set
open scoped Topology

namespace Papers.arxiv_2510_20949

/-! ### Theorem 3.1: Global Existence and Uniqueness (`\label{T1}`) -/

section GlobalExistence

/-- **Theorem 3.1** (`\label{T1}`, lines 385–387): under `StandingAssumptions` (`\eqref{Asp}`),
for any interneuron coupling strength $P \ge 0$ and any initial state $g^0 \in X =
\mathrm{NetworkState}\; m$, there exists a unique global Caputo solution $g(t; g^0)$,
$t \in [0, \infty)$, to the fmHHNN initial value problem `\eqref{pb}` / `\eqref{Meq}`. -/
theorem existsUnique_global_network_solution {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P) (g₀ : NetworkState m) :
    ∃ g : ℝ → NetworkState m, IsGlobalNetworkSolution p P g₀ g ∧
      ∀ g' : ℝ → NetworkState m, IsGlobalNetworkSolution p P g₀ g' → EqOn g' g (Ici 0) := by
  let V₀ : ℝ := ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 + g₀.2.2 ^ 2
  let minC : ℝ := min p.lyapunovWeight 1
  have hminC_pos : 0 < minC := lt_min hp.lyapunovWeight_pos zero_lt_one
  let W₀ : ℝ := initialWeightNorm g₀.2.1
  let Q_ur : ℝ := (V₀ + (p.lyapunovRhs W₀ / p.lyapunovDecay) * Real.Gamma p.alpha) / minC
  let Q_w : ℝ := W₀ ^ 2 + (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha
  let B_unif : ℝ := Real.sqrt (max Q_ur 0) + Real.sqrt (max Q_w 0) + 1
  have hB_const : MonotoneOn (fun _ : ℝ ↦ B_unif) (Ici 0) := fun _ _ _ _ _ ↦ le_rfl
  refine existsUnique_globalCaputoSolution_of_dissipative_bound hp.alpha_pos hp.alpha_lt_one
    (locallyLipschitz_networkVectorField hp P) hB_const fun S hS g hv t ht ↦ ?_
  rcases eq_or_lt_of_le hS with rfl | hS_pos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hv.init]
    have h1 : ‖g₀.1‖ ≤ Real.sqrt (max Q_ur 0) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ((le_max_left Q_ur 0).trans' ?_)
      have hle : minC * g₀.1 i ^ 2 ≤ V₀ := by
        calc minC * g₀.1 i ^ 2 ≤ p.lyapunovWeight * g₀.1 i ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
          _ ≤ ∑ j : Fin m, p.lyapunovWeight * g₀.1 j ^ 2 :=
              Finset.single_le_sum (fun j _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
                (Finset.mem_univ i)
          _ ≤ V₀ := le_add_of_nonneg_right (sq_nonneg _)
      have hterm_nn : 0 ≤ (p.lyapunovRhs W₀ / p.lyapunovDecay) * Real.Gamma p.alpha :=
        mul_nonneg (div_nonneg (hp.lyapunovRhs_nonneg (initialWeightNorm_nonneg _))
          hp.lyapunovDecay_pos.le) (Real.Gamma_pos_of_pos hp.alpha_pos).le
      exact (le_div_iff₀' hminC_pos).mpr (by linarith)
    have h2 : ‖g₀.2.1‖ ≤ Real.sqrt (max Q_w 0) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ((le_max_left Q_w 0).trans' ?_)
      have hsq_le : g₀.2.1 i j ^ 2 ≤ W₀ ^ 2 :=
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (g₀.2.1 i k)) (Finset.mem_univ j)).trans
          (sum_row_sq_le_initialWeightNorm_sq g₀.2.1 i)
      have hterm_nn : 0 ≤ (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha := by
        have := hp.lamMax_nonneg; have := hp.actBound_nonneg; have := hp.cMin_pos
        have := (Real.Gamma_pos_of_pos hp.alpha_pos).le; positivity
      linarith
    have h3 : ‖g₀.2.2‖ ≤ Real.sqrt (max Q_ur 0) := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ((le_max_left Q_ur 0).trans' ?_)
      have hle : minC * g₀.2.2 ^ 2 ≤ V₀ := by
        calc minC * g₀.2.2 ^ 2 ≤ 1 * g₀.2.2 ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
          _ = g₀.2.2 ^ 2 := one_mul _
          _ ≤ V₀ := le_add_of_nonneg_left
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
      have hterm_nn : 0 ≤ (p.lyapunovRhs W₀ / p.lyapunovDecay) * Real.Gamma p.alpha :=
        mul_nonneg (div_nonneg (hp.lyapunovRhs_nonneg (initialWeightNorm_nonneg _))
          hp.lyapunovDecay_pos.le) (Real.Gamma_pos_of_pos hp.alpha_pos).le
      exact (le_div_iff₀' hminC_pos).mpr (by linarith)
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (h1.trans (by linarith [Real.sqrt_nonneg (max Q_w 0)]))
      (max_le (h2.trans (by linarith [Real.sqrt_nonneg (max Q_ur 0)]))
        (h3.trans (by linarith [Real.sqrt_nonneg (max Q_w 0)])))
  · have hw_b := (weight_sq_bound_of_volterra hp hS_pos hv).1
    have hur_b := neuron_memristor_gronwall_bound hp hP hS_pos hv ht
    have hV0_nn : 0 ≤ V₀ :=
      add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
        (sq_nonneg _)
    have hrat_le : Real.Gamma (1 + p.alpha) /
        (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha) ≤ 1 := by
      have hG := Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos] : 0 < 1 + p.alpha)
      have hld := hp.lyapunovDecay_pos
      have hrp := Real.rpow_nonneg ht.1 p.alpha
      rw [div_le_one (by positivity)]
      linarith [mul_nonneg hld.le hrp]
    have hur_sq_le : ∑ i : Fin m, (g t).1 i ^ 2 + (g t).2.2 ^ 2 ≤ Q_ur := by
      rw [le_div_iff₀' hminC_pos]
      have h1 : V₀ * (Real.Gamma (1 + p.alpha) /
          (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha)) ≤ V₀ :=
        mul_le_of_le_one_right hV0_nn hrat_le
      dsimp [V₀, minC, W₀] at h1 ⊢
      linarith
    have hu_norm : ‖(g t).1‖ ≤ Real.sqrt (max Q_ur 0) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ((le_max_left Q_ur 0).trans' ?_)
      exact ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ((g t).1 j)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (sq_nonneg _))).trans hur_sq_le
    have hrho_norm : ‖(g t).2.2‖ ≤ Real.sqrt (max Q_ur 0) := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ((le_max_left Q_ur 0).trans' ?_)
      exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg ((g t).1 j))).trans
        hur_sq_le
    have hw_norm : ‖(g t).2.1‖ ≤ Real.sqrt (max Q_w 0) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ((le_max_left Q_w 0).trans' ?_)
      have hsq_le : g₀.2.1 i j ^ 2 ≤ W₀ ^ 2 :=
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (g₀.2.1 i k)) (Finset.mem_univ j)).trans
          (sum_row_sq_le_initialWeightNorm_sq g₀.2.1 i)
      have hG_le : p.decayProfile t ≤ 1 := hp.decayProfile_le_one ht.1
      have hG_nn : 0 ≤ p.decayProfile t := (hp.decayProfile_pos ht.1).le
      calc (g t).2.1 i j ^ 2
          ≤ g₀.2.1 i j ^ 2 * p.decayProfile t +
              (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha := hw_b i j t ht
        _ ≤ W₀ ^ 2 * 1 +
              (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha := by
            gcongr
        _ = Q_w := by dsimp [Q_w]; ring
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (hu_norm.trans (by linarith [Real.sqrt_nonneg (max Q_w 0)]))
      (max_le (hw_norm.trans (by linarith [Real.sqrt_nonneg (max Q_ur 0)]))
        (hrho_norm.trans (by linarith [Real.sqrt_nonneg (max Q_w 0)])))

/-- Canonical global Caputo solution $g(\cdot; g^0)$ on $[0, \infty)$ produced by Theorem 3.1
(`existsUnique_global_network_solution`). -/
noncomputable def globalNetworkSolution {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P) (g₀ : NetworkState m) :
    ℝ → NetworkState m :=
  Classical.choose (existsUnique_global_network_solution hp hP g₀)

theorem globalNetworkSolution_spec {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P) (g₀ : NetworkState m) :
    IsGlobalNetworkSolution p P g₀ (globalNetworkSolution hp hP g₀) :=
  (Classical.choose_spec (existsUnique_global_network_solution hp hP g₀)).1

theorem globalNetworkSolution_unique {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P) (g₀ : NetworkState m)
    {g' : ℝ → NetworkState m} (hg' : IsGlobalNetworkSolution p P g₀ g') :
    EqOn g' (globalNetworkSolution hp hP g₀) (Ici 0) :=
  (Classical.choose_spec (existsUnique_global_network_solution hp hP g₀)).2 g' hg'

end GlobalExistence

/-! ### Theorem 3.2: Absorbing Set and Global Dissipativity (`\label{T2}`) -/

section Dissipativity

/-- Absorbing ball $B_\alpha^* = \{(u, \rho) \in \mathbb{R}^{m + 1} : \sum_{i=1}^m u_i^2 +
\rho^2 \le M(\alpha)\}$ in the neuron-memristor state space (`\eqref{Br}`, line 484). -/
def absorbingBall {m : ℕ} [NeZero m] (p : FmHHNNParams m) : Set ((Fin m → ℝ) × ℝ) :=
  {ur | ∑ i : Fin m, ur.1 i ^ 2 + ur.2 ^ 2 ≤ p.absorbingRadiusSq}

/-- Full-state absorbing set $\widetilde{B}_\alpha^* \subset X = \mathrm{NetworkState}\; m$
combining $B_\alpha^*$ for $(u, \rho)$ with the asymptotic synaptic weight ball
$w_{ij}^2 \le 1 + \frac{\lambda^2 \beta^4}{c^2} \Gamma(\alpha)$. -/
noncomputable def fullStateAbsorbingSet {m : ℕ} [NeZero m] (p : FmHHNNParams m) :
    Set (NetworkState m) :=
  {g | ((g.1, g.2.2) ∈ absorbingBall p) ∧
    ∀ i j : Fin m, g.2.1 i j ^ 2 ≤
      1 + (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha}

theorem isBounded_absorbingBall {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) :
    Bornology.IsBounded (absorbingBall p) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : (Fin m → ℝ) × ℝ)]
  refine ⟨Real.sqrt p.absorbingRadiusSq, fun ur hur ↦ ?_⟩
  have hM_nn : 0 ≤ p.absorbingRadiusSq := zero_le_one.trans hp.absorbingRadiusSq_ge_one
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    exact ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (ur.1 j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (sq_nonneg _))).trans hur
  · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg (ur.1 j))).trans hur

theorem isBounded_fullStateAbsorbingSet {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) :
    Bornology.IsBounded (fullStateAbsorbingSet p) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : NetworkState m)]
  let Rw : ℝ := 1 + (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha
  have hM_nn : 0 ≤ p.absorbingRadiusSq := zero_le_one.trans hp.absorbingRadiusSq_ge_one
  have hRw_nn : 0 ≤ Rw := by
    have := hp.lamMax_nonneg; have := hp.actBound_nonneg; have := hp.cMin_pos
    have := (Real.Gamma_pos_of_pos hp.alpha_pos).le; positivity
  refine ⟨max (Real.sqrt p.absorbingRadiusSq) (Real.sqrt Rw), fun g hg ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (le_max_left _ _)
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (((Finset.single_le_sum (fun j _ ↦ sq_nonneg (g.1 j))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (sq_nonneg _))).trans hg.1)
  · refine le_trans ?_ (le_max_right _ _)
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hg.2 i j)
  · refine le_trans ?_ (le_max_left _ _)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_left
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg (g.1 j))).trans hg.1)

/-- Uniform ultimate absorption across any initial-energy and initial-weight bounds `(V_max,
W_max)`. -/
theorem eventually_in_absorbingBall_of_bounds {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P V_max W_max : ℝ} (hP : 0 ≤ P)
    (hV_nn : 0 ≤ V_max) (hW_nn : 0 ≤ W_max) :
    ∃ T₀ ≥ 0, ∀ g₀ : NetworkState m,
      ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 + g₀.2.2 ^ 2 ≤ V_max →
      initialWeightNorm g₀.2.1 ≤ W_max →
      ∀ t : ℝ, T₀ < t →
        globalNetworkSolution hp hP g₀ t ∈ fullStateAbsorbingSet p ∧
        ∑ i : Fin m, (globalNetworkSolution hp hP g₀ t).1 i ^ 2 +
          (globalNetworkSolution hp hP g₀ t).2.2 ^ 2 < p.absorbingRadiusSq ∧
        initialWeightNorm g₀.2.1 * Real.sqrt (p.decayProfile t) < 1 := by
  let minC : ℝ := min p.lyapunovWeight 1
  have hminC_pos : 0 < minC := lt_min hp.lyapunovWeight_pos zero_lt_one
  let η_gap : ℝ := minC / 2
  have hη_pos : 0 < η_gap := half_pos hminC_pos
  have hGα_pos : 0 < Real.Gamma p.alpha := Real.Gamma_pos_of_pos hp.alpha_pos
  have hGα1_pos : 0 < Real.Gamma (1 + p.alpha) :=
    Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos] : 0 < 1 + p.alpha)
  have hld_pos : 0 < p.lyapunovDecay := hp.lyapunovDecay_pos
  -- Choose T₁ ≥ 1 so that W_max * √(G_α(T₁)) < 1/2
  have hev_G : ∀ᶠ s : ℝ in atTop, W_max * Real.sqrt (p.decayProfile s) < 1 / 2 := by
    have htend_rt : Tendsto (fun s : ℝ ↦ W_max * Real.sqrt (p.decayProfile s)) atTop (𝓝 0) := by
      have h0 : W_max * Real.sqrt 0 = 0 := by simp
      rw [← h0]
      exact tendsto_const_nhds.mul hp.tendsto_decayProfile_atTop.sqrt
    exact (tendsto_order.mp htend_rt).2 (1 / 2) (by norm_num)
  rw [eventually_atTop] at hev_G
  obtain ⟨T₁_raw, hT₁_raw⟩ := hev_G
  let T₁ : ℝ := max T₁_raw 1
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hW₁_max_lt : W_max * Real.sqrt (p.decayProfile T₁) < 1 / 2 := hT₁_raw T₁ (le_max_left _ _)
  let A_init : ℝ := V_max * Real.Gamma (1 + p.alpha) / p.lyapunovDecay
  let A_hist : ℝ := (p.lyapunovRhs W_max + 1) * T₁ / Real.Gamma p.alpha
  let T_init : ℝ := ((A_init + 1) / (η_gap / 2)) ^ (1 / p.alpha) + 1
  let T_hist : ℝ := ((A_hist + 1) / (η_gap / 2)) ^ (1 / (1 - p.alpha)) + T₁ + 1
  let T₀ : ℝ := max (T₁ + 1) (max T_init T_hist)
  have hT₀_ge_T₁_add_one : T₁ + 1 ≤ T₀ := le_max_left _ _
  have hT₀_nonneg : 0 ≤ T₀ := by linarith [hT₁_pos]
  refine ⟨T₀, hT₀_nonneg, fun g₀ hV₀_le hW₀_le t ht ↦ ?_⟩
  let g := globalNetworkSolution hp hP g₀
  have hg_glob : IsGlobalNetworkSolution p P g₀ g := globalNetworkSolution_spec hp hP g₀
  let W₀ : ℝ := initialWeightNorm g₀.2.1
  have hW₀_nn : 0 ≤ W₀ := initialWeightNorm_nonneg g₀.2.1
  let V : ℝ → ℝ := fun s ↦ ∑ i : Fin m, p.lyapunovWeight * (g s).1 i ^ 2 + (g s).2.2 ^ 2
  have hV0_eq : V 0 = ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 + g₀.2.2 ^ 2 := by
    have hinit := hg_glob.init
    dsimp [V]
    rw [hinit]
  have hV0_nn : 0 ≤ V 0 :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
      (sq_nonneg _)
  have ht_gt_T₁ : T₁ < t := by linarith
  have ht_pos : 0 < t := hT₁_pos.trans ht_gt_T₁
  have hw_dec : W₀ * Real.sqrt (p.decayProfile t) < 1 := by
    have hanti : p.decayProfile t ≤ p.decayProfile T₁ :=
      hp.decayProfile_antitone hT₁_pos.le ht_pos.le ht_gt_T₁.le
    calc W₀ * Real.sqrt (p.decayProfile t)
        ≤ W_max * Real.sqrt (p.decayProfile T₁) :=
          mul_le_mul hW₀_le (Real.sqrt_le_sqrt hanti) (Real.sqrt_nonneg _) hW_nn
      _ < 1 / 2 := hW₁_max_lt
      _ < 1 := by norm_num
  have hLip := locallyLipschitz_networkVectorField hp P
  have hg_Icc : IsNetworkSolutionOn p P (Icc 0 t) g₀ g := hg_glob.mono Icc_subset_Ici_self
  have hv_Icc : IsVolterraCaputoSolutionOn p.alpha 0 (Icc 0 t) univ (networkVectorField p P) g₀ g :=
    hg_Icc.isVolterraCaputoSolutionOn hp.alpha_pos hp.alpha_lt_one
      (left_mem_Icc.mpr ht_pos.le) Icc_subset_Ici_self
  obtain ⟨hac_V, hcap_V⟩ := lyapunov_caputo_bound_of_volterra hp hP ht_pos hv_Icc
  have hvoc := sub_mittagLefflerOne_eq_integral_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
    hld_pos.le hac_V (right_mem_Icc.mpr ht_pos.le)
  simp only [sub_zero] at hvoc
  have hint_full := integrableOn_mittagLeffler_mul_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
    hld_pos.le hac_V (right_mem_Icc.mpr ht_pos.le)
  have hae_split : Ioo (0 : ℝ) t =ᵐ[volume] Ioo 0 T₁ ∪ Ioo T₁ t := by
    have hdiff : (Ioo (0 : ℝ) t \ (Ioo 0 T₁ ∪ Ioo T₁ t)) ⊆ ({T₁} : Set ℝ) := by
      intro s ⟨hs, hnot⟩
      simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hnot.1.elim (not_lt_of_ge · hs.1) (not_lt_of_ge · h)
      · exact hnot.2.elim (not_lt_of_ge · h) (not_lt_of_ge · hs.2)
    have hsub : Ioo 0 T₁ ∪ Ioo T₁ t ⊆ Ioo 0 t :=
      union_subset (Ioo_subset_Ioo_right ht_gt_T₁.le) (Ioo_subset_Ioo_left hT₁_pos.le)
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff (measure_singleton T₁), by simp [sdiff_eq_empty.mpr hsub]⟩
  have hsplit : (∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
        Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) *
        (caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ)) =
      (∫ τ in Ioo 0 T₁, (t - τ) ^ (p.alpha - 1) *
        Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) *
        (caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ)) +
      (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
        Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) *
        (caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ)) := by
    rw [setIntegral_congr_set hae_split]
    exact setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
      measurableSet_Ioo (hint_full.mono_set (Ioo_subset_Ioo_right ht_gt_T₁.le))
      (hint_full.mono_set (Ioo_subset_Ioo_left hT₁_pos.le))
  have hI1 : (∫ τ in Ioo 0 T₁, (t - τ) ^ (p.alpha - 1) *
        Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) *
        (caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ)) ≤
      A_hist * (t - T₁) ^ (p.alpha - 1) := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦
        ((p.lyapunovRhs W_max + 1) / Real.Gamma p.alpha) * (t - T₁) ^ (p.alpha - 1)) (Ioo 0 T₁) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine (integral_mono_ae (hint_full.mono_set (Ioo_subset_Ioo_right ht_gt_T₁.le))
      hconst_int ?_).trans ?_
    · change ∀ᵐ τ ∂volume.restrict (Ioo 0 T₁), _
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun τ hτ ↦ ?_
      have htτ : 0 < t - τ := by linarith [hτ.2, ht_gt_T₁]
      have hml_pos :
          0 < Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) := by
        rw [neg_mul]
        exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le le_rfl
          (mul_nonneg hld_pos.le (Real.rpow_nonneg htτ.le _))
      have hml_le : Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) ≤
          1 / Real.Gamma p.alpha := by
        rw [neg_mul, one_div]
        exact Real.mittagLeffler_neg_le_inv_Gamma hp.alpha_pos hp.alpha_lt_one.le le_rfl
          (mul_nonneg hld_pos.le (Real.rpow_nonneg htτ.le _))
      have hrpow_le : (t - τ) ^ (p.alpha - 1) ≤ (t - T₁) ^ (p.alpha - 1) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht_gt_T₁) (by linarith [hτ.2])
          (by linarith [hp.alpha_lt_one])
      have hcap_le : caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ ≤
          p.lyapunovRhs W_max + 1 := by
        have h1 := hcap_V τ ⟨hτ.1, hτ.2.trans ht_gt_T₁⟩
        have hWτ_le : W₀ * Real.sqrt (p.decayProfile τ) ≤ W_max := by
          calc W₀ * Real.sqrt (p.decayProfile τ)
              ≤ W₀ * 1 := mul_le_mul_of_nonneg_left
                ((Real.sqrt_le_sqrt (hp.decayProfile_le_one hτ.1.le)).trans_eq Real.sqrt_one) hW₀_nn
            _ = W₀ := mul_one _
            _ ≤ W_max := hW₀_le
        have h2 := hp.lyapunovRhs_mono (mul_nonneg hW₀_nn (Real.sqrt_nonneg _)) hWτ_le
        linarith
      calc (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) *
              (caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ)
          ≤ (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) *
              (p.lyapunovRhs W_max + 1) :=
            mul_le_mul_of_nonneg_left hcap_le
              (mul_nonneg (Real.rpow_nonneg htτ.le _) hml_pos.le)
        _ ≤ (t - T₁) ^ (p.alpha - 1) * (1 / Real.Gamma p.alpha) * (p.lyapunovRhs W_max + 1) := by
            have h1 : (t - τ) ^ (p.alpha - 1) *
                Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) ≤
                (t - T₁) ^ (p.alpha - 1) * (1 / Real.Gamma p.alpha) :=
              mul_le_mul hrpow_le hml_le hml_pos.le
                (Real.rpow_nonneg (sub_nonneg.mpr ht_gt_T₁.le) _)
            exact mul_le_mul_of_nonneg_right h1 (by linarith [hp.lyapunovRhs_nonneg hW_nn])
        _ = ((p.lyapunovRhs W_max + 1) / Real.Gamma p.alpha) * (t - T₁) ^ (p.alpha - 1) := by ring
    · rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [hT₁_pos]), sub_zero, smul_eq_mul]
      dsimp [A_hist]; ring_nf; exact le_rfl
  let C₂_T₁ : ℝ := p.lyapunovRhs (W_max * Real.sqrt (p.decayProfile T₁))
  have hC₂_T₁_nn : 0 ≤ C₂_T₁ := hp.lyapunovRhs_nonneg (mul_nonneg hW_nn (Real.sqrt_nonneg _))
  have hC₂_le_one : C₂_T₁ ≤ p.lyapunovRhs 1 :=
    hp.lyapunovRhs_mono (mul_nonneg hW_nn (Real.sqrt_nonneg _)) (by linarith)
  have hconst_id := sub_mittagLefflerOne_eq_integral_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
    hld_pos.le
    (contDiffOn_const.absolutelyContinuousOnInterval :
      AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 t)
    (right_mem_Icc.mpr ht_pos.le)
  simp only [one_mul, caputoDeriv_const, zero_add, mul_one, sub_zero, integral_mul_const]
    at hconst_id
  have hkern_int_full : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (p.alpha - 1) *
      Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha)) (Ioo 0 t) := by
    have h1 := integrableOn_mittagLeffler_mul_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
      hld_pos.le
      (contDiffOn_const.absolutelyContinuousOnInterval :
        AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 t)
      (right_mem_Icc.mpr ht_pos.le)
    simp only [caputoDeriv_const, zero_add, mul_one] at h1
    exact IntegrableOn.congr_fun (h1.div_const p.lyapunovDecay)
      (fun τ _ ↦ by rw [mul_div_cancel_right₀ _ hld_pos.ne']) measurableSet_Ioo
  have hI2 : (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
        Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) *
        (caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ)) ≤
      (C₂_T₁ / p.lyapunovDecay) *
        (1 - Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha)) := by
    have hmono : (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ)) ≤
        ∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) * C₂_T₁ := by
      refine integral_mono_ae (hint_full.mono_set (Ioo_subset_Ioo_left hT₁_pos.le))
        ((hkern_int_full.mono_set (Ioo_subset_Ioo_left hT₁_pos.le)).mul_const C₂_T₁) ?_
      change ∀ᵐ τ ∂volume.restrict (Ioo T₁ t), _
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun τ hτ ↦ ?_
      have htτ : 0 < t - τ := sub_pos.mpr hτ.2
      have hml_pos :
          0 < Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) := by
        rw [neg_mul]
        exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le le_rfl
          (mul_nonneg hld_pos.le (Real.rpow_nonneg htτ.le _))
      have hcap_le : caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ ≤ C₂_T₁ := by
        have h1 := hcap_V τ ⟨hT₁_pos.trans hτ.1, hτ.2⟩
        have h2 := hp.lyapunovRhs_mono (mul_nonneg hW₀_nn (Real.sqrt_nonneg _))
          (mul_le_mul hW₀_le (Real.sqrt_le_sqrt (hp.decayProfile_antitone hT₁_pos.le
            (hT₁_pos.trans hτ.1).le hτ.1.le)) (Real.sqrt_nonneg _) hW_nn)
        exact h1.trans h2
      exact mul_le_mul_of_nonneg_left hcap_le (mul_nonneg (Real.rpow_nonneg htτ.le _) hml_pos.le)
    have hsub_int : (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha)) ≤
        ∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) := by
      refine setIntegral_mono_set hkern_int_full ?_
        (ae_subset.mpr (by simp [sdiff_eq_empty.mpr (Ioo_subset_Ioo_left hT₁_pos.le)]))
      change ∀ᵐ τ ∂volume.restrict (Ioo 0 t), _
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun τ hτ ↦ ?_
      have htτ : 0 < t - τ := sub_pos.mpr hτ.2
      have hml_pos :
          0 < Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) := by
        rw [neg_mul]
        exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le le_rfl
          (mul_nonneg hld_pos.le (Real.rpow_nonneg htτ.le _))
      exact mul_nonneg (Real.rpow_nonneg htτ.le _) hml_pos.le
    have hkern_eq : (∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha)) =
        (1 - Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha)) / p.lyapunovDecay :=
      eq_div_of_mul_eq hld_pos.ne' hconst_id.symm
    calc (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) *
            (caputoDeriv p.alpha 0 V τ + p.lyapunovDecay * V τ))
        ≤ ∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha) * C₂_T₁ :=
          hmono
      _ = (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha)) * C₂_T₁ :=
          integral_mul_const _ _
      _ ≤ (∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-p.lyapunovDecay * (t - τ) ^ p.alpha)) * C₂_T₁ :=
          mul_le_mul_of_nonneg_right hsub_int hC₂_T₁_nn
      _ = (C₂_T₁ / p.lyapunovDecay) *
            (1 - Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha)) := by
          rw [hkern_eq]; ring
  have hml_rat : Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) ≤
      Real.Gamma (1 + p.alpha) / (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha) := by
    rw [neg_mul]
    exact Real.mittagLefflerOne_neg_le_Gamma_add_one_div hp.alpha_pos hp.alpha_lt_one
      (mul_nonneg hld_pos.le (Real.rpow_nonneg ht_pos.le _))
  have hml_pos : 0 < Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
      (mul_nonneg hld_pos.le (Real.rpow_nonneg ht_pos.le _))
  have hml_le_one : Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) ≤ 1 :=
    hml_rat.trans ((div_le_one (by positivity)).mpr
      (by linarith [mul_nonneg hld_pos.le (Real.rpow_nonneg ht_pos.le p.alpha)]))
  have hG_gt_one : 1 < Real.Gamma p.alpha :=
    Real.one_lt_Gamma_of_mem_Ioo ⟨hp.alpha_pos, hp.alpha_lt_one⟩
  have hC₂_one_nn : 0 ≤ p.lyapunovRhs 1 := hp.lyapunovRhs_nonneg zero_le_one
  have hI2_le : (C₂_T₁ / p.lyapunovDecay) *
      (1 - Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha)) ≤
      (p.lyapunovRhs 1 / p.lyapunovDecay) * Real.Gamma p.alpha := by
    calc (C₂_T₁ / p.lyapunovDecay) *
          (1 - Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha))
        ≤ (p.lyapunovRhs 1 / p.lyapunovDecay) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right hC₂_le_one hld_pos.le) (by linarith [hml_pos])
            (by linarith [hml_le_one]) (div_nonneg hC₂_one_nn hld_pos.le)
      _ ≤ (p.lyapunovRhs 1 / p.lyapunovDecay) * Real.Gamma p.alpha :=
          mul_le_mul_of_nonneg_left hG_gt_one.le (div_nonneg hC₂_one_nn hld_pos.le)
  -- Bound initial decay and history integral by η_gap / 2 each
  have hA_init_nn : 0 ≤ A_init := by dsimp [A_init]; positivity
  have hA_hist_nn : 0 ≤ A_hist := by
    dsimp [A_hist]; have := hp.lyapunovRhs_nonneg hW_nn; positivity
  have hinit_lt : V 0 * Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) <
      η_gap / 2 := by
    have ht_gt_init : T_init < t := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
    have hpow_gt : (A_init + 1) / (η_gap / 2) < t ^ p.alpha := by
      have hbase : ((A_init + 1) / (η_gap / 2)) ^ (1 / p.alpha) < t := by
        dsimp [T_init] at ht_gt_init; linarith
      calc (A_init + 1) / (η_gap / 2)
          = (((A_init + 1) / (η_gap / 2)) ^ (1 / p.alpha)) ^ p.alpha := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.alpha_pos.ne',
              Real.rpow_one]
        _ < t ^ p.alpha := Real.rpow_lt_rpow (by positivity) hbase hp.alpha_pos
    have hrat_bound : Real.Gamma (1 + p.alpha) /
        (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha) ≤
        Real.Gamma (1 + p.alpha) / (p.lyapunovDecay * t ^ p.alpha) :=
      div_le_div_of_nonneg_left hGα1_pos.le (by positivity) (by linarith)
    calc V 0 * Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha)
        ≤ V_max * (Real.Gamma (1 + p.alpha) / (p.lyapunovDecay * t ^ p.alpha)) :=
          mul_le_mul (by linarith [hV0_eq]) (hml_rat.trans hrat_bound) hml_pos.le hV_nn
      _ = A_init / t ^ p.alpha := by dsimp [A_init]; ring
      _ ≤ (A_init + 1) / t ^ p.alpha :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
      _ < (A_init + 1) / ((A_init + 1) / (η_gap / 2)) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hpow_gt
      _ = η_gap / 2 := by field_simp [(half_pos hη_pos).ne']
  have hhist_lt : A_hist * (t - T₁) ^ (p.alpha - 1) < η_gap / 2 := by
    have ht_gt_hist : T_hist < t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
    have h1a : 0 < 1 - p.alpha := sub_pos.mpr hp.alpha_lt_one
    have hpow_gt : (A_hist + 1) / (η_gap / 2) < (t - T₁) ^ (1 - p.alpha) := by
      have hbase : ((A_hist + 1) / (η_gap / 2)) ^ (1 / (1 - p.alpha)) < t - T₁ := by
        dsimp [T_hist] at ht_gt_hist; linarith
      calc (A_hist + 1) / (η_gap / 2)
          = (((A_hist + 1) / (η_gap / 2)) ^ (1 / (1 - p.alpha))) ^ (1 - p.alpha) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1a.ne', Real.rpow_one]
        _ < (t - T₁) ^ (1 - p.alpha) := Real.rpow_lt_rpow (by positivity) hbase h1a
    have hneg_rpow : (t - T₁) ^ (p.alpha - 1) = ((t - T₁) ^ (1 - p.alpha))⁻¹ := by
      rw [show p.alpha - 1 = -(1 - p.alpha) by ring, Real.rpow_neg (sub_nonneg.mpr ht_gt_T₁.le)]
    rw [hneg_rpow, ← div_eq_mul_inv]
    calc A_hist / (t - T₁) ^ (1 - p.alpha)
        ≤ (A_hist + 1) / (t - T₁) ^ (1 - p.alpha) :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (sub_nonneg.mpr ht_gt_T₁.le) _)
      _ < (A_hist + 1) / ((A_hist + 1) / (η_gap / 2)) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hpow_gt
      _ = η_gap / 2 := by field_simp [(half_pos hη_pos).ne']
  have hVt_lt : V t < minC * p.absorbingRadiusSq := by
    have hlow : minC * p.absorbingRadiusSq = minC + (p.lyapunovRhs 1 / p.lyapunovDecay) *
        Real.Gamma p.alpha := by
      rw [hp.absorbingRadiusSq_eq_one_add]
      dsimp [minC]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hminC_pos.ne']
    dsimp [η_gap] at hinit_lt hhist_lt
    linarith
  have hur_lt : ∑ i : Fin m, (g t).1 i ^ 2 + (g t).2.2 ^ 2 < p.absorbingRadiusSq := by
    rw [← mul_lt_mul_iff_of_pos_left hminC_pos]
    have hlow : minC * (∑ i : Fin m, (g t).1 i ^ 2 + (g t).2.2 ^ 2) ≤ V t := by
      dsimp [V, minC]
      rw [mul_add, Finset.mul_sum]
      exact add_le_add
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        ((mul_le_mul_of_nonneg_right (min_le_right p.lyapunovWeight 1)
          (sq_nonneg ((g t).2.2))).trans_eq (one_mul _))
    linarith
  refine ⟨⟨hur_lt.le, fun i j ↦ ?_⟩, hur_lt, hw_dec⟩
  have hw_b := (weight_sq_bound_of_volterra hp ht_pos hv_Icc).1 i j t (right_mem_Icc.mpr ht_pos.le)
  have hsq_le : g₀.2.1 i j ^ 2 * p.decayProfile t ≤ 1 := by
    have hrow : g₀.2.1 i j ^ 2 ≤ W₀ ^ 2 :=
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (g₀.2.1 i k)) (Finset.mem_univ j)).trans
        (sum_row_sq_le_initialWeightNorm_sq g₀.2.1 i)
    calc g₀.2.1 i j ^ 2 * p.decayProfile t
        ≤ W₀ ^ 2 * p.decayProfile t :=
          mul_le_mul_of_nonneg_right hrow (hp.decayProfile_pos ht_pos.le).le
      _ = (W₀ * Real.sqrt (p.decayProfile t)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hp.decayProfile_pos ht_pos.le).le]
      _ ≤ 1 ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (mul_nonneg hW₀_nn (Real.sqrt_nonneg _)), abs_one]; exact hw_dec.le)
      _ = 1 := one_pow 2
  linarith

/-- **Ultimate absorption bound for any individual trajectory** (`\eqref{sb}`, line 507). -/
theorem eventually_in_absorbingBall {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P) (g₀ : NetworkState m) :
    ∃ T₀ ≥ 0, ∀ t : ℝ, T₀ < t →
      ∑ i : Fin m, (globalNetworkSolution hp hP g₀ t).1 i ^ 2 +
        (globalNetworkSolution hp hP g₀ t).2.2 ^ 2 < p.absorbingRadiusSq ∧
      initialWeightNorm g₀.2.1 * Real.sqrt (p.decayProfile t) < 1 := by
  let V₀ : ℝ := ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 + g₀.2.2 ^ 2
  have hV₀_nn : 0 ≤ V₀ :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
      (sq_nonneg _)
  obtain ⟨T₀, hT₀, h⟩ := eventually_in_absorbingBall_of_bounds hp hP hV₀_nn
    (initialWeightNorm_nonneg g₀.2.1)
  exact ⟨T₀, hT₀, fun t ht ↦ ⟨(h g₀ le_rfl le_rfl t ht).2.1, (h g₀ le_rfl le_rfl t ht).2.2⟩⟩

/-- **Theorem 3.2 (absorbing ball in neuron–memristor space)** (`\label{T2}`, `\eqref{Br}`):
under `StandingAssumptions` (`\eqref{Asp}`) and $P \ge 0$, the ball $B_\alpha^* \subset
\mathbb{R}^{m + 1}$ of squared radius $M(\alpha)$ (`absorbingBall p`) is an absorbing set for
the $(u_1, \dots, u_m, \rho)$-trajectories over every bounded set $B \subset X$ of initial
states. -/
theorem exists_absorbing_set_network {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P) :
    IsAbsorbingSet
      (fun g₀ t ↦ ((globalNetworkSolution hp hP g₀ t).1, (globalNetworkSolution hp hP g₀ t).2.2))
      (absorbingBall p) := by
  refine ⟨isBounded_absorbingBall hp, fun B hB ↦ ?_⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : NetworkState m) |>.mp hB
  let R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  let V_max : ℝ := ((m : ℝ) * p.lyapunovWeight + 1) * R₀ ^ 2
  let W_max : ℝ := Real.sqrt (m : ℝ) * R₀
  have hV_nn : 0 ≤ V_max := by have := hp.lyapunovWeight_pos; positivity
  have hW_nn : 0 ≤ W_max := by positivity
  obtain ⟨T₀, hT₀, habs⟩ := eventually_in_absorbingBall_of_bounds hp hP hV_nn hW_nn
  refine ⟨T₀, hT₀, fun g₀ hg₀ t ht ↦ ?_⟩
  have hnorm : ‖g₀‖ ≤ R₀ := by
    have h1 := Metric.mem_closedBall.mp (hR hg₀)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left R 0)
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hnorm
  have hV₀ : ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 + g₀.2.2 ^ 2 ≤ V_max := by
    have hu_sum : ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 ≤
        (m : ℝ) * p.lyapunovWeight * R₀ ^ 2 := by
      calc ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2
          ≤ ∑ _i : Fin m, p.lyapunovWeight * R₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            refine mul_le_mul_of_nonneg_left ?_ hp.lyapunovWeight_pos.le
            rw [← sq_abs]
            exact sq_le_sq.mpr (by
              rw [abs_abs, abs_of_nonneg hR₀_nn]
              exact (norm_le_pi_norm g₀.1 i).trans hnorm.1)
        _ = (m : ℝ) * p.lyapunovWeight * R₀ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hrho_sq : g₀.2.2 ^ 2 ≤ R₀ ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hR₀_nn]; exact hnorm.2.2)
    dsimp [V_max]; linarith
  have hW₀ : initialWeightNorm g₀.2.1 ≤ W_max := by
    rw [initialWeightNorm_def]
    dsimp [W_max]
    rw [← Real.sqrt_sq hR₀_nn, ← Real.sqrt_mul (Nat.cast_nonneg m)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sup'_le_iff]
    intro i _
    calc ∑ j : Fin m, g₀.2.1 i j ^ 2
        ≤ ∑ _j : Fin m, R₀ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by
            rw [abs_abs, abs_of_nonneg hR₀_nn]
            exact ((norm_le_pi_norm (g₀.2.1 i) j).trans (norm_le_pi_norm g₀.2.1 i)).trans
              hnorm.2.1)
      _ = (m : ℝ) * R₀ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (habs g₀ hV₀ hW₀ t ht).2.1.le

/-- **Theorem 3.2 (full-state absorbing set and global dissipativity)** (`\label{T2}`):
under `StandingAssumptions` (`\eqref{Asp}`) and $P \ge 0$, $\widetilde{B}_\alpha^* \subset X$ is a
bounded absorbing set in the full state space $X = \mathrm{NetworkState}\; m$, so the fmHHNN
solution semiflow is globally dissipative (`IsGloballyDissipative`). -/
theorem exists_full_absorbing_set_network {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P) :
    IsAbsorbingSet (globalNetworkSolution hp hP) (fullStateAbsorbingSet p) := by
  refine ⟨isBounded_fullStateAbsorbingSet hp, fun B hB ↦ ?_⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : NetworkState m) |>.mp hB
  let R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  let V_max : ℝ := ((m : ℝ) * p.lyapunovWeight + 1) * R₀ ^ 2
  let W_max : ℝ := Real.sqrt (m : ℝ) * R₀
  have hV_nn : 0 ≤ V_max := by have := hp.lyapunovWeight_pos; positivity
  have hW_nn : 0 ≤ W_max := by positivity
  obtain ⟨T₀, hT₀, habs⟩ := eventually_in_absorbingBall_of_bounds hp hP hV_nn hW_nn
  refine ⟨T₀, hT₀, fun g₀ hg₀ t ht ↦ ?_⟩
  have hnorm : ‖g₀‖ ≤ R₀ := by
    have h1 := Metric.mem_closedBall.mp (hR hg₀)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left R 0)
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hnorm
  have hV₀ : ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 + g₀.2.2 ^ 2 ≤ V_max := by
    have hu_sum : ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 ≤
        (m : ℝ) * p.lyapunovWeight * R₀ ^ 2 := by
      calc ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2
          ≤ ∑ _i : Fin m, p.lyapunovWeight * R₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            refine mul_le_mul_of_nonneg_left ?_ hp.lyapunovWeight_pos.le
            rw [← sq_abs]
            exact sq_le_sq.mpr (by
              rw [abs_abs, abs_of_nonneg hR₀_nn]
              exact (norm_le_pi_norm g₀.1 i).trans hnorm.1)
        _ = (m : ℝ) * p.lyapunovWeight * R₀ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hrho_sq : g₀.2.2 ^ 2 ≤ R₀ ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hR₀_nn]; exact hnorm.2.2)
    dsimp [V_max]; linarith
  have hW₀ : initialWeightNorm g₀.2.1 ≤ W_max := by
    rw [initialWeightNorm_def]
    dsimp [W_max]
    rw [← Real.sqrt_sq hR₀_nn, ← Real.sqrt_mul (Nat.cast_nonneg m)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sup'_le_iff]
    intro i _
    calc ∑ j : Fin m, g₀.2.1 i j ^ 2
        ≤ ∑ _j : Fin m, R₀ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by
            rw [abs_abs, abs_of_nonneg hR₀_nn]
            exact ((norm_le_pi_norm (g₀.2.1 i) j).trans (norm_le_pi_norm g₀.2.1 i)).trans
              hnorm.2.1)
      _ = (m : ℝ) * R₀ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (habs g₀ hV₀ hW₀ t ht).1

theorem globallyDissipative_network {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P) :
    IsGloballyDissipative (globalNetworkSolution hp hP) :=
  ⟨fullStateAbsorbingSet p, exists_full_absorbing_set_network hp hP⟩

end Dissipativity

end Papers.arxiv_2510_20949
