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

public import Papers.arxiv_2510_20949.Synchronization

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Fixed-Weight Recursive Memristive Hopfield Neural Networks (Corollary 4.2)

Formalizes Corollary 4.2 (`\label{Cy}`, `\eqref{Pw}`, `\eqref{L}`, lines 613–634) of Yuncheng You,
*Robust Synchronization of Time-Fractional Memristive Hopfield Neural Networks*
(`arXiv:2510.20949`),
governing recursive time-fractional memristive Hopfield neural networks with static synaptic
weights $w_{ij}$:

1. **Fixed-weight system and global existence**: autonomous Caputo system on
   `FixedWeightState m = (Fin m → ℝ) × ℝ`, local Lipschitz continuity of its vector field,
   Lyapunov energy estimate with $W = \max_{i,j} |w_{ij}|$, and unique global solutions.
2. **Fixed-weight absorbing ball** (`\eqref{L}`, line 620): squared radius $L(\alpha)$ and
   uniform ultimate absorption into $B_{\alpha,\mathrm{fix}}^* \subset \mathbb{R}^{m+1}$.
3. **Corollary 4.2** (`\label{Cy}`, `\eqref{Pw}`, lines 613–629): explicit coupling threshold
   $\hat{P}_\alpha(\varepsilon)$ guaranteeing $\mathrm{deg}_s(\mathcal{NW}) < \varepsilon$ and
   robust synchronizability for all $P > \hat{P}_\alpha(\varepsilon)$.
4. **Order specialization $\alpha \in [1/2, 1)$** (lines 631–634): exact evaluation at
   $\alpha = 1/2$ via $\Gamma(1/2) = \sqrt{\pi}$ and uniform upper bounds for $\alpha \in [1/2, 1)$.

## Main declarations

- `Papers.«arxiv-2510.20949».FixedWeightState`,
  `Papers.«arxiv-2510.20949».fixedWeightVectorField`,
  `Papers.«arxiv-2510.20949».IsGlobalFixedWeightSolution`,
  `Papers.«arxiv-2510.20949».existsUnique_global_fixedWeight_solution`,
  `Papers.«arxiv-2510.20949».globalFixedWeightSolution`: fixed-weight state space, vector field,
  and unique global Caputo solutions.
- `Papers.«arxiv-2510.20949».fixedWeightBound`,
  `Papers.«arxiv-2510.20949».FmHHNNParams.fixedWeightAbsorbingRadiusSq`,
  `Papers.«arxiv-2510.20949».eventually_in_fixedWeightAbsorbingBall`: weight bound $W$, absorbing
  radius squared $L(\alpha)$, and ultimate absorption.
- `Papers.«arxiv-2510.20949».FmHHNNParams.fixedWeightSyncThreshold`,
  `Papers.«arxiv-2510.20949».limsup_gap_lt_of_gt_fixedWeightSyncThreshold`,
  `Papers.«arxiv-2510.20949».synchronousDegree_lt_of_gt_fixedWeightSyncThreshold`,
  `Papers.«arxiv-2510.20949».robustSynchronizable_fixedWeight`: **Corollary 4.2** (`\label{Cy}`).
- `Papers.«arxiv-2510.20949».fixedWeightAbsorbingRadiusSq_one_half`,
  `Papers.«arxiv-2510.20949».fixedWeightAbsorbingRadiusSq_le_one_half`,
  `Papers.«arxiv-2510.20949».fixedWeightSyncThreshold_le_one_half`: $\alpha = 1/2$ specialization
  and uniform $\alpha \in [1/2, 1)$ bounds.

## Source correspondence

* `arXiv:2510.20949`
  (`arXiv:2510.20949`, compiled lines 613–635):
  - `\label{Cy}` (`\eqref{Pw}`, `\eqref{L}`, lines 613–629):
    `fixedWeightBound`, `FmHHNNParams.fixedWeightAbsorbingRadiusSq`,
    `FmHHNNParams.fixedWeightSyncThreshold`, `limsup_gap_lt_of_gt_fixedWeightSyncThreshold`,
    `synchronousDegree_lt_of_gt_fixedWeightSyncThreshold`, `robustSynchronizable_fixedWeight`.
  - Lines 631–634: `fixedWeightAbsorbingRadiusSq_one_half`,
    `fixedWeightAbsorbingRadiusSq_le_one_half`, `fixedWeightSyncThreshold_le_one_half`.

## Formalization notes

1. In Corollary 4.2 (`\label{Cy}`, `\eqref{L}` line 620 and `\eqref{Pw}` line 616), bounding
   $\bigl|\sum_{j=1}^m w_{ij} f_j(u_j)\bigr| \le m\beta W$ and
   $\bigl|\sum_{\ell=1}^m (w_{i\ell} - w_{j\ell}) f_\ell(u_\ell)\bigr| \le 2m\beta W$ introduces a
   factor $m$ on $\beta W$ (yielding $(m\beta W + J)^2$ in $L(\alpha)$ and $2m\beta W$ in
   $\hat{P}_\alpha(\varepsilon)$), alongside the $\sqrt{\Gamma(\alpha)}$ prefactor from
   Theorem 4.1 (`erratum_fixedWeight_synaptic_gap_two_neurons`).
2. In line 633, the formula with $\sqrt{\pi}$ holds with equality at $\alpha = 1/2$ and as an
   upper bound $L(\alpha) \le L(1/2)$ for $\alpha \in [1/2, 1)$ since $\Gamma(\alpha) < \sqrt{\pi}$
   on $(1/2, 1)$. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_20949

/-! ### Fixed-Weight Recursive Hopfield–Memristor Model -/

/-- State space $\mathbb{R}^m \times \mathbb{R} \cong \mathbb{R}^{m + 1}$ of neuron potentials
and memristor window state $(u_1, \dots, u_m, \rho)$ for a fixed-weight recursive network. -/
abbrev FixedWeightState (m : ℕ) := (Fin m → ℝ) × ℝ

/-- Continuous linear coordinate projection onto the $i$-th neuron potential $u_i$. -/
noncomputable def fwUProj {m : ℕ} (i : Fin m) : FixedWeightState m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ)

/-- Continuous linear coordinate projection onto the memristor state variable $\rho$. -/
noncomputable def fwRhoProj (m : ℕ) : FixedWeightState m →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ

@[simp]
theorem fwUProj_apply {m : ℕ} (i : Fin m) (ur : FixedWeightState m) : fwUProj i ur = ur.1 i := rfl

@[simp]
theorem fwRhoProj_apply (m : ℕ) (ur : FixedWeightState m) : fwRhoProj m ur = ur.2 := rfl

/-- Right-hand side vector field of the fixed-weight recursive memristive Hopfield neural network
(Corollary 4.2, `\label{Cy}`). -/
noncomputable def fixedWeightVectorField {m : ℕ} (p : FmHHNNParams m)
    (w : Fin m → Fin m → ℝ) (P : ℝ) (ur : FixedWeightState m) : FixedWeightState m :=
  ( fun i ↦ -p.decay i * ur.1 i + ∑ j : Fin m, w i j * p.activation j (ur.1 j) +
      p.memGain * memristorWindow (p.windowCap i) ur.2 * ur.1 i + p.bias i -
      P * ∑ j : Fin m, (ur.1 i - ur.1 j),
    ∑ i : Fin m, p.memCoupling i * ur.1 i - p.memDecay * ur.2 )

theorem fixedWeightVectorField_def {m : ℕ} (p : FmHHNNParams m)
    (w : Fin m → Fin m → ℝ) (P : ℝ) (ur : FixedWeightState m) :
    fixedWeightVectorField p w P ur =
      ( fun i ↦ -p.decay i * ur.1 i + ∑ j : Fin m, w i j * p.activation j (ur.1 j) +
          p.memGain * memristorWindow (p.windowCap i) ur.2 * ur.1 i + p.bias i -
          P * ∑ j : Fin m, (ur.1 i - ur.1 j),
        ∑ i : Fin m, p.memCoupling i * ur.1 i - p.memDecay * ur.2 ) := rfl

/-- Caputo solution predicate on an interval $I$ for the fixed-weight recursive network. -/
def IsFixedWeightSolutionOn {m : ℕ} (p : FmHHNNParams m) (w : Fin m → Fin m → ℝ)
    (P : ℝ) (I : Set ℝ) (ur₀ : FixedWeightState m) (ur : ℝ → FixedWeightState m) : Prop :=
  IsCaputoSolutionOn p.alpha 0 I univ (fixedWeightVectorField p w P) ur₀ ur

/-- Global Caputo solution predicate on $[0, \infty)$ for the fixed-weight recursive network. -/
def IsGlobalFixedWeightSolution {m : ℕ} (p : FmHHNNParams m) (w : Fin m → Fin m → ℝ)
    (P : ℝ) (ur₀ : FixedWeightState m) (ur : ℝ → FixedWeightState m) : Prop :=
  IsFixedWeightSolutionOn p w P (Ici 0) ur₀ ur

theorem IsFixedWeightSolutionOn.component_caputoDeriv {m : ℕ} {p : FmHHNNParams m}
    {w : Fin m → Fin m → ℝ} {P : ℝ} {I : Set ℝ} {ur₀ : FixedWeightState m}
    {ur : ℝ → FixedWeightState m} (hur : IsFixedWeightSolutionOn p w P I ur₀ ur)
    {t : ℝ} (ht : t ∈ I) (ht0 : 0 < t) :
    (∀ i : Fin m,
      caputoDeriv p.alpha 0 (fun s ↦ (ur s).1 i) t =
        -p.decay i * (ur t).1 i + ∑ j : Fin m, w i j * p.activation j ((ur t).1 j) +
          p.memGain * memristorWindow (p.windowCap i) (ur t).2 * (ur t).1 i + p.bias i -
          P * ∑ j : Fin m, ((ur t).1 i - (ur t).1 j)) ∧
    caputoDeriv p.alpha 0 (fun s ↦ (ur s).2) t =
      ∑ i : Fin m, p.memCoupling i * (ur t).1 i - p.memDecay * (ur t).2 := by
  have hcap := hur.caputoDeriv_eq t ht ht0
  have hac := hur.ac_on t ht ht0.le
  have hint := hur.rlIntegrable_deriv t ht ht0
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hproj := (caputoDeriv_comp_continuousLinearMap (fwUProj i) hac ⟨ht0, le_rfl⟩ hint).2
    simp only [Function.comp_def, fwUProj_apply, hcap] at hproj
    exact hproj
  · have hproj := (caputoDeriv_comp_continuousLinearMap (fwRhoProj m) hac ⟨ht0, le_rfl⟩ hint).2
    simp only [Function.comp_def, fwRhoProj_apply, hcap] at hproj
    exact hproj

/-- Maximum absolute synaptic weight $W = \max_{1 \le i, j \le m} |w_{ij}|$ (line 618). -/
noncomputable def fixedWeightBound {m : ℕ} [NeZero m] (w : Fin m → Fin m → ℝ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun ij ↦ |w ij.1 ij.2|

theorem fixedWeightBound_def {m : ℕ} [NeZero m] (w : Fin m → Fin m → ℝ) :
    fixedWeightBound w =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun ij ↦ |w ij.1 ij.2| := rfl

lemma fixedWeightBound_nonneg {m : ℕ} [NeZero m] (w : Fin m → Fin m → ℝ) :
    0 ≤ fixedWeightBound w := by
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hmem : (i₀, i₀) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun ij : Fin m × Fin m ↦ |w ij.1 ij.2|) hmem)

lemma abs_weight_le_fixedWeightBound {m : ℕ} [NeZero m] (w : Fin m → Fin m → ℝ) (i j : Fin m) :
    |w i j| ≤ fixedWeightBound w := by
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact Finset.le_sup' (fun ij : Fin m × Fin m ↦ |w ij.1 ij.2|) hmem

/-! ### Local Lipschitz Continuity and Lyapunov Estimates for Fixed Weights -/

section FixedWeightDynamics

private lemma fw_locallyLipschitz_const {X : Type*} [PseudoMetricSpace X] (c : ℝ) :
    LocallyLipschitz (fun _ : X ↦ c) :=
  fun _ ↦ ⟨0, univ, Filter.univ_mem, by simp [lipschitzOnWith_iff_dist_le_mul]⟩

private lemma fw_locallyLipschitz_add {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x + g x) := by
  intro x₀
  obtain ⟨Kf, Rf, hRf, hLf⟩ := hf x₀
  obtain ⟨Kg, Rg, hRg, hLg⟩ := hg x₀
  exact ⟨Kf + Kg, Rf ∩ Rg, Filter.inter_mem hRf hRg,
    (hLf.mono inter_subset_left).add (hLg.mono inter_subset_right)⟩

private lemma fw_locallyLipschitz_sub {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x - g x) := by
  intro x₀
  obtain ⟨Kf, Rf, hRf, hLf⟩ := hf x₀
  obtain ⟨Kg, Rg, hRg, hLg⟩ := hg x₀
  exact ⟨Kf + Kg, Rf ∩ Rg, Filter.inter_mem hRf hRg,
    (hLf.mono inter_subset_left).sub (hLg.mono inter_subset_right)⟩

private lemma fw_locallyLipschitz_const_mul {X : Type*} [PseudoMetricSpace X]
    (c : ℝ) {f : X → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x ↦ c * f x) := by
  intro x₀
  obtain ⟨Kf, Rf, hRf, hLf⟩ := hf x₀
  refine ⟨Real.toNNReal |c| * Kf, Rf, hRf, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul] at hLf ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg c)]
  calc |c * f x - c * f y| = |c| * |f x - f y| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * ((Kf : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hLf x hx y hy) (abs_nonneg c)
    _ = |c| * (Kf : ℝ) * dist x y := by ring

private lemma fw_locallyLipschitz_mul {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x * g x) := by
  intro x₀
  obtain ⟨Kf, Rf, hRf, hLf⟩ := hf x₀
  obtain ⟨Kg, Rg, hRg, hLg⟩ := hg x₀
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem hRf hRg)
  have hx₀_mem : x₀ ∈ Metric.ball x₀ R := Metric.mem_ball_self hR_pos
  have hLf' : LipschitzOnWith Kf f (Metric.ball x₀ R) := hLf.mono (hR_sub.trans inter_subset_left)
  have hLg' : LipschitzOnWith Kg g (Metric.ball x₀ R) := hLg.mono (hR_sub.trans inter_subset_right)
  let Mf : ℝ := |f x₀| + (Kf : ℝ) * R
  let Mg : ℝ := |g x₀| + (Kg : ℝ) * R
  have hMf_nn : 0 ≤ Mf := by positivity
  have hMg_nn : 0 ≤ Mg := by positivity
  refine ⟨Real.toNNReal (Mf * (Kg : ℝ) + Mg * (Kf : ℝ)), Metric.ball x₀ R,
    Metric.ball_mem_nhds x₀ hR_pos, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hfx_bd : |f x| ≤ Mf := by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hLf') x hx x₀ hx₀_mem
    rw [Real.dist_eq] at hd
    have hdist : dist x x₀ ≤ R := (Metric.mem_ball.mp hx).le
    have h1 : |f x| - |f x₀| ≤ |f x - f x₀| := abs_sub_abs_le_abs_sub _ _
    nlinarith [Kf.coe_nonneg]
  have hgy_bd : |g y| ≤ Mg := by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hLg') y hy x₀ hx₀_mem
    rw [Real.dist_eq] at hd
    have hdist : dist y x₀ ≤ R := (Metric.mem_ball.mp hy).le
    have h1 : |g y| - |g x₀| ≤ |g y - g x₀| := abs_sub_abs_le_abs_sub _ _
    nlinarith [Kg.coe_nonneg]
  have hfx_lip : |f x - f y| ≤ (Kf : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hLf') x hx y hy
  have hgy_lip : |g x - g y| ≤ (Kg : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hLg') x hx y hy
  simp only [Real.dist_eq, Real.coe_toNNReal _ (add_nonneg (mul_nonneg hMf_nn Kg.coe_nonneg)
    (mul_nonneg hMg_nn Kf.coe_nonneg))]
  calc |f x * g x - f y * g y|
      = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ Mf * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * Mg :=
        add_le_add (mul_le_mul hfx_bd hgy_lip (abs_nonneg _) hMf_nn)
          (mul_le_mul hfx_lip hgy_bd (abs_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg))
    _ = (Mf * (Kg : ℝ) + Mg * (Kf : ℝ)) * dist x y := by ring

private lemma fw_locallyLipschitz_sum {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {f : Fin n → X → ℝ} (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ ∑ i : Fin n, f i x) := by
  induction n with
  | zero => simp [fw_locallyLipschitz_const]
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact fw_locallyLipschitz_add (hf 0) (ih fun i ↦ hf i.succ)

/-- Local Lipschitz continuity of `fixedWeightVectorField p w P`. -/
theorem locallyLipschitz_fixedWeightVectorField {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ) (P : ℝ) :
    LocallyLipschitzOn univ (fixedWeightVectorField p w P) := by
  rw [locallyLipschitzOn_univ]
  have hu : ∀ i : Fin m, LocallyLipschitz (fun ur : FixedWeightState m ↦ ur.1 i) :=
    fun i ↦ (fwUProj i).lipschitzWith.locallyLipschitz
  have hrho : LocallyLipschitz (fun ur : FixedWeightState m ↦ ur.2) :=
    (fwRhoProj m).lipschitzWith.locallyLipschitz
  have hact : ∀ j : Fin m,
      LocallyLipschitz (fun ur : FixedWeightState m ↦ p.activation j (ur.1 j)) :=
    fun j ↦ (hp.activation_locallyLipschitz j).comp (hu j)
  have hfield_u :
      LocallyLipschitz (fun ur : FixedWeightState m ↦ (fixedWeightVectorField p w P ur).1) := by
    intro ur₀
    have hcomp : ∀ i : Fin m,
        LocallyLipschitz (fun ur : FixedWeightState m ↦ (fixedWeightVectorField p w P ur).1 i) := by
      intro i
      simp_rw [fixedWeightVectorField_def, memristorWindow_def]
      have ht1 := fw_locallyLipschitz_const_mul (-p.decay i) (hu i)
      have ht2 := fw_locallyLipschitz_sum fun j ↦ fw_locallyLipschitz_const_mul (w i j) (hact j)
      have hwin := fw_locallyLipschitz_mul hrho
        (fw_locallyLipschitz_sub
          (fw_locallyLipschitz_const (X := FixedWeightState m) (p.windowCap i)) hrho)
      have ht3 := fw_locallyLipschitz_mul
        (fw_locallyLipschitz_const_mul p.memGain hwin) (hu i)
      have ht4 := fw_locallyLipschitz_const (X := FixedWeightState m) (p.bias i)
      have ht5 := fw_locallyLipschitz_const_mul P
        (fw_locallyLipschitz_sum fun j ↦ fw_locallyLipschitz_sub (hu i) (hu j))
      exact fw_locallyLipschitz_sub
        (fw_locallyLipschitz_add
          (fw_locallyLipschitz_add (fw_locallyLipschitz_add ht1 ht2) ht3) ht4)
        ht5
    choose K R hR hL using fun i ↦ hcomp i ur₀
    let K₀ : NNReal := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ K i)
    refine ⟨K₀, Set.iInter R, Filter.iInter_mem.mpr hR, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_pi_le_iff (mul_nonneg K₀.coe_nonneg dist_nonneg)]
    intro i
    have hLi := (lipschitzOnWith_iff_dist_le_mul.mp (hL i)) x (mem_iInter.mp hx i) y
      (mem_iInter.mp hy i)
    have hKi : (K i : ℝ) ≤ K₀ := NNReal.coe_le_coe.mpr (Finset.le_sup' K (Finset.mem_univ i))
    exact hLi.trans (mul_le_mul_of_nonneg_right hKi dist_nonneg)
  have hfield_rho :
      LocallyLipschitz (fun ur : FixedWeightState m ↦ (fixedWeightVectorField p w P ur).2) := by
    simp_rw [fixedWeightVectorField_def]
    exact fw_locallyLipschitz_sub
      (fw_locallyLipschitz_sum fun i ↦ fw_locallyLipschitz_const_mul (p.memCoupling i) (hu i))
      (fw_locallyLipschitz_const_mul p.memDecay hrho)
  intro ur₀
  obtain ⟨Ku, Ru, hRu, hLu⟩ := hfield_u ur₀
  obtain ⟨Kr, Rr, hRr, hLr⟩ := hfield_rho ur₀
  refine ⟨max Ku Kr, Ru ∩ Rr, Filter.inter_mem hRu hRr, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Prod.dist_eq, max_le_iff]
  have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLu) x hx.1 y hy.1
  have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hLr) x hx.2 y hy.2
  exact ⟨h1.trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg),
    h2.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)⟩

/-- Fixed-weight Lyapunov right-hand side constant $C_{2,\mathrm{fix}}(W)$ (line 626). -/
noncomputable def FmHHNNParams.fixedWeightLyapunovRhs {m : ℕ} [NeZero m]
    (p : FmHHNNParams m) (W : ℝ) : ℝ :=
  (m : ℝ) * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) *
    ((m : ℝ) * p.actBound * W + p.jMax) ^ 2 *
    (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ (-(2 : ℝ))

theorem FmHHNNParams.fixedWeightLyapunovRhs_def {m : ℕ} [NeZero m]
    (p : FmHHNNParams m) (W : ℝ) :
    p.fixedWeightLyapunovRhs W =
      (m : ℝ) * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) *
        ((m : ℝ) * p.actBound * W + p.jMax) ^ 2 *
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ (-(2 : ℝ)) := rfl

lemma StandingAssumptions.fixedWeightLyapunovRhs_nonneg {m : ℕ} [NeZero m]
    {p : FmHHNNParams m} (hp : StandingAssumptions p) (W : ℝ) :
    0 ≤ p.fixedWeightLyapunovRhs W := by
  rw [FmHHNNParams.fixedWeightLyapunovRhs_def]
  have := hp.m_pos; have := hp.gammaQuadCoeff_pos; have := hp.dissipGap_pos
  have := hp.actBound_nonneg; have := hp.jMax_nonneg
  positivity

/-- Fixed-weight Lyapunov Caputo differential inequality $D_c^\alpha V(t) + \delta V(t) \le
C_{2,\mathrm{fix}}(W)$. -/
theorem fixedWeight_lyapunov_caputo_bound {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ) {P S : ℝ} (hP : 0 ≤ P) (hS : 0 < S)
    {ur₀ : FixedWeightState m} {ur : ℝ → FixedWeightState m}
    (hv : IsVolterraCaputoSolutionOn p.alpha 0 (Icc 0 S) univ
      (fixedWeightVectorField p w P) ur₀ ur) :
    let V : ℝ → ℝ := fun s ↦ ∑ i : Fin m, p.lyapunovWeight * (ur s).1 i ^ 2 + (ur s).2 ^ 2
    AbsolutelyContinuousOnInterval V 0 S ∧
      ∀ t ∈ Ioo 0 S,
        caputoDeriv p.alpha 0 V t + p.lyapunovDecay * V t ≤
          p.fixedWeightLyapunovRhs (fixedWeightBound w) := by
  intro V
  have hLip := locallyLipschitz_fixedWeightVectorField hp w P
  have hur : IsFixedWeightSolutionOn p w P (Icc 0 S) ur₀ ur :=
    hv.isCaputoSolutionOn_Icc hp.alpha_pos hp.alpha_lt_one hS.le hLip
  have hac_ur := hur.ac_on S (right_mem_Icc.mpr hS.le) hS.le
  have hdiff_ur : ContDiffOn ℝ 1 ur (Ioc 0 S) :=
    (hv.contDiffOn_Ioc_and_norm_deriv_le hp.alpha_pos hp.alpha_lt_one hS hLip).1
  have hdiff_pt : ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ ur s := fun s hs ↦
    (hdiff_ur.differentiableOn one_ne_zero s ⟨hs.1, hs.2.le⟩).differentiableAt
      (Ioc_mem_nhds hs.1 hs.2)
  have hac_u : ∀ i : Fin m, AbsolutelyContinuousOnInterval (fun s ↦ (ur s).1 i) 0 S :=
    fun i ↦ (fwUProj i).lipschitzWith.comp_absolutelyContinuousOnInterval hac_ur
  have hac_usq : ∀ i : Fin m, AbsolutelyContinuousOnInterval (fun s ↦ (ur s).1 i ^ 2) 0 S :=
    fun i ↦ absolutelyContinuousOnInterval_sq (hac_u i)
  have hac_rho : AbsolutelyContinuousOnInterval (fun s ↦ (ur s).2) 0 S :=
    (fwRhoProj m).lipschitzWith.comp_absolutelyContinuousOnInterval hac_ur
  have hac_rhosq : AbsolutelyContinuousOnInterval (fun s ↦ (ur s).2 ^ 2) 0 S :=
    absolutelyContinuousOnInterval_sq hac_rho
  have hac_V : AbsolutelyContinuousOnInterval V 0 S :=
    (ac_sum_fin fun i ↦ ac_const_mul (hac_usq i)).add hac_rhosq
  refine ⟨hac_V, fun t ht ↦ ?_⟩
  have hdiff_usq : ∀ i : Fin m, ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ (fun r ↦ (ur r).1 i ^ 2) s :=
    fun i s hs ↦ ((fwUProj i).differentiableAt.comp s (hdiff_pt s hs)).pow 2
  have hdiff_rhosq : ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ (fun r ↦ (ur r).2 ^ 2) s :=
    fun s hs ↦ ((fwRhoProj m).differentiableAt.comp s (hdiff_pt s hs)).pow 2
  have hint_u : ∀ i : Fin m, RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ (ur r).1 i)) t := fun i ↦
    (caputoDeriv_comp_continuousLinearMap (fwUProj i)
      (hur.ac_on t ⟨ht.1.le, ht.2.le⟩ ht.1.le) ⟨ht.1, le_rfl⟩
      (hur.rlIntegrable_deriv t ⟨ht.1.le, ht.2.le⟩ ht.1)).1
  have hint_usq : ∀ i : Fin m, RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ (ur r).1 i ^ 2)) t := fun i ↦
    riemannLiouvilleIntegrable_deriv_sq hp.alpha_lt_one (hac_u i) ⟨ht.1, ht.2.le⟩ (hint_u i)
  have hint_rho : RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ (ur r).2)) t :=
    (caputoDeriv_comp_continuousLinearMap (fwRhoProj m)
      (hur.ac_on t ⟨ht.1.le, ht.2.le⟩ ht.1.le) ⟨ht.1, le_rfl⟩
      (hur.rlIntegrable_deriv t ⟨ht.1.le, ht.2.le⟩ ht.1)).1
  have hint_rhosq : RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ (ur r).2 ^ 2)) t :=
    riemannLiouvilleIntegrable_deriv_sq hp.alpha_lt_one hac_rho ⟨ht.1, ht.2.le⟩ hint_rho
  have hint_cusq : ∀ i : Fin m, RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ p.lyapunovWeight * (ur r).1 i ^ 2)) t := by
    intro i
    have heq : EqOn (deriv (fun r ↦ p.lyapunovWeight * (ur r).1 i ^ 2))
        (fun r ↦ p.lyapunovWeight * deriv (fun s ↦ (ur s).1 i ^ 2) r) (Ioo 0 t) := by
      intro s hs
      have hs' : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans ht.2⟩
      rw [deriv_const_mul _ (hdiff_usq i s hs')]
    have hi := hint_usq i
    have hmul : RiemannLiouvilleIntegrable (1 - p.alpha) 0
        (fun r ↦ p.lyapunovWeight * deriv (fun s ↦ (ur s).1 i ^ 2) r) t := by
      rw [riemannLiouvilleIntegrable_iff] at hi ⊢
      refine (hi.norm.const_mul |p.lyapunovWeight|).mono'
        ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).div_const
          _).aestronglyMeasurable measurableSet_Ioo).smul
          ((aestronglyMeasurable_deriv _ _).const_mul p.lyapunovWeight)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, norm_smul, norm_mul, Real.norm_eq_abs p.lyapunovWeight]
      exact le_of_eq (by ring)
    rw [riemannLiouvilleIntegrable_iff] at hmul ⊢
    exact hmul.congr_fun (fun s hs ↦ by dsimp only; congr 1; exact (heq hs).symm) measurableSet_Ioo
  have hcap_V : caputoDeriv p.alpha 0 V t =
      (∑ i : Fin m, p.lyapunovWeight * caputoDeriv p.alpha 0 (fun r ↦ (ur r).1 i ^ 2) t) +
        caputoDeriv p.alpha 0 (fun r ↦ (ur r).2 ^ 2) t := by
    have hsum_diff : ∀ s ∈ Ioo 0 S,
        DifferentiableAt ℝ (fun r ↦ ∑ i : Fin m, p.lyapunovWeight * (ur r).1 i ^ 2) s :=
      fun s hs ↦ DifferentiableAt.fun_sum fun i _ ↦ (hdiff_usq i s hs).const_mul _
    have hsum_int : RiemannLiouvilleIntegrable (1 - p.alpha) 0
        (deriv (fun r ↦ ∑ i : Fin m, p.lyapunovWeight * (ur r).1 i ^ 2)) t := by
      have heq : EqOn (deriv (fun r ↦ ∑ i : Fin m, p.lyapunovWeight * (ur r).1 i ^ 2))
          (fun r ↦ ∑ i : Fin m, deriv (fun s ↦ p.lyapunovWeight * (ur s).1 i ^ 2) r) (Ioo 0 t) := by
        intro s hs
        have hs' : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans ht.2⟩
        exact deriv_fun_sum fun i _ ↦ (hdiff_usq i s hs').const_mul _
      have hsum := riemannLiouvilleIntegrable_sum_fin hint_cusq
      rw [riemannLiouvilleIntegrable_iff] at hsum ⊢
      exact hsum.congr_fun (fun s hs ↦ by dsimp only; congr 1; exact (heq hs).symm)
        measurableSet_Ioo
    rw [caputoDeriv_add_of_differentiableAt hsum_diff hdiff_rhosq hsum_int hint_rhosq ht]
    congr 1
    rw [caputoDeriv_sum_fin_of_differentiableAt
      (fun i s hs ↦ (hdiff_usq i s hs).const_mul _) hint_cusq ht]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact caputoDeriv_const_mul_of_differentiableAt (hdiff_usq i) ht
  let W : ℝ := fixedWeightBound w
  let d : ℝ := p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2
  have hd_pos : 0 < d := hp.dissipGap_pos
  let K : ℝ := (m : ℝ) * p.actBound * W + p.jMax
  have hK_nn : 0 ≤ K := by
    have := hp.m_pos; have := hp.actBound_nonneg; have := fixedWeightBound_nonneg w
    have := hp.jMax_nonneg; positivity
  have hu_node : ∀ i : Fin m,
      (1 / 2 : ℝ) * caputoDeriv p.alpha 0 (fun r ↦ (ur r).1 i ^ 2) t ≤
        -(1 / 2 : ℝ) * d * (ur t).1 i ^ 2 + K ^ 2 / (2 * d) -
          P * ∑ j : Fin m, ((ur t).1 i - (ur t).1 j) * (ur t).1 i := by
    intro i
    have hali := alikhanov_quadratic_le hp.alpha_pos hp.alpha_lt_one (hac_u i) ht (hint_u i)
    have heq := (hur.component_caputoDeriv ⟨ht.1.le, ht.2.le⟩ ht.1).1 i
    rw [heq] at hali
    have hsyn_abs : |∑ j : Fin m, w i j * p.activation j ((ur t).1 j)| ≤
        (m : ℝ) * p.actBound * W := by
      calc |∑ j : Fin m, w i j * p.activation j ((ur t).1 j)|
          ≤ ∑ j : Fin m, |w i j * p.activation j ((ur t).1 j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, p.actBound * W := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, mul_comm]
            exact mul_le_mul (hp.activation_bounded j _) (abs_weight_le_fixedWeightBound w i j)
              (abs_nonneg _) hp.actBound_nonneg
        _ = (m : ℝ) * p.actBound * W := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hlin_abs : |(∑ j : Fin m, w i j * p.activation j ((ur t).1 j) + p.bias i) *
        (ur t).1 i| ≤ K * |(ur t).1 i| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |∑ j : Fin m, w i j * p.activation j ((ur t).1 j) + p.bias i|
          ≤ |∑ j : Fin m, w i j * p.activation j ((ur t).1 j)| + |p.bias i| := abs_add_le _ _
        _ ≤ (m : ℝ) * p.actBound * W + p.jMax := add_le_add hsyn_abs (hp.abs_bias_le i)
    have hcomp_sq : -d * (ur t).1 i ^ 2 + K * |(ur t).1 i| ≤
        -(1 / 2 : ℝ) * d * (ur t).1 i ^ 2 + K ^ 2 / (2 * d) := by
      have hsq : 0 ≤ (d * |(ur t).1 i| - K) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (d * |(ur t).1 i| - K) ^ 2 / (2 * d) := div_nonneg hsq (by positivity)
      have habs_sq : |(ur t).1 i| ^ 2 = (ur t).1 i ^ 2 := sq_abs _
      have hid : (d * |(ur t).1 i| - K) ^ 2 / (2 * d) =
          (1 / 2 : ℝ) * d * (ur t).1 i ^ 2 + K ^ 2 / (2 * d) - K * |(ur t).1 i| := by
        field_simp [hd_pos.ne']
        rw [← habs_sq]
        ring
      linarith
    have h1 : (ur t).1 i * (-p.decay i * (ur t).1 i) ≤ -p.aMin * (ur t).1 i ^ 2 := by
      have h1_eq : (ur t).1 i * (-p.decay i * (ur t).1 i) = -p.decay i * (ur t).1 i ^ 2 := by ring
      rw [h1_eq]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (hp.aMin_le i)) (sq_nonneg _)
    have h2 : (ur t).1 i * (p.memGain * memristorWindow (p.windowCap i) (ur t).2 * (ur t).1 i) ≤
        (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 * (ur t).1 i ^ 2 := by
      have h2_eq : (ur t).1 i *
          (p.memGain * memristorWindow (p.windowCap i) (ur t).2 * (ur t).1 i) =
          p.memGain * memristorWindow (p.windowCap i) (ur t).2 * (ur t).1 i ^ 2 := by ring
      rw [h2_eq]
      exact memristor_term_le hp.memGain_nonneg (hp.windowCap_pos i).le (hp.le_etaMax i)
    have h3 : (ur t).1 i * (∑ j : Fin m, w i j * p.activation j ((ur t).1 j) + p.bias i) ≤
        K * |(ur t).1 i| :=
      (le_abs_self _).trans (by rw [mul_comm]; exact hlin_abs)
    have hcoup_eq : (ur t).1 i * (P * ∑ j : Fin m, ((ur t).1 i - (ur t).1 j)) =
        P * ∑ j : Fin m, ((ur t).1 i - (ur t).1 j) * (ur t).1 i := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h_alg : (ur t).1 i *
        (-p.decay i * (ur t).1 i + ∑ j : Fin m, w i j * p.activation j ((ur t).1 j) +
          p.memGain * memristorWindow (p.windowCap i) (ur t).2 * (ur t).1 i + p.bias i -
          P * ∑ j : Fin m, ((ur t).1 i - (ur t).1 j)) =
        (ur t).1 i * (-p.decay i * (ur t).1 i) +
          (ur t).1 i * (p.memGain * memristorWindow (p.windowCap i) (ur t).2 * (ur t).1 i) +
          (ur t).1 i * (∑ j : Fin m, w i j * p.activation j ((ur t).1 j) + p.bias i) -
          P * ∑ j : Fin m, ((ur t).1 i - (ur t).1 j) * (ur t).1 i := by
      rw [← hcoup_eq]; ring
    linarith [show -p.aMin * (ur t).1 i ^ 2 +
        (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 * (ur t).1 i ^ 2 = -d * (ur t).1 i ^ 2 by
      dsimp [d]; ring]
  have hrho_node :
      (1 / 2 : ℝ) * caputoDeriv p.alpha 0 (fun r ↦ (ur r).2 ^ 2) t ≤
        (∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (ur t).1 i ^ 2) -
          (p.memDecay / 2) * (ur t).2 ^ 2 := by
    have hali := alikhanov_quadratic_le hp.alpha_pos hp.alpha_lt_one hac_rho ht hint_rho
    have heq := (hur.component_caputoDeriv ⟨ht.1.le, ht.2.le⟩ ht.1).2
    rw [heq] at hali
    have hsum_le : ∑ i : Fin m, p.memCoupling i * (ur t).1 i * (ur t).2 ≤
        ∑ i : Fin m, ((m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (ur t).1 i ^ 2 +
          p.memDecay / (2 * (m : ℝ)) * (ur t).2 ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hy := young_inequality_quad (u := (ur t).1 i) (ρ := (ur t).2)
        (γ := p.memCoupling i) hp.memDecay_pos (NeZero.one_le (n := m))
      have hgam_sq : p.memCoupling i ^ 2 ≤ p.gammaMax ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq.mpr (by
          rw [abs_abs, abs_of_nonneg hp.gammaMax_nonneg]
          exact hp.abs_memCoupling_le i)
      have hm_pos := hp.m_pos
      have hb_pos := hp.memDecay_pos
      have hterm : (m : ℝ) * p.memCoupling i ^ 2 / (2 * p.memDecay) * (ur t).1 i ^ 2 ≤
          (m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (ur t).1 i ^ 2 := by gcongr
      linarith
    have hsum_eval : ∑ i : Fin m, ((m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (ur t).1 i ^ 2 +
        p.memDecay / (2 * (m : ℝ)) * (ur t).2 ^ 2) =
        (∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (ur t).1 i ^ 2) +
          (p.memDecay / 2) * (ur t).2 ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := hp.m_pos.ne'
      field_simp [hm_ne]
    have hmul_sub :
        (ur t).2 * (∑ i : Fin m, p.memCoupling i * (ur t).1 i - p.memDecay * (ur t).2) =
        (∑ i : Fin m, p.memCoupling i * (ur t).1 i * (ur t).2) - p.memDecay * (ur t).2 ^ 2 := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · ring
    linarith
  have hC1_pos : 0 < p.lyapunovWeight := hp.lyapunovWeight_pos
  have hcoup_nonneg : 0 ≤ P * ∑ i : Fin m, ∑ j : Fin m, ((ur t).1 i - (ur t).1 j) * (ur t).1 i := by
    rw [coupling_sum_eq_half_sq]
    exact mul_nonneg hP (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
  have hsum_u : (1 / 2 : ℝ) *
      (∑ i : Fin m, p.lyapunovWeight * caputoDeriv p.alpha 0 (fun r ↦ (ur r).1 i ^ 2) t) ≤
      -(1 / 2 : ℝ) * p.lyapunovWeight * d * (∑ i : Fin m, (ur t).1 i ^ 2) +
        (m : ℝ) * p.lyapunovWeight * K ^ 2 / (2 * d) := by
    calc (1 / 2 : ℝ) *
          (∑ i : Fin m, p.lyapunovWeight * caputoDeriv p.alpha 0 (fun r ↦ (ur r).1 i ^ 2) t)
        = ∑ i : Fin m, p.lyapunovWeight *
            ((1 / 2 : ℝ) * caputoDeriv p.alpha 0 (fun r ↦ (ur r).1 i ^ 2) t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin m, p.lyapunovWeight *
            (-(1 / 2 : ℝ) * d * (ur t).1 i ^ 2 + K ^ 2 / (2 * d) -
              P * ∑ j : Fin m, ((ur t).1 i - (ur t).1 j) * (ur t).1 i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu_node i) hC1_pos.le
      _ = -(1 / 2 : ℝ) * p.lyapunovWeight * d * (∑ i : Fin m, (ur t).1 i ^ 2) +
            (m : ℝ) * p.lyapunovWeight * K ^ 2 / (2 * d) -
            p.lyapunovWeight *
              (P * ∑ i : Fin m, ∑ j : Fin m, ((ur t).1 i - (ur t).1 j) * (ur t).1 i) := by
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ -(1 / 2 : ℝ) * p.lyapunovWeight * d * (∑ i : Fin m, (ur t).1 i ^ 2) +
            (m : ℝ) * p.lyapunovWeight * K ^ 2 / (2 * d) := by
          linarith [mul_nonneg hC1_pos.le hcoup_nonneg]
  have hC1_id : p.lyapunovWeight * d - (m : ℝ) * p.gammaMax ^ 2 / p.memDecay = p.memDecay := by
    rw [FmHHNNParams.lyapunovWeight_def]
    dsimp [d]
    rw [div_mul_cancel₀ _ hd_pos.ne']
    ring
  have hC2_id : (m : ℝ) * p.lyapunovWeight * K ^ 2 / d = p.fixedWeightLyapunovRhs W := by
    rw [FmHHNNParams.fixedWeightLyapunovRhs_def, FmHHNNParams.lyapunovWeight_def]
    dsimp [K, W, d]
    have hrpow : (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ (-(2 : ℝ)) =
        ((p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd_pos.le, Real.rpow_natCast]
    rw [hrpow]
    field_simp [hd_pos.ne']
  have hδ_le_b : p.lyapunovDecay ≤ p.memDecay := hp.lyapunovDecay_le_memDecay
  have hδ_le_bC1 : p.lyapunovDecay * p.lyapunovWeight ≤ p.memDecay :=
    (mul_le_mul_of_nonneg_right hp.lyapunovDecay_le_div_lyapunovWeight hC1_pos.le).trans
      (by rw [div_mul_cancel₀ _ hC1_pos.ne'])
  have hδV_le : p.lyapunovDecay * V t ≤
      p.memDecay * (∑ i : Fin m, (ur t).1 i ^ 2) + p.memDecay * (ur t).2 ^ 2 := by
    dsimp [V]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
      (mul_le_mul_of_nonneg_right hδ_le_b (sq_nonneg _))
    calc p.lyapunovDecay * (p.lyapunovWeight * (ur t).1 i ^ 2)
        = (p.lyapunovDecay * p.lyapunovWeight) * (ur t).1 i ^ 2 := by ring
      _ ≤ p.memDecay * (ur t).1 i ^ 2 := mul_le_mul_of_nonneg_right hδ_le_bC1 (sq_nonneg _)
  have hsum_gamma : (∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (ur t).1 i ^ 2) =
      (1 / 2 : ℝ) * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay) * (∑ i : Fin m, (ur t).1 i ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  dsimp [W] at hC2_id
  have hhalf_cap : (1 / 2 : ℝ) * caputoDeriv p.alpha 0 V t ≤
      -(1 / 2 : ℝ) * p.memDecay * (∑ i : Fin m, (ur t).1 i ^ 2) -
        (1 / 2 : ℝ) * p.memDecay * (ur t).2 ^ 2 +
        (1 / 2 : ℝ) * p.fixedWeightLyapunovRhs (fixedWeightBound w) := by
    have h1 : -(1 / 2 : ℝ) * p.lyapunovWeight * d * (∑ i : Fin m, (ur t).1 i ^ 2) +
          (1 / 2 : ℝ) * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay) * (∑ i : Fin m, (ur t).1 i ^ 2) =
        -(1 / 2 : ℝ) * p.memDecay * (∑ i : Fin m, (ur t).1 i ^ 2) := by
      linear_combination -(1 / 2 : ℝ) * (∑ i : Fin m, (ur t).1 i ^ 2) * hC1_id
    have h2 : (m : ℝ) * p.lyapunovWeight * K ^ 2 / (2 * d) =
        (1 / 2 : ℝ) * p.fixedWeightLyapunovRhs (fixedWeightBound w) := by
      rw [← hC2_id]
      field_simp
    linarith
  linarith

/-- Global existence and uniqueness for the fixed-weight recursive network. -/
theorem existsUnique_global_fixedWeight_solution {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (ur₀ : FixedWeightState m) :
    ∃ ur : ℝ → FixedWeightState m, IsGlobalFixedWeightSolution p w P ur₀ ur ∧
      ∀ ur' : ℝ → FixedWeightState m, IsGlobalFixedWeightSolution p w P ur₀ ur' →
        EqOn ur' ur (Ici 0) := by
  let V₀ : ℝ := ∑ i : Fin m, p.lyapunovWeight * ur₀.1 i ^ 2 + ur₀.2 ^ 2
  let minC : ℝ := min p.lyapunovWeight 1
  have hminC_pos : 0 < minC := lt_min hp.lyapunovWeight_pos zero_lt_one
  let W : ℝ := fixedWeightBound w
  let Q_ur : ℝ := (V₀ + (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha) / minC
  let B_unif : ℝ := Real.sqrt (max Q_ur 0) + 1
  have hB_const : MonotoneOn (fun _ : ℝ ↦ B_unif) (Ici 0) := fun _ _ _ _ _ ↦ le_rfl
  refine existsUnique_globalCaputoSolution_of_dissipative_bound hp.alpha_pos hp.alpha_lt_one
    (locallyLipschitz_fixedWeightVectorField hp w P) hB_const fun S hS ur hv t ht ↦ ?_
  have hV0_nn : 0 ≤ V₀ :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
      (sq_nonneg _)
  have hterm_nn : 0 ≤ (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha :=
    mul_nonneg (div_nonneg (hp.fixedWeightLyapunovRhs_nonneg _)
      hp.lyapunovDecay_pos.le) (Real.Gamma_pos_of_pos hp.alpha_pos).le
  have hur_sq_le : ∑ i : Fin m, (ur t).1 i ^ 2 + (ur t).2 ^ 2 ≤ Q_ur := by
    rcases eq_or_lt_of_le hS with rfl | hS_pos
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      rw [hv.init, le_div_iff₀' hminC_pos]
      have hlow : minC * (∑ i : Fin m, ur₀.1 i ^ 2 + ur₀.2 ^ 2) ≤ V₀ := by
        dsimp [V₀, minC]
        rw [mul_add, Finset.mul_sum]
        exact add_le_add
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          ((mul_le_mul_of_nonneg_right (min_le_right p.lyapunovWeight 1)
            (sq_nonneg ur₀.2)).trans_eq (one_mul _))
      linarith
    · obtain ⟨hac_V, hcap_V⟩ := fixedWeight_lyapunov_caputo_bound hp w hP hS_pos hv
      have hgron := caputo_gronwall_gamma_le hp.alpha_pos hp.alpha_lt_one hp.lyapunovDecay_pos
        (hp.fixedWeightLyapunovRhs_nonneg _) hac_V
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          le_sub_iff_add_le.mpr (hcap_V s hs)) ht
      simp only [sub_zero] at hgron
      have hml_rat : Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) ≤
          Real.Gamma (1 + p.alpha) /
            (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha) := by
        rw [neg_mul]
        exact Real.mittagLefflerOne_neg_le_Gamma_add_one_div hp.alpha_pos hp.alpha_lt_one
          (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg ht.1 _))
      have hml_pos : 0 < Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) := by
        rw [Real.mittagLefflerOne_def, neg_mul]
        exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
          (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg ht.1 _))
      have hrat_le : Real.Gamma (1 + p.alpha) /
          (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha) ≤ 1 := by
        have hden : 0 < Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha :=
          add_pos_of_pos_of_nonneg (Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos]))
            (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg ht.1 p.alpha))
        rw [div_le_one hden]
        linarith [mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg ht.1 p.alpha)]
      have hV0_eq : ∑ i : Fin m, p.lyapunovWeight * (ur 0).1 i ^ 2 + (ur 0).2 ^ 2 = V₀ := by
        have hinit := hv.init
        dsimp [V₀]
        rw [hinit]
      rw [hV0_eq] at hgron
      rw [le_div_iff₀' hminC_pos]
      have hlow : minC * (∑ i : Fin m, (ur t).1 i ^ 2 + (ur t).2 ^ 2) ≤
          ∑ i : Fin m, p.lyapunovWeight * (ur t).1 i ^ 2 + (ur t).2 ^ 2 := by
        dsimp [minC]
        rw [mul_add, Finset.mul_sum]
        exact add_le_add
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          ((mul_le_mul_of_nonneg_right (min_le_right p.lyapunovWeight 1)
            (sq_nonneg ((ur t).2))).trans_eq (one_mul _))
      have ht1 : V₀ * Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) ≤ V₀ :=
        mul_le_of_le_one_right hV0_nn (hml_rat.trans hrat_le)
      have ht2 : (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha *
          (1 - Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha)) ≤
          (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha :=
        mul_le_of_le_one_right hterm_nn (by linarith)
      linarith
  have hu_norm : ‖(ur t).1‖ ≤ Real.sqrt (max Q_ur 0) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_max_left Q_ur 0).trans'
      (((Finset.single_le_sum (fun j _ ↦ sq_nonneg ((ur t).1 j)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (sq_nonneg _))).trans hur_sq_le))
  have hrho_norm : ‖(ur t).2‖ ≤ Real.sqrt (max Q_ur 0) := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_max_left Q_ur 0).trans'
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg ((ur t).1 j))).trans
        hur_sq_le))
  rw [Prod.norm_def, max_le_iff]
  exact ⟨hu_norm.trans (by linarith), hrho_norm.trans (by linarith)⟩

/-- Canonical global Caputo solution for the fixed-weight recursive network. -/
noncomputable def globalFixedWeightSolution {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (ur₀ : FixedWeightState m) : ℝ → FixedWeightState m :=
  Classical.choose (existsUnique_global_fixedWeight_solution hp w hP ur₀)

theorem globalFixedWeightSolution_spec {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (ur₀ : FixedWeightState m) :
    IsGlobalFixedWeightSolution p w P ur₀ (globalFixedWeightSolution hp w hP ur₀) :=
  (Classical.choose_spec (existsUnique_global_fixedWeight_solution hp w hP ur₀)).1

end FixedWeightDynamics

end Papers.arxiv_2510_20949
