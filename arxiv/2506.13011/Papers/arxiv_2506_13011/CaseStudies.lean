module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Shakhesi, Alexander Katriniok, W. P.
   M. H. Heemels, "Counterexample-Guided Synthesis of Robust Discrete-Time Control Barrier
   Functions", arXiv:2506.13011 (v1), https://arxiv.org/abs/2506.13011, DOI:
   https://doi.org/10.1109/LCSYS.2025.3578971. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13011.Defs
public import Papers.arxiv_2506_13011.BarrierSafety

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexample Witness and Numerical Case Studies for R-DTCBF Synthesis

This module formalizes under standard Lean axioms:
1. **Counterexample to the unrepaired sufficient condition (`lemma1_unrepaired_counterexample`)**:
   an explicit 1D discrete-time system satisfying all standing assumptions whose barrier function
   is $0$-Lipschitz on its zero-superlevel set $\mathcal{C} = [0, \infty)$ and satisfies the
   nominal margin condition $\mathcal{H}(x, u) \ge 0$, yet fails both the R-DTCBF inequality and
   robust controlled invariance because $h$ drops to $-10$ immediately outside $\mathcal{C}$.
2. **Numerical Case Study 1 (`polyDynamics`, `polyCBF`, `polyGamma`)**: the forward-Euler
   discretized 2D polynomial system subject to bounded disturbances $\|w\| \le 0.04$, verifying
   all standing assumptions, class-$\mathcal{K}_\infty^{\le \mathrm{id}}$ properties, and
   $\mathcal{C} \subseteq \mathcal{S}$ via a sum-of-squares certificate.
3. **Numerical Case Study 2 (`cartpoleDynamics`, `cartpoleCBF`, `cartpoleGamma`)**: the
   4D discretized cart-pole system, verifying the standing assumptions,
   class-$\mathcal{K}_\infty^{\le \mathrm{id}}$ properties, and
   $\mathcal{C} \subseteq \mathcal{S}$ via a sum-of-squares certificate and $\pi > 3.14$.

## Source correspondence
- `Sections/Definition-DTCBFs.tex:47-73` (`lemma:sufficient-RDTCBF`): necessity of extending
  Lipschitz continuity from $\mathcal{C}$ to its $w_{\max}$-fattening.
- `Sections/Example-Cartpole.tex:2-61`: polynomial system subject to disturbances and learned
  quadratic R-DTCBF pair $(h, \gamma)$.
- `Sections/Example-Cartpole.tex:63-90`: discretized cart-pole system and learned quadratic
  R-DTCBF pair $(h, \gamma)$.
-/

@[expose] public section

namespace Papers.arxiv_2506_13011

open Filter Set

noncomputable section

private lemma continuous_toLp_fin {α : Type*} [TopologicalSpace α] {n : ℕ}
    {g : Fin n → α → ℝ} (hg : ∀ i : Fin n, Continuous (g i)) :
    Continuous (fun y : α ↦ WithLp.toLp 2 (fun i : Fin n ↦ g i y)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.comp (continuous_pi hg)

/-! ### Counterexample to the Unrepaired Lemma 1 -/

/-- Zero nominal dynamics $f(x, u) = 0$ on $\mathbb{R}^1 \times \mathbb{R}^1$. -/
def ceDynamics (_xu : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  0

@[simp]
lemma ceDynamics_apply (xu : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ceDynamics xu = 0 :=
  rfl

/-- Admissible control box $\mathbb{U} = [-1, 1] \subseteq \mathbb{R}^1$. -/
def ceControlSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  boxSet (WithLp.toLp 2 ![-1]) (WithLp.toLp 2 ![1])

lemma ceControlSet_def :
    ceControlSet = boxSet (WithLp.toLp 2 ![-1]) (WithLp.toLp 2 ![1]) :=
  rfl

/-- Disturbance box $\mathbb{W} = [-1, 1] \subseteq \mathbb{R}^1$. -/
def ceDisturbanceSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  boxSet (WithLp.toLp 2 ![-1]) (WithLp.toLp 2 ![1])

lemma ceDisturbanceSet_def :
    ceDisturbanceSet = boxSet (WithLp.toLp 2 ![-1]) (WithLp.toLp 2 ![1]) :=
  rfl

/-- Safe-set defining functions $s_0(x) = 2 - x_0$ and $s_1(x) = 2 + x_0$ for
$\mathcal{S} = [-2, 2]$. -/
def ceSafeFunctions (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ![2 - x 0, 2 + x 0] i

@[simp]
lemma ceSafeFunctions_zero (x : EuclideanSpace ℝ (Fin 1)) :
    ceSafeFunctions 0 x = 2 - x 0 :=
  rfl

@[simp]
lemma ceSafeFunctions_one (x : EuclideanSpace ℝ (Fin 1)) :
    ceSafeFunctions 1 x = 2 + x 0 :=
  rfl

/-- Discontinuous candidate barrier $h(x) = 1$ for $x_0 \ge 0$ and $h(x) = -10$ for $x_0 < 0$. -/
def ceBarrier (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 ≤ x 0 then 1 else -10

lemma ceBarrier_def (x : EuclideanSpace ℝ (Fin 1)) :
    ceBarrier x = if 0 ≤ x 0 then 1 else -10 :=
  rfl

@[simp]
lemma ceBarrier_of_nonneg {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 ≤ x 0) :
    ceBarrier x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
lemma ceBarrier_of_neg {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 < 0) :
    ceBarrier x = -10 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- Counterexample showing that Lipschitz continuity solely on $\mathcal{C} = \{x \mid h(x) \ge 0\}$
(without extending to the $w_{\max}$-fattening of $\mathcal{C}$) does not suffice for the R-DTCBF
property or robust controlled invariance: all standing assumptions and the nominal margin
inequality $\mathcal{H}(x, u) \ge L_h w_{\max}$ hold with $L_h = 0$ and $\gamma(r) = r$, yet
$(h, \gamma)$ fails to be an R-DTCBF pair and $\mathcal{C}$ is not robust controlled invariant. -/
theorem lemma1_unrepaired_counterexample :
    SafeSetBounded (safeSet ceSafeFunctions) ∧
      DynamicsAndSafeContinuous ceDynamics ceSafeFunctions ∧
      ControlAdmissibleBox ceControlSet (WithLp.toLp 2 ![-1]) (WithLp.toLp 2 ![1]) ∧
      IsBoundedDisturbanceSet ceDisturbanceSet 1 ∧
      zeroSuperlevelSet ceBarrier = {x | 0 ≤ x 0} ∧
      IsLipschitzOnReal 0 ceBarrier (zeroSuperlevelSet ceBarrier) ∧
      IsClassKInftyLeId (linearClassK 1) ∧
      (∀ x ∈ zeroSuperlevelSet ceBarrier,
        ∃ u ∈ ceControlSet, 0 * 1 ≤ rdtcbfOperator ceDynamics ceBarrier (linearClassK 1) x u) ∧
      ¬ IsRDTCBFFor ceDynamics ceControlSet ceDisturbanceSet ceBarrier (linearClassK 1) ∧
      ¬ IsRobustControlledInvariant ceDynamics ceControlSet ceDisturbanceSet
        (zeroSuperlevelSet ceBarrier) := by
  have hsafe_eq :
      safeSet ceSafeFunctions = boxSet (WithLp.toLp 2 ![-2]) (WithLp.toLp 2 ![2]) := by
    ext x
    simp only [mem_safeSet, mem_boxSet, Fin.forall_fin_two, ceSafeFunctions_zero,
      ceSafeFunctions_one, Fin.forall_fin_one, Matrix.cons_val_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hsafe_bdd : SafeSetBounded (safeSet ceSafeFunctions) := by
    rw [safeSetBounded_def, hsafe_eq]
    exact (isCompact_boxSet _ _).isBounded
  have hcont : DynamicsAndSafeContinuous ceDynamics ceSafeFunctions := by
    refine ⟨continuous_const, fun i ↦ ?_⟩
    fin_cases i
    · exact continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    · exact continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hctrl_box :
      ControlAdmissibleBox ceControlSet (WithLp.toLp 2 ![-1]) (WithLp.toLp 2 ![1]) := by
    refine ⟨fun i ↦ ?_, ceControlSet_def⟩
    fin_cases i
    norm_num
  have hdist_bdd : IsBoundedDisturbanceSet ceDisturbanceSet 1 := by
    refine ⟨zero_le_one, fun w hw ↦ ?_⟩
    rw [ceDisturbanceSet_def, mem_boxSet] at hw
    have hw0 := hw 0
    simp only [Matrix.cons_val_zero] at hw0
    have hsq : ‖w‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs]
      nlinarith [hw0.1, hw0.2]
    nlinarith [norm_nonneg w]
  have hsup : zeroSuperlevelSet ceBarrier = {x | 0 ≤ x 0} := by
    ext x
    simp only [mem_zeroSuperlevelSet, mem_ofPred_eq]
    by_cases hx : 0 ≤ x 0
    · simp [hx]
    · have hxlt : x 0 < 0 := not_le.mp hx
      simp [hx, hxlt]
  have hlip : IsLipschitzOnReal 0 ceBarrier (zeroSuperlevelSet ceBarrier) := by
    refine ⟨le_rfl, fun x hx y hy ↦ ?_⟩
    rw [hsup, mem_ofPred_eq] at hx hy
    simp [hx, hy]
  have hγ : IsClassKInftyLeId (linearClassK 1) :=
    isClassKInftyLeId_linearClassK zero_lt_one le_rfl
  have hop : ∀ x ∈ zeroSuperlevelSet ceBarrier,
      ∃ u ∈ ceControlSet, 0 * 1 ≤ rdtcbfOperator ceDynamics ceBarrier (linearClassK 1) x u := by
    intro x hx
    rw [hsup, mem_ofPred_eq] at hx
    refine ⟨0, ?_, ?_⟩
    · rw [ceControlSet_def, mem_boxSet]
      intro i
      fin_cases i
      simp
    · rw [rdtcbfOperator_def, ceDynamics_apply, ceBarrier_of_nonneg hx,
        ceBarrier_of_nonneg (by simp)]
      simp
  have hnot_inv : ¬ IsRobustControlledInvariant ceDynamics ceControlSet ceDisturbanceSet
      (zeroSuperlevelSet ceBarrier) := by
    intro hinv
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ zeroSuperlevelSet ceBarrier := by
      rw [hsup, mem_ofPred_eq]
      simp
    rcases hinv 0 h0_mem with ⟨u, _, huW⟩
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    have hw_mem : w ∈ ceDisturbanceSet := by
      rw [ceDisturbanceSet_def, mem_boxSet]
      intro i
      fin_cases i
      simp [w]
    have hnext := huW w hw_mem
    rw [hsup, mem_ofPred_eq] at hnext
    simp [w] at hnext
    linarith
  have hnot_bf :
      ¬ IsRDTCBFFor ceDynamics ceControlSet ceDisturbanceSet ceBarrier (linearClassK 1) :=
    fun hbf ↦ hnot_inv (robustControlledInvariant_of_rdtcbfFor hbf)
  exact ⟨hsafe_bdd, hcont, hctrl_box, hdist_bdd, hsup, hlip, hγ, hop, hnot_bf, hnot_inv⟩

/-! ### Numerical Case Study 1: Polynomial System Subject to Disturbances -/

/-- Forward-Euler discretized 2D polynomial system ($T_s = 0.1$). -/
def polyDynamics (xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    xu.1 0 + xu.1 1 * (1 / 10) + ((xu.1 0) ^ 2 + xu.1 1 + 1) * (1 / 10) * xu.2 0,
    xu.1 1 + (xu.1 0 + (1 / 3) * (xu.1 0) ^ 3 + xu.1 1) * (1 / 10) +
      ((xu.1 1) ^ 2 + xu.1 0 + 1) * (1 / 10) * xu.2 1
  ]

@[simp]
lemma polyDynamics_apply_zero (xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    polyDynamics xu 0 =
      xu.1 0 + xu.1 1 * (1 / 10) + ((xu.1 0) ^ 2 + xu.1 1 + 1) * (1 / 10) * xu.2 0 :=
  rfl

@[simp]
lemma polyDynamics_apply_one (xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    polyDynamics xu 1 =
      xu.1 1 + (xu.1 0 + (1 / 3) * (xu.1 0) ^ 3 + xu.1 1) * (1 / 10) +
        ((xu.1 1) ^ 2 + xu.1 0 + 1) * (1 / 10) * xu.2 1 :=
  rfl

/-- Control box $\mathbb{U} = [-1.5, 1.5]^2 \subseteq \mathbb{R}^2$. -/
def polyControlSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  boxSet (WithLp.toLp 2 ![-3 / 2, -3 / 2]) (WithLp.toLp 2 ![3 / 2, 3 / 2])

lemma polyControlSet_def :
    polyControlSet = boxSet (WithLp.toLp 2 ![-3 / 2, -3 / 2]) (WithLp.toLp 2 ![3 / 2, 3 / 2]) :=
  rfl

/-- Euclidean disturbance ball $\mathbb{W} = \{w \in \mathbb{R}^2 \mid \|w\| \le 0.04\}$. -/
def polyDisturbanceSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ ≤ 1 / 25}

@[simp]
lemma mem_polyDisturbanceSet {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ polyDisturbanceSet ↔ ‖w‖ ≤ 1 / 25 :=
  Iff.rfl

/-- Safe-set defining function $s_0(x) = 3 - (x_1^2 + x_2^2)$ for
$\mathcal{S} = \{x \in \mathbb{R}^2 \mid x_1^2 + x_2^2 \le 3\}$. -/
def polySafeFunc (_i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 - ((x 0) ^ 2 + (x 1) ^ 2)

@[simp]
lemma polySafeFunc_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    polySafeFunc i x = 3 - ((x 0) ^ 2 + (x 1) ^ 2) :=
  rfl

/-- Safe set $\mathcal{S} = \{x \in \mathbb{R}^2 \mid x_1^2 + x_2^2 \le 3\}$. -/
def polySafeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  safeSet polySafeFunc

lemma polySafeSet_def : polySafeSet = safeSet polySafeFunc :=
  rfl

/-- Synthesized quadratic R-DTCBF
$h(x) = -1.14 x_1^2 - 1.02 x_1 x_2 - 1.19 x_2^2 + 0.62 x_1 + 0.11 x_2 + 1$. -/
def polyCBF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(114 / 100) * (x 0) ^ 2 - (102 / 100) * (x 0) * (x 1) - (119 / 100) * (x 1) ^ 2 +
    (62 / 100) * (x 0) + (11 / 100) * (x 1) + 1

lemma polyCBF_def (x : EuclideanSpace ℝ (Fin 2)) :
    polyCBF x =
      -(114 / 100) * (x 0) ^ 2 - (102 / 100) * (x 0) * (x 1) - (119 / 100) * (x 1) ^ 2 +
        (62 / 100) * (x 0) + (11 / 100) * (x 1) + 1 :=
  rfl

/-- Synthesized linear comparison function $\gamma(r) = 0.9 r$. -/
def polyGamma : ℝ → ℝ :=
  linearClassK (9 / 10)

@[simp]
lemma polyGamma_apply (r : ℝ) : polyGamma r = (9 / 10) * r :=
  rfl

theorem polyControlSet_box :
    ControlAdmissibleBox polyControlSet
      (WithLp.toLp 2 ![-3 / 2, -3 / 2]) (WithLp.toLp 2 ![3 / 2, 3 / 2]) := by
  refine ⟨fun i ↦ ?_, polyControlSet_def⟩
  fin_cases i <;> norm_num

theorem polyDisturbanceSet_bounded :
    IsBoundedDisturbanceSet polyDisturbanceSet (1 / 25) :=
  ⟨by norm_num, fun _ hw ↦ mem_polyDisturbanceSet.mp hw⟩

theorem polyDynamics_and_safe_continuous :
    DynamicsAndSafeContinuous polyDynamics polySafeFunc := by
  have hx0 : Continuous (fun xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ xu.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
  have hx1 : Continuous (fun xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ xu.1 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
  have hu0 : Continuous (fun xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ xu.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  have hu1 : Continuous (fun xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ xu.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  refine ⟨?_, fun i ↦ ?_⟩
  · have hcomp : ∀ i : Fin 2, Continuous
        (fun xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ![xu.1 0 + xu.1 1 * (1 / 10) + ((xu.1 0) ^ 2 + xu.1 1 + 1) * (1 / 10) * xu.2 0,
          xu.1 1 + (xu.1 0 + (1 / 3) * (xu.1 0) ^ 3 + xu.1 1) * (1 / 10) +
            ((xu.1 1) ^ 2 + xu.1 0 + 1) * (1 / 10) * xu.2 1] i) := by
      intro i
      fin_cases i
      · change Continuous fun xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          xu.1 0 + xu.1 1 * (1 / 10) + ((xu.1 0) ^ 2 + xu.1 1 + 1) * (1 / 10) * xu.2 0
        fun_prop
      · change Continuous fun xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          xu.1 1 + (xu.1 0 + (1 / 3) * (xu.1 0) ^ 3 + xu.1 1) * (1 / 10) +
            ((xu.1 1) ^ 2 + xu.1 0 + 1) * (1 / 10) * xu.2 1
        fun_prop
    exact continuous_toLp_fin hcomp
  · have hs0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hs1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have heq : polySafeFunc i = fun x : EuclideanSpace ℝ (Fin 2) ↦ 3 - ((x 0) ^ 2 + (x 1) ^ 2) :=
      funext (polySafeFunc_apply i)
    rw [heq]
    exact continuous_const.sub ((hs0.pow 2).add (hs1.pow 2))

theorem polySafeSet_bounded : SafeSetBounded polySafeSet := by
  rw [safeSetBounded_def, polySafeSet_def]
  have hsub :
      safeSet polySafeFunc ⊆ boxSet (WithLp.toLp 2 ![-2, -2]) (WithLp.toLp 2 ![2, 2]) := by
    intro x hx
    rw [mem_safeSet] at hx
    have h0 := hx 0
    simp only [polySafeFunc_apply] at h0
    rw [mem_boxSet]
    intro i
    fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact (isCompact_boxSet _ _).isBounded.subset hsub

theorem isClassKInftyLeId_polyGamma : IsClassKInftyLeId polyGamma :=
  isClassKInftyLeId_linearClassK (by norm_num) (by norm_num)

theorem zero_mem_polyCBF_superlevel : 0 ∈ zeroSuperlevelSet polyCBF := by
  rw [mem_zeroSuperlevelSet, polyCBF_def]
  norm_num

theorem polyCBF_superlevel_subset_safeSet : zeroSuperlevelSet polyCBF ⊆ polySafeSet := by
  intro x hx
  rw [mem_zeroSuperlevelSet, polyCBF_def] at hx
  rw [polySafeSet_def, mem_safeSet]
  intro i
  simp only [polySafeFunc_apply]
  have hsq1 : 0 ≤ (8 * x 0 + (51 / 8) * x 1 - 31 / 8) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (x 1 + 1229 / 1815) ^ 2 := sq_nonneg _
  have hid :
      50 * (3 - ((x 0) ^ 2 + (x 1) ^ 2)) -
        100 * (-(114 / 100) * (x 0) ^ 2 - (102 / 100) * (x 0) * (x 1) - (119 / 100) * (x 1) ^ 2 +
          (62 / 100) * (x 0) + (11 / 100) * (x 1) + 1) =
      (8 * x 0 + (51 / 8) * x 1 - 31 / 8) ^ 2 + (1815 / 64) * (x 1 + 1229 / 1815) ^ 2 +
        2553344 / (64 * 1815) := by
    ring
  linarith

/-! ### Numerical Case Study 2: Cart-Pole -/

/-- Forward-Euler discretized 4D cart-pole dynamics with $m_c = 2$, $m_p = 0.1$, $L = 1$,
$T_s = 0.01$, and gravity parameter $g \in \mathbb{R}$. -/
def cartpoleDynamics (g : ℝ) (xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 4) :=
  let d := 2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2
  WithLp.toLp 2 ![
    xu.1 0 + xu.1 1 * (1 / 100),
    xu.1 1 + (1 / 100) * (xu.2 0 +
      (1 / 10) * Real.sin (xu.1 2) * (1 * (xu.1 3) ^ 2 - g * Real.cos (xu.1 2))) / d,
    xu.1 2 + xu.1 3 * (1 / 100),
    xu.1 3 + (1 / 100) * (-xu.2 0 * Real.cos (xu.1 2) -
      (1 / 10) * 1 * (xu.1 3) ^ 2 * Real.cos (xu.1 2) * Real.sin (xu.1 2) +
      (2 + 1 / 10) * g * Real.sin (xu.1 2)) / (1 * d)
  ]

lemma cartpoleDynamics_def (g : ℝ)
    (xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)) :
    cartpoleDynamics g xu =
      let d := 2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2
      WithLp.toLp 2 ![
        xu.1 0 + xu.1 1 * (1 / 100),
        xu.1 1 + (1 / 100) * (xu.2 0 +
          (1 / 10) * Real.sin (xu.1 2) * (1 * (xu.1 3) ^ 2 - g * Real.cos (xu.1 2))) / d,
        xu.1 2 + xu.1 3 * (1 / 100),
        xu.1 3 + (1 / 100) * (-xu.2 0 * Real.cos (xu.1 2) -
          (1 / 10) * 1 * (xu.1 3) ^ 2 * Real.cos (xu.1 2) * Real.sin (xu.1 2) +
          (2 + 1 / 10) * g * Real.sin (xu.1 2)) / (1 * d)
      ] :=
  rfl

/-- Control box $\mathbb{U} = [-30, 30] \subseteq \mathbb{R}^1$ for the cart-pole force. -/
def cartpoleControlSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  boxSet (WithLp.toLp 2 ![-30]) (WithLp.toLp 2 ![30])

lemma cartpoleControlSet_def :
    cartpoleControlSet = boxSet (WithLp.toLp 2 ![-30]) (WithLp.toLp 2 ![30]) :=
  rfl

/-- Safe-set defining function $s_0(x) = (\pi / 4)^2 - (\theta^2 + \omega^2)$ for
$\mathcal{S} = \{x \in \mathbb{R}^4 \mid \theta^2 + \omega^2 \le (\pi / 4)^2\}$. -/
def cartpoleSafeFunc (_i : Fin 1) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (Real.pi / 4) ^ 2 - ((x 2) ^ 2 + (x 3) ^ 2)

@[simp]
lemma cartpoleSafeFunc_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 4)) :
    cartpoleSafeFunc i x = (Real.pi / 4) ^ 2 - ((x 2) ^ 2 + (x 3) ^ 2) :=
  rfl

/-- Safe set $\mathcal{S} = \{x \in \mathbb{R}^4 \mid \theta^2 + \omega^2 \le (\pi / 4)^2\}$. -/
def cartpoleSafeSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  safeSet cartpoleSafeFunc

lemma cartpoleSafeSet_def : cartpoleSafeSet = safeSet cartpoleSafeFunc :=
  rfl

/-- Synthesized quadratic R-DTCBF
$h(x) = -35.0 \omega^2 - 29.9 \theta^2 - 5.1 \omega \theta + 1.3 \omega + 7.3 \theta + 12.0$. -/
def cartpoleCBF (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -35 * (x 3) ^ 2 - (299 / 10) * (x 2) ^ 2 - (51 / 10) * (x 3) * (x 2) +
    (13 / 10) * (x 3) + (73 / 10) * (x 2) + 12

lemma cartpoleCBF_def (x : EuclideanSpace ℝ (Fin 4)) :
    cartpoleCBF x =
      -35 * (x 3) ^ 2 - (299 / 10) * (x 2) ^ 2 - (51 / 10) * (x 3) * (x 2) +
        (13 / 10) * (x 3) + (73 / 10) * (x 2) + 12 :=
  rfl

/-- Synthesized identity comparison function $\gamma(r) = r$. -/
def cartpoleGamma : ℝ → ℝ :=
  linearClassK 1

@[simp]
lemma cartpoleGamma_apply (r : ℝ) : cartpoleGamma r = r := by
  simp [cartpoleGamma]

theorem cartpoleControlSet_box :
    ControlAdmissibleBox cartpoleControlSet (WithLp.toLp 2 ![-30]) (WithLp.toLp 2 ![30]) := by
  refine ⟨fun i ↦ ?_, cartpoleControlSet_def⟩
  fin_cases i
  norm_num

theorem cartpoleDynamics_and_safe_continuous (g : ℝ) :
    DynamicsAndSafeContinuous (cartpoleDynamics g) cartpoleSafeFunc := by
  have hx0 : Continuous (fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦ xu.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).comp continuous_fst
  have hx1 : Continuous (fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦ xu.1 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).comp continuous_fst
  have hx2 : Continuous (fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦ xu.1 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).comp continuous_fst
  have hx3 : Continuous (fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦ xu.1 3) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3).comp continuous_fst
  have hu0 : Continuous (fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦ xu.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
  have hd_cont : Continuous (fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
      2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2) := by
    fun_prop
  have hd_ne : ∀ xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1),
      2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2 ≠ 0 := by
    intro xu
    have hsin : 0 ≤ (Real.sin (xu.1 2)) ^ 2 := sq_nonneg _
    linarith
  refine ⟨?_, fun i ↦ ?_⟩
  · have hcomp : ∀ i : Fin 4, Continuous
        (fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
        ![xu.1 0 + xu.1 1 * (1 / 100),
          xu.1 1 + (1 / 100) * (xu.2 0 +
            (1 / 10) * Real.sin (xu.1 2) * (1 * (xu.1 3) ^ 2 - g * Real.cos (xu.1 2))) /
            (2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2),
          xu.1 2 + xu.1 3 * (1 / 100),
          xu.1 3 + (1 / 100) * (-xu.2 0 * Real.cos (xu.1 2) -
            (1 / 10) * 1 * (xu.1 3) ^ 2 * Real.cos (xu.1 2) * Real.sin (xu.1 2) +
            (2 + 1 / 10) * g * Real.sin (xu.1 2)) /
            (1 * (2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2))] i) := by
      intro i
      fin_cases i
      · change Continuous fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
          xu.1 0 + xu.1 1 * (1 / 100)
        fun_prop
      · change Continuous fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
          xu.1 1 + (1 / 100) * (xu.2 0 +
            (1 / 10) * Real.sin (xu.1 2) * (1 * (xu.1 3) ^ 2 - g * Real.cos (xu.1 2))) /
            (2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2)
        exact hx1.add ((continuous_const.mul (hu0.add ((continuous_const.mul
          (Real.continuous_sin.comp hx2)).mul ((continuous_const.mul (hx3.pow 2)).sub
          (continuous_const.mul (Real.continuous_cos.comp hx2)))))).div hd_cont hd_ne)
      · change Continuous fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
          xu.1 2 + xu.1 3 * (1 / 100)
        fun_prop
      · change Continuous fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
          xu.1 3 + (1 / 100) * (-xu.2 0 * Real.cos (xu.1 2) -
            (1 / 10) * 1 * (xu.1 3) ^ 2 * Real.cos (xu.1 2) * Real.sin (xu.1 2) +
            (2 + 1 / 10) * g * Real.sin (xu.1 2)) /
            (1 * (2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2))
        have hnum : Continuous (fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
            (1 / 100) * (-xu.2 0 * Real.cos (xu.1 2) -
              (1 / 10) * 1 * (xu.1 3) ^ 2 * Real.cos (xu.1 2) * Real.sin (xu.1 2) +
              (2 + 1 / 10) * g * Real.sin (xu.1 2))) := by
          fun_prop
        exact hx3.add (hnum.div (continuous_const.mul hd_cont) fun xu ↦
          mul_ne_zero one_ne_zero (hd_ne xu))
    have heq : cartpoleDynamics g = fun xu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 (fun i : Fin 4 ↦
          ![xu.1 0 + xu.1 1 * (1 / 100),
            xu.1 1 + (1 / 100) * (xu.2 0 +
              (1 / 10) * Real.sin (xu.1 2) * (1 * (xu.1 3) ^ 2 - g * Real.cos (xu.1 2))) /
              (2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2),
            xu.1 2 + xu.1 3 * (1 / 100),
            xu.1 3 + (1 / 100) * (-xu.2 0 * Real.cos (xu.1 2) -
              (1 / 10) * 1 * (xu.1 3) ^ 2 * Real.cos (xu.1 2) * Real.sin (xu.1 2) +
              (2 + 1 / 10) * g * Real.sin (xu.1 2)) /
              (1 * (2 + (1 / 10) * (Real.sin (xu.1 2)) ^ 2))] i) :=
      funext (cartpoleDynamics_def g)
    rw [heq]
    exact continuous_toLp_fin hcomp
  · have hs2 : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) :=
      PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2
    have hs3 : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) :=
      PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3
    have heq : cartpoleSafeFunc i =
        fun x : EuclideanSpace ℝ (Fin 4) ↦ (Real.pi / 4) ^ 2 - ((x 2) ^ 2 + (x 3) ^ 2) :=
      funext (cartpoleSafeFunc_apply i)
    rw [heq]
    exact continuous_const.sub ((hs2.pow 2).add (hs3.pow 2))

theorem isClassKInftyLeId_cartpoleGamma : IsClassKInftyLeId cartpoleGamma :=
  isClassKInftyLeId_linearClassK zero_lt_one le_rfl

theorem zero_mem_cartpoleCBF_superlevel : 0 ∈ zeroSuperlevelSet cartpoleCBF := by
  rw [mem_zeroSuperlevelSet, cartpoleCBF_def]
  norm_num

theorem cartpoleCBF_superlevel_subset_safeSet :
    zeroSuperlevelSet cartpoleCBF ⊆ cartpoleSafeSet := by
  intro x hx
  rw [mem_zeroSuperlevelSet, cartpoleCBF_def] at hx
  rw [cartpoleSafeSet_def, mem_safeSet]
  intro i
  simp only [cartpoleSafeFunc_apply]
  have hpi : (157 / 200 : ℝ) < Real.pi / 4 := by
    have hgt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    linarith
  have hpi_sq : (157 / 200 : ℝ) ^ 2 < (Real.pi / 4) ^ 2 := by
    nlinarith
  have hsq1 : 0 ≤ (98 * x 2 + 51 * x 3 - 73) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (x 3 + 2449 / 16999) ^ 2 := sq_nonneg _
  have hid :
      24649 - 40000 * ((x 2) ^ 2 + (x 3) ^ 2) -
        1600 * (-35 * (x 3) ^ 2 - (299 / 10) * (x 2) ^ 2 - (51 / 10) * (x 3) * (x 2) +
          (13 / 10) * (x 3) + (73 / 10) * (x 2) + 12) =
      (40 / 49) * (98 * x 2 + 51 * x 3 - 73) ^ 2 +
        (679960 / 49) * (x 3 + 2449 / 16999) ^ 2 + 675339119 / (49 * 16999) := by
    ring
  linarith

end

end Papers.arxiv_2506_13011
