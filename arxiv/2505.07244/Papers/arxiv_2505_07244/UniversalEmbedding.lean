module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, "The
   Influence of the Memory Capacity of Neural DDEs on the Universal Approximation Property",
   arXiv:2505.07244 (v2), https://arxiv.org/abs/2505.07244. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07244.ApproximationFoundations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Embedding for Non-Augmented and Augmented Neural DDEs

Formalization of Sections 3.3 (`\label{sec:nonaugmentedgeneral}`: *General Non-Augmented Neural
DDEs*, except Theorem 3.12 `\label{th:tau0}` which depends on Section 5 and is proved in
`Papers.arxiv_2505_07244.NoApproximation`) and 3.4 (`\label{sec:augmented}`: *Augmented Neural
DDEs*) of Christian Kuehn and Sara-Viola Kuntz, *The Influence of the Memory Capacity of Neural
DDEs on the Universal Approximation Property*, `arXiv:2505.07244v2`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2505_07244.mcshaneExtend`, `Papers.arxiv_2505_07244.mcshaneExtend_props`:
  componentwise McShane--Whitney $\ell^\infty$ Lipschitz extension from arbitrary
  $\mathcal{X} \subset \mathbb{R}^n$ to $\mathbb{R}^n$ preserving $K_\Psi$.
- `Papers.arxiv_2505_07244.shiftedRampPrefactor`,
  `Papers.arxiv_2505_07244.shiftedRampIntegral`,
  `Papers.arxiv_2505_07244.thm_universal_embedding`,
  `Papers.arxiv_2505_07244.thm_universal_embedding_c0`,
  `Papers.arxiv_2505_07244.thm_universal_embedding_ck_tau_eq_T`,
  `Papers.arxiv_2505_07244.ex_universal_embedding_paper_domain_counterexample`,
  `Papers.arxiv_2505_07244.rem_universal2`,
  `Papers.arxiv_2505_07244.rem_universal2_c0`,
  `Papers.arxiv_2505_07244.inNDDEDim_mono`,
  `Papers.arxiv_2505_07244.nddeNonAug_subset_nddeAug`:
  unconditional universal embedding for non-augmented neural DDEs with large memory capacity for
  all $k \in \mathbb{N} \cup \{\infty\}$, all $\tau \in (0, T]$, and all open
  $\mathcal{X} \subset \mathbb{R}^n$, dimension padding to
  augmented architectures, and general architectural monotonicity
  $\textup{NDDE}^k_{\tau,\textup{N}}(\mathcal{X}, \mathbb{R}^q) \subseteq
  \textup{NDDE}^k_{\tau,\textup{A}}(\mathcal{X}, \mathbb{R}^q)$.
- `Papers.arxiv_2505_07244.thm_universal_augmented`,
  `Papers.arxiv_2505_07244.paramRegionUE`, `Papers.arxiv_2505_07244.paramRegionAugUE`,
  `Papers.arxiv_2505_07244.paramRegionUE_subset_augUE`:
  universal embedding for augmented neural DDEs with $m \ge n + q$
  and parameter-region inclusion $A_{\textup{UE}} \subseteq \widetilde{A}_{\textup{UE}}$.

## Source correspondence

- `\label{th:universal_embedding}`, `\label{rem:universal2}`: Section 3.3.
- `\label{th:universalaugmented}`: Section 3.4.

## Formalization Notes

- `\label{th:universal_embedding}` (`paper.tex:924`): the open domain $\Omega_y = \{u : \forall s
  \in [-\tau, 0], \frac{1}{w}\mathrm{Id}_{n,m} u(s) \in \mathcal{X}\}$ is exited by the trajectory
  at $t = \tau$ when $0 \notin \mathcal{X}$ (`ex_universal_embedding_paper_domain_counterexample`).
  Shifting the ramp to $[T - \tau, T]$ (`shiftedRampPrefactor`, `shiftedRampIntegral`) with open
  domain $\Omega_y = \{u : \frac{1}{w}\mathrm{Id}_{n,m} u(-\tau) \in \mathcal{X}\}$ keeps
  $y(t - \tau) = \lambda(x)$ for every $t \in [0, T]$ and proves `\label{th:universal_embedding}`
  and `\label{rem:universal2}` unconditionally as stated for all $k \in \mathbb{N} \cup \{\infty\}$,
  all $\tau \in (0, T]$, and every open $\mathcal{X} \subset \mathbb{R}^n$
  (`thm_universal_embedding`, `rem_universal2`).
-/

public section

namespace Papers.arxiv_2505_07244

open Filter Function MeasureTheory Metric Real Set
open scoped ContDiff NNReal Topology

local notation "H[" τ ", " m "]" => C(Icc (-τ) 0, Fin m → ℝ)

/-! ### 1. Section 3.3: Non-Augmented Universal Embedding (`th:universal_embedding`,
`rem:universal2`) -/

section NonAugmentedLargeMemory

/-- **Componentwise McShane--Whitney $\ell^\infty$ Lipschitz extension**: extends any
$K_\Psi$-Lipschitz map $\Psi : \mathcal{X} \to \mathbb{R}^q$ on $\mathcal{X} \subset \mathbb{R}^n$
to all of $\mathbb{R}^n$ with the exact same $\ell^\infty$ Lipschitz constant $K_\Psi$. -/
noncomputable def mcshaneExtend {n q : ℕ} (X : Set (Fin n → ℝ)) (KΨ : ℝ)
    (Ψ : (Fin n → ℝ) → (Fin q → ℝ)) (z : Fin n → ℝ) : Fin q → ℝ :=
  @dite _ X.Nonempty (Classical.propDecidable _)
    (fun _ ↦ fun i ↦ sInf ((fun x ↦ Ψ x i + KΨ * ‖z - x‖) '' X))
    (fun _ ↦ 0)

theorem mcshaneExtend_props {n q : ℕ} {X : Set (Fin n → ℝ)} {KΨ : ℝ}
    {Ψ : (Fin n → ℝ) → (Fin q → ℝ)} (hlip : IsLipschitzOnWith KΨ X Ψ) :
    EqOn (mcshaneExtend X KΨ Ψ) Ψ X ∧
      IsLipschitzOnWith KΨ univ (mcshaneExtend X KΨ Ψ) ∧
      Continuous (mcshaneExtend X KΨ Ψ) := by
  rcases hlip with ⟨hKΨ, hΨ_lip⟩
  by_cases hne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := id hne
    have hbdd : ∀ i : Fin q, ∀ z : Fin n → ℝ,
        BddBelow ((fun x ↦ Ψ x i + KΨ * ‖z - x‖) '' X) := by
      intro i z
      refine ⟨Ψ x₀ i - KΨ * ‖z - x₀‖, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 : |Ψ x i - Ψ x₀ i| ≤ KΨ * ‖x - x₀‖ :=
        (norm_le_pi_norm (Ψ x - Ψ x₀) i).trans (hΨ_lip x hx x₀ hx₀)
      have h2 : Ψ x₀ i - Ψ x i ≤ KΨ * (‖z - x₀‖ + ‖z - x‖) := by
        have htri : ‖x - x₀‖ ≤ ‖z - x₀‖ + ‖z - x‖ := by
          rw [norm_sub_rev z x, add_comm]
          simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - x₀)
        linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_left htri hKΨ]
      linarith
    have heq_coord : ∀ z : Fin n → ℝ, ∀ i : Fin q,
        mcshaneExtend X KΨ Ψ z i = sInf ((fun x ↦ Ψ x i + KΨ * ‖z - x‖) '' X) := by
      intro z i; simp [mcshaneExtend, hne]
    have heq : EqOn (mcshaneExtend X KΨ Ψ) Ψ X := by
      intro z hz; ext i; rw [heq_coord z i]
      apply le_antisymm
      · have hle := csInf_le (hbdd i z) ⟨z, hz, rfl⟩
        simpa using hle
      · refine le_csInf (hne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have h1 : |Ψ z i - Ψ x i| ≤ KΨ * ‖z - x‖ :=
          (norm_le_pi_norm (Ψ z - Ψ x) i).trans (hΨ_lip z hz x hx)
        linarith [(abs_le.mp h1).2]
    have hcoord_le : ∀ i : Fin q, ∀ z₁ z₂ : Fin n → ℝ,
        mcshaneExtend X KΨ Ψ z₁ i - mcshaneExtend X KΨ Ψ z₂ i ≤ KΨ * ‖z₁ - z₂‖ := by
      intro i z₁ z₂
      rw [heq_coord z₁ i, heq_coord z₂ i, sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 := csInf_le (hbdd i z₁) ⟨x, hx, rfl⟩
      have htri : ‖z₁ - x‖ ≤ ‖z₁ - z₂‖ + ‖z₂ - x‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z₁ - z₂) (z₂ - x)
      linarith [mul_le_mul_of_nonneg_left htri hKΨ]
    have hglob : IsLipschitzOnWith KΨ univ (mcshaneExtend X KΨ Ψ) := by
      refine ⟨hKΨ, fun z₁ _ z₂ _ ↦ ?_⟩
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKΨ (norm_nonneg _))).mpr fun i ↦ ?_
      refine abs_le.mpr ⟨?_, hcoord_le i z₁ z₂⟩
      have hswap := hcoord_le i z₂ z₁
      rw [norm_sub_rev] at hswap
      have hval : (mcshaneExtend X KΨ Ψ z₁ - mcshaneExtend X KΨ Ψ z₂) i =
          mcshaneExtend X KΨ Ψ z₁ i - mcshaneExtend X KΨ Ψ z₂ i := rfl
      linarith
    have hcont : Continuous (mcshaneExtend X KΨ Ψ) := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨KΨ, hKΨ⟩) fun z₁ z₂ ↦ ?_).continuous
      rw [dist_eq_norm, dist_eq_norm]
      exact hglob.2 z₁ trivial z₂ trivial
    exact ⟨heq, hglob, hcont⟩
  · have hzero : mcshaneExtend X KΨ Ψ = 0 := by ext z i; simp [mcshaneExtend, hne]
    rw [hzero]
    exact ⟨fun _ hx ↦ False.elim (hne ⟨_, hx⟩),
      ⟨hKΨ, fun _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity⟩,
      continuous_const⟩

/-- Ramp prefactor $\alpha_\tau(t) = \frac{2}{\tau^2}(\tau - \mathrm{clamp}_{[0,\tau]}(t))$ matching
`eq:vectorfield_universal` (`paper.tex:928`). -/
@[expose] noncomputable def rampPrefactor (τ t : ℝ) : ℝ :=
  (2 / τ ^ 2) * (τ - ODE.timeClamp 0 τ t)

/-- Antiderivative $\gamma_\tau(t) = \frac{s(2\tau - s)}{\tau^2}$ where
$s = \mathrm{clamp}_{[0,\tau]}(t)$, satisfying $\gamma_\tau = 0$ on $(-\infty, 0]$ and
$\gamma_\tau = 1$ on $[\tau, \infty)$ (`paper.tex:934`). -/
@[expose] noncomputable def rampIntegral (τ t : ℝ) : ℝ :=
  let s := ODE.timeClamp 0 τ t
  s * (2 * τ - s) / τ ^ 2

private lemma rampPrefactor_props {τ : ℝ} (hτ : 0 < τ) :
    Continuous (rampPrefactor τ) ∧
      (∀ t : ℝ, 0 ≤ rampPrefactor τ t ∧ rampPrefactor τ t ≤ 2 / τ) ∧
      (∀ t ≥ τ, rampPrefactor τ t = 0) ∧
      (∀ t ≤ 0, rampIntegral τ t = 0) ∧
      (∀ t ≥ τ, rampIntegral τ t = 1) ∧
      Continuous (rampIntegral τ) ∧
      ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, rampPrefactor τ s = rampIntegral τ t := by
  have htc_c : Continuous (ODE.timeClamp 0 τ) := ODE.continuous_timeClamp 0 τ
  have hα_c : Continuous (rampPrefactor τ) := by unfold rampPrefactor; fun_prop
  have hγ_c : Continuous (rampIntegral τ) := by unfold rampIntegral; fun_prop
  have hbd : ∀ t : ℝ, 0 ≤ rampPrefactor τ t ∧ rampPrefactor τ t ≤ 2 / τ := fun t ↦ by
    have hmem := ODE.timeClamp_mem_Icc hτ.le t
    refine ⟨mul_nonneg (by positivity) (by linarith [hmem.2]), ?_⟩
    calc (2 / τ ^ 2) * (τ - ODE.timeClamp 0 τ t)
        ≤ (2 / τ ^ 2) * τ := mul_le_mul_of_nonneg_left (by linarith [hmem.1]) (by positivity)
      _ = 2 / τ := by field_simp [hτ.ne']
  have htc_ge : ∀ t ≥ τ, ODE.timeClamp 0 τ t = τ := fun t ht ↦ by
    rw [ODE.timeClamp_def, min_eq_left ht, max_eq_right hτ.le]
  have htc_le : ∀ t ≤ 0, ODE.timeClamp 0 τ t = 0 := fun t ht ↦ by
    rw [ODE.timeClamp_def, min_eq_right (ht.trans hτ.le), max_eq_left ht]
  have hα_ge : ∀ t ≥ τ, rampPrefactor τ t = 0 := fun t ht ↦ by
    simp [rampPrefactor, htc_ge t ht]
  have hγ_le : ∀ t ≤ 0, rampIntegral τ t = 0 := fun t ht ↦ by
    simp [rampIntegral, htc_le t ht]
  have hγ_ge : ∀ t ≥ τ, rampIntegral τ t = 1 := fun t ht ↦ by
    dsimp [rampIntegral]; rw [htc_ge t ht]; field_simp [hτ.ne']; ring
  refine ⟨hα_c, hbd, hα_ge, hγ_le, hγ_ge, hγ_c, fun t ht ↦ ?_⟩
  have hd_on : ∀ s ∈ Icc 0 τ,
      HasDerivAt (fun r : ℝ ↦ r * (2 * τ - r) / τ ^ 2) (rampPrefactor τ s) s := by
    intro s hs
    have hcl : ODE.timeClamp 0 τ s = s := ODE.timeClamp_of_mem_Icc hs
    have hd1 : HasDerivAt (fun r : ℝ ↦ r * (2 * τ - r)) (2 * (τ - s)) s := by
      refine ((hasDerivAt_id' s).mul
        ((hasDerivAt_const s (2 * τ)).sub (hasDerivAt_id' s))).congr_deriv ?_
      dsimp; ring
    refine (hd1.div_const (τ ^ 2)).congr_deriv ?_
    dsimp [rampPrefactor]; rw [hcl]; ring
  by_cases htτ : t ≤ τ
  · have hcongr := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hd_on s ⟨(uIcc_of_le ht ▸ hs).1, (uIcc_of_le ht ▸ hs).2.trans htτ⟩)
      (hα_c.intervalIntegrable 0 t)
    have hcl : ODE.timeClamp 0 τ t = t := ODE.timeClamp_of_mem_Icc ⟨ht, htτ⟩
    rw [hcongr]; simp [rampIntegral, hcl]
  · push Not at htτ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hα_c.intervalIntegrable 0 τ)
        (hα_c.intervalIntegrable τ t)]
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hd_on s (uIcc_of_le hτ.le ▸ hs)) (hα_c.intervalIntegrable 0 τ)
    have h2 : ∫ s in τ..t, rampPrefactor τ s = 0 := by
      have h0 : EqOn (rampPrefactor τ) 0 (uIcc τ t) := fun s hs ↦
        hα_ge s (uIcc_of_le htτ.le ▸ hs).1
      rw [intervalIntegral.integral_congr h0]; simp
    rw [h1, h2, add_zero, hγ_ge t htτ.le]
    field_simp [hτ.ne']; ring

/-- **Counterexample to the open domain $\Omega_y$ in `paper.tex:924`**: for $n = m = q = 1$,
$w = \tilde{w} = 1$, $\mathcal{X} = (1, 2) \subset \mathbb{R}$, $\Psi \equiv 0$, and $\tau > 0$,
the trajectory $y(t) = \left(1 - \gamma_\tau(t)\right) x_0$ starting at $x_0 = \frac{3}{2} \in
\mathcal{X}$ reaches $y(\tau) = 0 \notin \mathcal{X}$, so $y_\tau \notin \{u \in \mathcal{C} :
\forall s \in [-\tau, 0], u(s) \in \mathcal{X}\}$. -/
theorem ex_universal_embedding_paper_domain_counterexample {τ : ℝ} (hτ : 0 < τ) :
    let X : Set (Fin 1 → ℝ) := {x | 1 < x 0 ∧ x 0 < 2}
    let Ω_y_paper : Set H[τ, 1] := {u | ∀ s : Icc (-τ) 0, u s ∈ X}
    let x₀ : Fin 1 → ℝ := fun _ ↦ (3 : ℝ) / 2
    let y : ℝ → (Fin 1 → ℝ) := fun t ↦ (1 - rampIntegral τ t) • x₀
    IsOpen X ∧ x₀ ∈ X ∧ ODE.historySlice τ y τ ∉ Ω_y_paper := by
  intro X Ω_y_paper x₀ y
  obtain ⟨_, _, _, _, hγ_ge, hγ_c, _⟩ := rampPrefactor_props hτ
  have hX_open : IsOpen X :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_Iio.preimage (continuous_apply 0))
  have hy_cont : Continuous y := (continuous_const.sub hγ_c).smul continuous_const
  refine ⟨hX_open, ⟨by norm_num [x₀], by norm_num [x₀]⟩, fun hmem ↦ ?_⟩
  have h0 := hmem ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩
  rw [ODE.historySlice_apply_of_continuous hy_cont] at h0
  have hτ_val : y (τ + (⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩ : Icc (-τ) 0).1) = 0 := by
    simp [y, hγ_ge τ le_rfl]
  rw [hτ_val] at h0
  exact not_lt.mpr (le_refl (0 : ℝ)) (lt_trans zero_lt_one h0.1)

private lemma smul_rectId_mulVec_right_inv {q m : ℕ} (hqm : q ≤ m) {wtilde : ℝ}
    (hwtilde : wtilde ≠ 0) (z : Fin q → ℝ) :
    (wtilde • rectId q m).mulVec (((1 / wtilde) • rectId m q).mulVec z) = z := by
  have h := smul_rectId_mulVec_left_inv hqm (one_div_ne_zero hwtilde) z
  simpa [one_div_one_div] using h

private noncomputable def largeMemoryData {n m q : ℕ} {τ T w wtilde : ℝ} (hτ : 0 < τ)
    (X : Set (Fin n → ℝ)) (Ψext : (Fin n → ℝ) → (Fin q → ℝ)) : NDDEData n m q τ T X :=
  let ptτ : Icc (-τ) 0 := ⟨-τ, le_rfl, neg_nonpos.mpr hτ.le⟩
  let evτ : H[τ, m] →L[ℝ] (Fin m → ℝ) := ContinuousMap.evalCLM (R := ℝ) ptτ
  let L_in : H[τ, m] →L[ℝ] (Fin n → ℝ) := (matrixCLM ((1 / w) • rectId n m)).comp evτ
  let L_out : (Fin q → ℝ) →L[ℝ] (Fin m → ℝ) := matrixCLM ((1 / wtilde) • rectId m q)
  { Ω_t := univ
    Ω_y := univ
    F := fun p ↦ rampPrefactor τ p.1 • (L_out (Ψext (L_in p.2)) - evτ p.2)
    W := w • rectId m n
    Wtilde := wtilde • rectId q m
    b := 0
    btilde := 0
    sol := fun y₀ t ↦
      y₀ + rampIntegral τ t • (L_out (Ψext (((1 / w) • rectId n m).mulVec y₀)) - y₀) }

private lemma universal_large_memory_core {n m q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hnm : n ≤ m) (hqm : q ≤ m) {τ T K KΨ w wtilde : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T)
    (hw : 0 < w) (hwtilde : 0 < wtilde) (hK : 2 * (1 + KΨ / (w * wtilde)) ≤ K * τ)
    {X : Set (Fin n → ℝ)} {Ψ Ψext : (Fin n → ℝ) → (Fin q → ℝ)} (hext_eq : EqOn Ψext Ψ X)
    (hext_lip : IsLipschitzOnWith KΨ univ Ψext) (hext_c : Continuous Ψext) :
    let D : NDDEData n m q τ T X := largeMemoryData hτ X Ψext (w := w) (wtilde := wtilde)
    D.AssVectorField ∧ D.HasUniqueSol ∧ D.IsLipschitzSndOn univ K ∧
      matrixSupNorm D.W = w ∧ matrixSupNorm D.Wtilde = wtilde ∧
      EqOn Ψ D.eval X ∧ ContinuousOn D.eval X := by
  intro D
  let ptτ : Icc (-τ) 0 := ⟨-τ, le_rfl, neg_nonpos.mpr hτ.le⟩
  let evτ : H[τ, m] →L[ℝ] (Fin m → ℝ) := ContinuousMap.evalCLM (R := ℝ) ptτ
  let L_in : H[τ, m] →L[ℝ] (Fin n → ℝ) := (matrixCLM ((1 / w) • rectId n m)).comp evτ
  let L_out : (Fin q → ℝ) →L[ℝ] (Fin m → ℝ) := matrixCLM ((1 / wtilde) • rectId m q)
  have hm_pos : 0 < m := lt_of_lt_of_le hn hnm
  have hT_nn : 0 ≤ T := hτ.le.trans hτT
  obtain ⟨hα_c, hα_bd, hα_ge, hγ_le, hγ_ge, hγ_c, hα_int⟩ := rampPrefactor_props hτ
  have hW_norm : matrixSupNorm D.W = w := matrixSupNorm_smul_rectId hm_pos hn hw.le
  have hWtilde_norm : matrixSupNorm D.Wtilde = wtilde :=
    matrixSupNorm_smul_rectId hq hm_pos hwtilde.le
  have hWin_norm : matrixSupNorm ((1 / w) • rectId n m) = 1 / w :=
    matrixSupNorm_smul_rectId hn hm_pos (by positivity)
  have hWout_norm : matrixSupNorm ((1 / wtilde) • rectId m q) = 1 / wtilde :=
    matrixSupNorm_smul_rectId hm_pos hq (by positivity)
  have hsol_c : ∀ y₀ : Fin m → ℝ, Continuous (D.sol y₀) := fun y₀ ↦ by
    dsimp [D, largeMemoryData]; fun_prop
  have hF_c : Continuous D.F := by
    dsimp [D, largeMemoryData]
    exact (hα_c.comp continuous_fst).smul
      ((L_out.continuous.comp (hext_c.comp (L_in.continuous.comp continuous_snd))).sub
        (evτ.continuous.comp continuous_snd))
  have hF_on_init : ∀ y₀ : Fin m → ℝ, ∀ z : ℝ → (Fin m → ℝ),
      (∀ θ : Icc (-τ) 0, z θ.1 = y₀) →
      ContinuousOn z (Icc (-τ) T) →
      ∀ s ∈ Icc 0 T, D.F (s, ODE.historySlice τ z s) =
        rampPrefactor τ s • (L_out (Ψext (((1 / w) • rectId n m).mulVec y₀)) - y₀) := by
    intro y₀ z hz_init hzc s hs
    by_cases hsτ : s ≤ τ
    · let θs : Icc (-τ) 0 := ⟨s - τ, by linarith [hs.1], by linarith⟩
      have hsl : evτ (ODE.historySlice τ z s) = y₀ := by
        have h1 : ODE.historySlice τ z s ptτ = z (s + -τ) :=
          ODE.historySlice_apply_of_continuousOn
            (hzc.mono (Icc_subset_Icc (by linarith [hs.1]) hs.2)) ptτ
        simpa [evτ, ptτ, θs, sub_eq_add_neg] using h1.trans (hz_init θs)
      change rampPrefactor τ s •
        (L_out (Ψext (((1 / w) • rectId n m).mulVec (evτ (ODE.historySlice τ z s)))) -
          evτ (ODE.historySlice τ z s)) = _
      rw [hsl]
    · push Not at hsτ
      simp [D, largeMemoryData, hα_ge s hsτ.le]
  have hass : D.AssVectorField := by
    refine ⟨isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
      fun y₀ _ ↦ ⟨?_, fun _ _ ↦ trivial⟩⟩
    have hFc_path : ContinuousOn (fun s ↦ D.F (s, ODE.historySlice τ (D.sol y₀) s)) (Icc 0 T) :=
      (hF_c.comp (continuous_id.prodMk (ODE.continuous_historySlice (hsol_c y₀)))).continuousOn
    rw [ODE.isNonautRetardedSolOn_iff_integral hτ.le hT_nn (hsol_c y₀).continuousOn hFc_path]
    refine ⟨fun s ↦ by simp [D, largeMemoryData, hγ_le s.1 s.2.2], fun t ht ↦ ?_⟩
    have hcongr : ∫ s in (0 : ℝ)..t, D.F (s, ODE.historySlice τ (D.sol y₀) s) =
        ∫ s in (0 : ℝ)..t,
          rampPrefactor τ s • (L_out (Ψext (((1 / w) • rectId n m).mulVec y₀)) - y₀) :=
      intervalIntegral.integral_congr fun s hs ↦
        hF_on_init y₀ (D.sol y₀) (fun θ ↦ by simp [D, largeMemoryData, hγ_le θ.1 θ.2.2])
          (hsol_c y₀).continuousOn s
          ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rw [hcongr, intervalIntegral.integral_smul_const, hα_int t ht.1]
    simp [D, largeMemoryData, L_out]
  have huniq : D.HasUniqueSol := by
    intro y₀ _ z hz _
    have hFc_z : ContinuousOn (fun s ↦ D.F (s, ODE.historySlice τ z s)) (Icc 0 T) :=
      hF_c.comp_continuousOn
        (continuousOn_id.prodMk (ODE.continuousOn_historySlice hz.continuousOn))
    have hz_int :=
      ((ODE.isNonautRetardedSolOn_iff_integral hτ.le hT_nn hz.continuousOn hFc_z).mp hz).2
    intro r hr
    by_cases hr0 : r ≤ 0
    · let θr : Icc (-τ) 0 := ⟨r, hr.1, hr0⟩
      have h1 : z r = y₀ := by simpa [θr] using hz.init_apply θr
      simp [D, largeMemoryData, hγ_le r hr0, h1]
    · push Not at hr0
      have hr_icc : r ∈ Icc 0 T := ⟨hr0.le, hr.2⟩
      rw [hz_int r hr_icc]
      have hcongr : ∫ s in (0 : ℝ)..r, D.F (s, ODE.historySlice τ z s) =
          ∫ s in (0 : ℝ)..r,
            rampPrefactor τ s • (L_out (Ψext (((1 / w) • rectId n m).mulVec y₀)) - y₀) :=
        intervalIntegral.integral_congr fun s hs ↦
          hF_on_init y₀ z (fun θ ↦ by simpa using hz.init_apply θ)
            (by simpa using hz.continuousOn) s
            ⟨(uIcc_of_le hr0.le ▸ hs).1, (uIcc_of_le hr0.le ▸ hs).2.trans hr.2⟩
      rw [hcongr, intervalIntegral.integral_smul_const, hα_int r hr0.le]
      simp [D, largeMemoryData, L_out]
  have hlip : D.IsLipschitzSndOn univ K := by
    intro t _ u _ v _
    have hev_le : ‖evτ u - evτ v‖ ≤ ‖u - v‖ := (u - v).norm_coe_le_norm ptτ
    have hin_le : ‖L_in u - L_in v‖ ≤ (1 / w) * ‖u - v‖ := by
      have h1 : L_in u - L_in v = ((1 / w) • rectId n m).mulVec (evτ u - evτ v) := by
        simp [L_in, Matrix.mulVec_sub]
      rw [h1]
      exact (norm_mulVec_le_matrixSupNorm _ _).trans
        (by rw [hWin_norm]; exact mul_le_mul_of_nonneg_left hev_le (by positivity))
    have hΨ_le : ‖Ψext (L_in u) - Ψext (L_in v)‖ ≤ (KΨ / w) * ‖u - v‖ :=
      (hext_lip.2 _ trivial _ trivial).trans
        ((mul_le_mul_of_nonneg_left hin_le hext_lip.1).trans_eq (by ring))
    have hout_le : ‖L_out (Ψext (L_in u)) - L_out (Ψext (L_in v))‖ ≤
        (KΨ / (w * wtilde)) * ‖u - v‖ := by
      have h1 : L_out (Ψext (L_in u)) - L_out (Ψext (L_in v)) =
          ((1 / wtilde) • rectId m q).mulVec (Ψext (L_in u) - Ψext (L_in v)) := by
        simp [L_out, Matrix.mulVec_sub]
      rw [h1]
      refine (norm_mulVec_le_matrixSupNorm _ _).trans ?_
      rw [hWout_norm]
      exact (mul_le_mul_of_nonneg_left hΨ_le (by positivity)).trans_eq (by field_simp)
    have hK_le : (2 / τ) * (1 + KΨ / (w * wtilde)) ≤ K := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hτ]; linarith
    have hsub_eq : D.F (t, u) - D.F (t, v) =
        rampPrefactor τ t • ((L_out (Ψext (L_in u)) - L_out (Ψext (L_in v))) -
          (evτ u - evτ v)) := by
      dsimp [D, largeMemoryData, L_in, L_out, evτ, ptτ]; rw [← smul_sub]; congr 1; abel
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (hα_bd t).1]
    calc rampPrefactor τ t *
          ‖(L_out (Ψext (L_in u)) - L_out (Ψext (L_in v))) - (evτ u - evτ v)‖
        ≤ (2 / τ) * ((KΨ / (w * wtilde)) * ‖u - v‖ + ‖u - v‖) :=
          mul_le_mul (hα_bd t).2 ((norm_sub_le _ _).trans (add_le_add hout_le hev_le))
            (norm_nonneg _) (by positivity)
      _ = ((2 / τ) * (1 + KΨ / (w * wtilde))) * ‖u - v‖ := by ring
      _ ≤ K * ‖u - v‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
  have heval_eq : EqOn Ψ D.eval X := by
    intro x hx
    have hleft := smul_rectId_mulVec_left_inv hnm hw.ne' x
    have hright := smul_rectId_mulVec_right_inv hqm hwtilde.ne' (Ψ x)
    simp only [NDDEData.eval_apply, NDDEData.inputLayer_apply, NDDEData.outputLayer_apply,
      affineMap_apply, D, largeMemoryData, matrixCLM_apply, add_zero, hγ_ge T hτT, one_smul, hleft,
      hext_eq hx, add_sub_cancel, hright]
  exact ⟨hass, huniq, hlip, hW_norm, hWtilde_norm, heval_eq,
    (hext_c.continuousOn.mono (subset_univ X)).congr
      fun x hx ↦ (heval_eq hx).symm.trans (hext_eq hx).symm⟩

/-- **Theorem 3.8 for $k = 0$**: for any open set
$\mathcal{X} \subset \mathbb{R}^n$ ($n, q \ge 1$), any $K_\Psi$-Lipschitz continuous map
$\Psi \in C^0(\mathcal{X}, \mathbb{R}^q)$, and any $\tau \in (0, T]$, $w, \tilde{w} > 0$, and
$K \ge 0$ with $K \tau \ge 2 (1 + K_\Psi / (w \tilde{w}))$, there exists a non-augmented neural
DDE $\Phi \in \textup{NDDE}^0_{\tau,\textup{N}}(\mathcal{X}, \mathbb{R}^q)$ at dimension
$m = \max\{n, q\}$ with $\|W\|_\infty = w$, $\|\widetilde{W}\|_\infty = \tilde{w}$, and vector
field $K$-Lipschitz on $\mathbb{R} \times \Omega_0$ embedding $\Psi$. -/
theorem thm_universal_embedding_c0 {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {τ T K KΨ w wtilde : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hw : 0 < w) (hwtilde : 0 < wtilde)
    (hK : 2 * (1 + KΨ / (w * wtilde)) ≤ K * τ)
    {X : Set (Fin n → ℝ)} {Ψ : (Fin n → ℝ) → (Fin q → ℝ)}
    (hlip : IsLipschitzOnWith KΨ X Ψ) :
    InNDDEWithLipWeights 0 n (max n q) q τ T K w wtilde X Ψ ∧
      Ψ ∈ NDDENonAug 0 n q τ T X := by
  obtain ⟨hext_eq, hext_lip, hext_c⟩ := mcshaneExtend_props hlip
  let D : NDDEData n (max n q) q τ T X :=
    largeMemoryData hτ X (mcshaneExtend X KΨ Ψ) (w := w) (wtilde := wtilde)
  obtain ⟨hass, huniq, hD_lip, hWn, hWtn, heval, hcont⟩ :=
    universal_large_memory_core hn hq (le_max_left n q) (le_max_right n q) hτ hτT hw hwtilde hK
      hext_eq hext_lip hext_c
  have hval : D.IsValid 0 := ⟨hτ.le, hτT, hass, huniq, hcont, fun hk ↦ by simp at hk⟩
  have hlip_init : D.IsLipschitzSndOn D.initSet K :=
    fun t ht u _ v _ ↦ hD_lip t ht u trivial v trivial
  exact ⟨⟨D, rfl, hval, hlip_init, hWn, hWtn, heval⟩,
    ⟨max n q, lt_of_lt_of_le hn (le_max_left n q), le_rfl, D, hval, heval⟩⟩

/-- Shifted ramp prefactor $\tilde{\alpha}_{T,\tau}(t) = \frac{2}{\tau^2}
\mathrm{clamp}_{[0,\tau]}(t - (T - \tau))$, vanishing on $(-\infty, T - \tau]$ and integrating
to $1$ over $[0, T]$. -/
@[expose] noncomputable def shiftedRampPrefactor (T τ t : ℝ) : ℝ :=
  (2 / τ ^ 2) * ODE.timeClamp 0 τ (t - (T - τ))

/-- Antiderivative $\tilde{\gamma}_{T,\tau}(t) = \frac{1}{\tau^2}
\mathrm{clamp}_{[0,\tau]}(t - (T - \tau))^2$, vanishing on $(-\infty, T - \tau]$ and attaining
$1$ at $t = T$. -/
@[expose] noncomputable def shiftedRampIntegral (T τ t : ℝ) : ℝ :=
  (ODE.timeClamp 0 τ (t - (T - τ))) ^ 2 / τ ^ 2

private lemma shiftedRampPrefactor_props {T τ : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) :
    Continuous (shiftedRampPrefactor T τ) ∧
      (∀ t : ℝ, 0 ≤ shiftedRampPrefactor T τ t ∧ shiftedRampPrefactor T τ t ≤ 2 / τ) ∧
      (∀ t ≤ T - τ, shiftedRampPrefactor T τ t = 0) ∧
      (∀ t ≤ T - τ, shiftedRampIntegral T τ t = 0) ∧
      shiftedRampIntegral T τ T = 1 ∧
      Continuous (shiftedRampIntegral T τ) ∧
      ∀ t ∈ Icc 0 T,
        ∫ s in (0 : ℝ)..t, shiftedRampPrefactor T τ s = shiftedRampIntegral T τ t := by
  have htc_c : Continuous (fun t : ℝ ↦ ODE.timeClamp 0 τ (t - (T - τ))) :=
    (ODE.continuous_timeClamp 0 τ).comp (continuous_id.sub continuous_const)
  have hα_c : Continuous (shiftedRampPrefactor T τ) := continuous_const.mul htc_c
  have hγ_c : Continuous (shiftedRampIntegral T τ) := (htc_c.pow 2).div_const _
  have hbd : ∀ t : ℝ, 0 ≤ shiftedRampPrefactor T τ t ∧ shiftedRampPrefactor T τ t ≤ 2 / τ := by
    intro t
    have hmem := ODE.timeClamp_mem_Icc hτ.le (t - (T - τ))
    refine ⟨mul_nonneg (by positivity) hmem.1, ?_⟩
    calc (2 / τ ^ 2) * ODE.timeClamp 0 τ (t - (T - τ))
        ≤ (2 / τ ^ 2) * τ := mul_le_mul_of_nonneg_left hmem.2 (by positivity)
      _ = 2 / τ := by field_simp [hτ.ne']
  have htc_le : ∀ t ≤ T - τ, ODE.timeClamp 0 τ (t - (T - τ)) = 0 := fun t ht ↦ by
    have hle : t - (T - τ) ≤ 0 := by linarith
    rw [ODE.timeClamp_def, min_eq_right (hle.trans hτ.le), max_eq_left hle]
  have hα_le : ∀ t ≤ T - τ, shiftedRampPrefactor T τ t = 0 := fun t ht ↦ by
    simp [shiftedRampPrefactor, htc_le t ht]
  have hγ_le : ∀ t ≤ T - τ, shiftedRampIntegral T τ t = 0 := fun t ht ↦ by
    simp [shiftedRampIntegral, htc_le t ht]
  have hγ_T : shiftedRampIntegral T τ T = 1 := by
    have hsub : T - (T - τ) = τ := by ring
    have hcl : ODE.timeClamp 0 τ τ = τ := ODE.timeClamp_of_mem_Icc ⟨hτ.le, le_rfl⟩
    dsimp [shiftedRampIntegral]
    rw [hsub, hcl]
    field_simp [hτ.ne']
  refine ⟨hα_c, hbd, hα_le, hγ_le, hγ_T, hγ_c, fun t ht ↦ ?_⟩
  let c : ℝ := T - τ
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  by_cases htc : t ≤ c
  · have h0 : EqOn (shiftedRampPrefactor T τ) 0 (uIcc 0 t) := fun s hs ↦
      hα_le s ((uIcc_of_le ht.1 ▸ hs).2.trans htc)
    rw [intervalIntegral.integral_congr h0]
    simp [hγ_le t htc]
  · push Not at htc
    rw [← intervalIntegral.integral_add_adjacent_intervals (hα_c.intervalIntegrable 0 c)
        (hα_c.intervalIntegrable c t)]
    have h1 : ∫ s in (0 : ℝ)..c, shiftedRampPrefactor T τ s = 0 := by
      have h0 : EqOn (shiftedRampPrefactor T τ) 0 (uIcc 0 c) := fun s hs ↦
        hα_le s (uIcc_of_le hc0 ▸ hs).2
      rw [intervalIntegral.integral_congr h0]; simp
    have hd_on : ∀ s ∈ uIcc c t,
        HasDerivAt (fun r : ℝ ↦ (r - c) ^ 2 / τ ^ 2) (shiftedRampPrefactor T τ s) s := by
      intro s hs
      have hs' : s ∈ Icc c t := uIcc_of_le htc.le ▸ hs
      have hcl : ODE.timeClamp 0 τ (s - c) = s - c :=
        ODE.timeClamp_of_mem_Icc ⟨by linarith [hs'.1], by linarith [hs'.2, ht.2]⟩
      have hd1 : HasDerivAt (fun r : ℝ ↦ (r - c) ^ 2) (2 * (s - c)) s := by
        refine (((hasDerivAt_id' s).sub_const c).pow 2).congr_deriv ?_
        dsimp; ring
      refine (hd1.div_const (τ ^ 2)).congr_deriv ?_
      dsimp [shiftedRampPrefactor, c]; rw [hcl]; ring
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_on (hα_c.intervalIntegrable c t)
    have hcl_t : ODE.timeClamp 0 τ (t - c) = t - c :=
      ODE.timeClamp_of_mem_Icc ⟨by linarith, by linarith [ht.2]⟩
    rw [h1, zero_add, h2]
    simp [shiftedRampIntegral, c, hcl_t]

private noncomputable def shiftedLargeMemoryData {n m q : ℕ} {τ T w wtilde : ℝ} (hτ : 0 < τ)
    (X : Set (Fin n → ℝ)) (Ψ : (Fin n → ℝ) → (Fin q → ℝ)) : NDDEData n m q τ T X :=
  let ptτ : Icc (-τ) 0 := ⟨-τ, le_rfl, neg_nonpos.mpr hτ.le⟩
  let evτ : H[τ, m] →L[ℝ] (Fin m → ℝ) := ContinuousMap.evalCLM (R := ℝ) ptτ
  let L_in : H[τ, m] →L[ℝ] (Fin n → ℝ) := (matrixCLM ((1 / w) • rectId n m)).comp evτ
  let L_out : (Fin q → ℝ) →L[ℝ] (Fin m → ℝ) := matrixCLM ((1 / wtilde) • rectId m q)
  { Ω_t := univ
    Ω_y := L_in ⁻¹' X
    F := fun p ↦ shiftedRampPrefactor T τ p.1 • (L_out (Ψ (L_in p.2)) - evτ p.2)
    W := w • rectId m n
    Wtilde := wtilde • rectId q m
    b := 0
    btilde := 0
    sol := fun y₀ t ↦
      y₀ + shiftedRampIntegral T τ t • (L_out (Ψ (((1 / w) • rectId n m).mulVec y₀)) - y₀) }

private lemma universal_shifted_large_memory_core {n m q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hnm : n ≤ m) (hqm : q ≤ m) {k : ℕ∞} {τ T K KΨ w wtilde : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T)
    (hw : 0 < w) (hwtilde : 0 < wtilde) (hK : 2 * (1 + KΨ / (w * wtilde)) ≤ K * τ)
    {X : Set (Fin n → ℝ)} (hX : IsOpen X) {Ψ : (Fin n → ℝ) → (Fin q → ℝ)}
    (hlip : IsLipschitzOnWith KΨ X Ψ) (hΨ_reg : (1 : ℕ∞) ≤ k → Ψ ∈ CkbOnSpace k n q X) :
    InNDDEWithLipWeights k n m q τ T K w wtilde X Ψ ∧ InNDDEDim k n m q τ T X Ψ := by
  have hm_pos : 0 < m := lt_of_lt_of_le hn hnm
  have hT_nn : 0 ≤ T := hτ.le.trans hτT
  let ptτ : Icc (-τ) 0 := ⟨-τ, le_rfl, neg_nonpos.mpr hτ.le⟩
  let evτ : H[τ, m] →L[ℝ] (Fin m → ℝ) := ContinuousMap.evalCLM (R := ℝ) ptτ
  let L_in : H[τ, m] →L[ℝ] (Fin n → ℝ) := (matrixCLM ((1 / w) • rectId n m)).comp evτ
  let L_out : (Fin q → ℝ) →L[ℝ] (Fin m → ℝ) := matrixCLM ((1 / wtilde) • rectId m q)
  let D : NDDEData n m q τ T X := shiftedLargeMemoryData hτ X Ψ (w := w) (wtilde := wtilde)
  obtain ⟨hα_c, hα_bd, hα_le, hγ_le, hγ_T, hγ_c, hα_int⟩ := shiftedRampPrefactor_props hτ hτT
  have hΨ_c : ContinuousOn Ψ X :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨KΨ, hlip.1⟩) fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip.2 x hx y hy).continuousOn
  have hΩ_y : IsOpen D.Ω_y := hX.preimage L_in.continuous
  have hsol_c : ∀ y₀ : Fin m → ℝ, Continuous (D.sol y₀) := fun y₀ ↦ by
    dsimp [D, shiftedLargeMemoryData]; fun_prop
  have hF_c : ContinuousOn D.F (univ ×ˢ D.Ω_y) :=
    (hα_c.comp continuous_fst).continuousOn.smul
      ((L_out.continuous.comp_continuousOn
        (hΨ_c.comp (L_in.continuous.comp continuous_snd).continuousOn
          fun p hp ↦ (mem_prod.mp hp).2)).sub (evτ.continuous.comp continuous_snd).continuousOn)
  have hass : D.AssVectorField := by
    refine ⟨isOpen_univ, hΩ_y, subset_univ _, ?_, fun y₀ hy₀ ↦ ?_⟩
    · rintro _ ⟨y₀, ⟨x, hx, rfl⟩, rfl⟩
      have hleft := smul_rectId_mulVec_left_inv hnm hw.ne' x
      change L_in (ODE.constHistory τ (D.inputLayer x)) ∈ X
      simp only [L_in, evτ, ContinuousLinearMap.comp_apply, matrixCLM_apply,
        ContinuousMap.evalCLM_apply, ODE.constHistory_apply, NDDEData.inputLayer_apply, D,
        shiftedLargeMemoryData, affineMap_apply, add_zero]
      rwa [hleft]
    · rcases hy₀ with ⟨x, hx, rfl⟩
      let y₀ : Fin m → ℝ := D.inputLayer x
      have hin_x : ((1 / w) • rectId n m).mulVec y₀ = x := by
        simp only [y₀, NDDEData.inputLayer_apply, D, shiftedLargeMemoryData, affineMap_apply,
          add_zero]
        exact smul_rectId_mulVec_left_inv hnm hw.ne' x
      have hsol_le : ∀ r ≤ T - τ, D.sol y₀ r = y₀ := fun r hr ↦ by
        dsimp only [D, shiftedLargeMemoryData]
        rw [hγ_le r hr, zero_smul, add_zero]
      have hev_eq : ∀ s ∈ Icc 0 T, evτ (ODE.historySlice τ (D.sol y₀) s) = y₀ := by
        intro s hs
        change ODE.historySlice τ (D.sol y₀) s ptτ = y₀
        rw [ODE.historySlice_apply_of_continuous (hsol_c y₀)]
        exact hsol_le (s + -τ) (by linarith [hs.2])
      have hsl_in : ∀ t ∈ Icc 0 T, ODE.historySlice τ (D.sol y₀) t ∈ D.Ω_y := by
        intro t ht
        change ((1 / w) • rectId n m).mulVec (evτ (ODE.historySlice τ (D.sol y₀) t)) ∈ X
        rw [hev_eq t ht, hin_x]
        exact hx
      have hFc_path : ContinuousOn
          (fun s ↦ D.F (s, ODE.historySlice τ (D.sol y₀) s)) (Icc 0 T) :=
        hF_c.comp (continuousOn_id.prodMk
          (ODE.continuousOn_historySlice (hsol_c y₀).continuousOn))
          fun s hs ↦ ⟨trivial, hsl_in s hs⟩
      refine ⟨?_, hsl_in⟩
      rw [ODE.isNonautRetardedSolOn_iff_integral hτ.le hT_nn (hsol_c y₀).continuousOn hFc_path]
      refine ⟨fun s ↦ by simpa using hsol_le s.1 (by linarith [s.2.2]), fun t ht ↦ ?_⟩
      have hcongr : ∫ s in (0 : ℝ)..t, D.F (s, ODE.historySlice τ (D.sol y₀) s) =
          ∫ s in (0 : ℝ)..t, shiftedRampPrefactor T τ s • (L_out (Ψ x) - y₀) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' : s ∈ Icc 0 T :=
          ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
        change shiftedRampPrefactor T τ s •
          (L_out (Ψ (((1 / w) • rectId n m).mulVec (evτ (ODE.historySlice τ (D.sol y₀) s)))) -
            evτ (ODE.historySlice τ (D.sol y₀) s)) = _
        rw [hev_eq s hs', hin_x]
      have hconst0 : ODE.constHistory τ y₀ ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩ = y₀ := rfl
      rw [hconst0, hcongr, intervalIntegral.integral_smul_const, hα_int t ht]
      dsimp only [D, shiftedLargeMemoryData]
      rw [hin_x]
  have huniq : D.HasUniqueSol := by
    rintro y₀ ⟨x, hx, rfl⟩ z hz hz_Ω
    let y₀ : Fin m → ℝ := D.inputLayer x
    have hin_x : ((1 / w) • rectId n m).mulVec y₀ = x := by
      simp only [y₀, NDDEData.inputLayer_apply, D, shiftedLargeMemoryData, affineMap_apply,
        add_zero]
      exact smul_rectId_mulVec_left_inv hnm hw.ne' x
    have hFc_z : ContinuousOn (fun s ↦ D.F (s, ODE.historySlice τ z s)) (Icc 0 T) :=
      hF_c.comp (continuousOn_id.prodMk (ODE.continuousOn_historySlice hz.continuousOn))
        fun s hs ↦ ⟨trivial, hz_Ω s hs⟩
    have hz_int :=
      ((ODE.isNonautRetardedSolOn_iff_integral hτ.le hT_nn hz.continuousOn hFc_z).mp hz).2
    have hconst0 : ODE.constHistory τ y₀ ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩ = y₀ := rfl
    have hz_const : ∀ r ∈ Icc (-τ) (T - τ), z r = y₀ := by
      intro r hr
      by_cases hr0 : r ≤ 0
      · let θr : Icc (-τ) 0 := ⟨r, hr.1, hr0⟩
        simpa [θr] using hz.init_apply θr
      · push Not at hr0
        rw [hz_int r ⟨hr0.le, by linarith [hr.2]⟩, hconst0]
        have hzero : EqOn (fun s ↦ D.F (s, ODE.historySlice τ z s)) 0 (uIcc 0 r) := by
          intro s hs
          have hs_le : s ≤ T - τ := (uIcc_of_le hr0.le ▸ hs).2.trans hr.2
          simp [D, shiftedLargeMemoryData, hα_le s hs_le]
        rw [intervalIntegral.integral_congr hzero]
        simp
    have hev_z : ∀ s ∈ Icc 0 T, evτ (ODE.historySlice τ z s) = y₀ := by
      intro s hs
      have h1 : ODE.historySlice τ z s ptτ = z (s + -τ) :=
        ODE.historySlice_apply_of_continuousOn
          (hz.continuousOn.mono (Icc_subset_Icc (by linarith [hs.1]) hs.2)) ptτ
      exact h1.trans (hz_const (s + -τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    intro r hr
    change z r = y₀ +
      shiftedRampIntegral T τ r • (L_out (Ψ (((1 / w) • rectId n m).mulVec y₀)) - y₀)
    by_cases hr0 : r ≤ 0
    · rw [hz_const r ⟨hr.1, by linarith⟩, hγ_le r (by linarith), zero_smul, add_zero]
    · push Not at hr0
      have hr_icc : r ∈ Icc 0 T := ⟨hr0.le, hr.2⟩
      rw [hz_int r hr_icc, hconst0]
      have hcongr : ∫ s in (0 : ℝ)..r, D.F (s, ODE.historySlice τ z s) =
          ∫ s in (0 : ℝ)..r, shiftedRampPrefactor T τ s • (L_out (Ψ x) - y₀) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' : s ∈ Icc 0 T :=
          ⟨(uIcc_of_le hr0.le ▸ hs).1, (uIcc_of_le hr0.le ▸ hs).2.trans hr.2⟩
        change shiftedRampPrefactor T τ s •
          (L_out (Ψ (((1 / w) • rectId n m).mulVec (evτ (ODE.historySlice τ z s)))) -
            evτ (ODE.historySlice τ z s)) = _
        rw [hev_z s hs', hin_x]
      rw [hcongr, intervalIntegral.integral_smul_const, hα_int r hr_icc, hin_x]
  have hlip_Ωy : D.IsLipschitzSndOn D.Ω_y K := by
    intro t _ u hu v hv
    have hWin_norm : matrixSupNorm ((1 / w) • rectId n m) = 1 / w :=
      matrixSupNorm_smul_rectId hn hm_pos (by positivity)
    have hWout_norm : matrixSupNorm ((1 / wtilde) • rectId m q) = 1 / wtilde :=
      matrixSupNorm_smul_rectId hm_pos hq (by positivity)
    have hev_le : ‖evτ u - evτ v‖ ≤ ‖u - v‖ := (u - v).norm_coe_le_norm ptτ
    have hin_le : ‖L_in u - L_in v‖ ≤ (1 / w) * ‖u - v‖ := by
      have h1 : L_in u - L_in v = ((1 / w) • rectId n m).mulVec (evτ u - evτ v) := by
        simp [L_in, Matrix.mulVec_sub]
      rw [h1]
      exact (norm_mulVec_le_matrixSupNorm _ _).trans
        (by rw [hWin_norm]; exact mul_le_mul_of_nonneg_left hev_le (by positivity))
    have hΨ_le : ‖Ψ (L_in u) - Ψ (L_in v)‖ ≤ (KΨ / w) * ‖u - v‖ :=
      (hlip.2 _ hu _ hv).trans
        ((mul_le_mul_of_nonneg_left hin_le hlip.1).trans_eq (by ring))
    have hout_le : ‖L_out (Ψ (L_in u)) - L_out (Ψ (L_in v))‖ ≤
        (KΨ / (w * wtilde)) * ‖u - v‖ := by
      have h1 : L_out (Ψ (L_in u)) - L_out (Ψ (L_in v)) =
          ((1 / wtilde) • rectId m q).mulVec (Ψ (L_in u) - Ψ (L_in v)) := by
        simp [L_out, Matrix.mulVec_sub]
      rw [h1]
      refine (norm_mulVec_le_matrixSupNorm _ _).trans ?_
      rw [hWout_norm]
      exact (mul_le_mul_of_nonneg_left hΨ_le (by positivity)).trans_eq (by field_simp)
    have hK_le : (2 / τ) * (1 + KΨ / (w * wtilde)) ≤ K := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hτ]; linarith
    have hsub_eq : D.F (t, u) - D.F (t, v) =
        shiftedRampPrefactor T τ t •
          ((L_out (Ψ (L_in u)) - L_out (Ψ (L_in v))) - (evτ u - evτ v)) := by
      dsimp [D, shiftedLargeMemoryData, L_in, L_out, evτ, ptτ]
      rw [← smul_sub]; congr 1; abel
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (hα_bd t).1]
    calc shiftedRampPrefactor T τ t *
          ‖(L_out (Ψ (L_in u)) - L_out (Ψ (L_in v))) - (evτ u - evτ v)‖
        ≤ (2 / τ) * ((KΨ / (w * wtilde)) * ‖u - v‖ + ‖u - v‖) :=
          mul_le_mul (hα_bd t).2 ((norm_sub_le _ _).trans (add_le_add hout_le hev_le))
            (norm_nonneg _) (by positivity)
      _ = ((2 / τ) * (1 + KΨ / (w * wtilde))) * ‖u - v‖ := by ring
      _ ≤ K * ‖u - v‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
  have heval : EqOn Ψ D.eval X := fun x _ ↦ by
    simp only [NDDEData.eval_apply, NDDEData.inputLayer_apply, NDDEData.outputLayer_apply,
      affineMap_apply, D, shiftedLargeMemoryData, matrixCLM_apply, add_zero]
    rw [hγ_T, one_smul, smul_rectId_mulVec_left_inv hnm hw.ne' x, add_sub_cancel,
      smul_rectId_mulVec_right_inv hqm hwtilde.ne' (Ψ x)]
  have hF_cd : (1 : ℕ∞) ≤ k → ODE.IsContDiffBoundedSnd k (D.Ω_t ×ˢ D.Ω_y) D.F := by
    intro hk
    obtain ⟨hG_cd, hG_bd⟩ := contDiffOn_and_bound_clm_comp hX L_in L_out evτ (hΨ_reg hk)
    simpa [D, shiftedLargeMemoryData, L_in, L_out, evτ, ptτ] using
      isContDiffBoundedSnd_smul_autonomous hΩ_y hα_c (by positivity : 0 ≤ 2 / τ)
        (fun t ↦ by rw [abs_of_nonneg (hα_bd t).1]; exact (hα_bd t).2) hG_cd hG_bd
  have hval : D.IsValid k := ⟨hτ.le, hτT, hass, huniq, hΨ_c.congr heval.symm, hF_cd⟩
  have hlip_init : D.IsLipschitzSndOn D.initSet K :=
    fun t ht u hu v hv ↦ hlip_Ωy t ht u (hass.2.2.2.1 hu) v (hass.2.2.2.1 hv)
  exact ⟨⟨D, rfl, hval, hlip_init, matrixSupNorm_smul_rectId hm_pos hn hw.le,
      matrixSupNorm_smul_rectId hq hm_pos hwtilde.le, heval⟩,
    ⟨D, hval, heval⟩⟩

/-- **Theorem 3.7** (*Universal Embedding for Non-Augmented Neural DDEs*): for any $k \in
\mathbb{N} \cup \{\infty\}$, any open set
$\mathcal{X} \subset \mathbb{R}^n$ ($n, q \ge 1$), any $K_\Psi$-Lipschitz map
$\Psi : \mathcal{X} \to \mathbb{R}^q$ with $\Psi \in C^k_b(\mathcal{X}, \mathbb{R}^q)$ when
$k \ge 1$, and any $\tau \in (0, T]$, $w, \tilde{w} > 0$, and $K \ge 0$ satisfying
$K \tau \ge 2 (1 + K_\Psi / (w \tilde{w}))$, there exists a non-augmented neural DDE
$\Phi \in \textup{NDDE}^k_{\tau,\textup{N}}(\mathcal{X}, \mathbb{R}^q)$ at dimension
$m = \max\{n, q\}$ with $\|W\|_\infty = w$, $\|\widetilde{W}\|_\infty = \tilde{w}$, and
$K$-Lipschitz vector field on $\mathbb{R} \times \Omega_0$ embedding $\Psi$. -/
theorem thm_universal_embedding {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {k : ℕ∞}
    {τ T K KΨ w wtilde : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hw : 0 < w) (hwtilde : 0 < wtilde)
    (hK : 2 * (1 + KΨ / (w * wtilde)) ≤ K * τ) {X : Set (Fin n → ℝ)} (hX : IsOpen X)
    {Ψ : (Fin n → ℝ) → (Fin q → ℝ)} (hlip : IsLipschitzOnWith KΨ X Ψ)
    (hΨ_reg : (1 : ℕ∞) ≤ k → Ψ ∈ CkbOnSpace k n q X) :
    InNDDEWithLipWeights k n (max n q) q τ T K w wtilde X Ψ ∧
      Ψ ∈ NDDENonAug k n q τ T X := by
  obtain ⟨hw_lip, hdim⟩ :=
    universal_shifted_large_memory_core hn hq (le_max_left n q) (le_max_right n q) hτ hτT hw
      hwtilde hK hX hlip hΨ_reg
  exact ⟨hw_lip, ⟨max n q, lt_of_lt_of_le hn (le_max_left n q), le_rfl, hdim⟩⟩

/-- **Theorem 3.7 at $\tau = T$**: specialization of
`thm_universal_embedding` to maximal memory $\tau = T > 0$ and $k \ge 1$. -/
theorem thm_universal_embedding_ck_tau_eq_T {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {k : ℕ∞}
    (_hk : (1 : ℕ∞) ≤ k) {T K KΨ w wtilde : ℝ} (hT : 0 < T)
    (hw : 0 < w) (hwtilde : 0 < wtilde) (hK : 2 * (1 + KΨ / (w * wtilde)) ≤ K * T)
    {X : Set (Fin n → ℝ)} (hX : IsOpen X) {Ψ : (Fin n → ℝ) → (Fin q → ℝ)}
    (hlip : IsLipschitzOnWith KΨ X Ψ) (hΨ_cb : Ψ ∈ CkbOnSpace k n q X) :
    InNDDEWithLipWeights k n (max n q) q T T K w wtilde X Ψ ∧
      Ψ ∈ NDDENonAug k n q T T X :=
  thm_universal_embedding hn hq hT le_rfl hw hwtilde hK hX hlip (fun _ ↦ hΨ_cb)

/-- **Remark 3.10**: universal embedding at large memory extends
unconditionally from $m = \max\{n, q\}$ to every augmented hidden dimension $m > \max\{n, q\}$ for
all $k \in \mathbb{N} \cup \{\infty\}$, all $\tau \in (0, T]$, and every open
$\mathcal{X} \subset \mathbb{R}^n$. -/
theorem rem_universal2 {n m q : ℕ} (hn : 0 < n) (hq : 0 < q) (hm : max n q < m) {k : ℕ∞}
    {τ T K KΨ w wtilde : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hw : 0 < w) (hwtilde : 0 < wtilde)
    (hK : 2 * (1 + KΨ / (w * wtilde)) ≤ K * τ) {X : Set (Fin n → ℝ)} (hX : IsOpen X)
    {Ψ : (Fin n → ℝ) → (Fin q → ℝ)} (hlip : IsLipschitzOnWith KΨ X Ψ)
    (hΨ_reg : (1 : ℕ∞) ≤ k → Ψ ∈ CkbOnSpace k n q X) :
    InNDDEWithLipWeights k n m q τ T K w wtilde X Ψ ∧ Ψ ∈ NDDEAug k n q τ T X := by
  obtain ⟨hw_lip, hdim⟩ :=
    universal_shifted_large_memory_core hn hq ((le_max_left n q).trans hm.le)
      ((le_max_right n q).trans hm.le) hτ hτT hw hwtilde hK hX hlip hΨ_reg
  exact ⟨hw_lip, ⟨m, hm, hdim⟩⟩

/-- **Remark 3.10 for $k = 0$**: Theorem 3.7 extends from
$m = \max\{n, q\}$ to every augmented dimension $m > \max\{n, q\}$ by zero-padding weights and
vector-field coordinates. -/
theorem rem_universal2_c0 {n m q : ℕ} (hn : 0 < n) (hq : 0 < q) (hm : max n q < m)
    {τ T K KΨ w wtilde : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hw : 0 < w) (hwtilde : 0 < wtilde)
    (hK : 2 * (1 + KΨ / (w * wtilde)) ≤ K * τ)
    {X : Set (Fin n → ℝ)} {Ψ : (Fin n → ℝ) → (Fin q → ℝ)}
    (hlip : IsLipschitzOnWith KΨ X Ψ) :
    InNDDEWithLipWeights 0 n m q τ T K w wtilde X Ψ ∧ Ψ ∈ NDDEAug 0 n q τ T X := by
  obtain ⟨hext_eq, hext_lip, hext_c⟩ := mcshaneExtend_props hlip
  let D : NDDEData n m q τ T X :=
    largeMemoryData hτ X (mcshaneExtend X KΨ Ψ) (w := w) (wtilde := wtilde)
  obtain ⟨hass, huniq, hD_lip, hWn, hWtn, heval, hcont⟩ :=
    universal_large_memory_core hn hq ((le_max_left n q).trans hm.le)
      ((le_max_right n q).trans hm.le) hτ hτT hw hwtilde hK hext_eq hext_lip hext_c
  have hval : D.IsValid 0 := ⟨hτ.le, hτT, hass, huniq, hcont, fun hk ↦ by simp at hk⟩
  have hlip_init : D.IsLipschitzSndOn D.initSet K :=
    fun t ht u _ v _ ↦ hD_lip t ht u trivial v trivial
  exact ⟨⟨D, rfl, hval, hlip_init, hWn, hWtn, heval⟩, ⟨m, hm, D, hval, heval⟩⟩

/-- **Dimension monotonicity**: any neural DDE of hidden dimension $m$
embeds into any larger hidden dimension $m' \ge m$ by zero-padding the weights, biases, vector
field, and trajectories on coordinates $\ge m$. -/
theorem inNDDEDim_mono {k : ℕ∞} {n m m' q : ℕ} (_hm : 0 < m) (hmm' : m ≤ m') {τ T : ℝ}
    {X : Set (Fin n → ℝ)} {Φ : (Fin n → ℝ) → (Fin q → ℝ)}
    (hΦ : InNDDEDim k n m q τ T X Φ) : InNDDEDim k n m' q τ T X Φ := by
  rcases hΦ with ⟨D, ⟨hτ, hτT, hass, huniq, hcont, hF_cd⟩, heq⟩
  rcases hass with ⟨hΩt, hΩy, hIcc_t, hinit_y, hsol_D⟩
  have hT_nn : 0 ≤ T := hτ.trans hτT
  let proj : (Fin m' → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m' ↦ ℝ) (Fin.castLE hmm' i)
  let embed : (Fin m → ℝ) →L[ℝ] (Fin m' → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      if h : (j : ℕ) < m then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ⟨j, h⟩
      else 0
  have hproj_norm : ∀ y : Fin m' → ℝ, ‖proj y‖ ≤ ‖y‖ := fun y ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i ↦ norm_le_pi_norm y (Fin.castLE hmm' i)
  let projH_lin : H[τ, m'] →ₗ[ℝ] H[τ, m] :=
    { toFun := fun u ↦ ⟨fun s ↦ proj (u s), proj.continuous.comp u.continuous⟩
      map_add' := fun u v ↦ by ext s i; simp [proj]
      map_smul' := fun c u ↦ by ext s i; simp [proj] }
  let projH : H[τ, m'] →L[ℝ] H[τ, m] :=
    projH_lin.mkContinuous 1 fun u ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
      intro s
      exact (hproj_norm (u s)).trans (u.norm_coe_le_norm s)
  have hproj_embed : ∀ y : Fin m → ℝ, proj (embed y) = y := fun y ↦ by
    ext i; simp [proj, embed, i.2]
  have hprojH_const : ∀ y₀ : Fin m' → ℝ,
      projH (ODE.constHistory τ y₀) = ODE.constHistory τ (proj y₀) := fun y₀ ↦ by
    ext s i; rfl
  have hprojH_slice : ∀ (z : ℝ → (Fin m' → ℝ)) (t : ℝ),
      ContinuousOn z (Icc (t - τ) t) →
      projH (ODE.historySlice τ z t) = ODE.historySlice τ (proj ∘ z) t := by
    intro z t hzc
    refine ContinuousMap.ext fun s ↦ ?_
    change proj (ODE.historySlice τ z t s) = ODE.historySlice τ (proj ∘ z) t s
    rw [ODE.historySlice_apply_of_continuousOn hzc s,
      ODE.historySlice_apply_of_continuousOn (proj.continuous.comp_continuousOn hzc) s]
    rfl
  let W' : Matrix (Fin m') (Fin n) ℝ :=
    Matrix.of fun j i ↦ if h : (j : ℕ) < m then D.W ⟨j, h⟩ i else 0
  let Wtilde' : Matrix (Fin q) (Fin m') ℝ :=
    Matrix.of fun i j ↦ if h : (j : ℕ) < m then D.Wtilde i ⟨j, h⟩ else 0
  have hW'_mul : ∀ x : Fin n → ℝ, W'.mulVec x = embed (D.W.mulVec x) := fun x ↦ by
    ext j
    change (∑ i : Fin n, (if h : (j : ℕ) < m then D.W ⟨j, h⟩ i else 0) * x i) =
      embed (D.W.mulVec x) j
    by_cases hj : (j : ℕ) < m
    · simp [embed, hj, Matrix.mulVec, dotProduct]
    · simp [embed, hj]
  have hWtilde'_mul : ∀ y : Fin m' → ℝ, Wtilde'.mulVec y = D.Wtilde.mulVec (proj y) := fun y ↦ by
    ext i
    change (∑ j : Fin m', (if h : (j : ℕ) < m then D.Wtilde i ⟨j, h⟩ else 0) * y j) =
      ∑ r : Fin m, D.Wtilde i r * y (Fin.castLE hmm' r)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hmm')))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hmm' h)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [r.2]
    · intro j _ hj
      have hge : ¬ (j : ℕ) < m := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hge]
  let D' : NDDEData n m' q τ T X := {
    Ω_t := D.Ω_t
    Ω_y := projH ⁻¹' D.Ω_y
    F := fun p ↦ embed (D.F (p.1, projH p.2))
    W := W'
    Wtilde := Wtilde'
    b := embed D.b
    btilde := D.btilde
    sol := fun y₀ t ↦ embed (D.sol (proj y₀) t)
  }
  have hin' : ∀ x : Fin n → ℝ, D'.inputLayer x = embed (D.inputLayer x) := fun x ↦ by
    simp only [NDDEData.inputLayer_apply, D', affineMap_apply, hW'_mul, map_add]
  have hout' : ∀ y : Fin m' → ℝ, D'.outputLayer y = D.outputLayer (proj y) := fun y ↦ by
    simp only [NDDEData.outputLayer_apply, D', affineMap_apply, hWtilde'_mul]
  have heval' : ∀ x : Fin n → ℝ, D'.eval x = D.eval x := fun x ↦ by
    simp only [NDDEData.eval_apply, hout', hin', D', hproj_embed]
  have hΩy' : IsOpen D'.Ω_y := hΩy.preimage projH.continuous
  have hass' : D'.AssVectorField := by
    refine ⟨hΩt, hΩy', hIcc_t, ?_, ?_⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change projH (ODE.constHistory τ (D'.inputLayer x)) ∈ D.Ω_y
      rw [hprojH_const, hin', hproj_embed]
      exact hinit_y ⟨D.inputLayer x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hy_sol, hy_y⟩ := hsol_D (D.inputLayer x) ⟨x, hx, rfl⟩
      have hsol_eq : D'.sol (D'.inputLayer x) = embed ∘ D.sol (D.inputLayer x) := by
        ext t j; simp [D', hin', hproj_embed]
      have hsol_cont : ContinuousOn (D'.sol (D'.inputLayer x)) (Icc (0 - τ) T) := by
        rw [hsol_eq]; exact embed.continuous.comp_continuousOn hy_sol.continuousOn
      have hproj_comp : proj ∘ D'.sol (D'.inputLayer x) = D.sol (D.inputLayer x) := by
        ext t i; simp [hsol_eq, hproj_embed]
      have hslice_eq : ∀ t ∈ Icc 0 T,
          projH (ODE.historySlice τ (D'.sol (D'.inputLayer x)) t) =
            ODE.historySlice τ (D.sol (D.inputLayer x)) t := by
        intro t ht
        rw [hprojH_slice _ t (hsol_cont.mono (Icc_subset_Icc (by linarith [ht.1]) ht.2)),
          hproj_comp]
      refine ⟨(ODE.isNonautRetardedSolOn_iff _ _ _ _ _ _).mpr ⟨hτ, hT_nn, hsol_cont, ?_, ?_⟩,
        fun t ht ↦ ?_⟩
      · intro s
        rw [hsol_eq]
        change embed (D.sol (D.inputLayer x) (0 + s.1)) = D'.inputLayer x
        rw [hy_sol.init_apply s, ODE.constHistory_apply, hin']
      · intro t ht
        have hd := embed.hasFDerivAt.comp_hasDerivWithinAt t (hy_sol.hasDerivWithinAt ht)
        change HasDerivWithinAt (D'.sol (D'.inputLayer x))
          (embed (D.F (t, projH (ODE.historySlice τ (D'.sol (D'.inputLayer x)) t)))) (Icc 0 T) t
        rw [hslice_eq t ht, hsol_eq]
        exact hd
      · change projH (ODE.historySlice τ (D'.sol (D'.inputLayer x)) t) ∈ D.Ω_y
        rw [hslice_eq t ht]
        exact hy_y t ht
  have huniq' : D'.HasUniqueSol := by
    rintro _ ⟨x, hx, rfl⟩ z hz hz_y
    have hpz_slice : ∀ t ∈ Icc 0 T,
        ODE.historySlice τ (proj ∘ z) t = projH (ODE.historySlice τ z t) := fun t ht ↦
      (hprojH_slice z t (hz.continuousOn.mono (Icc_subset_Icc (by linarith [ht.1]) ht.2))).symm
    have hpz_sol :
        ODE.IsNonautRetardedSolOn τ D.F 0 T (ODE.constHistory τ (D.inputLayer x)) (proj ∘ z) := by
      refine (ODE.isNonautRetardedSolOn_iff _ _ _ _ _ _).mpr
        ⟨hτ, hT_nn, proj.continuous.comp_continuousOn hz.continuousOn, ?_, ?_⟩
      · intro s
        change proj (z (0 + s.1)) = D.inputLayer x
        rw [hz.init_apply s, ODE.constHistory_apply, hin', hproj_embed]
      · intro t ht
        have hd := proj.hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)
        simpa [D', hproj_embed, hpz_slice t ht] using hd
    have hpz_eq : EqOn (proj ∘ z) (D.sol (D.inputLayer x)) (Icc (-τ) T) :=
      huniq (D.inputLayer x) ⟨x, hx, rfl⟩ (proj ∘ z) hpz_sol fun t ht ↦ by
        rw [hpz_slice t ht]; exact hz_y t ht
    have hz_tail : ∀ j : Fin m', ¬ (j : ℕ) < m → ∀ t ∈ Icc (-τ) T, z t j = 0 := by
      intro j hj t ht
      have hz0 : z 0 j = 0 := by
        have h1 := hz.init_apply ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
        simp only [add_zero, ODE.constHistory_apply, hin'] at h1
        rw [h1]
        simp [embed, hj]
      by_cases ht0 : t ≤ 0
      · have h1 := hz.init_apply ⟨t, ht.1, ht0⟩
        simp only [zero_add, ODE.constHistory_apply, hin'] at h1
        rw [h1]
        simp [embed, hj]
      · push Not at ht0
        have hT_pos : 0 < T := lt_of_lt_of_le ht0 ht.2
        have hhd_all : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r ↦ z r j) 0 (Icc 0 T) s := by
          intro s hs
          let pj : (Fin m' → ℝ) →L[ℝ] ℝ :=
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m' ↦ ℝ) j
          have hhd := pj.hasFDerivAt.comp_hasDerivWithinAt s (hz.hasDerivWithinAt hs)
          have hval0 : pj (D'.F (s, ODE.historySlice τ z s)) = 0 := by
            simp [pj, D', embed, hj]
          rw [hval0] at hhd
          exact hhd
        have hdiff : DifferentiableOn ℝ (fun r ↦ z r j) (Icc 0 T) := fun s hs ↦
          (hhd_all s hs).differentiableWithinAt
        have hfderiv0 : ∀ s ∈ Icc 0 T, fderivWithin ℝ (fun r ↦ z r j) (Icc 0 T) s = 0 := by
          intro s hs
          have hfd := (hhd_all s hs).hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc hT_pos s hs)
          simpa using hfd
        have hconst := (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero hdiff hfderiv0
          ⟨ht0.le, ht.2⟩ ⟨le_rfl, hT_nn⟩
        exact hconst.trans hz0
    intro t ht
    ext j
    by_cases hj : (j : ℕ) < m
    · have h1 := congrFun (hpz_eq ht) ⟨j, hj⟩
      change z t j = embed (D.sol (proj (D'.inputLayer x)) t) j
      rw [hin', hproj_embed]
      simpa [proj, embed, hj] using h1
    · rw [hz_tail j hj t ht]
      simp [D', embed, hj]
  have hF_cd' : (1 : ℕ∞) ≤ k → ODE.IsContDiffBoundedSnd k (D'.Ω_t ×ˢ D'.Ω_y) D'.F := by
    intro hk
    have hΩ : IsOpen (D.Ω_t ×ˢ D.Ω_y) := hΩt.prod hΩy
    have hΩ' : IsOpen (D'.Ω_t ×ˢ D'.Ω_y) := hΩt.prod hΩy'
    obtain ⟨hFc, hFcd_at, hFit⟩ := (ODE.isContDiffBoundedSnd_iff_of_isOpen hΩ).mp (hF_cd hk)
    rw [ODE.isContDiffBoundedSnd_iff_of_isOpen hΩ']
    let φ : ℝ × H[τ, m'] → ℝ × H[τ, m] := fun p ↦ (p.1, projH p.2)
    have hφ_c : Continuous φ := continuous_fst.prodMk (projH.continuous.comp continuous_snd)
    have hφ_maps : MapsTo φ (D'.Ω_t ×ˢ D'.Ω_y) (D.Ω_t ×ˢ D.Ω_y) := fun p hp ↦ ⟨hp.1, hp.2⟩
    refine ⟨embed.continuous.comp_continuousOn (hFc.comp hφ_c.continuousOn hφ_maps),
      fun p hp ↦ ?_, fun j hj₁ hjk ↦ ?_⟩
    · have h1 : ContDiffAt ℝ k (fun v ↦ D.F (p.1, projH v)) p.2 :=
        (hFcd_at (φ p) (hφ_maps hp)).comp (g := fun v ↦ D.F (p.1, v)) p.2
          projH.contDiff.contDiffAt
      exact embed.contDiff.contDiffAt.comp p.2 h1
    obtain ⟨hFit_c, M, hM, hFit_bd⟩ := hFit j hj₁ hjk
    let T_ml : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ H[τ, m]) (Fin m → ℝ) →
        ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ H[τ, m']) (Fin m' → ℝ) :=
      fun L ↦ embed.compContinuousMultilinearMap (L.compContinuousLinearMap fun _ ↦ projH)
    have hT_norm : ∀ L, ‖T_ml L‖ ≤ ‖embed‖ * ‖projH‖ ^ j * ‖L‖ := fun L ↦ by
      have h1 := embed.norm_compContinuousMultilinearMap_le
        (L.compContinuousLinearMap fun _ ↦ projH)
      have h2 := L.norm_compContinuousLinearMap_le (fun _ : Fin j ↦ projH)
      simp only [Finset.prod_const, Finset.card_fin] at h2
      calc ‖T_ml L‖ ≤ ‖embed‖ * ‖L.compContinuousLinearMap fun _ ↦ projH‖ := h1
        _ ≤ ‖embed‖ * (‖L‖ * ‖projH‖ ^ j) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖embed‖ * ‖projH‖ ^ j * ‖L‖ := by ring
    have hT_sub : ∀ L₁ L₂, T_ml L₁ - T_ml L₂ = T_ml (L₁ - L₂) := fun L₁ L₂ ↦ by
      ext v; simp [T_ml, map_sub]
    have hT_cont : Continuous T_ml := by
      refine (LipschitzWith.of_dist_le_mul
        (K := ⟨‖embed‖ * ‖projH‖ ^ j, by positivity⟩) fun L₁ L₂ ↦ ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, hT_sub]
      exact hT_norm (L₁ - L₂)
    have hit_eq : ∀ p ∈ D'.Ω_t ×ˢ D'.Ω_y,
        iteratedFDeriv ℝ j (fun v ↦ D'.F (p.1, v)) p.2 =
          T_ml (iteratedFDeriv ℝ j (fun v ↦ D.F (p.1, v)) (projH p.2)) := by
      intro p hp
      have hcd_j : ContDiffAt ℝ j (fun v ↦ D.F (p.1, v)) (projH p.2) :=
        (hFcd_at (φ p) (hφ_maps hp)).of_le (by exact_mod_cast hjk)
      have hcd_comp : ContDiffAt ℝ j (fun v ↦ D.F (p.1, projH v)) p.2 :=
        hcd_j.comp (g := fun v ↦ D.F (p.1, v)) p.2 projH.contDiff.contDiffAt
      have hcd_on : ContDiffOn ℝ k (fun v ↦ D.F (p.1, v)) D.Ω_y :=
        fun v hv ↦ (hFcd_at (p.1, v) ⟨hp.1, hv⟩).contDiffWithinAt
      have hleft : iteratedFDeriv ℝ j (fun v ↦ embed (D.F (p.1, projH v))) p.2 =
          embed.compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun v ↦ D.F (p.1, projH v)) p.2) :=
        embed.iteratedFDeriv_comp_left hcd_comp le_rfl
      have hright : iteratedFDeriv ℝ j (fun v ↦ D.F (p.1, projH v)) p.2 =
          (iteratedFDeriv ℝ j (fun v ↦ D.F (p.1, v)) (projH p.2)).compContinuousLinearMap
            fun _ ↦ projH := by
        rw [← iteratedFDerivWithin_of_isOpen j hΩy' hp.2,
          ← iteratedFDerivWithin_of_isOpen j hΩy hp.2]
        exact projH.iteratedFDerivWithin_comp_right hcd_on hΩy.uniqueDiffOn hΩy'.uniqueDiffOn
          hp.2 (by exact_mod_cast hjk)
      change iteratedFDeriv ℝ j (fun v ↦ embed (D.F (p.1, projH v))) p.2 = _
      rw [hleft, hright]
    refine ⟨(hT_cont.comp_continuousOn (hFit_c.comp hφ_c.continuousOn hφ_maps)).congr
        fun p hp ↦ hit_eq p hp,
      ‖embed‖ * ‖projH‖ ^ j * M, by positivity, fun p hp ↦ ?_⟩
    rw [hit_eq p hp]
    exact (hT_norm _).trans (mul_le_mul_of_nonneg_left (hFit_bd (φ p) (hφ_maps hp)) (by positivity))
  have hval' : D'.IsValid k :=
    ⟨hτ, hτT, hass', huniq', hcont.congr fun x _ ↦ heval' x, hF_cd'⟩
  exact ⟨D', hval', fun x hx ↦ (heq hx).trans (heval' x).symm⟩

/-- **Remark 3.10 architectural inclusion** (`\label{rem:universal2}`, `paper.tex:958-960`): every
non-augmented neural DDE embeds in the augmented neural DDE class at the same regularity $k$ and
memory $\tau$, i.e., $\textup{NDDE}^k_{\tau,\textup{N}}(\mathcal{X}, \mathbb{R}^q) \subseteq
\textup{NDDE}^k_{\tau,\textup{A}}(\mathcal{X}, \mathbb{R}^q)$. -/
theorem nddeNonAug_subset_nddeAug (k : ℕ∞) (n q : ℕ) (τ T : ℝ) (X : Set (Fin n → ℝ)) :
    NDDENonAug k n q τ T X ⊆ NDDEAug k n q τ T X := by
  rintro Φ ⟨m, hm, hle, hΦ⟩
  exact ⟨max n q + 1, Nat.lt_succ_self _,
    inNDDEDim_mono hm (hle.trans (Nat.le_succ _)) hΦ⟩

end NonAugmentedLargeMemory

/-! ### 2. Section 3.4: Augmented Universal Embedding (`th:universalaugmented`) and Parameter
Regions -/

section AugmentedUniversalEmbedding

/-- Shifted output readout matrix $\widetilde{W} = (0_{q,n} \; \tilde{w} \mathrm{Id}_{q,q} \;
0_{q, m-n-q}) \in \mathbb{R}^{q \times m}$ (`paper.tex:1058`). -/
@[expose] def augReadoutMatrix (n m q : ℕ) (wtilde : ℝ) : Matrix (Fin q) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = n + (i : ℕ) then wtilde else 0

/-- Shifted embedding matrix placing $\mathbb{R}^q$ into coordinates $n, \dots, n + q - 1$ of
$\mathbb{R}^m$ (`paper.tex:1080`). -/
@[expose] def augEmbedMatrix (n m q : ℕ) (c : ℝ) : Matrix (Fin m) (Fin q) ℝ :=
  Matrix.of fun j i ↦ if (j : ℕ) = n + (i : ℕ) then c else 0

theorem augEmbedMatrix_apply (n m q : ℕ) (c : ℝ) (j : Fin m) (i : Fin q) :
    augEmbedMatrix n m q c j i = if (j : ℕ) = n + (i : ℕ) then c else 0 := rfl

private lemma matrixSupNorm_augReadout {n m q : ℕ} (hq : 0 < q) (hm : n + q ≤ m)
    {wtilde : ℝ} (hwtilde : 0 ≤ wtilde) :
    matrixSupNorm (augReadoutMatrix n m q wtilde) = wtilde := by
  have hrow_eq : ∀ i : Fin q,
      (∑ j : Fin m, |augReadoutMatrix n m q wtilde i j|) = wtilde := fun i ↦ by
    let j₀ : Fin m := ⟨n + i, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · simp [augReadoutMatrix, j₀, abs_of_nonneg hwtilde]
    · intro j _ hj
      have hne : (j : ℕ) ≠ n + (i : ℕ) := fun h ↦ hj (Fin.ext h)
      simp [augReadoutMatrix, hne]
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  apply le_antisymm
  · exact (matrixSupNorm_le_iff _ hwtilde).mpr fun i ↦ (hrow_eq i).le
  · have hle := row_sum_le_matrixSupNorm (augReadoutMatrix n m q wtilde) ⟨0, hq⟩
    rwa [hrow_eq ⟨0, hq⟩] at hle

private lemma matrixSupNorm_augEmbed_le {n m q : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    matrixSupNorm (augEmbedMatrix n m q c) ≤ c := by
  refine (matrixSupNorm_le_iff _ hc).mpr fun j ↦ ?_
  by_cases hj : n ≤ (j : ℕ) ∧ (j : ℕ) < n + q
  · let i₀ : Fin q := ⟨(j : ℕ) - n, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have heq : (j : ℕ) = n + (i₀ : ℕ) := by dsimp [i₀]; omega
      simp [augEmbedMatrix, heq, abs_of_nonneg hc]
    · intro i _ hi
      have hne : (j : ℕ) ≠ n + (i : ℕ) := by
        intro h; apply hi; ext; dsimp [i₀]; omega
      simp [augEmbedMatrix, hne]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  · have h0 : (∑ i : Fin q, |augEmbedMatrix n m q c j i|) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : (j : ℕ) ≠ n + (i : ℕ) := by omega
        simp [augEmbedMatrix, hne]
    rw [h0]; exact hc

/-- **Theorem 3.10** (*Universal Embedding for Augmented Neural DDEs*): for any open set
$\mathcal{X} \subset \mathbb{R}^n$ ($n, q \ge
1$), any $K_\Psi$-Lipschitz map $\Psi \in C^0(\mathcal{X}, \mathbb{R}^q)$ (when $k = 0$) or
$\Psi \in C^k_b(\mathcal{X}, \mathbb{R}^q)$ (when $k \ge 1$), and any $m \ge n + q$,
$\tau \in [0, T]$ ($T > 0$), $w, \tilde{w} > 0$, and $K \ge 0$ satisfying $K T \ge K_\Psi / (w
\tilde{w})$, there exists an augmented neural DDE $\Phi \in
\textup{NDDE}^k_{\tau,\textup{A}}(\mathcal{X}, \mathbb{R}^q)$ embedding $\Psi$ with
$\|W\|_\infty = w$, $\|\widetilde{W}\|_\infty = \tilde{w}$, and $K$-Lipschitz vector field on
$\mathbb{R} \times \Omega_y$ (hence on $\mathbb{R} \times \Omega_0$). -/
theorem thm_universal_augmented {n m q : ℕ} (hn : 0 < n) (hq : 0 < q) (hm : n + q ≤ m)
    {k : ℕ∞} {τ T K KΨ w wtilde : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hT : 0 < T)
    (hw : 0 < w) (hwtilde : 0 < wtilde) (_hK_nn : 0 ≤ K) (hK : KΨ / (w * wtilde) ≤ K * T)
    {X : Set (Fin n → ℝ)} (hX : IsOpen X) {Ψ : (Fin n → ℝ) → (Fin q → ℝ)}
    (hlip : IsLipschitzOnWith KΨ X Ψ) (hΨ_reg : (1 : ℕ∞) ≤ k → Ψ ∈ CkbOnSpace k n q X) :
    InNDDEWithLipWeights k n m q τ T K w wtilde X Ψ ∧ Ψ ∈ NDDEAug k n q τ T X := by
  have hm_aug : max n q < m := by omega
  have hm_pos : 0 < m := by omega
  let pt0 : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  let ev0 : H[τ, m] →L[ℝ] (Fin m → ℝ) := ContinuousMap.evalCLM (R := ℝ) pt0
  let L_in0 : H[τ, m] →L[ℝ] (Fin n → ℝ) := (matrixCLM ((1 / w) • rectId n m)).comp ev0
  let L_aug : (Fin q → ℝ) →L[ℝ] (Fin m → ℝ) :=
    matrixCLM (augEmbedMatrix n m q (1 / (wtilde * T)))
  have hΨ_c : ContinuousOn Ψ X :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨KΨ, hlip.1⟩) fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip.2 x hx y hy).continuousOn
  let D : NDDEData n m q τ T X := {
    Ω_t := univ
    Ω_y := L_in0 ⁻¹' X
    F := fun p ↦ L_aug (Ψ (L_in0 p.2))
    W := w • rectId m n
    Wtilde := augReadoutMatrix n m q wtilde
    b := 0
    btilde := 0
    sol := fun y₀ t ↦ y₀ + max t 0 • L_aug (Ψ (((1 / w) • rectId n m).mulVec y₀))
  }
  have hΩ_y : IsOpen D.Ω_y := hX.preimage L_in0.continuous
  have hsol_c : ∀ y₀ : Fin m → ℝ, Continuous (D.sol y₀) := fun y₀ ↦ by dsimp [D]; fun_prop
  have hrect_aug_zero : ∀ z : Fin q → ℝ,
      ((1 / w) • rectId n m).mulVec (L_aug z) = 0 := fun z ↦ by
    ext r
    change ∑ j : Fin m, ((1 / w) * if (r : ℕ) = (j : ℕ) then 1 else 0) *
      (∑ i : Fin q, (if (j : ℕ) = n + (i : ℕ) then 1 / (wtilde * T) else 0) * z i) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hrj : (r : ℕ) = (j : ℕ)
    · have h0 : (∑ i : Fin q,
          (if (j : ℕ) = n + (i : ℕ) then 1 / (wtilde * T) else 0) * z i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hne : (j : ℕ) ≠ n + (i : ℕ) := by omega
          simp [hne]
      rw [h0, mul_zero]
    · simp [hrj]
  have hsol_proj : ∀ y₀ : Fin m → ℝ, ∀ t : ℝ,
      ((1 / w) • rectId n m).mulVec (D.sol y₀ t) = ((1 / w) • rectId n m).mulVec y₀ := by
    intro y₀ t; dsimp [D]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hrect_aug_zero, smul_zero, add_zero]
  have hF_c : ContinuousOn D.F (univ ×ˢ D.Ω_y) :=
    L_aug.continuous.comp_continuousOn
      (hΨ_c.comp (L_in0.continuous.comp continuous_snd).continuousOn
        fun p hp ↦ (mem_prod.mp hp).2)
  have hass : D.AssVectorField := by
    refine ⟨isOpen_univ, hΩ_y, subset_univ _, ?_, fun y₀ hy₀ ↦ ?_⟩
    · rintro _ ⟨y₀, ⟨x, hx, rfl⟩, rfl⟩
      have hleft := smul_rectId_mulVec_left_inv (by omega : n ≤ m) hw.ne' x
      change L_in0 (ODE.constHistory τ (D.inputLayer x)) ∈ X
      simp only [L_in0, ev0, ContinuousLinearMap.comp_apply, matrixCLM_apply,
        ContinuousMap.evalCLM_apply, ODE.constHistory_apply, NDDEData.inputLayer_apply, D,
        affineMap_apply, add_zero]
      rwa [hleft]
    · rcases hy₀ with ⟨x, hx, rfl⟩
      let y₀ : Fin m → ℝ := D.inputLayer x
      have hin_x : ((1 / w) • rectId n m).mulVec y₀ = x := by
        simp only [y₀, NDDEData.inputLayer_apply, D, affineMap_apply, add_zero]
        exact smul_rectId_mulVec_left_inv (by omega : n ≤ m) hw.ne' x
      have hev0_eq : ∀ s : ℝ, ev0 (ODE.historySlice τ (D.sol y₀) s) = D.sol y₀ s := fun s ↦ by
        change ODE.historySlice τ (D.sol y₀) s pt0 = D.sol y₀ s
        rw [ODE.historySlice_apply_of_continuous (hsol_c y₀)]
        simp [pt0]
      have hsl_in : ∀ t ∈ Icc 0 T, ODE.historySlice τ (D.sol y₀) t ∈ D.Ω_y := by
        intro t _
        change ((1 / w) • rectId n m).mulVec (ev0 (ODE.historySlice τ (D.sol y₀) t)) ∈ X
        rw [hev0_eq t, hsol_proj y₀ t, hin_x]
        exact hx
      have hFc_path : ContinuousOn
          (fun s ↦ D.F (s, ODE.historySlice τ (D.sol y₀) s)) (Icc 0 T) :=
        hF_c.comp (continuousOn_id.prodMk
          (ODE.continuousOn_historySlice (hsol_c y₀).continuousOn))
          fun s hs ↦ ⟨trivial, hsl_in s hs⟩
      refine ⟨?_, hsl_in⟩
      rw [ODE.isNonautRetardedSolOn_iff_integral hτ hT.le (hsol_c y₀).continuousOn hFc_path]
      refine ⟨fun s ↦ by
        dsimp only [D]; rw [zero_add, max_eq_right s.2.2, zero_smul, add_zero]; rfl,
        fun t ht ↦ ?_⟩
      have hcongr : ∫ s in (0 : ℝ)..t, D.F (s, ODE.historySlice τ (D.sol y₀) s) =
          ∫ _ in (0 : ℝ)..t, L_aug (Ψ x) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          change L_aug (Ψ (((1 / w) • rectId n m).mulVec
            (ev0 (ODE.historySlice τ (D.sol y₀) s)))) = L_aug (Ψ x)
          rw [hev0_eq s, hsol_proj y₀ s, hin_x]
      have hconst0 : ODE.constHistory τ y₀ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ = y₀ := rfl
      rw [hconst0, hcongr, intervalIntegral.integral_const, sub_zero]
      dsimp only [D]
      rw [max_eq_left ht.1, hin_x]
  have huniq : D.HasUniqueSol := by
    rintro y₀ ⟨x, hx, rfl⟩ z hz hz_Ω
    let y₀ : Fin m → ℝ := D.inputLayer x
    have hin_x : ((1 / w) • rectId n m).mulVec y₀ = x := by
      simp only [y₀, NDDEData.inputLayer_apply, D, affineMap_apply, add_zero]
      exact smul_rectId_mulVec_left_inv (by omega : n ≤ m) hw.ne' x
    have hFc_z : ContinuousOn (fun s ↦ D.F (s, ODE.historySlice τ z s)) (Icc 0 T) :=
      hF_c.comp (continuousOn_id.prodMk (ODE.continuousOn_historySlice hz.continuousOn))
        fun s hs ↦ ⟨trivial, hz_Ω s hs⟩
    have hz_int :=
      ((ODE.isNonautRetardedSolOn_iff_integral hτ hT.le hz.continuousOn hFc_z).mp hz).2
    have hz_first : ∀ s ∈ Icc 0 T, ∀ j : Fin m, (j : ℕ) < n → z s j = y₀ j := by
      intro s hs j hj
      have hint_s := congrFun (hz_int s hs) j
      simp only [Pi.add_apply] at hint_s
      have hF_j : ∀ r ∈ uIcc 0 s, D.F (r, ODE.historySlice τ z r) j = 0 := by
        intro r _
        change (∑ i : Fin q, augEmbedMatrix n m q (1 / (wtilde * T)) j i * _) = 0
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hne : (j : ℕ) ≠ n + (i : ℕ) := by omega
          simp [augEmbedMatrix, hne]
      have hint_j : (∫ r in (0 : ℝ)..s, D.F (r, ODE.historySlice τ z r)) j = 0 := by
        have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
          ((hFc_z.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)
        have hzero_int : ∫ r in (0 : ℝ)..s, D.F (r, ODE.historySlice τ z r) j = 0 := by
          rw [intervalIntegral.integral_congr hF_j]; simp
        exact hproj.symm.trans hzero_int
      rw [hint_j, add_zero] at hint_s
      exact hint_s
    have hLin_z : ∀ s ∈ Icc 0 T, L_in0 (ODE.historySlice τ z s) = x := by
      intro s hs
      have hsl0 : ev0 (ODE.historySlice τ z s) = z s := by
        simpa [ev0, pt0] using ODE.historySlice_apply_of_continuousOn
          (hz.continuousOn.mono (Icc_subset_Icc (by linarith [hs.1]) hs.2)) pt0
      have hmul_eq : ((1 / w) • rectId n m).mulVec (z s) =
          ((1 / w) • rectId n m).mulVec y₀ := by
        ext r
        change ∑ j : Fin m, ((1 / w) * if (r : ℕ) = (j : ℕ) then 1 else 0) * z s j =
          ∑ j : Fin m, ((1 / w) * if (r : ℕ) = (j : ℕ) then 1 else 0) * y₀ j
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hrj : (r : ℕ) = (j : ℕ)
        · rw [hz_first s hs j (by omega)]
        · simp [hrj]
      change ((1 / w) • rectId n m).mulVec (ev0 (ODE.historySlice τ z s)) = x
      rw [hsl0, hmul_eq, hin_x]
    intro r hr
    by_cases hr0 : r ≤ 0
    · let θr : Icc (-τ) 0 := ⟨r, hr.1, hr0⟩
      have h1 : z r = y₀ := by simpa [θr] using hz.init_apply θr
      dsimp only [D]
      rw [max_eq_right hr0, zero_smul, add_zero, h1]
    · push Not at hr0
      rw [hz_int r ⟨hr0.le, hr.2⟩]
      have hcongr : ∫ s in (0 : ℝ)..r, D.F (s, ODE.historySlice τ z s) =
          ∫ _ in (0 : ℝ)..r, L_aug (Ψ x) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          have hs' : s ∈ Icc 0 T :=
            ⟨(uIcc_of_le hr0.le ▸ hs).1, (uIcc_of_le hr0.le ▸ hs).2.trans hr.2⟩
          change L_aug (Ψ (L_in0 (ODE.historySlice τ z s))) = L_aug (Ψ x)
          rw [hLin_z s hs']
      have hconst0 : ODE.constHistory τ y₀ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ = y₀ := rfl
      rw [hconst0, hcongr, intervalIntegral.integral_const, sub_zero]
      dsimp only [D]
      rw [max_eq_left hr0.le, hin_x]
  have hlip_Ωy : D.IsLipschitzSndOn D.Ω_y K := by
    intro _ _ u hu v hv
    have hWin_norm : matrixSupNorm ((1 / w) • rectId n m) = 1 / w :=
      matrixSupNorm_smul_rectId hn hm_pos (by positivity)
    have haug_le := matrixSupNorm_augEmbed_le (n := n) (m := m) (q := q)
      (by positivity : 0 ≤ 1 / (wtilde * T))
    have hev_le : ‖ev0 u - ev0 v‖ ≤ ‖u - v‖ := (u - v).norm_coe_le_norm pt0
    have hin_le : ‖L_in0 u - L_in0 v‖ ≤ (1 / w) * ‖u - v‖ := by
      have h1 : L_in0 u - L_in0 v = ((1 / w) • rectId n m).mulVec (ev0 u - ev0 v) := by
        simp [L_in0, Matrix.mulVec_sub]
      rw [h1]
      exact (norm_mulVec_le_matrixSupNorm _ _).trans
        (by rw [hWin_norm]; exact mul_le_mul_of_nonneg_left hev_le (by positivity))
    have hΨ_le : ‖Ψ (L_in0 u) - Ψ (L_in0 v)‖ ≤ (KΨ / w) * ‖u - v‖ :=
      (hlip.2 _ hu _ hv).trans
        ((mul_le_mul_of_nonneg_left hin_le hlip.1).trans_eq (by ring))
    have hK_le : KΨ / (w * wtilde * T) ≤ K := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : 0 < w * wtilde)).mp hK
      linarith
    have hsub_eq : D.F (0, u) - D.F (0, v) =
        (augEmbedMatrix n m q (1 / (wtilde * T))).mulVec (Ψ (L_in0 u) - Ψ (L_in0 v)) := by
      simp [D, L_aug, Matrix.mulVec_sub]
    change ‖D.F (0, u) - D.F (0, v)‖ ≤ K * ‖u - v‖
    rw [hsub_eq]
    calc ‖(augEmbedMatrix n m q (1 / (wtilde * T))).mulVec (Ψ (L_in0 u) - Ψ (L_in0 v))‖
        ≤ (1 / (wtilde * T)) * ((KΨ / w) * ‖u - v‖) :=
          (norm_mulVec_le_matrixSupNorm _ _).trans
            (mul_le_mul haug_le hΨ_le (norm_nonneg _) (by positivity))
      _ = (KΨ / (w * wtilde * T)) * ‖u - v‖ := by field_simp
      _ ≤ K * ‖u - v‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
  have heval : EqOn Ψ D.eval X := by
    intro x _
    let y₀ : Fin m → ℝ := D.inputLayer x
    have hin_x : ((1 / w) • rectId n m).mulVec y₀ = x := by
      simp only [y₀, NDDEData.inputLayer_apply, D, affineMap_apply, add_zero]
      exact smul_rectId_mulVec_left_inv (by omega : n ≤ m) hw.ne' x
    have hWtilde_in : (augReadoutMatrix n m q wtilde).mulVec y₀ = 0 := by
      ext i
      simp only [y₀, NDDEData.inputLayer_apply, D, affineMap_apply, add_zero]
      change ∑ j : Fin m, (if (j : ℕ) = n + (i : ℕ) then wtilde else 0) *
        (∑ r : Fin n, (w * if (j : ℕ) = (r : ℕ) then 1 else 0) * x r) = 0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : (j : ℕ) = n + (i : ℕ)
      · have h0 : (∑ r : Fin n, (w * if (j : ℕ) = (r : ℕ) then 1 else 0) * x r) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            have hne : (j : ℕ) ≠ (r : ℕ) := by omega
            simp [hne]
        rw [h0, mul_zero]
      · simp [hj]
    have hWtilde_aug : (augReadoutMatrix n m q wtilde).mulVec (T • L_aug (Ψ x)) = Ψ x := by
      ext i
      let j₀ : Fin m := ⟨n + i, by omega⟩
      rw [Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hinner : L_aug (Ψ x) j₀ = (1 / (wtilde * T)) * Ψ x i := by
        change (∑ r : Fin q,
          (if n + (i : ℕ) = n + (r : ℕ) then 1 / (wtilde * T) else 0) * Ψ x r) = _
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hr
          have hne : n + (i : ℕ) ≠ n + (r : ℕ) := fun h ↦ hr (Fin.ext (by omega))
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      have houter : ((augReadoutMatrix n m q wtilde).mulVec (L_aug (Ψ x))) i =
          wtilde * L_aug (Ψ x) j₀ := by
        change ∑ j : Fin m, (if (j : ℕ) = n + (i : ℕ) then wtilde else 0) * L_aug (Ψ x) j = _
        rw [Finset.sum_eq_single j₀]
        · simp [j₀]
        · intro j _ hj
          have hne : (j : ℕ) ≠ n + (i : ℕ) := fun h ↦ hj (Fin.ext h)
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ j₀))
      rw [houter, hinner]
      field_simp [hwtilde.ne', hT.ne']
    simp only [NDDEData.eval_apply, NDDEData.outputLayer_apply, affineMap_apply, D, add_zero]
    rw [max_eq_left hT.le, hin_x, Matrix.mulVec_add, hWtilde_in, zero_add, hWtilde_aug]
  have hF_cd : (1 : ℕ∞) ≤ k → ODE.IsContDiffBoundedSnd k (D.Ω_t ×ˢ D.Ω_y) D.F := by
    intro hk
    obtain ⟨hG_cd, hG_bd⟩ := contDiffOn_and_bound_clm_comp hX L_in0 L_aug 0 (hΨ_reg hk)
    simpa [D, one_smul, sub_zero] using
      isContDiffBoundedSnd_smul_autonomous (φ := fun _ ↦ (1 : ℝ)) hΩ_y continuous_const
        zero_le_one (fun _ ↦ by norm_num) hG_cd hG_bd
  have hval : D.IsValid k :=
    ⟨hτ, hτT, hass, huniq, hΨ_c.congr heval.symm, hF_cd⟩
  have hlip_init : D.IsLipschitzSndOn D.initSet K :=
    fun t ht u hu v hv ↦ hlip_Ωy t ht u (hass.2.2.2.1 hu) v (hass.2.2.2.1 hv)
  exact ⟨⟨D, rfl, hval, hlip_init, matrixSupNorm_smul_rectId hm_pos hn hw.le,
      matrixSupNorm_augReadout hq hm hwtilde.le, heval⟩,
    ⟨m, hm_aug, D, hval, heval⟩⟩

/-- Parameter region $A_{\textup{UE}}$ of universal embedding for non-augmented neural DDEs
(`paper.tex:965`). -/
@[expose] def paramRegionUE (T KΨ w wtilde : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ T ∧ 2 * (1 + KΨ / (w * wtilde)) ≤ p.1 * p.2}

/-- Parameter region $\widetilde{A}_{\textup{UE}}$ of universal embedding for augmented neural DDEs
with $m \ge n + q$ (`paper.tex:1138`). -/
@[expose] def paramRegionAugUE (T KΨ w wtilde : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ T ∧ KΨ / (w * wtilde) ≤ p.1 * T}

/-- Parameter-region inclusion $A_{\textup{UE}} \subseteq \widetilde{A}_{\textup{UE}}$
(`paper.tex:1146`). -/
theorem paramRegionUE_subset_augUE {T KΨ w wtilde : ℝ} (_hKΨ : 0 ≤ KΨ)
    (_hw : 0 < w) (_hwtilde : 0 < wtilde) :
    paramRegionUE T KΨ w wtilde ⊆ paramRegionAugUE T KΨ w wtilde := by
  rintro ⟨K, τ⟩ ⟨hK, _hτ, hτT, hineq⟩
  refine ⟨hK, _hτ, hτT, ?_⟩
  have hnn : 0 ≤ KΨ / (w * wtilde) := by positivity
  have hKT : K * τ ≤ K * T := mul_le_mul_of_nonneg_left hτT hK
  linarith

end AugmentedUniversalEmbedding

end Papers.arxiv_2505_07244
