module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Hien Quoc Ngo, Ardavan
   Rahimian, Anvar Tukmanov, David Townend, Michail Matthaiou, Simon L. Cotton, "Hybrid
   centralized-distributed precoding in fronthaul-constrained CF-mMIMO systems",
   arXiv:2510.12406 (v1), https://arxiv.org/abs/2510.12406v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model, Hybrid ZF Precoding, Spectral Efficiency, and Fronthaul Constraints

This module formalizes the system model, channel estimation, hybrid centralized-distributed
downlink precoding, zero-forcing linear algebra, spectral efficiency, and fronthaul capacity
constraints of `arXiv:2510.12406v1` under standard Lean axioms.

## Main declarations

* `channelVec`, `hermInner`, `vecNormSq`: complex antenna channel vector
  $\mathbf{g}_{mk} = \beta_{mk}^{1/2}\mathbf{h}_{mk}$, Hermitian inner product
  $\mathbf{u}^H\mathbf{v}$, and squared Euclidean norm $\|\mathbf{u}\|^2$.
* `mmseVar`, `mmseErrorVar`: uplink MMSE channel estimation variance
  $\gamma_{mk} = \tau_{\mathrm{u}}\rho_{\mathrm{u}}\beta_{mk}^2 /
  (\tau_{\mathrm{u}}\rho_{\mathrm{u}}\beta_{mk} + 1)$ and error variance
  $\beta_{mk} - \gamma_{mk}$, together with positivity, upper bounds, and monotonicity in
  $\beta_{mk}$.
* `transmittedSignal`, `transmittedSignalCentralized`, `receivedSignal`,
  `receivedSignalCentralizedDecomp`, `receivedSignalDistributedDecomp`: precoded signal at AP $m$
  and exact algebraic decomposition of the received downlink signal at user $k$ into desired
  signal, centralized inter-user interference, distributed inter-user interference, and noise
  (`receivedSignal_eq_centralizedDecomp`, `receivedSignal_eq_distributedDecomp`).
* `collectiveChannelMatrix`, `apSelectionMatrix`, `centralizedZFMatrix`, `centralizedZFVec`,
  `localZFRawMatrix`, `localZFRawVec`, `localZFVec`: block matrix assembly of the collective
  channel estimate $\widehat{\mathbf{G}}^{\mathrm{c}}$, AP antenna selection matrix $\mathbf{E}_m$,
  centralized ZF precoder, and local ZF precoder, together with zero-forcing orthogonality and
  interference cancellation theorems (`centralizedZF_collective_gram`,
  `centralizedZF_orthogonality`, `centralizedZF_cancels_interference`, `localZFRaw_gram`,
  `localZFRaw_orthogonality`, `localZF_cancels_local_interference`, `vecNormSq_localZFVec`).
* `sinrCentralized`, `sinrDistributed`, `spectralEfficiency`, `seCentralized`, `seDistributed`,
  `sumSpectralEfficiency`: closed-form downlink SINR and achievable spectral efficiency under the
  use-and-then-forget bound, with nonnegativity and strict monotonicity theorems.
* `alpha1`, `alpha2`, `fhData`, `fhPrecoding`, `fhTotal`, `fronthaulConstraint`,
  `centralizedComplexityOps`, `distributedComplexityOps`, `hybridComplexityOps`: eCPRI data and
  precoding fronthaul rates, per-AP fronthaul capacity constraint, and computational complexity
  counts for hybrid, centralized, and distributed ZF precoding.

## Source correspondence

* `Final_Submission.tex`, lines 298–308: channel model
  $\mathbf{g}_{mk} = \beta_{mk}^{1/2}\mathbf{h}_{mk}$ and MMSE variance $\gamma_{mk}$.
* `Final_Submission.tex`, Section II-A, lines 313–342, Equation (1) and
  Equation (2): hybrid precoded transmitted signal $\mathbf{s}_m$ and
  received signal $r_k^{\mathrm{c}}, r_k^{\mathrm{d}}$.
* `Final_Submission.tex`, Section II-A, lines 346–364, Equation (3): collective
  channel matrix $\widehat{\mathbf{G}}^{\mathrm{c}}$, selection matrix $\mathbf{E}_m$, centralized
  ZF precoder $\mathbf{w}_{mk}^{\mathrm{c}}$, and local ZF precoder $\mathbf{w}_{mk}^{\mathrm{d}}$.
* `Final_Submission.tex`, Section II-B, lines 368–413, Equations (4)–(7):
  centralized and distributed SINR, spectral efficiency, and fronthaul constraint.
* `Final_Submission.tex`, Table I, lines 581–599: computational complexity
  and precoding fronthaul usage across hybrid, centralized, and distributed schemes.
-/

public section

namespace Papers.arxiv_2510_12406

open Finset Matrix

/-! ### Channel Vectors, Hermitian Inner Product, and MMSE Channel Estimation -/

/-- Channel vector $\mathbf{g}_{mk} = \beta_{mk}^{1/2}\mathbf{h}_{mk} \in \mathbb{C}^L$ combining
large-scale fading $\beta_{mk}$ and small-scale fading $\mathbf{h}_{mk}$. -/
noncomputable def channelVec {L : ℕ} (β : ℝ) (h : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ (Real.sqrt β : ℂ) * h l

theorem channelVec_def {L : ℕ} (β : ℝ) (h : Fin L → ℂ) :
    channelVec β h = fun l ↦ (Real.sqrt β : ℂ) * h l := by rfl

@[simp, grind =]
theorem channelVec_apply {L : ℕ} (β : ℝ) (h : Fin L → ℂ) (l : Fin L) :
    channelVec β h l = (Real.sqrt β : ℂ) * h l := by rfl

@[simp, grind =]
theorem channelVec_zero_left {L : ℕ} (h : Fin L → ℂ) :
    channelVec 0 h = 0 := by
  ext l
  simp [channelVec]

@[simp, grind =]
theorem channelVec_zero_right {L : ℕ} (β : ℝ) :
    channelVec (L := L) β 0 = 0 := by
  ext l
  simp [channelVec]

@[simp, grind =]
theorem channelVec_one_left {L : ℕ} (h : Fin L → ℂ) :
    channelVec 1 h = h := by
  ext l
  simp [channelVec]

/-- Hermitian inner product $\mathbf{u}^H \mathbf{v} = \sum_{l=1}^L \overline{u_l} v_l$ on
$\mathbb{C}^L$. -/
def hermInner {L : ℕ} (u v : Fin L → ℂ) : ℂ :=
  ∑ l : Fin L, star (u l) * v l

theorem hermInner_def {L : ℕ} (u v : Fin L → ℂ) :
    hermInner u v = ∑ l : Fin L, star (u l) * v l := by rfl

@[simp, grind =]
theorem hermInner_zero_left {L : ℕ} (v : Fin L → ℂ) :
    hermInner 0 v = 0 := by
  simp [hermInner]

@[simp, grind =]
theorem hermInner_zero_right {L : ℕ} (u : Fin L → ℂ) :
    hermInner u 0 = 0 := by
  simp [hermInner]

theorem hermInner_add_right {L : ℕ} (u v w : Fin L → ℂ) :
    hermInner u (v + w) = hermInner u v + hermInner u w := by
  simp only [hermInner, Pi.add_apply, mul_add, sum_add_distrib]

theorem hermInner_add_left {L : ℕ} (u v w : Fin L → ℂ) :
    hermInner (u + v) w = hermInner u w + hermInner v w := by
  simp only [hermInner, Pi.add_apply, star_add, add_mul, sum_add_distrib]

theorem hermInner_smul_right {L : ℕ} (c : ℂ) (u v : Fin L → ℂ) :
    hermInner u (fun l ↦ c * v l) = c * hermInner u v := by
  simp only [hermInner, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  ring

theorem hermInner_smul_left {L : ℕ} (c : ℂ) (u v : Fin L → ℂ) :
    hermInner (fun l ↦ c * u l) v = star c * hermInner u v := by
  simp only [hermInner, star_mul', mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  ring

theorem star_hermInner {L : ℕ} (u v : Fin L → ℂ) :
    star (hermInner u v) = hermInner v u := by
  simp only [hermInner, star_sum, star_mul', star_star]
  refine sum_congr rfl fun l _ ↦ ?_
  ring

theorem hermInner_sum_right {L : ℕ} {ι : Type*} (s : Finset ι) (u : Fin L → ℂ)
    (f : ι → Fin L → ℂ) :
    hermInner u (fun l ↦ ∑ i ∈ s, f i l) = ∑ i ∈ s, hermInner u (f i) := by
  simp only [hermInner, mul_sum]
  rw [sum_comm]

theorem hermInner_sum_left {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin L → ℂ)
    (v : Fin L → ℂ) :
    hermInner (fun l ↦ ∑ i ∈ s, f i l) v = ∑ i ∈ s, hermInner (f i) v := by
  simp only [hermInner, star_sum, sum_mul]
  rw [sum_comm]

/-- Squared Euclidean norm $\|\mathbf{u}\|^2 = \sum_{l=1}^L \|u_l\|^2$ on $\mathbb{C}^L$. -/
noncomputable def vecNormSq {L : ℕ} (u : Fin L → ℂ) : ℝ :=
  ∑ l : Fin L, ‖u l‖ ^ 2

theorem vecNormSq_def {L : ℕ} (u : Fin L → ℂ) :
    vecNormSq u = ∑ l : Fin L, ‖u l‖ ^ 2 := by rfl

@[simp, grind =]
theorem vecNormSq_zero {L : ℕ} :
    vecNormSq (0 : Fin L → ℂ) = 0 := by
  simp [vecNormSq]

theorem vecNormSq_nonneg {L : ℕ} (u : Fin L → ℂ) :
    0 ≤ vecNormSq u :=
  sum_nonneg fun l _ ↦ sq_nonneg ‖u l‖

theorem vecNormSq_eq_zero_iff {L : ℕ} (u : Fin L → ℂ) :
    vecNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hEach : ∀ l ∈ (univ : Finset (Fin L)), ‖u l‖ ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg ‖u l‖)).mp h
    ext l
    have hl := sq_eq_zero_iff.mp (hEach l (mem_univ l))
    exact norm_eq_zero.mp hl
  · rintro rfl
    exact vecNormSq_zero

theorem vecNormSq_pos_iff {L : ℕ} (u : Fin L → ℂ) :
    0 < vecNormSq u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (vecNormSq_nonneg u), ne_comm, Ne, vecNormSq_eq_zero_iff]

theorem hermInner_self_eq_vecNormSq {L : ℕ} (u : Fin L → ℂ) :
    hermInner u u = (vecNormSq u : ℂ) := by
  simp only [hermInner, vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem vecNormSq_smul {L : ℕ} (c : ℂ) (u : Fin L → ℂ) :
    vecNormSq (fun l ↦ c * u l) = ‖c‖ ^ 2 * vecNormSq u := by
  simp only [vecNormSq, norm_mul, mul_pow, mul_sum]

theorem vecNormSq_channelVec {L : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : Fin L → ℂ) :
    vecNormSq (channelVec β h) = β * vecNormSq h := by
  rw [channelVec_def, vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg β),
    Real.sq_sqrt hβ]

/-- Uplink MMSE channel estimation variance
$\gamma_{mk} = \frac{\tau_{\mathrm{u}}\rho_{\mathrm{u}}\beta_{mk}^2}
{\tau_{\mathrm{u}}\rho_{\mathrm{u}}\beta_{mk} + 1}$. -/
noncomputable def mmseVar (τu ρu β : ℝ) : ℝ :=
  (τu * ρu * β ^ 2) / (τu * ρu * β + 1)

theorem mmseVar_def (τu ρu β : ℝ) :
    mmseVar τu ρu β = (τu * ρu * β ^ 2) / (τu * ρu * β + 1) := by rfl

/-- Uplink MMSE channel estimation error variance $\beta_{mk} - \gamma_{mk}$. -/
noncomputable def mmseErrorVar (τu ρu β : ℝ) : ℝ :=
  β - mmseVar τu ρu β

theorem mmseErrorVar_def (τu ρu β : ℝ) :
    mmseErrorVar τu ρu β = β - mmseVar τu ρu β := by rfl

@[simp, grind =]
theorem mmseVar_zero_right (τu ρu : ℝ) :
    mmseVar τu ρu 0 = 0 := by
  simp [mmseVar]

@[simp, grind =]
theorem mmseErrorVar_zero_right (τu ρu : ℝ) :
    mmseErrorVar τu ρu 0 = 0 := by
  simp [mmseErrorVar]

@[simp, grind =]
theorem mmseVar_zero_pilot (ρu β : ℝ) :
    mmseVar 0 ρu β = 0 := by
  simp [mmseVar]

@[simp, grind =]
theorem mmseVar_zero_power (τu β : ℝ) :
    mmseVar τu 0 β = 0 := by
  simp [mmseVar]

@[simp, grind =]
theorem mmseVar_add_mmseErrorVar (τu ρu β : ℝ) :
    mmseVar τu ρu β + mmseErrorVar τu ρu β = β := by
  unfold mmseErrorVar
  ring

theorem mmseVar_nonneg {τu ρu β : ℝ} (hτ : 0 ≤ τu) (hρ : 0 ≤ ρu) (hβ : 0 ≤ β) :
    0 ≤ mmseVar τu ρu β := by
  unfold mmseVar
  positivity

theorem mmseVar_pos {τu ρu β : ℝ} (hτ : 0 < τu) (hρ : 0 < ρu) (hβ : 0 < β) :
    0 < mmseVar τu ρu β := by
  unfold mmseVar
  positivity

theorem mmseErrorVar_eq {τu ρu β : ℝ} (hDenom : τu * ρu * β + 1 ≠ 0) :
    mmseErrorVar τu ρu β = β / (τu * ρu * β + 1) := by
  rw [mmseErrorVar_def, mmseVar_def, sub_eq_iff_eq_add, ← add_div]
  have hNum : β + τu * ρu * β ^ 2 = β * (τu * ρu * β + 1) := by ring
  rw [hNum, mul_div_cancel_right₀ β hDenom]

theorem mmseErrorVar_nonneg {τu ρu β : ℝ} (hτ : 0 ≤ τu) (hρ : 0 ≤ ρu) (hβ : 0 ≤ β) :
    0 ≤ mmseErrorVar τu ρu β := by
  have hDenom : 0 < τu * ρu * β + 1 := by positivity
  rw [mmseErrorVar_eq (ne_of_gt hDenom)]
  exact div_nonneg hβ (le_of_lt hDenom)

theorem mmseErrorVar_pos {τu ρu β : ℝ} (hτ : 0 ≤ τu) (hρ : 0 ≤ ρu) (hβ : 0 < β) :
    0 < mmseErrorVar τu ρu β := by
  have hDenom : 0 < τu * ρu * β + 1 := by positivity
  rw [mmseErrorVar_eq (ne_of_gt hDenom)]
  exact div_pos hβ hDenom

theorem mmseVar_le_self {τu ρu β : ℝ} (hτ : 0 ≤ τu) (hρ : 0 ≤ ρu) (hβ : 0 ≤ β) :
    mmseVar τu ρu β ≤ β := by
  linarith [mmseErrorVar_nonneg hτ hρ hβ, mmseVar_add_mmseErrorVar τu ρu β]

theorem mmseVar_lt_self {τu ρu β : ℝ} (hτ : 0 ≤ τu) (hρ : 0 ≤ ρu) (hβ : 0 < β) :
    mmseVar τu ρu β < β := by
  linarith [mmseErrorVar_pos hτ hρ hβ, mmseVar_add_mmseErrorVar τu ρu β]

/-- The MMSE estimation variance $\gamma_{mk}$ is monotonically nondecreasing in the large-scale
fading coefficient $\beta_{mk} \ge 0$. -/
theorem mmseVar_mono_beta {τu ρu β₁ β₂ : ℝ} (hτ : 0 ≤ τu) (hρ : 0 ≤ ρu)
    (hβ₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂) :
    mmseVar τu ρu β₁ ≤ mmseVar τu ρu β₂ := by
  unfold mmseVar
  have hβ₂ : 0 ≤ β₂ := le_trans hβ₁ h₁₂
  have hd₁ : 0 < τu * ρu * β₁ + 1 := by positivity
  have hd₂ : 0 < τu * ρu * β₂ + 1 := by positivity
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hDiff : 0 ≤ (β₂ - β₁) * (τu * ρu) * (τu * ρu * β₁ * β₂ + β₁ + β₂) := by
    have hsub : 0 ≤ β₂ - β₁ := sub_nonneg.mpr h₁₂
    positivity
  linarith

/-! ### Hybrid Centralized-Distributed Downlink Signal and Interference Decomposition -/

/-- Downlink precoded signal vector $\mathbf{s}_m \in \mathbb{C}^L$ transmitted by AP $m$,
combining centralized precoding over $\mathcal{K}_{\mathrm{c}}$ and distributed precoding over
$\mathcal{K}_{\mathrm{d}}$. -/
noncomputable def transmittedSignal {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (ηc ηd : Fin M → Fin K → ℝ) (wc wd : Fin M → Fin K → Fin L → ℂ)
    (x : Fin K → ℂ) (m : Fin M) : Fin L → ℂ :=
  fun l ↦
    (∑ k ∈ Kc, (Real.sqrt (ηc m k) : ℂ) * wc m k l * x k) +
    (∑ k ∈ Kd, (Real.sqrt (ηd m k) : ℂ) * wd m k l * x k)

theorem transmittedSignal_def {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (ηc ηd : Fin M → Fin K → ℝ) (wc wd : Fin M → Fin K → Fin L → ℂ)
    (x : Fin K → ℂ) (m : Fin M) :
    transmittedSignal Kc Kd ηc ηd wc wd x m =
      fun l ↦
        (∑ k ∈ Kc, (Real.sqrt (ηc m k) : ℂ) * wc m k l * x k) +
        (∑ k ∈ Kd, (Real.sqrt (ηd m k) : ℂ) * wd m k l * x k) := by rfl

@[simp, grind =]
theorem transmittedSignal_apply {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (ηc ηd : Fin M → Fin K → ℝ) (wc wd : Fin M → Fin K → Fin L → ℂ)
    (x : Fin K → ℂ) (m : Fin M) (l : Fin L) :
    transmittedSignal Kc Kd ηc ηd wc wd x m l =
      (∑ k ∈ Kc, (Real.sqrt (ηc m k) : ℂ) * wc m k l * x k) +
      (∑ k ∈ Kd, (Real.sqrt (ηd m k) : ℂ) * wd m k l * x k) := by rfl

/-- Specialization of `transmittedSignal` under the centralized power allocation convention
$\eta_{mk}^{\mathrm{c}} = \eta_k^{\mathrm{c}}$ for all $m \in \mathcal{M}$ and
$k \in \mathcal{K}_{\mathrm{c}}$. -/
noncomputable def transmittedSignalCentralized {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (ηc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ) (wc wd : Fin M → Fin K → Fin L → ℂ)
    (x : Fin K → ℂ) (m : Fin M) : Fin L → ℂ :=
  transmittedSignal Kc Kd (fun _ k ↦ ηc k) ηd wc wd x m

theorem transmittedSignalCentralized_def {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (ηc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ) (wc wd : Fin M → Fin K → Fin L → ℂ)
    (x : Fin K → ℂ) (m : Fin M) :
    transmittedSignalCentralized Kc Kd ηc ηd wc wd x m =
      transmittedSignal Kc Kd (fun _ k ↦ ηc k) ηd wc wd x m := by rfl

@[simp, grind =]
theorem transmittedSignalCentralized_eq_transmittedSignal {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (ηc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ) (wc wd : Fin M → Fin K → Fin L → ℂ)
    (x : Fin K → ℂ) (m : Fin M) :
    transmittedSignalCentralized Kc Kd ηc ηd wc wd x m =
      transmittedSignal Kc Kd (fun _ k ↦ ηc k) ηd wc wd x m := by rfl

/-- Physical downlink signal $r_k = \sum_{m \in \mathcal{M}} \mathbf{g}_{mk}^H \mathbf{s}_m + n_k$
received by user $k$. -/
noncomputable def receivedSignal {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηc ηd : Fin M → Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (x n : Fin K → ℂ) (k : Fin K) : ℂ :=
  (∑ m : Fin M, hermInner (g m k) (transmittedSignal Kc Kd ηc ηd wc wd x m)) + n k

theorem receivedSignal_def {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηc ηd : Fin M → Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (x n : Fin K → ℂ) (k : Fin K) :
    receivedSignal Kc Kd g ηc ηd wc wd x n k =
      (∑ m : Fin M, hermInner (g m k) (transmittedSignal Kc Kd ηc ηd wc wd x m)) + n k := by rfl

/-- Desired downlink signal component
$\sum_{m \in \mathcal{M}} \sqrt{\eta_{mk}^{\mathrm{s}}} \mathbf{g}_{mk}^H
\mathbf{w}_{mk}^{\mathrm{s}} x_k$ for user $k$. -/
noncomputable def desiredSignalTerm {M K L : ℕ} (g : Fin M → Fin K → Fin L → ℂ)
    (η : Fin M → Fin K → ℝ) (w : Fin M → Fin K → Fin L → ℂ) (x : Fin K → ℂ) (k : Fin K) : ℂ :=
  ∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * hermInner (g m k) (w m k) * x k

theorem desiredSignalTerm_def {M K L : ℕ} (g : Fin M → Fin K → Fin L → ℂ)
    (η : Fin M → Fin K → ℝ) (w : Fin M → Fin K → Fin L → ℂ) (x : Fin K → ℂ) (k : Fin K) :
    desiredSignalTerm g η w x k =
      ∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * hermInner (g m k) (w m k) * x k := by rfl

/-- Inter-user interference component from centralized-group users $k' \in \mathcal{K}_{\mathrm{c}}$
with $k' \neq k$. -/
noncomputable def centralizedInterferenceTerm {M K L : ℕ} (Kc : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηc : Fin M → Fin K → ℝ)
    (wc : Fin M → Fin K → Fin L → ℂ) (x : Fin K → ℂ) (k : Fin K) : ℂ :=
  ∑ m : Fin M, ∑ k' ∈ Kc.erase k,
    (Real.sqrt (ηc m k') : ℂ) * hermInner (g m k) (wc m k') * x k'

theorem centralizedInterferenceTerm_def {M K L : ℕ} (Kc : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηc : Fin M → Fin K → ℝ)
    (wc : Fin M → Fin K → Fin L → ℂ) (x : Fin K → ℂ) (k : Fin K) :
    centralizedInterferenceTerm Kc g ηc wc x k =
      ∑ m : Fin M, ∑ k' ∈ Kc.erase k,
        (Real.sqrt (ηc m k') : ℂ) * hermInner (g m k) (wc m k') * x k' := by rfl

/-- Inter-user interference component from distributed-group users $k' \in \mathcal{K}_{\mathrm{d}}$
with $k' \neq k$. -/
noncomputable def distributedInterferenceTerm {M K L : ℕ} (Kd : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηd : Fin M → Fin K → ℝ)
    (wd : Fin M → Fin K → Fin L → ℂ) (x : Fin K → ℂ) (k : Fin K) : ℂ :=
  ∑ m : Fin M, ∑ k' ∈ Kd.erase k,
    (Real.sqrt (ηd m k') : ℂ) * hermInner (g m k) (wd m k') * x k'

theorem distributedInterferenceTerm_def {M K L : ℕ} (Kd : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηd : Fin M → Fin K → ℝ)
    (wd : Fin M → Fin K → Fin L → ℂ) (x : Fin K → ℂ) (k : Fin K) :
    distributedInterferenceTerm Kd g ηd wd x k =
      ∑ m : Fin M, ∑ k' ∈ Kd.erase k,
        (Real.sqrt (ηd m k') : ℂ) * hermInner (g m k) (wd m k') * x k' := by rfl

/-- Decomposed downlink received signal $r_k^{\mathrm{c}}$ for a centralized-group user
$k \in \mathcal{K}_{\mathrm{c}}$. -/
noncomputable def receivedSignalCentralizedDecomp {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηc ηd : Fin M → Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (x n : Fin K → ℂ) (k : Fin K) : ℂ :=
  desiredSignalTerm g ηc wc x k +
    centralizedInterferenceTerm Kc g ηc wc x k +
    distributedInterferenceTerm Kd g ηd wd x k + n k

theorem receivedSignalCentralizedDecomp_def {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηc ηd : Fin M → Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (x n : Fin K → ℂ) (k : Fin K) :
    receivedSignalCentralizedDecomp Kc Kd g ηc ηd wc wd x n k =
      desiredSignalTerm g ηc wc x k +
        centralizedInterferenceTerm Kc g ηc wc x k +
        distributedInterferenceTerm Kd g ηd wd x k + n k := by rfl

/-- Decomposed downlink received signal $r_k^{\mathrm{d}}$ for a distributed-group user
$k \in \mathcal{K}_{\mathrm{d}}$. -/
noncomputable def receivedSignalDistributedDecomp {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηc ηd : Fin M → Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (x n : Fin K → ℂ) (k : Fin K) : ℂ :=
  desiredSignalTerm g ηd wd x k +
    centralizedInterferenceTerm Kc g ηc wc x k +
    distributedInterferenceTerm Kd g ηd wd x k + n k

theorem receivedSignalDistributedDecomp_def {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηc ηd : Fin M → Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (x n : Fin K → ℂ) (k : Fin K) :
    receivedSignalDistributedDecomp Kc Kd g ηc ηd wc wd x n k =
      desiredSignalTerm g ηd wd x k +
        centralizedInterferenceTerm Kc g ηc wc x k +
        distributedInterferenceTerm Kd g ηd wd x k + n k := by rfl

private theorem hermInner_transmittedSignal_eq {M K L : ℕ} (Kc Kd : Finset (Fin K))
    (g : Fin M → Fin K → Fin L → ℂ) (ηc ηd : Fin M → Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (x : Fin K → ℂ) (m : Fin M) (k : Fin K) :
    hermInner (g m k) (transmittedSignal Kc Kd ηc ηd wc wd x m) =
      (∑ k' ∈ Kc, (Real.sqrt (ηc m k') : ℂ) * hermInner (g m k) (wc m k') * x k') +
      (∑ k' ∈ Kd, (Real.sqrt (ηd m k') : ℂ) * hermInner (g m k) (wd m k') * x k') := by
  have hSplit :
      transmittedSignal Kc Kd ηc ηd wc wd x m =
        (fun l ↦ ∑ k' ∈ Kc, (Real.sqrt (ηc m k') : ℂ) * wc m k' l * x k') +
        (fun l ↦ ∑ k' ∈ Kd, (Real.sqrt (ηd m k') : ℂ) * wd m k' l * x k') := by rfl
  rw [hSplit, hermInner_add_right, hermInner_sum_right, hermInner_sum_right]
  congr 1
  · refine sum_congr rfl fun k' _ ↦ ?_
    have hTerm :
        (fun l ↦ (Real.sqrt (ηc m k') : ℂ) * wc m k' l * x k') =
          fun l ↦ ((Real.sqrt (ηc m k') : ℂ) * x k') * wc m k' l := by ext l; ring
    rw [hTerm, hermInner_smul_right]; ring
  · refine sum_congr rfl fun k' _ ↦ ?_
    have hTerm :
        (fun l ↦ (Real.sqrt (ηd m k') : ℂ) * wd m k' l * x k') =
          fun l ↦ ((Real.sqrt (ηd m k') : ℂ) * x k') * wd m k' l := by ext l; ring
    rw [hTerm, hermInner_smul_right]; ring

/-- For a centralized-group user $k \in \mathcal{K}_{\mathrm{c}}$ under disjoint user groups
$\mathcal{K}_{\mathrm{c}} \cap \mathcal{K}_{\mathrm{d}} = \emptyset$, the physical received
signal equals the sum of the centralized desired signal, centralized intra-group interference,
distributed inter-group interference, and thermal noise. -/
theorem receivedSignal_eq_centralizedDecomp {M K L : ℕ}
    {Kc Kd : Finset (Fin K)} (hDisj : Disjoint Kc Kd) (g : Fin M → Fin K → Fin L → ℂ)
    (ηc ηd : Fin M → Fin K → ℝ) (wc wd : Fin M → Fin K → Fin L → ℂ)
    (x n : Fin K → ℂ) {k : Fin K} (hk : k ∈ Kc) :
    receivedSignal Kc Kd g ηc ηd wc wd x n k =
      receivedSignalCentralizedDecomp Kc Kd g ηc ηd wc wd x n k := by
  have hkNotKd : k ∉ Kd := Finset.disjoint_left.mp hDisj hk
  unfold receivedSignal receivedSignalCentralizedDecomp desiredSignalTerm
    centralizedInterferenceTerm distributedInterferenceTerm
  congr 1
  simp_rw [hermInner_transmittedSignal_eq, sum_add_distrib]
  have hKcSplit :
      (∑ m : Fin M, ∑ k' ∈ Kc, (Real.sqrt (ηc m k') : ℂ) * hermInner (g m k) (wc m k') * x k') =
        (∑ m : Fin M, (Real.sqrt (ηc m k) : ℂ) * hermInner (g m k) (wc m k) * x k) +
        (∑ m : Fin M,
          ∑ k' ∈ Kc.erase k, (Real.sqrt (ηc m k') : ℂ) * hermInner (g m k) (wc m k') * x k') := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← add_sum_erase Kc _ hk]
  have hKdErase :
      (∑ m : Fin M, ∑ k' ∈ Kd, (Real.sqrt (ηd m k') : ℂ) * hermInner (g m k) (wd m k') * x k') =
        ∑ m : Fin M,
          ∑ k' ∈ Kd.erase k, (Real.sqrt (ηd m k') : ℂ) * hermInner (g m k) (wd m k') * x k' := by
    refine sum_congr rfl fun m _ ↦ ?_
    rw [erase_eq_of_notMem hkNotKd]
  rw [hKcSplit, hKdErase]

/-- For a distributed-group user $k \in \mathcal{K}_{\mathrm{d}}$ under disjoint user groups
$\mathcal{K}_{\mathrm{c}} \cap \mathcal{K}_{\mathrm{d}} = \emptyset$, the physical received
signal equals the sum of the distributed desired signal, centralized inter-group interference,
distributed intra-group interference, and thermal noise. -/
theorem receivedSignal_eq_distributedDecomp {M K L : ℕ}
    {Kc Kd : Finset (Fin K)} (hDisj : Disjoint Kc Kd) (g : Fin M → Fin K → Fin L → ℂ)
    (ηc ηd : Fin M → Fin K → ℝ) (wc wd : Fin M → Fin K → Fin L → ℂ)
    (x n : Fin K → ℂ) {k : Fin K} (hk : k ∈ Kd) :
    receivedSignal Kc Kd g ηc ηd wc wd x n k =
      receivedSignalDistributedDecomp Kc Kd g ηc ηd wc wd x n k := by
  have hkNotKc : k ∉ Kc := Finset.disjoint_right.mp hDisj hk
  unfold receivedSignal receivedSignalDistributedDecomp desiredSignalTerm
    centralizedInterferenceTerm distributedInterferenceTerm
  congr 1
  simp_rw [hermInner_transmittedSignal_eq, sum_add_distrib]
  have hKdSplit :
      (∑ m : Fin M, ∑ k' ∈ Kd, (Real.sqrt (ηd m k') : ℂ) * hermInner (g m k) (wd m k') * x k') =
        (∑ m : Fin M, (Real.sqrt (ηd m k) : ℂ) * hermInner (g m k) (wd m k) * x k) +
        (∑ m : Fin M,
          ∑ k' ∈ Kd.erase k, (Real.sqrt (ηd m k') : ℂ) * hermInner (g m k) (wd m k') * x k') := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← add_sum_erase Kd _ hk]
  have hKcErase :
      (∑ m : Fin M, ∑ k' ∈ Kc, (Real.sqrt (ηc m k') : ℂ) * hermInner (g m k) (wc m k') * x k') =
        ∑ m : Fin M,
          ∑ k' ∈ Kc.erase k, (Real.sqrt (ηc m k') : ℂ) * hermInner (g m k) (wc m k') * x k' := by
    refine sum_congr rfl fun m _ ↦ ?_
    rw [erase_eq_of_notMem hkNotKc]
  rw [hKdSplit, hKcErase]
  ring

/-! ### Collective Channel Matrix, AP Selection Matrix, and Zero-Forcing Precoding -/

/-- Collective channel estimation matrix
$\widehat{\mathbf{G}}^{\mathrm{c}} =
[(\widehat{\mathbf{G}}_1^{\mathrm{c}})^H, \dots, (\widehat{\mathbf{G}}_M^{\mathrm{c}})^H]^H
\in \mathbb{C}^{(M \times L) \times I}$ for all APs and centralized-group users. -/
def collectiveChannelMatrix {M L : ℕ} {I : Type*}
    (Gc : Fin M → Matrix (Fin L) I ℂ) : Matrix (Fin M × Fin L) I ℂ :=
  fun p i ↦ Gc p.1 p.2 i

theorem collectiveChannelMatrix_def {M L : ℕ} {I : Type*}
    (Gc : Fin M → Matrix (Fin L) I ℂ) :
    collectiveChannelMatrix Gc = fun p i ↦ Gc p.1 p.2 i := by rfl

@[simp, grind =]
theorem collectiveChannelMatrix_apply {M L : ℕ} {I : Type*}
    (Gc : Fin M → Matrix (Fin L) I ℂ) (p : Fin M × Fin L) (i : I) :
    collectiveChannelMatrix Gc p i = Gc p.1 p.2 i := by rfl

/-- AP antenna selection matrix $\mathbf{E}_m \in \mathbb{C}^{L \times (M \times L)}$ that extracts
the $L$ rows corresponding to AP $m$ from an $(M \times L)$-row collective matrix. -/
def apSelectionMatrix {M L : ℕ} (m : Fin M) : Matrix (Fin L) (Fin M × Fin L) ℂ :=
  fun (l : Fin L) (p : Fin M × Fin L) ↦ if p.1 = m ∧ p.2 = l then 1 else 0

theorem apSelectionMatrix_def {M L : ℕ} (m : Fin M) :
    apSelectionMatrix m =
      fun (l : Fin L) (p : Fin M × Fin L) ↦ if p.1 = m ∧ p.2 = l then 1 else 0 := by rfl

@[simp, grind =]
theorem apSelectionMatrix_apply {M L : ℕ} (m : Fin M) (l : Fin L) (p : Fin M × Fin L) :
    apSelectionMatrix m l p = if p.1 = m ∧ p.2 = l then 1 else 0 := by rfl

/-- Standard basis column vector $\mathbf{e}_i$ (or $\boldsymbol{\pi}_j$) with $1$ at index $i$
and $0$ elsewhere. -/
def basisCol {I : Type*} [DecidableEq I] (i : I) : I → ℂ :=
  Pi.single i 1

theorem basisCol_def {I : Type*} [DecidableEq I] (i : I) :
    basisCol i = Pi.single i 1 := by rfl

@[simp, grind =]
theorem basisCol_apply {I : Type*} [DecidableEq I] (i i' : I) :
    basisCol i i' = if i' = i then 1 else 0 := by
  simp [basisCol, Pi.single_apply]

@[simp, grind =]
theorem mulVec_basisCol {R I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix R I ℂ) (i : I) (r : R) :
    A.mulVec (basisCol i) r = A r i := by
  simp [mulVec, dotProduct, basisCol, Pi.single_apply]

/-- Multiplying the collective channel matrix $\widehat{\mathbf{G}}^{\mathrm{c}}$ on the left by
the selection matrix $\mathbf{E}_m$ recovers AP $m$'s channel matrix
$\widehat{\mathbf{G}}_m^{\mathrm{c}}$. -/
@[simp, grind =]
theorem apSelectionMatrix_mul_collectiveChannelMatrix {M L : ℕ} {I : Type*}
    (Gc : Fin M → Matrix (Fin L) I ℂ) (m : Fin M) :
    apSelectionMatrix m * collectiveChannelMatrix Gc = Gc m := by
  ext l i
  simp only [Matrix.mul_apply, apSelectionMatrix_apply, collectiveChannelMatrix_apply]
  rw [Fintype.sum_prod_type]
  simp [ite_and]

/-- Extracting the $i$-th column via $\mathbf{E}_m \widehat{\mathbf{G}}^{\mathrm{c}} \mathbf{e}_i$
yields the channel estimate vector $\hat{\mathbf{g}}_{mi}$ between AP $m$ and user $i$. -/
theorem apSelectionMatrix_mulVec_collectiveChannelMatrix_basisCol {M L : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (Gc : Fin M → Matrix (Fin L) I ℂ) (m : Fin M) (i : I)
    (l : Fin L) :
    ((apSelectionMatrix m * collectiveChannelMatrix Gc).mulVec (basisCol i)) l = Gc m l i := by
  rw [apSelectionMatrix_mul_collectiveChannelMatrix, mulVec_basisCol]

/-- Block orthogonality of the AP selection matrices:
$\mathbf{E}_m \mathbf{E}_{m'}^H = \delta_{m,m'} \mathbf{I}_L$. -/
theorem apSelectionMatrix_mul_conjTranspose {M L : ℕ} (m m' : Fin M) :
    apSelectionMatrix (M := M) (L := L) m * (apSelectionMatrix (M := M) (L := L) m')ᴴ =
      if m = m' then 1 else 0 := by
  ext l l'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, apSelectionMatrix_apply,
    apply_ite star, star_one, star_zero]
  rw [Fintype.sum_prod_type]
  by_cases hm : m = m'
  · subst hm
    simp only [↓reduceIte, Matrix.one_apply]
    by_cases hl : l = l'
    · subst hl; simp [ite_and]
    · have hZero : ∀ x : Fin M, ∀ y : Fin L,
          (if x = m ∧ y = l then (1 : ℂ) else 0) * (if x = m ∧ y = l' then 1 else 0) = 0 := by
        intro x y
        split_ifs with h1 h2
        · exfalso; exact hl (h1.2.symm.trans h2.2)
        all_goals ring
      simp [hZero, hl]
  · simp only [hm, ↓reduceIte, Matrix.zero_apply]
    have hZero : ∀ x : Fin M, ∀ y : Fin L,
        (if x = m ∧ y = l then (1 : ℂ) else 0) * (if x = m' ∧ y = l' then 1 else 0) = 0 := by
      intro x y
      split_ifs with h1 h2
      · exfalso; exact hm (h1.1.symm.trans h2.1)
      all_goals ring
    simp [hZero]

@[simp, grind =]
theorem apSelectionMatrix_mul_conjTranspose_self {M L : ℕ} (m : Fin M) :
    apSelectionMatrix (M := M) (L := L) m * (apSelectionMatrix (M := M) (L := L) m)ᴴ = 1 := by
  rw [apSelectionMatrix_mul_conjTranspose]; simp

/-- Resolution of the identity on $\mathbb{C}^{M \times L}$ by the AP selection matrices:
$\sum_{m \in \mathcal{M}} \mathbf{E}_m^H \mathbf{E}_m = \mathbf{I}_{ML}$. -/
theorem sum_conjTranspose_mul_apSelectionMatrix {M L : ℕ} :
    ∑ m : Fin M,
      (apSelectionMatrix (M := M) (L := L) m)ᴴ * apSelectionMatrix (M := M) (L := L) m = 1 := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    apSelectionMatrix_apply, apply_ite star, star_one, star_zero, Matrix.one_apply]
  rw [sum_comm]
  simp only [ite_and]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hZero : ∀ l : Fin L, ∀ m : Fin M,
        (if p.1 = m then if p.2 = l then (1 : ℂ) else 0 else 0) *
          (if q.1 = m then if q.2 = l then 1 else 0 else 0) = 0 := by
      intro l m
      split_ifs with h1 h2 h3 h4
      · exfalso; exact hpq (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
      all_goals ring
    simp [hZero, hpq]

/-- The collective Gram matrix $(\widehat{\mathbf{G}}^{\mathrm{c}})^H
\widehat{\mathbf{G}}^{\mathrm{c}}$ decomposes as the sum of the per-AP Gram matrices
$\sum_{m \in \mathcal{M}} (\widehat{\mathbf{G}}_m^{\mathrm{c}})^H
\widehat{\mathbf{G}}_m^{\mathrm{c}}$. -/
theorem collectiveChannelMatrix_gram_eq_sum {M L : ℕ} {I : Type*}
    (Gc : Fin M → Matrix (Fin L) I ℂ) :
    (collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc =
      ∑ m : Fin M, (Gc m)ᴴ * Gc m := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, collectiveChannelMatrix_apply,
    Matrix.sum_apply]
  rw [Fintype.sum_prod_type]

/-- Centralized zero-forcing precoding matrix
$\mathbf{W}_m^{\mathrm{c}} = \mathbf{E}_m \widehat{\mathbf{G}}^{\mathrm{c}}
((\widehat{\mathbf{G}}^{\mathrm{c}})^H \widehat{\mathbf{G}}^{\mathrm{c}})^{-1}
\in \mathbb{C}^{L \times I}$ at AP $m$. -/
noncomputable def centralizedZFMatrix {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ) (m : Fin M) : Matrix (Fin L) I ℂ :=
  apSelectionMatrix m * collectiveChannelMatrix Gc *
    ((collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc)⁻¹

theorem centralizedZFMatrix_def {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ) (m : Fin M) :
    centralizedZFMatrix Gc m =
      apSelectionMatrix m * collectiveChannelMatrix Gc *
        ((collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc)⁻¹ := by rfl

theorem centralizedZFMatrix_eq_Gc_mul_inv {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ) (m : Fin M) :
    centralizedZFMatrix Gc m =
      Gc m * ((collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc)⁻¹ := by
  rw [centralizedZFMatrix_def, apSelectionMatrix_mul_collectiveChannelMatrix]

/-- Centralized zero-forcing precoding vector
$\mathbf{w}_{mi}^{\mathrm{c}} = \mathbf{E}_m \widehat{\mathbf{G}}^{\mathrm{c}}
((\widehat{\mathbf{G}}^{\mathrm{c}})^H \widehat{\mathbf{G}}^{\mathrm{c}})^{-1} \mathbf{e}_i
\in \mathbb{C}^L$ constructed at AP $m$ for centralized user $i$. -/
noncomputable def centralizedZFVec {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ) (m : Fin M) (i : I) : Fin L → ℂ :=
  (centralizedZFMatrix Gc m).mulVec (basisCol i)

theorem centralizedZFVec_def {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ) (m : Fin M) (i : I) :
    centralizedZFVec Gc m i = (centralizedZFMatrix Gc m).mulVec (basisCol i) := by rfl

@[simp, grind =]
theorem centralizedZFVec_apply {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ) (m : Fin M) (i : I) (l : Fin L) :
    centralizedZFVec Gc m i l = centralizedZFMatrix Gc m l i := by
  rw [centralizedZFVec_def, mulVec_basisCol]

/-- When the collective Gram matrix $(\widehat{\mathbf{G}}^{\mathrm{c}})^H
\widehat{\mathbf{G}}^{\mathrm{c}}$ is invertible, the sum of per-AP inner products between the
estimated channel matrices and the centralized ZF precoding matrices equals the identity matrix:
$\sum_{m \in \mathcal{M}} (\widehat{\mathbf{G}}_m^{\mathrm{c}})^H \mathbf{W}_m^{\mathrm{c}} =
\mathbf{I}_{K_{\mathrm{c}}}$. -/
theorem centralizedZF_collective_gram {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ)
    (hInv : IsUnit ((collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc).det) :
    ∑ m : Fin M, (Gc m)ᴴ * centralizedZFMatrix Gc m = 1 := by
  simp_rw [centralizedZFMatrix_eq_Gc_mul_inv, ← Matrix.mul_assoc, ← sum_mul,
    ← collectiveChannelMatrix_gram_eq_sum]
  exact mul_nonsing_inv _ hInv

/-- Centralized zero-forcing orthogonality across all APs:
$\sum_{m \in \mathcal{M}} \hat{\mathbf{g}}_{mi}^H \mathbf{w}_{mi'}^{\mathrm{c}} = \delta_{i,i'}$. -/
theorem centralizedZF_orthogonality {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ)
    (hInv : IsUnit ((collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc).det)
    (i i' : I) :
    ∑ m : Fin M, hermInner (fun l ↦ Gc m l i) (centralizedZFVec Gc m i') =
      if i = i' then 1 else 0 := by
  have hEntry :
      (∑ m : Fin M, hermInner (fun l ↦ Gc m l i) (centralizedZFVec Gc m i')) =
        (∑ m : Fin M, (Gc m)ᴴ * centralizedZFMatrix Gc m) i i' := by
    simp only [hermInner, centralizedZFVec_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  rw [hEntry, centralizedZF_collective_gram Gc hInv, Matrix.one_apply]

/-- Unit coherent gain of centralized zero-forcing precoding for the intended user $i$:
$\sum_{m \in \mathcal{M}} \hat{\mathbf{g}}_{mi}^H \mathbf{w}_{mi}^{\mathrm{c}} = 1$. -/
theorem centralizedZF_desired_gain {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ)
    (hInv : IsUnit ((collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc).det) (i : I) :
    ∑ m : Fin M, hermInner (fun l ↦ Gc m l i) (centralizedZFVec Gc m i) = 1 := by
  rw [centralizedZF_orthogonality Gc hInv i i]; simp

/-- Centralized zero-forcing completely cancels estimated intra-group interference across all APs
for distinct centralized users $i \neq i'$:
$\sum_{m \in \mathcal{M}} \hat{\mathbf{g}}_{mi}^H \mathbf{w}_{mi'}^{\mathrm{c}} = 0$. -/
theorem centralizedZF_cancels_interference {M L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Gc : Fin M → Matrix (Fin L) I ℂ)
    (hInv : IsUnit ((collectiveChannelMatrix Gc)ᴴ * collectiveChannelMatrix Gc).det)
    {i i' : I} (hne : i ≠ i') :
    ∑ m : Fin M, hermInner (fun l ↦ Gc m l i) (centralizedZFVec Gc m i') = 0 := by
  rw [centralizedZF_orthogonality Gc hInv i i']; simp [hne]

/-- Unnormalized local zero-forcing matrix
$\widehat{\mathbf{G}}_m^{\mathrm{d}}
((\widehat{\mathbf{G}}_m^{\mathrm{d}})^H \widehat{\mathbf{G}}_m^{\mathrm{d}})^{-1}
\in \mathbb{C}^{L \times J}$ computed locally at AP $m$ for distributed-group users. -/
noncomputable def localZFRawMatrix {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) : Matrix (Fin L) J ℂ :=
  Gmd * (Gmdᴴ * Gmd)⁻¹

theorem localZFRawMatrix_def {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) :
    localZFRawMatrix Gmd = Gmd * (Gmdᴴ * Gmd)⁻¹ := by rfl

/-- Unnormalized local zero-forcing column vector
$\widehat{\mathbf{G}}_m^{\mathrm{d}}
((\widehat{\mathbf{G}}_m^{\mathrm{d}})^H \widehat{\mathbf{G}}_m^{\mathrm{d}})^{-1}
\boldsymbol{\pi}_j \in \mathbb{C}^L$ at AP $m$ for distributed user $j$. -/
noncomputable def localZFRawVec {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (j : J) : Fin L → ℂ :=
  (localZFRawMatrix Gmd).mulVec (basisCol j)

theorem localZFRawVec_def {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (j : J) :
    localZFRawVec Gmd j = (localZFRawMatrix Gmd).mulVec (basisCol j) := by rfl

@[simp, grind =]
theorem localZFRawVec_apply {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (j : J) (l : Fin L) :
    localZFRawVec Gmd j l = localZFRawMatrix Gmd l j := by
  rw [localZFRawVec_def, mulVec_basisCol]

/-- Normalized local zero-forcing precoding vector
$\mathbf{w}_{mj}^{\mathrm{d}} =
\frac{\widehat{\mathbf{G}}_m^{\mathrm{d}}
((\widehat{\mathbf{G}}_m^{\mathrm{d}})^H \widehat{\mathbf{G}}_m^{\mathrm{d}})^{-1}
\boldsymbol{\pi}_j}
{\sqrt{\mathbb{E}\{\|\widehat{\mathbf{G}}_m^{\mathrm{d}}
((\widehat{\mathbf{G}}_m^{\mathrm{d}})^H \widehat{\mathbf{G}}_m^{\mathrm{d}})^{-1}
\boldsymbol{\pi}_j\|^2\}}}$ at AP $m$ for distributed user $j$. -/
noncomputable def localZFVec {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (normSqExp : J → ℝ) (j : J) : Fin L → ℂ :=
  fun l ↦ localZFRawVec Gmd j l / (Real.sqrt (normSqExp j) : ℂ)

theorem localZFVec_def {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (normSqExp : J → ℝ) (j : J) :
    localZFVec Gmd normSqExp j =
      fun l ↦ localZFRawVec Gmd j l / (Real.sqrt (normSqExp j) : ℂ) := by rfl

@[simp, grind =]
theorem localZFVec_apply {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (normSqExp : J → ℝ) (j : J) (l : Fin L) :
    localZFVec Gmd normSqExp j l =
      localZFRawVec Gmd j l / (Real.sqrt (normSqExp j) : ℂ) := by rfl

/-- When the local Gram matrix $(\widehat{\mathbf{G}}_m^{\mathrm{d}})^H
\widehat{\mathbf{G}}_m^{\mathrm{d}}$ is invertible, the unnormalized local ZF matrix is a right
inverse of $(\widehat{\mathbf{G}}_m^{\mathrm{d}})^H$:
$(\widehat{\mathbf{G}}_m^{\mathrm{d}})^H \widehat{\mathbf{G}}_m^{\mathrm{d}}
((\widehat{\mathbf{G}}_m^{\mathrm{d}})^H \widehat{\mathbf{G}}_m^{\mathrm{d}})^{-1} =
\mathbf{I}_{K_{\mathrm{d}}}$. -/
theorem localZFRaw_gram {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (hInv : IsUnit (Gmdᴴ * Gmd).det) :
    Gmdᴴ * localZFRawMatrix Gmd = 1 := by
  rw [localZFRawMatrix_def, ← Matrix.mul_assoc]
  exact mul_nonsing_inv _ hInv

/-- Local zero-forcing orthogonality at AP $m$:
$\hat{\mathbf{g}}_{mj}^H \mathbf{q}_{mj'} = \delta_{j,j'}$. -/
theorem localZFRaw_orthogonality {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (hInv : IsUnit (Gmdᴴ * Gmd).det) (j j' : J) :
    hermInner (fun l ↦ Gmd l j) (localZFRawVec Gmd j') = if j = j' then 1 else 0 := by
  have hEntry :
      hermInner (fun l ↦ Gmd l j) (localZFRawVec Gmd j') =
        (Gmdᴴ * localZFRawMatrix Gmd) j j' := by
    simp only [hermInner, localZFRawVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hEntry, localZFRaw_gram Gmd hInv, Matrix.one_apply]

theorem localZFRaw_desired_gain {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (hInv : IsUnit (Gmdᴴ * Gmd).det) (j : J) :
    hermInner (fun l ↦ Gmd l j) (localZFRawVec Gmd j) = 1 := by
  rw [localZFRaw_orthogonality Gmd hInv j j]; simp

theorem localZF_desired_gain {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (normSqExp : J → ℝ)
    (hInv : IsUnit (Gmdᴴ * Gmd).det) (j : J) :
    hermInner (fun l ↦ Gmd l j) (localZFVec Gmd normSqExp j) =
      1 / (Real.sqrt (normSqExp j) : ℂ) := by
  have hScale :
      localZFVec Gmd normSqExp j =
        fun l ↦ (1 / (Real.sqrt (normSqExp j) : ℂ)) * localZFRawVec Gmd j l := by
    ext l; simp [localZFVec, div_eq_inv_mul]
  rw [hScale, hermInner_smul_right, localZFRaw_desired_gain Gmd hInv j, mul_one]

/-- Local zero-forcing at AP $m$ cancels its own estimated intra-group interference toward any
other distributed user $j \neq j'$:
$\hat{\mathbf{g}}_{mj}^H \mathbf{w}_{mj'}^{\mathrm{d}} = 0$. -/
theorem localZF_cancels_local_interference {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (normSqExp : J → ℝ)
    (hInv : IsUnit (Gmdᴴ * Gmd).det) {j j' : J} (hne : j ≠ j') :
    hermInner (fun l ↦ Gmd l j) (localZFVec Gmd normSqExp j') = 0 := by
  have hScale :
      localZFVec Gmd normSqExp j' =
        fun l ↦ (1 / (Real.sqrt (normSqExp j') : ℂ)) * localZFRawVec Gmd j' l := by
    ext l; simp [localZFVec, div_eq_inv_mul]
  rw [hScale, hermInner_smul_right, localZFRaw_orthogonality Gmd hInv j j']
  simp [hne]

/-- When normalized by the squared Euclidean norm of the unnormalized ZF vector, the local ZF
precoding vector has unit squared Euclidean norm $\|\mathbf{w}_{mj}^{\mathrm{d}}\|^2 = 1$. -/
theorem vecNormSq_localZFVec {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Gmd : Matrix (Fin L) J ℂ) (normSqExp : J → ℝ) (j : J)
    (hExp : normSqExp j = vecNormSq (localZFRawVec Gmd j)) (hPos : 0 < normSqExp j) :
    vecNormSq (localZFVec Gmd normSqExp j) = 1 := by
  have hScale :
      localZFVec Gmd normSqExp j =
        fun l ↦ ((Real.sqrt (normSqExp j) : ℂ)⁻¹) * localZFRawVec Gmd j l := by
    ext l; simp [localZFVec, div_eq_inv_mul]
  rw [hScale, vecNormSq_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg (normSqExp j)), inv_pow,
    Real.sq_sqrt (le_of_lt hPos), ← hExp, inv_mul_cancel₀ (ne_of_gt hPos)]

/-! ### Downlink SINR and Achievable Spectral Efficiency -/

/-- Denominator of the closed-form SINR for a centralized-group user
$k \in \mathcal{K}_{\mathrm{c}}$:
$\sum_{t \in \mathcal{K}_{\mathrm{c}}} \eta_t^{\mathrm{c}}
\sum_{m \in \mathcal{M}} \mu_{mt}(\beta_{mk} - \gamma_{mk}) +
\sum_{t \in \mathcal{K}_{\mathrm{d}}} \sum_{m \in \mathcal{M}} \eta_{mt}^{\mathrm{d}} \beta_{mk}
+ 1$. -/
def sinrCentralizedDenom {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) : ℝ :=
  (∑ t ∈ Kc, ηc t * ∑ m : Fin M, μ m t * (β m k - γ m k)) +
    (∑ t ∈ Kd, ∑ m : Fin M, ηd m t * β m k) + 1

theorem sinrCentralizedDenom_def {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) :
    sinrCentralizedDenom Kc Kd β γ μ ηd ηc k =
      (∑ t ∈ Kc, ηc t * ∑ m : Fin M, μ m t * (β m k - γ m k)) +
        (∑ t ∈ Kd, ∑ m : Fin M, ηd m t * β m k) + 1 := by rfl

/-- Closed-form effective downlink SINR $\mathrm{SINR}_k^{\mathrm{c}}$ for a centralized-group user
$k \in \mathcal{K}_{\mathrm{c}}$. -/
noncomputable def sinrCentralized {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) : ℝ :=
  ηc k / sinrCentralizedDenom Kc Kd β γ μ ηd ηc k

theorem sinrCentralized_def {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) :
    sinrCentralized Kc Kd β γ μ ηd ηc k =
      ηc k / sinrCentralizedDenom Kc Kd β γ μ ηd ηc k := by rfl

/-- Numerator $(L - K_{\mathrm{d}})(\sum_{m \in \mathcal{M}}
\sqrt{\eta_{mk}^{\mathrm{d}} \gamma_{mk}})^2$ of the closed-form SINR for a distributed-group user
$k \in \mathcal{K}_{\mathrm{d}}$. -/
noncomputable def sinrDistributedNum {M K : ℕ}
    (L KdCard : ℕ) (γ ηd : Fin M → Fin K → ℝ) (k : Fin K) : ℝ :=
  ((L : ℝ) - (KdCard : ℝ)) * (∑ m : Fin M, Real.sqrt (ηd m k * γ m k)) ^ 2

theorem sinrDistributedNum_def {M K : ℕ}
    (L KdCard : ℕ) (γ ηd : Fin M → Fin K → ℝ) (k : Fin K) :
    sinrDistributedNum L KdCard γ ηd k =
      ((L : ℝ) - (KdCard : ℝ)) * (∑ m : Fin M, Real.sqrt (ηd m k * γ m k)) ^ 2 := by rfl

/-- Denominator of the closed-form SINR for a distributed-group user
$k \in \mathcal{K}_{\mathrm{d}}$:
$\sum_{t \in \mathcal{K}_{\mathrm{c}}} \eta_t^{\mathrm{c}}
\sum_{m \in \mathcal{M}} \mu_{mt} \beta_{mk} +
\sum_{t \in \mathcal{K}_{\mathrm{d}}} \sum_{m \in \mathcal{M}}
\eta_{mt}^{\mathrm{d}}(\beta_{mk} - \gamma_{mk}) + 1$. -/
def sinrDistributedDenom {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) : ℝ :=
  (∑ t ∈ Kc, ηc t * ∑ m : Fin M, μ m t * β m k) +
    (∑ t ∈ Kd, ∑ m : Fin M, ηd m t * (β m k - γ m k)) + 1

theorem sinrDistributedDenom_def {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) :
    sinrDistributedDenom Kc Kd β γ μ ηd ηc k =
      (∑ t ∈ Kc, ηc t * ∑ m : Fin M, μ m t * β m k) +
        (∑ t ∈ Kd, ∑ m : Fin M, ηd m t * (β m k - γ m k)) + 1 := by rfl

/-- Closed-form effective downlink SINR $\mathrm{SINR}_k^{\mathrm{d}}$ for a distributed-group user
$k \in \mathcal{K}_{\mathrm{d}}$. -/
noncomputable def sinrDistributed {M K : ℕ} (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) : ℝ :=
  sinrDistributedNum L Kd.card γ ηd k / sinrDistributedDenom Kc Kd β γ μ ηd ηc k

theorem sinrDistributed_def {M K : ℕ} (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) :
    sinrDistributed L Kc Kd β γ μ ηd ηc k =
      sinrDistributedNum L Kd.card γ ηd k / sinrDistributedDenom Kc Kd β γ μ ηd ηc k := by rfl

theorem sinrCentralizedDenom_ge_one {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc : Fin K → ℝ} {k : Fin K}
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    1 ≤ sinrCentralizedDenom Kc Kd β γ μ ηd ηc k := by
  unfold sinrCentralizedDenom
  have h1 : 0 ≤ ∑ t ∈ Kc, ηc t * ∑ m : Fin M, μ m t * (β m k - γ m k) :=
    sum_nonneg fun t ht ↦ mul_nonneg (hηc t ht)
      (sum_nonneg fun m _ ↦ mul_nonneg (hμ m t ht) (sub_nonneg.mpr (hγβ m)))
  have h2 : 0 ≤ ∑ t ∈ Kd, ∑ m : Fin M, ηd m t * β m k :=
    sum_nonneg fun t ht ↦ sum_nonneg fun m _ ↦ mul_nonneg (hηd m t ht) (hβ m)
  linarith

theorem sinrCentralizedDenom_pos {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc : Fin K → ℝ} {k : Fin K}
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    0 < sinrCentralizedDenom Kc Kd β γ μ ηd ηc k :=
  lt_of_lt_of_le zero_lt_one (sinrCentralizedDenom_ge_one Kc Kd hηc hηd hμ hβ hγβ)

theorem sinrCentralized_nonneg {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc : Fin K → ℝ} {k : Fin K}
    (hηck : 0 ≤ ηc k) (hηc : ∀ t ∈ Kc, 0 ≤ ηc t)
    (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t) (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hβ : ∀ m : Fin M, 0 ≤ β m k) (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    0 ≤ sinrCentralized Kc Kd β γ μ ηd ηc k :=
  div_nonneg hηck (le_of_lt (sinrCentralizedDenom_pos Kc Kd hηc hηd hμ hβ hγβ))

theorem sinrDistributedDenom_ge_one {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc : Fin K → ℝ} {k : Fin K}
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    1 ≤ sinrDistributedDenom Kc Kd β γ μ ηd ηc k := by
  unfold sinrDistributedDenom
  have h1 : 0 ≤ ∑ t ∈ Kc, ηc t * ∑ m : Fin M, μ m t * β m k :=
    sum_nonneg fun t ht ↦ mul_nonneg (hηc t ht)
      (sum_nonneg fun m _ ↦ mul_nonneg (hμ m t ht) (hβ m))
  have h2 : 0 ≤ ∑ t ∈ Kd, ∑ m : Fin M, ηd m t * (β m k - γ m k) :=
    sum_nonneg fun t ht ↦ sum_nonneg fun m _ ↦
      mul_nonneg (hηd m t ht) (sub_nonneg.mpr (hγβ m))
  linarith

theorem sinrDistributedDenom_pos {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc : Fin K → ℝ} {k : Fin K}
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    0 < sinrDistributedDenom Kc Kd β γ μ ηd ηc k :=
  lt_of_lt_of_le zero_lt_one (sinrDistributedDenom_ge_one Kc Kd hηc hηd hμ hβ hγβ)

theorem sinrDistributedNum_nonneg {M K : ℕ} {L KdCard : ℕ} (hLKd : KdCard ≤ L)
    (γ ηd : Fin M → Fin K → ℝ) (k : Fin K) :
    0 ≤ sinrDistributedNum L KdCard γ ηd k := by
  unfold sinrDistributedNum
  have hSub : 0 ≤ (L : ℝ) - (KdCard : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hLKd)
  exact mul_nonneg hSub (sq_nonneg _)

theorem sinrDistributed_nonneg {M K : ℕ} {L : ℕ} (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc : Fin K → ℝ} {k : Fin K}
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    0 ≤ sinrDistributed L Kc Kd β γ μ ηd ηc k :=
  div_nonneg (sinrDistributedNum_nonneg hLKd γ ηd k)
    (le_of_lt (sinrDistributedDenom_pos Kc Kd hηc hηd hμ hβ hγβ))

/-- Achievable downlink spectral efficiency
$\mathrm{SE}_k^{\mathrm{s}} =
(1 - \tau_{\mathrm{u}} / \tau)\log_2(1 + \mathrm{SINR}_k^{\mathrm{s}})$
in bits/s/Hz under the use-and-then-forget bound. -/
noncomputable def spectralEfficiency (τu τ sinr : ℝ) : ℝ :=
  (1 - τu / τ) * Real.logb 2 (1 + sinr)

theorem spectralEfficiency_def (τu τ sinr : ℝ) :
    spectralEfficiency τu τ sinr = (1 - τu / τ) * Real.logb 2 (1 + sinr) := by rfl

@[simp, grind =]
theorem spectralEfficiency_zero_sinr (τu τ : ℝ) :
    spectralEfficiency τu τ 0 = 0 := by
  simp [spectralEfficiency]

/-- Achievable downlink spectral efficiency $\mathrm{SE}_k^{\mathrm{c}}$ for a centralized-group
user $k \in \mathcal{K}_{\mathrm{c}}$. -/
noncomputable def seCentralized {M K : ℕ} (τu τ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) : ℝ :=
  spectralEfficiency τu τ (sinrCentralized Kc Kd β γ μ ηd ηc k)

theorem seCentralized_def {M K : ℕ} (τu τ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) :
    seCentralized τu τ Kc Kd β γ μ ηd ηc k =
      spectralEfficiency τu τ (sinrCentralized Kc Kd β γ μ ηd ηc k) := by rfl

/-- Achievable downlink spectral efficiency $\mathrm{SE}_k^{\mathrm{d}}$ for a distributed-group
user $k \in \mathcal{K}_{\mathrm{d}}$. -/
noncomputable def seDistributed {M K : ℕ} (τu τ : ℝ) (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) : ℝ :=
  spectralEfficiency τu τ (sinrDistributed L Kc Kd β γ μ ηd ηc k)

theorem seDistributed_def {M K : ℕ} (τu τ : ℝ) (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) :
    seDistributed τu τ L Kc Kd β γ μ ηd ηc k =
      spectralEfficiency τu τ (sinrDistributed L Kc Kd β γ μ ηd ηc k) := by rfl

/-- Total downlink sum spectral efficiency
$\sum_{k \in \mathcal{K}_{\mathrm{c}}} \mathrm{SE}_k^{\mathrm{c}} +
\sum_{k \in \mathcal{K}_{\mathrm{d}}} \mathrm{SE}_k^{\mathrm{d}}$ across both user groups. -/
noncomputable def sumSpectralEfficiency {M K : ℕ} (τu τ : ℝ) (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) : ℝ :=
  (∑ k ∈ Kc, seCentralized τu τ Kc Kd β γ μ ηd ηc k) +
    (∑ k ∈ Kd, seDistributed τu τ L Kc Kd β γ μ ηd ηc k)

theorem sumSpectralEfficiency_def {M K : ℕ} (τu τ : ℝ) (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) :
    sumSpectralEfficiency τu τ L Kc Kd β γ μ ηd ηc =
      (∑ k ∈ Kc, seCentralized τu τ Kc Kd β γ μ ηd ηc k) +
        (∑ k ∈ Kd, seDistributed τu τ L Kc Kd β γ μ ηd ηc k) := by rfl

theorem spectralEfficiency_nonneg {τu τ sinr : ℝ}
    (hτuτ : τu ≤ τ) (hτ : 0 < τ) (hSinr : 0 ≤ sinr) :
    0 ≤ spectralEfficiency τu τ sinr := by
  unfold spectralEfficiency
  have hPrelog : 0 ≤ 1 - τu / τ := by
    rw [sub_nonneg, div_le_one hτ]
    exact hτuτ
  have hLog : 0 ≤ Real.logb 2 (1 + sinr) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  exact mul_nonneg hPrelog hLog

theorem spectralEfficiency_strictMono_sinr {τu τ sinr₁ sinr₂ : ℝ}
    (hτuτ : τu < τ) (hτ : 0 < τ) (h₁ : -1 < sinr₁) (h₁₂ : sinr₁ < sinr₂) :
    spectralEfficiency τu τ sinr₁ < spectralEfficiency τu τ sinr₂ := by
  unfold spectralEfficiency
  have hPrelog : 0 < 1 - τu / τ := by
    rw [sub_pos, div_lt_one hτ]
    exact hτuτ
  have hLog : Real.logb 2 (1 + sinr₁) < Real.logb 2 (1 + sinr₂) :=
    (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
      (Set.mem_Ioi.mpr (by linarith))
      (Set.mem_Ioi.mpr (by linarith))
      (by linarith)
  exact mul_lt_mul_of_pos_left hLog hPrelog

theorem spectralEfficiency_mono_sinr {τu τ sinr₁ sinr₂ : ℝ}
    (hτuτ : τu ≤ τ) (hτ : 0 < τ) (h₁ : -1 < sinr₁) (h₁₂ : sinr₁ ≤ sinr₂) :
    spectralEfficiency τu τ sinr₁ ≤ spectralEfficiency τu τ sinr₂ := by
  rcases eq_or_lt_of_le h₁₂ with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le hτuτ with rfl | hτlt
    · simp [spectralEfficiency, div_self (ne_of_gt hτ)]
    · exact le_of_lt (spectralEfficiency_strictMono_sinr hτlt hτ h₁ hlt)

theorem spectralEfficiency_le_iff_of_pos {τu τ sinr₁ sinr₂ : ℝ}
    (hτuτ : τu < τ) (hτ : 0 < τ) (h₁ : -1 < sinr₁) (h₂ : -1 < sinr₂) :
    spectralEfficiency τu τ sinr₁ ≤ spectralEfficiency τu τ sinr₂ ↔ sinr₁ ≤ sinr₂ := by
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge hle (spectralEfficiency_strictMono_sinr hτuτ hτ h₂ hgt)
  · exact spectralEfficiency_mono_sinr (le_of_lt hτuτ) hτ h₁

/-! ### Fronthaul Capacity Constraints and Table I Complexity Comparison -/

/-- Per-user eCPRI downlink data fronthaul rate coefficient
$\alpha_1 = \frac{\log_2(M_{\mathrm{order}}) N_{\mathrm{subcarrier}} N_{\mathrm{OFDM}}}
{\mathrm{eCPR}_{\mathrm{eff}} \, \mathrm{delay}_{\mathrm{data}}}$. -/
noncomputable def alpha1 (Morder Nsubcarrier Nofdm eCPReff delayData : ℝ) : ℝ :=
  (Real.logb 2 Morder * Nsubcarrier * Nofdm) / (eCPReff * delayData)

theorem alpha1_def (Morder Nsubcarrier Nofdm eCPReff delayData : ℝ) :
    alpha1 Morder Nsubcarrier Nofdm eCPReff delayData =
      (Real.logb 2 Morder * Nsubcarrier * Nofdm) / (eCPReff * delayData) := by rfl

/-- Per-centralized-user eCPRI precoding weight fronthaul rate coefficient
$\alpha_2 = \frac{2 L N_{\mathrm{bits}} N_{\mathrm{Gran}}}
{\mathrm{eCPR}_{\mathrm{eff}} \, \mathrm{delay}_{\mathrm{pr}}}$. -/
noncomputable def alpha2 (L Nbits Ngran eCPReff delayPr : ℝ) : ℝ :=
  (2 * L * Nbits * Ngran) / (eCPReff * delayPr)

theorem alpha2_def (L Nbits Ngran eCPReff delayPr : ℝ) :
    alpha2 L Nbits Ngran eCPReff delayPr =
      (2 * L * Nbits * Ngran) / (eCPReff * delayPr) := by rfl

theorem alpha1_pos {Morder Nsubcarrier Nofdm eCPReff delayData : ℝ}
    (hM : 1 < Morder) (hSub : 0 < Nsubcarrier) (hOfdm : 0 < Nofdm)
    (hEff : 0 < eCPReff) (hDelay : 0 < delayData) :
    0 < alpha1 Morder Nsubcarrier Nofdm eCPReff delayData := by
  unfold alpha1
  have hLog : 0 < Real.logb 2 Morder := Real.logb_pos (by norm_num) hM
  positivity

theorem alpha2_pos {L Nbits Ngran eCPReff delayPr : ℝ}
    (hL : 0 < L) (hBits : 0 < Nbits) (hGran : 0 < Ngran)
    (hEff : 0 < eCPReff) (hDelay : 0 < delayPr) :
    0 < alpha2 L Nbits Ngran eCPReff delayPr := by
  unfold alpha2
  positivity

/-- Per-AP fronthaul rate
$\mathrm{FH}_{m,\mathrm{data}} = (K_{\mathrm{c}} + K_{\mathrm{d}})\alpha_1$
required to transmit downlink data symbols to all users. -/
def fhData (Kc Kd : ℕ) (α1 : ℝ) : ℝ :=
  ((Kc : ℝ) + (Kd : ℝ)) * α1

theorem fhData_def (Kc Kd : ℕ) (α1 : ℝ) :
    fhData Kc Kd α1 = ((Kc : ℝ) + (Kd : ℝ)) * α1 := by rfl

/-- Per-AP fronthaul rate $\mathrm{FH}_{m,\mathrm{pr}} = K_{\mathrm{c}}\alpha_2$ required to
transmit centralized precoding vectors from BBH to BBL. -/
def fhPrecoding (Kc : ℕ) (α2 : ℝ) : ℝ :=
  (Kc : ℝ) * α2

theorem fhPrecoding_def (Kc : ℕ) (α2 : ℝ) :
    fhPrecoding Kc α2 = (Kc : ℝ) * α2 := by rfl

/-- Total per-AP fronthaul consumption
$\mathrm{FH}_{m,\mathrm{data}} + \mathrm{FH}_{m,\mathrm{pr}}$. -/
def fhTotal (Kc Kd : ℕ) (α1 α2 : ℝ) : ℝ :=
  fhData Kc Kd α1 + fhPrecoding Kc α2

theorem fhTotal_def (Kc Kd : ℕ) (α1 α2 : ℝ) :
    fhTotal Kc Kd α1 α2 = fhData Kc Kd α1 + fhPrecoding Kc α2 := by rfl

/-- Per-AP fronthaul capacity constraint
$K_{\mathrm{c}}\alpha_2 + (K_{\mathrm{c}} + K_{\mathrm{d}})\alpha_1 \le \mathrm{FH}_{\max}$. -/
def fronthaulConstraint (Kc Kd : ℕ) (α1 α2 FHmax : ℝ) : Prop :=
  (Kc : ℝ) * α2 + ((Kc : ℝ) + (Kd : ℝ)) * α1 ≤ FHmax

theorem fronthaulConstraint_def (Kc Kd : ℕ) (α1 α2 FHmax : ℝ) :
    fronthaulConstraint Kc Kd α1 α2 FHmax ↔
      (Kc : ℝ) * α2 + ((Kc : ℝ) + (Kd : ℝ)) * α1 ≤ FHmax := by rfl

/-- Equivalence between the decomposed per-AP fronthaul constraint
$\mathrm{FH}_{m,\mathrm{data}} + \mathrm{FH}_{m,\mathrm{pr}} \le \mathrm{FH}_{\max}$ and the
user-cardinality constraint
$K_{\mathrm{c}}\alpha_2 + (K_{\mathrm{c}} + K_{\mathrm{d}})\alpha_1 \le \mathrm{FH}_{\max}$. -/
theorem fhTotal_le_iff_fronthaulConstraint (Kc Kd : ℕ) (α1 α2 FHmax : ℝ) :
    fhTotal Kc Kd α1 α2 ≤ FHmax ↔ fronthaulConstraint Kc Kd α1 α2 FHmax := by
  unfold fhTotal fhData fhPrecoding fronthaulConstraint
  rw [add_comm]

theorem fhData_nonneg (Kc Kd : ℕ) {α1 : ℝ} (hα1 : 0 ≤ α1) :
    0 ≤ fhData Kc Kd α1 := by
  unfold fhData
  positivity

theorem fhPrecoding_nonneg (Kc : ℕ) {α2 : ℝ} (hα2 : 0 ≤ α2) :
    0 ≤ fhPrecoding Kc α2 := by
  unfold fhPrecoding
  positivity

theorem fhTotal_nonneg (Kc Kd : ℕ) {α1 α2 : ℝ} (hα1 : 0 ≤ α1) (hα2 : 0 ≤ α2) :
    0 ≤ fhTotal Kc Kd α1 α2 :=
  add_nonneg (fhData_nonneg Kc Kd hα1) (fhPrecoding_nonneg Kc hα2)

/-- Under the fully centralized baseline ($K_{\mathrm{c}} = K, K_{\mathrm{d}} = 0$), the precoding
fronthaul usage is $K\alpha_2$. -/
theorem fhPrecoding_centralized (K : ℕ) (α2 : ℝ) :
    fhPrecoding K α2 = (K : ℝ) * α2 := by rfl

/-- Under the fully distributed baseline ($K_{\mathrm{c}} = 0, K_{\mathrm{d}} = K$), the precoding
fronthaul usage between BBH and BBL is zero. -/
@[simp, grind =]
theorem fhPrecoding_distributed (α2 : ℝ) :
    fhPrecoding 0 α2 = 0 := by
  simp [fhPrecoding]

theorem fhTotal_centralized (K : ℕ) (α1 α2 : ℝ) :
    fhTotal K 0 α1 α2 = (K : ℝ) * (α1 + α2) := by
  unfold fhTotal fhData fhPrecoding
  push_cast
  ring

theorem fhTotal_distributed (K : ℕ) (α1 α2 : ℝ) :
    fhTotal 0 K α1 α2 = (K : ℝ) * α1 := by
  unfold fhTotal fhData fhPrecoding
  push_cast
  ring

/-- Leading-order arithmetic operation count $M L K_{\mathrm{c}}^2 + K_{\mathrm{c}}^3$ for
centralized ZF precoding of $K_{\mathrm{c}}$ users across $M$ APs with $L$ antennas each. -/
def centralizedComplexityOps (M L Kc : ℕ) : ℕ :=
  M * L * Kc ^ 2 + Kc ^ 3

theorem centralizedComplexityOps_def (M L Kc : ℕ) :
    centralizedComplexityOps M L Kc = M * L * Kc ^ 2 + Kc ^ 3 := by rfl

/-- Leading-order per-AP arithmetic operation count $L K_{\mathrm{d}}^2 + K_{\mathrm{d}}^3$ for
local ZF precoding of $K_{\mathrm{d}}$ users at an AP with $L$ antennas. -/
def distributedComplexityOps (L Kd : ℕ) : ℕ :=
  L * Kd ^ 2 + Kd ^ 3

theorem distributedComplexityOps_def (L Kd : ℕ) :
    distributedComplexityOps L Kd = L * Kd ^ 2 + Kd ^ 3 := by rfl

/-- Combined leading-order arithmetic operation count
$(M L K_{\mathrm{c}}^2 + K_{\mathrm{c}}^3) + (L K_{\mathrm{d}}^2 + K_{\mathrm{d}}^3)$ for the
hybrid centralized-distributed ZF precoding scheme. -/
def hybridComplexityOps (M L Kc Kd : ℕ) : ℕ :=
  centralizedComplexityOps M L Kc + distributedComplexityOps L Kd

theorem hybridComplexityOps_def (M L Kc Kd : ℕ) :
    hybridComplexityOps M L Kc Kd =
      centralizedComplexityOps M L Kc + distributedComplexityOps L Kd := by rfl

@[simp, grind =]
theorem hybridComplexityOps_zero_right (M L K : ℕ) :
    hybridComplexityOps M L K 0 = centralizedComplexityOps M L K := by
  simp [hybridComplexityOps, distributedComplexityOps]

@[simp, grind =]
theorem hybridComplexityOps_zero_left (M L K : ℕ) :
    hybridComplexityOps M L 0 K = distributedComplexityOps L K := by
  simp [hybridComplexityOps, centralizedComplexityOps]

theorem distributedComplexityOps_le_centralizedComplexityOps {M : ℕ} (hM : 1 ≤ M) (L K : ℕ) :
    distributedComplexityOps L K ≤ centralizedComplexityOps M L K := by
  unfold distributedComplexityOps centralizedComplexityOps
  have hMul : L * K ^ 2 ≤ M * L * K ^ 2 := by
    calc L * K ^ 2 = 1 * (L * K ^ 2) := (one_mul _).symm
      _ ≤ M * (L * K ^ 2) := Nat.mul_le_mul_right (L * K ^ 2) hM
      _ = M * L * K ^ 2 := (Nat.mul_assoc M L (K ^ 2)).symm
  exact Nat.add_le_add_right hMul (K ^ 3)

attribute [nolint defsWithUnderscore]
  channelVec hermInner vecNormSq mmseVar mmseErrorVar transmittedSignal
  transmittedSignalCentralized receivedSignal desiredSignalTerm centralizedInterferenceTerm
  distributedInterferenceTerm receivedSignalCentralizedDecomp receivedSignalDistributedDecomp
  collectiveChannelMatrix apSelectionMatrix basisCol centralizedZFMatrix centralizedZFVec
  localZFRawMatrix localZFRawVec localZFVec sinrCentralizedDenom sinrCentralized
  sinrDistributedNum sinrDistributedDenom sinrDistributed spectralEfficiency seCentralized
  seDistributed sumSpectralEfficiency alpha1 alpha2 fhData fhPrecoding fhTotal fronthaulConstraint
  centralizedComplexityOps distributedComplexityOps hybridComplexityOps

end Papers.arxiv_2510_12406
