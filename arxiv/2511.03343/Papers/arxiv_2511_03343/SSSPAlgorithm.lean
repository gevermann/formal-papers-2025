module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Walsken, Matthias Ehrhardt, Pavel
   Petrov, "A Spectral Split-Step Padé Method for Guided Wave Propagation", arXiv:2511.03343
   (v1), https://arxiv.org/abs/2511.03343. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03343.HelmholtzPade
public import Papers.arxiv_2511_03343.NeumannSeries

/-!
# Spectral Split-Step Padé (SSSP) Marching Algorithm and Banach Convergence

Formalization of Algorithm 1 (the spectral split-step Padé marching algorithm) for range-independent
and range-dependent guided-wave media, exact vs. preconditioned Padé step equivalence, geometric
truncation error bounds, and convergence as the Neumann cutoff $M \to \infty$ in abstract complex
Banach spaces (`paper.tex`, Section `\label{S3}` Algorithm 1 lines
307–324 and Subsections 4.1–4.2). All proofs use only standard Lean axioms.

## Main declarations

* **Algorithm 1 (`ssspBranch`, `ssspStep`, `ssspMarch`, `ssspMarchDependent`)**:
  - `Papers.«arxiv-2511.03343».ssspBranch`, `Papers.«arxiv-2511.03343».ssspBranch_def`,
    `Papers.«arxiv-2511.03343».ssspBranch_zero`,
    `Papers.«arxiv-2511.03343».ssspBranch_zero_potential`: single Padé branch truncated Neumann
    update.
  - `Papers.«arxiv-2511.03343».ssspStep`, `Papers.«arxiv-2511.03343».ssspStep_def`,
    `Papers.«arxiv-2511.03343».ssspStep_eq_padeOperatorStep_of_zero`,
    `Papers.«arxiv-2511.03343».ssspStep_isovelocity`, `Papers.«arxiv-2511.03343».ssspStep_zero`:
    single `[p/p]` SSSP step, compatibility with `padeOperatorStep`, isovelocity reduction, and
    `M = 0` identity.
  - `Papers.«arxiv-2511.03343».ssspMarch`, `Papers.«arxiv-2511.03343».ssspMarch_zero`,
    `Papers.«arxiv-2511.03343».ssspMarch_succ`, `Papers.«arxiv-2511.03343».ssspMarchDependent`,
    `Papers.«arxiv-2511.03343».ssspMarchDependent_zero`,
    `Papers.«arxiv-2511.03343».ssspMarchDependent_succ`,
    `Papers.«arxiv-2511.03343».ssspMarchDependent_const`: range-independent and range-dependent
    multi-step SSSP marching.
* **Exact vs. preconditioned Padé steps and Banach-space convergence as $M \to \infty$**:
  - `Papers.«arxiv-2511.03343».exactPadeStep`, `Papers.«arxiv-2511.03343».exactPadeStep_def`,
    `Papers.«arxiv-2511.03343».exactPadeMarch`, `Papers.«arxiv-2511.03343».exactPadeMarch_zero`,
    `Papers.«arxiv-2511.03343».exactPadeMarch_succ`,
    `Papers.«arxiv-2511.03343».exactPadeMarchDependent`,
    `Papers.«arxiv-2511.03343».exactPadeMarchDependent_zero`,
    `Papers.«arxiv-2511.03343».exactPadeMarchDependent_succ`,
    `Papers.«arxiv-2511.03343».exactPrecondPadeStep`,
    `Papers.«arxiv-2511.03343».exactPrecondPadeStep_def`,
    `Papers.«arxiv-2511.03343».exactPrecondPadeMarch`,
    `Papers.«arxiv-2511.03343».exactPrecondPadeMarch_zero`,
    `Papers.«arxiv-2511.03343».exactPrecondPadeMarch_succ`,
    `Papers.«arxiv-2511.03343».exactPrecondPadeMarchDependent`,
    `Papers.«arxiv-2511.03343».exactPrecondPadeMarchDependent_zero`,
    `Papers.«arxiv-2511.03343».exactPrecondPadeMarchDependent_succ`,
    `Papers.«arxiv-2511.03343».exactPadeStep_eq_exactPrecondPadeStep`,
    `Papers.«arxiv-2511.03343».exactPadeMarch_eq_exactPrecondPadeMarch`,
    `Papers.«arxiv-2511.03343».exactPadeMarchDependent_eq_exactPrecondPadeMarchDependent`:
    exact and preconditioned Padé steps/marching and their equivalence.
  - `Papers.«arxiv-2511.03343».norm_exactPrecondPadeStep_sub_ssspStep_le`,
    `Papers.«arxiv-2511.03343».norm_exactPadeStep_sub_ssspStep_le`,
    `Papers.«arxiv-2511.03343».tendsto_ssspStep_precond`,
    `Papers.«arxiv-2511.03343».tendsto_ssspStep`,
    `Papers.«arxiv-2511.03343».tendsto_ssspMarchDependent_precond`,
    `Papers.«arxiv-2511.03343».tendsto_ssspMarchDependent`,
    `Papers.«arxiv-2511.03343».tendsto_ssspMarch_precond`,
    `Papers.«arxiv-2511.03343».tendsto_ssspMarch`: geometric one-step error bounds and convergence
    as $M \to \infty$ for fixed range step $n$.

## Source correspondence (`paper.tex`, `arXiv:2511.03343v1`)

* Section `\label{S3}`, Algorithm 1 (lines 307–324) & Subsections 4.1–4.2:
  `ssspBranch`, `ssspStep`, `ssspMarch`, `ssspMarchDependent`, `exactPadeStep`,
  `exactPadeMarch`, `exactPadeMarchDependent`, `exactPrecondPadeStep`,
  `exactPrecondPadeMarch`, `exactPrecondPadeMarchDependent`, and convergence theorems
  `tendsto_ssspStep`, `tendsto_ssspMarch`, `tendsto_ssspMarchDependent`.
-/

public section

namespace Papers.arxiv_2511_03343

open Filter
open scoped BigOperators Topology

/-! ### The Spectral Split-Step Padé Algorithm -/

section Algorithm1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Single Padé branch update computing `w_j` from the truncated Neumann series at cutoff `M`
with parameter `b̃_j = b_j / k₀²`. -/
noncomputable def ssspBranch (L_inv V : E →L[ℂ] E) (k₀ b : ℂ) (M : ℕ) (u : E) : E :=
  neumannHelmholtzApprox L_inv V (b / k₀ ^ 2) M u

theorem ssspBranch_def (L_inv V : E →L[ℂ] E) (k₀ b : ℂ) (M : ℕ) (u : E) :
    ssspBranch L_inv V k₀ b M u = neumannHelmholtzApprox L_inv V (b / k₀ ^ 2) M u := by rfl

@[simp, grind =] theorem ssspBranch_zero (L_inv V : E →L[ℂ] E) (k₀ b : ℂ) (u : E) :
    ssspBranch L_inv V k₀ b 0 u = L_inv u := by simp [ssspBranch_def]

@[simp] theorem ssspBranch_zero_potential (L_inv : E →L[ℂ] E) (k₀ b : ℂ) (M : ℕ) (u : E) :
    ssspBranch L_inv 0 k₀ b M u = L_inv u := by simp [ssspBranch_def]

/-- Single range-marching step of the spectral split-step Padé (SSSP) method of order `[p/p]`
and Neumann cutoff `M`. -/
noncomputable def ssspStep {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (M : ℕ) (u : E) : E :=
  Complex.exp (Complex.I * k₀ * h) •
    ∑ j : Fin (p + 1), d j • ssspBranch (L_inv j) V k₀ (b j) M u

theorem ssspStep_def {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (M : ℕ) (u : E) :
    ssspStep k₀ h d b L_inv V M u =
      Complex.exp (Complex.I * k₀ * h) •
        ∑ j : Fin (p + 1), d j • ssspBranch (L_inv j) V k₀ (b j) M u := by rfl

/-- Compatibility between the `0..p` indexing of the SSSP algorithm and the partial-fraction step
`padeOperatorStep` when `b 0 = 0` and `L_inv 0 = 1`. -/
theorem ssspStep_eq_padeOperatorStep_of_zero {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (M : ℕ) (u : E)
    (hb0 : b 0 = 0) (hL0 : L_inv 0 = 1) :
    ssspStep k₀ h d b L_inv V M u =
      padeOperatorStep k₀ h (d 0) (fun j : Fin p ↦ d j.succ)
        (fun j : Fin p ↦ ssspBranch (L_inv j.succ) V k₀ (b j.succ) M u) u := by
  rw [ssspStep_def, padeOperatorStep_def, Fin.sum_univ_succ]
  have h0 : ssspBranch (L_inv 0) V k₀ (b 0) M u = u := by
    rw [ssspBranch_def, hb0, zero_div, neumannHelmholtzApprox_def, zero_smul, neg_zero,
      neumannSeriesOp_zero_op, hL0]
    rfl
  rw [h0]

/-- In an isovelocity medium (`V = 0`), `ssspStep` reduces to the exact isovelocity Padé step
for every Neumann cutoff `M`. -/
theorem ssspStep_isovelocity {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (M : ℕ) (u : E) :
    ssspStep k₀ h d b L_inv 0 M u =
      Complex.exp (Complex.I * k₀ * h) • ∑ j : Fin (p + 1), d j • L_inv j u := by
  simp [ssspStep_def]

/-- At Neumann cutoff `M = 0`, `ssspStep` agrees with the `V = 0` isovelocity Padé step. -/
theorem ssspStep_zero {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (u : E) :
    ssspStep k₀ h d b L_inv V 0 u = ssspStep k₀ h d b L_inv 0 0 u := by
  simp [ssspStep_def]

/-- Range-independent SSSP marching over `n` steps with constant perturbation potential `V`. -/
noncomputable def ssspMarch {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (M : ℕ) : ℕ → E → E
  | 0, u₀ => u₀
  | n + 1, u₀ => ssspStep k₀ h d b L_inv V M (ssspMarch k₀ h d b L_inv V M n u₀)

@[simp, grind =] theorem ssspMarch_zero {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (M : ℕ) (u₀ : E) :
    ssspMarch k₀ h d b L_inv V M 0 u₀ = u₀ := by rfl

@[simp, grind =] theorem ssspMarch_succ {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (M n : ℕ) (u₀ : E) :
    ssspMarch k₀ h d b L_inv V M (n + 1) u₀ =
      ssspStep k₀ h d b L_inv V M (ssspMarch k₀ h d b L_inv V M n u₀) := by rfl

/-- Range-dependent SSSP marching over `n` steps with step-dependent perturbation `V n`. -/
noncomputable def ssspMarchDependent {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E)) (M : ℕ) : ℕ → E → E
  | 0, u₀ => u₀
  | n + 1, u₀ =>
    ssspStep k₀ h d b L_inv (V n) M (ssspMarchDependent k₀ h d b L_inv V M n u₀)

@[simp, grind =] theorem ssspMarchDependent_zero {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E)) (M : ℕ) (u₀ : E) :
    ssspMarchDependent k₀ h d b L_inv V M 0 u₀ = u₀ := by rfl

@[simp, grind =] theorem ssspMarchDependent_succ {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E)) (M n : ℕ) (u₀ : E) :
    ssspMarchDependent k₀ h d b L_inv V M (n + 1) u₀ =
      ssspStep k₀ h d b L_inv (V n) M (ssspMarchDependent k₀ h d b L_inv V M n u₀) := by rfl

/-- For a constant potential sequence `fun _ ↦ V₀`, `ssspMarchDependent` reduces to
`ssspMarch`. -/
theorem ssspMarchDependent_const {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V₀ : E →L[ℂ] E) (M n : ℕ) (u₀ : E) :
    ssspMarchDependent k₀ h d b L_inv (fun _ ↦ V₀) M n u₀ =
      ssspMarch k₀ h d b L_inv V₀ M n u₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ssspMarchDependent_succ, ssspMarch_succ, ih]

/-- Exact operator-level Padé step solving $(L_j + (b_j / k_0^2) V) w_j = u$ via `Ring.inverse`
when each $L_j$ is bounded. -/
noncomputable def exactPadeStep {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (u : E) : E :=
  Complex.exp (Complex.I * k₀ * h) •
    ∑ j : Fin (p + 1), d j • (Ring.inverse (L j + (b j / (k₀ : ℂ) ^ 2) • V)) u

theorem exactPadeStep_def {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (u : E) :
    exactPadeStep k₀ h d b L V u =
      Complex.exp (Complex.I * k₀ * h) •
        ∑ j : Fin (p + 1), d j • (Ring.inverse (L j + (b j / (k₀ : ℂ) ^ 2) • V)) u := by rfl

/-- Exact range-independent Padé marching over `n` steps for bounded `L`. -/
noncomputable def exactPadeMarch {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) : ℕ → E → E
  | 0, u₀ => u₀
  | n + 1, u₀ => exactPadeStep k₀ h d b L V (exactPadeMarch k₀ h d b L V n u₀)

@[simp, grind =] theorem exactPadeMarch_zero {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (u₀ : E) :
    exactPadeMarch k₀ h d b L V 0 u₀ = u₀ := by rfl

@[simp, grind =] theorem exactPadeMarch_succ {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (n : ℕ) (u₀ : E) :
    exactPadeMarch k₀ h d b L V (n + 1) u₀ =
      exactPadeStep k₀ h d b L V (exactPadeMarch k₀ h d b L V n u₀) := by rfl

/-- Exact range-dependent Padé marching over `n` steps for bounded `L` and step-dependent `V n`.
-/
noncomputable def exactPadeMarchDependent {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E)) : ℕ → E → E
  | 0, u₀ => u₀
  | n + 1, u₀ =>
    exactPadeStep k₀ h d b L (V n) (exactPadeMarchDependent k₀ h d b L V n u₀)

@[simp, grind =] theorem exactPadeMarchDependent_zero {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E)) (u₀ : E) :
    exactPadeMarchDependent k₀ h d b L V 0 u₀ = u₀ := by rfl

@[simp, grind =] theorem exactPadeMarchDependent_succ {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E)) (n : ℕ) (u₀ : E) :
    exactPadeMarchDependent k₀ h d b L V (n + 1) u₀ =
      exactPadeStep k₀ h d b L (V n) (exactPadeMarchDependent k₀ h d b L V n u₀) := by rfl

/-- Preconditioned exact Padé step solving `(1 - (-(b_j / k₀²) L_inv_j V)) w_j = L_inv_j u`
using only the bounded inverse operators `L_inv_j` (applicable even when the underlying differential
operator is unbounded, as on $L^2(0, H)$). -/
noncomputable def exactPrecondPadeStep {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (u : E) : E :=
  Complex.exp (Complex.I * k₀ * h) •
    ∑ j : Fin (p + 1),
      d j • (Ring.inverse (1 - (-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))))) (L_inv j u)

theorem exactPrecondPadeStep_def {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (u : E) :
    exactPrecondPadeStep k₀ h d b L_inv V u =
      Complex.exp (Complex.I * k₀ * h) •
        ∑ j : Fin (p + 1),
          d j • (Ring.inverse (1 - (-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V)))))
            (L_inv j u) := by rfl

/-- Preconditioned exact range-independent Padé marching over `n` steps. -/
noncomputable def exactPrecondPadeMarch {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) : ℕ → E → E
  | 0, u₀ => u₀
  | n + 1, u₀ =>
    exactPrecondPadeStep k₀ h d b L_inv V (exactPrecondPadeMarch k₀ h d b L_inv V n u₀)

@[simp, grind =] theorem exactPrecondPadeMarch_zero {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (u₀ : E) :
    exactPrecondPadeMarch k₀ h d b L_inv V 0 u₀ = u₀ := by rfl

@[simp, grind =] theorem exactPrecondPadeMarch_succ {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (n : ℕ) (u₀ : E) :
    exactPrecondPadeMarch k₀ h d b L_inv V (n + 1) u₀ =
      exactPrecondPadeStep k₀ h d b L_inv V (exactPrecondPadeMarch k₀ h d b L_inv V n u₀) := by rfl

/-- Preconditioned exact range-dependent Padé marching over `n` steps. -/
noncomputable def exactPrecondPadeMarchDependent {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E)) : ℕ → E → E
  | 0, u₀ => u₀
  | n + 1, u₀ =>
    exactPrecondPadeStep k₀ h d b L_inv (V n)
      (exactPrecondPadeMarchDependent k₀ h d b L_inv V n u₀)

@[simp, grind =] theorem exactPrecondPadeMarchDependent_zero {p : ℕ} (k₀ h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E))
    (u₀ : E) : exactPrecondPadeMarchDependent k₀ h d b L_inv V 0 u₀ = u₀ := by rfl

@[simp, grind =] theorem exactPrecondPadeMarchDependent_succ {p : ℕ} (k₀ h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E))
    (n : ℕ) (u₀ : E) :
    exactPrecondPadeMarchDependent k₀ h d b L_inv V (n + 1) u₀ =
      exactPrecondPadeStep k₀ h d b L_inv (V n)
        (exactPrecondPadeMarchDependent k₀ h d b L_inv V n u₀) := by rfl

private lemma norm_exp_I_mul_real (k₀ h : ℝ) : ‖Complex.exp (Complex.I * k₀ * h)‖ = 1 := by
  have heq : Complex.I * (k₀ : ℂ) * (h : ℂ) = ((k₀ * h : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]; exact Complex.norm_exp_ofReal_mul_I (k₀ * h)

private lemma ssspStep_sub {p : ℕ} (k₀ h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E) (M : ℕ) (u₁ u₂ : E) :
    ssspStep k₀ h d b L_inv V M u₁ - ssspStep k₀ h d b L_inv V M u₂ =
      ssspStep k₀ h d b L_inv V M (u₁ - u₂) := by
  simp only [ssspStep_def, ssspBranch_def, neumannHelmholtzApprox_def, map_sub, smul_sub,
    Finset.sum_sub_distrib]

private lemma norm_op_pow_le (T : E →L[ℂ] E) (m : ℕ) : ‖T ^ m‖ ≤ 1 * ‖T‖ ^ m := by
  cases m with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ m =>
    rw [one_mul]
    exact norm_pow_le' T m.succ_pos

private lemma norm_neumannSeriesOp_le {T : E →L[ℂ] E} (hT : ‖T‖ < 1) (M : ℕ) :
    ‖neumannSeriesOp T M‖ ≤ (1 - ‖T‖)⁻¹ := by
  have hsum_le : ∑ m ∈ Finset.range (M + 1), ‖T‖ ^ m ≤ (1 - ‖T‖)⁻¹ := by
    calc
      ∑ m ∈ Finset.range (M + 1), ‖T‖ ^ m
          ≤ ∑' m : ℕ, ‖T‖ ^ m :=
        (summable_geometric_of_lt_one (norm_nonneg T) hT).sum_le_tsum
          (Finset.range (M + 1)) (fun _ _ ↦ pow_nonneg (norm_nonneg T) _)
      _ = (1 - ‖T‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg T) hT
  calc
    ‖neumannSeriesOp T M‖ ≤ ∑ m ∈ Finset.range (M + 1), ‖T ^ m‖ := by
      rw [neumannSeriesOp_def]; exact norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (M + 1), ‖T‖ ^ m := by
      gcongr with m _; simpa only [one_mul] using norm_op_pow_le T m
    _ ≤ (1 - ‖T‖)⁻¹ := hsum_le

private lemma contraction_of_norm_lt_sq {b : ℂ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (A : E →L[ℂ] E)
    (h : ‖b • A‖ < k₀ ^ 2) : ‖-((b / (k₀ : ℂ) ^ 2) • A)‖ < 1 := by
  have hk2 : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  calc
    ‖-((b / (k₀ : ℂ) ^ 2) • A)‖ = (‖b‖ * ‖A‖) / k₀ ^ 2 := by
      rw [norm_neg, norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, div_mul_eq_mul_div]
    _ = ‖b • A‖ / k₀ ^ 2 := by rw [norm_smul]
    _ < 1 := (div_lt_one hk2).mpr h

private lemma norm_ssspStep_le_uniform {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2) (M : ℕ) (v : E) :
    ‖ssspStep k₀ h d b L_inv V M v‖ ≤
      (∑ j : Fin (p + 1),
        ‖d j‖ * ((1 - ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖)⁻¹ * ‖L_inv j‖)) *
        ‖v‖ := by
  rw [ssspStep_def, norm_smul, norm_exp_I_mul_real, one_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hTj : ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖ < 1 :=
    contraction_of_norm_lt_sq hk₀ _ (hT j)
  rw [norm_smul, ssspBranch_def, neumannHelmholtzApprox_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    ‖neumannSeriesOp (-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))) M (L_inv j v)‖
        ≤ ‖neumannSeriesOp (-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))) M‖ *
          ‖L_inv j v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖)⁻¹ * (‖L_inv j‖ * ‖v‖) :=
      mul_le_mul (norm_neumannSeriesOp_le hTj M) (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hTj.le))
    _ = (1 - ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖)⁻¹ * ‖L_inv j‖ * ‖v‖ := by ring

section Complete

variable [CompleteSpace E]

/-- When `L j` and `L_inv j` are two-sided bounded inverses, `k₀ ≠ 0`, and the contraction
condition `‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2` holds for every branch, `exactPadeStep` coincides
with `exactPrecondPadeStep`. -/
theorem exactPadeStep_eq_exactPrecondPadeStep {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hRL : ∀ j, (L j).comp (L_inv j) = 1) (hLR : ∀ j, (L_inv j).comp (L j) = 1)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2) (u : E) :
    exactPadeStep k₀ h d b L V u = exactPrecondPadeStep k₀ h d b L_inv V u := by
  rw [exactPadeStep_def, exactPrecondPadeStep_def]
  refine congrArg (Complex.exp (Complex.I * k₀ * h) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [(isUnit_perturbation_of_opNorm_lt_one (hRL j) (hLR j)
    (contraction_of_norm_lt_sq hk₀ _ (hT j))).2, ContinuousLinearMap.comp_apply]

/-- Equality of `exactPadeMarch` and `exactPrecondPadeMarch` under `k₀ ≠ 0`, bounded two-sided
inverses, and branch contraction. -/
theorem exactPadeMarch_eq_exactPrecondPadeMarch {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hRL : ∀ j, (L j).comp (L_inv j) = 1) (hLR : ∀ j, (L_inv j).comp (L j) = 1)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2) (n : ℕ) (u₀ : E) :
    exactPadeMarch k₀ h d b L V n u₀ = exactPrecondPadeMarch k₀ h d b L_inv V n u₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exactPadeMarch_succ, exactPrecondPadeMarch_succ, ih,
      exactPadeStep_eq_exactPrecondPadeStep hk₀ h d b L L_inv V hRL hLR hT]

/-- Equality of `exactPadeMarchDependent` and `exactPrecondPadeMarchDependent` under `k₀ ≠ 0`,
bounded two-sided inverses, and branch contraction at each step `< n`. -/
theorem exactPadeMarchDependent_eq_exactPrecondPadeMarchDependent {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (h : ℝ) (d b : Fin (p + 1) → ℂ) (L L_inv : Fin (p + 1) → (E →L[ℂ] E))
    (V : ℕ → (E →L[ℂ] E)) (hRL : ∀ j, (L j).comp (L_inv j) = 1)
    (hLR : ∀ j, (L_inv j).comp (L j) = 1) (n : ℕ)
    (hT : ∀ m < n, ∀ j, ‖b j • ((L_inv j).comp (V m))‖ < k₀ ^ 2) (u₀ : E) :
    exactPadeMarchDependent k₀ h d b L V n u₀ =
      exactPrecondPadeMarchDependent k₀ h d b L_inv V n u₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ihn := ih (fun m hm ↦ hT m (Nat.lt_succ_of_lt hm))
    rw [exactPadeMarchDependent_succ, exactPrecondPadeMarchDependent_succ, ihn,
      exactPadeStep_eq_exactPrecondPadeStep hk₀ h d b L L_inv (V n) hRL hLR
        (hT n (Nat.lt_succ_self n))]

/-- One-step truncation error bound between `exactPrecondPadeStep` and `ssspStep`. -/
theorem norm_exactPrecondPadeStep_sub_ssspStep_le {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2) (M : ℕ) (u : E) :
    ‖exactPrecondPadeStep k₀ h d b L_inv V u - ssspStep k₀ h d b L_inv V M u‖ ≤
      ∑ j : Fin (p + 1), ‖d j‖ *
        ((‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖ ^ (M + 1) /
          (1 - ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖)) * ‖L_inv j u‖) := by
  rw [exactPrecondPadeStep_def, ssspStep_def, ← smul_sub, norm_smul, norm_exp_I_mul_real,
    one_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← smul_sub, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [ssspBranch_def, neumannHelmholtzApprox_def, ← sub_apply]
  calc
    ‖(Ring.inverse (1 - (-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V)))) -
        neumannSeriesOp (-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))) M) (L_inv j u)‖
        ≤ ‖Ring.inverse (1 - (-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V)))) -
            neumannSeriesOp (-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))) M‖ *
          ‖L_inv j u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖ ^ (M + 1) /
          (1 - ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖)) * ‖L_inv j u‖ := by
      gcongr
      exact norm_ringInverse_one_sub_sub_neumannSeriesOp_le
        (contraction_of_norm_lt_sq hk₀ _ (hT j)) M

/-- One-step truncation error bound between `exactPadeStep` and `ssspStep`. -/
theorem norm_exactPadeStep_sub_ssspStep_le {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hRL : ∀ j, (L j).comp (L_inv j) = 1) (hLR : ∀ j, (L_inv j).comp (L j) = 1)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2) (M : ℕ) (u : E) :
    ‖exactPadeStep k₀ h d b L V u - ssspStep k₀ h d b L_inv V M u‖ ≤
      ∑ j : Fin (p + 1), ‖d j‖ *
        ((‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖ ^ (M + 1) /
          (1 - ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖)) * ‖L_inv j u‖) := by
  rw [exactPadeStep_eq_exactPrecondPadeStep hk₀ h d b L L_inv V hRL hLR hT]
  exact norm_exactPrecondPadeStep_sub_ssspStep_le hk₀ h d b L_inv V hT M u

/-- Convergence of the one-step SSSP update `ssspStep` to `exactPrecondPadeStep` as `M → ∞`. -/
theorem tendsto_ssspStep_precond {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2) (u : E) :
    Tendsto (fun M ↦ ssspStep k₀ h d b L_inv V M u) atTop
      (𝓝 (exactPrecondPadeStep k₀ h d b L_inv V u)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hsum_lim : Tendsto
      (fun M : ℕ ↦ ∑ j : Fin (p + 1), ‖d j‖ *
        ((‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖ ^ (M + 1) /
          (1 - ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖)) * ‖L_inv j u‖))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j : Fin (p + 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hpow : Tendsto
        (fun M : ℕ ↦ ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖ ^ (M + 1))
        atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (contraction_of_norm_lt_sq hk₀ _ (hT j))).comp (tendsto_add_atTop_nat 1)
    simpa [zero_div, zero_mul, mul_zero] using
      ((hpow.div_const _).mul_const ‖L_inv j u‖).const_mul ‖d j‖
  refine squeeze_zero_norm (fun M ↦ ?_) hsum_lim
  rw [norm_sub_rev]
  exact norm_exactPrecondPadeStep_sub_ssspStep_le hk₀ h d b L_inv V hT M u

/-- Convergence of the one-step SSSP update `ssspStep` to `exactPadeStep` as `M → ∞`. -/
theorem tendsto_ssspStep {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hRL : ∀ j, (L j).comp (L_inv j) = 1) (hLR : ∀ j, (L_inv j).comp (L j) = 1)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2) (u : E) :
    Tendsto (fun M ↦ ssspStep k₀ h d b L_inv V M u) atTop
      (𝓝 (exactPadeStep k₀ h d b L V u)) := by
  rw [exactPadeStep_eq_exactPrecondPadeStep hk₀ h d b L L_inv V hRL hLR hT]
  exact tendsto_ssspStep_precond hk₀ h d b L_inv V hT u

private lemma tendsto_ssspStep_comp {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2)
    {uSeq : ℕ → E} {uLim : E} (hu : Tendsto uSeq atTop (𝓝 uLim)) :
    Tendsto (fun M ↦ ssspStep k₀ h d b L_inv V M (uSeq M)) atTop
      (𝓝 (exactPrecondPadeStep k₀ h d b L_inv V uLim)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  let C : ℝ := ∑ j : Fin (p + 1),
    ‖d j‖ * ((1 - ‖-((b j / (k₀ : ℂ) ^ 2) • ((L_inv j).comp V))‖)⁻¹ * ‖L_inv j‖)
  have h1 : Tendsto (fun M ↦ ‖ssspStep k₀ h d b L_inv V M uLim -
      exactPrecondPadeStep k₀ h d b L_inv V uLim‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using
      (tendsto_sub_nhds_zero_iff.mpr (tendsto_ssspStep_precond hk₀ h d b L_inv V hT uLim)).norm
  have h2 : Tendsto (fun M ↦ C * ‖uSeq M - uLim‖) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_sub_nhds_zero_iff.mpr hu).norm.const_mul C
  refine squeeze_zero_norm (fun M ↦ ?_) (by simpa [add_zero] using h1.add h2)
  calc
    ‖ssspStep k₀ h d b L_inv V M (uSeq M) - exactPrecondPadeStep k₀ h d b L_inv V uLim‖
        = ‖(ssspStep k₀ h d b L_inv V M uLim - exactPrecondPadeStep k₀ h d b L_inv V uLim) +
            (ssspStep k₀ h d b L_inv V M (uSeq M) - ssspStep k₀ h d b L_inv V M uLim)‖ := by
          congr 1; abel
    _ ≤ ‖ssspStep k₀ h d b L_inv V M uLim - exactPrecondPadeStep k₀ h d b L_inv V uLim‖ +
          ‖ssspStep k₀ h d b L_inv V M (uSeq M) - ssspStep k₀ h d b L_inv V M uLim‖ :=
      norm_add_le _ _
    _ ≤ ‖ssspStep k₀ h d b L_inv V M uLim - exactPrecondPadeStep k₀ h d b L_inv V uLim‖ +
          C * ‖uSeq M - uLim‖ := by
      gcongr; rw [ssspStep_sub]
      exact norm_ssspStep_le_uniform hk₀ h d b L_inv V hT M (uSeq M - uLim)

/-- Convergence of range-dependent SSSP marching `ssspMarchDependent` to
`exactPrecondPadeMarchDependent` as `M → ∞` for every fixed range step `n`. -/
theorem tendsto_ssspMarchDependent_precond {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E))
    (n : ℕ) (hT : ∀ m < n, ∀ j, ‖b j • ((L_inv j).comp (V m))‖ < k₀ ^ 2) (u₀ : E) :
    Tendsto (fun M ↦ ssspMarchDependent k₀ h d b L_inv V M n u₀) atTop
      (𝓝 (exactPrecondPadeMarchDependent k₀ h d b L_inv V n u₀)) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    have ihn := ih (fun m hm ↦ hT m (Nat.lt_succ_of_lt hm))
    exact tendsto_ssspStep_comp hk₀ h d b L_inv (V n) (hT n (Nat.lt_succ_self n)) ihn

/-- Convergence of range-dependent SSSP marching `ssspMarchDependent` to
`exactPadeMarchDependent` as `M → ∞` for every fixed range step `n`. -/
theorem tendsto_ssspMarchDependent {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : ℕ → (E →L[ℂ] E))
    (hRL : ∀ j, (L j).comp (L_inv j) = 1) (hLR : ∀ j, (L_inv j).comp (L j) = 1)
    (n : ℕ) (hT : ∀ m < n, ∀ j, ‖b j • ((L_inv j).comp (V m))‖ < k₀ ^ 2) (u₀ : E) :
    Tendsto (fun M ↦ ssspMarchDependent k₀ h d b L_inv V M n u₀) atTop
      (𝓝 (exactPadeMarchDependent k₀ h d b L V n u₀)) := by
  rw [exactPadeMarchDependent_eq_exactPrecondPadeMarchDependent hk₀ h d b L L_inv V hRL hLR n hT]
  exact tendsto_ssspMarchDependent_precond hk₀ h d b L_inv V n hT u₀

/-- Convergence of range-independent SSSP marching `ssspMarch` to `exactPrecondPadeMarch` as
`M → ∞` for every fixed range step `n`. -/
theorem tendsto_ssspMarch_precond {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ)
    (d b : Fin (p + 1) → ℂ) (L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2) (n : ℕ) (u₀ : E) :
    Tendsto (fun M ↦ ssspMarch k₀ h d b L_inv V M n u₀) atTop
      (𝓝 (exactPrecondPadeMarch k₀ h d b L_inv V n u₀)) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih => exact tendsto_ssspStep_comp hk₀ h d b L_inv V hT ih

/-- Convergence of range-independent SSSP marching `ssspMarch` to `exactPadeMarch` as
`M → ∞` for every fixed range step `n`. -/
theorem tendsto_ssspMarch {p : ℕ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (h : ℝ) (d b : Fin (p + 1) → ℂ)
    (L L_inv : Fin (p + 1) → (E →L[ℂ] E)) (V : E →L[ℂ] E)
    (hRL : ∀ j, (L j).comp (L_inv j) = 1) (hLR : ∀ j, (L_inv j).comp (L j) = 1)
    (hT : ∀ j, ‖b j • ((L_inv j).comp V)‖ < k₀ ^ 2) (n : ℕ) (u₀ : E) :
    Tendsto (fun M ↦ ssspMarch k₀ h d b L_inv V M n u₀) atTop
      (𝓝 (exactPadeMarch k₀ h d b L V n u₀)) := by
  rw [exactPadeMarch_eq_exactPrecondPadeMarch hk₀ h d b L L_inv V hRL hLR hT]
  exact tendsto_ssspMarch_precond hk₀ h d b L_inv V hT n u₀

end Complete

end Algorithm1

end Papers.arxiv_2511_03343
