module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17178.ErrorEquations

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Convergence Analysis and Discrepancy Counterexamples for Theorem 4.8

This module re-exports `ErrorEquations` (the error system `\label{eq.4.7}`--`\label{eq.4.10}` and
the repaired summed discrete-Grönwall theorem on general nonuniform and cubic graded meshes) and
establishes the explicit counterexamples documenting the boundary division-by-zero and un-summed
constant discrepancies in `\label{Th.4.8}` of `arXiv:2508.17178v1` (Section 4.4), all under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17178.uniformTemporalMesh`: uniform temporal mesh $t_k = \frac{k}{N} T$.
* `Papers.arxiv_2508_17178.thm_4_8_boundary_denom_zero`: boundary equality counterexample
  showing $c_0^{(n)} - \frac{\kappa L^2}{2\varepsilon^2} = 0$ when $\tau_n = \tau_{\max}$.
* `Papers.arxiv_2508_17178.paperUnsummedC1Sq`: un-summed $C_1^2$ constant expression from
  `\label{Th.4.8}` (L1108).
* `Papers.arxiv_2508_17178.thm_4_8_unsummed_constant_counterexample`: proof that
  $C_1(N)^2 \to 0$ on $[0, 1]$ while the discrete error on $u(x, t) = \sin(\pi x)$ at
  $h = 1 / 2$ remains bounded below for every $C > 0$ at sufficiently large $N$.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * `\label{Th.4.8}` (L998--1109): boundary threshold and un-summed $C_1$ constant.

## Formalization Notes

* In `\label{Th.4.8}` (`arXiv:2508.17178v1`, L1009 and L1108), equality $\tau_{\max} =
  \bigl(\frac{2\varepsilon^2}{\kappa L^2 \Gamma(2-\alpha)}\bigr)^{1/\alpha}$ makes the
  denominator $c_0^{(n)} - \frac{\kappa L^2}{2\varepsilon^2}$ vanish
  (`thm_4_8_boundary_denom_zero`).
* In `\label{Th.4.8}` (L1108), applying Lemma 4.6 without summing the forcing term yields an
  un-summed constant $C_1 \to 0$ as $N \to \infty$ (`thm_4_8_unsummed_constant_counterexample`).
-/

public section

namespace Papers.arxiv_2508_17178

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Uniform Temporal Mesh and Boundary Counterexample -/

section Counterexamples

/-- Uniform temporal mesh $t_k = \frac{k}{N} T$ on $[0, T]$ for $N \ge 1$ and $T > 0$. -/
noncomputable def uniformTemporalMesh {N : ℕ} {T : ℝ} (hN : 0 < N) (hT : 0 < T) :
    TemporalMesh N T where
  t k := (k : ℝ) * T / (N : ℝ)
  pos_N := hN
  t_zero := by simp
  t_end := by have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp
  strictMono_t := fun _ _ hab ↦ div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hT) (Nat.cast_pos.mpr hN)

/-- Step size of `uniformTemporalMesh hN hT`: $\tau_k = T / N$ for $k \ge 1$. -/
theorem uniformTemporalMesh_step {N : ℕ} {T : ℝ} (hN : 0 < N) (hT : 0 < T) {k : ℕ}
    (hk : 1 ≤ k) :
    (uniformTemporalMesh hN hT).step k = T / (N : ℝ) := by
  rw [TemporalMesh.step_of_one_le _ hk]
  change ((k : ℝ) * T / (N : ℝ)) - (((k - 1 : ℕ) : ℝ) * T / (N : ℝ)) = T / (N : ℝ)
  rw [Nat.cast_sub hk, Nat.cast_one]; ring

/-- Step ratio of `uniformTemporalMesh hN hT`: $\rho_k = 1$ for $k \ge 2$. -/
theorem uniformTemporalMesh_ratio {N : ℕ} {T : ℝ} (hN : 0 < N) (hT : 0 < T) {k : ℕ}
    (hk : 2 ≤ k) :
    (uniformTemporalMesh hN hT).ratio k = 1 := by
  rw [TemporalMesh.ratio_of_two_le _ hk, uniformTemporalMesh_step hN hT (by omega),
    uniformTemporalMesh_step hN hT (by omega), div_self (div_pos hT (Nat.cast_pos.mpr hN)).ne']

/-- Maximum step size of `uniformTemporalMesh hN hT`: $\tau_{\max} = T / N$. -/
@[simp]
theorem uniformTemporalMesh_maxStep {N : ℕ} {T : ℝ} (hN : 0 < N) (hT : 0 < T) :
    (uniformTemporalMesh hN hT).maxStep = T / (N : ℝ) :=
  le_antisymm
    ((TemporalMesh.maxStep_le_iff _).mpr fun _ hk1 _ ↦ (uniformTemporalMesh_step hN hT hk1).le)
    ((uniformTemporalMesh_step hN hT le_rfl).symm.trans_le
      ((uniformTemporalMesh hN hT).step_le_maxStep le_rfl hN))

/-- Boundary threshold degeneracy: at the equality endpoint
$\tau_n = \bigl(\frac{2\varepsilon^2}{\kappa L^2 \Gamma(2-\alpha)}\bigr)^{1/\alpha}$, the
denominator $c_0^{(n)} - \frac{\kappa L^2}{2\varepsilon^2}$ vanishes identically. -/
theorem thm_4_8_boundary_denom_zero {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ ε L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hL : 0 < L) {n : ℕ}
    (hn : 1 ≤ n)
    (hstep : mesh.step n =
      ((2 * ε ^ 2) / (κ * L ^ 2 * Real.Gamma (2 - α))) ^ (1 / α)) :
    kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2) = 0 := by
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  set B : ℝ := (2 * ε ^ 2) / (κ * L ^ 2 * Real.Gamma (2 - α))
  have hB : 0 < B := by dsimp [B]; positivity
  have hrpow : mesh.step n ^ α = B := by
    rw [hstep, ← Real.rpow_mul hB.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  rw [kernelC_zero_apply mesh hn hα1, hrpow]; dsimp [B]
  field_simp [hκ.ne', hε.ne', hL.ne', hΓ2.ne']; ring

/-- Squared un-summed $C_1^2$ convergence factor at time level $n$ (`n = 1` uses the first-step
denominator $4 c_0^{(1)}$ and zero history sum; `n ≥ 2` uses the $n$-step denominator and
exponential sum). -/
noncomputable def paperUnsummedC1Sq {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    (α κ ε L : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then
    9 / ((kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2)) * (4 * kernelC mesh α 1 0))
  else
    (9 / ((kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2)) *
        (4 * kernelCTilde mesh α n (n - 1) +
          (4 * kernelD mesh α n 1) / (mesh.ratio n * (1 + mesh.ratio n))))) *
      Real.exp (2 * ∑ k ∈ Finset.Icc 1 (n - 1),
        convGWeight mesh α n k / (kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2)))

/-- Definitional unfolding of `paperUnsummedC1Sq`. -/
theorem paperUnsummedC1Sq_def {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    (α κ ε L : ℝ) (n : ℕ) :
    paperUnsummedC1Sq mesh α κ ε L n =
      if n = 1 then
        9 / ((kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2)) * (4 * kernelC mesh α 1 0))
      else
        (9 / ((kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2)) *
            (4 * kernelCTilde mesh α n (n - 1) +
              (4 * kernelD mesh α n 1) / (mesh.ratio n * (1 + mesh.ratio n))))) *
          Real.exp (2 * ∑ k ∈ Finset.Icc 1 (n - 1),
            convGWeight mesh α n k / (kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2))) := by
  rfl

/-! ### 2. Uniform-Mesh Kernel Estimates and Un-Summed $C_1 \to 0$ Bound -/

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    (∑ k ∈ Finset.Icc a b, (f k - f (k + 1))) = f a - f (b + 1) := by
  induction b with
  | zero =>
    rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha1
    · simp
    · rw [Finset.Icc_eq_empty (by omega : ¬ a ≤ 0), Finset.sum_empty, show a = 1 by omega]; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with h | h
    · rw [h, Finset.Icc_eq_empty (by omega : ¬ b + 1 + 1 ≤ b + 1), Finset.sum_empty, sub_self]
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]; ring

private lemma unif_t_sub_eq {N : ℕ} (hN : 0 < N) {n m : ℕ} (hmn : m < n) :
    (uniformTemporalMesh hN zero_lt_one).t n -
        (uniformTemporalMesh hN zero_lt_one).t (n - m - 1) = (m + 1 : ℝ) * (1 / (N : ℝ)) ∧
      (uniformTemporalMesh hN zero_lt_one).t n -
        (uniformTemporalMesh hN zero_lt_one).t (n - m) = (m : ℝ) * (1 / (N : ℝ)) := by
  refine ⟨?_, ?_⟩ <;> change (n : ℝ) * 1 / (N : ℝ) - ((_ : ℕ) : ℝ) * 1 / (N : ℝ) = _
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  · rw [Nat.cast_sub (by omega)]; ring

private lemma unif_kernelC_eq {N : ℕ} (hN : 0 < N) (α : ℝ) {n m : ℕ} (hmn : m < n) :
    kernelC (uniformTemporalMesh hN zero_lt_one) α n m =
      (((m + 1 : ℝ) * (1 / (N : ℝ))) ^ (1 - α) - ((m : ℝ) * (1 / (N : ℝ))) ^ (1 - α)) /
        ((1 / (N : ℝ)) * Real.Gamma (2 - α)) := by
  have hk1 : 1 ≤ n - m := by omega
  have hc := kernelC_sub_apply (uniformTemporalMesh hN zero_lt_one) α hk1 (by omega : n - m ≤ n)
  obtain ⟨h1, h2⟩ := unif_t_sub_eq hN hmn
  rw [show n - (n - m) = m by omega] at hc
  rw [hc, uniformTemporalMesh_step hN zero_lt_one hk1, h1, h2]

private lemma unif_kernelD_eq {N : ℕ} (hN : 0 < N) (α : ℝ) {n m : ℕ} (hmn : m < n) :
    kernelD (uniformTemporalMesh hN zero_lt_one) α n m =
      2 * (((m + 1 : ℝ) * (1 / (N : ℝ))) ^ (2 - α) - ((m : ℝ) * (1 / (N : ℝ))) ^ (2 - α)) /
          ((1 / (N : ℝ)) ^ 2 * Real.Gamma (3 - α)) -
        (((m + 1 : ℝ) * (1 / (N : ℝ))) ^ (1 - α) + ((m : ℝ) * (1 / (N : ℝ))) ^ (1 - α)) /
          ((1 / (N : ℝ)) * Real.Gamma (2 - α)) := by
  have hk1 : 1 ≤ n - m := by omega
  have hd := kernelD_sub_apply (uniformTemporalMesh hN zero_lt_one) α hk1 (by omega : n - m ≤ n)
  obtain ⟨h1, h2⟩ := unif_t_sub_eq hN hmn
  rw [show n - (n - m) = m by omega] at hd
  rw [hd, uniformTemporalMesh_step hN zero_lt_one hk1, h1, h2]

private lemma unif_kernelC_zero_eq {N : ℕ} (hN : 0 < N) (α : ℝ) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    kernelC (uniformTemporalMesh hN zero_lt_one) α m 0 = (N : ℝ) ^ α / Real.Gamma (2 - α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNα : (N : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hN_pos α).ne'
  have hΓ2 : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [kernelC_zero_apply _ hm hα1, uniformTemporalMesh_step hN zero_lt_one hm,
    Real.div_rpow zero_le_one hN_pos.le, Real.one_rpow]; field_simp [hΓ2, hNα]

private lemma unif_kernelD_one_lt_zero {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    let mesh := uniformTemporalMesh hN zero_lt_one
    kernelD mesh α n 1 < kernelD mesh α n 0 := by
  intro mesh
  have hbd := (kernelD_interior_bounds mesh hα0 hα1 (n := n) (k := n - 1) (by omega) le_rfl).2
  rw [show n - (n - 1) = 1 by omega] at hbd
  have hd0 := kernelD_zero_apply mesh (by omega : 1 ≤ n) hα1
  have hstep1 := uniformTemporalMesh_step hN zero_lt_one (k := n - 1) (by omega)
  have hstepn := uniformTemporalMesh_step hN zero_lt_one (k := n) (by omega)
  have htn : mesh.t n - mesh.t (n - 1) = mesh.step n := (mesh.step_of_one_le (by omega)).symm
  have hs := mesh.step_pos (by omega : 1 ≤ n)
  have hgam1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hd0_pos : 0 < kernelD mesh α n 0 := by
    have hp := kernelD_pos mesh hα0 hα1 (by omega : 1 ≤ n) (by omega : 1 ≤ n) le_rfl
    rwa [Nat.sub_self] at hp
  have hrpow : mesh.step n * mesh.step n ^ (-α - 1) = 1 / mesh.step n ^ α := by
    rw [show (-α - 1 : ℝ) = -α + (-1) by ring, Real.rpow_add hs, Real.rpow_neg_one,
      Real.rpow_neg hs.le]; field_simp [hs.ne', (Real.rpow_pos_of_pos hs α).ne']
  have hG3 : Real.Gamma (3 - α) = (2 - α) * (1 - α) * Real.Gamma (1 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith),
      show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith), mul_assoc]
  have hupper : (α * mesh.step (n - 1) / (6 * Real.Gamma (1 - α))) *
      (mesh.t n - mesh.t (n - 1)) ^ (-α - 1) = ((1 - α) * (2 - α) / 6) * kernelD mesh α n 0 := by
    rw [htn, hstep1, ← hstepn, hd0, hG3]
    calc _ = (α / (6 * Real.Gamma (1 - α))) * (mesh.step n * mesh.step n ^ (-α - 1)) := by ring
      _ = _ := by rw [hrpow]; field_simp [hgam1.ne', (by linarith : (1 : ℝ) - α ≠ 0),
          (by linarith : (2 : ℝ) - α ≠ 0)]
  exact hbd.trans_lt (hupper ▸ mul_lt_of_lt_one_left hd0_pos
    (by rw [div_lt_one (by norm_num)]; nlinarith))

private lemma unif_kernelCTilde_tail_lower {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    let hN0 : 0 < N := by omega
    1 / (2 * Real.Gamma (1 - α)) ≤
      kernelCTilde (uniformTemporalMesh hN0 zero_lt_one) α n (n - 1) := by
  intro hN0; let mesh := uniformTemporalMesh hN0 zero_lt_one
  have hct : kernelCTilde mesh α n (n - 1) =
      kernelC mesh α n (n - 1) - kernelD mesh α n (n - 1) / 2 := by
    rw [kernelCTilde_def]
    simp only [show n - 1 < n by omega, ↓reduceIte, show n - (n - 1) = 1 by omega,
      show n ≠ 1 by omega]
    rw [uniformTemporalMesh_ratio hN0 zero_lt_one le_rfl]; norm_num
  let τ : ℝ := 1 / (N : ℝ); let tn : ℝ := (n : ℝ) * τ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hτ_pos : 0 < τ := one_div_pos.mpr hN_pos
  have htn_gt : τ < tn := lt_mul_of_one_lt_left hτ_pos (by exact_mod_cast hn2)
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG3 : Real.Gamma (3 - α) = (2 - α) * ((1 - α) * Real.Gamma (1 - α)) := by
    rw [← hG2, show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  let φ : ℝ → ℝ := fun x ↦ (tn - x) ^ (2 - α)
  let φ₁ : ℝ → ℝ := fun x ↦ -(2 - α) * (tn - x) ^ (1 - α)
  let φ₂ : ℝ → ℝ := fun x ↦ (2 - α) * (1 - α) * (tn - x) ^ (-α)
  let φ₃ : ℝ → ℝ := fun x ↦ α * (2 - α) * (1 - α) * (tn - x) ^ (-α - 1)
  have hsub : ∀ s : ℝ, HasDerivAt (fun x ↦ tn - x) (-1) s := fun s ↦
    ((hasDerivAt_const s tn).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have hts : ∀ s ∈ Icc 0 τ, 0 < tn - s := fun _ hs ↦ sub_pos.mpr (lt_of_le_of_lt hs.2 htn_gt)
  have hd_φ : ∀ s ∈ Icc 0 τ, HasDerivAt φ (φ₁ s) s := fun s hs ↦ by
    have h := (hsub s).rpow_const (p := 2 - α) (Or.inl (hts s hs).ne')
    rw [show (2 : ℝ) - α - 1 = 1 - α by ring] at h; exact h.congr_deriv (by dsimp [φ₁]; ring)
  have hd_φ₁ : ∀ s ∈ Icc 0 τ, HasDerivAt φ₁ (φ₂ s) s := fun s hs ↦ by
    have h := (hsub s).rpow_const (p := 1 - α) (Or.inl (hts s hs).ne')
    rw [show (1 : ℝ) - α - 1 = -α by ring] at h
    exact (h.const_mul (-(2 - α))).congr_deriv (by dsimp [φ₂]; ring)
  have hd_φ₂ : ∀ s ∈ Icc 0 τ, HasDerivAt φ₂ (φ₃ s) s := fun s hs ↦
    (((hsub s).rpow_const (p := -α) (Or.inl (hts s hs).ne')).const_mul
      ((2 - α) * (1 - α))).congr_deriv (by dsimp [φ₃]; ring)
  let c : ℝ := (2 - α) * (1 - α)
  let ψ : ℝ → ℝ := fun x ↦
    -(3 / 2 : ℝ) * x * φ₁ 0 + (1 / 2 : ℝ) * x * φ₁ x - φ 0 + φ x - c * x ^ 2
  let ψ₁ : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) * (φ₁ x - φ₁ 0) + (1 / 2 : ℝ) * x * φ₂ x - 2 * c * x
  let ψ₂ : ℝ → ℝ := fun x ↦ 2 * (φ₂ x - c) + (1 / 2 : ℝ) * x * φ₃ x
  have hd_ψ : ∀ s ∈ Icc 0 τ, HasDerivAt ψ (ψ₁ s) s := fun s hs ↦ by
    have h := ((((hasDerivAt_id' s).const_mul (-(3 / 2 : ℝ) * φ₁ 0)).fun_add
      (((hasDerivAt_id' s).const_mul (1 / 2 : ℝ)).fun_mul (hd_φ₁ s hs))).fun_sub
      (hasDerivAt_const s (φ 0))).fun_add (hd_φ s hs) |>.fun_sub
      ((hasDerivAt_pow 2 s).const_mul c)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp [ψ]; ring)).congr_deriv (by dsimp [ψ₁]; ring)
  have hd_ψ₁ : ∀ s ∈ Icc 0 τ, HasDerivAt ψ₁ (ψ₂ s) s := fun s hs ↦
    ((((hd_φ₁ s hs).fun_sub (hasDerivAt_const s (φ₁ 0))).const_mul (3 / 2 : ℝ)).fun_add
      (((hasDerivAt_id' s).const_mul (1 / 2 : ℝ)).fun_mul (hd_φ₂ s hs))).fun_sub
      ((hasDerivAt_id' s).const_mul (2 * c)) |>.congr_deriv (by dsimp [ψ₂]; ring)
  have hψ₂_nn : ∀ s ∈ Icc 0 τ, 0 ≤ ψ₂ s := fun s hs ↦ by
    have htn_le1 : tn ≤ 1 := by
      dsimp [tn, τ]; rw [mul_one_div, div_le_one hN_pos]; exact_mod_cast hnN
    have h1 : (1 : ℝ) ≤ (tn - s) ^ (-α) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos (hts s hs)
        (by linarith [hs.1] : tn - s ≤ 1) (by linarith : -α ≤ 0)
    have hφ₂_ge : c ≤ φ₂ s := le_mul_of_one_le_right (mul_pos (by linarith) (by linarith)).le h1
    have hφ₃_nn : 0 ≤ φ₃ s := mul_nonneg (mul_nonneg (mul_nonneg hα0.le (by linarith))
      (by linarith)) (Real.rpow_nonneg (hts s hs).le _)
    have hx := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) hs.1) hφ₃_nn
    dsimp [ψ₂]; linarith
  have hψ₁_mono : MonotoneOn ψ₁ (Icc 0 τ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
    (fun s hs ↦ (hd_ψ₁ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd_ψ₁ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ (hd_ψ₁ s (interior_subset hs)).deriv ▸ hψ₂_nn s (interior_subset hs)
  have hψ_mono : MonotoneOn ψ (Icc 0 τ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
    (fun s hs ↦ (hd_ψ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd_ψ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ (hd_ψ s (interior_subset hs)).deriv ▸ by
      have h0 := hψ₁_mono (left_mem_Icc.mpr hτ_pos.le) (interior_subset hs) (interior_subset hs).1
      have hψ₁0 : ψ₁ 0 = 0 := by simp [ψ₁]
      linarith
  have hψ_τ : 0 ≤ ψ τ := by
    have h0 := hψ_mono (left_mem_Icc.mpr hτ_pos.le) (right_mem_Icc.mpr hτ_pos.le) hτ_pos.le
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    linarith
  have hct_eq :
      kernelCTilde mesh α n (n - 1) = (ψ τ + c * τ ^ 2) / (τ ^ 2 * Real.Gamma (3 - α)) := by
    rw [hct, unif_kernelC_eq hN0 α (show n - 1 < n by omega),
      unif_kernelD_eq hN0 α (show n - 1 < n by omega), hG2, hG3,
      show ((n - 1 : ℕ) : ℝ) * (1 / (N : ℝ)) = tn - τ by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [tn, τ]; ring,
      show (((n - 1 : ℕ) : ℝ) + 1) * (1 / (N : ℝ)) = tn by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [tn, τ]; ring]
    dsimp only [ψ, φ, φ₁, c]; rw [show (1 : ℝ) / (N : ℝ) = τ from rfl, show tn - 0 = tn by ring]
    field_simp [hτ_pos.ne', hG1.ne', (by linarith : (1 : ℝ) - α ≠ 0),
      (by linarith : (2 : ℝ) - α ≠ 0)]
    rw [show tn ^ (2 - α) = tn * tn ^ (1 - α) by
        rw [show (2 : ℝ) - α = 1 + (1 - α) by ring, Real.rpow_add (by linarith), Real.rpow_one],
      show (tn - τ) ^ (2 - α) = (tn - τ) * (tn - τ) ^ (1 - α) by
        rw [show (2 : ℝ) - α = 1 + (1 - α) by ring, Real.rpow_add (sub_pos.mpr htn_gt),
          Real.rpow_one]]
    ring
  have hc_pos : 0 < c := mul_pos (by linarith) (by linarith)
  rw [hct_eq, hG3, div_le_div_iff₀ (by positivity)
    (mul_pos (sq_pos_of_pos hτ_pos) (mul_pos (by linarith) (mul_pos (by linarith) hG1)))]
  nlinarith [mul_nonneg hψ_τ hG1.le, mul_nonneg (mul_nonneg hc_pos.le (sq_nonneg τ)) hG1.le,
    show c = (2 - α) * (1 - α) from rfl]

private lemma unif_sum_convGWeight_le {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn2 : 2 ≤ n) :
    let hN0 : 0 < N := by omega
    (∑ k ∈ Finset.Icc 1 (n - 1),
        convGWeight (uniformTemporalMesh hN0 zero_lt_one) α n k) ≤
      4 * kernelC (uniformTemporalMesh hN0 zero_lt_one) α n 0 := by
  intro hN0; let mesh := uniformTemporalMesh hN0 zero_lt_one
  let c0 := kernelC mesh α n 0; let d0 := kernelD mesh α n 0; let d1 := kernelD mesh α n 1
  have hn1 : 1 ≤ n := by omega
  have hd1_lt : d1 < d0 := unif_kernelD_one_lt_zero hN0 hα0 hα1 hn2
  have hΓ2_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hτα_pos : 0 < mesh.step n ^ α := Real.rpow_pos_of_pos (mesh.step_pos hn1) α
  have hc0_pos : 0 < c0 := by dsimp [c0]; rw [kernelC_zero_apply mesh hn1 hα1]; positivity
  have hd0_le_c0 : d0 ≤ c0 := by
    dsimp [d0, c0]; rw [kernelD_zero_apply mesh hn1 hα1, kernelC_zero_apply mesh hn1 hα1,
      show Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) by
        rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]]
    have h2α : 0 < 2 - α := by linarith
    rw [div_le_div_iff₀ (by positivity) (mul_pos hτα_pos hΓ2_pos)]
    nlinarith [mul_pos hτα_pos hΓ2_pos]
  have hρn : mesh.ratio n = 1 := uniformTemporalMesh_ratio hN0 zero_lt_one hn2
  have hct0 : kernelCTilde mesh α n 0 = (1 - splittingTheta α) * c0 + d1 / 2 := by
    rw [kernelCTilde_def]
    simp only [show 0 < n by omega, ↓reduceIte, Nat.sub_zero, show n ≠ 1 by omega, hρn]
    dsimp [c0, d1]; ring
  have hct_pos := kernelCTilde_pos mesh hα0 hα1 (n := n) (k := 1) hn1 le_rfl hn1
  have hlast : convGWeight mesh α n (n - 1) =
      c0 + d1 / 2 - kernelCTilde mesh α n 1 + (3 / 2 : ℝ) * d0 := by
    rw [convGWeight_def]; split_ifs <;> try omega
    rw [hρn, hct0]; dsimp [c0, d0, d1]; ring
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · rw [show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
      show (1 : ℕ) = 2 - 1 by rfl, hlast]; linarith [hct_pos, hd1_lt, hd0_le_c0, hc0_pos]
  · have hsp : (∑ k ∈ Finset.Icc 1 (n - 1), convGWeight mesh α n k) =
        (∑ k ∈ Finset.Icc 1 (n - 3), convGWeight mesh α n k) +
          convGWeight mesh α n (n - 2) + convGWeight mesh α n (n - 1) := by
      rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        show n - 2 = (n - 3) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        show n - 3 + 1 = n - 2 by omega, show n - 2 + 1 = n - 1 by omega]
    have hmid : convGWeight mesh α n (n - 2) =
        kernelCTilde mesh α n 1 - kernelCTilde mesh α n 2 + d0 := by
      rw [convGWeight_def]; split_ifs <;> try omega
      rw [hρn]; dsimp [d0]; norm_num
    have hrest : (∑ k ∈ Finset.Icc 1 (n - 3), convGWeight mesh α n k) =
        kernelCTilde mesh α n 2 - kernelCTilde mesh α n (n - 1) := by
      have hsub_eq : (∑ k ∈ Finset.Icc 1 (n - 3), convGWeight mesh α n k) =
          ∑ k ∈ Finset.Icc 1 (n - 3),
            (kernelCTilde mesh α n (n - k - 1) - kernelCTilde mesh α n (n - k)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2
          rw [convGWeight_def]; (split_ifs <;> try omega); rfl
      have hre : (∑ k ∈ Finset.Icc 1 (n - 3),
            (kernelCTilde mesh α n (n - k - 1) - kernelCTilde mesh α n (n - k))) =
          ∑ m ∈ Finset.Icc 2 (n - 2),
            (kernelCTilde mesh α n m - kernelCTilde mesh α n (m + 1)) :=
        Finset.sum_bij (fun k _ ↦ n - k - 1)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
          (fun m hm ↦ ⟨n - 1 - m, by simp only [Finset.mem_Icc] at hm ⊢; omega,
            by simp only [Finset.mem_Icc] at hm; omega⟩)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; congr 2; omega)
      rw [hsub_eq, hre, sum_Icc_sub_succ (kernelCTilde mesh α n) (by omega)]; congr 2; omega
    rw [hsp, hrest, hmid, hlast]; linarith [hct_pos, hd1_lt, hd0_le_c0, hc0_pos]

private lemma unif_paperC1Sq_bound {N : ℕ} (hN : 2 ≤ N) {α κ ε L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (_hκ : 0 < κ) (hε : 0 < ε) (_hL : 0 < L)
    (hN_large : κ * L ^ 2 * Real.Gamma (2 - α) / ε ^ 2 ≤ (N : ℝ) ^ α)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    let hN0 : 0 < N := by omega
    let mesh := uniformTemporalMesh hN0 zero_lt_one
    paperUnsummedC1Sq mesh α κ ε L n ≤
      (9 * Real.exp 16 * max 1 (Real.Gamma (1 - α)) * Real.Gamma (2 - α)) * (N : ℝ) ^ (-α) := by
  intro hN0 mesh; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hΓ1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hc0_eq : ∀ m, 1 ≤ m → kernelC mesh α m 0 = (N : ℝ) ^ α / Real.Gamma (2 - α) :=
    fun m hm ↦ unif_kernelC_zero_eq hN0 α hα1 hm
  have hden_ge : ∀ m, 1 ≤ m →
      (N : ℝ) ^ α / (2 * Real.Gamma (2 - α)) ≤
        kernelC mesh α m 0 - (κ * L ^ 2) / (2 * ε ^ 2) := fun m hm ↦ by
    rw [hc0_eq m hm]
    have hdiv : κ * L ^ 2 / ε ^ 2 ≤ (N : ℝ) ^ α / Real.Gamma (2 - α) :=
      (div_le_div_iff₀ (sq_pos_of_pos hε) hΓ2).mpr
        (by linarith [(div_le_iff₀ (sq_pos_of_pos hε)).mp hN_large])
    linarith [show (κ * L ^ 2) / (2 * ε ^ 2) = (1 / 2 : ℝ) * (κ * L ^ 2 / ε ^ 2) by ring,
      show (N : ℝ) ^ α / (2 * Real.Gamma (2 - α)) =
        (1 / 2 : ℝ) * ((N : ℝ) ^ α / Real.Gamma (2 - α)) by ring]
  have hN_neg : (N : ℝ) ^ (-α) = 1 / (N : ℝ) ^ α := by rw [Real.rpow_neg hN_pos.le, one_div]
  have hNα_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · rw [paperUnsummedC1Sq_def]; simp only [↓reduceIte]
    have hden1 := hden_ge 1 le_rfl; have hc1 := hc0_eq 1 le_rfl
    have hden1_pos : 0 < kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2) :=
      lt_of_lt_of_le (by positivity) hden1
    have hprod_ge := mul_le_mul hden1
      (by linarith : 4 * ((N : ℝ) ^ α / Real.Gamma (2 - α)) ≤ 4 * kernelC mesh α 1 0)
      (by positivity) hden1_pos.le
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ α :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hα0.le
    have h1 : 9 / ((kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2)) * (4 * kernelC mesh α 1 0)) ≤
        (9 * Real.Gamma (2 - α) ^ 2 / 2) * (N : ℝ) ^ (-α) := by
      calc _ ≤ 9 / (((N : ℝ) ^ α / (2 * Real.Gamma (2 - α))) *
                (4 * ((N : ℝ) ^ α / Real.Gamma (2 - α)))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod_ge
        _ = (9 * Real.Gamma (2 - α) ^ 2 / 2) / ((N : ℝ) ^ α * (N : ℝ) ^ α) := by
              field_simp [hΓ2.ne', hNα_pos.ne']; ring
        _ ≤ (9 * Real.Gamma (2 - α) ^ 2 / 2) / ((N : ℝ) ^ α * 1) := by gcongr
        _ = (9 * Real.Gamma (2 - α) ^ 2 / 2) * (N : ℝ) ^ (-α) := by rw [mul_one, hN_neg]; ring
    have hΓ_rel : Real.Gamma (2 - α) ≤ max 1 (Real.Gamma (1 - α)) := by
      rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
      exact (mul_le_of_le_one_left hΓ1.le (by linarith)).trans (le_max_right _ _)
    have hexp16 : (1 : ℝ) ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
    have hm1 : Real.Gamma (2 - α) / 2 ≤ Real.exp 16 * max 1 (Real.Gamma (1 - α)) := by nlinarith
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)); nlinarith
  · rw [paperUnsummedC1Sq_def]; simp only [show n ≠ 1 by omega, ↓reduceIte]
    have hden := hden_ge n (by omega); have hc := hc0_eq n (by omega)
    have htail := unif_kernelCTilde_tail_lower hN hα0 hα1 hn2 hnN
    have hd1 : 0 < kernelD mesh α n 1 := by
      have hp := kernelD_pos mesh hα0 hα1 (n := n) (k := n - 1) (by omega) (by omega) (by omega)
      rwa [show n - (n - 1) = 1 by omega] at hp
    have hρn : mesh.ratio n = 1 := uniformTemporalMesh_ratio hN0 zero_lt_one hn2
    have hsec_ge : 2 / Real.Gamma (1 - α) ≤ 4 * kernelCTilde mesh α n (n - 1) +
        (4 * kernelD mesh α n 1) / (mesh.ratio n * (1 + mesh.ratio n)) := by
      change 1 / (2 * Real.Gamma (1 - α)) ≤ kernelCTilde mesh α n (n - 1) at htail; rw [hρn]
      linarith [show (0 : ℝ) < (4 * kernelD mesh α n 1) / (1 * (1 + 1)) by positivity,
        show 4 * (1 / (2 * Real.Gamma (1 - α))) = 2 / Real.Gamma (1 - α) by ring]
    have hsumG := unif_sum_convGWeight_le hN hα0 hα1 hn2
    have hden_pos : 0 < kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2) :=
      lt_of_lt_of_le (by positivity) hden
    have hexp_le : Real.exp (2 * ∑ k ∈ Finset.Icc 1 (n - 1),
        convGWeight mesh α n k / (kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2))) ≤
        Real.exp 16 := Real.exp_le_exp.mpr <| by
      rw [← Finset.sum_div]
      have hdiv_le : (∑ k ∈ Finset.Icc 1 (n - 1), convGWeight mesh α n k) /
          (kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2)) ≤ 8 := by
        rw [div_le_iff₀ hden_pos, hc]
        linarith [show (N : ℝ) ^ α / (2 * Real.Gamma (2 - α)) =
          ((N : ℝ) ^ α / Real.Gamma (2 - α)) / 2 by ring]
      linarith
    have hpref_le : 9 / ((kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2)) *
        (4 * kernelCTilde mesh α n (n - 1) +
          (4 * kernelD mesh α n 1) / (mesh.ratio n * (1 + mesh.ratio n)))) ≤
        (9 * Real.Gamma (1 - α) * Real.Gamma (2 - α)) * (N : ℝ) ^ (-α) :=
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hden hsec_ge (by positivity) (by positivity))).trans_eq
        (by rw [hN_neg]; field_simp [hΓ1.ne', hΓ2.ne', hNα_pos.ne'])
    have hfac : Real.Gamma (1 - α) ≤ max 1 (Real.Gamma (1 - α)) := le_max_right _ _
    have hpos : 0 ≤ Real.Gamma (2 - α) * (N : ℝ) ^ (-α) * Real.exp 16 := by positivity
    exact (mul_le_mul hpref_le hexp_le (Real.exp_nonneg _) (by positivity)).trans (by nlinarith)

/-! ### 3. Telescoping Kernel Variation and $M = 2$ Counterexample -/

private lemma sum_Icc_le_swap {N : ℕ} (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n, f n k) =
      ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc k N, f n k := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      (∑ k ∈ Finset.Icc 1 n, f n k) = ∑ k ∈ Finset.Icc 1 N, (if k ≤ n then f n k else 0) :=
    fun n hn ↦ by
      have hnN := (Finset.mem_Icc.mp hn).2
      rw [← Finset.sum_filter, show (Finset.Icc 1 N).filter (· ≤ n) = Finset.Icc 1 n by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
  have h2 : ∀ k ∈ Finset.Icc 1 N,
      (∑ n ∈ Finset.Icc 1 N, (if k ≤ n then f n k else 0)) = ∑ n ∈ Finset.Icc k N, f n k :=
    fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [← Finset.sum_filter, show (Finset.Icc 1 N).filter (k ≤ ·) = Finset.Icc k N by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; exact Finset.sum_congr rfl h2

private lemma abel_sum_Icc {N : ℕ} (hN : 1 ≤ N) (W y : ℕ → ℝ) (hy0 : y 0 = 0) :
    (∑ k ∈ Finset.Icc 1 N, W k * (y k - y (k - 1))) =
      W N * y N + ∑ k ∈ Finset.Icc 1 (N - 1), (W k - W (k + 1)) * y k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction m with
  | zero => simp [hy0]
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih (by omega),
      show (1 + m) + 1 - 1 = 1 + m by omega, show 1 + m = (1 + m - 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), show 1 + m - 1 + 1 = 1 + m by omega]; ring

private noncomputable def unifW {N : ℕ} (hN : 0 < N) (α : ℝ) (k : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc k N, kernelB (uniformTemporalMesh hN zero_lt_one) α n (n - k)

private lemma unif_kernelB_cases {N : ℕ} (hN : 2 ≤ N) {α : ℝ} :
    let hN0 : 0 < N := by omega
    let mesh := uniformTemporalMesh hN0 zero_lt_one
    let c : ℕ → ℝ := fun m ↦ kernelC mesh α (m + 1) m
    let d : ℕ → ℝ := fun m ↦ kernelD mesh α (m + 1) m
    (∀ {n m : ℕ}, m < n → kernelC mesh α n m = c m) ∧
      (∀ {n m : ℕ}, m < n → kernelD mesh α n m = d m) ∧
      (kernelB mesh α 1 0 = c 0) ∧ (kernelB mesh α 2 1 = c 1 - d 1 / 2 - d 0 / 2) ∧
      (∀ {n : ℕ}, 3 ≤ n → kernelB mesh α n (n - 1) = c (n - 1) - d (n - 1) / 2) ∧
      (∀ {n : ℕ}, 2 ≤ n → kernelB mesh α n 0 = c 0 + d 1 / 2 + d 0 / 2) ∧
      (∀ {n : ℕ}, 2 ≤ n → kernelB mesh α (n + 1) 1 = c 1 + d 2 / 2 - d 1 / 2 - d 0 / 2) ∧
      (∀ {n m : ℕ}, 2 ≤ m → m + 2 ≤ n →
        kernelB mesh α n m = c m + d (m + 1) / 2 - d m / 2) := by
  intro hN0 mesh c d
  have hc_eq : ∀ {n m : ℕ}, m < n → kernelC mesh α n m = c m := fun hmn ↦ by
    dsimp [c]; rw [unif_kernelC_eq hN0 α hmn, unif_kernelC_eq hN0 α (Nat.lt_succ_self _)]
  have hd_eq : ∀ {n m : ℕ}, m < n → kernelD mesh α n m = d m := fun hmn ↦ by
    dsimp [d]; rw [unif_kernelD_eq hN0 α hmn, unif_kernelD_eq hN0 α (Nat.lt_succ_self _)]
  have hρ : ∀ k, 2 ≤ k → mesh.ratio k = 1 := fun k hk ↦
    uniformTemporalMesh_ratio hN0 zero_lt_one hk
  refine ⟨hc_eq, hd_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kernelB_def]; simp [c]
  · rw [kernelB_def, ite_eq_left (by omega)]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, hρ 2 le_rfl,
      hc_eq (by omega : 1 < 2), hd_eq (by omega : 1 < 2), hd_eq (by omega : 0 < 2)]; ring
  · intro n hn3; rw [kernelB_def, ite_eq_left (by omega)]; dsimp only
    rw [show n - (n - 1) = 1 by omega, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, hρ 2 le_rfl,
      hc_eq (by omega : n - 1 < n), hd_eq (by omega : n - 1 < n)]; ring
  · intro n hn; rw [kernelB_def, ite_eq_left (by omega)]; dsimp only
    rw [Nat.sub_zero, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      hρ n hn, hc_eq (by omega : 0 < n), hd_eq (by omega : 1 < n), hd_eq (by omega : 0 < n)]; ring
  · intro n hn; rw [kernelB_def, ite_eq_left (by omega)]; dsimp only
    rw [show n + 1 - 1 = n by omega, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hρ n hn,
      hρ (n + 1) (by omega), hc_eq (by omega : 1 < n + 1), hd_eq (by omega : 2 < n + 1),
      hd_eq (by omega : 1 < n + 1), hd_eq (by omega : 0 < n + 1)]; ring
  · intro n m hm hmn; rw [kernelB_def, ite_eq_left (by omega)]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), show n - (n - m) = m by omega,
      hρ (n - m) (by omega), hρ (n - m + 1) (by omega), hc_eq (by omega : m < n),
      hd_eq (by omega : m + 1 < n), hd_eq (by omega : m < n)]; ring

private lemma unif_c_sum_eq {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα1 : α < 1) (M : ℕ) :
    let hN0 : 0 < N := by omega
    let mesh := uniformTemporalMesh hN0 zero_lt_one
    (1 / (N : ℝ)) * ∑ m ∈ Finset.Icc 0 M, kernelC mesh α (m + 1) m =
      (((M + 1 : ℝ) * (1 / (N : ℝ))) ^ (1 - α)) / Real.Gamma (2 - α) := by
  intro hN0 mesh; have hτ_pos : 0 < (1 / (N : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr hN0)
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hterm : ∀ m ∈ Finset.Icc 0 M, (1 / (N : ℝ)) * kernelC mesh α (m + 1) m =
      (((m + 1 : ℝ) * (1 / (N : ℝ))) ^ (1 - α) - ((m : ℝ) * (1 / (N : ℝ))) ^ (1 - α)) /
        Real.Gamma (2 - α) := fun m _ ↦ by
    rw [unif_kernelC_eq hN0 α (Nat.lt_succ_self m)]; field_simp [hτ_pos.ne', hΓ2.ne']
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.range_succ_eq_Icc_zero]
  have ht := Finset.sum_range_sub (fun m : ℕ ↦ ((m : ℝ) * (1 / (N : ℝ))) ^ (1 - α)) (M + 1)
  simp only [Nat.cast_zero, zero_mul, Real.zero_rpow (by linarith : (1 : ℝ) - α ≠ 0), sub_zero,
    Nat.cast_add, Nat.cast_one] at ht
  rw [ht]

private lemma unif_W_int_eq {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα1 : α < 1) {k : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N - 1) :
    let hN0 : 0 < N := by omega
    let mesh := uniformTemporalMesh hN0 zero_lt_one
    unifW hN0 α k =
      (((N - k + 1 : ℕ) : ℝ) * (1 / (N : ℝ))) ^ (1 - α) / Real.Gamma (2 - α) +
        ((1 / (N : ℝ)) / 2) * kernelD mesh α (N - k + 2) (N - k + 1) := by
  intro hN0 mesh
  obtain ⟨_, _, _, _, _, hB_diag, hB_sub, hB_gen⟩ := unif_kernelB_cases hN (α := α)
  let c : ℕ → ℝ := fun m ↦ kernelC mesh α (m + 1) m
  let d : ℕ → ℝ := fun m ↦ kernelD mesh α (m + 1) m
  have hre : (∑ n ∈ Finset.Icc k N, kernelB mesh α n (n - k)) =
      ∑ m ∈ Finset.Icc 0 (N - k), kernelB mesh α (k + m) m :=
    Finset.sum_bij (fun n _ ↦ n - k)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
      (fun m hm ↦ ⟨k + m, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; congr 2; omega)
  have hI0 : Finset.Icc 0 (N - k) = insert 0 (insert 1 (Finset.Icc 2 (N - k))) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have htail : (∑ m ∈ Finset.Icc 2 (N - k), kernelB mesh α (k + m) m) =
      (∑ m ∈ Finset.Icc 2 (N - k), c m) + (d (N - k + 1) / 2 - d 2 / 2) := by
    have hterm : ∀ m ∈ Finset.Icc 2 (N - k),
        kernelB mesh α (k + m) m = c m + (d (m + 1) / 2 - d m / 2) := fun m hm ↦ by
      rw [hB_gen (Finset.mem_Icc.mp hm).1 (by omega)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]; congr 1
    rw [show (∑ m ∈ Finset.Icc 2 (N - k), (d (m + 1) / 2 - d m / 2)) =
        -∑ m ∈ Finset.Icc 2 (N - k), (d m / 2 - d (m + 1) / 2) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [sum_Icc_sub_succ (fun m ↦ d m / 2) (by omega)]; ring
  have h01 : (∑ m ∈ Finset.Icc 0 (N - k), kernelB mesh α (k + m) m) =
      kernelB mesh α k 0 + kernelB mesh α (k + 1) 1 +
        ∑ m ∈ Finset.Icc 2 (N - k), kernelB mesh α (k + m) m := by
    rw [hI0, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.add_zero, add_assoc]
  have hc_split :
      (∑ m ∈ Finset.Icc 0 (N - k), c m) = c 0 + c 1 + ∑ m ∈ Finset.Icc 2 (N - k), c m := by
    rw [hI0, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  have hsum_eq : (∑ n ∈ Finset.Icc k N, kernelB mesh α n (n - k)) =
      (∑ m ∈ Finset.Icc 0 (N - k), c m) + d (N - k + 1) / 2 := by
    rw [hre, h01, hB_diag hk2, hB_sub hk2, htail, hc_split]; ring
  dsimp [unifW]; rw [hsum_eq, mul_add, unif_c_sum_eq hN hα1 (N - k),
    show (((N - k : ℕ) : ℝ) + 1) = ((N - k + 1 : ℕ) : ℝ) by push_cast; rfl]
  dsimp [d]; ring

private lemma unifW_boundary_le {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let hN0 : 0 < N := by omega
    let mesh := uniformTemporalMesh hN0 zero_lt_one
    let W := unifW hN0 α
    let d : ℕ → ℝ := fun m ↦ kernelD mesh α (m + 1) m
    (∀ m : ℕ, 0 < d m) ∧ (∀ m : ℕ, d (m + 1) ≤ d m) ∧ (∀ m : ℕ, d m ≤ d 0) ∧
      ((1 / (N : ℝ)) * d 0 ≤ 1 / Real.Gamma (3 - α)) ∧
      (|W N| ≤ 1 / Real.Gamma (2 - α) + 1 / Real.Gamma (3 - α)) ∧
      (|W 1| ≤ 1 / Real.Gamma (2 - α) + 1 / (2 * Real.Gamma (3 - α))) := by
  intro hN0 mesh W d; let τ : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hτ_pos : 0 < τ := one_div_pos.mpr hN_pos
  have hτ_le1 : τ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ N)) hN_pos.le
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨_, hd_eq, hB1, hB2, hB3, hB_diag, _, _⟩ := unif_kernelB_cases hN (α := α)
  let c : ℕ → ℝ := fun m ↦ kernelC mesh α (m + 1) m
  have hd_pos : ∀ m : ℕ, 0 < d m := fun m ↦ by
    simpa [d] using kernelD_pos mesh hα0 hα1 (n := m + 1) (k := 1) (by omega) le_rfl (by omega)
  have hd_anti : ∀ m : ℕ, d (m + 1) ≤ d m := fun m ↦ by
    rcases m with _ | m
    · exact (hd_eq (by omega : 1 < 2)).symm.trans_le
        ((unif_kernelD_one_lt_zero hN0 hα0 hα1 le_rfl).le.trans_eq (hd_eq (by omega : 0 < 2)))
    · have h :=
        kernelD_dominance_step mesh hα0 hα1 (n := m + 3) (k := 1) (by omega) le_rfl (by omega)
      rw [show m + 3 - 1 = m + 2 by omega, show (m + 2) - 1 = m + 1 by omega] at h
      exact (hd_eq (by omega : m + 1 + 1 < m + 3)).symm.trans_le
        (h.trans_eq (hd_eq (by omega : m + 1 < m + 2)))
  have hd_le_d0 : ∀ m : ℕ, d m ≤ d 0 := fun m ↦ by
    induction m with | zero => exact le_rfl | succ m ih => exact (hd_anti m).trans ih
  have hd0_τ : τ * d 0 ≤ 1 / Real.Gamma (3 - α) := by
    dsimp [d]
    rw [kernelD_zero_apply mesh le_rfl hα1, uniformTemporalMesh_step hN0 zero_lt_one le_rfl]
    change τ * (α / (τ ^ α * Real.Gamma (3 - α))) ≤ _
    have hτ_le1' : τ ^ (1 - α) ≤ 1 := Real.rpow_le_one hτ_pos.le hτ_le1 (by linarith)
    rw [show τ * (α / (τ ^ α * Real.Gamma (3 - α))) =
          α * (τ / τ ^ α) / Real.Gamma (3 - α) by ring,
      show τ / τ ^ α = τ ^ (1 - α) by
        rw [sub_eq_add_neg, Real.rpow_add hτ_pos, Real.rpow_one, Real.rpow_neg hτ_pos.le,
          div_eq_mul_inv]]
    exact div_le_div_of_nonneg_right (by nlinarith) hΓ3.le
  have hc0_pos : 0 < c 0 := by
    dsimp [c]; rw [kernelC_zero_apply mesh le_rfl hα1]
    have hs := Real.rpow_pos_of_pos (mesh.step_pos le_rfl) α; positivity
  have hWN_le : |W N| ≤ 1 / Real.Gamma (2 - α) + 1 / Real.Gamma (3 - α) := by
    have hWN : W N = τ * (c 0 + d 1 / 2 + d 0 / 2) := by
      dsimp [W, unifW]; rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, hB_diag hN]
    rw [hWN, abs_of_nonneg (mul_nonneg hτ_pos.le (by linarith [hd_pos 0, hd_pos 1, hc0_pos]))]
    have hc_le1 : τ * c 0 ≤ 1 / Real.Gamma (2 - α) := by
      have h1 := unif_c_sum_eq hN hα1 0
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, zero_add, one_mul] at h1
      rw [h1]; exact div_le_div_of_nonneg_right
        (Real.rpow_le_one hτ_pos.le hτ_le1 (by linarith)) hΓ2.le
    nlinarith [hd_anti 0]
  have hW1_le : |W 1| ≤ 1 / Real.Gamma (2 - α) + 1 / (2 * Real.Gamma (3 - α)) := by
    have hW1_sp : W 1 = τ * c 0 + τ * (c 1 - d 1 / 2) - (τ / 2) * d 0 +
        τ * ∑ n ∈ Finset.Icc 3 N, (c (n - 1) - d (n - 1) / 2) := by
      dsimp [W, unifW]
      have hI1 : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.sub_self,
        show 2 - 1 = 1 by rfl, hB1, hB2,
        Finset.sum_congr rfl fun n hn ↦ hB3 (Finset.mem_Icc.mp hn).1]; ring
    have hcm_pos : ∀ m : ℕ, 1 ≤ m → 0 < c m - d m / 2 := fun m hm ↦ by
      have hct := kernelCTilde_pos mesh hα0 hα1 (n := m + 1) (k := 1) (by omega) le_rfl (by omega)
      rw [show m + 1 - 1 = m by omega, kernelCTilde_def] at hct
      simp only [show m < m + 1 by omega, ↓reduceIte, show m + 1 - m = 1 by omega,
        show m + 1 ≠ 1 by omega] at hct
      rw [uniformTemporalMesh_ratio hN0 zero_lt_one le_rfl, show m + 1 - 1 = m by omega] at hct
      change 0 < c m - d m / (1 + 1) at hct; linarith
    have hW1_lo : -(τ / 2) * d 0 ≤ W 1 := by
      rw [hW1_sp]
      have hsum : 0 ≤ ∑ n ∈ Finset.Icc 3 N, (c (n - 1) - d (n - 1) / 2) := Finset.sum_nonneg
        fun n hn ↦ (hcm_pos (n - 1) (by have := (Finset.mem_Icc.mp hn).1; omega)).le
      nlinarith [hc0_pos, hcm_pos 1 le_rfl]
    have hW1_hi : W 1 ≤ 1 / Real.Gamma (2 - α) := by
      have hup : W 1 ≤ τ * ∑ m ∈ Finset.Icc 0 (N - 1), c m := by
        rw [hW1_sp]
        have hI0 : Finset.Icc 0 (N - 1) = insert 0 (insert 1 (Finset.Icc 2 (N - 1))) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hre : (∑ n ∈ Finset.Icc 3 N, c (n - 1)) = ∑ m ∈ Finset.Icc 2 (N - 1), c m :=
          Finset.sum_bij (fun n _ ↦ n - 1)
            (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
            (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun m hm ↦ ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega,
              Nat.add_sub_cancel m 1⟩) (fun _ _ ↦ rfl)
        rw [hI0, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← hre,
          Finset.sum_sub_distrib]
        have hd_sum_nn : 0 ≤ τ * ∑ n ∈ Finset.Icc 3 N, (d (n - 1) / 2) :=
          mul_nonneg hτ_pos.le (Finset.sum_nonneg fun n _ ↦ div_nonneg (hd_pos _).le two_pos.le)
        nlinarith [mul_nonneg (by positivity : 0 ≤ τ / 2) (hd_pos 1).le,
          mul_nonneg (by positivity : 0 ≤ τ / 2) (hd_pos 0).le]
      have htot := unif_c_sum_eq hN hα1 (N - 1)
      have hN_eq : (((N - 1 : ℕ) : ℝ) + 1) * τ = 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [τ]; field_simp [hN_pos.ne']; ring
      rw [hN_eq, Real.one_rpow] at htot; linarith
    have hhalf : τ / 2 * d 0 ≤ 1 / (2 * Real.Gamma (3 - α)) := by
      linarith [show 1 / (2 * Real.Gamma (3 - α)) = (1 / Real.Gamma (3 - α)) / 2 by ring,
        show τ / 2 * d 0 = (τ * d 0) / 2 by ring]
    exact abs_le.mpr ⟨by linarith [show (0 : ℝ) < 1 / Real.Gamma (2 - α) by positivity],
      by linarith [show (0 : ℝ) < 1 / (2 * Real.Gamma (3 - α)) by positivity]⟩
  exact ⟨hd_pos, hd_anti, hd_le_d0, hd0_τ, hWN_le, hW1_le⟩

private lemma unifW_variation_le {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let hN0 : 0 < N := by omega
    |unifW hN0 α N| +
        ∑ k ∈ Finset.Icc 1 (N - 1), |unifW hN0 α k - unifW hN0 α (k + 1)| ≤
      6 / Real.Gamma (2 - α) + 4 / Real.Gamma (3 - α) := by
  intro hN0
  let mesh := uniformTemporalMesh hN0 zero_lt_one; let W := unifW hN0 α; let τ : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hτ_pos : 0 < τ := one_div_pos.mpr hN_pos
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  let d : ℕ → ℝ := fun m ↦ kernelD mesh α (m + 1) m
  obtain ⟨hd_pos, hd_anti, hd_le_d0, hd0_τ, hWN_le, hW1_le⟩ := unifW_boundary_le hN hα0 hα1
  let g2 : ℝ := 1 / Real.Gamma (2 - α); let g3 : ℝ := 1 / Real.Gamma (3 - α)
  have hd_half : τ / 2 * d 0 ≤ g3 / 2 := by
    change (1 / (N : ℝ)) * d 0 ≤ g3 at hd0_τ
    linarith [show τ / 2 * d 0 = ((1 / (N : ℝ)) * d 0) / 2 by dsimp [τ]; ring]
  have hWk_le : ∀ {k : ℕ}, 2 ≤ k → k ≤ N - 1 → |W k| ≤ g2 + g3 / 2 := fun {k} hk2 hkN ↦ by
    rw [show W k = _ from unif_W_int_eq hN hα1 hk2 hkN]
    change |(((N - k + 1 : ℕ) : ℝ) * τ) ^ (1 - α) / Real.Gamma (2 - α) +
        (τ / 2) * d (N - k + 1)| ≤ _
    rw [abs_of_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (hd_pos _).le))]
    have hlen_le1 : ((N - k + 1 : ℕ) : ℝ) * τ ≤ 1 := by
      dsimp [τ]; rw [mul_one_div, div_le_one hN_pos]; exact_mod_cast (by omega : N - k + 1 ≤ N)
    have hpow_div : (((N - k + 1 : ℕ) : ℝ) * τ) ^ (1 - α) / Real.Gamma (2 - α) ≤ g2 :=
      div_le_div_of_nonneg_right (Real.rpow_le_one (by positivity) hlen_le1 (by linarith)) hΓ2.le
    linarith [mul_le_mul_of_nonneg_left (hd_le_d0 (N - k + 1)) (by positivity : 0 ≤ τ / 2)]
  have hWN_g : |W N| ≤ g2 + g3 := hWN_le
  have hW1_g : |W 1| ≤ g2 + g3 / 2 := by
    simpa only [show 1 / (2 * Real.Gamma (3 - α)) = g3 / 2 by dsimp [g3]; ring] using hW1_le
  rw [show 6 / Real.Gamma (2 - α) + 4 / Real.Gamma (3 - α) = 6 * g2 + 4 * g3 by
    dsimp [g2, g3]; ring]
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
    have hg2 : 0 ≤ g2 := by positivity
    have hg3 : 0 ≤ g3 := by positivity
    simpa only [show (1 : ℕ) + 1 = 2 by rfl] using
      (by linarith [abs_sub (W 1) (W 2), hWN_g, hW1_g] : |W 2| + |W 1 - W 2| ≤ 6 * g2 + 4 * g3)
  · have hsplit_ends : (∑ k ∈ Finset.Icc 1 (N - 1), |W k - W (k + 1)|) =
        |W 1 - W 2| + (∑ k ∈ Finset.Icc 2 (N - 2), |W k - W (k + 1)|) + |W (N - 1) - W N| := by
      have h1 : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), show N - 1 = (N - 2) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega), show N - 2 + 1 = N - 1 by omega,
        show N - 1 + 1 = N by omega, add_assoc]
    let A : ℕ → ℝ := fun k ↦ (((N - k + 1 : ℕ) : ℝ) * τ) ^ (1 - α) / Real.Gamma (2 - α)
    let B : ℕ → ℝ := fun k ↦ (τ / 2) * d (N - k + 1)
    have hmid_sum : (∑ k ∈ Finset.Icc 2 (N - 2), |W k - W (k + 1)|) ≤
        (A 2 - A (N - 1)) + (B (N - 1) - B 2) := by
      have hA_tele : (∑ k ∈ Finset.Icc 2 (N - 2), (A k - A (k + 1))) = A 2 - A (N - 1) := by
        rw [sum_Icc_sub_succ A (by omega), show N - 2 + 1 = N - 1 by omega]
      have hB_tele : (∑ k ∈ Finset.Icc 2 (N - 2), (B (k + 1) - B k)) = B (N - 1) - B 2 := by
        rw [show (∑ k ∈ Finset.Icc 2 (N - 2), (B (k + 1) - B k)) =
            -∑ k ∈ Finset.Icc 2 (N - 2), (B k - B (k + 1)) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [sum_Icc_sub_succ B (by omega), show N - 2 + 1 = N - 1 by omega]; ring
      rw [← hA_tele, ← hB_tele, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk2, hkN2⟩ := Finset.mem_Icc.mp hk
      have hA_anti : A (k + 1) ≤ A k := div_le_div_of_nonneg_right (Real.rpow_le_rpow
        (by positivity) (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : N - (k + 1) + 1 ≤ N - k + 1)) hτ_pos.le)
        (by linarith)) hΓ2.le
      have hB_mono : B k ≤ B (k + 1) := mul_le_mul_of_nonneg_left
        (by rw [show N - k + 1 = (N - (k + 1) + 1) + 1 by omega]; exact hd_anti _) (by positivity)
      have htri := abs_sub (A k - A (k + 1)) (B (k + 1) - B k)
      rw [abs_of_nonneg (sub_nonneg.mpr hA_anti), abs_of_nonneg (sub_nonneg.mpr hB_mono)] at htri
      have hWk := unif_W_int_eq hN hα1 hk2 (by omega)
      have hWk1 := unif_W_int_eq hN hα1 (show 2 ≤ k + 1 by omega) (by omega)
      change W k = A k + B k at hWk; change W (k + 1) = A (k + 1) + B (k + 1) at hWk1
      rwa [hWk, hWk1, show (A k + B k) - (A (k + 1) + B (k + 1)) =
        (A k - A (k + 1)) - (B (k + 1) - B k) by ring]
    have hA2_le : A 2 ≤ g2 := div_le_div_of_nonneg_right (Real.rpow_le_one (by positivity) (by
      dsimp [τ]; rw [mul_one_div, div_le_one hN_pos]; exact_mod_cast (by omega : N - 2 + 1 ≤ N))
      (by linarith)) hΓ2.le
    have hAN1_nn : 0 ≤ A (N - 1) := by dsimp [A]; positivity
    have hB2_nn : 0 ≤ B 2 := mul_nonneg (by positivity) (hd_pos _).le
    have hBN1_le : B (N - 1) ≤ g3 / 2 :=
      (mul_le_mul_of_nonneg_left (hd_le_d0 _) (by positivity)).trans hd_half
    rw [hsplit_ends]
    linarith [hWN_g, hW1_g, hWk_le le_rfl (by omega), hWk_le (by omega : 2 ≤ N - 1) le_rfl,
      abs_sub (W 1) (W 2), abs_sub (W (N - 1)) (W N)]

private lemma m2_eval_compactAvg (w : ZeroBoundaryGridVec 2) :
    interiorVecEquiv 2 (compactAvgOp 2 w) 0 = (5 / 6 : ℝ) * interiorVecEquiv 2 w 0 := by
  rw [interiorVecEquiv_compactAvgOp, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.compactAvgMatrix_apply]; simp only [↓reduceIte]

private lemma m2_eval_secondDiff (w : ZeroBoundaryGridVec 2) :
    interiorVecEquiv 2 (secondDiffOp 2 (spatialStep 0 1 2) w) 0 =
      -8 * interiorVecEquiv 2 w 0 := by
  have hh : spatialStep 0 1 2 = 1 / 2 := by rw [spatialStep_def]; norm_num
  rw [interiorVecEquiv_secondDiffOp, Pi.neg_apply, hh, Matrix.dirichletLaplacian1D_def,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.poissonTridiag_apply]; simp; ring

private lemma m2_ext {x y : ZeroBoundaryGridVec 2}
    (h0 : interiorVecEquiv 2 x 0 = interiorVecEquiv 2 y 0) : x = y :=
  (interiorVecEquiv 2).injective (funext fun i ↦ by
    have : i = 0 := Fin.ext (by omega : i.1 = 0); rw [this, h0])

private lemma m2_scheme_iff {N : ℕ} (hN : 0 < N) (α : ℝ) (uInit : ZeroBoundaryGridVec 2)
    (u v : ℕ → ZeroBoundaryGridVec 2) :
    IsReactionTFCHSchemeSolution (uniformTemporalMesh hN zero_lt_one) α 1 1
        (spatialStep 0 1 2) (fun y ↦ -(Real.pi ^ 2) * y) uInit u v ↔
      interiorVecEquiv 2 (u 0) 0 = interiorVecEquiv 2 uInit 0 ∧
        ∀ n, 1 ≤ n → n ≤ N →
          (5 / 6 : ℝ) * discreteCaputoL2 (uniformTemporalMesh hN zero_lt_one) α
                (fun k ↦ interiorVecEquiv 2 (u k) 0) n =
              (8 * (Real.pi ^ 2 - 48 / 5)) * interiorVecEquiv 2 (u n) 0 ∧
            interiorVecEquiv 2 (v n) 0 = (48 / 5 : ℝ) * interiorVecEquiv 2 (u n) 0 := by
  let mesh := uniformTemporalMesh hN zero_lt_one
  have heq_ext : ∀ x y : ZeroBoundaryGridVec 2,
      x = y ↔ interiorVecEquiv 2 x 0 = interiorVecEquiv 2 y 0 := fun _ _ ↦
    ⟨congrArg (interiorVecEquiv 2 · 0), m2_ext⟩
  have hcap_coord : ∀ n, interiorVecEquiv 2 (discreteCaputoL2 mesh α u n) 0 =
      discreteCaputoL2 mesh α (fun k ↦ interiorVecEquiv 2 (u k) 0) n := fun n ↦ by
    rw [discreteCaputoL2_def, discreteCaputoL2_real_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [backDiff_apply, backDiff_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_sub]; rfl
  rw [isReactionTFCHSchemeSolution_iff]; simp only [heq_ext (u 0) uInit]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  rw [heq_ext (compactAvgOp 2 _) _, heq_ext (compactAvgOp 2 (v n)) _,
    m2_eval_compactAvg, hcap_coord, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, m2_eval_secondDiff, m2_eval_secondDiff,
    interiorVecEquiv_mapReactionGrid, m2_eval_compactAvg, map_neg, Pi.neg_apply,
    m2_eval_secondDiff]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> linarith

private lemma m2_unique_sol {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hB_large : ∀ n, 1 ≤ n → n ≤ N →
      (48 / 5 : ℝ) * (Real.pi ^ 2 - 48 / 5) <
        kernelB (uniformTemporalMesh hN zero_lt_one) α n 0)
    (uInit : ZeroBoundaryGridVec 2) :
    let mesh := uniformTemporalMesh hN zero_lt_one
    let h := spatialStep 0 1 2
    let f : ℝ → ℝ := fun y ↦ -(Real.pi ^ 2) * y
    (∃ u v : ℕ → ZeroBoundaryGridVec 2, IsReactionTFCHSchemeSolution mesh α 1 1 h f uInit u v) ∧
      ∀ u₁ v₁ u₂ v₂,
        IsReactionTFCHSchemeSolution mesh α 1 1 h f uInit u₁ v₁ →
        IsReactionTFCHSchemeSolution mesh α 1 1 h f uInit u₂ v₂ →
        ∀ n ≤ N, u₁ n = u₂ n ∧ (1 ≤ n → v₁ n = v₂ n) := by
  intro mesh h f; let K : ℝ := 8 * (Real.pi ^ 2 - 48 / 5)
  have hden_pos : ∀ n, 1 ≤ n → n ≤ N → 0 < (5 / 6 : ℝ) * kernelB mesh α n 0 - K :=
    fun n hn1 hnN ↦ by have := hB_large n hn1 hnN; dsimp [K]; linarith
  have hcap_split : ∀ (y : ℕ → ℝ) (n : ℕ), 1 ≤ n →
      discreteCaputoL2 mesh α y n = kernelB mesh α n 0 * y n -
        (kernelB mesh α n 0 * y (n - 1) - ∑ k ∈ Finset.Icc 1 (n - 1),
          kernelB mesh α n (n - k) * backDiff y k) := fun y n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [discreteCaputoL2_real_apply, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
      Nat.sub_self, show m + 1 - 1 = m by omega, backDiff_apply,
      show m + 1 - 1 = m by omega]; ring
  have hex : ∀ m ≤ N, ∃ y : ℕ → ℝ, y 0 = interiorVecEquiv 2 uInit 0 ∧
      ∀ n, 1 ≤ n → n ≤ m → (5 / 6 : ℝ) * discreteCaputoL2 mesh α y n = K * y n := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨fun _ ↦ interiorVecEquiv 2 uInit 0, rfl, fun n hn _ ↦ by omega⟩
    | succ m ih =>
      intro hmN; obtain ⟨y, hy0, hy_eq⟩ := ih (by omega)
      let R : ℝ := kernelB mesh α (m + 1) 0 * y m -
        ∑ k ∈ Finset.Icc 1 m, kernelB mesh α (m + 1) (m + 1 - k) * backDiff y k
      let yNext : ℝ := ((5 / 6 : ℝ) * R) / ((5 / 6 : ℝ) * kernelB mesh α (m + 1) 0 - K)
      let y' : ℕ → ℝ := fun j ↦ if j = m + 1 then yNext else y j
      refine ⟨y', by simp [y', hy0], fun n hn1 hnm1 ↦ ?_⟩
      by_cases hneq : n = m + 1
      · subst hneq
        have hcap' : discreteCaputoL2 mesh α y' (m + 1) =
            kernelB mesh α (m + 1) 0 * yNext - R := by
          rw [hcap_split y' (m + 1) (by omega), show m + 1 - 1 = m by omega]
          have hsum : (∑ k ∈ Finset.Icc 1 m, kernelB mesh α (m + 1) (m + 1 - k) * backDiff y' k) =
              ∑ k ∈ Finset.Icc 1 m, kernelB mesh α (m + 1) (m + 1 - k) * backDiff y k :=
            Finset.sum_congr rfl fun k hk ↦ by
              have := (Finset.mem_Icc.mp hk).2
              simp [backDiff_apply, y', show k ≠ m + 1 by omega, show k - 1 ≠ m + 1 by omega]
          simp only [y', ↓reduceIte, show m ≠ m + 1 by omega, hsum, R]
        rw [hcap', show y' (m + 1) = yNext by simp [y']]; dsimp only [yNext]
        have hden_ne := (hden_pos (m + 1) (by omega) hmN).ne'
        have h56 : 5 * kernelB mesh α (m + 1) 0 - 6 * K ≠ 0 := fun he ↦ hden_ne (by linarith)
        field_simp [hden_ne, h56]; ring
      · have hcap_eq : discreteCaputoL2 mesh α y' n = discreteCaputoL2 mesh α y n := by
          rw [discreteCaputoL2_real_apply, discreteCaputoL2_real_apply]
          exact Finset.sum_congr rfl fun k hk ↦ by
            have := (Finset.mem_Icc.mp hk).2
            simp [backDiff_apply, y', show k ≠ m + 1 by omega, show k - 1 ≠ m + 1 by omega]
        rw [hcap_eq, show y' n = y n by simp [y', hneq]]; exact hy_eq n hn1 (by omega)
  obtain ⟨y, hy0, hy_eq⟩ := hex N le_rfl
  refine ⟨⟨fun n ↦ (interiorVecEquiv 2).symm (fun _ ↦ y n),
      fun n ↦ (interiorVecEquiv 2).symm (fun _ ↦ (48 / 5 : ℝ) * y n),
      (m2_scheme_iff hN α uInit _ _).mpr (by
        simp only [LinearEquiv.apply_symm_apply, hy0]
        exact ⟨trivial, fun n hn1 hnN ↦ ⟨hy_eq n hn1 hnN, by simp⟩⟩)⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ h1_raw h2_raw n
  have h1 := (m2_scheme_iff hN α uInit u₁ v₁).mp h1_raw
  have h2 := (m2_scheme_iff hN α uInit u₂ v₂).mp h2_raw
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · exact ⟨m2_ext (h1.1.trans h2.1.symm), fun h0 ↦ absurd h0 (by omega)⟩
    · obtain ⟨hu1_eq, hv1_eq⟩ := h1.2 n hn1 hnN; obtain ⟨hu2_eq, hv2_eq⟩ := h2.2 n hn1 hnN
      change (5 / 6 : ℝ) * discreteCaputoL2 mesh α (fun k ↦ interiorVecEquiv 2 (u₁ k) 0) n =
          K * interiorVecEquiv 2 (u₁ n) 0 at hu1_eq
      change (5 / 6 : ℝ) * discreteCaputoL2 mesh α (fun k ↦ interiorVecEquiv 2 (u₂ k) 0) n =
          K * interiorVecEquiv 2 (u₂ n) 0 at hu2_eq
      rw [hcap_split _ n hn1] at hu1_eq hu2_eq
      have hprev : interiorVecEquiv 2 (u₁ (n - 1)) 0 = interiorVecEquiv 2 (u₂ (n - 1)) 0 :=
        congrArg (interiorVecEquiv 2 · 0) (ih (n - 1) (by omega) (by omega)).1
      have hhist : (∑ k ∈ Finset.Icc 1 (n - 1), kernelB mesh α n (n - k) *
            backDiff (fun k ↦ interiorVecEquiv 2 (u₁ k) 0) k) =
          ∑ k ∈ Finset.Icc 1 (n - 1), kernelB mesh α n (n - k) *
            backDiff (fun k ↦ interiorVecEquiv 2 (u₂ k) 0) k :=
        Finset.sum_congr rfl fun k hk ↦ by
          have := (Finset.mem_Icc.mp hk).2
          rw [backDiff_apply, backDiff_apply,
            congrArg (interiorVecEquiv 2 · 0) (ih k (by omega) (by omega)).1,
            congrArg (interiorVecEquiv 2 · 0) (ih (k - 1) (by omega) (by omega)).1]
      have hdiff_zero : ((5 / 6 : ℝ) * kernelB mesh α n 0 - K) *
          (interiorVecEquiv 2 (u₁ n) 0 - interiorVecEquiv 2 (u₂ n) 0) = 0 := by
        rw [hprev, hhist] at hu1_eq; linarith
      have hy_eq_n :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff_zero).resolve_left (hden_pos n hn1 hnN).ne')
      exact ⟨m2_ext hy_eq_n, fun _ ↦ m2_ext (by rw [hv1_eq, hv2_eq, hy_eq_n])⟩

private lemma m2_max_error_lower {N : ℕ} (hN2 : 2 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u v : ℕ → ZeroBoundaryGridVec 2}
    (hsol : IsReactionTFCHSchemeSolution (uniformTemporalMesh (by omega : 0 < N) zero_lt_one)
      α 1 1 (spatialStep 0 1 2) (fun y ↦ -(Real.pi ^ 2) * y)
      (sampleZeroBoundaryGrid 0 1 2 (fun x ↦ Real.sin (Real.pi * x))) u v) :
    ∃ k₀ ∈ Finset.Icc 1 N,
      (8 * (Real.pi ^ 2 - 48 / 5) / Real.sqrt 2) /
          (8 * (Real.pi ^ 2 - 48 / 5) +
            (5 / 6 : ℝ) * (6 / Real.Gamma (2 - α) + 4 / Real.Gamma (3 - α))) ≤
        gridNorm (spatialStep 0 1 2)
          (sampleZeroBoundaryGrid 0 1 2 (fun x ↦ Real.sin (Real.pi * x)) - u k₀) := by
  have hN : 0 < N := by omega
  let mesh := uniformTemporalMesh hN zero_lt_one
  let uInit := sampleZeroBoundaryGrid 0 1 2 (fun x ↦ Real.sin (Real.pi * x))
  let K : ℝ := 8 * (Real.pi ^ 2 - 48 / 5); have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hK_pos : 0 < K := by dsimp [K]; nlinarith
  have huInit_1 : interiorVecEquiv 2 uInit 0 = 1 := by
    dsimp [uInit]; rw [interiorVecEquiv_sampleZeroBoundaryGrid, spatialNode_def, spatialStep_def]
    norm_num [← div_eq_mul_one_div, Real.sin_pi_div_two]
  let y : ℕ → ℝ := fun n ↦ interiorVecEquiv 2 (u n) 0; let η : ℕ → ℝ := fun n ↦ 1 - y n
  have heq_y := (m2_scheme_iff hN α uInit u v).mp hsol
  have hη0 : η 0 = 0 := by dsimp [η, y]; rw [heq_y.1, huInit_1, sub_self]
  have hcap_η : ∀ n, 1 ≤ n → n ≤ N →
      K = K * η n - (5 / 6 : ℝ) * discreteCaputoL2 mesh α η n := fun n hn1 hnN ↦ by
    have h1 : discreteCaputoL2 mesh α η n = -discreteCaputoL2 mesh α y n := by
      rw [discreteCaputoL2_real_apply, discreteCaputoL2_real_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [backDiff_apply, backDiff_apply]; dsimp [η]; ring
    have hu_eq := (heq_y.2 n hn1 hnN).1; rw [h1]; dsimp [η, K] at *; linarith
  let τ : ℝ := 1 / (N : ℝ); have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let M_err : ℝ := (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) (fun k ↦ |η k|)
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
    Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hN) (fun k ↦ |η k|)
  have hη_le : ∀ k ∈ Finset.Icc 1 N, |η k| ≤ M_err := fun k hk ↦ Finset.le_sup' (fun k ↦ |η k|) hk
  have hsum_eq : K = τ * K * (∑ n ∈ Finset.Icc 1 N, η n) -
      (5 / 6 : ℝ) * ∑ n ∈ Finset.Icc 1 N, τ * discreteCaputoL2 mesh α η n := by
    have hsum_K : (∑ _ ∈ Finset.Icc 1 N, τ * K) = K := by
      rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
      dsimp [τ]; field_simp [hN_pos.ne']
    calc K = ∑ _ ∈ Finset.Icc 1 N, τ * K := hsum_K.symm
      _ = ∑ n ∈ Finset.Icc 1 N,
            (τ * K * η n - (5 / 6 : ℝ) * (τ * discreteCaputoL2 mesh α η n)) :=
          Finset.sum_congr rfl fun n hn ↦ by
            have hc := hcap_η n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
            linear_combination τ * hc
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hterm1 : |τ * K * ∑ n ∈ Finset.Icc 1 N, η n| ≤ K * M_err := by
    rw [abs_mul, abs_of_pos (mul_pos (one_div_pos.mpr hN_pos) hK_pos)]
    have hs2 : ∑ n ∈ Finset.Icc 1 N, |η n| ≤ (N : ℝ) * M_err :=
      (Finset.sum_le_sum fun k hk ↦ hη_le k hk).trans_eq (by
        rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul])
    calc _ ≤ τ * K * ((N : ℝ) * M_err) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hs2) (by positivity)
      _ = K * M_err := by dsimp [τ]; field_simp [hN_pos.ne']
  let W := unifW hN α
  have hcap_swap : (∑ n ∈ Finset.Icc 1 N, τ * discreteCaputoL2 mesh α η n) =
      W N * η N + ∑ k ∈ Finset.Icc 1 (N - 1), (W k - W (k + 1)) * η k := by
    have hs1 : (∑ n ∈ Finset.Icc 1 N, τ * discreteCaputoL2 mesh α η n) = ∑ n ∈ Finset.Icc 1 N,
        ∑ k ∈ Finset.Icc 1 n, (τ * kernelB mesh α n (n - k)) * backDiff η k :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [discreteCaputoL2_real_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc k N,
          (τ * kernelB mesh α n (n - k)) * backDiff η k) =
        ∑ k ∈ Finset.Icc 1 N, W k * (η k - η (k - 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← Finset.sum_mul, backDiff_apply, ← Finset.mul_sum]; rfl
    rw [hs1, sum_Icc_le_swap, hs2, abel_sum_Icc hN W η hη0]
  let C_tv : ℝ := 6 / Real.Gamma (2 - α) + 4 / Real.Gamma (3 - α)
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hterm2 : |∑ n ∈ Finset.Icc 1 N, τ * discreteCaputoL2 mesh α η n| ≤ C_tv * M_err := by
    rw [hcap_swap]; have hM_nn : 0 ≤ M_err := (abs_nonneg _).trans (hη_le k₀ hk₀_mem)
    have htri : |W N * η N + ∑ k ∈ Finset.Icc 1 (N - 1), (W k - W (k + 1)) * η k| ≤
        |W N| * |η N| + ∑ k ∈ Finset.Icc 1 (N - 1), |W k - W (k + 1)| * |η k| :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_mul])
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])))
    have hbd1 := mul_le_mul_of_nonneg_left (hη_le N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩))
      (abs_nonneg (W N))
    have hbd2 : ∑ k ∈ Finset.Icc 1 (N - 1), |W k - W (k + 1)| * |η k| ≤
        (∑ k ∈ Finset.Icc 1 (N - 1), |W k - W (k + 1)|) * M_err := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (hη_le k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩)) (abs_nonneg _)
    have hC_tv_nn : 0 ≤ C_tv := by dsimp [C_tv]; positivity
    exact htri.trans (by nlinarith [unifW_variation_le hN2 hα0 hα1, hbd1, hbd2, hM_nn])
  have hM_ge : K / (K + (5 / 6 : ℝ) * C_tv) ≤ M_err := by
    have hCtv_pos : 0 < C_tv := by dsimp [C_tv]; positivity
    rw [div_le_iff₀ (by positivity)]
    have h1 : K ≤ |τ * K * ∑ n ∈ Finset.Icc 1 N, η n| +
        (5 / 6 : ℝ) * |∑ n ∈ Finset.Icc 1 N, τ * discreteCaputoL2 mesh α η n| := by
      calc _ = |τ * K * ∑ n ∈ Finset.Icc 1 N, η n -
              (5 / 6 : ℝ) * ∑ n ∈ Finset.Icc 1 N, τ * discreteCaputoL2 mesh α η n| := by
            rw [← hsum_eq, abs_of_pos hK_pos]
        _ ≤ _ := (abs_sub _ _).trans_eq (by
            rw [abs_mul (5 / 6 : ℝ), abs_of_pos (by positivity : (0 : ℝ) < 5 / 6)])
    nlinarith [hterm1, hterm2]
  have hgn_eq : gridNorm (spatialStep 0 1 2) (uInit - u k₀) = |η k₀| / Real.sqrt 2 := by
    rw [gridNorm_def, gridInner_def,
      show spatialStep 0 1 2 = 1 / 2 by rw [spatialStep_def]; norm_num,
      dotProduct, Fin.sum_univ_one, map_sub, Pi.sub_apply, huInit_1]
    change Real.sqrt ((1 / 2 : ℝ) * (η k₀ * η k₀)) = _
    rw [show (1 / 2 : ℝ) * (η k₀ * η k₀) = (η k₀) ^ 2 / 2 by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  refine ⟨k₀, hk₀_mem, ?_⟩; change M_err = |η k₀| at hk₀_eq; rw [hgn_eq, ← hk₀_eq]
  change (K / Real.sqrt 2) / (K + (5 / 6 : ℝ) * C_tv) ≤ M_err / Real.sqrt 2
  rw [div_right_comm]; exact div_le_div_of_nonneg_right hM_ge (Real.sqrt_nonneg _)

private lemma sin_pi_iteratedDeriv_two (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ Real.sin (Real.pi * y)) x =
      -(Real.pi ^ 2) * Real.sin (Real.pi * x) := by
  have hd1 : deriv (fun y : ℝ ↦ Real.sin (Real.pi * y)) =
      fun y : ℝ ↦ Real.pi * Real.cos (Real.pi * y) := funext fun y ↦
    ((Real.hasDerivAt_sin (Real.pi * y)).comp y
      ((hasDerivAt_id' y).const_mul Real.pi)).congr_deriv (by ring) |>.deriv
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.pi * Real.cos (Real.pi * y))
      (-(Real.pi ^ 2) * Real.sin (Real.pi * x)) x :=
    (((Real.hasDerivAt_cos (Real.pi * x)).comp x
      ((hasDerivAt_id' x).const_mul Real.pi)).const_mul Real.pi).congr_deriv (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]

private lemma unif_paperC1Sq_tendsto {α κ ε L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦
      if hN : 2 ≤ N then
        paperUnsummedC1Sq (uniformTemporalMesh (by omega : 0 < N) zero_lt_one) α κ ε L N
      else 0) atTop (𝓝 0) := by
  let K₀ : ℝ := 9 * Real.exp 16 * max 1 (Real.Gamma (1 - α)) * Real.Gamma (2 - α)
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((κ * L ^ 2 * Real.Gamma (2 - α) / ε ^ 2) ^ (1 / α))
  have hpow_large : ∀ {N : ℕ}, max 2 N₀ ≤ N →
      κ * L ^ 2 * Real.Gamma (2 - α) / ε ^ 2 ≤ (N : ℝ) ^ α := fun {N} hN ↦ by
    have hN_gt : (κ * L ^ 2 * Real.Gamma (2 - α) / ε ^ 2) ^ (1 / α) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right _ _) hN)
    have hb := Real.rpow_le_rpow (by positivity) hN_gt.le hα0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at hb
  have h_ev_nonneg : ∀ᶠ N in atTop, 0 ≤ (if hN : 2 ≤ N then paperUnsummedC1Sq
      (uniformTemporalMesh (by omega : 0 < N) zero_lt_one) α κ ε L N else 0) := by
    filter_upwards [eventually_ge_atTop (max 2 N₀)] with N hN
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN; simp only [hN2, ↓reduceDIte]
    let mesh := uniformTemporalMesh (by omega : 0 < N) zero_lt_one
    have hdiv : κ * L ^ 2 / ε ^ 2 ≤ (N : ℝ) ^ α / Real.Gamma (2 - α) :=
      (div_le_div_iff₀ (sq_pos_of_pos hε) hΓ2).mpr
        (by linarith [(div_le_iff₀ (sq_pos_of_pos hε)).mp (hpow_large hN)])
    have hden : 0 < kernelC mesh α N 0 - (κ * L ^ 2) / (2 * ε ^ 2) := by
      rw [unif_kernelC_zero_eq (by omega : 0 < N) α hα1 (m := N) (by omega)]
      linarith [show 0 < (N : ℝ) ^ α / Real.Gamma (2 - α) by positivity,
        show (κ * L ^ 2) / (2 * ε ^ 2) = (1 / 2 : ℝ) * (κ * L ^ 2 / ε ^ 2) by ring]
    have hct := kernelCTilde_pos mesh hα0 hα1 (by omega : 1 ≤ N) le_rfl (by omega)
    have hd1 : 0 < kernelD mesh α N 1 := by
      have hp := kernelD_pos mesh hα0 hα1 (n := N) (k := N - 1) (by omega) (by omega) (by omega)
      rwa [show N - (N - 1) = 1 by omega] at hp
    have hρ := mesh.ratio_pos hN2; have h1ρ := mesh.one_add_ratio_pos N
    rw [paperUnsummedC1Sq_def]; simp only [show N ≠ 1 by omega, ↓reduceIte]; positivity
  have h_ev_le : ∀ᶠ N in atTop, (if hN : 2 ≤ N then paperUnsummedC1Sq
      (uniformTemporalMesh (by omega : 0 < N) zero_lt_one) α κ ε L N else 0) ≤
      K₀ * (N : ℝ) ^ (-α) := by
    filter_upwards [eventually_ge_atTop (max 2 N₀)] with N hN
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN; simp only [hN2, ↓reduceDIte]
    exact unif_paperC1Sq_bound hN2 hα0 hα1 hκ hε hL (hpow_large hN) (by omega) le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop).const_mul K₀)
    h_ev_nonneg h_ev_le

private lemma unif_kernelB_pi4_bound {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hN_alpha_gt : Real.pi ^ 4 * Real.Gamma (2 - α) < (N : ℝ) ^ α) :
    let mesh := uniformTemporalMesh hN zero_lt_one
    ∀ n, 1 ≤ n → n ≤ N → (48 / 5 : ℝ) * (Real.pi ^ 2 - 48 / 5) < kernelB mesh α n 0 := by
  intro mesh n hn _; have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h48 : (48 / 5 : ℝ) * (Real.pi ^ 2 - 48 / 5) < Real.pi ^ 4 := by
    have : 0 < (Real.pi ^ 2 - 48 / 5) ^ 2 := sq_pos_of_pos (by nlinarith); nlinarith
  have hc0_gt : Real.pi ^ 4 < kernelC mesh α n 0 := by
    rw [unif_kernelC_zero_eq hN α hα1 hn, lt_div_iff₀ hΓ2]; exact hN_alpha_gt
  have hBn := kernelB_zero_ge mesh hα0 hα1 hn
  have hΓ3_eq : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hbase : kernelC mesh α n 0 ≤ (2 - α + 2 * mesh.ratio n) /
      ((1 + mesh.ratio n) * Real.Gamma (3 - α) * mesh.step n ^ α) := by
    rw [kernelC_zero_apply mesh hn hα1, hΓ3_eq]
    have hρ_nn : 0 ≤ mesh.ratio n := by
      by_cases hn1 : n ≤ 1
      · rw [mesh.ratio_def]; simp only [hn1, ↓reduceIte, le_refl]
      · exact (mesh.ratio_pos (by omega)).le
    have h1r := mesh.one_add_ratio_pos n; have hτα := Real.rpow_pos_of_pos (mesh.step_pos hn) α
    have h2α : 0 < 2 - α := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ (α * mesh.ratio n) * (mesh.step n ^ α * Real.Gamma (2 - α)) by positivity]
  exact h48.trans (hc0_gt.trans_le (hbase.trans hBn))

private lemma unif_m2_refutation_at_N {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧
      ∀ N, N₁ ≤ N → ∀ hN : 0 < N,
        let mesh := uniformTemporalMesh hN zero_lt_one
        let h := spatialStep 0 1 2
        let f : ℝ → ℝ := fun y ↦ -(Real.pi ^ 2) * y
        let uExact : ℝ → ℝ → ℝ := fun x _ ↦ Real.sin (Real.pi * x)
        let vExact : ℝ → ℝ → ℝ := fun x _ ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)
        let uInit := sampleZeroBoundaryGrid 0 1 2 (fun x ↦ uExact x 0)
        mesh.maxStep <
            ((2 * (1 : ℝ) ^ 2) / (1 * (Real.pi ^ 2) ^ 2 * Real.Gamma (2 - α))) ^ (1 / α) ∧
          (∀ x y, |f x - f y| ≤ Real.pi ^ 2 * |x - y|) ∧
          (∀ x t, caputoDeriv α 0 (fun s ↦ uExact x s) t =
              1 * iteratedDeriv 2 (fun y ↦ f (uExact y t)) x +
                (1 * (1 : ℝ) ^ 2) * iteratedDeriv 2 (fun y ↦ vExact y t) x ∧
            vExact x t = -iteratedDeriv 2 (fun y ↦ uExact y t) x) ∧
          (∃ u v : ℕ → ZeroBoundaryGridVec 2,
            IsReactionTFCHSchemeSolution mesh α 1 1 h f uInit u v ∧
            ∀ u' v', IsReactionTFCHSchemeSolution mesh α 1 1 h f uInit u' v' →
              ∀ n ≤ N, u' n = u n ∧ (1 ≤ n → v' n = v n)) ∧
          ∀ u v : ℕ → ZeroBoundaryGridVec 2,
            IsReactionTFCHSchemeSolution mesh α 1 1 h f uInit u v →
            ¬ ∀ n, 1 ≤ n → n ≤ N →
              gridNorm h (sampleZeroBoundaryGrid 0 1 2 (fun x ↦ uExact x (mesh.t n)) - u n) ≤
                Real.sqrt (paperUnsummedC1Sq mesh α 1 1 (Real.pi ^ 2) n) * C *
                  Real.sqrt (1 - 0) *
                  ((1 / (N : ℝ)) ^ (if n = 1 then 2 - α else 3 - α) + h ^ 4) := by
  have hΓ1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  let K : ℝ := 8 * (Real.pi ^ 2 - 48 / 5); have hK_pos : 0 < K := by dsimp [K]; nlinarith
  let C_tv : ℝ := 6 / Real.Gamma (2 - α) + 4 / Real.Gamma (3 - α)
  let δ₀ : ℝ := (K / Real.sqrt 2) / (K + (5 / 6 : ℝ) * C_tv)
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀, C_tv]; positivity
  let K₀ : ℝ := 9 * Real.exp 16 * max 1 (Real.Gamma (1 - α)) * Real.Gamma (2 - α)
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  let R_const : ℝ := Real.sqrt K₀ * C * (17 / 16 : ℝ)
  let N_req : ℝ := max ((Real.pi ^ 4 * Real.Gamma (2 - α)) ^ (1 / α)) ((R_const / δ₀) ^ (2 / α))
  obtain ⟨N₁_raw, hN₁_raw⟩ := exists_nat_gt N_req
  refine ⟨max 2 N₁_raw, le_max_left _ _, fun N hNN₁ hN ↦ ?_⟩; dsimp only
  let mesh := uniformTemporalMesh hN zero_lt_one; let h := spatialStep 0 1 2
  let f : ℝ → ℝ := fun y ↦ -(Real.pi ^ 2) * y
  let uExact : ℝ → ℝ → ℝ := fun x _ ↦ Real.sin (Real.pi * x)
  let vExact : ℝ → ℝ → ℝ := fun x _ ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)
  let uInit := sampleZeroBoundaryGrid 0 1 2 (fun x ↦ uExact x 0)
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hNN₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_gt : N_req < (N : ℝ) :=
    lt_of_lt_of_le hN₁_raw (by exact_mod_cast le_trans (le_max_right _ _) hNN₁)
  have hN_alpha_gt : Real.pi ^ 4 * Real.Gamma (2 - α) < (N : ℝ) ^ α := by
    have h1 := Real.rpow_lt_rpow (by positivity) (lt_of_le_of_lt (le_max_left _ _) hN_gt) hα0
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
  have hB_large := unif_kernelB_pi4_bound hN hα0 hα1 hN_alpha_gt
  have hh_eq : h = 1 / 2 := by dsimp [h]; rw [spatialStep_def]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [uniformTemporalMesh_maxStep]
    have hpow_lt : (1 / (N : ℝ)) ^ α <
        (2 * (1 : ℝ) ^ 2) / (1 * (Real.pi ^ 2) ^ 2 * Real.Gamma (2 - α)) := by
      rw [one_div, Real.inv_rpow hN_pos.le,
        inv_lt_iff_one_lt_mul₀ (Real.rpow_pos_of_pos hN_pos α),
        div_mul_eq_mul_div, one_lt_div (by positivity)]
      nlinarith [hN_alpha_gt, show (0 : ℝ) < Real.pi ^ 4 * Real.Gamma (2 - α) by positivity]
    have hroot := Real.rpow_lt_rpow (by positivity) hpow_lt (one_div_pos.mpr hα0)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hα0.ne', Real.rpow_one] at hroot
  · intro x y; rw [show f x - f y = -(Real.pi ^ 2) * (x - y) by dsimp [f]; ring,
      abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos Real.pi_pos)]
  · intro x t; have hsin2 := sin_pi_iteratedDeriv_two x
    have hfu : iteratedDeriv 2 (fun y ↦ f (uExact y t)) x =
        Real.pi ^ 4 * Real.sin (Real.pi * x) := by
      dsimp [f, uExact]; rw [iteratedDeriv_const_mul_field, hsin2]; ring
    have hv : iteratedDeriv 2 (fun y ↦ vExact y t) x = -(Real.pi ^ 4) * Real.sin (Real.pi * x) :=
      by dsimp [vExact]; rw [iteratedDeriv_const_mul_field, hsin2]; ring
    exact ⟨by change caputoDeriv α 0 (fun _ ↦ Real.sin (Real.pi * x)) t = _
              rw [caputoDeriv_const, hfu, hv]; ring, by rw [hsin2]; ring⟩
  · obtain ⟨⟨u, v, hsol⟩, huniq⟩ := m2_unique_sol hN hB_large uInit
    exact ⟨u, v, hsol, fun u' v' h' n hnN ↦ huniq u' v' u v h' hsol n hnN⟩
  · intro u v hsol hbd
    obtain ⟨k₀, hk₀_mem, hgn_lo⟩ := m2_max_error_lower hN2 hα0 hα1 hsol
    obtain ⟨hk₀1, hk₀N⟩ := Finset.mem_Icc.mp hk₀_mem
    have hC1_sqrt : Real.sqrt (paperUnsummedC1Sq mesh α 1 1 (Real.pi ^ 2) k₀) ≤
        Real.sqrt K₀ * (N : ℝ) ^ (-α / 2) := by
      have hsqrt := Real.sqrt_le_sqrt (unif_paperC1Sq_bound hN2 hα0 hα1 zero_lt_one zero_lt_one
        (sq_pos_of_pos Real.pi_pos) (by linarith [hN_alpha_gt]) hk₀1 hk₀N)
      have hpow_half : Real.sqrt ((N : ℝ) ^ (-α)) = (N : ℝ) ^ (-α / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      rwa [Real.sqrt_mul hK₀_pos.le, hpow_half] at hsqrt
    have hpow_le1 : (1 / (N : ℝ)) ^ (if k₀ = 1 then 2 - α else 3 - α) + h ^ 4 ≤ 17 / 16 := by
      have h1 : (1 / (N : ℝ)) ^ (if k₀ = 1 then 2 - α else 3 - α) ≤ 1 :=
        Real.rpow_le_one (one_div_pos.mpr hN_pos).le
          (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ N)) hN_pos.le)
          (by split_ifs <;> linarith)
      rw [hh_eq]; linarith
    have hbd_k₀ := hbd k₀ hk₀1 hk₀N
    rw [show sampleZeroBoundaryGrid 0 1 2 (fun x ↦ uExact x (mesh.t k₀)) = uInit from rfl,
      show Real.sqrt (1 - 0 : ℝ) = 1 by simp, mul_one] at hbd_k₀
    have hgn_hi : gridNorm h (uInit - u k₀) ≤ R_const * (N : ℝ) ^ (-α / 2) :=
      hbd_k₀.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hC1_sqrt hC.le) hpow_le1
        (by positivity) (by positivity)).trans_eq (by dsimp [R_const]; ring))
    have hpow_R : R_const / δ₀ < (N : ℝ) ^ (α / 2) := by
      have h1 := Real.rpow_lt_rpow (by positivity)
        (lt_of_le_of_lt (le_max_right _ _) hN_gt) (by positivity : 0 < α / 2)
      rwa [← Real.rpow_mul (by positivity),
        show (2 / α) * (α / 2) = 1 by field_simp [hα0.ne'], Real.rpow_one] at h1
    have hprod_lt : R_const * (N : ℝ) ^ (-α / 2) < δ₀ := by
      have h1 : R_const < (N : ℝ) ^ (α / 2) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hpow_R
      rw [show -α / 2 = -(α / 2) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
        div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos _)]; linarith
    change δ₀ ≤ gridNorm h (uInit - u k₀) at hgn_lo; linarith

/-- Fixed-grid refutation of the un-summed discrete-Grönwall convergence bound:
1. On the uniform mesh on $[0, 1]$, the un-summed factor satisfies $C_1(N)^2 \to 0$ as
   $N \to \infty$;
2. On $[0, 1] \times [0, 1]$ with $M = 2$ ($h = 1/2$), $\kappa = \varepsilon = 1$, linear reaction
   $f(y) = -\pi^2 y$ ($L = \pi^2$), and the smooth stationary exact PDE solution
   $u(x, t) = \sin(\pi x)$, for every $\alpha \in (0, 1)$ and $C > 0$, all sufficiently fine
   uniform meshes satisfy strict
   $\tau_{\max} < \bigl(\frac{2\varepsilon^2}{\kappa L^2 \Gamma(2-\alpha)}\bigr)^{1/\alpha}$
   and admit a unique numerical solution, yet the error bound with un-summed prefactor
   `paperUnsummedC1Sq` fails. -/
theorem thm_4_8_unsummed_constant_counterexample :
    (∀ {α κ ε L : ℝ}, 0 < α → α < 1 → 0 < κ → 0 < ε → 0 < L →
      Tendsto (fun N : ℕ ↦
        if hN : 2 ≤ N then
          paperUnsummedC1Sq (uniformTemporalMesh (by omega : 0 < N) zero_lt_one) α κ ε L N
        else 0) atTop (𝓝 0)) ∧
    (∀ {α : ℝ}, 0 < α → α < 1 → ∀ C : ℝ, 0 < C → ∃ N₁ : ℕ, 2 ≤ N₁ ∧
      ∀ N, N₁ ≤ N → ∀ hN : 0 < N,
        let mesh := uniformTemporalMesh hN zero_lt_one
        let h := spatialStep 0 1 2
        let f : ℝ → ℝ := fun y ↦ -(Real.pi ^ 2) * y
        let uExact : ℝ → ℝ → ℝ := fun x _ ↦ Real.sin (Real.pi * x)
        let vExact : ℝ → ℝ → ℝ := fun x _ ↦ Real.pi ^ 2 * Real.sin (Real.pi * x)
        let uInit := sampleZeroBoundaryGrid 0 1 2 (fun x ↦ uExact x 0)
        mesh.maxStep <
            ((2 * (1 : ℝ) ^ 2) / (1 * (Real.pi ^ 2) ^ 2 * Real.Gamma (2 - α))) ^ (1 / α) ∧
          (∀ x y, |f x - f y| ≤ Real.pi ^ 2 * |x - y|) ∧
          (∀ x t, caputoDeriv α 0 (fun s ↦ uExact x s) t =
              1 * iteratedDeriv 2 (fun y ↦ f (uExact y t)) x +
                (1 * (1 : ℝ) ^ 2) * iteratedDeriv 2 (fun y ↦ vExact y t) x ∧
            vExact x t = -iteratedDeriv 2 (fun y ↦ uExact y t) x) ∧
          (∃ u v : ℕ → ZeroBoundaryGridVec 2,
            IsReactionTFCHSchemeSolution mesh α 1 1 h f uInit u v ∧
            ∀ u' v', IsReactionTFCHSchemeSolution mesh α 1 1 h f uInit u' v' →
              ∀ n ≤ N, u' n = u n ∧ (1 ≤ n → v' n = v n)) ∧
          ∀ u v : ℕ → ZeroBoundaryGridVec 2,
            IsReactionTFCHSchemeSolution mesh α 1 1 h f uInit u v →
            ¬ ∀ n, 1 ≤ n → n ≤ N →
              gridNorm h (sampleZeroBoundaryGrid 0 1 2 (fun x ↦ uExact x (mesh.t n)) - u n) ≤
                Real.sqrt (paperUnsummedC1Sq mesh α 1 1 (Real.pi ^ 2) n) * C *
                  Real.sqrt (1 - 0) *
                  ((1 / (N : ℝ)) ^ (if n = 1 then 2 - α else 3 - α) + h ^ 4)) :=
  ⟨fun hα0 hα1 hκ hε hL ↦ unif_paperC1Sq_tendsto hα0 hα1 hκ hε hL,
    fun hα0 hα1 C hC ↦ unif_m2_refutation_at_N (C := C) hα0 hα1 hC⟩

end Counterexamples

end Papers.arxiv_2508_17178
