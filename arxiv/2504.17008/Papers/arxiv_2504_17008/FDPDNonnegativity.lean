module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, "Relationship between
   Hölder Divergence and Functional Density Power Divergence: Intersection and Generalization",
   arXiv:2504.17008 (v1), https://arxiv.org/abs/2504.17008. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17008.HolderInequality

import Mathlib.Analysis.Convex.Topology

/-!
# Appendix A: Conditions for FDPD on Nonnegative Functions

This module formalizes Appendix A (`\label{sec:FDPD_non_negative}`) of Masahiro Kobayashi,
*Relationship between Hölder Divergence and Functional Density Power Divergence: Intersection and
Generalization* (`arXiv:2504.17008v1`):

- **Theorem 6 (`\label{thm:fdpd_nonnegative}`)**: `fdpDivergence_two_step_decomposition`,
  `fdpDivergence_nonneg`, `fdpDivergence_eq_zero_iff`, `fdpDivergence_eq_zero_iff_of_strictConvex`,
  `fdpDivergence_prob_eq_zero_iff`, and finite-at-zero companions
  `fdpDivergence_nonneg_of_lt_at_zero` and `fdpDivergence_prob_eq_zero_iff_of_lt_at_zero`.
- **Theorem 7 (`\label{thm:fdpd_converse}`)**: `convexOn_univ_of_monotone_of_fixed_weight_le`,
  `isFDPDGenerator_of_fdpDivergence_nonneg_on`, and `isFDPDGenerator_of_fdpDivergence_nonneg`
  (without assuming continuity of $\varphi$ a priori; continuity follows automatically from
  convexity on $\mathbb{R}$).
- **Corollary 2 (`\label{coro:FDPD}`)**: `fdpDivergence_isValidDivergence_iff_isFDPDGenerator`,
  proving the exact two-condition divergence characterization on $(\mathcal{F}_\gamma,
  \mathcal{P}_\gamma)$ for infinite-measure spaces such as Lebesgue measure on $\mathbb{R}^d$.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_17008

/-! ### Appendix A: Theorem 6 (`\label{thm:fdpd_nonnegative}`) -/

section Theorem6

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- **Two-step FDPD decomposition (Appendix A, proof of Theorem 6, lines 380–386)**:
For $\gamma > 0$, $\psi(z) = \varphi(e^z)$, and $G, C, F > 0$,
$\frac{1}{\gamma}\varphi(G) - \frac{1+\gamma}{\gamma}\varphi(C) + \varphi(F) =
\frac{1+\gamma}{\gamma}\left[\left(t\psi(\log G) + (1-t)\psi(\log F) -
\psi(t\log G + (1-t)\log F)\right) +
\left(\psi(t\log G + (1-t)\log F) - \psi(\log C)\right)\right]$. -/
theorem fdpDivergence_two_step_decomposition {φ : ℝ → ℝ} {γ G C F : ℝ}
    (hγ : 0 < γ) (hG : 0 < G) (hC : 0 < C) (hF : 0 < F) :
    let ψ := fun z : ℝ ↦ φ (Real.exp z)
    let t := 1 / (1 + γ)
    (1 / γ) * φ G - ((1 + γ) / γ) * φ C + φ F =
      ((1 + γ) / γ) *
        ((t * ψ (Real.log G) + (1 - t) * ψ (Real.log F) -
            ψ (t * Real.log G + (1 - t) * Real.log F)) +
          (ψ (t * Real.log G + (1 - t) * Real.log F) - ψ (Real.log C))) := by
  have h1γ : 1 + γ ≠ 0 := by linarith
  dsimp only; rw [Real.exp_log hG, Real.exp_log hF, Real.exp_log hC]; field_simp [hγ.ne', h1γ]; ring

private lemma log_crossPowerIntegral_le {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ g f) :
    Real.log (crossPowerIntegral ν γ g f) ≤
      (1 / (1 + γ)) * Real.log (powerIntegral ν γ g) +
        (1 - 1 / (1 + γ)) * Real.log (powerIntegral ν γ f) := by
  have hG : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  have h1γ : 1 + γ ≠ 0 := by linarith
  have h1mt : 1 - 1 / (1 + γ) = γ / (1 + γ) := by field_simp [h1γ]; ring
  rw [h1mt]
  have hlog := Real.log_le_log hcross (crossPowerIntegral_le_rpow_mul_rpow hγ hg hf)
  rwa [Real.log_mul (Real.rpow_pos_of_pos hG _).ne' (Real.rpow_pos_of_pos hF _).ne',
    Real.log_rpow hG, Real.log_rpow hF] at hlog

private lemma fdpConvex_gap_nonneg {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ) {γ : ℝ} (hγ : 0 < γ)
    (g f : X → ℝ) :
    let ψ := fun z : ℝ ↦ φ (Real.exp z)
    let t := 1 / (1 + γ)
    0 ≤ t * ψ (Real.log (powerIntegral ν γ g)) + (1 - t) * ψ (Real.log (powerIntegral ν γ f)) -
      ψ (t * Real.log (powerIntegral ν γ g) + (1 - t) * Real.log (powerIntegral ν γ f)) := by
  have h1γ : 0 < 1 + γ := by linarith
  have ht0 : 0 ≤ 1 / (1 + γ) := div_nonneg zero_le_one h1γ.le
  have ht1 : 0 ≤ 1 - 1 / (1 + γ) := by
    have : 1 - 1 / (1 + γ) = γ / (1 + γ) := by field_simp [h1γ.ne']; ring
    rw [this]; exact div_nonneg hγ.le h1γ.le
  have hconv := hφ.2.2.2 (mem_univ (Real.log (powerIntegral ν γ g)))
    (mem_univ (Real.log (powerIntegral ν γ f))) ht0 ht1 (add_sub_cancel _ 1)
  simp only [smul_eq_mul] at hconv; exact sub_nonneg.2 hconv

/-- **Theorem 6 (`\label{thm:fdpd_nonnegative}`, part 1 — Nonnegativity of FDPD)**:
Let $\gamma > 0$ and `IsFDPDGenerator φ`. For all $g, f \in \mathcal{F}_\gamma(\nu)$ with
$\langle g f^\gamma \rangle > 0$, $D_{\varphi, \gamma}(g, f) \ge 0$. -/
theorem fdpDivergence_nonneg {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ) {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ g f) :
    0 ≤ fdpDivergence ν φ γ g f := by
  have h1γ : 0 < 1 + γ := by linarith
  rw [fdpDivergence_of_pos ν φ hγ, fdpDivergence_two_step_decomposition hγ
    (powerIntegral_pos hg) hcross (powerIntegral_pos hf)]
  exact mul_nonneg (div_nonneg h1γ.le hγ.le) (add_nonneg (fdpConvex_gap_nonneg hφ hγ g f)
    (sub_nonneg.2 (hφ.2.1.monotone (log_crossPowerIntegral_le hγ hg hf hcross))))

/-- Eq. (13) (`\label{eq:FDPD_equality_cond}`): affine linearity condition of
$\psi(z) = \varphi(e^z)$ between $\log \langle g^{1+\gamma} \rangle$ and
$\log \langle f^{1+\gamma} \rangle$ at weight $t = 1 / (1 + \gamma)$. -/
def fdpConvexEqualityCond (ν : Measure X) (φ : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) : Prop :=
  let ψ := fun z : ℝ ↦ φ (Real.exp z)
  let t := 1 / (1 + γ)
  t * ψ (Real.log (powerIntegral ν γ g)) + (1 - t) * ψ (Real.log (powerIntegral ν γ f)) =
    ψ (t * Real.log (powerIntegral ν γ g) + (1 - t) * Real.log (powerIntegral ν γ f))

theorem fdpConvexEqualityCond_def (ν : Measure X) (φ : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) :
    fdpConvexEqualityCond ν φ γ g f ↔
      (1 / (1 + γ)) * φ (Real.exp (Real.log (powerIntegral ν γ g))) +
        (1 - 1 / (1 + γ)) * φ (Real.exp (Real.log (powerIntegral ν γ f))) =
      φ (Real.exp ((1 / (1 + γ)) * Real.log (powerIntegral ν γ g) +
        (1 - 1 / (1 + γ)) * Real.log (powerIntegral ν γ f))) :=
  Iff.rfl

/-- **Theorem 6 (`\label{thm:fdpd_nonnegative}`, part 3 — General equality characterization)**:
For $\gamma > 0$, `IsFDPDGenerator φ`, and $g, f \in \mathcal{F}_\gamma(\nu)$ with
$\langle g f^\gamma \rangle > 0$, $D_{\varphi, \gamma}(g, f) = 0$ holds if and only if either
$g =ᵐ[ν] f$, or both eq. (13) (`fdpConvexEqualityCond ν φ γ g f`) and
$g^{1+\gamma} = c f^{1+\gamma}$ almost everywhere for some $c > 0$. -/
theorem fdpDivergence_eq_zero_iff {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ) {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ g f) :
    fdpDivergence ν φ γ g f = 0 ↔
      g =ᵐ[ν] f ∨
        (fdpConvexEqualityCond ν φ γ g f ∧
          ∃ c : ℝ, 0 < c ∧ (fun x ↦ g x ^ (1 + γ)) =ᵐ[ν] fun x ↦ c * f x ^ (1 + γ)) := by
  have hG : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  have h1γ : 0 < 1 + γ := by linarith
  set ψ := fun z : ℝ ↦ φ (Real.exp z)
  set t := 1 / (1 + γ)
  have h1mt : 1 - t = γ / (1 + γ) := by dsimp [t]; field_simp [h1γ.ne']; ring
  have hA_nn : 0 ≤ t * ψ (Real.log (powerIntegral ν γ g)) +
      (1 - t) * ψ (Real.log (powerIntegral ν γ f)) -
      ψ (t * Real.log (powerIntegral ν γ g) + (1 - t) * Real.log (powerIntegral ν γ f)) :=
    fdpConvex_gap_nonneg hφ hγ g f
  have hB_nn : 0 ≤ ψ (t * Real.log (powerIntegral ν γ g) +
      (1 - t) * Real.log (powerIntegral ν γ f)) -
      ψ (Real.log (crossPowerIntegral ν γ g f)) :=
    sub_nonneg.2 (hφ.2.1.monotone (log_crossPowerIntegral_le hγ hg hf hcross))
  constructor
  · intro h0
    rw [fdpDivergence_of_pos ν φ hγ,
      fdpDivergence_two_step_decomposition hγ hG hcross hF, mul_eq_zero] at h0
    have hsum0 := h0.resolve_left (div_pos h1γ hγ).ne'
    have hA0 : fdpConvexEqualityCond ν φ γ g f := by
      unfold fdpConvexEqualityCond; dsimp only; linarith
    have hB0 : ψ (t * Real.log (powerIntegral ν γ g) +
        (1 - t) * Real.log (powerIntegral ν γ f)) =
        ψ (Real.log (crossPowerIntegral ν γ g f)) := by linarith
    have hlog_eq := hφ.2.1.injective hB0
    have hholder_eq : crossPowerIntegral ν γ g f =
        (powerIntegral ν γ g) ^ (1 / (1 + γ)) * (powerIntegral ν γ f) ^ (γ / (1 + γ)) := by
      have hexp := congrArg Real.exp hlog_eq.symm
      rw [Real.exp_log hcross, Real.exp_add, mul_comm t, Real.exp_mul, Real.exp_log hG,
        mul_comm (1 - t), Real.exp_mul, Real.exp_log hF, h1mt] at hexp
      exact hexp
    exact Or.inr ⟨hA0, (crossPowerIntegral_eq_rpow_mul_rpow_iff hγ hg hf).1 hholder_eq⟩
  · intro hOr
    rw [fdpDivergence_of_pos ν φ hγ, fdpDivergence_two_step_decomposition hγ hG hcross hF]
    rcases hOr with hae | ⟨hA0, hc⟩
    · have hG_eq : powerIntegral ν γ g = powerIntegral ν γ f :=
        integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hC_eq : crossPowerIntegral ν γ g f = powerIntegral ν γ f := by
        rw [crossPowerIntegral_def, integral_congr_ae (g := fun x ↦ f x * f x ^ γ)
          (hae.mono fun x hx ↦ by dsimp only; rw [hx]),
          ← crossPowerIntegral_def, crossPowerIntegral_self ν hγ.le hf.1.2.1]
      rw [hG_eq, hC_eq]
      have h1 : t * Real.log (powerIntegral ν γ f) + (1 - t) * Real.log (powerIntegral ν γ f) =
          Real.log (powerIntegral ν γ f) := by ring
      have h2 : t * ψ (Real.log (powerIntegral ν γ f)) +
          (1 - t) * ψ (Real.log (powerIntegral ν γ f)) = ψ (Real.log (powerIntegral ν γ f)) := by
        ring
      rw [h1, h2]; ring
    · have hholder_eq := (crossPowerIntegral_eq_rpow_mul_rpow_iff hγ hg hf).2 hc
      have hlog_eq : Real.log (crossPowerIntegral ν γ g f) =
          t * Real.log (powerIntegral ν γ g) + (1 - t) * Real.log (powerIntegral ν γ f) := by
        rw [h1mt, hholder_eq,
          Real.log_mul (Real.rpow_pos_of_pos hG _).ne' (Real.rpow_pos_of_pos hF _).ne',
          Real.log_rpow hG, Real.log_rpow hF]
      have hA0' : t * ψ (Real.log (powerIntegral ν γ g)) +
          (1 - t) * ψ (Real.log (powerIntegral ν γ f)) =
          ψ (t * Real.log (powerIntegral ν γ g) +
            (1 - t) * Real.log (powerIntegral ν γ f)) := hA0
      dsimp only; rw [hA0', hlog_eq]; ring

/-- **Theorem 6 (`\label{thm:fdpd_nonnegative}`, part 2 — Strictly convex $\psi$
characterization)**: If $\psi(z) = \varphi(e^z)$ is strictly convex on $\mathbb{R}$, then for all
$g, f \in \mathcal{F}_\gamma(\nu)$ with $\langle g f^\gamma \rangle > 0$,
$D_{\varphi, \gamma}(g, f) = 0 \iff g =ᵐ[ν] f$. -/
theorem fdpDivergence_eq_zero_iff_of_strictConvex {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ)
    (hstrict : StrictConvexOn ℝ Set.univ (fun z : ℝ ↦ φ (Real.exp z))) {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ g f) :
    fdpDivergence ν φ γ g f = 0 ↔ g =ᵐ[ν] f := by
  rw [fdpDivergence_eq_zero_iff hφ hγ hg hf hcross]
  refine ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with hae | ⟨hA0, c, _hc, hae⟩
  · exact hae
  · have h1γ : 0 < 1 + γ := by linarith
    have ht1 : 0 < 1 - 1 / (1 + γ) := by
      have : 1 - 1 / (1 + γ) = γ / (1 + γ) := by field_simp [h1γ.ne']; ring
      rw [this]; exact div_pos hγ h1γ
    have hlog_eq : Real.log (powerIntegral ν γ g) = Real.log (powerIntegral ν γ f) := by
      by_contra hne
      have hlt := hstrict.2 (mem_univ _) (mem_univ _) hne (div_pos one_pos h1γ) ht1
        (add_sub_cancel _ 1)
      simp only [smul_eq_mul] at hlt; exact hlt.ne hA0.symm
    exact ae_eq_of_rpow_ae_eq_const_mul_of_powerIntegral_eq hγ hg hf hae
      (Real.log_injOn_pos (powerIntegral_pos hg) (powerIntegral_pos hf) hlog_eq)

/-- **Theorem 6 (`\label{thm:fdpd_nonnegative}`, part 4 — Probability distributions)**:
For all probability distributions $q, p \in \mathcal{P}_\gamma(\nu)$ with
$\langle q p^\gamma \rangle > 0$, $D_{\varphi, \gamma}(q, p) = 0 \iff q =ᵐ[ν] p$. -/
theorem fdpDivergence_prob_eq_zero_iff {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ) {γ : ℝ} (hγ : 0 < γ)
    {q p : X → ℝ} (hq : q ∈ PowerProbDistClass ν γ) (hp : p ∈ PowerProbDistClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ q p) :
    fdpDivergence ν φ γ q p = 0 ↔ q =ᵐ[ν] p := by
  rw [fdpDivergence_eq_zero_iff hφ hγ hq.1 hp.1 hcross]
  refine ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with hae | ⟨_, c, hc, hae⟩
  · exact hae
  · exact ae_eq_of_rpow_ae_eq_const_mul_of_powerProbDistClass hγ hc hq hp hae

/-- For a finite-at-zero FDPD generator satisfying $\varphi(0) < \varphi(z)$ for all $z > 0$
(such as DPD, JHHB for $\zeta > 0$, or BDPD for $\lambda_1 > 0$), $D_{\varphi, \gamma}(g, f) > 0$
strictly whenever $\langle g f^\gamma \rangle = 0$. -/
theorem fdpDivergence_pos_of_crossPowerIntegral_eq_zero {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ)
    (hφ0 : ∀ z : ℝ, 0 < z → φ 0 < φ z) {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross0 : crossPowerIntegral ν γ g f = 0) :
    0 < fdpDivergence ν φ γ g f := by
  have h1γ : 0 < 1 + γ := by linarith
  have hG : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  rw [fdpDivergence_of_pos ν φ hγ, hcross0]
  have hgap := fdpConvex_gap_nonneg (ν := ν) hφ hγ g f
  set ψ := fun z : ℝ ↦ φ (Real.exp z)
  set t := 1 / (1 + γ)
  have hlt : φ 0 < ψ (t * Real.log (powerIntegral ν γ g) +
      (1 - t) * Real.log (powerIntegral ν γ f)) := hφ0 _ (Real.exp_pos _)
  have hident : (1 / γ) * φ (powerIntegral ν γ g) - ((1 + γ) / γ) * φ 0 +
      φ (powerIntegral ν γ f) =
      ((1 + γ) / γ) * ((t * ψ (Real.log (powerIntegral ν γ g)) +
        (1 - t) * ψ (Real.log (powerIntegral ν γ f)) -
        ψ (t * Real.log (powerIntegral ν γ g) + (1 - t) * Real.log (powerIntegral ν γ f))) +
        (ψ (t * Real.log (powerIntegral ν γ g) + (1 - t) * Real.log (powerIntegral ν γ f)) -
          φ 0)) := by
    dsimp only [ψ, t]; rw [Real.exp_log hG, Real.exp_log hF]; field_simp [hγ.ne', h1γ.ne']; ring
  rw [hident]
  exact mul_pos (div_pos h1γ hγ) (add_pos_of_nonneg_of_pos hgap (sub_pos.2 hlt))

/-- For a finite-at-zero FDPD generator with $\varphi(0) < \varphi(z)$ for all $z > 0$,
nonnegativity $D_{\varphi, \gamma}(g, f) \ge 0$ holds for **all** $g, f \in \mathcal{F}_\gamma(\nu)$
without requiring $\langle g f^\gamma \rangle > 0$. -/
theorem fdpDivergence_nonneg_of_lt_at_zero {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ)
    (hφ0 : ∀ z : ℝ, 0 < z → φ 0 < φ z) {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ) :
    0 ≤ fdpDivergence ν φ γ g f := by
  have hnn : 0 ≤ crossPowerIntegral ν γ g f := crossPowerIntegral_nonneg hg.1.2.1 hf.1.2.1
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exact (fdpDivergence_pos_of_crossPowerIntegral_eq_zero hφ hφ0 hγ hg hf h0.symm).le
  · exact fdpDivergence_nonneg hφ hγ hg hf hpos

/-- For a finite-at-zero FDPD generator with $\varphi(0) < \varphi(z)$ for all $z > 0$,
$D_{\varphi, \gamma}(q, p) = 0 \iff q =ᵐ[ν] p$ holds for **all**
$q, p \in \mathcal{P}_\gamma(\nu)$ without requiring $\langle q p^\gamma \rangle > 0$. -/
theorem fdpDivergence_prob_eq_zero_iff_of_lt_at_zero {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ)
    (hφ0 : ∀ z : ℝ, 0 < z → φ 0 < φ z) {γ : ℝ} (hγ : 0 < γ)
    {q p : X → ℝ} (hq : q ∈ PowerProbDistClass ν γ) (hp : p ∈ PowerProbDistClass ν γ) :
    fdpDivergence ν φ γ q p = 0 ↔ q =ᵐ[ν] p := by
  have hnn : 0 ≤ crossPowerIntegral ν γ q p := crossPowerIntegral_nonneg hq.1.1.2.1 hp.1.1.2.1
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · constructor
    · intro hdiv0
      exact False.elim
        ((fdpDivergence_pos_of_crossPowerIntegral_eq_zero hφ hφ0 hγ hq.1 hp.1 h0.symm).ne' hdiv0)
    · intro hae
      have hC : crossPowerIntegral ν γ q p = powerIntegral ν γ q := by
        rw [crossPowerIntegral_def,
          integral_congr_ae (g := fun x ↦ q x * q x ^ γ)
            (hae.symm.mono fun x hx ↦ by dsimp only; rw [hx]),
          ← crossPowerIntegral_def, crossPowerIntegral_self ν hγ.le hq.1.1.2.1]
      linarith [powerIntegral_pos hq.1]
  · exact fdpDivergence_prob_eq_zero_iff hφ hγ hq hp hpos

end Theorem6

/-! ### Appendix A: Theorem 7 (`\label{thm:fdpd_converse}`) & Corollary 2 (`\label{coro:FDPD}`) -/

section Theorem7AndCorollary2

private inductive FixedWeightSet (t : ℝ) : ℝ → Prop
  | zero : FixedWeightSet t 0
  | one : FixedWeightSet t 1
  | comb {u v : ℝ} : FixedWeightSet t u → FixedWeightSet t v →
      FixedWeightSet t (t * u + (1 - t) * v)

private lemma fixedWeightSet_convex_le {ψ : ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmid : ∀ x y : ℝ, ψ (t * x + (1 - t) * y) ≤ t * ψ x + (1 - t) * ψ y)
    {w : ℝ} (hw : FixedWeightSet t w) :
    ∀ x y : ℝ, ψ (w * x + (1 - w) * y) ≤ w * ψ x + (1 - w) * ψ y := by
  induction hw with
  | zero => intro x y; simp
  | one => intro x y; simp
  | @comb u v _ _ ihu ihv =>
    intro x y
    have harg : (t * u + (1 - t) * v) * x + (1 - (t * u + (1 - t) * v)) * y =
        t * (u * x + (1 - u) * y) + (1 - t) * (v * x + (1 - v) * y) := by ring
    have hrhs : t * (u * ψ x + (1 - u) * ψ y) + (1 - t) * (v * ψ x + (1 - v) * ψ y) =
        (t * u + (1 - t) * v) * ψ x + (1 - (t * u + (1 - t) * v)) * ψ y := by ring
    rw [harg, ← hrhs]
    calc ψ (t * (u * x + (1 - u) * y) + (1 - t) * (v * x + (1 - v) * y))
        ≤ t * ψ (u * x + (1 - u) * y) + (1 - t) * ψ (v * x + (1 - v) * y) := hmid _ _
      _ ≤ t * (u * ψ x + (1 - u) * ψ y) + (1 - t) * (v * ψ x + (1 - v) * ψ y) :=
          add_le_add (mul_le_mul_of_nonneg_left (ihu x y) ht0)
            (mul_le_mul_of_nonneg_left (ihv x y) (sub_nonneg.2 ht1))

private lemma fixedWeightSet_approx {t : ℝ} (ht0 : 0 < t) :
    ∀ n : ℕ, ∀ w ∈ Icc (0 : ℝ) 1, ∃ u v : ℝ,
      FixedWeightSet t u ∧ FixedWeightSet t v ∧
      u ≤ w ∧ w ≤ v ∧ v - u ≤ (max t (1 - t)) ^ n := by
  intro n
  induction n with
  | zero =>
    intro w hw
    exact ⟨0, 1, .zero, .one, hw.1, hw.2, by norm_num⟩
  | succ n ih =>
    intro w hw
    obtain ⟨u, v, hu, hv, huw, hwv, hdiff⟩ := ih w hw
    set m := t * u + (1 - t) * v
    have hm : FixedWeightSet t m := .comb hu hv
    have hr_nn : 0 ≤ max t (1 - t) := le_trans ht0.le (le_max_left _ _)
    by_cases hwm : w ≤ m
    · refine ⟨u, m, hu, hm, huw, hwm, ?_⟩
      have hmu : m - u = (1 - t) * (v - u) := by dsimp [m]; ring
      rw [hmu, pow_succ']
      exact mul_le_mul (le_max_right t (1 - t)) hdiff (sub_nonneg.2 (huw.trans hwv)) hr_nn
    · push Not at hwm
      refine ⟨m, v, hm, hv, hwm.le, hwv, ?_⟩
      have hvm : v - m = t * (v - u) := by dsimp [m]; ring
      rw [hvm, pow_succ']
      exact mul_le_mul (le_max_left t (1 - t)) hdiff (sub_nonneg.2 (huw.trans hwv)) hr_nn

/-- **Fixed-weight convexity for monotone functions (no continuity assumption required)**:
If $\psi : \mathbb{R} \to \mathbb{R}$ is monotone nondecreasing and satisfies
$\psi(t x + (1 - t) y) \le t \psi(x) + (1 - t) \psi(y)$ for all $x, y \in \mathbb{R}$ at a
fixed weight $t \in (0, 1)$, then $\psi$ is convex on $\mathbb{R}$ (and hence automatically
continuous on $\mathbb{R}$). -/
theorem convexOn_univ_of_monotone_of_fixed_weight_le {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hmid : ∀ x y : ℝ, ψ (t * x + (1 - t) * y) ≤ t * ψ x + (1 - t) * ψ y) :
    ConvexOn ℝ Set.univ ψ := by
  set r := max t (1 - t)
  have hr0 : 0 ≤ r := le_trans ht0.le (le_max_left _ _)
  have hr1 : r < 1 := max_lt ht1 (by linarith)
  have hsec_le : ∀ x y : ℝ, x ≤ y → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ψ (w * x + (1 - w) * y) ≤ w * ψ x + (1 - w) * ψ y := by
    intro x y hxy w hw0 hw1
    have hbound : ∀ n : ℕ, ψ (w * x + (1 - w) * y) ≤
        w * ψ x + (1 - w) * ψ y + r ^ n * (ψ y - ψ x) := by
      intro n
      obtain ⟨u, v, hu, _hv, huw, hwv, hdiff⟩ := fixedWeightSet_approx ht0 n w ⟨hw0, hw1⟩
      have harg_le : w * x + (1 - w) * y ≤ u * x + (1 - u) * y := by nlinarith
      have hstep1 : ψ (w * x + (1 - w) * y) ≤ ψ (u * x + (1 - u) * y) := hmono harg_le
      have hstep2 : ψ (u * x + (1 - u) * y) ≤ u * ψ x + (1 - u) * ψ y :=
        fixedWeightSet_convex_le ht0.le ht1.le hmid hu x y
      have hwu_le : w - u ≤ r ^ n := by linarith
      have hψ_nn : 0 ≤ ψ y - ψ x := sub_nonneg.2 (hmono hxy)
      have hstep3 : u * ψ x + (1 - u) * ψ y =
          w * ψ x + (1 - w) * ψ y + (w - u) * (ψ y - ψ x) := by ring
      nlinarith
    have htend : Tendsto (fun n : ℕ ↦ w * ψ x + (1 - w) * ψ y + r ^ n * (ψ y - ψ x))
        atTop (𝓝 (w * ψ x + (1 - w) * ψ y)) := by
      have hpow : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      simpa using (tendsto_const_nhds (x := w * ψ x + (1 - w) * ψ y)).add
        (hpow.mul_const (ψ y - ψ x))
    exact ge_of_tendsto' htend hbound
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hv_eq : v = 1 - u := by linarith
  have hu1 : u ≤ 1 := by linarith
  rcases le_total a b with hab | hba
  · rw [hv_eq]; exact hsec_le a b hab u hu hu1
  · have hu_eq : u = 1 - v := by linarith
    have hv1 : v ≤ 1 := by linarith
    have h := hsec_le b a hba v hv hv1
    rw [← hu_eq, add_comm (v * b) (u * a), add_comm (v * ψ b) (u * ψ a)] at h
    exact h

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Two functions $g, f : X \to \mathbb{R}$ have different supports up to $\nu$-null sets if
their positive sets $\{x \mid g(x) > 0\}$ and $\{x \mid f(x) > 0\}$ are not $\nu$-a.e. equal. -/
def HasDifferentSupportAE (ν : Measure X) (g f : X → ℝ) : Prop :=
  ¬ ((fun x ↦ 0 < g x) =ᵐ[ν] fun x ↦ 0 < f x)

/-- **Theorem 7 (`\label{thm:fdpd_converse}`, general subset form, without assuming continuity)**:
If a subset $\mathcal{F} \subseteq \mathcal{F}_\gamma(\nu)$ contains all step functions
`twoSetStep A₁ A₂ c₁ c₂` with $c_1 > 0, c_2 \ge 0$, satisfies $D_{\varphi, \gamma}(g, f) \ge 0$
for all $g, f \in \mathcal{F}$ with $\langle g f^\gamma \rangle > 0$, and satisfies
$D_{\varphi, \gamma}(g, f) > 0$ whenever $g, f \in \mathcal{F}$ have $\langle g f^\gamma \rangle
> 0$ and different supports (`HasDifferentSupportAE ν g f`), then `IsFDPDGenerator φ` holds
(including automatic continuity of $\psi(z) = \varphi(e^z)$). -/
theorem isFDPDGenerator_of_fdpDivergence_nonneg_on {φ : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {A₁ A₂ : Set X} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂)
    (hν₁_pos : 0 < ν A₁) (hν₁_fin : ν A₁ ≠ ∞) (hν₂_pos : 0 < ν A₂) (hν₂_fin : ν A₂ ≠ ∞)
    {F : Set (X → ℝ)} (hF_step : ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 ≤ c₂ → twoSetStep A₁ A₂ c₁ c₂ ∈ F)
    (hnonneg : ∀ g ∈ F, ∀ f ∈ F, 0 < crossPowerIntegral ν γ g f → 0 ≤ fdpDivergence ν φ γ g f)
    (hpos_supp : ∀ g ∈ F, ∀ f ∈ F, 0 < crossPowerIntegral ν γ g f →
      HasDifferentSupportAE ν g f → 0 < fdpDivergence ν φ γ g f) :
    IsFDPDGenerator φ := by
  have h1γ : 0 < 1 + γ := by linarith
  have hreal₁ : 0 < ν.real A₁ := ENNReal.toReal_pos hν₁_pos.ne' hν₁_fin
  have hreal₂ : 0 < ν.real A₂ := ENNReal.toReal_pos hν₂_pos.ne' hν₂_fin
  have hφ_strictMono : StrictMonoOn φ (Ioi 0) := by
    intro u hu y hy huy
    have hu_pos : 0 < u := hu; have hy_pos : 0 < y := hy
    set x := u ^ (1 + γ) / y ^ γ
    have hx_pos : 0 < x := div_pos (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hy_pos _)
    have hx_lt_y : x < y := by
      dsimp [x]; rw [div_lt_iff₀ (Real.rpow_pos_of_pos hy_pos γ)]
      have hy1 : y * y ^ γ = y ^ (1 + γ) := by
        have h1 : y * y ^ γ = y ^ (1 : ℝ) * y ^ γ := by rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hy_pos 1 γ]
      rw [hy1]; exact Real.rpow_lt_rpow hu_pos.le huy h1γ
    set c₁ := (x / ν.real A₁) ^ (1 / (1 + γ)); set c₂ := ((y - x) / ν.real A₂) ^ (1 / (1 + γ))
    set d₁ := (y / ν.real A₁) ^ (1 / (1 + γ))
    have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos hx_pos hreal₁) _
    have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (div_pos (sub_pos.2 hx_lt_y) hreal₂) _
    have hd₁_pos : 0 < d₁ := Real.rpow_pos_of_pos (div_pos hy_pos hreal₁) _
    set g := twoSetStep A₁ A₂ c₁ c₂; set f := twoSetStep A₁ A₂ d₁ 0
    have hG_eq : powerIntegral ν γ g = y := by
      rw [powerIntegral_def]; dsimp [g, c₁, c₂]
      rw [twoSetStep_rpow_eq hdisj h1γ, integral_twoSetStep hA₁ hA₂ hν₁_fin hν₂_fin,
        ← Real.rpow_mul (div_pos hx_pos hreal₁).le,
        ← Real.rpow_mul (div_pos (sub_pos.2 hx_lt_y) hreal₂).le,
        one_div_mul_cancel h1γ.ne', Real.rpow_one, Real.rpow_one,
        div_mul_cancel₀ _ hreal₁.ne', div_mul_cancel₀ _ hreal₂.ne']; ring
    have hF_eq : powerIntegral ν γ f = y :=
      powerIntegral_twoSetStep_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hy_pos
    have hC_eq : crossPowerIntegral ν γ g f = u := by
      rw [crossPowerIntegral_twoSetStep_right_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ
        hx_pos hy_pos c₂]; dsimp [x]
      rw [Real.div_rpow (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hy_pos.le _),
        ← Real.rpow_mul hu_pos.le, mul_one_div_cancel h1γ.ne', Real.rpow_one,
        ← Real.rpow_mul hy_pos.le, mul_one_div,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy_pos _).ne']
    have hsupp : HasDifferentSupportAE ν g f := fun hae ↦ hν₂_pos.ne' <|
      measure_mono_null (fun w hw ↦ by
        dsimp [g, f]
        rw [twoSetStep_apply_of_mem_right hdisj c₁ c₂ hw,
          twoSetStep_apply_of_mem_right hdisj d₁ 0 hw]; simp [hc₂_pos]) (ae_iff.1 hae)
    have hdiv_pos := hpos_supp g (hF_step c₁ c₂ hc₁_pos hc₂_pos.le)
      f (hF_step d₁ 0 hd₁_pos le_rfl) (by rw [hC_eq]; exact hu_pos) hsupp
    rw [fdpDivergence_of_pos ν φ hγ, hG_eq, hF_eq, hC_eq] at hdiv_pos
    have hsimp : (1 / γ) * φ y - ((1 + γ) / γ) * φ u + φ y =
        ((1 + γ) / γ) * (φ y - φ u) := by field_simp [hγ.ne']; ring
    rw [hsimp] at hdiv_pos
    have hsub_pos : 0 < φ y - φ u := (mul_pos_iff_of_pos_left (div_pos h1γ hγ)).1 hdiv_pos
    linarith
  have hψ_strictMono : StrictMono (fun z : ℝ ↦ φ (Real.exp z)) :=
    fun z₁ z₂ hz ↦ hφ_strictMono (Real.exp_pos z₁) (Real.exp_pos z₂) (Real.exp_lt_exp.2 hz)
  set t := 1 / (1 + γ)
  have ht0 : 0 < t := div_pos one_pos h1γ
  have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one h1γ]; linarith
  have hψ_mid : ∀ z₁ z₂ : ℝ, φ (Real.exp (t * z₁ + (1 - t) * z₂)) ≤
      t * φ (Real.exp z₁) + (1 - t) * φ (Real.exp z₂) := by
    intro z₁ z₂
    set c₁ := (Real.exp z₁ / ν.real A₁) ^ (1 / (1 + γ))
    set d₁ := (Real.exp z₂ / ν.real A₁) ^ (1 / (1 + γ))
    have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos (Real.exp_pos z₁) hreal₁) _
    have hd₁_pos : 0 < d₁ := Real.rpow_pos_of_pos (div_pos (Real.exp_pos z₂) hreal₁) _
    set g := twoSetStep A₁ A₂ c₁ 0; set f := twoSetStep A₁ A₂ d₁ 0
    have hG_eq : powerIntegral ν γ g = Real.exp z₁ :=
      powerIntegral_twoSetStep_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ (Real.exp_pos z₁)
    have hF_eq : powerIntegral ν γ f = Real.exp z₂ :=
      powerIntegral_twoSetStep_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ (Real.exp_pos z₂)
    have hC_eq : crossPowerIntegral ν γ g f = Real.exp (t * z₁ + (1 - t) * z₂) := by
      rw [crossPowerIntegral_twoSetStep_right_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ
        (Real.exp_pos z₁) (Real.exp_pos z₂) 0, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1; dsimp [t]; field_simp [h1γ.ne']; ring
    have hdiv_nn := hnonneg g (hF_step c₁ 0 hc₁_pos le_rfl) f (hF_step d₁ 0 hd₁_pos le_rfl)
      (by rw [hC_eq]; exact Real.exp_pos _)
    rw [fdpDivergence_of_pos ν φ hγ, hG_eq, hF_eq, hC_eq] at hdiv_nn
    have h1mt : 1 - t = γ / (1 + γ) := by dsimp [t]; field_simp [h1γ.ne']; ring
    have hmul := mul_nonneg (div_nonneg hγ.le h1γ.le) hdiv_nn
    have hident : (γ / (1 + γ)) * ((1 / γ) * φ (Real.exp z₁) -
        ((1 + γ) / γ) * φ (Real.exp (t * z₁ + (1 - t) * z₂)) + φ (Real.exp z₂)) =
        t * φ (Real.exp z₁) + (1 - t) * φ (Real.exp z₂) -
          φ (Real.exp (t * z₁ + (1 - t) * z₂)) := by
      rw [h1mt]; dsimp [t]; field_simp [hγ.ne', h1γ.ne']; ring
    rw [hident] at hmul; linarith
  have hψ_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ φ (Real.exp z)) :=
    convexOn_univ_of_monotone_of_fixed_weight_le hψ_strictMono.monotone ht0 ht1 hψ_mid
  have hψ_cont : Continuous (fun z : ℝ ↦ φ (Real.exp z)) :=
    continuousOn_univ.1 (by simpa using hψ_conv.continuousOn_interior)
  exact ⟨hψ_cont, hψ_strictMono, hψ_conv⟩

/-- **Theorem 7 (`\label{thm:fdpd_converse}`)**:
Specialization of `isFDPDGenerator_of_fdpDivergence_nonneg_on` to $\mathcal{F}_\gamma(\nu)$,
requiring no a priori continuity hypothesis on $\varphi$. -/
theorem isFDPDGenerator_of_fdpDivergence_nonneg {φ : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {A₁ A₂ : Set X} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂)
    (hν₁_pos : 0 < ν A₁) (hν₁_fin : ν A₁ ≠ ∞) (hν₂_pos : 0 < ν A₂) (hν₂_fin : ν A₂ ≠ ∞)
    (hnonneg : ∀ g ∈ PowerIntegrableClass ν γ, ∀ f ∈ PowerIntegrableClass ν γ,
      0 < crossPowerIntegral ν γ g f → 0 ≤ fdpDivergence ν φ γ g f)
    (hpos_supp : ∀ g ∈ PowerIntegrableClass ν γ, ∀ f ∈ PowerIntegrableClass ν γ,
      0 < crossPowerIntegral ν γ g f → HasDifferentSupportAE ν g f →
      0 < fdpDivergence ν φ γ g f) :
    IsFDPDGenerator φ :=
  isFDPDGenerator_of_fdpDivergence_nonneg_on hγ hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_pos
    hν₂_fin (fun _ _ hc₁ hc₂ ↦
      twoSetStep_mem_powerIntegrableClass hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hc₁ hc₂)
    hnonneg hpos_supp

/-- **Corollary 2 (`\label{coro:FDPD}`)**:
On any measure space $(X, \mathcal{B}, \nu)$ admitting disjoint measurable sets of arbitrary
positive finite measure (such as Lebesgue measure on $\mathbb{R}^d$, $d \ge 1$, witnessed by
`volume_pi_exists_disjoint_sets`), for $\gamma > 0$, the FDPD $D_{\varphi, \gamma}$ satisfies the
exact two divergence conditions of Corollary 2 — nonnegativity on $\mathcal{F}_\gamma(\nu)$ and
a.e. identifiability on $\mathcal{P}_\gamma(\nu)$ — if and only if `IsFDPDGenerator φ` holds
(i.e. $\psi(z) = \varphi(e^z)$ is continuous, strictly increasing, and convex on $\mathbb{R}$). -/
theorem fdpDivergence_isValidDivergence_iff_isFDPDGenerator {φ : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hν : ∀ M : ℝ, 0 < M → ∃ A₁ A₂ : Set X,
      MeasurableSet A₁ ∧ MeasurableSet A₂ ∧ Disjoint A₁ A₂ ∧
      ν A₁ = ENNReal.ofReal M ∧ ν A₂ = ENNReal.ofReal M) :
    ((∀ g ∈ PowerIntegrableClass ν γ, ∀ f ∈ PowerIntegrableClass ν γ,
        0 < crossPowerIntegral ν γ g f → 0 ≤ fdpDivergence ν φ γ g f) ∧
     (∀ q ∈ PowerProbDistClass ν γ, ∀ p ∈ PowerProbDistClass ν γ,
        0 < crossPowerIntegral ν γ q p → (fdpDivergence ν φ γ q p = 0 ↔ q =ᵐ[ν] p))) ↔
      IsFDPDGenerator φ := by
  constructor
  · rintro ⟨hnonneg, hprob⟩
    have h1γ : 0 < 1 + γ := by linarith
    obtain ⟨A₁, A₂, hA₁, hA₂, hdisj, hν₁, hν₂⟩ := hν 1 one_pos
    have hν₁_pos : 0 < ν A₁ := by rw [hν₁]; exact ENNReal.ofReal_pos.2 one_pos
    have hν₁_fin : ν A₁ ≠ ∞ := by rw [hν₁]; exact ENNReal.ofReal_ne_top
    have hν₂_pos : 0 < ν A₂ := by rw [hν₂]; exact ENNReal.ofReal_pos.2 one_pos
    have hν₂_fin : ν A₂ ≠ ∞ := by rw [hν₂]; exact ENNReal.ofReal_ne_top
    have hreal₁ : 0 < ν.real A₁ := ENNReal.toReal_pos hν₁_pos.ne' hν₁_fin
    have hφ_mono : MonotoneOn φ (Ioi 0) := by
      intro u hu y hy huy
      rcases eq_or_lt_of_le huy with rfl | hlt
      · exact le_rfl
      · obtain ⟨g, hg, f, hf, hG, hF, hC⟩ := exists_equal_norm_pair_with_cross
          hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_pos hν₂_fin hγ hu hlt
        have hnn := hnonneg g hg f hf (by rw [hC]; exact hu)
        rw [fdpDivergence_of_pos ν φ hγ, hG, hF, hC] at hnn
        have hsimp : (1 / γ) * φ y - ((1 + γ) / γ) * φ u + φ y =
            ((1 + γ) / γ) * (φ y - φ u) := by field_simp [hγ.ne']; ring
        rw [hsimp] at hnn
        have hsub : 0 ≤ φ y - φ u := (mul_nonneg_iff_of_pos_left (div_pos h1γ hγ)).1 hnn
        linarith
    have hψ_mono : Monotone (fun z : ℝ ↦ φ (Real.exp z)) :=
      fun z₁ z₂ hz ↦ hφ_mono (Real.exp_pos z₁) (Real.exp_pos z₂) (Real.exp_le_exp.2 hz)
    set t := 1 / (1 + γ)
    have ht0 : 0 < t := div_pos one_pos h1γ
    have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one h1γ]; linarith
    have hψ_mid : ∀ z₁ z₂ : ℝ, φ (Real.exp (t * z₁ + (1 - t) * z₂)) ≤
        t * φ (Real.exp z₁) + (1 - t) * φ (Real.exp z₂) := by
      intro z₁ z₂
      set c₁ := (Real.exp z₁ / ν.real A₁) ^ (1 / (1 + γ))
      set d₁ := (Real.exp z₂ / ν.real A₁) ^ (1 / (1 + γ))
      have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos (Real.exp_pos z₁) hreal₁) _
      have hd₁_pos : 0 < d₁ := Real.rpow_pos_of_pos (div_pos (Real.exp_pos z₂) hreal₁) _
      set g := twoSetStep A₁ A₂ c₁ 0; set f := twoSetStep A₁ A₂ d₁ 0
      have hG_eq : powerIntegral ν γ g = Real.exp z₁ :=
        powerIntegral_twoSetStep_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ (Real.exp_pos z₁)
      have hF_eq : powerIntegral ν γ f = Real.exp z₂ :=
        powerIntegral_twoSetStep_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ (Real.exp_pos z₂)
      have hC_eq : crossPowerIntegral ν γ g f = Real.exp (t * z₁ + (1 - t) * z₂) := by
        rw [crossPowerIntegral_twoSetStep_right_zero hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ
          (Real.exp_pos z₁) (Real.exp_pos z₂) 0, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        congr 1; dsimp [t]; field_simp [h1γ.ne']; ring
      have hdiv_nn := hnonneg g
        (twoSetStep_mem_powerIntegrableClass hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hc₁_pos
          le_rfl)
        f (twoSetStep_mem_powerIntegrableClass hA₁ hA₂ hdisj hν₁_pos hν₁_fin hν₂_fin hγ hd₁_pos
          le_rfl)
        (by rw [hC_eq]; exact Real.exp_pos _)
      rw [fdpDivergence_of_pos ν φ hγ, hG_eq, hF_eq, hC_eq] at hdiv_nn
      have h1mt : 1 - t = γ / (1 + γ) := by dsimp [t]; field_simp [h1γ.ne']; ring
      have hmul := mul_nonneg (div_nonneg hγ.le h1γ.le) hdiv_nn
      have hident : (γ / (1 + γ)) * ((1 / γ) * φ (Real.exp z₁) -
          ((1 + γ) / γ) * φ (Real.exp (t * z₁ + (1 - t) * z₂)) + φ (Real.exp z₂)) =
          t * φ (Real.exp z₁) + (1 - t) * φ (Real.exp z₂) -
            φ (Real.exp (t * z₁ + (1 - t) * z₂)) := by
        rw [h1mt]; dsimp [t]; field_simp [hγ.ne', h1γ.ne']; ring
      rw [hident] at hmul; linarith
    have hψ_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ φ (Real.exp z)) :=
      convexOn_univ_of_monotone_of_fixed_weight_le hψ_mono ht0 ht1 hψ_mid
    have hψ_cont : Continuous (fun z : ℝ ↦ φ (Real.exp z)) :=
      continuousOn_univ.1 (by simpa using hψ_conv.continuousOn_interior)
    have hψ_strictMono : StrictMono (fun z : ℝ ↦ φ (Real.exp z)) := by
      intro x₁ x₂ hx
      refine lt_of_le_of_ne (hψ_mono hx.le) fun hEq ↦ ?_
      dsimp only at hEq
      -- Since ψ is monotone and convex with ψ x₁ = ψ x₂, ψ is constant on (-∞, x₂].
      have hconst : ∀ z : ℝ, z ≤ x₂ → φ (Real.exp z) = φ (Real.exp x₂) := by
        intro z hz
        by_cases hzx₁ : x₁ ≤ z
        · exact le_antisymm (hψ_mono hz) (by rw [← hEq]; exact hψ_mono hzx₁)
        · push Not at hzx₁
          have hden : 0 < x₂ - z := by linarith
          set w := (x₂ - x₁) / (x₂ - z)
          have hw0 : 0 < w := div_pos (sub_pos.2 hx) hden
          have hw1 : w < 1 := (div_lt_one hden).2 (by linarith)
          have hcomb : w * z + (1 - w) * x₂ = x₁ := by dsimp [w]; field_simp [hden.ne']; ring
          have hc := hψ_conv.2 (mem_univ z) (mem_univ x₂) hw0.le (sub_nonneg.2 hw1.le)
            (add_sub_cancel w 1)
          simp only [smul_eq_mul] at hc
          rw [hcomb, hEq] at hc
          have hle : φ (Real.exp z) ≤ φ (Real.exp x₂) := hψ_mono hz
          nlinarith
      -- Choose M > 0 so large that M ^ (-γ) ≤ exp x₂, and build distinct probability densities.
      set M : ℝ := Real.exp (-x₂ / γ) + 1
      have hM_pos : 0 < M := by positivity
      have hM_ge : Real.exp (-x₂ / γ) ≤ M := by linarith
      obtain ⟨B₁, B₂, hB₁, hB₂, hBdisj, hBν₁, hBν₂⟩ := hν M hM_pos
      have hBν₁_pos : 0 < ν B₁ := by rw [hBν₁]; exact ENNReal.ofReal_pos.2 hM_pos
      have hBν₁_fin : ν B₁ ≠ ∞ := by rw [hBν₁]; exact ENNReal.ofReal_ne_top
      have hBν₂_pos : 0 < ν B₂ := by rw [hBν₂]; exact ENNReal.ofReal_pos.2 hM_pos
      have hBν₂_fin : ν B₂ ≠ ∞ := by rw [hBν₂]; exact ENNReal.ofReal_ne_top
      have hBr₁ : ν.real B₁ = M := by
        rw [Measure.real, hBν₁, ENNReal.toReal_ofReal hM_pos.le]
      have hBr₂ : ν.real B₂ = M := by
        rw [Measure.real, hBν₂, ENNReal.toReal_ofReal hM_pos.le]
      set q := twoSetStep B₁ B₂ (1 / (2 * M)) (1 / (2 * M))
      set p := twoSetStep B₁ B₂ (1 / M) 0
      have hq_F : q ∈ PowerIntegrableClass ν γ :=
        twoSetStep_mem_powerIntegrableClass hB₁ hB₂ hBdisj hBν₁_pos hBν₁_fin hBν₂_fin hγ
          (by positivity) (by positivity)
      have hp_F : p ∈ PowerIntegrableClass ν γ :=
        twoSetStep_mem_powerIntegrableClass hB₁ hB₂ hBdisj hBν₁_pos hBν₁_fin hBν₂_fin hγ
          (by positivity) le_rfl
      have hq_exp : expectIntegral ν q = 1 := by
        rw [expectIntegral_def]; dsimp [q]
        rw [integral_twoSetStep hB₁ hB₂ hBν₁_fin hBν₂_fin, hBr₁, hBr₂]
        field_simp [hM_pos.ne']; ring
      have hp_exp : expectIntegral ν p = 1 := by
        rw [expectIntegral_def]; dsimp [p]
        rw [integral_twoSetStep hB₁ hB₂ hBν₁_fin hBν₂_fin, hBr₁, hBr₂]
        field_simp [hM_pos.ne']; ring
      have hM_rpow : M ^ (-γ) ≤ Real.exp x₂ := by
        have h1 : Real.exp x₂ = (Real.exp (-x₂ / γ)) ^ (-γ) := by
          rw [← Real.exp_mul]; congr 1; field_simp [hγ.ne']
        rw [h1]
        exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hM_ge (neg_nonpos.2 hγ.le)
      have hP_pow : powerIntegral ν γ p = M ^ (-γ) := by
        rw [powerIntegral_def]; dsimp [p]
        rw [twoSetStep_rpow_eq hBdisj h1γ, integral_twoSetStep hB₁ hB₂ hBν₁_fin hBν₂_fin,
          hBr₁, hBr₂, Real.zero_rpow h1γ.ne', zero_mul, add_zero, one_div,
          Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le, ← Real.rpow_add_one hM_pos.ne']
        congr 1; ring
      have hQ_pow : powerIntegral ν γ q = (2 * M) ^ (-γ) := by
        rw [powerIntegral_def]; dsimp [q]
        have h2M_pos : 0 < 2 * M := by positivity
        rw [twoSetStep_rpow_eq hBdisj h1γ, integral_twoSetStep hB₁ hB₂ hBν₁_fin hBν₂_fin,
          hBr₁, hBr₂, one_div, Real.inv_rpow h2M_pos.le, ← Real.rpow_neg h2M_pos.le]
        have hsum : (2 * M) ^ (-(1 + γ)) * M + (2 * M) ^ (-(1 + γ)) * M =
            (2 * M) ^ (-(1 + γ)) * (2 * M) := by ring
        rw [hsum, ← Real.rpow_add_one h2M_pos.ne']
        congr 1; ring
      have hC_pow : crossPowerIntegral ν γ q p = (1 / 2) * M ^ (-γ) := by
        rw [crossPowerIntegral_def]; dsimp [q, p]
        rw [twoSetStep_mul_rpow_eq hBdisj, integral_twoSetStep hB₁ hB₂ hBν₁_fin hBν₂_fin,
          hBr₁, hBr₂, Real.zero_rpow hγ.ne', mul_zero, zero_mul, add_zero, one_div M,
          Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
        field_simp [hM_pos.ne']
      have hQ_le : powerIntegral ν γ q ≤ Real.exp x₂ := by
        rw [hQ_pow]
        exact le_trans (Real.rpow_le_rpow_of_nonpos hM_pos (by linarith) (neg_nonpos.2 hγ.le))
          hM_rpow
      have hP_le : powerIntegral ν γ p ≤ Real.exp x₂ := by rw [hP_pow]; exact hM_rpow
      have hC_pos : 0 < crossPowerIntegral ν γ q p := by
        rw [hC_pow]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hM_pos _)
      have hC_le : crossPowerIntegral ν γ q p ≤ Real.exp x₂ := by
        rw [hC_pow]; linarith [Real.rpow_pos_of_pos hM_pos (-γ)]
      have hφ_eq : ∀ u : ℝ, 0 < u → u ≤ Real.exp x₂ → φ u = φ (Real.exp x₂) := by
        intro u hu hule
        rw [← Real.exp_log hu]
        exact hconst (Real.log u) (by rwa [Real.log_le_iff_le_exp hu])
      have hdiv0 : fdpDivergence ν φ γ q p = 0 := by
        rw [fdpDivergence_of_pos ν φ hγ,
          hφ_eq _ (powerIntegral_pos hq_F) hQ_le,
          hφ_eq _ hC_pos hC_le,
          hφ_eq _ (powerIntegral_pos hp_F) hP_le]
        field_simp [hγ.ne']; ring
      have hae : q =ᵐ[ν] p := (hprob q ⟨hq_F, hq_exp⟩ p ⟨hp_F, hp_exp⟩ hC_pos).1 hdiv0
      have hnull : ν B₂ = 0 := by
        refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 hae)
        dsimp [q, p]
        rw [twoSetStep_apply_of_mem_right hBdisj _ _ hw,
          twoSetStep_apply_of_mem_right hBdisj _ _ hw]
        positivity
      exact hBν₂_pos.ne' hnull
    exact ⟨hψ_cont, hψ_strictMono, hψ_conv⟩
  · intro hφ
    exact ⟨fun g hg f hf hcross ↦ fdpDivergence_nonneg hφ hγ hg hf hcross,
      fun q hq p hp hcross ↦ fdpDivergence_prob_eq_zero_iff hφ hγ hq hp hcross⟩

end Theorem7AndCorollary2

end Papers.arxiv_2504_17008
