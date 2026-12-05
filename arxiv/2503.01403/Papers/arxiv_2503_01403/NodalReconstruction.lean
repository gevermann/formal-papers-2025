module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalLimits
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Reconstruction Formulas, Uniqueness, and Example 1 (Theorem 3, Example 1)

Formalizes Section 3 (Theorem 3 and Example 1) of Baki Keskin, `arXiv:2503.01403v1`:

- `theorem3`: uniqueness of the boundary parameter $\theta$, potential $V$, and mass $m$
  determined by the dense nodal subset $E_0$, together with the explicit reconstruction formulas
  for $\theta$, $\gamma_0$, $V(x)$, and $m$.
- `exampleProblem`, `example1`: explicit instantiation on the non-degenerate discontinuous Dirac
  problem with $V(x) = -\cos x$, $\theta = 1$, $\beta = 1$, $\sigma = 2$, and $m = 2$, verifying
  joint satisfiability of all `nodal_count_and_ordering`, `theorem2`, and `theorem3` hypotheses
  and evaluating the reconstruction formulas.

## Source correspondence

- Theorem 3 (uniqueness and reconstruction algorithm):
  `main.tex`, lines 761–784.
- Example 1: `main.tex`, lines 786–830.

## Formalization notes

- Theorem 3 (`main.tex`, lines 773–783) writes $\theta = \mathrm{arccot}(-\Phi_1(0))$ and uses the
  corrupted $\Psi_1$ formula for $m$ (missing also the condition $\theta \ne \pi / 2$); here we
  prove the true formulas $\theta = \Phi_1(0) + \pi / 2$ and
  $m = (\Psi_1(0) - (\gamma_0 / \pi)\Phi_1(0)) / (\sin\theta\cos\theta)$ for
  $\theta \in (0, \pi) \setminus \{\pi / 2\}$.
- Example 1 (`main.tex`, lines 794–816) prints $-4\cot 1$ on the right branch whereas the actual
  limit is $1 - \pi / 2$ (see `README.md#formalization-notes`).
-/

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2503_01403

public section

private lemma continuous_phi1 (L : DiscontinuousDiracProblem) : Continuous (phi1 L) := by
  have heq : phi1 L =
      fun x ↦ rho L.V x + (gammaShiftEven L / Real.pi) * x + (L.θ - Real.pi / 2) := rfl
  rw [heq]
  exact (L.continuous_rho.add (continuous_const.mul continuous_id)).add continuous_const

private lemma continuous_phi2 (L : DiscontinuousDiracProblem) : Continuous (phi2 L) := by
  have heq : phi2 L = fun x ↦ rho L.V x + (gammaShiftEven L / Real.pi) * x +
      Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) := rfl
  rw [heq]
  exact (L.continuous_rho.add (continuous_const.mul continuous_id)).add continuous_const

/-- Theorem 3 (uniqueness and explicit reconstruction algorithm from the dense nodal subset $E_0$
and its limits $\Phi(x)$ and $\Psi(x)$):
1. $\theta = \Phi_1(0) + \pi / 2$;
2. $\gamma_0 = \Phi_2(\pi) + \Phi_1(\pi / 2) - \Phi_2(\pi / 2) - \Phi_1(0)$;
3. $V(x) = \Phi'(x) - \gamma_0 / \pi$ everywhere on $(0, \pi) \setminus \{\pi / 2\}$;
4. When $\theta \notin \{0, \pi / 2\}$ (equivalently $\sin\theta \cos\theta \ne 0$),
   $m = \frac{\Psi_1(0) - (\gamma_0 / \pi)\,\Phi_1(0)}{\sin\theta\cos\theta}$.
5. Uniqueness from dense even-indexed nodal data (`evenNodalSet`): if `(L, μ)` and `(L', μ')`
   satisfy `IsEigenvalue` and $O(1/n)$ eigenvalue closeness and share a convergent
   branch-localized sequence in `evenNodalSet` approaching each $x \in (0, \pi) \setminus \{\pi/2\}$
   (on $(\pi/2, \pi)$ assuming $T_1^*(0) \ne 0$ for both problems), then `theorem2` forces
   $\Phi(L) = \Phi(L')$ and $\Psi(L) = \Psi(L')$ and hence $\theta = \theta'$, $V = V'$ on
   $[0, \pi]$, and (when $\theta \notin \{0, \pi/2\}$) $m = m'$. -/
theorem theorem3 (L : DiscontinuousDiracProblem) :
    (L.θ = phi1 L 0 + Real.pi / 2) ∧
    (gammaShiftEven L = phi2 L Real.pi + phi1 L (Real.pi / 2) -
      phi2 L (Real.pi / 2) - phi1 L 0) ∧
    (∀ x ∈ Ioo (0 : ℝ) Real.pi, x ≠ Real.pi / 2 →
      HasDerivAt (phi L) (L.V x + gammaShiftEven L / Real.pi) x ∧
      L.V x = deriv (phi L) x - (phi2 L Real.pi + phi1 L (Real.pi / 2) -
        phi2 L (Real.pi / 2) - phi1 L 0) / Real.pi) ∧
    (L.θ ≠ 0 → L.θ ≠ Real.pi / 2 →
      L.m = (psi1Limit L 0 - ((phi2 L Real.pi + phi1 L (Real.pi / 2) -
        phi2 L (Real.pi / 2) - phi1 L 0) / Real.pi) * phi1 L 0) /
        (Real.sin L.θ * Real.cos L.θ)) ∧
    (∀ (L' : DiscontinuousDiracProblem) (μ μ' : ℕ → ℝ) {N₀ N₀' : ℕ} {C_eig C_eig' : ℝ},
      0 ≤ C_eig → 0 ≤ C_eig' →
      (∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
        |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) →
      (∀ n ≥ N₀', IsEigenvalue L' (μ' n : ℂ) ∧
        |μ' n - unperturbedEigenvalue L' n| ≤ C_eig' / (n : ℝ)) →
      nodalT1Star L 0 ≠ 0 → nodalT1Star L' 0 ≠ 0 →
      (∀ x ∈ Ioo (0 : ℝ) Real.pi, x ≠ Real.pi / 2 →
        ∃ (k_seq j_seq : ℕ → ℕ) (x_seq : ℕ → ℝ),
          Tendsto k_seq atTop atTop ∧ Tendsto x_seq atTop (𝓝 x) ∧
          (∀ r, 1 ≤ k_seq r) ∧
          (∀ r, x_seq r ∈ Ioo (0 : ℝ) Real.pi) ∧
          (∀ r, psi₁ L (μ (2 * k_seq r) : ℂ) (x_seq r) = 0) ∧
          (∀ r, psi₁ L' (μ' (2 * k_seq r) : ℂ) (x_seq r) = 0) ∧
          (x < Real.pi / 2 → ∀ r, x_seq r < Real.pi / 2 ∧
            |(μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r) - L.θ + Real.pi / 2) -
              (j_seq r : ℝ) * Real.pi| ≤ Real.pi / 2 ∧
            |(μ' (2 * k_seq r) * x_seq r - rho L'.V (x_seq r) - L'.θ + Real.pi / 2) -
              (j_seq r : ℝ) * Real.pi| ≤ Real.pi / 2) ∧
          (Real.pi / 2 < x → ∀ r, Real.pi / 2 < x_seq r ∧
            |(μ (2 * k_seq r) * x_seq r - rho L.V (x_seq r)) -
              ((j_seq r : ℝ) * Real.pi +
                Real.arctan (nodalC1Star L (2 * k_seq r) / nodalT1Star L (2 * k_seq r)))| ≤
              Real.pi / 2 ∧
            |(μ' (2 * k_seq r) * x_seq r - rho L'.V (x_seq r)) -
              ((j_seq r : ℝ) * Real.pi +
                Real.arctan (nodalC1Star L' (2 * k_seq r) / nodalT1Star L' (2 * k_seq r)))| ≤
              Real.pi / 2)) →
      L.θ = L'.θ ∧ (∀ x ∈ Icc (0 : ℝ) Real.pi, L.V x = L'.V x) ∧
      (L.θ ≠ 0 → L.θ ≠ Real.pi / 2 → L.m = L'.m)) := by
  have hθ_eq : L.θ = phi1 L 0 + Real.pi / 2 := by
    rw [phi1_def, rho_zero, mul_zero, zero_add]; ring
  have hγ_eq : gammaShiftEven L = phi2 L Real.pi + phi1 L (Real.pi / 2) -
      phi2 L (Real.pi / 2) - phi1 L 0 := by
    rw [phi2_def, phi1_def, phi2_def, phi1_def, L.rho_pi, rho_zero, mul_zero, zero_add]
    field_simp [Real.pi_ne_zero]; ring
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) Real.pi, x ≠ Real.pi / 2 →
      HasDerivAt (phi L) (L.V x + gammaShiftEven L / Real.pi) x ∧
      L.V x = deriv (phi L) x - (phi2 L Real.pi + phi1 L (Real.pi / 2) -
        phi2 L (Real.pi / 2) - phi1 L 0) / Real.pi := by
    intro x hx hx_ne
    have hd_main : HasDerivAt (phi L) (L.V x + gammaShiftEven L / Real.pi) x := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · have hd1 : HasDerivAt (phi1 L) (L.V x + gammaShiftEven L / Real.pi) x := by
          have hline : HasDerivAt (fun t : ℝ ↦ (gammaShiftEven L / Real.pi) * t)
              (gammaShiftEven L / Real.pi) x := by
            simpa using ((hasDerivAt_id x).const_mul (gammaShiftEven L / Real.pi) :
              HasDerivAt (fun t : ℝ ↦ (gammaShiftEven L / Real.pi) * t)
                ((gammaShiftEven L / Real.pi) * 1) x)
          exact ((hasDerivAt_rho L.hV_cont x).add hline).add_const (L.θ - Real.pi / 2)
        have heq_nhds : phi L =ᶠ[𝓝 x] phi1 L :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ phi_of_lt_half_pi L hy
        exact hd1.congr_of_eventuallyEq heq_nhds
      · have hd2 : HasDerivAt (phi2 L) (L.V x + gammaShiftEven L / Real.pi) x := by
          have hline : HasDerivAt (fun t : ℝ ↦ (gammaShiftEven L / Real.pi) * t)
              (gammaShiftEven L / Real.pi) x := by
            simpa using ((hasDerivAt_id x).const_mul (gammaShiftEven L / Real.pi) :
              HasDerivAt (fun t : ℝ ↦ (gammaShiftEven L / Real.pi) * t)
                ((gammaShiftEven L / Real.pi) * 1) x)
          exact ((hasDerivAt_rho L.hV_cont x).add hline).add_const
            (Real.arctan (nodalC1Star L 0 / nodalT1Star L 0))
        have heq_nhds : phi L =ᶠ[𝓝 x] phi2 L :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ phi_of_half_pi_lt L hy
        exact hd2.congr_of_eventuallyEq heq_nhds
    refine ⟨hd_main, ?_⟩
    rw [← hγ_eq, hd_main.deriv]
    ring
  have hm_rec : L.θ ≠ 0 → L.θ ≠ Real.pi / 2 →
      L.m = (psi1Limit L 0 - ((phi2 L Real.pi + phi1 L (Real.pi / 2) -
        phi2 L (Real.pi / 2) - phi1 L 0) / Real.pi) * phi1 L 0) /
        (Real.sin L.θ * Real.cos L.θ) := by
    intro hθ_ne0 hθ_ne
    have hθ_ioo : L.θ ∈ Ioo (0 : ℝ) Real.pi := ⟨lt_of_le_of_ne L.hθ.1 hθ_ne0.symm, L.hθ.2⟩
    have hsin_ne : Real.sin L.θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_ioo.1 hθ_ioo.2).ne'
    have hcos_ne : Real.cos L.θ ≠ 0 := by
      rcases lt_or_gt_of_ne hθ_ne with h1 | h2
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_ioo.1], h1⟩).ne'
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt h2 (by linarith [hθ_ioo.2])).ne
    have hsc_ne : Real.sin L.θ * Real.cos L.θ ≠ 0 := mul_ne_zero hsin_ne hcos_ne
    rw [← hγ_eq, psi1Limit_def, phi1_def, rho_zero]
    field_simp [hsc_ne]
    ring
  refine ⟨hθ_eq, hγ_eq, hderiv, hm_rec, ?_⟩
  intro L' μ μ' N₀ N₀' C_eig C_eig' hC_eig hC_eig' hμ hμ' hT₁₀ hT₁₀' hshared
  have hphi_L : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), phi L x = phi L' x := by
    intro x hx
    have hx_0pi : x ∈ Ioo (0 : ℝ) Real.pi := ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
    have hx_ne : x ≠ Real.pi / 2 := hx.2.ne
    obtain ⟨k_seq, j_seq, x_seq, hk_top, hx_lim, _, hx_0pi_seq, hpsi, hpsi', hL_br, _⟩ :=
      hshared x hx_0pi hx_ne
    have h1 := ((theorem2 L μ hC_eig hμ hx_0pi hx_ne).2 k_seq j_seq x_seq hk_top hx_lim
      hx_0pi_seq hpsi
      (fun hlt r ↦ ⟨(hL_br hlt r).1, (hL_br hlt r).2.1⟩)
      (fun hgt ↦ absurd hx.2 (not_lt.mpr hgt.le))).1
    have h2 := ((theorem2 L' μ' hC_eig' hμ' hx_0pi hx_ne).2 k_seq j_seq x_seq hk_top hx_lim
      hx_0pi_seq hpsi'
      (fun hlt r ↦ ⟨(hL_br hlt r).1, (hL_br hlt r).2.2⟩)
      (fun hgt ↦ absurd hx.2 (not_lt.mpr hgt.le))).1
    exact tendsto_nhds_unique h1 h2
  have hphi_R : ∀ x ∈ Ioo (Real.pi / 2) Real.pi, phi L x = phi L' x := by
    intro x hx
    have hx_0pi : x ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨(by positivity : (0 : ℝ) < Real.pi / 2).trans hx.1, hx.2⟩
    have hx_ne : x ≠ Real.pi / 2 := hx.1.ne'
    obtain ⟨k_seq, j_seq, x_seq, hk_top, hx_lim, _, hx_0pi_seq, hpsi, hpsi', _, hR_br⟩ :=
      hshared x hx_0pi hx_ne
    have h1 := ((theorem2 L μ hC_eig hμ hx_0pi hx_ne).2 k_seq j_seq x_seq hk_top hx_lim
      hx_0pi_seq hpsi
      (fun hlt ↦ absurd hx.1 (not_lt.mpr hlt.le))
      (fun hgt ↦ ⟨hT₁₀, fun r ↦ ⟨(hR_br hgt r).1, (hR_br hgt r).2.1⟩⟩)).1
    have h2 := ((theorem2 L' μ' hC_eig' hμ' hx_0pi hx_ne).2 k_seq j_seq x_seq hk_top hx_lim
      hx_0pi_seq hpsi'
      (fun hlt ↦ absurd hx.1 (not_lt.mpr hlt.le))
      (fun hgt ↦ ⟨hT₁₀', fun r ↦ ⟨(hR_br hgt r).1, (hR_br hgt r).2.2⟩⟩)).1
    exact tendsto_nhds_unique h1 h2
  have h1_eq : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), phi1 L x = phi1 L' x := by
    have hcl : closure (Ioo (0 : ℝ) (Real.pi / 2)) = Icc (0 : ℝ) (Real.pi / 2) :=
      closure_Ioo (by positivity : (0 : ℝ) ≠ Real.pi / 2)
    have h_eqOn : EqOn (phi1 L) (phi1 L') (closure (Ioo (0 : ℝ) (Real.pi / 2))) :=
      EqOn.closure (fun x hx ↦ by
        rw [← phi_of_lt_half_pi L hx.2, ← phi_of_lt_half_pi L' hx.2]; exact hphi_L x hx)
        (continuous_phi1 L) (continuous_phi1 L')
    rwa [hcl] at h_eqOn
  have h2_eq : ∀ x ∈ Icc (Real.pi / 2) Real.pi, phi2 L x = phi2 L' x := by
    have hcl : closure (Ioo (Real.pi / 2) Real.pi) = Icc (Real.pi / 2) Real.pi :=
      closure_Ioo (by linarith [Real.pi_pos] : Real.pi / 2 ≠ Real.pi)
    have h_eqOn : EqOn (phi2 L) (phi2 L') (closure (Ioo (Real.pi / 2) Real.pi)) :=
      EqOn.closure (fun x hx ↦ by
        rw [← phi_of_half_pi_lt L hx.1, ← phi_of_half_pi_lt L' hx.1]; exact hphi_R x hx)
        (continuous_phi2 L) (continuous_phi2 L')
    rwa [hcl] at h_eqOn
  have hθ_uniq : L.θ = L'.θ := by
    have h0 := h1_eq 0 ⟨le_rfl, by positivity⟩
    rw [phi1_def, phi1_def, rho_zero, rho_zero, mul_zero, mul_zero, zero_add, zero_add] at h0
    linarith
  have hγ_uniq : gammaShiftEven L = gammaShiftEven L' := by
    have hπ := h2_eq Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hR := h2_eq (Real.pi / 2) ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hL := h1_eq (Real.pi / 2) ⟨by positivity, le_rfl⟩
    have h0 := h1_eq 0 ⟨le_rfl, by positivity⟩
    rw [hγ_eq]
    have hγ' : gammaShiftEven L' = phi2 L' Real.pi + phi1 L' (Real.pi / 2) -
        phi2 L' (Real.pi / 2) - phi1 L' 0 := by
      rw [phi2_def, phi1_def, phi2_def, phi1_def, L'.rho_pi, rho_zero, mul_zero, zero_add]
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hrhoL_eq : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), rho L.V x = rho L'.V x := by
    intro x hx
    have h1 := h1_eq x hx
    rw [phi1_def, phi1_def, hθ_uniq, hγ_uniq] at h1
    linarith
  have hpsi_L : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), psiLimit L x = psiLimit L' x := by
    intro x hx
    have hx_0pi : x ∈ Ioo (0 : ℝ) Real.pi := ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
    have hx_ne : x ≠ Real.pi / 2 := hx.2.ne
    obtain ⟨k_seq, j_seq, x_seq, hk_top, hx_lim, _, hx_0pi_seq, hpsi, hpsi', hL_br, _⟩ :=
      hshared x hx_0pi hx_ne
    have h1 := ((theorem2 L μ hC_eig hμ hx_0pi hx_ne).2 k_seq j_seq x_seq hk_top hx_lim
      hx_0pi_seq hpsi
      (fun hlt r ↦ ⟨(hL_br hlt r).1, (hL_br hlt r).2.1⟩)
      (fun hgt ↦ absurd hx.2 (not_lt.mpr hgt.le))).2.1 hx.2
    have h2 := ((theorem2 L' μ' hC_eig' hμ' hx_0pi hx_ne).2 k_seq j_seq x_seq hk_top hx_lim
      hx_0pi_seq hpsi'
      (fun hlt r ↦ ⟨(hL_br hlt r).1, (hL_br hlt r).2.2⟩)
      (fun hgt ↦ absurd hx.2 (not_lt.mpr hgt.le))).2.1 hx.2
    have heq_f : ∀ r, (2 * (k_seq r : ℝ)) ^ 2 *
        (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * (k_seq r : ℝ)) -
          gammaShiftEven L / ((2 * (k_seq r : ℝ)) * Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * (k_seq r : ℝ))) -
          rho L.V (x_seq r) / (2 * (k_seq r : ℝ)) -
          (L.θ - Real.pi / 2) / (2 * (k_seq r : ℝ))) =
        (2 * (k_seq r : ℝ)) ^ 2 *
        (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * (k_seq r : ℝ)) -
          gammaShiftEven L' / ((2 * (k_seq r : ℝ)) * Real.pi) *
            ((j_seq r : ℝ) * Real.pi / (2 * (k_seq r : ℝ))) -
          rho L'.V (x_seq r) / (2 * (k_seq r : ℝ)) -
          (L'.θ - Real.pi / 2) / (2 * (k_seq r : ℝ))) := fun r ↦ by
      have hxr_icc : x_seq r ∈ Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨(hx_0pi_seq r).1.le, (hL_br hx.2 r).1.le⟩
      rw [hγ_uniq, hθ_uniq, hrhoL_eq (x_seq r) hxr_icc]
    exact tendsto_nhds_unique h1 (by simpa only [← heq_f, Nat.cast_mul, Nat.cast_ofNat] using h2)
  have hV_ioo : ∀ x ∈ Ioo (0 : ℝ) Real.pi, x ≠ Real.pi / 2 → L.V x = L'.V x := by
    intro x hx hx_ne
    have h1 : HasDerivAt (phi L) (L.V x + gammaShiftEven L / Real.pi) x :=
      (hderiv x hx hx_ne).1
    have h2 : HasDerivAt (phi L') (L'.V x + gammaShiftEven L' / Real.pi) x := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · have hd1 : HasDerivAt (phi1 L') (L'.V x + gammaShiftEven L' / Real.pi) x := by
          have hline : HasDerivAt (fun t : ℝ ↦ (gammaShiftEven L' / Real.pi) * t)
              (gammaShiftEven L' / Real.pi) x := by
            simpa using ((hasDerivAt_id x).const_mul (gammaShiftEven L' / Real.pi) :
              HasDerivAt (fun t : ℝ ↦ (gammaShiftEven L' / Real.pi) * t)
                ((gammaShiftEven L' / Real.pi) * 1) x)
          exact ((hasDerivAt_rho L'.hV_cont x).add hline).add_const (L'.θ - Real.pi / 2)
        exact hd1.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ phi_of_lt_half_pi L' hy)
      · have hd2 : HasDerivAt (phi2 L') (L'.V x + gammaShiftEven L' / Real.pi) x := by
          have hline : HasDerivAt (fun t : ℝ ↦ (gammaShiftEven L' / Real.pi) * t)
              (gammaShiftEven L' / Real.pi) x := by
            simpa using ((hasDerivAt_id x).const_mul (gammaShiftEven L' / Real.pi) :
              HasDerivAt (fun t : ℝ ↦ (gammaShiftEven L' / Real.pi) * t)
                ((gammaShiftEven L' / Real.pi) * 1) x)
          exact ((hasDerivAt_rho L'.hV_cont x).add hline).add_const
            (Real.arctan (nodalC1Star L' 0 / nodalT1Star L' 0))
        exact hd2.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ phi_of_half_pi_lt L' hy)
    have hder_eq : deriv (phi L) x = deriv (phi L') x := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · have hev : phi L =ᶠ[𝓝 x] phi L' :=
          Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hlt) fun y hy ↦ hphi_L y hy
        exact hev.deriv_eq
      · have hev : phi L =ᶠ[𝓝 x] phi L' :=
          Filter.eventually_of_mem (Ioo_mem_nhds hgt hx.2) fun y hy ↦ hphi_R y hy
        exact hev.deriv_eq
    have he1 := h1.deriv
    have he2 := h2.deriv
    linarith [congrArg (· / Real.pi) hγ_uniq]
  have hV_eq : ∀ x ∈ Icc (0 : ℝ) Real.pi, L.V x = L'.V x := by
    have hcl : closure (Ioo (0 : ℝ) Real.pi \ {Real.pi / 2}) = Icc (0 : ℝ) Real.pi := by
      apply Subset.antisymm
      · exact isClosed_Icc.closure_subset_iff.mpr fun y hy ↦ ⟨hy.1.1.le, hy.1.2.le⟩
      · intro y hy
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := min (ε / 4) (Real.pi / 8)
        have hδ : 0 < δ := lt_min (by positivity) (by positivity)
        have hδ_le_ε : δ ≤ ε / 4 := min_le_left _ _
        have hδ_le_pi : δ ≤ Real.pi / 8 := min_le_right _ _
        by_cases hy0 : y < Real.pi / 2
        · by_cases h1 : y + δ < Real.pi / 2
          · refine ⟨y + δ, ⟨⟨by linarith [hy.1], h1.trans (by linarith [Real.pi_pos])⟩, h1.ne⟩,
              ?_⟩
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            linarith
          · have hge : Real.pi / 2 ≤ y + δ := not_lt.mp h1
            refine ⟨y - δ, ⟨⟨by linarith [Real.pi_pos, hδ_le_pi, hge],
              by linarith [Real.pi_pos]⟩, (by linarith : y - δ < Real.pi / 2).ne⟩, ?_⟩
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            linarith
        · by_cases hy2 : Real.pi / 2 < y
          · by_cases h1 : Real.pi / 2 < y - δ
            · refine ⟨y - δ, ⟨⟨lt_trans (by positivity) h1, by linarith [hy.2]⟩, h1.ne'⟩, ?_⟩
              rw [Real.dist_eq, abs_of_pos (by linarith)]
              linarith
            · have hle : y - δ ≤ Real.pi / 2 := not_lt.mp h1
              refine ⟨y + δ, ⟨⟨by linarith [Real.pi_pos, hy2],
                by linarith [Real.pi_pos, hδ_le_pi, hle]⟩,
                (by linarith : Real.pi / 2 < y + δ).ne'⟩, ?_⟩
              rw [Real.dist_eq, abs_of_neg (by linarith)]
              linarith
          · have hy_eq : y = Real.pi / 2 := le_antisymm (not_lt.mp hy2) (not_lt.mp hy0)
            subst hy_eq
            refine ⟨Real.pi / 2 + δ, ⟨⟨by linarith [Real.pi_pos],
              by linarith [Real.pi_pos, hδ_le_pi]⟩,
              (by linarith : Real.pi / 2 < Real.pi / 2 + δ).ne'⟩, ?_⟩
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            linarith
    have h_eqOn : EqOn L.V L'.V (closure (Ioo (0 : ℝ) Real.pi \ {Real.pi / 2})) :=
      EqOn.closure (fun x hx ↦ hV_ioo x hx.1 hx.2) L.hV_cont L'.hV_cont
    rwa [hcl] at h_eqOn
  refine ⟨hθ_uniq, hV_eq, fun hθ_ne0 hθ_ne ↦ ?_⟩
  have hpsi1_cont : Continuous (psi1Limit L) := by
    have heq : psi1Limit L = fun x ↦
        (gammaShiftEven L ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L 0 / Real.pi) * x +
          (gammaShiftEven L / Real.pi) * (rho L.V x + L.θ - Real.pi / 2) +
          L.m * Real.sin L.θ * Real.cos L.θ + L.m ^ 2 * x / 2 := rfl
    rw [heq]
    exact (((continuous_const.mul continuous_id).add
      (continuous_const.mul ((L.continuous_rho.add continuous_const).sub continuous_const))).add
        continuous_const).add ((continuous_const.mul continuous_id).div_const 2)
  have hpsi1_cont' : Continuous (psi1Limit L') := by
    have heq : psi1Limit L' = fun x ↦
        (gammaShiftEven L' ^ 2 / Real.pi ^ 2 - eigenvalueShiftLimit L' 0 / Real.pi) * x +
          (gammaShiftEven L' / Real.pi) * (rho L'.V x + L'.θ - Real.pi / 2) +
          L'.m * Real.sin L'.θ * Real.cos L'.θ + L'.m ^ 2 * x / 2 := rfl
    rw [heq]
    exact (((continuous_const.mul continuous_id).add
      (continuous_const.mul ((L'.continuous_rho.add continuous_const).sub continuous_const))).add
        continuous_const).add ((continuous_const.mul continuous_id).div_const 2)
  have hpsi1_0 : psi1Limit L 0 = psi1Limit L' 0 := by
    have hcl : closure (Ioo (0 : ℝ) (Real.pi / 2)) = Icc (0 : ℝ) (Real.pi / 2) :=
      closure_Ioo (by positivity : (0 : ℝ) ≠ Real.pi / 2)
    have h_eqOn : EqOn (psi1Limit L) (psi1Limit L') (Icc (0 : ℝ) (Real.pi / 2)) := by
      rw [← hcl]
      refine EqOn.closure (fun x hx ↦ ?_) hpsi1_cont hpsi1_cont'
      have hx1 : psiLimit L x = psi1Limit L x := ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
      have hx2 : psiLimit L' x = psi1Limit L' x := ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
      linarith [hpsi_L x hx]
    exact h_eqOn ⟨le_rfl, by positivity⟩
  rw [hm_rec hθ_ne0 hθ_ne]
  have hm_rec' : L'.m = (psi1Limit L' 0 - ((phi2 L' Real.pi + phi1 L' (Real.pi / 2) -
      phi2 L' (Real.pi / 2) - phi1 L' 0) / Real.pi) * phi1 L' 0) /
      (Real.sin L'.θ * Real.cos L'.θ) := by
    have hθ_ne0' : L'.θ ≠ 0 := hθ_uniq ▸ hθ_ne0
    have hθ_ne' : L'.θ ≠ Real.pi / 2 := hθ_uniq ▸ hθ_ne
    have hθ' : L'.θ ∈ Ioo (0 : ℝ) Real.pi := ⟨lt_of_le_of_ne L'.hθ.1 hθ_ne0'.symm, L'.hθ.2⟩
    have hsin_ne : Real.sin L'.θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2).ne'
    have hcos_ne : Real.cos L'.θ ≠ 0 := by
      rcases lt_or_gt_of_ne hθ_ne' with h1 | h2
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ'.1], h1⟩).ne'
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt h2 (by linarith [hθ'.2])).ne
    have hsc_ne : Real.sin L'.θ * Real.cos L'.θ ≠ 0 := mul_ne_zero hsin_ne hcos_ne
    have hγ' : gammaShiftEven L' = phi2 L' Real.pi + phi1 L' (Real.pi / 2) -
        phi2 L' (Real.pi / 2) - phi1 L' 0 := by
      rw [phi2_def, phi1_def, phi2_def, phi1_def, L'.rho_pi, rho_zero, mul_zero, zero_add]
      field_simp [Real.pi_ne_zero]; ring
    rw [← hγ', psi1Limit_def, phi1_def, rho_zero]
    field_simp [hsc_ne]
    ring
  have h0 := h1_eq 0 ⟨le_rfl, by positivity⟩
  have hL2 := h1_eq (Real.pi / 2) ⟨by positivity, le_rfl⟩
  have hR2 := h2_eq (Real.pi / 2) ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hπ := h2_eq Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [hm_rec', h0, hL2, hR2, hπ, hθ_uniq, hpsi1_0]

/-- Non-degenerate explicit discontinuous Dirac problem `L_ex` realizing Example 1
(`main.tex`, lines 786–830):
`V(x) = -cos x`, `θ = 1`, `β = 1`, `σ = 2`, `m = 2`. -/
@[expose] noncomputable def exampleProblem : DiscontinuousDiracProblem where
  θ := 1
  β := 1
  σ := 2
  m := 2
  V := fun x ↦ -Real.cos x
  hθ := ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩
  hβ := ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩
  hσ := by norm_num
  hV_cont := Real.continuous_cos.neg
  hV_sobolev := by
    refine ⟨Real.sin, ?_, fun x _ ↦ ?_⟩
    · have htop : MemLp Real.sin ⊤ (volume.restrict (Ioc (0 : ℝ) Real.pi)) :=
        ContinuousOn.memLp_top_restrict_of_subset_isCompact
          Real.continuous_sin.continuousOn isCompact_Icc measurableSet_Ioc
          Ioc_subset_Icc_self
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) Real.pi)) :=
        ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
      exact htop.mono_exponent (by simp)
    · rw [integral_sin]; ring
  hV_mean := by simp [integral_cos]

/-- Complete verified formalization of Example 1: `L_ex` satisfies every joint hypothesis of
`nodal_count_and_ordering` (for all sufficiently large `n`, both odd and even), `theorem2`, and
`theorem3` (same-quadrant `θ = β = 1 ∈ [0, π/2)`, `T₁*(0) ≠ 0`, `T₁*(1) ≠ 0`, and existing
eigenvalues `μ` from `eigenvalue_exists_unique_and_asymp`), `phi1 L_ex x = -sin x + 1 - π/2`,
`phi2 L_ex x = -sin x + 1 - π/2` (correcting the `-4 cot 1` misprint of `main.tex`), and
`theorem3` recovers `θ = 1`, `γ₀ = 0`, `V(x) = -cos x`, and `m = 2`. -/
theorem example1 :
    let L := exampleProblem
    (L.θ ∈ Ioo (0 : ℝ) Real.pi ∧ L.β ∈ Ioo (0 : ℝ) Real.pi ∧
      ((L.θ < Real.pi / 2 ∧ L.β < Real.pi / 2) ∨ (Real.pi / 2 < L.θ ∧ Real.pi / 2 < L.β)) ∧
      L.θ ≠ Real.pi / 2 ∧ nodalT1Star L 0 ≠ 0 ∧ nodalT1Star L 1 ≠ 0) ∧
    (∃ (μ : ℕ → ℝ) (N₀ : ℕ) (C_eig : ℝ), 0 ≤ C_eig ∧
      (∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
        |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) ∧
      (∃ N_nodal : ℕ, ∀ n : ℕ, N_nodal ≤ n → ∃ x_node : Fin n → ℝ,
        StrictMono x_node ∧ (∀ j : Fin n, x_node j ∈ Ioo (0 : ℝ) Real.pi) ∧
        (∀ x ∈ Icc (0 : ℝ) Real.pi,
          psi₁ L (μ n : ℂ) x = 0 ↔ ∃ j : Fin n, x_node j = x)) ∧
      (∀ x ∈ Ioo (0 : ℝ) Real.pi, x ≠ Real.pi / 2 →
        ∃ (k_seq : ℕ → ℕ) (x_seq : ℕ → ℝ),
          Tendsto k_seq atTop atTop ∧ Tendsto x_seq atTop (𝓝 x) ∧
          (∀ r, x_seq r ∈ evenNodalSet L μ))) ∧
    (∀ x, rho L.V x = -Real.sin x) ∧
    gammaShiftEven L = 0 ∧
    (∀ x, phi1 L x = -Real.sin x + (1 - Real.pi / 2)) ∧
    (∀ x, phi2 L x = -Real.sin x + (1 - Real.pi / 2)) ∧
    (phi1 L 0 + Real.pi / 2 = 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) Real.pi, x ≠ Real.pi / 2 →
      deriv (phi L) x - (phi2 L Real.pi + phi1 L (Real.pi / 2) -
        phi2 L (Real.pi / 2) - phi1 L 0) / Real.pi = -Real.cos x) ∧
    ((psi1Limit L 0 - ((phi2 L Real.pi + phi1 L (Real.pi / 2) -
        phi2 L (Real.pi / 2) - phi1 L 0) / Real.pi) * phi1 L 0) /
        (Real.sin L.θ * Real.cos L.θ) = 2) := by
  intro L
  have hθ_lt : L.θ < Real.pi / 2 := by
    dsimp only [L, exampleProblem]; linarith [Real.pi_gt_three]
  have hθ_ioo : L.θ ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨by dsimp only [L, exampleProblem]; positivity, by linarith [Real.pi_gt_three]⟩
  have hβ_ioo : L.β ∈ Ioo (0 : ℝ) Real.pi := hθ_ioo
  have hrho : ∀ x, rho L.V x = -Real.sin x := fun x ↦ by
    dsimp only [L, exampleProblem, rho]
    rw [intervalIntegral.integral_neg, integral_cos, Real.sin_zero, sub_zero]
  have hrho_half : rho L.V (Real.pi / 2) = -1 := by
    rw [hrho, Real.sin_pi_div_two]
  have hγ_zero : gammaParam L = 0 := by
    rw [gammaParam_def, hrho_half]
    have harg : 2 * (-1 : ℝ) + L.θ + L.β = 0 := by dsimp only [L, exampleProblem]; ring
    rw [harg, Real.sin_zero, mul_zero]
  have hγShift_zero : gammaShiftEven L = 0 := by
    rw [gammaShiftEven_def, gammaShift_def, hγ_zero, Real.arcsin_zero, mul_zero, sub_zero]
    dsimp only [L, exampleProblem]; ring
  have hT₁₀ : nodalT1Star L 0 ≠ 0 := by
    rw [nodalT1Star_def, hγ_zero, Real.arcsin_zero, hrho_half]
    have harg : L.β - (-1 : ℝ) ^ (0 : ℕ) * 0 + 2 * (-1 : ℝ) = -L.θ := by
      dsimp only [L, exampleProblem]; ring
    rw [harg, Real.sin_neg, pow_zero, mul_one]
    have hsum : sigmaPlus L.σ * Real.sin L.θ - sigmaMinus L.σ * -Real.sin L.θ =
        L.σ * Real.sin L.θ := by
      rw [mul_neg, sub_neg_eq_add, ← add_mul, sigmaPlus_add_sigmaMinus]
    rw [hsum]
    exact mul_ne_zero L.hσ.ne' (Real.sin_pos_of_pos_of_lt_pi hθ_ioo.1 hθ_ioo.2).ne'
  have hT₁₁ : nodalT1Star L 1 ≠ 0 := by
    rw [nodalT1Star_def, hγ_zero, Real.arcsin_zero, hrho_half]
    have harg : L.β - (-1 : ℝ) ^ (1 : ℕ) * 0 + 2 * (-1 : ℝ) = -L.θ := by
      dsimp only [L, exampleProblem]; ring
    rw [harg, Real.sin_neg, pow_one, mul_neg_one, neg_mul, sub_neg_eq_add]
    have hsum : sigmaPlus L.σ * Real.sin L.θ + sigmaMinus L.σ * -Real.sin L.θ =
        L.σ⁻¹ * Real.sin L.θ := by
      have hid : sigmaPlus L.σ * Real.sin L.θ + sigmaMinus L.σ * -Real.sin L.θ =
          (sigmaPlus L.σ - sigmaMinus L.σ) * Real.sin L.θ := by ring
      rw [hid, sigmaPlus_sub_sigmaMinus]
    rw [hsum]
    exact mul_ne_zero (inv_ne_zero L.hσ.ne') (Real.sin_pos_of_pos_of_lt_pi hθ_ioo.1 hθ_ioo.2).ne'
  have harc_C1T1 : Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) = 1 - Real.pi / 2 := by
    have hT1_val : nodalT1Star L 0 = L.σ * Real.sin L.θ := by
      rw [nodalT1Star_def, hγ_zero, Real.arcsin_zero, hrho_half]
      have harg : L.β - (-1 : ℝ) ^ (0 : ℕ) * 0 + 2 * (-1 : ℝ) = -L.θ := by
        dsimp only [L, exampleProblem]; ring
      rw [harg, Real.sin_neg, pow_zero, mul_one, mul_neg, sub_neg_eq_add, ← add_mul,
        sigmaPlus_add_sigmaMinus]
    have hC1_val : nodalC1Star L 0 = -L.σ * Real.cos L.θ := by
      rw [nodalC1Star_def, hγ_zero, Real.arcsin_zero, hrho_half]
      have harg : L.β - (-1 : ℝ) ^ (0 : ℕ) * 0 + 2 * (-1 : ℝ) = -L.θ := by
        dsimp only [L, exampleProblem]; ring
      rw [harg, Real.cos_neg, pow_zero, mul_one]
      have hid : -sigmaPlus L.σ * Real.cos L.θ - sigmaMinus L.σ * Real.cos L.θ =
          -(sigmaPlus L.σ + sigmaMinus L.σ) * Real.cos L.θ := by ring
      rw [hid, sigmaPlus_add_sigmaMinus]
    have hdiv_eq : nodalC1Star L 0 / nodalT1Star L 0 = Real.tan (1 - Real.pi / 2) := by
      rw [hC1_val, hT1_val]
      have hsin_eq : Real.sin (1 - Real.pi / 2) = -Real.cos 1 := by
        rw [Real.sin_sub_pi_div_two]
      have hcos_eq : Real.cos (1 - Real.pi / 2) = Real.sin 1 := by
        rw [Real.cos_sub_pi_div_two]
      rw [Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
      have hθ1 : L.θ = 1 := rfl
      rw [hθ1]
      field_simp [L.hσ.ne']
    rw [hdiv_eq]
    exact Real.arctan_tan (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])
  have hphi1_eq : ∀ x, phi1 L x = -Real.sin x + (1 - Real.pi / 2) := fun x ↦ by
    rw [phi1_def, hrho, hγShift_zero, zero_div, zero_mul, add_zero]
    have hθ1 : L.θ = 1 := rfl
    rw [hθ1]
  have hphi2_eq : ∀ x, phi2 L x = -Real.sin x + (1 - Real.pi / 2) := fun x ↦ by
    rw [phi2_def, hrho, hγShift_zero, zero_div, zero_mul, add_zero, harc_C1T1]
  refine ⟨⟨hθ_ioo, hβ_ioo, Or.inl ⟨hθ_lt, hθ_lt⟩, hθ_lt.ne, hT₁₀, hT₁₁⟩, ?_, hrho, hγShift_zero,
      hphi1_eq, hphi2_eq, ?_, ?_, ?_⟩
  · obtain ⟨N₀, _, C_eig, _, hC_pos, heig⟩ := eigenvalue_exists_unique_and_asymp L
    choose μ_int hμ_spec using fun (k : ℤ) hk ↦ (heig k hk).exists
    let μ : ℕ → ℝ := fun n ↦
      if hn : (N₀ : ℤ) ≤ |(n : ℤ)| then μ_int (n : ℤ) hn else 0
    have hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
        |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ) := by
      intro n hn
      have hzn : (N₀ : ℤ) ≤ |(n : ℤ)| := by
        rw [abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast hn
      have hsp := hμ_spec (n : ℤ) hzn
      have hμeq : μ n = μ_int (n : ℤ) hzn := dite_eq_left hzn
      rw [hμeq]
      refine ⟨hsp.2.1, ?_⟩
      have hcast : |(↑(n : ℤ) : ℝ)| = (n : ℝ) := by simp
      rw [hcast] at hsp
      exact hsp.2.2
    obtain ⟨N_nodal, hnodal⟩ := nodal_count_and_ordering L μ hC_pos.le hμ_asymp
      (Or.inl ⟨hθ_lt, hθ_lt⟩)
    refine ⟨μ, N₀, C_eig, hC_pos.le, hμ_asymp, ⟨N_nodal, fun n hn ↦ ?_⟩, fun x hx hx_ne ↦ ?_⟩
    · obtain ⟨x_node, hsmono, hx_ioo, hiff, _⟩ := hnodal n hn
      exact ⟨x_node, hsmono, hx_ioo, hiff⟩
    · obtain ⟨⟨k_seq, _, x_seq, hk_top, hx_lim, hx_ev, _⟩, _⟩ :=
        theorem2 L μ hC_pos.le hμ_asymp hx hx_ne
      exact ⟨k_seq, x_seq, hk_top, hx_lim, hx_ev⟩
  · have h3 := (theorem3 L).1
    exact h3.symm
  · intro x hx hx_ne
    have h3 := ((theorem3 L).2.2.1 x hx hx_ne).2
    have hVx : L.V x = -Real.cos x := rfl
    linarith
  · have hm3 := (theorem3 L).2.2.2.1 hθ_ioo.1.ne' hθ_lt.ne
    have hm_val : L.m = 2 := rfl
    linarith

/-- Non-degenerate discontinuous Dirac problem with `V = 0, θ = β = 1, σ = 2, m = 2`,
jointly satisfying all hypotheses of `nodal_count_and_ordering` for **every** sufficiently
large `n` (both odd and even). -/
noncomputable def nodalAllNWitness : DiscontinuousDiracProblem where
  θ := 1
  β := 1
  σ := 2
  m := 2
  V := fun _ ↦ 0
  hθ := ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩
  hβ := ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩
  hσ := by norm_num
  hV_cont := continuous_const
  hV_sobolev := ⟨fun _ ↦ 0, by simp [MemLp], fun _ _ ↦ by simp⟩
  hV_mean := by simp

/-- Joint non-vacuity of `nodal_count_and_ordering` for all sufficiently large `n` (both odd and
even) on `nodalAllNWitness`. -/
theorem nodal_count_all_n_nonvacuous :
    let L := nodalAllNWitness
    (L.θ ∈ Ioo (0 : ℝ) Real.pi ∧ L.β ∈ Ioo (0 : ℝ) Real.pi ∧
      ((L.θ < Real.pi / 2 ∧ L.β < Real.pi / 2) ∨ (Real.pi / 2 < L.θ ∧ Real.pi / 2 < L.β)) ∧
      nodalT1Star L 0 ≠ 0 ∧ nodalT1Star L 1 ≠ 0) ∧
    (∃ (μ : ℕ → ℝ) (N₀ N_nodal : ℕ) (C_eig : ℝ), 0 ≤ C_eig ∧
      (∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
        |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) ∧
      (∀ n ≥ N_nodal, ∃ x_node : Fin n → ℝ,
        StrictMono x_node ∧ (∀ j : Fin n, x_node j ∈ Ioo (0 : ℝ) Real.pi) ∧
        (∀ x ∈ Icc (0 : ℝ) Real.pi, psi₁ L (μ n : ℂ) x = 0 ↔ ∃ j : Fin n, x_node j = x))) := by
  intro L
  have hθ_lt : L.θ < Real.pi / 2 := by dsimp only [L, nodalAllNWitness]; linarith [Real.pi_gt_three]
  have hθ_ioo : L.θ ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨by dsimp only [L, nodalAllNWitness]; positivity, by linarith [Real.pi_gt_three]⟩
  have hρ : ∀ x, rho L.V x = 0 := fun x ↦ by dsimp only [L, nodalAllNWitness, rho]; simp
  have hsp : sigmaPlus L.σ = 5 / 4 := by dsimp only [L, nodalAllNWitness, sigmaPlus]; norm_num
  have hsm : sigmaMinus L.σ = 3 / 4 := by dsimp only [L, nodalAllNWitness, sigmaMinus]; norm_num
  have hsin1_gt : (2 / Real.pi) < Real.sin 1 := by
    have h := Real.mul_lt_sin zero_lt_one (by linarith [Real.pi_gt_three])
    linarith
  have hsin1_ge : (5 / 8 : ℝ) < Real.sin 1 := by
    have hpi_lt : Real.pi < 16 / 5 := by
      have := Real.pi_lt_d2
      linarith
    have hmul : (5 / 8 : ℝ) * Real.pi < 2 := by linarith
    exact lt_trans (by rwa [lt_div_iff₀ Real.pi_pos]) hsin1_gt
  have hT₁_ne : ∀ k : ℕ, nodalT1Star L k ≠ 0 := fun k ↦ by
    rw [nodalT1Star_def]
    have hθ1 : L.θ = 1 := rfl
    have h1 : |sigmaMinus L.σ * (-1 : ℝ) ^ k *
        Real.sin (L.β - (-1 : ℝ) ^ k * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))| <
        sigmaPlus L.σ * Real.sin L.θ := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, hsm, hsp, hθ1]
      have har := Real.abs_sin_le_one
        (L.β - (-1 : ℝ) ^ k * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))
      have h34 : |3 / 4| * |Real.sin
          (L.β - (-1 : ℝ) ^ k * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))| ≤
          3 / 4 * 1 := by
        rw [abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left har (by norm_num)
      linarith
    intro heq
    have h2 : sigmaPlus L.σ * Real.sin L.θ =
        sigmaMinus L.σ * (-1 : ℝ) ^ k *
          Real.sin (L.β - (-1 : ℝ) ^ k * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)) :=
      sub_eq_zero.mp heq
    have h3 : |sigmaPlus L.σ * Real.sin L.θ| = sigmaPlus L.σ * Real.sin L.θ :=
      abs_of_pos (by rw [hsp, hθ1]; linarith)
    linarith [h3 ▸ congrArg abs h2]
  have hT₁₀ : nodalT1Star L 0 ≠ 0 := hT₁_ne 0
  have hT₁₁ : nodalT1Star L 1 ≠ 0 := hT₁_ne 1
  refine ⟨⟨hθ_ioo, hθ_ioo, Or.inl ⟨hθ_lt, hθ_lt⟩, hT₁₀, hT₁₁⟩, ?_⟩
  obtain ⟨N₀, _, C_eig, _, hC_pos, heig⟩ := eigenvalue_exists_unique_and_asymp L
  choose μ_int hμ_spec using fun (k : ℤ) hk ↦ (heig k hk).exists
  let μ : ℕ → ℝ := fun n ↦
    if hn : (N₀ : ℤ) ≤ |(n : ℤ)| then μ_int (n : ℤ) hn else 0
  have hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ) := by
    intro n hn
    have hzn : (N₀ : ℤ) ≤ |(n : ℤ)| := by
      rw [abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast hn
    have hsp := hμ_spec (n : ℤ) hzn
    have hμeq : μ n = μ_int (n : ℤ) hzn := dite_eq_left hzn
    rw [hμeq]
    refine ⟨hsp.2.1, ?_⟩
    have hcast : |(↑(n : ℤ) : ℝ)| = (n : ℝ) := by simp
    rw [hcast] at hsp
    exact hsp.2.2
  obtain ⟨N_nodal, hnodal⟩ := nodal_count_and_ordering L μ hC_pos.le hμ_asymp
    (Or.inl ⟨hθ_lt, hθ_lt⟩)
  refine ⟨μ, N₀, N_nodal, C_eig, hC_pos.le, hμ_asymp, fun n hn ↦ ?_⟩
  obtain ⟨x_node, hsmono, hx_ioo, hiff, _⟩ := hnodal n hn
  exact ⟨x_node, hsmono, hx_ioo, hiff⟩

end

end Papers.arxiv_2503_01403
