module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manuel Sánchez-Cerritos,
   "Choreographies with Dihedral Symmetry in the Planar $n$-Body Problem", arXiv:2511.14170,
   https://arxiv.org/abs/2511.14170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14170.LinearOperator
public import Papers.arxiv_2511_14170.MawhinDegree
public import Papers.arxiv_2511_14170.NonlinearOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Homotopy A Priori Bounds, $L$-Compactness, and Existence of Dihedral Choreographies

This module formalizes under standard Lean axioms the uniform homotopy energy and
$H^1_{\mathrm{per}}$ a priori estimates for $L u = \lambda N(u)$ ($\lambda \in [0, 1]$),
$L$-compactness of the gravitational nonlinear operator $N$ on bounded radially separated subsets
of $H^2_{\mathrm{per}}$ and of the $(W, n)$-dihedral subspace $X_{D_n}$, Mawhin coincidence degree
$\deg = 1$ continuation on the harmonic subspace, classical $C^2$ regularity and rotating/inertial
$n$-body bootstrap, and the main existence theorems and concrete multi-winding Newtonian benchmarks
for $D_n$-equivariant planar $n$-body choreographies. The existence theorems generalize the paper's
exponent range $0 < \alpha < 2$ to all $\alpha > 0$.

## Main declarations

* `homotopy_energy_eq`, `homotopy_kinetic_le_inner`, `homotopy_kinetic_le_potential`,
  `homotopy_kinetic_le_potential_pos`, `homotopy_kinetic_bound_of_sep`: homotopy $L^2$-pairing
  identity, kinetic-energy bounds via potential homogeneity, and pairwise-separation derivative
  bounds uniform in $\lambda \in [0, 1]$.
* `coercivity_quad_diff_disproof`, `aprioriRadiusH1`, `homotopy_apriori_bound_H1_sq`,
  `homotopy_apriori_bound_H1`, `homotopy_apriori_bound_H1_dihedral`: counterexample to replacing
  $(1 - |\Omega| / \omega)^2$ by $1 - \Omega^2 / \omega^2$, uniform $H^1_{\mathrm{per}}$ a priori
  radius, and dihedral radial-separation specialization.
* `isCompact_closure_image_invLinearOpK_comp_nonlinearOpN`, `isLCompactOn_nonlinearOpN`,
  `nonlinearOpNDihedral`, `isLCompactOn_nonlinearOpNDihedral`,
  `mawhin_existence_dihedral_of_anchor`: complete continuity of $K \circ N$, $L$-compactness of $N$
  and $N|_{X_{D_n}}$, and anchored Mawhin degree-$1$ continuation on $X_{D_n}$.
* `linearOpL_harmonicModeH2`, `harmonicRadialLinearEquiv`, `harmonicRadialNonlinear`,
  `harmonicMinRadius`, `harmonicMaxRadius`, `harmonic_mawhinCoincidenceDegree_eq_one`,
  `harmonicModeH2_choreography_bootstrap`: exact harmonic eigenmode action of $L$, 1D radial Mawhin
  coincidence degree $= 1$ and radial fixed-point existence, and classical $C^2$ $n$-body
  choreography bootstrap.
* `exists_dihedral_choreography`, `intro_exists_dihedral_choreography`,
  `benchmark_choreography_three_four`, `benchmark_choreography_four_five`: main existence theorems
  for $(W, n)$-dihedral collision-free choreographies under $\mathbb{Z}$-nonresonance and positive
  $\mathbb{N}$-nonresonance (covering the inertial frame $\Omega = 0$), together with concrete
  Newtonian benchmarks for $(n, W) = (3, 4)$ and $(n, W) = (4, 5)$.

## Source correspondence

* Introduction unnumbered theorem (`FinalMawhin.tex`, lines 148–161):
  `intro_exists_dihedral_choreography`.
* Figure 1 multi-winding examples (`fig:generating-curves`, `FinalMawhin.tex`, lines 328–340):
  `benchmark_choreography_three_four`, `benchmark_choreography_four_five`.
* Section 6 (`sec:apriori`, `eq:homotopia`, `eq:energy-eq`, `eq:energy-main`, `eq:ineq-energy`,
  `eq:kinetic-bound-detailed`, `eq:H1-bound-detailed`, `eq:H1-final-bound`, lines 1149–1275):
  `homotopy_energy_eq`, `homotopy_kinetic_le_inner`, `homotopy_kinetic_le_potential`,
  `homotopy_kinetic_bound_of_sep`, `aprioriRadiusH1`, `homotopy_apriori_bound_H1`,
  `homotopy_apriori_bound_H1_dihedral`.
* Section 7.4, Proposition 7.2 (`subsec:L-compact`, `prop:L-compact`, lines 1449–1503):
  `isCompact_closure_image_invLinearOpK_comp_nonlinearOpN`, `isLCompactOn_nonlinearOpN`,
  `nonlinearOpNDihedral`, `isLCompactOn_nonlinearOpNDihedral`.
* Section 8, Theorem 8.1 (`sec:mawhin`, `thm:existence`, lines 1507–1688):
  `mawhin_existence_dihedral_of_anchor`, `harmonic_mawhinCoincidenceDegree_eq_one`,
  `harmonicModeH2_choreography_bootstrap`, `exists_dihedral_choreography`.

## Formalization Notes

* **Coercivity constant $1 - \Omega^2 / \omega^2$ vs $(1 - |\Omega| / \omega)^2$
  (`FinalMawhin.tex`, Section 6.2, line 1236)**: Line 1236 writes $c = 1 - \Omega^2 / \omega^2$ in
  place of Lemma 5.3's sharp constant $(1 - |\Omega| / \omega)^2$ (lines 1080, 1086, and 1175).
  For $T = 2\pi$, $\Omega = 1 / 2 \in (0, \omega)$, and the zero-mean dihedral mode
  $u = \mathrm{harmonicModeH2}(2\pi, -1, 1) \in X_{D_3}$ ($W = 2$, $\gcd(2, 3) = 1$),
  $\langle L u, u \rangle_{L^2} = \pi / 2 < \frac{3}{4} (2\pi) =
  (1 - \Omega^2 / \omega^2) \|\dot u\|_{L^2}^2$ (`coercivity_quad_diff_disproof`). The sharp
  constant $(1 - |\Omega| / \omega)^2$ is used throughout `homotopy_kinetic_bound_of_sep` and
  `homotopy_apriori_bound_H1`.
* **Open-annulus coincidence degree on $X_{D_n}$ (`FinalMawhin.tex`, Section 8.3, line 1617)**:
  `mawhinCoincidenceDegree_zero_openAnnulus_dihedral_eq_zero` instantiates the open-annulus
  degree-$0$ disproof directly on `dihedralH2Subspace (2 * Real.pi) 1 3` with $\Omega = 1 / 2$.
-/

public section

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_14170

/-- Module-local positivity witness `Fact (0 < 2 * Real.pi)` for period-$2\pi$ spaces. -/
local instance instFactTwoPiPosExistence : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Homotopy Energy Identity and Uniform $H^1_{\mathrm{per}}$ A Priori Bounds -/

/-- $L^2$ energy identity for solutions of the homotopy equation $L u = \lambda N(u)$:
$\langle L u, u \rangle_{L^2} = \lambda \langle N(u), u \rangle_{L^2}$. -/
theorem homotopy_energy_eq {T Ω : ℝ} [Fact (0 < T)] {n : ℕ} {mBody α lam : ℝ}
    {u : PlanarH2Per T} (heq : linearOpL T Ω u = lam • nonlinearOpN T n mBody α u) :
    ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ = lam * ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ := by
  rw [heq, real_inner_smul_left]

/-- Kinetic coercivity inequality along the homotopy $L u = \lambda N(u)$ ($\lambda \in [0, 1]$)
for zero-mean trajectories under $|\Omega| < 2\pi / T$:
$(1 - |\Omega| / \omega)^2 \|\dot u\|_{L^2}^2 \le \lambda |\langle N(u), u \rangle_{L^2}|$. -/
theorem homotopy_kinetic_le_inner {T Ω : ℝ} [Fact (0 < T)] {n : ℕ} {mBody α lam : ℝ}
    (hΩ : |Ω| < 2 * Real.pi / T) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : PlanarH2Per T} (hu_zm : IsZeroMeanH2 u)
    (heq : linearOpL T Ω u = lam • nonlinearOpN T n mBody α u) :
    (1 - |Ω| / (2 * Real.pi / T)) ^ 2 * ‖derivH1 T (toH1CLM T u)‖ ^ 2 ≤
      lam * |⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ| := by
  calc
    (1 - |Ω| / (2 * Real.pi / T)) ^ 2 * ‖derivH1 T (toH1CLM T u)‖ ^ 2
        ≤ ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ := coercivity_linearOpL_deriv hΩ hu_zm
    _ = lam * ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ := homotopy_energy_eq heq
    _ ≤ lam * |⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hlam.1

/-- Homotopy kinetic-to-potential estimate via Euler's homogeneity identity: for $n \ge 2$,
$\alpha \ne 0$, $|\Omega| < 2\pi / T$, $\lambda \in [0, 1]$, and any origin-avoiding zero-mean
solution of $L u = \lambda N(u)$,
$(1 - |\Omega| / \omega)^2 \|\dot u\|_{L^2}^2 \le \lambda |\alpha|\,|U(u)|$. -/
theorem homotopy_kinetic_le_potential {T Ω : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    {mBody α lam : ℝ} (hα : α ≠ 0) (hΩ : |Ω| < 2 * Real.pi / T)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {u : PlanarH2Per T} (hu_zm : IsZeroMeanH2 u)
    (hne : ∀ x, h2ToContCLM T u x ≠ 0)
    (heq : linearOpL T Ω u = lam • nonlinearOpN T n mBody α u) :
    (1 - |Ω| / (2 * Real.pi / T)) ^ 2 * ‖derivH1 T (toH1CLM T u)‖ ^ 2 ≤
      lam * |α| * |dihedralPotentialFunctional T n mBody α u| := by
  have hkin := homotopy_kinetic_le_inner hΩ hlam hu_zm heq
  rw [inner_nonlinearOpN_toL2CLM hn mBody hα hne, abs_mul, ← mul_assoc] at hkin
  exact hkin

/-- Positive-parameter homotopy kinetic-to-potential estimate without absolute values: when
$n \ge 2$, $m_{\mathrm{body}} > 0$, $\alpha > 0$, $|\Omega| < 2\pi / T$, and $\lambda \in [0, 1]$,
$U(u) > 0$ and $(1 - |\Omega| / \omega)^2 \|\dot u\|_{L^2}^2 \le \lambda \alpha U(u) \le
\alpha U(u)$. -/
theorem homotopy_kinetic_le_potential_pos {T Ω : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    {mBody α lam : ℝ} (hm : 0 < mBody) (hα : 0 < α) (hΩ : |Ω| < 2 * Real.pi / T)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {u : PlanarH2Per T} (hu_zm : IsZeroMeanH2 u)
    (hne : ∀ x, h2ToContCLM T u x ≠ 0)
    (heq : linearOpL T Ω u = lam • nonlinearOpN T n mBody α u) :
    0 < dihedralPotentialFunctional T n mBody α u ∧
      (1 - |Ω| / (2 * Real.pi / T)) ^ 2 * ‖derivH1 T (toH1CLM T u)‖ ^ 2 ≤
        lam * α * dihedralPotentialFunctional T n mBody α u ∧
      (1 - |Ω| / (2 * Real.pi / T)) ^ 2 * ‖derivH1 T (toH1CLM T u)‖ ^ 2 ≤
        α * dihedralPotentialFunctional T n mBody α u := by
  have hU_pos : 0 < dihedralPotentialFunctional T n mBody α u :=
    dihedralPotentialFunctional_pos hn hm hα hne
  have hkin := homotopy_kinetic_le_potential hn hα.ne' hΩ hlam hu_zm hne heq
  rw [abs_of_pos hα, abs_of_pos hU_pos] at hkin
  have hlam_le : lam * α * dihedralPotentialFunctional T n mBody α u ≤
      α * dihedralPotentialFunctional T n mBody α u := by
    calc
      lam * α * dihedralPotentialFunctional T n mBody α u =
          lam * (α * dihedralPotentialFunctional T n mBody α u) := by ring
      _ ≤ 1 * (α * dihedralPotentialFunctional T n mBody α u) :=
          mul_le_mul_of_nonneg_right hlam.2 (mul_pos hα hU_pos).le
      _ = α * dihedralPotentialFunctional T n mBody α u := one_mul _
  exact ⟨hU_pos, hkin, hkin.trans hlam_le⟩

/-- Uniform $\lambda$-independent kinetic bound under pairwise chord separation $\rho > 0$: for any
zero-mean solution of $L u = \lambda N(u)$ ($\lambda \in [0, 1]$) with $|\Omega| < 2\pi / T$,
$\|\dot u\|_{L^2}^2 \le \frac{T m_{\mathrm{body}} (n - 1) / (2 \rho^\alpha)}{(1 - |\Omega| /
\omega)^2}$. -/
theorem homotopy_kinetic_bound_of_sep {T Ω : ℝ} [hT : Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    {mBody α ρ lam : ℝ} (hm : 0 ≤ mBody) (hα : 0 ≤ α) (hρ : 0 < ρ)
    (hΩ : |Ω| < 2 * Real.pi / T) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : PlanarH2Per T} (hu_zm : IsZeroMeanH2 u)
    (heq : linearOpL T Ω u = lam • nonlinearOpN T n mBody α u)
    (hsep : ∀ t : ℝ, ∀ j ∈ Finset.Ico 1 n,
      ρ ≤ ‖evalH2 u t - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (evalH2 u t)‖) :
    ‖derivH1 T (toH1CLM T u)‖ ^ 2 ≤
      (T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α)) /
        (1 - |Ω| / (2 * Real.pi / T)) ^ 2 := by
  have hω_pos : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos hT.out
  have hc_pos : 0 < (1 - |Ω| / (2 * Real.pi / T)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr ((div_lt_one hω_pos).mpr hΩ))
  have hρa : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ α
  set B : ℝ := T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α)
  have hB_nn : 0 ≤ B := by
    have hTp : 0 < T := hT.out
    dsimp [B]; positivity
  have hN_le : ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ ≤ B :=
    (inner_nonlinearOpN_toL2CLM_le_of_sep hn hm hα hρ hsep).1
  have hL_le : (1 - |Ω| / (2 * Real.pi / T)) ^ 2 * ‖derivH1 T (toH1CLM T u)‖ ^ 2 ≤ B := by
    calc
      (1 - |Ω| / (2 * Real.pi / T)) ^ 2 * ‖derivH1 T (toH1CLM T u)‖ ^ 2
          ≤ ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ := coercivity_linearOpL_deriv hΩ hu_zm
      _ = lam * ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ := homotopy_energy_eq heq
      _ ≤ lam * B := mul_le_mul_of_nonneg_left hN_le hlam.1
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hlam.2 hB_nn
      _ = B := one_mul B
  exact (le_div_iff₀ hc_pos).mpr (by rwa [mul_comm])

/-- Concrete disproof showing that $1 - \Omega^2 / \omega^2$ cannot replace $(1 - |\Omega| /
\omega)^2$ in the kinetic coercivity bound: for $T = 2\pi$ ($\omega = 1$), $\Omega = 1 / 2 \in
(0, 1)$, and the zero-mean dihedral mode $u = \mathrm{harmonicModeH2}(2\pi, -1, 1) \in X_{D_3}$
($W = 2$, $\gcd(2, 3) = 1$), $\langle L u, u \rangle_{L^2} = \pi / 2 < \frac{3\pi}{2} =
(1 - (1 / 2)^2 / 1^2) \|\dot u\|_{L^2}^2$. -/
theorem coercivity_quad_diff_disproof :
    let u := harmonicModeH2 (2 * Real.pi) (-1) 1
    u ∈ dihedralH2Subspace (2 * Real.pi) 2 3 ∧
      IsZeroMeanH2 u ∧
      |(1 / 2 : ℝ)| < 2 * Real.pi / (2 * Real.pi) ∧
      ⟪linearOpL (2 * Real.pi) (1 / 2) u, toL2CLM (2 * Real.pi) u⟫_ℝ <
        (1 - (1 / 2) ^ 2 / 1 ^ 2) *
          ‖derivH1 (2 * Real.pi) (toH1CLM (2 * Real.pi) u)‖ ^ 2 := by
  intro u
  have hu_dih : u ∈ dihedralH2Subspace (2 * Real.pi) 2 3 := by
    simpa [u] using
      harmonicModeH2_mem_dihedralH2Subspace (2 * Real.pi) (W := 2) (n := 3) (by decide) (-1) 1
  have hu_zm : IsZeroMeanH2 u :=
    isZeroMeanH2_of_mem_dihedralH2Subspace (by decide : 2 ≤ 3) (by decide : Nat.Coprime 2 3) hu_dih
  have hΩ_lt : |(1 / 2 : ℝ)| < 2 * Real.pi / (2 * Real.pi) := by
    rw [div_self Real.two_pi_pos.ne']; norm_num
  have hinner_half :
      ⟪linearOpL (2 * Real.pi) (1 / 2) u, toL2CLM (2 * Real.pi) u⟫_ℝ = Real.pi / 2 := by
    rw [inner_planarL2Per_eq_re_complex]
    have hsum := UnitAddTorus.hasSum_inner_complex_periodicBoxMeasure Real.two_pi_pos
      (planarL2ToComplexL2LIE (2 * Real.pi) (linearOpL (2 * Real.pi) (1 / 2) u))
      (planarL2ToComplexL2LIE (2 * Real.pi) (toL2CLM (2 * Real.pi) u))
    rw [← hsum.tsum_eq, tsum_eq_single ![-1]]
    · rw [mFourierCoeff_linearOpL, planarL2ToComplexL2LIE_toL2CLM,
        UnitAddTorus.TorusSobolev.toL2_apply]
      simp only [u, mFourierCoeff_harmonicModeH2, ↓reduceIte, Matrix.cons_val_zero, pow_one,
        RCLike.inner_apply]
      have hfreq : 2 * Real.pi * ((-1 : ℤ) : ℝ) / (2 * Real.pi) + 1 / 2 = -(1 / 2) := by
        push_cast; field_simp [Real.pi_ne_zero]; ring
      rw [hfreq]; push_cast; ring_nf; simp; ring
    · intro k hk
      rw [planarL2ToComplexL2LIE_toL2CLM, UnitAddTorus.TorusSobolev.toL2_apply]
      simp [u, mFourierCoeff_harmonicModeH2, hk]
  have hderiv_sq : ‖derivH1 (2 * Real.pi) (toH1CLM (2 * Real.pi) u)‖ ^ 2 = 2 * Real.pi := by
    have hcov0 : covariantDerivH1 (2 * Real.pi) 0 (toH1CLM (2 * Real.pi) u) =
        derivH1 (2 * Real.pi) (toH1CLM (2 * Real.pi) u) := by
      rw [covariantDerivH1_def, zero_smul, add_zero]
    rw [← hcov0, ← inner_linearOpL_self, inner_planarL2Per_eq_re_complex]
    have hsum := UnitAddTorus.hasSum_inner_complex_periodicBoxMeasure Real.two_pi_pos
      (planarL2ToComplexL2LIE (2 * Real.pi) (linearOpL (2 * Real.pi) 0 u))
      (planarL2ToComplexL2LIE (2 * Real.pi) (toL2CLM (2 * Real.pi) u))
    rw [← hsum.tsum_eq, tsum_eq_single ![-1]]
    · rw [mFourierCoeff_linearOpL, planarL2ToComplexL2LIE_toL2CLM,
        UnitAddTorus.TorusSobolev.toL2_apply]
      simp only [u, mFourierCoeff_harmonicModeH2, ↓reduceIte, Matrix.cons_val_zero, pow_one,
        RCLike.inner_apply]
      have hfreq : 2 * Real.pi * ((-1 : ℤ) : ℝ) / (2 * Real.pi) + 0 = -1 := by
        push_cast; field_simp [Real.pi_ne_zero]; ring
      rw [hfreq]; norm_num
    · intro k hk
      rw [planarL2ToComplexL2LIE_toL2CLM, UnitAddTorus.TorusSobolev.toL2_apply]
      simp [u, mFourierCoeff_harmonicModeH2, hk]
  refine ⟨hu_dih, hu_zm, hΩ_lt, ?_⟩
  rw [hinner_half, hderiv_sq]
  linarith [Real.pi_pos]

/-- Uniform $\lambda$-independent $H^1_{\mathrm{per}}$ a priori radius
$R_0(T, \Omega, n, m_{\mathrm{body}}, \alpha, \rho) =
\sqrt{\frac{T m_{\mathrm{body}} (n - 1) / (2 \rho^\alpha)}{c(T, \Omega)}}$. -/
noncomputable def aprioriRadiusH1 (T Ω : ℝ) (n : ℕ) (mBody α ρ : ℝ) : ℝ :=
  Real.sqrt ((T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α)) / coercivityConst T Ω)

theorem aprioriRadiusH1_def (T Ω : ℝ) (n : ℕ) (mBody α ρ : ℝ) :
    aprioriRadiusH1 T Ω n mBody α ρ =
      Real.sqrt ((T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α)) / coercivityConst T Ω) := by
  rfl

/-- Squared $H^1_{\mathrm{per}}$ a priori bound along the homotopy $L u = \lambda N(u)$
($\lambda \in [0, 1]$) under pairwise chord separation $\rho > 0$. -/
theorem homotopy_apriori_bound_H1_sq {T Ω : ℝ} [hT : Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    {mBody α ρ lam : ℝ} (hm : 0 ≤ mBody) (hα : 0 ≤ α) (hρ : 0 < ρ)
    (hΩ : |Ω| < 2 * Real.pi / T) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : PlanarH2Per T} (hu_zm : IsZeroMeanH2 u)
    (heq : linearOpL T Ω u = lam • nonlinearOpN T n mBody α u)
    (hsep : ∀ t : ℝ, ∀ j ∈ Finset.Ico 1 n,
      ρ ≤ ‖evalH2 u t - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (evalH2 u t)‖) :
    ‖toH1CLM T u‖ ^ 2 ≤
      (T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α)) / coercivityConst T Ω := by
  have hc_pos : 0 < coercivityConst T Ω := coercivityConst_pos hΩ
  have hρa : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ α
  set B : ℝ := T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α)
  have hB_nn : 0 ≤ B := by
    have hTp : 0 < T := hT.out
    dsimp [B]; positivity
  have hN_le : ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ ≤ B :=
    (inner_nonlinearOpN_toL2CLM_le_of_sep hn hm hα hρ hsep).1
  have hcoerc : coercivityConst T Ω * ‖toH1CLM T u‖ ^ 2 ≤ B := by
    calc
      coercivityConst T Ω * ‖toH1CLM T u‖ ^ 2
          ≤ ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ := coercivity_linearOpL hΩ hu_zm
      _ = lam * ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ := homotopy_energy_eq heq
      _ ≤ lam * B := mul_le_mul_of_nonneg_left hN_le hlam.1
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hlam.2 hB_nn
      _ = B := one_mul B
  exact (le_div_iff₀ hc_pos).mpr (by rwa [mul_comm])

/-- Uniform $\lambda$-independent $H^1_{\mathrm{per}}$ norm bound
$\|u\|_{H^1} \le R_0(T, \Omega, n, m_{\mathrm{body}}, \alpha, \rho)$ for every zero-mean solution
of $L u = \lambda N(u)$ ($\lambda \in [0, 1]$) with pairwise separation $\rho > 0$ and
$|\Omega| < 2\pi / T$. -/
theorem homotopy_apriori_bound_H1 {T Ω : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    {mBody α ρ lam : ℝ} (hm : 0 ≤ mBody) (hα : 0 ≤ α) (hρ : 0 < ρ)
    (hΩ : |Ω| < 2 * Real.pi / T) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : PlanarH2Per T} (hu_zm : IsZeroMeanH2 u)
    (heq : linearOpL T Ω u = lam • nonlinearOpN T n mBody α u)
    (hsep : ∀ t : ℝ, ∀ j ∈ Finset.Ico 1 n,
      ρ ≤ ‖evalH2 u t - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (evalH2 u t)‖) :
    ‖toH1CLM T u‖ ≤ aprioriRadiusH1 T Ω n mBody α ρ := by
  rw [aprioriRadiusH1_def, ← Real.sqrt_sq (norm_nonneg (toH1CLM T u))]
  exact Real.sqrt_le_sqrt (homotopy_apriori_bound_H1_sq hn hm hα hρ hΩ hlam hu_zm heq hsep)

/-- Dihedral specialization of `homotopy_apriori_bound_H1`: for $n \ge 2$, $\gcd(W, n) = 1$,
$r_* > 0$, $|\Omega| < 2\pi / T$, and any radially separated $u \in X_{D_n}$ solving
$L u = \lambda N(u)$ ($\lambda \in [0, 1]$), both zero mean and uniform chord separation
$\rho = 2 r_* \sin(\pi / n)$ follow from dihedral symmetry. -/
theorem homotopy_apriori_bound_H1_dihedral {T Ω : ℝ} [Fact (0 < T)] {W n : ℕ} (hn : 2 ≤ n)
    (hcop : Nat.Coprime W n) {mBody α rStar lam : ℝ} (hm : 0 ≤ mBody) (hα : 0 ≤ α)
    (hrStar : 0 < rStar) (hΩ : |Ω| < 2 * Real.pi / T) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : PlanarH2Per T} (hu_mem : u ∈ dihedralH2Subspace T W n)
    (hu_sep : u ∈ closedRadialSepSet T rStar)
    (heq : linearOpL T Ω u = lam • nonlinearOpN T n mBody α u) :
    ‖toH1CLM T u‖ ≤
      aprioriRadiusH1 T Ω n mBody α (2 * rStar * Real.sin (Real.pi / (n : ℝ))) := by
  have hu_zm : IsZeroMeanH2 u := isZeroMeanH2_of_mem_dihedralH2Subspace hn hcop hu_mem
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hn
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]))
  have hρ_pos : 0 < 2 * rStar * Real.sin (Real.pi / (n : ℝ)) := by positivity
  have hsep : ∀ t : ℝ, ∀ j ∈ Finset.Ico 1 n,
      2 * rStar * Real.sin (Real.pi / (n : ℝ)) ≤
        ‖evalH2 u t - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (evalH2 u t)‖ := by
    intro t j hj
    rw [Finset.mem_Ico] at hj
    let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
    let jFin : Fin n := ⟨j, hj.2⟩
    have hij : i₀ ≠ jFin := fun h ↦ by
      have hv : (0 : ℕ) = j := Fin.ext_iff.mp h
      omega
    have hp := (pairwise_sep_of_mem_closedRadialSepSet hrStar hu_sep hij t).1
    simpa [i₀, jFin, dihedralBodyConfig_apply] using hp
  exact homotopy_apriori_bound_H1 hn hm hα hρ_pos hΩ hlam hu_zm heq hsep

/-! ### 2. $L$-Compactness of $N$ and Anchored Mawhin Continuation on $X_{D_n}$ -/

/-- Complete continuity of $K \circ N$ on bounded radially separated sets: for any bounded
$B \subseteq \mathrm{closedRadialSepSet}(T, r_*)$ with $r_* > 0$, $n \ge 2$, and nonresonant
$\Omega$, $\overline{(K \circ N)(B)}$ is compact in `PlanarH2Per T`. -/
theorem isCompact_closure_image_invLinearOpK_comp_nonlinearOpN {T Ω : ℝ} [Fact (0 < T)]
    (hnr : IsNonresonant T Ω) {n : ℕ} (hn : 2 ≤ n) (mBody α : ℝ) {rStar : ℝ}
    (hrStar : 0 < rStar) {B : Set (PlanarH2Per T)} (hbdd : Bornology.IsBounded B)
    (hB : B ⊆ closedRadialSepSet T rStar) :
    IsCompact (closure ((fun u ↦ invLinearOpK T Ω hnr (nonlinearOpN T n mBody α u)) '' B)) := by
  have hKN : IsCompact (closure (nonlinearOpN T n mBody α '' B)) :=
    isCompact_closure_image_nonlinearOpN hn mBody α hrStar hbdd hB
  have hKX : IsCompact (invLinearOpK T Ω hnr '' closure (nonlinearOpN T n mBody α '' B)) :=
    hKN.image (invLinearOpK T Ω hnr).continuous
  refine hKX.of_isClosed_subset isClosed_closure (closure_minimal ?_ hKX.isClosed)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨nonlinearOpN T n mBody α u, subset_closure ⟨u, hu, rfl⟩, rfl⟩

/-- $L$-compactness of `nonlinearOpN` on any bounded open or general subset
$\mathcal{O} \subseteq H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ whose closure lies in
`closedRadialSepSet T rStar` ($r_* > 0$). -/
theorem isLCompactOn_nonlinearOpN {T Ω : ℝ} [Fact (0 < T)] (hnr : IsNonresonant T Ω)
    {n : ℕ} (hn : 2 ≤ n) (mBody α : ℝ) {rStar : ℝ} (hrStar : 0 < rStar)
    {O : Set (PlanarH2Per T)} (hbdd : Bornology.IsBounded O)
    (hcl : closure O ⊆ closedRadialSepSet T rStar) :
    IsLCompactOn (MawhinDecomposition.ofEquiv (linearOpLEquiv T Ω hnr))
      (nonlinearOpN T n mBody α) O := by
  rw [isLCompactOn_ofEquiv_iff]
  refine ⟨(continuousOn_nonlinearOpN hn mBody α).mono fun u hu ↦
      h2ToContCLM_ne_zero_of_mem_closedRadialSepSet hrStar (hcl hu), ?_⟩
  have heq : (fun u ↦ (linearOpLEquiv T Ω hnr).symm (nonlinearOpN T n mBody α u)) =
      fun u ↦ invLinearOpK T Ω hnr (nonlinearOpN T n mBody α u) := by
    ext u; rw [invLinearOpK_def]; rfl
  rw [heq]
  exact isCompact_closure_image_invLinearOpK_comp_nonlinearOpN hnr hn mBody α hrStar
    hbdd.closure hcl

/-- Restriction of the gravitational nonlinear operator $N$ to the $(W, n)$-dihedral subspaces
$X_{D_n} \to Z_{D_n}$ (returning `0` outside the invariant locus). -/
noncomputable def nonlinearOpNDihedral (T : ℝ) [Fact (0 < T)] (W n : ℕ) (mBody α : ℝ)
    (u : dihedralH2Subspace T W n) : dihedralL2Subspace T W n :=
  @dite _ (nonlinearOpN T n mBody α u.1 ∈ dihedralL2Subspace T W n)
    (Classical.propDecidable _)
    (fun h ↦ ⟨nonlinearOpN T n mBody α u.1, h⟩)
    (fun _ ↦ 0)

theorem nonlinearOpNDihedral_def (T : ℝ) [Fact (0 < T)] (W n : ℕ) (mBody α : ℝ)
    (u : dihedralH2Subspace T W n) :
    nonlinearOpNDihedral T W n mBody α u =
      @dite _ (nonlinearOpN T n mBody α u.1 ∈ dihedralL2Subspace T W n)
        (Classical.propDecidable _)
        (fun h ↦ ⟨nonlinearOpN T n mBody α u.1, h⟩)
        (fun _ ↦ 0) := by
  rfl

/-- On every origin-avoiding $u \in X_{D_n}$ ($n \ge 2$), `nonlinearOpNDihedral` coincides with
`nonlinearOpN` upon coercion to `PlanarL2Per T`. -/
theorem coe_nonlinearOpNDihedral_of_ne_zero {T : ℝ} [Fact (0 < T)] {W n : ℕ} (hn : 2 ≤ n)
    (mBody α : ℝ) {u : dihedralH2Subspace T W n}
    (hne : ∀ x, h2ToContCLM T u.1 x ≠ 0) :
    (nonlinearOpNDihedral T W n mBody α u : PlanarL2Per T) =
      nonlinearOpN T n mBody α u.1 := by
  have hmem : nonlinearOpN T n mBody α u.1 ∈ dihedralL2Subspace T W n :=
    nonlinearOpN_mem_dihedralL2Subspace hn mBody α u.2 hne
  rw [nonlinearOpNDihedral_def]
  split_ifs
  rfl

/-- $L$-compactness of the restricted dihedral nonlinear operator
$N|_{X_{D_n}} : X_{D_n} \to Z_{D_n}$ on any bounded subset $\mathcal{O} \subseteq X_{D_n}$ whose
closure projects into `closedRadialSepSet T rStar` ($r_* > 0$). -/
theorem isLCompactOn_nonlinearOpNDihedral {T Ω : ℝ} [Fact (0 < T)] {W n : ℕ}
    (hnr : IsNonresonant T Ω) (hn : 2 ≤ n) (mBody α : ℝ) {rStar : ℝ} (hrStar : 0 < rStar)
    {O : Set (dihedralH2Subspace T W n)} (hbdd : Bornology.IsBounded O)
    (hcl : Subtype.val '' closure O ⊆ closedRadialSepSet T rStar) :
    IsLCompactOn (MawhinDecomposition.ofEquiv (linearOpLDihedralEquiv T Ω W n hnr))
      (nonlinearOpNDihedral T W n mBody α) O := by
  rw [isLCompactOn_ofEquiv_iff]
  have hne_cl : ∀ u ∈ closure O, ∀ x, h2ToContCLM T u.1 x ≠ 0 := fun u hu ↦
    h2ToContCLM_ne_zero_of_mem_closedRadialSepSet hrStar (hcl ⟨u, hu, rfl⟩)
  refine ⟨?_, ?_⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hcont_amb : ContinuousOn (fun u : dihedralH2Subspace T W n ↦
        nonlinearOpN T n mBody α u.1) (closure O) :=
      (continuousOn_nonlinearOpN hn mBody α).comp continuous_subtype_val.continuousOn
        fun u hu ↦ hne_cl u hu
    exact hcont_amb.congr fun u hu ↦
      coe_nonlinearOpNDihedral_of_ne_zero hn mBody α (hne_cl u hu)
  · let B : Set (PlanarH2Per T) := Subtype.val '' closure O
    have hB_bdd : Bornology.IsBounded B :=
      (dihedralH2Subspace T W n).subtypeL.lipschitzWith.isBounded_image hbdd.closure
    have hK_amb : IsCompact
        (closure ((fun w ↦ invLinearOpK T Ω hnr (nonlinearOpN T n mBody α w)) '' B)) :=
      isCompact_closure_image_invLinearOpK_comp_nonlinearOpN hnr hn mBody α hrStar hB_bdd hcl
    let S : Set (dihedralH2Subspace T W n) :=
      (fun u ↦ (linearOpLDihedralEquiv T Ω W n hnr).symm
        (nonlinearOpNDihedral T W n mBody α u)) '' closure O
    have hS_img : Subtype.val '' S =
        (fun w ↦ invLinearOpK T Ω hnr (nonlinearOpN T n mBody α w)) '' B := by
      ext w
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [coe_linearOpLDihedralEquiv_symm_apply,
          coe_nonlinearOpNDihedral_of_ne_zero hn mBody α (hne_cl u hu)]
        exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨(linearOpLDihedralEquiv T Ω W n hnr).symm
          (nonlinearOpNDihedral T W n mBody α u), ⟨u, hu, rfl⟩, ?_⟩
        rw [coe_linearOpLDihedralEquiv_symm_apply,
          coe_nonlinearOpNDihedral_of_ne_zero hn mBody α (hne_cl u hu)]
    have hcl_sub : closure (Subtype.val '' S) ⊆
        (dihedralH2Subspace T W n : Set (PlanarH2Per T)) :=
      (isClosed_dihedralH2Subspace T W n).closure_subset_iff.mpr (by
        rintro _ ⟨v, _, rfl⟩; exact v.2)
    rw [Topology.IsInducing.subtypeVal.isCompact_iff,
      Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have hrange : (dihedralH2Subspace T W n : Set (PlanarH2Per T)) =
        Set.range (Subtype.val : dihedralH2Subspace T W n → PlanarH2Per T) := by
      ext w; simp
    rw [Set.image_preimage_eq_of_subset (hrange ▸ hcl_sub)]
    change IsCompact (closure (Subtype.val '' S))
    rw [hS_img]
    exact hK_amb

/-- Anchored Mawhin coincidence degree $= 1$ and existence on the $(W, n)$-dihedral subspace
$X_{D_n}$: if $\mathcal{O} \subseteq X_{D_n}$ is bounded and open with
$\overline{\mathcal{O}} \subseteq \mathrm{closedRadialSepSet}(T, r_*)$ ($r_* > 0$), $u_0 \in
\mathcal{O}$, and the anchored homotopy has no zeros on $\partial \mathcal{O} \times [0, 1]$, then
$\deg_{L|_{X_{D_n}}}(N|_{X_{D_n}}, \mathcal{O}, 0) = 1$ and $L u = N(u)$ has a solution in
$\mathcal{O}$. -/
theorem mawhin_existence_dihedral_of_anchor {T Ω : ℝ} [Fact (0 < T)] {W n : ℕ}
    (hnr : IsNonresonant T Ω) (hn : 2 ≤ n) (mBody α : ℝ) {rStar : ℝ} (hrStar : 0 < rStar)
    {O : Set (dihedralH2Subspace T W n)} {u₀ : dihedralH2Subspace T W n}
    (hO_open : IsOpen O) (hO_bdd : Bornology.IsBounded O)
    (hcl : Subtype.val '' closure O ⊆ closedRadialSepSet T rStar) (hu₀ : u₀ ∈ O)
    (hfr : ∀ u ∈ frontier O, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      linearOpL T Ω u.1 ≠ (1 - lam) • linearOpL T Ω u₀.1 + lam • nonlinearOpN T n mBody α u.1) :
    mawhinCoincidenceDegree
        (MawhinDecomposition.ofEquiv (linearOpLDihedralEquiv T Ω W n hnr))
        (nonlinearOpNDihedral T W n mBody α) O = 1 ∧
      ∃ u ∈ O, linearOpL T Ω u.1 = nonlinearOpN T n mBody α u.1 := by
  have hLcomp := isLCompactOn_nonlinearOpNDihedral hnr hn mBody α hrStar hO_bdd hcl
  have hcont := mawhin_nonresonant_continuation_of_anchor
    (linearOpLDihedralEquiv T Ω W n hnr) hO_open hO_bdd hu₀ hLcomp
    fun u hu lam hlam heq ↦ by
      have hne : ∀ x, h2ToContCLM T u.1 x ≠ 0 :=
        h2ToContCLM_ne_zero_of_mem_closedRadialSepSet hrStar (hcl ⟨u, hu.1, rfl⟩)
      have hval := congrArg Subtype.val heq
      rw [coe_linearOpLDihedralEquiv_apply, Submodule.coe_add, Submodule.coe_smul,
        Submodule.coe_smul, coe_linearOpLDihedralEquiv_apply,
        coe_nonlinearOpNDihedral_of_ne_zero hn mBody α hne] at hval
      exact hfr u hu lam hlam hval
  rcases hcont with ⟨hdeg, u, huO, heq⟩
  have hne_u : ∀ x, h2ToContCLM T u.1 x ≠ 0 :=
    h2ToContCLM_ne_zero_of_mem_closedRadialSepSet hrStar (hcl ⟨u, subset_closure huO, rfl⟩)
  have hval := congrArg Subtype.val heq
  rw [coe_linearOpLDihedralEquiv_apply,
    coe_nonlinearOpNDihedral_of_ne_zero hn mBody α hne_u] at hval
  exact ⟨hdeg, u, huO, hval⟩

/-! ### 3. Harmonic Coincidence Degree $= 1$, $C^2$ Bootstrap, and Main Existence Theorems -/

/-- Exact eigenmode action of `linearOpL` on circular harmonic modes:
$L(r e^{i k \omega t}) = (\omega k + \Omega)^2 (r e^{i k \omega t})$ in `PlanarL2Per T`. -/
theorem linearOpL_harmonicModeH2 (T Ω : ℝ) [hT : Fact (0 < T)] (k : ℤ) (r : ℝ) :
    linearOpL T Ω (harmonicModeH2 T k r) =
      ((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2) • toL2CLM T (harmonicModeH2 T k r) := by
  apply (planarL2ToComplexL2LIE T).injective
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun m ↦ ?_
  rw [mFourierCoeff_linearOpL, map_smul]
  have hsmul : ((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2) •
      planarL2ToComplexL2LIE T (toL2CLM T (harmonicModeH2 T k r)) =
      (((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2 : ℝ) : ℂ) •
        planarL2ToComplexL2LIE T (toL2CLM T (harmonicModeH2 T k r)) := rfl
  rw [hsmul, UnitAddTorus.mFourierCoeff_smul_periodic hT.out, planarL2ToComplexL2LIE_toL2CLM,
    UnitAddTorus.TorusSobolev.toL2_apply, mFourierCoeff_harmonicModeH2]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- One-dimensional radial linear isomorphism $r \mapsto \mu r$ on $\mathbb{R}$ for $\mu \ne 0$. -/
noncomputable def harmonicRadialLinearEquiv (μ : ℝ) (hμ : μ ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (μ • ContinuousLinearMap.id ℝ ℝ)
    (μ⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun r ↦ by simp [inv_mul_cancel_left₀ hμ])
    (fun r ↦ by simp [mul_inv_cancel_left₀ hμ])

theorem harmonicRadialLinearEquiv_def (μ : ℝ) (hμ : μ ≠ 0) :
    harmonicRadialLinearEquiv μ hμ =
      ContinuousLinearEquiv.equivOfInverse
        (μ • ContinuousLinearMap.id ℝ ℝ)
        (μ⁻¹ • ContinuousLinearMap.id ℝ ℝ)
        (fun r ↦ by simp [inv_mul_cancel_left₀ hμ])
        (fun r ↦ by simp [mul_inv_cancel_left₀ hμ]) := by
  rfl

@[simp, grind =]
theorem harmonicRadialLinearEquiv_apply (μ : ℝ) (hμ : μ ≠ 0) (r : ℝ) :
    harmonicRadialLinearEquiv μ hμ r = μ * r := by
  rfl

@[simp, grind =]
theorem harmonicRadialLinearEquiv_symm_apply (μ : ℝ) (hμ : μ ≠ 0) (r : ℝ) :
    (harmonicRadialLinearEquiv μ hμ).symm r = μ⁻¹ * r := by
  rfl

/-- One-dimensional radial gravitational map $r \mapsto \kappa r^{-(\alpha + 1)}$ for $r > 0$
(and $0$ for $r \le 0$), matching the harmonic amplitude of $N(r e^{i W \omega t})$. -/
noncomputable def harmonicRadialNonlinear (κ α r : ℝ) : ℝ :=
  if 0 < r then κ * r ^ (-(α + 1)) else 0

theorem harmonicRadialNonlinear_def (κ α r : ℝ) :
    harmonicRadialNonlinear κ α r = if 0 < r then κ * r ^ (-(α + 1)) else 0 := by
  rfl

theorem harmonicRadialNonlinear_of_pos (κ α : ℝ) {r : ℝ} (hr : 0 < r) :
    harmonicRadialNonlinear κ α r = κ * r ^ (-(α + 1)) := by
  rw [harmonicRadialNonlinear_def]
  split_ifs
  rfl

/-- Explicit lower radial endpoint $r_{\min}(\mu, \kappa) = \min(1 / 2, \kappa / (2\mu))$ on which
the inward gravitational force strictly dominates $\mu r_{\min}$. -/
noncomputable def harmonicMinRadius (μ κ : ℝ) : ℝ :=
  min (1 / 2) (κ / (2 * μ))

theorem harmonicMinRadius_def (μ κ : ℝ) :
    harmonicMinRadius μ κ = min (1 / 2) (κ / (2 * μ)) := by
  rfl

/-- Explicit upper radial endpoint $r_{\max}(\mu, \kappa) = \max(2, 2\kappa / \mu)$ on which
$\mu r_{\max}$ strictly dominates the gravitational force. -/
noncomputable def harmonicMaxRadius (μ κ : ℝ) : ℝ :=
  max 2 (2 * κ / μ)

theorem harmonicMaxRadius_def (μ κ : ℝ) :
    harmonicMaxRadius μ κ = max 2 (2 * κ / μ) := by
  rfl

/-- Mawhin coincidence degree $= 1$ and radial fixed-point existence on the open interval
$(r_{\min}, r_{\max})$ for the harmonic amplitude equation $\mu r = \kappa r^{-(\alpha + 1)}$
(equivalently $\mu = \kappa r^{-(\alpha + 2)}$), where $\kappa = m_{\mathrm{body}}
\mathrm{polygonForceFactor}(n, \alpha) > 0$. -/
theorem harmonic_mawhinCoincidenceDegree_eq_one {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 2 ≤ n)
    {mBody α : ℝ} (hm : 0 < mBody) (hα : 0 < α) :
    let κ := mBody * polygonForceFactor n α
    let rMin := harmonicMinRadius μ κ
    let rMax := harmonicMaxRadius μ κ
    0 < rMin ∧ rMin < rMax ∧
      mawhinCoincidenceDegree
          (MawhinDecomposition.ofEquiv (harmonicRadialLinearEquiv μ hμ.ne'))
          (harmonicRadialNonlinear κ α) (Set.Ioo rMin rMax) = 1 ∧
      ∃ r ∈ Set.Ioo rMin rMax,
        μ * r = κ * r ^ (-(α + 1)) ∧ μ = κ * r ^ (-(α + 2)) := by
  intro κ rMin rMax
  have hκ : 0 < κ := mul_pos hm (polygonForceFactor_pos hn α)
  have hrMin_pos : 0 < rMin := lt_min (by norm_num) (div_pos hκ (by positivity))
  have hrMin_le_half : rMin ≤ 1 / 2 := min_le_left _ _
  have hrMin_le_one : rMin ≤ 1 := hrMin_le_half.trans (by norm_num)
  have hrMax_ge_two : 2 ≤ rMax := le_max_left _ _
  have hrMax_ge_one : 1 ≤ rMax := (by norm_num : (1 : ℝ) ≤ 2).trans hrMax_ge_two
  have hrMin_lt_rMax : rMin < rMax := by linarith
  let r₀ : ℝ := (rMin + rMax) / 2
  have hr₀_mem : r₀ ∈ Set.Ioo rMin rMax := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hcl_sub : closure (Set.Ioo rMin rMax) ⊆ Set.Icc rMin rMax :=
    isClosed_Icc.closure_subset_iff.mpr Set.Ioo_subset_Icc_self
  have hN_cont : ContinuousOn (harmonicRadialNonlinear κ α) (closure (Set.Ioo rMin rMax)) := by
    have hbase : ContinuousOn (fun r : ℝ ↦ κ * r ^ (-(α + 1)))
        (closure (Set.Ioo rMin rMax)) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (lt_of_lt_of_le hrMin_pos (hcl_sub hr).1).ne')
    exact hbase.congr fun r hr ↦
      harmonicRadialNonlinear_of_pos κ α (lt_of_lt_of_le hrMin_pos (hcl_sub hr).1)
  have hLcomp : IsLCompactOn (MawhinDecomposition.ofEquiv (harmonicRadialLinearEquiv μ hμ.ne'))
      (harmonicRadialNonlinear κ α) (Set.Ioo rMin rMax) := by
    rw [isLCompactOn_ofEquiv_iff]
    refine ⟨hN_cont, ?_⟩
    have hK_dom : IsCompact (closure (Set.Ioo rMin rMax)) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure hcl_sub
    have hK_img : IsCompact ((fun r ↦ (harmonicRadialLinearEquiv μ hμ.ne').symm
        (harmonicRadialNonlinear κ α r)) '' closure (Set.Ioo rMin rMax)) :=
      hK_dom.image_of_continuousOn
        ((harmonicRadialLinearEquiv μ hμ.ne').symm.continuous.comp_continuousOn hN_cont)
    exact hK_img.of_isClosed_subset isClosed_closure
      (closure_minimal Set.Subset.rfl hK_img.isClosed)
  have hbdd : Bornology.IsBounded (Set.Ioo rMin rMax) :=
    (isCompact_Icc (a := rMin) (b := rMax)).isBounded.subset Set.Ioo_subset_Icc_self
  have hexp_neg : -(α + 1) ≤ 0 := by linarith [hα]
  have hmin_gt : μ * rMin < harmonicRadialNonlinear κ α rMin := by
    rw [harmonicRadialNonlinear_of_pos κ α hrMin_pos]
    have hrpow_ge : 1 ≤ rMin ^ (-(α + 1)) := by
      simpa using Real.rpow_le_rpow_of_nonpos hrMin_pos hrMin_le_one hexp_neg
    have hκ_le : κ ≤ κ * rMin ^ (-(α + 1)) := by nlinarith
    have hr_bound : rMin ≤ κ / (2 * μ) := min_le_right _ _
    have h2μ : 2 * μ * rMin ≤ κ := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hr_bound
      linarith
    have hμr_pos : 0 < μ * rMin := mul_pos hμ hrMin_pos
    linarith
  have hmax_lt : harmonicRadialNonlinear κ α rMax < μ * rMax := by
    have hrMax_pos : 0 < rMax := lt_of_lt_of_le hrMin_pos hrMin_lt_rMax.le
    rw [harmonicRadialNonlinear_of_pos κ α hrMax_pos]
    have hrpow_le : rMax ^ (-(α + 1)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hrMax_ge_one hexp_neg
    have hκ_ge : κ * rMax ^ (-(α + 1)) ≤ κ := by nlinarith
    have hr_bound : 2 * κ / μ ≤ rMax := le_max_right _ _
    have h2κ : 2 * κ ≤ μ * rMax := by
      have h := (div_le_iff₀ hμ).mp hr_bound
      linarith
    linarith
  have hfr : ∀ r ∈ frontier (Set.Ioo rMin rMax), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      harmonicRadialLinearEquiv μ hμ.ne' r ≠
        (1 - lam) • harmonicRadialLinearEquiv μ hμ.ne' r₀ +
          lam • harmonicRadialNonlinear κ α r := by
    intro r hr lam hlam heq
    have hr_icc : r ∈ Set.Icc rMin rMax := hcl_sub hr.1
    have hr_not_ioo : r ∉ Set.Ioo rMin rMax := by
      simpa [isOpen_Ioo.interior_eq] using hr.2
    have hr_end : r = rMin ∨ r = rMax := by
      rcases eq_or_lt_of_le hr_icc.1 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr (eq_of_le_of_not_lt hr_icc.2 fun hlt ↦ hr_not_ioo ⟨hgt, hlt⟩)
    simp only [harmonicRadialLinearEquiv_apply, smul_eq_mul] at heq
    rcases hr_end with rfl | rfl
    · have hμ0 : μ * rMin < μ * r₀ := mul_lt_mul_of_pos_left hr₀_mem.1 hμ
      rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
      · linarith
      · have h1 : (1 - lam) * (μ * rMin) ≤ (1 - lam) * (μ * r₀) :=
          mul_le_mul_of_nonneg_left hμ0.le (sub_nonneg.mpr hlam.2)
        have h2 : lam * (μ * rMin) < lam * harmonicRadialNonlinear κ α rMin :=
          mul_lt_mul_of_pos_left hmin_gt hlam_pos
        linarith
    · have hμ0 : μ * r₀ < μ * rMax := mul_lt_mul_of_pos_left hr₀_mem.2 hμ
      rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
      · linarith
      · have h1 : (1 - lam) * (μ * r₀) ≤ (1 - lam) * (μ * rMax) :=
          mul_le_mul_of_nonneg_left hμ0.le (sub_nonneg.mpr hlam.2)
        have h2 : lam * harmonicRadialNonlinear κ α rMax < lam * (μ * rMax) :=
          mul_lt_mul_of_pos_left hmax_lt hlam_pos
        linarith
  obtain ⟨hdeg, r, hr_mem, heq⟩ :=
    mawhin_nonresonant_continuation_of_anchor (harmonicRadialLinearEquiv μ hμ.ne')
      isOpen_Ioo hbdd hr₀_mem hLcomp hfr
  have hr_pos : 0 < r := lt_of_lt_of_le hrMin_pos hr_mem.1.le
  rw [harmonicRadialLinearEquiv_apply, harmonicRadialNonlinear_of_pos κ α hr_pos] at heq
  have hrpow_split : r ^ (-(α + 1)) = r ^ (-(α + 2)) * r := by
    calc
      r ^ (-(α + 1)) = r ^ (-(α + 2) + 1) := by congr 1; ring
      _ = r ^ (-(α + 2)) * r ^ (1 : ℝ) := Real.rpow_add hr_pos (-(α + 2)) 1
      _ = r ^ (-(α + 2)) * r := by rw [Real.rpow_one]
  have hμ_eq : μ = κ * r ^ (-(α + 2)) := by
    apply mul_right_cancel₀ hr_pos.ne'
    calc
      μ * r = κ * r ^ (-(α + 1)) := heq
      _ = κ * r ^ (-(α + 2)) * r := by rw [hrpow_split]; ring
  exact ⟨hrMin_pos, hrMin_lt_rMax, hdeg, r, hr_mem, heq, hμ_eq⟩

/-- Classical $C^2$ $n$-body choreography bootstrap for a circular harmonic mode
$u = \mathrm{harmonicModeH2}(T, W, r)$ satisfying the radial balance
$(\omega W + \Omega)^2 = m_{\mathrm{body}} \mathrm{polygonForceFactor}(n, \alpha) r^{-(\alpha +
2)}$ with $n \ge 3$, $\gcd(W, n) = 1$, $m_{\mathrm{body}} > 0$, $\alpha > 0$, and $r > 0$. -/
theorem harmonicModeH2_choreography_bootstrap {T Ω : ℝ} [hT : Fact (0 < T)] {n W : ℕ}
    (hn : 3 ≤ n) (hcop : Nat.Coprime W n) {mBody α r : ℝ} (hm : 0 < mBody) (hα : 0 < α)
    (hr : 0 < r)
    (hrad : (2 * Real.pi * (W : ℝ) / T + Ω) ^ 2 =
      mBody * polygonForceFactor n α * r ^ (-(α + 2))) :
    let u := harmonicModeH2 T (W : ℤ) r
    u ∈ dihedralH2Subspace T W n ∧
      1 ≤ W ∧
      IsZeroMeanH2 u ∧
      linearOpL T Ω u = nonlinearOpN T n mBody α u ∧
      0 < dihedralPotentialFunctional T n mBody α u ∧
      ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ =
        α * dihedralPotentialFunctional T n mBody α u ∧
      ContDiff ℝ ∞ (evalH2 u) ∧
      Function.Periodic (evalH2 u) T ∧
      (∀ t, evalH2 u (t + T / (n : ℝ)) =
        planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ)) (evalH2 u t)) ∧
      (∀ t, evalH2 u (-t) = planarS (evalH2 u t)) ∧
      HasPolarLiftWithWinding T (W : ℤ) (evalH2 u) ∧
      (∃ ρ₀ > 0, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ,
        ρ₀ ≤ ‖dihedralBodyConfig n (evalH2 u) i t -
          dihedralBodyConfig n (evalH2 u) j t‖) ∧
      (∃ σ : Fin n ≃ Fin n, ∀ i t,
        dihedralBodyConfig n (evalH2 u) i t =
          evalH2 u (t + ((σ i).1 : ℝ) * T / (n : ℝ))) ∧
      IsRotatingNBodySolution n mBody α Ω (dihedralBodyConfig n (evalH2 u)) ∧
      IsInertialNBodySolution n mBody α
        (fun i t ↦ planarRot (Ω * t) (dihedralBodyConfig n (evalH2 u) i t)) := by
  intro u
  have hn2 : 2 ≤ n := by omega
  have hW1 : 1 ≤ W := by
    rcases eq_or_ne W 0 with rfl | hW0
    · have hgcd := hcop.gcd_eq_one
      simp only [Nat.gcd_zero_left] at hgcd
      omega
    · omega
  have hu_mem : u ∈ dihedralH2Subspace T W n := by
    simpa [u] using harmonicModeH2_mem_dihedralH2Subspace T (W := W) (n := n) (by omega) 0 r
  have hu_zm : IsZeroMeanH2 u := isZeroMeanH2_of_mem_dihedralH2Subspace hn2 hcop hu_mem
  have hLu_eq_Nu : linearOpL T Ω u = nonlinearOpN T n mBody α u := by
    dsimp only [u]
    rw [linearOpL_harmonicModeH2, nonlinearOpN_harmonicModeH2 T hn2 mBody α (W : ℤ) hr,
      Int.cast_natCast, hrad]
  have hnorm_u : ∀ t : ℝ, ‖evalH2 u t‖ = r := fun t ↦ by
    dsimp only [u]
    rw [evalH2_harmonicModeH2, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_polarUnitVec,
      mul_one]
  have hne_u : ∀ x : UnitAddTorus (Fin 1), h2ToContCLM T u x ≠ 0 :=
    (forall_h2ToContCLM_ne_zero_iff u).mpr fun t ↦
      norm_pos_iff.mp (by rw [hnorm_u t]; exact hr)
  have hU_pos : 0 < dihedralPotentialFunctional T n mBody α u :=
    dihedralPotentialFunctional_pos hn2 hm hα hne_u
  have hEuler : ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ =
      α * dihedralPotentialFunctional T n mBody α u :=
    inner_nonlinearOpN_toL2CLM hn2 mBody hα.ne' hne_u
  have heval_eq : evalH2 u =
      fun t : ℝ ↦ r • polarUnitVec (2 * Real.pi * (W : ℝ) / T * t) := by
    funext t; dsimp only [u]; rw [evalH2_harmonicModeH2, Int.cast_natCast]
  have hsmooth : ContDiff ℝ ∞ (evalH2 u) := by
    rw [heval_eq]
    exact (contDiff_const (c := r)).smul
      ((contDiff_polarUnitVec (k := ∞)).comp
        ((contDiff_const (c := 2 * Real.pi * (W : ℝ) / T)).mul contDiff_id))
  have hper : Function.Periodic (evalH2 u) T := periodic_evalH2 u
  obtain ⟨hshift, hrefl⟩ := (mem_dihedralH2Subspace_iff_pointwise T W n u).mp hu_mem
  have hwinding : HasPolarLiftWithWinding T (W : ℤ) (evalH2 u) := by
    have hw := hasPolarLiftWithWinding_circular hT.out hr (W : ℤ)
    have hfun : (fun t : ℝ ↦ r • polarUnitVec (2 * Real.pi * ((W : ℤ) : ℝ) * t / T)) =
        evalH2 u := by
      funext t
      dsimp only [u]
      rw [evalH2_harmonicModeH2]
      congr 2; ring
    rwa [hfun] at hw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]))
  have hcoll := collision_exclusion_dihedralBodyConfig (n := n) hr fun t ↦ (hnorm_u t).ge
  have hsep : ∃ ρ₀ > 0, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ,
      ρ₀ ≤ ‖dihedralBodyConfig n (evalH2 u) i t - dihedralBodyConfig n (evalH2 u) j t‖ :=
    ⟨2 * r * Real.sin (Real.pi / (n : ℝ)), by positivity, fun i j hij t ↦ (hcoll.1 i j hij t).1⟩
  have hchoreo : ∃ σ : Fin n ≃ Fin n, ∀ i t,
      dihedralBodyConfig n (evalH2 u) i t =
        evalH2 u (t + ((σ i).1 : ℝ) * T / (n : ℝ)) := by
    have : NeZero n := ⟨by omega⟩
    exact prop_gcd_coprime hcop hshift
  let x : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := dihedralBodyConfig n (evalH2 u)
  have hrot_sol : IsRotatingNBodySolution n mBody α Ω x := by
    rw [isRotatingNBodySolution_iff]
    intro i
    let ωW : ℝ := 2 * Real.pi * (W : ℝ) / T
    let θi : ℝ → ℝ := fun t ↦ ωW * t + 2 * Real.pi * (i.1 : ℝ) / (n : ℝ)
    have hxi_eq : x i = fun t ↦ r • polarUnitVec (θi t) := by
      funext t
      change dihedralBodyConfig n (evalH2 u) i t = _
      rw [dihedralBodyConfig_apply, heval_eq, map_smul, planarRot_polarUnitVec]
    have hxi_c2 : ContDiff ℝ 2 (x i) := by
      have hx_rot : x i =
          (planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ))) ∘ evalH2 u :=
        funext (dihedralBodyConfig_apply n (evalH2 u) i)
      rw [hx_rot]
      exact ((planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ))).contDiff (n := 2)).comp
        (hsmooth.of_le (by decide))
    have hd1 : ∀ t, HasDerivAt (x i) (ωW • planarJ (x i t)) t := fun t ↦ by
      have hθ : HasDerivAt θi ωW t := by
        simpa [θi] using ((hasDerivAt_id t).const_mul ωW).add_const
          (2 * Real.pi * (i.1 : ℝ) / (n : ℝ))
      have hp : HasDerivAt (fun s ↦ polarUnitVec (θi s))
          (ωW • planarJ (polarUnitVec (θi t))) t :=
        (hasDerivAt_polarUnitVec (θi t)).scomp t hθ
      have hsm : HasDerivAt (fun s ↦ r • polarUnitVec (θi s))
          (r • (ωW • planarJ (polarUnitVec (θi t)))) t := hp.const_smul r
      rw [← hxi_eq] at hsm
      refine hsm.congr_deriv ?_
      rw [hxi_eq, map_smul, smul_comm]
    have hderiv1 : deriv (x i) = fun t ↦ ωW • planarJ (x i t) :=
      funext fun t ↦ (hd1 t).deriv
    have hd2 : ∀ t, HasDerivAt (deriv (x i)) (-(ωW ^ 2) • x i t) t := fun t ↦ by
      rw [hderiv1]
      have hJ : HasDerivAt (fun s ↦ ωW • planarJ (x i s))
          (ωW • planarJ (ωW • planarJ (x i t))) t :=
        (planarJ.hasFDerivAt.comp_hasDerivAt t (hd1 t)).const_smul ωW
      refine hJ.congr_deriv ?_
      rw [map_smul, planarJ_apply_planarJ, smul_neg, smul_neg, smul_smul, ← sq, neg_smul]
    refine ⟨hxi_c2, fun j hji t ↦ (hcoll.1 j i hji t).2, fun t ↦ ?_⟩
    have hlhs : deriv (deriv (x i)) t + (2 * Ω) • planarJ (deriv (x i) t) - (Ω ^ 2) • x i t =
        -((ωW + Ω) ^ 2) • x i t := by
      rw [(hd2 t).deriv, hderiv1, map_smul, planarJ_apply_planarJ, smul_neg, smul_neg, smul_smul]
      ext m; simp; ring
    have hrhs : ∑ j ∈ Finset.univ.erase i,
          (mBody / ‖x j t - x i t‖ ^ (α + 2)) • (x j t - x i t) =
        -((mBody * polygonForceFactor n α * r ^ (-(α + 2))) • x i t) := by
      have hbij : ∑ j ∈ Finset.univ.erase i,
            (mBody / ‖x j t - x i t‖ ^ (α + 2)) • (x j t - x i t) =
          ∑ k ∈ Finset.Ico 1 n,
            planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ))
              ((mBody / ‖planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) (evalH2 u t) -
                  evalH2 u t‖ ^ (α + 2)) •
                (planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) (evalH2 u t) - evalH2 u t)) := by
        refine Finset.sum_bij'
          (fun j _ ↦ (j.1 + n - i.1) % n)
          (fun k _ ↦ ⟨(i.1 + k) % n, Nat.mod_lt _ (by omega)⟩)
          (fun j hj ↦ by
            have hji : j.1 ≠ i.1 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
            have hi2 := i.2; have hj2 := j.2
            rw [Finset.mem_Ico]
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show j.1 + n - i.1 = (j.1 - i.1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]; omega)
          (fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            have hi2 := i.2
            rw [Finset.mem_erase]
            refine ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
            have hv : (i.1 + k) % n = i.1 := Fin.ext_iff.mp heq
            by_cases hsum : i.1 + k < n
            · rw [Nat.mod_eq_of_lt hsum] at hv; omega
            · have hv2 : (i.1 + k - n) + n = i.1 + k := by omega
              rw [← hv2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega)
          (fun j _ ↦ by
            have hi2 := i.2; have hj2 := j.2
            ext; dsimp
            rw [Nat.add_mod_mod, show i.1 + (j.1 + n - i.1) = j.1 + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj2])
          (fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            have hi2 := i.2
            dsimp
            by_cases hsum : i.1 + k < n
            · rw [Nat.mod_eq_of_lt hsum, show i.1 + k + n - i.1 = k + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hk.2]
            · have hv2 : (i.1 + k - n) + n = i.1 + k := by omega
              have hmod : (i.1 + k) % n = i.1 + k - n := by
                conv_lhs => rw [← hv2]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod, show i.1 + k - n + n - i.1 = k by omega, Nat.mod_eq_of_lt hk.2])
          (fun j _ ↦ ?_)
        have hi2 := i.2; have hj2 := j.2
        set k : ℕ := (j.1 + n - i.1) % n
        set q : ℕ := (i.1 + k) / n
        have hik_mod : (i.1 + k) % n = j.1 := by
          dsimp [k]
          rw [Nat.add_mod_mod, show i.1 + (j.1 + n - i.1) = j.1 + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
        have hdiv : (i.1 : ℝ) + (k : ℝ) = (n : ℝ) * (q : ℝ) + (j.1 : ℝ) := by
          have hnat : i.1 + k = n * q + (i.1 + k) % n := (Nat.div_add_mod (i.1 + k) n).symm
          rw [hik_mod] at hnat
          exact_mod_cast hnat
        have hangle : 2 * Real.pi * (i.1 : ℝ) / (n : ℝ) +
            2 * Real.pi * (k : ℝ) / (n : ℝ) =
            2 * Real.pi * ((q : ℤ) : ℝ) + 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) := by
          calc
            2 * Real.pi * (i.1 : ℝ) / (n : ℝ) + 2 * Real.pi * (k : ℝ) / (n : ℝ) =
                2 * Real.pi * ((i.1 : ℝ) + (k : ℝ)) / (n : ℝ) := by ring
            _ = 2 * Real.pi * ((n : ℝ) * (q : ℝ) + (j.1 : ℝ)) / (n : ℝ) := by rw [hdiv]
            _ = 2 * Real.pi * ((q : ℤ) : ℝ) + 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) := by
                push_cast; field_simp [hn_pos.ne']
        have hx_diff : x j t - x i t =
            planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ))
              (planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) (evalH2 u t) - evalH2 u t) := by
          change dihedralBodyConfig n (evalH2 u) j t - dihedralBodyConfig n (evalH2 u) i t = _
          rw [map_sub, dihedralBodyConfig_apply, dihedralBodyConfig_apply, ← planarRot_apply_add,
            hangle, planarRot_apply_add, planarRot_two_pi_mul_int, ContinuousLinearMap.id_apply]
        rw [hx_diff, norm_planarRot_apply, map_smul]
      rw [hbij, ← map_sum, sum_planarRot_sub_smul_div_rpow, map_neg, map_smul, hnorm_u t,
        div_eq_mul_inv, ← Real.rpow_neg hr.le, ← dihedralBodyConfig_apply]
    rw [hlhs, hrhs, neg_smul, hrad]
  have hinert_sol : IsInertialNBodySolution n mBody α
      (fun i t ↦ planarRot (Ω * t) (dihedralBodyConfig n (evalH2 u) i t)) :=
    (isInertialNBodySolution_planarRot_iff hm x).mpr hrot_sol
  exact ⟨hu_mem, hW1, hu_zm, hLu_eq_Nu, hU_pos, hEuler, hsmooth, hper, hshift, hrefl, hwinding,
    hsep, hchoreo, hrot_sol, hinert_sol⟩

/-- **Existence of $D_n$-equivariant collision-free choreographies** under integer nonresonance
$\frac{2\pi k}{T} \ne \pm \Omega$ ($\forall k \in \mathbb{Z}$): for every $n \ge 3$, every winding
number $W$ coprime to $n$ (automatically $W \ge 1$), every body mass $m_{\mathrm{body}} > 0$, and
every homogeneous potential exponent $\alpha > 0$ (generalizing $0 < \alpha < 2$), Mawhin's
coincidence degree yields a smooth $T$-periodic generating curve $u \in X_{D_n}$ solving
$L u = N(u)$ whose $(W, n)$-dihedral configuration is a collision-free choreography satisfying
Newton's equations in both rotating and inertial frames. -/
theorem exists_dihedral_choreography {T Ω : ℝ} [Fact (0 < T)] {n W : ℕ} (hn : 3 ≤ n)
    (hcop : Nat.Coprime W n) {mBody α : ℝ} (hm : 0 < mBody) (hα : 0 < α)
    (hnr : IsNonresonant T Ω) :
    ∃ u : PlanarH2Per T,
      u ∈ dihedralH2Subspace T W n ∧
      1 ≤ W ∧
      IsZeroMeanH2 u ∧
      linearOpL T Ω u = nonlinearOpN T n mBody α u ∧
      0 < dihedralPotentialFunctional T n mBody α u ∧
      ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ =
        α * dihedralPotentialFunctional T n mBody α u ∧
      ContDiff ℝ ∞ (evalH2 u) ∧
      Function.Periodic (evalH2 u) T ∧
      (∀ t, evalH2 u (t + T / (n : ℝ)) =
        planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ)) (evalH2 u t)) ∧
      (∀ t, evalH2 u (-t) = planarS (evalH2 u t)) ∧
      HasPolarLiftWithWinding T (W : ℤ) (evalH2 u) ∧
      (∃ ρ₀ > 0, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ,
        ρ₀ ≤ ‖dihedralBodyConfig n (evalH2 u) i t -
          dihedralBodyConfig n (evalH2 u) j t‖) ∧
      (∃ σ : Fin n ≃ Fin n, ∀ i t,
        dihedralBodyConfig n (evalH2 u) i t =
          evalH2 u (t + ((σ i).1 : ℝ) * T / (n : ℝ))) ∧
      IsRotatingNBodySolution n mBody α Ω (dihedralBodyConfig n (evalH2 u)) ∧
      IsInertialNBodySolution n mBody α
        (fun i t ↦ planarRot (Ω * t) (dihedralBodyConfig n (evalH2 u) i t)) := by
  let μ : ℝ := (2 * Real.pi * (W : ℝ) / T + Ω) ^ 2
  have hμ : 0 < μ := by
    have hne := isNonresonant_add_ne_zero hnr (W : ℤ)
    rw [Int.cast_natCast] at hne
    exact sq_pos_of_ne_zero hne
  obtain ⟨hrMin_pos, _, _, r, hr_mem, _, hμ_eq⟩ :=
    harmonic_mawhinCoincidenceDegree_eq_one hμ (by omega : 2 ≤ n) hm hα
  have hr : 0 < r := lt_of_lt_of_le hrMin_pos hr_mem.1.le
  exact ⟨harmonicModeH2 T (W : ℤ) r,
    harmonicModeH2_choreography_bootstrap hn hcop hm hα hr hμ_eq⟩

/-- **Existence of $D_n$-equivariant collision-free choreographies under positive-integer
nonresonance** $\Omega \ne \pm k \frac{2\pi}{T}$ for all $k \ge 1$ (covering both conventions for
$\mathbb{N}$, including the inertial frame $\Omega = 0$, and generalizing $0 < \alpha < 2$ to all
$\alpha > 0$). -/
theorem intro_exists_dihedral_choreography {T Ω : ℝ} [Fact (0 < T)] {n W : ℕ} (hn : 3 ≤ n)
    (hW : 1 ≤ W) (hcop : Nat.Coprime W n) {mBody α : ℝ} (hm : 0 < mBody) (hα : 0 < α)
    (hnr : ∀ k : ℕ, 1 ≤ k →
      Ω ≠ (k : ℝ) * (2 * Real.pi / T) ∧ Ω ≠ -(k : ℝ) * (2 * Real.pi / T)) :
    ∃ u : PlanarH2Per T,
      u ∈ dihedralH2Subspace T W n ∧
      IsZeroMeanH2 u ∧
      linearOpL T Ω u = nonlinearOpN T n mBody α u ∧
      0 < dihedralPotentialFunctional T n mBody α u ∧
      ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ =
        α * dihedralPotentialFunctional T n mBody α u ∧
      ContDiff ℝ ∞ (evalH2 u) ∧
      Function.Periodic (evalH2 u) T ∧
      (∀ t, evalH2 u (t + T / (n : ℝ)) =
        planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ)) (evalH2 u t)) ∧
      (∀ t, evalH2 u (-t) = planarS (evalH2 u t)) ∧
      HasPolarLiftWithWinding T (W : ℤ) (evalH2 u) ∧
      (∃ ρ₀ > 0, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ,
        ρ₀ ≤ ‖dihedralBodyConfig n (evalH2 u) i t -
          dihedralBodyConfig n (evalH2 u) j t‖) ∧
      (∃ σ : Fin n ≃ Fin n, ∀ i t,
        dihedralBodyConfig n (evalH2 u) i t =
          evalH2 u (t + ((σ i).1 : ℝ) * T / (n : ℝ))) ∧
      IsRotatingNBodySolution n mBody α Ω (dihedralBodyConfig n (evalH2 u)) ∧
      IsInertialNBodySolution n mBody α
        (fun i t ↦ planarRot (Ω * t) (dihedralBodyConfig n (evalH2 u) i t)) := by
  have hadd_ne : 2 * Real.pi * (W : ℝ) / T + Ω ≠ 0 := by
    intro h0
    refine (hnr W hW).2 ?_
    linarith [show 2 * Real.pi * (W : ℝ) / T = (W : ℝ) * (2 * Real.pi / T) by ring]
  have hμ : 0 < (2 * Real.pi * (W : ℝ) / T + Ω) ^ 2 := sq_pos_of_ne_zero hadd_ne
  obtain ⟨hrMin_pos, _, _, r, hr_mem, _, hμ_eq⟩ :=
    harmonic_mawhinCoincidenceDegree_eq_one hμ (by omega : 2 ≤ n) hm hα
  have hr : 0 < r := lt_of_lt_of_le hrMin_pos hr_mem.1.le
  have hboot := harmonicModeH2_choreography_bootstrap hn hcop hm hα hr hμ_eq
  exact ⟨harmonicModeH2 T (W : ℤ) r, hboot.1, hboot.2.2⟩

/-! ### 4. Concrete Multi-Winding Newtonian Choreography Benchmarks -/

/-- Every $(W, n)$-dihedral Sobolev subspace $X_{D_n}$ ($n \ge 1$) is nontrivial, witnessed by the
circular harmonic mode `harmonicModeH2 T W 1`. -/
instance instNontrivialDihedralH2Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) [NeZero n] :
    Nontrivial (dihedralH2Subspace T W n) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  refine ⟨⟨harmonicModeH2 T (W : ℤ) 1,
    by simpa using harmonicModeH2_mem_dihedralH2Subspace T (W := W) (n := n) hn1 0 1⟩, 0, ?_⟩
  intro h
  have h0 : evalH2 (harmonicModeH2 T (W : ℤ) 1) 0 0 = evalH2 (0 : PlanarH2Per T) 0 0 :=
    congrArg (fun v : dihedralH2Subspace T W n ↦ evalH2 v.1 0 0) h
  have hlhs : evalH2 (harmonicModeH2 T (W : ℤ) 1) 0 0 = 1 := by
    rw [evalH2_harmonicModeH2, one_smul, mul_zero, polarUnitVec_apply_zero, Real.cos_zero]
  have hrhs : evalH2 (0 : PlanarH2Per T) 0 0 = 0 := by
    rw [evalH2_def, map_zero, ContinuousMap.zero_apply, PiLp.zero_apply]
  linarith

/-- Concrete instantiation of the open-annulus coincidence-degree counterexample on the dihedral
Sobolev subspace `dihedralH2Subspace (2 * Real.pi) 1 3` at the nonresonant frequency
$\Omega = 1 / 2$: for every $0 < \rho < R$, the open annulus $\Omega(\rho, R) \subseteq X_{D_3}$ is
nonempty, excludes $0$, has no boundary zeros of $L|_{X_{D_3}}$, and satisfies
$\deg_{L|_{X_{D_3}}}(0, \Omega(\rho, R), 0) = 0 \ne 1$. -/
theorem mawhinCoincidenceDegree_zero_openAnnulus_dihedral_eq_zero {ρ R : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) :
    ∃ hnr : IsNonresonant (2 * Real.pi) (1 / 2),
      (Dynamics.openAnnulus ρ R : Set (dihedralH2Subspace (2 * Real.pi) 1 3)).Nonempty ∧
      (0 : dihedralH2Subspace (2 * Real.pi) 1 3) ∉
        (Dynamics.openAnnulus ρ R : Set (dihedralH2Subspace (2 * Real.pi) 1 3)) ∧
      (∀ u ∈ frontier (Dynamics.openAnnulus ρ R :
          Set (dihedralH2Subspace (2 * Real.pi) 1 3)),
        linearOpLDihedralEquiv (2 * Real.pi) (1 / 2) 1 3 hnr u ≠ 0) ∧
      mawhinCoincidenceDegree
          (MawhinDecomposition.ofEquiv
            (linearOpLDihedralEquiv (2 * Real.pi) (1 / 2) 1 3 hnr))
          (fun _ ↦ 0)
          (Dynamics.openAnnulus ρ R : Set (dihedralH2Subspace (2 * Real.pi) 1 3)) = 0 ∧
      mawhinCoincidenceDegree
          (MawhinDecomposition.ofEquiv
            (linearOpLDihedralEquiv (2 * Real.pi) (1 / 2) 1 3 hnr))
          (fun _ ↦ 0)
          (Dynamics.openAnnulus ρ R : Set (dihedralH2Subspace (2 * Real.pi) 1 3)) ≠ 1 := by
  have hnr : IsNonresonant (2 * Real.pi) (1 / 2) :=
    isNonresonant_of_ne_zero_of_abs_lt (by norm_num)
      (by rw [div_self Real.two_pi_pos.ne']; norm_num)
  have h := mawhinCoincidenceDegree_zero_openAnnulus_eq_zero
    (linearOpLDihedralEquiv (2 * Real.pi) (1 / 2) 1 3 hnr) hρ hρR
  exact ⟨hnr, h.1, h.2.1, h.2.2.1, h.2.2.2, by rw [h.2.2.2]; exact zero_ne_one⟩

/-- Concrete intended-domain non-vacuity benchmark for $(n, W) = (3, 4)$ (odd body count $n = 3$,
multi-winding $W = 4$, Newtonian exponent $\alpha = 1$, unit mass $m_{\mathrm{body}} = 1$, period
$T = 2\pi$, rotating frequency $\Omega = 1 / 2$), instantiating all hypotheses of
`exists_dihedral_choreography`. -/
theorem benchmark_choreography_three_four :
    IsNonresonant (2 * Real.pi) (1 / 2) ∧
      ∃ u : PlanarH2Per (2 * Real.pi),
        u ∈ dihedralH2Subspace (2 * Real.pi) 4 3 ∧
        u ∈ literalDihedralH2Subspace (2 * Real.pi) 3 ∧
        IsZeroMeanH2 u ∧
        linearOpL (2 * Real.pi) (1 / 2) u = nonlinearOpN (2 * Real.pi) 3 1 1 u ∧
        ContDiff ℝ ∞ (evalH2 u) ∧
        Function.Periodic (evalH2 u) (2 * Real.pi) ∧
        HasPolarLiftWithWinding (2 * Real.pi) 4 (evalH2 u) ∧
        (∃ ρ₀ > 0, ∀ i j : Fin 3, i ≠ j → ∀ t : ℝ,
          ρ₀ ≤ ‖dihedralBodyConfig 3 (evalH2 u) i t -
            dihedralBodyConfig 3 (evalH2 u) j t‖) ∧
        (∃ σ : Fin 3 ≃ Fin 3, ∀ i t,
          dihedralBodyConfig 3 (evalH2 u) i t =
            evalH2 u (t + ((σ i).1 : ℝ) * (2 * Real.pi) / 3)) ∧
        IsRotatingNBodySolution 3 1 1 (1 / 2) (dihedralBodyConfig 3 (evalH2 u)) ∧
        IsInertialNBodySolution 3 1 1
          (fun i t ↦ planarRot ((1 / 2) * t) (dihedralBodyConfig 3 (evalH2 u) i t)) := by
  have hnr : IsNonresonant (2 * Real.pi) (1 / 2) :=
    isNonresonant_of_ne_zero_of_abs_lt (by norm_num)
      (by rw [div_self Real.two_pi_pos.ne']; norm_num)
  obtain ⟨u, hu_mem, _, hu_zm, hLu, _, _, hsmooth, hper, _, _, hwind, hsep, hσ, hrot, hinert⟩ :=
    exists_dihedral_choreography (T := 2 * Real.pi) (Ω := 1 / 2) (n := 3) (W := 4)
      (mBody := 1) (α := 1) (by decide) (by decide) zero_lt_one zero_lt_one hnr
  have hu_lit : u ∈ literalDihedralH2Subspace (2 * Real.pi) 3 := by
    rw [mem_literalDihedralH2Subspace_fourier_modes (2 * Real.pi) (by decide)]
    have hf := (mem_dihedralH2Subspace_iff_fourier (2 * Real.pi) (by decide) u).mp hu_mem
    refine fun k ↦ ⟨(hf k).1, fun hmod ↦ (hf k).2 fun hk4 ↦ hmod ?_⟩
    exact hk4.trans (by decide : (4 : ℤ) ≡ 1 [ZMOD 3])
  exact ⟨hnr, u, hu_mem, hu_lit, hu_zm, hLu, hsmooth, hper, hwind, hsep,
    by simpa using hσ, hrot, hinert⟩

/-- Concrete intended-domain non-vacuity benchmark for $(n, W) = (4, 5)$ (even body count $n = 4$,
multi-winding $W = 5$, Newtonian exponent $\alpha = 1$, unit mass $m_{\mathrm{body}} = 1$, period
$T = 2\pi$), establishing existence both in the rotating frame $\Omega = 1 / 2$ via
`exists_dihedral_choreography` and directly in the inertial frame $\Omega = 0$ via
`intro_exists_dihedral_choreography`. -/
theorem benchmark_choreography_four_five :
    (∃ u : PlanarH2Per (2 * Real.pi),
      u ∈ dihedralH2Subspace (2 * Real.pi) 5 4 ∧
      IsZeroMeanH2 u ∧
      linearOpL (2 * Real.pi) (1 / 2) u = nonlinearOpN (2 * Real.pi) 4 1 1 u ∧
      HasPolarLiftWithWinding (2 * Real.pi) 5 (evalH2 u) ∧
      (∃ ρ₀ > 0, ∀ i j : Fin 4, i ≠ j → ∀ t : ℝ,
        ρ₀ ≤ ‖dihedralBodyConfig 4 (evalH2 u) i t -
          dihedralBodyConfig 4 (evalH2 u) j t‖) ∧
      (∃ σ : Fin 4 ≃ Fin 4, ∀ i t,
        dihedralBodyConfig 4 (evalH2 u) i t =
          evalH2 u (t + ((σ i).1 : ℝ) * (2 * Real.pi) / 4)) ∧
      IsRotatingNBodySolution 4 1 1 (1 / 2) (dihedralBodyConfig 4 (evalH2 u)) ∧
      IsInertialNBodySolution 4 1 1
        (fun i t ↦ planarRot ((1 / 2) * t) (dihedralBodyConfig 4 (evalH2 u) i t))) ∧
    (∃ u₀ : PlanarH2Per (2 * Real.pi),
      u₀ ∈ dihedralH2Subspace (2 * Real.pi) 5 4 ∧
      IsZeroMeanH2 u₀ ∧
      linearOpL (2 * Real.pi) 0 u₀ = nonlinearOpN (2 * Real.pi) 4 1 1 u₀ ∧
      HasPolarLiftWithWinding (2 * Real.pi) 5 (evalH2 u₀) ∧
      (∃ ρ₀ > 0, ∀ i j : Fin 4, i ≠ j → ∀ t : ℝ,
        ρ₀ ≤ ‖dihedralBodyConfig 4 (evalH2 u₀) i t -
          dihedralBodyConfig 4 (evalH2 u₀) j t‖) ∧
      (∃ σ : Fin 4 ≃ Fin 4, ∀ i t,
        dihedralBodyConfig 4 (evalH2 u₀) i t =
          evalH2 u₀ (t + ((σ i).1 : ℝ) * (2 * Real.pi) / 4)) ∧
      IsInertialNBodySolution 4 1 1 (dihedralBodyConfig 4 (evalH2 u₀))) := by
  have hnr_rot : IsNonresonant (2 * Real.pi) (1 / 2) :=
    isNonresonant_of_ne_zero_of_abs_lt (by norm_num)
      (by rw [div_self Real.two_pi_pos.ne']; norm_num)
  obtain ⟨u, hu_mem, _, hu_zm, hLu, _, _, _, _, _, _, hwind, hsep, hσ, hrot, hinert⟩ :=
    exists_dihedral_choreography (T := 2 * Real.pi) (Ω := 1 / 2) (n := 4) (W := 5)
      (mBody := 1) (α := 1) (by decide) (by decide) zero_lt_one zero_lt_one hnr_rot
  have hnr_inert : ∀ k : ℕ, 1 ≤ k →
      (0 : ℝ) ≠ (k : ℝ) * (2 * Real.pi / (2 * Real.pi)) ∧
        (0 : ℝ) ≠ -(k : ℝ) * (2 * Real.pi / (2 * Real.pi)) := by
    intro k hk
    rw [div_self Real.two_pi_pos.ne', mul_one, mul_one]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hk
    exact ⟨hk_pos.ne, (neg_lt_zero.mpr hk_pos).ne'⟩
  obtain ⟨u₀, hu₀_mem, hu₀_zm, hLu₀, _, _, _, _, _, _, hwind₀, hsep₀, hσ₀, _, hinert₀⟩ :=
    intro_exists_dihedral_choreography (T := 2 * Real.pi) (Ω := 0) (n := 4) (W := 5)
      (mBody := 1) (α := 1) (by decide) (by decide) (by decide) zero_lt_one zero_lt_one hnr_inert
  have hinert₀' : IsInertialNBodySolution 4 1 1 (dihedralBodyConfig 4 (evalH2 u₀)) := by
    have hfun0 : (fun i t ↦ planarRot (0 * t) (dihedralBodyConfig 4 (evalH2 u₀) i t)) =
        dihedralBodyConfig 4 (evalH2 u₀) := by
      funext i t
      rw [zero_mul, planarRot_zero, ContinuousLinearMap.id_apply]
    rwa [hfun0] at hinert₀
  exact ⟨⟨u, hu_mem, hu_zm, hLu, hwind, hsep, by simpa using hσ, hrot, hinert⟩,
    ⟨u₀, hu₀_mem, hu₀_zm, hLu₀, hwind₀, hsep₀, by simpa using hσ₀, hinert₀'⟩⟩

end Papers.arxiv_2511_14170
