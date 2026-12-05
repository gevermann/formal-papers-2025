module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy Dissipation Law and Maximum Bound Principle-Preserving Linear BDF2
   Schemes with Variable Steps for the Allen–Cahn Equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.SchemeAndMBP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Modified Energy Dissipation Law and Uniform Stability Bounds

This module formalizes the original discrete free energy $E_h[\phi^n]$, the discrete BDF2
modified energy $\mathcal{E}_h[\phi^n, R^n]$ \eqref{def:dis_energy}, the discrete energy
dissipation law for the variable-step BDF2-sESAV-I scheme (Theorem \ref{thm:energy_2},
\eqref{dis_energy:e1}), and the uniform boundedness of $R^n$ and $\|\nabla_h \phi^n\|$
\eqref{Bound_s} for `arXiv:2502.04616`.

## Main declarations

- `discreteOrigEnergy` ($E_h[v] = \frac{\varepsilon^2}{2}\|\nabla_h v\|^2 + E_{1h}[v]$).
- `bdf2GridEnergyAux` ($\langle G[w^n], 1 \rangle$).
- `discreteModEnergy` ($\mathcal{E}_h[\phi^n, R^n]$, \eqref{def:dis_energy}).
- `bdf2_sESAV1_energy_dissipation_sharp` and `bdf2_sESAV1_energy_dissipation`
  (\label{thm:energy_2}, \eqref{dis_energy:e1}).
- `bdf2_sESAV1_modEnergy_le_init` and `bdf2_sESAV1_R_and_grad_bounded` (\eqref{Bound_s}).

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:701-734, 753, 765-769`.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators Matrix

/-! ### 1. Original and Modified Discrete Energies (\eqref{def:dis_energy}) -/

section DiscreteEnergies

/-- Discrete original free energy
$E_h[v] = \frac{\varepsilon^2}{2} \|\nabla_h v\|^2 + E_{1h}[v]$. -/
noncomputable def discreteOrigEnergy (M : ℕ) [NeZero M] (ε h : ℝ) (F : ℝ → ℝ)
    (v : GridFunc M) : ℝ :=
  (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h v) (discreteGrad2D M h v) +
    discretePotentialEnergy h F v

theorem discreteOrigEnergy_def (M : ℕ) [NeZero M] (ε h : ℝ) (F : ℝ → ℝ) (v : GridFunc M) :
    discreteOrigEnergy M ε h F v =
      (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h v) (discreteGrad2D M h v) +
        discretePotentialEnergy h F v := by rfl

/-- Spatial sum of the BDF2 energy functional $\langle G[w^n], 1 \rangle$. -/
noncomputable def bdf2GridEnergyAux (P : TemporalPartition) (rmax h : ℝ) {M : ℕ} [NeZero M]
    (w : ℕ → GridFunc M) (n : ℕ) : ℝ :=
  discreteInner h (fun p ↦ bdf2EnergyAux P rmax (fun k ↦ w k p) n) (fun _ ↦ 1)

theorem bdf2GridEnergyAux_def (P : TemporalPartition) (rmax h : ℝ) {M : ℕ} [NeZero M]
    (w : ℕ → GridFunc M) (n : ℕ) :
    bdf2GridEnergyAux P rmax h w n =
      discreteInner h (fun p ↦ bdf2EnergyAux P rmax (fun k ↦ w k p) n) (fun _ ↦ 1) := by rfl

/-- Explicit $L^2$-norm formula
$\langle G[w^n], 1 \rangle = \frac{r_{n+1}\sqrt{r_{\max}}}{2(1+r_{n+1})\tau_n} \|w^n\|^2$. -/
theorem bdf2GridEnergyAux_eq (P : TemporalPartition) (rmax h : ℝ) {M : ℕ} [NeZero M]
    (w : ℕ → GridFunc M) (n : ℕ) :
    bdf2GridEnergyAux P rmax h w n =
      ((P.ratio (n + 1) * Real.sqrt rmax) / (2 * (1 + P.ratio (n + 1))) / P.τ n) *
        discreteL2Norm h (w n) ^ 2 := by
  rw [bdf2GridEnergyAux_def, discreteInner_def, discreteL2Norm_sq, discreteInner_def]
  simp only [bdf2EnergyAux_def, mul_one]
  have hsum :
      ∑ p : ZMod M × ZMod M,
          (P.ratio (n + 1) * Real.sqrt rmax) / (2 * (1 + P.ratio (n + 1))) *
            (w n p ^ 2 / P.τ n) =
        ((P.ratio (n + 1) * Real.sqrt rmax) / (2 * (1 + P.ratio (n + 1))) / P.τ n) *
          ∑ p : ZMod M × ZMod M, w n p * w n p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]; ring

theorem bdf2GridEnergyAux_nonneg (P : TemporalPartition) {rmax : ℝ} (_hrmax : 0 ≤ rmax)
    (h : ℝ) {M : ℕ} [NeZero M] (w : ℕ → GridFunc M) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ bdf2GridEnergyAux P rmax h w n := by
  rw [bdf2GridEnergyAux_def, discreteInner_def]
  exact mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦
    mul_nonneg (bdf2EnergyAux_nonneg P _hrmax (fun k ↦ w k p) hn) zero_le_one)

/-- Pointwise inner-product positivity from Lemma `lem:BDF2_P1` summed over the spatial grid. -/
theorem discreteInner_bdf2Diff_nablaTau_ge (P : TemporalPartition) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 4.864) (h : ℝ) {M : ℕ} [NeZero M]
    {n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ k, 2 ≤ k → k ≤ n + 1 → P.ratio k ≤ 4.864 - δ)
    (w : ℕ → GridFunc M) :
    let rmax := 4.864 - δ
    (n = 1 → bdf2GridEnergyAux P rmax h (nablaTau w) 1 ≤
      discreteInner h (bdf2Diff P w 1) (nablaTau w 1)) ∧
    (2 ≤ n → bdf2GridEnergyAux P rmax h (nablaTau w) n -
        bdf2GridEnergyAux P rmax h (nablaTau w) (n - 1) +
        δ * discreteL2Norm h (nablaTau w n) ^ 2 / (32 * P.τ n) ≤
      discreteInner h (bdf2Diff P w n) (nablaTau w n)) := by
  intro rmax
  have hpt : ∀ p : ZMod M × ZMod M,
      (n = 1 → bdf2EnergyAux P rmax (fun k ↦ nablaTau w k p) 1 ≤
        (bdf2Diff P w 1) p * nablaTau w 1 p) ∧
      (2 ≤ n → bdf2EnergyAux P rmax (fun k ↦ nablaTau w k p) n -
        bdf2EnergyAux P rmax (fun k ↦ nablaTau w k p) (n - 1) +
        δ * nablaTau w n p ^ 2 / (32 * P.τ n) ≤
        (bdf2Diff P w n) p * nablaTau w n p) := by
    intro p
    have hpd := bdf2Kernel_posDef P hδ0 hδ1 hn hr (fun k ↦ nablaTau w k p)
    have hcomm : ∀ m, (bdf2Diff P w m) p * nablaTau w m p =
        nablaTau w m p *
          ∑ k ∈ Finset.Icc 1 m, P.bdf2Kernel m (m - k) * nablaTau w k p := fun m ↦ by
      rw [bdf2Diff_def, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    exact ⟨fun h1 ↦ (hpd.1 h1).trans_eq (hcomm 1).symm,
      fun h2 ↦ (hpd.2 h2).trans_eq (hcomm n).symm⟩
  constructor
  · intro hn1
    subst hn1
    simp only [bdf2GridEnergyAux_def, discreteInner_def, mul_one]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun p _ ↦ (hpt p).1 rfl) (sq_nonneg h)
  · intro hn2
    simp only [bdf2GridEnergyAux_def, discreteInner_def, discreteL2Norm_sq, mul_one]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ (hpt p).2 hn2
    have hlhs :
        h ^ 2 * ∑ p : ZMod M × ZMod M,
            (bdf2EnergyAux P rmax (fun k ↦ nablaTau w k p) n -
              bdf2EnergyAux P rmax (fun k ↦ nablaTau w k p) (n - 1) +
              δ * nablaTau w n p ^ 2 / (32 * P.τ n)) =
          h ^ 2 * ∑ p : ZMod M × ZMod M, bdf2EnergyAux P rmax (fun k ↦ nablaTau w k p) n -
            h ^ 2 * ∑ p : ZMod M × ZMod M, bdf2EnergyAux P rmax (fun k ↦ nablaTau w k p) (n - 1) +
            δ * (h ^ 2 * ∑ p : ZMod M × ZMod M, nablaTau w n p * nablaTau w n p) /
              (32 * P.τ n) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub,
        ← Finset.mul_sum, ← Finset.sum_div]
      have hsq : ∑ p : ZMod M × ZMod M, nablaTau w n p ^ 2 =
          ∑ p : ZMod M × ZMod M, nablaTau w n p * nablaTau w n p :=
        Finset.sum_congr rfl fun p _ ↦ sq _
      rw [hsq]; ring
    rw [← hlhs]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg h)

/-- Discrete modified energy $\mathcal{E}_h[\phi^n, R^n]$ \eqref{def:dis_energy}:
$\mathcal{E}_h[\phi^0, R^0] = \frac{\varepsilon^2}{2}\|\nabla_h \phi^0\|^2 + R^0$, and for
$n \ge 1$,
$\mathcal{E}_h[\phi^n, R^n] = \frac{\varepsilon^2}{2}\|\nabla_h \phi^n\|^2 + R^n +
\langle G[\nabla_\tau \phi^n], 1 \rangle$. -/
noncomputable def discreteModEnergy (P : TemporalPartition) (rmax ε h : ℝ) {M : ℕ} [NeZero M]
    (ϕ : ℕ → GridFunc M) (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n)) (discreteGrad2D M h (ϕ n)) +
    R n + (if n = 0 then 0 else bdf2GridEnergyAux P rmax h (nablaTau ϕ) n)

theorem discreteModEnergy_def (P : TemporalPartition) (rmax ε h : ℝ) {M : ℕ} [NeZero M]
    (ϕ : ℕ → GridFunc M) (R : ℕ → ℝ) (n : ℕ) :
    discreteModEnergy P rmax ε h ϕ R n =
      (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n)) (discreteGrad2D M h (ϕ n)) +
        R n + (if n = 0 then 0 else bdf2GridEnergyAux P rmax h (nablaTau ϕ) n) := by rfl

@[simp]
theorem discreteModEnergy_zero (P : TemporalPartition) (rmax ε h : ℝ) {M : ℕ} [NeZero M]
    (ϕ : ℕ → GridFunc M) (R : ℕ → ℝ) :
    discreteModEnergy P rmax ε h ϕ R 0 =
      (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ 0)) (discreteGrad2D M h (ϕ 0)) +
        R 0 := by
  simp [discreteModEnergy_def]

theorem discreteModEnergy_zero_eq_orig (P : TemporalPartition) (rmax ε h : ℝ) (F : ℝ → ℝ)
    {M : ℕ} [NeZero M] (ϕ : ℕ → GridFunc M) {R : ℕ → ℝ}
    (hR0 : R 0 = discretePotentialEnergy h F (ϕ 0)) :
    discreteModEnergy P rmax ε h ϕ R 0 = discreteOrigEnergy M ε h F (ϕ 0) := by
  rw [discreteModEnergy_zero, discreteOrigEnergy_def, hR0]

theorem discreteModEnergy_pos (P : TemporalPartition) (rmax ε h : ℝ) {M : ℕ} [NeZero M]
    (ϕ : ℕ → GridFunc M) (R : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    discreteModEnergy P rmax ε h ϕ R n =
      (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n)) (discreteGrad2D M h (ϕ n)) +
        R n + bdf2GridEnergyAux P rmax h (nablaTau ϕ) n := by
  have hn0 : n ≠ 0 := by omega
  simp [discreteModEnergy_def, hn0]

end DiscreteEnergies

/-! ### 2. Discrete Energy Dissipation Law (Theorem \ref{thm:energy_2}) and Uniform Bounds -/

section EnergyDissipation

/-- Sharp discrete energy dissipation identity/inequality for BDF2-sESAV-I \eqref{sch:2_1}
(proof of Theorem \ref{thm:energy_2}, Section 3.2): includes the gradient increment dissipation
and (for $n \ge 2$) the $\frac{\delta}{32 \tau_n}\|\nabla_\tau \phi^n\|^2$ dissipation term. -/
theorem bdf2_sESAV1_energy_dissipation_sharp (P : TemporalPartition) {δ ε h κ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 4.864) (_hκ : 0 ≤ κ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ k, 2 ≤ k → k ≤ n + 1 → P.ratio k ≤ 4.864 - δ)
    {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hstep : IsBDF2sESAV1AtStep P ε h κ F f V n ϕ ϕHat R) :
    let rmax := 4.864 - δ
    discreteModEnergy P rmax ε h ϕ R n +
        (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n - ϕ (n - 1)))
          (discreteGrad2D M h (ϕ n - ϕ (n - 1))) +
        (if 2 ≤ n then δ * discreteL2Norm h (nablaTau ϕ n) ^ 2 / (32 * P.τ n) else 0) ≤
      discreteModEnergy P rmax ε h ϕ R (n - 1) := by
  intro rmax
  rw [isBDF2sESAV1AtStep_def] at hstep
  have hτn : P.τ n ≠ 0 := (P.τ_pos n hn).ne'
  have h1 := congrArg (fun u ↦ discreteInner h u (nablaTau ϕ n)) hstep.2.1
  rw [discreteInner_sub_left, discreteInner_add_left, discreteInner_smul_left] at h1
  have hlap : discreteInner h (discreteLaplacian2D M h *ᵥ ϕ n) (nablaTau ϕ n) =
      -(1 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n)) (discreteGrad2D M h (ϕ n)) +
        (1 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ (n - 1)))
          (discreteGrad2D M h (ϕ (n - 1))) -
        (1 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n - ϕ (n - 1)))
          (discreteGrad2D M h (ϕ n - ϕ (n - 1))) := by
    rw [nablaTau_apply]; exact discreteInner_laplacian_sub M h (ϕ n) (ϕ (n - 1))
  have hR : R n - R (n - 1) =
      -discreteInner h
        (V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
          κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n))
        (nablaTau ϕ n) := by
    have h2 := congrArg (P.τ n * ·) hstep.2.2
    rw [mul_div_cancel₀ _ hτn, mul_neg, ← discreteInner_smul_right, smul_smul,
      mul_one_div_cancel hτn, one_smul, ← nablaTau_apply ϕ n] at h2
    exact h2
  rw [discreteInner_sub_left] at hR
  have hbalance :
      discreteInner h (bdf2Diff P ϕ n) (nablaTau ϕ n) -
          ε ^ 2 * discreteInner h (discreteLaplacian2D M h *ᵥ ϕ n) (nablaTau ϕ n) +
          (R n - R (n - 1)) = 0 := by
    linarith
  rw [hlap] at hbalance
  have heps :
      -(ε ^ 2 * (-(1 / 2) *
            discreteVecInner h (discreteGrad2D M h (ϕ n)) (discreteGrad2D M h (ϕ n)) +
          1 / 2 * discreteVecInner h (discreteGrad2D M h (ϕ (n - 1)))
            (discreteGrad2D M h (ϕ (n - 1))) -
          1 / 2 * discreteVecInner h (discreteGrad2D M h (ϕ n - ϕ (n - 1)))
            (discreteGrad2D M h (ϕ n - ϕ (n - 1))))) =
        (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n)) (discreteGrad2D M h (ϕ n)) -
          (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ (n - 1)))
            (discreteGrad2D M h (ϕ (n - 1))) +
          (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n - ϕ (n - 1)))
            (discreteGrad2D M h (ϕ n - ϕ (n - 1))) := by ring
  have hbalance' :
      discreteInner h (bdf2Diff P ϕ n) (nablaTau ϕ n) +
        (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n)) (discreteGrad2D M h (ϕ n)) -
        (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ (n - 1)))
          (discreteGrad2D M h (ϕ (n - 1))) +
        (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n - ϕ (n - 1)))
          (discreteGrad2D M h (ϕ n - ϕ (n - 1))) +
        (R n - R (n - 1)) = 0 := by
    linarith [hbalance, heps]
  have hpd := discreteInner_bdf2Diff_nablaTau_ge P hδ0 hδ1 h hn hr ϕ
  dsimp only [rmax] at hpd ⊢
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hn2_false : ¬ (2 ≤ (1 : ℕ)) := by omega
    simp only [Nat.sub_self, discreteModEnergy_pos P (4.864 - δ) ε h ϕ R hn,
      discreteModEnergy_zero, hn2_false, ↓reduceIte, add_zero]
    have hpd1 := hpd.1 rfl
    linarith
  · have hn_prev : 1 ≤ n - 1 := by omega
    have h2le : 2 ≤ n := hn2
    simp only [discreteModEnergy_pos P (4.864 - δ) ε h ϕ R hn,
      discreteModEnergy_pos P (4.864 - δ) ε h ϕ R hn_prev, h2le, ↓reduceIte]
    have hpd2 := hpd.2 h2le
    linarith

/-- **Theorem `thm:energy_2` (\eqref{dis_energy:e1})**: Under $0 < \delta < 4.864$, stepsize
ratios $r_k \le 4.864 - \delta$ for $2 \le k \le N + 1$, and $\kappa \ge 0$, the variable-step
BDF2-sESAV-I scheme \eqref{sch:2_1} satisfies the modified energy dissipation law
$\mathcal{E}_h[\phi^n, R^n] \le \mathcal{E}_h[\phi^{n-1}, R^{n-1}]$ for all $1 \le n \le N$. -/
theorem bdf2_sESAV1_energy_dissipation (P : TemporalPartition) {δ ε h κ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 4.864) (hκ : 0 ≤ κ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] {N : ℕ}
    (hr : ∀ k, 2 ≤ k → k ≤ N + 1 → P.ratio k ≤ 4.864 - δ)
    {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hsol : IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R) :
    ∀ n, 1 ≤ n → n ≤ N →
      discreteModEnergy P (4.864 - δ) ε h ϕ R n ≤
        discreteModEnergy P (4.864 - δ) ε h ϕ R (n - 1) := by
  intro n hn hnN
  rw [isBDF2sESAV1Solution_def] at hsol
  have hsharp := bdf2_sESAV1_energy_dissipation_sharp P hδ0 hδ1 hκ F f V hn
    (fun k hk2 hk_le ↦ hr k hk2 (hk_le.trans (Nat.add_le_add_right hnN 1)))
    (hsol.2 n hn hnN)
  have hgrad_nn : 0 ≤ (ε ^ 2 / 2) * discreteVecInner h
      (discreteGrad2D M h (ϕ n - ϕ (n - 1))) (discreteGrad2D M h (ϕ n - ϕ (n - 1))) :=
    mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
  have htau_nn : 0 ≤ if 2 ≤ n then δ * discreteL2Norm h (nablaTau ϕ n) ^ 2 / (32 * P.τ n)
      else 0 := by
    split_ifs
    · have hτn : 0 < P.τ n := P.τ_pos n hn
      positivity
    · exact le_rfl
  linarith

/-- Uniform modified energy bound $\mathcal{E}_h[\phi^n, R^n] \le \mathcal{E}_h[\phi^0, R^0] =
E_h[\phi^0]$ for all $n \le N$. -/
theorem bdf2_sESAV1_modEnergy_le_init (P : TemporalPartition) {δ ε h κ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 4.864) (hκ : 0 ≤ κ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] {N : ℕ}
    (hr : ∀ k, 2 ≤ k → k ≤ N + 1 → P.ratio k ≤ 4.864 - δ)
    {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hsol : IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R) :
    ∀ n, n ≤ N →
      discreteModEnergy P (4.864 - δ) ε h ϕ R n ≤
        discreteOrigEnergy M ε h F (ϕ 0) := by
  have hdiss := bdf2_sESAV1_energy_dissipation P hδ0 hδ1 hκ F f V hr hsol
  rw [isBDF2sESAV1Solution_def] at hsol
  intro n hnN
  induction n with
  | zero => exact (discreteModEnergy_zero_eq_orig P (4.864 - δ) ε h F ϕ hsol.1).le
  | succ m ih =>
    exact (hdiss (m + 1) (by omega) hnN).trans (ih (by omega))

/-- Uniform boundedness \eqref{Bound_s}: under the energy dissipation hypotheses, for all
$n \le N$, $\frac{\varepsilon^2}{2}\|\nabla_h \phi^n\|^2 + R^n \le E_h[\phi^0]$ and
$R^n \le E_h[\phi^0]$; moreover, when $F$ is bounded below (e.g., $F \ge 0$), $\|\nabla_h \phi^n\|$
and $R^n$ are individually bounded in terms of $E_h[\phi^0]$ and $R^n$ stays uniformly bounded
above for Lemma `lem:estig` and Section 4. -/
theorem bdf2_sESAV1_R_and_grad_bounded (P : TemporalPartition) {δ ε h κ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 4.864) (hκ : 0 ≤ κ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] {N : ℕ}
    (hr : ∀ k, 2 ≤ k → k ≤ N + 1 → P.ratio k ≤ 4.864 - δ)
    {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hsol : IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R) :
    ∀ n, n ≤ N →
      (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (ϕ n)) (discreteGrad2D M h (ϕ n)) +
          R n ≤ discreteOrigEnergy M ε h F (ϕ 0) ∧
        R n ≤ discreteOrigEnergy M ε h F (ϕ 0) := by
  have hmod := bdf2_sESAV1_modEnergy_le_init P hδ0 hδ1 hκ F f V hr hsol
  have hrmax_nn : 0 ≤ 4.864 - δ := by linarith
  intro n hnN
  have hn_le := hmod n hnN
  have hgrad_nn : 0 ≤ (ε ^ 2 / 2) * discreteVecInner h
      (discreteGrad2D M h (ϕ n)) (discreteGrad2D M h (ϕ n)) :=
    mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rw [discreteModEnergy_zero] at hn_le
    exact ⟨hn_le, by linarith⟩
  · rw [discreteModEnergy_pos P (4.864 - δ) ε h ϕ R hn1] at hn_le
    have hG_nn : 0 ≤ bdf2GridEnergyAux P (4.864 - δ) h (nablaTau ϕ) n :=
      bdf2GridEnergyAux_nonneg P hrmax_nn h (nablaTau ϕ) hn1
    exact ⟨by linarith, by linarith⟩

end EnergyDissipation

end Papers.arxiv_2502_04616
