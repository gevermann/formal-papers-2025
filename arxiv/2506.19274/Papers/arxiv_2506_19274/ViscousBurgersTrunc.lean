module
/- Source paper attribution (adapted work):
   Authors: Saad Qadeer, Panos Stinis, and Hui Wan.
   Title: "Stabilizing PDE--ML coupled systems", arXiv:2506.19274 (2025-10-23),
   https://arxiv.org/abs/2506.19274. Copyright (c) 2025 Saad Qadeer, Panos Stinis, Hui Wan.
   Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties per
   Section 5). Adapted into an AI-generated Lean 4 formalization; no author endorsement is
   implied. -/

public import Papers.arxiv_2506_19274.MoriZwanzigROM
public import Papers.arxiv_2506_19274.ViscousBurgersModes

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Finite-Mode Viscous Burgers Truncation and Markovian Projection

Formalization of the $N$-mode ($1 \le M < N$) viscous Burgers Fourier truncation, Markovian
projection, and Section 2 Galerkin equivalence in Section 4 (`\label{SecAltVB}`, lines 422--432
and 487--490) of Qadeer, Stinis, and Wan, *"Stabilizing PDE--ML coupled systems"*
(`arXiv:2506.19274`, `2025-10-23`):
1. **Finite $N$-mode truncation (`\eqref{VBODEs}`--`\eqref{VBrealPsiODEs}`)**: `BurgersTruncState`,
   `burgersFullPhi`, `burgersFullPsi`, `burgersFullComplex`,
   `burgersFourierRhs_burgersFullComplex_eq`, `burgersTruncField`, and `contDiff_burgersTruncField`.
2. **Markovian projection (`\eqref{VBMarkODEs}`) & Galerkin equivalence (`\eqref{MLSurrLP}`)**:
`markovField_burgersTruncField_phi`, `markovField_burgersTruncField_psi`,
   `resolvedBurgersProfile`, `ofReal_re_trigSum`, `periodicFourierCoeff_re_trigSum`,
   `contDiff_re_trigSum`, `periodic_re_trigSum`,
   `periodicFourierCoeff_stabilizedSurrogateRhs_resolvedBurgersProfile`.

## Source correspondence

* `\label{VBROMs}`, `\label{VBMarkODEs}` (lines 422--432): `BurgersTruncState`,
  `burgersFullPhi`, `burgersFullPsi`, `burgersFullComplex`, `burgersTruncField`,
  `markovField_burgersTruncField_phi`, `markovField_burgersTruncField_psi`.
* `\label{MLSurrLP}`, `\label{MKCorr}` (lines 184, 487--490): `resolvedBurgersProfile`,
  `ofReal_re_trigSum`, `periodicFourierCoeff_re_trigSum`, `contDiff_re_trigSum`,
  `periodic_re_trigSum`, `periodicFourierCoeff_stabilizedSurrogateRhs_resolvedBurgersProfile`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19274

open MeasureTheory Polynomial Finset
open scoped ContDiff Interval

/-! ### 1. Finite $N$-mode Burgers state space, mode reconstruction, and vector field -/

section TruncatedBurgersSystem

/-- State space $(\mathbb{R}^{2M}) \times (\mathbb{R}^{2(N - M)})$ for the $N$-mode
real/imaginary Fourier truncation of the zero-mean $2\pi$-periodic viscous Burgers equation. -/
abbrev BurgersTruncState (M N : ℕ) := (Fin (2 * M) → ℝ) × (Fin (2 * (N - M)) → ℝ)

section ModeReconstruction
variable {M N : ℕ}

/-- Symmetric real-part Fourier mode sequence $\phi_p$ ($p \in \mathbb{Z}$) reconstructed from
`x : BurgersTruncState M N`, with $\phi_0 = 0$, $\phi_{-p} = \phi_p$, and $\phi_p = 0$ for
$|p| > N$. -/
def burgersFullPhi (x : BurgersTruncState M N) (p : ℤ) : ℝ :=
  let m := p.natAbs
  if hm0 : m = 0 then 0
  else if hmN : m ≤ N then
    if hmM : m ≤ M then x.1 (splitPhiIdx M ⟨m - 1, by omega⟩)
    else x.2 (splitPhiIdx (N - M) ⟨m - M - 1, by omega⟩)
  else 0
theorem burgersFullPhi_def (x : BurgersTruncState M N) (p : ℤ) :
    burgersFullPhi x p = let m := p.natAbs
      if hm0 : m = 0 then 0 else if hmN : m ≤ N then
        if hmM : m ≤ M then x.1 (splitPhiIdx M ⟨m - 1, by omega⟩)
        else x.2 (splitPhiIdx (N - M) ⟨m - M - 1, by omega⟩) else 0 := by rfl

/-- Antisymmetric imaginary-part Fourier mode sequence $\psi_p$ ($p \in \mathbb{Z}$)
reconstructed from `x : BurgersTruncState M N`, with $\psi_0 = 0$, $\psi_{-p} = -\psi_p$, and
$\psi_p = 0$ for $|p| > N$. -/
def burgersFullPsi (x : BurgersTruncState M N) (p : ℤ) : ℝ :=
  let m := p.natAbs
  if hm0 : m = 0 then 0
  else if hmN : m ≤ N then
    if hmM : m ≤ M then
      if 0 < p then x.1 (splitPsiIdx M ⟨m - 1, by omega⟩)
      else -x.1 (splitPsiIdx M ⟨m - 1, by omega⟩)
    else
      if 0 < p then x.2 (splitPsiIdx (N - M) ⟨m - M - 1, by omega⟩)
      else -x.2 (splitPsiIdx (N - M) ⟨m - M - 1, by omega⟩)
  else 0
theorem burgersFullPsi_def (x : BurgersTruncState M N) (p : ℤ) :
    burgersFullPsi x p = let m := p.natAbs
      if hm0 : m = 0 then 0 else if hmN : m ≤ N then
        if hmM : m ≤ M then
          if 0 < p then x.1 (splitPsiIdx M ⟨m - 1, by omega⟩)
          else -x.1 (splitPsiIdx M ⟨m - 1, by omega⟩)
        else
          if 0 < p then x.2 (splitPsiIdx (N - M) ⟨m - M - 1, by omega⟩)
          else -x.2 (splitPsiIdx (N - M) ⟨m - M - 1, by omega⟩)
      else 0 := by rfl

/-- Conjugate-symmetric complex Fourier mode sequence $v_p = \phi_p + i \psi_p$ reconstructed
from `x : BurgersTruncState M N`. -/
def burgersFullComplex (x : BurgersTruncState M N) (p : ℤ) : ℂ :=
  (burgersFullPhi x p : ℂ) + Complex.I * (burgersFullPsi x p : ℂ)
theorem burgersFullComplex_def (x : BurgersTruncState M N) :
    burgersFullComplex x = fun p : ℤ ↦
      (burgersFullPhi x p : ℂ) + Complex.I * (burgersFullPsi x p : ℂ) := by rfl
@[simp, grind =] theorem burgersFullComplex_apply (x : BurgersTruncState M N) (p : ℤ) :
    burgersFullComplex x p =
      (burgersFullPhi x p : ℂ) + Complex.I * (burgersFullPsi x p : ℂ) := by rfl

@[simp] theorem burgersFullPhi_zero (x : BurgersTruncState M N) : burgersFullPhi x 0 = 0 := by
  simp [burgersFullPhi_def]
@[simp] theorem burgersFullPsi_zero (x : BurgersTruncState M N) : burgersFullPsi x 0 = 0 := by
  simp [burgersFullPsi_def]
theorem burgersFullComplex_zero (x : BurgersTruncState M N) :
    burgersFullComplex x 0 = 0 := by simp [burgersFullComplex_apply]
/-- Even symmetry $\phi_{-p} = \phi_p$ of `burgersFullPhi`. -/
theorem burgersFullPhi_neg (x : BurgersTruncState M N) (p : ℤ) :
    burgersFullPhi x (-p) = burgersFullPhi x p := by simp only [burgersFullPhi_def, Int.natAbs_neg]
/-- Odd symmetry $\psi_{-p} = -\psi_p$ of `burgersFullPsi`. -/
theorem burgersFullPsi_neg (x : BurgersTruncState M N) (p : ℤ) :
    burgersFullPsi x (-p) = -burgersFullPsi x p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have hnp : 0 < -p := by omega
    have hn0 : p.natAbs ≠ 0 := by omega
    have hnot : ¬ 0 < p := by omega
    simp only [burgersFullPsi_def, Int.natAbs_neg, hn0, ↓reduceDIte, hnp, hnot, ↓reduceIte]
    split_ifs <;> ring
  · simp
  · have hnp : ¬ 0 < -p := by omega
    have hn0 : p.natAbs ≠ 0 := by omega
    simp only [burgersFullPsi_def, Int.natAbs_neg, hn0, ↓reduceDIte, hnp, hp, ↓reduceIte]
    split_ifs <;> ring
/-- Conjugate symmetry $v_{-p} = \overline{v_p}$ of `burgersFullComplex`. -/
theorem burgersFullComplex_neg (x : BurgersTruncState M N) (p : ℤ) :
    burgersFullComplex x (-p) = starRingEnd ℂ (burgersFullComplex x p) := by
  simp only [burgersFullComplex_apply, burgersFullPhi_neg, burgersFullPsi_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
@[simp] theorem burgersFullPhi_resolved_pos {M N : ℕ} (hMN : M ≤ N) (x : BurgersTruncState M N)
    (k : Fin M) : burgersFullPhi x (k.1 + 1 : ℤ) = x.1 (splitPhiIdx M k) := by
  simp [burgersFullPhi_def, show ((k.1 + 1 : ℤ)).natAbs = k.1 + 1 by omega,
    show k.1 + 1 ≤ N by omega, show k.1 + 1 ≤ M by omega]
@[simp] theorem burgersFullPsi_resolved_pos {M N : ℕ} (hMN : M ≤ N) (x : BurgersTruncState M N)
    (k : Fin M) : burgersFullPsi x (k.1 + 1 : ℤ) = x.1 (splitPsiIdx M k) := by
  simp [burgersFullPsi_def, show ((k.1 + 1 : ℤ)).natAbs = k.1 + 1 by omega,
    show k.1 + 1 ≤ N by omega, show k.1 + 1 ≤ M by omega,
    show (0 : ℤ) < (k.1 + 1 : ℤ) by omega]
@[simp] theorem burgersFullPhi_unresolved_pos {M N : ℕ} (hMN : M ≤ N)
    (x : BurgersTruncState M N) (j : Fin (N - M)) :
    burgersFullPhi x (M + j.1 + 1 : ℤ) = x.2 (splitPhiIdx (N - M) j) := by
  simp [burgersFullPhi_def, show ((M + j.1 + 1 : ℤ)).natAbs = M + j.1 + 1 by omega,
    show ¬ M + j.1 + 1 ≤ M by omega, show M + j.1 + 1 ≤ N by omega,
    show M + j.1 + 1 - M - 1 = j.1 by omega]
@[simp] theorem burgersFullPsi_unresolved_pos {M N : ℕ} (hMN : M ≤ N)
    (x : BurgersTruncState M N) (j : Fin (N - M)) :
    burgersFullPsi x (M + j.1 + 1 : ℤ) = x.2 (splitPsiIdx (N - M) j) := by
  simp [burgersFullPsi_def, show ((M + j.1 + 1 : ℤ)).natAbs = M + j.1 + 1 by omega,
    show ¬ M + j.1 + 1 ≤ M by omega, show M + j.1 + 1 ≤ N by omega,
    show (0 : ℤ) < (M + j.1 + 1 : ℤ) by omega, show M + j.1 + 1 - M - 1 = j.1 by omega]
theorem burgersFullPhi_of_gt {x : BurgersTruncState M N} {p : ℤ}
    (hp : (N : ℤ) < |p|) : burgersFullPhi x p = 0 := by
  have hlt : N < p.natAbs := by rw [← Int.natCast_natAbs] at hp; exact_mod_cast hp
  simp [burgersFullPhi_def, show p.natAbs ≠ 0 by omega, show ¬ p.natAbs ≤ N by omega]
theorem burgersFullPsi_of_gt {x : BurgersTruncState M N} {p : ℤ}
    (hp : (N : ℤ) < |p|) : burgersFullPsi x p = 0 := by
  have hlt : N < p.natAbs := by rw [← Int.natCast_natAbs] at hp; exact_mod_cast hp
  simp [burgersFullPsi_def, show p.natAbs ≠ 0 by omega, show ¬ p.natAbs ≤ N by omega]
theorem burgersFullComplex_of_gt {x : BurgersTruncState M N} {p : ℤ}
    (hp : (N : ℤ) < |p|) : burgersFullComplex x p = 0 := by
  simp [burgersFullComplex_apply, burgersFullPhi_of_gt hp, burgersFullPsi_of_gt hp]
theorem burgersFullPhi_zero_right_of_gt (xhat : Fin (2 * M) → ℝ) {p : ℤ} (hp : (M : ℤ) < |p|) :
    burgersFullPhi (M := M) (N := N) (xhat, 0) p = 0 := by
  have hlt : M < p.natAbs := by rw [← Int.natCast_natAbs] at hp; exact_mod_cast hp
  by_cases hN : p.natAbs ≤ N <;>
    simp [burgersFullPhi_def, show p.natAbs ≠ 0 by omega, show ¬ p.natAbs ≤ M by omega, hN]
theorem burgersFullPsi_zero_right_of_gt (xhat : Fin (2 * M) → ℝ) {p : ℤ} (hp : (M : ℤ) < |p|) :
    burgersFullPsi (M := M) (N := N) (xhat, 0) p = 0 := by
  have hlt : M < p.natAbs := by rw [← Int.natCast_natAbs] at hp; exact_mod_cast hp
  by_cases hN : p.natAbs ≤ N <;>
    simp [burgersFullPsi_def, show p.natAbs ≠ 0 by omega, show ¬ p.natAbs ≤ M by omega, hN]
theorem burgersFullComplex_zero_right_of_gt (xhat : Fin (2 * M) → ℝ) {p : ℤ} (hp : (M : ℤ) < |p|) :
    burgersFullComplex (M := M) (N := N) (xhat, 0) p = 0 := by
  simp [burgersFullComplex_apply, burgersFullPhi_zero_right_of_gt xhat hp,
    burgersFullPsi_zero_right_of_gt xhat hp]
theorem contDiff_burgersFullPhi (p : ℤ) :
    ContDiff ℝ ⊤ (fun x : BurgersTruncState M N ↦ burgersFullPhi x p) := by
  simp only [burgersFullPhi_def]
  split_ifs
  · exact contDiff_const
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_fst
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd
  · exact contDiff_const
theorem contDiff_burgersFullPsi (p : ℤ) :
    ContDiff ℝ ⊤ (fun x : BurgersTruncState M N ↦ burgersFullPsi x p) := by
  simp only [burgersFullPsi_def]
  split_ifs
  · exact contDiff_const
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_fst
  · exact ((contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_fst).neg
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd
  · exact ((contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd).neg
  · exact contDiff_const
end ModeReconstruction

/-- Decomposition of the truncated complex Burgers right-hand side on `burgersFullComplex x`
into real and imaginary parts on `[-N, N]`. -/
theorem burgersFourierRhs_burgersFullComplex_eq {M N : ℕ} (ν : ℝ)
    (x : BurgersTruncState M N) (p : ℤ) :
    burgersFourierRhs ν (burgersFullComplex x) (Finset.Icc (-(N : ℤ)) N) p =
      (burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x)
          (Finset.Icc (-(N : ℤ)) N) p : ℂ) +
        Complex.I * (burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x)
          (Finset.Icc (-(N : ℤ)) N) p : ℂ) := by
  have hswap : (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
      (burgersFullPsi x r : ℂ) * (burgersFullPhi x (p - r) : ℂ)) =
      ∑ r ∈ Finset.Icc (-(N : ℤ)) N,
        (burgersFullPhi x r : ℂ) * (burgersFullPsi x (p - r) : ℂ) := by
    set S := (Finset.Icc (-(N : ℤ)) N).filter (fun r ↦ p - r ∈ Finset.Icc (-(N : ℤ)) N)
    have hl : (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
        (burgersFullPsi x r : ℂ) * (burgersFullPhi x (p - r) : ℂ)) =
        ∑ r ∈ S, (burgersFullPsi x r : ℂ) * (burgersFullPhi x (p - r) : ℂ) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrS ↦ ?_).symm
      have hnot : ¬ |p - r| ≤ (N : ℤ) := fun h ↦
        hrS (Finset.mem_filter.mpr ⟨hr, Finset.mem_Icc.mpr (abs_le.mp h)⟩)
      rw [burgersFullPhi_of_gt (not_le.mp hnot), Complex.ofReal_zero, mul_zero]
    have hr : (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
        (burgersFullPhi x r : ℂ) * (burgersFullPsi x (p - r) : ℂ)) =
        ∑ r ∈ S, (burgersFullPhi x r : ℂ) * (burgersFullPsi x (p - r) : ℂ) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrS ↦ ?_).symm
      have hnot : ¬ |p - r| ≤ (N : ℤ) := fun h ↦
        hrS (Finset.mem_filter.mpr ⟨hr, Finset.mem_Icc.mpr (abs_le.mp h)⟩)
      rw [burgersFullPsi_of_gt (not_le.mp hnot), Complex.ofReal_zero, mul_zero]
    rw [hl, hr]
    refine Finset.sum_nbij' (fun r ↦ p - r) (fun r ↦ p - r)
      (fun r hr ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hr).2, by rw [sub_sub_cancel]; exact (Finset.mem_filter.mp hr).1⟩)
      (fun r hr ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hr).2, by rw [sub_sub_cancel]; exact (Finset.mem_filter.mp hr).1⟩)
      (fun _ _ ↦ sub_sub_cancel p _) (fun _ _ ↦ sub_sub_cancel p _)
      (fun _ _ ↦ by rw [sub_sub_cancel, mul_comm])
  have hconv : (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
      burgersFullComplex x r * burgersFullComplex x (p - r)) =
      (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
        ((burgersFullPhi x r : ℂ) * (burgersFullPhi x (p - r) : ℂ) -
          (burgersFullPsi x r : ℂ) * (burgersFullPsi x (p - r) : ℂ))) +
        2 * Complex.I * ∑ r ∈ Finset.Icc (-(N : ℤ)) N,
          (burgersFullPhi x r : ℂ) * (burgersFullPsi x (p - r) : ℂ) := by
    have hterm : ∀ r : ℤ, burgersFullComplex x r * burgersFullComplex x (p - r) =
        ((burgersFullPhi x r : ℂ) * (burgersFullPhi x (p - r) : ℂ) -
          (burgersFullPsi x r : ℂ) * (burgersFullPsi x (p - r) : ℂ)) +
          Complex.I * ((burgersFullPhi x r : ℂ) * (burgersFullPsi x (p - r) : ℂ) +
            (burgersFullPsi x r : ℂ) * (burgersFullPhi x (p - r) : ℂ)) := fun r ↦ by
      rw [burgersFullComplex_apply, burgersFullComplex_apply]
      linear_combination
        ((burgersFullPsi x r : ℂ) * (burgersFullPsi x (p - r) : ℂ)) * Complex.I_sq
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib, hswap, two_mul]; ring
  rw [burgersFourierRhs_apply, hconv, burgersRealPhiRhs_apply, burgersRealPsiRhs_apply,
    burgersFullComplex_apply]; push_cast
  linear_combination -((p : ℂ) * ∑ r ∈ Finset.Icc (-(N : ℤ)) N,
    (burgersFullPhi x r : ℂ) * (burgersFullPsi x (p - r) : ℂ)) * Complex.I_sq

/-- Finite $N$-mode viscous Burgers vector field `burgersTruncField M N ν` on
`BurgersTruncState M N` defined by `\eqref{VBrealPhiODEs}`--`\eqref{VBrealPsiODEs}` truncated to
`Finset.Icc (-(N : ℤ)) N`. -/
def burgersTruncField (M N : ℕ) (ν : ℝ) (x : BurgersTruncState M N) : BurgersTruncState M N :=
  (splitModeEquiv M
      (fun k : Fin M ↦ burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (k.1 + 1 : ℤ),
       fun l : Fin M ↦ burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (l.1 + 1 : ℤ)),
   splitModeEquiv (N - M)
      (fun j : Fin (N - M) ↦ burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (M + j.1 + 1 : ℤ),
       fun j : Fin (N - M) ↦ burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (M + j.1 + 1 : ℤ)))
theorem burgersTruncField_def (M N : ℕ) (ν : ℝ) : burgersTruncField M N ν = fun x ↦
    (splitModeEquiv M (fun k ↦ burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (k.1 + 1 : ℤ),
      fun l ↦ burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (l.1 + 1 : ℤ)),
     splitModeEquiv (N - M) (fun j ↦ burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (M + j.1 + 1 : ℤ),
      fun j ↦ burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (M + j.1 + 1 : ℤ))) := by rfl
@[simp, grind =] theorem burgersTruncField_fst_phi (M N : ℕ) (ν : ℝ) (x : BurgersTruncState M N)
    (k : Fin M) : (burgersTruncField M N ν x).1 (splitPhiIdx M k) =
      burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (k.1 + 1 : ℤ) := by simp [burgersTruncField_def]
@[simp, grind =] theorem burgersTruncField_fst_psi (M N : ℕ) (ν : ℝ) (x : BurgersTruncState M N)
    (l : Fin M) : (burgersTruncField M N ν x).1 (splitPsiIdx M l) =
      burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (l.1 + 1 : ℤ) := by simp [burgersTruncField_def]
@[simp, grind =] theorem burgersTruncField_snd_phi (M N : ℕ) (ν : ℝ) (x : BurgersTruncState M N)
    (j : Fin (N - M)) : (burgersTruncField M N ν x).2 (splitPhiIdx (N - M) j) =
      burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (M + j.1 + 1 : ℤ) := by simp [burgersTruncField_def]
@[simp, grind =] theorem burgersTruncField_snd_psi (M N : ℕ) (ν : ℝ) (x : BurgersTruncState M N)
    (j : Fin (N - M)) : (burgersTruncField M N ν x).2 (splitPsiIdx (N - M) j) =
      burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) (M + j.1 + 1 : ℤ) := by simp [burgersTruncField_def]

theorem contDiff_burgersTruncField (M N : ℕ) (ν : ℝ) :
    ContDiff ℝ ⊤ (burgersTruncField M N ν) := by
  have hphi_rhs : ∀ m : ℤ, ContDiff ℝ ⊤ (fun x : BurgersTruncState M N ↦
      burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x) (Finset.Icc (-(N : ℤ)) N) m) :=
    fun m ↦ (contDiff_const.mul (ContDiff.sum fun p _ ↦
      (contDiff_burgersFullPhi p).mul (contDiff_burgersFullPsi (m - p)))).sub
      (contDiff_const.mul (contDiff_burgersFullPhi m))
  have hpsi_rhs : ∀ m : ℤ, ContDiff ℝ ⊤ (fun x : BurgersTruncState M N ↦
      burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x) (Finset.Icc (-(N : ℤ)) N) m) :=
    fun m ↦ (contDiff_const.mul (ContDiff.sum fun p _ ↦
      ((contDiff_burgersFullPhi p).mul (contDiff_burgersFullPhi (m - p))).sub
        ((contDiff_burgersFullPsi p).mul (contDiff_burgersFullPsi (m - p))))).sub
      (contDiff_const.mul (contDiff_burgersFullPsi m))
  exact ((splitModeEquiv M).contDiff.comp
    ((contDiff_pi.mpr fun k ↦ hphi_rhs _).prodMk (contDiff_pi.mpr fun l ↦ hpsi_rhs _))).prodMk
    ((splitModeEquiv (N - M)).contDiff.comp
    ((contDiff_pi.mpr fun j ↦ hphi_rhs _).prodMk (contDiff_pi.mpr fun j ↦ hpsi_rhs _)))

end TruncatedBurgersSystem

/-! ### 2. Markovian projection (`\eqref{VBMarkODEs}`) and Section 2 Galerkin equivalence -/

section MarkovianAndGalerkin

private lemma sum_Icc_eq_Icc_of_vanish {M N : ℕ} (hMN : M ≤ N) {f : ℤ → ℝ}
    (hf : ∀ p : ℤ, (M : ℤ) < |p| → f p = 0) :
    (∑ p ∈ Finset.Icc (-(N : ℤ)) N, f p) = ∑ p ∈ Finset.Icc (-(M : ℤ)) M, f p := by
  refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun p _ hpM ↦ ?_).symm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hpM
  exact hf p (by rw [lt_abs]; omega)

/-- **Exact Markovian $\phi$-equation (`\eqref{VBMarkODEs}`)**: for $M \le N$, the $\phi_k$
component of `markovField (burgersTruncField M N ν) xhat` equals $\widecheck{T}_k(\widehat{x},
\widehat{y})$. -/
theorem markovField_burgersTruncField_phi {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (xhat : Fin (2 * M) → ℝ) (k : Fin M) :
    markovField (burgersTruncField M N ν) xhat (splitPhiIdx M k) =
      burgersRealPhiRhs ν (burgersFullPhi (M := M) (N := N) (xhat, 0))
        (burgersFullPsi (M := M) (N := N) (xhat, 0)) (Finset.Icc (-(M : ℤ)) M) (k.1 + 1 : ℤ) := by
  rw [markovField_apply, burgersTruncField_fst_phi, burgersRealPhiRhs_apply,
    burgersRealPhiRhs_apply]
  congr 2
  refine sum_Icc_eq_Icc_of_vanish hMN fun p hp ↦ ?_
  rw [burgersFullPhi_zero_right_of_gt xhat hp, zero_mul]

/-- **Exact Markovian $\psi$-equation (`\eqref{VBMarkODEs}`)**: for $M \le N$, the $\psi_l$
component of `markovField (burgersTruncField M N ν) xhat` equals $\widecheck{S}_l(\widehat{x},
\widehat{y})$. -/
theorem markovField_burgersTruncField_psi {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (xhat : Fin (2 * M) → ℝ) (l : Fin M) :
    markovField (burgersTruncField M N ν) xhat (splitPsiIdx M l) =
      burgersRealPsiRhs ν (burgersFullPhi (M := M) (N := N) (xhat, 0))
        (burgersFullPsi (M := M) (N := N) (xhat, 0)) (Finset.Icc (-(M : ℤ)) M) (l.1 + 1 : ℤ) := by
  rw [markovField_apply, burgersTruncField_fst_psi, burgersRealPsiRhs_apply,
    burgersRealPsiRhs_apply]
  congr 2
  refine sum_Icc_eq_Icc_of_vanish hMN fun p hp ↦ ?_
  rw [burgersFullPhi_zero_right_of_gt xhat hp, burgersFullPsi_zero_right_of_gt xhat hp]
  ring

/-- Real $M$-mode trigonometric profile $u_{\widehat{x}}(z) = \mathrm{Re}\sum_{|j| \le M} v_j
e^{i j z}$ reconstructed from resolved coefficients `xhat : Fin (2 * M) → ℝ`. -/
noncomputable def resolvedBurgersProfile (M : ℕ) (xhat : Fin (2 * M) → ℝ) (z : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
    burgersFullComplex (M := M) (N := M) (xhat, 0) j * Complex.exp (Complex.I * (j : ℂ) * z)).re
theorem resolvedBurgersProfile_def (M : ℕ) (xhat : Fin (2 * M) → ℝ) :
    resolvedBurgersProfile M xhat = fun z : ℝ ↦ (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      burgersFullComplex (M := M) (N := M) (xhat, 0) j *
        Complex.exp (Complex.I * (j : ℂ) * z)).re := by rfl
@[simp, grind =] theorem resolvedBurgersProfile_apply (M : ℕ) (xhat : Fin (2 * M) → ℝ) (z : ℝ) :
    resolvedBurgersProfile M xhat z = (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      burgersFullComplex (M := M) (N := M) (xhat, 0) j *
        Complex.exp (Complex.I * (j : ℂ) * z)).re := by rfl

/-- Complex embedding of a conjugate-symmetric real trigonometric polynomial equals its complex
sum. -/
theorem ofReal_re_trigSum {N : ℕ} {c : ℤ → ℂ}
    (hconj : ∀ m : ℤ, c (-m) = starRingEnd ℂ (c m)) (z : ℝ) :
    (((∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * Complex.exp (Complex.I * (j : ℂ) * z)).re : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * Complex.exp (Complex.I * (j : ℂ) * z) := by
  apply Complex.conj_eq_iff_re.mp; rw [map_sum]
  refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun j _ ↦ ?_)
  rw [map_mul, ← hconj j, ← Complex.exp_conj]; congr 2; simp

/-- Fourier coefficients of a conjugate-symmetric real trigonometric polynomial of degree $\le N$.
-/
theorem periodicFourierCoeff_re_trigSum {N : ℕ} {c : ℤ → ℂ}
    (hconj : ∀ m : ℤ, c (-m) = starRingEnd ℂ (c m)) (k : ℤ) :
    periodicFourierCoeff (fun z : ℝ ↦ ((∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      c j * Complex.exp (Complex.I * (j : ℂ) * z)).re : ℂ)) k =
      if |k| ≤ (N : ℤ) then c k else 0 := by
  rw [funext (ofReal_re_trigSum hconj), periodicFourierCoeff_finset_sum _ _ fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)]
  simp_rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_exp]
  by_cases hk : |k| ≤ (N : ℤ)
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun hmem ↦ absurd (Finset.mem_Icc.mpr (abs_le.mp hk)) hmem)]; simp
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [show j ≠ k from fun h ↦ hk (h ▸ abs_le.mpr (Finset.mem_Icc.mp hj))]

/-- Smoothness ($C^\infty$) of a finite real trigonometric polynomial. -/
theorem contDiff_re_trigSum (N : ℕ) (c : ℤ → ℂ) :
    ContDiff ℝ ⊤ (fun z : ℝ ↦ (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      c j * Complex.exp (Complex.I * (j : ℂ) * z)).re) :=
  Complex.reCLM.contDiff.comp (ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)))

/-- $2\pi$-periodicity of a finite real trigonometric polynomial. -/
theorem periodic_re_trigSum (N : ℕ) (c : ℤ → ℂ) :
    Function.Periodic (fun z : ℝ ↦ (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      c j * Complex.exp (Complex.I * (j : ℂ) * z)).re) (2 * Real.pi) := fun z ↦ by
  dsimp only; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [show Complex.I * (j : ℂ) * ((z + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (j : ℂ) * (z : ℂ) + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Galerkin equivalence with Section 2 `\eqref{MLSurrLP}`**: for $M \le N$ and every resolved
mode $k : \mathrm{Fin}\,M$, the $(k + 1)$-th Fourier coefficient of
`stabilizedSurrogateRhs M ν deriv` evaluated on `resolvedBurgersProfile M xhat` equals
$\widecheck{T}_{k+1}(\widehat{x}) + i \widecheck{S}_{k+1}(\widehat{x})$. -/
theorem periodicFourierCoeff_stabilizedSurrogateRhs_resolvedBurgersProfile {M N : ℕ} (hMN : M ≤ N)
    (ν : ℝ) (xhat : Fin (2 * M) → ℝ) (k : Fin M) :
    periodicFourierCoeff (fun z ↦
        (stabilizedSurrogateRhs M ν deriv (resolvedBurgersProfile M xhat) z : ℂ))
        (k.1 + 1 : ℤ) =
      (markovField (burgersTruncField M N ν) xhat (splitPhiIdx M k) : ℂ) +
        Complex.I * (markovField (burgersTruncField M N ν) xhat (splitPsiIdx M k) : ℂ) := by
  set u : ℝ → ℝ := resolvedBurgersProfile M xhat
  set θ : ℤ → ℂ := burgersFullComplex (M := M) (N := M) (xhat, 0)
  have hu_conj := burgersFullComplex_neg (M := M) (N := M) (xhat, 0)
  have hu_smooth : ContDiff ℝ ⊤ u := contDiff_re_trigSum M θ
  have hu_per : Function.Periodic u (2 * Real.pi) := periodic_re_trigSum M θ
  have hband : lowPassFilterReal M u = u := by
    funext z; apply Complex.ofReal_inj.mp
    rw [ofReal_lowPassFilterReal, lowPassFilter_def]
    dsimp only [u, resolvedBurgersProfile]
    rw [ofReal_re_trigSum hu_conj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [periodicFourierCoeff_re_trigSum hu_conj j,
      ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr (Finset.mem_Icc.mp hj)) h]
  have hflux_eq : stabilizedSurrogateFlux M ν deriv u =
      fun y ↦ -(1 / 2 : ℝ) * lowPassFilterReal M (fun s ↦ (u s) ^ 2) y + ν * deriv u y := by
    funext y; rw [stabilizedSurrogateFlux_def,
      ← deriv_lowPassFilterReal M (hu_smooth.of_le (by simp)) hu_per y, hband]
  set κ : ℤ := (k.1 + 1 : ℤ)
  have hκ_abs : |κ| ≤ (M : ℤ) := by dsimp only [κ]; rw [abs_le]; omega
  have hdiv_flux : burgersDivergenceRhs ν u =
      deriv (fun y ↦ -(1 / 2 : ℝ) * (u y) ^ 2 + ν * deriv u y) := by
    funext z; rw [burgersDivergenceRhs_def]
    have hu2 : DifferentiableAt ℝ (deriv u) z :=
      ((hu_smooth.of_le (by simp) : ContDiff ℝ 2 u).deriv').differentiable one_ne_zero z
    have h1 : DifferentiableAt ℝ (fun y : ℝ ↦ -(1 / 2 : ℝ) * (u y) ^ 2) z :=
      (contDiff_const.mul (hu_smooth.pow 2)).differentiable (by simp) z
    exact (h1.hasDerivAt.add (hu2.hasDerivAt.const_mul ν)).deriv.symm
  have hint1 : IntervalIntegrable
      (fun z : ℝ ↦ -(1 / 2 : ℂ) * (lowPassFilterReal M (fun s ↦ (u s) ^ 2) z : ℂ))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (continuous_const.mul (Complex.continuous_ofReal.comp
      (contDiff_lowPassFilterReal M _).continuous)) 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun z : ℝ ↦ (ν : ℂ) * ((deriv u z : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (continuous_const.mul (Complex.continuous_ofReal.comp
      ((hu_smooth.of_le (by simp) : ContDiff ℝ 1 u).continuous_deriv le_rfl))) 0 (2 * Real.pi)
  have hsq_coeff : periodicFourierCoeff (fun z : ℝ ↦ ((u z : ℂ) ^ 2)) κ =
      periodicFourierCoeff (fun z : ℝ ↦ ((u z ^ 2 : ℝ) : ℂ)) κ := by
    congr 1; ext z; push_cast; rfl
  have hdiv_lhs : periodicFourierCoeff (fun z ↦ (burgersDivergenceRhs ν u z : ℂ)) κ =
      periodicFourierCoeff (fun z ↦ (stabilizedSurrogateRhs M ν deriv u z : ℂ)) κ := by
    rw [hdiv_flux,
      periodicFourierCoeff_ofReal_deriv
        (((contDiff_const.mul ((hu_smooth.of_le (by simp)).pow 2)).add
          (contDiff_const.mul ((hu_smooth.of_le (by simp)).deriv'))) : ContDiff ℝ 1 _)
        (fun z ↦ by simp [hu_per z, hu_per.deriv z]) κ,
      show (fun z : ℝ ↦ Complex.ofReal (-(1 / 2 : ℝ) * (u z) ^ 2 + ν * deriv u z)) =
        fun z : ℝ ↦ (-(1 / 2 : ℂ) * ((u z) ^ 2 : ℂ)) + (ν : ℂ) * ((deriv u z : ℝ) : ℂ) from
        funext fun z ↦ by push_cast; ring,
      periodicFourierCoeff_add (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)) hint2,
      periodicFourierCoeff_const_mul, periodicFourierCoeff_const_mul,
      show (fun z : ℝ ↦ (stabilizedSurrogateRhs M ν deriv u z : ℂ)) =
        fun z : ℝ ↦ Complex.ofReal (deriv (stabilizedSurrogateFlux M ν deriv u) z) from rfl,
      periodicFourierCoeff_ofReal_deriv ((contDiff_stabilizedSurrogateFlux M ν deriv u).of_le
        (by simp)) (periodic_stabilizedSurrogateFlux M ν deriv u) κ,
      hflux_eq,
      show (fun z : ℝ ↦ Complex.ofReal (-(1 / 2 : ℝ) *
          lowPassFilterReal M (fun s ↦ (u s) ^ 2) z + ν * deriv u z)) =
        fun z : ℝ ↦ (-(1 / 2 : ℂ) * (lowPassFilterReal M (fun s ↦ (u s) ^ 2) z : ℂ)) +
          (ν : ℂ) * ((deriv u z : ℝ) : ℂ) from funext fun z ↦ by push_cast; ring,
      periodicFourierCoeff_add hint1 hint2, periodicFourierCoeff_const_mul,
      periodicFourierCoeff_const_mul, periodicFourierCoeff_lowPassFilterReal,
      ite_eq_left_iff.mpr fun h ↦ absurd hκ_abs h, hsq_coeff]
  have hθ_trunc : (fun m : ℤ ↦ if |m| ≤ (M : ℤ) then θ m else 0) = θ := by
    ext m; by_cases hm : |m| ≤ (M : ℤ)
    · simp [hm]
    · dsimp only [θ]; rw [ite_eq_right hm, burgersFullComplex_zero_right_of_gt xhat (not_le.mp hm)]
  have hφ_eq : burgersFullPhi (M := M) (N := N) (xhat, 0) =
      burgersFullPhi (M := M) (N := M) (xhat, 0) := funext fun p ↦ by
    by_cases hp : |p| ≤ (M : ℤ)
    · have hnat : p.natAbs ≤ M := by have := Int.natCast_natAbs p; omega
      have hnatN : p.natAbs ≤ N := hnat.trans hMN
      by_cases h0 : p.natAbs = 0 <;> simp [burgersFullPhi_def, h0, hnat, hnatN]
    · rw [burgersFullPhi_zero_right_of_gt xhat (not_le.mp hp),
        burgersFullPhi_zero_right_of_gt xhat (not_le.mp hp)]
  have hψ_eq : burgersFullPsi (M := M) (N := N) (xhat, 0) =
      burgersFullPsi (M := M) (N := M) (xhat, 0) := funext fun p ↦ by
    by_cases hp : |p| ≤ (M : ℤ)
    · have hnat : p.natAbs ≤ M := by have := Int.natCast_natAbs p; omega
      have hnatN : p.natAbs ≤ N := hnat.trans hMN
      by_cases h0 : p.natAbs = 0 <;> simp [burgersFullPsi_def, h0, hnat, hnatN]
    · rw [burgersFullPsi_zero_right_of_gt xhat (not_le.mp hp),
        burgersFullPsi_zero_right_of_gt xhat (not_le.mp hp)]
  rw [← hdiv_lhs]
  change periodicFourierCoeff (fun z ↦ (burgersDivergenceRhs ν (fun y ↦
    (∑ j ∈ Finset.Icc (-(M : ℤ)) M, θ j * Complex.exp (Complex.I * (j : ℂ) * y)).re) z : ℂ)) κ = _
  rw [periodicFourierCoeff_burgersDivergenceRhs_trig hu_conj M ν κ, hθ_trunc]
  dsimp only [θ]
  rw [burgersFourierRhs_burgersFullComplex_eq (M := M) (N := M) ν (xhat, 0) κ,
    markovField_burgersTruncField_phi hMN ν xhat k,
    markovField_burgersTruncField_psi hMN ν xhat k, hφ_eq, hψ_eq]

end MarkovianAndGalerkin

end Papers.arxiv_2506_19274
end
