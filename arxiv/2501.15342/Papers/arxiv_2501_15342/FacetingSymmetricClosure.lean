module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinh Nguyen, Keith Promislow, Brian Wetton,
   "Quasisteady patterns in interfaces: Folding and Faceting", arXiv:2501.15342v1,
   https://arxiv.org/abs/2501.15342v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15342.FacetingSplicing

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases

/-!
# $N$-Fold Symmetric $2N$-Front Closed Quasi-Equilibria

Explicit $N$-fold symmetric front positions, $1/N$-periodicity of the spliced curvature profile,
exact sector turning-angle integration, rotational closure of $\mathcal{C}(\psi_N, g_0) = (0, 0)$ in
`AdmissibleClosedPair` for all $N \ge 2$, and the combined $2N$-front Allen–Cahn quasi-equilibrium
theorem for all $N \ge 3$ in Section 4.1 of `arXiv:2501.15342v1` (*Quasisteady patterns in
interfaces: Folding and Faceting* by Vinh Nguyen, Keith Promislow, and Brian Wetton), formalized
under standard Lean axioms.

## Main declarations

- `symmetricFrontPos`: $N$-fold symmetric up/down front positions $p_{2m} = (m + 1/4)/N$ and
  $p_{2m+1} = (m + 3/4)/N$.
- `symmetricFrontPos_nonoverlap`: non-overlap and boundary-margin bounds for `symmetricFrontPos`
  whenever $4\alpha\ell < 1/(2N)$.
- `periodic_periodicSplicedFrontCurv_symmetric`: $1/N$-periodicity of `periodicSplicedFrontCurv` at
  `symmetricFrontPos`.
- `integral_periodicSplicedFrontCurv_sector`, `surfaceIntegral_periodicSplicedFrontCurv_symmetric`:
  exact sector curvature integral $\kappa_* / (2N)$ and total turning angle $g_0 \kappa_* / 2$.
- `admissibleClosedPair_periodicSplicedFrontCurv_symmetric`: exact membership
  $(\psi_N^{\mathrm{per}}, 4\pi / \kappa_*) \in \mathcal{A}$ (`AdmissibleClosedPair`) for every
  $N \ge 2$ and $\kappa_* > 0$.
- `allenCahn_symmetric_quasiEquilibrium`: combined $2N$-front Allen–Cahn quasi-equilibrium theorem
  for all $N \ge 3$, establishing exact closure $U_N \in \mathcal{A}$, $N$ upper and $N$ lower
  plateaus, outside-collar vanishing of $\nabla_{\mathrm{I}} \mathcal{E}_{\mathrm{Fc}}$ and
  $\mathbb{V}^n_{\mathrm{Fc}}$, and global $O(e^{-\nu / \alpha})$ residual bounds.

## Source correspondence

Section 4.1 (`IA.tex:825, 838-852` and Figure 3):
- `symmetricFrontPos`, `symmetricFrontPos_nonoverlap`,
  `periodic_periodicSplicedFrontCurv_symmetric`: `IA.tex:825, 838-841`.
- `integral_periodicSplicedFrontCurv_sector`,
  `admissibleClosedPair_periodicSplicedFrontCurv_symmetric`: `IA.tex:825, 843-848`
  (`\eqref{e:C1}`–`\eqref{e:C2}`).
- `allenCahn_symmetric_quasiEquilibrium`: `IA.tex:847-852`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open Function MeasureTheory Set TauCeti.CircleSobolev
open scoped ContDiff

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. $N$-fold symmetric front positions and $1/N$-periodicity -/

/-- $N$-fold symmetric front positions $p_{2m} = (m + 1/4)/N$ and $p_{2m+1} = (m + 3/4)/N$ for
$i \in \mathrm{Fin}(2N)$. -/
noncomputable def symmetricFrontPos (N : ℕ) (i : Fin (2 * N)) : ℝ :=
  ((i.1 / 2 : ℕ) : ℝ) / (N : ℝ) +
    if i.1 % 2 = 0 then (1 : ℝ) / (4 * (N : ℝ)) else (3 : ℝ) / (4 * (N : ℝ))

lemma symmetricFrontPos_def (N : ℕ) (i : Fin (2 * N)) :
    symmetricFrontPos N i = ((i.1 / 2 : ℕ) : ℝ) / (N : ℝ) +
      if i.1 % 2 = 0 then (1 : ℝ) / (4 * (N : ℝ)) else (3 : ℝ) / (4 * (N : ℝ)) := rfl

lemma symmetricFrontPos_eq_linear {N : ℕ} (hN : 0 < N) (i : Fin (2 * N)) :
    symmetricFrontPos N i = (2 * (i.1 : ℝ) + 1) / (4 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [symmetricFrontPos_def]; split_ifs with h
  · have hdiv : 2 * (i.1 / 2) = i.1 := by omega
    have hdivR : (2 : ℝ) * ((i.1 / 2 : ℕ) : ℝ) = (i.1 : ℝ) := by exact_mod_cast hdiv
    field_simp [hN0]; linarith
  · have hdiv : 2 * (i.1 / 2) + 1 = i.1 := by omega
    have hdivR : (2 : ℝ) * ((i.1 / 2 : ℕ) : ℝ) + 1 = (i.1 : ℝ) := by exact_mod_cast hdiv
    field_simp [hN0]; linarith

@[simp] lemma symmetricFrontPos_upFrontIdx {N : ℕ} (m : Fin N) :
    symmetricFrontPos N (upFrontIdx m) = (m.1 : ℝ) / (N : ℝ) + 1 / (4 * (N : ℝ)) := by
  simp only [symmetricFrontPos_def, val_upFrontIdx, show 2 * m.1 % 2 = 0 by omega, ↓reduceIte,
    show 2 * m.1 / 2 = m.1 by omega]

@[simp] lemma symmetricFrontPos_downFrontIdx {N : ℕ} (m : Fin N) :
    symmetricFrontPos N (downFrontIdx m) = (m.1 : ℝ) / (N : ℝ) + 3 / (4 * (N : ℝ)) := by
  rw [symmetricFrontPos_def, val_downFrontIdx,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show (2 * m.1 + 1) / 2 = m.1 by omega]

/-- Non-overlap of `symmetricFrontPos`: whenever $N \ge 1$ and $4\alpha\ell < 1/(2N)$, all $2N$
symmetric front positions lie strictly inside $(2\alpha\ell, 1 - 2\alpha\ell)$ and are pairwise
separated by more than $4\alpha\ell$. -/
theorem symmetricFrontPos_nonoverlap {N : ℕ} {α ℓ : ℝ} (hN : 0 < N)
    (hsep : 4 * α * ℓ < 1 / (2 * (N : ℝ))) :
    (∀ i, 2 * α * ℓ < symmetricFrontPos N i) ∧
    (∀ i, symmetricFrontPos N i < 1 - 2 * α * ℓ) ∧
    (∀ i j, i < j → symmetricFrontPos N i + 4 * α * ℓ < symmetricFrontPos N j) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h4N : (0 : ℝ) < 4 * N := by positivity
  have h2αℓ : 2 * α * ℓ < 1 / (4 * (N : ℝ)) := by
    have hhalf : (1 : ℝ) / (2 * N) / 2 = 1 / (4 * N) := by field_simp [hNR.ne']; ring
    linarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [symmetricFrontPos_eq_linear hN i]
    have hge : 1 / (4 * (N : ℝ)) ≤ (2 * (i.1 : ℝ) + 1) / (4 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i.1]) h4N.le
    linarith
  · rw [symmetricFrontPos_eq_linear hN i]
    have hi : (i.1 : ℝ) ≤ 2 * (N : ℝ) - 1 := by
      have h1 : i.1 + 1 ≤ 2 * N := i.2
      have h1R : (i.1 : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast h1
      linarith
    have hle : (2 * (i.1 : ℝ) + 1) / (4 * (N : ℝ)) ≤ 1 - 1 / (4 * (N : ℝ)) := by
      rw [show 1 - 1 / (4 * (N : ℝ)) = (4 * (N : ℝ) - 1) / (4 * (N : ℝ)) by
        field_simp [hNR.ne']]
      exact div_le_div_of_nonneg_right (by linarith) h4N.le
    linarith
  · rw [symmetricFrontPos_eq_linear hN i, symmetricFrontPos_eq_linear hN j]
    have hijR : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by
      have h1 : i.1 + 1 ≤ j.1 := hij
      exact_mod_cast h1
    have hdiff : 1 / (2 * (N : ℝ)) ≤
        (2 * (j.1 : ℝ) + 1) / (4 * (N : ℝ)) - (2 * (i.1 : ℝ) + 1) / (4 * (N : ℝ)) := by
      rw [← sub_div, show (1 : ℝ) / (2 * N) = 2 / (4 * N) by field_simp [hNR.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) h4N.le
    linarith

private noncomputable def sectorFrontPair (N : ℕ) (ψtilde : ℝ → ℝ) (y : ℝ) : ℝ :=
  ψtilde (y - 1 / (4 * (N : ℝ))) - ψtilde (y - 3 / (4 * (N : ℝ)))

private lemma splicedFrontCurv_sector_shift {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    (hN : 0 < N) (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde)
    (hsep : 4 * α * ℓ < 1 / (2 * (N : ℝ))) (m : Fin N) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / (N : ℝ)) :
    splicedFrontCurv N (symmetricFrontPos N) ψtilde ((m.1 : ℝ) / (N : ℝ) + y) =
      sectorFrontPair N ψtilde y := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2αℓ : 2 * α * ℓ < 1 / (4 * (N : ℝ)) := by
    have hhalf : (1 : ℝ) / (2 * N) / 2 = 1 / (4 * N) := by field_simp [hNR.ne']; ring
    linarith
  rw [splicedFrontCurv_eq_sum_pairs, Finset.sum_eq_single m]
  · simp only [symmetricFrontPos_upFrontIdx, symmetricFrontPos_downFrontIdx, sectorFrontPair]
    congr 1 <;> congr 1 <;> ring
  · intro k _ hkm
    simp only [symmetricFrontPos_upFrontIdx, symmetricFrontPos_downFrontIdx]
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have hk1 : (k.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by
        have h : k.1 + 1 ≤ m.1 := hlt; exact_mod_cast h
      have hd_le : (k.1 : ℝ) / (N : ℝ) + 3 / (4 * (N : ℝ)) + 2 * α * ℓ ≤
          (m.1 : ℝ) / (N : ℝ) + y := by
        have hstep : (k.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) ≤ (m.1 : ℝ) / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hk1 hNR.le
        have hq : 3 / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) = 1 / (N : ℝ) := by
          field_simp [hNR.ne']; ring
        linarith
      have hu_le : (k.1 : ℝ) / (N : ℝ) + 1 / (4 * (N : ℝ)) + 2 * α * ℓ ≤
          (m.1 : ℝ) / (N : ℝ) + y := by
        have h13 : (1 : ℝ) / (4 * N) ≤ 3 / (4 * N) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      rw [hprof.eq_const_right _ (by linarith), hprof.eq_const_right _ (by linarith), sub_self]
    · have hm1 : (m.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by
        have h : m.1 + 1 ≤ k.1 := hgt; exact_mod_cast h
      have hu_ge : (m.1 : ℝ) / (N : ℝ) + y ≤
          (k.1 : ℝ) / (N : ℝ) + 1 / (4 * (N : ℝ)) - 2 * α * ℓ := by
        have hstep : (m.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) ≤ (k.1 : ℝ) / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hm1 hNR.le
        linarith [div_pos zero_lt_one (show (0 : ℝ) < 4 * N by positivity)]
      have hd_ge : (m.1 : ℝ) / (N : ℝ) + y ≤
          (k.1 : ℝ) / (N : ℝ) + 3 / (4 * (N : ℝ)) - 2 * α * ℓ := by
        have h13 : (1 : ℝ) / (4 * N) ≤ 3 / (4 * N) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      rw [hprof.eq_zero_left _ (by linarith), hprof.eq_zero_left _ (by linarith), sub_self]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma periodicSplicedFrontCurv_eq_sectorFrontPair_fract {N : ℕ} {α ℓ κs : ℝ}
    {ψh ψtilde : ℝ → ℝ} (hN : 0 < N) (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde)
    (hαℓ : 0 ≤ α * ℓ) (hsep : 4 * α * ℓ < 1 / (2 * (N : ℝ))) (x : ℝ) :
    periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde x =
      sectorFrontPair N ψtilde (Int.fract ((N : ℝ) * x) / (N : ℝ)) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  obtain ⟨hp_lo, hp_hi, hp_sep⟩ := symmetricFrontPos_nonoverlap hN hsep
  obtain ⟨hper1, -, hIcc⟩ := periodicSplicedFrontCurv_smooth_periodic hprof hαℓ hp_lo hp_hi hp_sep
  let q : ℤ := ⌊(N : ℝ) * x⌋
  let y : ℝ := Int.fract ((N : ℝ) * x) / (N : ℝ)
  have hy0 : 0 ≤ y := div_nonneg (Int.fract_nonneg _) hNR.le
  have hy1 : y ≤ 1 / (N : ℝ) :=
    div_le_div_of_nonneg_right (Int.fract_lt_one _).le hNR.le
  have hr0 : 0 ≤ q % (N : ℤ) := Int.emod_nonneg q hNZ.ne'
  have hrlt : q % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos q hNZ
  let m : Fin N := ⟨(q % (N : ℤ)).toNat, by omega⟩
  have hmZ : ((m.1 : ℕ) : ℤ) = q % (N : ℤ) := Int.toNat_of_nonneg hr0
  have hmR : (m.1 : ℝ) = ((q % (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmZ
  have hq_div : (q : ℝ) = (N : ℝ) * ((q / (N : ℤ) : ℤ) : ℝ) + (m.1 : ℝ) := by
    have hz : (N : ℤ) * (q / (N : ℤ)) + q % (N : ℤ) = q := Int.mul_ediv_add_emod q N
    have hzR : ((N : ℤ) : ℝ) * ((q / (N : ℤ) : ℤ) : ℝ) + ((q % (N : ℤ) : ℤ) : ℝ) = (q : ℝ) := by
      exact_mod_cast hz
    rw [hmR]; simpa using hzR.symm
  have hx_decomp : x = ((m.1 : ℝ) / (N : ℝ) + y) + ((q / (N : ℤ) : ℤ) : ℝ) := by
    calc x = ((N : ℝ) * x) / (N : ℝ) := by field_simp [hNR.ne']
      _ = ((q : ℝ) + Int.fract ((N : ℝ) * x)) / (N : ℝ) := by
          rw [Int.floor_add_fract ((N : ℝ) * x)]
      _ = ((m.1 : ℝ) / (N : ℝ) + y) + ((q / (N : ℤ) : ℤ) : ℝ) := by
          rw [hq_div]; dsimp [y]; field_simp [hNR.ne']; ring
  have hm_Icc : (m.1 : ℝ) / (N : ℝ) + y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hm1 : (m.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast m.2
    have hstep : (m.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hNR]; exact hm1
    linarith
  have hper_int : periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde
      (((m.1 : ℝ) / (N : ℝ) + y) + ((q / (N : ℤ) : ℤ) : ℝ)) =
      periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde ((m.1 : ℝ) / (N : ℝ) + y) := by
    simpa using hper1.int_mul (q / (N : ℤ)) ((m.1 : ℝ) / (N : ℝ) + y)
  conv_lhs =>
    rw [hx_decomp, hper_int, hIcc _ hm_Icc,
      splicedFrontCurv_sector_shift hN hprof hsep m hy0 hy1]

/-- $1/N$-periodicity of `periodicSplicedFrontCurv` at `symmetricFrontPos`. -/
theorem periodic_periodicSplicedFrontCurv_symmetric {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    (hN : 0 < N) (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hsep : 4 * α * ℓ < 1 / (2 * (N : ℝ))) :
    Periodic (periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde) (1 / (N : ℝ)) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro x
  rw [periodicSplicedFrontCurv_eq_sectorFrontPair_fract hN hprof hαℓ hsep (x + 1 / (N : ℝ)),
    periodicSplicedFrontCurv_eq_sectorFrontPair_fract hN hprof hαℓ hsep x,
    show (N : ℝ) * (x + 1 / (N : ℝ)) = (N : ℝ) * x + 1 by field_simp [hNR.ne'],
    Int.fract_add_one]

/-! ### 2. Exact sector turning angle and closure in `AdmissibleClosedPair` -/

/-- Exact sector integral: over $[0, 1/N]$, any `ModifiedFrontProfile` spliced at
`symmetricFrontPos` integrates to $\kappa_* / (2N)$. -/
theorem integral_periodicSplicedFrontCurv_sector {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    (hN : 0 < N) (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hsep : 4 * α * ℓ < 1 / (2 * (N : ℝ))) :
    (∫ s in (0 : ℝ)..(1 / (N : ℝ)),
      periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde s) = κs / (2 * (N : ℝ)) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2αℓ : 2 * α * ℓ < 1 / (4 * (N : ℝ)) := by
    have hhalf : (1 : ℝ) / (2 * N) / 2 = 1 / (4 * N) := by field_simp [hNR.ne']; ring
    linarith
  obtain ⟨hp_lo, hp_hi, hp_sep⟩ := symmetricFrontPos_nonoverlap hN hsep
  obtain ⟨-, -, hIcc⟩ := periodicSplicedFrontCurv_smooth_periodic hprof hαℓ hp_lo hp_hi hp_sep
  have hN1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hNR.le
  have hcongr : EqOn (periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde)
      (sectorFrontPair N ψtilde) (Set.uIcc 0 (1 / (N : ℝ))) := by
    rw [Set.uIcc_of_le (by positivity)]
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hN1⟩
    simpa using (hIcc s hs1).trans
      (by simpa using splicedFrontCurv_sector_shift hN hprof hsep ⟨0, hN⟩ hs.1 hs.2)
  have hcont : Continuous ψtilde := hprof.smooth.continuous
  have hi_shift (c : ℝ) (hc_lo : c < 1 / (N : ℝ) - 2 * α * ℓ) (hc_hi : 2 * α * ℓ < c) :
      (∫ s in (0 : ℝ)..(1 / (N : ℝ)), ψtilde (s - c)) =
        (∫ u in (-2 * α * ℓ)..(2 * α * ℓ), ψtilde u) +
          (1 / (N : ℝ) - c - 2 * α * ℓ) * κs := by
    rw [intervalIntegral.integral_comp_sub_right ψtilde c, zero_sub]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-c) (-2 * α * ℓ))
      (hcont.intervalIntegrable (μ := volume) (-2 * α * ℓ) (2 * α * ℓ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-c) (2 * α * ℓ))
      (hcont.intervalIntegrable (μ := volume) (2 * α * ℓ) (1 / (N : ℝ) - c))
    have hz : (∫ u in (-c)..(-2 * α * ℓ), ψtilde u) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact hprof.eq_zero_left u (by linarith [hu.2])
    have hκ : (∫ u in (2 * α * ℓ)..(1 / (N : ℝ) - c), ψtilde u) =
        (1 / (N : ℝ) - c - 2 * α * ℓ) * κs := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ κs) fun u hu ↦ ?_,
        intervalIntegral.integral_const, smul_eq_mul]
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact hprof.eq_const_right u hu.1
    linarith
  rw [intervalIntegral.integral_congr hcongr]
  dsimp only [sectorFrontPair]
  have hi1 : IntervalIntegrable (fun s ↦ ψtilde (s - 1 / (4 * (N : ℝ)))) volume 0 (1 / (N : ℝ)) :=
    (hcont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 (1 / (N : ℝ))
  have hi2 : IntervalIntegrable (fun s ↦ ψtilde (s - 3 / (4 * (N : ℝ)))) volume 0 (1 / (N : ℝ)) :=
    (hcont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 (1 / (N : ℝ))
  have h13 : (1 : ℝ) / (4 * N) ≤ 3 / (4 * N) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [intervalIntegral.integral_sub hi1 hi2,
    hi_shift (1 / (4 * (N : ℝ)))
      (by have : (1 : ℝ) / N - 1 / (4 * N) = 3 / (4 * N) := by field_simp [hNR.ne']; ring
          linarith) h2αℓ,
    hi_shift (3 / (4 * (N : ℝ)))
      (by have : (1 : ℝ) / N - 3 / (4 * N) = 1 / (4 * N) := by field_simp [hNR.ne']; ring
          linarith) (by linarith)]
  field_simp [hNR.ne']; ring

/-- Total curvature integral `surfaceIntegral` over $[0, 1]$ at constant speed $g_0$:
$\int_0^1 \psi_N^{\mathrm{per}}(s) g_0\,\mathrm{d}s = g_0 \kappa_* / 2$. -/
theorem surfaceIntegral_periodicSplicedFrontCurv_symmetric {N : ℕ} {α ℓ κs g₀ : ℝ}
    {ψh ψtilde : ℝ → ℝ} (hN : 0 < N) (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde)
    (hαℓ : 0 ≤ α * ℓ) (hsep : 4 * α * ℓ < 1 / (2 * (N : ℝ))) :
    surfaceIntegral (fun _ ↦ g₀) (periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde) =
      g₀ * κs / 2 := by
  let ψper := periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hp_lo, hp_hi, hp_sep⟩ := symmetricFrontPos_nonoverlap hN hsep
  obtain ⟨-, hcd, -⟩ := periodicSplicedFrontCurv_smooth_periodic hprof hαℓ hp_lo hp_hi hp_sep
  have hperN := periodic_periodicSplicedFrontCurv_symmetric hN hprof hαℓ hsep
  have hsec := integral_periodicSplicedFrontCurv_sector hN hprof hαℓ hsep
  have hm_int (m : ℕ) :
      (∫ s in (0 : ℝ)..((m : ℝ) * (1 / (N : ℝ))), ψper s) =
        (m : ℝ) * (κs / (2 * (N : ℝ))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcd.continuous.intervalIntegrable (μ := volume) 0 ((m : ℝ) * (1 / (N : ℝ))))
        (hcd.continuous.intervalIntegrable (μ := volume) ((m : ℝ) * (1 / (N : ℝ)))
          (((m + 1 : ℕ) : ℝ) * (1 / (N : ℝ))))
      have hshift : (∫ s in ((m : ℝ) * (1 / (N : ℝ)))..(((m + 1 : ℕ) : ℝ) * (1 / (N : ℝ))),
          ψper s) = ∫ s in (0 : ℝ)..(1 / (N : ℝ)), ψper s := by
        rw [show ((m + 1 : ℕ) : ℝ) * (1 / (N : ℝ)) =
          (m : ℝ) * (1 / (N : ℝ)) + 1 / (N : ℝ) by push_cast; ring]
        simpa [ψper, zero_add] using hperN.intervalIntegral_add_eq ((m : ℝ) * (1 / (N : ℝ))) 0
      rw [← hsplit, ih, hshift]; dsimp only [ψper]; rw [hsec]; push_cast; ring
  have h1 : (∫ s in (0 : ℝ)..1, periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde s) =
      κs / 2 := by
    have hN_int := hm_int N
    rw [show (N : ℝ) * (1 / (N : ℝ)) = 1 by field_simp [hNR.ne']] at hN_int
    rw [hN_int]; field_simp [hNR.ne']
  rw [surfaceIntegral_def]
  simp only [smul_eq_mul, intervalIntegral.integral_const_mul, h1]; ring

private lemma memCircleSobolevPos_one_of_cd1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : Periodic f 1) : MemCircleSobolevPos 1 f := by
  have hd_per : Periodic (deriv f) 1 := fun s ↦ by rw [← deriv_comp_add_const f 1 s, funext hp]
  have hpC : Periodic (fun x ↦ (f x : ℂ)) 1 := fun x ↦ congrArg _ (hp x)
  have hdpC : Periodic (fun x ↦ ((deriv f x : ℝ) : ℂ)) 1 := fun x ↦ congrArg _ (hd_per x)
  obtain ⟨u, hu, -⟩ := exists_toContinuousMap_eq_and_derivative_eq (1 : ℝ)
    ⟨hpC.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hf.continuous)⟩
    ⟨hdpC.lift, continuous_coinduced_dom.mpr
      (Complex.continuous_ofReal.comp (hf.continuous_deriv le_rfl))⟩ fun x ↦ by
      change HasDerivAt (fun y : ℝ ↦ hpC.lift y) (hdpC.lift x) x
      simp_rw [hpC.lift_coe, hdpC.lift_coe]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hf.differentiable one_ne_zero x).hasDerivAt
  exact ⟨by norm_num, u, fun x ↦ (DFunLike.congr_fun hu (x : UnitAddCircle)).trans (hpC.lift_coe x)⟩

/-- Exact closure in `AdmissibleClosedPair` for all $N \ge 2$ at speed $g_0 = 4\pi / \kappa_*$:
$(\psi_N^{\mathrm{per}}, 4\pi / \kappa_*) \in \mathcal{A}$. -/
theorem admissibleClosedPair_periodicSplicedFrontCurv_symmetric {N : ℕ} {α ℓ κs : ℝ}
    {ψh ψtilde : ℝ → ℝ} (hN2 : 2 ≤ N) (hκs : 0 < κs)
    (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hsep : 4 * α * ℓ < 1 / (2 * (N : ℝ))) :
    AdmissibleClosedPair (periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde)
      (fun _ ↦ 4 * Real.pi / κs) := by
  have hN : 0 < N := by omega
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ψper := periodicSplicedFrontCurv N (symmetricFrontPos N) ψtilde
  let g₀ := 4 * Real.pi / κs
  let g : ℝ → ℝ := fun _ ↦ g₀
  have hg₀ : 0 < g₀ := div_pos (mul_pos (by norm_num) Real.pi_pos) hκs
  obtain ⟨hp_lo, hp_hi, hp_sep⟩ := symmetricFrontPos_nonoverlap hN hsep
  obtain ⟨hper1, hcd, -⟩ := periodicSplicedFrontCurv_smooth_periodic hprof hαℓ hp_lo hp_hi hp_sep
  have hsob_ψ : MemCircleSobolevPos 2 ψper := by
    have hcd2 : ContDiff ℝ (1 + 1) ψper := hcd.of_le (by simp)
    have hd_per : Periodic (deriv ψper) 1 := fun s ↦ by
      rw [← deriv_comp_add_const ψper 1 s, funext hper1]
    have hstep := (memCircleSobolevPos_add_one_iff (s := 1) (by norm_num)).mpr
      ⟨hcd.differentiable (by simp),
       memCircleSobolevPos_one_of_cd1 (hcd.of_le (by simp)) hper1,
       memCircleSobolevPos_one_of_cd1 hcd2.deriv' hd_per⟩
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hstep
  have hsob_g : MemCircleSobolevPos 2 g := MemCircleSobolevPos.const (by norm_num) g₀
  have h2pi : surfaceIntegral g ψper = 2 * Real.pi := by
    dsimp only [ψper, g]
    rw [surfaceIntegral_periodicSplicedFrontCurv_symmetric hN hprof hαℓ hsep]
    dsimp [g₀]; field_simp [hκs.ne']; ring
  refine ⟨hsob_ψ, hsob_g, fun _ ↦ hg₀, (closureConstraint_eq_zero_iff ψper g).mpr ⟨?_, h2pi⟩⟩
  let θ := reconstructedAngle ψper g
  have hθ_cont : Continuous θ :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_reconstructedAngle hcd.continuous continuous_const s).continuousAt
  have hperN := periodic_periodicSplicedFrontCurv_symmetric hN hprof hαℓ hsep
  have hθ_shift (s : ℝ) : θ (s + 1 / (N : ℝ)) = θ s + 2 * Real.pi / (N : ℝ) := by
    have hper_prod : Periodic (fun u ↦ ψper u * g₀) (1 / (N : ℝ)) := fun u ↦ by
      dsimp only [ψper]; rw [hperN u]
    have hadd := hper_prod.intervalIntegral_add_eq_add 0 s
      fun a b ↦ (hcd.continuous.mul continuous_const).intervalIntegrable a b
    have hsec0 : (∫ u in (0 : ℝ)..(1 / (N : ℝ)), ψper u * g₀) = 2 * Real.pi / (N : ℝ) := by
      simp_rw [mul_comm (ψper _) g₀, intervalIntegral.integral_const_mul]
      dsimp only [ψper]
      rw [integral_periodicSplicedFrontCurv_sector hN hprof hαℓ hsep]
      dsimp [g₀]; field_simp [hκs.ne', hNR.ne']; ring
    simpa only [θ, reconstructedAngle_def, g, zero_add, hsec0] using hadd
  have hτ_per : Periodic (fun s ↦ angleTangent (θ s)) 1 :=
    periodic_angleTangent_reconstructedAngle hcd.continuous continuous_const hper1
      (fun _ ↦ rfl) h2pi
  let I₀ : ℝ := ∫ s in (0 : ℝ)..1, Real.cos (θ s)
  let I₁ : ℝ := ∫ s in (0 : ℝ)..1, Real.sin (θ s)
  let φ : ℝ := 2 * Real.pi / (N : ℝ)
  have hcos_per : Periodic (fun s ↦ Real.cos (θ s)) 1 := fun s ↦ by
    simpa [angleTangent_apply_zero] using congrArg (fun v : E2 ↦ v 0) (hτ_per s)
  have hsin_per : Periodic (fun s ↦ Real.sin (θ s)) 1 := fun s ↦ by
    simpa [angleTangent_apply_one] using congrArg (fun v : E2 ↦ v 1) (hτ_per s)
  have hI₀_rot : I₀ = Real.cos φ * I₀ - Real.sin φ * I₁ := by
    have h1 : (∫ s in (0 + 1 / (N : ℝ))..(1 + 1 / (N : ℝ)), Real.cos (θ s)) = I₀ := by
      rw [zero_add, add_comm 1 (1 / (N : ℝ))]
      simpa only [zero_add] using hcos_per.intervalIntegral_add_eq (1 / (N : ℝ)) 0
    rw [← intervalIntegral.integral_comp_add_right (fun u ↦ Real.cos (θ u)) (1 / (N : ℝ))] at h1
    have h2 : (∫ s in (0 : ℝ)..1, Real.cos (θ (s + 1 / (N : ℝ)))) =
        Real.cos φ * I₀ - Real.sin φ * I₁ := by
      simp_rw [hθ_shift, show (2 * Real.pi / (N : ℝ)) = φ from rfl, Real.cos_add,
        mul_comm (Real.cos (θ _)) (Real.cos φ), mul_comm (Real.sin (θ _)) (Real.sin φ)]
      rw [intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact h1.symm.trans h2
  have hI₁_rot : I₁ = Real.sin φ * I₀ + Real.cos φ * I₁ := by
    have h1 : (∫ s in (0 + 1 / (N : ℝ))..(1 + 1 / (N : ℝ)), Real.sin (θ s)) = I₁ := by
      rw [zero_add, add_comm 1 (1 / (N : ℝ))]
      simpa only [zero_add] using hsin_per.intervalIntegral_add_eq (1 / (N : ℝ)) 0
    rw [← intervalIntegral.integral_comp_add_right (fun u ↦ Real.sin (θ u)) (1 / (N : ℝ))] at h1
    have h2 : (∫ s in (0 : ℝ)..1, Real.sin (θ (s + 1 / (N : ℝ)))) =
        Real.sin φ * I₀ + Real.cos φ * I₁ := by
      simp_rw [hθ_shift, show (2 * Real.pi / (N : ℝ)) = φ from rfl, Real.sin_add,
        mul_comm (Real.sin (θ _)) (Real.cos φ), mul_comm (Real.cos (θ _)) (Real.sin φ), add_comm]
      rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact h1.symm.trans h2
  have hdet_pos : 0 < (Real.cos φ - 1) ^ 2 + Real.sin φ ^ 2 := by
    have hhalf_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNR
    have hhalf_lt : Real.pi / (N : ℝ) < Real.pi := by
      have h2le : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hle : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two h2le
      linarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
    have hφ2 : φ = 2 * (Real.pi / (N : ℝ)) := by dsimp [φ]; ring
    have hid : (Real.cos φ - 1) ^ 2 + Real.sin φ ^ 2 = 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq φ
      have hc2 : Real.cos φ = 1 - 2 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
        rw [hφ2, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (Real.pi / (N : ℝ))]
      nlinarith
    rw [hid]; positivity
  have hI₀_zero : I₀ = 0 := by
    have h0 : ((Real.cos φ - 1) ^ 2 + Real.sin φ ^ 2) * I₀ = 0 := by
      linear_combination (Real.cos φ - 1) * hI₀_rot.symm + Real.sin φ * hI₁_rot.symm
    exact (mul_eq_zero.mp h0).resolve_left hdet_pos.ne'
  have hI₁_zero : I₁ = 0 := by
    have h0 : ((Real.cos φ - 1) ^ 2 + Real.sin φ ^ 2) * I₁ = 0 := by
      linear_combination -Real.sin φ * hI₀_rot.symm + (Real.cos φ - 1) * hI₁_rot.symm
    exact (mul_eq_zero.mp h0).resolve_left hdet_pos.ne'
  refine PiLp.ext fun j ↦ ?_
  have hproj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) j).intervalIntegral_comp_comm
    (((contDiff_angleTangent (n := 0)).continuous.comp hθ_cont).const_smul g₀
      |>.intervalIntegrable (μ := volume) 0 1)
  rw [surfaceIntegral_def, PiLp.zero_apply]
  have hj : ((∫ x in (0 : ℝ)..1, g x • angleTangent (θ x)) j) =
      ∫ x in (0 : ℝ)..1, g₀ * angleTangent (θ x) j := by
    simpa [g, PiLp.smul_apply, smul_eq_mul] using hproj.symm
  dsimp only [ψper, g] at hj ⊢
  rw [hj, intervalIntegral.integral_const_mul]
  fin_cases j
  · simp only [Fin.zero_eta, angleTangent_apply_zero]
    exact (congrArg (g₀ * ·) hI₀_zero).trans (mul_zero g₀)
  · simp only [Fin.mk_one, angleTangent_apply_one]
    exact (congrArg (g₀ * ·) hI₁_zero).trans (mul_zero g₀)

/-- Combined $2N$-front Allen–Cahn quasi-equilibrium theorem for all $N \ge 3$: for fixed
$\kappa_* > 0$, $N \ge 3$, and physical collar width $0 < L_c < 1 / (8N)$, there exist $C \ge 0$
and $\nu > 0$ such that for all $0 < \alpha \le 1$, $\beta \in \mathbb{R}$, $\ell = L_c / \alpha$,
and tuned perimeter $L_* = 4\pi / \kappa_*$, the $N$-fold symmetric $2N$-front profile
$U_N = (\psi_N^{\mathrm{per}}, 4\pi / \kappa_*)$ belongs to $\mathcal{A}$ (`AdmissibleClosedPair`),
has $N$ upper plateaus at $\kappa_*$, vanishes identically in $\nabla_{\mathrm{I}}
\mathcal{E}_{\mathrm{Fc}}$ and $\mathbb{V}^n_{\mathrm{Fc}}$ outside the $4N$ periodic transition
collars, and satisfies global $O(e^{-\nu / \alpha})$ residual bounds across $\mathbb{S}$. -/
theorem allenCahn_symmetric_quasiEquilibrium {N : ℕ} {Lc κs : ℝ}
    (hN3 : 3 ≤ N) (hκs : 0 < κs) (hLc : 0 < Lc) (hLc_sep : 4 * Lc < 1 / (2 * (N : ℝ))) :
    let W := allenCahnDoubleWell κs
    let g₀ := 4 * Real.pi / κs
    let g : ℝ → ℝ := fun _ ↦ g₀
    let p := symmetricFrontPos N
    ∃ C ≥ 0, ∃ ν > 0, ∀ (α β : ℝ), 0 < α → α ≤ 1 →
      let ℓ := Lc / α
      let ψtilde := cutoffFrontProfile α ℓ κs (allenCahnHeteroclinic α g₀ κs)
      let ψper := periodicSplicedFrontCurv N p ψtilde
      AdmissibleClosedPair ψper g ∧
      Periodic ψper (1 / (N : ℝ)) ∧
      (∀ m : Fin N, p (upFrontIdx m) + 2 * α * ℓ < p (downFrontIdx m) - 2 * α * ℓ ∧
        ∀ s ∈ Icc (p (upFrontIdx m) + 2 * α * ℓ) (p (downFrontIdx m) - 2 * α * ℓ),
          ψper s = κs) ∧
      (∀ s ∉ periodicFrontTransitionCollars N α ℓ p,
        (facetingIntrinsicGrad α β g₀ W ψper g).1 s = 0 ∧
        (facetingIntrinsicGrad α β g₀ W ψper g).2 s = 0 ∧
        facetingNormalVelocity α β g₀ W ψper g s = 0) ∧
      (∀ s : ℝ,
        |(facetingIntrinsicGrad α β g₀ W ψper g).1 s| ≤ C * Real.exp (-(ν / α)) ∧
        |g₀ * (facetingIntrinsicGrad α β g₀ W ψper g).2 s| ≤ C * Real.exp (-(ν / α))) := by
  intro W g₀ g p
  have hg₀ : 0 < g₀ := div_pos (mul_pos (by norm_num) Real.pi_pos) hκs
  have hN : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨C, hC0, ν, hν, hexp⟩ :=
    facetingIntrinsicGrad_periodicSplicedFrontCurv_allenCahn_exp_bound hLc hg₀ hκs
  refine ⟨C, hC0, ν, hν, fun α β hα hα1 ↦ ?_⟩
  intro ℓ ψtilde ψper
  have hℓ : 0 < ℓ := div_pos hLc hα
  have hαℓ_eq : α * ℓ = Lc := mul_div_cancel₀ Lc hα.ne'
  have hαℓ : 0 < α * ℓ := hαℓ_eq ▸ hLc
  have hsep : 4 * α * ℓ < 1 / (2 * (N : ℝ)) := by rwa [mul_assoc, hαℓ_eq]
  obtain ⟨hp_lo, hp_hi, hp_sep⟩ := symmetricFrontPos_nonoverlap hN hsep
  obtain ⟨hW0, hWκ, hdW0, hdWκ, hW_symm, hode, hfint, hprof⟩ :=
    modifiedFrontProfile_allenCahn hα hℓ hg₀ hκs.le
  obtain ⟨-, -, hIcc⟩ := periodicSplicedFrontCurv_smooth_periodic hprof hαℓ.le hp_lo hp_hi hp_sep
  have hL : curveLength g = g₀ := by rw [curveLength_def]; simp [g]
  refine ⟨admissibleClosedPair_periodicSplicedFrontCurv_symmetric hN2 hκs hprof hαℓ.le hsep,
    periodic_periodicSplicedFrontCurv_symmetric hN hprof hαℓ.le hsep,
    fun m ↦ ?_,
    fun s hs ↦ facetingIntrinsicGrad_periodicSplicedFrontCurv_eq_zero_outside hprof hαℓ hg₀.ne'
      hp_lo hp_hi hp_sep (contDiff_allenCahnDoubleWell κs)
      (contDiff_allenCahnHeteroclinic α g₀ κs) hW0 hWκ hdW0 hdWκ hW_symm hL hode hfint hs,
    hexp α β g₀ N p hα hα1 hp_lo hp_hi hp_sep hL⟩
  obtain ⟨hplt_lt, hplt_eq⟩ := splicedFrontCurv_eq_const_on_upperPlateau hprof hαℓ.le hp_sep m
  refine ⟨hplt_lt, fun s hs ↦ ?_⟩
  have hs01 : s ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hp_lo (upFrontIdx m), hs.1], by linarith [hp_hi (downFrontIdx m), hs.2]⟩
  exact (hIcc s hs01).trans (hplt_eq s hs)

end Papers.arxiv_2501_15342
