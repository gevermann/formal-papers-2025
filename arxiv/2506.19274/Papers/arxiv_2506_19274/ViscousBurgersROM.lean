module
/- Source paper attribution (adapted work):
   Authors: Saad Qadeer, Panos Stinis, and Hui Wan.
   Title: "Stabilizing PDE--ML coupled systems", arXiv:2506.19274 (2025-10-23),
   https://arxiv.org/abs/2506.19274. Copyright (c) 2025 Saad Qadeer, Panos Stinis, Hui Wan.
   Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties per
   Section 5). Adapted into an AI-generated Lean 4 formalization; no author endorsement is
   implied. -/

public import Papers.arxiv_2506_19274.ViscousBurgersNoise

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Viscous Burgers Mori--Zwanzig ROM Assembly, Sign Counterexamples, and Section 4 Benchmark

Formalization of Section 4 (`\label{SecAltVB}`, lines 422--475) of Qadeer, Stinis, and Wan,
*"Stabilizing PDE--ML coupled systems"* (`arXiv:2506.19274`, `2025-10-23`), building on the
finite-mode truncation (`ViscousBurgersTrunc`) and physical-space noise (`ViscousBurgersNoise`):
1. **Viscous term sign discrepancy (`\eqref{VBf1term}`--`\eqref{VBf2term}`)**:
   `viscousBurgersFlippedSpatialOp`, `viscousBurgersFlippedSpatialOp_eq_neg`,
   `vb_f2_physical_sign_discrepancy_eq`, `vb_f2_sign_discrepancy_ne`,
   `vb_f1_physical_sign_discrepancy_eq`, and `vb_f1_sign_discrepancy_ne` ($M = 1, N = 2,
   \nu = 0.1, k = 1$).
2. **Coupled $2M$-mode viscous Burgers Mori--Zwanzig ROM (`\eqref{VBROMs}`)**:
   `IsViscousBurgersMoriZwanzigROMSolution`, `IsViscousBurgersMoriZwanzigROMSolutionOn`,
   `isViscousBurgersMoriZwanzigROMSolution_iff_splitMode`, and
   `isViscousBurgersMoriZwanzigROMSolutionOn_iff_splitMode`.
3. **Section 4 benchmark parameters & Erratum 2 instantiation (`\eqref{LiovH_j}`)**:
   `vbBenchM`, `vbBenchNrom`, `vbBenchNu`, `vbBenchSigma`, `vbBenchNq`,
   `vbBench_linear_basis_card`, `vbBench_cubic_basis_card`, `vbBench_quadrature_grid_card`, and
   `vbBench_liouvilleOp_extra_inv_sigma_ne` ($M = 3, N_{\mathrm{rom}} = 6, \nu = 0.1,
   \sigma_k = e^{-k}, N_q = 4$).

## Source correspondence

* `\label{VBROMs}` (lines 422--426): `IsViscousBurgersMoriZwanzigROMSolution`,
  `IsViscousBurgersMoriZwanzigROMSolutionOn`,
  `isViscousBurgersMoriZwanzigROMSolution_iff_splitMode`,
  `isViscousBurgersMoriZwanzigROMSolutionOn_iff_splitMode`.
* `\label{LiovH_j}` (line 436) & Section 4 benchmark (line 474): `vbBenchM`, `vbBenchNrom`,
  `vbBenchNu`, `vbBenchSigma`, `vbBenchNq`, `vbBench_linear_basis_card`,
  `vbBench_cubic_basis_card`, `vbBench_quadrature_grid_card`,
  `vbBench_liouvilleOp_extra_inv_sigma_ne`.
* `\label{VBf1term}`, `\label{VBf2term}` (lines 462, 467): `viscousBurgersFlippedSpatialOp`,
  `viscousBurgersFlippedSpatialOp_eq_neg`, `vb_f2_physical_sign_discrepancy_eq`,
  `vb_f2_sign_discrepancy_ne`, `vb_f1_physical_sign_discrepancy_eq`,
  `vb_f1_sign_discrepancy_ne`.

## Formalization Notes

* **Prefactor and argument notation in `\eqref{LiovH_j}` (`arXiv:2506.19274`, `2025-10-23`,
  Section 4, line 436)**: Instantiated on `burgersTruncField 3 N (1 / 10)` in
  `vbBench_liouvilleOp_extra_inv_sigma_ne`.
* **Sign of $\nu u_{zz}$ in `\eqref{VBf1term}` and `\eqref{VBf2term}` (`arXiv:2506.19274`,
  `2025-10-23`, Section 4, lines 462 and 467)**: `\eqref{VBf1term}`--`\eqref{VBf2term}` print
  `(-u u_z - \nu u_{zz})` instead of `-u u_z + \nu u_{zz}`; proved counterexamples
  `vb_f1_sign_discrepancy_ne` and `vb_f2_sign_discrepancy_ne` comparing
  `TauCeti.PDE.viscousBurgersSpatialOp` against `viscousBurgersFlippedSpatialOp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19274

/-! ### 1. Erratum 3: sign of $\nu u_{zz}$ in `\eqref{VBf1term}` and `\eqref{VBf2term}` -/

section ViscousTermSignDiscrepancy

/-- Flipped-viscosity Burgers spatial operator $-u(z) u_z(z) - \nu u_{zz}(z)$ printed inside
`\eqref{VBf1term}` and `\eqref{VBf2term}` (lines 462 and 467), which equals
`TauCeti.PDE.viscousBurgersSpatialOp (-ν)`. -/
noncomputable def viscousBurgersFlippedSpatialOp (ν : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  -u z * deriv u z - ν * deriv (deriv u) z
theorem viscousBurgersFlippedSpatialOp_def (ν : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    viscousBurgersFlippedSpatialOp ν u z = -u z * deriv u z - ν * deriv (deriv u) z := by rfl
theorem viscousBurgersFlippedSpatialOp_eq_neg (ν : ℝ) :
    viscousBurgersFlippedSpatialOp ν = TauCeti.PDE.viscousBurgersSpatialOp (-ν) := by
  ext u z; rw [viscousBurgersFlippedSpatialOp_def, TauCeti.PDE.viscousBurgersSpatialOp_apply]; ring

private lemma sum_five_Icc_two (f : ℤ → ℂ) :
    (∑ r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), f r) = f (-2) + f (-1) + f 0 + f 1 + f 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma vbPhysicalNoiseForcing_one_two_eq (ν : ℝ) (x : BurgersTruncState 1 2) :
    vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp ν)
        (burgersFullProfile x) 1 =
      -(Complex.I *
        (burgersFullComplex x (-2) *
            (-(Complex.I * 3 / 2) * (2 * burgersFullComplex x 1 * burgersFullComplex x 2)) +
          burgersFullComplex x (-1) *
            (-(Complex.I * 2 / 2) * (burgersFullComplex x 1 * burgersFullComplex x 1) -
              (ν : ℂ) * 4 * burgersFullComplex x 2) +
          burgersFullComplex x 2 *
            (-(Complex.I * (-1) / 2) * (2 * burgersFullComplex x (-2) * burgersFullComplex x 1) -
              (ν : ℂ) * 1 * burgersFullComplex x (-1)))) := by
  have h1 : (1 : ℤ) = ((0 : Fin 1).1 + 1 : ℤ) := rfl
  have hIcc : Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = {-2, -1, 0, 1, 2} := by decide
  have hfilter : ({-2, -1, 0, 1, 2} : Finset ℤ).filter
      (fun q ↦ ((1 : ℕ) : ℤ) < |q| ∨ ((1 : ℕ) : ℤ) < |((0 : Fin 1).1 + 1 : ℤ) - q|) =
      {-2, -1, 2} := by decide
  rw [h1, vbPhysicalNoiseForcing_viscousBurgersSpatialOp_eq_sum (by decide : 1 ≤ 2) ν x 0,
    hIcc, hfilter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [burgersFourierRhs_apply, sum_five_Icc_two, Fin.val_zero, CharP.cast_eq_zero, zero_add]
  norm_num
  have hgt_phi : ∀ {p : ℤ}, (2 : ℤ) < |p| → burgersFullPhi x p = 0 := burgersFullPhi_of_gt
  have hgt_psi : ∀ {p : ℤ}, (2 : ℤ) < |p| → burgersFullPsi x p = 0 := burgersFullPsi_of_gt
  simp only [hgt_phi (by decide : (2 : ℤ) < |3|), hgt_psi (by decide : (2 : ℤ) < |3|),
    hgt_phi (by decide : (2 : ℤ) < |-3|), hgt_psi (by decide : (2 : ℤ) < |-3|),
    hgt_phi (by decide : (2 : ℤ) < |4|), hgt_psi (by decide : (2 : ℤ) < |4|),
    hgt_phi (by decide : (2 : ℤ) < |5|), hgt_psi (by decide : (2 : ℤ) < |5|),
    Complex.ofReal_zero]
  norm_num [Complex.I_sq]; ring

private lemma burgersFullComplex_one_two (a b c d : ℝ) :
    let x : BurgersTruncState 1 2 :=
      (splitModeEquiv 1 (fun _ ↦ a, fun _ ↦ b), splitModeEquiv 1 (fun _ ↦ c, fun _ ↦ d))
    burgersFullComplex x 1 = (a : ℂ) + Complex.I * (b : ℂ) ∧
      burgersFullComplex x (-1) = (a : ℂ) - Complex.I * (b : ℂ) ∧
      burgersFullComplex x 2 = (c : ℂ) + Complex.I * (d : ℂ) ∧
      burgersFullComplex x (-2) = (c : ℂ) - Complex.I * (d : ℂ) := by
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [x]; rw [burgersFullComplex_apply, burgersFullPhi_def, burgersFullPsi_def]
    simp only [Int.natAbs_one, splitModeEquiv_apply_phiIdx, splitModeEquiv_apply_psiIdx]; norm_num
  · dsimp only [x]; rw [burgersFullComplex_apply, burgersFullPhi_def, burgersFullPsi_def]
    simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, splitModeEquiv_apply_phiIdx,
      splitModeEquiv_apply_psiIdx]; norm_num; ring
  · dsimp only [x]; rw [burgersFullComplex_apply, burgersFullPhi_def, burgersFullPsi_def]
    simp only [splitModeEquiv_apply_phiIdx, splitModeEquiv_apply_psiIdx]; norm_num
  · dsimp only [x]; rw [burgersFullComplex_apply, burgersFullPhi_def, burgersFullPsi_def]
    simp only [Int.reduceNeg, Int.natAbs_neg, splitModeEquiv_apply_phiIdx,
      splitModeEquiv_apply_psiIdx]; norm_num; ring

/-- **Erratum 3 evaluation (`\eqref{VBf2term}`)**: for $M = 1, N = 2, \nu = 0.1, k = 1$ at
$(x_1, x_2, y_1, y_2) = (1, 1, 0, 0)$, $-u u_z + \nu u_{zz}$ gives `1 / 2` ($0.5$), whereas
$-u u_z - \nu u_{zz}$ gives `-1 / 2` ($-0.5$). -/
theorem vb_f2_physical_sign_discrepancy_eq :
    let x : BurgersTruncState 1 2 :=
      (splitModeEquiv 1 (fun _ ↦ 1, fun _ ↦ 0), splitModeEquiv 1 (fun _ ↦ 1, fun _ ↦ 0))
    (vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp (1 / 10))
        (burgersFullProfile x) 1).im = 1 / 2 ∧
      (vbPhysicalNoiseForcing 1 (viscousBurgersFlippedSpatialOp (1 / 10))
        (burgersFullProfile x) 1).im = -(1 / 2) := by
  intro x
  rw [viscousBurgersFlippedSpatialOp_eq_neg, vbPhysicalNoiseForcing_one_two_eq,
    vbPhysicalNoiseForcing_one_two_eq]
  obtain ⟨hv1, hvm1, hv2, hvm2⟩ := burgersFullComplex_one_two 1 0 1 0
  rw [hv1, hvm1, hv2, hvm2]; norm_num [Complex.I_sq]

/-- **Erratum 3 concrete counterexample (`\eqref{VBf2term}`)**: replacing $+ \nu u_{zz}$ by
$- \nu u_{zz}$ changes the imaginary-mode physical-space forcing at $M = 1, N = 2, \nu = 0.1,
k = 1$. -/
theorem vb_f2_sign_discrepancy_ne :
    ∃ x : BurgersTruncState 1 2,
      (vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp (1 / 10))
        (burgersFullProfile x) 1).im ≠
      (vbPhysicalNoiseForcing 1 (viscousBurgersFlippedSpatialOp (1 / 10))
        (burgersFullProfile x) 1).im := by
  refine ⟨(splitModeEquiv 1 (fun _ ↦ 1, fun _ ↦ 0), splitModeEquiv 1 (fun _ ↦ 1, fun _ ↦ 0)), ?_⟩
  obtain ⟨h_true, h_flip⟩ := vb_f2_physical_sign_discrepancy_eq; rw [h_true, h_flip]; norm_num

/-- **Erratum 3 evaluation (`\eqref{VBf1term}`)**: for $M = 1, N = 2, \nu = 0.1, k = 1$ at
$(x_1, x_2, y_1, y_2) = (1, 0, 0, 1)$, $-u u_z + \nu u_{zz}$ gives `-(7 / 2)` ($-3.5$), whereas
$-u u_z - \nu u_{zz}$ gives `-(5 / 2)` ($-2.5$). -/
theorem vb_f1_physical_sign_discrepancy_eq :
    let x : BurgersTruncState 1 2 :=
      (splitModeEquiv 1 (fun _ ↦ 1, fun _ ↦ 0), splitModeEquiv 1 (fun _ ↦ 0, fun _ ↦ 1))
    (vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp (1 / 10))
        (burgersFullProfile x) 1).re = -(7 / 2) ∧
      (vbPhysicalNoiseForcing 1 (viscousBurgersFlippedSpatialOp (1 / 10))
        (burgersFullProfile x) 1).re = -(5 / 2) := by
  intro x
  rw [viscousBurgersFlippedSpatialOp_eq_neg, vbPhysicalNoiseForcing_one_two_eq,
    vbPhysicalNoiseForcing_one_two_eq]
  obtain ⟨hv1, hvm1, hv2, hvm2⟩ := burgersFullComplex_one_two 1 0 0 1
  rw [hv1, hvm1, hv2, hvm2]; norm_num [Complex.I_sq]

/-- **Erratum 3 concrete counterexample (`\eqref{VBf1term}`)**: replacing $+ \nu u_{zz}$ by
$- \nu u_{zz}$ changes the real-mode physical-space forcing at $M = 1, N = 2, \nu = 0.1,
k = 1$. -/
theorem vb_f1_sign_discrepancy_ne :
    ∃ x : BurgersTruncState 1 2,
      (vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp (1 / 10))
        (burgersFullProfile x) 1).re ≠
      (vbPhysicalNoiseForcing 1 (viscousBurgersFlippedSpatialOp (1 / 10))
        (burgersFullProfile x) 1).re := by
  refine ⟨(splitModeEquiv 1 (fun _ ↦ 1, fun _ ↦ 0), splitModeEquiv 1 (fun _ ↦ 0, fun _ ↦ 1)), ?_⟩
  obtain ⟨h_true, h_flip⟩ := vb_f1_physical_sign_discrepancy_eq; rw [h_true, h_flip]; norm_num

end ViscousTermSignDiscrepancy

/-! ### 2. Coupled $2M$-mode viscous Burgers Mori--Zwanzig ROM and Section 4 benchmark -/

section ViscousBurgersROMSystem
variable {J M N : ℕ}

/-- Global classical solution predicate on $\mathbb{R}$ for the coupled $2M$-mode viscous Burgers
Mori--Zwanzig reduced-order model `\eqref{VBROMs}` (lines 424--425) with $1 \le M < N$. -/
def IsViscousBurgersMoriZwanzigROMSolution (M N : ℕ) (ν : ℝ)
    (H : Fin J → ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ) (K : ℝ → Matrix (Fin J) (Fin (2 * M)) ℝ)
    (xhat₀ yhat₀ : Fin M → ℝ) (φhat ψhat : ℝ → Fin M → ℝ) : Prop :=
  (1 ≤ M ∧ M < N) ∧ (φhat 0 = xhat₀ ∧ ψhat 0 = yhat₀) ∧
  (∀ t : ℝ, ∀ k : Fin M, HasDerivAt (fun τ ↦ φhat τ k)
    (markovField (burgersTruncField M N ν) (splitModeEquiv M (φhat t, ψhat t)) (splitPhiIdx M k) +
      ∑ j : Fin J, ∫ s in (0 : ℝ)..t, K (t - s) j (splitPhiIdx M k) * H j (φhat s, ψhat s)) t) ∧
  (∀ t : ℝ, ∀ l : Fin M, HasDerivAt (fun τ ↦ ψhat τ l)
    (markovField (burgersTruncField M N ν) (splitModeEquiv M (φhat t, ψhat t)) (splitPsiIdx M l) +
      ∑ j : Fin J, ∫ s in (0 : ℝ)..t, K (t - s) j (splitPsiIdx M l) * H j (φhat s, ψhat s)) t)
theorem isViscousBurgersMoriZwanzigROMSolution_def (M N : ℕ) (ν : ℝ)
    (H : Fin J → ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ) (K : ℝ → Matrix (Fin J) (Fin (2 * M)) ℝ)
    (xhat₀ yhat₀ : Fin M → ℝ) (φhat ψhat : ℝ → Fin M → ℝ) :
    IsViscousBurgersMoriZwanzigROMSolution M N ν H K xhat₀ yhat₀ φhat ψhat =
      ((1 ≤ M ∧ M < N) ∧ (φhat 0 = xhat₀ ∧ ψhat 0 = yhat₀) ∧
      (∀ t : ℝ, ∀ k : Fin M, HasDerivAt (fun τ ↦ φhat τ k)
        (markovField (burgersTruncField M N ν) (splitModeEquiv M (φhat t, ψhat t))
          (splitPhiIdx M k) + ∑ j : Fin J, ∫ s in (0 : ℝ)..t,
          K (t - s) j (splitPhiIdx M k) * H j (φhat s, ψhat s)) t) ∧
      (∀ t : ℝ, ∀ l : Fin M, HasDerivAt (fun τ ↦ ψhat τ l)
        (markovField (burgersTruncField M N ν) (splitModeEquiv M (φhat t, ψhat t))
          (splitPsiIdx M l) + ∑ j : Fin J, ∫ s in (0 : ℝ)..t,
          K (t - s) j (splitPsiIdx M l) * H j (φhat s, ψhat s)) t)) := by rfl

/-- Compact-interval classical solution predicate on $[0, T]$ for the coupled $2M$-mode viscous
Burgers Mori--Zwanzig reduced-order model `\eqref{VBROMs}` with $1 \le M < N$. -/
def IsViscousBurgersMoriZwanzigROMSolutionOn (M N : ℕ) (ν : ℝ)
    (H : Fin J → ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ) (K : ℝ → Matrix (Fin J) (Fin (2 * M)) ℝ)
    (xhat₀ yhat₀ : Fin M → ℝ) (T : ℝ) (φhat ψhat : ℝ → Fin M → ℝ) : Prop :=
  (1 ≤ M ∧ M < N) ∧ (ContinuousOn φhat (Set.Icc 0 T) ∧ ContinuousOn ψhat (Set.Icc 0 T)) ∧
    (φhat 0 = xhat₀ ∧ ψhat 0 = yhat₀) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ k : Fin M, HasDerivWithinAt (fun τ ↦ φhat τ k)
      (markovField (burgersTruncField M N ν) (splitModeEquiv M (φhat t, ψhat t)) (splitPhiIdx M k) +
        ∑ j : Fin J, ∫ s in (0 : ℝ)..t, K (t - s) j (splitPhiIdx M k) * H j (φhat s, ψhat s))
      (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ l : Fin M, HasDerivWithinAt (fun τ ↦ ψhat τ l)
      (markovField (burgersTruncField M N ν) (splitModeEquiv M (φhat t, ψhat t)) (splitPsiIdx M l) +
        ∑ j : Fin J, ∫ s in (0 : ℝ)..t, K (t - s) j (splitPsiIdx M l) * H j (φhat s, ψhat s))
      (Set.Icc 0 T) t)
theorem isViscousBurgersMoriZwanzigROMSolutionOn_def (M N : ℕ) (ν : ℝ)
    (H : Fin J → ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ) (K : ℝ → Matrix (Fin J) (Fin (2 * M)) ℝ)
    (xhat₀ yhat₀ : Fin M → ℝ) (T : ℝ) (φhat ψhat : ℝ → Fin M → ℝ) :
    IsViscousBurgersMoriZwanzigROMSolutionOn M N ν H K xhat₀ yhat₀ T φhat ψhat =
      ((1 ≤ M ∧ M < N) ∧ (ContinuousOn φhat (Set.Icc 0 T) ∧ ContinuousOn ψhat (Set.Icc 0 T)) ∧
        (φhat 0 = xhat₀ ∧ ψhat 0 = yhat₀) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ k : Fin M, HasDerivWithinAt (fun τ ↦ φhat τ k)
          (markovField (burgersTruncField M N ν) (splitModeEquiv M (φhat t, ψhat t))
            (splitPhiIdx M k) + ∑ j : Fin J, ∫ s in (0 : ℝ)..t,
            K (t - s) j (splitPhiIdx M k) * H j (φhat s, ψhat s)) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ l : Fin M, HasDerivWithinAt (fun τ ↦ ψhat τ l)
          (markovField (burgersTruncField M N ν) (splitModeEquiv M (φhat t, ψhat t))
            (splitPsiIdx M l) + ∑ j : Fin J, ∫ s in (0 : ℝ)..t,
            K (t - s) j (splitPsiIdx M l) * H j (φhat s, ψhat s)) (Set.Icc 0 T) t)) := by rfl

/-- Equivalence on $\mathbb{R}$ between `IsViscousBurgersMoriZwanzigROMSolution` and
`IsMoriZwanzigROMSolution` on `burgersTruncField M N ν` via `splitModeEquiv M` ($1 \le M < N$). -/
@[simp, grind =] theorem isViscousBurgersMoriZwanzigROMSolution_iff_splitMode {M N : ℕ}
    (hM : 1 ≤ M) (hMN : M < N) (ν : ℝ)
    (H : Fin J → ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ) (K : ℝ → Matrix (Fin J) (Fin (2 * M)) ℝ)
    (xhat₀ yhat₀ : Fin M → ℝ) (φhat ψhat : ℝ → Fin M → ℝ) :
    IsViscousBurgersMoriZwanzigROMSolution M N ν H K xhat₀ yhat₀ φhat ψhat ↔
      IsMoriZwanzigROMSolution (burgersTruncField M N ν)
        (fun j z ↦ H j ((splitModeEquiv M).symm z)) K
        (splitModeEquiv M (xhat₀, yhat₀)) (fun t ↦ splitModeEquiv M (φhat t, ψhat t)) := by
  rw [isViscousBurgersMoriZwanzigROMSolution_def,
    ← isMoriZwanzigROMSolution_splitMode_iff (burgersTruncField M N ν) H K xhat₀ yhat₀ φhat ψhat]
  simp [hM, hMN]

/-- Equivalence on $[0, T]$ between `IsViscousBurgersMoriZwanzigROMSolutionOn` and
`IsMoriZwanzigROMSolutionOn` on `burgersTruncField M N ν` via `splitModeEquiv M` ($1 \le M < N$).
-/
@[simp, grind =] theorem isViscousBurgersMoriZwanzigROMSolutionOn_iff_splitMode {M N : ℕ}
    (hM : 1 ≤ M) (hMN : M < N) (ν : ℝ)
    (H : Fin J → ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ) (K : ℝ → Matrix (Fin J) (Fin (2 * M)) ℝ)
    (xhat₀ yhat₀ : Fin M → ℝ) (T : ℝ) (φhat ψhat : ℝ → Fin M → ℝ) :
    IsViscousBurgersMoriZwanzigROMSolutionOn M N ν H K xhat₀ yhat₀ T φhat ψhat ↔
      IsMoriZwanzigROMSolutionOn (burgersTruncField M N ν)
        (fun j z ↦ H j ((splitModeEquiv M).symm z)) K
        (splitModeEquiv M (xhat₀, yhat₀)) T (fun t ↦ splitModeEquiv M (φhat t, ψhat t)) := by
  rw [isViscousBurgersMoriZwanzigROMSolutionOn_def,
    ← isMoriZwanzigROMSolutionOn_splitMode_iff
      (burgersTruncField M N ν) H K xhat₀ yhat₀ T φhat ψhat]
  simp [hM, hMN]

end ViscousBurgersROMSystem

section Section4Benchmark

/-- Section 4 benchmark resolved mode cutoff $M = 3$ (line 474). -/
abbrev vbBenchM : ℕ := 3
/-- Section 4 benchmark reduced-order dimension $N_{\mathrm{rom}} = 2 M = 6$ (line 474). -/
abbrev vbBenchNrom : ℕ := 2 * vbBenchM
/-- Section 4 benchmark viscosity $\nu = 0.1$ (line 474). -/
def vbBenchNu : ℝ := 1 / 10
theorem vbBenchNu_def : vbBenchNu = 1 / 10 := by rfl
@[simp, grind =] theorem vbBenchNu_eq : vbBenchNu = 1 / 10 := by rfl
/-- Section 4 benchmark standard deviations $\sigma_k = e^{-(k+1)}$ for $k : \mathrm{Fin}\,3$
(line 474). -/
def vbBenchSigma (k : Fin vbBenchM) : ℝ := Real.exp (-((k.1 + 1 : ℕ) : ℝ))
theorem vbBenchSigma_def (k : Fin vbBenchM) :
    vbBenchSigma k = Real.exp (-((k.1 + 1 : ℕ) : ℝ)) := by rfl
@[simp, grind =] theorem vbBenchSigma_apply (k : Fin vbBenchM) :
    vbBenchSigma k = Real.exp (-((k.1 + 1 : ℕ) : ℝ)) := by rfl
theorem vbBenchSigma_pos (k : Fin vbBenchM) : 0 < vbBenchSigma k := Real.exp_pos _
theorem vbBenchSigma_abs_ne_one (k : Fin vbBenchM) : |vbBenchSigma k| ≠ 1 := by
  rw [vbBenchSigma_apply, abs_of_pos (Real.exp_pos _)]
  refine ne_of_lt (Real.exp_lt_one_iff.mpr ?_)
  have hk : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
  push_cast; linarith
/-- Section 4 benchmark one-dimensional Gauss--Hermite quadrature node count $N_q = 4$ (line 474).
-/
abbrev vbBenchNq : ℕ := 4
theorem vbBench_linear_basis_card : (boundedDegreeMultiIndices vbBenchNrom 1).card = 7 :=
  card_boundedDegreeMultiIndices_six_one
theorem vbBench_cubic_basis_card : (boundedDegreeMultiIndices vbBenchNrom 3).card = 84 :=
  card_boundedDegreeMultiIndices_six_three
theorem vbBench_quadrature_grid_card : Fintype.card (Fin vbBenchNrom → Fin vbBenchNq) = 4096 := by
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]; rfl

/-- **Erratum 2 concrete counterexample on Section 4 viscous Burgers**: for $M = 3$, $N \ge 3$,
$\nu = 0.1$, and $\sigma_k = e^{-(k+1)}$, multiplying the physical partial derivative in
`\eqref{LiovH_j}` by an extra factor $1 / \sigma_k$ differs from the true Liouville action
$\mathcal{L}(h_j \circ \mathrm{splitModeEquiv}^{-1})(x)$ on `burgersTruncField 3 N (1 / 10)`. -/
theorem vbBench_liouvilleOp_extra_inv_sigma_ne (N : ℕ) (hN : 3 ≤ N) :
    ∃ x : BurgersTruncState vbBenchM N,
      let H : ((Fin vbBenchM → ℝ) × (Fin vbBenchM → ℝ)) → ℝ := fun p ↦ p.1 0 / vbBenchSigma 0
      (∑ k : Fin vbBenchM, (1 / vbBenchSigma k) *
          deriv (fun s ↦ H (Function.update ((splitModeEquiv vbBenchM).symm x.1).1 k s,
            ((splitModeEquiv vbBenchM).symm x.1).2)) (((splitModeEquiv vbBenchM).symm x.1).1 k) *
          (burgersTruncField vbBenchM N vbBenchNu x).1 (splitPhiIdx vbBenchM k)) +
      (∑ l : Fin vbBenchM, (1 / vbBenchSigma l) *
          deriv (fun s ↦ H (((splitModeEquiv vbBenchM).symm x.1).1,
            Function.update ((splitModeEquiv vbBenchM).symm x.1).2 l s))
            (((splitModeEquiv vbBenchM).symm x.1).2 l) *
          (burgersTruncField vbBenchM N vbBenchNu x).1 (splitPsiIdx vbBenchM l)) ≠
      liouvilleOp (burgersTruncField vbBenchM N vbBenchNu)
        (fun z ↦ H ((splitModeEquiv vbBenchM).symm z.1)) x := by
  let x : BurgersTruncState vbBenchM N :=
    (splitModeEquiv vbBenchM (fun k ↦ if k = 0 then 1 else 0, fun _ ↦ 0), 0)
  refine ⟨x, ?_⟩
  refine liouvilleOp_splitMode_extra_inv_sigma_ne (burgersTruncField vbBenchM N vbBenchNu)
    vbBenchSigma 0 x (vbBenchSigma_pos 0).ne' (vbBenchSigma_abs_ne_one 0) ?_
  rw [burgersTruncField_fst_phi, burgersRealPhiRhs_apply]
  have hphi1 : burgersFullPhi x 1 = 1 := by
    have h1 : (1 : ℤ) = ((0 : Fin vbBenchM).1 + 1 : ℤ) := rfl
    rw [h1, burgersFullPhi_resolved_pos hN]
    simp [x, splitModeEquiv_apply_phiIdx]
  have hpsi_zero : ∀ p : ℤ, burgersFullPsi x p = 0 := fun p ↦ by
    simp only [burgersFullPsi_def, x, Pi.zero_apply, splitModeEquiv_apply_psiIdx]
    split_ifs <;> simp
  simp [hphi1, hpsi_zero, vbBenchNu]

end Section4Benchmark

end Papers.arxiv_2506_19274
end
