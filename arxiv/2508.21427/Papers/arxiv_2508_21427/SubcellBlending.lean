module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.FluxDifferencing
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.EntropyConservativeFlux
public import Papers.arxiv_2508_21427.FluxAndEntropy
public import Papers.arxiv_2508_21427.RusanovEntropyFlux

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Subcell Finite-Volume Shock Capturing Blending and Shock Indicator

Formalization of Section 4.1 (`\label{sec:dg}`, `lines 771–775`) of Ferdinand Thein and
Hendrik Ranocha, *Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler
Equations with Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Subcell finite-volume shock capturing blending and shock indicator (`lines 771–775`)**:
  `consShockIndicator`, `consShockIndicator_eq_sqrt`, `consShockIndicator_primToCons`,
  `consShockIndicator_pos`, `gll_weight_smul_fluxDiffRHS_eq_subcellDiff`, `subcellFVRHS`,
  `subcellBlendedRHS`, `coupledBlendedRusanovRHS`,
  `hasDerivAt_totalDiscreteMass_coupled_blended`,
  `deriv_totalDiscreteEntropy_coupled_blended_le`,
  `deriv_totalDiscreteEntropy_coupled_blended_wrapPeriodic_nonpos`,
  `nonneg_deriv_totalDiscreteEntropy_coupled_blended_wrapPeriodic_phys`.
* **Non-vacuity and sharpness witnesses**: `witness_shockIndicator_2D_3D`,
  `witness_sharpness_blended_negAlpha`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 4.1
  (`lines 771–775`): `consShockIndicator`, `consShockIndicator_eq_sqrt`,
  `gll_weight_smul_fluxDiffRHS_eq_subcellDiff`, `subcellFVRHS`, `subcellBlendedRHS`,
  `coupledBlendedRusanovRHS`, `hasDerivAt_totalDiscreteMass_coupled_blended`,
  `deriv_totalDiscreteEntropy_coupled_blended_wrapPeriodic_nonpos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology
open NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin

private lemma differentiableAt_mathEntropy {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : DifferentiableAt ℝ (mathEntropy (d := d)) w := by
  have hfn : (mathEntropy (d := d)) = fun z ↦ -physEntropy z := mathEntropy_def
  rw [hfn]; exact (hasFDerivAt_physEntropy hw).neg.differentiableAt

private lemma deriv_neg_eq {f : ℝ → ℝ} (t : ℝ) : deriv (fun τ ↦ -f τ) t = -deriv f t := by
  change deriv (Neg.neg ∘ f) t = -deriv f t; exact deriv.neg

private lemma nonneg_deriv_of_neg_nonpos {f g : ℝ → ℝ} {t : ℝ} (hfg : f = fun τ ↦ -g τ)
    (hle : deriv g t ≤ 0) : 0 ≤ deriv f t := by
  rw [hfg, deriv_neg_eq]; linarith

/-! ### 1. Subcell Finite-Volume Shock Capturing Blending and Shock Indicator -/

section SubcellBlending

/-- Shock and AMR indicator variable `\tilde{p} √(1 + |u|²)` (`lines 774–775`). -/
noncomputable def consShockIndicator {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  consPressure w * lorentzFactor (consVelocity w)

theorem consShockIndicator_def {d : ℕ} :
    (consShockIndicator (d := d)) = fun w ↦ consPressure w * lorentzFactor (consVelocity w) :=
  rfl

@[simp, grind =]
theorem consShockIndicator_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    consShockIndicator w = consPressure w * lorentzFactor (consVelocity w) := rfl

/-- Closed-form conservative identity `√(p(w) (w_{d+1} + p(w))) / 2` on `consAdmissibleSet d`. -/
theorem consShockIndicator_eq_sqrt {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    consShockIndicator w = Real.sqrt (consPressure w * (energyComp w + consPressure w)) / 2 := by
  have hp := consPressure_pos_of_mem hw
  have hsp : Real.sqrt (consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [consShockIndicator_apply, lorentzFactor_consVelocity hw,
    Real.sqrt_mul hp.le (energyComp w + consPressure w)]
  calc consPressure w *
        (Real.sqrt (energyComp w + consPressure w) / (2 * Real.sqrt (consPressure w)))
        = (Real.sqrt (consPressure w)) ^ 2 * Real.sqrt (energyComp w + consPressure w) /
            (2 * Real.sqrt (consPressure w)) := by rw [Real.sq_sqrt hp.le]; ring
    _ = Real.sqrt (consPressure w) * Real.sqrt (energyComp w + consPressure w) / 2 := by
          field_simp [hsp]

/-- Primitive-variable evaluation `consShockIndicator (primToCons p u) = p * Γ(u)` (`0 < p`). -/
theorem consShockIndicator_primToCons {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    consShockIndicator (primToCons p u) = p * lorentzFactor u := by
  rw [consShockIndicator_apply, consPressure_primToCons hp, consVelocity_primToCons hp]

/-- Strict positivity of `consShockIndicator` on `consAdmissibleSet d`. -/
theorem consShockIndicator_pos {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    0 < consShockIndicator w :=
  mul_pos (consPressure_pos_of_mem hw) (lorentzFactor_pos _)

/-- First-order subcell finite-volume operator on `N` nodes with weights `p`. -/
noncomputable def subcellFVRHS {N m : ℕ} (p : Fin N → ℝ)
    (fLow : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (i : Fin N) : Fin m → ℝ :=
  (p i)⁻¹ • ((if _ : i.1 = 0 then fSurfL else fLow (u ⟨i.1 - 1, by omega⟩) (u i)) -
    (if _ : i.1 = N - 1 then fSurfR else fLow (u i) (u ⟨i.1 + 1, by omega⟩)))

theorem subcellFVRHS_def {N m : ℕ} (p : Fin N → ℝ)
    (fLow : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (i : Fin N) :
    subcellFVRHS p fLow fSurfL fSurfR u i =
      (p i)⁻¹ • ((if _ : i.1 = 0 then fSurfL else fLow (u ⟨i.1 - 1, by omega⟩) (u i)) -
        (if _ : i.1 = N - 1 then fSurfR else fLow (u i) (u ⟨i.1 + 1, by omega⟩))) := rfl

private lemma weight_smul_fluxDiffVolume_eq {N m : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (u : Fin N → Fin m → ℝ) (i : Fin N) :
    p i • fluxDiffVolume D fVol u i =
      ∑ j : Fin N, (2 * stiffnessMatrix p D i j) • fVol (u i) (u j) := by
  rw [fluxDiffVolume_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, stiffnessMatrix_apply]; ring_nf

private lemma subcellFlux_zero_eq {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → Fin m → ℝ} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
    {u : Fin N → Fin m → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (hcons : IsConsistentFlux Ω f fVol) (hu : ∀ i, u i ∈ Ω) :
    p ⟨0, by omega⟩ • fluxDiffVolume D fVol u ⟨0, by omega⟩ =
      subcellFlux p D fVol u ⟨0, by omega⟩ - f (u ⟨0, by omega⟩) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hle0 : Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ 0) = {i₀} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, i₀]; omega
  have hgt0 : Finset.univ.filter (fun l : Fin N ↦ 0 < l.1) = Finset.univ.erase i₀ := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun hl h ↦ by have hv := congrArg Fin.val h; dsimp [i₀] at hv; omega,
      fun hne ↦ Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)⟩
  rw [weight_smul_fluxDiffVolume_eq, subcellFlux_def, hle0, Finset.sum_singleton, hgt0,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    hFSBP.stiffness_diag_zero hN, hcons.apply (hu i₀)]
  rw [show (2 * (-2⁻¹ : ℝ)) • f (u i₀) = -f (u i₀) by norm_num]; abel

private lemma subcellFlux_last_eq {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → Fin m → ℝ} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
    {u : Fin N → Fin m → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (hcons : IsConsistentFlux Ω f fVol) (hsym : IsSymmetricFlux Ω fVol) (hu : ∀ i, u i ∈ Ω) :
    p ⟨N - 1, by omega⟩ • fluxDiffVolume D fVol u ⟨N - 1, by omega⟩ =
      f (u ⟨N - 1, by omega⟩) - subcellFlux p D fVol u ⟨N - 2, by omega⟩ := by
  let iL : Fin N := ⟨N - 1, by omega⟩
  have hle : Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ N - 2) = Finset.univ.erase iL := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun hk h ↦ by have hv := congrArg Fin.val h; dsimp [iL] at hv; omega,
      fun hne ↦ by have hk := k.isLt; have hne' : k.1 ≠ N - 1 := fun h ↦ hne (Fin.ext h); omega⟩
  have hgt : Finset.univ.filter (fun l : Fin N ↦ N - 2 < l.1) = {iL} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, iL]; omega
  rw [weight_smul_fluxDiffVolume_eq, subcellFlux_def, hle, hgt]
  simp_rw [Finset.sum_singleton]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iL),
    hFSBP.stiffness_diag_last hN, hcons.apply (hu iL),
    show (2 * (2⁻¹ : ℝ)) • f (u iL) = f (u iL) by norm_num]
  have hskew : ∑ k ∈ Finset.univ.erase iL, (2 * stiffnessMatrix p D iL k) • fVol (u iL) (u k) =
      -∑ k ∈ Finset.univ.erase iL, (2 * stiffnessMatrix p D k iL) • fVol (u k) (u iL) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hFSBP.stiffness_skew_of_ne hN (Finset.mem_erase.mp hk).1, hsym.apply (hu k) (hu iL),
      mul_neg, neg_smul]
  rw [hskew, sub_eq_add_neg]

/-- **Hennemann subcell finite-volume representation of high-order DGSEM** (`line 772`): for every
node `i : Fin (P + 1)` (`1 ≤ P`), `ω_i • fluxDiffRHS = f̄_{i-1/2} - f̄_{i+1/2}`. -/
theorem gll_weight_smul_fluxDiffRHS_eq_subcellDiff {d P : ℕ} (hP : 1 ≤ P) (k : Fin d)
    (fSurfL fSurfR : Fin (d + 1) → ℝ) {u : Fin (P + 1) → Fin (d + 1) → ℝ}
    (hu : ∀ i, u i ∈ consAdmissibleSet d) (i : Fin (P + 1)) :
    gllRefWeights P i •
        fluxDiffRHS (gllRefWeights P) (gllDiffMatrix P) (consFlux k) (ecFlux k)
          fSurfL fSurfR u i =
      (if _ : i.1 = 0 then fSurfL
        else subcellFlux (gllRefWeights P) (gllDiffMatrix P) (ecFlux k) u ⟨i.1 - 1, by omega⟩) -
      (if _ : i.1 = P then fSurfR
        else subcellFlux (gllRefWeights P) (gllDiffMatrix P) (ecFlux k) u i) := by
  have hN : 2 ≤ P + 1 := by omega
  have hFSBP := isFSBPOperator_gll hP
  have hcons := isConsistentFlux_ecFlux k
  have hsym := isSymmetricFlux_ecFlux k
  rw [fluxDiffRHS_apply, smul_add, smul_neg]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    have h0_neP : (0 : ℕ) ≠ P := by omega
    rw [hi_eq, subcellFlux_zero_eq hN hFSBP hcons hu, boundaryPenalty_zero hN, smul_smul,
      mul_inv_cancel₀ (hFSBP.weight_pos _).ne', one_smul]
    simp only [↓reduceDIte, h0_neP]; abel
  · by_cases hiP : i.1 = P
    · have hi_eq : i = ⟨P + 1 - 1, by omega⟩ := Fin.ext (by simp [hiP])
      have hsub_eq : (⟨P + 1 - 2, by omega⟩ : Fin (P + 1)) = ⟨i.1 - 1, by omega⟩ :=
        Fin.ext (by simp [hiP])
      have hP_ne0 : P ≠ 0 := by omega
      rw [hi_eq, subcellFlux_last_eq hN hFSBP hcons hsym hu, boundaryPenalty_last hN, smul_smul,
        mul_inv_cancel₀ (hFSBP.weight_pos _).ne', one_smul, ← hi_eq, hsub_eq]
      simp only [↓reduceDIte, hiP, hP_ne0]; abel
    · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hiP' : i.1 < P + 1 - 1 := by omega
      rw [telescoping_interior hN hFSBP hsym hu hi0' hiP',
        boundaryPenalty_interior (gllRefWeights P) (consFlux k) fSurfL fSurfR u hi0' hiP',
        smul_zero, add_zero]
      simp only [hi0, ↓reduceDIte, hiP]; abel

/-- Convex-blended single-element RHS `(1 - α) • rhsHigh + α • rhsLow` (`line 773`). -/
def subcellBlendedRHS {N m : ℕ} (α : ℝ)
    (rhsHigh rhsLow : (Fin N → Fin m → ℝ) → Fin N → Fin m → ℝ)
    (u : Fin N → Fin m → ℝ) (i : Fin N) : Fin m → ℝ :=
  (1 - α) • rhsHigh u i + α • rhsLow u i

theorem subcellBlendedRHS_def {N m : ℕ} (α : ℝ)
    (rhsHigh rhsLow : (Fin N → Fin m → ℝ) → Fin N → Fin m → ℝ)
    (u : Fin N → Fin m → ℝ) (i : Fin N) :
    subcellBlendedRHS α rhsHigh rhsLow u i = (1 - α) • rhsHigh u i + α • rhsLow u i := rfl

/-- Multi-element coupled blended RHS combining high-order `fluxDiffRHS` (`ecFlux`) with
first-order subcell Rusanov FV `subcellFVRHS` via element-wise blending factor `α : Fin K → ℝ`. -/
noncomputable def coupledBlendedRusanovRHS {d K P : ℕ} (k : Fin d)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ)
    (α : Fin K → ℝ) (fBdyL fBdyR : Fin (d + 1) → ℝ)
    (w : Fin K → Fin (P + 1) → Fin (d + 1) → ℝ) (elem : Fin K) (i : Fin (P + 1)) :
    Fin (d + 1) → ℝ :=
  let fSurf := rusanovECFlux k lamMax
  let fSurfL := coupledSurfaceFluxLeft fSurf fBdyL w elem
  let fSurfR := coupledSurfaceFluxRight fSurf fBdyR w elem
  subcellBlendedRHS (α elem)
    (fun u j ↦ fluxDiffRHS (gllRefWeights P) (gllDiffMatrix P) (consFlux k) (ecFlux k)
      fSurfL fSurfR u j)
    (fun u j ↦ subcellFVRHS (gllRefWeights P) fSurf fSurfL fSurfR u j) (w elem) i

theorem coupledBlendedRusanovRHS_def {d K P : ℕ} (k : Fin d)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ)
    (α : Fin K → ℝ) (fBdyL fBdyR : Fin (d + 1) → ℝ)
    (w : Fin K → Fin (P + 1) → Fin (d + 1) → ℝ) (elem : Fin K) (i : Fin (P + 1)) :
    coupledBlendedRusanovRHS k lamMax α fBdyL fBdyR w elem i =
      let fSurf := rusanovECFlux k lamMax
      let fSurfL := coupledSurfaceFluxLeft fSurf fBdyL w elem
      let fSurfR := coupledSurfaceFluxRight fSurf fBdyR w elem
      subcellBlendedRHS (α elem)
        (fun u j ↦ fluxDiffRHS (gllRefWeights P) (gllDiffMatrix P) (consFlux k) (ecFlux k)
          fSurfL fSurfR u j)
        (fun u j ↦ subcellFVRHS (gllRefWeights P) fSurf fSurfL fSurfR u j) (w elem) i := rfl

private lemma sum_fin_succ_tele {M : Type*} [AddCommGroup M] {n : ℕ} (a b : Fin (n + 1) → M)
    (hm : ∀ j : Fin n, b j.castSucc = a j.succ) :
    ∑ i : Fin (n + 1), (a i - b i) = a 0 - b (Fin.last n) := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  rw [show ∑ j : Fin n, a j.succ = ∑ j : Fin n, b j.castSucc from
    Finset.sum_congr rfl fun j _ ↦ (hm j).symm]
  abel

private lemma sum_fin_succ_split {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), (b i - a i) =
      (b (Fin.last n) - a 0) + ∑ j : Fin n, (b j.castSucc - a j.succ) := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ,
    show (∑ i : Fin n, b i.castSucc + b (Fin.last n)) - (a 0 + ∑ i : Fin n, a i.succ) =
      (b (Fin.last n) - a 0) + (∑ j : Fin n, b j.castSucc - ∑ j : Fin n, a j.succ) by ring,
    ← Finset.sum_sub_distrib]

private lemma sum_subcellFVRHS_mass {N m : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ} (hp : ∀ i, 0 < p i)
    (fLow : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (fSurfL fSurfR : Fin m → ℝ)
    (u : Fin N → Fin m → ℝ) :
    ∑ i : Fin N, p i • subcellFVRHS p fLow fSurfL fSurfR u i = fSurfL - fSurfR := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  let gL : Fin (n + 1) → Fin m → ℝ := fun i ↦
    if _ : i.1 = 0 then fSurfL else fLow (u ⟨i.1 - 1, by omega⟩) (u i)
  let gR : Fin (n + 1) → Fin m → ℝ := fun i ↦
    if _ : i.1 = n then fSurfR else fLow (u i) (u ⟨i.1 + 1, by omega⟩)
  have hterm : ∀ i : Fin (n + 1), p i • subcellFVRHS p fLow fSurfL fSurfR u i = gL i - gR i :=
    fun i ↦ by rw [subcellFVRHS_def, smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul]; rfl
  simp_rw [hterm]
  rw [sum_fin_succ_tele gL gR fun j ↦ by
    have hj1 : j.castSucc.1 ≠ n := by simp; omega
    simp only [gL, gR, hj1, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel]; rfl]
  simp [gL, gR]

private lemma sum_subcellFVRHS_entropy_le {N m : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ}
    (hp : ∀ i, 0 < p i) {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → Fin m → ℝ}
    {F_ent : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → Fin m → ℝ}
    {fLow : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
    (hES : IsEntropyStableFlux Ω f F_ent w fLow) (fSurfL fSurfR : Fin m → ℝ)
    {u : Fin N → Fin m → ℝ} (hu : ∀ i, u i ∈ Ω) :
    ∑ i : Fin N, p i * (w (u i) ⬝ᵥ subcellFVRHS p fLow fSurfL fSurfR u i) ≤
      (fluxPotential f F_ent w (u ⟨N - 1, by omega⟩) - w (u ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
        (fluxPotential f F_ent w (u ⟨0, by omega⟩) - w (u ⟨0, by omega⟩) ⬝ᵥ fSurfL) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  let gL : Fin (n + 1) → Fin m → ℝ := fun i ↦
    if _ : i.1 = 0 then fSurfL else fLow (u ⟨i.1 - 1, by omega⟩) (u i)
  let gR : Fin (n + 1) → Fin m → ℝ := fun i ↦
    if _ : i.1 = n then fSurfR else fLow (u i) (u ⟨i.1 + 1, by omega⟩)
  have hterm : ∀ i : Fin (n + 1),
      p i * (w (u i) ⬝ᵥ subcellFVRHS p fLow fSurfL fSurfR u i) =
        w (u i) ⬝ᵥ gL i - w (u i) ⬝ᵥ gR i := fun i ↦ by
    rw [subcellFVRHS_def, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (hp i).ne', one_mul, dotProduct_sub]; rfl
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i ↦ w (u i) ⬝ᵥ gL i),
    Fin.sum_univ_castSucc (f := fun i ↦ w (u i) ⬝ᵥ gR i)]
  have hg_match : ∀ j : Fin n, gL j.succ = fLow (u j.castSucc) (u j.succ) ∧
      gR j.castSucc = fLow (u j.castSucc) (u j.succ) := fun j ↦ by
    have hj2 : j.castSucc.1 ≠ n := by simp; omega
    simp only [gL, gR, hj2, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel]; exact ⟨rfl, rfl⟩
  have hpair :
      (w (u 0) ⬝ᵥ gL 0 + ∑ j : Fin n, w (u j.succ) ⬝ᵥ gL j.succ) -
        ((∑ j : Fin n, w (u j.castSucc) ⬝ᵥ gR j.castSucc) + w (u (Fin.last n)) ⬝ᵥ gR (Fin.last n)) =
      (w (u 0) ⬝ᵥ fSurfL - w (u (Fin.last n)) ⬝ᵥ fSurfR) +
        ∑ j : Fin n, (w (u j.succ) - w (u j.castSucc)) ⬝ᵥ fLow (u j.castSucc) (u j.succ) := by
    rw [show gL 0 = fSurfL by simp [gL], show gR (Fin.last n) = fSurfR by simp [gR]]
    simp_rw [fun j ↦ (hg_match j).1, fun j ↦ (hg_match j).2, sub_dotProduct,
      Finset.sum_sub_distrib]; ring
  have hsum_le :
      (∑ j : Fin n, (w (u j.succ) - w (u j.castSucc)) ⬝ᵥ fLow (u j.castSucc) (u j.succ)) ≤
        ∑ j : Fin n, (fluxPotential f F_ent w (u j.succ) -
          fluxPotential f F_ent w (u j.castSucc)) :=
    Finset.sum_le_sum fun j _ ↦ hES.entropy_ineq (hu _) (hu _)
  have htele :
      (∑ j : Fin n, (fluxPotential f F_ent w (u j.succ) -
          fluxPotential f F_ent w (u j.castSucc))) =
        fluxPotential f F_ent w (u ⟨n + 1 - 1, by omega⟩) -
          fluxPotential f F_ent w (u ⟨0, by omega⟩) := by
    rw [Finset.sum_sub_distrib]
    have hs := Fin.sum_univ_succ (f := fun i : Fin (n + 1) ↦ fluxPotential f F_ent w (u i))
    have hc := Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦ fluxPotential f F_ent w (u i))
    rw [show (0 : Fin (n + 1)) = ⟨0, by omega⟩ from rfl] at hs
    rw [show Fin.last n = (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) from rfl] at hc
    linarith
  rw [hpair, show (0 : Fin (n + 1)) = ⟨0, by omega⟩ from rfl,
    show Fin.last n = (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) from rfl]
  linarith [hsum_le, htele]

private lemma sum_gll_blended_mass {d P : ℕ} (hP : 1 ≤ P) (k : Fin d) (α : ℝ)
    (fLow : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (fSurfL fSurfR : Fin (d + 1) → ℝ) {u : Fin (P + 1) → Fin (d + 1) → ℝ}
    (hu : ∀ i, u i ∈ consAdmissibleSet d) :
    ∑ i : Fin (P + 1), gllRefWeights P i • subcellBlendedRHS α
        (fun v j ↦ fluxDiffRHS (gllRefWeights P) (gllDiffMatrix P) (consFlux k) (ecFlux k)
          fSurfL fSurfR v j)
        (fun v j ↦ subcellFVRHS (gllRefWeights P) fLow fSurfL fSurfR v j) u i =
      fSurfL - fSurfR := by
  simp only [subcellBlendedRHS_def, smul_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (P + 1), gllRefWeights P i • (1 - α) • fluxDiffRHS (gllRefWeights P)
      (gllDiffMatrix P) (consFlux k) (ecFlux k) fSurfL fSurfR u i =
      (1 - α) • (fSurfL - fSurfR) := by
    simp_rw [smul_comm (gllRefWeights P _) (1 - α), ← Finset.smul_sum]
    rw [sum_weight_smul_fluxDiffRHS (by omega) (isFSBPOperator_gll hP)
      (isConsistentFlux_ecFlux k) (isSymmetricFlux_ecFlux k) hu]
  have h2 : ∑ i : Fin (P + 1), gllRefWeights P i • α • subcellFVRHS (gllRefWeights P)
      fLow fSurfL fSurfR u i = α • (fSurfL - fSurfR) := by
    simp_rw [smul_comm (gllRefWeights P _) α, ← Finset.smul_sum]
    rw [sum_subcellFVRHS_mass (by omega) (gllRefWeights_pos hP)]
  rw [h1, h2, ← add_smul, sub_add_cancel, one_smul]

private lemma sum_gll_blended_entropy_le {d P : ℕ} (hP : 1 ≤ P) (k : Fin d) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {fLow : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    (hES : IsEntropyStableFlux (consAdmissibleSet d) (consFlux k) (mathEntropyFlux k)
      mathEntropyVars fLow) (fSurfL fSurfR : Fin (d + 1) → ℝ)
    {u : Fin (P + 1) → Fin (d + 1) → ℝ} (hu : ∀ i, u i ∈ consAdmissibleSet d) :
    ∑ i : Fin (P + 1), gllRefWeights P i * (mathEntropyVars (u i) ⬝ᵥ subcellBlendedRHS α
        (fun v j ↦ fluxDiffRHS (gllRefWeights P) (gllDiffMatrix P) (consFlux k) (ecFlux k)
          fSurfL fSurfR v j)
        (fun v j ↦ subcellFVRHS (gllRefWeights P) fLow fSurfL fSurfR v j) u i) ≤
      (fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars (u ⟨P, by omega⟩) -
        mathEntropyVars (u ⟨P, by omega⟩) ⬝ᵥ fSurfR) -
      (fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars (u ⟨0, by omega⟩) -
        mathEntropyVars (u ⟨0, by omega⟩) ⬝ᵥ fSurfL) := by
  have hhigh := sum_weight_mul_dotProduct_fluxDiffRHS (by omega : 2 ≤ P + 1)
    (isFSBPOperator_gll hP) (const_mem_polySubmodule P 1)
    (isEntropyConservativeFlux_ecFlux_math k) hu (fSurfL := fSurfL) (fSurfR := fSurfR)
  have hlow := sum_subcellFVRHS_entropy_le (by omega : 2 ≤ P + 1) (gllRefWeights_pos hP)
    hES fSurfL fSurfR hu
  simp only [Nat.add_sub_cancel] at hhigh hlow
  simp only [subcellBlendedRHS_def, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  let rhs := (fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars (u ⟨P, by omega⟩) -
      mathEntropyVars (u ⟨P, by omega⟩) ⬝ᵥ fSurfR) -
    (fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars (u ⟨0, by omega⟩) -
      mathEntropyVars (u ⟨0, by omega⟩) ⬝ᵥ fSurfL)
  have h1 : (∑ i : Fin (P + 1), gllRefWeights P i * ((1 - α) * (mathEntropyVars (u i) ⬝ᵥ
      fluxDiffRHS (gllRefWeights P) (gllDiffMatrix P) (consFlux k) (ecFlux k)
        fSurfL fSurfR u i))) = (1 - α) * rhs := by
    dsimp only [rhs]; rw [← hhigh, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin (P + 1), gllRefWeights P i * (α * (mathEntropyVars (u i) ⬝ᵥ
      subcellFVRHS (gllRefWeights P) fLow fSurfL fSurfR u i))) =
      α * (∑ i : Fin (P + 1), gllRefWeights P i * (mathEntropyVars (u i) ⬝ᵥ
        subcellFVRHS (gllRefWeights P) fLow fSurfL fSurfR u i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  have hconv := add_le_add (le_refl ((1 - α) * rhs)) (mul_le_mul_of_nonneg_left hlow hα.1)
  linarith

/-- Multi-element **discrete mass conservation** for the Hennemann subcell blended DGSEM–FV
scheme (`coupledBlendedRusanovRHS`) for **all** element blending factors `α : Fin K → ℝ`. -/
theorem hasDerivAt_totalDiscreteMass_coupled_blended {d K P : ℕ} (k : Fin d)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ) (α : Fin K → ℝ)
    {fBdyL fBdyR : Fin (d + 1) → ℝ}
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledBlendedRusanovRHS k lamMax α fBdyL fBdyR (w t) elem i) t) :
    HasDerivAt (fun τ ↦ totalDiscreteMass (fun _ ↦ gllRefWeights P) (w τ)) (fBdyL - fBdyR) t := by
  have helem : ∀ elem : Fin K, HasDerivAt (fun τ ↦ discreteMass (gllRefWeights P) (w τ elem))
      (coupledSurfaceFluxLeft (rusanovECFlux k lamMax) fBdyL (w t) elem -
        coupledSurfaceFluxRight (rusanovECFlux k lamMax) fBdyR (w t) elem) t := fun elem ↦ by
    rw [← sum_gll_blended_mass hP k (α elem) (rusanovECFlux k lamMax) _ _ (hw elem)]
    exact hasDerivAt_discreteMass (hode elem)
  have htot : HasDerivAt (fun τ ↦ totalDiscreteMass (fun _ ↦ gllRefWeights P) (w τ))
      (∑ elem : Fin K, (coupledSurfaceFluxLeft (rusanovECFlux k lamMax) fBdyL (w t) elem -
        coupledSurfaceFluxRight (rusanovECFlux k lamMax) fBdyR (w t) elem)) t := by
    rw [hasDerivAt_pi]; intro c
    simpa only [totalDiscreteMass_def, Finset.sum_apply] using
      HasDerivAt.fun_sum (u := Finset.univ) fun elem _ ↦ hasDerivAt_pi.mp (helem elem) c
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n + 1 := ⟨K - 1, by omega⟩
  have htele := sum_fin_succ_tele (coupledSurfaceFluxLeft (rusanovECFlux k lamMax) fBdyL (w t))
    (coupledSurfaceFluxRight (rusanovECFlux k lamMax) fBdyR (w t)) fun j ↦ by
      rw [show j.castSucc = (⟨j.1, by omega⟩ : Fin (n + 1)) from Fin.ext rfl,
        show j.succ = (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) from Fin.ext rfl]
      exact coupledSurfaceFluxRight_eq_coupledSurfaceFluxLeft
        (rusanovECFlux k lamMax) fBdyL fBdyR (w t) j
  rw [show (0 : Fin (n + 1)) = ⟨0, hK⟩ from rfl,
    show Fin.last n = (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) from rfl,
    coupledSurfaceFluxLeft_zero hK, coupledSurfaceFluxRight_last hK] at htele
  rwa [htele] at htot

/-- General multi-element **semi-discrete entropy stability** of `coupledBlendedRusanovRHS` for
all blending factors `α elem ∈ [0, 1]` and `0 ≤ lamMax`. -/
theorem deriv_totalDiscreteEntropy_coupled_blended_le {d K P : ℕ} (k : Fin d)
    {lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax wL wR)
    {α : Fin K → ℝ} (hα : ∀ elem, α elem ∈ Set.Icc (0 : ℝ) 1)
    {fBdyL fBdyR : Fin (d + 1) → ℝ}
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledBlendedRusanovRHS k lamMax α fBdyL fBdyR (w t) elem i) t) :
    deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy (w τ)) t ≤
      (fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (rightBoundaryState (w t ⟨K - 1, by omega⟩)) -
        mathEntropyVars (rightBoundaryState (w t ⟨K - 1, by omega⟩)) ⬝ᵥ fBdyR) -
       (fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (leftBoundaryState (w t ⟨0, hK⟩)) -
        mathEntropyVars (leftBoundaryState (w t ⟨0, hK⟩)) ⬝ᵥ fBdyL) +
       ∑ j : Fin (K - 1),
         interfaceEntropyProd (consFlux k) (mathEntropyFlux k) mathEntropyVars
           (rusanovECFlux k lamMax)
           (rightBoundaryState (w t ⟨j.1, by omega⟩))
           (leftBoundaryState (w t ⟨j.1 + 1, by omega⟩)) := by
  have hES := isEntropyStableFlux_rusanovECFlux k hlam
  let a : Fin K → ℝ := fun elem ↦
    fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
        (leftBoundaryState (w t elem)) -
      mathEntropyVars (leftBoundaryState (w t elem)) ⬝ᵥ
        coupledSurfaceFluxLeft (rusanovECFlux k lamMax) fBdyL (w t) elem
  let b : Fin K → ℝ := fun elem ↦
    fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
        (rightBoundaryState (w t elem)) -
      mathEntropyVars (rightBoundaryState (w t elem)) ⬝ᵥ
        coupledSurfaceFluxRight (rusanovECFlux k lamMax) fBdyR (w t) elem
  have htot :
      HasDerivAt (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy (w τ))
        (∑ elem : Fin K, ∑ i : Fin (P + 1), gllRefWeights P i * (mathEntropyVars (w t elem i) ⬝ᵥ
          coupledBlendedRusanovRHS k lamMax α fBdyL fBdyR (w t) elem i)) t := by
    simpa only [totalDiscreteEntropy_def] using HasDerivAt.fun_sum fun elem _ ↦
      hasDerivAt_discreteEntropy (hode elem) (fun i ↦ differentiableAt_mathEntropy (hw elem i))
        (fun i v ↦ fderiv_mathEntropy (hw elem i) v)
  rw [htot.deriv]
  refine (Finset.sum_le_sum (g := fun elem ↦ b elem - a elem) fun elem _ ↦ ?_).trans_eq ?_
  · simpa only [a, b, coupledBlendedRusanovRHS_def,
      leftBoundaryState_of_pos (by omega : 0 < P + 1),
      rightBoundaryState_of_pos (by omega : 0 < P + 1), Nat.add_sub_cancel] using
      sum_gll_blended_entropy_le hP k (hα elem) hES
        (coupledSurfaceFluxLeft (rusanovECFlux k lamMax) fBdyL (w t) elem)
        (coupledSurfaceFluxRight (rusanovECFlux k lamMax) fBdyR (w t) elem) (hw elem)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n + 1 := ⟨K - 1, by omega⟩
    rw [sum_fin_succ_split a b]
    have ha0 : a 0 = fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (leftBoundaryState (w t ⟨0, hK⟩)) -
        mathEntropyVars (leftBoundaryState (w t ⟨0, hK⟩)) ⬝ᵥ fBdyL := by
      simp only [a, show (0 : Fin (n + 1)) = ⟨0, hK⟩ from rfl, coupledSurfaceFluxLeft_zero hK]
    have hbn : b (Fin.last n) = fluxPotential (consFlux k) (mathEntropyFlux k) mathEntropyVars
          (rightBoundaryState (w t ⟨n + 1 - 1, by omega⟩)) -
        mathEntropyVars (rightBoundaryState (w t ⟨n + 1 - 1, by omega⟩)) ⬝ᵥ fBdyR := by
      simp only [b, show Fin.last n = (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) from rfl,
        coupledSurfaceFluxRight_last hK]
    rw [ha0, hbn]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : j.castSucc = (⟨j.1, by omega⟩ : Fin (n + 1)) := Fin.ext rfl
    have hs : j.succ = (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) := Fin.ext rfl
    have hj_eq := coupledSurfaceFluxRight_eq_coupledSurfaceFluxLeft
      (rusanovECFlux k lamMax) fBdyL fBdyR (w t) j
    have hj_val : coupledSurfaceFluxRight (rusanovECFlux k lamMax) fBdyR (w t) j.castSucc =
        rusanovECFlux k lamMax (rightBoundaryState (w t ⟨j.1, by omega⟩))
          (leftBoundaryState (w t ⟨j.1 + 1, by omega⟩)) := by
      rw [hc, coupledSurfaceFluxRight_of_lt (fun _ ↦ by omega),
        rightBoundaryState_of_pos (by omega : 0 < P + 1),
        leftBoundaryState_of_pos (by omega : 0 < P + 1)]
    dsimp only [a, b]; rw [← show coupledSurfaceFluxRight (rusanovECFlux k lamMax) fBdyR (w t)
      j.castSucc = coupledSurfaceFluxLeft (rusanovECFlux k lamMax) fBdyL (w t) j.succ from by
        rw [hc, hs]; exact hj_eq, hj_val, hc, hs, interfaceEntropyProd_apply]

/-- Convex-combination **semi-discrete mathematical entropy stability** (`deriv ≤ 0`) under weak
periodic boundary coupling (`α elem ∈ [0, 1]`, `0 ≤ lamMax`). -/
theorem deriv_totalDiscreteEntropy_coupled_blended_wrapPeriodic_nonpos {d K P : ℕ} (k : Fin d)
    {lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax wL wR)
    {α : Fin K → ℝ} (hα : ∀ elem, α elem ∈ Set.Icc (0 : ℝ) 1)
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledBlendedRusanovRHS k lamMax α
        (rusanovECFlux k lamMax (rightBoundaryState (w t ⟨K - 1, by omega⟩))
          (leftBoundaryState (w t ⟨0, hK⟩)))
        (rusanovECFlux k lamMax (rightBoundaryState (w t ⟨K - 1, by omega⟩))
          (leftBoundaryState (w t ⟨0, hK⟩)))
        (w t) elem i) t) :
    deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) mathEntropy (w τ)) t ≤ 0 := by
  have hbal := deriv_totalDiscreteEntropy_coupled_blended_le k hlam hα hK hP hw hode
  have hES := isEntropyStableFlux_rusanovECFlux k hlam
  have hiface : ∑ j : Fin (K - 1), interfaceEntropyProd (consFlux k) (mathEntropyFlux k)
      mathEntropyVars (rusanovECFlux k lamMax) (rightBoundaryState (w t ⟨j.1, by omega⟩))
      (leftBoundaryState (w t ⟨j.1 + 1, by omega⟩)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ interfaceEntropyProd_nonpos_of_isEntropyStable hES
      (by rw [rightBoundaryState_of_pos (by omega : 0 < P + 1)]; exact hw _ _)
      (by rw [leftBoundaryState_of_pos (by omega : 0 < P + 1)]; exact hw _ _)
  have hbdy := interfaceEntropyProd_nonpos_of_isEntropyStable hES
    (uL := rightBoundaryState (w t ⟨K - 1, by omega⟩))
    (uR := leftBoundaryState (w t ⟨0, hK⟩))
    (by rw [rightBoundaryState_of_pos (by omega : 0 < P + 1)]; exact hw ⟨K - 1, by omega⟩ _)
    (by rw [leftBoundaryState_of_pos (by omega : 0 < P + 1)]; exact hw ⟨0, hK⟩ _)
  rw [interfaceEntropyProd_apply] at hbdy; linarith

/-- Convex-combination **semi-discrete physical entropy increase** (`0 ≤ deriv`) under weak
periodic boundary coupling (`α elem ∈ [0, 1]`, `0 ≤ lamMax`). -/
theorem nonneg_deriv_totalDiscreteEntropy_coupled_blended_wrapPeriodic_phys {d K P : ℕ} (k : Fin d)
    {lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax wL wR)
    {α : Fin K → ℝ} (hα : ∀ elem, α elem ∈ Set.Icc (0 : ℝ) 1)
    {w : ℝ → Fin K → Fin (P + 1) → Fin (d + 1) → ℝ} {t : ℝ}
    (hK : 0 < K) (hP : 1 ≤ P) (hw : ∀ elem i, w t elem i ∈ consAdmissibleSet d)
    (hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i)
      (coupledBlendedRusanovRHS k lamMax α
        (rusanovECFlux k lamMax (rightBoundaryState (w t ⟨K - 1, by omega⟩))
          (leftBoundaryState (w t ⟨0, hK⟩)))
        (rusanovECFlux k lamMax (rightBoundaryState (w t ⟨K - 1, by omega⟩))
          (leftBoundaryState (w t ⟨0, hK⟩)))
        (w t) elem i) t) :
    0 ≤ deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights P) physEntropy (w τ)) t :=
  nonneg_deriv_of_neg_nonpos (funext fun τ ↦ by
      simp [totalDiscreteEntropy_def, discreteEntropy_def, mathEntropy_apply,
        Finset.sum_neg_distrib])
    (deriv_totalDiscreteEntropy_coupled_blended_wrapPeriodic_nonpos k hlam hα hK hP hw hode)

end SubcellBlending

section Witnesses

/-- **Shock indicator witness** (`d = 2, 3`): `consShockIndicator witnessConsState2D = 3` and
`consShockIndicator witnessConsState3D = 5`. -/
theorem witness_shockIndicator_2D_3D :
    consShockIndicator witnessConsState2D = 3 ∧ consShockIndicator witnessConsState3D = 5 := by
  have h2 : lorentzFactor witnessPrimVel2D = 3 := by
    have hn : ‖witnessPrimVel2D‖ ^ 2 = 8 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [lorentzFactor_apply, hn, show (1 + 8 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : lorentzFactor witnessPrimVel3D = 5 := by
    have hn : ‖witnessPrimVel3D‖ ^ 2 = 24 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    rw [lorentzFactor_apply, hn, show (1 + 24 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [witnessConsState2D_def, witnessConsState3D_def, consShockIndicator_primToCons one_pos,
    consShockIndicator_primToCons one_pos, h2, h3]
  norm_num

/-- **Sharpness witness for out-of-range blending factor `α = -1 ∉ [0, 1]`**: violates
semi-discrete mathematical entropy stability (`0 < deriv`). -/
theorem witness_sharpness_blended_negAlpha :
    let u₀ : Fin 1 → Fin 2 → Fin 3 → ℝ :=
      fun _ i ↦ if i = 0 then primToCons 1 0 else witnessConsState2D
    let fBdy := ecFlux 0 (rightBoundaryState (u₀ 0)) (leftBoundaryState (u₀ 0))
    let rhs := coupledBlendedRusanovRHS 0 (fun _ _ ↦ 1) (fun _ ↦ -1) fBdy fBdy u₀
    let w : ℝ → Fin 1 → Fin 2 → Fin 3 → ℝ := fun τ elem i ↦ u₀ elem i + τ • rhs elem i
    0 < deriv (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights 1) mathEntropy (w τ)) 0 := by
  intro u₀ fBdy rhs w
  have hw₀ : primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) ∈ consAdmissibleSet 2 :=
    primToCons_mem_consAdmissibleSet one_pos 0
  have hw₁ : witnessConsState2D ∈ consAdmissibleSet 2 := witness_2D_admissible.2.1
  have hw_adm : ∀ elem i, w 0 elem i ∈ consAdmissibleSet 2 := fun elem i ↦ by
    simp only [w, zero_smul, add_zero, u₀]; split_ifs <;> assumption
  have hode : ∀ elem i, HasDerivAt (fun τ ↦ w τ elem i) (rhs elem i) 0 := fun elem i ↦ by
    have hid : HasDerivAt (fun τ : ℝ ↦ τ) 1 0 := hasDerivAt_id 0
    simpa only [one_smul] using (hid.smul_const (rhs elem i)).const_add (u₀ elem i)
  have htot :
      HasDerivAt (fun τ ↦ totalDiscreteEntropy (fun _ ↦ gllRefWeights 1) mathEntropy (w τ))
        (∑ i : Fin 2, gllRefWeights 1 i * (mathEntropyVars (u₀ 0 i) ⬝ᵥ rhs 0 i)) 0 := by
    have h0 : ∀ elem i, w 0 elem i = u₀ elem i := fun elem i ↦ by simp [w]
    simpa only [totalDiscreteEntropy_def, Fin.sum_univ_one, h0] using
      hasDerivAt_discreteEntropy (hode 0) (fun i ↦ differentiableAt_mathEntropy (hw_adm 0 i))
        (fun i v ↦ fderiv_mathEntropy (hw_adm 0 i) v)
  rw [htot.deriv]
  have hL0 : leftBoundaryState (u₀ 0) = primToCons 1 0 := by
    rw [leftBoundaryState_of_pos (by omega : 0 < 2)]; simp [u₀]
  have hR0 : rightBoundaryState (u₀ 0) = witnessConsState2D := by
    rw [rightBoundaryState_of_pos (by omega : 0 < 2)]; simp [u₀]
  have hfL : coupledSurfaceFluxLeft (rusanovECFlux 0 (fun _ _ ↦ 1)) fBdy u₀ 0 = fBdy :=
    coupledSurfaceFluxLeft_zero (by omega) _ _ _
  have hfR : coupledSurfaceFluxRight (rusanovECFlux 0 (fun _ _ ↦ 1)) fBdy u₀ 0 = fBdy :=
    coupledSurfaceFluxRight_last (by omega) _ _ _
  have hu_elem : ∀ i : Fin 2, u₀ 0 i ∈ consAdmissibleSet 2 := fun i ↦ by
    dsimp only [u₀]; split_ifs <;> assumption
  have hhigh := sum_weight_mul_dotProduct_fluxDiffRHS (by omega : 2 ≤ 1 + 1)
    (isFSBPOperator_gll (by omega)) (const_mem_polySubmodule 1 1)
    (isEntropyConservativeFlux_ecFlux_math 0) hu_elem (fSurfL := fBdy) (fSurfR := fBdy)
  have hfBdy' : fBdy = ecFlux 0 witnessConsState2D (primToCons 1 0) := by
    dsimp only [fBdy]; rw [hR0, hL0]
  have hbdy_zero :
      (fluxPotential (consFlux 0) (mathEntropyFlux 0) mathEntropyVars (u₀ 0 ⟨1, by omega⟩) -
        mathEntropyVars (u₀ 0 ⟨1, by omega⟩) ⬝ᵥ fBdy) -
      (fluxPotential (consFlux 0) (mathEntropyFlux 0) mathEntropyVars (u₀ 0 ⟨0, by omega⟩) -
        mathEntropyVars (u₀ 0 ⟨0, by omega⟩) ⬝ᵥ fBdy) = 0 := by
    have hu0 : u₀ 0 ⟨0, by omega⟩ = primToCons 1 0 := by simp [u₀]
    have hu1 : u₀ 0 ⟨1, by omega⟩ = witnessConsState2D := by simp [u₀]
    rw [hu0, hu1, hfBdy', ← interfaceEntropyProd_apply]
    exact interfaceEntropyProd_eq_zero_of_isEntropyConservative
      (isEntropyConservativeFlux_ecFlux_math 0) hw₁ hw₀
  rw [hbdy_zero] at hhigh
  have hω_eq : gllRefWeights 1 0 = 1 ∧ gllRefWeights 1 1 = 1 := by
    have hsum := sum_gllRefWeights (by omega : 1 ≤ 1)
    have hd0 := sum_gllDiffMatrix_row 1 0
    rw [Fin.sum_univ_two] at hsum hd0
    have h00 := congrFun (congrFun (gll_sbp_identity (P := 1) le_rfl) 0) 0
    simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
      sbpBoundaryOp_apply_of_two_le (by omega : 2 ≤ 1 + 1), Fin.val_zero, ↓reduceIte] at h00
    have hx0 := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 1)
      (p := (Polynomial.X : Polynomial ℝ)) Polynomial.natDegree_X_le) 0
    simp only [Matrix.mulVec, dotProduct, Polynomial.eval_X, Polynomial.derivative_X,
      Polynomial.eval_one] at hx0
    rw [Fin.sum_univ_two, gllRefNodes_zero, show (1 : Fin 2) = Fin.last 1 from rfl,
      gllRefNodes_last le_rfl, show Fin.last 1 = (1 : Fin 2) from rfl] at hx0
    have hd00 : gllDiffMatrix 1 0 0 = -1 / 2 := by linarith
    rw [hd00] at h00
    exact ⟨by linarith, by linarith⟩
  have hω0 : gllRefWeights 1 0 = 1 := hω_eq.1
  have hω1 : gllRefWeights 1 1 = 1 := hω_eq.2
  have hlow : (∑ i : Fin 2, gllRefWeights 1 i * (mathEntropyVars (u₀ 0 i) ⬝ᵥ
      subcellFVRHS (gllRefWeights 1) (rusanovECFlux 0 (fun _ _ ↦ 1)) fBdy fBdy (u₀ 0) i)) < 0 := by
    rw [Fin.sum_univ_two]
    simp only [subcellFVRHS_def, hω0, hω1, inv_one, one_smul, one_mul, Fin.val_zero, Fin.val_one,
      ↓reduceDIte, zero_ne_one, one_ne_zero, Nat.add_sub_cancel]
    have hu0 : u₀ 0 0 = primToCons 1 0 := by simp [u₀]
    have hu1 : u₀ 0 1 = witnessConsState2D := by simp [u₀]
    rw [show (⟨0 + 1, by omega⟩ : Fin 2) = 1 from rfl,
      show (⟨1 - 1, by omega⟩ : Fin 2) = 0 from rfl, hu0, hu1, hfBdy']
    have hec : (mathEntropyVars witnessConsState2D - mathEntropyVars (primToCons 1 0)) ⬝ᵥ
        ecFlux 0 witnessConsState2D (primToCons 1 0) =
        fluxPotential (consFlux 0) (mathEntropyFlux 0) mathEntropyVars witnessConsState2D -
          fluxPotential (consFlux 0) (mathEntropyFlux 0) mathEntropyVars (primToCons 1 0) :=
      (isEntropyConservativeFlux_ecFlux_math 0).tadmor_eq hw₁ hw₀
    have hrus := (witness_2D_rusanovECFlux_dissipation 0).2.2.2
    rw [interfaceEntropyProd_apply] at hrus
    simp only [dotProduct_sub, sub_dotProduct] at hec ⊢
    linarith
  have hsplit : (∑ i : Fin 2, gllRefWeights 1 i * (mathEntropyVars (u₀ 0 i) ⬝ᵥ rhs 0 i)) =
      2 * 0 + (-1) * (∑ i : Fin 2, gllRefWeights 1 i * (mathEntropyVars (u₀ 0 i) ⬝ᵥ
        subcellFVRHS (gllRefWeights 1) (rusanovECFlux 0 (fun _ _ ↦ 1)) fBdy fBdy (u₀ 0) i)) := by
    simp only [rhs, coupledBlendedRusanovRHS_def, subcellBlendedRHS_def, hfL, hfR, dotProduct_add,
      dotProduct_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [← hhigh, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]; linarith

end Witnesses

end Papers.arxiv_2508_21427
