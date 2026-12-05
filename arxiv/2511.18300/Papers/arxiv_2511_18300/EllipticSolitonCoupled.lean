module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying-ying Sun, Da-jun Zhang, Frank Nijhoff,
   "Elliptic solutions of the lattice CKP equation and its elliptic direct linearisation
   scheme", arXiv:2511.18300 (v1), https://arxiv.org/abs/2511.18300v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18300.EllipticSolitonDynamics

/-!
# Elliptic Soliton Coupled $(u, v, s)$ System and Three-Parameter $s$-Shift

This module bridges Section 3.1–3.2's coupled equations to the concrete elliptic $N$-soliton
solution of Section 4 in `arXiv:2511.18300v1` (`Ell-CKP.tex`):

* Proving direction-permutation and sign-reversal symmetries for `solitonU`, `solitonV`, and
  `solitonS`.
* Proving Section 3.1's three-parameter relation (`\eqref{eq:S-dyna-pqr-2}`) directly on
  `solitonS` and `solitonTau` (`solitonTau_three_param_pqr_eq`) via `solitonS_shiftN`,
  `solitonS_shiftN_delta`, `solitonTau_unshiftN`, and `hKernel_three_param_id`.
* Proving the backward shift relation for `solitonV` (`solitonV_unshiftN_neg_delta`) and
  deriving all three lattice directions of Section 3.2's coupled $(u, v, s)$ system
  (`\eqref{eq:uvssyst}`) unconditionally on `solitonU`, `solitonV`, and `solitonS` by
  instantiating `coupledUVSSystem_{first,second,third}_dir`.

## Source correspondence

* `Ell-CKP.tex`:
  - Section 3.1 (`\eqref{eq:S-dyna-pqr-2}`): `solitonTau_three_param_pqr_eq`.
  - Section 3.2 (`\eqref{eq:uvssyst}`): `solitonV_unshiftN_neg_delta`,
    `soliton_coupledUVSSystem_{first,second,third}_dir`.

## Formalization Notes

* In `Ell-CKP.tex`, Section 3.1 (`\eqref{eq:S-dyna-pqr-2}`) and
  Section 3.2 (`\eqref{eq:uvssyst}`), several intermediate terms carry printed `+` signs instead
  of `-`; see `README.md#formalization-notes` and `ErrataWitnesses.lean`.
-/

public section

noncomputable section

open Complex Matrix PeriodPair

namespace Papers.arxiv_2511_18300

/-! ### Private permutation & reversal symmetries for `solitonU`, `solitonV`, and `solitonS` -/

private lemma ckpLeftFactor_neg_param (L : PeriodPair) (p κ : ℂ) :
    ckpLeftFactor L (-p) κ = (ckpLeftFactor L p κ)⁻¹ := by
  rw [ckpLeftFactor_def, ckpLeftFactor_def, inv_div]
  have h1 : lamePhi L (-p) κ = -lamePhi L p (-κ) := by
    simpa [neg_neg] using lamePhi_neg_neg L p (-κ)
  have h2 : lamePhi L (-p) (-κ) = -lamePhi L p κ := lamePhi_neg_neg L p κ
  rw [h1, h2, neg_div_neg_eq]

private lemma solitonPWF_neg_delta (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L (-δ) ε ν κ ρ₀ (-n) m l = solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF_def, ckpLeftFactor_neg_param, _root_.inv_zpow, _root_.zpow_neg, inv_inv]

private lemma ckpParam_neg_delta (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ (-δ) ε ν (-n) m l = ckpParam ξ₀ δ ε ν n m l := by
  simp only [ckpParam_def]; push_cast; ring

private lemma solitonCauchyMatrix_neg_delta {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ (-δ) ε ν κ ρ₀ (-n) m l =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_neg_delta, ckpParam_neg_delta]

private lemma solitonVecR_neg_delta {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) (i : Fin N) :
    solitonVecR L ξ₀ (-δ) ε ν κ ρ₀ (-n) m l i = solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i := by
  simp only [solitonVecR_def, solitonPWF_neg_delta, ckpParam_neg_delta]

private lemma solitonV_neg_delta {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonV L ξ₀ (-δ) ε ν κ ρ₀ A α (-n) m l =
      solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l := by
  simp only [solitonV_def, solitonVecR_neg_delta, solitonCauchyMatrix_neg_delta, ckpParam_neg_delta]

private lemma solitonS_neg_delta' {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonS L ξ₀ (-δ) ε ν κ ρ₀ A α β (-n) m l =
      solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l := by
  simp only [solitonS_def, solitonVecR_neg_delta, solitonCauchyMatrix_neg_delta, ckpParam_neg_delta]

private lemma solitonPWF_swapNM' (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L ε δ ν κ ρ₀ m n l = solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF_def]; ring

private lemma solitonPWF_swapNL' (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L ν ε δ κ ρ₀ l m n = solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF_def]; ring

private lemma ckpParam_swapNM' (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ ε δ ν m n l = ckpParam ξ₀ δ ε ν n m l := by
  simp only [ckpParam_def]; ring

private lemma ckpParam_swapNL' (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ ν ε δ l m n = ckpParam ξ₀ δ ε ν n m l := by
  simp only [ckpParam_def]; ring

private lemma solitonCauchyMatrix_swapNM' {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ ε δ ν κ ρ₀ m n l =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_swapNM', ckpParam_swapNM']

private lemma solitonCauchyMatrix_swapNL' {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ ν ε δ κ ρ₀ l m n =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_swapNL', ckpParam_swapNL']

private lemma solitonU_swapNM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonU L ξ₀ ε δ ν κ ρ₀ A m n l = solitonU L ξ₀ δ ε ν κ ρ₀ A n m l := by
  simp only [solitonU_def, solitonVecR_def, solitonPWF_swapNM', solitonCauchyMatrix_swapNM',
    ckpParam_swapNM']

private lemma solitonU_swapNL {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonU L ξ₀ ν ε δ κ ρ₀ A l m n = solitonU L ξ₀ δ ε ν κ ρ₀ A n m l := by
  simp only [solitonU_def, solitonVecR_def, solitonPWF_swapNL', solitonCauchyMatrix_swapNL',
    ckpParam_swapNL']

private lemma solitonV_swapNM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonV L ξ₀ ε δ ν κ ρ₀ A α m n l = solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l := by
  simp only [solitonV_def, solitonVecR_def, solitonPWF_swapNM', solitonCauchyMatrix_swapNM',
    ckpParam_swapNM']

private lemma solitonV_swapNL {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonV L ξ₀ ν ε δ κ ρ₀ A α l m n = solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l := by
  simp only [solitonV_def, solitonVecR_def, solitonPWF_swapNL', solitonCauchyMatrix_swapNL',
    ckpParam_swapNL']

/-! ### Three-parameter $s$-shift instantiation (`\eqref{eq:S-dyna-pqr-2}`) -/

/-- Exact $N$-soliton version of `sShift_three_param_eps_nu` (`\eqref{eq:S-dyna-pqr-2}`),
proved directly from `solitonS_shiftN`, `solitonS_shiftN_delta`, `solitonTau_unshiftN`, and
`hKernel_three_param_id`. -/
theorem solitonTau_three_param_pqr_eq {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hξδε : ckpParam ξ₀ δ ε ν n m l - δ + ε ∉ L.lattice)
    (hξ2δε : ckpParam ξ₀ δ ε ν n m l - 2 * δ + ε ∉ L.lattice)
    (hξδν : ckpParam ξ₀ δ ε ν n m l - δ + ν ∉ L.lattice)
    (hξ2δν : ckpParam ξ₀ δ ε ν n m l - 2 * δ + ν ∉ L.lattice)
    (hξεν : ckpParam ξ₀ δ ε ν n m l + ε + ν ∉ L.lattice)
    (hξ2δεν : ckpParam ξ₀ δ ε ν n m l - 2 * δ + ε + ν ∉ L.lattice)
    (hξε : ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice)
    (hξν : ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hξεκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + ε + κ i ∉ L.lattice)
    (hξ2δεκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + ε + κ i ∉ L.lattice)
    (hξνκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + ν + κ i ∉ L.lattice)
    (hξ2δνκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + ν + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (1 - hKernel L (ξ - 2 * δ) ε δ * solitonS L ξ₀ δ ε ν κ ρ₀ A ε δ (n + 1) m l) *
        (1 - hKernel L (ξ - 2 * δ) δ ν * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν (n + 1) m l) *
        (solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l) -
      (hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
        (hKernel L (ξ - 2 * δ) ε ν * hKernel L (ξ - 2 * δ) δ δ) *
        (1 - hKernel L (ξ - 2 * δ) ε ν * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν (n + 1) m l) -
      (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
        (hKernel L ξ ε ν * hKernel L ξ (-δ) (-δ)) *
        (1 - hKernel L ξ ε ν * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν n m l) = 0 := by
  intro ξ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hτ0 : solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l ≠ 0 := hdet.ne_zero
  have hτ1 : solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l ≠ 0 := hdet_shift.ne_zero
  have hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
      (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring])]
    exact div_ne_zero (mul_ne_zero
      (lamePhi_ne_zero L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring]))
      (lamePhi_ne_zero L hnδ hnδ
        (by rw [show -δ + -δ = -(2 * δ) by ring, L.lattice.neg_mem_iff]; exact h2δ)))
      (lamePhi_ne_zero L (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
        (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring]))
  have hh_en : hKernel L ξ ε ν ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ hε hξε hν hξεν]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ hν hξν)
      (lamePhi_ne_zero L hε hν hεν)) (lamePhi_ne_zero L hξε hν hξεν)
  have hh_en_shift : hKernel L (ξ - 2 * δ) ε ν ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ2δ hε hξ2δε hν hξ2δεν]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ hν hξ2δν)
      (lamePhi_ne_zero L hε hν hεν)) (lamePhi_ne_zero L hξ2δε hν hξ2δεν)
  have hS_ed := solitonS_shiftN L ξ₀ δ ε ν ε ν κ ρ₀ A hA n m l hδ h2δ hε hν
    hξ hξδ hξ2δ hξδε hξ2δε hξε hξδν hξ2δν hξν hεδ hενδ hνδ hνnδ
    hκ hκδ hκnδ hκκ hκnε hκnν hξκ hξδκ hξ2δκ hξεκ hξ2δεκ hξνκ hξ2δνκ hdet hdet_shift
  dsimp only at hS_ed
  have hS_dn := solitonS_shiftN_delta L ξ₀ δ ε ν ν κ ρ₀ A hA n m l hδ h2δ hν
    hξ hξδ hξ2δ hξδν hξ2δν hξν hνδ hνnδ hκ hκδ hκnδ hκκ hκnν
    hξκ hξδκ hξ2δκ hξνκ hξ2δνκ hdet hdet_shift
  dsimp only at hS_dn
  have hτ_un := solitonTau_unshiftN L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l hδ h2δ
    (by rwa [ckpParam_shiftN])
    (by rw [ckpParam_shiftN, show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ)
    (by rw [ckpParam_shiftN, show ξ - 2 * δ + 2 * δ = ξ by ring]; exact hξ)
    hκ hκδ hκnδ hκκ
    (fun i ↦ by rw [ckpParam_shiftN]; exact hξ2δκ i)
    (fun i ↦ by rw [ckpParam_shiftN, show ξ - 2 * δ + δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
    hdet_shift
  dsimp only at hτ_un
  rw [add_sub_cancel_right, ckpParam_shiftN] at hτ_un
  have hS_dn_ratio :
      (1 - hKernel L (ξ - 2 * δ) ε δ * solitonS L ξ₀ δ ε ν κ ρ₀ A ε δ (n + 1) m l) *
        (1 - hKernel L (ξ - 2 * δ) δ ν * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν (n + 1) m l) *
        (solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l) =
      (1 - hKernel L (ξ - 2 * δ) ε δ * solitonS L ξ₀ δ ε ν κ ρ₀ A ε δ (n + 1) m l) *
        (1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l) := by
    have hmul_eq : solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l *
          (1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l) =
        (1 - hKernel L (ξ - 2 * δ) δ ν * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν (n + 1) m l) *
          solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l := by
      rw [hτ_un]
      have hS_dn' : 1 - hKernel L (ξ - 2 * δ) δ ν *
          solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν (n + 1) m l =
          (1 - hKernel L (ξ - 2 * δ) δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l) *
            (1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l) := by
        dsimp only [ξ]; linear_combination -hS_dn
      rw [hS_dn']; ring
    field_simp [hτ0]
    dsimp only [ξ] at hmul_eq ⊢
    have hm2 : (1 - hKernel L (ξ - 2 * δ) ε δ * solitonS L ξ₀ δ ε ν κ ρ₀ A ε δ (n + 1) m l) *
        ((1 - hKernel L (ξ - 2 * δ) δ ν * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν (n + 1) m l) *
          solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l) =
        (1 - hKernel L (ξ - 2 * δ) ε δ * solitonS L ξ₀ δ ε ν κ ρ₀ A ε δ (n + 1) m l) *
          (solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l *
            (1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l)) := by
      rw [hmul_eq]
    dsimp only [ξ] at hm2
    linear_combination hm2
  have hid := hKernel_three_param_id L hξ hξδ hξ2δ hδ h2δ hε hν hεν hξε hξν hξδε hξ2δε
    hξδν hξ2δν hξεν hξ2δεν hεδ hενδ hνδ hνnδ
  have hprod : (1 - hKernel L (ξ - 2 * δ) ε δ *
        solitonS L ξ₀ δ ε ν κ ρ₀ A ε δ (n + 1) m l) *
      (1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l) =
    1 - (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν n m l -
        hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν *
          solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν (n + 1) m l) / hKernel L ξ (-δ) (-δ) := by
    dsimp only [ξ]
    linear_combination hS_ed
  rw [hS_dn_ratio, hprod]
  dsimp only [ξ] at hh_ndnd hh_en hh_en_shift hid ⊢
  rw [hKernel_shift_neg_symm] at hid ⊢
  have hh_dd_ne : hKernel L (ckpParam ξ₀ δ ε ν n m l - 2 * δ) δ δ ≠ 0 := by
    rw [hKernel_shift_neg_symm]; exact neg_ne_zero.mpr hh_ndnd
  field_simp [hh_ndnd, hh_dd_ne, hh_en, hh_en_shift] at hid ⊢
  linear_combination hid

/-! ### Coupled $(u, v_\alpha, v_\beta, s_{\alpha,\beta})$ system (`\eqref{eq:uvssyst}`) -/

/-- Backward $n$-shift relation for `solitonV`:
$v_\beta - \frac{\boldsymbol{h}(\widetilde{\xi},\delta,\beta)}{\boldsymbol{h}(\xi,-\delta,\beta)}
\widetilde{v_\beta} = \boldsymbol{h}(\widetilde{\xi}, \delta, \delta)
\big(s_{-\delta,\beta} - \frac{1}{\boldsymbol{h}(\xi, -\delta, \beta)}\big)\widetilde{v_\delta}$. -/
theorem solitonV_unshiftN_neg_delta {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hβ : β ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hξδβ : ckpParam ξ₀ δ ε ν n m l - δ + β ∉ L.lattice)
    (hξ2δβ : ckpParam ξ₀ δ ε ν n m l - 2 * δ + β ∉ L.lattice)
    (hξβ : ckpParam ξ₀ δ ε ν n m l + β ∉ L.lattice)
    (hβδ : β + δ ∉ L.lattice) (hβnδ : β - δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκβ : ∀ i : Fin N, κ i + β ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hξβκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + β + κ i ∉ L.lattice)
    (hξ2δβκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + β + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonV L ξ₀ δ ε ν κ ρ₀ A β n m l -
        (hKernel L (ξ - 2 * δ) δ β / hKernel L ξ (-δ) β) *
          solitonV L ξ₀ δ ε ν κ ρ₀ A β (n + 1) m l =
      hKernel L (ξ - 2 * δ) δ δ *
        (solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) β n m l - 1 / hKernel L ξ (-δ) β) *
        solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l := by
  intro ξ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hn2δ : 2 * (-δ) ∉ L.lattice := by
    rw [show 2 * (-δ) = -(2 * δ) by ring, L.lattice.neg_mem_iff]; exact h2δ
  have hckp_back : ckpParam ξ₀ (-δ) ε ν (-(n + 1)) m l = ξ - 2 * δ := by
    rw [ckpParam_neg_delta]; simp only [ckpParam_def, ξ]; push_cast; ring
  have h1 := solitonV_shiftN L ξ₀ (-δ) ε ν β κ ρ₀ A hA (-(n + 1)) m l hnδ hn2δ hβ
    (by rw [hckp_back]; exact hξ2δ)
    (by rw [hckp_back, show ξ - 2 * δ - -δ = ξ - δ by ring]; exact hξδ)
    (by rw [hckp_back, show ξ - 2 * δ - 2 * -δ = ξ by ring]; exact hξ)
    (by rw [hckp_back, show ξ - 2 * δ - -δ + β = ξ - δ + β by ring]; exact hξδβ)
    (by rw [hckp_back, show ξ - 2 * δ - 2 * -δ + β = ξ + β by ring]; exact hξβ)
    (by rw [hckp_back]; exact hξ2δβ)
    (by rwa [show β + -δ = β - δ by ring])
    (by rwa [show β - -δ = β + δ by ring])
    hκ (fun i ↦ by rw [sub_neg_eq_add]; exact hκnδ i)
    (fun i ↦ by rw [← sub_eq_add_neg]; exact hκδ i)
    hκκ hκβ
    (fun i ↦ by rw [hckp_back]; exact hξ2δκ i)
    (fun i ↦ by rw [hckp_back, show ξ - 2 * δ - -δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
    (fun i ↦ by rw [hckp_back, show ξ - 2 * δ - 2 * -δ + κ i = ξ + κ i by ring]; exact hξκ i)
    (fun i ↦ by rw [hckp_back]; exact hξ2δβκ i)
    (fun i ↦ by
      rw [hckp_back, show ξ - 2 * δ - 2 * -δ + β + κ i = ξ + β + κ i by ring]
      exact hξβκ i)
    (by rw [solitonCauchyMatrix_neg_delta]; exact hdet_shift)
    (by
      have hidx : -(n + 1) + 1 = -n := by ring
      rw [hidx, solitonCauchyMatrix_neg_delta]; exact hdet)
  dsimp only at h1
  have hidx : -(n + 1) + 1 = -n := by ring
  have hV_id1 : solitonV L ξ₀ (-δ) ε ν κ ρ₀ A β (-(n + 1) + 1) m l =
      solitonV L ξ₀ δ ε ν κ ρ₀ A β n m l := by
    rw [hidx, solitonV_neg_delta]
  have hV_id2 : solitonV L ξ₀ (-δ) ε ν κ ρ₀ A β (-(n + 1)) m l =
      solitonV L ξ₀ δ ε ν κ ρ₀ A β (n + 1) m l := by
    simpa [Int.neg_add] using solitonV_neg_delta L ξ₀ δ ε ν β κ ρ₀ A (n + 1) m l
  have hV_id3 : solitonV L ξ₀ (-δ) ε ν κ ρ₀ A (- -δ) (-(n + 1)) m l =
      solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l := by
    rw [neg_neg]
    simpa [Int.neg_add] using solitonV_neg_delta L ξ₀ δ ε ν δ κ ρ₀ A (n + 1) m l
  have hS_id : solitonS L ξ₀ (-δ) ε ν κ ρ₀ A β (-δ) (-(n + 1) + 1) m l =
      solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) β n m l := by
    rw [hidx, solitonS_neg_delta']
    exact solitonS_symm L ξ₀ δ ε ν κ ρ₀ A hA β (-δ) n m l hdet
  rw [hckp_back, hV_id1, hV_id2, hV_id3, hS_id, neg_neg,
    show ξ - 2 * δ - 2 * -δ = ξ by ring] at h1
  exact h1

/-- Unconditional $N$-soliton verification of the first direction of `\eqref{eq:uvssyst}`
(Section 3.2, line 790), derived via `coupledUVSSystem_first_dir`, `solitonU_shiftN`,
`solitonV_shiftN`, `solitonV_unshiftN_neg_delta`, and `solitonS_shiftN`. -/
theorem soliton_coupledUVSSystem_first_dir {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hα : α ∉ L.lattice) (hβ : β ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hξδα : ckpParam ξ₀ δ ε ν n m l - δ + α ∉ L.lattice)
    (hξ2δα : ckpParam ξ₀ δ ε ν n m l - 2 * δ + α ∉ L.lattice)
    (hξα : ckpParam ξ₀ δ ε ν n m l + α ∉ L.lattice)
    (hξδβ : ckpParam ξ₀ δ ε ν n m l - δ + β ∉ L.lattice)
    (hξ2δβ : ckpParam ξ₀ δ ε ν n m l - 2 * δ + β ∉ L.lattice)
    (hξβ : ckpParam ξ₀ δ ε ν n m l + β ∉ L.lattice)
    (hαδ : α + δ ∉ L.lattice) (hαnδ : α - δ ∉ L.lattice)
    (hβδ : β + δ ∉ L.lattice) (hβnδ : β - δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκα : ∀ i : Fin N, κ i + α ∉ L.lattice)
    (hκβ : ∀ i : Fin N, κ i + β ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hξακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + α + κ i ∉ L.lattice)
    (hξ2δακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + α + κ i ∉ L.lattice)
    (hξβκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + β + κ i ∉ L.lattice)
    (hξ2δβκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + β + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det)
    (hv_nd : solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l ≠ 0)
    (hv_d' : solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l ≠ 0) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let u := solitonU L ξ₀ δ ε ν κ ρ₀ A n m l
    let u' := solitonU L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l
    let v_a := solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l
    let v_a' := solitonV L ξ₀ δ ε ν κ ρ₀ A α (n + 1) m l
    let v_b := solitonV L ξ₀ δ ε ν κ ρ₀ A β n m l
    let v_b' := solitonV L ξ₀ δ ε ν κ ρ₀ A β (n + 1) m l
    let s_ab := solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l
    let s_ab' := solitonS L ξ₀ δ ε ν κ ρ₀ A α β (n + 1) m l
    hKernel L ξ α (-δ) * hKernel L ξ (-δ) β * s_ab -
        hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) δ β * s_ab' -
      ((hKernel L ξ α (-δ) * v_a - hKernel L (ξ - 2 * δ) α δ * v_a') *
        (hKernel L ξ β (-δ) * v_b - hKernel L (ξ - 2 * δ) β δ * v_b')) /
        (u - u' + hKernel L (ξ - 2 * δ) δ δ) =
      hKernel L ξ (-δ) (-δ) := by
  intro ξ u u' v_a v_a' v_b v_b' s_ab s_ab'
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
      (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring])]
    exact div_ne_zero (mul_ne_zero
      (lamePhi_ne_zero L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring]))
      (lamePhi_ne_zero L hnδ hnδ
        (by rw [show -δ + -δ = -(2 * δ) by ring, L.lattice.neg_mem_iff]; exact h2δ)))
      (lamePhi_ne_zero L (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
        (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring]))
  have hh_dd : hKernel L (ξ - 2 * δ) δ δ ≠ 0 := by
    rw [hKernel_shift_neg_symm]; exact neg_ne_zero.mpr hh_ndnd
  have hh_da : hKernel L (ξ - 2 * δ) δ α ≠ 0 := by
    rw [hKernel_comm_right, hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα hδ
      (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα)]
    exact div_ne_zero (mul_ne_zero
      (lamePhi_ne_zero L hξ2δ hδ (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ))
      (lamePhi_ne_zero L hα hδ hαδ))
      (lamePhi_ne_zero L hξ2δα hδ (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα))
  have hh_ndb : hKernel L ξ (-δ) β ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring]) hβ
      (by rwa [show ξ + -δ + β = ξ - δ + β by ring])]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ hβ hξβ)
      (lamePhi_ne_zero L hnδ hβ (by rw [show -δ + β = β - δ by ring]; exact hβnδ)))
      (lamePhi_ne_zero L (by rwa [show ξ + -δ = ξ - δ by ring]) hβ
        (by rwa [show ξ + -δ + β = ξ - δ + β by ring]))
  have h_uv := solitonU_shiftN L ξ₀ δ ε ν κ ρ₀ A hA n m l hδ h2δ hξ hξδ hξ2δ
    hκ hκδ hκnδ hκκ hξκ hξδκ hξ2δκ hdet hdet_shift
  have h_va := solitonV_shiftN L ξ₀ δ ε ν α κ ρ₀ A hA n m l hδ h2δ hα hξ hξδ hξ2δ
    hξδα hξ2δα hξα hαδ hαnδ hκ hκδ hκnδ hκκ hκα hξκ hξδκ hξ2δκ hξακ hξ2δακ hdet hdet_shift
  have h_vb := solitonV_unshiftN_neg_delta L ξ₀ δ ε ν β κ ρ₀ A hA n m l hδ h2δ hβ
    hξ hξδ hξ2δ hξδβ hξ2δβ hξβ hβδ hβnδ hκ hκδ hκnδ hκκ hκβ hξκ hξδκ hξ2δκ hξβκ hξ2δβκ
    hdet hdet_shift
  have h_S := solitonS_shiftN L ξ₀ δ ε ν α β κ ρ₀ A hA n m l hδ h2δ hα hβ
    hξ hξδ hξ2δ hξδα hξ2δα hξα hξδβ hξ2δβ hξβ hαδ hαnδ hβδ hβnδ
    hκ hκδ hκnδ hκκ hκα hκβ hξκ hξδκ hξ2δκ hξακ hξ2δακ hξβκ hξ2δβκ hdet hdet_shift
  exact coupledUVSSystem_first_dir L ξ δ α β u u' v_a v_a' v_b v_b'
    (solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l) (solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l)
    s_ab s_ab' (solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l)
    (solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) β n m l)
    hh_ndnd hh_dd hh_da hh_ndb hv_nd hv_d' h_uv h_va h_vb h_S

/-- Unconditional $N$-soliton verification of the second direction of `\eqref{eq:uvssyst}`
(Section 3.2, line 792). -/
theorem soliton_coupledUVSSystem_second_dir {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice) (hα : α ∉ L.lattice) (hβ : β ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξε : ckpParam ξ₀ δ ε ν n m l - ε ∉ L.lattice)
    (hξ2ε : ckpParam ξ₀ δ ε ν n m l - 2 * ε ∉ L.lattice)
    (hξεα : ckpParam ξ₀ δ ε ν n m l - ε + α ∉ L.lattice)
    (hξ2εα : ckpParam ξ₀ δ ε ν n m l - 2 * ε + α ∉ L.lattice)
    (hξα : ckpParam ξ₀ δ ε ν n m l + α ∉ L.lattice)
    (hξεβ : ckpParam ξ₀ δ ε ν n m l - ε + β ∉ L.lattice)
    (hξ2εβ : ckpParam ξ₀ δ ε ν n m l - 2 * ε + β ∉ L.lattice)
    (hξβ : ckpParam ξ₀ δ ε ν n m l + β ∉ L.lattice)
    (hαε : α + ε ∉ L.lattice) (hαnε : α - ε ∉ L.lattice)
    (hβε : β + ε ∉ L.lattice) (hβnε : β - ε ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκα : ∀ i : Fin N, κ i + α ∉ L.lattice)
    (hκβ : ∀ i : Fin N, κ i + β ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξεκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ε + κ i ∉ L.lattice)
    (hξ2εκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ε + κ i ∉ L.lattice)
    (hξακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + α + κ i ∉ L.lattice)
    (hξ2εακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ε + α + κ i ∉ L.lattice)
    (hξβκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + β + κ i ∉ L.lattice)
    (hξ2εβκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ε + β + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n (m + 1) l).det)
    (hv_ne : solitonV L ξ₀ δ ε ν κ ρ₀ A (-ε) n m l ≠ 0)
    (hv_e' : solitonV L ξ₀ δ ε ν κ ρ₀ A ε n (m + 1) l ≠ 0) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let u := solitonU L ξ₀ δ ε ν κ ρ₀ A n m l
    let u' := solitonU L ξ₀ δ ε ν κ ρ₀ A n (m + 1) l
    let v_a := solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l
    let v_a' := solitonV L ξ₀ δ ε ν κ ρ₀ A α n (m + 1) l
    let v_b := solitonV L ξ₀ δ ε ν κ ρ₀ A β n m l
    let v_b' := solitonV L ξ₀ δ ε ν κ ρ₀ A β n (m + 1) l
    let s_ab := solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l
    let s_ab' := solitonS L ξ₀ δ ε ν κ ρ₀ A α β n (m + 1) l
    hKernel L ξ α (-ε) * hKernel L ξ (-ε) β * s_ab -
        hKernel L (ξ - 2 * ε) α ε * hKernel L (ξ - 2 * ε) ε β * s_ab' -
      ((hKernel L ξ α (-ε) * v_a - hKernel L (ξ - 2 * ε) α ε * v_a') *
        (hKernel L ξ β (-ε) * v_b - hKernel L (ξ - 2 * ε) β ε * v_b')) /
        (u - u' + hKernel L (ξ - 2 * ε) ε ε) =
      hKernel L ξ (-ε) (-ε) := by
  have h := soliton_coupledUVSSystem_first_dir L ξ₀ ε δ ν α β κ ρ₀ A hA m n l
    hε h2ε hα hβ
    (by rw [ckpParam_swapNM']; exact hξ)
    (by rw [ckpParam_swapNM']; exact hξε)
    (by rw [ckpParam_swapNM']; exact hξ2ε)
    (by rw [ckpParam_swapNM']; exact hξεα)
    (by rw [ckpParam_swapNM']; exact hξ2εα)
    (by rw [ckpParam_swapNM']; exact hξα)
    (by rw [ckpParam_swapNM']; exact hξεβ)
    (by rw [ckpParam_swapNM']; exact hξ2εβ)
    (by rw [ckpParam_swapNM']; exact hξβ)
    hαε hαnε hβε hβnε hκ hκε hκnε hκκ hκα hκβ
    (fun i ↦ by rw [ckpParam_swapNM']; exact hξκ i)
    (fun i ↦ by rw [ckpParam_swapNM']; exact hξεκ i)
    (fun i ↦ by rw [ckpParam_swapNM']; exact hξ2εκ i)
    (fun i ↦ by rw [ckpParam_swapNM']; exact hξακ i)
    (fun i ↦ by rw [ckpParam_swapNM']; exact hξ2εακ i)
    (fun i ↦ by rw [ckpParam_swapNM']; exact hξβκ i)
    (fun i ↦ by rw [ckpParam_swapNM']; exact hξ2εβκ i)
    (by rw [solitonCauchyMatrix_swapNM']; exact hdet)
    (by rw [solitonCauchyMatrix_swapNM']; exact hdet_shift)
    (by rw [solitonV_swapNM]; exact hv_ne)
    (by rw [solitonV_swapNM]; exact hv_e')
  simpa only [ckpParam_swapNM', solitonU_swapNM, solitonV_swapNM, solitonS_swapNM] using h

/-- Unconditional $N$-soliton verification of the third direction of `\eqref{eq:uvssyst}`
(Section 3.2, line 794). -/
theorem soliton_coupledUVSSystem_third_dir {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hν : ν ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice) (hα : α ∉ L.lattice) (hβ : β ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξν : ckpParam ξ₀ δ ε ν n m l - ν ∉ L.lattice)
    (hξ2ν : ckpParam ξ₀ δ ε ν n m l - 2 * ν ∉ L.lattice)
    (hξνα : ckpParam ξ₀ δ ε ν n m l - ν + α ∉ L.lattice)
    (hξ2να : ckpParam ξ₀ δ ε ν n m l - 2 * ν + α ∉ L.lattice)
    (hξα : ckpParam ξ₀ δ ε ν n m l + α ∉ L.lattice)
    (hξνβ : ckpParam ξ₀ δ ε ν n m l - ν + β ∉ L.lattice)
    (hξ2νβ : ckpParam ξ₀ δ ε ν n m l - 2 * ν + β ∉ L.lattice)
    (hξβ : ckpParam ξ₀ δ ε ν n m l + β ∉ L.lattice)
    (hαν : α + ν ∉ L.lattice) (hαnν : α - ν ∉ L.lattice)
    (hβν : β + ν ∉ L.lattice) (hβnν : β - ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκν : ∀ i : Fin N, κ i - ν ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκα : ∀ i : Fin N, κ i + α ∉ L.lattice)
    (hκβ : ∀ i : Fin N, κ i + β ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξνκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ν + κ i ∉ L.lattice)
    (hξ2νκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ν + κ i ∉ L.lattice)
    (hξακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + α + κ i ∉ L.lattice)
    (hξ2νακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ν + α + κ i ∉ L.lattice)
    (hξβκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + β + κ i ∉ L.lattice)
    (hξ2νβκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ν + β + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m (l + 1)).det)
    (hv_nn : solitonV L ξ₀ δ ε ν κ ρ₀ A (-ν) n m l ≠ 0)
    (hv_n' : solitonV L ξ₀ δ ε ν κ ρ₀ A ν n m (l + 1) ≠ 0) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let u := solitonU L ξ₀ δ ε ν κ ρ₀ A n m l
    let u' := solitonU L ξ₀ δ ε ν κ ρ₀ A n m (l + 1)
    let v_a := solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l
    let v_a' := solitonV L ξ₀ δ ε ν κ ρ₀ A α n m (l + 1)
    let v_b := solitonV L ξ₀ δ ε ν κ ρ₀ A β n m l
    let v_b' := solitonV L ξ₀ δ ε ν κ ρ₀ A β n m (l + 1)
    let s_ab := solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l
    let s_ab' := solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m (l + 1)
    hKernel L ξ α (-ν) * hKernel L ξ (-ν) β * s_ab -
        hKernel L (ξ - 2 * ν) α ν * hKernel L (ξ - 2 * ν) ν β * s_ab' -
      ((hKernel L ξ α (-ν) * v_a - hKernel L (ξ - 2 * ν) α ν * v_a') *
        (hKernel L ξ β (-ν) * v_b - hKernel L (ξ - 2 * ν) β ν * v_b')) /
        (u - u' + hKernel L (ξ - 2 * ν) ν ν) =
      hKernel L ξ (-ν) (-ν) := by
  have h := soliton_coupledUVSSystem_first_dir L ξ₀ ν ε δ α β κ ρ₀ A hA l m n
    hν h2ν hα hβ
    (by rw [ckpParam_swapNL']; exact hξ)
    (by rw [ckpParam_swapNL']; exact hξν)
    (by rw [ckpParam_swapNL']; exact hξ2ν)
    (by rw [ckpParam_swapNL']; exact hξνα)
    (by rw [ckpParam_swapNL']; exact hξ2να)
    (by rw [ckpParam_swapNL']; exact hξα)
    (by rw [ckpParam_swapNL']; exact hξνβ)
    (by rw [ckpParam_swapNL']; exact hξ2νβ)
    (by rw [ckpParam_swapNL']; exact hξβ)
    hαν hαnν hβν hβnν hκ hκν hκnν hκκ hκα hκβ
    (fun i ↦ by rw [ckpParam_swapNL']; exact hξκ i)
    (fun i ↦ by rw [ckpParam_swapNL']; exact hξνκ i)
    (fun i ↦ by rw [ckpParam_swapNL']; exact hξ2νκ i)
    (fun i ↦ by rw [ckpParam_swapNL']; exact hξακ i)
    (fun i ↦ by rw [ckpParam_swapNL']; exact hξ2νακ i)
    (fun i ↦ by rw [ckpParam_swapNL']; exact hξβκ i)
    (fun i ↦ by rw [ckpParam_swapNL']; exact hξ2νβκ i)
    (by rw [solitonCauchyMatrix_swapNL']; exact hdet)
    (by rw [solitonCauchyMatrix_swapNL']; exact hdet_shift)
    (by rw [solitonV_swapNL]; exact hv_nn)
    (by rw [solitonV_swapNL]; exact hv_n')
  simpa only [ckpParam_swapNL', solitonU_swapNL, solitonV_swapNL, solitonS_swapNL] using h

end Papers.arxiv_2511_18300

end
