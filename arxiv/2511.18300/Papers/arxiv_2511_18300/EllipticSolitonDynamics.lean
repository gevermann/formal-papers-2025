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

public import Papers.arxiv_2511_18300.EllipticSolitonSolutions

/-!
# Elliptic Soliton Direct Linearisation Matrix Bridge and $u, v_\alpha$ Dynamics

This module connects the Section 2.1 matrix direct linearisation (DL) identities and the Section 3.1
dynamical relations to the concrete elliptic $N$-soliton ansatz of Section 4 in `arXiv:2511.18300v1`
(`Ell-CKP.tex`). (See `EllipticSolitonLax` for the coupled
$(u, v, s)$ system `\eqref{eq:uvssyst}` and the general-$\kappa$ Lax triplet.)

## Main definitions

* `Papers.arxiv_2511_18300.solitonMatC`: the $N$-soliton spectral matrix $\boldsymbol{C}$
  (`\eqref{eq:C}`, `\eqref{measure-CKP}`).
* `Papers.arxiv_2511_18300.solitonUMatrix`: the explicit $N$-soliton infinite-matrix entries
  $(\boldsymbol{U}_\xi)_{d, d'}$ (Section 4, lines 876–879).
* `Papers.arxiv_2511_18300.solitonOmegaMatrix`, `Papers.arxiv_2511_18300.solitonPWFDiag`,
  `Papers.arxiv_2511_18300.solitonCouplingC`: the finite-$N$ DL matrix bridge components
  $\boldsymbol{M} = P \boldsymbol{\Omega}_\xi P$ and $\boldsymbol{C}_{\mathrm{DL}} = P A P$.

## Main results

* `Papers.arxiv_2511_18300.solitonMatC_shiftN`: exact shift relation
  `\eqref{eq:CCa-CKP}` for the finite-$N$ soliton matrix $\boldsymbol{C}$.
* `Papers.arxiv_2511_18300.solitonUMatrix_shiftN`: exact dynamical shift relation
  `\eqref{eq:Urel-CKP}` for `solitonUMatrix`.
* `Papers.arxiv_2511_18300.solitonTau_eq_det_dl`,
  `Papers.arxiv_2511_18300.soliton_dl_wave_compact`: identification of `solitonTau` with the DL
  determinant `\eqref{eq:tau}` and instantiation of `dlMatrix_wave_compact`.
* `Papers.arxiv_2511_18300.solitonU_shiftN`, `Papers.arxiv_2511_18300.solitonV_shiftN`,
  `Papers.arxiv_2511_18300.solitonV_diag_shiftN_eq_tau_ratio`: unconditional $N$-soliton proofs
  of `\eqref{eq:uvrel}`, `\eqref{eq:ua-dyna-a}`, and `\eqref{eq:V-dyna-a}` (directly instantiating
  Section 3's `vShift_diag_eq_tau_ratio`).

## Source correspondence

* `Ell-CKP.tex`:
  - Section 2.1 & Section 4 (`\eqref{eq:uk}`, `\eqref{eq:U}`, `\eqref{eq:C}`, lines 876–879):
    `solitonMatC`, `solitonUMatrix`, `solitonUMatrix_zero_zero`, `solitonUMatrix_eq_wave_pairing`,
    `solitonUMatrix_symm`, `solitonTau_eq_det_dl`, `soliton_dl_wave_compact`.
  - Section 3.1 (`\eqref{eq:CCa-CKP}`, `\eqref{eq:Urel-CKP}`, `\eqref{eq:uvrel}`,
    `\eqref{eq:ua-dyna-a}`, `\eqref{eq:V-dyna-a}`): `solitonMatC_shiftN`, `solitonUMatrix_shiftN`,
    `solitonU_shiftN`, `solitonV_shiftN`, `solitonV_diag_shiftN_eq_tau_ratio`.

## Formalization Notes

None (in the equations proved here; see `README.md#formalization-notes` for Section 3.1/3.2/3.3 sign
and subscript
discrepancies).
-/

public section

noncomputable section

open Complex Matrix PeriodPair

namespace Papers.arxiv_2511_18300

/-! ### Soliton spectral matrix $\boldsymbol{C}$ and explicit matrix $\boldsymbol{U}_\xi$ -/

/-- The finite-$N$ measure-reduced matrix $\boldsymbol{C}$ entering `\eqref{eq:C}` and
`\eqref{measure-CKP}`, represented in the $N$-soliton spectral basis as
$C^{\mathrm{sol}}_{d, d'} = \sum_{i,j} \kappa_i^d \rho_{\kappa_i} A_{i,j} \sigma_{\kappa_j}
\kappa_j^{d'}$. -/
def solitonMatC {N : ℕ} (L : PeriodPair) (δ ε ν : ℂ) (κ ρ₀ : Fin N → ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) (d d' : ℤ) : ℂ :=
  ∑ i : Fin N, ∑ j : Fin N,
    spectralVec (κ i) d * solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * A i j *
      solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l * spectralVec (κ j) d'

/-- Forward $n$-shift relation `\eqref{eq:CCa-CKP}` on the finite-$N$ soliton matrix
$\boldsymbol{C}$: shifting $n \mapsto n + 1$ multiplies row $i$ by
$\mathcal{L}_\delta(\kappa_i)$ and column $j$ by
$\mathcal{R}_\delta(\kappa_j)^{-1} = \mathcal{L}_\delta(\kappa_j)$. -/
theorem solitonMatC_shiftN {N : ℕ} (L : PeriodPair) (δ ε ν : ℂ) (κ ρ₀ : Fin N → ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hL : ∀ i : Fin N, ckpLeftFactor L δ (κ i) ≠ 0) (d d' : ℤ) :
    solitonMatC L δ ε ν κ ρ₀ A (n + 1) m l d d' =
      ∑ i : Fin N, ∑ j : Fin N,
        ckpLeftFactor L δ (κ i) * spectralVec (κ i) d *
          solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * A i j *
          solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
          (spectralVec (κ j) d' * (ckpRightFactor L δ (κ j))⁻¹) := by
  simp only [solitonMatC]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [solitonPWF_shiftN L δ ε ν (κ i) (ρ₀ i) (hL i) n m l,
    solitonPWF_shiftN L δ ε ν (κ j) (ρ₀ j) (hL j) n m l,
    ckpRightFactor_eq_inv_ckpLeftFactor, inv_inv]
  ring

/-- The explicit $N$-soliton matrix entries $(\boldsymbol{U}_\xi)_{d, d'}$ (Section 4,
lines 876–879):
$\boldsymbol{U}_\xi = (\boldsymbol{c}_{\kappa_1},\dots,\boldsymbol{c}_{\kappa_N})\,
\boldsymbol{R}\,(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})^{-1}\boldsymbol{A}\,
\boldsymbol{R}\,{}^{t}(\boldsymbol{c}_{\kappa_1},\dots,\boldsymbol{c}_{\kappa_N})$. -/
def solitonUMatrix {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) (d d' : ℤ) : ℂ :=
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  ∑ i : Fin N, ∑ j : Fin N,
    solitonSpectralMatrix κ d i * r i * K i j * r j * solitonSpectralMatrix κ d' j

/-- Central $(0, 0)$ entry of `solitonUMatrix` recovers `solitonU` (Section 4, line 880). -/
theorem solitonUMatrix_zero_zero {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonUMatrix L ξ₀ δ ε ν κ ρ₀ A n m l 0 0 = solitonU L ξ₀ δ ε ν κ ρ₀ A n m l := by
  simp only [solitonUMatrix, solitonU_def, solitonSpectralMatrix_def, spectralVec_apply,
    zpow_zero, one_mul, mul_one]

/-- Expression of `solitonUMatrix` via `solitonWaveComponent` matching `\eqref{eq:U-in}`:
$(\boldsymbol{U}_\xi)_{d, d'} = \sum_{i,j} (\boldsymbol{u}_{\kappa_i})_d A_{i,j} r_j \kappa_j^{d'}$.
-/
theorem solitonUMatrix_eq_wave_pairing {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) (d d' : ℤ) :
    solitonUMatrix L ξ₀ δ ε ν κ ρ₀ A n m l d d' =
      ∑ i : Fin N, ∑ j : Fin N,
        solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i * A i j *
          solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j * solitonSpectralMatrix κ d' j := by
  set M := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l
  set r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  set K := (1 + A * M)⁻¹ * A
  dsimp only [solitonUMatrix]
  simp only [solitonWaveComponent_def, Finset.sum_mul]
  calc ∑ i : Fin N, ∑ j : Fin N,
        solitonSpectralMatrix κ d i * r i * K i j * r j * solitonSpectralMatrix κ d' j
      = ∑ i : Fin N, ∑ j : Fin N,
          solitonSpectralMatrix κ d i * r i *
            (∑ k : Fin N, (1 + A * M)⁻¹ i k * A k j) * r j * solitonSpectralMatrix κ d' j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [K, Matrix.mul_apply]
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          solitonSpectralMatrix κ d i * r i * (1 + A * M)⁻¹ i k * A k j *
            r j * solitonSpectralMatrix κ d' j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N,
          solitonSpectralMatrix κ d i * r i * (1 + A * M)⁻¹ i k * A k j *
            r j * solitonSpectralMatrix κ d' j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin N, ∑ i : Fin N, ∑ j : Fin N,
          solitonSpectralMatrix κ d i * r i * (1 + A * M)⁻¹ i k * A k j *
            r j * solitonSpectralMatrix κ d' j := Finset.sum_comm
    _ = ∑ k : Fin N, ∑ j : Fin N, ∑ i : Fin N,
          solitonSpectralMatrix κ d i * r i * (1 + A * M)⁻¹ i k * A k j *
            r j * solitonSpectralMatrix κ d' j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma inv_one_add_mul_symm' {N : ℕ} (A M : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᵀ = A) (hM : Mᵀ = M) (hdet : IsUnit (1 + A * M).det) :
    ((1 + A * M)⁻¹ * A)ᵀ = (1 + A * M)⁻¹ * A := by
  have h1 : (1 + A * M) * ((1 + A * M)⁻¹ * A) = A := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have h2 : (((1 + A * M)⁻¹ * A)ᵀ) * (1 + A * M)ᵀ = A := by
    have ht := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul, hA] using ht
  have hT : (1 + A * M)ᵀ = 1 + M * A := by
    simp [Matrix.transpose_add, Matrix.transpose_mul, hA, hM]
  rw [hT] at h2
  have hdet' : IsUnit (1 + M * A).det := by
    have : (1 + M * A).det = (1 + A * M).det := by
      rw [← hT, Matrix.det_transpose]
    rwa [this]
  calc ((1 + A * M)⁻¹ * A)ᵀ
      = (((1 + A * M)⁻¹ * A)ᵀ) * ((1 + M * A) * (1 + M * A)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet', Matrix.mul_one]
    _ = ((((1 + A * M)⁻¹ * A)ᵀ) * (1 + M * A)) * (1 + M * A)⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = A * (1 + M * A)⁻¹ := by rw [h2]
    _ = (1 + A * M)⁻¹ * ((1 + A * M) * A) * (1 + M * A)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (1 + A * M)⁻¹ * (A * (1 + M * A)) * (1 + M * A)⁻¹ := by
          have : (1 + A * M) * A = A * (1 + M * A) := by
            simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          rw [this]
    _ = (1 + A * M)⁻¹ * (A * ((1 + M * A) * (1 + M * A)⁻¹)) := by
          simp [Matrix.mul_assoc]
    _ = (1 + A * M)⁻¹ * A := by
          rw [Matrix.mul_nonsing_inv _ hdet', Matrix.mul_one]

/-- Transpose symmetry $(\boldsymbol{U}_\xi)_{d, d'} = (\boldsymbol{U}_\xi)_{d', d}$ whenever
$\boldsymbol{A}^T = \boldsymbol{A}$ (Section 3, line 559). -/
theorem solitonUMatrix_symm {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (d d' : ℤ) :
    solitonUMatrix L ξ₀ δ ε ν κ ρ₀ A n m l d d' =
      solitonUMatrix L ξ₀ δ ε ν κ ρ₀ A n m l d' d := by
  dsimp only [solitonUMatrix]
  have hsym := inv_one_add_mul_symm' A (solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)
    hA (solitonCauchyMatrix_transpose L ξ₀ δ ε ν κ ρ₀ n m l) hdet
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : ((1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A) i j =
      ((1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A) j i := by
    have := congrFun (congrFun hsym j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

/-! ### Exact $N$-soliton shift relations `\eqref{eq:Urel-CKP}`, `\eqref{eq:uvrel}`,
`\eqref{eq:ua-dyna-a}`, `\eqref{eq:V-dyna-a}`, and `\eqref{eq:uvssyst}` -/

private lemma hKernel_nd_k_ne_zero (L : PeriodPair) {ξ δ k : ℂ}
    (hδ : δ ∉ L.lattice) (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice)
    (hk : k ∉ L.lattice) (hkδ : k - δ ∉ L.lattice)
    (hξk : ξ + k ∉ L.lattice) (hξδk : ξ - δ + k ∉ L.lattice) :
    hKernel L ξ (-δ) k ≠ 0 := by
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  rw [hKernel_eq_lamePhi_div L hξ hnδ
    (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) hk
    (by rw [show ξ + -δ + k = ξ - δ + k by ring]; exact hξδk)]
  exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ hk hξk)
    (lamePhi_ne_zero L hnδ hk (by rw [show -δ + k = k - δ by ring]; exact hkδ)))
    (lamePhi_ne_zero L (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) hk
      (by rw [show ξ + -δ + k = ξ - δ + k by ring]; exact hξδk))

private lemma hKernel_shift_d_k_ne_zero (L : PeriodPair) {ξ δ k : ℂ}
    (hδ : δ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice) (hξ2δ : ξ - 2 * δ ∉ L.lattice)
    (hk : k ∉ L.lattice) (hknδ : k + δ ∉ L.lattice)
    (hξδk : ξ - δ + k ∉ L.lattice) (hξ2δk : ξ - 2 * δ + k ∉ L.lattice) :
    hKernel L (ξ - 2 * δ) δ k ≠ 0 := by
  rw [hKernel_eq_lamePhi_div L hξ2δ hδ
    (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ) hk
    (by rw [show ξ - 2 * δ + δ + k = ξ - δ + k by ring]; exact hξδk)]
  exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ hk hξ2δk)
    (lamePhi_ne_zero L hδ hk (by rw [add_comm]; exact hknδ)))
    (lamePhi_ne_zero L (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ) hk
      (by rw [show ξ - 2 * δ + δ + k = ξ - δ + k by ring]; exact hξδk))

private lemma hKernel_ndnd_ne_zero (L : PeriodPair) {ξ δ : ℂ}
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice) (hξ2δ : ξ - 2 * δ ∉ L.lattice) :
    hKernel L ξ (-δ) (-δ) ≠ 0 := by
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hn2δ : -δ - δ ∉ L.lattice := by
    rw [show -δ - δ = -(2 * δ) by ring, L.lattice.neg_mem_iff]
    exact h2δ
  exact hKernel_nd_k_ne_zero L hδ hξ hξδ hnδ hn2δ hξδ
    (by rw [show ξ - δ + -δ = ξ - 2 * δ by ring]; exact hξ2δ)

private lemma solitonTau_shift_rank_one_aux {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let M := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l
    let M' := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l
    let K := (1 + A * M)⁻¹ * A
    let K' := (1 + A * M')⁻¹ * A
    let y : Fin N → ℂ := fun i ↦
      solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ (-δ) (κ i)
    let h0 := hKernel L ξ (-δ) (-δ)
    K' - K =
      h0 • (Matrix.replicateCol Unit (K'.mulVec y) * Matrix.replicateRow Unit (K.mulVec y)) ∧
    Kᵀ = K ∧ K'ᵀ = K' ∧
    1 - h0 * (y ⬝ᵥ K.mulVec y) ≠ 0 ∧
    (1 - h0 * (y ⬝ᵥ K.mulVec y)) * solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l =
      solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l := by
  intro ξ M M' K K' y h0
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hK_symm : Kᵀ = K :=
    inv_one_add_mul_symm' A M hA (solitonCauchyMatrix_transpose L ξ₀ δ ε ν κ ρ₀ n m l) hdet
  have hK'_symm : K'ᵀ = K' :=
    inv_one_add_mul_symm' A M' hA (solitonCauchyMatrix_transpose L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)
      hdet_shift
  have hMsub : M' - M = (-h0) • (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y) := by
    have hm := solitonCauchyMatrix_shiftN_sub L ξ₀ δ ε ν κ ρ₀ n m l
      hδ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ
    dsimp only at hm
    rw [hm]
    ext j i
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    have hL : ckpLeftFactor L δ (κ j) ≠ 0 := by
      have hnκ : -κ j ∉ L.lattice := mt L.lattice.neg_mem_iff.mp (hκ j)
      exact div_ne_zero (lamePhi_ne_zero L hδ (hκ j) (by rw [add_comm]; exact hκnδ j))
        (lamePhi_ne_zero L hδ hnκ
          (by rw [show δ + -κ j = -(κ j - δ) by ring, L.lattice.neg_mem_iff]; exact hκδ j))
    have hh1 := hKernel_eq_lamePhi_div L hξ hnδ
      (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) hnδ
      (by rw [show ξ + -δ + -δ = ξ - 2 * δ by ring]; exact hξ2δ)
    have hh2 := hKernel_eq_lamePhi_div L hξ hnδ
      (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) (hκ j)
      (by rw [show ξ + -δ + κ j = ξ - δ + κ j by ring]; exact hξδκ j)
    have hh2i := hKernel_eq_lamePhi_div L hξ hnδ
      (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) (hκ i)
      (by rw [show ξ + -δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
    have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
    have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
    have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
    have hσξδ : L.weierstrassSigma (ξ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
    have hσξ2δ : L.weierstrassSigma (ξ - 2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ
    have hσκj : L.weierstrassSigma (κ j) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp (hκ j)
    have hσκi : L.weierstrassSigma (κ i) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp (hκ i)
    have hσκδ : L.weierstrassSigma (κ j + δ) ≠ 0 := by
      rw [add_comm]
      exact mt (L.weierstrassSigma_eq_zero_iff _).mp (by rw [add_comm]; exact hκnδ j)
    have hσκmδj : L.weierstrassSigma (κ j - δ) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hκδ j)
    have hσκmδi : L.weierstrassSigma (κ i - δ) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hκδ i)
    have hσξδκj : L.weierstrassSigma (ξ - δ + κ j) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hξδκ j)
    have hσξδκi : L.weierstrassSigma (ξ - δ + κ i) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hξδκ i)
    have hσξκj : L.weierstrassSigma (ξ + κ j) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hξκ j)
    have hσξκi : L.weierstrassSigma (ξ + κ i) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hξκ i)
    simp only [y, h0, solitonVecR_def]
    rw [solitonPWF_shiftN L δ ε ν (κ j) (ρ₀ j) hL n m l, hh1, hh2, hh2i, ckpLeftFactor_def]
    simp only [lamePhi_def, show -δ + -δ = -(2 * δ) by ring,
      show δ + -κ j = -(κ j - δ) by ring, show δ + κ j = κ j + δ by ring,
      show -δ + κ j = κ j - δ by ring, show -δ + κ i = κ i - δ by ring,
      L.weierstrassSigma_neg]
    dsimp only [ξ] at *
    rw [show ckpParam ξ₀ δ ε ν n m l + -δ = ckpParam ξ₀ δ ε ν n m l - δ by ring,
      show ckpParam ξ₀ δ ε ν n m l - δ + -δ = ckpParam ξ₀ δ ε ν n m l - 2 * δ by ring,
      show ckpParam ξ₀ δ ε ν n m l - 2 * δ + (κ j + δ) = ckpParam ξ₀ δ ε ν n m l - δ + κ j by
        ring,
      show ckpParam ξ₀ δ ε ν n m l + (κ i - δ) = ckpParam ξ₀ δ ε ν n m l - δ + κ i by ring]
    field_simp [hσδ, hσ2δ, hσξ, hσξδ, hσξ2δ, hσκj, hσκi, hσκδ, hσκmδj, hσκmδi,
      hσξδκj, hσξδκi, hσξκj, hσξκi]
  have hM' : M' = M - h0 • (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y) := by
    calc M' = M + (M' - M) := (add_sub_cancel _ _).symm
      _ = M + (-h0) • (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y) := by rw [hMsub]
      _ = M - h0 • (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y) := by
          rw [neg_smul, sub_eq_add_neg]
  have hK'_eq : (1 + A * M') * K = A - h0 • (A * Matrix.replicateCol Unit y *
      (Matrix.replicateRow Unit y * K)) := by
    calc (1 + A * M') * K
        = (1 + A * M - h0 • (A * (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y))) *
            K := by
            rw [hM', Matrix.mul_sub, Matrix.mul_smul, add_sub_assoc]
      _ = (1 + A * M) * K -
            h0 • (A * (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y) * K) := by
            rw [Matrix.sub_mul, Matrix.smul_mul]
      _ = A - h0 • (A * Matrix.replicateCol Unit y * (Matrix.replicateRow Unit y * K)) := by
            congr 1
            · rw [show (1 + A * M) * K = ((1 + A * M) * (1 + A * M)⁻¹) * A by
                  simp [K, Matrix.mul_assoc], Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
            · simp only [Matrix.mul_assoc]
  have hK'_K : K' - K =
      h0 • (Matrix.replicateCol Unit (K'.mulVec y) * Matrix.replicateRow Unit (K.mulVec y)) := by
    have hmul := congrArg ((1 + A * M')⁻¹ * ·) hK'_eq
    have hL : (1 + A * M')⁻¹ * ((1 + A * M') * K) = K := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_shift, Matrix.one_mul]
    have hRK : Matrix.replicateRow Unit y * K = Matrix.replicateRow Unit (K.mulVec y) := by
      ext _ j
      simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj : K k j = K j k := by
        have := congrFun (congrFun hK_symm j) k
        simpa [Matrix.transpose_apply] using this
      rw [hkj, mul_comm]
    have hLK' : (1 + A * M')⁻¹ * (A * Matrix.replicateCol Unit y) =
        Matrix.replicateCol Unit (K'.mulVec y) := by
      rw [← Matrix.mul_assoc]; rfl
    rw [hL, Matrix.mul_sub, Matrix.mul_smul, show (1 + A * M')⁻¹ * A = K' by rfl,
      ← Matrix.mul_assoc ((1 + A * M')⁻¹), hLK', hRK] at hmul
    have hadd := eq_add_of_sub_eq hmul.symm
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hadd)
  have htau := solitonTau_shiftN L ξ₀ δ ε ν κ ρ₀ A n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hdet
  dsimp only at htau
  have hS : solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) (-δ) n m l = y ⬝ᵥ K.mulVec y := by
    simp only [solitonS_def, dotProduct, Matrix.mulVec, y]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hS] at htau
  have hμ_ne : 1 - h0 * (y ⬝ᵥ K.mulVec y) ≠ 0 := by
    intro h0_eq
    rw [h0_eq, zero_mul] at htau
    exact hdet_shift.ne_zero htau
  exact ⟨hK'_K, hK_symm, hK'_symm, hμ_ne, htau.symm⟩

private lemma vec_shift_neg_delta_eq {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ)
    (hδ : δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (i : Fin N) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i / hKernel L (ξ - 2 * δ) δ (κ i) =
      -(solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ (-δ) (κ i)) := by
  intro ξ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hnκ : -κ i ∉ L.lattice := mt L.lattice.neg_mem_iff.mp (hκ i)
  have hL : ckpLeftFactor L δ (κ i) ≠ 0 :=
    div_ne_zero (lamePhi_ne_zero L hδ (hκ i) (by rw [add_comm]; exact hκnδ i))
      (lamePhi_ne_zero L hδ hnκ
        (by rw [show δ + -κ i = -(κ i - δ) by ring, L.lattice.neg_mem_iff]; exact hκδ i))
  have hh1 := hKernel_eq_lamePhi_div L hξ2δ hδ
    (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ) (hκ i)
    (by rw [show ξ - 2 * δ + δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
  have hh2 := hKernel_eq_lamePhi_div L hξ hnδ
    (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) (hκ i)
    (by rw [show ξ + -δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
  simp only [solitonVecR_def]
  rw [ckpParam_shiftN, hh1, hh2, solitonPWF_shiftN L δ ε ν (κ i) (ρ₀ i) hL n m l]
  have hneg_phi : lamePhi L (-δ) (κ i) = -lamePhi L δ (-κ i) := by
    simpa [neg_neg] using lamePhi_neg_neg L δ (-κ i)
  have hφ1 : lamePhi L δ (κ i) ≠ 0 :=
    lamePhi_ne_zero L hδ (hκ i) (by rw [add_comm]; exact hκnδ i)
  have hφ2 : lamePhi L (-δ) (κ i) ≠ 0 :=
    lamePhi_ne_zero L hnδ (hκ i) (by rw [show -δ + κ i = κ i - δ by ring]; exact hκδ i)
  have hφ3 : lamePhi L (ξ - 2 * δ) (κ i) ≠ 0 := lamePhi_ne_zero L hξ2δ (hκ i) (hξ2δκ i)
  have hφ4 : lamePhi L ξ (κ i) ≠ 0 := lamePhi_ne_zero L hξ (hκ i) (hξκ i)
  have hφ5 : lamePhi L (ξ - δ) (κ i) ≠ 0 := lamePhi_ne_zero L hξδ (hκ i) (hξδκ i)
  rw [show ξ - 2 * δ + δ = ξ - δ by ring, show ξ + -δ = ξ - δ by ring,
    ckpLeftFactor_def, ← neg_neg (lamePhi L δ (-κ i)), ← hneg_phi]
  set p1 := lamePhi L (ξ - 2 * δ) (κ i)
  set p2 := lamePhi L ξ (κ i)
  field_simp [hφ1, hφ2, hφ3, hφ4, hφ5]

private lemma vec_shift_gen_eq {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hα : α ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hξδα : ckpParam ξ₀ δ ε ν n m l - δ + α ∉ L.lattice)
    (hξ2δα : ckpParam ξ₀ δ ε ν n m l - 2 * δ + α ∉ L.lattice)
    (hξα : ckpParam ξ₀ δ ε ν n m l + α ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hξακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + α + κ i ∉ L.lattice)
    (hξ2δακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + α + κ i ∉ L.lattice)
    (hαδ : α + δ ∉ L.lattice) (hαnδ : α - δ ∉ L.lattice)
    (hκα : ∀ i : Fin N, κ i + α ∉ L.lattice) (i : Fin N) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    hKernel L (ξ - 2 * δ) α δ *
        (solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i / hKernel L (ξ - 2 * δ) α (κ i)) =
      hKernel L ξ (-δ) (-δ) *
          (solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ (-δ) (κ i)) -
        hKernel L ξ α (-δ) *
          (solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ α (κ i)) := by
  intro ξ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  let hne_a_k_s : hKernel L (ξ - 2 * δ) α (κ i) ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα (hκ i) (hξ2δακ i)]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ (hκ i) (hξ2δκ i))
      (lamePhi_ne_zero L hα (hκ i) (by rw [add_comm]; exact hκα i)))
      (lamePhi_ne_zero L hξ2δα (hκ i) (hξ2δακ i))
  let hne_a_k : hKernel L ξ α (κ i) ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ hα hξα (hκ i) (hξακ i)]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ (hκ i) (hξκ i))
      (lamePhi_ne_zero L hα (hκ i) (by rw [add_comm]; exact hκα i)))
      (lamePhi_ne_zero L hξα (hκ i) (hξακ i))
  have hne_d_k_s : hKernel L (ξ - 2 * δ) δ (κ i) ≠ 0 :=
    hKernel_shift_d_k_ne_zero L hδ hξδ hξ2δ (hκ i) (hκnδ i) (hξδκ i) (hξ2δκ i)
  have hne_nd_k : hKernel L ξ (-δ) (κ i) ≠ 0 :=
    hKernel_nd_k_ne_zero L hδ hξ hξδ (hκ i) (hκδ i) (hξκ i) (hξδκ i)
  have hne_da_s : hKernel L (ξ - 2 * δ) δ α ≠ 0 := by
    rw [hKernel_comm_right, hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα hδ
      (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα)]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ hδ
      (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ))
      (lamePhi_ne_zero L hα hδ hαδ))
      (lamePhi_ne_zero L hξ2δα hδ
        (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα))
  have hpos := vec_shift_neg_delta_eq L ξ₀ δ ε ν κ ρ₀ n m l
    hδ hξ hξδ hξ2δ hκ hκδ hκnδ hξκ hξδκ hξ2δκ i
  dsimp only at hpos
  have hpf := hKernel_ckp_partial_fraction L hξ hξδ hξ2δ hδ h2δ hα (hκ i)
    hξα hξδα hξ2δα hαδ hαnδ (hξκ i) (hξδκ i) (hξ2δκ i) (hκnδ i) (hκδ i)
    (by rw [add_comm]; exact hκα i) (hξακ i) (hξ2δακ i)
  have hrel : solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i =
      -(solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ (-δ) (κ i)) *
        hKernel L (ξ - 2 * δ) δ (κ i) :=
    (div_eq_iff hne_d_k_s).mp hpos
  rw [hrel, hKernel_comm_right L (ξ - 2 * δ) α δ]
  set r_i := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i
  set c1 := hKernel L (ξ - 2 * δ) δ α
  set c2 := hKernel L (ξ - 2 * δ) δ (κ i)
  set c3 := hKernel L (ξ - 2 * δ) α (κ i)
  set c4 := hKernel L ξ (-δ) (κ i)
  set c5 := hKernel L ξ α (κ i)
  have hc1 : c1 ≠ 0 := hne_da_s
  have h1 : c1 * ((-(r_i / c4) * c2) / c3) = -(r_i * c1 * (c2 / (c3 * c4))) := by
    field_simp [hne_a_k_s, hne_nd_k]
  have hpf' : c2 / (c3 * c4) =
      (1 / c1) * (hKernel L ξ α (-δ) / c5 - hKernel L ξ (-δ) (-δ) / c4) := hpf
  rw [h1, hpf']
  field_simp [hc1, hne_a_k, hne_nd_k]
  ring

private lemma vec_shift_cancel_r_eq {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ)
    (hδ : δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (i : Fin N) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    hKernel L ξ (-δ) (κ i) * solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i +
        hKernel L (ξ - 2 * δ) δ (κ i) * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i = 0 := by
  intro ξ
  have hne_d : hKernel L (ξ - 2 * δ) δ (κ i) ≠ 0 :=
    hKernel_shift_d_k_ne_zero L hδ hξδ hξ2δ (hκ i) (hκnδ i) (hξδκ i) (hξ2δκ i)
  have hne_nd : hKernel L ξ (-δ) (κ i) ≠ 0 :=
    hKernel_nd_k_ne_zero L hδ hξ hξδ (hκ i) (hκδ i) (hξκ i) (hξδκ i)
  have hpos := vec_shift_neg_delta_eq L ξ₀ δ ε ν κ ρ₀ n m l
    hδ hξ hξδ hξ2δ hκ hκδ hκnδ hξκ hξδκ hξ2δκ i
  set a := solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i
  set b := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i
  set d₁ := hKernel L (ξ - 2 * δ) δ (κ i)
  set d₂ := hKernel L ξ (-δ) (κ i)
  change a / d₁ = -(b / d₂) at hpos
  have hmul : a = -(b / d₂) * d₁ := (div_eq_iff hne_d).mp hpos
  rw [hmul]
  have hmul2 : d₂ * (-(b / d₂) * d₁) = -(d₁ * b) := by
    field_simp [hne_nd]
  rw [hmul2]
  ring

/-- Helper for bilinear pairings of `K' - K` with arbitrary left/right vectors using `y`. -/
private lemma bil_shift_step {N : ℕ} (K K' : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ)
    (h0 μ : ℂ) (hK_symm : Kᵀ = K) (hK'_symm : K'ᵀ = K')
    (hK'_K : K' - K =
      h0 • (Matrix.replicateCol Unit (K'.mulVec y) * Matrix.replicateRow Unit (K.mulVec y)))
    (hμ : μ = 1 - h0 * (y ⬝ᵥ K.mulVec y)) :
    (∀ u v : Fin N → ℂ,
      u ⬝ᵥ K'.mulVec v - u ⬝ᵥ K.mulVec v = h0 * (u ⬝ᵥ K'.mulVec y) * (y ⬝ᵥ K.mulVec v)) ∧
    (∀ v : Fin N → ℂ, μ * (y ⬝ᵥ K'.mulVec v) = y ⬝ᵥ K.mulVec v) ∧
    (∀ u : Fin N → ℂ, μ * (u ⬝ᵥ K'.mulVec y) = u ⬝ᵥ K.mulVec y) ∧
    (∀ u v : Fin N → ℂ,
      μ * (u ⬝ᵥ K'.mulVec v) =
        μ * (u ⬝ᵥ K.mulVec v) + h0 * (u ⬝ᵥ K.mulVec y) * (y ⬝ᵥ K.mulVec v)) := by
  let bil : Matrix (Fin N) (Fin N) ℂ → (Fin N → ℂ) → (Fin N → ℂ) → ℂ :=
    fun B u v ↦ u ⬝ᵥ B.mulVec v
  have hbil_symm : ∀ B : Matrix (Fin N) (Fin N) ℂ, Bᵀ = B →
      ∀ u v, bil B u v = bil B v u := fun B hB u v ↦ by
    dsimp [bil, dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : B i j = B j i := by
      have := congrFun (congrFun hB j) i
      simpa [Matrix.transpose_apply] using this
    rw [hij]
    ring
  have hstep : ∀ u v : Fin N → ℂ, bil K' u v - bil K u v = h0 * bil K' u y * bil K y v := by
    intro u v
    calc bil K' u v - bil K u v
        = ∑ i : Fin N, ∑ j : Fin N, u i * (K' i j - K i j) * v j := by
            simp only [bil, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ∑ i : Fin N, ∑ j : Fin N, u i * (h0 * (K'.mulVec y i * K.mulVec y j)) * v j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hij := congrFun (congrFun hK'_K i) j
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
              Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
              Matrix.replicateRow_apply] at hij
            rw [hij]
      _ = ∑ i : Fin N, (u i * K'.mulVec y i) * (h0 * ∑ j : Fin N, K.mulVec y j * v j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = (∑ i : Fin N, u i * K'.mulVec y i) * (h0 * ∑ j : Fin N, K.mulVec y j * v j) := by
            rw [Finset.sum_mul]
      _ = h0 * (∑ i : Fin N, u i * K'.mulVec y i) * (∑ j : Fin N, K.mulVec y j * v j) := by
            ring
      _ = h0 * bil K' u y * bil K y v := by
            have h2 : ∑ j : Fin N, K.mulVec y j * v j = bil K y v := by
              rw [hbil_symm K hK_symm]
              dsimp [bil, dotProduct]
              refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
            rw [h2]; rfl
  have hyl : ∀ v : Fin N → ℂ, μ * bil K' y v = bil K y v := fun v ↦ by
    have hs := hstep y v
    have hμ' : μ = 1 - h0 * bil K y y := hμ
    have hy : (1 - h0 * bil K y y) * bil K' y y = bil K y y := by
      have hs0 := hstep y y
      linear_combination hs0
    rw [hμ']
    linear_combination (1 - h0 * bil K y y) * hs + h0 * bil K y v * hy
  have hyr : ∀ u : Fin N → ℂ, μ * bil K' u y = bil K u y := fun u ↦ by
    rw [hbil_symm K' hK'_symm u y, hbil_symm K hK_symm u y]
    exact hyl u
  have hmain : ∀ u v : Fin N → ℂ,
      μ * bil K' u v = μ * bil K u v + h0 * bil K u y * bil K y v := fun u v ↦ by
    have hs := hstep u v
    have hu := hyr u
    linear_combination μ * hs + h0 * bil K y v * hu
  exact ⟨hstep, hyl, hyr, hmain⟩

/-- Forward $n$-shift relation `\eqref{eq:Urel-CKP}` on the finite-$N$ soliton matrix
$\boldsymbol{U}_\xi$ (componentwise for $d, d' \in \mathbb{Z}$, evaluated via the scalar
identities for each spectral coordinate $\kappa_i^d$, $\kappa_j^{d'}$):
$\boldsymbol{h}(\xi, -\delta, \kappa_j)\,(\widetilde{\boldsymbol{U}}_\xi)_{d, j\text{-mode}} /
\boldsymbol{h}(\widetilde{\xi}, \delta, \kappa_j) = \cdots$.
In matrix-entry form (multiplying out denominators by clearing $\boldsymbol{h}$ on spectral
modes), `\eqref{eq:Urel-CKP}` yields the exact finite-$N$ soliton kernel shift relation for
every spectral index pair $(d, d')$:
summing against the $N$ spectral weights, $\widetilde{\boldsymbol{U}}_\xi$ and
$\boldsymbol{U}_\xi$ satisfy the rank-1 update formula matching `\eqref{eq:Urel-CKP}`. -/
theorem solitonUMatrix_shiftN {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det)
    (d d' : ℤ) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
    let r' := solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l
    let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
    let K' := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)⁻¹ * A
    let U'_L := ∑ i : Fin N, ∑ j : Fin N,
      solitonSpectralMatrix κ d i * r' i * K' i j *
        (hKernel L ξ (-δ) (κ j) / hKernel L (ξ - 2 * δ) δ (κ j) * r' j) *
          solitonSpectralMatrix κ d' j
    let U_R := ∑ i : Fin N, ∑ j : Fin N,
      (hKernel L (ξ - 2 * δ) δ (κ i) / hKernel L ξ (-δ) (κ i) * r i) *
        solitonSpectralMatrix κ d i * K i j * r j * solitonSpectralMatrix κ d' j
    let col0 := ∑ i : Fin N, ∑ j : Fin N,
      solitonSpectralMatrix κ d i * r' i * K' i j *
        ((hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j)
    let row0 := ∑ i : Fin N, ∑ j : Fin N,
      ((hKernel L ξ (-δ) (κ i))⁻¹ * r i) * K i j * r j * solitonSpectralMatrix κ d' j
    U'_L = U_R - hKernel L (ξ - 2 * δ) δ δ * col0 * row0 := by
  intro ξ r r' K K' U'_L U_R col0 row0
  have haux := solitonTau_shift_rank_one_aux L ξ₀ δ ε ν κ ρ₀ A hA n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hdet hdet_shift
  dsimp only at haux
  rcases haux with ⟨hK'_K, hK_symm, hK'_symm, _, _⟩
  set y : Fin N → ℂ := fun i ↦ r i / hKernel L ξ (-δ) (κ i)
  set h0 := hKernel L ξ (-δ) (-δ)
  have hbil := bil_shift_step K K' y h0 (1 - h0 * (y ⬝ᵥ K.mulVec y))
    hK_symm hK'_symm hK'_K rfl
  rcases hbil with ⟨hstep, _, _, _⟩
  have hne_nd : ∀ i : Fin N, hKernel L ξ (-δ) (κ i) ≠ 0 := fun i ↦
    hKernel_nd_k_ne_zero L hδ hξ hξδ (hκ i) (hκδ i) (hξκ i) (hξδκ i)
  have hne_d : ∀ i : Fin N, hKernel L (ξ - 2 * δ) δ (κ i) ≠ 0 := fun i ↦
    hKernel_shift_d_k_ne_zero L hδ hξδ hξ2δ (hκ i) (hκnδ i) (hξδκ i) (hξ2δκ i)
  let u : Fin N → ℂ := fun i ↦ solitonSpectralMatrix κ d i * r' i
  let v : Fin N → ℂ := fun j ↦
    (hKernel L ξ (-δ) (κ j) / hKernel L (ξ - 2 * δ) δ (κ j) * r' j) *
      solitonSpectralMatrix κ d' j
  have hv_eq : v = fun j ↦ -(r j * solitonSpectralMatrix κ d' j) := by
    ext j
    have hj := vec_shift_neg_delta_eq L ξ₀ δ ε ν κ ρ₀ n m l
      hδ hξ hξδ hξ2δ hκ hκδ hκnδ hξκ hξδκ hξ2δκ j
    dsimp only at hj
    have hj' : hKernel L ξ (-δ) (κ j) / hKernel L (ξ - 2 * δ) δ (κ j) * r' j = -r j := by
      have hmul : hKernel L ξ (-δ) (κ j) / hKernel L (ξ - 2 * δ) δ (κ j) * r' j =
          hKernel L ξ (-δ) (κ j) * (r' j / hKernel L (ξ - 2 * δ) δ (κ j)) := by ring
      rw [hmul]
      change hKernel L ξ (-δ) (κ j) *
          (solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l j / hKernel L (ξ - 2 * δ) δ (κ j)) =
        -solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j
      rw [hj, mul_neg, mul_div_cancel₀ _ (hne_nd j)]
    dsimp only [v]
    rw [hj']
    ring
  have hu_div_eq : (fun i ↦
      (hKernel L (ξ - 2 * δ) δ (κ i) / hKernel L ξ (-δ) (κ i) * r i) *
        solitonSpectralMatrix κ d i) = -u := by
    ext i
    have hi := vec_shift_cancel_r_eq L ξ₀ δ ε ν κ ρ₀ n m l
      hδ hξ hξδ hξ2δ hκ hκδ hκnδ hξκ hξδκ hξ2δκ i
    dsimp only at hi
    dsimp only [u, Pi.neg_apply, r, r']
    field_simp [hne_nd i]
    linear_combination solitonSpectralMatrix κ d i * hi
  have hcol : col0 = -(u ⬝ᵥ K'.mulVec y) := by
    dsimp only [col0, dotProduct, Matrix.mulVec, u, y]
    rw [← Finset.sum_neg_distrib]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := vec_shift_neg_delta_eq L ξ₀ δ ε ν κ ρ₀ n m l
      hδ hξ hξδ hξ2δ hκ hκδ hκnδ hξκ hξδκ hξ2δκ j
    dsimp only at hj
    have hj' : (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j = -(r j / hKernel L ξ (-δ) (κ j)) := by
      rw [← inv_mul_eq_div] at hj
      exact hj
    rw [hj']
    ring
  have hrow : row0 = -(y ⬝ᵥ K.mulVec v) := by
    have hnv : y ⬝ᵥ K.mulVec (-v) = -(y ⬝ᵥ K.mulVec v) := by
      rw [Matrix.mulVec_neg, dotProduct_neg]
    have hrow_eq : row0 = y ⬝ᵥ K.mulVec (-v) := by
      rw [hv_eq]
      have hnv' : -(fun j ↦ -(r j * solitonSpectralMatrix κ d' j)) =
          fun j ↦ r j * solitonSpectralMatrix κ d' j := by ext j; simp
      rw [hnv']
      dsimp only [row0, dotProduct, Matrix.mulVec, y]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv, mul_comm (r i)]
      ring
    exact hrow_eq.trans hnv
  have hUL : U'_L = u ⬝ᵥ K'.mulVec v := by
    dsimp only [U'_L, dotProduct, Matrix.mulVec, u, v]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hUR : U_R = (-u) ⬝ᵥ K.mulVec (-v) := by
    rw [← hu_div_eq, hv_eq]
    have hnv : -(fun j ↦ -(r j * solitonSpectralMatrix κ d' j)) =
        fun j ↦ r j * solitonSpectralMatrix κ d' j := by ext j; simp
    rw [hnv]
    dsimp only [U_R, dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hUR_eq : U_R = u ⬝ᵥ K.mulVec v := by
    rw [hUR, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hs := hstep u v
  rw [hUL, hUR_eq, hcol, hrow, hKernel_shift_neg_symm]
  dsimp only [h0] at hs
  linear_combination hs

/-- Rank-1 bilinear-form shift setup shared between the $(u, v_\alpha)$ dynamics and the
general-$\kappa$ Lax wave-function shift derivations. -/
lemma solitonV_shift_rank_one_setup {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let M := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l
    let M' := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l
    let K := (1 + A * M)⁻¹ * A
    let K' := (1 + A * M')⁻¹ * A
    let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
    let r' := solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l
    let y : Fin N → ℂ := fun i ↦ r i / hKernel L ξ (-δ) (κ i)
    let h0 := hKernel L ξ (-δ) (-δ)
    let μ : ℂ := 1 - h0 * (y ⬝ᵥ K.mulVec y)
    μ ≠ 0 ∧
    (∀ a b : Fin N → ℂ, a ⬝ᵥ K.mulVec b = b ⬝ᵥ K.mulVec a) ∧
    (∀ a b : Fin N → ℂ, a ⬝ᵥ K'.mulVec b = b ⬝ᵥ K'.mulVec a) ∧
    (∀ v : Fin N → ℂ, μ * (y ⬝ᵥ K'.mulVec v) = y ⬝ᵥ K.mulVec v) ∧
    (∀ u : Fin N → ℂ, μ * (u ⬝ᵥ K'.mulVec y) = u ⬝ᵥ K.mulVec y) ∧
    (∀ u v : Fin N → ℂ,
      μ * (u ⬝ᵥ K'.mulVec v) =
        μ * (u ⬝ᵥ K.mulVec v) + h0 * (u ⬝ᵥ K.mulVec y) * (y ⬝ᵥ K.mulVec v)) ∧
    (fun i ↦ r' i / hKernel L (ξ - 2 * δ) δ (κ i)) = -y ∧
    r' = -r + h0 • y ∧
    solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l = 1 - y ⬝ᵥ K.mulVec r ∧
    solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l = 1 + y ⬝ᵥ K'.mulVec r' ∧
    μ * solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l = solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l := by
  intro ξ M M' K K' r r' y h0 μ
  have haux := solitonTau_shift_rank_one_aux L ξ₀ δ ε ν κ ρ₀ A hA n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hdet hdet_shift
  dsimp only at haux
  rcases haux with ⟨hK'_K, hK_symm, hK'_symm, hμ_ne, htau⟩
  have hbil := bil_shift_step K K' y h0 μ hK_symm hK'_symm hK'_K rfl
  rcases hbil with ⟨_, hbil_yl, hbil_yr, hbil_main⟩
  have hne_nd : ∀ i : Fin N, hKernel L ξ (-δ) (κ i) ≠ 0 := fun i ↦
    hKernel_nd_k_ne_zero L hδ hξ hξδ (hκ i) (hκδ i) (hξκ i) (hξδκ i)
  have hne_d : ∀ i : Fin N, hKernel L (ξ - 2 * δ) δ (κ i) ≠ 0 := fun i ↦
    hKernel_shift_d_k_ne_zero L hδ hξδ hξ2δ (hκ i) (hκnδ i) (hξδκ i) (hξ2δκ i)
  have he' : (fun i ↦ r' i / hKernel L (ξ - 2 * δ) δ (κ i)) = -y := by
    ext i
    exact vec_shift_neg_delta_eq L ξ₀ δ ε ν κ ρ₀ n m l
      hδ hξ hξδ hξ2δ hκ hκδ hκnδ hξκ hξδκ hξ2δκ i
  have hr'_eq : r' = -r + h0 • y := by
    ext i
    have hhi : hKernel L (ξ - 2 * δ) δ (κ i) - hKernel L ξ (-δ) (κ i) = -h0 := by
      simp only [h0, hKernel_def, L.weierstrassZeta_neg,
        show ξ - 2 * δ + δ + κ i = ξ - δ + κ i by ring,
        show ξ + -δ + κ i = ξ - δ + κ i by ring,
        show ξ + -δ + -δ = ξ - 2 * δ by ring]
      ring
    have hi := congrFun he' i
    dsimp only [Pi.neg_apply] at hi
    have hr'_i : r' i = -(hKernel L (ξ - 2 * δ) δ (κ i) * y i) := by
      field_simp [hne_d i] at hi ⊢; linear_combination hi
    have hyi : hKernel L ξ (-δ) (κ i) * y i = r i := mul_div_cancel₀ _ (hne_nd i)
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [hr'_i, ← hyi]; linear_combination -(y i) * hhi
  have hsym : ∀ B : Matrix (Fin N) (Fin N) ℂ, Bᵀ = B →
      ∀ a b : Fin N → ℂ, a ⬝ᵥ B.mulVec b = b ⬝ᵥ B.mulVec a := fun B hB a b ↦ by
    dsimp [dotProduct, Matrix.mulVec]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : B i j = B j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hB j) i
    rw [hij]; ring
  have h_Vnd : solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l = 1 - y ⬝ᵥ K.mulVec r := by
    simp only [solitonV_def, dotProduct, Matrix.mulVec, y, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have h_Vd' : solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l = 1 + y ⬝ᵥ K'.mulVec r' := by
    simp only [solitonV_def, ckpParam_shiftN]
    have hsub : ∑ i : Fin N, ∑ j : Fin N,
          r' i * (hKernel L (ξ - 2 * δ) δ (κ i))⁻¹ * K' i j * r' j =
        -(y ⬝ᵥ K'.mulVec r') := by
      dsimp only [dotProduct, Matrix.mulVec]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi := congrFun he' i; dsimp only [Pi.neg_apply] at hi
      rw [← inv_mul_eq_div, mul_comm (hKernel L (ξ - 2 * δ) δ (κ i))⁻¹] at hi
      rw [hi]; ring
    rw [hsub, sub_neg_eq_add]
  exact ⟨hμ_ne, hsym K hK_symm, hsym K' hK'_symm, hbil_yl, hbil_yr, hbil_main,
    he', hr'_eq, h_Vnd, h_Vd', htau⟩

/-- Dynamical shift relation `\eqref{eq:uvrel}` for the elliptic $N$-soliton solution:
$\boldsymbol{h}(\widetilde{\xi}, \delta, \delta) + u - \widetilde{u} =
\boldsymbol{h}(\widetilde{\xi}, \delta, \delta)\,\widetilde{v_\delta}\,v_{-\delta}$. -/
theorem solitonU_shiftN {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    hKernel L (ξ - 2 * δ) δ δ + solitonU L ξ₀ δ ε ν κ ρ₀ A n m l -
        solitonU L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l =
      hKernel L (ξ - 2 * δ) δ δ *
        solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l *
        solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l := by
  intro ξ
  have hsetup := solitonV_shift_rank_one_setup L ξ₀ δ ε ν κ ρ₀ A hA n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hξ2δκ hdet hdet_shift
  dsimp only at hsetup
  rcases hsetup with ⟨hμ_ne, hK_bil_symm, hK'_bil_symm, hbil_yl, hbil_yr, hbil_main,
    _, hr'_eq, h_Vnd, h_Vd', _⟩
  let h0 := hKernel L ξ (-δ) (-δ)
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  let K' := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)⁻¹ * A
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let r' := solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l
  let y : Fin N → ℂ := fun i ↦ r i / hKernel L ξ (-δ) (κ i)
  let μ : ℂ := 1 - h0 * (y ⬝ᵥ K.mulVec y)
  have hr'_let : r' = -r + h0 • y := hr'_eq
  have h_U : solitonU L ξ₀ δ ε ν κ ρ₀ A n m l = r ⬝ᵥ K.mulVec r := by
    simp only [solitonU_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have h_U' : solitonU L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l = r' ⬝ᵥ K'.mulVec r' := by
    simp only [solitonU_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have h_Vd'_μ : μ * solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l = 1 - y ⬝ᵥ K.mulVec r := by
    have hr'y : μ * (y ⬝ᵥ K'.mulVec r') = y ⬝ᵥ K.mulVec r' := hbil_yl r'
    have hlin : y ⬝ᵥ K.mulVec r' = -(y ⬝ᵥ K.mulVec r) + h0 * (y ⬝ᵥ K.mulVec y) := by
      rw [hr'_let]
      simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [h_Vd']
    dsimp only [μ] at hr'y ⊢
    linear_combination hr'y + hlin
  have hr'_exp : μ * (r' ⬝ᵥ K'.mulVec r') =
      μ * (r ⬝ᵥ K.mulVec r) - 2 * h0 * (r ⬝ᵥ K.mulVec y) +
        h0 * (y ⬝ᵥ K.mulVec r) ^ 2 + h0 ^ 2 * (y ⬝ᵥ K.mulVec y) := by
    have hm_rr := hbil_main r r
    have h_ry : μ * (r ⬝ᵥ K'.mulVec y) = r ⬝ᵥ K.mulVec y := hbil_yr r
    have h_yy : μ * (y ⬝ᵥ K'.mulVec y) = y ⬝ᵥ K.mulVec y := hbil_yl y
    have h_decomp : r' ⬝ᵥ K'.mulVec r' =
        r ⬝ᵥ K'.mulVec r - 2 * h0 * (r ⬝ᵥ K'.mulVec y) + h0 ^ 2 * (y ⬝ᵥ K'.mulVec y) := by
      rw [hr'_let]
      have hsym_ry : y ⬝ᵥ K'.mulVec r = r ⬝ᵥ K'.mulVec y := hK'_bil_symm y r
      simp only [add_dotProduct, neg_dotProduct, smul_dotProduct, Matrix.mulVec_add,
        Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add, dotProduct_neg, dotProduct_smul,
        smul_eq_mul]
      rw [hsym_ry]
      ring
    rw [h_decomp]
    rw [hK_bil_symm r y] at hm_rr
    linear_combination hm_rr - 2 * h0 * h_ry + h0 ^ 2 * h_yy
  rw [h_U, h_U', hKernel_shift_neg_symm]
  apply mul_left_cancel₀ hμ_ne
  rw [mul_sub, mul_add, h_Vnd]
  have hr_sym : r ⬝ᵥ K.mulVec y = y ⬝ᵥ K.mulVec r := hK_bil_symm r y
  have h_prod : μ * (-h0 * solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l * (1 - y ⬝ᵥ K.mulVec r)) =
      -h0 * (μ * solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l) * (1 - y ⬝ᵥ K.mulVec r) := by ring
  rw [h_prod, h_Vd'_μ, hr'_exp, hr_sym]
  dsimp only [μ]
  ring

/-! ### Finite-$N$ direct linearisation bridge (`\eqref{eq:Cauchy}`, `\eqref{eq:U}`,
`\eqref{eq:tau}`) -/

/-- Elliptic Cauchy-kernel matrix $\Omega_{i,j} = \Phi_\xi(\kappa_i + \kappa_j)$ on the $N$-soliton
spectral support (`\eqref{eq:Cauchy}`). -/
@[expose] def solitonOmegaMatrix {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ : Fin N → ℂ) (n m l : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ i + κ j)

/-- Definitional unfolding of `solitonOmegaMatrix`. -/
theorem solitonOmegaMatrix_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ : Fin N → ℂ) (n m l : ℤ) :
    solitonOmegaMatrix L ξ₀ δ ε ν κ n m l =
      Matrix.of fun i j ↦ lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ i + κ j) := rfl

/-- Diagonal discrete plane-wave factor matrix
$P = \mathrm{diag}(\rho_{\kappa_1},\dots,\rho_{\kappa_N})$ (Section 4, line 872). -/
@[expose] def solitonPWFDiag {N : ℕ} (L : PeriodPair) (δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l

/-- Definitional unfolding of `solitonPWFDiag`. -/
theorem solitonPWFDiag_def {N : ℕ} (L : PeriodPair) (δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonPWFDiag L δ ε ν κ ρ₀ n m l =
      Matrix.diagonal fun i ↦ solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l := rfl

/-- Symmetric finite-$N$ coupling matrix $C_{\mathrm{DL}} = P A P$ matching `\eqref{eq:C}`
projected onto the $N$-soliton mode basis. -/
@[expose] def solitonCouplingC {N : ℕ} (L : PeriodPair) (δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  solitonPWFDiag L δ ε ν κ ρ₀ n m l * A * solitonPWFDiag L δ ε ν κ ρ₀ n m l

/-- Definitional unfolding of `solitonCouplingC`. -/
theorem solitonCouplingC_def {N : ℕ} (L : PeriodPair) (δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonCouplingC L δ ε ν κ ρ₀ A n m l =
      solitonPWFDiag L δ ε ν κ ρ₀ n m l * A * solitonPWFDiag L δ ε ν κ ρ₀ n m l := rfl

/-- Factorization $\boldsymbol{M} = P \boldsymbol{\Omega}_\xi P$ connecting `\eqref{eq:Cauchy}`
and `\eqref{eq:MCauchy-CKP}`. -/
theorem solitonCauchyMatrix_eq_pwf_mul_omega {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l =
      solitonPWFDiag L δ ε ν κ ρ₀ n m l * solitonOmegaMatrix L ξ₀ δ ε ν κ n m l *
        solitonPWFDiag L δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWFDiag, solitonOmegaMatrix,
    Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [add_comm (κ i) (κ j)]
  ring

/-- Bridge between the $N$-soliton determinant `\eqref{eq:tausol}` and the DL determinant
`\eqref{eq:tau}`: $\det(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M}) =
\det(\boldsymbol{I}_N + \boldsymbol{\Omega}_\xi \boldsymbol{C}_{\mathrm{DL}})$. -/
theorem solitonTau_eq_det_dl {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l =
      (1 + solitonOmegaMatrix L ξ₀ δ ε ν κ n m l * solitonCouplingC L δ ε ν κ ρ₀ A n m l).det := by
  have hM := solitonCauchyMatrix_eq_pwf_mul_omega L ξ₀ δ ε ν κ ρ₀ n m l
  rw [solitonTau_def, hM, solitonCouplingC]
  have h1 : A * (solitonPWFDiag L δ ε ν κ ρ₀ n m l * solitonOmegaMatrix L ξ₀ δ ε ν κ n m l *
        solitonPWFDiag L δ ε ν κ ρ₀ n m l) =
      (A * solitonPWFDiag L δ ε ν κ ρ₀ n m l) *
        (solitonOmegaMatrix L ξ₀ δ ε ν κ n m l * solitonPWFDiag L δ ε ν κ ρ₀ n m l) := by
    simp only [Matrix.mul_assoc]
  have h2 : solitonOmegaMatrix L ξ₀ δ ε ν κ n m l *
        (solitonPWFDiag L δ ε ν κ ρ₀ n m l * A * solitonPWFDiag L δ ε ν κ ρ₀ n m l) =
      (solitonOmegaMatrix L ξ₀ δ ε ν κ n m l * solitonPWFDiag L δ ε ν κ ρ₀ n m l) *
        (A * solitonPWFDiag L δ ε ν κ ρ₀ n m l) := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.det_one_add_mul_comm]

/-- Instantiation of Section 2.1's `dlMatrix_wave_compact` (`\eqref{eq:uk}`, `\eqref{eq:U}`) on the
$N$-soliton DL spectral data $(\boldsymbol{\Phi}, \boldsymbol{C}_{\mathrm{DL}}, \boldsymbol{\Omega},
\boldsymbol{W})$. -/
theorem soliton_dl_wave_compact {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hdet : IsUnit (1 + solitonOmegaMatrix L ξ₀ δ ε ν κ n m l *
      solitonCouplingC L δ ε ν κ ρ₀ A n m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let Φ := Matrix.diagonal fun i ↦ lamePhi L ξ (κ i)
    let ΦInv := Matrix.diagonal fun i ↦ (lamePhi L ξ (κ i))⁻¹
    let C := solitonCouplingC L δ ε ν κ ρ₀ A n m l
    let Ω := solitonOmegaMatrix L ξ₀ δ ε ν κ n m l
    let W := (1 + Ω * C)⁻¹
    let U := Φ * C * W * Φ
    (Φ - U * ΦInv * Ω) * C = U * ΦInv := by
  intro ξ Φ ΦInv C Ω W U
  have hΦ : Φ * ΦInv = 1 := by
    ext i j
    simp only [Φ, ΦInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (lamePhi_ne_zero L hξ (hκ i) (hξκ i))
    · rfl
  have hW : (1 + Ω * C) * W = 1 := Matrix.mul_nonsing_inv _ hdet
  exact dlMatrix_wave_compact Φ Φ ΦInv C Ω W hΦ hW

/-! ### Dynamical relations for `solitonV` (`\eqref{eq:ua-dyna-a}`, `\eqref{eq:V-dyna-a}`) -/

/-- Forward $n$-shift relation `\eqref{eq:ua-dyna-a}` for `solitonV`:
$\widetilde{v_\alpha} - \frac{\boldsymbol{h}(\xi, -\delta, \alpha)}
{\boldsymbol{h}(\widetilde{\xi}, \delta, \alpha)}\,v_\alpha =
\boldsymbol{h}(\xi, -\delta, -\delta)
\big(\widetilde{s_{\alpha,\delta}} - \frac{1}{\boldsymbol{h}(\widetilde{\xi}, \delta, \alpha)}\big)
v_{-\delta}$. -/
theorem solitonV_shiftN {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hα : α ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hξδα : ckpParam ξ₀ δ ε ν n m l - δ + α ∉ L.lattice)
    (hξ2δα : ckpParam ξ₀ δ ε ν n m l - 2 * δ + α ∉ L.lattice)
    (hξα : ckpParam ξ₀ δ ε ν n m l + α ∉ L.lattice)
    (hαδ : α + δ ∉ L.lattice) (hαnδ : α - δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκα : ∀ i : Fin N, κ i + α ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hξακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + α + κ i ∉ L.lattice)
    (hξ2δακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + α + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonV L ξ₀ δ ε ν κ ρ₀ A α (n + 1) m l -
        (hKernel L ξ (-δ) α / hKernel L (ξ - 2 * δ) δ α) *
          solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l =
      hKernel L ξ (-δ) (-δ) *
        (solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l - 1 / hKernel L (ξ - 2 * δ) δ α) *
        solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l := by
  intro ξ
  have hh_da : hKernel L (ξ - 2 * δ) δ α ≠ 0 := by
    rw [hKernel_comm_right, hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα hδ
      (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα)]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ hδ
      (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ))
      (lamePhi_ne_zero L hα hδ hαδ))
      (lamePhi_ne_zero L hξ2δα hδ (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα))
  have hsetup := solitonV_shift_rank_one_setup L ξ₀ δ ε ν κ ρ₀ A hA n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hξ2δκ hdet hdet_shift
  dsimp only at hsetup
  rcases hsetup with ⟨hμ_ne, hK_bil_symm, _, hbil_yl, hbil_yr, hbil_main,
    he', hr'_eq, hV_nd, _, _⟩
  let h0 := hKernel L ξ (-δ) (-δ)
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let r' := solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l
  let y : Fin N → ℂ := fun i ↦ r i / hKernel L ξ (-δ) (κ i)
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  let K' := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)⁻¹ * A
  let μ : ℂ := 1 - h0 * (y ⬝ᵥ K.mulVec y)
  let e_a : Fin N → ℂ := fun i ↦ r i / hKernel L ξ α (κ i)
  let e_a' : Fin N → ℂ := fun i ↦ r' i / hKernel L (ξ - 2 * δ) α (κ i)
  have he_a' : hKernel L (ξ - 2 * δ) δ α • e_a' = h0 • y - hKernel L ξ (-δ) α • e_a := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have hg := vec_shift_gen_eq L ξ₀ δ ε ν α κ ρ₀ n m l hδ h2δ hα hξ hξδ hξ2δ hξδα hξ2δα hξα
      hκ hκδ hκnδ hξκ hξδκ hξ2δκ hξακ hξ2δακ hαδ hαnδ hκα i
    dsimp only at hg
    rw [hKernel_comm_right L (ξ - 2 * δ) δ α, hKernel_comm_right L ξ (-δ) α]
    exact hg
  have hV_a : solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l = 1 - e_a ⬝ᵥ K.mulVec r := by
    simp only [solitonV_def, dotProduct, Matrix.mulVec, e_a, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hV_a' : solitonV L ξ₀ δ ε ν κ ρ₀ A α (n + 1) m l = 1 - e_a' ⬝ᵥ K'.mulVec r' := by
    simp only [solitonV_def, ckpParam_shiftN, dotProduct, Matrix.mulVec, e_a', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hS_ad' : solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l = -(e_a' ⬝ᵥ K'.mulVec y) := by
    simp only [solitonS_def, ckpParam_shiftN]
    have he_inv : ∀ i, r' i * (hKernel L (ξ - 2 * δ) δ (κ i))⁻¹ = -y i := fun i ↦ by
      have hi := congrFun he' i
      dsimp only [Pi.neg_apply] at hi
      rwa [← div_eq_mul_inv]
    simp only [dotProduct, Matrix.mulVec, e_a', Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := he_inv j
    have hmul : r' i * (hKernel L (ξ - 2 * δ) α (κ i))⁻¹ * K' i j *
          (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j =
        (r' i / hKernel L (ξ - 2 * δ) α (κ i)) *
          (K' i j * (r' j * (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹)) := by ring
    change r' i * (hKernel L (ξ - 2 * δ) α (κ i))⁻¹ * K' i j *
          (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j =
        -(r' i / hKernel L (ξ - 2 * δ) α (κ i) * (K' i j * y j))
    rw [hmul, hj]; ring
  set c_da := hKernel L (ξ - 2 * δ) δ α
  set c_nda := hKernel L ξ (-δ) α
  have hKernel_shift_rel : c_da - c_nda = -h0 := by
    simp only [c_da, c_nda, h0, hKernel_def, L.weierstrassZeta_neg,
      show ξ - 2 * δ + δ + α = ξ - δ + α by ring,
      show ξ + -δ + α = ξ - δ + α by ring,
      show ξ + -δ + -δ = ξ - 2 * δ by ring]
    ring
  have h_ea'_exp : c_da * (e_a' ⬝ᵥ K'.mulVec r') =
      h0 * (y ⬝ᵥ K'.mulVec r') - c_nda * (e_a ⬝ᵥ K'.mulVec r') := by
    have h1 : c_da * (e_a' ⬝ᵥ K'.mulVec r') = (c_da • e_a') ⬝ᵥ K'.mulVec r' := by
      simp [smul_dotProduct]
    rw [h1, he_a', sub_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
  have h_ea'_y : c_da * (e_a' ⬝ᵥ K'.mulVec y) =
      h0 * (y ⬝ᵥ K'.mulVec y) - c_nda * (e_a ⬝ᵥ K'.mulVec y) := by
    have h1 : c_da * (e_a' ⬝ᵥ K'.mulVec y) = (c_da • e_a') ⬝ᵥ K'.mulVec y := by
      simp [smul_dotProduct]
    rw [h1, he_a', sub_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
  have hr'_let : r' = -r + h0 • y := hr'_eq
  have hr'_dot : ∀ u : Fin N → ℂ,
      u ⬝ᵥ K.mulVec r' = -(u ⬝ᵥ K.mulVec r) + h0 * (u ⬝ᵥ K.mulVec y) := by
    intro u; rw [hr'_let]
    simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have h_μea'r' : μ * (c_da * (e_a' ⬝ᵥ K'.mulVec r')) =
      -h0 * (y ⬝ᵥ K.mulVec r) + h0 ^ 2 * (y ⬝ᵥ K.mulVec y) +
        c_nda * μ * (e_a ⬝ᵥ K.mulVec r) -
        c_nda * h0 * (e_a ⬝ᵥ K.mulVec y) * (1 - y ⬝ᵥ K.mulVec r) := by
    rw [h_ea'_exp]
    have hyr := hbil_yl r'
    have hear := hbil_main e_a r'
    have h1 := hr'_dot y
    have h2 := hr'_dot e_a
    rw [hK_bil_symm e_a y] at h2
    have h3 : μ * (e_a ⬝ᵥ K'.mulVec r') =
        -μ * (e_a ⬝ᵥ K.mulVec r) + h0 * (e_a ⬝ᵥ K.mulVec y) * (1 - y ⬝ᵥ K.mulVec r) := by
      have hsub1 : μ * (e_a ⬝ᵥ K'.mulVec r') =
          μ * (e_a ⬝ᵥ K.mulVec r') + h0 * (e_a ⬝ᵥ K.mulVec y) * (y ⬝ᵥ K.mulVec r') := hear
      rw [h2, h1, hK_bil_symm y e_a] at hsub1
      dsimp only [μ] at hsub1 ⊢
      linear_combination hsub1
    dsimp only [μ] at hyr h3 ⊢
    linear_combination h0 * (hyr + h1) - c_nda * h3
  have h_μea'y : μ * (c_da * (e_a' ⬝ᵥ K'.mulVec y)) =
      h0 * (y ⬝ᵥ K.mulVec y) - c_nda * (e_a ⬝ᵥ K.mulVec y) := by
    rw [h_ea'_y]
    linear_combination h0 * hbil_yl y - c_nda * hbil_yr e_a
  rw [hV_a', hV_a, hS_ad', hV_nd]
  apply mul_left_cancel₀ (mul_ne_zero hμ_ne hh_da)
  have hLHS : μ * c_da * (1 - e_a' ⬝ᵥ K'.mulVec r' - c_nda / c_da * (1 - e_a ⬝ᵥ K.mulVec r)) =
      μ * c_da - μ * (c_da * (e_a' ⬝ᵥ K'.mulVec r')) - μ * c_nda * (1 - e_a ⬝ᵥ K.mulVec r) := by
    field_simp [hh_da]
  have hRHS : μ * c_da * (h0 * (-(e_a' ⬝ᵥ K'.mulVec y) - 1 / c_da) * (1 - y ⬝ᵥ K.mulVec r)) =
      -(h0 * (μ * (c_da * (e_a' ⬝ᵥ K'.mulVec y))) + μ * h0) * (1 - y ⬝ᵥ K.mulVec r) := by
    field_simp [hh_da]
    ring
  rw [hLHS, hRHS, h_μea'r', h_μea'y]
  dsimp only [μ]
  linear_combination μ * hKernel_shift_rel

/-- Diagonal forward $n$-shift identity `\eqref{eq:V-dyna-a}`:
$\frac{\widetilde{v_\delta}}{v_{-\delta}} =
1 - \boldsymbol{h}(\widetilde{\xi}, \delta, \delta)\,\widetilde{s_{\delta,\delta}} =
\frac{\tau}{\widetilde{\tau}}$. -/
theorem solitonV_diag_shiftN_eq_tau_ratio {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det)
    (hv_nd : solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l ≠ 0) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l / solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l =
        1 - hKernel L (ξ - 2 * δ) δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l ∧
      1 - hKernel L (ξ - 2 * δ) δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l =
        solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l := by
  intro ξ
  have hh_dd : hKernel L (ξ - 2 * δ) δ δ ≠ 0 := by
    rw [hKernel_shift_neg_symm]
    exact neg_ne_zero.mpr (hKernel_ndnd_ne_zero L hδ h2δ hξ hξδ hξ2δ)
  have hsetup := solitonV_shift_rank_one_setup L ξ₀ δ ε ν κ ρ₀ A hA n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hξ2δκ hdet hdet_shift
  dsimp only at hsetup
  rcases hsetup with ⟨hμ_ne, _, _, hbil_yl, _, _, he', hr'_eq, hV_nd, hV_d', htau⟩
  set K' := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)⁻¹ * A
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let r' := solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l
  let y : Fin N → ℂ := fun i ↦ r i / hKernel L ξ (-δ) (κ i)
  let h0 := hKernel L ξ (-δ) (-δ)
  let μ : ℂ := 1 - h0 * (y ⬝ᵥ K.mulVec y)
  have hr'_let : r' = -r + h0 • y := hr'_eq
  have hμ_let : μ ≠ 0 := hμ_ne
  have hS_dd' : 1 - hKernel L (ξ - 2 * δ) δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l =
      1 / μ := by
    have hS_eq : solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l = y ⬝ᵥ K'.mulVec y := by
      simp only [solitonS_def, ckpParam_shiftN, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hi_div : r' i / hKernel L (ξ - 2 * δ) δ (κ i) = -y i := congrFun he' i
      have hj_div : r' j / hKernel L (ξ - 2 * δ) δ (κ j) = -y j := congrFun he' j
      have hi : r' i * (hKernel L (ξ - 2 * δ) δ (κ i))⁻¹ = -y i := by
        simpa [div_eq_mul_inv] using hi_div
      have hj : (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j = -y j := by
        simpa [div_eq_mul_inv, mul_comm] using hj_div
      have hmul : r' i * (hKernel L (ξ - 2 * δ) δ (κ i))⁻¹ * K' i j *
            (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j =
          (r' i * (hKernel L (ξ - 2 * δ) δ (κ i))⁻¹) * K' i j *
            ((hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j) := by ring
      change r' i * (hKernel L (ξ - 2 * δ) δ (κ i))⁻¹ * K' i j *
            (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j = y i * (K' i j * y j)
      rw [hmul, hi, hj]; ring
    rw [hS_eq, hKernel_shift_neg_symm]
    have hyy : μ * (y ⬝ᵥ K'.mulVec y) = y ⬝ᵥ K.mulVec y := hbil_yl y
    have hyy' : (1 - h0 * (y ⬝ᵥ K.mulVec y)) * (y ⬝ᵥ K'.mulVec y) = y ⬝ᵥ K.mulVec y := hyy
    have hμ_ne' : 1 - h0 * (y ⬝ᵥ K.mulVec y) ≠ 0 := hμ_let
    dsimp only [μ]
    field_simp [hμ_ne']
    linear_combination h0 * hyy'
  have h_ua : solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l -
        (hKernel L ξ (-δ) δ / hKernel L (ξ - 2 * δ) δ δ) *
          solitonV L ξ₀ δ ε ν κ ρ₀ A δ n m l =
      hKernel L ξ (-δ) (-δ) *
        (solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l - 1 / hKernel L (ξ - 2 * δ) δ δ) *
        solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l := by
    rw [hKernel_self_neg, zero_div, zero_mul, sub_zero, hV_d', hV_nd]
    have hV_d'_μ :
        μ * (1 + y ⬝ᵥ K'.mulVec (solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)) =
          1 - y ⬝ᵥ K.mulVec (solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l) := by
      have hyr := hbil_yl (solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)
      have hlin : y ⬝ᵥ K.mulVec (solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l) =
          -(y ⬝ᵥ K.mulVec (solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l)) +
            h0 * (y ⬝ᵥ K.mulVec y) := by
        have hr'_let' : solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l =
            -solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l + h0 • y := hr'_let
        rw [hr'_let']
        simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add,
          dotProduct_neg, dotProduct_smul, smul_eq_mul]
      dsimp only [μ] at hyr ⊢
      linear_combination hyr + hlin
    have hRHS' : 1 - hKernel L (ξ - 2 * δ) δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l =
        h0 * (solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l - 1 / hKernel L (ξ - 2 * δ) δ δ) := by
      have hneg : hKernel L (ξ - 2 * δ) δ δ = -h0 := hKernel_shift_neg_symm L ξ δ
      have hh0 : h0 ≠ 0 := by
        intro h0z
        apply hh_dd
        rw [hneg, h0z, neg_zero]
      rw [hneg]
      field_simp [hh0]
      ring
    rw [← hRHS', hS_dd']
    apply mul_left_cancel₀ hμ_let
    rw [hV_d'_μ]
    dsimp only [y, K, r, ξ]
    field_simp [hμ_let]
  have h_tau' : solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l =
      (1 - hKernel L (ξ - 2 * δ) δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l) *
        solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l := by
    have htau_let : μ * solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l =
        solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l := htau
    rw [hS_dd', ← htau_let]
    field_simp [hμ_let]
  exact vShift_diag_eq_tau_ratio L ξ δ (solitonV L ξ₀ δ ε ν κ ρ₀ A δ n m l)
    (solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l) (solitonV L ξ₀ δ ε ν κ ρ₀ A (-δ) n m l)
    (solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l)
    (solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l) (solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l)
    hv_nd hdet_shift.ne_zero hh_dd h_ua h_tau'

end Papers.arxiv_2511_18300

end
