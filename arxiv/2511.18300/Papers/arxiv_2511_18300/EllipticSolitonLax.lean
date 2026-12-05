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
# Elliptic Soliton General-$\kappa$ Wave Functions and Lax Triplet

This module formalizes Section 3.3 and Section 4's general-$\kappa$ wave vector and Lax triplet
for `arXiv:2511.18300v1` (`Ell-CKP.tex`):

* Defining the general-$\kappa$ $N$-soliton wave vector `solitonWaveVec`
  (`\eqref{eq:uksoliton-CKP}`), scalar wave function `solitonPhi`, and auxiliary wave function
  `solitonPsi` (Section 3.3, line 820).
* Proving `solitonWaveVec_at_pole_eq_component` (`\eqref{eq:uksoliton-CKP}` at $\kappa = \kappa_s$),
  `solitonPhi_eq_bilinear`, the forward $n$-shift relation `solitonPhi_shiftN` (line 822), and the
  auxiliary shift relation `solitonPsi_shiftN` (`\eqref{eq:psi}`, line 835).
* Deriving all three equations of the lattice CKP Lax triplet (`soliton_laxTriplet_{first,second,
  third}_eq`, Section 3.3, lines 839–841, with the repaired `\widetilde{v_\delta}` denominator
  documented in `README.md#formalization-notes`).

## Source correspondence

* `Ell-CKP.tex`:
  - Section 3.3 (`\eqref{eq:bukrel-CKP}`, lines 820–841) and Section 4 (`\eqref{eq:uksoliton-CKP}`):
    `solitonWaveVec`, `solitonPhi`, `solitonPsi`, `solitonWaveVec_at_pole_eq_component`,
    `solitonPhi_shiftN`, `solitonPsi_shiftN`, `soliton_laxTriplet_{first,second,third}_eq`.

## Formalization Notes

* In `Ell-CKP.tex`, Section 3.3, line 839, the third-term
  denominator prints `\widetilde{v_\varepsilon}` instead of `\widetilde{v_\delta}`. Theorems
  `soliton_laxTriplet_{first,second,third}_eq` prove the derived Lax equations using the
  repaired `\widetilde{v_\delta}` denominator; see `README.md#formalization-notes` and
  `ErrataWitnesses.lean`.
-/

public section

noncomputable section

open Complex Matrix PeriodPair

namespace Papers.arxiv_2511_18300

/-! ### General-$\kappa$ wave vector and Lax wave functions (`\eqref{eq:uksoliton-CKP}`) -/

/-- General-$\kappa_0$ elliptic $N$-soliton wave vector $\boldsymbol{u}_{\kappa_0}$ solved from
`\eqref{eq:uksoliton-CKP}` (Section 4, line 854):
$(\boldsymbol{u}_{\kappa_0})_d = \rho_{\kappa_0}\big(\Phi_\xi(\kappa_0)\,\kappa_0^d -
\sum_{i,j} \Phi_\xi(\kappa_0 + \kappa_j)\,\sigma_{\kappa_j}\,A_{i,j}\,
(\boldsymbol{u}_{\kappa_i})_d\big)$. -/
@[expose] def solitonWaveVec {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) (d : ℤ) : ℂ :=
  let ρk := solitonPWF L δ ε ν κ₀ ρ₀_k n m l
  let ξ := ckpParam ξ₀ δ ε ν n m l
  ρk * (lamePhi L ξ κ₀ * spectralVec κ₀ d -
    ∑ i : Fin N, ∑ j : Fin N,
      A i j * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
        solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i)

/-- Definitional unfolding of `solitonWaveVec`. -/
theorem solitonWaveVec_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) (d : ℤ) :
    solitonWaveVec L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l d =
      let ρk := solitonPWF L δ ε ν κ₀ ρ₀_k n m l
      let ξ := ckpParam ξ₀ δ ε ν n m l
      ρk * (lamePhi L ξ κ₀ * spectralVec κ₀ d -
        ∑ i : Fin N, ∑ j : Fin N,
          A i j * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
            solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i) := rfl

/-- At a soliton pole parameter $\kappa_0 = \kappa_s$, $\rho_0 = \rho_s$, `solitonWaveVec`
recovers the $s$-th column `solitonWaveComponent` (`\eqref{eq:uksoliton-CKP}`, line 857). -/
theorem solitonWaveVec_at_pole_eq_component {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (d : ℤ) (s : Fin N) :
    solitonWaveVec L ξ₀ δ ε ν (κ s) (ρ₀ s) κ ρ₀ A n m l d =
      solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d s := by
  have heq := solitonWaveComponent_eq_uksoliton L ξ₀ δ ε ν κ ρ₀ A n m l hdet d s
  simp only [solitonWaveVec_def]
  have hsum : solitonPWF L δ ε ν (κ s) (ρ₀ s) n m l *
        (∑ i : Fin N, ∑ j : Fin N,
          A i j * lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ s + κ j) *
            solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
            solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i) =
      ∑ i : Fin N, ∑ j : Fin N,
        A i j * solitonPWF L δ ε ν (κ s) (ρ₀ s) n m l *
          lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ s + κ j) *
          solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
          solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [mul_sub, hsum]
  linear_combination -heq

/-- Scalar Lax wave function $\phi = {}^{t}\boldsymbol{e}\,\boldsymbol{u}_{\kappa_0} =
(\boldsymbol{u}_{\kappa_0})_0$ (Section 3.3, line 820). -/
@[expose] def solitonPhi {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) : ℂ :=
  solitonWaveVec L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l 0

/-- Definitional unfolding of `solitonPhi`. -/
theorem solitonPhi_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l =
      solitonWaveVec L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l 0 := rfl

/-- Auxiliary Lax wave function
$\psi_\alpha = {}^{t}\boldsymbol{e}\,\boldsymbol{h}^{-1}(\xi, \alpha, \boldsymbol{\Lambda})\,
\boldsymbol{u}_{\kappa_0}$ (Section 3.3, line 820), expressed in $N$-soliton form via
`\eqref{eq:uksoliton-CKP}` and `\eqref{eq:uksoliton-sq-CKP}`:
$\psi_\alpha = \rho_{\kappa_0}\,\Phi_\xi(\kappa_0) / \boldsymbol{h}(\xi, \alpha, \kappa_0) -
\sum_{i,j} r_i\,\boldsymbol{h}(\xi,\alpha,\kappa_i)^{-1}\,
\big((\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})^{-1}\boldsymbol{A}\big)_{i,j}\,
\big(\rho_{\kappa_0}\,\Phi_\xi(\kappa_0 + \kappa_j)\,\sigma_{\kappa_j}\big)$. -/
@[expose] def solitonPsi {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (n m l : ℤ) : ℂ :=
  let ξ := ckpParam ξ₀ δ ε ν n m l
  let ρk := solitonPWF L δ ε ν κ₀ ρ₀_k n m l
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  let c := fun j : Fin N ↦ ρk * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l
  ρk * lamePhi L ξ κ₀ / hKernel L ξ α κ₀ -
    ∑ i : Fin N, ∑ j : Fin N,
      r i * (hKernel L ξ α (κ i))⁻¹ * K i j * c j

/-- Definitional unfolding of `solitonPsi`. -/
theorem solitonPsi_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (n m l : ℤ) :
    solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A α n m l =
      let ξ := ckpParam ξ₀ δ ε ν n m l
      let ρk := solitonPWF L δ ε ν κ₀ ρ₀_k n m l
      let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
      let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
      let c := fun j : Fin N ↦ ρk * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l
      ρk * lamePhi L ξ κ₀ / hKernel L ξ α κ₀ -
        ∑ i : Fin N, ∑ j : Fin N,
          r i * (hKernel L ξ α (κ i))⁻¹ * K i j * c j := rfl

/-- Vector pairing form of `solitonPhi`:
$\phi = \rho_{\kappa_0}\,\Phi_\xi(\kappa_0) - \sum_{i,j} r_i\,K_{i,j}\,c_j$
where $c_j = \rho_{\kappa_0}\,\Phi_\xi(\kappa_0 + \kappa_j)\,\sigma_{\kappa_j}$. -/
theorem solitonPhi_eq_bilinear {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let ρk := solitonPWF L δ ε ν κ₀ ρ₀_k n m l
    let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
    let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
    let c := fun j : Fin N ↦
      ρk * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l
    solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l =
      ρk * lamePhi L ξ κ₀ - r ⬝ᵥ K.mulVec c := by
  intro ξ ρk r K c
  simp only [solitonPhi_def, solitonWaveVec_def, spectralVec_apply, zpow_zero, mul_one,
    solitonWaveComponent_def, solitonSpectralMatrix_def, one_mul]
  have h1 : ρk * ∑ i : Fin N, ∑ j : Fin N,
        A i j * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
          (∑ k : Fin N, r k *
            (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ k i) =
      r ⬝ᵥ K.mulVec c := by
    simp only [Finset.mul_sum, dotProduct, Matrix.mulVec, K, Matrix.mul_apply, Finset.sum_mul, c]
    calc (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          ρk * (A i j * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
            (r k * (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ k i)))
        = ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N,
            ρk * (A i j * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
              (r k * (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ k i)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin N, ∑ i : Fin N, ∑ j : Fin N,
            ρk * (A i j * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
              (r k * (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ k i)) :=
          Finset.sum_comm
      _ = ∑ k : Fin N, ∑ j : Fin N, ∑ i : Fin N,
            ρk * (A i j * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
              (r k * (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ k i)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin N, ∑ j : Fin N, ∑ i : Fin N,
            r k * ((1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ k i * A i j *
              (ρk * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l)) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  rw [mul_sub, h1]

/-! ### Private permutation & shift helpers for `solitonPhi` and `solitonPsi` -/

private lemma ckpLeftFactor_ne_zero_of (L : PeriodPair) {δ κ₀ : ℂ}
    (hδ : δ ∉ L.lattice) (hκ₀ : κ₀ ∉ L.lattice)
    (hκ₀δ : κ₀ - δ ∉ L.lattice) (hκ₀nδ : κ₀ + δ ∉ L.lattice) :
    ckpLeftFactor L δ κ₀ ≠ 0 := by
  have hnκ₀ : -κ₀ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hκ₀
  exact div_ne_zero (lamePhi_ne_zero L hδ hκ₀ (by rw [add_comm]; exact hκ₀nδ))
    (lamePhi_ne_zero L hδ hnκ₀
      (by rw [show δ + -κ₀ = -(κ₀ - δ) by ring, L.lattice.neg_mem_iff]; exact hκ₀δ))

private lemma hKernel_d_k_ne_zero (L : PeriodPair) {ξ δ k : ℂ}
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

private lemma hKernel_nd_k_ne_zero' (L : PeriodPair) {ξ δ k : ℂ}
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

private lemma pwf_r_shift_id (L : PeriodPair) {δ ξ κ₀ : ℂ}
    (hδ : δ ∉ L.lattice) (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice)
    (hξ2δ : ξ - 2 * δ ∉ L.lattice) (hκ₀ : κ₀ ∉ L.lattice)
    (hκ₀δ : κ₀ - δ ∉ L.lattice) (hκ₀nδ : κ₀ + δ ∉ L.lattice)
    (hξκ₀ : ξ + κ₀ ∉ L.lattice) (hξδκ₀ : ξ - δ + κ₀ ∉ L.lattice)
    (hξ2δκ₀ : ξ - 2 * δ + κ₀ ∉ L.lattice) :
    let h0 := hKernel L ξ (-δ) (-δ)
    let f0 := lamePhi L ξ κ₀
    let f' := ckpLeftFactor L δ κ₀ * lamePhi L (ξ - 2 * δ) κ₀
    f' / hKernel L (ξ - 2 * δ) δ κ₀ = -(f0 / hKernel L ξ (-δ) κ₀) ∧
      f' = -f0 + h0 * (f0 / hKernel L ξ (-δ) κ₀) := by
  intro h0 f0 f'
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hh1 := hKernel_eq_lamePhi_div L hξ2δ hδ
    (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ) hκ₀
    (by rw [show ξ - 2 * δ + δ + κ₀ = ξ - δ + κ₀ by ring]; exact hξδκ₀)
  have hh2 := hKernel_eq_lamePhi_div L hξ hnδ
    (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) hκ₀
    (by rw [show ξ + -δ + κ₀ = ξ - δ + κ₀ by ring]; exact hξδκ₀)
  have hneg_phi : lamePhi L (-δ) κ₀ = -lamePhi L δ (-κ₀) := by
    simpa [neg_neg] using lamePhi_neg_neg L δ (-κ₀)
  have hφ1 : lamePhi L δ κ₀ ≠ 0 :=
    lamePhi_ne_zero L hδ hκ₀ (by rw [add_comm]; exact hκ₀nδ)
  have hφ2 : lamePhi L (-δ) κ₀ ≠ 0 :=
    lamePhi_ne_zero L hnδ hκ₀ (by rw [show -δ + κ₀ = κ₀ - δ by ring]; exact hκ₀δ)
  have hφ3 : lamePhi L (ξ - 2 * δ) κ₀ ≠ 0 := lamePhi_ne_zero L hξ2δ hκ₀ hξ2δκ₀
  have hφ4 : lamePhi L ξ κ₀ ≠ 0 := lamePhi_ne_zero L hξ hκ₀ hξκ₀
  have hφ5 : lamePhi L (ξ - δ) κ₀ ≠ 0 := lamePhi_ne_zero L hξδ hκ₀ hξδκ₀
  have heq : f' / hKernel L (ξ - 2 * δ) δ κ₀ = -(f0 / hKernel L ξ (-δ) κ₀) := by
    dsimp only [f', f0]
    rw [hh1, hh2, show ξ - 2 * δ + δ = ξ - δ by ring, show ξ + -δ = ξ - δ by ring,
      ckpLeftFactor_def, hneg_phi]
    field_simp [hφ1, hφ2, hφ3, hφ4, hφ5]
  refine ⟨heq, ?_⟩
  have hhd_ne : hKernel L (ξ - 2 * δ) δ κ₀ ≠ 0 :=
    hKernel_d_k_ne_zero L hδ hξδ hξ2δ hκ₀ hκ₀nδ hξδκ₀ hξ2δκ₀
  have hhnd_ne : hKernel L ξ (-δ) κ₀ ≠ 0 :=
    hKernel_nd_k_ne_zero' L hδ hξ hξδ hκ₀ hκ₀δ hξκ₀ hξδκ₀
  have hhi : hKernel L (ξ - 2 * δ) δ κ₀ - hKernel L ξ (-δ) κ₀ = -h0 := by
    simp only [h0, hKernel_def, L.weierstrassZeta_neg,
      show ξ - 2 * δ + δ + κ₀ = ξ - δ + κ₀ by ring,
      show ξ + -δ + κ₀ = ξ - δ + κ₀ by ring,
      show ξ + -δ + -δ = ξ - 2 * δ by ring]
    ring
  have hf'_eq : f' = -(hKernel L (ξ - 2 * δ) δ κ₀ * (f0 / hKernel L ξ (-δ) κ₀)) := by
    field_simp [hhd_ne] at heq ⊢
    linear_combination heq
  have hy_eq : hKernel L ξ (-δ) κ₀ * (f0 / hKernel L ξ (-δ) κ₀) = f0 :=
    mul_div_cancel₀ _ hhnd_ne
  rw [hf'_eq]
  linear_combination -(f0 / hKernel L ξ (-δ) κ₀) * hhi - hy_eq

private lemma c_vec_shiftN_step {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ₀ : κ₀ ∉ L.lattice) (hκ₀δ : κ₀ - δ ∉ L.lattice) (hκ₀nδ : κ₀ + δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκ₀κ : ∀ i : Fin N, κ₀ + κ i ∉ L.lattice)
    (hξκ₀ : ckpParam ξ₀ δ ε ν n m l + κ₀ ∉ L.lattice)
    (hξδκ₀ : ckpParam ξ₀ δ ε ν n m l - δ + κ₀ ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let ρk := solitonPWF L δ ε ν κ₀ ρ₀_k n m l
    let ρk' := solitonPWF L δ ε ν κ₀ ρ₀_k (n + 1) m l
    let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
    let y : Fin N → ℂ := fun i ↦ r i / hKernel L ξ (-δ) (κ i)
    let y0 := ρk * (lamePhi L ξ κ₀ / hKernel L ξ (-δ) κ₀)
    let h0 := hKernel L ξ (-δ) (-δ)
    let c : Fin N → ℂ := fun j ↦
      ρk * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l
    let c' : Fin N → ℂ := fun j ↦
      ρk' * lamePhi L (ξ - 2 * δ) (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) (n + 1) m l
    c' = c - (h0 * y0) • y := by
  intro ξ ρk ρk' r y y0 h0 c c'
  ext j
  have hL0 : ckpLeftFactor L δ κ₀ ≠ 0 := ckpLeftFactor_ne_zero_of L hδ hκ₀ hκ₀δ hκ₀nδ
  have hLj : ckpLeftFactor L δ (κ j) ≠ 0 :=
    ckpLeftFactor_ne_zero_of L hδ (hκ j) (hκδ j) (hκnδ j)
  dsimp only [c', ρk', c, y0, y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [solitonPWF_shiftN L δ ε ν κ₀ ρ₀_k hL0 n m l,
    solitonPWF_shiftN L δ ε ν (κ j) (ρ₀ j) hLj n m l]
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hR0 : ckpRightFactor L δ κ₀ * ckpLeftFactor L δ κ₀ = 1 := by
    rw [ckpRightFactor_eq_inv_ckpLeftFactor, inv_mul_cancel₀ hL0]
  have hcauchy := cauchyKernel_ckp_shift_id L hδ hξ hξδ hξ2δ (hκ j) hκ₀ (hκδ j) hκ₀nδ
    (hκ₀κ j)
  have hmul : lamePhi L (ξ - 2 * δ) (κ₀ + κ j) * ckpLeftFactor L δ (κ j) *
        ckpLeftFactor L δ κ₀ =
      lamePhi L ξ (κ₀ + κ j) +
        L.weierstrassSigma (2 * δ) * lamePhi L (ξ - 2 * δ) (κ₀ + δ) *
          lamePhi L ξ (κ j - δ) * ckpLeftFactor L δ κ₀ := by
    dsimp only [ξ]
    linear_combination lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ₀ + κ j) * hR0 +
      ckpLeftFactor L δ κ₀ * hcauchy
  have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
  have hσξδ : L.weierstrassSigma (ξ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
  have hσξ2δ : L.weierstrassSigma (ξ - 2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ
  have hσκ₀ : L.weierstrassSigma κ₀ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ₀
  have hσκ₀δ : L.weierstrassSigma (κ₀ + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ₀nδ
  have hσκ₀mδ : L.weierstrassSigma (κ₀ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ₀δ
  have hσξκ₀ : L.weierstrassSigma (ξ + κ₀) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξκ₀
  have hσξδκ₀ : L.weierstrassSigma (ξ - δ + κ₀) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξδκ₀
  have hσκj : L.weierstrassSigma (κ j) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp (hκ j)
  have hσκjmδ : L.weierstrassSigma (κ j - δ) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp (hκδ j)
  have hσξκj : L.weierstrassSigma (ξ + κ j) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp (hξκ j)
  have hσξδκj : L.weierstrassSigma (ξ - δ + κ j) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp (hξδκ j)
  have hh1 := hKernel_eq_lamePhi_div L hξ hnδ
    (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) hnδ
    (by rw [show ξ + -δ + -δ = ξ - 2 * δ by ring]; exact hξ2δ)
  have hh2 := hKernel_eq_lamePhi_div L hξ hnδ
    (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) hκ₀
    (by rw [show ξ + -δ + κ₀ = ξ - δ + κ₀ by ring]; exact hξδκ₀)
  have hh3 := hKernel_eq_lamePhi_div L hξ hnδ
    (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) (hκ j)
    (by rw [show ξ + -δ + κ j = ξ - δ + κ j by ring]; exact hξδκ j)
  have hprod_id :
      L.weierstrassSigma (2 * δ) * lamePhi L (ξ - 2 * δ) (κ₀ + δ) *
        lamePhi L ξ (κ j - δ) * ckpLeftFactor L δ κ₀ =
      -(h0 * (lamePhi L ξ κ₀ / hKernel L ξ (-δ) κ₀) *
        (lamePhi L ξ (κ j) / hKernel L ξ (-δ) (κ j))) := by
    dsimp only [h0, ξ]
    rw [hh1, hh2, hh3, ckpLeftFactor_def]
    simp only [lamePhi_def, show -δ + -δ = -(2 * δ) by ring,
      show δ + -κ₀ = -(κ₀ - δ) by ring, show δ + κ₀ = κ₀ + δ by ring,
      show -δ + κ₀ = κ₀ - δ by ring, show -δ + κ j = κ j - δ by ring,
      show ckpParam ξ₀ δ ε ν n m l + -δ = ckpParam ξ₀ δ ε ν n m l - δ by ring,
      show ckpParam ξ₀ δ ε ν n m l - δ + -δ = ckpParam ξ₀ δ ε ν n m l - 2 * δ by ring,
      show ckpParam ξ₀ δ ε ν n m l - 2 * δ + (κ₀ + δ) =
        ckpParam ξ₀ δ ε ν n m l - δ + κ₀ by ring,
      show ckpParam ξ₀ δ ε ν n m l + (κ j - δ) =
        ckpParam ξ₀ δ ε ν n m l - δ + κ j by ring,
      L.weierstrassSigma_neg]
    dsimp only [ξ] at hσξ hσξδ hσξ2δ hσξκ₀ hσξδκ₀ hσξκj hσξδκj
    field_simp [hσ2δ, hσδ, hσξ, hσξδ, hσξ2δ, hσκ₀, hσκ₀δ, hσκ₀mδ, hσξκ₀, hσξδκ₀,
      hσκj, hσκjmδ, hσξκj, hσξδκj]
  calc (ckpLeftFactor L δ κ₀ * ρk) * lamePhi L (ξ - 2 * δ) (κ₀ + κ j) *
        (ckpLeftFactor L δ (κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l)
      = ρk * (lamePhi L (ξ - 2 * δ) (κ₀ + κ j) * ckpLeftFactor L δ (κ j) *
          ckpLeftFactor L δ κ₀) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l := by ring
    _ = ρk * (lamePhi L ξ (κ₀ + κ j) -
          h0 * (lamePhi L ξ κ₀ / hKernel L ξ (-δ) κ₀) *
            (lamePhi L ξ (κ j) / hKernel L ξ (-δ) (κ j))) *
          solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l := by rw [hmul, hprod_id]; ring
    _ = ρk * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l -
          h0 * (ρk * (lamePhi L ξ κ₀ / hKernel L ξ (-δ) κ₀)) *
            (r j / hKernel L ξ (-δ) (κ j)) := by
          dsimp only [r, solitonVecR_def]
          ring

/-- Forward $n$-shift relation for the scalar Lax wave function `solitonPhi`
(Section 3.3, line 822):
$\widetilde{\phi} = -\phi + \boldsymbol{h}(\xi, -\delta, -\delta)\,\widetilde{v_\delta}\,
\psi_{-\delta}$. -/
theorem solitonPhi_shiftN {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hκ₀ : κ₀ ∉ L.lattice) (hκ₀δ : κ₀ - δ ∉ L.lattice) (hκ₀nδ : κ₀ + δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκ₀κ : ∀ i : Fin N, κ₀ + κ i ∉ L.lattice)
    (hξκ₀ : ckpParam ξ₀ δ ε ν n m l + κ₀ ∉ L.lattice)
    (hξδκ₀ : ckpParam ξ₀ δ ε ν n m l - δ + κ₀ ∉ L.lattice)
    (hξ2δκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ₀ ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) m l =
      -solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l +
        hKernel L ξ (-δ) (-δ) * solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l *
          solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-δ) n m l := by
  intro ξ
  have hsetup := solitonV_shift_rank_one_setup L ξ₀ δ ε ν κ ρ₀ A hA n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hξ2δκ hdet hdet_shift
  dsimp only at hsetup
  rcases hsetup with ⟨hμ_ne, hK_bil_symm, _, hbil_yl, hbil_yr, hbil_main,
    _, hr'_eq, _, hV_d', _⟩
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let r' := solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  let K' := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)⁻¹ * A
  let y : Fin N → ℂ := fun i ↦ r i / hKernel L ξ (-δ) (κ i)
  let h0 := hKernel L ξ (-δ) (-δ)
  let μ : ℂ := 1 - h0 * (y ⬝ᵥ K.mulVec y)
  let ρk := solitonPWF L δ ε ν κ₀ ρ₀_k n m l
  let ρk' := solitonPWF L δ ε ν κ₀ ρ₀_k (n + 1) m l
  let c : Fin N → ℂ := fun j ↦
    ρk * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l
  let c' : Fin N → ℂ := fun j ↦
    ρk' * lamePhi L (ξ - 2 * δ) (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) (n + 1) m l
  let y0 : ℂ := ρk * (lamePhi L ξ κ₀ / hKernel L ξ (-δ) κ₀)
  let f0 : ℂ := ρk * lamePhi L ξ κ₀
  let f' : ℂ := ρk' * lamePhi L (ξ - 2 * δ) κ₀
  have hL0 : ckpLeftFactor L δ κ₀ ≠ 0 := ckpLeftFactor_ne_zero_of L hδ hκ₀ hκ₀δ hκ₀nδ
  have hpwf_id := pwf_r_shift_id L hδ hξ hξδ hξ2δ hκ₀ hκ₀δ hκ₀nδ hξκ₀ hξδκ₀ hξ2δκ₀
  dsimp only at hpwf_id
  have hf'_eq : f' = -f0 + h0 * y0 := by
    dsimp only [f', ρk', f0, y0]
    rw [solitonPWF_shiftN L δ ε ν κ₀ ρ₀_k hL0 n m l]
    linear_combination ρk * hpwf_id.2
  have hc'_eq : c' = c - (h0 * y0) • y :=
    c_vec_shiftN_step L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ n m l hδ h2δ hξ hξδ hξ2δ
      hκ₀ hκ₀δ hκ₀nδ hκ hκδ hκnδ hκ₀κ hξκ₀ hξδκ₀ hξκ hξδκ
  have hr'_let : r' = -r + h0 • y := hr'_eq
  have hPhi : solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l = f0 - r ⬝ᵥ K.mulVec c :=
    solitonPhi_eq_bilinear L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l
  have hPhi' : solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) m l =
      f' - r' ⬝ᵥ K'.mulVec c' := by
    simpa only [ckpParam_shiftN] using
      solitonPhi_eq_bilinear L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) m l
  have hPsi_nd : solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-δ) n m l =
      y0 - y ⬝ᵥ K.mulVec c := by
    simp only [solitonPsi_def, dotProduct, Matrix.mulVec, y0, y, c, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hVd'_μ : μ * solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l = 1 - y ⬝ᵥ K.mulVec r := by
    have hyr := hbil_yl r'
    have hlin : y ⬝ᵥ K.mulVec r' = -(y ⬝ᵥ K.mulVec r) + h0 * (y ⬝ᵥ K.mulVec y) := by
      rw [hr'_let]
      simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [hV_d']
    dsimp only [μ] at hyr ⊢
    linear_combination hyr + hlin
  have hr'K'c' : μ * (r' ⬝ᵥ K'.mulVec c') =
      -(μ * (r ⬝ᵥ K.mulVec c)) + h0 * (1 - y ⬝ᵥ K.mulVec r) * (y ⬝ᵥ K.mulVec c) +
        h0 * y0 * (y ⬝ᵥ K.mulVec r) - h0 ^ 2 * y0 * (y ⬝ᵥ K.mulVec y) := by
    have hrc : μ * (r ⬝ᵥ K'.mulVec c) =
        μ * (r ⬝ᵥ K.mulVec c) + h0 * (r ⬝ᵥ K.mulVec y) * (y ⬝ᵥ K.mulVec c) := hbil_main r c
    have hry : μ * (r ⬝ᵥ K'.mulVec y) = r ⬝ᵥ K.mulVec y := hbil_yr r
    have hyc : μ * (y ⬝ᵥ K'.mulVec c) = y ⬝ᵥ K.mulVec c := hbil_yl c
    have hyy : μ * (y ⬝ᵥ K'.mulVec y) = y ⬝ᵥ K.mulVec y := hbil_yl y
    have hdecomp : r' ⬝ᵥ K'.mulVec c' =
        -(r ⬝ᵥ K'.mulVec c) + h0 * y0 * (r ⬝ᵥ K'.mulVec y) +
          h0 * (y ⬝ᵥ K'.mulVec c) - h0 ^ 2 * y0 * (y ⬝ᵥ K'.mulVec y) := by
      rw [hr'_let, hc'_eq]
      simp only [add_dotProduct, neg_dotProduct, smul_dotProduct,
        Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    rw [hdecomp]
    rw [hK_bil_symm r y] at hrc hry
    dsimp only [μ, h0, y0, r, K, y, ρk, c] at hrc hry hyc hyy ⊢
    linear_combination -hrc + h0 * y0 * hry + h0 * hyc - h0 ^ 2 * y0 * hyy
  rw [hPhi', hPhi, hPsi_nd]
  apply mul_left_cancel₀ hμ_ne
  rw [mul_sub, hf'_eq, mul_add, mul_neg, mul_sub]
  have hprod : μ * (hKernel L ξ (-δ) (-δ) *
        solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l * (y0 - y ⬝ᵥ K.mulVec c)) =
      h0 * (μ * solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l) * (y0 - y ⬝ᵥ K.mulVec c) := by
    dsimp only [h0]; ring
  have hfact : μ * (-(f0 - r ⬝ᵥ K.mulVec c) +
        (hKernel L ξ (-δ) (-δ) * solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l * y0 -
          hKernel L ξ (-δ) (-δ) * solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l * (y ⬝ᵥ K.mulVec c))) =
      μ * -(f0 - r ⬝ᵥ K.mulVec c) +
        μ * (hKernel L ξ (-δ) (-δ) * solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l *
          (y0 - y ⬝ᵥ K.mulVec c)) := by ring
  rw [hfact, hprod, hVd'_μ, hr'K'c']
  dsimp only [μ, h0, y0, f0, r, K, y, ρk, c]
  ring

/-- Forward $n$-shift relation for `solitonPsi` (`\eqref{eq:psi}`, Section 3.3, line 835):
$\boldsymbol{h}(\widetilde{\xi}, \alpha, \delta)\,\widetilde{\psi_\alpha} =
-\boldsymbol{h}(\xi, \alpha, -\delta)\,\psi_\alpha +
\boldsymbol{h}(\xi, -\delta, -\delta)\big(1 - \boldsymbol{h}(\widetilde{\xi}, \alpha, \delta)\,
\widetilde{s_{\alpha,\delta}}\big)\,\psi_{-\delta}$. -/
theorem solitonPsi_shiftN {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hα : α ∉ L.lattice)
    (hκ₀ : κ₀ ∉ L.lattice) (hκ₀δ : κ₀ - δ ∉ L.lattice) (hκ₀nδ : κ₀ + δ ∉ L.lattice)
    (hκ₀α : κ₀ + α ∉ L.lattice)
    (hαδ : α + δ ∉ L.lattice) (hαnδ : α - δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hξα : ckpParam ξ₀ δ ε ν n m l + α ∉ L.lattice)
    (hξδα : ckpParam ξ₀ δ ε ν n m l - δ + α ∉ L.lattice)
    (hξ2δα : ckpParam ξ₀ δ ε ν n m l - 2 * δ + α ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκα : ∀ i : Fin N, κ i + α ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκ₀κ : ∀ i : Fin N, κ₀ + κ i ∉ L.lattice)
    (hξκ₀ : ckpParam ξ₀ δ ε ν n m l + κ₀ ∉ L.lattice)
    (hξδκ₀ : ckpParam ξ₀ δ ε ν n m l - δ + κ₀ ∉ L.lattice)
    (hξ2δκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ₀ ∉ L.lattice)
    (hξακ₀ : ckpParam ξ₀ δ ε ν n m l + α + κ₀ ∉ L.lattice)
    (hξ2δακ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * δ + α + κ₀ ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hξακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + α + κ i ∉ L.lattice)
    (hξ2δακ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + α + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    hKernel L (ξ - 2 * δ) α δ * solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A α (n + 1) m l =
      -hKernel L ξ α (-δ) * solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A α n m l +
        hKernel L ξ (-δ) (-δ) *
          (1 - hKernel L (ξ - 2 * δ) α δ * solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l) *
          solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-δ) n m l := by
  intro ξ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hsetup := solitonV_shift_rank_one_setup L ξ₀ δ ε ν κ ρ₀ A hA n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hξ2δκ hdet hdet_shift
  dsimp only at hsetup
  rcases hsetup with ⟨hμ_ne, hK_bil_symm, _, hbil_yl, hbil_yr, hbil_main,
    he', _, _, _, _⟩
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let r' := solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  let K' := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)⁻¹ * A
  let y : Fin N → ℂ := fun i ↦ r i / hKernel L ξ (-δ) (κ i)
  let h0 := hKernel L ξ (-δ) (-δ)
  let μ : ℂ := 1 - h0 * (y ⬝ᵥ K.mulVec y)
  let ρk := solitonPWF L δ ε ν κ₀ ρ₀_k n m l
  let ρk' := solitonPWF L δ ε ν κ₀ ρ₀_k (n + 1) m l
  let c : Fin N → ℂ := fun j ↦
    ρk * lamePhi L ξ (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l
  let c' : Fin N → ℂ := fun j ↦
    ρk' * lamePhi L (ξ - 2 * δ) (κ₀ + κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) (n + 1) m l
  let e_a : Fin N → ℂ := fun i ↦ r i / hKernel L ξ α (κ i)
  let e_a' : Fin N → ℂ := fun i ↦ r' i / hKernel L (ξ - 2 * δ) α (κ i)
  let y0 : ℂ := ρk * (lamePhi L ξ κ₀ / hKernel L ξ (-δ) κ₀)
  let z_a : ℂ := ρk * (lamePhi L ξ κ₀ / hKernel L ξ α κ₀)
  let z_a' : ℂ := ρk' * (lamePhi L (ξ - 2 * δ) κ₀ / hKernel L (ξ - 2 * δ) α κ₀)
  have hL0 : ckpLeftFactor L δ κ₀ ≠ 0 := ckpLeftFactor_ne_zero_of L hδ hκ₀ hκ₀δ hκ₀nδ
  have hpf0 : hKernel L (ξ - 2 * δ) δ κ₀ /
      (hKernel L (ξ - 2 * δ) α κ₀ * hKernel L ξ (-δ) κ₀) =
      (1 / hKernel L (ξ - 2 * δ) δ α) *
        (hKernel L ξ α (-δ) / hKernel L ξ α κ₀ -
          hKernel L ξ (-δ) (-δ) / hKernel L ξ (-δ) κ₀) :=
    hKernel_ckp_partial_fraction L hξ hξδ hξ2δ hδ h2δ hα hκ₀ hξα hξδα hξ2δα hαδ hαnδ
      hξκ₀ hξδκ₀ hξ2δκ₀ hκ₀nδ hκ₀δ (by rw [add_comm]; exact hκ₀α) hξακ₀ hξ2δακ₀
  have hne_da : hKernel L (ξ - 2 * δ) δ α ≠ 0 := by
    rw [hKernel_comm_right, hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα hδ
      (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα)]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ hδ
      (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ))
      (lamePhi_ne_zero L hα hδ hαδ))
      (lamePhi_ne_zero L hξ2δα hδ (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα))
  have hne_ak₀' : hKernel L (ξ - 2 * δ) α κ₀ ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα hκ₀ hξ2δακ₀]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ hκ₀ hξ2δκ₀)
      (lamePhi_ne_zero L hα hκ₀ (by rw [add_comm]; exact hκ₀α)))
      (lamePhi_ne_zero L hξ2δα hκ₀ hξ2δακ₀)
  have hne_ak₀ : hKernel L ξ α κ₀ ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ hα hξα hκ₀ hξακ₀]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ hκ₀ hξκ₀)
      (lamePhi_ne_zero L hα hκ₀ (by rw [add_comm]; exact hκ₀α)))
      (lamePhi_ne_zero L hξα hκ₀ hξακ₀)
  have hne_dk₀ : hKernel L (ξ - 2 * δ) δ κ₀ ≠ 0 :=
    hKernel_d_k_ne_zero L hδ hξδ hξ2δ hκ₀ hκ₀nδ hξδκ₀ hξ2δκ₀
  have hne_ndk₀ : hKernel L ξ (-δ) κ₀ ≠ 0 :=
    hKernel_nd_k_ne_zero' L hδ hξ hξδ hκ₀ hκ₀δ hξκ₀ hξδκ₀
  have hpwf_id := pwf_r_shift_id L hδ hξ hξδ hξ2δ hκ₀ hκ₀δ hκ₀nδ hξκ₀ hξδκ₀ hξ2δκ₀
  dsimp only at hpwf_id
  have hz_rel : hKernel L (ξ - 2 * δ) α δ * z_a' = h0 * y0 - hKernel L ξ α (-δ) * z_a := by
    have hrk' : ckpLeftFactor L δ κ₀ * lamePhi L (ξ - 2 * δ) κ₀ =
        -(lamePhi L ξ κ₀ / hKernel L ξ (-δ) κ₀) * hKernel L (ξ - 2 * δ) δ κ₀ :=
      (div_eq_iff hne_dk₀).mp hpwf_id.1
    dsimp only [z_a', ρk', z_a, y0]
    rw [solitonPWF_shiftN L δ ε ν κ₀ ρ₀_k hL0 n m l,
      show ckpLeftFactor L δ κ₀ * ρk * (lamePhi L (ξ - 2 * δ) κ₀ / hKernel L (ξ - 2 * δ) α κ₀) =
        ρk * ((ckpLeftFactor L δ κ₀ * lamePhi L (ξ - 2 * δ) κ₀) /
          hKernel L (ξ - 2 * δ) α κ₀) by ring,
      hrk', hKernel_comm_right L (ξ - 2 * δ) α δ]
    set phi0 := lamePhi L ξ κ₀
    have hmul : hKernel L (ξ - 2 * δ) δ α *
          ((-(phi0 / hKernel L ξ (-δ) κ₀) * hKernel L (ξ - 2 * δ) δ κ₀) /
            hKernel L (ξ - 2 * δ) α κ₀) =
        -(phi0 * hKernel L (ξ - 2 * δ) δ α *
          (hKernel L (ξ - 2 * δ) δ κ₀ /
            (hKernel L (ξ - 2 * δ) α κ₀ * hKernel L ξ (-δ) κ₀))) := by
      field_simp [hne_ak₀', hne_ndk₀]
    rw [show hKernel L (ξ - 2 * δ) δ α *
        (ρk * ((-(phi0 / hKernel L ξ (-δ) κ₀) * hKernel L (ξ - 2 * δ) δ κ₀) /
          hKernel L (ξ - 2 * δ) α κ₀)) =
      ρk * (hKernel L (ξ - 2 * δ) δ α *
        ((-(phi0 / hKernel L ξ (-δ) κ₀) * hKernel L (ξ - 2 * δ) δ κ₀) /
          hKernel L (ξ - 2 * δ) α κ₀)) by ring,
      hmul, hpf0]
    dsimp only [h0, z_a, y0]
    field_simp [hne_da, hne_ak₀, hne_ndk₀]
    ring
  have he_a' : hKernel L (ξ - 2 * δ) α δ • e_a' = h0 • y - hKernel L ξ α (-δ) • e_a := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have hne_ak_s : hKernel L (ξ - 2 * δ) α (κ i) ≠ 0 := by
      rw [hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα (hκ i) (hξ2δακ i)]
      exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ (hκ i) (hξ2δκ i))
        (lamePhi_ne_zero L hα (hκ i) (by rw [add_comm]; exact hκα i)))
        (lamePhi_ne_zero L hξ2δα (hκ i) (hξ2δακ i))
    have hne_ak : hKernel L ξ α (κ i) ≠ 0 := by
      rw [hKernel_eq_lamePhi_div L hξ hα hξα (hκ i) (hξακ i)]
      exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ (hκ i) (hξκ i))
        (lamePhi_ne_zero L hα (hκ i) (by rw [add_comm]; exact hκα i)))
        (lamePhi_ne_zero L hξα (hκ i) (hξακ i))
    have hne_dk_s : hKernel L (ξ - 2 * δ) δ (κ i) ≠ 0 :=
      hKernel_d_k_ne_zero L hδ hξδ hξ2δ (hκ i) (hκnδ i) (hξδκ i) (hξ2δκ i)
    have hne_ndk : hKernel L ξ (-δ) (κ i) ≠ 0 :=
      hKernel_nd_k_ne_zero' L hδ hξ hξδ (hκ i) (hκδ i) (hξκ i) (hξδκ i)
    have hpf_i := hKernel_ckp_partial_fraction L hξ hξδ hξ2δ hδ h2δ hα (hκ i)
      hξα hξδα hξ2δα hαδ hαnδ (hξκ i) (hξδκ i) (hξ2δκ i) (hκnδ i) (hκδ i)
      (by rw [add_comm]; exact hκα i) (hξακ i) (hξ2δακ i)
    have hi_neg := congrFun he' i
    dsimp only [Pi.neg_apply] at hi_neg
    have hr'_i : r' i = -(r i / hKernel L ξ (-δ) (κ i)) * hKernel L (ξ - 2 * δ) δ (κ i) :=
      (div_eq_iff hne_dk_s).mp hi_neg
    dsimp only [e_a', e_a, y, h0]
    rw [hr'_i, hKernel_comm_right L (ξ - 2 * δ) α δ]
    have h1 : hKernel L (ξ - 2 * δ) δ α *
          ((-(r i / hKernel L ξ (-δ) (κ i)) * hKernel L (ξ - 2 * δ) δ (κ i)) /
            hKernel L (ξ - 2 * δ) α (κ i)) =
        -(r i * hKernel L (ξ - 2 * δ) δ α *
          (hKernel L (ξ - 2 * δ) δ (κ i) /
            (hKernel L (ξ - 2 * δ) α (κ i) * hKernel L ξ (-δ) (κ i)))) := by
      field_simp [hne_ak_s, hne_ndk]
    rw [h1, hpf_i]
    dsimp only [ξ] at hne_da hne_ak hne_ndk ⊢
    field_simp [hne_da, hne_ak, hne_ndk]
    ring
  have hc'_eq : c' = c - (h0 * y0) • y :=
    c_vec_shiftN_step L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ n m l hδ h2δ hξ hξδ hξ2δ
      hκ₀ hκ₀δ hκ₀nδ hκ hκδ hκnδ hκ₀κ hξκ₀ hξδκ₀ hξκ hξδκ
  have hPsi_a : solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A α n m l = z_a - e_a ⬝ᵥ K.mulVec c := by
    simp only [solitonPsi_def, dotProduct, Matrix.mulVec, z_a, e_a, c, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hPsi_a' : solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A α (n + 1) m l =
      z_a' - e_a' ⬝ᵥ K'.mulVec c' := by
    simp only [solitonPsi_def, ckpParam_shiftN, dotProduct, Matrix.mulVec, z_a', e_a', c',
      Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hPsi_nd : solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-δ) n m l = y0 - y ⬝ᵥ K.mulVec c := by
    simp only [solitonPsi_def, dotProduct, Matrix.mulVec, y0, y, c, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hS_ad' : solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l = -(e_a' ⬝ᵥ K'.mulVec y) := by
    simp only [solitonS_def, ckpParam_shiftN, dotProduct, Matrix.mulVec, e_a', Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congrFun he' j
    dsimp only [Pi.neg_apply] at hj
    have hj' : r' j * (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ = -y j := by
      rwa [← div_eq_mul_inv]
    change r' i * (hKernel L (ξ - 2 * δ) α (κ i))⁻¹ * K' i j *
          (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j =
        -(r' i / hKernel L (ξ - 2 * δ) α (κ i) * (K' i j * y j))
    have hmul : r' i * (hKernel L (ξ - 2 * δ) α (κ i))⁻¹ * K' i j *
          (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹ * r' j =
        (r' i / hKernel L (ξ - 2 * δ) α (κ i)) *
          (K' i j * (r' j * (hKernel L (ξ - 2 * δ) δ (κ j))⁻¹)) := by ring
    rw [hmul, hj']
    ring
  set c_ad' := hKernel L (ξ - 2 * δ) α δ
  set c_and := hKernel L ξ α (-δ)
  have he_a'_exp : c_ad' * (e_a' ⬝ᵥ K'.mulVec c') =
      h0 * (y ⬝ᵥ K'.mulVec c') - c_and * (e_a ⬝ᵥ K'.mulVec c') := by
    have h1 : c_ad' * (e_a' ⬝ᵥ K'.mulVec c') = (c_ad' • e_a') ⬝ᵥ K'.mulVec c' := by
      simp [smul_dotProduct]
    rw [h1, he_a', sub_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
  have he_a'_y : c_ad' * (e_a' ⬝ᵥ K'.mulVec y) =
      h0 * (y ⬝ᵥ K'.mulVec y) - c_and * (e_a ⬝ᵥ K'.mulVec y) := by
    have h1 : c_ad' * (e_a' ⬝ᵥ K'.mulVec y) = (c_ad' • e_a') ⬝ᵥ K'.mulVec y := by
      simp [smul_dotProduct]
    rw [h1, he_a', sub_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
  have hμ_ea'y : μ * (c_ad' * (e_a' ⬝ᵥ K'.mulVec y)) =
      h0 * (y ⬝ᵥ K.mulVec y) - c_and * (e_a ⬝ᵥ K.mulVec y) := by
    rw [he_a'_y]
    linear_combination h0 * hbil_yl y - c_and * hbil_yr e_a
  have hμ_ea'c' : μ * (c_ad' * (e_a' ⬝ᵥ K'.mulVec c')) =
      h0 * (y ⬝ᵥ K.mulVec c) - h0 ^ 2 * y0 * (y ⬝ᵥ K.mulVec y) -
        c_and * μ * (e_a ⬝ᵥ K.mulVec c) +
        c_and * h0 * (e_a ⬝ᵥ K.mulVec y) * (y0 - y ⬝ᵥ K.mulVec c) := by
    have hyc : μ * (y ⬝ᵥ K'.mulVec c') =
        y ⬝ᵥ K.mulVec c - h0 * y0 * (y ⬝ᵥ K.mulVec y) := by
      have h1 : μ * (y ⬝ᵥ K'.mulVec c') = y ⬝ᵥ K.mulVec c' := hbil_yl c'
      have hlin : y ⬝ᵥ K.mulVec c' = y ⬝ᵥ K.mulVec c - h0 * y0 * (y ⬝ᵥ K.mulVec y) := by
        rw [hc'_eq]
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
      rw [h1, hlin]
    have heac : μ * (e_a ⬝ᵥ K'.mulVec c') =
        μ * (e_a ⬝ᵥ K.mulVec c) - h0 * (e_a ⬝ᵥ K.mulVec y) * (y0 - y ⬝ᵥ K.mulVec c) := by
      have hm_eac : μ * (e_a ⬝ᵥ K'.mulVec c) =
          μ * (e_a ⬝ᵥ K.mulVec c) + h0 * (e_a ⬝ᵥ K.mulVec y) * (y ⬝ᵥ K.mulVec c) :=
        hbil_main e_a c
      have hm_eay : μ * (e_a ⬝ᵥ K'.mulVec y) = e_a ⬝ᵥ K.mulVec y := hbil_yr e_a
      have hlin : e_a ⬝ᵥ K'.mulVec c' = e_a ⬝ᵥ K'.mulVec c - h0 * y0 * (e_a ⬝ᵥ K'.mulVec y) := by
        rw [hc'_eq]
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
      rw [hlin]
      calc μ * (e_a ⬝ᵥ K'.mulVec c - h0 * y0 * (e_a ⬝ᵥ K'.mulVec y))
          = μ * (e_a ⬝ᵥ K'.mulVec c) - h0 * y0 * (μ * (e_a ⬝ᵥ K'.mulVec y)) := by ring
        _ = (μ * (e_a ⬝ᵥ K.mulVec c) + h0 * (e_a ⬝ᵥ K.mulVec y) * (y ⬝ᵥ K.mulVec c)) -
              h0 * y0 * (e_a ⬝ᵥ K.mulVec y) := by rw [hm_eac, hm_eay]
        _ = μ * (e_a ⬝ᵥ K.mulVec c) - h0 * (e_a ⬝ᵥ K.mulVec y) * (y0 - y ⬝ᵥ K.mulVec c) := by ring
    calc μ * (c_ad' * (e_a' ⬝ᵥ K'.mulVec c'))
        = h0 * (μ * (y ⬝ᵥ K'.mulVec c')) - c_and * (μ * (e_a ⬝ᵥ K'.mulVec c')) := by
          rw [he_a'_exp]; ring
      _ = h0 * (y ⬝ᵥ K.mulVec c - h0 * y0 * (y ⬝ᵥ K.mulVec y)) -
            c_and * (μ * (e_a ⬝ᵥ K.mulVec c) -
              h0 * (e_a ⬝ᵥ K.mulVec y) * (y0 - y ⬝ᵥ K.mulVec c)) := by rw [hyc, heac]
      _ = h0 * (y ⬝ᵥ K.mulVec c) - h0 ^ 2 * y0 * (y ⬝ᵥ K.mulVec y) -
            c_and * μ * (e_a ⬝ᵥ K.mulVec c) +
            c_and * h0 * (e_a ⬝ᵥ K.mulVec y) * (y0 - y ⬝ᵥ K.mulVec c) := by ring
  rw [hPsi_a', hPsi_a, hPsi_nd, hS_ad']
  apply mul_left_cancel₀ hμ_ne
  have hlhs_eq : μ * (c_ad' * (z_a' - e_a' ⬝ᵥ K'.mulVec c')) =
      μ * (c_ad' * z_a') - μ * (c_ad' * (e_a' ⬝ᵥ K'.mulVec c')) := by
    ring
  have hrhs_eq :
      μ * (-c_and * (z_a - e_a ⬝ᵥ K.mulVec c) +
          h0 * (1 - c_ad' * -(e_a' ⬝ᵥ K'.mulVec y)) * (y0 - y ⬝ᵥ K.mulVec c)) =
        μ * -(c_and * z_a) + μ * c_and * (e_a ⬝ᵥ K.mulVec c) +
          (μ * h0 + h0 * (μ * (c_ad' * (e_a' ⬝ᵥ K'.mulVec y)))) * (y0 - y ⬝ᵥ K.mulVec c) := by
    ring
  change μ * (c_ad' * (z_a' - e_a' ⬝ᵥ K'.mulVec c')) =
    μ * (-c_and * (z_a - e_a ⬝ᵥ K.mulVec c) +
      h0 * (1 - c_ad' * -(e_a' ⬝ᵥ K'.mulVec y)) * (y0 - y ⬝ᵥ K.mulVec c))
  rw [hlhs_eq, hrhs_eq, hz_rel, hμ_ea'c', hμ_ea'y]
  dsimp only [μ]
  ring

private lemma solitonPWF_swapNM'' (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L ε δ ν κ ρ₀ m n l = solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF_def]; ring

private lemma solitonPWF_cyc' (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L ε ν δ κ ρ₀ m l n = solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF_def]; ring

private lemma solitonPWF_cyc2' (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L ν δ ε κ ρ₀ l n m = solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF_def]; ring

private lemma ckpParam_swapNM'' (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ ε δ ν m n l = ckpParam ξ₀ δ ε ν n m l := by
  simp only [ckpParam_def]; ring

private lemma ckpParam_cyc' (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ ε ν δ m l n = ckpParam ξ₀ δ ε ν n m l := by
  simp only [ckpParam_def]; ring

private lemma ckpParam_cyc2' (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ ν δ ε l n m = ckpParam ξ₀ δ ε ν n m l := by
  simp only [ckpParam_def]; ring

private lemma solitonCauchyMatrix_swapNM'' {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ ε δ ν κ ρ₀ m n l =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_swapNM'', ckpParam_swapNM'']

private lemma solitonCauchyMatrix_cyc' {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ ε ν δ κ ρ₀ m l n =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_cyc', ckpParam_cyc']

private lemma solitonCauchyMatrix_cyc2' {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ ν δ ε κ ρ₀ l n m =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_cyc2', ckpParam_cyc2']

private lemma solitonV_swapNM'' {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonV L ξ₀ ε δ ν κ ρ₀ A α m n l = solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l := by
  simp only [solitonV_def, solitonVecR_def, solitonPWF_swapNM'', solitonCauchyMatrix_swapNM'',
    ckpParam_swapNM'']

private lemma solitonV_cyc {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonV L ξ₀ ε ν δ κ ρ₀ A α m l n = solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l := by
  simp only [solitonV_def, solitonVecR_def, solitonPWF_cyc', solitonCauchyMatrix_cyc',
    ckpParam_cyc']

private lemma solitonV_cyc2 {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonV L ξ₀ ν δ ε κ ρ₀ A α l n m = solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l := by
  simp only [solitonV_def, solitonVecR_def, solitonPWF_cyc2', solitonCauchyMatrix_cyc2',
    ckpParam_cyc2']

private lemma solitonS_cyc {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonS L ξ₀ ε ν δ κ ρ₀ A α β m l n = solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l := by
  simp only [solitonS_def, solitonVecR_def, solitonPWF_cyc', solitonCauchyMatrix_cyc',
    ckpParam_cyc']

private lemma solitonS_cyc2 {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonS L ξ₀ ν δ ε κ ρ₀ A α β l n m = solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l := by
  simp only [solitonS_def, solitonVecR_def, solitonPWF_cyc2', solitonCauchyMatrix_cyc2',
    ckpParam_cyc2']

private lemma solitonWaveVec_swapNM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l d : ℤ) :
    solitonWaveVec L ξ₀ ε δ ν κ₀ ρ₀_k κ ρ₀ A m n l d =
      solitonWaveVec L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l d := by
  simp only [solitonWaveVec_def, solitonPWF_swapNM'', ckpParam_swapNM'',
    solitonWaveComponent_def, solitonVecR_def, solitonCauchyMatrix_swapNM'']

private lemma solitonWaveVec_cyc {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l d : ℤ) :
    solitonWaveVec L ξ₀ ε ν δ κ₀ ρ₀_k κ ρ₀ A m l n d =
      solitonWaveVec L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l d := by
  simp only [solitonWaveVec_def, solitonPWF_cyc', ckpParam_cyc',
    solitonWaveComponent_def, solitonVecR_def, solitonCauchyMatrix_cyc']

private lemma solitonWaveVec_cyc2 {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l d : ℤ) :
    solitonWaveVec L ξ₀ ν δ ε κ₀ ρ₀_k κ ρ₀ A l n m d =
      solitonWaveVec L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l d := by
  simp only [solitonWaveVec_def, solitonPWF_cyc2', ckpParam_cyc2',
    solitonWaveComponent_def, solitonVecR_def, solitonCauchyMatrix_cyc2']

private lemma solitonPhi_swapNM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonPhi L ξ₀ ε δ ν κ₀ ρ₀_k κ ρ₀ A m n l =
      solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l :=
  solitonWaveVec_swapNM L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l 0

private lemma solitonPhi_cyc {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonPhi L ξ₀ ε ν δ κ₀ ρ₀_k κ ρ₀ A m l n =
      solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l :=
  solitonWaveVec_cyc L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l 0

private lemma solitonPhi_cyc2 {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonPhi L ξ₀ ν δ ε κ₀ ρ₀_k κ ρ₀ A l n m =
      solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l :=
  solitonWaveVec_cyc2 L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l 0

private lemma solitonPsi_swapNM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (n m l : ℤ) :
    solitonPsi L ξ₀ ε δ ν κ₀ ρ₀_k κ ρ₀ A α m n l =
      solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A α n m l := by
  simp only [solitonPsi_def, ckpParam_swapNM'', solitonPWF_swapNM'', solitonVecR_def,
    solitonCauchyMatrix_swapNM'']

/-! ### Unconditional $N$-soliton Lax triplet (`Section 3.3, lines 839–841`) -/

/-- Unconditional $N$-soliton derivation of the first equation of the lattice CKP Lax triplet
(Section 3.3, line 839, with the repaired `\widetilde{v_\delta}` denominator documented in
`README.md#formalization-notes`). -/
theorem soliton_laxTriplet_first_eq {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hκ₀ : κ₀ ∉ L.lattice)
    (hκ₀δ : κ₀ - δ ∉ L.lattice) (hκ₀nδ : κ₀ + δ ∉ L.lattice)
    (hκ₀ε : κ₀ - ε ∉ L.lattice) (hκ₀nε : κ₀ + ε ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hξε : ckpParam ξ₀ δ ε ν n m l - ε ∉ L.lattice)
    (hξ2ε : ckpParam ξ₀ δ ε ν n m l - 2 * ε ∉ L.lattice)
    (hξδε : ckpParam ξ₀ δ ε ν n m l - δ - ε ∉ L.lattice)
    (hξ2δε : ckpParam ξ₀ δ ε ν n m l - 2 * δ - ε ∉ L.lattice)
    (hξ2δ2ε : ckpParam ξ₀ δ ε ν n m l - 2 * δ - 2 * ε ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκ₀κ : ∀ i : Fin N, κ₀ + κ i ∉ L.lattice)
    (hξκ₀ : ckpParam ξ₀ δ ε ν n m l + κ₀ ∉ L.lattice)
    (hξδκ₀ : ckpParam ξ₀ δ ε ν n m l - δ + κ₀ ∉ L.lattice)
    (hξ2δκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ₀ ∉ L.lattice)
    (hξεκ₀ : ckpParam ξ₀ δ ε ν n m l - ε + κ₀ ∉ L.lattice)
    (hξ2εκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * ε + κ₀ ∉ L.lattice)
    (hξ2δεκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * δ - ε + κ₀ ∉ L.lattice)
    (hξ2δ2εκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * δ - 2 * ε + κ₀ ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hξεκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ε + κ i ∉ L.lattice)
    (hξ2εκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ε + κ i ∉ L.lattice)
    (hξ2δεκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ - ε + κ i ∉ L.lattice)
    (hξ2δ2εκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ - 2 * ε + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_N : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det)
    (hdet_M : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n (m + 1) l).det)
    (hdet_NM : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) (m + 1) l).det)
    (hv_d_N : solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l ≠ 0)
    (hv_e_M : solitonV L ξ₀ δ ε ν κ ρ₀ A ε n (m + 1) l ≠ 0)
    (hv_e_NM : solitonV L ξ₀ δ ε ν κ ρ₀ A ε (n + 1) (m + 1) l ≠ 0) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let phi := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l
    let phi_N := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) m l
    let phi_M := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n (m + 1) l
    let phi_NM := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) (m + 1) l
    let v_d_N := solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l
    let v_e_M := solitonV L ξ₀ δ ε ν κ ρ₀ A ε n (m + 1) l
    let v_e_NM := solitonV L ξ₀ δ ε ν κ ρ₀ A ε (n + 1) (m + 1) l
    let s_ned_N := solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ (n + 1) m l
    (hKernel L (ξ - 2 * δ) δ (-ε) / hKernel L (ξ - 2 * δ) (-ε) (-ε)) * (phi_N + phi_NM) =
      -(hKernel L ξ (-δ) (-ε) / hKernel L ξ (-ε) (-ε)) * (v_e_NM / v_e_M) * (phi + phi_M) +
        (1 - hKernel L (ξ - 2 * δ) δ (-ε) * s_ned_N) *
          (v_e_NM / v_d_N) * (phi + phi_N) := by
  intro ξ phi phi_N phi_M phi_NM v_d_N v_e_M v_e_NM s_ned_N
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hnε : -ε ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hε
  have h2nε : -(2 * ε) ∉ L.lattice := by rwa [L.lattice.neg_mem_iff]
  have hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
      (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring])]
    exact div_ne_zero (mul_ne_zero
      (lamePhi_ne_zero L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring]))
      (lamePhi_ne_zero L hnδ hnδ
        (by rw [show -δ + -δ = -(2 * δ) by ring, L.lattice.neg_mem_iff]; exact h2δ)))
      (lamePhi_ne_zero L (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
        (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring]))
  have hh_nene : hKernel L ξ (-ε) (-ε) ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ hnε (by rwa [show ξ + -ε = ξ - ε by ring]) hnε
      (by rwa [show ξ + -ε + -ε = ξ - 2 * ε by ring])]
    exact div_ne_zero (mul_ne_zero
      (lamePhi_ne_zero L hξ hnε (by rwa [show ξ + -ε = ξ - ε by ring]))
      (lamePhi_ne_zero L hnε hnε
        (by rw [show -ε + -ε = -(2 * ε) by ring]; exact h2nε)))
      (lamePhi_ne_zero L (by rwa [show ξ + -ε = ξ - ε by ring]) hnε
        (by rwa [show ξ + -ε + -ε = ξ - 2 * ε by ring]))
  have hh_nene_N : hKernel L (ξ - 2 * δ) (-ε) (-ε) ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ2δ hnε (by rwa [show ξ - 2 * δ + -ε = ξ - 2 * δ - ε by ring])
      hnε (by rwa [show ξ - 2 * δ + -ε + -ε = ξ - 2 * δ - 2 * ε by ring])]
    exact div_ne_zero (mul_ne_zero
      (lamePhi_ne_zero L hξ2δ hnε (by rwa [show ξ - 2 * δ + -ε = ξ - 2 * δ - ε by ring]))
      (lamePhi_ne_zero L hnε hnε
        (by rw [show -ε + -ε = -(2 * ε) by ring]; exact h2nε)))
      (lamePhi_ne_zero L (by rwa [show ξ - 2 * δ + -ε = ξ - 2 * δ - ε by ring]) hnε
        (by rwa [show ξ - 2 * δ + -ε + -ε = ξ - 2 * δ - 2 * ε by ring]))
  have hphi_N := solitonPhi_shiftN L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A hA n m l hδ h2δ
    hκ₀ hκ₀δ hκ₀nδ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hκ₀κ
    hξκ₀ hξδκ₀ hξ2δκ₀ hξκ hξδκ hξ2δκ hdet hdet_N
  dsimp only at hphi_N
  have hphi_M := solitonPhi_shiftN L ξ₀ ε δ ν κ₀ ρ₀_k κ ρ₀ A hA m n l hε h2ε
    hκ₀ hκ₀ε hκ₀nε
    (by rw [ckpParam_swapNM'']; exact hξ)
    (by rw [ckpParam_swapNM'']; exact hξε)
    (by rw [ckpParam_swapNM'']; exact hξ2ε)
    hκ hκε hκnε hκκ hκ₀κ
    (by rw [ckpParam_swapNM'']; exact hξκ₀)
    (by rw [ckpParam_swapNM'']; exact hξεκ₀)
    (by rw [ckpParam_swapNM'']; exact hξ2εκ₀)
    (fun i ↦ by rw [ckpParam_swapNM'']; exact hξκ i)
    (fun i ↦ by rw [ckpParam_swapNM'']; exact hξεκ i)
    (fun i ↦ by rw [ckpParam_swapNM'']; exact hξ2εκ i)
    (by rw [solitonCauchyMatrix_swapNM'']; exact hdet)
    (by rw [solitonCauchyMatrix_swapNM'']; exact hdet_M)
  dsimp only at hphi_M
  rw [ckpParam_swapNM'',
    solitonPhi_swapNM L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n (m + 1) l,
    solitonPhi_swapNM L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l,
    solitonV_swapNM'', solitonPsi_swapNM] at hphi_M
  have hphi_NM := solitonPhi_shiftN L ξ₀ ε δ ν κ₀ ρ₀_k κ ρ₀ A hA m (n + 1) l hε h2ε
    hκ₀ hκ₀ε hκ₀nε
    (by rw [ckpParam_swapNM'', ckpParam_shiftN]; exact hξ2δ)
    (by rw [ckpParam_swapNM'', ckpParam_shiftN]; exact hξ2δε)
    (by rw [ckpParam_swapNM'', ckpParam_shiftN]; exact hξ2δ2ε)
    hκ hκε hκnε hκκ hκ₀κ
    (by rw [ckpParam_swapNM'', ckpParam_shiftN]; exact hξ2δκ₀)
    (by rw [ckpParam_swapNM'', ckpParam_shiftN]; exact hξ2δεκ₀)
    (by rw [ckpParam_swapNM'', ckpParam_shiftN]; exact hξ2δ2εκ₀)
    (fun i ↦ by rw [ckpParam_swapNM'', ckpParam_shiftN]; exact hξ2δκ i)
    (fun i ↦ by rw [ckpParam_swapNM'', ckpParam_shiftN]; exact hξ2δεκ i)
    (fun i ↦ by rw [ckpParam_swapNM'', ckpParam_shiftN]; exact hξ2δ2εκ i)
    (by rw [solitonCauchyMatrix_swapNM'']; exact hdet_N)
    (by rw [solitonCauchyMatrix_swapNM'']; exact hdet_NM)
  dsimp only at hphi_NM
  rw [ckpParam_swapNM'', ckpParam_shiftN,
    solitonPhi_swapNM L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) (m + 1) l,
    solitonPhi_swapNM L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) m l,
    solitonV_swapNM'', solitonPsi_swapNM] at hphi_NM
  have hpsi_step := solitonPsi_shiftN L ξ₀ δ ε ν κ₀ ρ₀_k (-ε) κ ρ₀ A hA n m l hδ h2δ hnε
    hκ₀ hκ₀δ hκ₀nδ
    (by rw [show κ₀ + -ε = κ₀ - ε by ring]; exact hκ₀ε)
    (by rw [show -ε + δ = -(ε - δ) by ring, L.lattice.neg_mem_iff]; exact hενδ)
    (by rw [show -ε - δ = -(ε + δ) by ring, L.lattice.neg_mem_iff]; exact hεδ)
    hξ hξδ hξ2δ
    (by rw [show ξ + -ε = ξ - ε by ring]; exact hξε)
    (by rw [show ξ - δ + -ε = ξ - δ - ε by ring]; exact hξδε)
    (by rw [show ξ - 2 * δ + -ε = ξ - 2 * δ - ε by ring]; exact hξ2δε)
    hκ hκδ hκnδ
    (fun i ↦ by rw [show κ i + -ε = κ i - ε by ring]; exact hκε i)
    hκκ hκ₀κ
    hξκ₀ hξδκ₀ hξ2δκ₀
    (by rw [show ξ + -ε + κ₀ = ξ - ε + κ₀ by ring]; exact hξεκ₀)
    (by rw [show ξ - 2 * δ + -ε + κ₀ = ξ - 2 * δ - ε + κ₀ by ring]; exact hξ2δεκ₀)
    hξκ hξδκ hξ2δκ
    (fun i ↦ by rw [show ξ + -ε + κ i = ξ - ε + κ i by ring]; exact hξεκ i)
    (fun i ↦ by rw [show ξ - 2 * δ + -ε + κ i = ξ - 2 * δ - ε + κ i by ring]; exact hξ2δεκ i)
    hdet hdet_N
  dsimp only at hpsi_step
  have hpsi_nd : solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-δ) n m l =
      (1 / (hKernel L ξ (-δ) (-δ) * v_d_N)) * (phi_N + phi) := by
    have hmul : hKernel L ξ (-δ) (-δ) * v_d_N *
        solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-δ) n m l = phi_N + phi := by
      dsimp only [phi_N, phi, v_d_N, ξ]
      linear_combination -hphi_N
    rw [one_div, mul_comm, ← div_eq_mul_inv, eq_div_iff (mul_ne_zero hh_ndnd hv_d_N)]
    linear_combination hmul
  have hpsi_ne : solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-ε) n m l =
      (1 / (hKernel L ξ (-ε) (-ε) * v_e_M)) * (phi_M + phi) := by
    have hmul : hKernel L ξ (-ε) (-ε) * v_e_M *
        solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-ε) n m l = phi_M + phi := by
      dsimp only [phi_M, phi, v_e_M, ξ]
      linear_combination -hphi_M
    rw [one_div, mul_comm, ← div_eq_mul_inv, eq_div_iff (mul_ne_zero hh_nene hv_e_M)]
    linear_combination hmul
  have hpsi_ne_N : solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-ε) (n + 1) m l =
      (1 / (hKernel L (ξ - 2 * δ) (-ε) (-ε) * v_e_NM)) * (phi_NM + phi_N) := by
    have hmul : hKernel L (ξ - 2 * δ) (-ε) (-ε) * v_e_NM *
        solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-ε) (n + 1) m l = phi_NM + phi_N := by
      dsimp only [phi_NM, phi_N, v_e_NM, ξ]
      linear_combination -hphi_NM
    rw [one_div, mul_comm, ← div_eq_mul_inv, eq_div_iff (mul_ne_zero hh_nene_N hv_e_NM)]
    linear_combination hmul
  exact laxTriplet_first_eq L ξ δ ε phi phi_N phi_M phi_NM v_d_N v_e_M v_e_NM s_ned_N
    (solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-δ) n m l)
    (solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-ε) n m l)
    (solitonPsi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (-ε) (n + 1) m l)
    hh_ndnd hh_nene hh_nene_N hv_d_N hv_e_M hv_e_NM hpsi_nd hpsi_ne hpsi_ne_N hpsi_step

/-- Unconditional $N$-soliton derivation of the second equation of the lattice CKP Lax triplet
(Section 3.3, line 841), by cyclic direction symmetry from `soliton_laxTriplet_first_eq`. -/
theorem soliton_laxTriplet_second_eq {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hν : ν ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hνε : ν + ε ∉ L.lattice) (hνnε : ν - ε ∉ L.lattice)
    (hκ₀ : κ₀ ∉ L.lattice)
    (hκ₀ε : κ₀ - ε ∉ L.lattice) (hκ₀nε : κ₀ + ε ∉ L.lattice)
    (hκ₀ν : κ₀ - ν ∉ L.lattice) (hκ₀nν : κ₀ + ν ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξε : ckpParam ξ₀ δ ε ν n m l - ε ∉ L.lattice)
    (hξ2ε : ckpParam ξ₀ δ ε ν n m l - 2 * ε ∉ L.lattice)
    (hξν : ckpParam ξ₀ δ ε ν n m l - ν ∉ L.lattice)
    (hξ2ν : ckpParam ξ₀ δ ε ν n m l - 2 * ν ∉ L.lattice)
    (hξεν : ckpParam ξ₀ δ ε ν n m l - ε - ν ∉ L.lattice)
    (hξ2εν : ckpParam ξ₀ δ ε ν n m l - 2 * ε - ν ∉ L.lattice)
    (hξ2ε2ν : ckpParam ξ₀ δ ε ν n m l - 2 * ε - 2 * ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκν : ∀ i : Fin N, κ i - ν ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκ₀κ : ∀ i : Fin N, κ₀ + κ i ∉ L.lattice)
    (hξκ₀ : ckpParam ξ₀ δ ε ν n m l + κ₀ ∉ L.lattice)
    (hξεκ₀ : ckpParam ξ₀ δ ε ν n m l - ε + κ₀ ∉ L.lattice)
    (hξ2εκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * ε + κ₀ ∉ L.lattice)
    (hξνκ₀ : ckpParam ξ₀ δ ε ν n m l - ν + κ₀ ∉ L.lattice)
    (hξ2νκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * ν + κ₀ ∉ L.lattice)
    (hξ2ενκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * ε - ν + κ₀ ∉ L.lattice)
    (hξ2ε2νκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * ε - 2 * ν + κ₀ ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξεκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ε + κ i ∉ L.lattice)
    (hξ2εκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ε + κ i ∉ L.lattice)
    (hξνκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ν + κ i ∉ L.lattice)
    (hξ2νκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ν + κ i ∉ L.lattice)
    (hξ2ενκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ε - ν + κ i ∉ L.lattice)
    (hξ2ε2νκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ε - 2 * ν + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_M : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n (m + 1) l).det)
    (hdet_L : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m (l + 1)).det)
    (hdet_ML : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n (m + 1) (l + 1)).det)
    (hv_e_M : solitonV L ξ₀ δ ε ν κ ρ₀ A ε n (m + 1) l ≠ 0)
    (hv_n_L : solitonV L ξ₀ δ ε ν κ ρ₀ A ν n m (l + 1) ≠ 0)
    (hv_n_ML : solitonV L ξ₀ δ ε ν κ ρ₀ A ν n (m + 1) (l + 1) ≠ 0) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let phi := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l
    let phi_M := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n (m + 1) l
    let phi_L := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m (l + 1)
    let phi_ML := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n (m + 1) (l + 1)
    let v_e_M := solitonV L ξ₀ δ ε ν κ ρ₀ A ε n (m + 1) l
    let v_n_L := solitonV L ξ₀ δ ε ν κ ρ₀ A ν n m (l + 1)
    let v_n_ML := solitonV L ξ₀ δ ε ν κ ρ₀ A ν n (m + 1) (l + 1)
    let s_nne_M := solitonS L ξ₀ δ ε ν κ ρ₀ A (-ν) ε n (m + 1) l
    (hKernel L (ξ - 2 * ε) ε (-ν) / hKernel L (ξ - 2 * ε) (-ν) (-ν)) * (phi_M + phi_ML) =
      -(hKernel L ξ (-ε) (-ν) / hKernel L ξ (-ν) (-ν)) * (v_n_ML / v_n_L) * (phi + phi_L) +
        (1 - hKernel L (ξ - 2 * ε) ε (-ν) * s_nne_M) *
          (v_n_ML / v_e_M) * (phi + phi_M) := by
  have h := soliton_laxTriplet_first_eq L ξ₀ ε ν δ κ₀ ρ₀_k κ ρ₀ A hA m l n
    hε h2ε hν h2ν hνε hνnε hκ₀ hκ₀ε hκ₀nε hκ₀ν hκ₀nν
    (by rw [ckpParam_cyc']; exact hξ)
    (by rw [ckpParam_cyc']; exact hξε)
    (by rw [ckpParam_cyc']; exact hξ2ε)
    (by rw [ckpParam_cyc']; exact hξν)
    (by rw [ckpParam_cyc']; exact hξ2ν)
    (by rw [ckpParam_cyc']; exact hξεν)
    (by rw [ckpParam_cyc']; exact hξ2εν)
    (by rw [ckpParam_cyc']; exact hξ2ε2ν)
    hκ hκε hκnε hκν hκnν hκκ hκ₀κ
    (by rw [ckpParam_cyc']; exact hξκ₀)
    (by rw [ckpParam_cyc']; exact hξεκ₀)
    (by rw [ckpParam_cyc']; exact hξ2εκ₀)
    (by rw [ckpParam_cyc']; exact hξνκ₀)
    (by rw [ckpParam_cyc']; exact hξ2νκ₀)
    (by rw [ckpParam_cyc']; exact hξ2ενκ₀)
    (by rw [ckpParam_cyc']; exact hξ2ε2νκ₀)
    (fun i ↦ by rw [ckpParam_cyc']; exact hξκ i)
    (fun i ↦ by rw [ckpParam_cyc']; exact hξεκ i)
    (fun i ↦ by rw [ckpParam_cyc']; exact hξ2εκ i)
    (fun i ↦ by rw [ckpParam_cyc']; exact hξνκ i)
    (fun i ↦ by rw [ckpParam_cyc']; exact hξ2νκ i)
    (fun i ↦ by rw [ckpParam_cyc']; exact hξ2ενκ i)
    (fun i ↦ by rw [ckpParam_cyc']; exact hξ2ε2νκ i)
    (by rw [solitonCauchyMatrix_cyc']; exact hdet)
    (by rw [solitonCauchyMatrix_cyc']; exact hdet_M)
    (by rw [solitonCauchyMatrix_cyc']; exact hdet_L)
    (by rw [solitonCauchyMatrix_cyc']; exact hdet_ML)
    (by rw [solitonV_cyc]; exact hv_e_M)
    (by rw [solitonV_cyc]; exact hv_n_L)
    (by rw [solitonV_cyc]; exact hv_n_ML)
  simpa only [ckpParam_cyc', solitonPhi_cyc, solitonV_cyc, solitonS_cyc] using h

/-- Unconditional $N$-soliton derivation of the third equation of the lattice CKP Lax triplet
(Section 3.3, line 841), by cyclic direction symmetry from `soliton_laxTriplet_first_eq`. -/
theorem soliton_laxTriplet_third_eq {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν κ₀ ρ₀_k : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hν : ν ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hδν : δ + ν ∉ L.lattice) (hδnν : δ - ν ∉ L.lattice)
    (hκ₀ : κ₀ ∉ L.lattice)
    (hκ₀ν : κ₀ - ν ∉ L.lattice) (hκ₀nν : κ₀ + ν ∉ L.lattice)
    (hκ₀δ : κ₀ - δ ∉ L.lattice) (hκ₀nδ : κ₀ + δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξν : ckpParam ξ₀ δ ε ν n m l - ν ∉ L.lattice)
    (hξ2ν : ckpParam ξ₀ δ ε ν n m l - 2 * ν ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hξνδ : ckpParam ξ₀ δ ε ν n m l - ν - δ ∉ L.lattice)
    (hξ2νδ : ckpParam ξ₀ δ ε ν n m l - 2 * ν - δ ∉ L.lattice)
    (hξ2ν2δ : ckpParam ξ₀ δ ε ν n m l - 2 * ν - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκν : ∀ i : Fin N, κ i - ν ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hκ₀κ : ∀ i : Fin N, κ₀ + κ i ∉ L.lattice)
    (hξκ₀ : ckpParam ξ₀ δ ε ν n m l + κ₀ ∉ L.lattice)
    (hξνκ₀ : ckpParam ξ₀ δ ε ν n m l - ν + κ₀ ∉ L.lattice)
    (hξ2νκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * ν + κ₀ ∉ L.lattice)
    (hξδκ₀ : ckpParam ξ₀ δ ε ν n m l - δ + κ₀ ∉ L.lattice)
    (hξ2δκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ₀ ∉ L.lattice)
    (hξ2νδκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * ν - δ + κ₀ ∉ L.lattice)
    (hξ2ν2δκ₀ : ckpParam ξ₀ δ ε ν n m l - 2 * ν - 2 * δ + κ₀ ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξνκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ν + κ i ∉ L.lattice)
    (hξ2νκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ν + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξ2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * δ + κ i ∉ L.lattice)
    (hξ2νδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ν - δ + κ i ∉ L.lattice)
    (hξ2ν2δκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - 2 * ν - 2 * δ + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (hdet_L : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m (l + 1)).det)
    (hdet_N : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det)
    (hdet_LN : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m (l + 1)).det)
    (hv_n_L : solitonV L ξ₀ δ ε ν κ ρ₀ A ν n m (l + 1) ≠ 0)
    (hv_d_N : solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l ≠ 0)
    (hv_d_LN : solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m (l + 1) ≠ 0) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let phi := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l
    let phi_L := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m (l + 1)
    let phi_N := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) m l
    let phi_LN := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) m (l + 1)
    let v_n_L := solitonV L ξ₀ δ ε ν κ ρ₀ A ν n m (l + 1)
    let v_d_N := solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l
    let v_d_LN := solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m (l + 1)
    let s_ndn_L := solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m (l + 1)
    (hKernel L (ξ - 2 * ν) ν (-δ) / hKernel L (ξ - 2 * ν) (-δ) (-δ)) * (phi_L + phi_LN) =
      -(hKernel L ξ (-ν) (-δ) / hKernel L ξ (-δ) (-δ)) * (v_d_LN / v_d_N) * (phi + phi_N) +
        (1 - hKernel L (ξ - 2 * ν) ν (-δ) * s_ndn_L) *
          (v_d_LN / v_n_L) * (phi + phi_L) := by
  have h := soliton_laxTriplet_first_eq L ξ₀ ν δ ε κ₀ ρ₀_k κ ρ₀ A hA l n m
    hν h2ν hδ h2δ hδν hδnν hκ₀ hκ₀ν hκ₀nν hκ₀δ hκ₀nδ
    (by rw [ckpParam_cyc2']; exact hξ)
    (by rw [ckpParam_cyc2']; exact hξν)
    (by rw [ckpParam_cyc2']; exact hξ2ν)
    (by rw [ckpParam_cyc2']; exact hξδ)
    (by rw [ckpParam_cyc2']; exact hξ2δ)
    (by rw [ckpParam_cyc2']; exact hξνδ)
    (by rw [ckpParam_cyc2']; exact hξ2νδ)
    (by rw [ckpParam_cyc2']; exact hξ2ν2δ)
    hκ hκν hκnν hκδ hκnδ hκκ hκ₀κ
    (by rw [ckpParam_cyc2']; exact hξκ₀)
    (by rw [ckpParam_cyc2']; exact hξνκ₀)
    (by rw [ckpParam_cyc2']; exact hξ2νκ₀)
    (by rw [ckpParam_cyc2']; exact hξδκ₀)
    (by rw [ckpParam_cyc2']; exact hξ2δκ₀)
    (by rw [ckpParam_cyc2']; exact hξ2νδκ₀)
    (by rw [ckpParam_cyc2']; exact hξ2ν2δκ₀)
    (fun i ↦ by rw [ckpParam_cyc2']; exact hξκ i)
    (fun i ↦ by rw [ckpParam_cyc2']; exact hξνκ i)
    (fun i ↦ by rw [ckpParam_cyc2']; exact hξ2νκ i)
    (fun i ↦ by rw [ckpParam_cyc2']; exact hξδκ i)
    (fun i ↦ by rw [ckpParam_cyc2']; exact hξ2δκ i)
    (fun i ↦ by rw [ckpParam_cyc2']; exact hξ2νδκ i)
    (fun i ↦ by rw [ckpParam_cyc2']; exact hξ2ν2δκ i)
    (by rw [solitonCauchyMatrix_cyc2']; exact hdet)
    (by rw [solitonCauchyMatrix_cyc2']; exact hdet_L)
    (by rw [solitonCauchyMatrix_cyc2']; exact hdet_N)
    (by rw [solitonCauchyMatrix_cyc2']; exact hdet_LN)
    (by rw [solitonV_cyc2]; exact hv_n_L)
    (by rw [solitonV_cyc2]; exact hv_d_N)
    (by rw [solitonV_cyc2]; exact hv_d_LN)
  simpa only [ckpParam_cyc2', solitonPhi_cyc2, solitonV_cyc2, solitonS_cyc2] using h

end Papers.arxiv_2511_18300

end
