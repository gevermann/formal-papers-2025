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

public import Papers.arxiv_2511_18300.EllipticSolitons

/-!
# Elliptic $N$-Soliton Solutions and Non-Degenerate Lemniscatic Witnesses

This module completes Section 4 of `arXiv:2511.18300v1`
(`Ell-CKP.tex`), establishing:

* Lattice-direction permutation symmetries (`(δ, n) ↔ (ε, m)`, `(δ, n) ↔ (ν, l)`, and
  `(ε, m) ↔ (ν, l)`) of the $N$-soliton quantities `solitonPWF`, `ckpParam`,
  `solitonCauchyMatrix`, `solitonTau`, `solitonS`, and `solitonF`.
* Forward $m$- and $l$-shift relations (`solitonTau_shiftM`, `solitonTau_shiftL`,
  `solitonS_shiftM`, `solitonS_shiftL`) and the general squared $s_{\alpha,\beta}$ relation
  `soliton_one_sub_hKernel_mul_s_sq` (`\eqref{rel:CKP-f}`).
* Verification that for arbitrary soliton number $N \in \mathbb{N}$ and symmetric coupling matrix
  $\boldsymbol{A}^T = \boldsymbol{A}$, the $N$-soliton function
  `solitonF` (`f = \sigma(\xi)\tau`) solves the elliptically parametrized lattice CKP equation
  `\eqref{eq:CKP-tau-f}` (`IsEllipticLatticeCKP`) and its gauge transform `solitonGaugeF` solves
  the parameter-free lattice CKP equation `\eqref{eq:CKP}` (`IsLatticeCKP`).
* The $1$-soliton specialization (`isEllipticLatticeCKP_oneSoliton`,
  `isLatticeCKP_oneSoliton_gauge`). (See `EllipticSolitonWitness` for the explicit non-degenerate
  witness on `PeriodPair.lemniscatic`.)

## Main results

* `Papers.arxiv_2511_18300.solitonTau_shiftM`, `Papers.arxiv_2511_18300.solitonTau_shiftL`,
  `Papers.arxiv_2511_18300.solitonS_shiftM`, `Papers.arxiv_2511_18300.solitonS_shiftL`:
  $m$- and $l$-direction $\tau$- and $s$-shift identities.
* `Papers.arxiv_2511_18300.soliton_one_sub_hKernel_mul_s_sq`:
  $(1 - \boldsymbol{h}(\xi, \delta, \varepsilon)\,s_{\delta,\varepsilon})^2$ formula
  (`\eqref{rel:CKP-f}`).
* `Papers.arxiv_2511_18300.isEllipticLatticeCKP_solitonF`,
  `Papers.arxiv_2511_18300.isLatticeCKP_solitonGaugeF`: arbitrary-$N$ elliptic soliton
  solution theorems for `\eqref{eq:CKP-tau-f}` and `\eqref{eq:CKP}`.
* `Papers.arxiv_2511_18300.isEllipticLatticeCKP_oneSoliton`,
  `Papers.arxiv_2511_18300.isLatticeCKP_oneSoliton_gauge`: $1$-soliton solution corollaries.

## Source correspondence

* `Ell-CKP.tex`:
  - Section 3.1 (line 745) and Section 3.2 (`\eqref{rel:CKP-f}`): direction-permutation
    symmetries and squared $(1 - \boldsymbol{h}\,s)^2$ identities for the soliton ansatz.
  - Section 4 (lines 847–892, `\eqref{eq:tausol}`): `isEllipticLatticeCKP_solitonF`,
    `isLatticeCKP_solitonGaugeF`, `isEllipticLatticeCKP_oneSoliton`,
    `isLatticeCKP_oneSoliton_gauge`.

## Formalization Notes

None (for Section 4).
-/

public section

noncomputable section

open Complex Matrix PeriodPair

namespace Papers.arxiv_2511_18300

/-! ### Direction-permutation symmetries of the $N$-soliton ansatz -/

private lemma ckpParam_swapNM (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ ε δ ν m n l = ckpParam ξ₀ δ ε ν n m l := by
  simp only [ckpParam_def]
  ring

private lemma ckpParam_swapNL (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ ν ε δ l m n = ckpParam ξ₀ δ ε ν n m l := by
  simp only [ckpParam_def]
  ring

private lemma ckpParam_swapML (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ δ ν ε n l m = ckpParam ξ₀ δ ε ν n m l := by
  simp only [ckpParam_def]
  ring

private lemma solitonPWF_swapNM (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L ε δ ν κ ρ₀ m n l = solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF_def]
  ring

private lemma solitonPWF_swapNL (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L ν ε δ κ ρ₀ l m n = solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF_def]
  ring

private lemma solitonPWF_swapML (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L δ ν ε κ ρ₀ n l m = solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF_def]
  ring

private lemma solitonCauchyMatrix_swapNM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ ε δ ν κ ρ₀ m n l =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_swapNM, ckpParam_swapNM]

private lemma solitonCauchyMatrix_swapNL {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ ν ε δ κ ρ₀ l m n =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_swapNL, ckpParam_swapNL]

private lemma solitonCauchyMatrix_swapML {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ δ ν ε κ ρ₀ n l m =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_swapML, ckpParam_swapML]

private lemma solitonVecR_swapNM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) (i : Fin N) :
    solitonVecR L ξ₀ ε δ ν κ ρ₀ m n l i = solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i := by
  simp only [solitonVecR_def, solitonPWF_swapNM, ckpParam_swapNM]

private lemma solitonVecR_swapNL {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) (i : Fin N) :
    solitonVecR L ξ₀ ν ε δ κ ρ₀ l m n i = solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i := by
  simp only [solitonVecR_def, solitonPWF_swapNL, ckpParam_swapNL]

private lemma solitonVecR_swapML {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) (i : Fin N) :
    solitonVecR L ξ₀ δ ν ε κ ρ₀ n l m i = solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i := by
  simp only [solitonVecR_def, solitonPWF_swapML, ckpParam_swapML]

/-- Direction-permutation symmetry `(δ, n) ↔ (ε, m)` of `solitonTau`. -/
theorem solitonTau_swapNM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonTau L ξ₀ ε δ ν κ ρ₀ A m n l = solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  simp only [solitonTau_def, solitonCauchyMatrix_swapNM]

/-- Direction-permutation symmetry `(δ, n) ↔ (ν, l)` of `solitonTau`. -/
theorem solitonTau_swapNL {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonTau L ξ₀ ν ε δ κ ρ₀ A l m n = solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  simp only [solitonTau_def, solitonCauchyMatrix_swapNL]

/-- Direction-permutation symmetry `(ε, m) ↔ (ν, l)` of `solitonTau`. -/
theorem solitonTau_swapML {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonTau L ξ₀ δ ν ε κ ρ₀ A n l m = solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  simp only [solitonTau_def, solitonCauchyMatrix_swapML]

/-- Direction-permutation symmetry `(δ, n) ↔ (ε, m)` of `solitonS`. -/
theorem solitonS_swapNM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α β : ℂ) (n m l : ℤ) :
    solitonS L ξ₀ ε δ ν κ ρ₀ A α β m n l = solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l := by
  simp only [solitonS_def, solitonVecR_swapNM, solitonCauchyMatrix_swapNM, ckpParam_swapNM]

/-- Direction-permutation symmetry `(δ, n) ↔ (ν, l)` of `solitonS`. -/
theorem solitonS_swapNL {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α β : ℂ) (n m l : ℤ) :
    solitonS L ξ₀ ν ε δ κ ρ₀ A α β l m n = solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l := by
  simp only [solitonS_def, solitonVecR_swapNL, solitonCauchyMatrix_swapNL, ckpParam_swapNL]

/-- Direction-permutation symmetry `(ε, m) ↔ (ν, l)` of `solitonS`. -/
theorem solitonS_swapML {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α β : ℂ) (n m l : ℤ) :
    solitonS L ξ₀ δ ν ε κ ρ₀ A α β n l m = solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l := by
  simp only [solitonS_def, solitonVecR_swapML, solitonCauchyMatrix_swapML, ckpParam_swapML]

/-! ### Forward $m$- and $l$-shift identities and squared $s$-identities (`\eqref{rel:CKP-f}`) -/

/-- Forward $m$-shift determinant identity (`\eqref{shift-tau-CKP}` in the $\varepsilon$-direction)
for the elliptic $N$-soliton solution. -/
theorem solitonTau_shiftM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξε : ckpParam ξ₀ δ ε ν n m l - ε ∉ L.lattice)
    (hξ2ε : ckpParam ξ₀ δ ε ν n m l - 2 * ε ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξεκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ε + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonTau L ξ₀ δ ε ν κ ρ₀ A n (m + 1) l =
      (1 - hKernel L ξ (-ε) (-ε) * solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) (-ε) n m l) *
        solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  have h := solitonTau_shiftN L ξ₀ ε δ ν κ ρ₀ A m n l hε h2ε
    (by rw [ckpParam_swapNM]; exact hξ)
    (by rw [ckpParam_swapNM]; exact hξε)
    (by rw [ckpParam_swapNM]; exact hξ2ε)
    hκ hκε hκnε hκκ
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξκ i)
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξεκ i)
    (by rw [solitonCauchyMatrix_swapNM]; exact hdet)
  simpa only [ckpParam_swapNM, solitonTau_swapNM, solitonS_swapNM] using h

/-- Forward $l$-shift determinant identity (`\eqref{shift-tau-CKP}` in the $\nu$-direction)
for the elliptic $N$-soliton solution. -/
theorem solitonTau_shiftL {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hν : ν ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξν : ckpParam ξ₀ δ ε ν n m l - ν ∉ L.lattice)
    (hξ2ν : ckpParam ξ₀ δ ε ν n m l - 2 * ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκν : ∀ i : Fin N, κ i - ν ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξνκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ν + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonTau L ξ₀ δ ε ν κ ρ₀ A n m (l + 1) =
      (1 - hKernel L ξ (-ν) (-ν) * solitonS L ξ₀ δ ε ν κ ρ₀ A (-ν) (-ν) n m l) *
        solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  have h := solitonTau_shiftN L ξ₀ ν ε δ κ ρ₀ A l m n hν h2ν
    (by rw [ckpParam_swapNL]; exact hξ)
    (by rw [ckpParam_swapNL]; exact hξν)
    (by rw [ckpParam_swapNL]; exact hξ2ν)
    hκ hκν hκnν hκκ
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξκ i)
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξνκ i)
    (by rw [solitonCauchyMatrix_swapNL]; exact hdet)
  simpa only [ckpParam_swapNL, solitonTau_swapNL, solitonS_swapNL] using h

/-- Forward $m$-shift bilinear relation for $s_{\alpha,\beta}$ (`\eqref{eq:S-dyna-abp}` in the
$\varepsilon$-direction) for the elliptic $N$-soliton solution. -/
theorem solitonS_shiftM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hα : α ∉ L.lattice) (hβ : β ∉ L.lattice)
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
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n (m + 1) l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (hKernel L ξ α (-ε) * hKernel L ξ (-ε) β * solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l -
        hKernel L (ξ - 2 * ε) α ε * hKernel L (ξ - 2 * ε) ε β *
          solitonS L ξ₀ δ ε ν κ ρ₀ A α β n (m + 1) l) / hKernel L ξ (-ε) (-ε) +
      (1 - hKernel L (ξ - 2 * ε) α ε * solitonS L ξ₀ δ ε ν κ ρ₀ A α ε n (m + 1) l) *
        (1 - hKernel L ξ (-ε) β * solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) β n m l) = 1 := by
  have h := solitonS_shiftN L ξ₀ ε δ ν α β κ ρ₀ A hA m n l hε h2ε hα hβ
    (by rw [ckpParam_swapNM]; exact hξ)
    (by rw [ckpParam_swapNM]; exact hξε)
    (by rw [ckpParam_swapNM]; exact hξ2ε)
    (by rw [ckpParam_swapNM]; exact hξεα)
    (by rw [ckpParam_swapNM]; exact hξ2εα)
    (by rw [ckpParam_swapNM]; exact hξα)
    (by rw [ckpParam_swapNM]; exact hξεβ)
    (by rw [ckpParam_swapNM]; exact hξ2εβ)
    (by rw [ckpParam_swapNM]; exact hξβ)
    hαε hαnε hβε hβnε hκ hκε hκnε hκκ hκα hκβ
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξκ i)
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξεκ i)
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξ2εκ i)
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξακ i)
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξ2εακ i)
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξβκ i)
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξ2εβκ i)
    (by rw [solitonCauchyMatrix_swapNM]; exact hdet)
    (by rw [solitonCauchyMatrix_swapNM]; exact hdet_shift)
  simpa only [ckpParam_swapNM, solitonS_swapNM] using h

/-- Forward $l$-shift bilinear relation for $s_{\alpha,\beta}$ (`\eqref{eq:S-dyna-abp}` in the
$\nu$-direction) for the elliptic $N$-soliton solution. -/
theorem solitonS_shiftL {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hν : ν ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hα : α ∉ L.lattice) (hβ : β ∉ L.lattice)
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
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m (l + 1)).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (hKernel L ξ α (-ν) * hKernel L ξ (-ν) β * solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l -
        hKernel L (ξ - 2 * ν) α ν * hKernel L (ξ - 2 * ν) ν β *
          solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m (l + 1)) / hKernel L ξ (-ν) (-ν) +
      (1 - hKernel L (ξ - 2 * ν) α ν * solitonS L ξ₀ δ ε ν κ ρ₀ A α ν n m (l + 1)) *
        (1 - hKernel L ξ (-ν) β * solitonS L ξ₀ δ ε ν κ ρ₀ A (-ν) β n m l) = 1 := by
  have h := solitonS_shiftN L ξ₀ ν ε δ α β κ ρ₀ A hA l m n hν h2ν hα hβ
    (by rw [ckpParam_swapNL]; exact hξ)
    (by rw [ckpParam_swapNL]; exact hξν)
    (by rw [ckpParam_swapNL]; exact hξ2ν)
    (by rw [ckpParam_swapNL]; exact hξνα)
    (by rw [ckpParam_swapNL]; exact hξ2να)
    (by rw [ckpParam_swapNL]; exact hξα)
    (by rw [ckpParam_swapNL]; exact hξνβ)
    (by rw [ckpParam_swapNL]; exact hξ2νβ)
    (by rw [ckpParam_swapNL]; exact hξβ)
    hαν hαnν hβν hβnν hκ hκν hκnν hκκ hκα hκβ
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξκ i)
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξνκ i)
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξ2νκ i)
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξακ i)
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξ2νακ i)
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξβκ i)
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξ2νβκ i)
    (by rw [solitonCauchyMatrix_swapNL]; exact hdet)
    (by rw [solitonCauchyMatrix_swapNL]; exact hdet_shift)
  simpa only [ckpParam_swapNL, solitonS_swapNL] using h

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
  simp only [ckpParam_def]
  push_cast
  ring

private lemma solitonCauchyMatrix_neg_delta {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ (-δ) ε ν κ ρ₀ (-n) m l =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [solitonCauchyMatrix_def, Matrix.of_apply, solitonPWF_neg_delta, ckpParam_neg_delta]

private lemma solitonTau_neg_delta {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonTau L ξ₀ (-δ) ε ν κ ρ₀ A (-n) m l = solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  simp only [solitonTau_def, solitonCauchyMatrix_neg_delta]

private lemma solitonS_neg_delta {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonS L ξ₀ (-δ) ε ν κ ρ₀ A α β (-n) m l =
      solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l := by
  simp only [solitonS_def, solitonVecR_def, solitonPWF_neg_delta,
    solitonCauchyMatrix_neg_delta, ckpParam_neg_delta]

/-- Backward $n$-shift determinant identity (`\eqref{shift-tau-CKP-dt}`) for the elliptic
$N$-soliton solution:
$\undertilde{\tau} = (1 - \boldsymbol{h}(\xi, \delta, \delta)\,s_{\delta,\delta})\,\tau$. -/
theorem solitonTau_unshiftN {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξnδ : ckpParam ξ₀ δ ε ν n m l + δ ∉ L.lattice)
    (hξn2δ : ckpParam ξ₀ δ ε ν n m l + 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξnδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + δ + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l =
      (1 - hKernel L ξ δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ n m l) *
        solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hn2δ : 2 * (-δ) ∉ L.lattice := by
    rw [show 2 * (-δ) = -(2 * δ) by ring]
    exact mt L.lattice.neg_mem_iff.mp h2δ
  have h := solitonTau_shiftN L ξ₀ (-δ) ε ν κ ρ₀ A (-n) m l hnδ hn2δ
    (by rw [ckpParam_neg_delta]; exact hξ)
    (by rw [ckpParam_neg_delta, sub_neg_eq_add]; exact hξnδ)
    (by rw [ckpParam_neg_delta, show ckpParam ξ₀ δ ε ν n m l - 2 * -δ =
      ckpParam ξ₀ δ ε ν n m l + 2 * δ by ring]; exact hξn2δ)
    hκ (fun i ↦ by rw [sub_neg_eq_add]; exact hκnδ i)
    (fun i ↦ by rw [← sub_eq_add_neg]; exact hκδ i)
    hκκ
    (fun i ↦ by rw [ckpParam_neg_delta]; exact hξκ i)
    (fun i ↦ by rw [ckpParam_neg_delta, sub_neg_eq_add]; exact hξnδκ i)
    (by rw [solitonCauchyMatrix_neg_delta]; exact hdet)
  have hτ_un : solitonTau L ξ₀ (-δ) ε ν κ ρ₀ A (-n + 1) m l =
      solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l := by
    have heq : -(n - 1) = -n + 1 := by ring
    rw [← heq, solitonTau_neg_delta]
  rw [ckpParam_neg_delta, neg_neg, solitonTau_neg_delta, solitonS_neg_delta, hτ_un] at h
  exact h

/-- Backward $m$-shift determinant identity (`\eqref{shift-tau-CKP-dt}` in the
$\varepsilon$-direction) for the elliptic $N$-soliton solution. -/
theorem solitonTau_unshiftM {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξnε : ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice)
    (hξn2ε : ckpParam ξ₀ δ ε ν n m l + 2 * ε ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξnεκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + ε + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonTau L ξ₀ δ ε ν κ ρ₀ A n (m - 1) l =
      (1 - hKernel L ξ ε ε * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ε n m l) *
        solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  have h := solitonTau_unshiftN L ξ₀ ε δ ν κ ρ₀ A m n l hε h2ε
    (by rw [ckpParam_swapNM]; exact hξ)
    (by rw [ckpParam_swapNM]; exact hξnε)
    (by rw [ckpParam_swapNM]; exact hξn2ε)
    hκ hκε hκnε hκκ
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξκ i)
    (fun i ↦ by rw [ckpParam_swapNM]; exact hξnεκ i)
    (by rw [solitonCauchyMatrix_swapNM]; exact hdet)
  simpa only [ckpParam_swapNM, solitonTau_swapNM, solitonS_swapNM] using h

/-- Backward $l$-shift determinant identity (`\eqref{shift-tau-CKP-dt}` in the
$\nu$-direction) for the elliptic $N$-soliton solution. -/
theorem solitonTau_unshiftL {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hν : ν ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξnν : ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice)
    (hξn2ν : ckpParam ξ₀ δ ε ν n m l + 2 * ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκν : ∀ i : Fin N, κ i - ν ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξnνκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + ν + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonTau L ξ₀ δ ε ν κ ρ₀ A n m (l - 1) =
      (1 - hKernel L ξ ν ν * solitonS L ξ₀ δ ε ν κ ρ₀ A ν ν n m l) *
        solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  have h := solitonTau_unshiftN L ξ₀ ν ε δ κ ρ₀ A l m n hν h2ν
    (by rw [ckpParam_swapNL]; exact hξ)
    (by rw [ckpParam_swapNL]; exact hξnν)
    (by rw [ckpParam_swapNL]; exact hξn2ν)
    hκ hκν hκnν hκκ
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξκ i)
    (fun i ↦ by rw [ckpParam_swapNL]; exact hξnνκ i)
    (by rw [solitonCauchyMatrix_swapNL]; exact hdet)
  simpa only [ckpParam_swapNL, solitonTau_swapNL, solitonS_swapNL] using h

private lemma hKernel_sq_eps_of_tau {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hξ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' ∉ L.lattice)
    (hξδ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ ∉ L.lattice)
    (hξε : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - ε ∉ L.lattice)
    (hξδε : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ + ε ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' + κ i ∉ L.lattice)
    (hξδκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - δ + κ i ∉ L.lattice)
    (hξεκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - ε + κ i ∉ L.lattice)
    (hdet : ∀ n' m' l' : ℤ,
      IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l').det)
    (n m l : ℤ) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (1 - hKernel L ξ δ ε * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l) ^ 2 =
      L.weierstrassSigma ξ ^ 2 *
        (L.weierstrassSigma (-δ - ε) ^ 2 *
            (solitonF L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l *
              solitonF L ξ₀ δ ε ν κ ρ₀ A n (m - 1) l) -
          L.weierstrassSigma (-δ + ε) ^ 2 *
            (solitonF L ξ₀ δ ε ν κ ρ₀ A (n - 1) (m - 1) l *
              solitonF L ξ₀ δ ε ν κ ρ₀ A n m l)) /
        (L.weierstrassSigma (ξ + δ + ε) ^ 2 *
          L.weierstrassSigma (-2 * δ) * L.weierstrassSigma (-2 * ε) *
          solitonF L ξ₀ δ ε ν κ ρ₀ A n m l ^ 2) := by
  intro ξ
  let ξ' := ckpParam ξ₀ δ ε ν (n - 1) m l
  have hξ'_eq : ξ' = ξ + 2 * δ := ckpParam_unshiftN ξ₀ δ ε ν n m l
  have hξ'_sub2δ : ξ' - 2 * δ = ξ := by rw [hξ'_eq]; ring
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hnε : -ε ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hε
  have hξ'_p : ξ' ∉ L.lattice := hξ (n - 1) m l
  have hξ'_δ : ξ' - δ ∉ L.lattice := hξδ (n - 1) m l
  have hξ_p : ξ ∉ L.lattice := hξ n m l
  have hξ_2ε : ξ + 2 * ε ∉ L.lattice := by
    simpa [ckpParam_unshiftM] using hξ n (m - 1) l
  have hξ'_2ε : ξ' + 2 * ε ∉ L.lattice := by
    simpa [ckpParam_unshiftM, ξ'] using hξ (n - 1) (m - 1) l
  have hξ_δ : ξ + δ ∉ L.lattice := by
    rw [show ξ + δ = ξ' - δ by rw [hξ'_eq]; ring]
    exact hξ'_δ
  have hξ_ε : ξ + ε ∉ L.lattice := by
    rw [show ξ + ε = ckpParam ξ₀ δ ε ν n (m - 1) l - ε by rw [ckpParam_unshiftM]; ring]
    exact hξε n (m - 1) l
  have hξ_δε : ξ + δ + ε ∉ L.lattice := by
    have hmem := hξδε (n - 1) m l
    simpa [ξ', hξ'_eq, show ξ + 2 * δ - δ + ε = ξ + δ + ε by ring] using hmem
  have hξ'_ε : ξ' + ε ∉ L.lattice := by
    rw [show ξ' + ε = ckpParam ξ₀ δ ε ν (n - 1) (m - 1) l - ε by rw [ckpParam_unshiftM]; ring]
    exact hξε (n - 1) (m - 1) l
  have hξ2δε : ξ + 2 * δ + ε ∉ L.lattice := by rw [← hξ'_eq]; exact hξ'_ε
  have hξ_n_ε : ξ - ε ∉ L.lattice := hξε n m l
  have hξ_n_2ε : ξ + ε + ε ∉ L.lattice := by
    simpa [show ξ + ε + ε = ξ + 2 * ε by ring] using hξ_2ε
  have hξ'_n_ε : ξ' - ε ∉ L.lattice := hξε (n - 1) m l
  have hδε : δ + ε ∉ L.lattice := by rwa [add_comm] at hεδ
  have hτ0 : solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l ≠ 0 := (hdet n m l).ne_zero
  have hτunN : solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l ≠ 0 := (hdet (n - 1) m l).ne_zero
  have hτunM : solitonTau L ξ₀ δ ε ν κ ρ₀ A n (m - 1) l ≠ 0 := (hdet n (m - 1) l).ne_zero
  have hh_dd : hKernel L ξ δ δ ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ_p hδ hξ_δ hδ
      (by rw [show ξ + δ + δ = ξ' by rw [hξ'_eq]; ring]; exact hξ'_p)]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ_p hδ hξ_δ)
      (lamePhi_ne_zero L hδ hδ (by rw [← two_mul]; exact h2δ)))
      (lamePhi_ne_zero L hξ_δ hδ (by rw [show ξ + δ + δ = ξ' by rw [hξ'_eq]; ring]; exact hξ'_p))
  have hh_ee : hKernel L ξ ε ε ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ_p hε hξ_ε hε hξ_n_2ε]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ_p hε hξ_ε)
      (lamePhi_ne_zero L hε hε (by rw [← two_mul]; exact h2ε)))
      (lamePhi_ne_zero L hξ_ε hε hξ_n_2ε)
  have hh_2dnd : hKernel L (ξ + 2 * δ) (-δ) (-δ) ≠ 0 := by
    rw [← hξ'_eq, hKernel_eq_lamePhi_div L hξ'_p hnδ
      (by rw [show ξ' + -δ = ξ' - δ by ring]; exact hξ'_δ) hnδ
      (by rw [show ξ' + -δ + -δ = ξ by rw [hξ'_eq]; ring]; exact hξ_p)]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ'_p hnδ
      (by rw [show ξ' + -δ = ξ' - δ by ring]; exact hξ'_δ))
      (lamePhi_ne_zero L hnδ hnδ
        (by rw [show -δ + -δ = -(2 * δ) by ring, L.lattice.neg_mem_iff]; exact h2δ)))
      (lamePhi_ne_zero L (by rw [show ξ' + -δ = ξ' - δ by ring]; exact hξ'_δ) hnδ
        (by rw [show ξ' + -δ + -δ = ξ by rw [hξ'_eq]; ring]; exact hξ_p))
  have hh_2dee : hKernel L (ξ + 2 * δ) ε ε ≠ 0 := by
    rw [← hξ'_eq, hKernel_eq_lamePhi_div L hξ'_p hε hξ'_ε hε
      (by rw [show ξ' + ε + ε = ξ' + 2 * ε by ring]; exact hξ'_2ε)]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ'_p hε hξ'_ε)
      (lamePhi_ne_zero L hε hε (by rw [← two_mul]; exact h2ε)))
      (lamePhi_ne_zero L hξ'_ε hε (by rw [show ξ' + ε + ε = ξ' + 2 * ε by ring]; exact hξ'_2ε))
  have hh_2dnd_alt : hKernel L ξ' (-δ) (-δ) ≠ 0 := by rwa [hξ'_eq]
  have hh_2dee_alt : hKernel L ξ' ε ε ≠ 0 := by rwa [hξ'_eq]
  have hn_add : (n - 1) + 1 = n := sub_add_cancel n 1
  have hm_add : (m - 1) + 1 = m := sub_add_cancel m 1
  have hτ_unM_n := solitonTau_unshiftM L ξ₀ δ ε ν κ ρ₀ A n m l hε h2ε hξ_p hξ_ε hξ_2ε
    hκ hκε hκnε hκκ (hξκ n m l)
    (fun i ↦ by
      rw [show ξ + ε + κ i = ckpParam ξ₀ δ ε ν n (m - 1) l - ε + κ i by
        rw [ckpParam_unshiftM]; ring]
      exact hξεκ n (m - 1) l i)
    (hdet n m l)
  dsimp only at hτ_unM_n
  have hτ_n_dd := solitonTau_unshiftN L ξ₀ δ ε ν κ ρ₀ A n m l hδ h2δ hξ_p
    (by rw [show ξ + δ = ξ' - δ by rw [hξ'_eq]; ring]; exact hξ'_δ)
    (by rw [← hξ'_eq]; exact hξ'_p) hκ hκδ hκnδ hκκ (hξκ n m l)
    (fun i ↦ by rw [show ξ + δ + κ i = ξ' - δ + κ i by rw [hξ'_eq]; ring]; exact hξδκ (n - 1) m l i)
    (hdet n m l)
  dsimp only at hτ_n_dd
  have hτ_unNM_unN := solitonTau_unshiftM L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l hε h2ε
    hξ'_p hξ'_ε hξ'_2ε hκ hκε hκnε hκκ (hξκ (n - 1) m l)
    (fun i ↦ by
      rw [show ξ' + ε + κ i = ckpParam ξ₀ δ ε ν (n - 1) (m - 1) l - ε + κ i by
        rw [ckpParam_unshiftM]; ring]
      exact hξεκ (n - 1) (m - 1) l i)
    (hdet (n - 1) m l)
  dsimp only at hτ_unNM_unN
  have hξ'_δε : ξ' - δ + ε ∉ L.lattice := hξδε (n - 1) m l
  have hS_step1 := solitonS_shiftN_delta L ξ₀ δ ε ν ε κ ρ₀ A hA (n - 1) m l hδ h2δ hε
    hξ'_p hξ'_δ (by rw [hξ'_sub2δ]; exact hξ_p)
    hξ'_δε (by rw [hξ'_sub2δ]; exact hξ_ε) hξ'_ε hεδ hενδ
    hκ hκδ hκnδ hκκ hκnε (hξκ (n - 1) m l) (hξδκ (n - 1) m l)
    (fun i ↦ by rw [hξ'_sub2δ]; exact hξκ n m l i)
    (fun i ↦ by
      rw [show ξ' + ε + κ i = ckpParam ξ₀ δ ε ν (n - 1) (m - 1) l - ε + κ i by
        rw [ckpParam_unshiftM]; ring]
      exact hξεκ (n - 1) (m - 1) l i)
    (fun i ↦ by
      rw [hξ'_sub2δ, show ξ + ε + κ i = ckpParam ξ₀ δ ε ν n (m - 1) l - ε + κ i by
        rw [ckpParam_unshiftM]; ring]
      exact hξεκ n (m - 1) l i)
    (hdet (n - 1) m l) (by rw [hn_add]; exact hdet n m l)
  dsimp only at hS_step1
  rw [hn_add, hξ'_sub2δ] at hS_step1
  have hS_step2 := solitonS_shiftN L ξ₀ δ ε ν ε ε κ ρ₀ A hA (n - 1) m l hδ h2δ hε hε
    hξ'_p hξ'_δ (by rw [hξ'_sub2δ]; exact hξ_p)
    hξ'_δε (by rw [hξ'_sub2δ]; exact hξ_ε) hξ'_ε
    hξ'_δε (by rw [hξ'_sub2δ]; exact hξ_ε) hξ'_ε
    hεδ hενδ hεδ hενδ hκ hκδ hκnδ hκκ hκnε hκnε
    (hξκ (n - 1) m l) (hξδκ (n - 1) m l) (fun i ↦ by rw [hξ'_sub2δ]; exact hξκ n m l i)
    (fun i ↦ by
      rw [show ξ' + ε + κ i = ckpParam ξ₀ δ ε ν (n - 1) (m - 1) l - ε + κ i by
        rw [ckpParam_unshiftM]; ring]
      exact hξεκ (n - 1) (m - 1) l i)
    (fun i ↦ by
      rw [hξ'_sub2δ, show ξ + ε + κ i = ckpParam ξ₀ δ ε ν n (m - 1) l - ε + κ i by
        rw [ckpParam_unshiftM]; ring]
      exact hξεκ n (m - 1) l i)
    (fun i ↦ by
      rw [show ξ' + ε + κ i = ckpParam ξ₀ δ ε ν (n - 1) (m - 1) l - ε + κ i by
        rw [ckpParam_unshiftM]; ring]
      exact hξεκ (n - 1) (m - 1) l i)
    (fun i ↦ by
      rw [hξ'_sub2δ, show ξ + ε + κ i = ckpParam ξ₀ δ ε ν n (m - 1) l - ε + κ i by
        rw [ckpParam_unshiftM]; ring]
      exact hξεκ n (m - 1) l i)
    (hdet (n - 1) m l) (by rw [hn_add]; exact hdet n m l)
  dsimp only at hS_step2
  rw [hn_add, hξ'_sub2δ] at hS_step2
  have hden_eq : (1 - hKernel L ξ δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ n m l) *
      (1 - hKernel L ξ' (-δ) ε * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ε (n - 1) m l) =
      1 - hKernel L ξ δ ε * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l := by
    dsimp only [ξ']
    linear_combination hS_step1
  have hnde_tau : solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l *
      (1 - hKernel L ξ' (-δ) ε * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ε (n - 1) m l) =
      (1 - hKernel L ξ δ ε * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l) *
        solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
    calc solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l *
          (1 - hKernel L ξ' (-δ) ε * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ε (n - 1) m l)
        = (1 - hKernel L ξ δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ n m l) *
            solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l *
            (1 - hKernel L ξ' (-δ) ε * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ε (n - 1) m l) := by
            rw [hτ_n_dd]
      _ = ((1 - hKernel L ξ δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ n m l) *
            (1 - hKernel L ξ' (-δ) ε * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ε (n - 1) m l)) *
            solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by ring
      _ = (1 - hKernel L ξ δ ε * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l) *
            solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by rw [hden_eq]
  have hS2' : (1 - hKernel L ξ δ ε * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l) *
      (1 - hKernel L ξ' (-δ) ε * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ε (n - 1) m l) =
      1 + (1 / hKernel L ξ' (-δ) (-δ)) *
        (hKernel L ξ δ ε ^ 2 * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ε n m l -
          hKernel L ξ' (-δ) ε ^ 2 * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ε (n - 1) m l) := by
    rw [hKernel_comm_right L ξ' ε (-δ), hKernel_comm_right L ξ ε δ,
      solitonS_symm L ξ₀ δ ε ν κ ρ₀ A hA ε δ n m l (hdet n m l)] at hS_step2
    dsimp only [ξ']
    linear_combination hS_step2
  have hratio_prod : (1 - hKernel L ξ δ ε * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l) ^ 2 *
      (solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l) =
      1 + (1 / hKernel L ξ' (-δ) (-δ)) *
        (hKernel L ξ δ ε ^ 2 * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ε n m l -
          hKernel L ξ' (-δ) ε ^ 2 * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ε (n - 1) m l) := by
    rw [← hS2']
    field_simp [hτunN]
    linear_combination -(1 - hKernel L ξ δ ε * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l) * hnde_tau
  have h_sq_main : (1 - hKernel L ξ δ ε * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l) ^ 2 *
      (solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l) =
      1 - (hKernel L ξ δ ε ^ 2 / (hKernel L ξ δ δ * hKernel L ξ ε ε)) *
          (1 - solitonTau L ξ₀ δ ε ν κ ρ₀ A n (m - 1) l /
            solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l) -
        (hKernel L (ξ + 2 * δ) (-δ) ε ^ 2 /
          (hKernel L (ξ + 2 * δ) (-δ) (-δ) * hKernel L (ξ + 2 * δ) ε ε)) *
          (1 - solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) (m - 1) l /
            solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l) := by
    have hhid := hKernel_two_param_sq_id L (ξ := ξ + 2 * δ) (δ := δ) (ε := ε)
      (by rw [← hξ'_eq]; exact hξ'_p)
      (by rw [← hξ'_eq]; exact hξ'_δ)
      (by rw [← hξ'_eq, hξ'_sub2δ]; exact hξ_p)
      hδ h2δ hε h2ε
      (by rw [← hξ'_eq]; exact hξ'_ε)
      (by rw [show ξ + 2 * δ - δ + ε = ξ + δ + ε by ring]; exact hξ_δε)
      (by rw [show ξ + 2 * δ - 2 * δ + ε = ξ + ε by ring]; exact hξ_ε)
      (by rw [← hξ'_eq]; exact hξ'_2ε)
      (by rw [show ξ + 2 * δ - 2 * δ + 2 * ε = ξ + 2 * ε by ring]; exact hξ_2ε)
      hεδ hενδ
    rw [show ξ + 2 * δ - 2 * δ = ξ by ring] at hhid
    have h1_s : hKernel L ξ ε ε * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ε n m l =
        1 - solitonTau L ξ₀ δ ε ν κ ρ₀ A n (m - 1) l /
          solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
      have hdiv := congrArg (· / solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l) hτ_unM_n
      rw [mul_div_cancel_right₀ _ hτ0] at hdiv
      dsimp only [ξ]
      rw [hdiv]
      ring
    have h2_s : hKernel L ξ' ε ε *
        solitonS L ξ₀ δ ε ν κ ρ₀ A ε ε (n - 1) m l =
        1 - solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) (m - 1) l /
          solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l := by
      have hdiv := congrArg (· / solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l) hτ_unNM_unN
      rw [mul_div_cancel_right₀ _ hτunN] at hdiv
      dsimp only [ξ']
      rw [hdiv]
      ring
    have hs_ee : solitonS L ξ₀ δ ε ν κ ρ₀ A ε ε n m l =
        (1 - solitonTau L ξ₀ δ ε ν κ ρ₀ A n (m - 1) l /
          solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l) / hKernel L ξ ε ε :=
      eq_div_of_mul_eq hh_ee (by rw [mul_comm]; exact h1_s)
    have hs_ee' : solitonS L ξ₀ δ ε ν κ ρ₀ A ε ε (n - 1) m l =
        (1 - solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) (m - 1) l /
          solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l) / hKernel L ξ' ε ε :=
      eq_div_of_mul_eq hh_2dee_alt (by rw [mul_comm]; exact h2_s)
    rw [hratio_prod, hs_ee, hs_ee']
    have h_rel := hKernel_shift_neg_symm L ξ' δ
    rw [hξ'_sub2δ] at h_rel
    rw [← hξ'_eq]
    field_simp [hh_dd, hh_ee, hh_2dnd_alt, hh_2dee_alt, hτ0, hτunN]
    rw [h_rel]
    dsimp only [ξ, ξ']
    ring
  have hres := one_sub_hKernel_mul_s_sq_of_tau L (ξ := ξ) (δ := δ) (ε := ε)
    (s_de := solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l)
    (tau := solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l)
    (tau_unN := solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l)
    (tau_unM := solitonTau L ξ₀ δ ε ν κ ρ₀ A n (m - 1) l)
    (tau_unNM := solitonTau L ξ₀ δ ε ν κ ρ₀ A (n - 1) (m - 1) l)
    hξ_p (by rw [← hξ'_eq]; exact hξ'_p) hξ_2ε
    (by rw [← hξ'_eq]; exact hξ'_2ε)
    hξ_δ hξ_ε hξ_δε hξ2δε hδ h2δ hε h2ε hδε hενδ
    hτ0 hτunN hh_dd hh_ee hh_2dnd hh_2dee h_sq_main
  simpa only [solitonF_def, ckpParam_unshiftN, ckpParam_unshiftM] using hres

/-- Exact squared $(1 - \boldsymbol{h}\,s)^2$ formula (`\eqref{rel:CKP-f}`,
`\eqref{eq:S-dyna-dv-3}`) for the elliptic $N$-soliton solution. -/
theorem soliton_one_sub_hKernel_mul_s_sq {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hξ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' ∉ L.lattice)
    (hξδ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ ∉ L.lattice)
    (hξε : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - ε ∉ L.lattice)
    (hξδε : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ + ε ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' + κ i ∉ L.lattice)
    (hξδκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - δ + κ i ∉ L.lattice)
    (hξεκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - ε + κ i ∉ L.lattice)
    (hdet : ∀ n' m' l' : ℤ,
      IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l').det)
    (n m l : ℤ) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (1 - hKernel L ξ δ ε * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l) ^ 2 =
      L.weierstrassSigma ξ ^ 2 *
        (L.weierstrassSigma (-δ - ε) ^ 2 *
            (solitonF L ξ₀ δ ε ν κ ρ₀ A (n - 1) m l *
              solitonF L ξ₀ δ ε ν κ ρ₀ A n (m - 1) l) -
          L.weierstrassSigma (-δ + ε) ^ 2 *
            (solitonF L ξ₀ δ ε ν κ ρ₀ A (n - 1) (m - 1) l *
              solitonF L ξ₀ δ ε ν κ ρ₀ A n m l)) /
        (L.weierstrassSigma (ξ + δ + ε) ^ 2 *
          L.weierstrassSigma (-2 * δ) * L.weierstrassSigma (-2 * ε) *
          solitonF L ξ₀ δ ε ν κ ρ₀ A n m l ^ 2) :=
  hKernel_sq_eps_of_tau L ξ₀ δ ε ν κ ρ₀ A hA hδ h2δ hε h2ε hεδ hενδ
    hξ hξδ hξε hξδε hκ hκδ hκnδ hκε hκnε hκκ hξκ hξδκ hξεκ hdet n m l

private lemma solitonTau_three_param_pqr {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice)
    (hξ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' ∉ L.lattice)
    (hξδ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ ∉ L.lattice)
    (hξδε : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ + ε ∉ L.lattice)
    (hξδν : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ + ν ∉ L.lattice)
    (hξεν : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' + ε + ν ∉ L.lattice)
    (hξε : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' + ε ∉ L.lattice)
    (hξν : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' + ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' + κ i ∉ L.lattice)
    (hξδκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - δ + κ i ∉ L.lattice)
    (hξεκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' + ε + κ i ∉ L.lattice)
    (hξνκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' + ν + κ i ∉ L.lattice)
    (hdet : ∀ n' m' l' : ℤ,
      IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l').det)
    (n m l : ℤ) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (1 - hKernel L (ξ - 2 * δ) ε δ *
          shiftN (fun n' m' l' ↦ solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n' m' l') n m l) *
        (1 - hKernel L (ξ - 2 * δ) δ ν *
          shiftN (fun n' m' l' ↦ solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν n' m' l') n m l) *
        (shiftN (solitonTau L ξ₀ δ ε ν κ ρ₀ A) n m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l) -
      (hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
        (hKernel L (ξ - 2 * δ) ε ν * hKernel L (ξ - 2 * δ) δ δ) *
        (1 - hKernel L (ξ - 2 * δ) ε ν *
          shiftN (fun n' m' l' ↦ solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν n' m' l') n m l) -
      (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
        (hKernel L ξ ε ν * hKernel L ξ (-δ) (-δ)) *
        (1 - hKernel L ξ ε ν * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν n m l) = 0 := by
  intro ξ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hξ_p : ξ ∉ L.lattice := hξ n m l
  have hξ_δ : ξ - δ ∉ L.lattice := hξδ n m l
  have hξ_2δ : ξ - 2 * δ ∉ L.lattice := by
    simpa [ckpParam_shiftN] using hξ (n + 1) m l
  have hξ_ε : ξ + ε ∉ L.lattice := hξε n m l
  have hξ_ν : ξ + ν ∉ L.lattice := hξν n m l
  have hξ_δε : ξ - δ + ε ∉ L.lattice := hξδε n m l
  have hξ_2δε : ξ - 2 * δ + ε ∉ L.lattice := by
    simpa [ckpParam_shiftN] using hξε (n + 1) m l
  have hξ_δν : ξ - δ + ν ∉ L.lattice := hξδν n m l
  have hξ_2δν : ξ - 2 * δ + ν ∉ L.lattice := by
    simpa [ckpParam_shiftN] using hξν (n + 1) m l
  have hξ_εν : ξ + ε + ν ∉ L.lattice := hξεν n m l
  have hξ_2δεν : ξ - 2 * δ + ε + ν ∉ L.lattice := by
    have hm := hξεν (n + 1) m l
    simpa [ckpParam_shiftN, add_assoc] using hm
  have hτ0 : solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l ≠ 0 := (hdet n m l).ne_zero
  have hτ1 : solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l ≠ 0 := (hdet (n + 1) m l).ne_zero
  have hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ_p hnδ (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
      (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring])]
    exact div_ne_zero (mul_ne_zero
      (lamePhi_ne_zero L hξ_p hnδ (by rwa [show ξ + -δ = ξ - δ by ring]))
      (lamePhi_ne_zero L hnδ hnδ
        (by rw [show -δ + -δ = -(2 * δ) by ring, L.lattice.neg_mem_iff]; exact h2δ)))
      (lamePhi_ne_zero L (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
        (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring]))
  have hh_dd_shift : hKernel L (ξ - 2 * δ) δ δ ≠ 0 := by
    rw [hKernel_shift_neg_symm]
    exact neg_ne_zero.mpr hh_ndnd
  have hh_en : hKernel L ξ ε ν ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ_p hε hξ_ε hν hξ_εν]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ_p hν hξ_ν)
      (lamePhi_ne_zero L hε hν hεν)) (lamePhi_ne_zero L hξ_ε hν hξ_εν)
  have hh_en_shift : hKernel L (ξ - 2 * δ) ε ν ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ_2δ hε hξ_2δε hν hξ_2δεν]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ_2δ hν hξ_2δν)
      (lamePhi_ne_zero L hε hν hεν)) (lamePhi_ne_zero L hξ_2δε hν hξ_2δεν)
  have hS_ed := solitonS_shiftN L ξ₀ δ ε ν ε ν κ ρ₀ A hA n m l hδ h2δ hε hν
    hξ_p hξ_δ hξ_2δ hξ_δε hξ_2δε hξ_ε hξ_δν hξ_2δν hξ_ν hεδ hενδ hνδ hνnδ
    hκ hκδ hκnδ hκκ hκnε hκnν (hξκ n m l) (hξδκ n m l)
    (fun i ↦ by simpa [ckpParam_shiftN] using hξκ (n + 1) m l i)
    (hξεκ n m l) (fun i ↦ by simpa [ckpParam_shiftN] using hξεκ (n + 1) m l i)
    (hξνκ n m l) (fun i ↦ by simpa [ckpParam_shiftN] using hξνκ (n + 1) m l i)
    (hdet n m l) (hdet (n + 1) m l)
  dsimp only at hS_ed
  have hS_dn := solitonS_shiftN_delta L ξ₀ δ ε ν ν κ ρ₀ A hA n m l hδ h2δ hν
    hξ_p hξ_δ hξ_2δ hξ_δν hξ_2δν hξ_ν hνδ hνnδ hκ hκδ hκnδ hκκ hκnν
    (hξκ n m l) (hξδκ n m l) (fun i ↦ by simpa [ckpParam_shiftN] using hξκ (n + 1) m l i)
    (hξνκ n m l) (fun i ↦ by simpa [ckpParam_shiftN] using hξνκ (n + 1) m l i)
    (hdet n m l) (hdet (n + 1) m l)
  dsimp only at hS_dn
  have hτ_un := solitonTau_unshiftN L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l hδ h2δ
    (hξ (n + 1) m l)
    (by simpa [ckpParam_shiftN, show ckpParam ξ₀ δ ε ν n m l - 2 * δ + δ =
      ckpParam ξ₀ δ ε ν n m l - δ by ring] using hξδ n m l)
    (by simpa [ckpParam_shiftN] using hξ_p)
    hκ hκδ hκnδ hκκ (hξκ (n + 1) m l)
    (fun i ↦ by
      simpa [ckpParam_shiftN, show ckpParam ξ₀ δ ε ν n m l - 2 * δ + δ + κ i =
        ckpParam ξ₀ δ ε ν n m l - δ + κ i by ring] using hξδκ n m l i)
    (hdet (n + 1) m l)
  dsimp only at hτ_un
  rw [add_sub_cancel_right, ckpParam_shiftN] at hτ_un
  have hS_dn_ratio :
      (1 - hKernel L (ξ - 2 * δ) δ ν * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν (n + 1) m l) *
        (solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l) =
      1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l := by
    have h_tau_dn2 :
        solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l *
            (1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l) =
          (1 - hKernel L (ξ - 2 * δ) δ ν *
              solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν (n + 1) m l) *
            solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l := by
      rw [hτ_un]
      have hS_dn' : 1 - hKernel L (ξ - 2 * δ) δ ν *
          solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν (n + 1) m l =
          (1 - hKernel L (ξ - 2 * δ) δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l) *
            (1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l) := by
        dsimp only [ξ]
        linear_combination -hS_dn
      rw [hS_dn']
      ring
    field_simp [hτ0]
    dsimp only [ξ] at h_tau_dn2 ⊢
    linear_combination h_tau_dn2.symm
  have hid := hKernel_three_param_id L hξ_p hξ_δ hξ_2δ hδ h2δ hε hν
    hεν hξ_ε hξ_ν hξ_δε hξ_2δε hξ_δν hξ_2δν hξ_εν hξ_2δεν hεδ hενδ hνδ hνnδ
  have hprod : (1 - hKernel L (ξ - 2 * δ) ε δ *
        solitonS L ξ₀ δ ε ν κ ρ₀ A ε δ (n + 1) m l) *
      (1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l) =
    1 - (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν n m l -
        hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν *
          solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν (n + 1) m l) / hKernel L ξ (-δ) (-δ) := by
    dsimp only [ξ]
    linear_combination hS_ed
  have hs_symm : solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε (n + 1) m l =
      solitonS L ξ₀ δ ε ν κ ρ₀ A ε δ (n + 1) m l :=
    solitonS_symm L ξ₀ δ ε ν κ ρ₀ A hA δ ε (n + 1) m l (hdet (n + 1) m l)
  have hterm1 : (1 - hKernel L (ξ - 2 * δ) ε δ *
          solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε (n + 1) m l) *
        (1 - hKernel L (ξ - 2 * δ) δ ν * solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν (n + 1) m l) *
        (solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l) =
      (1 - hKernel L (ξ - 2 * δ) ε δ * solitonS L ξ₀ δ ε ν κ ρ₀ A ε δ (n + 1) m l) *
        (1 - hKernel L ξ (-δ) ν * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) ν n m l) := by
    rw [hs_symm, mul_assoc, hS_dn_ratio]
  simp only [shiftN_apply]
  rw [hterm1, hprod]
  rw [hKernel_shift_neg_symm] at hid ⊢
  field_simp [hh_ndnd, hh_en, hh_en_shift] at hid ⊢
  simp only [mul_zero] at hid
  dsimp only [ξ] at hid ⊢
  linear_combination hid

private lemma solitonTau_tau_ratio {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (hξ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' ∉ L.lattice)
    (hdet : ∀ n' m' l' : ℤ,
      IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l').det)
    (n m l : ℤ) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    shiftN (solitonTau L ξ₀ δ ε ν κ ρ₀ A) n m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l =
      (L.weierstrassSigma ξ / L.weierstrassSigma (ξ - 2 * δ)) *
        (shiftN (solitonF L ξ₀ δ ε ν κ ρ₀ A) n m l / solitonF L ξ₀ δ ε ν κ ρ₀ A n m l) := by
  intro ξ
  have hσ0 : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp (hξ n m l)
  have hσ1 : L.weierstrassSigma (ξ - 2 * δ) ≠ 0 := by
    rw [← ckpParam_shiftN]
    exact mt (L.weierstrassSigma_eq_zero_iff _).mp (hξ (n + 1) m l)
  have hτ0 : solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l ≠ 0 := (hdet n m l).ne_zero
  simp only [shiftN_apply, solitonF_def, ckpParam_shiftN]
  change solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l / solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l =
    (L.weierstrassSigma ξ / L.weierstrassSigma (ξ - 2 * δ)) *
      ((L.weierstrassSigma (ξ - 2 * δ) * solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l) /
        (L.weierstrassSigma ξ * solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l))
  field_simp [hσ0, hσ1, hτ0]

private lemma hKernel_sq_ed_shiftN_of_tau {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hξ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' ∉ L.lattice)
    (hξδ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ ∉ L.lattice)
    (hξε : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - ε ∉ L.lattice)
    (hξδε : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ + ε ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' + κ i ∉ L.lattice)
    (hξδκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - δ + κ i ∉ L.lattice)
    (hξεκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - ε + κ i ∉ L.lattice)
    (hdet : ∀ n' m' l' : ℤ,
      IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l').det)
    (n m l : ℤ) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (1 - hKernel L (ξ - 2 * δ) ε δ *
        shiftN (fun n' m' l' ↦ solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n' m' l') n m l) ^ 2 =
      L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
        (L.weierstrassSigma (-ε - δ) ^ 2 *
            (solitonF L ξ₀ δ ε ν κ ρ₀ A n m l *
              shiftN (unshiftM (solitonF L ξ₀ δ ε ν κ ρ₀ A)) n m l) -
          L.weierstrassSigma (-ε + δ) ^ 2 *
            (unshiftM (solitonF L ξ₀ δ ε ν κ ρ₀ A) n m l *
              shiftN (solitonF L ξ₀ δ ε ν κ ρ₀ A) n m l)) /
        (L.weierstrassSigma (ξ - δ + ε) ^ 2 *
          L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * δ) *
          shiftN (solitonF L ξ₀ δ ε ν κ ρ₀ A) n m l ^ 2) := by
  intro ξ
  have h := hKernel_sq_eps_of_tau L ξ₀ δ ε ν κ ρ₀ A hA hδ h2δ hε h2ε hεδ hενδ
    hξ hξδ hξε hξδε hκ hκδ hκnδ hκε hκnε hκκ hξκ hξδκ hξεκ hdet (n + 1) m l
  dsimp only at h
  rw [ckpParam_shiftN] at h
  simp only [shiftN_apply, unshiftM_apply]
  rw [hKernel_comm_right L (ξ - 2 * δ) ε δ,
    show L.weierstrassSigma (-ε - δ) = L.weierstrassSigma (-δ - ε) by
      rw [show -ε - δ = -δ - ε by ring],
    show L.weierstrassSigma (-ε + δ) = -L.weierstrassSigma (-δ + ε) by
      rw [show -ε + δ = -(-δ + ε) by ring, L.weierstrassSigma_neg],
    neg_sq,
    show ξ - δ + ε = ξ - 2 * δ + δ + ε by ring]
  dsimp only [ξ] at h ⊢
  simp only [add_sub_cancel_right] at h
  rw [h]
  ring

private lemma hKernel_sq_dn_shiftN_of_tau {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hν : ν ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hξ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' ∉ L.lattice)
    (hξδ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ ∉ L.lattice)
    (hξν : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - ν ∉ L.lattice)
    (hξδν : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - δ + ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκν : ∀ i : Fin N, κ i - ν ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' + κ i ∉ L.lattice)
    (hξδκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - δ + κ i ∉ L.lattice)
    (hξνκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - ν + κ i ∉ L.lattice)
    (hdet : ∀ n' m' l' : ℤ,
      IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l').det)
    (n m l : ℤ) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (1 - hKernel L (ξ - 2 * δ) δ ν *
        shiftN (fun n' m' l' ↦ solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν n' m' l') n m l) ^ 2 =
      L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
        (L.weierstrassSigma (-δ - ν) ^ 2 *
            (solitonF L ξ₀ δ ε ν κ ρ₀ A n m l *
              shiftN (unshiftL (solitonF L ξ₀ δ ε ν κ ρ₀ A)) n m l) -
          L.weierstrassSigma (-δ + ν) ^ 2 *
            (unshiftL (solitonF L ξ₀ δ ε ν κ ρ₀ A) n m l *
              shiftN (solitonF L ξ₀ δ ε ν κ ρ₀ A) n m l)) /
        (L.weierstrassSigma (ξ - δ + ν) ^ 2 *
          L.weierstrassSigma (-2 * δ) * L.weierstrassSigma (-2 * ν) *
          shiftN (solitonF L ξ₀ δ ε ν κ ρ₀ A) n m l ^ 2) := by
  intro ξ
  have h := hKernel_sq_eps_of_tau L ξ₀ δ ν ε κ ρ₀ A hA hδ h2δ hν h2ν hνδ hνnδ
    (fun n' m' l' ↦ by rw [ckpParam_swapML]; exact hξ n' l' m')
    (fun n' m' l' ↦ by rw [ckpParam_swapML]; exact hξδ n' l' m')
    (fun n' m' l' ↦ by rw [ckpParam_swapML]; exact hξν n' l' m')
    (fun n' m' l' ↦ by rw [ckpParam_swapML]; exact hξδν n' l' m')
    hκ hκδ hκnδ hκν hκnν hκκ
    (fun n' m' l' i ↦ by rw [ckpParam_swapML]; exact hξκ n' l' m' i)
    (fun n' m' l' i ↦ by rw [ckpParam_swapML]; exact hξδκ n' l' m' i)
    (fun n' m' l' i ↦ by rw [ckpParam_swapML]; exact hξνκ n' l' m' i)
    (fun n' m' l' ↦ by rw [solitonCauchyMatrix_swapML]; exact hdet n' l' m')
    (n + 1) l m
  have hF_swap : ∀ n' m' l' : ℤ,
      solitonF L ξ₀ δ ν ε κ ρ₀ A n' l' m' = solitonF L ξ₀ δ ε ν κ ρ₀ A n' m' l' :=
    fun n' m' l' ↦ by simp only [solitonF_def, ckpParam_swapML, solitonTau_swapML]
  dsimp only at h
  rw [ckpParam_swapML, ckpParam_shiftN] at h
  simp only [hF_swap, add_sub_cancel_right] at h
  rw [show ckpParam ξ₀ δ ε ν n m l - 2 * δ + δ + ν = ξ - δ + ν by
    dsimp only [ξ]; ring] at h
  simp only [shiftN_apply, unshiftL_apply]
  have hS := solitonS_swapML L ξ₀ δ ν ε κ ρ₀ A δ ν (n + 1) l m
  dsimp only [ξ] at h ⊢
  rw [hS]
  exact h

private lemma hKernel_sq_en_of_tau {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hν : ν ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hνε : ν - ε ∉ L.lattice)
    (hξ : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' ∉ L.lattice)
    (hξε : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - ε ∉ L.lattice)
    (hξν : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - ν ∉ L.lattice)
    (hξεν_sub : ∀ n' m' l' : ℤ, ckpParam ξ₀ δ ε ν n' m' l' - ε + ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκν : ∀ i : Fin N, κ i - ν ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' + κ i ∉ L.lattice)
    (hξεκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - ε + κ i ∉ L.lattice)
    (hξνκ : ∀ n' m' l' : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n' m' l' - ν + κ i ∉ L.lattice)
    (hdet : ∀ n' m' l' : ℤ,
      IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l').det)
    (n m l : ℤ) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (1 - hKernel L ξ ε ν * solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν n m l) ^ 2 =
      L.weierstrassSigma ξ ^ 2 *
        (L.weierstrassSigma (-ε - ν) ^ 2 *
            (unshiftM (solitonF L ξ₀ δ ε ν κ ρ₀ A) n m l *
              unshiftL (solitonF L ξ₀ δ ε ν κ ρ₀ A) n m l) -
          L.weierstrassSigma (-ε + ν) ^ 2 *
            (unshiftL (unshiftM (solitonF L ξ₀ δ ε ν κ ρ₀ A)) n m l *
              solitonF L ξ₀ δ ε ν κ ρ₀ A n m l)) /
        (L.weierstrassSigma (ξ + ε + ν) ^ 2 *
          L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * ν) *
          solitonF L ξ₀ δ ε ν κ ρ₀ A n m l ^ 2) := by
  intro ξ
  have hP_cyc : ∀ n' m' l' : ℤ,
      ckpParam ξ₀ ε ν δ n' m' l' = ckpParam ξ₀ δ ε ν l' n' m' := fun n' m' l' ↦ by
    simp only [ckpParam_def]; ring
  have hW_cyc : ∀ c n' m' l' : ℤ,
      solitonPWF L ε ν δ c 1 m' l' n' = solitonPWF L δ ε ν c 1 n' m' l' := fun _ _ _ _ ↦ by
    simp only [solitonPWF_def]; ring
  have hM_cyc : ∀ n' m' l' : ℤ,
      solitonCauchyMatrix L ξ₀ ε ν δ κ ρ₀ m' l' n' =
        solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l' := by
    intro n' m' l'
    ext r s
    simp only [solitonCauchyMatrix_def, Matrix.of_apply, hP_cyc]
    have h1 : solitonPWF L ε ν δ (κ s) (ρ₀ s) m' l' n' =
        solitonPWF L δ ε ν (κ s) (ρ₀ s) n' m' l' := by
      simp only [solitonPWF_def]; ring
    have h2 : solitonPWF L ε ν δ (κ r) (ρ₀ r) m' l' n' =
        solitonPWF L δ ε ν (κ r) (ρ₀ r) n' m' l' := by
      simp only [solitonPWF_def]; ring
    rw [h1, h2]
  have h := hKernel_sq_eps_of_tau L ξ₀ ε ν δ κ ρ₀ A hA hε h2ε hν h2ν
    (by rwa [add_comm] at hεν) hνε
    (fun n' m' l' ↦ by rw [hP_cyc]; exact hξ l' n' m')
    (fun n' m' l' ↦ by rw [hP_cyc]; exact hξε l' n' m')
    (fun n' m' l' ↦ by rw [hP_cyc]; exact hξν l' n' m')
    (fun n' m' l' ↦ by rw [hP_cyc]; exact hξεν_sub l' n' m')
    hκ hκε hκnε hκν hκnν hκκ
    (fun n' m' l' i ↦ by rw [hP_cyc]; exact hξκ l' n' m' i)
    (fun n' m' l' i ↦ by rw [hP_cyc]; exact hξεκ l' n' m' i)
    (fun n' m' l' i ↦ by rw [hP_cyc]; exact hξνκ l' n' m' i)
    (fun n' m' l' ↦ by
      have hM' : solitonCauchyMatrix L ξ₀ ε ν δ κ ρ₀ n' m' l' =
          solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ l' n' m' := hM_cyc l' n' m'
      rw [hM']; exact hdet l' n' m')
    m l n
  have hS_eq : solitonS L ξ₀ ε ν δ κ ρ₀ A ε ν m l n =
      solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν n m l := by
    simp only [solitonS_def, solitonVecR_def, hP_cyc, hM_cyc]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : solitonPWF L ε ν δ (κ i) (ρ₀ i) m l n =
        solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l := by
      simp only [solitonPWF_def]; ring
    have h2 : solitonPWF L ε ν δ (κ j) (ρ₀ j) m l n =
        solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l := by
      simp only [solitonPWF_def]; ring
    rw [h1, h2]
  have hF_eq : ∀ n' m' l' : ℤ,
      solitonF L ξ₀ ε ν δ κ ρ₀ A m' l' n' = solitonF L ξ₀ δ ε ν κ ρ₀ A n' m' l' := by
    intro n' m' l'
    simp only [solitonF_def, solitonTau_def, hP_cyc, hM_cyc]
  dsimp only at h
  rw [hP_cyc, hS_eq, hF_eq n (m - 1) l, hF_eq n m (l - 1), hF_eq n (m - 1) (l - 1), hF_eq n m l]
    at h
  simpa only [unshiftM_apply, unshiftL_apply] using h

/-- For any soliton number $N \in \mathbb{N}$ and symmetric coupling matrix $\boldsymbol{A}^T =
\boldsymbol{A}$, the elliptic $N$-soliton solution `solitonF` satisfies `\eqref{eq:CKP-tau-f}`
(`IsEllipticLatticeCKP`). -/
theorem isEllipticLatticeCKP_solitonF {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (h2δ : 2 * δ ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hνε : ν - ε ∉ L.lattice)
    (hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε ∉ L.lattice)
    (hξν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ν ∉ L.lattice)
    (hξδε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ε ∉ L.lattice)
    (hξδν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ν ∉ L.lattice)
    (hξεν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + ν ∉ L.lattice)
    (hξpε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice)
    (hξpν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice)
    (hξεν_sub : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε + ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκν : ∀ i : Fin N, κ i - ν ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξεκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ε + κ i ∉ L.lattice)
    (hξνκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ν + κ i ∉ L.lattice)
    (hξpεκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + ε + κ i ∉ L.lattice)
    (hξpνκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + ν + κ i ∉ L.lattice)
    (hdet : ∀ n m l : ℤ,
      IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    IsEllipticLatticeCKP L δ ε ν (solitonF L ξ₀ δ ε ν κ ρ₀ A) := by
  have hf : ∀ n m l : ℤ, solitonF L ξ₀ δ ε ν κ ρ₀ A n m l ≠ 0 := fun n m l ↦ by
    rw [solitonF_def]
    exact mul_ne_zero (mt (L.weierstrassSigma_eq_zero_iff _).mp (hξ n m l)) (hdet n m l).ne_zero
  refine isEllipticLatticeCKP_of_sShift_and_tau L ξ₀ δ ε ν
    (solitonF L ξ₀ δ ε ν κ ρ₀ A) (solitonTau L ξ₀ δ ε ν κ ρ₀ A)
    (fun n m l ↦ solitonS L ξ₀ δ ε ν κ ρ₀ A δ ε n m l)
    (fun n m l ↦ solitonS L ξ₀ δ ε ν κ ρ₀ A δ ν n m l)
    (fun n m l ↦ solitonS L ξ₀ δ ε ν κ ρ₀ A ε ν n m l)
    hδ hε hν h2δ h2ε h2ν hεδ hενδ hνδ hνnδ hεν hνε
    hξ hξδ hξδε hξδν hξεν hξpε hξpν hf
    (solitonTau_three_param_pqr L ξ₀ δ ε ν κ ρ₀ A hA hδ h2δ hε hν hεδ hενδ hνδ hνnδ hεν
      hξ hξδ hξδε hξδν hξεν hξpε hξpν hκ hκδ hκnδ hκnε hκnν hκκ hξκ hξδκ hξpεκ hξpνκ hdet)
    (solitonTau_tau_ratio L ξ₀ δ ε ν κ ρ₀ A hξ hdet)
    (hKernel_sq_ed_shiftN_of_tau L ξ₀ δ ε ν κ ρ₀ A hA hδ h2δ hε h2ε hεδ hενδ
      hξ hξδ hξε hξδε hκ hκδ hκnδ hκε hκnε hκκ hξκ hξδκ hξεκ hdet)
    (hKernel_sq_dn_shiftN_of_tau L ξ₀ δ ε ν κ ρ₀ A hA hδ h2δ hν h2ν hνδ hνnδ
      hξ hξδ hξν hξδν hκ hκδ hκnδ hκν hκnν hκκ hξκ hξδκ hξνκ hdet)
    (hKernel_sq_en_of_tau L ξ₀ δ ε ν κ ρ₀ A hA hε h2ε hν h2ν hεν hνε
      hξ hξε hξν hξεν_sub hκ hκε hκnε hκν hκnν hκκ hξκ hξεκ hξνκ hdet)

/-- For any soliton number $N \in \mathbb{N}$ and symmetric coupling matrix $\boldsymbol{A}^T =
\boldsymbol{A}$, the gauge-transformed elliptic $N$-soliton solution `solitonGaugeF` satisfies
the parameter-free lattice CKP equation `\eqref{eq:CKP}` (`IsLatticeCKP`). -/
theorem isLatticeCKP_solitonGaugeF {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (h2δ : 2 * δ ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hνε : ν - ε ∉ L.lattice)
    (hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε ∉ L.lattice)
    (hξν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ν ∉ L.lattice)
    (hξδε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ε ∉ L.lattice)
    (hξδν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ν ∉ L.lattice)
    (hξεν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + ν ∉ L.lattice)
    (hξpε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice)
    (hξpν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice)
    (hξεν_sub : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε + ν ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκε : ∀ i : Fin N, κ i - ε ∉ L.lattice)
    (hκnε : ∀ i : Fin N, κ i + ε ∉ L.lattice)
    (hκν : ∀ i : Fin N, κ i - ν ∉ L.lattice)
    (hκnν : ∀ i : Fin N, κ i + ν ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (hξεκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ε + κ i ∉ L.lattice)
    (hξνκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - ν + κ i ∉ L.lattice)
    (hξpεκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + ε + κ i ∉ L.lattice)
    (hξpνκ : ∀ n m l : ℤ, ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + ν + κ i ∉ L.lattice)
    (hdet : ∀ n m l : ℤ,
      IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    IsLatticeCKP (solitonGaugeF L ξ₀ δ ε ν κ ρ₀ A) := by
  have hδν : δ + ν ∉ L.lattice := by rwa [add_comm] at hνδ
  have hδnν : δ - ν ∉ L.lattice := by
    rw [show δ - ν = -(ν - δ) by ring, L.lattice.neg_mem_iff]
    exact hνnδ
  have hδε : δ + ε ∉ L.lattice := by rwa [add_comm] at hεδ
  have hG := ellipticCKPGaugeFactor_ne_zero L hδε hενδ hεν hνε hδν hδnν
  have heq : (fun n m l ↦ ellipticCKPGaugeFactor L δ ε ν n m l *
      solitonGaugeF L ξ₀ δ ε ν κ ρ₀ A n m l) = solitonF L ξ₀ δ ε ν κ ρ₀ A := by
    ext n m l
    rw [solitonGaugeF_def, mul_inv_cancel_left₀ (hG n m l)]
  have hsol := isEllipticLatticeCKP_solitonF L ξ₀ δ ε ν κ ρ₀ A hA
    hδ hε hν h2δ h2ε h2ν hεδ hενδ hνδ hνnδ hεν hνε
    hξ hξδ hξε hξν hξδε hξδν hξεν hξpε hξpν hξεν_sub
    hκ hκδ hκnδ hκε hκnε hκν hκnν hκκ hξκ hξδκ hξεκ hξνκ hξpεκ hξpνκ hdet
  rw [← heq] at hsol
  exact (isEllipticLatticeCKP_gauge_iff L hδε hενδ hεν hνε hδν hδnν _).mp hsol

/-- Specialization of `isEllipticLatticeCKP_solitonF` to the $1$-soliton case ($N = 1$):
`solitonF` with scalar coupling matrix `Matrix.of fun _ _ ↦ a` solves `\eqref{eq:CKP-tau-f}`. -/
theorem isEllipticLatticeCKP_oneSoliton (L : PeriodPair) (ξ₀ δ ε ν κ ρ₀ a : ℂ)
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (h2δ : 2 * δ ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hνε : ν - ε ∉ L.lattice)
    (hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε ∉ L.lattice)
    (hξν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ν ∉ L.lattice)
    (hξδε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ε ∉ L.lattice)
    (hξδν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ν ∉ L.lattice)
    (hξεν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + ν ∉ L.lattice)
    (hξpε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice)
    (hξpν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice)
    (hξεν_sub : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε + ν ∉ L.lattice)
    (hκ : κ ∉ L.lattice)
    (hκδ : κ - δ ∉ L.lattice) (hκnδ : κ + δ ∉ L.lattice)
    (hκε : κ - ε ∉ L.lattice) (hκnε : κ + ε ∉ L.lattice)
    (hκν : κ - ν ∉ L.lattice) (hκnν : κ + ν ∉ L.lattice)
    (h2κ : 2 * κ ∉ L.lattice)
    (hξκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + κ ∉ L.lattice)
    (hξδκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + κ ∉ L.lattice)
    (hξεκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε + κ ∉ L.lattice)
    (hξνκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ν + κ ∉ L.lattice)
    (hξpεκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + κ ∉ L.lattice)
    (hξpνκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν + κ ∉ L.lattice)
    (hdet : ∀ n m l : ℤ,
      IsUnit (1 + a * (solitonPWF L δ ε ν κ ρ₀ n m l ^ 2 *
        lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ)))) :
    IsEllipticLatticeCKP L δ ε ν
      (solitonF L ξ₀ δ ε ν (fun _ : Fin 1 ↦ κ) (fun _ : Fin 1 ↦ ρ₀)
        (Matrix.of fun _ _ : Fin 1 ↦ a)) := by
  have hdet_mat : ∀ n m l : ℤ,
      IsUnit (1 + (Matrix.of fun _ _ : Fin 1 ↦ a) *
        solitonCauchyMatrix L ξ₀ δ ε ν (fun _ ↦ κ) (fun _ ↦ ρ₀) n m l).det := by
    intro n m l
    have heq : (1 + (Matrix.of fun _ _ : Fin 1 ↦ a) *
        solitonCauchyMatrix L ξ₀ δ ε ν (fun _ ↦ κ) (fun _ ↦ ρ₀) n m l).det =
        1 + a * (solitonPWF L δ ε ν κ ρ₀ n m l ^ 2 *
          lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ)) := by
      simp only [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        Fin.sum_univ_one, Matrix.of_apply, solitonCauchyMatrix_def, show κ + κ = 2 * κ by ring]
      ring
    rw [heq]
    exact hdet n m l
  exact isEllipticLatticeCKP_solitonF L ξ₀ δ ε ν (fun _ ↦ κ) (fun _ ↦ ρ₀)
    (Matrix.of fun _ _ ↦ a) (by ext i j; rfl)
    hδ hε hν h2δ h2ε h2ν hεδ hενδ hνδ hνnδ hεν hνε
    hξ hξδ hξε hξν hξδε hξδν hξεν hξpε hξpν hξεν_sub
    (fun _ ↦ hκ) (fun _ ↦ hκδ) (fun _ ↦ hκnδ) (fun _ ↦ hκε) (fun _ ↦ hκnε)
    (fun _ ↦ hκν) (fun _ ↦ hκnν) (fun _ _ ↦ by simpa [two_mul] using h2κ)
    (fun n m l _ ↦ hξκ n m l) (fun n m l _ ↦ hξδκ n m l) (fun n m l _ ↦ hξεκ n m l)
    (fun n m l _ ↦ hξνκ n m l) (fun n m l _ ↦ hξpεκ n m l) (fun n m l _ ↦ hξpνκ n m l)
    hdet_mat

/-- Specialization of `isLatticeCKP_solitonGaugeF` to the $1$-soliton case ($N = 1$):
the gauge-transformed $1$-soliton solution solves the parameter-free lattice CKP equation
`\eqref{eq:CKP}`. -/
theorem isLatticeCKP_oneSoliton_gauge (L : PeriodPair) (ξ₀ δ ε ν κ ρ₀ a : ℂ)
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (h2δ : 2 * δ ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hνε : ν - ε ∉ L.lattice)
    (hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε ∉ L.lattice)
    (hξν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ν ∉ L.lattice)
    (hξδε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ε ∉ L.lattice)
    (hξδν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ν ∉ L.lattice)
    (hξεν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + ν ∉ L.lattice)
    (hξpε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice)
    (hξpν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice)
    (hξεν_sub : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε + ν ∉ L.lattice)
    (hκ : κ ∉ L.lattice)
    (hκδ : κ - δ ∉ L.lattice) (hκnδ : κ + δ ∉ L.lattice)
    (hκε : κ - ε ∉ L.lattice) (hκnε : κ + ε ∉ L.lattice)
    (hκν : κ - ν ∉ L.lattice) (hκnν : κ + ν ∉ L.lattice)
    (h2κ : 2 * κ ∉ L.lattice)
    (hξκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + κ ∉ L.lattice)
    (hξδκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + κ ∉ L.lattice)
    (hξεκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ε + κ ∉ L.lattice)
    (hξνκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - ν + κ ∉ L.lattice)
    (hξpεκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + κ ∉ L.lattice)
    (hξpνκ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν + κ ∉ L.lattice)
    (hdet : ∀ n m l : ℤ,
      IsUnit (1 + a * (solitonPWF L δ ε ν κ ρ₀ n m l ^ 2 *
        lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ)))) :
    IsLatticeCKP
      (solitonGaugeF L ξ₀ δ ε ν (fun _ : Fin 1 ↦ κ) (fun _ : Fin 1 ↦ ρ₀)
        (Matrix.of fun _ _ : Fin 1 ↦ a)) := by
  have hdet_mat : ∀ n m l : ℤ,
      IsUnit (1 + (Matrix.of fun _ _ : Fin 1 ↦ a) *
        solitonCauchyMatrix L ξ₀ δ ε ν (fun _ ↦ κ) (fun _ ↦ ρ₀) n m l).det := by
    intro n m l
    have heq : (1 + (Matrix.of fun _ _ : Fin 1 ↦ a) *
        solitonCauchyMatrix L ξ₀ δ ε ν (fun _ ↦ κ) (fun _ ↦ ρ₀) n m l).det =
        1 + a * (solitonPWF L δ ε ν κ ρ₀ n m l ^ 2 *
          lamePhi L (ckpParam ξ₀ δ ε ν n m l) (2 * κ)) := by
      simp only [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        Fin.sum_univ_one, Matrix.of_apply, solitonCauchyMatrix_def, show κ + κ = 2 * κ by ring]
      ring
    rw [heq]
    exact hdet n m l
  exact isLatticeCKP_solitonGaugeF L ξ₀ δ ε ν (fun _ ↦ κ) (fun _ ↦ ρ₀)
    (Matrix.of fun _ _ ↦ a) (by ext i j; rfl)
    hδ hε hν h2δ h2ε h2ν hεδ hενδ hνδ hνnδ hεν hνε
    hξ hξδ hξε hξν hξδε hξδν hξεν hξpε hξpν hξεν_sub
    (fun _ ↦ hκ) (fun _ ↦ hκδ) (fun _ ↦ hκnδ) (fun _ ↦ hκε) (fun _ ↦ hκnε)
    (fun _ ↦ hκν) (fun _ ↦ hκnν) (fun _ _ ↦ by simpa [two_mul] using h2κ)
    (fun n m l _ ↦ hξκ n m l) (fun n m l _ ↦ hξδκ n m l) (fun n m l _ ↦ hξεκ n m l)
    (fun n m l _ ↦ hξνκ n m l) (fun n m l _ ↦ hξpεκ n m l) (fun n m l _ ↦ hξpνκ n m l)
    hdet_mat

end Papers.arxiv_2511_18300
