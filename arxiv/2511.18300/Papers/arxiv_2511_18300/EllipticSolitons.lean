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

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2511_18300.DirectLinearisation

/-!
# Elliptic Multi-Soliton Solutions of the Lattice CKP Equation

This module formalizes the elliptic $N$-soliton solution structure of the lattice CKP equation
(Section 4 of `arXiv:2511.18300v1`, `Ell-CKP.tex`).

## Main definitions

* `Papers.arxiv_2511_18300.solitonPWF`: discrete elliptic plane-wave factor
  $\rho_{\kappa_i} = \sigma_{\kappa_i}$ (Section 4, line 872).
* `Papers.arxiv_2511_18300.solitonCauchyMatrix`: the $N \times N$ elliptic Cauchy-type matrix
  $\boldsymbol{M}$ with
  $M_{j,i} = \rho_{\kappa_i}\,\Phi_\xi(\kappa_i + \kappa_j)\,\sigma_{\kappa_j}$
  (`\eqref{eq:MCauchy-CKP}`).
* `Papers.arxiv_2511_18300.solitonVecR`, `Papers.arxiv_2511_18300.solitonDiagR`: the row vector
  $\boldsymbol{r}$ and diagonal matrix $\boldsymbol{R}$ of spectral weights.
* `Papers.arxiv_2511_18300.solitonTau`, `Papers.arxiv_2511_18300.solitonU`,
  `Papers.arxiv_2511_18300.solitonV`, `Papers.arxiv_2511_18300.solitonW`,
  `Papers.arxiv_2511_18300.solitonS`: the explicit $N$-soliton quantities
  $\tau = \det(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})$, $u$, $v_\alpha$, $w_\alpha$, and
  $s_{\alpha,\beta}$ (`\eqref{eq:tausol}`).
* `Papers.arxiv_2511_18300.solitonF`, `Papers.arxiv_2511_18300.solitonGaugeF`: the $N$-soliton
  solutions $f_{n,m,l} = \sigma(\xi_{n,m,l})\,\tau_{n,m,l}$ of `\eqref{eq:CKP-tau-f}` and
  $F_{n,m,l}$ of `\eqref{eq:CKP}`.

## Main results

* `Papers.arxiv_2511_18300.solitonCauchyMatrix_transpose`: symmetry
  $\boldsymbol{M}^T = \boldsymbol{M}$.
* `Papers.arxiv_2511_18300.solitonW_eq_solitonV`, `Papers.arxiv_2511_18300.solitonS_symm`:
  symmetry $v_\alpha = w_\alpha$ and $s_{\alpha,\beta} = s_{\beta,\alpha}$ for symmetric
  $\boldsymbol{A}$ and arbitrary soliton number $N$.
* `Papers.arxiv_2511_18300.solitonCauchyMatrix_shiftN_sub`,
  `Papers.arxiv_2511_18300.solitonTau_shiftN_rankOne`: rank-1 update formula for
  $\widetilde{\boldsymbol{M}} - \boldsymbol{M}$ and determinant shift formula for
  $\widetilde{\tau} / \tau$ for arbitrary $N$.
* `Papers.arxiv_2511_18300.solitonTau_shiftN`,
  `Papers.arxiv_2511_18300.solitonS_shiftN_delta`,
  `Papers.arxiv_2511_18300.solitonS_shiftN`: forward $n$-shift identities for $\tau$ and
  $s_{\alpha,\beta}$ matching `\eqref{shift-tau-CKP}` and `\eqref{eq:S-dyna-abp}` (see
  `EllipticSolitonSolutions` for the full $N$-soliton solution proof and `EllipticSolitonWitness`
  for the concrete `PeriodPair.lemniscatic` witness).

## Source correspondence

* `Ell-CKP.tex`:
  - Section 4, `\eqref{eq:uksoliton-sq-CKP}`–`\eqref{eq:tausol}` (lines 844–891):
    `solitonPWF`, `solitonCauchyMatrix`, `solitonTau`, `solitonU`, `solitonV`, `solitonW`,
    `solitonS`, `solitonF`, `solitonGaugeF`, `solitonCauchyMatrix_shiftN_sub`,
    `solitonTau_shiftN`, `solitonS_shiftN`.

## Formalization Notes

None (for Section 4).
-/

public section

noncomputable section

open Complex Matrix PeriodPair

namespace Papers.arxiv_2511_18300

/-! ### Discrete plane-wave factors and $N \times N$ elliptic soliton matrices -/

/-- Discrete elliptic plane-wave factor $\rho_{\kappa_i} = \sigma_{\kappa_i}$
(Section 4, line 872):
$\rho_{\kappa_i} = \left(\frac{\Phi_\delta(\kappa_i)}{\Phi_\delta(-\kappa_i)}\right)^n
\left(\frac{\Phi_\varepsilon(\kappa_i)}{\Phi_\varepsilon(-\kappa_i)}\right)^m
\left(\frac{\Phi_\nu(\kappa_i)}{\Phi_\nu(-\kappa_i)}\right)^l \rho_i^0$. -/
@[expose] def solitonPWF (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) : ℂ :=
  ckpLeftFactor L δ κ ^ n * ckpLeftFactor L ε κ ^ m * ckpLeftFactor L ν κ ^ l * ρ₀

/-- Definitional unfolding of `solitonPWF`. -/
theorem solitonPWF_def (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ) (n m l : ℤ) :
    solitonPWF L δ ε ν κ ρ₀ n m l =
      ckpLeftFactor L δ κ ^ n * ckpLeftFactor L ε κ ^ m * ckpLeftFactor L ν κ ^ l * ρ₀ := rfl

/-- Forward $n$-shift of `solitonPWF`. -/
theorem solitonPWF_shiftN (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ)
    (hδ : ckpLeftFactor L δ κ ≠ 0) (n m l : ℤ) :
    solitonPWF L δ ε ν κ ρ₀ (n + 1) m l =
      ckpLeftFactor L δ κ * solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF, zpow_add₀ hδ, zpow_one]
  ring

/-- Forward $m$-shift of `solitonPWF`. -/
theorem solitonPWF_shiftM (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ)
    (hε : ckpLeftFactor L ε κ ≠ 0) (n m l : ℤ) :
    solitonPWF L δ ε ν κ ρ₀ n (m + 1) l =
      ckpLeftFactor L ε κ * solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF, zpow_add₀ hε, zpow_one]
  ring

/-- Forward $l$-shift of `solitonPWF`. -/
theorem solitonPWF_shiftL (L : PeriodPair) (δ ε ν κ ρ₀ : ℂ)
    (hν : ckpLeftFactor L ν κ ≠ 0) (n m l : ℤ) :
    solitonPWF L δ ε ν κ ρ₀ n m (l + 1) =
      ckpLeftFactor L ν κ * solitonPWF L δ ε ν κ ρ₀ n m l := by
  simp only [solitonPWF, zpow_add₀ hν, zpow_one]
  ring

/-- The $N \times N$ symmetric elliptic Cauchy-type matrix $\boldsymbol{M}$
(`\eqref{eq:MCauchy-CKP}`):
$M_{j,i} = \rho_{\kappa_i}\,\Phi_\xi(\kappa_i + \kappa_j)\,\sigma_{\kappa_j}$. -/
@[expose] def solitonCauchyMatrix {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j i ↦
    solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l *
      lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ i + κ j) *
      solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l

/-- Definitional unfolding of `solitonCauchyMatrix`. -/
theorem solitonCauchyMatrix_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l =
      Matrix.of fun j i ↦
        solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l *
          lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ i + κ j) *
          solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l := rfl

/-- Symmetry $\boldsymbol{M}^T = \boldsymbol{M}$ for all $N \in \mathbb{N}$. -/
theorem solitonCauchyMatrix_transpose {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) :
    (solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)ᵀ =
      solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l := by
  ext j i
  simp only [Matrix.transpose_apply, solitonCauchyMatrix, Matrix.of_apply, add_comm]
  ring

/-- Spectral weight vector $\boldsymbol{r}_i = \rho_{\kappa_i}\,\Phi_\xi(\kappa_i)$
(Section 4, line 881). -/
@[expose] def solitonVecR {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) (i : Fin N) : ℂ :=
  solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ i)

/-- Definitional unfolding of `solitonVecR`. -/
theorem solitonVecR_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) (i : Fin N) :
    solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i =
      solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ i) := rfl

/-- Diagonal spectral weight matrix
$\boldsymbol{R} = \mathrm{diag}(\rho_{\kappa_1}\Phi_\xi(\kappa_1),\dots,
\rho_{\kappa_N}\Phi_\xi(\kappa_N))$
(Section 4, line 865). -/
@[expose] def solitonDiagR {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l)

/-- The $N$-soliton $\tau$-function $\tau = \det(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})$
(`\eqref{eq:tausol}`). -/
@[expose] def solitonTau {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) : ℂ :=
  (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det

/-- Definitional unfolding of `solitonTau`. -/
theorem solitonTau_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l =
      (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det := rfl

/-- The $N$-soliton central function
$u = \boldsymbol{r}\,(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})^{-1}
\boldsymbol{A}\,{}^{t}\boldsymbol{r}$
(Section 4, line 880). -/
@[expose] def solitonU {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) : ℂ :=
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  ∑ i : Fin N, ∑ j : Fin N, r i * K i j * r j

/-- The $N$-soliton parameter-dependent function
$v_\alpha = 1 - \boldsymbol{r}\,\boldsymbol{h}^{-1}(\xi,\alpha,\boldsymbol{K})
(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})^{-1}\boldsymbol{A}\,{}^{t}\boldsymbol{r}$
(`\eqref{eq:tausol}`). -/
@[expose] def solitonV {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (n m l : ℤ) : ℂ :=
  let ξ := ckpParam ξ₀ δ ε ν n m l
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  1 - ∑ i : Fin N, ∑ j : Fin N, r i * (hKernel L ξ α (κ i))⁻¹ * K i j * r j

/-- The $N$-soliton adjoint parameter-dependent function
$w_\alpha = 1 - \boldsymbol{r}\,(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})^{-1}\boldsymbol{A}
\,\boldsymbol{h}^{-1}(\xi,\alpha,\boldsymbol{K})\,{}^{t}\boldsymbol{r}$
(`\eqref{eq:vws}`). -/
@[expose] def solitonW {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (n m l : ℤ) : ℂ :=
  let ξ := ckpParam ξ₀ δ ε ν n m l
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  1 - ∑ i : Fin N, ∑ j : Fin N, r i * K i j * (hKernel L ξ α (κ j))⁻¹ * r j

/-- The $N$-soliton two-parameter function
$s_{\alpha,\beta} = \boldsymbol{r}\,\boldsymbol{h}^{-1}(\xi,\alpha,\boldsymbol{K})
(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})^{-1}\boldsymbol{A}
\,\boldsymbol{h}^{-1}(\xi,\beta,\boldsymbol{K})\,{}^{t}\boldsymbol{r}$
(`\eqref{eq:tausol}`). -/
@[expose] def solitonS {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α β : ℂ) (n m l : ℤ) : ℂ :=
  let ξ := ckpParam ξ₀ δ ε ν n m l
  let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  ∑ i : Fin N, ∑ j : Fin N,
    r i * (hKernel L ξ α (κ i))⁻¹ * K i j * (hKernel L ξ β (κ j))⁻¹ * r j

/-- Definitional unfolding of `solitonU`. -/
theorem solitonU_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonU L ξ₀ δ ε ν κ ρ₀ A n m l =
      let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
      let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
      ∑ i : Fin N, ∑ j : Fin N, r i * K i j * r j := rfl

/-- Definitional unfolding of `solitonV`. -/
theorem solitonV_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (n m l : ℤ) :
    solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l =
      let ξ := ckpParam ξ₀ δ ε ν n m l
      let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
      let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
      1 - ∑ i : Fin N, ∑ j : Fin N, r i * (hKernel L ξ α (κ i))⁻¹ * K i j * r j := rfl

/-- Definitional unfolding of `solitonW`. -/
theorem solitonW_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (n m l : ℤ) :
    solitonW L ξ₀ δ ε ν κ ρ₀ A α n m l =
      let ξ := ckpParam ξ₀ δ ε ν n m l
      let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
      let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
      1 - ∑ i : Fin N, ∑ j : Fin N, r i * K i j * (hKernel L ξ α (κ j))⁻¹ * r j := rfl

/-- Definitional unfolding of `solitonS`. -/
theorem solitonS_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (α β : ℂ) (n m l : ℤ) :
    solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l =
      let ξ := ckpParam ξ₀ δ ε ν n m l
      let r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
      let K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
      ∑ i : Fin N, ∑ j : Fin N,
        r i * (hKernel L ξ α (κ i))⁻¹ * K i j * (hKernel L ξ β (κ j))⁻¹ * r j := rfl

/-- The $N$-soliton solution $f_{n,m,l} = \sigma(\xi_{n,m,l})\,\tau_{n,m,l}$ of the elliptically
parametrized lattice CKP equation `\eqref{eq:CKP-tau-f}`. -/
@[expose] def solitonF {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) : ℂ :=
  L.weierstrassSigma (ckpParam ξ₀ δ ε ν n m l) * solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l

/-- Definitional unfolding of `solitonF`. -/
theorem solitonF_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonF L ξ₀ δ ε ν κ ρ₀ A n m l =
      L.weierstrassSigma (ckpParam ξ₀ δ ε ν n m l) * solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := rfl

/-- Gauge-transformed $N$-soliton solution $F_{n,m,l} = G_{n,m,l}^{-1}\,f_{n,m,l}$ of the
parameter-free lattice CKP equation `\eqref{eq:CKP}`. -/
@[expose] def solitonGaugeF {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) : ℂ :=
  (ellipticCKPGaugeFactor L δ ε ν n m l)⁻¹ * solitonF L ξ₀ δ ε ν κ ρ₀ A n m l

/-- Definitional unfolding of `solitonGaugeF`. -/
theorem solitonGaugeF_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonGaugeF L ξ₀ δ ε ν κ ρ₀ A n m l =
      (ellipticCKPGaugeFactor L δ ε ν n m l)⁻¹ * solitonF L ξ₀ δ ε ν κ ρ₀ A n m l := rfl

/-! ### Symmetry of $(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})^{-1}\boldsymbol{A}$,
$v_\alpha = w_\alpha$, and $s_{\alpha,\beta} = s_{\beta,\alpha}$ -/

private lemma inv_one_add_mul_symm {N : ℕ} (A M : Matrix (Fin N) (Fin N) ℂ)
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

/-- Symmetry $w_\alpha = v_\alpha$ for the $N$-soliton solution whenever
$\boldsymbol{A}^T = \boldsymbol{A}$
and $\det(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})$ is a unit (`\eqref{eq:tausol}`). -/
theorem solitonW_eq_solitonV {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (α : ℂ) (n m l : ℤ)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    solitonW L ξ₀ δ ε ν κ ρ₀ A α n m l = solitonV L ξ₀ δ ε ν κ ρ₀ A α n m l := by
  dsimp only [solitonW, solitonV]
  congr 1
  have hsym := inv_one_add_mul_symm A (solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)
    hA (solitonCauchyMatrix_transpose L ξ₀ δ ε ν κ ρ₀ n m l) hdet
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : ((1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A) i j =
      ((1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A) j i := by
    have := congrFun (congrFun hsym j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

/-- Symmetry $s_{\alpha,\beta} = s_{\beta,\alpha}$ for the $N$-soliton solution whenever
$\boldsymbol{A}^T = \boldsymbol{A}$ and $\det(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})$ is a
unit (`(3.5)`). -/
theorem solitonS_symm {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A)
    (α β : ℂ) (n m l : ℤ)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l = solitonS L ξ₀ δ ε ν κ ρ₀ A β α n m l := by
  dsimp only [solitonS]
  have hsym := inv_one_add_mul_symm A (solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)
    hA (solitonCauchyMatrix_transpose L ξ₀ δ ε ν κ ρ₀ n m l) hdet
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : ((1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A) i j =
      ((1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A) j i := by
    have := congrFun (congrFun hsym j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

/-! ### Rank-1 matrix update for $\widetilde{\boldsymbol{M}} - \boldsymbol{M}$ and determinant
shift -/

/-- Rank-1 update formula for the elliptic Cauchy-type matrix under the $n \mapsto n + 1$ shift:
$\widetilde{\boldsymbol{M}} - \boldsymbol{M} = \mathrm{replicateCol}\,\boldsymbol{p} *
\mathrm{replicateRow}\,\boldsymbol{q}$, where
$p_j = \sigma(2\delta)\,\widetilde{\rho_{\kappa_j}}\,\Phi_{\widetilde{\xi}}(\kappa_j + \delta)$ and
$q_i = \rho_{\kappa_i}\,\Phi_\xi(\kappa_i - \delta)$. -/
theorem solitonCauchyMatrix_shiftN_sub {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ)
    (hδ : δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let p : Fin N → ℂ := fun j ↦
      L.weierstrassSigma (2 * δ) * solitonPWF L δ ε ν (κ j) (ρ₀ j) (n + 1) m l *
        lamePhi L (ξ - 2 * δ) (κ j + δ)
    let q : Fin N → ℂ := fun i ↦
      solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * lamePhi L ξ (κ i - δ)
    solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l -
        solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l =
      Matrix.replicateCol Unit p * Matrix.replicateRow Unit q := by
  intro ξ p q
  ext j i
  have hL_ne : ∀ r : Fin N, ckpLeftFactor L δ (κ r) ≠ 0 := fun r ↦ by
    have hnκ : -κ r ∉ L.lattice := mt L.lattice.neg_mem_iff.mp (hκ r)
    exact div_ne_zero (lamePhi_ne_zero L hδ (hκ r) (by rw [add_comm]; exact hκnδ r))
      (lamePhi_ne_zero L hδ hnκ
        (by rw [show δ + -κ r = -(κ r - δ) by ring, L.lattice.neg_mem_iff]; exact hκδ r))
  have hρi : solitonPWF L δ ε ν (κ i) (ρ₀ i) (n + 1) m l =
      ckpLeftFactor L δ (κ i) * solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l :=
    solitonPWF_shiftN L δ ε ν (κ i) (ρ₀ i) (hL_ne i) n m l
  have hρj : solitonPWF L δ ε ν (κ j) (ρ₀ j) (n + 1) m l =
      ckpLeftFactor L δ (κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l :=
    solitonPWF_shiftN L δ ε ν (κ j) (ρ₀ j) (hL_ne j) n m l
  have hLRj : ckpRightFactor L δ (κ j) * ckpLeftFactor L δ (κ j) = 1 := by
    rw [ckpRightFactor_eq_inv_ckpLeftFactor, inv_mul_cancel₀ (hL_ne j)]
  have hcauchy := cauchyKernel_ckp_shift_id L hδ hξ hξδ hξ2δ (hκ i) (hκ j)
    (hκδ i) (hκnδ j) (hκκ i j)
  simp only [Matrix.sub_apply, solitonCauchyMatrix, Matrix.of_apply, ckpParam_shiftN,
    Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, p, q]
  change solitonPWF L δ ε ν (κ i) (ρ₀ i) (n + 1) m l *
        lamePhi L (ξ - 2 * δ) (κ i + κ j) *
        solitonPWF L δ ε ν (κ j) (ρ₀ j) (n + 1) m l -
      solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l *
        lamePhi L ξ (κ i + κ j) *
        solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l =
    (L.weierstrassSigma (2 * δ) * solitonPWF L δ ε ν (κ j) (ρ₀ j) (n + 1) m l *
      lamePhi L (ξ - 2 * δ) (κ j + δ)) *
      (solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * lamePhi L ξ (κ i - δ))
  rw [hρi, hρj, show κ i + κ j = κ j + κ i by ring]
  calc (ckpLeftFactor L δ (κ i) * solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l) *
          lamePhi L (ξ - 2 * δ) (κ j + κ i) *
          (ckpLeftFactor L δ (κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l) -
        solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l *
          lamePhi L ξ (κ j + κ i) *
          solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l
      = solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l *
          solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
          ckpLeftFactor L δ (κ j) *
          (lamePhi L (ξ - 2 * δ) (κ j + κ i) * ckpLeftFactor L δ (κ i) -
            ckpRightFactor L δ (κ j) * lamePhi L ξ (κ j + κ i)) := by
            linear_combination lamePhi L ξ (κ j + κ i) *
            solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l *
            solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l * hLRj
    _ = solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l *
          solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
          ckpLeftFactor L δ (κ j) *
          (L.weierstrassSigma (2 * δ) *
            lamePhi L (ξ - 2 * δ) (κ j + δ) * lamePhi L ξ (κ i - δ)) := by
          rw [hcauchy]
    _ = _ := by ring

/-- Rank-1 determinant update identity for `solitonTau` under $n \mapsto n + 1$ for arbitrary
soliton number $N \in \mathbb{N}$:
$\widetilde{\tau} = \tau \cdot \big(1 + \boldsymbol{q} \cdot
(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})^{-1}\boldsymbol{A}\boldsymbol{p}\big)$. -/
theorem solitonTau_shiftN_rankOne {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hδ : δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let M := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l
    let p : Fin N → ℂ := fun j ↦
      L.weierstrassSigma (2 * δ) * solitonPWF L δ ε ν (κ j) (ρ₀ j) (n + 1) m l *
        lamePhi L (ξ - 2 * δ) (κ j + δ)
    let q : Fin N → ℂ := fun i ↦
      solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * lamePhi L ξ (κ i - δ)
    solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l =
      solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l *
        (1 + q ⬝ᵥ ((1 + A * M)⁻¹ * A).mulVec p) := by
  intro ξ M p q
  have hMdiff := solitonCauchyMatrix_shiftN_sub L ξ₀ δ ε ν κ ρ₀ n m l
    hδ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ
  dsimp only at hMdiff
  have hM1 : solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l =
      M + Matrix.replicateCol Unit p * Matrix.replicateRow Unit q := by
    rw [← hMdiff]
    abel
  have hfac : 1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l =
      (1 + A * M) *
        (1 + Matrix.replicateCol Unit (((1 + A * M)⁻¹ * A).mulVec p) *
          Matrix.replicateRow Unit q) := by
    rw [hM1, Matrix.mul_add, ← add_assoc, Matrix.mul_add, Matrix.mul_one]
    congr 1
    calc A * (Matrix.replicateCol Unit p * Matrix.replicateRow Unit q)
        = ((1 + A * M) * (1 + A * M)⁻¹) *
            (A * (Matrix.replicateCol Unit p * Matrix.replicateRow Unit q)) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      _ = (1 + A * M) * ((((1 + A * M)⁻¹ * A) * Matrix.replicateCol Unit p) *
            Matrix.replicateRow Unit q) := by
            simp only [Matrix.mul_assoc]
      _ = (1 + A * M) *
            (Matrix.replicateCol Unit (((1 + A * M)⁻¹ * A).mulVec p) *
              Matrix.replicateRow Unit q) := by
            congr 2
  dsimp only [solitonTau]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]

/-! ### Exact elliptic $1$-soliton verification for `\eqref{eq:CKP-tau-f}` and `\eqref{eq:CKP}` -/

/-- Closed-form expression for the elliptic $1$-soliton $f$-function:
$f_{n,m,l} = \sigma(\xi_{n,m,l}) +
a\,\rho_{n,m,l}^2\,\frac{\sigma(\xi_{n,m,l} + 2\kappa)}{\sigma(2\kappa)}$. -/
theorem oneSolitonF_eq (L : PeriodPair) (ξ₀ δ ε ν κ ρ₀ a : ℂ)
    (hκ : κ ∉ L.lattice) (h2κ : 2 * κ ∉ L.lattice)
    (hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice) (n m l : ℤ) :
    solitonF L ξ₀ δ ε ν (fun _ : Fin 1 ↦ κ) (fun _ : Fin 1 ↦ ρ₀)
        (Matrix.of fun _ _ : Fin 1 ↦ a) n m l =
      L.weierstrassSigma (ckpParam ξ₀ δ ε ν n m l) +
        a * solitonPWF L δ ε ν κ ρ₀ n m l ^ 2 *
          (L.weierstrassSigma (ckpParam ξ₀ δ ε ν n m l + 2 * κ) /
            L.weierstrassSigma (2 * κ)) := by
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  have hσ2κ : L.weierstrassSigma (2 * κ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2κ
  have hσξ : L.weierstrassSigma (ckpParam ξ₀ δ ε ν n m l) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp (hξ n m l)
  simp only [solitonF, solitonTau, Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, solitonCauchyMatrix, lamePhi_def,
    show κ + κ = 2 * κ by ring]
  field_simp [hσκ, hσ2κ, hσξ]

/-! ### Finite $N$-soliton linear system (`\eqref{eq:uksoliton-CKP}`, `\eqref{eq:uksoliton-sq-CKP}`)
and $\boldsymbol{U}_\xi$ decomposition -/

/-- Spectral power matrix $C_{d, s} = (\boldsymbol{c}_{\kappa_s})_d = \kappa_s^d$ for
$d \in \mathbb{Z}$, $s \in \mathrm{Fin}\,N$. -/
@[expose] def solitonSpectralMatrix {N : ℕ} (κ : Fin N → ℂ) (d : ℤ) (s : Fin N) : ℂ :=
  spectralVec (κ s) d

/-- Definitional unfolding of `solitonSpectralMatrix`. -/
theorem solitonSpectralMatrix_def {N : ℕ} (κ : Fin N → ℂ) (d : ℤ) (s : Fin N) :
    solitonSpectralMatrix κ d s = spectralVec (κ s) d := rfl

/-- The solution matrix $U_{d, s} = (\boldsymbol{u}_{\kappa_s})_d$ solving
$\boldsymbol{U}(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M}) = \boldsymbol{C}\boldsymbol{R}$
(`\eqref{eq:uksoliton-sq-CKP}`). -/
@[expose] def solitonWaveComponent {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) (d : ℤ) (s : Fin N) : ℂ :=
  ∑ j : Fin N,
    solitonSpectralMatrix κ d j * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j *
      (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ j s

/-- Definitional unfolding of `solitonWaveComponent`. -/
theorem solitonWaveComponent_def {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) (d : ℤ) (s : Fin N) :
    solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d s =
      ∑ j : Fin N,
        solitonSpectralMatrix κ d j * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j *
          (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ j s := rfl

/-- Matrix identity `\eqref{eq:uksoliton-sq-CKP}`: when
$\det(\boldsymbol{I}_N + \boldsymbol{A}\boldsymbol{M})$ is a unit, the wave components solve
$(\boldsymbol{u}_{\kappa_1},\dots,\boldsymbol{u}_{\kappa_N})(\boldsymbol{I}_N +
\boldsymbol{A}\boldsymbol{M}) = (\boldsymbol{c}_{\kappa_1},\dots,\boldsymbol{c}_{\kappa_N})
\boldsymbol{R}$. -/
theorem solitonWaveComponent_linearSystem_row {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (d : ℤ) (s : Fin N) :
    ∑ i : Fin N, solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i *
        (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l) i s =
      solitonSpectralMatrix κ d s * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l s := by
  let B := 1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l
  have hBinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  calc ∑ i : Fin N,
        (∑ j : Fin N,
          solitonSpectralMatrix κ d j * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j * B⁻¹ j i) * B i s
      = ∑ j : Fin N, solitonSpectralMatrix κ d j * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j *
          ∑ i : Fin N, B⁻¹ j i * B i s := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ j : Fin N, solitonSpectralMatrix κ d j * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j *
          (B⁻¹ * B) j s := by
          simp_rw [Matrix.mul_apply]
    _ = ∑ j : Fin N, solitonSpectralMatrix κ d j * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j *
          (if j = s then (1 : ℂ) else 0) := by
          rw [hBinv]
          simp [Matrix.one_apply]
    _ = solitonSpectralMatrix κ d s * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l s := by
          simp

/-- Component form `\eqref{eq:uksoliton-CKP}` at $\kappa = \kappa_s$:
$\boldsymbol{u}_{\kappa_s} + \sum_{i,j} A_{i,j}\,\rho_{\kappa_s}\,\Phi_\xi(\kappa_s + \kappa_j)\,
\sigma_{\kappa_j}\,\boldsymbol{u}_{\kappa_i} =
\rho_{\kappa_s}\,\Phi_\xi(\kappa_s)\,\boldsymbol{c}_{\kappa_s}$. -/
theorem solitonWaveComponent_eq_uksoliton {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det)
    (d : ℤ) (s : Fin N) :
    solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d s +
        ∑ i : Fin N, ∑ j : Fin N,
          A i j * solitonPWF L δ ε ν (κ s) (ρ₀ s) n m l *
            lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ s + κ j) *
            solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
            solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i =
      solitonPWF L δ ε ν (κ s) (ρ₀ s) n m l * lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ s) *
        spectralVec (κ s) d := by
  have hrow := solitonWaveComponent_linearSystem_row L ξ₀ δ ε ν κ ρ₀ A n m l hdet d s
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, mul_add] at hrow
  simp only [Finset.sum_add_distrib] at hrow
  have hdiag : (∑ i : Fin N,
        solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i * if i = s then (1 : ℂ) else 0) =
      solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d s := by
    simp
  rw [hdiag] at hrow
  have hsum : (∑ i : Fin N, solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i *
        ∑ j : Fin N, A i j * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l j s) =
      ∑ i : Fin N, ∑ j : Fin N,
        A i j * solitonPWF L δ ε ν (κ s) (ρ₀ s) n m l *
          lamePhi L (ckpParam ξ₀ δ ε ν n m l) (κ s + κ j) *
          solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l *
          solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l d i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [solitonCauchyMatrix, Matrix.of_apply, add_comm]
    ring
  rw [hsum] at hrow
  rw [hrow]
  simp only [solitonSpectralMatrix, solitonVecR]
  ring

/-- Central soliton scalar relation $u = \sum_{i, j} (\boldsymbol{u}_{\kappa_i})_0 A_{i, j} r_j$
connecting `\eqref{eq:uksoliton-sq-CKP}` to `solitonU` (Section 4, line 880). -/
theorem solitonU_eq_wave_pairing {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ) :
    solitonU L ξ₀ δ ε ν κ ρ₀ A n m l =
      ∑ i : Fin N, ∑ j : Fin N,
        solitonWaveComponent L ξ₀ δ ε ν κ ρ₀ A n m l 0 i * A i j *
          solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j := by
  set M := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l
  set r := solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l
  set K := (1 + A * M)⁻¹ * A
  dsimp only [solitonU]
  simp only [solitonWaveComponent, solitonSpectralMatrix, spectralVec_apply, zpow_zero, one_mul,
    Finset.sum_mul]
  calc ∑ i : Fin N, ∑ j : Fin N, r i * K i j * r j
      = ∑ i : Fin N, ∑ j : Fin N, r i * (∑ k : Fin N, (1 + A * M)⁻¹ i k * A k j) * r j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [K, Matrix.mul_apply]
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, r i * (1 + A * M)⁻¹ i k * A k j * r j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, r i * (1 + A * M)⁻¹ i k * A k j * r j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : Fin N, ∑ i : Fin N, ∑ j : Fin N, r i * (1 + A * M)⁻¹ i k * A k j * r j :=
          Finset.sum_comm
    _ = ∑ k : Fin N, ∑ j : Fin N, ∑ x : Fin N, r x * (1 + A * M)⁻¹ x k * A k j * r j := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

/-! ### Exact $N$-soliton shift relations (`\eqref{shift-tau-CKP}`, `\eqref{eq:S-dyna-abp}`) -/

/-- Auxiliary $N$-soliton spectral weight vector
$y_i = r_i / \boldsymbol{h}(\xi, -\delta, \kappa_i)$. -/
private def solitonY {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ) (i : Fin N) : ℂ :=
  solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L (ckpParam ξ₀ δ ε ν n m l) (-δ) (κ i)

private lemma solitonVecR_shiftN_div_hKernel_pos {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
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
      -solitonY L ξ₀ δ ε ν κ ρ₀ n m l i := by
  intro ξ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hnκ : -κ i ∉ L.lattice := mt L.lattice.neg_mem_iff.mp (hκ i)
  have hκnδ_i : κ i + δ ∉ L.lattice := hκnδ i
  have hκδ_i : κ i - δ ∉ L.lattice := hκδ i
  have hL : ckpLeftFactor L δ (κ i) ≠ 0 :=
    div_ne_zero (lamePhi_ne_zero L hδ (hκ i) (by rw [add_comm]; exact hκnδ_i))
      (lamePhi_ne_zero L hδ hnκ
        (by rw [show δ + -κ i = -(κ i - δ) by ring, L.lattice.neg_mem_iff]; exact hκδ_i))
  have hh1 := hKernel_eq_lamePhi_div L hξ2δ hδ
    (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ) (hκ i)
    (by rw [show ξ - 2 * δ + δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
  have hh2 := hKernel_eq_lamePhi_div L hξ hnδ
    (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) (hκ i)
    (by rw [show ξ + -δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
  dsimp only [solitonY, solitonVecR]
  rw [ckpParam_shiftN, hh1, hh2, solitonPWF_shiftN L δ ε ν (κ i) (ρ₀ i) hL n m l]
  have hneg_phi : lamePhi L (-δ) (κ i) = -lamePhi L δ (-κ i) := by
    simpa [neg_neg] using lamePhi_neg_neg L δ (-κ i)
  have hφ1 : lamePhi L δ (κ i) ≠ 0 :=
    lamePhi_ne_zero L hδ (hκ i) (by rw [add_comm]; exact hκnδ_i)
  have hφ2 : lamePhi L (-δ) (κ i) ≠ 0 :=
    lamePhi_ne_zero L hnδ (hκ i) (by rw [show -δ + κ i = κ i - δ by ring]; exact hκδ_i)
  have hφ3 : lamePhi L (ξ - 2 * δ) (κ i) ≠ 0 := lamePhi_ne_zero L hξ2δ (hκ i) (hξ2δκ i)
  have hφ4 : lamePhi L ξ (κ i) ≠ 0 := lamePhi_ne_zero L hξ (hκ i) (hξκ i)
  have hφ5 : lamePhi L (ξ - δ) (κ i) ≠ 0 := lamePhi_ne_zero L hξδ (hκ i) (hξδκ i)
  rw [show ξ - 2 * δ + δ = ξ - δ by ring, show ξ + -δ = ξ - δ by ring]
  rw [ckpLeftFactor_def]
  rw [← neg_neg (lamePhi L δ (-κ i)), ← hneg_phi]
  set p1 := lamePhi L (ξ - 2 * δ) (κ i)
  set p2 := lamePhi L ξ (κ i)
  field_simp [hφ1, hφ2, hφ3, hφ4, hφ5]

private lemma solitonCauchyMatrix_shiftN_sub_y {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ)
    (hδ : δ ∉ L.lattice)
    (hξ : ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξ2δ : ckpParam ξ₀ δ ε ν n m l - 2 * δ ∉ L.lattice)
    (hκ : ∀ i : Fin N, κ i ∉ L.lattice)
    (hκδ : ∀ i : Fin N, κ i - δ ∉ L.lattice)
    (hκnδ : ∀ i : Fin N, κ i + δ ∉ L.lattice)
    (hκκ : ∀ i j : Fin N, κ j + κ i ∉ L.lattice)
    (hξκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l + κ i ∉ L.lattice)
    (hξδκ : ∀ i : Fin N, ckpParam ξ₀ δ ε ν n m l - δ + κ i ∉ L.lattice)
    (h2δ : 2 * δ ∉ L.lattice) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    let y := solitonY L ξ₀ δ ε ν κ ρ₀ n m l
    solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l -
        solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l =
      (-hKernel L ξ (-δ) (-δ)) • (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y) := by
  intro ξ y
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hn2δ : -(2 * δ) ∉ L.lattice := mt L.lattice.neg_mem_iff.mp h2δ
  have hsub := solitonCauchyMatrix_shiftN_sub L ξ₀ δ ε ν κ ρ₀ n m l
    hδ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ
  dsimp only at hsub
  rw [hsub]
  ext j i
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.univ_punit,
    Finset.sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
  have hp : L.weierstrassSigma (2 * δ) * solitonPWF L δ ε ν (κ j) (ρ₀ j) (n + 1) m l *
      lamePhi L (ξ - 2 * δ) (κ j + δ) =
    -(hKernel L ξ (-δ) (-δ) / lamePhi L ξ (-δ)) * y j := by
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
    dsimp only [y, solitonY, solitonVecR]
    rw [solitonPWF_shiftN L δ ε ν (κ j) (ρ₀ j) hL n m l, hh1, hh2]
    have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
    have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
    have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
    have hσξδ : L.weierstrassSigma (ξ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
    have hσξ2δ : L.weierstrassSigma (ξ - 2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ
    have hσκ : L.weierstrassSigma (κ j) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp (hκ j)
    have hσκδ : L.weierstrassSigma (κ j + δ) ≠ 0 := by
      rw [add_comm]
      exact mt (L.weierstrassSigma_eq_zero_iff _).mp (by rw [add_comm]; exact hκnδ j)
    have hσκmδ : L.weierstrassSigma (κ j - δ) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hκδ j)
    have hσξδκ : L.weierstrassSigma (ξ - δ + κ j) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hξδκ j)
    have hσξκ : L.weierstrassSigma (ξ + κ j) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hξκ j)
    change L.weierstrassSigma (2 * δ) *
          (ckpLeftFactor L δ (κ j) * solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l) *
          lamePhi L (ξ - 2 * δ) (κ j + δ) =
        -(lamePhi L ξ (-δ) * lamePhi L (-δ) (-δ) / lamePhi L (ξ + -δ) (-δ) / lamePhi L ξ (-δ)) *
          (solitonPWF L δ ε ν (κ j) (ρ₀ j) n m l * lamePhi L ξ (κ j) /
            (lamePhi L ξ (κ j) * lamePhi L (-δ) (κ j) / lamePhi L (ξ + -δ) (κ j)))
    rw [ckpLeftFactor_def]
    simp only [lamePhi_def,
      show ξ + -δ = ξ - δ by ring, show -δ + -δ = -(2 * δ) by ring,
      show ξ - δ + -δ = ξ - 2 * δ by ring,
      show δ + -κ j = -(κ j - δ) by ring, show δ + κ j = κ j + δ by ring,
      show -δ + κ j = κ j - δ by ring, show ξ - 2 * δ + (κ j + δ) = ξ - δ + κ j by ring,
      L.weierstrassSigma_neg]
    field_simp [hσδ, hσ2δ, hσξ, hσξδ, hσξ2δ, hσκ, hσκδ, hσκmδ, hσξδκ, hσξκ]
  have hq : solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * lamePhi L ξ (κ i - δ) =
      lamePhi L ξ (-δ) * y i := by
    have hh2 := hKernel_eq_lamePhi_div L hξ hnδ
      (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) (hκ i)
      (by rw [show ξ + -δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
    dsimp only [y, solitonY, solitonVecR]
    rw [hh2]
    have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
    have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
    have hσξδ : L.weierstrassSigma (ξ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
    have hσκ : L.weierstrassSigma (κ i) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp (hκ i)
    have hσκmδ : L.weierstrassSigma (κ i - δ) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hκδ i)
    have hσξδκ : L.weierstrassSigma (ξ - δ + κ i) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hξδκ i)
    have hσξκ : L.weierstrassSigma (ξ + κ i) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp (hξκ i)
    change solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * lamePhi L ξ (κ i - δ) =
      lamePhi L ξ (-δ) *
        (solitonPWF L δ ε ν (κ i) (ρ₀ i) n m l * lamePhi L ξ (κ i) /
          (lamePhi L ξ (κ i) * lamePhi L (-δ) (κ i) / lamePhi L (ξ + -δ) (κ i)))
    simp only [lamePhi_def, show ξ + -δ = ξ - δ by ring, show -δ + κ i = κ i - δ by ring,
      show ξ + (κ i - δ) = ξ - δ + κ i by ring, L.weierstrassSigma_neg]
    field_simp [hσδ, hσξ, hσξδ, hσκ, hσκmδ, hσξδκ, hσξκ]
  have hφ_ξnδ : lamePhi L ξ (-δ) ≠ 0 :=
    lamePhi_ne_zero L hξ hnδ (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ)
  rw [hp, hq]
  field_simp [hφ_ξnδ]

/-- Forward $n$-shift determinant identity (`\eqref{shift-tau-CKP}`) for the elliptic $N$-soliton
solution for arbitrary $N \in \mathbb{N}$:
$\widetilde{\tau} = (1 - \boldsymbol{h}(\xi, -\delta, -\delta)\,s_{-\delta,-\delta})\,\tau$. -/
theorem solitonTau_shiftN {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (n m l : ℤ)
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
    (hdet : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l =
      (1 - hKernel L ξ (-δ) (-δ) * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) (-δ) n m l) *
        solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by
  intro ξ
  set M := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l
  set y := solitonY L ξ₀ δ ε ν κ ρ₀ n m l
  set k := -hKernel L ξ (-δ) (-δ)
  have hMdiff := solitonCauchyMatrix_shiftN_sub_y L ξ₀ δ ε ν κ ρ₀ n m l
    hδ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ h2δ
  dsimp only at hMdiff
  have hM1 : solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l =
      M + k • (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y) := by
    rw [← hMdiff]; abel
  have hfac : 1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l =
      (1 + A * M) *
        (1 + Matrix.replicateCol Unit (k • ((1 + A * M)⁻¹ * A).mulVec y) *
          Matrix.replicateRow Unit y) := by
    rw [hM1, Matrix.mul_add, ← add_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
    congr 1
    calc k • (A * (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y))
        = ((1 + A * M) * (1 + A * M)⁻¹) *
            (k • (A * (Matrix.replicateCol Unit y * Matrix.replicateRow Unit y))) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      _ = (1 + A * M) *
            ((k • (((1 + A * M)⁻¹ * A) * Matrix.replicateCol Unit y)) *
              Matrix.replicateRow Unit y) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (1 + A * M) *
            (Matrix.replicateCol Unit (k • (((1 + A * M)⁻¹ * A).mulVec y)) *
              Matrix.replicateRow Unit y) := by
            congr 2
  have hS : solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) (-δ) n m l =
      y ⬝ᵥ ((1 + A * M)⁻¹ * A).mulVec y := by
    dsimp only [solitonS, y, solitonY]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i *
          (hKernel L ξ (-δ) (κ i))⁻¹ * ((1 + A * M)⁻¹ * A) i j *
          (hKernel L ξ (-δ) (κ j))⁻¹ * solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j =
        (solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ (-δ) (κ i)) *
          (((1 + A * M)⁻¹ * A) i j *
            (solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l j / hKernel L ξ (-δ) (κ j)))
    ring
  dsimp only [solitonTau]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow, hS, mul_comm]
  congr 1
  simp only [k, dotProduct_smul, smul_eq_mul]
  ring

private lemma solitonVecR_shiftN_div_hKernel_gen {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α : ℂ)
    (κ ρ₀ : Fin N → ℂ) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hα : α ∉ L.lattice)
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
    (hαδ : α + δ ∉ L.lattice)
    (hαnδ : α - δ ∉ L.lattice)
    (hκα : ∀ i : Fin N, κ i + α ∉ L.lattice)
    (i : Fin N) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    hKernel L (ξ - 2 * δ) α δ *
        (solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i / hKernel L (ξ - 2 * δ) α (κ i)) =
      hKernel L ξ (-δ) (-δ) * solitonY L ξ₀ δ ε ν κ ρ₀ n m l i -
        hKernel L ξ α (-δ) *
          (solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ α (κ i)) := by
  intro ξ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hh_a_k_s := hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα (hκ i) (hξ2δακ i)
  have hh_a_k := hKernel_eq_lamePhi_div L hξ hα hξα (hκ i) (hξακ i)
  have hh_d_k_s := hKernel_eq_lamePhi_div L hξ2δ hδ
    (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ) (hκ i)
    (by rw [show ξ - 2 * δ + δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
  have hh_nd_k := hKernel_eq_lamePhi_div L hξ hnδ
    (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ) (hκ i)
    (by rw [show ξ + -δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i)
  have hh_ad_s := hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα hδ
    (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα)
  have hne_a_k_s : hKernel L (ξ - 2 * δ) α (κ i) ≠ 0 := by
    rw [hh_a_k_s]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ (hκ i) (hξ2δκ i))
      (lamePhi_ne_zero L hα (hκ i) (by rw [add_comm]; exact hκα i)))
      (lamePhi_ne_zero L hξ2δα (hκ i) (hξ2δακ i))
  have hne_a_k : hKernel L ξ α (κ i) ≠ 0 := by
    rw [hh_a_k]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ (hκ i) (hξκ i))
      (lamePhi_ne_zero L hα (hκ i) (by rw [add_comm]; exact hκα i)))
      (lamePhi_ne_zero L hξα (hκ i) (hξακ i))
  have hne_d_k_s : hKernel L (ξ - 2 * δ) δ (κ i) ≠ 0 := by
    rw [hh_d_k_s]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ (hκ i) (hξ2δκ i))
      (lamePhi_ne_zero L hδ (hκ i) (by rw [add_comm]; exact hκnδ i)))
      (lamePhi_ne_zero L (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ)
        (hκ i) (by rw [show ξ - 2 * δ + δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i))
  have hne_nd_k : hKernel L ξ (-δ) (κ i) ≠ 0 := by
    rw [hh_nd_k]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ (hκ i) (hξκ i))
      (lamePhi_ne_zero L hnδ (hκ i) (by rw [show -δ + κ i = κ i - δ by ring]; exact hκδ i)))
      (lamePhi_ne_zero L (by rw [show ξ + -δ = ξ - δ by ring]; exact hξδ)
        (hκ i) (by rw [show ξ + -δ + κ i = ξ - δ + κ i by ring]; exact hξδκ i))
  have hne_da_s : hKernel L (ξ - 2 * δ) δ α ≠ 0 := by
    rw [hKernel_comm_right, hh_ad_s]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ2δ hδ
      (by rw [show ξ - 2 * δ + δ = ξ - δ by ring]; exact hξδ))
      (lamePhi_ne_zero L hα hδ hαδ))
      (lamePhi_ne_zero L hξ2δα hδ
        (by rw [show ξ - 2 * δ + α + δ = ξ - δ + α by ring]; exact hξδα))
  have hpos := solitonVecR_shiftN_div_hKernel_pos L ξ₀ δ ε ν κ ρ₀ n m l
    hδ hξ hξδ hξ2δ hκ hκδ hκnδ hξκ hξδκ hξ2δκ i
  dsimp only at hpos
  have hpf := hKernel_ckp_partial_fraction L hξ hξδ hξ2δ hδ h2δ hα (hκ i)
    hξα hξδα hξ2δα hαδ hαnδ (hξκ i) (hξδκ i) (hξ2δκ i) (hκnδ i) (hκδ i)
    (by rw [add_comm]; exact hκα i) (hξακ i) (hξ2δακ i)
  have hrel : solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i =
      -solitonY L ξ₀ δ ε ν κ ρ₀ n m l i * hKernel L (ξ - 2 * δ) δ (κ i) :=
    (div_eq_iff hne_d_k_s).mp hpos
  have hr : solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i =
      solitonY L ξ₀ δ ε ν κ ρ₀ n m l i * hKernel L ξ (-δ) (κ i) :=
    (div_eq_iff hne_nd_k).mp rfl
  change hKernel L (ξ - 2 * δ) α δ *
        (solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i / hKernel L (ξ - 2 * δ) α (κ i)) =
      hKernel L ξ (-δ) (-δ) * solitonY L ξ₀ δ ε ν κ ρ₀ n m l i -
        hKernel L ξ α (-δ) *
          (solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ α (κ i))
  change hKernel L (ξ - 2 * δ) δ (κ i) /
        (hKernel L (ξ - 2 * δ) α (κ i) * hKernel L ξ (-δ) (κ i)) =
      (1 / hKernel L (ξ - 2 * δ) δ α) *
        (hKernel L ξ α (-δ) / hKernel L ξ α (κ i) -
          hKernel L ξ (-δ) (-δ) / hKernel L ξ (-δ) (κ i)) at hpf
  rw [hrel, hr, hKernel_comm_right L (ξ - 2 * δ) α δ]
  field_simp [hne_a_k_s, hne_a_k, hne_nd_k, hne_da_s] at hpf ⊢
  linear_combination -(solitonY L ξ₀ δ ε ν κ ρ₀ n m l i) * hpf

private lemma solitonShiftN_kernel_step {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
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
    let y := solitonY L ξ₀ δ ε ν κ ρ₀ n m l
    let h0 := hKernel L ξ (-δ) (-δ)
    let μ : ℂ := 1 - h0 * (y ⬝ᵥ K.mulVec y)
    h0 ≠ 0 ∧ μ ≠ 0 ∧ Kᵀ = K ∧ K'ᵀ = K' ∧
    (∀ B : Matrix (Fin N) (Fin N) ℂ, Bᵀ = B → ∀ u v, u ⬝ᵥ B.mulVec v = v ⬝ᵥ B.mulVec u) ∧
    (∀ v : Fin N → ℂ, μ * (y ⬝ᵥ K'.mulVec v) = y ⬝ᵥ K.mulVec v) ∧
    (∀ u : Fin N → ℂ, μ * (u ⬝ᵥ K'.mulVec y) = u ⬝ᵥ K.mulVec y) ∧
    (∀ u v : Fin N → ℂ,
      μ * (u ⬝ᵥ K'.mulVec v) =
        μ * (u ⬝ᵥ K.mulVec v) + h0 * (u ⬝ᵥ K.mulVec y) * (y ⬝ᵥ K.mulVec v)) := by
  intro ξ M M' K K' y h0 μ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hh_ndnd : h0 ≠ 0 := by
    dsimp only [h0]
    rw [hKernel_eq_lamePhi_div L hξ hnδ
      (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
      (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring])]
    exact div_ne_zero (mul_ne_zero
      (lamePhi_ne_zero L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring]))
      (lamePhi_ne_zero L hnδ hnδ (by
        rw [show -δ + -δ = -(2 * δ) by ring, L.lattice.neg_mem_iff]; exact h2δ)))
      (lamePhi_ne_zero L (by rwa [show ξ + -δ = ξ - δ by ring]) hnδ
        (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring]))
  have hK_symm : Kᵀ = K :=
    inv_one_add_mul_symm A M hA (solitonCauchyMatrix_transpose L ξ₀ δ ε ν κ ρ₀ n m l) hdet
  have hK'_symm : K'ᵀ = K' :=
    inv_one_add_mul_symm A M' hA (solitonCauchyMatrix_transpose L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)
      hdet_shift
  have hMsub := solitonCauchyMatrix_shiftN_sub_y L ξ₀ δ ε ν κ ρ₀ n m l
    hδ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ h2δ
  dsimp only at hMsub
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
  have hbil_symm : ∀ B : Matrix (Fin N) (Fin N) ℂ, Bᵀ = B →
      ∀ u v, u ⬝ᵥ B.mulVec v = v ⬝ᵥ B.mulVec u := fun B hB u v ↦ by
    dsimp [dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : B i j = B j i := by
      have := congrFun (congrFun hB j) i
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  have hbil_step : ∀ u v : Fin N → ℂ,
      u ⬝ᵥ K'.mulVec v - u ⬝ᵥ K.mulVec v = h0 * (u ⬝ᵥ K'.mulVec y) * (y ⬝ᵥ K.mulVec v) := by
    intro u v
    calc u ⬝ᵥ K'.mulVec v - u ⬝ᵥ K.mulVec v
        = ∑ i : Fin N, ∑ j : Fin N, u i * (K' i j - K i j) * v j := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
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
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = (∑ i : Fin N, u i * K'.mulVec y i) * (h0 * ∑ j : Fin N, K.mulVec y j * v j) := by
            rw [Finset.sum_mul]
      _ = h0 * (∑ i : Fin N, u i * K'.mulVec y i) * (∑ j : Fin N, K.mulVec y j * v j) := by ring
      _ = h0 * (u ⬝ᵥ K'.mulVec y) * (y ⬝ᵥ K.mulVec v) := by
            have h2 : ∑ j : Fin N, K.mulVec y j * v j = y ⬝ᵥ K.mulVec v := by
              rw [hbil_symm K hK_symm]; dsimp [dotProduct]
              refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
            rw [h2]; rfl
  have htau_S : solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) (-δ) n m l = y ⬝ᵥ K.mulVec y := by
    dsimp [solitonS, dotProduct, Matrix.mulVec, y, solitonY]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hτ1 : solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l ≠ 0 := hdet_shift.ne_zero
  have hτ_shift := solitonTau_shiftN L ξ₀ δ ε ν κ ρ₀ A n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hdet
  dsimp only at hτ_shift
  have hμ_eq : solitonTau L ξ₀ δ ε ν κ ρ₀ A (n + 1) m l =
      μ * solitonTau L ξ₀ δ ε ν κ ρ₀ A n m l := by rw [hτ_shift, htau_S]
  have hμ_ne : μ ≠ 0 := by
    intro h0_eq; rw [h0_eq, zero_mul] at hμ_eq; exact hτ1 hμ_eq
  have hbil_y_left : ∀ v : Fin N → ℂ, μ * (y ⬝ᵥ K'.mulVec v) = y ⬝ᵥ K.mulVec v := fun v ↦ by
    have hs := hbil_step y v
    have hy : μ * (y ⬝ᵥ K'.mulVec y) = y ⬝ᵥ K.mulVec y := by
      have hs0 := hbil_step y y; linear_combination hs0
    linear_combination μ * hs + h0 * (y ⬝ᵥ K.mulVec v) * hy
  have hbil_y_right : ∀ u : Fin N → ℂ, μ * (u ⬝ᵥ K'.mulVec y) = u ⬝ᵥ K.mulVec y := fun u ↦ by
    rw [hbil_symm K' hK'_symm u y, hbil_symm K hK_symm u y]; exact hbil_y_left u
  have hbil_main : ∀ u v : Fin N → ℂ,
      μ * (u ⬝ᵥ K'.mulVec v) =
        μ * (u ⬝ᵥ K.mulVec v) + h0 * (u ⬝ᵥ K.mulVec y) * (y ⬝ᵥ K.mulVec v) := fun u v ↦ by
    have hs := hbil_step u v; have hu := hbil_y_right u
    linear_combination μ * hs + h0 * (y ⬝ᵥ K.mulVec v) * hu
  exact ⟨hh_ndnd, hμ_ne, hK_symm, hK'_symm, hbil_symm, hbil_y_left, hbil_y_right, hbil_main⟩

/-- Forward $n$-shift bilinear relation for $s_{\alpha, \beta}$ (`\eqref{eq:S-dyna-abp}`)
for the elliptic $N$-soliton solution for arbitrary $N \in \mathbb{N}$. -/
theorem solitonS_shiftN {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν α β : ℂ)
    (κ ρ₀ : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : Aᵀ = A) (n m l : ℤ)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hα : α ∉ L.lattice) (hβ : β ∉ L.lattice)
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
    (hdet_shift : IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l).det) :
    let ξ := ckpParam ξ₀ δ ε ν n m l
    (hKernel L ξ α (-δ) * hKernel L ξ (-δ) β * solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l -
        hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) δ β *
          solitonS L ξ₀ δ ε ν κ ρ₀ A α β (n + 1) m l) / hKernel L ξ (-δ) (-δ) +
      (1 - hKernel L (ξ - 2 * δ) α δ * solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l) *
        (1 - hKernel L ξ (-δ) β * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) β n m l) = 1 := by
  intro ξ
  have hstep := solitonShiftN_kernel_step L ξ₀ δ ε ν κ ρ₀ A hA n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hdet hdet_shift
  dsimp only at hstep
  rcases hstep with ⟨hh_ndnd, hμ_ne, hK_symm, hK'_symm, hbil_symm, hbil_y_left, hbil_y_right,
    hbil_main⟩
  set K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  set K' := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)⁻¹ * A
  set y := solitonY L ξ₀ δ ε ν κ ρ₀ n m l
  set h0 := hKernel L ξ (-δ) (-δ)
  set μ : ℂ := 1 - h0 * (y ⬝ᵥ K.mulVec y)
  let bil : Matrix (Fin N) (Fin N) ℂ → (Fin N → ℂ) → (Fin N → ℂ) → ℂ :=
    fun B u v ↦ u ⬝ᵥ B.mulVec v
  have hbil_sub_right : ∀ B u v₁ v₂, bil B u (v₁ - v₂) = bil B u v₁ - bil B u v₂ := by
    intro B u v₁ v₂; simp [bil, Matrix.mulVec_sub, dotProduct_sub]
  have hbil_smul_left : ∀ B (c : ℂ) u v, bil B (c • u) v = c * bil B u v := by
    intro B c u v; simp [bil, smul_dotProduct]
  have hbil_smul_right : ∀ B (c : ℂ) u v, bil B u (c • v) = c * bil B u v := by
    intro B c u v; simp [bil, Matrix.mulVec_smul, dotProduct_smul]
  let e : ℂ → Fin N → ℂ := fun γ i ↦
    solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ γ (κ i)
  let e' : ℂ → Fin N → ℂ := fun γ i ↦
    solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i / hKernel L (ξ - 2 * δ) γ (κ i)
  have he'_neg_delta : e' δ = -y := by
    ext i
    exact solitonVecR_shiftN_div_hKernel_pos L ξ₀ δ ε ν κ ρ₀ n m l
      hδ hξ hξδ hξ2δ hκ hκδ hκnδ hξκ hξδκ hξ2δκ i
  have he'_α : ∀ (γ : ℂ) (hγ : γ ∉ L.lattice)
      (hξδγ : ξ - δ + γ ∉ L.lattice) (hξ2δγ : ξ - 2 * δ + γ ∉ L.lattice)
      (hξγ : ξ + γ ∉ L.lattice) (hγδ : γ + δ ∉ L.lattice) (hγnδ : γ - δ ∉ L.lattice)
      (hκγ : ∀ i : Fin N, κ i + γ ∉ L.lattice)
      (hξγκ : ∀ i : Fin N, ξ + γ + κ i ∉ L.lattice)
      (hξ2δγκ : ∀ i : Fin N, ξ - 2 * δ + γ + κ i ∉ L.lattice),
      hKernel L (ξ - 2 * δ) γ δ • e' γ = h0 • y - hKernel L ξ γ (-δ) • e γ := by
    intro γ hγ hξδγ hξ2δγ hξγ hγδ hγnδ hκγ hξγκ hξ2δγκ
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    exact solitonVecR_shiftN_div_hKernel_gen L ξ₀ δ ε ν γ κ ρ₀ n m l
      hδ h2δ hγ hξ hξδ hξ2δ hξδγ hξ2δγ hξγ hκ hκδ hκnδ hξκ hξδκ hξ2δκ hξγκ hξ2δγκ
      hγδ hγnδ hκγ i
  have hS_bil : ∀ γ₁ γ₂ : ℂ,
      solitonS L ξ₀ δ ε ν κ ρ₀ A γ₁ γ₂ n m l = bil K (e γ₁) (e γ₂) := fun γ₁ γ₂ ↦ by
    dsimp [solitonS, bil, dotProduct, Matrix.mulVec, e]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hS'_bil : ∀ γ₁ γ₂ : ℂ,
      solitonS L ξ₀ δ ε ν κ ρ₀ A γ₁ γ₂ (n + 1) m l = bil K' (e' γ₁) (e' γ₂) := fun γ₁ γ₂ ↦ by
    dsimp [solitonS, bil, dotProduct, Matrix.mulVec, e']
    simp only [ckpParam_shiftN]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hα_vec := he'_α α hα hξδα hξ2δα hξα hαδ hαnδ hκα hξακ hξ2δακ
  have hβ_vec := he'_α β hβ hξδβ hξ2δβ hξβ hβδ hβnδ hκβ hξβκ hξ2δβκ
  have hS_ab : solitonS L ξ₀ δ ε ν κ ρ₀ A α β n m l = bil K (e α) (e β) := hS_bil α β
  have hS_ndb : solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) β n m l = bil K y (e β) := hS_bil (-δ) β
  have hS'_ab : solitonS L ξ₀ δ ε ν κ ρ₀ A α β (n + 1) m l = bil K' (e' α) (e' β) :=
    hS'_bil α β
  have hS'_ad : solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l = bil K' (e' α) (-y) := by
    rw [hS'_bil, he'_neg_delta]
  have h1 : hKernel L (ξ - 2 * δ) α δ * solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l =
      -h0 * bil K' y y + hKernel L ξ α (-δ) * bil K' (e α) y := by
    rw [hS'_ad]
    change hKernel L (ξ - 2 * δ) α δ * ((e' α) ⬝ᵥ K'.mulVec (-y)) = _
    rw [hbil_symm K' hK'_symm (e' α) (-y)]
    have hns : bil K' (-y) (e' α) = -bil K' y (e' α) := by
      have : (-y : Fin N → ℂ) = (-1 : ℂ) • y := by ext i; simp
      rw [this, hbil_smul_left, neg_one_mul]
    change hKernel L (ξ - 2 * δ) α δ * bil K' (-y) (e' α) = _
    rw [hns]
    calc hKernel L (ξ - 2 * δ) α δ * -bil K' y (e' α)
        = -(bil K' y (hKernel L (ξ - 2 * δ) α δ • e' α)) := by rw [hbil_smul_right]; ring
      _ = -(bil K' y (h0 • y - hKernel L ξ α (-δ) • e α)) := by rw [hα_vec]
      _ = -(h0 * bil K' y y - hKernel L ξ α (-δ) * bil K' y (e α)) := by
            rw [hbil_sub_right, hbil_smul_right, hbil_smul_right]
      _ = -h0 * bil K' y y + hKernel L ξ α (-δ) * bil K' (e α) y := by
            change -(_ - hKernel L ξ α (-δ) * (y ⬝ᵥ K'.mulVec (e α))) =
              -h0 * bil K' y y + hKernel L ξ α (-δ) * ((e α) ⬝ᵥ K'.mulVec y)
            rw [hbil_symm K' hK'_symm y (e α)]; ring
  have h1_μ : μ * (1 - hKernel L (ξ - 2 * δ) α δ *
      solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l) =
      1 - hKernel L ξ α (-δ) * bil K (e α) y := by
    rw [h1]
    have hyy : μ * bil K' y y = bil K y y := hbil_y_left y
    have hea : μ * bil K' (e α) y = bil K (e α) y := hbil_y_right (e α)
    linear_combination h0 * hyy - hKernel L ξ α (-δ) * hea
  have h2_μ : μ * (hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) δ β *
      solitonS L ξ₀ δ ε ν κ ρ₀ A α β (n + 1) m l) =
      h0 ^ 2 * μ * bil K y y + h0 ^ 3 * bil K y y ^ 2 -
        h0 * hKernel L ξ β (-δ) * μ * bil K (e β) y -
        h0 ^ 2 * hKernel L ξ β (-δ) * bil K y y * bil K (e β) y -
        h0 * hKernel L ξ α (-δ) * μ * bil K (e α) y -
        h0 ^ 2 * hKernel L ξ α (-δ) * bil K (e α) y * bil K y y +
        hKernel L ξ α (-δ) * hKernel L ξ β (-δ) * μ * bil K (e α) (e β) +
        h0 * hKernel L ξ α (-δ) * hKernel L ξ β (-δ) * bil K (e α) y * bil K (e β) y := by
    rw [hS'_ab, hKernel_comm_right L (ξ - 2 * δ) δ β]
    have hmul : hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) β δ * bil K' (e' α) (e' β) =
        bil K' (hKernel L (ξ - 2 * δ) α δ • e' α) (hKernel L (ξ - 2 * δ) β δ • e' β) := by
      rw [hbil_smul_left, hbil_smul_right]; ring
    have hsub_left : ∀ B u₁ u₂ v, bil B (u₁ - u₂) v = bil B u₁ v - bil B u₂ v := by
      intro B u₁ u₂ v; simp [bil, sub_dotProduct]
    rw [hmul, hα_vec, hβ_vec]
    simp only [hsub_left, hbil_sub_right, hbil_smul_left, hbil_smul_right]
    have hm1 := hbil_main y y
    have hm2 := hbil_main y (e β)
    have hm3 := hbil_main (e α) y
    have hm4 := hbil_main (e α) (e β)
    rw [hbil_symm K hK_symm y (e β)] at hm2 hm4
    linear_combination h0 ^ 2 * hm1 - h0 * hKernel L ξ β (-δ) * hm2 -
      h0 * hKernel L ξ α (-δ) * hm3 + hKernel L ξ α (-δ) * hKernel L ξ β (-δ) * hm4
  rw [hS_ab, hS_ndb, hKernel_comm_right L ξ (-δ) β]
  have hy_swap : bil K y (e β) = bil K (e β) y := hbil_symm K hK_symm y (e β)
  rw [hy_swap]
  apply mul_left_cancel₀ (mul_ne_zero hμ_ne hh_ndnd)
  rw [mul_one, mul_add]
  have hdiv1 : μ * h0 * ((hKernel L ξ α (-δ) * hKernel L ξ β (-δ) * bil K (e α) (e β) -
        hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) δ β *
          solitonS L ξ₀ δ ε ν κ ρ₀ A α β (n + 1) m l) / h0) =
      μ * (hKernel L ξ α (-δ) * hKernel L ξ β (-δ) * bil K (e α) (e β)) -
        μ * (hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) δ β *
          solitonS L ξ₀ δ ε ν κ ρ₀ A α β (n + 1) m l) := by
    field_simp [hh_ndnd]
  have hmul2 : μ * h0 * ((1 - hKernel L (ξ - 2 * δ) α δ *
        solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l) *
      (1 - hKernel L ξ β (-δ) * bil K (e β) y)) =
      h0 * (μ * (1 - hKernel L (ξ - 2 * δ) α δ *
        solitonS L ξ₀ δ ε ν κ ρ₀ A α δ (n + 1) m l)) *
      (1 - hKernel L ξ β (-δ) * bil K (e β) y) := by ring
  rw [hdiv1, hmul2, h1_μ, h2_μ]
  dsimp only [μ]
  ring

/-- Forward $n$-shift bilinear relation `\eqref{eq:S-dyn-bp}` at $\alpha = \delta$ for the
elliptic $N$-soliton solution (avoids the $\delta - \delta \notin \Lambda_L$ hypothesis). -/
theorem solitonS_shiftN_delta {N : ℕ} (L : PeriodPair) (ξ₀ δ ε ν β : ℂ)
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
    hKernel L (ξ - 2 * δ) δ β * solitonS L ξ₀ δ ε ν κ ρ₀ A δ β (n + 1) m l +
      (1 - hKernel L (ξ - 2 * δ) δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l) *
        (1 - hKernel L ξ (-δ) β * solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) β n m l) = 1 := by
  intro ξ
  have hstep := solitonShiftN_kernel_step L ξ₀ δ ε ν κ ρ₀ A hA n m l
    hδ h2δ hξ hξδ hξ2δ hκ hκδ hκnδ hκκ hξκ hξδκ hdet hdet_shift
  dsimp only at hstep
  rcases hstep with ⟨_, hμ_ne, _, _, _, hbil_y_left, _, _⟩
  set K := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n m l)⁻¹ * A
  set K' := (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ (n + 1) m l)⁻¹ * A
  set y := solitonY L ξ₀ δ ε ν κ ρ₀ n m l
  set h0 := hKernel L ξ (-δ) (-δ)
  set μ : ℂ := 1 - h0 * (y ⬝ᵥ K.mulVec y)
  let bil : Matrix (Fin N) (Fin N) ℂ → (Fin N → ℂ) → (Fin N → ℂ) → ℂ :=
    fun B u v ↦ u ⬝ᵥ B.mulVec v
  have hbil_sub_right : ∀ B u v₁ v₂, bil B u (v₁ - v₂) = bil B u v₁ - bil B u v₂ := by
    intro B u v₁ v₂; simp [bil, Matrix.mulVec_sub, dotProduct_sub]
  have hbil_smul_left : ∀ B (c : ℂ) u v, bil B (c • u) v = c * bil B u v := by
    intro B c u v; simp [bil, smul_dotProduct]
  have hbil_smul_right : ∀ B (c : ℂ) u v, bil B u (c • v) = c * bil B u v := by
    intro B c u v; simp [bil, Matrix.mulVec_smul, dotProduct_smul]
  let e : ℂ → Fin N → ℂ := fun γ i ↦
    solitonVecR L ξ₀ δ ε ν κ ρ₀ n m l i / hKernel L ξ γ (κ i)
  let e' : ℂ → Fin N → ℂ := fun γ i ↦
    solitonVecR L ξ₀ δ ε ν κ ρ₀ (n + 1) m l i / hKernel L (ξ - 2 * δ) γ (κ i)
  have he'_neg_delta : e' δ = -y := by
    ext i
    exact solitonVecR_shiftN_div_hKernel_pos L ξ₀ δ ε ν κ ρ₀ n m l
      hδ hξ hξδ hξ2δ hκ hκδ hκnδ hξκ hξδκ hξ2δκ i
  have hβ_vec : hKernel L (ξ - 2 * δ) β δ • e' β = h0 • y - hKernel L ξ β (-δ) • e β := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    exact solitonVecR_shiftN_div_hKernel_gen L ξ₀ δ ε ν β κ ρ₀ n m l
      hδ h2δ hβ hξ hξδ hξ2δ hξδβ hξ2δβ hξβ hκ hκδ hκnδ hξκ hξδκ hξ2δκ hξβκ hξ2δβκ
      hβδ hβnδ hκβ i
  have hS_bil : ∀ γ₁ γ₂ : ℂ,
      solitonS L ξ₀ δ ε ν κ ρ₀ A γ₁ γ₂ n m l = bil K (e γ₁) (e γ₂) := fun γ₁ γ₂ ↦ by
    dsimp [solitonS, bil, dotProduct, Matrix.mulVec, e]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hS'_bil : ∀ γ₁ γ₂ : ℂ,
      solitonS L ξ₀ δ ε ν κ ρ₀ A γ₁ γ₂ (n + 1) m l = bil K' (e' γ₁) (e' γ₂) := fun γ₁ γ₂ ↦ by
    dsimp [solitonS, bil, dotProduct, Matrix.mulVec, e']
    simp only [ckpParam_shiftN]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hS_ndb : solitonS L ξ₀ δ ε ν κ ρ₀ A (-δ) β n m l = bil K y (e β) := hS_bil (-δ) β
  have hS'_db : solitonS L ξ₀ δ ε ν κ ρ₀ A δ β (n + 1) m l = bil K' (-y) (e' β) := by
    rw [hS'_bil, he'_neg_delta]
  have hS'_dd : solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l = bil K' (-y) (-y) := by
    rw [hS'_bil, he'_neg_delta]
  have hns_left : ∀ v, bil K' (-y) v = -bil K' y v := fun v ↦ by
    have : (-y : Fin N → ℂ) = (-1 : ℂ) • y := by ext i; simp
    rw [this, hbil_smul_left, neg_one_mul]
  have hns_right : ∀ u, bil K' u (-y) = -bil K' u y := fun u ↦ by
    have : (-y : Fin N → ℂ) = (-1 : ℂ) • y := by ext i; simp
    rw [this, hbil_smul_right, neg_one_mul]
  have h1 : hKernel L (ξ - 2 * δ) δ δ * solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l =
      -(h0 * bil K' y y) := by
    rw [hS'_dd, hns_left, hns_right, neg_neg, hKernel_shift_neg_symm]
    dsimp only [h0]; ring
  have h1_μ : μ * (1 - hKernel L (ξ - 2 * δ) δ δ *
      solitonS L ξ₀ δ ε ν κ ρ₀ A δ δ (n + 1) m l) = 1 := by
    rw [h1]
    have hyy : μ * bil K' y y = bil K y y := hbil_y_left y
    linear_combination h0 * hyy
  have h2 : hKernel L (ξ - 2 * δ) δ β * solitonS L ξ₀ δ ε ν κ ρ₀ A δ β (n + 1) m l =
      -(h0 * bil K' y y) + hKernel L ξ (-δ) β * bil K' y (e β) := by
    rw [hS'_db, hns_left, hKernel_comm_right L (ξ - 2 * δ) δ β,
      hKernel_comm_right L ξ (-δ) β]
    calc hKernel L (ξ - 2 * δ) β δ * -bil K' y (e' β)
        = -(bil K' y (hKernel L (ξ - 2 * δ) β δ • e' β)) := by rw [hbil_smul_right]; ring
      _ = -(bil K' y (h0 • y - hKernel L ξ β (-δ) • e β)) := by rw [hβ_vec]
      _ = -(h0 * bil K' y y - hKernel L ξ β (-δ) * bil K' y (e β)) := by
            rw [hbil_sub_right, hbil_smul_right, hbil_smul_right]
      _ = -(h0 * bil K' y y) + hKernel L ξ β (-δ) * bil K' y (e β) := by ring
  have h2_μ : μ * (hKernel L (ξ - 2 * δ) δ β * solitonS L ξ₀ δ ε ν κ ρ₀ A δ β (n + 1) m l) =
      -(1 - μ) + hKernel L ξ (-δ) β * bil K y (e β) := by
    rw [h2]
    have hyy : μ * bil K' y y = bil K y y := hbil_y_left y
    have hyb : μ * bil K' y (e β) = bil K y (e β) := hbil_y_left (e β)
    dsimp only [μ]
    linear_combination -(h0 * hyy) + hKernel L ξ (-δ) β * hyb
  rw [hS_ndb]
  apply mul_left_cancel₀ hμ_ne
  linear_combination h2_μ + (1 - hKernel L ξ (-δ) β * bil K y (e β)) * h1_μ

end Papers.arxiv_2511_18300
