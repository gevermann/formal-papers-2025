module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Dick den Hertog,
   Thodoris Koukouvinos, "A novel exact approach to polynomial optimization", arXiv:2507.02120,
   https://arxiv.org/abs/2507.02120v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02120.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exact RPT–SDP Reformulation for Degree-4 Polynomials

This module formalizes Section 3.2 of Dimitris Bertsimas, Dick den Hertog, and Thodoris
Koukouvinos, *"A novel exact approach to polynomial optimization"* (`arXiv:2507.02120`),
building on the conic duality infrastructure in `Papers.«arxiv-2507.02120».Defs`:

1. **Degree-4 SLC parameter space and RPT relaxation**: `SlcParams4`, `SlcSpec4`,
   `slcConstraintEval4`, `IsValidSlc4`, `HasSlaterSlc4`, `theta4`, `rpt4Deg3Part`, `rptObj4`,
   and `IsValidRptPoint4`.
2. **Dual SDP system and strong conic duality**: `DualY4`, `DualR4`, `IsDualInnerFeasible4`,
   `IsDualFeasible4`, `innerSup4`, `sdpDualInf4`, and `inner_max_eq_sdp_dual_degree4`.
3. **Minimax-to-SDP reformulation (Theorem 5)**: `reformulation_degree4`
   (`\label{thm:reformulation_degree4}`), establishing equivalence between optimal solutions of
   the minimax problem `\eqref{eq:minmaxproblem_degree4}` over $\overline{\mathcal{X}}$ and
   optimal solutions of the joint semidefinite program `(12a)–(12o)`.

## Main declarations

- `Papers.«arxiv-2507.02120».SlcParams4`, `Papers.«arxiv-2507.02120».SlcSpec4`,
  `Papers.«arxiv-2507.02120».slcConstraintEval4`, `Papers.«arxiv-2507.02120».IsValidSlc4`,
  `Papers.«arxiv-2507.02120».HasSlaterSlc4`.
- `Papers.«arxiv-2507.02120».theta4`, `Papers.«arxiv-2507.02120».rpt4Deg3Part`,
  `Papers.«arxiv-2507.02120».rptObj4`, `Papers.«arxiv-2507.02120».IsValidRptPoint4`.
- `Papers.«arxiv-2507.02120».DualY4`, `Papers.«arxiv-2507.02120».DualR4`,
  `Papers.«arxiv-2507.02120».IsDualInnerFeasible4`,
  `Papers.«arxiv-2507.02120».IsDualFeasible4`, `Papers.«arxiv-2507.02120».innerSup4`,
  `Papers.«arxiv-2507.02120».sdpDualInf4`.
- `Papers.«arxiv-2507.02120».inner_max_eq_sdp_dual_degree4`,
  `Papers.«arxiv-2507.02120».reformulation_degree4`.

## Source correspondence

- `RPT_paper1.tex`, Section 3.2
  (`\label{thm:reformulation_degree4}`, lines 415–518).

## Formalization notes

In `RPT_paper1.tex` Section 3.2:
- Lines 425–427 write $\sum_{i,j=1}^n$ across all terms in $\mathcal{V}$, omit $s^{ij}$ after
  $\xi_l^{ij}$ (included in the explanatory prose on line 435), and `(12g)–(12l)` omit the
  overbars on $\overline{\boldsymbol{c}}_l^{ij}, \overline{\boldsymbol{d}}_l^{ij},
  \overline{\mu}_l^{ij}, \overline{\nu}_l^{ij}$; `SlcSpec4` and `slcConstraintEval4` match
  `(12a)–(12o)` and `\eqref{eq:poly4_decomp_gen}` with $i \le j$ on
  $\boldsymbol{P}^{ij}, \boldsymbol{T}^{ij}$ terms and $i, j$ on $\boldsymbol{Q}^{ij}$ terms.
- Line 448 writes $(1-x_i-x_j+u_{ij})g^{ij}$ in the display of $g_4$, whereas line 502 in the
  proof uses $(1-x_i-x_j+u_{ij})s^{ij}$; `rptObj4` formalizes the corrected term with
  `Z.sij i j`.
- Line 485 repeats `\label{eq:best_slc_degree4_l}` on `(12o)`.
-/

public section

namespace Papers.arxiv_2507_02120

open Matrix

/-! ### Exact RPT–SDP reformulation for degree-4 polynomials (Theorem 5) -/

/-- Coefficient tuple $\boldsymbol{Z} \in \mathcal{V}$ parametrizing degree-4 SLC decompositions
(`RPT_paper1.tex`, Section 3.2). -/
structure SlcParams4 (n : ℕ) where
  /-- Quadratic Hessian matrices $\boldsymbol{P}^{ij} \in \mathbb{S}^n$ ($i \le j$). -/
  Pij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Quadratic Hessian matrices $\boldsymbol{Q}^{ij} \in \mathbb{S}^n$. -/
  Qij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Quadratic Hessian matrices $\boldsymbol{T}^{ij} \in \mathbb{S}^n$ ($i \le j$). -/
  Tij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Quadratic Hessian matrices $\boldsymbol{P}^i \in \mathbb{S}^n$. -/
  Pi : Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Quadratic Hessian matrices $\boldsymbol{Q}^i \in \mathbb{S}^n$. -/
  Qi : Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Quadratic Hessian matrix $\boldsymbol{P}' \in \mathbb{S}^n$ in $\beta_2$. -/
  P' : Matrix (Fin n) (Fin n) ℝ
  /-- Linear coefficient vectors $\boldsymbol{r}^{ij} \in \mathbb{R}^n$. -/
  rij : Fin n → Fin n → Fin n → ℝ
  /-- Linear coefficient vectors $\boldsymbol{f}^{ij} \in \mathbb{R}^n$. -/
  fij : Fin n → Fin n → Fin n → ℝ
  /-- Linear coefficient vectors $\boldsymbol{h}^{ij} \in \mathbb{R}^n$. -/
  hij : Fin n → Fin n → Fin n → ℝ
  /-- Linear coefficient vectors $\boldsymbol{r}^i \in \mathbb{R}^n$. -/
  ri : Fin n → Fin n → ℝ
  /-- Linear coefficient vectors $\boldsymbol{f}^i \in \mathbb{R}^n$. -/
  fi : Fin n → Fin n → ℝ
  /-- Linear coefficient vector $\boldsymbol{r}' \in \mathbb{R}^n$ in $\beta_2$. -/
  r' : Fin n → ℝ
  /-- Constant terms $w^{ij} \in \mathbb{R}$. -/
  wij : Fin n → Fin n → ℝ
  /-- Constant terms $g^{ij} \in \mathbb{R}$. -/
  gij : Fin n → Fin n → ℝ
  /-- Constant terms $s^{ij} \in \mathbb{R}$. -/
  sij : Fin n → Fin n → ℝ
  /-- Constant terms $w^i \in \mathbb{R}$. -/
  wi : Fin n → ℝ
  /-- Constant terms $g^i \in \mathbb{R}$. -/
  gi : Fin n → ℝ
  /-- Constant term $w' \in \mathbb{R}$ in $\beta_2$. -/
  w' : ℝ

/-- Linear coefficient-matching specification for valid degree-4 SLC decompositions $\mathcal{V}$
(`RPT_paper1.tex`, lines 425–435). -/
structure SlcSpec4 (n m : ℕ) where
  /-- Matrix coefficients $\overline{\boldsymbol{A}}^{ij}_l \in \mathbb{S}^n$ pairing with
  $\boldsymbol{P}^{ij}$. -/
  Abar : Fin m → Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Matrix coefficients $\overline{\boldsymbol{B}}^{ij}_l \in \mathbb{S}^n$ pairing with
  $\boldsymbol{Q}^{ij}$. -/
  Bbar : Fin m → Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Matrix coefficients $\boldsymbol{C}^{ij}_l \in \mathbb{S}^n$ pairing with
  $\boldsymbol{T}^{ij}$. -/
  C : Fin m → Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Matrix coefficients $\boldsymbol{A}^i_l \in \mathbb{S}^n$ pairing with
  $\boldsymbol{P}^i$. -/
  A : Fin m → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Matrix coefficients $\boldsymbol{B}^i_l \in \mathbb{S}^n$ pairing with
  $\boldsymbol{Q}^i$. -/
  B : Fin m → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Matrix coefficients $\boldsymbol{\Xi}_l \in \mathbb{S}^n$ pairing with
  $\boldsymbol{P}'$. -/
  Xi : Fin m → Matrix (Fin n) (Fin n) ℝ
  /-- Vector coefficients $\boldsymbol{c}^{4,ij}_l \in \mathbb{R}^n$ pairing with
  $\boldsymbol{r}^{ij}$. -/
  c4 : Fin m → Fin n → Fin n → Fin n → ℝ
  /-- Vector coefficients $\boldsymbol{d}^{4,ij}_l \in \mathbb{R}^n$ pairing with
  $\boldsymbol{f}^{ij}$. -/
  d4 : Fin m → Fin n → Fin n → Fin n → ℝ
  /-- Vector coefficients $\boldsymbol{e}^{4,ij}_l \in \mathbb{R}^n$ pairing with
  $\boldsymbol{h}^{ij}$. -/
  e4 : Fin m → Fin n → Fin n → Fin n → ℝ
  /-- Vector coefficients $\boldsymbol{c}^{3,i}_l \in \mathbb{R}^n$ pairing with
  $\boldsymbol{r}^i$. -/
  c3 : Fin m → Fin n → Fin n → ℝ
  /-- Vector coefficients $\boldsymbol{d}^{3,i}_l \in \mathbb{R}^n$ pairing with
  $\boldsymbol{f}^i$. -/
  d3 : Fin m → Fin n → Fin n → ℝ
  /-- Vector coefficients $\boldsymbol{\omega}_l \in \mathbb{R}^n$ pairing with
  $\boldsymbol{r}'$. -/
  omega : Fin m → Fin n → ℝ
  /-- Scalar coefficients $\mu^{4,ij}_l \in \mathbb{R}$ pairing with $w^{ij}$. -/
  mu4 : Fin m → Fin n → Fin n → ℝ
  /-- Scalar coefficients $\nu^{4,ij}_l \in \mathbb{R}$ pairing with $g^{ij}$. -/
  nu4 : Fin m → Fin n → Fin n → ℝ
  /-- Scalar coefficients $\xi^{4,ij}_l \in \mathbb{R}$ pairing with $s^{ij}$. -/
  xi4 : Fin m → Fin n → Fin n → ℝ
  /-- Scalar coefficients $\mu^{3,i}_l \in \mathbb{R}$ pairing with $w^i$. -/
  mu3 : Fin m → Fin n → ℝ
  /-- Scalar coefficients $\nu^{3,i}_l \in \mathbb{R}$ pairing with $g^i$. -/
  nu3 : Fin m → Fin n → ℝ
  /-- Scalar coefficients $\gamma_l \in \mathbb{R}$ pairing with $w'$. -/
  gamma : Fin m → ℝ
  /-- Right-hand side vector $\boldsymbol{q} \in \mathbb{R}^m$ of matched polynomial
  coefficients. -/
  q : Fin m → ℝ
  /-- Symmetry of all matrix-valued constraint coefficients. -/
  symm : ∀ l : Fin m, (∀ i j, i ≤ j → (Abar l i j).IsSymm) ∧ (∀ i j, (Bbar l i j).IsSymm) ∧
    (∀ i j, i ≤ j → (C l i j).IsSymm) ∧ (∀ i, (A l i).IsSymm) ∧
    (∀ i, (B l i).IsSymm) ∧ (Xi l).IsSymm

/-- Left-hand side of the $l$-th linear coefficient-matching equation in $\mathcal{V}$. -/
@[expose] def slcConstraintEval4 {n m : ℕ} (spec : SlcSpec4 n m) (l : Fin m)
    (Z : SlcParams4 n) : ℝ :=
  (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
    ((spec.Abar l i j * Z.Pij i j).trace + (spec.C l i j * Z.Tij i j).trace +
      dotProduct (spec.c4 l i j) (Z.rij i j) + dotProduct (spec.e4 l i j) (Z.hij i j) +
      spec.mu4 l i j * Z.wij i j + spec.xi4 l i j * Z.sij i j)) + (∑ i : Fin n, ∑ j : Fin n,
    ((spec.Bbar l i j * Z.Qij i j).trace + dotProduct (spec.d4 l i j) (Z.fij i j) +
      spec.nu4 l i j * Z.gij i j)) + (∑ i : Fin n,
    ((spec.A l i * Z.Pi i).trace + (spec.B l i * Z.Qi i).trace +
      dotProduct (spec.c3 l i) (Z.ri i) + dotProduct (spec.d3 l i) (Z.fi i) +
      spec.mu3 l i * Z.wi i + spec.nu3 l i * Z.gi i)) +
  ((spec.Xi l * Z.P').trace + dotProduct (spec.omega l) Z.r' + spec.gamma l * Z.w')

/-- Membership $\boldsymbol{Z} \in \mathcal{V}$: linear coefficient-matching equalities and PSD
convexity LMIs on all quadratic Hessian matrices. -/
@[expose] def IsValidSlc4 {n m : ℕ} (spec : SlcSpec4 n m) (Z : SlcParams4 n) : Prop :=
  (∀ i j, i ≤ j → (Z.Pij i j).PosSemidef) ∧ (∀ i j, (Z.Qij i j).PosSemidef) ∧
  (∀ i j, i ≤ j → (Z.Tij i j).PosSemidef) ∧ (∀ i, (Z.Pi i).PosSemidef) ∧
  (∀ i, (Z.Qi i).PosSemidef) ∧ Z.P'.PosSemidef ∧
  ∀ l : Fin m, slcConstraintEval4 spec l Z = spec.q l

/-- Strict primal Slater feasibility for $\mathcal{V}$. -/
@[expose] def HasSlaterSlc4 {n m : ℕ} (spec : SlcSpec4 n m) : Prop := ∃ Z₀ : SlcParams4 n,
    (∀ i j, i ≤ j → (Z₀.Pij i j).PosDef) ∧ (∀ i j, (Z₀.Qij i j).PosDef) ∧
    (∀ i j, i ≤ j → (Z₀.Tij i j).PosDef) ∧ (∀ i, (Z₀.Pi i).PosDef) ∧
    (∀ i, (Z₀.Qi i).PosDef) ∧ Z₀.P'.PosDef ∧ ∀ l : Fin m, slcConstraintEval4 spec l Z₀ = spec.q l

/-- Linearized residual vector $\boldsymbol{\theta}_{ij} = \boldsymbol{x} - \boldsymbol{U}_i -
\boldsymbol{U}_j + \boldsymbol{v}_{ij}$. -/
@[expose] def theta4 {n : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → Fin n → Fin n → ℝ) (i j : Fin n) : Fin n → ℝ := x - U i - U j + V i j

/-- Degree-3 part $g_3(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{Z})$ of the degree-4 RPT
objective (`RPT_paper1.tex`, line 263 and line 444). -/
@[expose] noncomputable def rpt4Deg3Part {n : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (Z : SlcParams4 n) : ℝ := (∑ i : Fin n,
    ((x i)⁻¹ * dotProduct (U i) (Z.Pi i *ᵥ U i) + dotProduct (Z.ri i) (U i) + Z.wi i * x i)) +
  (∑ i : Fin n, ((1 - x i)⁻¹ * dotProduct (x - U i) (Z.Qi i *ᵥ (x - U i)) +
      dotProduct (Z.fi i) (x - U i) + Z.gi i * (1 - x i))) +
  (dotProduct x (Z.P' *ᵥ x) + dotProduct Z.r' x + Z.w')

/-- Degree-4 RPT relaxation objective $g_4(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{V},
\boldsymbol{Z})$ (`RPT_paper1.tex`, lines 444–448 and 498–502). -/
@[expose] noncomputable def rptObj4 {n : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → Fin n → Fin n → ℝ) (Z : SlcParams4 n) : ℝ := rpt4Deg3Part x U Z +
  (∑ i : Fin n, ∑ j ∈ Finset.Ici i, ((U i j)⁻¹ * dotProduct (V i j) (Z.Pij i j *ᵥ V i j) +
      dotProduct (Z.rij i j) (V i j) + Z.wij i j * U i j)) + (∑ i : Fin n, ∑ j : Fin n,
    ((x i - U i j)⁻¹ * dotProduct (U i - V i j) (Z.Qij i j *ᵥ (U i - V i j)) +
      dotProduct (Z.fij i j) (U i - V i j) + Z.gij i j * (x i - U i j))) +
  (∑ i : Fin n, ∑ j ∈ Finset.Ici i, ((1 - x i - x j + U i j)⁻¹ *
      dotProduct (theta4 x U V i j) (Z.Tij i j *ᵥ theta4 x U V i j) +
      dotProduct (Z.hij i j) (theta4 x U V i j) + Z.sij i j * (1 - x i - x j + U i j)))

/-- RPT domain nonnegativity and perspective boundary-zero conditions on
$(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{V})$. -/
@[expose] def IsValidRptPoint4 {n : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, i ≤ j → 0 ≤ U i j ∧ (U i j = 0 → V i j = 0)) ∧
  (∀ i j, 0 ≤ x i - U i j ∧ (x i - U i j = 0 → U i - V i j = 0)) ∧ (∀ i j, i ≤ j →
    0 ≤ 1 - x i - x j + U i j ∧ (1 - x i - x j + U i j = 0 → theta4 x U V i j = 0)) ∧
  (∀ i, 0 ≤ x i ∧ (x i = 0 → U i = 0)) ∧ (∀ i, 0 ≤ 1 - x i ∧ (1 - x i = 0 → x - U i = 0))

/-- Dual matrix multipliers $\boldsymbol{Y} = (\boldsymbol{Y}^{ij}, \boldsymbol{Y}^i,
\boldsymbol{Y}^{n+1})$ in Theorem 5. -/
structure DualY4 (n : ℕ) where
  /-- Dual PSD blocks $\boldsymbol{Y}^{ij} \in \mathbb{S}^n$ ($i \le j$). -/
  Yij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Dual PSD blocks $\boldsymbol{Y}^i \in \mathbb{S}^n$. -/
  Yi : Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Top-level dual PSD block $\boldsymbol{Y}^{n+1} \in \mathbb{S}^n$. -/
  Ytop : Matrix (Fin n) (Fin n) ℝ

/-- Dual matrix multipliers $\boldsymbol{R} = (\boldsymbol{R}^{ij}, \boldsymbol{R}^i)$ in
Theorem 5. -/
structure DualR4 (n : ℕ) where
  /-- Dual PSD blocks $\boldsymbol{R}^{ij} \in \mathbb{S}^n$. -/
  Rij : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Dual PSD blocks $\boldsymbol{R}^i \in \mathbb{S}^n$. -/
  Ri : Fin n → Matrix (Fin n) (Fin n) ℝ

/-- Inner SDP dual constraints `(12a)–(12n)` together with inherited degree-3 constraints
`(6a)–(6l)` for fixed $(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{V})$ (`RPT_paper1.tex`,
lines 461–485). -/
@[expose] def IsDualInnerFeasible4 {n m : ℕ} (spec : SlcSpec4 n m)
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin n → Fin n → ℝ)
    (Y : DualY4 n) (R : DualR4 n) (E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin m → ℝ) : Prop :=
  (∀ i j, i ≤ j → (Y.Yij i j).IsSymm) ∧ (∀ i j, (R.Rij i j).IsSymm) ∧
  (∀ i j, i ≤ j → (E i j).IsSymm) ∧ (∀ i, (Y.Yi i).IsSymm) ∧
  (∀ i, (R.Ri i).IsSymm) ∧ Y.Ytop.IsSymm ∧
  (∀ i j, i ≤ j → (-(Y.Yij i j + ∑ l : Fin m, lam l • spec.Abar l i j)).PosSemidef) ∧
  (∀ i j, (-(R.Rij i j + ∑ l : Fin m, lam l • spec.Bbar l i j)).PosSemidef) ∧
  (∀ i j, i ≤ j → (-(E i j + ∑ l : Fin m, lam l • spec.C l i j)).PosSemidef) ∧
  (∀ i, (-(Y.Yi i + ∑ l : Fin m, lam l • spec.A l i)).PosSemidef) ∧
  (∀ i, (-(R.Ri i + ∑ l : Fin m, lam l • spec.B l i)).PosSemidef) ∧
  (-(Y.Ytop + ∑ l : Fin m, lam l • spec.Xi l)).PosSemidef ∧
  (∀ i j, i ≤ j → V i j + ∑ l : Fin m, lam l • spec.c4 l i j = 0) ∧
  (∀ i j, (U i - V i j) + ∑ l : Fin m, lam l • spec.d4 l i j = 0) ∧
  (∀ i j, i ≤ j → theta4 x U V i j + ∑ l : Fin m, lam l • spec.e4 l i j = 0) ∧
  (∀ i, U i + ∑ l : Fin m, lam l • spec.c3 l i = 0) ∧
  (∀ i, (x - U i) + ∑ l : Fin m, lam l • spec.d3 l i = 0) ∧
  (x + ∑ l : Fin m, lam l • spec.omega l = 0) ∧
  (∀ i j, i ≤ j → U i j + ∑ l : Fin m, lam l * spec.mu4 l i j = 0) ∧
  (∀ i j, (x i - U i j) + ∑ l : Fin m, lam l * spec.nu4 l i j = 0) ∧
  (∀ i j, i ≤ j → (1 - x i - x j + U i j) + ∑ l : Fin m, lam l * spec.xi4 l i j = 0) ∧
  (∀ i, x i + ∑ l : Fin m, lam l * spec.mu3 l i = 0) ∧
  (∀ i, (1 - x i) + ∑ l : Fin m, lam l * spec.nu3 l i = 0) ∧
  (1 + ∑ l : Fin m, lam l * spec.gamma l = 0) ∧
  (∀ i j, i ≤ j → (arrowBlock (Y.Yij i j) (V i j) (U i j)).PosSemidef) ∧
  (∀ i j, (arrowBlock (R.Rij i j) (U i - V i j) (x i - U i j)).PosSemidef) ∧
  (∀ i j, i ≤ j → (arrowBlock (E i j) (theta4 x U V i j) (1 - x i - x j + U i j)).PosSemidef) ∧
  (∀ i, (arrowBlock (Y.Yi i) (U i) (x i)).PosSemidef) ∧
  (∀ i, (arrowBlock (R.Ri i) (x - U i) (1 - x i)).PosSemidef) ∧ (arrowBlock Y.Ytop x 1).PosSemidef

/-- Full SDP feasibility `(12a)–(12o)` + `(6a)–(6l)` in Theorem 5. -/
@[expose] def IsDualFeasible4 {n m : ℕ} (spec : SlcSpec4 n m)
    (Xbar : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → ℝ)))
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin n → Fin n → ℝ)
    (Y : DualY4 n) (R : DualR4 n) (E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin m → ℝ) : Prop := IsDualInnerFeasible4 spec x U V Y R E lam ∧ (x, U, V) ∈ Xbar

/-- Inner supremum $\sup_{\boldsymbol{Z} \in \mathcal{V}} g_4(\boldsymbol{x}, \boldsymbol{U},
\boldsymbol{V}, \boldsymbol{Z})$. -/
@[expose] noncomputable def innerSup4 {n m : ℕ} (spec : SlcSpec4 n m)
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sSup {rptObj4 x U V Z | (Z : SlcParams4 n) (_ : IsValidSlc4 spec Z)}

/-- Inner SDP dual infimum $\inf \{ -\sum_{l=1}^m \lambda_l q_l \}$ over dual-feasible
multipliers at $(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{V})$. -/
@[expose] noncomputable def sdpDualInf4 {n m : ℕ} (spec : SlcSpec4 n m)
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  sInf {- ∑ l : Fin m, lam l * spec.q l | (lam : Fin m → ℝ)
    (_ : ∃ Y R E, IsDualInnerFeasible4 spec x U V Y R E lam)}

private abbrev TriIdx (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

private inductive MatIdx4 (n : ℕ) where
  | p4 (p : TriIdx n) | q4 (p : Fin n × Fin n) | t4 (p : TriIdx n)
  | p3 (i : Fin n) | q3 (i : Fin n) | p0
  deriving DecidableEq

private inductive FreeIdx4 (n : ℕ) where
  | r4 (p : TriIdx n) (k : Fin n) | f4 (p : Fin n × Fin n) (k : Fin n)
  | h4 (p : TriIdx n) (k : Fin n) | r3 (i k : Fin n) | f3 (i k : Fin n) | r0 (k : Fin n)
  | w4 (p : TriIdx n) | g4 (p : Fin n × Fin n) | s4 (p : TriIdx n)
  | w3 (i : Fin n) | g3 (i : Fin n) | w0
  deriving DecidableEq

private def matIdx4Equiv (n : ℕ) :
    MatIdx4 n ≃ TriIdx n ⊕ (Fin n × Fin n) ⊕ TriIdx n ⊕ Fin n ⊕ Fin n ⊕ Unit where
  toFun | .p4 p => .inl p | .q4 p => .inr (.inl p) | .t4 p => .inr (.inr (.inl p))
        | .p3 i => .inr (.inr (.inr (.inl i))) | .q3 i => .inr (.inr (.inr (.inr (.inl i))))
        | .p0 => .inr (.inr (.inr (.inr (.inr ()))))
  invFun | .inl p => .p4 p | .inr (.inl p) => .q4 p | .inr (.inr (.inl p)) => .t4 p
         | .inr (.inr (.inr (.inl i))) => .p3 i | .inr (.inr (.inr (.inr (.inl i)))) => .q3 i
         | .inr (.inr (.inr (.inr (.inr ())))) => .p0
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ | _ <;> rfl

private def freeIdx4Equiv (n : ℕ) :
    FreeIdx4 n ≃ ((TriIdx n × Fin n) ⊕ ((Fin n × Fin n) × Fin n) ⊕ (TriIdx n × Fin n)) ⊕
      ((Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n) ⊕
      (TriIdx n ⊕ (Fin n × Fin n) ⊕ TriIdx n) ⊕ (Fin n ⊕ Fin n ⊕ Unit) where
  toFun | .r4 p k => .inl (.inl (p, k)) | .f4 p k => .inl (.inr (.inl (p, k)))
        | .h4 p k => .inl (.inr (.inr (p, k))) | .r3 i k => .inr (.inl (.inl (i, k)))
        | .f3 i k => .inr (.inl (.inr (.inl (i, k)))) | .r0 k => .inr (.inl (.inr (.inr k)))
        | .w4 p => .inr (.inr (.inl (.inl p))) | .g4 p => .inr (.inr (.inl (.inr (.inl p))))
        | .s4 p => .inr (.inr (.inl (.inr (.inr p)))) | .w3 i => .inr (.inr (.inr (.inl i)))
        | .g3 i => .inr (.inr (.inr (.inr (.inl i)))) | .w0 => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl (.inl (p, k)) => .r4 p k
    | .inl (.inr (.inl (p, k))) => .f4 p k
    | .inl (.inr (.inr (p, k))) => .h4 p k
    | .inr (.inl (.inl (i, k))) => .r3 i k
    | .inr (.inl (.inr (.inl (i, k)))) => .f3 i k
    | .inr (.inl (.inr (.inr k))) => .r0 k
    | .inr (.inr (.inl (.inl p))) => .w4 p
    | .inr (.inr (.inl (.inr (.inl p)))) => .g4 p
    | .inr (.inr (.inl (.inr (.inr p)))) => .s4 p
    | .inr (.inr (.inr (.inl i))) => .w3 i
    | .inr (.inr (.inr (.inr (.inl i)))) => .g3 i
    | .inr (.inr (.inr (.inr (.inr ())))) => .w0
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩ | _) |
      (_ | _ | _) | (_ | _ | _) <;> rfl

private instance (n : ℕ) : Fintype (MatIdx4 n) := Fintype.ofEquiv _ (matIdx4Equiv n).symm
private instance (n : ℕ) : Fintype (FreeIdx4 n) := Fintype.ofEquiv _ (freeIdx4Equiv n).symm
private abbrev MatSpace4 (n : ℕ) := PiLp 2 (fun _ : MatIdx4 n ↦ Matrix.SymmFrobenius (Fin n))
private abbrev ConicSpace4 (n : ℕ) := WithLp 2 (MatSpace4 n × EuclideanSpace ℝ (FreeIdx4 n))

private lemma sum_matIdx4 {n : ℕ} (f : MatIdx4 n → ℝ) : (∑ idx : MatIdx4 n, f idx) =
    (∑ p : TriIdx n, f (.p4 p)) + (∑ p : Fin n × Fin n, f (.q4 p)) +
    (∑ p : TriIdx n, f (.t4 p)) + (∑ i : Fin n, f (.p3 i)) +
    (∑ i : Fin n, f (.q3 i)) + f .p0 := by
  rw [← Equiv.sum_comp (matIdx4Equiv n).symm f]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, matIdx4Equiv,
    Equiv.coe_fn_symm_mk]; ring

private lemma sum_freeIdx4 {n : ℕ} (f : FreeIdx4 n → ℝ) : (∑ idx : FreeIdx4 n, f idx) =
    (∑ p : TriIdx n, ∑ k : Fin n, f (.r4 p k)) + (∑ p : Fin n × Fin n, ∑ k : Fin n, f (.f4 p k)) +
    (∑ p : TriIdx n, ∑ k : Fin n, f (.h4 p k)) + (∑ i : Fin n, ∑ k : Fin n, f (.r3 i k)) +
    (∑ i : Fin n, ∑ k : Fin n, f (.f3 i k)) + (∑ k : Fin n, f (.r0 k)) +
    (∑ p : TriIdx n, f (.w4 p)) + (∑ p : Fin n × Fin n, f (.g4 p)) +
    (∑ p : TriIdx n, f (.s4 p)) + (∑ i : Fin n, f (.w3 i)) +
    (∑ i : Fin n, f (.g3 i)) + f .w0 := by
  rw [← Equiv.sum_comp (freeIdx4Equiv n).symm f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton, freeIdx4Equiv, Equiv.coe_fn_symm_mk]; ring

private def triEquivSigma (n : ℕ) : TriIdx n ≃ (i : Fin n) × Finset.Ici i where
  toFun p := ⟨p.1.1, ⟨p.1.2, Finset.mem_Ici.mpr p.2⟩⟩
  invFun s := ⟨(s.1, s.2.1), Finset.mem_Ici.mp s.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

private lemma sum_triIdx {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ p : TriIdx n, g p.1.1 p.1.2) = ∑ i : Fin n, ∑ j ∈ Finset.Ici i, g i j := by
  rw [← Equiv.sum_comp (triEquivSigma n).symm (fun p : TriIdx n ↦ g p.1.1 p.1.2),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [triEquivSigma, Equiv.coe_fn_symm_mk]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.Ici i) (fun j ↦ g i j)

private lemma dotProduct_mulVec_eq_trace_mul_vecMulVec {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    dotProduct w (P *ᵥ w) = (P * Matrix.vecMulVec w w).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def psdMatPiCone (n : ℕ) : ProperCone ℝ (MatSpace4 n) where
  carrier := {M | ∀ idx : MatIdx4 n, (M.ofLp idx).toMatrix.PosSemidef}
  add_mem' {A B} hA hB idx := by
    change ((A + B).ofLp idx).toMatrix.PosSemidef
    rw [PiLp.add_apply, map_add]; exact (hA idx).add (hB idx)
  zero_mem' idx := by
    change ((0 : MatSpace4 n).ofLp idx).toMatrix.PosSemidef
    rw [PiLp.zero_apply, map_zero]; exact Matrix.PosSemidef.zero
  smul_mem' c {A} hA idx := by
    have hc : ((c • A).ofLp idx).toMatrix = (c : ℝ) • (A.ofLp idx).toMatrix := by
      change ((c : ℝ) • A.ofLp idx).toMatrix = _
      exact map_smul _ (c : ℝ) _
    rw [hc]; exact (hA idx).smul c.2
  isClosed' := by
    rw [show {M : MatSpace4 n | ∀ idx : MatIdx4 n, (M.ofLp idx).toMatrix.PosSemidef} =
      ⋂ idx : MatIdx4 n, {M : MatSpace4 n | (M.ofLp idx).toMatrix.PosSemidef} by ext; simp]
    exact isClosed_iInter fun idx ↦ isClosed_setOfPred_posSemidef.preimage
      (Matrix.SymmFrobenius.continuous_toMatrix.comp
        ((continuous_apply idx).comp (PiLp.continuous_ofLp 2 _)))

private noncomputable def slcCone4 (n : ℕ) : ProperCone ℝ (ConicSpace4 n) :=
  (psdMatPiCone n).prodLp (⊤ : ProperCone ℝ (EuclideanSpace ℝ (FreeIdx4 n)))

private def symmFrobOfPsd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm M (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)

private noncomputable def singleMat4 {n : ℕ} (idx : MatIdx4 n)
    (S : Matrix.SymmFrobenius (Fin n)) : MatSpace4 n :=
  WithLp.toLp 2 fun idx' ↦ if idx' = idx then S else 0

private lemma singleMat4_ofLp_self {n : ℕ} (idx : MatIdx4 n)
    (S : Matrix.SymmFrobenius (Fin n)) : (singleMat4 idx S).ofLp idx = S := by simp [singleMat4]

private lemma singleMat4_ofLp_of_ne {n : ℕ} {idx idx' : MatIdx4 n} (h : idx' ≠ idx)
    (S : Matrix.SymmFrobenius (Fin n)) : (singleMat4 idx S).ofLp idx' = 0 := by
  simp [singleMat4, h]

private noncomputable def toConic4 {n : ℕ} (Z : SlcParams4 n)
    (hPij : ∀ i j, i ≤ j → (Z.Pij i j).IsSymm) (hQij : ∀ i j, (Z.Qij i j).IsSymm)
    (hTij : ∀ i j, i ≤ j → (Z.Tij i j).IsSymm) (hPi : ∀ i, (Z.Pi i).IsSymm)
    (hQi : ∀ i, (Z.Qi i).IsSymm) (hP' : Z.P'.IsSymm) : ConicSpace4 n :=
  WithLp.toLp 2
    (WithLp.toLp 2 fun idx : MatIdx4 n ↦ match idx with
      | .p4 p => Matrix.SymmFrobenius.ofIsSymm (Z.Pij p.1.1 p.1.2) (hPij p.1.1 p.1.2 p.2)
      | .q4 p => Matrix.SymmFrobenius.ofIsSymm (Z.Qij p.1 p.2) (hQij p.1 p.2)
      | .t4 p => Matrix.SymmFrobenius.ofIsSymm (Z.Tij p.1.1 p.1.2) (hTij p.1.1 p.1.2 p.2)
      | .p3 i => Matrix.SymmFrobenius.ofIsSymm (Z.Pi i) (hPi i)
      | .q3 i => Matrix.SymmFrobenius.ofIsSymm (Z.Qi i) (hQi i)
      | .p0 => Matrix.SymmFrobenius.ofIsSymm Z.P' hP',
     WithLp.toLp 2 fun j : FreeIdx4 n ↦ match j with
      | .r4 p k => Z.rij p.1.1 p.1.2 k
      | .f4 p k => Z.fij p.1 p.2 k
      | .h4 p k => Z.hij p.1.1 p.1.2 k
      | .r3 i k => Z.ri i k | .f3 i k => Z.fi i k | .r0 k => Z.r' k
      | .w4 p => Z.wij p.1.1 p.1.2 | .g4 p => Z.gij p.1 p.2 | .s4 p => Z.sij p.1.1 p.1.2
      | .w3 i => Z.wi i | .g3 i => Z.gi i | .w0 => Z.w')

private noncomputable def toConic4OfPsd {n : ℕ} (Z : SlcParams4 n)
    (hPij : ∀ i j, i ≤ j → (Z.Pij i j).PosSemidef) (hQij : ∀ i j, (Z.Qij i j).PosSemidef)
    (hTij : ∀ i j, i ≤ j → (Z.Tij i j).PosSemidef) (hPi : ∀ i, (Z.Pi i).PosSemidef)
    (hQi : ∀ i, (Z.Qi i).PosSemidef) (hP' : Z.P'.PosSemidef) : ConicSpace4 n :=
  toConic4 Z (fun i j h ↦ Matrix.isHermitian_iff_isSymm.mp (hPij i j h).isHermitian)
    (fun i j ↦ Matrix.isHermitian_iff_isSymm.mp (hQij i j).isHermitian)
    (fun i j h ↦ Matrix.isHermitian_iff_isSymm.mp (hTij i j h).isHermitian)
    (fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hPi i).isHermitian)
    (fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hQi i).isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hP'.isHermitian)

private lemma toConic4OfPsd_mem_slcCone4 {n : ℕ} (Z : SlcParams4 n)
    (hPij : ∀ i j, i ≤ j → (Z.Pij i j).PosSemidef) (hQij : ∀ i j, (Z.Qij i j).PosSemidef)
    (hTij : ∀ i j, i ≤ j → (Z.Tij i j).PosSemidef) (hPi : ∀ i, (Z.Pi i).PosSemidef)
    (hQi : ∀ i, (Z.Qi i).PosSemidef) (hP' : Z.P'.PosSemidef) :
    toConic4OfPsd Z hPij hQij hTij hPi hQi hP' ∈ slcCone4 n := by
  refine ⟨fun idx ↦ ?_, trivial⟩
  change ((WithLp.fst (toConic4OfPsd Z hPij hQij hTij hPi hQi hP')).ofLp idx).toMatrix.PosSemidef
  simp only [toConic4OfPsd, toConic4, WithLp.toLp_fst, WithLp.ofLp_toLp]
  cases idx with
  | p4 p => simpa using hPij p.1.1 p.1.2 p.2
  | q4 p => simpa using hQij p.1 p.2
  | t4 p => simpa using hTij p.1.1 p.1.2 p.2
  | p3 i => simpa using hPi i
  | q3 i => simpa using hQi i
  | p0 => simpa using hP'

private noncomputable def ofConic4 {n : ℕ} (z : ConicSpace4 n) : SlcParams4 n where
  Pij i j := if h : i ≤ j then (z.fst.ofLp (.p4 ⟨(i, j), h⟩)).toMatrix else 0
  Qij i j := (z.fst.ofLp (.q4 (i, j))).toMatrix
  Tij i j := if h : i ≤ j then (z.fst.ofLp (.t4 ⟨(i, j), h⟩)).toMatrix else 0
  Pi i := (z.fst.ofLp (.p3 i)).toMatrix; Qi i := (z.fst.ofLp (.q3 i)).toMatrix
  P' := (z.fst.ofLp .p0).toMatrix
  rij i j k := if h : i ≤ j then z.snd.ofLp (.r4 ⟨(i, j), h⟩ k) else 0
  fij i j k := z.snd.ofLp (.f4 (i, j) k)
  hij i j k := if h : i ≤ j then z.snd.ofLp (.h4 ⟨(i, j), h⟩ k) else 0
  ri i k := z.snd.ofLp (.r3 i k); fi i k := z.snd.ofLp (.f3 i k); r' k := z.snd.ofLp (.r0 k)
  wij i j := if h : i ≤ j then z.snd.ofLp (.w4 ⟨(i, j), h⟩) else 0
  gij i j := z.snd.ofLp (.g4 (i, j))
  sij i j := if h : i ≤ j then z.snd.ofLp (.s4 ⟨(i, j), h⟩) else 0
  wi i := z.snd.ofLp (.w3 i); gi i := z.snd.ofLp (.g3 i); w' := z.snd.ofLp .w0

private lemma slcConstraintEval4_ofConic4_toConic4 {n m : ℕ} (spec : SlcSpec4 n m)
    (l : Fin m) (Z : SlcParams4 n)
    (hPij : ∀ i j, i ≤ j → (Z.Pij i j).IsSymm) (hQij : ∀ i j, (Z.Qij i j).IsSymm)
    (hTij : ∀ i j, i ≤ j → (Z.Tij i j).IsSymm) (hPi : ∀ i, (Z.Pi i).IsSymm)
    (hQi : ∀ i, (Z.Qi i).IsSymm) (hP' : Z.P'.IsSymm) :
    slcConstraintEval4 spec l (ofConic4 (toConic4 Z hPij hQij hTij hPi hQi hP')) =
      slcConstraintEval4 spec l Z := by
  simp only [slcConstraintEval4, ofConic4, toConic4, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.ofLp_toLp, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  congr 1; congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
    by simp [Finset.mem_Ici.mp hj]

private lemma slcConstraintEval4_ofConic4_toConic4OfPsd {n m : ℕ} (spec : SlcSpec4 n m)
    (l : Fin m) (Z : SlcParams4 n)
    (hPij : ∀ i j, i ≤ j → (Z.Pij i j).PosSemidef) (hQij : ∀ i j, (Z.Qij i j).PosSemidef)
    (hTij : ∀ i j, i ≤ j → (Z.Tij i j).PosSemidef) (hPi : ∀ i, (Z.Pi i).PosSemidef)
    (hQi : ∀ i, (Z.Qi i).PosSemidef) (hP' : Z.P'.PosSemidef) :
    slcConstraintEval4 spec l (ofConic4 (toConic4OfPsd Z hPij hQij hTij hPi hQi hP')) =
      slcConstraintEval4 spec l Z :=
  slcConstraintEval4_ofConic4_toConic4 spec l Z _ _ _ _ _ _

private lemma rptObj4_ofConic4_toConic4 {n : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → Fin n → Fin n → ℝ) (Z : SlcParams4 n)
    (hPij : ∀ i j, i ≤ j → (Z.Pij i j).IsSymm) (hQij : ∀ i j, (Z.Qij i j).IsSymm)
    (hTij : ∀ i j, i ≤ j → (Z.Tij i j).IsSymm) (hPi : ∀ i, (Z.Pi i).IsSymm)
    (hQi : ∀ i, (Z.Qi i).IsSymm) (hP' : Z.P'.IsSymm) :
    rptObj4 x U V (ofConic4 (toConic4 Z hPij hQij hTij hPi hQi hP')) = rptObj4 x U V Z := by
  simp only [rptObj4, rpt4Deg3Part, ofConic4, toConic4, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.ofLp_toLp, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl) ?_
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      by simp [Finset.mem_Ici.mp hj]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      by simp [Finset.mem_Ici.mp hj]

private lemma rptObj4_ofConic4_toConic4OfPsd {n : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → Fin n → Fin n → ℝ) (Z : SlcParams4 n)
    (hPij : ∀ i j, i ≤ j → (Z.Pij i j).PosSemidef) (hQij : ∀ i j, (Z.Qij i j).PosSemidef)
    (hTij : ∀ i j, i ≤ j → (Z.Tij i j).PosSemidef) (hPi : ∀ i, (Z.Pi i).PosSemidef)
    (hQi : ∀ i, (Z.Qi i).PosSemidef) (hP' : Z.P'.PosSemidef) :
    rptObj4 x U V (ofConic4 (toConic4OfPsd Z hPij hQij hTij hPi hQi hP')) = rptObj4 x U V Z :=
  rptObj4_ofConic4_toConic4 x U V Z _ _ _ _ _ _

private noncomputable def conicOp4 {n m : ℕ} (spec : SlcSpec4 n m) :
    ConicSpace4 n →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun l : Fin m ↦ slcConstraintEval4 spec l (ofConic4 z)
      map_add' := fun z₁ z₂ ↦ by
        ext l
        change slcConstraintEval4 spec l (ofConic4 (z₁ + z₂)) =
          slcConstraintEval4 spec l (ofConic4 z₁) + slcConstraintEval4 spec l (ofConic4 z₂)
        have hm : ∀ idx : MatIdx4 n, ((z₁ + z₂).fst.ofLp idx).toMatrix =
            (z₁.fst.ofLp idx).toMatrix + (z₂.fst.ofLp idx).toMatrix := fun idx ↦ by
          change (z₁.ofLp.1.ofLp idx + z₂.ofLp.1.ofLp idx).toMatrix = _
          exact map_add _ _ _
        have hf : ∀ j : FreeIdx4 n, (z₁ + z₂).snd.ofLp j = z₁.snd.ofLp j + z₂.snd.ofLp j :=
          fun _ ↦ rfl
        have hp4 : ∀ i j : Fin n,
            (if h : i ≤ j then ((z₁ + z₂).fst.ofLp (.p4 ⟨(i, j), h⟩)).toMatrix else 0) =
            (if h : i ≤ j then (z₁.fst.ofLp (.p4 ⟨(i, j), h⟩)).toMatrix else 0) +
            (if h : i ≤ j then (z₂.fst.ofLp (.p4 ⟨(i, j), h⟩)).toMatrix else 0) :=
          fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
        have ht4 : ∀ i j : Fin n,
            (if h : i ≤ j then ((z₁ + z₂).fst.ofLp (.t4 ⟨(i, j), h⟩)).toMatrix else 0) =
            (if h : i ≤ j then (z₁.fst.ofLp (.t4 ⟨(i, j), h⟩)).toMatrix else 0) +
            (if h : i ≤ j then (z₂.fst.ofLp (.t4 ⟨(i, j), h⟩)).toMatrix else 0) :=
          fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
        have hr4 : ∀ i j k : Fin n,
            (if h : i ≤ j then (z₁ + z₂).snd.ofLp (.r4 ⟨(i, j), h⟩ k) else 0) =
            (if h : i ≤ j then z₁.snd.ofLp (.r4 ⟨(i, j), h⟩ k) else 0) +
            (if h : i ≤ j then z₂.snd.ofLp (.r4 ⟨(i, j), h⟩ k) else 0) :=
          fun i j k ↦ by by_cases h : i ≤ j <;> simp [h]
        have hh4 : ∀ i j k : Fin n,
            (if h : i ≤ j then (z₁ + z₂).snd.ofLp (.h4 ⟨(i, j), h⟩ k) else 0) =
            (if h : i ≤ j then z₁.snd.ofLp (.h4 ⟨(i, j), h⟩ k) else 0) +
            (if h : i ≤ j then z₂.snd.ofLp (.h4 ⟨(i, j), h⟩ k) else 0) :=
          fun i j k ↦ by by_cases h : i ≤ j <;> simp [h]
        have hw4 : ∀ i j : Fin n,
            (if h : i ≤ j then (z₁ + z₂).snd.ofLp (.w4 ⟨(i, j), h⟩) else 0) =
            (if h : i ≤ j then z₁.snd.ofLp (.w4 ⟨(i, j), h⟩) else 0) +
            (if h : i ≤ j then z₂.snd.ofLp (.w4 ⟨(i, j), h⟩) else 0) :=
          fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
        have hs4 : ∀ i j : Fin n,
            (if h : i ≤ j then (z₁ + z₂).snd.ofLp (.s4 ⟨(i, j), h⟩) else 0) =
            (if h : i ≤ j then z₁.snd.ofLp (.s4 ⟨(i, j), h⟩) else 0) +
            (if h : i ≤ j then z₂.snd.ofLp (.s4 ⟨(i, j), h⟩) else 0) :=
          fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
        simp only [slcConstraintEval4, ofConic4]
        simp_rw [hp4, ht4, hr4, hh4, hw4, hs4, hm, hf]
        simp only [Matrix.trace_add, dotProduct, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r z ↦ by
        ext l
        change slcConstraintEval4 spec l (ofConic4 (r • z)) =
          r * slcConstraintEval4 spec l (ofConic4 z)
        have hm : ∀ idx : MatIdx4 n, ((r • z).fst.ofLp idx).toMatrix =
            r • (z.fst.ofLp idx).toMatrix := fun idx ↦ by
          change (r • z.ofLp.1.ofLp idx).toMatrix = _
          exact map_smul _ _ _
        have hf : ∀ j : FreeIdx4 n, (r • z).snd.ofLp j = r * z.snd.ofLp j :=
          fun _ ↦ rfl
        have hp4 : ∀ i j : Fin n,
            (if h : i ≤ j then ((r • z).fst.ofLp (.p4 ⟨(i, j), h⟩)).toMatrix else 0) =
            r • (if h : i ≤ j then (z.fst.ofLp (.p4 ⟨(i, j), h⟩)).toMatrix else 0) :=
          fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
        have ht4 : ∀ i j : Fin n,
            (if h : i ≤ j then ((r • z).fst.ofLp (.t4 ⟨(i, j), h⟩)).toMatrix else 0) =
            r • (if h : i ≤ j then (z.fst.ofLp (.t4 ⟨(i, j), h⟩)).toMatrix else 0) :=
          fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
        have hr4 : ∀ i j k : Fin n,
            (if h : i ≤ j then (r • z).snd.ofLp (.r4 ⟨(i, j), h⟩ k) else 0) =
            r * (if h : i ≤ j then z.snd.ofLp (.r4 ⟨(i, j), h⟩ k) else 0) :=
          fun i j k ↦ by by_cases h : i ≤ j <;> simp [h]
        have hh4 : ∀ i j k : Fin n,
            (if h : i ≤ j then (r • z).snd.ofLp (.h4 ⟨(i, j), h⟩ k) else 0) =
            r * (if h : i ≤ j then z.snd.ofLp (.h4 ⟨(i, j), h⟩ k) else 0) :=
          fun i j k ↦ by by_cases h : i ≤ j <;> simp [h]
        have hw4 : ∀ i j : Fin n,
            (if h : i ≤ j then (r • z).snd.ofLp (.w4 ⟨(i, j), h⟩) else 0) =
            r * (if h : i ≤ j then z.snd.ofLp (.w4 ⟨(i, j), h⟩) else 0) :=
          fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
        have hs4 : ∀ i j : Fin n,
            (if h : i ≤ j then (r • z).snd.ofLp (.s4 ⟨(i, j), h⟩) else 0) =
            r * (if h : i ≤ j then z.snd.ofLp (.s4 ⟨(i, j), h⟩) else 0) :=
          fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
        have hdot_mul : ∀ (c v : Fin n → ℝ), (c ⬝ᵥ fun k ↦ r * v k) = r * (c ⬝ᵥ v) :=
          fun c v ↦ by
            simp only [dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hmul_const : ∀ a b : ℝ, a * (r * b) = r * (a * b) := fun a b ↦ by ring
        simp only [slcConstraintEval4, ofConic4]
        simp_rw [hp4, ht4, hr4, hh4, hw4, hs4, hm, hf, hdot_mul, hmul_const]
        simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_add, Finset.mul_sum] }

private noncomputable def conicObjVec4 {n : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → Fin n → Fin n → ℝ) : ConicSpace4 n :=
  let mk (c : ℝ) (w : Fin n → ℝ) : Matrix.SymmFrobenius (Fin n) :=
    Matrix.SymmFrobenius.ofIsSymm (c • Matrix.vecMulVec w w)
      (by ext a b; simp [Matrix.vecMulVec_apply, mul_comm])
  WithLp.toLp 2
    (WithLp.toLp 2 fun idx : MatIdx4 n ↦ match idx with
      | .p4 p => mk (U p.1.1 p.1.2)⁻¹ (V p.1.1 p.1.2)
      | .q4 p => mk (x p.1 - U p.1 p.2)⁻¹ (U p.1 - V p.1 p.2)
      | .t4 p => mk (1 - x p.1.1 - x p.1.2 + U p.1.1 p.1.2)⁻¹ (theta4 x U V p.1.1 p.1.2)
      | .p3 i => mk (x i)⁻¹ (U i) | .q3 i => mk (1 - x i)⁻¹ (x - U i) | .p0 => mk 1 x,
     WithLp.toLp 2 fun j : FreeIdx4 n ↦ match j with
      | .r4 p k => V p.1.1 p.1.2 k | .f4 p k => (U p.1 - V p.1 p.2) k
      | .h4 p k => theta4 x U V p.1.1 p.1.2 k | .r3 i k => U i k | .f3 i k => (x - U i) k
      | .r0 k => x k | .w4 p => U p.1.1 p.1.2 | .g4 p => x p.1 - U p.1 p.2
      | .s4 p => 1 - x p.1.1 - x p.1.2 + U p.1.1 p.1.2
      | .w3 i => x i | .g3 i => 1 - x i | .w0 => 1)

private lemma inner_conicObjVec4_eq_rptObj4 {n : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → Fin n → Fin n → ℝ) (z : ConicSpace4 n) :
    inner ℝ (conicObjVec4 x U V) z = rptObj4 x U V (ofConic4 z) := by
  have hmat : ∀ idx : MatIdx4 n, ((conicObjVec4 x U V).ofLp.1.ofLp idx).toMatrix =
      match idx with
      | .p4 p => (U p.1.1 p.1.2)⁻¹ • Matrix.vecMulVec (V p.1.1 p.1.2) (V p.1.1 p.1.2)
      | .q4 p => (x p.1 - U p.1 p.2)⁻¹ •
          Matrix.vecMulVec (U p.1 - V p.1 p.2) (U p.1 - V p.1 p.2)
      | .t4 p => (1 - x p.1.1 - x p.1.2 + U p.1.1 p.1.2)⁻¹ •
          Matrix.vecMulVec (theta4 x U V p.1.1 p.1.2) (theta4 x U V p.1.1 p.1.2)
      | .p3 i => (x i)⁻¹ • Matrix.vecMulVec (U i) (U i)
      | .q3 i => (1 - x i)⁻¹ • Matrix.vecMulVec (x - U i) (x - U i)
      | .p0 => Matrix.vecMulVec x x := fun idx ↦ by
    cases idx
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change (1 : ℝ) • Matrix.vecMulVec x x = Matrix.vecMulVec x x; exact one_smul ℝ _
  have hfree : ∀ j : FreeIdx4 n, (conicObjVec4 x U V).ofLp.2.ofLp j = match j with
      | .r4 p k => V p.1.1 p.1.2 k | .f4 p k => (U p.1 - V p.1 p.2) k
      | .h4 p k => theta4 x U V p.1.1 p.1.2 k | .r3 i k => U i k | .f3 i k => (x - U i) k
      | .r0 k => x k | .w4 p => U p.1.1 p.1.2 | .g4 p => x p.1 - U p.1 p.2
      | .s4 p => 1 - x p.1.1 - x p.1.2 + U p.1.1 p.1.2
      | .w3 i => x i | .g3 i => 1 - x i | .w0 => 1 := fun j ↦ by cases j <;> rfl
  have htr : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ),
      (Matrix.vecMulVec w w * A).trace = dotProduct w (A *ᵥ w) := fun A w ↦ by
    rw [Matrix.trace_mul_comm, dotProduct_mulVec_eq_trace_mul_vecMulVec]
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [Matrix.SymmFrobenius.inner_eq_trace_mul, RCLike.inner_apply, conj_trivial, hmat, hfree]
  rw [sum_matIdx4, sum_freeIdx4]
  simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr]
  have htri_eq : ∀ (g : TriIdx n → ℝ) (h : Fin n → Fin n → ℝ),
      (∀ p : TriIdx n, g p = h p.1.1 p.1.2) →
      (∑ p : TriIdx n, g p) = ∑ i : Fin n, ∑ j ∈ Finset.Ici i, h i j := fun g h hgh ↦ by
    rw [← sum_triIdx]; exact Finset.sum_congr rfl fun p _ ↦ hgh p
  rw [htri_eq _ (fun i j ↦ (U i j)⁻¹ * dotProduct (V i j) ((if h : i ≤ j then
        ((WithLp.fst z).ofLp (.p4 ⟨(i, j), h⟩)).toMatrix else 0) *ᵥ V i j))
      (fun p ↦ by simp only [p.2, ↓reduceDIte]; rfl),
    htri_eq _ (fun i j ↦ (1 - x i - x j + U i j)⁻¹ * dotProduct (theta4 x U V i j)
        ((if h : i ≤ j then ((WithLp.fst z).ofLp (.t4 ⟨(i, j), h⟩)).toMatrix else 0) *ᵥ
          theta4 x U V i j))
      (fun p ↦ by simp only [p.2, ↓reduceDIte]; rfl),
    htri_eq _ (fun i j ↦ ∑ k : Fin n,
        (if h : i ≤ j then (WithLp.snd z).ofLp (.r4 ⟨(i, j), h⟩ k) else 0) * V i j k)
      (fun p ↦ Finset.sum_congr rfl fun k _ ↦ by simp only [p.2, ↓reduceDIte]; rfl),
    htri_eq _ (fun i j ↦ ∑ k : Fin n,
        (if h : i ≤ j then (WithLp.snd z).ofLp (.h4 ⟨(i, j), h⟩ k) else 0) *
          theta4 x U V i j k)
      (fun p ↦ Finset.sum_congr rfl fun k _ ↦ by simp only [p.2, ↓reduceDIte]; rfl),
    htri_eq _ (fun i j ↦
        (if h : i ≤ j then (WithLp.snd z).ofLp (.w4 ⟨(i, j), h⟩) else 0) * U i j)
      (fun p ↦ by simp only [p.2, ↓reduceDIte]; rfl),
    htri_eq _ (fun i j ↦
        (if h : i ≤ j then (WithLp.snd z).ofLp (.s4 ⟨(i, j), h⟩) else 0) *
          (1 - x i - x j + U i j))
      (fun p ↦ by simp only [p.2, ↓reduceDIte]; rfl)]
  simp only [Fintype.sum_prod_type, rptObj4, rpt4Deg3Part, ofConic4, WithLp.fst, WithLp.snd,
    dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
  ring

private lemma obj_set_eq_conic_set {n m : ℕ} (spec : SlcSpec4 n m)
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin n → Fin n → ℝ) :
    {rptObj4 x U V Z | (Z : SlcParams4 n) (_ : IsValidSlc4 spec Z)} =
    {inner ℝ (conicObjVec4 x U V) z | (z : ConicSpace4 n)
      (_ : z ∈ slcCone4 n) (_ : conicOp4 spec z = (WithLp.equiv 2 (Fin m → ℝ)).symm spec.q)} := by
  ext r; constructor
  · rintro ⟨Z, ⟨hPij, hQij, hTij, hPi, hQi, hP', hlin⟩, rfl⟩
    let z := toConic4OfPsd Z hPij hQij hTij hPi hQi hP'
    have hzA : conicOp4 spec z = (WithLp.equiv 2 (Fin m → ℝ)).symm spec.q := by
      ext l; change slcConstraintEval4 spec l (ofConic4 z) = spec.q l
      rw [slcConstraintEval4_ofConic4_toConic4OfPsd, hlin l]
    exact ⟨z, toConic4OfPsd_mem_slcCone4 Z hPij hQij hTij hPi hQi hP', hzA,
      by rw [inner_conicObjVec4_eq_rptObj4, rptObj4_ofConic4_toConic4OfPsd]⟩
  · rintro ⟨z, hzK, hzA, rfl⟩
    refine ⟨ofConic4 z, ⟨fun i j h ↦ by simp [ofConic4, h, hzK.1 _], fun _ _ ↦ hzK.1 _,
      fun i j h ↦ by simp [ofConic4, h, hzK.1 _], fun _ ↦ hzK.1 _, fun _ ↦ hzK.1 _, hzK.1 _,
      fun l ↦ congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp l) hzA⟩,
      (inner_conicObjVec4_eq_rptObj4 x U V z).symm⟩

private lemma hasSlaterSlc4_to_primalSlater {n m : ℕ} {spec : SlcSpec4 n m}
    (hSlater : HasSlaterSlc4 spec) :
    (slcCone4 n).HasPrimalSlater (conicOp4 spec) ((WithLp.equiv 2 (Fin m → ℝ)).symm spec.q) := by
  obtain ⟨Z₀, hPij, hQij, hTij, hPi, hQi, hP', hlin⟩ := hSlater
  let z₀ := toConic4OfPsd Z₀ (fun i j h ↦ (hPij i j h).posSemidef)
    (fun i j ↦ (hQij i j).posSemidef) (fun i j h ↦ (hTij i j h).posSemidef)
    (fun i ↦ (hPi i).posSemidef) (fun i ↦ (hQi i).posSemidef) hP'.posSemidef
  have hz₀_int : z₀ ∈ interior (slcCone4 n : Set (ConicSpace4 n)) := by
    rw [ProperCone.mem_interior_iff_forall_innerDual_pos]; intro y hy hy0
    have hy_snd : WithLp.snd y = 0 := by
      ext j
      have hpos : 0 ≤
          inner ℝ (WithLp.toLp 2 ((0 : MatSpace4 n), EuclideanSpace.single j (1 : ℝ))) y :=
        hy ⟨by rw [WithLp.toLp_fst]; exact (psdMatPiCone n).zero_mem, trivial⟩
      have hneg : 0 ≤
          inner ℝ (WithLp.toLp 2 ((0 : MatSpace4 n), EuclideanSpace.single j (-1 : ℝ))) y :=
        hy ⟨by rw [WithLp.toLp_fst]; exact (psdMatPiCone n).zero_mem, trivial⟩
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp] at hpos hneg
      dsimp only at hpos hneg
      rw [inner_zero_left, zero_add, EuclideanSpace.inner_single_left] at hpos hneg
      simp only [WithLp.snd, map_one, map_neg, one_mul, neg_mul, PiLp.zero_apply] at hpos hneg ⊢
      linarith
    have hy_psd : ∀ idx : MatIdx4 n, (WithLp.fst y).ofLp idx ∈ ProperCone.psdCone (Fin n) := by
      intro idx; rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]; intro B hB
      have hinner : 0 ≤
          inner ℝ (WithLp.toLp 2 (singleMat4 idx B, (0 : EuclideanSpace ℝ (FreeIdx4 n)))) y :=
        hy ⟨by
          rw [WithLp.toLp_fst]; intro idx'
          by_cases h : idx' = idx
          · subst h; rw [singleMat4_ofLp_self]; exact hB
          · rw [singleMat4_ofLp_of_ne h, map_zero]; exact Matrix.PosSemidef.zero, trivial⟩
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp] at hinner
      dsimp only at hinner
      rw [inner_zero_left, add_zero, PiLp.inner_apply, Finset.sum_eq_single idx] at hinner
      · rw [singleMat4_ofLp_self, real_inner_comm] at hinner; exact hinner
      · intro i _ hi; rw [singleMat4_ofLp_of_ne hi, inner_zero_left]
      · intro hi; exact False.elim (hi (Finset.mem_univ idx))
    have hex : ∃ idx₀ : MatIdx4 n, (WithLp.fst y).ofLp idx₀ ≠ 0 := by
      by_contra! hall; apply hy0
      apply (WithLp.equiv 2 (MatSpace4 n × EuclideanSpace ℝ (FreeIdx4 n))).injective
      ext <;> simp [hall, hy_snd]
    obtain ⟨idx₀, hidx₀⟩ := hex
    have hz₀_pd : ∀ idx : MatIdx4 n, ((WithLp.fst z₀).ofLp idx).toMatrix.PosDef := fun idx ↦ by
      simp only [z₀, toConic4OfPsd, toConic4, WithLp.toLp_fst, WithLp.ofLp_toLp]
      cases idx with
      | p4 p => simpa using hPij p.1.1 p.1.2 p.2
      | q4 p => simpa using hQij p.1 p.2
      | t4 p => simpa using hTij p.1.1 p.1.2 p.2
      | p3 i => simpa using hPi i
      | q3 i => simpa using hQi i
      | p0 => simpa using hP'
    have hpos₀ : 0 < inner ℝ ((WithLp.fst z₀).ofLp idx₀) ((WithLp.fst y).ofLp idx₀) :=
      ProperCone.inner_pos_of_mem_interior_of_mem_innerDual
        (ProperCone.mem_interior_psdCone_iff.mpr (hz₀_pd idx₀))
        (by rw [ProperCone.innerDual_psdCone]; exact hy_psd idx₀) hidx₀
    have hy_snd' : y.ofLp.2 = 0 := hy_snd
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, hy_snd', inner_zero_right, add_zero]
    exact Finset.sum_pos'
      (fun idx _ ↦ ProperCone.inner_nonneg_of_mem_psdCone (hz₀_pd idx).posSemidef (hy_psd idx))
      ⟨idx₀, Finset.mem_univ idx₀, hpos₀⟩
  refine ⟨z₀, hz₀_int, ?_⟩
  ext l; change slcConstraintEval4 spec l (ofConic4 z₀) = spec.q l
  rw [slcConstraintEval4_ofConic4_toConic4OfPsd, hlin l]

private lemma sum_tri_ite_val {n : ℕ} {i j : Fin n} (hij : i ≤ j) (f : Fin n → Fin n → ℝ) :
    (∑ a : Fin n, ∑ b ∈ Finset.Ici a,
      if a ≤ b then if a = i ∧ b = j then f a b else 0 else 0) = f i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;> simp_all [Finset.mem_Ici.mpr hij]
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma sum_tri_k_ite_val {n : ℕ} {i j : Fin n} (hij : i ≤ j) (k : Fin n)
    (f : Fin n → Fin n → Fin n → ℝ) : (∑ a : Fin n, ∑ b ∈ Finset.Ici a,
      if a ≤ b then ∑ c : Fin n, if (a = i ∧ b = j) ∧ c = k then f a b c else 0 else 0) =
      f i j k := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;> simp_all [Finset.mem_Ici.mpr hij]
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma sum_sq_ite_val {n : ℕ} (i j : Fin n) (f : Fin n → Fin n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, if a = i ∧ b = j then f a b else 0) = f i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;> simp_all
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma sum_sq_k_ite_val {n : ℕ} (i j k : Fin n) (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if (a = i ∧ b = j) ∧ c = k then f a b c else 0) =
      f i j k := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;> simp_all
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma sum_lin_ite_val {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∑ a : Fin n, if a = i then f a else 0) = f i := by rw [Finset.sum_eq_single i] <;> simp_all

private lemma sum_lin_k_ite_val {n : ℕ} (i k : Fin n) (f : Fin n → Fin n → ℝ) :
    (∑ a : Fin n, ∑ c : Fin n, if a = i ∧ c = k then f a c else 0) = f i k := by
  rw [Finset.sum_eq_single i] <;> simp_all

private lemma slcConstraintEval4_singleMat4 {n m : ℕ} (spec : SlcSpec4 n m) (l : Fin m)
    (idx : MatIdx4 n) (S : Matrix.SymmFrobenius (Fin n)) : slcConstraintEval4 spec l
      (ofConic4 (WithLp.toLp 2 (singleMat4 idx S, (0 : EuclideanSpace ℝ (FreeIdx4 n))))) =
    match idx with
    | .p4 p => (spec.Abar l p.1.1 p.1.2 * S.toMatrix).trace
    | .q4 p => (spec.Bbar l p.1 p.2 * S.toMatrix).trace
    | .t4 p => (spec.C l p.1.1 p.1.2 * S.toMatrix).trace
    | .p3 i => (spec.A l i * S.toMatrix).trace
    | .q3 i => (spec.B l i * S.toMatrix).trace
    | .p0 => (spec.Xi l * S.toMatrix).trace := by
  have hdot0 : ∀ (v : Fin n → ℝ), dotProduct v (fun _ ↦ (0 : ℝ)) = 0 := fun v ↦ by
    simp [dotProduct]
  dsimp [slcConstraintEval4, ofConic4, singleMat4]
  simp only [ite_self, hdot0, mul_zero, add_zero]
  have htri_one : ∀ (M : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (c : TriIdx n → MatIdx4 n) (p : TriIdx n), (∀ i j (h : i ≤ j),
        (M i j * (if c ⟨(i, j), h⟩ = idx then S else 0).toMatrix).trace =
        if i = p.1.1 ∧ j = p.1.2 then (M i j * S.toMatrix).trace else 0) →
      (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (M i j * (if h : i ≤ j then (if c ⟨(i, j), h⟩ = idx then S else 0).toMatrix
            else 0)).trace) = (M p.1.1 p.1.2 * S.toMatrix).trace := by
    intro M c p h1
    have hcongr : ∀ i : Fin n, (∑ j ∈ Finset.Ici i,
        (M i j * (if h : i ≤ j then (if c ⟨(i, j), h⟩ = idx then S else 0).toMatrix
            else 0)).trace) =
        ∑ j ∈ Finset.Ici i, if i ≤ j then
          if i = p.1.1 ∧ j = p.1.2 then (M i j * S.toMatrix).trace else 0 else 0 := by
      intro i; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have h := Finset.mem_Ici.mp hj; simp only [h, ↓reduceDIte, ↓reduceIte]; exact h1 i j h
    simp_rw [hcongr]; exact sum_tri_ite_val p.2 (fun i j ↦ (M i j * S.toMatrix).trace)
  have htri_ne : ∀ (p : TriIdx n) {i j : Fin n} (h : i ≤ j),
      ¬ (i = p.1.1 ∧ j = p.1.2) → (⟨(i, j), h⟩ : TriIdx n) ≠ p := fun p {i j} h hp h2 ↦
    hp ⟨congrArg (fun q : TriIdx n ↦ q.1.1) h2, congrArg (fun q : TriIdx n ↦ q.1.2) h2⟩
  cases idx with
  | p4 p =>
    simp only [reduceCtorEq, ↓reduceIte, dite_eq_ite, ite_self, map_zero, Matrix.mul_zero,
      Matrix.trace_zero, add_zero, Finset.sum_const_zero]
    exact htri_one (spec.Abar l) MatIdx4.p4 p fun i j h ↦ by
      by_cases hp : i = p.1.1 ∧ j = p.1.2
      · obtain ⟨rfl, rfl⟩ := hp; simp
      · simp [hp, htri_ne p h hp]
  | q4 p =>
    have hsq : ∀ i j : Fin n,
        (spec.Bbar l i j * (if MatIdx4.q4 (i, j) = .q4 p then S else 0).toMatrix).trace =
        if i = p.1 ∧ j = p.2 then (spec.Bbar l i j * S.toMatrix).trace else 0 := fun i j ↦ by
      by_cases hp : i = p.1 ∧ j = p.2
      · obtain ⟨rfl, rfl⟩ := hp; simp
      · have hne : (i, j) ≠ p := fun h2 ↦ hp ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
        simp [hp, hne]
    simp only [reduceCtorEq, ↓reduceIte, dite_eq_ite, ite_self, map_zero, Matrix.mul_zero,
      Matrix.trace_zero, add_zero, Finset.sum_const_zero, zero_add, hsq]
    exact sum_sq_ite_val p.1 p.2 (fun a b ↦ (spec.Bbar l a b * S.toMatrix).trace)
  | t4 p =>
    simp only [reduceCtorEq, ↓reduceIte, dite_eq_ite, ite_self, map_zero, Matrix.mul_zero,
      Matrix.trace_zero, add_zero, zero_add, Finset.sum_const_zero]
    exact htri_one (spec.C l) MatIdx4.t4 p fun i j h ↦ by
      by_cases hp : i = p.1.1 ∧ j = p.1.2
      · obtain ⟨rfl, rfl⟩ := hp; simp
      · simp [hp, htri_ne p h hp]
  | p3 i =>
    have hlin : ∀ a : Fin n,
        (spec.A l a * (if MatIdx4.p3 a = .p3 i then S else 0).toMatrix).trace =
        if a = i then (spec.A l a * S.toMatrix).trace else 0 := fun a ↦ by
      by_cases ha : a = i <;> simp [ha]
    simp only [reduceCtorEq, ↓reduceIte, dite_eq_ite, ite_self, map_zero, Matrix.mul_zero,
      Matrix.trace_zero, add_zero, Finset.sum_const_zero, zero_add, hlin]
    exact sum_lin_ite_val i (fun a ↦ (spec.A l a * S.toMatrix).trace)
  | q3 i =>
    have hlin : ∀ a : Fin n,
        (spec.B l a * (if MatIdx4.q3 a = .q3 i then S else 0).toMatrix).trace =
        if a = i then (spec.B l a * S.toMatrix).trace else 0 := fun a ↦ by
      by_cases ha : a = i <;> simp [ha]
    simp only [reduceCtorEq, ↓reduceIte, dite_eq_ite, ite_self, map_zero, Matrix.mul_zero,
      Matrix.trace_zero, add_zero, Finset.sum_const_zero, zero_add, hlin]
    exact sum_lin_ite_val i (fun a ↦ (spec.B l a * S.toMatrix).trace)
  | p0 => simp [reduceCtorEq]

private lemma arrowBlock_posSemidef_of_neg_trace_le {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {v₀ : Fin n → ℝ} {t₀ : ℝ}
    (hM : M.IsSymm) (ht₀ : 0 ≤ t₀) (hv₀ : t₀ = 0 → v₀ = 0)
    (hle : ∀ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef →
      t₀⁻¹ * dotProduct v₀ (P *ᵥ v₀) + (M * P).trace ≤ 0) :
    (arrowBlock (-M) v₀ t₀).PosSemidef := by
  rw [arrowBlock_posSemidef_iff_forall_trace_nonneg hM.neg ht₀ hv₀]; intro P hP
  have h1 := hle P hP; rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_sub, Matrix.trace_neg,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← dotProduct_mulVec_eq_trace_mul_vecMulVec, Matrix.trace_mul_comm P M] at *
  linarith

private lemma sum_mul_trace_mul {m n : ℕ} (lam : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (∑ l : Fin m, lam l * (A l * P).trace) = ((∑ l : Fin m, lam l • A l) * P).trace := by
  rw [Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma sum_mul_dotProduct {m n : ℕ} (lam : Fin m → ℝ)
    (c : Fin m → Fin n → ℝ) (r : Fin n → ℝ) :
    (∑ l : Fin m, lam l * dotProduct (c l) r) = dotProduct (∑ l : Fin m, lam l • c l) r := by
  rw [sum_dotProduct]; exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_dotProduct, smul_eq_mul]

private lemma sum_mul_mul_assoc {m : ℕ} (lam mu : Fin m → ℝ) (w : ℝ) :
    (∑ l : Fin m, lam l * (mu l * w)) = (∑ l : Fin m, lam l * mu l) * w := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm

private lemma dual_polar_iff_exists_dualInner4 {n m : ℕ} (spec : SlcSpec4 n m)
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    {V : Fin n → Fin n → Fin n → ℝ} (hDom : IsValidRptPoint4 x U V) (lam : Fin m → ℝ) :
    conicObjVec4 x U V +
      ∑ l : Fin m, lam l • (conicOp4 spec).adjoint (EuclideanSpace.single l 1) ∈
      ProperCone.polar (slcCone4 n) ↔
    ∃ Y R E, IsDualInnerFeasible4 spec x U V Y R E lam := by
  let w : ConicSpace4 n :=
    conicObjVec4 x U V + ∑ l : Fin m, lam l • (conicOp4 spec).adjoint (EuclideanSpace.single l 1)
  have hinner_w : ∀ u : ConicSpace4 n, inner ℝ u w =
      rptObj4 x U V (ofConic4 u) +
        ∑ l : Fin m, lam l * slcConstraintEval4 spec l (ofConic4 u) := by
    intro u; change inner ℝ u (conicObjVec4 x U V +
      ∑ l : Fin m, lam l • (conicOp4 spec).adjoint (EuclideanSpace.single l 1)) = _
    rw [inner_add_right, inner_sum, real_inner_comm (conicObjVec4 x U V) u,
      inner_conicObjVec4_eq_rptObj4]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    have heval : inner ℝ ((conicOp4 spec) u) (EuclideanSpace.single l (1 : ℝ)) =
        slcConstraintEval4 spec l (ofConic4 u) := by
      simp [conicOp4, EuclideanSpace.inner_single_right]
    rw [heval]
  rw [ProperCone.mem_polar_iff]; constructor
  · intro hpol
    refine ⟨⟨fun i j ↦ - ∑ l : Fin m, lam l • spec.Abar l i j,
             fun i ↦ - ∑ l : Fin m, lam l • spec.A l i, - ∑ l : Fin m, lam l • spec.Xi l⟩,
            ⟨fun i j ↦ - ∑ l : Fin m, lam l • spec.Bbar l i j,
             fun i ↦ - ∑ l : Fin m, lam l • spec.B l i⟩,
            fun i j ↦ - ∑ l : Fin m, lam l • spec.C l i j, ?_⟩
    have hfree : ∀ j : FreeIdx4 n,
        inner ℝ (WithLp.toLp 2 ((0 : MatSpace4 n), EuclideanSpace.single j (1 : ℝ))) w = 0 := by
      intro j
      have h1 := hpol (WithLp.toLp 2 ((0 : MatSpace4 n), EuclideanSpace.single j (1 : ℝ)))
        ⟨by rw [WithLp.toLp_fst]; exact (psdMatPiCone n).zero_mem, trivial⟩
      have h2 := hpol (WithLp.toLp 2 ((0 : MatSpace4 n), EuclideanSpace.single j (-1 : ℝ)))
        ⟨by rw [WithLp.toLp_fst]; exact (psdMatPiCone n).zero_mem, trivial⟩
      have hneg : WithLp.toLp 2 ((0 : MatSpace4 n), EuclideanSpace.single j (-1 : ℝ)) =
          -WithLp.toLp 2 ((0 : MatSpace4 n), EuclideanSpace.single j (1 : ℝ)) := by
        apply (WithLp.equiv 2 (MatSpace4 n × EuclideanSpace ℝ (FreeIdx4 n))).injective
        ext <;> simp [EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> ring
      rw [hneg, inner_neg_left, neg_nonpos] at h2; exact le_antisymm h1 h2
    have hmat : ∀ (idx : MatIdx4 n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef),
        inner ℝ ((WithLp.fst (conicObjVec4 x U V)).ofLp idx) (symmFrobOfPsd hP) +
        ∑ l : Fin m, lam l * slcConstraintEval4 spec l
          (ofConic4 (WithLp.toLp 2 (singleMat4 idx (symmFrobOfPsd hP), 0))) ≤ 0 := by
      intro idx P hP
      have hm := hpol (WithLp.toLp 2 (singleMat4 idx (symmFrobOfPsd hP),
          (0 : EuclideanSpace ℝ (FreeIdx4 n))))
        ⟨by
          rw [WithLp.toLp_fst]; intro idx'
          by_cases h : idx' = idx
          · subst h; rw [singleMat4_ofLp_self]; exact hP
          · rw [singleMat4_ofLp_of_ne h, map_zero]; exact Matrix.PosSemidef.zero, trivial⟩
      rw [inner_add_right, inner_sum] at hm
      have hobj : inner ℝ (WithLp.toLp 2 (singleMat4 idx (symmFrobOfPsd hP),
          (0 : EuclideanSpace ℝ (FreeIdx4 n)))) (conicObjVec4 x U V) =
          inner ℝ ((WithLp.fst (conicObjVec4 x U V)).ofLp idx) (symmFrobOfPsd hP) := by
        rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp]
        dsimp only
        rw [inner_zero_left, add_zero, PiLp.inner_apply, Finset.sum_eq_single idx]
        · rw [singleMat4_ofLp_self, real_inner_comm]; rfl
        · intro i _ hi; rw [singleMat4_ofLp_of_ne hi, inner_zero_left]
        · intro hi; exact False.elim (hi (Finset.mem_univ idx))
      have hadj : ∀ l : Fin m, inner ℝ (WithLp.toLp 2 (singleMat4 idx (symmFrobOfPsd hP),
          (0 : EuclideanSpace ℝ (FreeIdx4 n))))
          (lam l • (conicOp4 spec).adjoint (EuclideanSpace.single l 1)) =
          lam l * slcConstraintEval4 spec l
            (ofConic4 (WithLp.toLp 2 (singleMat4 idx (symmFrobOfPsd hP), 0))) := fun l ↦ by
        rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
        have heval : inner ℝ
            ((conicOp4 spec) (WithLp.toLp 2 (singleMat4 idx (symmFrobOfPsd hP),
              (0 : EuclideanSpace ℝ (FreeIdx4 n)))))
            (EuclideanSpace.single l (1 : ℝ)) =
            slcConstraintEval4 spec l
              (ofConic4 (WithLp.toLp 2 (singleMat4 idx (symmFrobOfPsd hP), 0))) := by
          simp [conicOp4, EuclideanSpace.inner_single_right]
        rw [heval]
      rw [hobj] at hm; simp_rw [hadj] at hm; exact hm
    have hsymm_sum : ∀ (M : Fin m → Matrix (Fin n) (Fin n) ℝ),
        (∀ l, (M l).IsSymm) → (∑ l : Fin m, lam l • M l).IsSymm := fun M hM ↦
      Matrix.IsSymm.ext fun a b ↦ by simp [Matrix.sum_apply, (hM _).apply]
    have hmat_arrow : ∀ (idx : MatIdx4 n) (M : Matrix (Fin n) (Fin n) ℝ)
        (v₀ : Fin n → ℝ) (t₀ : ℝ), M.IsSymm → 0 ≤ t₀ → (t₀ = 0 → v₀ = 0) →
        (∀ (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef),
          inner ℝ ((conicObjVec4 x U V).fst.ofLp idx) (symmFrobOfPsd hP) +
          ∑ l : Fin m, lam l * slcConstraintEval4 spec l
            (ofConic4 (WithLp.toLp 2 (singleMat4 idx (symmFrobOfPsd hP), 0))) =
          t₀⁻¹ * dotProduct v₀ (P *ᵥ v₀) + (M * P).trace) →
        (arrowBlock (-M) v₀ t₀).PosSemidef := fun idx M v₀ t₀ hM ht₀ hv₀ heq ↦
      arrowBlock_posSemidef_of_neg_trace_le hM ht₀ hv₀ fun P hP ↦ by
        rw [← heq P hP]; exact hmat idx P hP
    have hsimp_mat : ∀ (w₀ : Fin n → ℝ) (t₀ : ℝ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
        (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef),
        inner ℝ (Matrix.SymmFrobenius.ofIsSymm (t₀⁻¹ • Matrix.vecMulVec w₀ w₀)
          (by ext a b; simp [Matrix.vecMulVec_apply, mul_comm])) (symmFrobOfPsd hP) +
        ∑ l : Fin m, lam l * (A l * (symmFrobOfPsd hP).toMatrix).trace =
        t₀⁻¹ * dotProduct w₀ (P *ᵥ w₀) + ((∑ l : Fin m, lam l • A l) * P).trace :=
      fun w₀ t₀ A P hP ↦ by
        have h1 : (Matrix.SymmFrobenius.ofIsSymm (t₀⁻¹ • Matrix.vecMulVec w₀ w₀)
            (by ext a b; simp [Matrix.vecMulVec_apply, mul_comm])).toMatrix =
            t₀⁻¹ • Matrix.vecMulVec w₀ w₀ := rfl
        have h2 : (symmFrobOfPsd hP).toMatrix = P := rfl
        rw [Matrix.SymmFrobenius.inner_eq_trace_mul, h1, h2, sum_mul_trace_mul,
          Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Matrix.trace_mul_comm (Matrix.vecMulVec w₀ w₀) P,
          ← dotProduct_mulVec_eq_trace_mul_vecMulVec]
    refine ⟨fun i j h ↦ (hsymm_sum _ fun l ↦ (spec.symm l).1 i j h).neg,
      fun i j ↦ (hsymm_sum _ fun l ↦ (spec.symm l).2.1 i j).neg,
      fun i j h ↦ (hsymm_sum _ fun l ↦ (spec.symm l).2.2.1 i j h).neg,
      fun i ↦ (hsymm_sum _ fun l ↦ (spec.symm l).2.2.2.1 i).neg,
      fun i ↦ (hsymm_sum _ fun l ↦ (spec.symm l).2.2.2.2.1 i).neg,
      (hsymm_sum _ fun l ↦ (spec.symm l).2.2.2.2.2).neg,
      fun _ _ _ ↦ by simp only [neg_add_cancel, neg_zero]; exact Matrix.PosSemidef.zero,
      fun _ _ ↦ by simp only [neg_add_cancel, neg_zero]; exact Matrix.PosSemidef.zero,
      fun _ _ _ ↦ by simp only [neg_add_cancel, neg_zero]; exact Matrix.PosSemidef.zero,
      fun _ ↦ by simp only [neg_add_cancel, neg_zero]; exact Matrix.PosSemidef.zero,
      fun _ ↦ by simp only [neg_add_cancel, neg_zero]; exact Matrix.PosSemidef.zero,
      by simp only [neg_add_cancel, neg_zero]; exact Matrix.PosSemidef.zero,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; ext k; have hk := hfree (.r4 ⟨(i, j), hij⟩ k); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, dotProduct, sum_tri_k_ite_val hij k] using hk
    · intro i j; ext k; have hk := hfree (.f4 (i, j) k); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, dotProduct, sum_sq_k_ite_val i j k] using hk
    · intro i j hij; ext k; have hk := hfree (.h4 ⟨(i, j), hij⟩ k); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, dotProduct, sum_tri_k_ite_val hij k] using hk
    · intro i; ext k; have hk := hfree (.r3 i k); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, dotProduct, sum_lin_k_ite_val i k (fun a c ↦ U a c),
        sum_lin_k_ite_val i k] using hk
    · intro i; ext k; have hk := hfree (.f3 i k); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, dotProduct, sum_lin_k_ite_val i k] using hk
    · ext k; have hk := hfree (.r0 k); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, dotProduct] using hk
    · intro i j hij; have hk := hfree (.w4 ⟨(i, j), hij⟩); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, mul_comm, sum_tri_ite_val hij (fun a b ↦ U a b),
        sum_tri_ite_val hij] using hk
    · intro i j; have hk := hfree (.g4 (i, j)); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, mul_comm, sum_sq_ite_val i j] using hk
    · intro i j hij; have hk := hfree (.s4 ⟨(i, j), hij⟩); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, mul_comm, sum_tri_ite_val hij] using hk
    · intro i; have hk := hfree (.w3 i); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, mul_comm] using hk
    · intro i; have hk := hfree (.g3 i); rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd, mul_comm] using hk
    · have hk := hfree .w0; rw [hinner_w] at hk
      simpa [ofConic4, rptObj4, rpt4Deg3Part, slcConstraintEval4, WithLp.toLp_fst,
        WithLp.toLp_snd] using hk
    · intro i j hij; exact hmat_arrow (.p4 ⟨(i, j), hij⟩) _ _ _
        (hsymm_sum _ fun l ↦ (spec.symm l).1 i j hij) (hDom.1 i j hij).1 (hDom.1 i j hij).2
        fun P hP ↦ by
          simp only [slcConstraintEval4_singleMat4, conicObjVec4, WithLp.toLp_fst,
            WithLp.ofLp_toLp]
          exact hsimp_mat _ _ _ P hP
    · intro i j; exact hmat_arrow (.q4 (i, j)) _ _ _ (hsymm_sum _ fun l ↦ (spec.symm l).2.1 i j)
        (hDom.2.1 i j).1 (hDom.2.1 i j).2 fun P hP ↦ by
        simp only [slcConstraintEval4_singleMat4, conicObjVec4, WithLp.toLp_fst, WithLp.ofLp_toLp]
        exact hsimp_mat _ _ _ P hP
    · intro i j hij; exact hmat_arrow (.t4 ⟨(i, j), hij⟩) _ _ _
        (hsymm_sum _ fun l ↦ (spec.symm l).2.2.1 i j hij)
        (hDom.2.2.1 i j hij).1 (hDom.2.2.1 i j hij).2 fun P hP ↦ by
        simp only [slcConstraintEval4_singleMat4, conicObjVec4, WithLp.toLp_fst, WithLp.ofLp_toLp]
        exact hsimp_mat _ _ _ P hP
    · intro i; exact hmat_arrow (.p3 i) _ _ _ (hsymm_sum _ fun l ↦ (spec.symm l).2.2.2.1 i)
        (hDom.2.2.2.1 i).1 (hDom.2.2.2.1 i).2 fun P hP ↦ by
        simp only [slcConstraintEval4_singleMat4, conicObjVec4, WithLp.toLp_fst, WithLp.ofLp_toLp]
        exact hsimp_mat _ _ _ P hP
    · intro i; exact hmat_arrow (.q3 i) _ _ _ (hsymm_sum _ fun l ↦ (spec.symm l).2.2.2.2.1 i)
        (hDom.2.2.2.2 i).1 (hDom.2.2.2.2 i).2 fun P hP ↦ by
        simp only [slcConstraintEval4_singleMat4, conicObjVec4, WithLp.toLp_fst, WithLp.ofLp_toLp]
        exact hsimp_mat _ _ _ P hP
    · exact hmat_arrow .p0 _ x 1 (hsymm_sum _ fun l ↦ (spec.symm l).2.2.2.2.2)
        zero_le_one (by norm_num) fun P hP ↦ by
        have h := hsimp_mat x 1⁻¹ spec.Xi P hP
        simp only [inv_one, one_mul, slcConstraintEval4_singleMat4, conicObjVec4,
          WithLp.toLp_fst, WithLp.ofLp_toLp] at h ⊢
        exact h
  · rintro ⟨Y, R, E, hYijS, hRijS, hES, hYiS, hRiS, hYtopS,
      h12a, h12b, h12c, h12d, h12e, h12f, h12g, h12h, h12i, h6d, h6e, h6f,
      h12j, h12k, h12l, h6g, h6h, h6i, h12m, h12n, h12o, h6j, h6k, h6l⟩ u huK
    rw [hinner_w]
    have htr_le : ∀ {P M Y₀ : Matrix (Fin n) (Fin n) ℝ} {v₀ : Fin n → ℝ} {t₀ : ℝ},
        P.PosSemidef → Y₀.IsSymm → (arrowBlock Y₀ v₀ t₀).PosSemidef →
        (-(Y₀ + M)).PosSemidef → 0 ≤ t₀ → (t₀ = 0 → v₀ = 0) →
        t₀⁻¹ * dotProduct v₀ (P *ᵥ v₀) + (M * P).trace ≤ 0 := by
      intro P M Y₀ v₀ t₀ hP hY₀ hArr hNeg ht₀ hv₀
      have h1 := (arrowBlock_posSemidef_iff_forall_trace_nonneg hY₀ ht₀ hv₀).mp hArr P hP
      have h2 := hP.trace_mul_nonneg hNeg
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← dotProduct_mulVec_eq_trace_mul_vecMulVec] at h1
      rw [Matrix.mul_neg, Matrix.mul_add, Matrix.trace_neg, Matrix.trace_add,
        Matrix.trace_mul_comm P M] at h2
      linarith
    have hdot_eq0 : ∀ (v₁ v₂ r₀ : Fin n → ℝ), v₁ + v₂ = 0 →
        dotProduct r₀ v₁ + dotProduct v₂ r₀ = 0 := fun v₁ v₂ r₀ hv ↦ by
      rw [eq_neg_of_add_eq_zero_right hv, neg_dotProduct, dotProduct_comm r₀ v₁, add_neg_cancel]
    have hscal_eq0 : ∀ (a b w₀ : ℝ), a + b = 0 → w₀ * a + b * w₀ = 0 := fun a b w₀ hab ↦ by
      linear_combination w₀ * hab
    have hswap1 : ∀ (f : Fin m → Fin n → ℝ),
        (∑ l : Fin m, lam l * ∑ i : Fin n, f l i) = ∑ i : Fin n, ∑ l : Fin m, lam l * f l i :=
      fun _ ↦ by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have hswap2 : ∀ (t : Fin n → Finset (Fin n)) (f : Fin m → Fin n → Fin n → ℝ),
        (∑ l : Fin m, lam l * ∑ i : Fin n, ∑ j ∈ t i, f l i j) =
        ∑ i : Fin n, ∑ j ∈ t i, ∑ l : Fin m, lam l * f l i j := fun _ _ ↦ by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp only [slcConstraintEval4, mul_add, Finset.sum_add_distrib]
    rw [hswap2, hswap2, hswap2, hswap2, hswap2, hswap2, hswap2, hswap2, hswap2,
      hswap1, hswap1, hswap1, hswap1, hswap1, hswap1]
    simp_rw [sum_mul_trace_mul, sum_mul_dotProduct, sum_mul_mul_assoc]
    dsimp [rptObj4, rpt4Deg3Part, ofConic4]
    have hG1 : ∀ (i j : Fin n) (hij : i ≤ j),
        ((U i j)⁻¹ * dotProduct (V i j) ((u.fst.ofLp (.p4 ⟨(i, j), hij⟩)).toMatrix *ᵥ V i j) +
          dotProduct (fun k ↦ u.snd.ofLp (.r4 ⟨(i, j), hij⟩ k)) (V i j) +
          u.snd.ofLp (.w4 ⟨(i, j), hij⟩) * U i j) +
        ((1 - x i - x j + U i j)⁻¹ * dotProduct (theta4 x U V i j)
            ((u.fst.ofLp (.t4 ⟨(i, j), hij⟩)).toMatrix *ᵥ theta4 x U V i j) +
          dotProduct (fun k ↦ u.snd.ofLp (.h4 ⟨(i, j), hij⟩ k)) (theta4 x U V i j) +
          u.snd.ofLp (.s4 ⟨(i, j), hij⟩) * (1 - x i - x j + U i j)) +
        (((∑ l : Fin m, lam l • spec.Abar l i j) *
            (u.fst.ofLp (.p4 ⟨(i, j), hij⟩)).toMatrix).trace +
         ((∑ l : Fin m, lam l • spec.C l i j) *
            (u.fst.ofLp (.t4 ⟨(i, j), hij⟩)).toMatrix).trace +
         dotProduct (∑ l : Fin m, lam l • spec.c4 l i j)
           (fun k ↦ u.snd.ofLp (.r4 ⟨(i, j), hij⟩ k)) +
         dotProduct (∑ l : Fin m, lam l • spec.e4 l i j)
           (fun k ↦ u.snd.ofLp (.h4 ⟨(i, j), hij⟩ k)) +
         (∑ l : Fin m, lam l * spec.mu4 l i j) * u.snd.ofLp (.w4 ⟨(i, j), hij⟩) +
         (∑ l : Fin m, lam l * spec.xi4 l i j) * u.snd.ofLp (.s4 ⟨(i, j), hij⟩)) ≤ 0 :=
      fun i j hij ↦ by
        linarith [htr_le (huK.1 (.p4 ⟨(i, j), hij⟩)) (hYijS i j hij) (h12m i j hij) (h12a i j hij)
            (hDom.1 i j hij).1 (hDom.1 i j hij).2,
          htr_le (huK.1 (.t4 ⟨(i, j), hij⟩)) (hES i j hij) (h12o i j hij) (h12c i j hij)
            (hDom.2.2.1 i j hij).1 (hDom.2.2.1 i j hij).2,
          hdot_eq0 (V i j) _ (fun k ↦ u.snd.ofLp (.r4 ⟨(i, j), hij⟩ k)) (h12g i j hij),
          hdot_eq0 (theta4 x U V i j) _ (fun k ↦ u.snd.ofLp (.h4 ⟨(i, j), hij⟩ k)) (h12i i j hij),
          hscal_eq0 _ _ (u.snd.ofLp (.w4 ⟨(i, j), hij⟩)) (h12j i j hij),
          hscal_eq0 _ _ (u.snd.ofLp (.s4 ⟨(i, j), hij⟩)) (h12l i j hij)]
    have hG2 : ∀ i j : Fin n, ((x i - U i j)⁻¹ *
            dotProduct (U i - V i j) ((u.fst.ofLp (.q4 (i, j))).toMatrix *ᵥ (U i - V i j)) +
          dotProduct (fun k ↦ u.snd.ofLp (.f4 (i, j) k)) (U i - V i j) +
          u.snd.ofLp (.g4 (i, j)) * (x i - U i j)) +
        (((∑ l : Fin m, lam l • spec.Bbar l i j) * (u.fst.ofLp (.q4 (i, j))).toMatrix).trace +
         dotProduct (∑ l : Fin m, lam l • spec.d4 l i j) (fun k ↦ u.snd.ofLp (.f4 (i, j) k)) +
         (∑ l : Fin m, lam l * spec.nu4 l i j) * u.snd.ofLp (.g4 (i, j))) ≤ 0 := fun i j ↦ by
      linarith [htr_le (huK.1 (.q4 (i, j))) (hRijS i j) (h12n i j) (h12b i j)
          (hDom.2.1 i j).1 (hDom.2.1 i j).2,
        hdot_eq0 (U i - V i j) _ (fun k ↦ u.snd.ofLp (.f4 (i, j) k)) (h12h i j),
        hscal_eq0 _ _ (u.snd.ofLp (.g4 (i, j))) (h12k i j)]
    have hG3 : ∀ i : Fin n, ((x i)⁻¹ * dotProduct (U i) ((u.fst.ofLp (.p3 i)).toMatrix *ᵥ U i) +
          dotProduct (fun k ↦ u.snd.ofLp (.r3 i k)) (U i) + u.snd.ofLp (.w3 i) * x i) +
        ((1 - x i)⁻¹ * dotProduct (x - U i) ((u.fst.ofLp (.q3 i)).toMatrix *ᵥ (x - U i)) +
          dotProduct (fun k ↦ u.snd.ofLp (.f3 i k)) (x - U i) + u.snd.ofLp (.g3 i) * (1 - x i)) +
        (((∑ l : Fin m, lam l • spec.A l i) * (u.fst.ofLp (.p3 i)).toMatrix).trace +
         ((∑ l : Fin m, lam l • spec.B l i) * (u.fst.ofLp (.q3 i)).toMatrix).trace +
         dotProduct (∑ l : Fin m, lam l • spec.c3 l i) (fun k ↦ u.snd.ofLp (.r3 i k)) +
         dotProduct (∑ l : Fin m, lam l • spec.d3 l i) (fun k ↦ u.snd.ofLp (.f3 i k)) +
         (∑ l : Fin m, lam l * spec.mu3 l i) * u.snd.ofLp (.w3 i) +
         (∑ l : Fin m, lam l * spec.nu3 l i) * u.snd.ofLp (.g3 i)) ≤ 0 := fun i ↦ by
      linarith [htr_le (huK.1 (.p3 i)) (hYiS i) (h6j i) (h12d i)
          (hDom.2.2.2.1 i).1 (hDom.2.2.2.1 i).2,
        htr_le (huK.1 (.q3 i)) (hRiS i) (h6k i) (h12e i)
          (hDom.2.2.2.2 i).1 (hDom.2.2.2.2 i).2,
        hdot_eq0 (U i) _ (fun k ↦ u.snd.ofLp (.r3 i k)) (h6d i),
        hdot_eq0 (x - U i) _ (fun k ↦ u.snd.ofLp (.f3 i k)) (h6e i),
        hscal_eq0 _ _ (u.snd.ofLp (.w3 i)) (h6g i),
        hscal_eq0 _ _ (u.snd.ofLp (.g3 i)) (h6h i)]
    have hp0 := htr_le (huK.1 .p0) hYtopS h6l h12f zero_le_one (by norm_num)
    rw [inv_one, one_mul] at hp0
    have hw0 : u.snd.ofLp .w0 + (∑ l : Fin m, lam l * spec.gamma l) * u.snd.ofLp .w0 = 0 := by
      linear_combination u.snd.ofLp .w0 * h6i
    have hS1 : (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (((U i j)⁻¹ * dotProduct (V i j) ((if h : i ≤ j then
              ((WithLp.fst u).ofLp (.p4 ⟨(i, j), h⟩)).toMatrix else 0) *ᵥ V i j) +
          dotProduct (fun k ↦ if h : i ≤ j then (WithLp.snd u).ofLp (.r4 ⟨(i, j), h⟩ k) else 0)
            (V i j) +
          (if h : i ≤ j then (WithLp.snd u).ofLp (.w4 ⟨(i, j), h⟩) else 0) * U i j) +
        ((1 - x i - x j + U i j)⁻¹ *
          dotProduct (theta4 x U V i j)
            ((if h : i ≤ j then ((WithLp.fst u).ofLp (.t4 ⟨(i, j), h⟩)).toMatrix else 0) *ᵥ
              theta4 x U V i j) +
          dotProduct (fun k ↦ if h : i ≤ j then (WithLp.snd u).ofLp (.h4 ⟨(i, j), h⟩ k) else 0)
            (theta4 x U V i j) +
          (if h : i ≤ j then (WithLp.snd u).ofLp (.s4 ⟨(i, j), h⟩) else 0) *
            (1 - x i - x j + U i j)) +
        (((∑ l : Fin m, lam l • spec.Abar l i j) *
            (if h : i ≤ j then ((WithLp.fst u).ofLp (.p4 ⟨(i, j), h⟩)).toMatrix else 0)).trace +
         ((∑ l : Fin m, lam l • spec.C l i j) *
            (if h : i ≤ j then ((WithLp.fst u).ofLp (.t4 ⟨(i, j), h⟩)).toMatrix else 0)).trace +
         dotProduct (∑ l : Fin m, lam l • spec.c4 l i j)
            (fun k ↦ if h : i ≤ j then (WithLp.snd u).ofLp (.r4 ⟨(i, j), h⟩ k) else 0) +
         dotProduct (∑ l : Fin m, lam l • spec.e4 l i j)
            (fun k ↦ if h : i ≤ j then (WithLp.snd u).ofLp (.h4 ⟨(i, j), h⟩ k) else 0) +
         (∑ l : Fin m, lam l * spec.mu4 l i j) *
            (if h : i ≤ j then (WithLp.snd u).ofLp (.w4 ⟨(i, j), h⟩) else 0) +
         (∑ l : Fin m, lam l * spec.xi4 l i j) *
            (if h : i ≤ j then (WithLp.snd u).ofLp (.s4 ⟨(i, j), h⟩) else 0)))) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦ by
        have hij := Finset.mem_Ici.mp hj
        simpa only [hij, ↓reduceDIte] using hG1 i j hij
    have hS2 := Finset.sum_nonpos (s := Finset.univ) fun i _ ↦
      Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ hG2 i j
    have hS3 := Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hG3 i
    simp only [Finset.sum_add_distrib] at hS1 hS2 hS3 ⊢
    linarith [hdot_eq0 x _ (fun k ↦ (WithLp.snd u).ofLp (.r0 k)) h6f]

private lemma weak_duality_degree4 {n m : ℕ} (spec : SlcSpec4 n m)
    {Z : SlcParams4 n} (hZ : IsValidSlc4 spec Z)
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Fin n → Fin n → ℝ}
    (hDom : IsValidRptPoint4 x U V)
    {Y : DualY4 n} {R : DualR4 n} {E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin m → ℝ} (hInner : IsDualInnerFeasible4 spec x U V Y R E lam) :
    rptObj4 x U V Z ≤ - ∑ l : Fin m, lam l * spec.q l := by
  obtain ⟨hPij, hQij, hTij, hPi, hQi, hP', hlin⟩ := hZ
  let z := toConic4OfPsd Z hPij hQij hTij hPi hQi hP'
  have hzK := toConic4OfPsd_mem_slcCone4 Z hPij hQij hTij hPi hQi hP'
  have hpol := (dual_polar_iff_exists_dualInner4 spec hDom lam).mpr ⟨Y, R, E, hInner⟩
  have hin := ProperCone.mem_polar_iff.mp hpol z hzK
  rw [inner_add_right, inner_sum, real_inner_comm (conicObjVec4 x U V) z,
    inner_conicObjVec4_eq_rptObj4, rptObj4_ofConic4_toConic4OfPsd] at hin
  have hadj : ∀ l : Fin m,
      inner ℝ z (lam l • (conicOp4 spec).adjoint (EuclideanSpace.single l 1)) =
        lam l * spec.q l := fun l ↦ by
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    have heval : inner ℝ ((conicOp4 spec) z) (EuclideanSpace.single l (1 : ℝ)) =
        slcConstraintEval4 spec l (ofConic4 z) := by
      simp [conicOp4, EuclideanSpace.inner_single_right]
    rw [heval, slcConstraintEval4_ofConic4_toConic4OfPsd, hlin l]
  simp_rw [hadj] at hin
  linarith

/-- **Inner conic–SDP strong duality for degree-4 RPT**: For any point $(\boldsymbol{x},
\boldsymbol{U}, \boldsymbol{V})$ in the RPT domain (`IsValidRptPoint4`), under primal Slater
strict feasibility `HasSlaterSlc4 spec` and boundedness of the inner maximization over
$\mathcal{V}$, there exist dual multipliers $(\boldsymbol{Y}^*, \boldsymbol{R}^*,
\boldsymbol{E}^*, \boldsymbol{\lambda}^*)$ satisfying `(12a)–(12n)` + `(6a)–(6l)` such that
$$
\sup_{\boldsymbol{Z} \in \mathcal{V}} g_4(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{V},
\boldsymbol{Z}) = -\sum_{l=1}^m \lambda_l^* q_l = \inf -\sum_{l=1}^m \lambda_l q_l.
$$ -/
theorem inner_max_eq_sdp_dual_degree4 {n m : ℕ} (spec : SlcSpec4 n m)
    (hSlater : HasSlaterSlc4 spec) {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    {V : Fin n → Fin n → Fin n → ℝ} (hDom : IsValidRptPoint4 x U V)
    (hBdd : BddAbove {rptObj4 x U V Z | (Z : SlcParams4 n) (_ : IsValidSlc4 spec Z)}) :
    ∃ (Y : DualY4 n) (R : DualR4 n) (E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
      (lam : Fin m → ℝ), IsDualInnerFeasible4 spec x U V Y R E lam ∧
      innerSup4 spec x U V = - ∑ l : Fin m, lam l * spec.q l ∧
      sdpDualInf4 spec x U V = - ∑ l : Fin m, lam l * spec.q l := by
  let K := slcCone4 n; let A := conicOp4 spec
  let b := (WithLp.equiv 2 (Fin m → ℝ)).symm spec.q; let c := conicObjVec4 x U V
  have hSlaterK : K.HasPrimalSlater A b := hasSlaterSlc4_to_primalSlater hSlater
  have hSetEq := obj_set_eq_conic_set spec x U V
  have hBddK : BddAbove {inner ℝ c z | (z : ConicSpace4 n) (_ : z ∈ K) (_ : A z = b)} := by
    rwa [← hSetEq]
  have hDualNonempty : ∃ lam : Fin m → ℝ,
      c + ∑ l : Fin m, lam l • A.adjoint (EuclideanSpace.single l 1) ∈ ProperCone.polar K := by
    obtain ⟨M, hM⟩ := hBddK
    have hbot : ⊥ < K.primalOptVal A b (-c) := by
      refine lt_of_lt_of_le (EReal.bot_lt_coe (-M))
        (K.le_primalOptVal_iff.mpr fun z ⟨hzK, hzA⟩ ↦ ?_)
      rw [EReal.coe_le_coe_iff, inner_neg_left]; linarith [hM ⟨z, hzK, hzA, rfl⟩]
    obtain ⟨y₀, hy₀, _⟩ := hSlaterK.exists_isDualOptimal_of_bot_lt_primalOptVal hbot
    refine ⟨y₀.ofLp, ?_⟩; have hy₀_mem : y₀ ∈ K.dualFeasible A (-c) := hy₀.1
    have hvec : y₀ = ∑ l : Fin m, y₀.ofLp l • EuclideanSpace.single l (1 : ℝ) := by
      ext l; simp [EuclideanSpace.single, Pi.single_apply]
    have hadj : A.adjoint y₀ =
        ∑ l : Fin m, y₀.ofLp l • A.adjoint (EuclideanSpace.single l 1) := by
      conv_lhs => rw [hvec]; rw [map_sum]; simp only [map_smul]
    rw [ProperCone.mem_polar_iff]; intro z hzK
    have h1 := ProperCone.mem_innerDual.mp hy₀_mem hzK
    rw [inner_sub_right, inner_neg_right, hadj] at h1; rw [inner_add_right]; linarith
  obtain ⟨lamStar, hlamStar, hsSup, hsInf⟩ :=
    conic_max_sSup_eq_dual_sInf K A b c hSlaterK hDualNonempty
  obtain ⟨Y, R, E, hDualFeas⟩ := (dual_polar_iff_exists_dualInner4 spec hDom lamStar).mp hlamStar
  have hb_apply : ∀ l : Fin m, b.ofLp l = spec.q l := fun _ ↦ rfl
  simp_rw [hb_apply] at hsSup hsInf
  have hsInf_eq : sdpDualInf4 spec x U V = - ∑ l : Fin m, lamStar l * spec.q l := by
    have hset : {- ∑ l : Fin m, lam l * spec.q l | (lam : Fin m → ℝ)
          (_ : ∃ Y R E, IsDualInnerFeasible4 spec x U V Y R E lam)} =
        {- ∑ l : Fin m, lam l * spec.q l | (lam : Fin m → ℝ)
          (_ : c + ∑ l : Fin m, lam l • A.adjoint (EuclideanSpace.single l 1) ∈
            ProperCone.polar K)} := by
      ext v; simp only [Set.mem_ofPred_eq]; constructor
      · rintro ⟨lam, hE, rfl⟩
        exact ⟨lam, (dual_polar_iff_exists_dualInner4 spec hDom lam).mpr hE, rfl⟩
      · rintro ⟨lam, hP, rfl⟩
        exact ⟨lam, (dual_polar_iff_exists_dualInner4 spec hDom lam).mp hP, rfl⟩
    dsimp [sdpDualInf4]; rw [hset]; exact hsInf
  refine ⟨Y, R, E, lamStar, hDualFeas, ?_, hsInf_eq⟩; dsimp [innerSup4]; rw [hSetEq]; exact hsSup

/-- **Theorem 5 (`\label{thm:reformulation_degree4}`)**: Over an RPT feasible region
$\overline{\mathcal{X}}$ contained in the RPT domain (`IsValidRptPoint4`), under primal
Slater strict feasibility `HasSlaterSlc4 spec` and boundedness of the inner maximization over
$\mathcal{V}$, $(\boldsymbol{x}^*, \boldsymbol{U}^*, \boldsymbol{V}^*)$ is an optimal solution
of the minimax problem `\eqref{eq:minmaxproblem_degree4}` if and only if there exist
$(\boldsymbol{Y}^*, \boldsymbol{R}^*, \boldsymbol{E}^*, \boldsymbol{\lambda}^*)$ such that
$(\boldsymbol{x}^*, \boldsymbol{U}^*, \boldsymbol{V}^*, \boldsymbol{Y}^*, \boldsymbol{R}^*,
\boldsymbol{E}^*, \boldsymbol{\lambda}^*)$ is an optimal solution of the SDP `(12a)–(12o)`. -/
theorem reformulation_degree4 {n m : ℕ} (spec : SlcSpec4 n m)
    (Xbar : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → ℝ)))
    (hDomain : ∀ x U V, (x, U, V) ∈ Xbar → IsValidRptPoint4 x U V) (hSlater : HasSlaterSlc4 spec)
    (hBdd : ∀ x U V, (x, U, V) ∈ Xbar →
      BddAbove {rptObj4 x U V Z | (Z : SlcParams4 n) (_ : IsValidSlc4 spec Z)})
    (xStar : Fin n → ℝ) (UStar : Matrix (Fin n) (Fin n) ℝ) (VStar : Fin n → Fin n → Fin n → ℝ) :
    ((xStar, UStar, VStar) ∈ Xbar ∧
      ∀ x U V, (x, U, V) ∈ Xbar → innerSup4 spec xStar UStar VStar ≤ innerSup4 spec x U V) ↔
    ∃ (YStar : DualY4 n) (RStar : DualR4 n)
      (EStar : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) (lamStar : Fin m → ℝ),
      IsDualFeasible4 spec Xbar xStar UStar VStar YStar RStar EStar lamStar ∧
      ∀ x U V Y R E lam, IsDualFeasible4 spec Xbar x U V Y R E lam →
        - ∑ l : Fin m, lamStar l * spec.q l ≤ - ∑ l : Fin m, lam l * spec.q l := by
  have ⟨Z₀, hPij₀, hQij₀, hTij₀, hPi₀, hQi₀, hP'₀, hlin₀⟩ := hSlater
  have hZ₀ : IsValidSlc4 spec Z₀ :=
    ⟨fun i j h ↦ (hPij₀ i j h).posSemidef, fun i j ↦ (hQij₀ i j).posSemidef,
     fun i j h ↦ (hTij₀ i j h).posSemidef, fun i ↦ (hPi₀ i).posSemidef,
     fun i ↦ (hQi₀ i).posSemidef, hP'₀.posSemidef, hlin₀⟩
  have hcsInf_le : ∀ {x U V Y R E lam}
      (_hDom : IsValidRptPoint4 x U V)
      (_hInner : IsDualInnerFeasible4 spec x U V Y R E lam),
      sdpDualInf4 spec x U V ≤ - ∑ l : Fin m, lam l * spec.q l := by
    intro x U V Y R E lam hDom hInner
    have hBddDual : BddBelow {- ∑ l : Fin m, lam' l * spec.q l | (lam' : Fin m → ℝ)
        (_ : ∃ Y' R' E', IsDualInnerFeasible4 spec x U V Y' R' E' lam')} :=
      ⟨rptObj4 x U V Z₀, by
        rintro _ ⟨lam', ⟨Y', R', E', hInner'⟩, rfl⟩
        exact weak_duality_degree4 spec hZ₀ hDom hInner'⟩
    exact csInf_le hBddDual ⟨lam, ⟨Y, R, E, hInner⟩, rfl⟩
  constructor
  · rintro ⟨hxStarMem, hxStarMin⟩
    obtain ⟨YStar, RStar, EStar, lamStar, hInnerFeas, hsSupStar, _⟩ :=
      inner_max_eq_sdp_dual_degree4 spec hSlater (hDomain xStar UStar VStar hxStarMem)
        (hBdd xStar UStar VStar hxStarMem)
    refine ⟨YStar, RStar, EStar, lamStar, ⟨hInnerFeas, hxStarMem⟩, fun x U V Y R E lam hFeas ↦ ?_⟩
    obtain ⟨Y', R', E', lam', _, hsSup, hsInf⟩ :=
      inner_max_eq_sdp_dual_degree4 spec hSlater (hDomain x U V hFeas.2) (hBdd x U V hFeas.2)
    have hle_inf := hcsInf_le (hDomain x U V hFeas.2) hFeas.1
    have hmin := hxStarMin x U V hFeas.2
    linarith
  · rintro ⟨YStar, RStar, EStar, lamStar, ⟨hInnerStar, hxStarMem⟩, hOptSdp⟩
    obtain ⟨Y', R', E', lam', hInner', hsSup', hsInf'⟩ :=
      inner_max_eq_sdp_dual_degree4 spec hSlater (hDomain xStar UStar VStar hxStarMem)
        (hBdd xStar UStar VStar hxStarMem)
    have hle_star : - ∑ l : Fin m, lamStar l * spec.q l ≤ innerSup4 spec xStar UStar VStar := by
      rw [hsSup']; exact hOptSdp xStar UStar VStar Y' R' E' lam' ⟨hInner', hxStarMem⟩
    have hge_star : innerSup4 spec xStar UStar VStar ≤ - ∑ l : Fin m, lamStar l * spec.q l := by
      linarith [hcsInf_le (hDomain xStar UStar VStar hxStarMem) hInnerStar]
    have heq_star : innerSup4 spec xStar UStar VStar = - ∑ l : Fin m, lamStar l * spec.q l :=
      le_antisymm hge_star hle_star
    refine ⟨hxStarMem, fun x U V hxMem ↦ ?_⟩
    obtain ⟨Y, R, E, lam, hInner, hsSup, _⟩ :=
      inner_max_eq_sdp_dual_degree4 spec hSlater (hDomain x U V hxMem) (hBdd x U V hxMem)
    have hopt := hOptSdp x U V Y R E lam ⟨hInner, hxMem⟩; linarith

end Papers.arxiv_2507_02120
