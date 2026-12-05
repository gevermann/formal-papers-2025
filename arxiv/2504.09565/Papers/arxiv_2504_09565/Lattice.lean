module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Generalized Honeycomb Lattice and Full Tight-Binding Hamiltonian

Triangular lattice geometry, six-site generalized honeycomb sites, nearest-neighbor structure,
Hilbert spaces $\ell^2(\Lambda; \mathbb{C}^6)$ and $\ell^2(\mathbb{Z}; \mathbb{C}^6)$, elementary
bounded hopping operators, and the full 2D tight-binding Hamiltonian $\widehat{H}_{\mathrm{full}}$
for Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for Generalized
Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Subsections 2.1–2.2).

## Main declarations

* `Papers.«arxiv-2504.09565».vAlpha`, `Papers.«arxiv-2504.09565».vBeta`,
  `Papers.«arxiv-2504.09565».circV`, `Papers.«arxiv-2504.09565».triangularPoint`,
  `Papers.«arxiv-2504.09565».sitePoint`: triangular lattice and six-site generalized honeycomb
  geometry (`sitePoint_injective`, `nearestNeighbors`, `intracellNeighbors`,
  `intercellNeighbor`, `sitePoint_nearestNeighbors_eq`).
* `Papers.«arxiv-2504.09565».SiteVec`, `Papers.«arxiv-2504.09565».FullState`,
  `Papers.«arxiv-2504.09565».EdgeState`: canonical $\ell^2$ Hilbert spaces.
* `Papers.«arxiv-2504.09565».entryOp`, `Papers.«arxiv-2504.09565».lpShift`,
  `Papers.«arxiv-2504.09565».hopOp`, `Papers.«arxiv-2504.09565».hopPair`: bounded shift and
  hopping operators on $\ell^2$ Hilbert spaces.
* `Papers.«arxiv-2504.09565».fullHamiltonian`: bounded self-adjoint tight-binding Hamiltonian
  $\widehat{H}_{\mathrm{full}}$ (`isSelfAdjoint_fullHamiltonian`,
  `spectrum_fullHamiltonian_subset_real`).

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Section 2
(`\label{sec:ProbForm}`):
- Subsection 2.1 (`L161–219`): `vAlpha`, `vBeta`, `circV`, `sitePoint`, `nearestNeighbors`,
  `intracellNeighbors`, `intercellNeighbor` (`\label{eqn:NearestNeighbour}`, `\label{eqn:NNint}`).
- Subsection 2.2 (`L220–241`): `SiteVec`, `FullState`, `fullHamiltonian`,
  `isSelfAdjoint_fullHamiltonian`, `spectrum_fullHamiltonian_subset_real`
  (`\label{eqn:HamiltonFull}`, `\label{eqn:HoppingCoef}`).

## Formalization notes

None in Subsections 2.1–2.2.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Lattice geometry and nearest neighborhoods (Subsection 2.1) -/

/-- Basis vector $\mathring{\mathbf{v}}_\alpha = (\sqrt{3}/2, -1/2)^T$ of the triangular lattice. -/
def vAlpha : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sqrt 3 / 2, -1 / 2]

/-- Basis vector $\mathring{\mathbf{v}}_\beta = (\sqrt{3}/2, 1/2)^T$ of the triangular lattice. -/
def vBeta : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sqrt 3 / 2, 1 / 2]

/-- Unfolding lemma for `vAlpha`. -/
theorem vAlpha_def : vAlpha = !₂[Real.sqrt 3 / 2, -1 / 2] := by
  rw [vAlpha]

/-- Unfolding lemma for `vBeta`. -/
theorem vBeta_def : vBeta = !₂[Real.sqrt 3 / 2, 1 / 2] := by
  rw [vBeta]

@[simp]
theorem vAlpha_zero : vAlpha 0 = Real.sqrt 3 / 2 := by
  rw [vAlpha_def]; rfl

@[simp]
theorem vAlpha_one : vAlpha 1 = -1 / 2 := by
  rw [vAlpha_def]; rfl

@[simp]
theorem vBeta_zero : vBeta 0 = Real.sqrt 3 / 2 := by
  rw [vBeta_def]; rfl

@[simp]
theorem vBeta_one : vBeta 1 = 1 / 2 := by
  rw [vBeta_def]; rfl

/-- Linear independence of `(vAlpha, vBeta)` over `ℝ`. -/
theorem linearIndependent_vAlpha_vBeta :
    LinearIndependent ℝ ![vAlpha, vBeta] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vAlpha_zero, vBeta_zero,
    vAlpha_one, vBeta_one, PiLp.zero_apply] at h0 h1
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  have hc_sum : c 0 + c 1 = 0 := by
    have : (c 0 + c 1) * (Real.sqrt 3 / 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by positivity)
  have hc_diff : -c 0 + c 1 = 0 := by linarith
  intro i
  fin_cases i <;> dsimp <;> linarith

/-- Lattice vector $m \mathring{\mathbf{v}}_\alpha + n \mathring{\mathbf{v}}_\beta$ in $\Lambda$. -/
def triangularPoint (m n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (m : ℝ) • vAlpha + (n : ℝ) • vBeta

/-- Unfolding lemma for `triangularPoint`. -/
theorem triangularPoint_def (m n : ℤ) :
    triangularPoint m n = (m : ℝ) • vAlpha + (n : ℝ) • vBeta := by
  rw [triangularPoint]

/-- Injectivity of `triangularPoint : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)`. -/
theorem triangularPoint_injective :
    Function.Injective (fun p : ℤ × ℤ ↦ triangularPoint p.1 p.2) := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  have hdiff : ((m₁ - m₂ : ℤ) : ℝ) • vAlpha + ((n₁ - n₂ : ℤ) : ℝ) • vBeta = 0 := by
    push_cast
    rw [sub_smul, sub_smul]
    have hsub := sub_eq_zero.mpr h
    simpa only [triangularPoint_def] using by
      calc ((m₁ : ℝ) • vAlpha - (m₂ : ℝ) • vAlpha) + ((n₁ : ℝ) • vBeta - (n₂ : ℝ) • vBeta)
          = ((m₁ : ℝ) • vAlpha + (n₁ : ℝ) • vBeta) -
              ((m₂ : ℝ) • vAlpha + (n₂ : ℝ) • vBeta) := by abel
        _ = 0 := hsub
  have hcoeff := (Fintype.linearIndependent_iff.mp linearIndependent_vAlpha_vBeta)
    ![((m₁ - m₂ : ℤ) : ℝ), ((n₁ - n₂ : ℤ) : ℝ)] (by simpa [Fin.sum_univ_two] using hdiff)
  have hm : m₁ = m₂ := by
    have h0 : ((m₁ - m₂ : ℤ) : ℝ) = 0 := hcoeff 0
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp h0)
  have hn : n₁ = n₂ := by
    have h1 : ((n₁ - n₂ : ℤ) : ℝ) = 0 := hcoeff 1
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp h1)
  exact Prod.ext hm hn

/-- The triangular lattice $\Lambda = \mathbb{Z}\mathring{\mathbf{v}}_\alpha \oplus
\mathbb{Z}\mathring{\mathbf{v}}_\beta$. -/
def triangularLattice : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (fun p : ℤ × ℤ ↦ triangularPoint p.1 p.2)

/-- Unfolding lemma for `triangularLattice`. -/
theorem triangularLattice_def :
    triangularLattice = Set.range (fun p : ℤ × ℤ ↦ triangularPoint p.1 p.2) := by
  rw [triangularLattice]

/-- The six sublattice basis vectors $\mathring{\mathbf{v}}_1, \dots, \mathring{\mathbf{v}}_6$
(indexed by `Fin 6` via $0 \mapsto 1, \dots, 5 \mapsto 6$). -/
def circV : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => -(1 / 3 : ℝ) • vAlpha
  | 1 => (1 / 3 : ℝ) • vAlpha - (1 / 3 : ℝ) • vBeta
  | 2 => (1 / 3 : ℝ) • vBeta
  | 3 => -(1 / 3 : ℝ) • vBeta
  | 4 => -(1 / 3 : ℝ) • vAlpha + (1 / 3 : ℝ) • vBeta
  | 5 => (1 / 3 : ℝ) • vAlpha

/-- Unfolding lemma for `circV`. -/
theorem circV_def :
    circV = fun
      | (0 : Fin 6) => -(1 / 3 : ℝ) • vAlpha
      | 1 => (1 / 3 : ℝ) • vAlpha - (1 / 3 : ℝ) • vBeta
      | 2 => (1 / 3 : ℝ) • vBeta
      | 3 => -(1 / 3 : ℝ) • vBeta
      | 4 => -(1 / 3 : ℝ) • vAlpha + (1 / 3 : ℝ) • vBeta
      | 5 => (1 / 3 : ℝ) • vAlpha := by
  funext j
  rw [circV.eq_def]
  fin_cases j <;> rfl

/-- Inversion symmetry of the six sublattice basis vectors:
$\mathring{\mathbf{v}}_{5 - j} = -\mathring{\mathbf{v}}_j$. -/
theorem circV_five_sub_eq_neg (j : Fin 6) :
    circV ⟨5 - j.1, by omega⟩ = -circV j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [circV_def] <;> module

/-- Coordinates of `circV` in the `(vAlpha, vBeta)` basis. -/
private def circVCoords : Fin 6 → ℝ × ℝ
  | 0 => (-1 / 3, 0)
  | 1 => (1 / 3, -1 / 3)
  | 2 => (0, 1 / 3)
  | 3 => (0, -1 / 3)
  | 4 => (-1 / 3, 1 / 3)
  | 5 => (1 / 3, 0)

private lemma circV_eq_coords (j : Fin 6) :
    circV j = (circVCoords j).1 • vAlpha + (circVCoords j).2 • vBeta := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [circV_def, circVCoords] <;> module

/-- Position in $\mathbb{R}^2$ of site $(j, \lambda)$ in the generalized honeycomb lattice
$\mathbb{GH} = \bigcup_{j=1}^6 (\mathring{\mathbf{v}}_j + \Lambda)$. -/
def sitePoint (j : Fin 6) (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  circV j + triangularPoint p.1 p.2

/-- Unfolding lemma for `sitePoint`. -/
theorem sitePoint_def (j : Fin 6) (p : ℤ × ℤ) :
    sitePoint j p = circV j + triangularPoint p.1 p.2 := by
  rw [sitePoint]

/-- Injectivity of `sitePoint`: distinct sublattice/cell pairs map to distinct points in
$\mathbb{R}^2$. -/
theorem sitePoint_injective :
    Function.Injective (fun x : Fin 6 × (ℤ × ℤ) ↦ sitePoint x.1 x.2) := by
  rintro ⟨j₁, m₁, n₁⟩ ⟨j₂, m₂, n₂⟩ h
  have hsum : ((circVCoords j₁).1 - (circVCoords j₂).1 + (m₁ - m₂ : ℤ)) • vAlpha +
      ((circVCoords j₁).2 - (circVCoords j₂).2 + (n₁ - n₂ : ℤ)) • vBeta = 0 := by
    have h0 : sitePoint j₁ (m₁, n₁) - sitePoint j₂ (m₂, n₂) = 0 := sub_eq_zero.mpr h
    rw [sitePoint_def, sitePoint_def, circV_eq_coords j₁, circV_eq_coords j₂,
      triangularPoint_def, triangularPoint_def] at h0
    convert h0 using 1
    simp only [add_smul, sub_smul, Int.cast_sub]
    abel
  have hcoeff := (Fintype.linearIndependent_iff.mp linearIndependent_vAlpha_vBeta)
    ![(circVCoords j₁).1 - (circVCoords j₂).1 + (m₁ - m₂ : ℤ),
      (circVCoords j₁).2 - (circVCoords j₂).2 + (n₁ - n₂ : ℤ)]
    (by simpa [Fin.sum_univ_two] using hsum)
  have h1 : (circVCoords j₁).1 - (circVCoords j₂).1 + ((m₁ - m₂ : ℤ) : ℝ) = 0 := hcoeff 0
  have h2 : (circVCoords j₁).2 - (circVCoords j₂).2 + ((n₁ - n₂ : ℤ) : ℝ) = 0 := hcoeff 1
  have hj : j₁ = j₂ := by
    have hint1 : ((m₁ - m₂ : ℤ) : ℝ) = (circVCoords j₂).1 - (circVCoords j₁).1 := by linarith
    have hint2 : ((n₁ - n₂ : ℤ) : ℝ) = (circVCoords j₂).2 - (circVCoords j₁).2 := by linarith
    have hlt1 : |((m₁ - m₂ : ℤ) : ℝ)| < 1 := by
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [circVCoords] at hint1 <;>
        rw [hint1] <;> norm_num
    have hlt2 : |((n₁ - n₂ : ℤ) : ℝ)| < 1 := by
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [circVCoords] at hint2 <;>
        rw [hint2] <;> norm_num
    have hm0 : m₁ - m₂ = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |((m₁ - m₂ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    have hn0 : n₁ - n₂ = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |((n₁ - n₂ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    rw [hm0, Int.cast_zero] at hint1
    rw [hn0, Int.cast_zero] at hint2
    fin_cases j₁ <;> fin_cases j₂ <;> simp only [circVCoords] at hint1 hint2 <;>
      first | rfl | (exfalso; linarith)
  subst hj
  have hm : m₁ = m₂ := by
    simp only [sub_self, zero_add, Int.cast_eq_zero] at h1
    exact sub_eq_zero.mp h1
  have hn : n₁ = n₂ := by
    simp only [sub_self, zero_add, Int.cast_eq_zero] at h2
    exact sub_eq_zero.mp h2
  simp [hm, hn]

/-- The generalized honeycomb lattice $\mathbb{GH} = \bigcup_{j=1}^6 (\mathring{\mathbf{v}}_j +
\Lambda) \subset \mathbb{R}^2$. -/
def generalizedHoneycomb : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (fun x : Fin 6 × (ℤ × ℤ) ↦ sitePoint x.1 x.2)

/-- Unfolding lemma for `generalizedHoneycomb`. -/
theorem generalizedHoneycomb_def :
    generalizedHoneycomb = Set.range (fun x : Fin 6 × (ℤ × ℤ) ↦ sitePoint x.1 x.2) := by
  rw [generalizedHoneycomb]

/-- Intracell nearest-neighbor site indices of $(j, \lambda)$ in `Fin 6 × (ℤ × ℤ)`. -/
def intracellNeighbors (j : Fin 6) (p : ℤ × ℤ) : Finset (Fin 6 × (ℤ × ℤ)) :=
  match j with
  | 0 => {(3, p), (4, p)}
  | 1 => {(3, p), (5, p)}
  | 2 => {(4, p), (5, p)}
  | 3 => {(0, p), (1, p)}
  | 4 => {(0, p), (2, p)}
  | 5 => {(1, p), (2, p)}

/-- Unfolding lemma for `intracellNeighbors`. -/
theorem intracellNeighbors_def (j : Fin 6) (p : ℤ × ℤ) :
    intracellNeighbors j p =
      match j with
      | 0 => {(3, p), (4, p)}
      | 1 => {(3, p), (5, p)}
      | 2 => {(4, p), (5, p)}
      | 3 => {(0, p), (1, p)}
      | 4 => {(0, p), (2, p)}
      | 5 => {(1, p), (2, p)} := by
  rw [intracellNeighbors.eq_def]
  fin_cases j <;> rfl

/-- Intercell nearest-neighbor site in `Fin 6 × (ℤ × ℤ)` of $(j, \lambda)$. -/
def intercellNeighbor (j : Fin 6) (p : ℤ × ℤ) : Fin 6 × (ℤ × ℤ) :=
  match j with
  | 0 => (5, (p.1 - 1, p.2))
  | 1 => (4, (p.1 + 1, p.2 - 1))
  | 2 => (3, (p.1, p.2 + 1))
  | 3 => (2, (p.1, p.2 - 1))
  | 4 => (1, (p.1 - 1, p.2 + 1))
  | 5 => (0, (p.1 + 1, p.2))

/-- Unfolding lemma for `intercellNeighbor`. -/
theorem intercellNeighbor_def (j : Fin 6) (p : ℤ × ℤ) :
    intercellNeighbor j p =
      match j with
      | 0 => (5, (p.1 - 1, p.2))
      | 1 => (4, (p.1 + 1, p.2 - 1))
      | 2 => (3, (p.1, p.2 + 1))
      | 3 => (2, (p.1, p.2 - 1))
      | 4 => (1, (p.1 - 1, p.2 + 1))
      | 5 => (0, (p.1 + 1, p.2)) := by
  rw [intercellNeighbor.eq_def]
  fin_cases j <;> rfl

/-- Nearest-neighbor set $\mathcal{N}_\omega$ of $\omega = \mathring{\mathbf{v}}_j + \lambda$
in index coordinates `Fin 6 × (ℤ × ℤ)`. -/
def nearestNeighbors (j : Fin 6) (p : ℤ × ℤ) : Finset (Fin 6 × (ℤ × ℤ)) :=
  intracellNeighbors j p ∪ {intercellNeighbor j p}

/-- Decomposition of nearest neighbors into intracell and intercell neighbors. -/
theorem nearestNeighbors_eq_intra_union_inter (j : Fin 6) (p : ℤ × ℤ) :
    nearestNeighbors j p = intracellNeighbors j p ∪ {intercellNeighbor j p} := by
  rw [nearestNeighbors]

private lemma sitePoint_add_circV (j k j' : Fin 6) (a b : ℤ) (p : ℤ × ℤ)
    (h₁ : (circVCoords j).1 + (circVCoords k).1 = (circVCoords j').1 + (a : ℝ))
    (h₂ : (circVCoords j).2 + (circVCoords k).2 = (circVCoords j').2 + (b : ℝ)) :
    sitePoint j p + circV k = sitePoint j' (p.1 + a, p.2 + b) := by
  rw [sitePoint_def, sitePoint_def, circV_eq_coords j, circV_eq_coords k, circV_eq_coords j',
    triangularPoint_def, triangularPoint_def]
  push_cast
  have hsum1 : (circVCoords j).1 + (circVCoords k).1 + (p.1 : ℝ) =
      (circVCoords j').1 + ((p.1 : ℝ) + (a : ℝ)) := by linarith
  have hsum2 : (circVCoords j).2 + (circVCoords k).2 + (p.2 : ℝ) =
      (circVCoords j').2 + ((p.2 : ℝ) + (b : ℝ)) := by linarith
  calc (circVCoords j).1 • vAlpha + (circVCoords j).2 • vBeta +
        ((p.1 : ℝ) • vAlpha + (p.2 : ℝ) • vBeta) +
        ((circVCoords k).1 • vAlpha + (circVCoords k).2 • vBeta)
      = ((circVCoords j).1 + (circVCoords k).1 + (p.1 : ℝ)) • vAlpha +
        ((circVCoords j).2 + (circVCoords k).2 + (p.2 : ℝ)) • vBeta := by module
    _ = ((circVCoords j').1 + ((p.1 : ℝ) + (a : ℝ))) • vAlpha +
        ((circVCoords j').2 + ((p.2 : ℝ) + (b : ℝ))) • vBeta := by rw [hsum1, hsum2]
    _ = (circVCoords j').1 • vAlpha + (circVCoords j').2 • vBeta +
        (((p.1 : ℝ) + (a : ℝ)) • vAlpha + ((p.2 : ℝ) + (b : ℝ)) • vBeta) := by module

private lemma sitePoint_add_circV_eq (j k j' : Fin 6) (a b : ℤ) (p : ℤ × ℤ)
    (k' : Fin 6) (hk' : k' = k) (q : Fin 6 × (ℤ × ℤ)) (hq : q = (j', (p.1 + a, p.2 + b)))
    (h₁ : (circVCoords j).1 + (circVCoords k).1 = (circVCoords j').1 + (a : ℝ))
    (h₂ : (circVCoords j).2 + (circVCoords k).2 = (circVCoords j').2 + (b : ℝ)) :
    sitePoint j p + circV k' = sitePoint q.1 q.2 := by
  rw [hk', hq]
  exact sitePoint_add_circV j k j' a b p h₁ h₂

private def hopTarget (j : Fin 6) (k : Fin 3) (p : ℤ × ℤ) : Fin 6 × (ℤ × ℤ) :=
  match j, k with
  | 0, 0 => (5, (p.1 - 1, p.2))
  | 0, 1 => (3, p)
  | 0, 2 => (4, p)
  | 1, 0 => (3, p)
  | 1, 1 => (4, (p.1 + 1, p.2 - 1))
  | 1, 2 => (5, p)
  | 2, 0 => (4, p)
  | 2, 1 => (5, p)
  | 2, 2 => (3, (p.1, p.2 + 1))
  | 3, 0 => (2, (p.1, p.2 - 1))
  | 3, 1 => (0, p)
  | 3, 2 => (1, p)
  | 4, 0 => (0, p)
  | 4, 1 => (1, (p.1 - 1, p.2 + 1))
  | 4, 2 => (2, p)
  | 5, 0 => (1, p)
  | 5, 1 => (2, p)
  | 5, 2 => (0, (p.1 + 1, p.2))

private def hopMeta (j : Fin 6) (k : Fin 3) : Fin 6 × (ℤ × ℤ) :=
  match j, k with
  | 0, 0 => (5, (-1, 0))
  | 0, 1 => (3, (0, 0))
  | 0, 2 => (4, (0, 0))
  | 1, 0 => (3, (0, 0))
  | 1, 1 => (4, (1, -1))
  | 1, 2 => (5, (0, 0))
  | 2, 0 => (4, (0, 0))
  | 2, 1 => (5, (0, 0))
  | 2, 2 => (3, (0, 1))
  | 3, 0 => (2, (0, -1))
  | 3, 1 => (0, (0, 0))
  | 3, 2 => (1, (0, 0))
  | 4, 0 => (0, (0, 0))
  | 4, 1 => (1, (-1, 1))
  | 4, 2 => (2, (0, 0))
  | 5, 0 => (1, (0, 0))
  | 5, 1 => (2, (0, 0))
  | 5, 2 => (0, (1, 0))

private lemma hopTarget_eq_hopMeta (j : Fin 6) (k : Fin 3) (p : ℤ × ℤ) :
    hopTarget j k p = ((hopMeta j k).1, (p.1 + (hopMeta j k).2.1, p.2 + (hopMeta j k).2.2)) := by
  fin_cases j <;> fin_cases k <;> simp [hopTarget, hopMeta, sub_eq_add_neg]

private lemma sitePoint_add_circV_hopTarget_lt (j : Fin 6) (hj : j.1 < 3) (k : Fin 3)
    (p : ℤ × ℤ) :
    sitePoint j p + circV ⟨k.1, by omega⟩ =
      sitePoint (hopTarget j k p).1 (hopTarget j k p).2 := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    exact sitePoint_add_circV_eq _ _ (hopMeta _ _).1 (hopMeta _ _).2.1 (hopMeta _ _).2.2 p
      _ rfl (hopTarget _ _ p) (hopTarget_eq_hopMeta _ _ p)
      (by dsimp [hopMeta, circVCoords]; norm_num) (by dsimp [hopMeta, circVCoords]; norm_num)

private lemma sitePoint_add_circV_hopTarget_ge (j : Fin 6) (hj : ¬ j.1 < 3) (k : Fin 3)
    (p : ℤ × ℤ) :
    sitePoint j p + circV ⟨k.1 + 3, by omega⟩ =
      sitePoint (hopTarget j k p).1 (hopTarget j k p).2 := by
  rcases (show j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    exact sitePoint_add_circV_eq _ _ (hopMeta _ _).1 (hopMeta _ _).2.1 (hopMeta _ _).2.2 p
      _ rfl (hopTarget _ _ p) (hopTarget_eq_hopMeta _ _ p)
      (by dsimp [hopMeta, circVCoords]; norm_num) (by dsimp [hopMeta, circVCoords]; norm_num)

private lemma hopTarget_mem_nearestNeighbors (j : Fin 6) (k : Fin 3) (p : ℤ × ℤ) :
    hopTarget j k p ∈ nearestNeighbors j p := by
  fin_cases j <;> fin_cases k <;>
    simp [hopTarget, nearestNeighbors, intracellNeighbors, intercellNeighbor]

private lemma exists_hopTarget_of_mem_nearestNeighbors (j : Fin 6) (p : ℤ × ℤ)
    {q : Fin 6 × (ℤ × ℤ)} (hq : q ∈ nearestNeighbors j p) :
    ∃ k : Fin 3, hopTarget j k p = q := by
  fin_cases j <;> simp only [nearestNeighbors, intracellNeighbors, intercellNeighbor,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
  · rcases hq with (rfl | rfl) | rfl
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩]
  · rcases hq with (rfl | rfl) | rfl
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
  · rcases hq with (rfl | rfl) | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rcases hq with (rfl | rfl) | rfl
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩]
  · rcases hq with (rfl | rfl) | rfl
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
  · rcases hq with (rfl | rfl) | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Geometric verification of nearest neighborhoods: `nearestNeighbors j p` maps under `sitePoint`
to $\{\omega + \mathring{\mathbf{v}}_k : k \in \{1,2,3\}\}$ for $j \in \{1,2,3\}$ and
$\{\omega + \mathring{\mathbf{v}}_k : k \in \{4,5,6\}\}$ for $j \in \{4,5,6\}$. -/
theorem sitePoint_nearestNeighbors_eq (j : Fin 6) (p : ℤ × ℤ) :
    (nearestNeighbors j p).image (fun q ↦ sitePoint q.1 q.2) =
      if j.1 < 3 then
        Finset.image (fun k : Fin 3 ↦ sitePoint j p + circV ⟨k.1, by omega⟩) Finset.univ
      else
        Finset.image (fun k : Fin 3 ↦ sitePoint j p + circV ⟨k.1 + 3, by omega⟩) Finset.univ := by
  split_ifs with hj
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, rfl⟩ := exists_hopTarget_of_mem_nearestNeighbors j p hq
      exact ⟨k, sitePoint_add_circV_hopTarget_lt j hj k p⟩
    · rintro ⟨k, rfl⟩
      exact ⟨hopTarget j k p, hopTarget_mem_nearestNeighbors j k p,
        (sitePoint_add_circV_hopTarget_lt j hj k p).symm⟩
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, rfl⟩ := exists_hopTarget_of_mem_nearestNeighbors j p hq
      exact ⟨k, sitePoint_add_circV_hopTarget_ge j hj k p⟩
    · rintro ⟨k, rfl⟩
      exact ⟨hopTarget j k p, hopTarget_mem_nearestNeighbors j k p,
        (sitePoint_add_circV_hopTarget_ge j hj k p).symm⟩

/-! ### 2. Hilbert spaces and elementary bounded shift/hopping operators (Subsection 2.2) -/

/-- Six-dimensional site Hilbert space $\mathbb{C}^6$ equipped with the $\ell^2$ Euclidean norm. -/
abbrev SiteVec := EuclideanSpace ℂ (Fin 6)

/-- Full 2D tight-binding Hilbert space $\ell^2(\Lambda; \mathbb{C}^6) \cong
\ell^2(\mathbb{Z}^2; \mathbb{C}^6)$. -/
abbrev FullState := lp (fun _ : ℤ × ℤ ↦ SiteVec) 2

/-- 1D Floquet–Bloch Hilbert space $\ell^2(\mathbb{Z}; \mathbb{C}^6)$. -/
abbrev EdgeState := lp (fun _ : ℤ ↦ SiteVec) 2

/-- Single-entry linear operator on $\mathbb{C}^6$ sending $v \mapsto (w \cdot v_s) e_r$. -/
def entryOp (r s : Fin 6) (w : ℂ) : SiteVec →L[ℂ] SiteVec :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun i j ↦ if i = r ∧ j = s then w else 0)

/-- Unfolding lemma for `entryOp`. -/
theorem entryOp_def (r s : Fin 6) (w : ℂ) :
    entryOp r s w =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun i j ↦ if i = r ∧ j = s then w else 0) := by
  rw [entryOp]

@[simp]
theorem entryOp_apply (r s : Fin 6) (w : ℂ) (v : SiteVec) (j : Fin 6) :
    entryOp r s w v j = if j = r then w * v s else 0 := by
  rw [entryOp, Matrix.toEuclideanCLM_apply_apply]
  by_cases hj : j = r
  · subst hj
    simp [Matrix.of_apply, ite_mul]
  · simp [Matrix.of_apply, hj]

/-- Operator norm bound `‖entryOp r s w‖ ≤ ‖w‖`. -/
theorem norm_entryOp_le (r s : Fin 6) (w : ℂ) : ‖entryOp r s w‖ ≤ ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v ↦ ?_
  have hnorm_sq : ‖entryOp r s w v‖ ^ 2 = ‖w * v s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [entryOp_apply, apply_ite norm]
  have hv_le : ‖v s‖ ≤ ‖v‖ := PiLp.norm_apply_le v s
  have hmul : ‖w * v s‖ ≤ ‖w‖ * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hv_le (norm_nonneg w)
  have hsq : ‖entryOp r s w v‖ ^ 2 ≤ (‖w‖ * ‖v‖) ^ 2 := by
    rw [hnorm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Adjoint of `entryOp r s w` swaps indices and conjugates the weight. -/
theorem adjoint_entryOp (r s : Fin 6) (w : ℂ) :
    (entryOp r s w)† = entryOp s r (star w) := by
  rw [entryOp, Matrix.adjoint_toEuclideanCLM, entryOp]
  congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hi : i = s <;> by_cases hj : j = r <;> simp [hi, hj]

/-- Unitary coordinate shift `u ↦ (i ↦ u (σ i))` on `lp (fun _ : ι ↦ SiteVec) 2`. -/
def lpShift {ι : Type*} (σ : ι ≃ ι) :
    lp (fun _ : ι ↦ SiteVec) 2 →L[ℂ] lp (fun _ : ι ↦ SiteVec) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ u (σ i), by
        have hmem : Memℓp (fun i ↦ u (σ i)) 2 := by
          simpa only [Set.indicator_univ, Function.comp_def] using
            (lp.memℓp u).indicator_comp (s := Set.univ) (fun a _ b _ h ↦ σ.injective h)
        exact hmem⟩
      map_add' := fun u v ↦ by ext i j; rfl
      map_smul' := fun c u ↦ by ext i j; rfl }
    1 fun u ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (s := Set.univ) (fun a _ b _ h ↦ σ.injective h) (fun i ↦ by simp)

@[simp]
theorem lpShift_apply {ι : Type*} (σ : ι ≃ ι) (u : lp (fun _ : ι ↦ SiteVec) 2) (i : ι) :
    lpShift σ u i = u (σ i) := by
  rw [lpShift]; rfl

/-- The adjoint of `lpShift σ` is the inverse shift `lpShift σ.symm`. -/
theorem adjoint_lpShift {ι : Type*} (σ : ι ≃ ι) :
    (lpShift σ)† = lpShift σ.symm := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (lpShift σ.symm) (lpShift σ)).mpr fun u v ↦ ?_).symm
  simp only [lp.inner_eq_tsum, lpShift_apply]
  exact (Equiv.tsum_eq σ (fun i ↦ ⟪u (σ.symm i), v i⟫_ℂ)).symm.trans
    (tsum_congr fun i ↦ by simp)

/-- Elementary hopping operator `u ↦ (i ↦ e_r (w i * u (σ i) s))` on
`lp (fun _ : ι ↦ SiteVec) 2`. -/
def hopOp {ι : Type*} (r s : Fin 6) (w : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (σ : ι ≃ ι) :
    lp (fun _ : ι ↦ SiteVec) 2 →L[ℂ] lp (fun _ : ι ↦ SiteVec) 2 :=
  (lp.mapCLM 2 (fun i ↦ entryOp r s (w i)) hC
    (fun i ↦ (norm_entryOp_le r s (w i)).trans (hw i))).comp (lpShift σ)

@[simp]
theorem hopOp_apply {ι : Type*} (r s : Fin 6) (w : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (σ : ι ≃ ι) (u : lp (fun _ : ι ↦ SiteVec) 2) (i : ι) (j : Fin 6) :
    hopOp r s w hC hw σ u i j = if j = r then w i * u (σ i) s else 0 := by
  simp only [hopOp, ContinuousLinearMap.comp_apply, lp.mapCLM_apply_coe, lpShift_apply]
  exact entryOp_apply r s (w i) (u (σ i)) j

/-- Adjoint of an elementary hopping operator `hopOp` swaps sublattices, inverts the shift, and
conjugates the shifted weight. -/
theorem adjoint_hopOp {ι : Type*} (r s : Fin 6) (w : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (σ : ι ≃ ι) :
    (hopOp r s w hC hw σ)† =
      hopOp s r (fun i ↦ star (w (σ.symm i))) hC
        (fun i ↦ by simpa using hw (σ.symm i)) σ.symm := by
  rw [hopOp, ContinuousLinearMap.adjoint_comp, adjoint_lpShift, hopOp]
  have hL : ∀ i, ‖(entryOp r s (w i))†‖ ≤ C := fun i ↦ by
    rw [adjoint_entryOp]
    exact (norm_entryOp_le s r (star (w i))).trans (by simpa using hw i)
  have hS : ∀ i, ‖entryOp s r (star (w i))‖ ≤ C := fun i ↦
    (norm_entryOp_le s r (star (w i))).trans (by simpa using hw i)
  have hadj : (lp.mapCLM 2 (fun i ↦ entryOp r s (w i)) hC
      (fun i ↦ (norm_entryOp_le r s (w i)).trans (hw i)))† =
      lp.mapCLM 2 (fun i ↦ entryOp s r (star (w i))) hC hS := by
    rw [lp.adjoint_mapCLM (fun i ↦ entryOp r s (w i)) hC _ hC hL]
    exact lp.mapCLM_congr (funext fun i ↦ adjoint_entryOp r s (w i)) hC hL hC hS
  rw [hadj]
  ext u i j
  simp only [ContinuousLinearMap.comp_apply, lp.mapCLM_apply_coe, lpShift_apply]

/-- Symmetric pair `hopOp r s w σ + hopOp s r (star ∘ w ∘ σ⁻¹) σ⁻¹`. -/
def hopPair {ι : Type*} (r s : Fin 6) (w : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (σ : ι ≃ ι) :
    lp (fun _ : ι ↦ SiteVec) 2 →L[ℂ] lp (fun _ : ι ↦ SiteVec) 2 :=
  hopOp r s w hC hw σ +
    hopOp s r (fun i ↦ star (w (σ.symm i))) hC
      (fun i ↦ by simpa using hw (σ.symm i)) σ.symm

@[simp]
theorem hopPair_apply {ι : Type*} (r s : Fin 6) (w : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (σ : ι ≃ ι) (u : lp (fun _ : ι ↦ SiteVec) 2) (i : ι) (j : Fin 6) :
    hopPair r s w hC hw σ u i j =
      (if j = r then w i * u (σ i) s else 0) +
      (if j = s then star (w (σ.symm i)) * u (σ.symm i) r else 0) := by
  simp [hopPair, hopOp_apply]

/-- Symmetric pair `hopPair r s w hC hw σ` is self-adjoint. -/
theorem isSelfAdjoint_hopPair {ι : Type*} (r s : Fin 6) (w : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (σ : ι ≃ ι) :
    IsSelfAdjoint (hopPair r s w hC hw σ) := by
  rw [hopPair, ContinuousLinearMap.isSelfAdjoint_iff', map_add, adjoint_hopOp, adjoint_hopOp]
  have h2 : hopOp r s (fun i ↦ star (star (w (σ.symm (σ.symm.symm i))))) hC
      (fun i ↦ by simpa using hw (σ.symm (σ.symm.symm i))) σ.symm.symm =
      hopOp r s w hC hw σ := by
    ext u i j
    simp [hopOp_apply]
  rw [h2, add_comm]

/-- Lattice shift `p ↦ (p.1 + dm, p.2 + dn)` on `ℤ × ℤ`. -/
def shiftZ2 (dm dn : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 + dm, p.2 + dn)
  invFun p := (p.1 - dm, p.2 - dn)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp]
theorem shiftZ2_apply (dm dn : ℤ) (p : ℤ × ℤ) :
    shiftZ2 dm dn p = (p.1 + dm, p.2 + dn) := by
  rw [shiftZ2]; rfl

@[simp]
theorem shiftZ2_symm_apply (dm dn : ℤ) (p : ℤ × ℤ) :
    (shiftZ2 dm dn).symm p = (p.1 - dm, p.2 - dn) := by
  rw [shiftZ2]; rfl

/-- 1D shift `n ↦ n + d` on `ℤ`. -/
def shiftZ (d : ℤ) : ℤ ≃ ℤ where
  toFun n := n + d
  invFun n := n - d
  left_inv n := by simp
  right_inv n := by simp

@[simp]
theorem shiftZ_apply (d n : ℤ) : shiftZ d n = n + d := by
  rw [shiftZ]; rfl

@[simp]
theorem shiftZ_symm_apply (d n : ℤ) : (shiftZ d).symm n = n - d := by
  rw [shiftZ]; rfl

/-- The **full tight-binding Hamiltonian** $\widehat{H}_{\mathrm{full}} :
\ell^2(\Lambda; \mathbb{C}^6) \to \ell^2(\Lambda; \mathbb{C}^6)$ for uniformly bounded
hopping coefficients $a_\lambda, b_\lambda, c_\lambda, d_\lambda$. -/
def fullHamiltonian (a b c d : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ p, |a p| ≤ C) (hb : ∀ p, |b p| ≤ C)
    (hc : ∀ p, |c p| ≤ C) (hd : ∀ p, |d p| ≤ C) :
    FullState →L[ℂ] FullState :=
  let hb' : ∀ p : ℤ × ℤ, ‖(-(b p : ℝ) : ℂ)‖ ≤ C := fun p ↦ by simpa using hb p
  let ha' : ∀ p : ℤ × ℤ, ‖(-(a p : ℝ) : ℂ)‖ ≤ C := fun p ↦ by simpa using ha p
  let hc' : ∀ p : ℤ × ℤ, ‖(-(c p : ℝ) : ℂ)‖ ≤ C := fun p ↦ by simpa using hc p
  let hd' : ∀ p : ℤ × ℤ, ‖(-(d (p.1 + 1, p.2 - 1) : ℝ) : ℂ)‖ ≤ C := fun p ↦ by
    simpa using hd (p.1 + 1, p.2 - 1)
  hopPair 0 3 (fun p ↦ -(b p : ℂ)) hC hb' (Equiv.refl _) +
  hopPair 0 4 (fun p ↦ -(b p : ℂ)) hC hb' (Equiv.refl _) +
  hopPair 1 3 (fun p ↦ -(b p : ℂ)) hC hb' (Equiv.refl _) +
  hopPair 1 5 (fun p ↦ -(b p : ℂ)) hC hb' (Equiv.refl _) +
  hopPair 2 4 (fun p ↦ -(b p : ℂ)) hC hb' (Equiv.refl _) +
  hopPair 2 5 (fun p ↦ -(b p : ℂ)) hC hb' (Equiv.refl _) +
  hopPair 0 5 (fun p ↦ -(a p : ℂ)) hC ha' (shiftZ2 (-1) 0) +
  hopPair 1 4 (fun p ↦ -(d (p.1 + 1, p.2 - 1) : ℂ)) hC hd' (shiftZ2 1 (-1)) +
  hopPair 2 3 (fun p ↦ -(c p : ℂ)) hC hc' (shiftZ2 0 1)

/-- Unfolding lemma for `fullHamiltonian`. -/
theorem fullHamiltonian_def (a b c d : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ p, |a p| ≤ C) (hb : ∀ p, |b p| ≤ C)
    (hc : ∀ p, |c p| ≤ C) (hd : ∀ p, |d p| ≤ C) :
    fullHamiltonian a b c d hC ha hb hc hd =
      hopPair 0 3 (fun p ↦ -(b p : ℂ)) hC (fun p ↦ by simpa using hb p) (Equiv.refl _) +
      hopPair 0 4 (fun p ↦ -(b p : ℂ)) hC (fun p ↦ by simpa using hb p) (Equiv.refl _) +
      hopPair 1 3 (fun p ↦ -(b p : ℂ)) hC (fun p ↦ by simpa using hb p) (Equiv.refl _) +
      hopPair 1 5 (fun p ↦ -(b p : ℂ)) hC (fun p ↦ by simpa using hb p) (Equiv.refl _) +
      hopPair 2 4 (fun p ↦ -(b p : ℂ)) hC (fun p ↦ by simpa using hb p) (Equiv.refl _) +
      hopPair 2 5 (fun p ↦ -(b p : ℂ)) hC (fun p ↦ by simpa using hb p) (Equiv.refl _) +
      hopPair 0 5 (fun p ↦ -(a p : ℂ)) hC (fun p ↦ by simpa using ha p) (shiftZ2 (-1) 0) +
      hopPair 1 4 (fun p ↦ -(d (p.1 + 1, p.2 - 1) : ℂ)) hC
        (fun p ↦ by simpa using hd (p.1 + 1, p.2 - 1)) (shiftZ2 1 (-1)) +
      hopPair 2 3 (fun p ↦ -(c p : ℂ)) hC (fun p ↦ by simpa using hc p) (shiftZ2 0 1) := by
  rw [fullHamiltonian]

/-- Coordinate formulas for `fullHamiltonian`. -/
theorem fullHamiltonian_apply (a b c d : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ p, |a p| ≤ C) (hb : ∀ p, |b p| ≤ C) (hc : ∀ p, |c p| ≤ C) (hd : ∀ p, |d p| ≤ C)
    (ψ : FullState) (p : ℤ × ℤ) :
    (fullHamiltonian a b c d hC ha hb hc hd ψ p 0 =
      -(b p : ℂ) * ψ p 3 - (b p : ℂ) * ψ p 4 - (a p : ℂ) * ψ (p.1 - 1, p.2) 5) ∧
    (fullHamiltonian a b c d hC ha hb hc hd ψ p 1 =
      -(b p : ℂ) * ψ p 3 - (d (p.1 + 1, p.2 - 1) : ℂ) * ψ (p.1 + 1, p.2 - 1) 4 -
        (b p : ℂ) * ψ p 5) ∧
    (fullHamiltonian a b c d hC ha hb hc hd ψ p 2 =
      -(c p : ℂ) * ψ (p.1, p.2 + 1) 3 - (b p : ℂ) * ψ p 4 - (b p : ℂ) * ψ p 5) ∧
    (fullHamiltonian a b c d hC ha hb hc hd ψ p 3 =
      -(b p : ℂ) * ψ p 0 - (b p : ℂ) * ψ p 1 - (c (p.1, p.2 - 1) : ℂ) * ψ (p.1, p.2 - 1) 2) ∧
    (fullHamiltonian a b c d hC ha hb hc hd ψ p 4 =
      -(b p : ℂ) * ψ p 0 - (d p : ℂ) * ψ (p.1 - 1, p.2 + 1) 1 - (b p : ℂ) * ψ p 2) ∧
    (fullHamiltonian a b c d hC ha hb hc hd ψ p 5 =
      -(a (p.1 + 1, p.2) : ℂ) * ψ (p.1 + 1, p.2) 0 - (b p : ℂ) * ψ p 1 - (b p : ℂ) * ψ p 2) := by
  have hs2 : p.1 + (-1 : ℤ) = p.1 - 1 := by ring
  have hs3 : p.1 - (-1 : ℤ) = p.1 + 1 := by ring
  have hs4 : p.2 + (-1 : ℤ) = p.2 - 1 := by ring
  have hs5 : p.2 - (-1 : ℤ) = p.2 + 1 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [fullHamiltonian_def, add_apply, lp.coeFn_add, Pi.add_apply, PiLp.add_apply,
      hopPair_apply, Equiv.refl_symm, Equiv.refl_apply, shiftZ2_apply, shiftZ2_symm_apply]
    simp only [Fin.reduceEq, ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal,
      sub_zero, add_zero, hs2, hs3, hs4, hs5,
      show p.1 - 1 + 1 = p.1 by ring, show p.2 + 1 - 1 = p.2 by ring]
    ring

/-- Self-adjointness of `fullHamiltonian` on `FullState` (hence `spectrum ℂ ⊆ ℝ`). -/
theorem isSelfAdjoint_fullHamiltonian (a b c d : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ p, |a p| ≤ C) (hb : ∀ p, |b p| ≤ C) (hc : ∀ p, |c p| ≤ C) (hd : ∀ p, |d p| ≤ C) :
    IsSelfAdjoint (fullHamiltonian a b c d hC ha hb hc hd) := by
  rw [fullHamiltonian_def]
  exact IsSelfAdjoint.add (IsSelfAdjoint.add (IsSelfAdjoint.add (IsSelfAdjoint.add
    (IsSelfAdjoint.add (IsSelfAdjoint.add (IsSelfAdjoint.add (IsSelfAdjoint.add
      (isSelfAdjoint_hopPair _ _ _ _ _ _) (isSelfAdjoint_hopPair _ _ _ _ _ _))
      (isSelfAdjoint_hopPair _ _ _ _ _ _)) (isSelfAdjoint_hopPair _ _ _ _ _ _))
      (isSelfAdjoint_hopPair _ _ _ _ _ _)) (isSelfAdjoint_hopPair _ _ _ _ _ _))
      (isSelfAdjoint_hopPair _ _ _ _ _ _)) (isSelfAdjoint_hopPair _ _ _ _ _ _))
      (isSelfAdjoint_hopPair _ _ _ _ _ _)

/-- The spectrum of `fullHamiltonian` is purely real ($\sigma(\widehat{H}_{\mathrm{full}})
\subseteq \mathbb{R}$). -/
theorem spectrum_fullHamiltonian_subset_real (a b c d : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ p, |a p| ≤ C) (hb : ∀ p, |b p| ≤ C) (hc : ∀ p, |c p| ≤ C) (hd : ∀ p, |d p| ≤ C) :
    ∀ z ∈ spectrum ℂ (fullHamiltonian a b c d hC ha hb hc hd), z.im = 0 :=
  fun _ hz ↦ (isSelfAdjoint_fullHamiltonian a b c d hC ha hb hc hd).mem_spectrum_eq_re hz
    |> fun h ↦ by rw [h]; simp

end Papers.arxiv_2504_09565

end
