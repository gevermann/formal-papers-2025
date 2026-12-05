module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Antoine Tonnoir,
   Pierre-Henri Tournier, "Modal analysis of a domain decomposition method for Maxwell's
   equations in a waveguide", arXiv:2502.15548 (v3), https://arxiv.org/abs/2502.15548v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Electromagnetism.Basic
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic

import Mathlib.Tactic.NormNum

/-!
# Core Waveguide, Modal, and Schwarz Domain-Decomposition Definitions

Canonical definitions and non-unfolding API lemmas for the modal analysis of parallel Schwarz
domain decomposition for time-harmonic Maxwell's equations in a straight waveguide
(`arXiv:2502.15548v3`, Sections 2–3).

## Main declarations

- **Waveguide geometry and differential calculus**:
  `Papers.arxiv_2502_15548.waveguideDomain`, `Papers.arxiv_2502_15548.crossProj`,
  `Papers.arxiv_2502_15548.mkVec3R`, `Papers.arxiv_2502_15548.eXNormal`,
  `Papers.arxiv_2502_15548.negEXNormal`, `Papers.arxiv_2502_15548.partialY`,
  `Papers.arxiv_2502_15548.partialZ`, `Papers.arxiv_2502_15548.laplacian2D`,
  `Papers.arxiv_2502_15548.vecLaplacian3DC`.
- **Modal profiles and eigenproblems**: `Papers.arxiv_2502_15548.ModalFamily`,
  `Papers.arxiv_2502_15548.ModalFamily.eta`,
  `Papers.arxiv_2502_15548.ModalFamily.axialWavenumber`,
  `Papers.arxiv_2502_15548.waveguideModeField`,
  `Papers.arxiv_2502_15548.IsNeumannEigenpair`,
  `Papers.arxiv_2502_15548.IsDirichletEigenpair`,
  `Papers.arxiv_2502_15548.teModeProfileE`, `Papers.arxiv_2502_15548.teModeProfileH`,
  `Papers.arxiv_2502_15548.tmModeProfileE`, `Papers.arxiv_2502_15548.tmModeProfileH`,
  `Papers.arxiv_2502_15548.temModeProfileE`, `Papers.arxiv_2502_15548.temModeProfileH`,
  `Papers.arxiv_2502_15548.recoveryMatrix4`.
- **Schwarz operators, subdomains, and transmission symbols**:
  `Papers.arxiv_2502_15548.SubdomainDecomp`,
  `Papers.arxiv_2502_15548.maxwellSecondOrderOp`,
  `Papers.arxiv_2502_15548.schwarzBoundaryOp`,
  `Papers.arxiv_2502_15548.impedanceTransOp`,
  `Papers.arxiv_2502_15548.pmlStretchedCoord`,
  `Papers.arxiv_2502_15548.pmlModalFactor`,
  `Papers.arxiv_2502_15548.pmlModalSymbolTE`,
  `Papers.arxiv_2502_15548.pmlModalSymbolTM`,
  `Papers.arxiv_2502_15548.pmlModalSymbolTEM`.
- **Interface matrices and block Toeplitz iteration operator**:
  `Papers.arxiv_2502_15548.schwarzLocalMat`, `Papers.arxiv_2502_15548.schwarzLeftMat`,
  `Papers.arxiv_2502_15548.schwarzRightMat`, `Papers.arxiv_2502_15548.schwarzDet`,
  `Papers.arxiv_2502_15548.schwarzCoeffA`, `Papers.arxiv_2502_15548.schwarzCoeffB`,
  `Papers.arxiv_2502_15548.blockKPlus`, `Papers.arxiv_2502_15548.blockKMinus`,
  `Papers.arxiv_2502_15548.schwarzIterMatrix`.

## Source correspondence

Corresponds to `paper_SciComp.tex` (`arXiv:2502.15548v3`),
Section 2 and Section 3.

## Statement notes

See `Papers/arxiv_2502_15548/README.md` (`## Formalization Notes`) for compiled-source
statement notes verified with counterexamples and sharp repairs in downstream modules.
-/

public section

namespace Papers.arxiv_2502_15548

open Electromagnetism
open scoped Matrix

/-! ### 1. Waveguide Geometry and Transverse Differential Operators -/

section GeometryAndCalculus

/-- Straight infinite waveguide $\Omega = \mathbb{R} \times S \subseteq \mathbb{R}^3$ with
transverse cross section $S \subseteq \mathbb{R}^2$. -/
def waveguideDomain (S : Set (ℝ × ℝ)) : Set Vec3R :=
  {x : Vec3R | (x 1, x 2) ∈ S}

/-- Definitional unfolding of `waveguideDomain`. -/
theorem waveguideDomain_def (S : Set (ℝ × ℝ)) :
    waveguideDomain S = {x : Vec3R | (x 1, x 2) ∈ S} := by rfl

/-- Membership characterization for `waveguideDomain`. -/
@[simp, grind =]
theorem mem_waveguideDomain_iff {S : Set (ℝ × ℝ)} {x : Vec3R} :
    x ∈ waveguideDomain S ↔ (x 1, x 2) ∈ S := by exact Iff.rfl

/-- Projection $(x, y, z) \mapsto (y, z)$ onto the transverse cross-section plane. -/
def crossProj (x : Vec3R) : ℝ × ℝ := (x 1, x 2)

/-- Definitional unfolding of `crossProj`. -/
theorem crossProj_def (x : Vec3R) : crossProj x = (x 1, x 2) := by rfl

/-- Evaluation of `crossProj`. -/
@[simp, grind =]
theorem crossProj_apply (x : Vec3R) : crossProj x = (x 1, x 2) := by rfl

/-- Constructor for $\mathbb{R}^3$ coordinate vectors `![x, y, z]`. -/
def mkVec3R (x y z : ℝ) : Vec3R := ![x, y, z]

/-- Definitional unfolding of `mkVec3R`. -/
theorem mkVec3R_def (x y z : ℝ) : mkVec3R x y z = ![x, y, z] := by rfl

@[simp, grind =]
theorem mkVec3R_zero (x y z : ℝ) : mkVec3R x y z 0 = x := by rfl

@[simp, grind =]
theorem mkVec3R_one (x y z : ℝ) : mkVec3R x y z 1 = y := by rfl

@[simp, grind =]
theorem mkVec3R_two (x y z : ℝ) : mkVec3R x y z 2 = z := by rfl

/-- Unit axial vector $\mathbf{e}_x = (1, 0, 0)^t$ along the waveguide propagation axis. -/
def eXNormal : Vec3R := stdBasisR 0

/-- Definitional unfolding of `eXNormal`. -/
theorem eXNormal_def : eXNormal = stdBasisR 0 := by rfl

@[simp, grind =]
theorem eXNormal_apply (i : Fin 3) : eXNormal i = if i = 0 then 1 else 0 := by
  rw [eXNormal_def, stdBasisR_apply, eq_comm]

/-- Opposite axial normal $-\mathbf{e}_x = (-1, 0, 0)^t$. -/
def negEXNormal : Vec3R := -eXNormal

/-- Definitional unfolding of `negEXNormal`. -/
theorem negEXNormal_def : negEXNormal = -eXNormal := by rfl

@[simp, grind =]
theorem negEXNormal_apply (i : Fin 3) : negEXNormal i = if i = 0 then -1 else 0 := by
  rw [negEXNormal_def, Pi.neg_apply, eXNormal_apply]
  split_ifs <;> simp

/-- Transverse partial derivative $\partial_y f(y, z)$ via Fréchet derivative in direction
`(1, 0)`. -/
noncomputable def partialY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ℝ × ℝ) → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ f p (1, 0)

/-- Definitional unfolding of `partialY`. -/
theorem partialY_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ℝ × ℝ) → E) (p : ℝ × ℝ) : partialY f p = fderiv ℝ f p (1, 0) := by rfl

/-- Evaluation of `partialY`. -/
@[simp, grind =]
theorem partialY_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ℝ × ℝ) → E) (p : ℝ × ℝ) : partialY f p = fderiv ℝ f p (1, 0) := by rfl

/-- Transverse partial derivative $\partial_z f(y, z)$ via Fréchet derivative in direction
`(0, 1)`. -/
noncomputable def partialZ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ℝ × ℝ) → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ f p (0, 1)

/-- Definitional unfolding of `partialZ`. -/
theorem partialZ_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ℝ × ℝ) → E) (p : ℝ × ℝ) : partialZ f p = fderiv ℝ f p (0, 1) := by rfl

/-- Evaluation of `partialZ`. -/
@[simp, grind =]
theorem partialZ_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ℝ × ℝ) → E) (p : ℝ × ℝ) : partialZ f p = fderiv ℝ f p (0, 1) := by rfl

/-- Two-dimensional scalar Laplacian $\Delta_{(y,z)} \varphi = \partial_y^2 \varphi +
\partial_z^2 \varphi$ on the cross section. -/
noncomputable def laplacian2D (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialY (partialY φ) p + partialZ (partialZ φ) p

/-- Definitional unfolding of `laplacian2D`. -/
theorem laplacian2D_def (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    laplacian2D φ p = partialY (partialY φ) p + partialZ (partialZ φ) p := by rfl

/-- Evaluation of `laplacian2D`. -/
@[simp, grind =]
theorem laplacian2D_apply (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    laplacian2D φ p = partialY (partialY φ) p + partialZ (partialZ φ) p := by rfl

/-- Componentwise 3D vector Laplacian $\mathbf{\Delta} u = (\Delta u_x, \Delta u_y, \Delta u_z)$
on $\mathbb{C}^3$-valued fields. -/
noncomputable def vecLaplacian3DC (u : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  fun j ↦ ∑ i : Fin 3, partialDerivC i (partialDerivC i (fun y ↦ u y j)) x

/-- Definitional unfolding of `vecLaplacian3DC`. -/
theorem vecLaplacian3DC_def (u : Vec3R → Vec3C) (x : Vec3R) :
    vecLaplacian3DC u x =
      fun j ↦ ∑ i : Fin 3, partialDerivC i (partialDerivC i (fun y ↦ u y j)) x := by rfl

/-- Component evaluation of `vecLaplacian3DC`. -/
@[simp, grind =]
theorem vecLaplacian3DC_apply (u : Vec3R → Vec3C) (x : Vec3R) (j : Fin 3) :
    vecLaplacian3DC u x j =
      ∑ i : Fin 3, partialDerivC i (partialDerivC i (fun y ↦ u y j)) x := by rfl

end GeometryAndCalculus

/-! ### 2. Modal Fields, Eigenproblems, and Transverse Recovery -/

section ModeDefinitions

/-- The three mutually exclusive waveguide modal families (`arXiv:2502.15548v3`, Section 2):
transverse electric (`TE`), transverse magnetic (`TM`), and transverse electromagnetic (`TEM`). -/
inductive ModalFamily : Type
  | TE
  | TM
  | TEM
  deriving DecidableEq, Repr

/-- Unified modal curl-diagonalization symbol $\eta_i^{\rm T} := \mu_i^{\rm T,+}$
(`paper_SciComp.tex:742-751`): $\eta^{\rm TE} = i\beta$, $\eta^{\rm TM} = i k^2 / \beta$,
and $\eta^{\rm TEM} = i k$. -/
noncomputable def ModalFamily.eta (T : ModalFamily) (k β : ℂ) : ℂ :=
  match T with
  | .TE => Complex.I * β
  | .TM => Complex.I * (k ^ 2 / β)
  | .TEM => Complex.I * k

/-- Definitional unfolding of `ModalFamily.eta`. -/
theorem ModalFamily.eta_def (T : ModalFamily) (k β : ℂ) :
    T.eta k β =
      match T with
      | .TE => Complex.I * β
      | .TM => Complex.I * (k ^ 2 / β)
      | .TEM => Complex.I * k := by rfl

@[simp, grind =]
theorem ModalFamily.eta_te (k β : ℂ) : ModalFamily.TE.eta k β = Complex.I * β := by rfl

@[simp, grind =]
theorem ModalFamily.eta_tm (k β : ℂ) : ModalFamily.TM.eta k β = Complex.I * (k ^ 2 / β) := by rfl

@[simp, grind =]
theorem ModalFamily.eta_tem (k β : ℂ) : ModalFamily.TEM.eta k β = Complex.I * k := by rfl

/-- Effective axial wavenumber $\beta_i^{\rm T}$ (`paper_SciComp.tex:490`): $\beta$ for `TE`
and `TM`, and $k$ for `TEM`. -/
def ModalFamily.axialWavenumber (T : ModalFamily) (k β : ℂ) : ℂ :=
  match T with
  | .TE => β
  | .TM => β
  | .TEM => k

/-- Definitional unfolding of `ModalFamily.axialWavenumber`. -/
theorem ModalFamily.axialWavenumber_def (T : ModalFamily) (k β : ℂ) :
    T.axialWavenumber k β =
      match T with
      | .TE => β
      | .TM => β
      | .TEM => k := by rfl

@[simp, grind =]
theorem ModalFamily.axialWavenumber_te (k β : ℂ) :
    ModalFamily.TE.axialWavenumber k β = β := by rfl

@[simp, grind =]
theorem ModalFamily.axialWavenumber_tm (k β : ℂ) :
    ModalFamily.TM.axialWavenumber k β = β := by rfl

@[simp, grind =]
theorem ModalFamily.axialWavenumber_tem (k β : ℂ) :
    ModalFamily.TEM.axialWavenumber k β = k := by rfl

/-- Separable waveguide mode field $x \mapsto e^{i \beta x_0} \widehat{\mathbf{U}}(x_1, x_2)$. -/
noncomputable def waveguideModeField (β : ℂ) (Uhat : (ℝ × ℝ) → Vec3C) (x : Vec3R) : Vec3C :=
  Complex.exp (Complex.I * β * (x 0 : ℂ)) • Uhat (x 1, x 2)

/-- Definitional unfolding of `waveguideModeField`. -/
theorem waveguideModeField_def (β : ℂ) (Uhat : (ℝ × ℝ) → Vec3C) (x : Vec3R) :
    waveguideModeField β Uhat x =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) • Uhat (x 1, x 2) := by rfl

/-- Evaluation of `waveguideModeField`. -/
@[simp, grind =]
theorem waveguideModeField_apply (β : ℂ) (Uhat : (ℝ × ℝ) → Vec3C) (x : Vec3R) :
    waveguideModeField β Uhat x =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) • Uhat (x 1, x 2) := by rfl

/-- Classical Neumann Laplacian eigenpair $(\varphi, \lambda)$ on an open cross section
$S \subseteq \mathbb{R}^2$ with outward boundary normal field $\nu$. -/
def IsNeumannEigenpair (S : Set (ℝ × ℝ)) (ν : (ℝ × ℝ) → ℝ × ℝ)
    (φ : (ℝ × ℝ) → ℂ) (lam : ℂ) : Prop :=
  IsOpen S ∧
    ContDiffOn ℝ 2 φ S ∧
    ContinuousOn φ (closure S) ∧
    (∀ p ∈ frontier S, DifferentiableAt ℝ φ p) ∧
    ContinuousOn (fderiv ℝ φ) (closure S) ∧
    (∃ p ∈ S, φ p ≠ 0) ∧
    (∀ p ∈ S, -laplacian2D φ p = lam * φ p) ∧
    (∀ p ∈ frontier S, (ν p).1 • partialY φ p + (ν p).2 • partialZ φ p = 0)

/-- Definitional unfolding of `IsNeumannEigenpair`. -/
theorem isNeumannEigenpair_def (S : Set (ℝ × ℝ)) (ν : (ℝ × ℝ) → ℝ × ℝ)
    (φ : (ℝ × ℝ) → ℂ) (lam : ℂ) :
    IsNeumannEigenpair S ν φ lam ↔
      IsOpen S ∧ ContDiffOn ℝ 2 φ S ∧ ContinuousOn φ (closure S) ∧
      (∀ p ∈ frontier S, DifferentiableAt ℝ φ p) ∧
      ContinuousOn (fderiv ℝ φ) (closure S) ∧
      (∃ p ∈ S, φ p ≠ 0) ∧ (∀ p ∈ S, -laplacian2D φ p = lam * φ p) ∧
      (∀ p ∈ frontier S, (ν p).1 • partialY φ p + (ν p).2 • partialZ φ p = 0) := by
  exact Iff.rfl

/-- Classical Dirichlet Laplacian eigenpair $(\varphi, \lambda)$ on an open cross section
$S \subseteq \mathbb{R}^2$. -/
def IsDirichletEigenpair (S : Set (ℝ × ℝ)) (φ : (ℝ × ℝ) → ℂ) (lam : ℂ) : Prop :=
  IsOpen S ∧
    ContDiffOn ℝ 2 φ S ∧
    ContinuousOn φ (closure S) ∧
    (∃ p ∈ S, φ p ≠ 0) ∧
    (∀ p ∈ S, -laplacian2D φ p = lam * φ p) ∧
    (∀ p ∈ frontier S, φ p = 0)

/-- Definitional unfolding of `IsDirichletEigenpair`. -/
theorem isDirichletEigenpair_def (S : Set (ℝ × ℝ)) (φ : (ℝ × ℝ) → ℂ) (lam : ℂ) :
    IsDirichletEigenpair S φ lam ↔
      IsOpen S ∧ ContDiffOn ℝ 2 φ S ∧ ContinuousOn φ (closure S) ∧
      (∃ p ∈ S, φ p ≠ 0) ∧ (∀ p ∈ S, -laplacian2D φ p = lam * φ p) ∧
      (∀ p ∈ frontier S, φ p = 0) := by
  exact Iff.rfl

/-- Transverse TE electric mode profile $\widehat{\mathbf{E}}^{\rm TE} = (0, \frac{i\omega\mu}
{\lambda^{\mathcal N}} \partial_z \varphi, -\frac{i\omega\mu}{\lambda^{\mathcal N}}
\partial_y \varphi)$ generated by a Neumann eigenfunction $\varphi$. -/
noncomputable def teModeProfileE (ω μ lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) : Vec3C :=
  ![0, (Complex.I * ω * μ / lam) * partialZ φ p, -(Complex.I * ω * μ / lam) * partialY φ p]

/-- Definitional unfolding of `teModeProfileE`. -/
theorem teModeProfileE_def (ω μ lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    teModeProfileE ω μ lam φ p =
      ![0, (Complex.I * ω * μ / lam) * partialZ φ p,
        -(Complex.I * ω * μ / lam) * partialY φ p] := by rfl

@[simp, grind =]
theorem teModeProfileE_zero (ω μ lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    teModeProfileE ω μ lam φ p 0 = 0 := by rfl

@[simp, grind =]
theorem teModeProfileE_one (ω μ lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    teModeProfileE ω μ lam φ p 1 = (Complex.I * ω * μ / lam) * partialZ φ p := by rfl

@[simp, grind =]
theorem teModeProfileE_two (ω μ lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    teModeProfileE ω μ lam φ p 2 = -(Complex.I * ω * μ / lam) * partialY φ p := by rfl

/-- Transverse TE magnetic mode profile $\widehat{\mathbf{H}}^{\rm TE,\pm} = (\varphi,
\pm \frac{i\beta}{\lambda^{\mathcal N}} \partial_y \varphi, \pm \frac{i\beta}
{\lambda^{\mathcal N}} \partial_z \varphi)$ generated by a Neumann eigenfunction $\varphi$. -/
noncomputable def teModeProfileH (β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) : Vec3C :=
  ![φ p, (Complex.I * β / lam) * partialY φ p, (Complex.I * β / lam) * partialZ φ p]

/-- Definitional unfolding of `teModeProfileH`. -/
theorem teModeProfileH_def (β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    teModeProfileH β lam φ p =
      ![φ p, (Complex.I * β / lam) * partialY φ p, (Complex.I * β / lam) * partialZ φ p] := by
  rfl

@[simp, grind =]
theorem teModeProfileH_zero (β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    teModeProfileH β lam φ p 0 = φ p := by rfl

@[simp, grind =]
theorem teModeProfileH_one (β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    teModeProfileH β lam φ p 1 = (Complex.I * β / lam) * partialY φ p := by rfl

@[simp, grind =]
theorem teModeProfileH_two (β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    teModeProfileH β lam φ p 2 = (Complex.I * β / lam) * partialZ φ p := by rfl

/-- Transverse TM electric mode profile $\widehat{\mathbf{E}}^{\rm TM,s} = (s \varphi,
\frac{i\beta}{\lambda^{\mathcal D}} \partial_y \varphi, \frac{i\beta}{\lambda^{\mathcal D}}
\partial_z \varphi)$ with orientation sign $s \in \{+1, -1\}$ (paired with axial wavenumber
$s \beta$ so $(\widehat{E}_y, \widehat{E}_z)$ is independent of propagation direction). -/
noncomputable def tmModeProfileE (s β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) : Vec3C :=
  ![s * φ p, (Complex.I * β / lam) * partialY φ p, (Complex.I * β / lam) * partialZ φ p]

/-- Definitional unfolding of `tmModeProfileE`. -/
theorem tmModeProfileE_def (s β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    tmModeProfileE s β lam φ p =
      ![s * φ p, (Complex.I * β / lam) * partialY φ p,
        (Complex.I * β / lam) * partialZ φ p] := by rfl

@[simp, grind =]
theorem tmModeProfileE_zero (s β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    tmModeProfileE s β lam φ p 0 = s * φ p := by rfl

@[simp, grind =]
theorem tmModeProfileE_one (s β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    tmModeProfileE s β lam φ p 1 = (Complex.I * β / lam) * partialY φ p := by rfl

@[simp, grind =]
theorem tmModeProfileE_two (s β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    tmModeProfileE s β lam φ p 2 = (Complex.I * β / lam) * partialZ φ p := by rfl

/-- Transverse TM magnetic mode profile $\widehat{\mathbf{H}}^{\rm TM,s} = (0,
-s \frac{i\omega\varepsilon}{\lambda^{\mathcal D}} \partial_z \varphi,
s \frac{i\omega\varepsilon}{\lambda^{\mathcal D}} \partial_y \varphi)$ paired with
`tmModeProfileE s β lam φ`. -/
noncomputable def tmModeProfileH (s ω ε lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) : Vec3C :=
  ![0, -s * (Complex.I * ω * ε / lam) * partialZ φ p,
    s * (Complex.I * ω * ε / lam) * partialY φ p]

/-- Definitional unfolding of `tmModeProfileH`. -/
theorem tmModeProfileH_def (s ω ε lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    tmModeProfileH s ω ε lam φ p =
      ![0, -s * (Complex.I * ω * ε / lam) * partialZ φ p,
        s * (Complex.I * ω * ε / lam) * partialY φ p] := by rfl

@[simp, grind =]
theorem tmModeProfileH_zero (s ω ε lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    tmModeProfileH s ω ε lam φ p 0 = 0 := by rfl

@[simp, grind =]
theorem tmModeProfileH_one (s ω ε lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    tmModeProfileH s ω ε lam φ p 1 =
      -s * (Complex.I * ω * ε / lam) * partialZ φ p := by rfl

@[simp, grind =]
theorem tmModeProfileH_two (s ω ε lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    tmModeProfileH s ω ε lam φ p 2 =
      s * (Complex.I * ω * ε / lam) * partialY φ p := by rfl

/-- TEM electric mode profile $\widehat{\mathbf{E}}^{\rm TEM} = (0, \partial_y \psi,
\partial_z \psi)$ generated by a harmonic potential $\psi$ on $S$. -/
noncomputable def temModeProfileE (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) : Vec3C :=
  ![0, partialY ψ p, partialZ ψ p]

/-- Definitional unfolding of `temModeProfileE`. -/
theorem temModeProfileE_def (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    temModeProfileE ψ p = ![0, partialY ψ p, partialZ ψ p] := by rfl

@[simp, grind =]
theorem temModeProfileE_zero (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    temModeProfileE ψ p 0 = 0 := by rfl

@[simp, grind =]
theorem temModeProfileE_one (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    temModeProfileE ψ p 1 = partialY ψ p := by rfl

@[simp, grind =]
theorem temModeProfileE_two (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    temModeProfileE ψ p 2 = partialZ ψ p := by rfl

/-- TEM magnetic mode profile $\widehat{\mathbf{H}}^{\rm TEM,\pm} = (0, \mp \frac{\beta}
{\omega \mu} \partial_z \psi, \pm \frac{\beta}{\omega \mu} \partial_y \psi)$ associated with
$\beta = \pm k$. -/
noncomputable def temModeProfileH (β ω μ : ℂ) (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) : Vec3C :=
  ![0, -(β / (ω * μ)) * partialZ ψ p, (β / (ω * μ)) * partialY ψ p]

/-- Definitional unfolding of `temModeProfileH`. -/
theorem temModeProfileH_def (β ω μ : ℂ) (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    temModeProfileH β ω μ ψ p =
      ![0, -(β / (ω * μ)) * partialZ ψ p, (β / (ω * μ)) * partialY ψ p] := by rfl

@[simp, grind =]
theorem temModeProfileH_zero (β ω μ : ℂ) (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    temModeProfileH β ω μ ψ p 0 = 0 := by rfl

@[simp, grind =]
theorem temModeProfileH_one (β ω μ : ℂ) (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    temModeProfileH β ω μ ψ p 1 = -(β / (ω * μ)) * partialZ ψ p := by rfl

@[simp, grind =]
theorem temModeProfileH_two (β ω μ : ℂ) (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    temModeProfileH β ω μ ψ p 2 = (β / (ω * μ)) * partialY ψ p := by rfl

/-- The $4 \times 4$ transverse recovery matrix in `\eqref{eq:syst-recov-2}` with admittance
parameter $c = -(i\omega\varepsilon - \sigma)$, impedance parameter $d = i\omega\mu$, and axial
wavenumber $\beta$. -/
def recoveryMatrix4 (c d β : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c
    | 0, 3 => Complex.I * β
    | 1, 1 => c
    | 1, 2 => -Complex.I * β
    | 2, 1 => Complex.I * β
    | 2, 2 => d
    | 3, 0 => -Complex.I * β
    | 3, 3 => d
    | _, _ => 0

/-- Definitional unfolding of `recoveryMatrix4`. -/
theorem recoveryMatrix4_def (c d β : ℂ) :
    recoveryMatrix4 c d β = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => c
      | 0, 3 => Complex.I * β
      | 1, 1 => c
      | 1, 2 => -Complex.I * β
      | 2, 1 => Complex.I * β
      | 2, 2 => d
      | 3, 0 => -Complex.I * β
      | 3, 3 => d
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `recoveryMatrix4`. -/
@[simp, grind =]
theorem recoveryMatrix4_apply (c d β : ℂ) (i j : Fin 4) :
    recoveryMatrix4 c d β i j =
      match i, j with
      | 0, 0 => c
      | 0, 3 => Complex.I * β
      | 1, 1 => c
      | 1, 2 => -Complex.I * β
      | 2, 1 => Complex.I * β
      | 2, 2 => d
      | 3, 0 => -Complex.I * β
      | 3, 3 => d
      | _, _ => 0 := by rfl

end ModeDefinitions

/-! ### 3. Overlapping Subdomain Decomposition and Transmission Operators -/

section SubdomainAndOperators

/-- Overlapping strip-wise decomposition of $[a_0, b_{N-1}]$ into $N \ge 1$ subdomains
$\Omega_l = [a_l, b_l] \times S$ with core length $L > 0$ and overlap $\delta > 0$, so
$b_l - a_l = L + 2\delta$ and $b_{l-1} - a_l = \delta$. -/
@[ext]
structure SubdomainDecomp : Type where
  /-- Number of subdomains $N \ge 1$. -/
  N : ℕ
  /-- Nonemptiness of the subdomain chain. -/
  hN : 1 ≤ N
  /-- Left endpoint $a_1$ of the first subdomain. -/
  a₀ : ℝ
  /-- Core subdomain length $L > 0$. -/
  L : ℝ
  /-- Positivity of $L$. -/
  hL : 0 < L
  /-- Overlap width $\delta > 0$ between consecutive subdomains. -/
  δ : ℝ
  /-- Positivity of $\delta$. -/
  hδ : 0 < δ

/-- Left axial endpoint $a_l = a_0 + l (L + \delta)$ of the $l$-th subdomain ($0$-indexed). -/
def SubdomainDecomp.leftEnd (D : SubdomainDecomp) (l : ℕ) : ℝ :=
  D.a₀ + (l : ℝ) * (D.L + D.δ)

/-- Definitional unfolding of `SubdomainDecomp.leftEnd`. -/
theorem SubdomainDecomp.leftEnd_def (D : SubdomainDecomp) (l : ℕ) :
    D.leftEnd l = D.a₀ + (l : ℝ) * (D.L + D.δ) := by rfl

/-- Evaluation of `SubdomainDecomp.leftEnd`. -/
@[simp, grind =]
theorem SubdomainDecomp.leftEnd_apply (D : SubdomainDecomp) (l : ℕ) :
    D.leftEnd l = D.a₀ + (l : ℝ) * (D.L + D.δ) := by rfl

/-- Right axial endpoint $b_l = a_l + L + 2\delta$ of the $l$-th subdomain ($0$-indexed). -/
def SubdomainDecomp.rightEnd (D : SubdomainDecomp) (l : ℕ) : ℝ :=
  D.leftEnd l + D.L + 2 * D.δ

/-- Definitional unfolding of `SubdomainDecomp.rightEnd`. -/
theorem SubdomainDecomp.rightEnd_def (D : SubdomainDecomp) (l : ℕ) :
    D.rightEnd l = D.leftEnd l + D.L + 2 * D.δ := by rfl

/-- Evaluation of `SubdomainDecomp.rightEnd`. -/
@[simp, grind =]
theorem SubdomainDecomp.rightEnd_apply (D : SubdomainDecomp) (l : ℕ) :
    D.rightEnd l = D.leftEnd l + D.L + 2 * D.δ := by rfl

/-- The $l$-th truncated waveguide subdomain $\Omega_l = [a_l, b_l] \times S \subseteq
\mathbb{R}^3$. -/
def SubdomainDecomp.subdomain (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : ℕ) : Set Vec3R :=
  {x : Vec3R | D.leftEnd l ≤ x 0 ∧ x 0 ≤ D.rightEnd l ∧ (x 1, x 2) ∈ S}

/-- Definitional unfolding of `SubdomainDecomp.subdomain`. -/
theorem SubdomainDecomp.subdomain_def (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : ℕ) :
    D.subdomain S l =
      {x : Vec3R | D.leftEnd l ≤ x 0 ∧ x 0 ≤ D.rightEnd l ∧ (x 1, x 2) ∈ S} := by rfl

/-- Membership characterization for `SubdomainDecomp.subdomain`. -/
@[simp, grind =]
theorem SubdomainDecomp.mem_subdomain_iff {D : SubdomainDecomp} {S : Set (ℝ × ℝ)} {l : ℕ}
    {x : Vec3R} :
    x ∈ D.subdomain S l ↔ D.leftEnd l ≤ x 0 ∧ x 0 ≤ D.rightEnd l ∧ (x 1, x 2) ∈ S := by
  exact Iff.rfl

/-- Global truncated waveguide $\widetilde{\Omega} = [a_0, b_{N-1}] \times S$. -/
def SubdomainDecomp.globalDomain (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) : Set Vec3R :=
  {x : Vec3R | D.leftEnd 0 ≤ x 0 ∧ x 0 ≤ D.rightEnd (D.N - 1) ∧ (x 1, x 2) ∈ S}

/-- Definitional unfolding of `SubdomainDecomp.globalDomain`. -/
theorem SubdomainDecomp.globalDomain_def (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) :
    D.globalDomain S =
      {x : Vec3R | D.leftEnd 0 ≤ x 0 ∧ x 0 ≤ D.rightEnd (D.N - 1) ∧ (x 1, x 2) ∈ S} := by rfl

/-- Membership characterization for `SubdomainDecomp.globalDomain`. -/
@[simp, grind =]
theorem SubdomainDecomp.mem_globalDomain_iff {D : SubdomainDecomp} {S : Set (ℝ × ℝ)} {x : Vec3R} :
    x ∈ D.globalDomain S ↔
      D.leftEnd 0 ≤ x 0 ∧ x 0 ≤ D.rightEnd (D.N - 1) ∧ (x 1, x 2) ∈ S := by exact Iff.rfl

/-- Second-order Maxwell operator $\mathcal{L}(\mathbf{E}) = \nabla \times (\nabla \times
\mathbf{E}) - k^2 \mathbf{E}$. -/
noncomputable def maxwellSecondOrderOp (k : ℂ) (E : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  curlCurl3DC E x - (k ^ 2) • E x

/-- Definitional unfolding of `maxwellSecondOrderOp`. -/
theorem maxwellSecondOrderOp_def (k : ℂ) (E : Vec3R → Vec3C) (x : Vec3R) :
    maxwellSecondOrderOp k E x = curlCurl3DC E x - (k ^ 2) • E x := by rfl

/-- Evaluation of `maxwellSecondOrderOp`. -/
@[simp, grind =]
theorem maxwellSecondOrderOp_apply (k : ℂ) (E : Vec3R → Vec3C) (x : Vec3R) :
    maxwellSecondOrderOp k E x = curlCurl3DC E x - (k ^ 2) • E x := by rfl

/-- Schwarz interface boundary operator $\mathcal{B}(\mathbf{E}) = ((\nabla \times \mathbf{E})
\times \mathbf{n}) \times \mathbf{n} + \mathcal{T}(\mathbf{E} \times \mathbf{n})$. -/
noncomputable def schwarzBoundaryOp (n : Vec3R) (T : (Vec3R → Vec3C) → (Vec3R → Vec3C))
    (E : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  (curl3DC E x ⨯₃ realToComplexVec n) ⨯₃ realToComplexVec n +
    T (fun y ↦ E y ⨯₃ realToComplexVec n) x

/-- Definitional unfolding of `schwarzBoundaryOp`. -/
theorem schwarzBoundaryOp_def (n : Vec3R) (T : (Vec3R → Vec3C) → (Vec3R → Vec3C))
    (E : Vec3R → Vec3C) (x : Vec3R) :
    schwarzBoundaryOp n T E x =
      (curl3DC E x ⨯₃ realToComplexVec n) ⨯₃ realToComplexVec n +
        T (fun y ↦ E y ⨯₃ realToComplexVec n) x := by rfl

/-- Evaluation of `schwarzBoundaryOp`. -/
@[simp, grind =]
theorem schwarzBoundaryOp_apply (n : Vec3R) (T : (Vec3R → Vec3C) → (Vec3R → Vec3C))
    (E : Vec3R → Vec3C) (x : Vec3R) :
    schwarzBoundaryOp n T E x =
      (curl3DC E x ⨯₃ realToComplexVec n) ⨯₃ realToComplexVec n +
        T (fun y ↦ E y ⨯₃ realToComplexVec n) x := by rfl

/-- First-order absorbing / impedance transmission operator $\mathcal{T} = -i k\,\mathrm{Id}$. -/
def impedanceTransOp (k : ℂ) (v : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  (-Complex.I * k) • v x

/-- Definitional unfolding of `impedanceTransOp`. -/
theorem impedanceTransOp_def (k : ℂ) (v : Vec3R → Vec3C) (x : Vec3R) :
    impedanceTransOp k v x = (-Complex.I * k) • v x := by rfl

/-- Evaluation of `impedanceTransOp`. -/
@[simp, grind =]
theorem impedanceTransOp_apply (k : ℂ) (v : Vec3R → Vec3C) (x : Vec3R) :
    impedanceTransOp k v x = (-Complex.I * k) • v x := by rfl

/-- Complex PML stretched axial coordinate $\widetilde{x}(x)$ around $[a, b]$ with constant stretch
$\sigma$. -/
noncomputable def pmlStretchedCoord (a b σ x : ℝ) : ℂ :=
  if b < x then (x : ℂ) + Complex.I * (σ : ℂ) * ((x - b : ℝ) : ℂ)
  else if x < a then (x : ℂ) - Complex.I * (σ : ℂ) * ((x - a : ℝ) : ℂ)
  else (x : ℂ)

/-- Definitional unfolding of `pmlStretchedCoord`. -/
theorem pmlStretchedCoord_def (a b σ x : ℝ) :
    pmlStretchedCoord a b σ x =
      if b < x then (x : ℂ) + Complex.I * (σ : ℂ) * ((x - b : ℝ) : ℂ)
      else if x < a then (x : ℂ) - Complex.I * (σ : ℂ) * ((x - a : ℝ) : ℂ)
      else (x : ℂ) := by rfl

/-- Evaluation of `pmlStretchedCoord` on the right PML $x > b$. -/
theorem pmlStretchedCoord_of_gt {a b σ x : ℝ} (hx : b < x) :
    pmlStretchedCoord a b σ x = (x : ℂ) + Complex.I * (σ : ℂ) * ((x - b : ℝ) : ℂ) := by
  rw [pmlStretchedCoord_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- Evaluation of `pmlStretchedCoord` on the left PML $x < a$. -/
theorem pmlStretchedCoord_of_lt {a b σ x : ℝ} (hab : a ≤ b) (hx : x < a) :
    pmlStretchedCoord a b σ x = (x : ℂ) - Complex.I * (σ : ℂ) * ((x - a : ℝ) : ℂ) := by
  rw [pmlStretchedCoord_def, ite_eq_right_iff.mpr (fun h ↦ absurd (hx.le.trans hab) (not_le.mpr h)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- Evaluation of `pmlStretchedCoord` in the physical subdomain $[a, b]$. -/
theorem pmlStretchedCoord_of_mem_Icc {a b σ x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    pmlStretchedCoord a b σ x = (x : ℂ) := by
  rw [pmlStretchedCoord_def, ite_eq_right_iff.mpr (fun h ↦ absurd hxb (not_le.mpr h)),
    ite_eq_right_iff.mpr (fun h ↦ absurd hax (not_le.mpr h))]

/-- PML reflection ratio $\frac{1 + e^{2 i \beta (1 + i\sigma) \ell}}{1 - e^{2 i \beta (1 +
i\sigma) \ell}}$ appearing in the PML modal symbols. -/
noncomputable def pmlModalFactor (β σ ℓ : ℂ) : ℂ :=
  (1 + Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * ℓ)) /
    (1 - Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * ℓ))

/-- Definitional unfolding of `pmlModalFactor`. -/
theorem pmlModalFactor_def (β σ ℓ : ℂ) :
    pmlModalFactor β σ ℓ =
      (1 + Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * ℓ)) /
        (1 - Complex.exp (2 * Complex.I * β * (1 + Complex.I * σ) * ℓ)) := by rfl

/-- PML modal symbol for TE modes,
$\lambda_i^{\rm TE} = -i \beta_i^{\rm TE} \frac{1 + e^{2i\beta_i^{\rm TE}(1+i\sigma)\ell}}
{1 - e^{2i\beta_i^{\rm TE}(1+i\sigma)\ell}}$. -/
noncomputable def pmlModalSymbolTE (β σ ℓ : ℂ) : ℂ :=
  -Complex.I * β * pmlModalFactor β σ ℓ

/-- Definitional unfolding of `pmlModalSymbolTE`. -/
theorem pmlModalSymbolTE_def (β σ ℓ : ℂ) :
    pmlModalSymbolTE β σ ℓ = -Complex.I * β * pmlModalFactor β σ ℓ := by rfl

/-- PML modal symbol for TM modes,
$\lambda_i^{\rm TM} = -i \frac{k^2}{\beta_i^{\rm TM}}
\frac{1 + e^{2i\beta_i^{\rm TM}(1+i\sigma)\ell}}{1 - e^{2i\beta_i^{\rm TM}(1+i\sigma)\ell}}$. -/
noncomputable def pmlModalSymbolTM (k β σ ℓ : ℂ) : ℂ :=
  -Complex.I * (k ^ 2 / β) * pmlModalFactor β σ ℓ

/-- Definitional unfolding of `pmlModalSymbolTM`. -/
theorem pmlModalSymbolTM_def (k β σ ℓ : ℂ) :
    pmlModalSymbolTM k β σ ℓ = -Complex.I * (k ^ 2 / β) * pmlModalFactor β σ ℓ := by rfl

/-- PML modal symbol for TEM modes ($\beta = k$),
$\lambda_i^{\rm TEM} = -i k \frac{1 + e^{2ik(1+i\sigma)\ell}}{1 - e^{2ik(1+i\sigma)\ell}}$. -/
noncomputable def pmlModalSymbolTEM (k σ ℓ : ℂ) : ℂ :=
  -Complex.I * k * pmlModalFactor k σ ℓ

/-- Definitional unfolding of `pmlModalSymbolTEM`. -/
theorem pmlModalSymbolTEM_def (k σ ℓ : ℂ) :
    pmlModalSymbolTEM k σ ℓ = -Complex.I * k * pmlModalFactor k σ ℓ := by rfl

end SubdomainAndOperators

/-! ### 4. Per-Mode Interface Matrices and Block Toeplitz Iteration Matrix -/

section ModalIterationMatrices

/-- Local $2 \times 2$ subdomain interface matrix $M^{l,l}(\kappa, \lambda, \beta, a, b)$. -/
noncomputable def schwarzLocalMat (κ lam β a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (κ + lam) * Complex.exp (-Complex.I * β * a)
    | 0, 1 => (-κ + lam) * Complex.exp (Complex.I * β * a)
    | 1, 0 => (-κ + lam) * Complex.exp (-Complex.I * β * b)
    | 1, 1 => (κ + lam) * Complex.exp (Complex.I * β * b)

/-- Definitional unfolding of `schwarzLocalMat`. -/
theorem schwarzLocalMat_def (κ lam β a b : ℂ) :
    schwarzLocalMat κ lam β a b = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (κ + lam) * Complex.exp (-Complex.I * β * a)
      | 0, 1 => (-κ + lam) * Complex.exp (Complex.I * β * a)
      | 1, 0 => (-κ + lam) * Complex.exp (-Complex.I * β * b)
      | 1, 1 => (κ + lam) * Complex.exp (Complex.I * β * b) := by rfl

@[simp, grind =]
theorem schwarzLocalMat_apply (κ lam β a b : ℂ) (i j : Fin 2) :
    schwarzLocalMat κ lam β a b i j =
      match i, j with
      | 0, 0 => (κ + lam) * Complex.exp (-Complex.I * β * a)
      | 0, 1 => (-κ + lam) * Complex.exp (Complex.I * β * a)
      | 1, 0 => (-κ + lam) * Complex.exp (-Complex.I * β * b)
      | 1, 1 => (κ + lam) * Complex.exp (Complex.I * β * b) := by rfl

/-- Left-neighbor coupling matrix $M^{l,l-1}(\kappa, \lambda, \beta, a_l)$. -/
noncomputable def schwarzLeftMat (κ lam β a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (κ + lam) * Complex.exp (-Complex.I * β * a)
    | 0, 1 => (-κ + lam) * Complex.exp (Complex.I * β * a)
    | 1, _ => 0

/-- Definitional unfolding of `schwarzLeftMat`. -/
theorem schwarzLeftMat_def (κ lam β a : ℂ) :
    schwarzLeftMat κ lam β a = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (κ + lam) * Complex.exp (-Complex.I * β * a)
      | 0, 1 => (-κ + lam) * Complex.exp (Complex.I * β * a)
      | 1, _ => 0 := by rfl

@[simp, grind =]
theorem schwarzLeftMat_apply (κ lam β a : ℂ) (i j : Fin 2) :
    schwarzLeftMat κ lam β a i j =
      match i, j with
      | 0, 0 => (κ + lam) * Complex.exp (-Complex.I * β * a)
      | 0, 1 => (-κ + lam) * Complex.exp (Complex.I * β * a)
      | 1, _ => 0 := by rfl

/-- Right-neighbor coupling matrix $M^{l,l+1}(\kappa, \lambda, \beta, b_l)$. -/
noncomputable def schwarzRightMat (κ lam β b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => 0
    | 1, 0 => (-κ + lam) * Complex.exp (-Complex.I * β * b)
    | 1, 1 => (κ + lam) * Complex.exp (Complex.I * β * b)

/-- Definitional unfolding of `schwarzRightMat`. -/
theorem schwarzRightMat_def (κ lam β b : ℂ) :
    schwarzRightMat κ lam β b = Matrix.of fun i j ↦
      match i, j with
      | 0, _ => 0
      | 1, 0 => (-κ + lam) * Complex.exp (-Complex.I * β * b)
      | 1, 1 => (κ + lam) * Complex.exp (Complex.I * β * b) := by rfl

@[simp, grind =]
theorem schwarzRightMat_apply (κ lam β b : ℂ) (i j : Fin 2) :
    schwarzRightMat κ lam β b i j =
      match i, j with
      | 0, _ => 0
      | 1, 0 => (-κ + lam) * Complex.exp (-Complex.I * β * b)
      | 1, 1 => (κ + lam) * Complex.exp (Complex.I * β * b) := by rfl

/-- Common determinant $D = (\kappa + \lambda)^2 e^{i\beta(L+2\delta)} -
(-\kappa + \lambda)^2 e^{-i\beta(L+2\delta)}$ of each local interface matrix $M^{l,l}$. -/
noncomputable def schwarzDet (κ lam β L δ : ℂ) : ℂ :=
  (κ + lam) ^ 2 * Complex.exp (Complex.I * β * (L + 2 * δ)) -
    (-κ + lam) ^ 2 * Complex.exp (-Complex.I * β * (L + 2 * δ))

/-- Definitional unfolding of `schwarzDet`. -/
theorem schwarzDet_def (κ lam β L δ : ℂ) :
    schwarzDet κ lam β L δ =
      (κ + lam) ^ 2 * Complex.exp (Complex.I * β * (L + 2 * δ)) -
        (-κ + lam) ^ 2 * Complex.exp (-Complex.I * β * (L + 2 * δ)) := by rfl

/-- Cross-mode Schwarz transmission coefficient $a_i^{\rm T}(\kappa)$ from Proposition
`\ref{prop:R-ite}`. -/
noncomputable def schwarzCoeffA (κ lam β L δ : ℂ) : ℂ :=
  ((lam ^ 2 - κ ^ 2) *
      (Complex.exp (Complex.I * β * (L + δ)) - Complex.exp (-Complex.I * β * (L + δ)))) /
    schwarzDet κ lam β L δ

/-- Definitional unfolding of `schwarzCoeffA`. -/
theorem schwarzCoeffA_def (κ lam β L δ : ℂ) :
    schwarzCoeffA κ lam β L δ =
      ((lam ^ 2 - κ ^ 2) *
          (Complex.exp (Complex.I * β * (L + δ)) - Complex.exp (-Complex.I * β * (L + δ)))) /
        schwarzDet κ lam β L δ := by rfl

/-- Same-direction Schwarz overlap damping coefficient $b_i^{\rm T}(\kappa)$ from Proposition
`\ref{prop:R-ite}`. -/
noncomputable def schwarzCoeffB (κ lam β L δ : ℂ) : ℂ :=
  ((κ + lam) ^ 2 * Complex.exp (Complex.I * β * δ) -
      (lam - κ) ^ 2 * Complex.exp (-Complex.I * β * δ)) /
    schwarzDet κ lam β L δ

/-- Definitional unfolding of `schwarzCoeffB`. -/
theorem schwarzCoeffB_def (κ lam β L δ : ℂ) :
    schwarzCoeffB κ lam β L δ =
      ((κ + lam) ^ 2 * Complex.exp (Complex.I * β * δ) -
          (lam - κ) ^ 2 * Complex.exp (-Complex.I * β * δ)) /
        schwarzDet κ lam β L δ := by rfl

/-- Superdiagonal $2 \times 2$ block $K^+ = \begin{pmatrix} 0 & 0 \\ a & b \end{pmatrix}$. -/
def blockKPlus (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => 0
    | 1, 0 => a
    | 1, 1 => b

/-- Definitional unfolding of `blockKPlus`. -/
theorem blockKPlus_def (a b : ℂ) :
    blockKPlus a b = Matrix.of fun i j ↦
      match i, j with
      | 0, _ => 0
      | 1, 0 => a
      | 1, 1 => b := by rfl

@[simp, grind =]
theorem blockKPlus_apply (a b : ℂ) (i j : Fin 2) :
    blockKPlus a b i j =
      match i, j with
      | 0, _ => 0
      | 1, 0 => a
      | 1, 1 => b := by rfl

/-- Subdiagonal $2 \times 2$ block $K^- = \begin{pmatrix} b & a \\ 0 & 0 \end{pmatrix}$. -/
def blockKMinus (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => b
    | 0, 1 => a
    | 1, _ => 0

/-- Definitional unfolding of `blockKMinus`. -/
theorem blockKMinus_def (a b : ℂ) :
    blockKMinus a b = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => b
      | 0, 1 => a
      | 1, _ => 0 := by rfl

@[simp, grind =]
theorem blockKMinus_apply (a b : ℂ) (i j : Fin 2) :
    blockKMinus a b i j =
      match i, j with
      | 0, 0 => b
      | 0, 1 => a
      | 1, _ => 0 := by rfl

/-- Global $2N \times 2N$ block-tridiagonal Toeplitz Schwarz iteration matrix $I^{\rm T}(i)$ with
superdiagonal blocks `blockKPlus a b`, subdiagonal blocks `blockKMinus a b`, and zero diagonal
blocks. -/
def schwarzIterMatrix (N : ℕ) (a b : ℂ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    if (p.1 : ℕ) + 1 = (q.1 : ℕ) then blockKPlus a b p.2 q.2
    else if (q.1 : ℕ) + 1 = (p.1 : ℕ) then blockKMinus a b p.2 q.2
    else 0

/-- Definitional unfolding of `schwarzIterMatrix`. -/
theorem schwarzIterMatrix_def (N : ℕ) (a b : ℂ) :
    schwarzIterMatrix N a b = Matrix.of fun p q ↦
      if (p.1 : ℕ) + 1 = (q.1 : ℕ) then blockKPlus a b p.2 q.2
      else if (q.1 : ℕ) + 1 = (p.1 : ℕ) then blockKMinus a b p.2 q.2
      else 0 := by rfl

@[simp, grind =]
theorem schwarzIterMatrix_apply (N : ℕ) (a b : ℂ) (p q : Fin N × Fin 2) :
    schwarzIterMatrix N a b p q =
      if (p.1 : ℕ) + 1 = (q.1 : ℕ) then blockKPlus a b p.2 q.2
      else if (q.1 : ℕ) + 1 = (p.1 : ℕ) then blockKMinus a b p.2 q.2
      else 0 := by rfl

end ModalIterationMatrices

end Papers.arxiv_2502_15548
