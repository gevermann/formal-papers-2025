module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Nathaniel Morgan, Dmitri
   Kuzmin, Jacob Moore, "A structure-preserving Lagrangian discontinuous Galerkin method using
   flux and slope limiting", arXiv:2510.25395, https://arxiv.org/abs/2510.25395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Governing Equations and Nodal Lagrangian DG Discretization

Formalizes Sections 2, 3, and 5.1 of Joshua Vedral, Nathaniel Morgan, Dmitri Kuzmin, and
Jacob Moore, *A structure-preserving Lagrangian discontinuous Galerkin method using flux and
slope limiting* (`arXiv:2510.25395`, 2025):

- Conserved Lagrangian state vector $\mathbb{U} = (\nu, \mathbf{u}, \tau)$ (`ConservedState`),
  isotropic Cauchy stress $\boldsymbol{\sigma} = -p\mathbf{I}$ (`isotropicStress`), polytropic
  ideal gas equation of state $p = (\gamma - 1)\varrho e$ (`idealGasPressure`, eq. (2.2)),
  and Lagrangian / subcell flux tensors (`lagrangianFlux`, `subcellFlux`, eqs. (3.1), (5.3)).
- Local consistent mass matrix (eq. (3.3)), lumped nodal masses, and
  semi-discrete nodal DG evolution equations (`dgSemiDiscreteRhs`, eq. (3.4)).
- Partition-of-unity cancellation of interior volume gradient terms, element-level conservation
  (eq. (3.6)), global conservation across conservative element interfaces, and reduction to the
  first-order subcell finite-volume element-average scheme (Remark 3.1, eqs. (5.1)–(5.4)).

## Main declarations

- `Papers.arxiv_2510_25395.ConservedState`: conserved hydrodynamic state
  $(\nu, \mathbf{u}, \tau)$.
- `Papers.arxiv_2510_25395.idealGasPressure`: polytropic ideal gas pressure
  $p = (\gamma - 1)\varrho e$.
- `Papers.arxiv_2510_25395.isotropicStress`: isotropic stress tensor
  $\boldsymbol{\sigma} = -p\mathbf{I}$.
- `Papers.arxiv_2510_25395.lagrangianFlux`: Lagrangian flux
  $\mathbb{H}(\mathbb{U}, \boldsymbol{\sigma})$.
- `Papers.arxiv_2510_25395.subcellFlux`: subcell flux
  $\mathbb{H}_{cps_f} = (-\mathbf{u}_p, p_{cps_f}\mathbf{I}, p_{cps_f}\mathbf{u}_p)$.
- `Papers.arxiv_2510_25395.dgSemiDiscreteElementSum_eq`: element-level conservation law
  (eq. (3.6)).
- `Papers.arxiv_2510_25395.dgSemiDiscreteGlobalSum_eq_zero`: global conservation across
  conservative element faces.
- `Papers.arxiv_2510_25395.fvElementAvgStep_eq`: equivalence between the forward-Euler element
  average update (eq. (5.2)) and the subcell finite-volume flux form (eq. (5.4)).

## Source correspondence

- `lanl_paper_new.tex`: Section 2 (eqs. (2.1)–(2.2)), Section 3 (eqs. (3.1)–(3.6), Remark 3.1),
  and Section 5.1 (eqs. (5.1)–(5.4)).

In `lanl_paper_new.tex`, eq. (5.3) appends a stray `= 0` at the end of the surface-integral
identity; `subcellSurfaceFlux_ne_zero_witness` exhibits a nontrivial subcell velocity flux where
this boundary sum is nonzero, confirming that eq. (5.4) uses the unequated subcell sum.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_25395

section GoverningEquations

/-- Vector of conserved Lagrangian hydrodynamic quantities $\mathbb{U} = (\nu, \mathbf{u}, \tau)$
in $d$ spatial dimensions, consisting of specific volume $\nu$, velocity $\mathbf{u}$, and
specific total energy $\tau$ (Section 2, eq. `(1)` and Section 3, eq. `(4)`). -/
@[ext]
structure ConservedState (d : ℕ) where
  /-- Specific volume $\nu = 1 / \varrho$. -/
  specVol : ℝ
  /-- Fluid velocity vector $\mathbf{u} \in \mathbb{R}^d$. -/
  vel : Fin d → ℝ
  /-- Specific total energy $\tau = e + \frac{1}{2} \|\mathbf{u}\|^2$. -/
  specEnergy : ℝ

namespace ConservedState

variable {d : ℕ}

instance : Zero (ConservedState d) where
  zero := ⟨0, fun _ ↦ 0, 0⟩

instance : Add (ConservedState d) where
  add U V := ⟨U.specVol + V.specVol, fun k ↦ U.vel k + V.vel k, U.specEnergy + V.specEnergy⟩

instance : Neg (ConservedState d) where
  neg U := ⟨-U.specVol, fun k ↦ -U.vel k, -U.specEnergy⟩

instance : Sub (ConservedState d) where
  sub U V := ⟨U.specVol - V.specVol, fun k ↦ U.vel k - V.vel k, U.specEnergy - V.specEnergy⟩

instance : SMul ℝ (ConservedState d) where
  smul c U := ⟨c * U.specVol, fun k ↦ c * U.vel k, c * U.specEnergy⟩

@[simp] theorem zero_specVol : (0 : ConservedState d).specVol = 0 := rfl
@[simp] theorem zero_vel (k : Fin d) : (0 : ConservedState d).vel k = 0 := rfl
@[simp] theorem zero_specEnergy : (0 : ConservedState d).specEnergy = 0 := rfl

@[simp] theorem add_specVol (U V : ConservedState d) :
    (U + V).specVol = U.specVol + V.specVol := rfl
@[simp] theorem add_vel (U V : ConservedState d) (k : Fin d) :
    (U + V).vel k = U.vel k + V.vel k := rfl
@[simp] theorem add_specEnergy (U V : ConservedState d) :
    (U + V).specEnergy = U.specEnergy + V.specEnergy := rfl

@[simp] theorem neg_specVol (U : ConservedState d) : (-U).specVol = -U.specVol := rfl
@[simp] theorem neg_vel (U : ConservedState d) (k : Fin d) : (-U).vel k = -U.vel k := rfl
@[simp] theorem neg_specEnergy (U : ConservedState d) : (-U).specEnergy = -U.specEnergy := rfl

@[simp] theorem sub_specVol (U V : ConservedState d) :
    (U - V).specVol = U.specVol - V.specVol := rfl
@[simp] theorem sub_vel (U V : ConservedState d) (k : Fin d) :
    (U - V).vel k = U.vel k - V.vel k := rfl
@[simp] theorem sub_specEnergy (U V : ConservedState d) :
    (U - V).specEnergy = U.specEnergy - V.specEnergy := rfl

@[simp] theorem smul_specVol (c : ℝ) (U : ConservedState d) :
    (c • U).specVol = c * U.specVol := rfl
@[simp] theorem smul_vel (c : ℝ) (U : ConservedState d) (k : Fin d) :
    (c • U).vel k = c * U.vel k := rfl
@[simp] theorem smul_specEnergy (c : ℝ) (U : ConservedState d) :
    (c • U).specEnergy = c * U.specEnergy := rfl

instance : AddCommGroup (ConservedState d) where
  add_assoc U V W := by ext <;> simp [add_assoc]
  zero_add U := by ext <;> simp
  add_zero U := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel U := by ext <;> simp
  add_comm U V := by ext <;> simp [add_comm]
  sub_eq_add_neg U V := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ (ConservedState d) where
  one_smul U := by ext <;> simp
  mul_smul a b U := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a U V := by ext <;> simp [mul_add]
  add_smul a b U := by ext <;> simp [add_mul]
  zero_smul U := by ext <;> simp

@[simp] theorem sum_specVol {α : Type*} (s : Finset α) (f : α → ConservedState d) :
    (∑ i ∈ s, f i).specVol = ∑ i ∈ s, (f i).specVol := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

@[simp] theorem sum_vel {α : Type*} (s : Finset α) (f : α → ConservedState d) (k : Fin d) :
    (∑ i ∈ s, f i).vel k = ∑ i ∈ s, (f i).vel k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

@[simp] theorem sum_specEnergy {α : Type*} (s : Finset α) (f : α → ConservedState d) :
    (∑ i ∈ s, f i).specEnergy = ∑ i ∈ s, (f i).specEnergy := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

end ConservedState

/-- Polytropic ideal gas equation of state $p = (\gamma - 1)\varrho e$ (Section 2, eq. `(2)`). -/
@[expose] def idealGasPressure (γ ρ e : ℝ) : ℝ :=
  (γ - 1) * ρ * e

@[simp]
theorem idealGasPressure_def (γ ρ e : ℝ) :
    idealGasPressure γ ρ e = (γ - 1) * ρ * e :=
  rfl

theorem idealGasPressure_pos {γ ρ e : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (he : 0 < e) :
    0 < idealGasPressure γ ρ e := by
  rw [idealGasPressure_def]
  exact mul_pos (mul_pos (sub_pos.mpr hγ) hρ) he

/-- Specific total energy $\tau = e + \frac{1}{2} \sum_{k=1}^d u_k^2$ in $d$ dimensions. -/
@[expose] def specificTotalEnergy {d : ℕ} (e : ℝ) (u : Fin d → ℝ) : ℝ :=
  e + (1 / 2 : ℝ) * ∑ k : Fin d, (u k) ^ 2

@[simp]
theorem specificTotalEnergy_def {d : ℕ} (e : ℝ) (u : Fin d → ℝ) :
    specificTotalEnergy e u = e + (1 / 2 : ℝ) * ∑ k : Fin d, (u k) ^ 2 :=
  rfl

/-- Isotropic gas-dynamics Cauchy stress tensor $\boldsymbol{\sigma} = -p \mathbf{I}$
(Section 2, line 144). -/
@[expose] def isotropicStress (d : ℕ) (p : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (-p) • (1 : Matrix (Fin d) (Fin d) ℝ)

@[simp]
theorem isotropicStress_def (d : ℕ) (p : ℝ) :
    isotropicStress d p = (-p) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

@[simp]
theorem isotropicStress_apply (d : ℕ) (p : ℝ) (i j : Fin d) :
    isotropicStress d p i j = if i = j then -p else 0 := by
  rw [isotropicStress_def, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Normal traction $\mathbf{n} \cdot \boldsymbol{\sigma}$ of the isotropic stress
$\boldsymbol{\sigma} = -p\mathbf{I}$ equals $-p\mathbf{n}$. -/
theorem normal_mul_isotropicStress {d : ℕ} (p : ℝ) (n : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, n i * isotropicStress d p i j) = -p * n j := by
  simp [isotropicStress_apply, mul_comm]

/-- Lagrangian flux tensor $\mathbb{H}(\mathbf{u}, \boldsymbol{\sigma}) =
(-\mathbf{u}, -\boldsymbol{\sigma}, -\boldsymbol{\sigma}\cdot\mathbf{u})$
(Section 3, eq. `(4)`). -/
@[expose] def lagrangianFlux {d : ℕ} (u : Fin d → ℝ) (σ : Matrix (Fin d) (Fin d) ℝ) :
    Fin d → ConservedState d :=
  fun k ↦ ⟨-u k, fun i ↦ -σ i k, -∑ i : Fin d, σ i k * u i⟩

@[simp]
theorem lagrangianFlux_def {d : ℕ} (u : Fin d → ℝ) (σ : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    lagrangianFlux u σ k = ⟨-u k, fun i ↦ -σ i k, -∑ i : Fin d, σ i k * u i⟩ :=
  rfl

/-- Normal contraction $\mathbb{H}(\mathbf{u}, \boldsymbol{\sigma}) \cdot \mathbf{n}$ of the
Lagrangian flux tensor with a unit normal vector $\mathbf{n} \in \mathbb{R}^d$. -/
@[expose] def lagrangianNormalFlux {d : ℕ} (u : Fin d → ℝ) (σ : Matrix (Fin d) (Fin d) ℝ)
    (n : Fin d → ℝ) : ConservedState d :=
  ∑ k : Fin d, n k • lagrangianFlux u σ k

@[simp]
theorem lagrangianNormalFlux_def {d : ℕ} (u : Fin d → ℝ) (σ : Matrix (Fin d) (Fin d) ℝ)
    (n : Fin d → ℝ) :
    lagrangianNormalFlux u σ n = ∑ k : Fin d, n k • lagrangianFlux u σ k :=
  rfl

/-- Subcell flux $\mathbb{H}_{cps_f} = (-\mathbf{u}_p, p_{cps_f}\mathbf{I}, p_{cps_f}\mathbf{u}_p)$
(Section 5.1, eq. `(13)`). -/
@[expose] def subcellFlux {d : ℕ} (u : Fin d → ℝ) (p : ℝ) : Fin d → ConservedState d :=
  fun k ↦ ⟨-u k, fun i ↦ if i = k then p else 0, p * u k⟩

theorem subcellFlux_def {d : ℕ} (u : Fin d → ℝ) (p : ℝ) (k : Fin d) :
    subcellFlux u p k = ⟨-u k, fun i ↦ if i = k then p else 0, p * u k⟩ :=
  rfl

/-- For isotropic stress $\boldsymbol{\sigma} = -p\mathbf{I}$, `subcellFlux u p` coincides
identically with `lagrangianFlux u (isotropicStress d p)`. -/
theorem subcellFlux_eq_lagrangianFlux_isotropicStress {d : ℕ} (u : Fin d → ℝ) (p : ℝ) :
    subcellFlux u p = lagrangianFlux u (isotropicStress d p) := by
  funext k
  ext i
  · simp [subcellFlux_def]
  · simp [subcellFlux_def, Matrix.one_apply]
  · simp [subcellFlux_def, Matrix.one_apply]

/-- Normal contraction $\mathbb{H}_{cps_f} \cdot \mathbf{n}_{cps_f}$ of the subcell flux
(Section 5.1, eq. `(13)`). -/
@[expose] def subcellNormalFlux {d : ℕ} (u : Fin d → ℝ) (p : ℝ) (n : Fin d → ℝ) :
    ConservedState d :=
  ∑ k : Fin d, n k • subcellFlux u p k

theorem subcellNormalFlux_def {d : ℕ} (u : Fin d → ℝ) (p : ℝ) (n : Fin d → ℝ) :
    subcellNormalFlux u p n = ∑ k : Fin d, n k • subcellFlux u p k :=
  rfl

@[simp]
theorem subcellNormalFlux_specVol {d : ℕ} (u : Fin d → ℝ) (p : ℝ) (n : Fin d → ℝ) :
    (subcellNormalFlux u p n).specVol = -∑ k : Fin d, n k * u k := by
  rw [subcellNormalFlux_def]
  simp [subcellFlux_def]

@[simp]
theorem subcellNormalFlux_vel {d : ℕ} (u : Fin d → ℝ) (p : ℝ) (n : Fin d → ℝ) (i : Fin d) :
    (subcellNormalFlux u p n).vel i = p * n i := by
  rw [subcellNormalFlux_def]
  simp [subcellFlux_def, mul_comm]

@[simp]
theorem subcellNormalFlux_specEnergy {d : ℕ} (u : Fin d → ℝ) (p : ℝ) (n : Fin d → ℝ) :
    (subcellNormalFlux u p n).specEnergy = p * ∑ k : Fin d, n k * u k := by
  rw [subcellNormalFlux_def]
  simp only [ConservedState.sum_specEnergy, ConservedState.smul_specEnergy, subcellFlux_def]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end GoverningEquations

section DiscontinuousGalerkinConservation

variable {ι κ : Type*}

/-- Semi-discrete nodal DG right-hand side for test function $i$ on element $\omega_c$
(Section 3, eq. `(7)`):
$\mathrm{RHS}_{c,i} = \int_{\omega_c} \nabla \Psi_i \cdot \mathbb{H}\,\mathrm{d}w -
\int_{\partial\omega_c} \Psi_i \mathbb{H}^*\,\mathrm{d}s$,
represented abstractly via the volume gradient pairing `volGrad i` and boundary trace
`bndFlux i`. -/
@[expose] def dgSemiDiscreteRhs {d : ℕ} (volGrad bndFlux : ι → ConservedState d) (i : ι) :
    ConservedState d :=
  volGrad i - bndFlux i

@[simp]
theorem dgSemiDiscreteRhs_def {d : ℕ} (volGrad bndFlux : ι → ConservedState d) (i : ι) :
    dgSemiDiscreteRhs volGrad bndFlux i = volGrad i - bndFlux i :=
  rfl

/-- Element-level conservation law (Section 3, eq. `(9)`): summing the semi-discrete DG equations
$\sum_{j \in s} m_{ij} \dot{\mathbb{U}}_j = \mathrm{RHS}_{c,i}$ over all basis functions $i \in s$
eliminates the interior volume term when $\sum_{i \in s} \nabla \Psi_i = 0$ (partition of unity)
and leaves only the boundary flux integral $-\sum_{i \in s} \int_{\partial\omega_c} \Psi_i
\mathbb{H}^*\,\mathrm{d}s$. -/
theorem dgSemiDiscreteElementSum_eq {d : ℕ} (s : Finset ι)
    (mass : ι → ι → ℝ) (uDot : ι → ConservedState d)
    (volGrad bndFlux : ι → ConservedState d)
    (hdg : ∀ i ∈ s, ∑ j ∈ s, mass i j • uDot j = dgSemiDiscreteRhs volGrad bndFlux i)
    (hpart : ∑ i ∈ s, volGrad i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, mass i j • uDot j = -∑ i ∈ s, bndFlux i := by
  have hsum : ∑ i ∈ s, ∑ j ∈ s, mass i j • uDot j =
      ∑ i ∈ s, dgSemiDiscreteRhs volGrad bndFlux i :=
    Finset.sum_congr rfl hdg
  rw [hsum]
  simp only [dgSemiDiscreteRhs_def, sub_eq_add_neg, Finset.sum_add_distrib, hpart, zero_add,
    Finset.sum_neg_distrib]

/-- Lumped-mass form of element-level conservation: writing $m_{c,j} = \sum_{i \in s} m_{ij}$,
the mass-weighted time derivative of the element average equals
$-\sum_{i \in s} \mathrm{bndFlux}_i$. -/
theorem dgSemiDiscreteLumpedSum_eq {d : ℕ} (s : Finset ι)
    (mass : ι → ι → ℝ) (uDot : ι → ConservedState d)
    (volGrad bndFlux : ι → ConservedState d)
    (hdg : ∀ i ∈ s, ∑ j ∈ s, mass i j • uDot j = dgSemiDiscreteRhs volGrad bndFlux i)
    (hpart : ∑ i ∈ s, volGrad i = 0) :
    ∑ j ∈ s, (∑ i ∈ s, mass i j) • uDot j = -∑ i ∈ s, bndFlux i := by
  have hrow : ∀ j ∈ s, (∑ i ∈ s, mass i j) • uDot j = ∑ i ∈ s, mass i j • uDot j := by
    intro j hj
    clear hdg hpart hj
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [add_smul, ih]
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  exact dgSemiDiscreteElementSum_eq s mass uDot volGrad bndFlux hdg hpart

/-- Global semi-discrete conservation across all mesh elements (Section 3, eq. `(9)`–line 237):
if every element obeys eq. `(7)` with partition-of-unity gradient cancellation and the net
numerical boundary flux summed over all elements vanishes ($\sum_{c \in \mathcal{E}} \int_{\partial
\omega_c} \mathbb{H}^*\,\mathrm{d}s = 0$), then the global mass-weighted rate of change vanishes. -/
theorem dgSemiDiscreteGlobalSum_eq_zero {d : ℕ} (cells : Finset κ) (nodes : κ → Finset ι)
    (mass : κ → ι → ι → ℝ) (uDot : κ → ι → ConservedState d)
    (volGrad bndFlux : κ → ι → ConservedState d)
    (hdg : ∀ c ∈ cells, ∀ i ∈ nodes c,
      ∑ j ∈ nodes c, mass c i j • uDot c j = dgSemiDiscreteRhs (volGrad c) (bndFlux c) i)
    (hpart : ∀ c ∈ cells, ∑ i ∈ nodes c, volGrad c i = 0)
    (hbnd : ∑ c ∈ cells, ∑ i ∈ nodes c, bndFlux c i = 0) :
    ∑ c ∈ cells, ∑ i ∈ nodes c, ∑ j ∈ nodes c, mass c i j • uDot c j = 0 := by
  have hcell : ∀ c ∈ cells,
      ∑ i ∈ nodes c, ∑ j ∈ nodes c, mass c i j • uDot c j = -∑ i ∈ nodes c, bndFlux c i := by
    intro c hc
    exact dgSemiDiscreteElementSum_eq (nodes c) (mass c) (uDot c) (volGrad c) (bndFlux c)
      (hdg c hc) (hpart c hc)
  rw [Finset.sum_congr rfl hcell, Finset.sum_neg_distrib, hbnd, neg_zero]

/-- Forward-Euler element-average update (Section 5.1, eqs. `(11)` and `(14)`):
$m_c (\bar{\mathbb{U}}_{h,c}^{n+1} - \bar{\mathbb{U}}_{h,c}^n) +
\Delta t \sum_{p \in \mathcal{P}(c)} \sum_{s_f \in \mathcal{SF}(c,p)}
a_{cps_f} \mathbb{H}_{cps_f} \cdot \mathbf{n}_{cps_f} = 0$. -/
theorem fvElementAvgStep_eq {d : ℕ} {P SF : Type*} (nodes : Finset P) (subfaces : P → Finset SF)
    (m_c dt : ℝ) (uAvgOld uAvgNew : ConservedState d)
    (area : P → SF → ℝ) (uNode : P → Fin d → ℝ) (pSub : P → SF → ℝ)
    (normal : P → SF → Fin d → ℝ)
    (hstep : m_c • (uAvgNew - uAvgOld) +
      dt • ∑ p ∈ nodes, ∑ sf ∈ subfaces p,
        area p sf • subcellNormalFlux (uNode p) (pSub p sf) (normal p sf) = 0) :
    m_c • uAvgNew = m_c • uAvgOld -
      dt • ∑ p ∈ nodes, ∑ sf ∈ subfaces p,
        area p sf • subcellNormalFlux (uNode p) (pSub p sf) (normal p sf) := by
  rw [smul_sub] at hstep
  have h := eq_neg_of_add_eq_zero_left hstep
  exact sub_eq_iff_eq_add'.mp h

/-- Counterexample witness for the stray `= 0` in eq. `\label{eq:avgssub}`
(`lanl_paper_new.tex:344`): on a 1D element with a single node/subface having $a = 1$, $n = 1$,
$u_p = 1$, and $p = 0$, the subcell normal flux sum has specific-volume component $-1 \neq 0$. -/
theorem subcellSurfaceFlux_ne_zero_witness :
    (subcellNormalFlux (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (fun _ : Fin 1 ↦ (1 : ℝ))).specVol ≠ 0 := by
  simp

end DiscontinuousGalerkinConservation

end Papers.arxiv_2510_25395
