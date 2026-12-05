module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Wensrich, Sean Holman, William
   Lionheart, Vladimir Luzin, Dylan Cuskelly, Oliver Kirstein, Filomena Salvemini,
   "Well-posedness and trivial solutions to inverse eigenstrain problems", arXiv:2502.14873
   (v1), https://arxiv.org/abs/2502.14873. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14873.ContinuumOps
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic

/-!
# Gauss-Ostrogradsky Divergence Domains, Integration by Parts, and Stress Balance

This module formalizes Gauss-Ostrogradsky divergence-flux domains `DomainFlux`, constructs a
concrete `DomainFlux` instance `boxDomainFlux` on arbitrary non-degenerate three-dimensional open
rectangular boxes $(a_0, b_0) \times (a_1, b_1) \times (a_2, b_2)$ via Mathlib's Bochner
divergence theorem, proves tensor integration by parts (`integral_tensorContract_symmGrad_eq`),
and proves the volume-averaged zero stress-balance theorem (`averageStress_eq_zero`) from
Wensrich et al. (`arXiv:2502.14873v1`, Section 2, lines 155–160, and Section 4, lines 236–239)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `DomainFlux`, `openBox3`, `closedBox3`, `boxBoundary3`, `boxSixFaceFlux`, `boxNormal`,
  `boxDomainFlux`
* `integral_tensorContract_symmGrad_eq`: integration by parts
  $\int_\Omega \tau : \nabla_s U\,\mathrm{d}V =
  \int_{\partial\Omega} (\tau\cdot U)\cdot n\,\mathrm{d}A -
  \int_\Omega \mathrm{Div}(\tau)\cdot U\,\mathrm{d}V$.
* `averageStress_eq_zero`: stress-balance theorem $\int_\Omega \sigma\,\mathrm{d}V = 0$ for
  equilibrium ($\mathrm{Div}\,\sigma = 0$), traction-free ($\sigma\cdot n|_{\partial\Omega} = 0$)
  stress fields.

## Source correspondence

* Formalized version: `arXiv:2502.14873v1` (`manuscript.tex`).
* Equations `\eqref{NoTraction}`, `\eqref{Equilibrium}`, and stress balance (Section 2,
  lines 155–160): `DomainFlux`, `boxDomainFlux`, `averageStress_eq_zero`.
* Integration by parts in `\eqref{DecompPDE}` (Section 4, lines 236–239):
  `integral_tensorContract_symmGrad_eq`.

## Formalization Notes

* None in Section 2 or Section 4; see `README.md#formalization-notes` for Section 5 notes.
-/

public section

namespace Papers.arxiv_2502_14873

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise ENNReal

/-! ### 1. Gauss-Ostrogradsky Divergence Domains -/

/-- A bounded open domain $\Omega \subset \mathbb{R}^3$ with boundary $\partial\Omega$, unit
outward normal $n$, and Gauss-Ostrogradsky divergence-flux pairing (`\eqref{NoTraction}`,
`\eqref{Equilibrium}`). -/
structure DomainFlux where
  /-- Interior open domain $\Omega \subset \mathbb{R}^3$. -/
  domain : Set Vec3
  /-- Boundary $\partial\Omega \subset \mathbb{R}^3$. -/
  boundary : Set Vec3
  /-- Outward unit normal $n(x)$ on $\partial\Omega$. -/
  normal : Vec3 → Vec3
  /-- Outward boundary flux $\int_{\partial\Omega} F \cdot n \, \mathrm{d}A$. -/
  boundaryFlux : (Vec3 → Vec3) → ℝ
  /-- Openness of $\Omega$. -/
  isOpen_domain : IsOpen domain
  /-- Boundary lies in the closure of $\Omega$. -/
  boundary_subset_closure : boundary ⊆ closure domain
  /-- Nonempty open interior ensures continuous nonnegative functions with nonpositive integral
  vanish on $\Omega$. -/
  eq_zero_of_continuousOn_of_integral_nonpos :
    ∀ f : Vec3 → ℝ, ContinuousOn f domain → IntegrableOn f domain →
      (∀ x ∈ domain, 0 ≤ f x) → (∫ x in domain, f x) ≤ 0 → ∀ x ∈ domain, f x = 0
  /-- Vanishing of boundary flux when $F \cdot n = 0$ on $\partial\Omega$. -/
  boundaryFlux_eq_zero_of_normal_dot_eq_zero :
    ∀ F : Vec3 → Vec3, (∀ x ∈ boundary, inner ℝ (F x) (normal x) = 0) → boundaryFlux F = 0
  /-- Gauss-Ostrogradsky divergence theorem $\int_\Omega \mathrm{div}\,F\,\mathrm{d}V =
  \int_{\partial\Omega} F \cdot n\,\mathrm{d}A$ for $C^1$ vector fields $F$. -/
  div_thm : ∀ F : Vec3 → Vec3, ContDiff ℝ 1 F →
    (∫ x in domain, vecDiv F x) = boundaryFlux F

/-! ### 2. Concrete Three-Dimensional Rectangular Boxes -/

/-- Open three-dimensional rectangular box $\{x \in \mathbb{R}^3 \mid \forall i,\,
a_i < x_i < b_i\}$. -/
@[expose] def openBox3 (a b : Fin 3 → ℝ) : Set Vec3 :=
  {x : Vec3 | ∀ i : Fin 3, a i < x i ∧ x i < b i}

theorem openBox3_def (a b : Fin 3 → ℝ) :
    openBox3 a b = {x : Vec3 | ∀ i : Fin 3, a i < x i ∧ x i < b i} := rfl

/-- Closed three-dimensional rectangular box $\{x \in \mathbb{R}^3 \mid \forall i,\,
a_i \le x_i \le b_i\}$. -/
@[expose] def closedBox3 (a b : Fin 3 → ℝ) : Set Vec3 :=
  {x : Vec3 | ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i}

theorem closedBox3_def (a b : Fin 3 → ℝ) :
    closedBox3 a b = {x : Vec3 | ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i} := rfl

/-- Boundary of the open box `openBox3 a b`. -/
@[expose] def boxBoundary3 (a b : Fin 3 → ℝ) : Set Vec3 :=
  frontier (openBox3 a b)

theorem boxBoundary3_def (a b : Fin 3 → ℝ) :
    boxBoundary3 a b = frontier (openBox3 a b) := rfl

/-- Outward unit normal on the six faces of the box
$[a_0,b_0] \times [a_1,b_1] \times [a_2,b_2]$. -/
@[expose] noncomputable def boxNormal (a b : Fin 3 → ℝ) (x : Vec3) : Vec3 :=
  if x 0 = b 0 then basisVec3 0
  else if x 0 = a 0 then -basisVec3 0
  else if x 1 = b 1 then basisVec3 1
  else if x 1 = a 1 then -basisVec3 1
  else if x 2 = b 2 then basisVec3 2
  else -basisVec3 2

theorem boxNormal_def (a b : Fin 3 → ℝ) (x : Vec3) :
    boxNormal a b x =
      if x 0 = b 0 then basisVec3 0
      else if x 0 = a 0 then -basisVec3 0
      else if x 1 = b 1 then basisVec3 1
      else if x 1 = a 1 then -basisVec3 1
      else if x 2 = b 2 then basisVec3 2
      else -basisVec3 2 := by rfl

/-- Six-face outward boundary flux of a vector field $F$ across the faces of $[a, b]$. -/
noncomputable def boxSixFaceFlux (a b : Fin 3 → ℝ) (F : Vec3 → Vec3) : ℝ :=
  (∫ y in a 1..b 1, ∫ z in a 2..b 2, (F (mkVec3 (b 0) y z) 0 - F (mkVec3 (a 0) y z) 0)) +
  (∫ x in a 0..b 0, ∫ z in a 2..b 2, (F (mkVec3 x (b 1) z) 1 - F (mkVec3 x (a 1) z) 1)) +
  (∫ x in a 0..b 0, ∫ y in a 1..b 1, (F (mkVec3 x y (b 2)) 2 - F (mkVec3 x y (a 2)) 2))

private theorem isOpen_openBox3 (a b : Fin 3 → ℝ) : IsOpen (openBox3 a b) := by
  unfold openBox3
  have h0 : IsOpen {x : Vec3 | a 0 < x 0 ∧ x 0 < b 0} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  have h1 : IsOpen {x : Vec3 | a 1 < x 1 ∧ x 1 < b 1} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)
  have h2 : IsOpen {x : Vec3 | a 2 < x 2 ∧ x 2 < b 2} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const)
  have heq : {x : Vec3 | ∀ i : Fin 3, a i < x i ∧ x i < b i} =
      {x : Vec3 | a 0 < x 0 ∧ x 0 < b 0} ∩
      ({x : Vec3 | a 1 < x 1 ∧ x 1 < b 1} ∩ {x : Vec3 | a 2 < x 2 ∧ x 2 < b 2}) := by
    ext x; simp [Fin.forall_fin_succ]
  rw [heq]
  exact h0.inter (h1.inter h2)

private theorem isClosed_closedBox3 (a b : Fin 3 → ℝ) : IsClosed (closedBox3 a b) := by
  unfold closedBox3
  have h0 : IsClosed {x : Vec3 | a 0 ≤ x 0 ∧ x 0 ≤ b 0} :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  have h1 : IsClosed {x : Vec3 | a 1 ≤ x 1 ∧ x 1 ≤ b 1} :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const)
  have h2 : IsClosed {x : Vec3 | a 2 ≤ x 2 ∧ x 2 ≤ b 2} :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const)
  have heq : {x : Vec3 | ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i} =
      {x : Vec3 | a 0 ≤ x 0 ∧ x 0 ≤ b 0} ∩
      ({x : Vec3 | a 1 ≤ x 1 ∧ x 1 ≤ b 1} ∩ {x : Vec3 | a 2 ≤ x 2 ∧ x 2 ≤ b 2}) := by
    ext y; simp [Fin.forall_fin_succ]
  rw [heq]
  exact h0.inter (h1.inter h2)

private theorem norm_vec3_le_sum (v : Vec3) : ‖v‖ ≤ ∑ i : Fin 3, ‖v i‖ := by
  have hdecomp : v = ∑ i : Fin 3, v i • basisVec3 i := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, basisVec3_apply]
  calc ‖v‖ = ‖∑ i : Fin 3, v i • basisVec3 i‖ := by rw [← hdecomp]
    _ ≤ ∑ i : Fin 3, ‖v i • basisVec3 i‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, ‖v i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, basisVec3_def, PiLp.norm_single, norm_one, mul_one]

private theorem closedBox3_subset_closure_openBox3 (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i) :
    closedBox3 a b ⊆ closure (openBox3 a b) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 4) (min ((b 0 - a 0) / 3) (min ((b 1 - a 1) / 3) ((b 2 - a 2) / 3)))
  have hδ_pos : 0 < δ := by
    have h0 := sub_pos.mpr (hab 0)
    have h1 := sub_pos.mpr (hab 1)
    have h2 := sub_pos.mpr (hab 2)
    positivity
  let y : Vec3 := mkVec3
    (if x 0 ≤ (a 0 + b 0) / 2 then x 0 + δ else x 0 - δ)
    (if x 1 ≤ (a 1 + b 1) / 2 then x 1 + δ else x 1 - δ)
    (if x 2 ≤ (a 2 + b 2) / 2 then x 2 + δ else x 2 - δ)
  refine ⟨y, ?_, ?_⟩
  · intro i
    have hδ_le : δ ≤ (b i - a i) / 3 := by
      fin_cases i
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hxi1 := (hx i).1
    have hxi2 := (hx i).2
    have hyi : y i = if x i ≤ (a i + b i) / 2 then x i + δ else x i - δ := by
      fin_cases i <;> rfl
    rw [hyi]
    split_ifs with hmid <;> constructor <;> linarith
  · rw [dist_eq_norm]
    have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
    have hcoord : ∀ i : Fin 3, ‖(x - y) i‖ ≤ δ := by
      intro i
      have hyi : y i = if x i ≤ (a i + b i) / 2 then x i + δ else x i - δ := by
        fin_cases i <;> rfl
      rw [PiLp.sub_apply, hyi, Real.norm_eq_abs]
      split_ifs <;> simp [abs_of_pos hδ_pos]
    calc ‖x - y‖ ≤ ∑ i : Fin 3, ‖(x - y) i‖ := norm_vec3_le_sum (x - y)
      _ ≤ ∑ _ : Fin 3, δ := Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 * δ := by simp
      _ < ε := by linarith

/-- Any point of the closed box lying on one of the six faces belongs to `boxBoundary3 a b`. -/
theorem face_mem_boxBoundary3 {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    {x : Vec3} (hx : x ∈ closedBox3 a b) (hface : ∃ i, x i = a i ∨ x i = b i) :
    x ∈ boxBoundary3 a b := by
  rw [boxBoundary3, frontier, mem_sdiff]
  refine ⟨closedBox3_subset_closure_openBox3 a b hab hx, ?_⟩
  rw [(isOpen_openBox3 a b).interior_eq]
  intro hmem
  rcases hface with ⟨i, hi | hi⟩
  · linarith [(hmem i).1]
  · linarith [(hmem i).2]

private theorem inner_boxNormal_basis (x : Vec3) (i : Fin 3) :
    inner ℝ x (basisVec3 i) = x i := by
  simp [PiLp.inner_apply, basisVec3_apply]

private theorem boxSixFaceFlux_eq_zero_of_normal_dot {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    (F : Vec3 → Vec3) (hF : ∀ x ∈ boxBoundary3 a b, inner ℝ (F x) (boxNormal a b x) = 0) :
    boxSixFaceFlux a b F = 0 := by
  unfold boxSixFaceFlux
  have hx_hi : ∀ y ∈ Ioo (a 1) (b 1), ∀ z ∈ Ioo (a 2) (b 2), F (mkVec3 (b 0) y z) 0 = 0 := by
    intro y hy z hz
    let p := mkVec3 (b 0) y z
    have hp_mem : p ∈ boxBoundary3 a b := by
      refine face_mem_boxBoundary3 hab (fun i => ?_) ⟨0, Or.inr rfl⟩
      fin_cases i
      · exact ⟨(hab 0).le, le_rfl⟩
      · exact ⟨hy.1.le, hy.2.le⟩
      · exact ⟨hz.1.le, hz.2.le⟩
    have hn : boxNormal a b p = basisVec3 0 := by simp [boxNormal, p]
    have hdot := hF p hp_mem
    rw [hn, inner_boxNormal_basis] at hdot
    exact hdot
  have hx_lo : ∀ y ∈ Ioo (a 1) (b 1), ∀ z ∈ Ioo (a 2) (b 2), F (mkVec3 (a 0) y z) 0 = 0 := by
    intro y hy z hz
    let p := mkVec3 (a 0) y z
    have hp_mem : p ∈ boxBoundary3 a b := by
      refine face_mem_boxBoundary3 hab (fun i => ?_) ⟨0, Or.inl rfl⟩
      fin_cases i
      · exact ⟨le_rfl, (hab 0).le⟩
      · exact ⟨hy.1.le, hy.2.le⟩
      · exact ⟨hz.1.le, hz.2.le⟩
    have hn : boxNormal a b p = -basisVec3 0 := by
      simp [boxNormal, p, (hab 0).ne]
    have hdot := hF p hp_mem
    rw [hn, inner_neg_right, inner_boxNormal_basis] at hdot
    linarith
  have hy_hi : ∀ x ∈ Ioo (a 0) (b 0), ∀ z ∈ Ioo (a 2) (b 2), F (mkVec3 x (b 1) z) 1 = 0 := by
    intro x hx z hz
    let p := mkVec3 x (b 1) z
    have hp_mem : p ∈ boxBoundary3 a b := by
      refine face_mem_boxBoundary3 hab (fun i => ?_) ⟨1, Or.inr rfl⟩
      fin_cases i
      · exact ⟨hx.1.le, hx.2.le⟩
      · exact ⟨(hab 1).le, le_rfl⟩
      · exact ⟨hz.1.le, hz.2.le⟩
    have hn : boxNormal a b p = basisVec3 1 := by
      simp [boxNormal, p, hx.1.ne', hx.2.ne]
    have hdot := hF p hp_mem
    rw [hn, inner_boxNormal_basis] at hdot
    exact hdot
  have hy_lo : ∀ x ∈ Ioo (a 0) (b 0), ∀ z ∈ Ioo (a 2) (b 2), F (mkVec3 x (a 1) z) 1 = 0 := by
    intro x hx z hz
    let p := mkVec3 x (a 1) z
    have hp_mem : p ∈ boxBoundary3 a b := by
      refine face_mem_boxBoundary3 hab (fun i => ?_) ⟨1, Or.inl rfl⟩
      fin_cases i
      · exact ⟨hx.1.le, hx.2.le⟩
      · exact ⟨le_rfl, (hab 1).le⟩
      · exact ⟨hz.1.le, hz.2.le⟩
    have hn : boxNormal a b p = -basisVec3 1 := by
      simp [boxNormal, p, hx.1.ne', hx.2.ne, (hab 1).ne]
    have hdot := hF p hp_mem
    rw [hn, inner_neg_right, inner_boxNormal_basis] at hdot
    linarith
  have hz_hi : ∀ x ∈ Ioo (a 0) (b 0), ∀ y ∈ Ioo (a 1) (b 1), F (mkVec3 x y (b 2)) 2 = 0 := by
    intro x hx y hy
    let p := mkVec3 x y (b 2)
    have hp_mem : p ∈ boxBoundary3 a b := by
      refine face_mem_boxBoundary3 hab (fun i => ?_) ⟨2, Or.inr rfl⟩
      fin_cases i
      · exact ⟨hx.1.le, hx.2.le⟩
      · exact ⟨hy.1.le, hy.2.le⟩
      · exact ⟨(hab 2).le, le_rfl⟩
    have hn : boxNormal a b p = basisVec3 2 := by
      simp [boxNormal, p, hx.1.ne', hx.2.ne, hy.1.ne', hy.2.ne]
    have hdot := hF p hp_mem
    rw [hn, inner_boxNormal_basis] at hdot
    exact hdot
  have hz_lo : ∀ x ∈ Ioo (a 0) (b 0), ∀ y ∈ Ioo (a 1) (b 1), F (mkVec3 x y (a 2)) 2 = 0 := by
    intro x hx y hy
    let p := mkVec3 x y (a 2)
    have hp_mem : p ∈ boxBoundary3 a b := by
      refine face_mem_boxBoundary3 hab (fun i => ?_) ⟨2, Or.inl rfl⟩
      fin_cases i
      · exact ⟨hx.1.le, hx.2.le⟩
      · exact ⟨hy.1.le, hy.2.le⟩
      · exact ⟨le_rfl, (hab 2).le⟩
    have hn : boxNormal a b p = -basisVec3 2 := by
      simp [boxNormal, p, hx.1.ne', hx.2.ne, hy.1.ne', hy.2.ne, (hab 2).ne]
    have hdot := hF p hp_mem
    rw [hn, inner_neg_right, inner_boxNormal_basis] at hdot
    linarith
  have hi0 : (∫ y in a 1..b 1, ∫ z in a 2..b 2,
      (F (mkVec3 (b 0) y z) 0 - F (mkVec3 (a 0) y z) 0)) = 0 := by
    rw [intervalIntegral.integral_of_le (hab 1).le, integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_]
    rw [intervalIntegral.integral_of_le (hab 2).le, integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_]
    rw [hx_hi y hy z hz, hx_lo y hy z hz, sub_self]
  have hi1 : (∫ x in a 0..b 0, ∫ z in a 2..b 2,
      (F (mkVec3 x (b 1) z) 1 - F (mkVec3 x (a 1) z) 1)) = 0 := by
    rw [intervalIntegral.integral_of_le (hab 0).le, integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_]
    rw [intervalIntegral.integral_of_le (hab 2).le, integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_]
    rw [hy_hi x hx z hz, hy_lo x hx z hz, sub_self]
  have hi2 : (∫ x in a 0..b 0, ∫ y in a 1..b 1,
      (F (mkVec3 x y (b 2)) 2 - F (mkVec3 x y (a 2)) 2)) = 0 := by
    rw [intervalIntegral.integral_of_le (hab 0).le, integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_]
    rw [intervalIntegral.integral_of_le (hab 1).le, integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_]
    rw [hz_hi x hx y hy, hz_lo x hx y hy, sub_self]
  rw [hi0, hi1, hi2, add_zero, add_zero]

private theorem continuous_insertNth_vec3 (F : Vec3 → Vec3) (hF : Continuous F)
    (i : Fin 3) (c : ℝ) :
    Continuous (fun y : Fin 2 → ℝ =>
      F ((EuclideanSpace.equiv (Fin 3) ℝ).symm (i.insertNth c y)) i) := by
  refine (PiLp.continuous_apply 2 _ i).comp
    (hF.comp ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)))
  by_cases hji : j = i
  · subst hji
    simp [Fin.insertNth_apply_same, continuous_const]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [Fin.insertNth_apply_succAbove, continuous_apply]

private theorem setIntegral_Icc_fin2_eq_iterated (a₀ b₀ a₁ b₁ : ℝ)
    (ha₀ : a₀ ≤ b₀) (ha₁ : a₁ ≤ b₁) (g : (Fin 2 → ℝ) → ℝ) (hg : Continuous g) :
    (∫ y in Set.Icc (![a₀, a₁] : Fin 2 → ℝ) ![b₀, b₁], g y) =
      ∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, g ![x₀, x₁] := by
  let e2 : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.symm
  have hmp : MeasurePreserving e2 volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e2 ⁻¹' Set.Icc (![a₀, a₁] : Fin 2 → ℝ) ![b₀, b₁] =
      Icc a₀ b₀ ×ˢ Icc a₁ b₁ := by
    ext ⟨x₀, x₁⟩
    simp [e2, Pi.le_def, Fin.forall_fin_two]
  rw [← hmp.setIntegral_preimage_emb e2.measurableEmbedding g _, hpre]
  have he2_eq : ∀ p : ℝ × ℝ, e2 p = ![p.1, p.2] := fun ⟨_, _⟩ => rfl
  have hg_prod : Continuous (fun p : ℝ × ℝ => g (e2 p)) := by
    have hfn : (fun p : ℝ × ℝ => g (e2 p)) = (fun p : ℝ × ℝ => g ![p.1, p.2]) :=
      funext fun p => congr_arg g (he2_eq p)
    rw [hfn]
    exact hg.comp (continuous_pi fun i => by fin_cases i <;> continuity)
  have hint : IntegrableOn (fun p : ℝ × ℝ => g (e2 p)) (Icc a₀ b₀ ×ˢ Icc a₁ b₁) := by
    rw [Icc_prod_Icc]
    exact hg_prod.integrableOn_Icc
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint, intervalIntegral.integral_of_le ha₀,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x₀ _ => ?_
  rw [intervalIntegral.integral_of_le ha₁, ← integral_Icc_eq_integral_Ioc]
  rfl

private theorem face_diff_integral (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i)
    (F : Vec3 → Vec3) (hF : Continuous F) (i : Fin 3) :
    ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        F ((EuclideanSpace.equiv (Fin 3) ℝ).symm (i.insertNth (b i) y)) i) -
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        F ((EuclideanSpace.equiv (Fin 3) ℝ).symm (i.insertNth (a i) y)) i) =
    ∫ x₀ in (a ∘ i.succAbove) 0..(b ∘ i.succAbove) 0,
      ∫ x₁ in (a ∘ i.succAbove) 1..(b ∘ i.succAbove) 1,
        (F ((EuclideanSpace.equiv (Fin 3) ℝ).symm (i.insertNth (b i) ![x₀, x₁])) i -
         F ((EuclideanSpace.equiv (Fin 3) ℝ).symm (i.insertNth (a i) ![x₀, x₁])) i) := by
  let a' := a ∘ i.succAbove
  let b' := b ∘ i.succAbove
  have ha'_eq : a' = ![a' 0, a' 1] := by ext j; fin_cases j <;> rfl
  have hb'_eq : b' = ![b' 0, b' 1] := by ext j; fin_cases j <;> rfl
  have hab' : ∀ j : Fin 2, a' j ≤ b' j := fun j => (hab (i.succAbove j)).le
  have hc_hi := continuous_insertNth_vec3 F hF i (b i)
  have hc_lo := continuous_insertNth_vec3 F hF i (a i)
  change ((∫ y in Set.Icc a' b', _) - ∫ y in Set.Icc a' b', _) = _
  rw [ha'_eq, hb'_eq,
    setIntegral_Icc_fin2_eq_iterated (a' 0) (b' 0) (a' 1) (b' 1) (hab' 0) (hab' 1) _ hc_hi,
    setIntegral_Icc_fin2_eq_iterated (a' 0) (b' 0) (a' 1) (b' 1) (hab' 0) (hab' 1) _ hc_lo]
  let g_hi : ℝ → ℝ → ℝ := fun x₀ x₁ =>
    F ((EuclideanSpace.equiv (Fin 3) ℝ).symm (i.insertNth (b i) ![x₀, x₁])) i
  let g_lo : ℝ → ℝ → ℝ := fun x₀ x₁ =>
    F ((EuclideanSpace.equiv (Fin 3) ℝ).symm (i.insertNth (a i) ![x₀, x₁])) i
  have hg_hi_cont : Continuous g_hi.uncurry :=
    hc_hi.comp (continuous_pi fun j => by fin_cases j <;> continuity)
  have hg_lo_cont : Continuous g_lo.uncurry :=
    hc_lo.comp (continuous_pi fun j => by fin_cases j <;> continuity)
  have hi_hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hg_hi_cont (a' 1) (b' 1) (μ := volume)
  have hi_lo := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hg_lo_cont (a' 1) (b' 1) (μ := volume)
  rw [← intervalIntegral.integral_sub (hi_hi.intervalIntegrable _ _) (hi_lo.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x₀ _ => ?_
  exact (intervalIntegral.integral_sub
    ((hg_hi_cont.curry_right (x := x₀)).intervalIntegrable _ _)
    ((hg_lo_cont.curry_right (x := x₀)).intervalIntegrable _ _)).symm

private theorem box_div_thm (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i)
    (F : Vec3 → Vec3) (hF : ContDiff ℝ 1 F) :
    (∫ x in openBox3 a b, vecDiv F x) = boxSixFaceFlux a b F := by
  let eL : Vec3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
  have hbox_closed : eL ⁻¹' Set.Icc a b = closedBox3 a b := by
    ext x
    simp [eL, closedBox3, Pi.le_def, forall_and]
  have hbox_open : eL ⁻¹' Set.pi univ (fun i : Fin 3 => Ioo (a i) (b i)) = openBox3 a b := by
    ext x
    simp [eL, openBox3]
  have hae_pi : (Set.pi univ (fun i : Fin 3 => Ioo (a i) (b i))) =ᵐ[volume] Set.Icc a b := by
    rw [← Set.pi_univ_Icc]
    exact Measure.ae_eq_set_pi fun i _ => Ioo_ae_eq_Icc
  have hpre_eq : ∀ s : Set (Fin 3 → ℝ),
      (∫ x in eL ⁻¹' s, vecDiv F x) = ∫ y in s, vecDiv F (eL.symm y) := fun s => by
    have h1 := he_vol.setIntegral_preimage_emb he_emb (fun y => vecDiv F (eL.symm y)) s
    have h2 : (fun x => vecDiv F (eL.symm (eL x))) = vecDiv F :=
      funext fun x => by simp [eL.symm_apply_apply]
    rwa [h2] at h1
  have hopen_eq_closed : (∫ x in openBox3 a b, vecDiv F x) =
      ∫ x in closedBox3 a b, vecDiv F x := by
    rw [← hbox_open, ← hbox_closed, hpre_eq, hpre_eq]
    exact setIntegral_congr_set hae_pi
  rw [hopen_eq_closed, ← hbox_closed, hpre_eq]
  let f : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i y => F (eL.symm y) i
  let f' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun i y => fderiv ℝ (fun z => F z i) (eL.symm y) ∘L eL.symm.toContinuousLinearMap
  have hvecDiv_cont : Continuous (vecDiv F) := by
    have hfn : vecDiv F = fun x =>
        partialDeriv 0 (fun y => F y 0) x + partialDeriv 1 (fun y => F y 1) x +
          partialDeriv 2 (fun y => F y 2) x := by
      ext x; simp only [vecDiv_def, Fin.sum_univ_three, add_assoc]
    rw [hfn]
    have hc : ∀ i : Fin 3, Continuous (partialDeriv i (fun y => F y i)) := fun i =>
      ((contDiff_vec3_coord hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((hc 0).add (hc 1)).add (hc 2)
  have hsingle : ∀ i : Fin 3,
      (eL.symm : (Fin 3 → ℝ) →L[ℝ] Vec3) (Pi.single i 1) = basisVec3 i := fun i => by
    ext j
    simp [eL, basisVec3_apply, eq_comm]
  have hvol_eq : (∫ y in Set.Icc a b, vecDiv F (eL.symm y)) =
      ∫ y in Set.Icc a b, ∑ i : Fin 3, f' i y (Pi.single i 1) := by
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [vecDiv_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f', ContinuousLinearMap.comp_apply, partialDeriv_def]
    rw [hsingle i]
  rw [hvol_eq]
  have hdiv_eq := integral_divergence_of_hasFDerivAt_off_countable' a b (fun i => (hab i).le) f f'
    ∅ countable_empty
    (fun i =>
      ((PiLp.continuous_apply 2 _ i).comp (hF.continuous.comp eL.symm.continuous)).continuousOn)
    (fun y _ i => by
      have hdu : DifferentiableAt ℝ F (eL.symm y) :=
        (hF.differentiable one_ne_zero).differentiableAt
      have hdi : DifferentiableAt ℝ (fun z => F z i) (eL.symm y) :=
        differentiableAt_vec3_coord hdu i
      exact hdi.hasFDerivAt.comp y eL.symm.hasFDerivAt)
    (by
      have hint_vec : IntegrableOn (fun y => vecDiv F (eL.symm y)) (Set.Icc a b) :=
        (hvecDiv_cont.comp eL.symm.continuous).integrableOn_Icc
      refine hint_vec.congr_fun (fun y _ => ?_) measurableSet_Icc
      dsimp only
      rw [vecDiv_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [f', ContinuousLinearMap.comp_apply, partialDeriv_def]
      rw [hsingle i])
  rw [hdiv_eq, Fin.sum_univ_three]
  have hd0 := face_diff_integral a b hab F hF.continuous 0
  have hd1 := face_diff_integral a b hab F hF.continuous 1
  have hd2 := face_diff_integral a b hab F hF.continuous 2
  have hp0 : ∀ c y z, (EuclideanSpace.equiv (Fin 3) ℝ).symm ((0 : Fin 3).insertNth c ![y, z]) =
      mkVec3 c y z := fun c y z => by ext k; fin_cases k <;> rfl
  have hp1 : ∀ c x z, (EuclideanSpace.equiv (Fin 3) ℝ).symm ((1 : Fin 3).insertNth c ![x, z]) =
      mkVec3 x c z := fun c x z => by ext k; fin_cases k <;> rfl
  have hp2 : ∀ c x y, (EuclideanSpace.equiv (Fin 3) ℝ).symm ((2 : Fin 3).insertNth c ![x, y]) =
      mkVec3 x y c := fun c x y => by ext k; fin_cases k <;> rfl
  change ((∫ y in _, _) - _) + ((∫ y in _, _) - _) + ((∫ y in _, _) - _) = _
  rw [hd0, hd1, hd2]
  simp only [hp0, hp1, hp2, Function.comp_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  unfold boxSixFaceFlux
  rfl

/-- Concrete `DomainFlux` instance on any non-degenerate open three-dimensional box
$(a_0, b_0) \times (a_1, b_1) \times (a_2, b_2)$ with $a_i < b_i$. -/
noncomputable def boxDomainFlux (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i) : DomainFlux where
  domain := openBox3 a b
  boundary := boxBoundary3 a b
  normal := boxNormal a b
  boundaryFlux := boxSixFaceFlux a b
  isOpen_domain := isOpen_openBox3 a b
  boundary_subset_closure := frontier_subset_closure
  eq_zero_of_continuousOn_of_integral_nonpos f hf hf_int hnonneg hnonpos x hx := by
    have hopen := isOpen_openBox3 a b
    have hcompact : IsCompact (closure (openBox3 a b)) := by
      have hsub : closure (openBox3 a b) ⊆ closedBox3 a b :=
        (isClosed_closedBox3 a b).closure_subset_iff.mpr fun y hy i => ⟨(hy i).1.le, (hy i).2.le⟩
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Vec3)
        (∑ i : Fin 3, (|a i| + |b i| + 1))) isClosed_closure fun y hy => ?_
      have hy' := hsub hy
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y‖ ≤ ∑ i : Fin 3, ‖y i‖ := norm_vec3_le_sum y
        _ ≤ ∑ i : Fin 3, (|a i| + |b i| + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs, abs_le]
          have h1 : a i ≤ y i := (hy' i).1
          have h2 : y i ≤ b i := (hy' i).2
          have ha1 : -|a i| ≤ a i := neg_abs_le (a i)
          have hb1 : b i ≤ |b i| := le_abs_self (b i)
          have ha0 : 0 ≤ |a i| := abs_nonneg (a i)
          have hb0 : 0 ≤ |b i| := abs_nonneg (b i)
          constructor <;> linarith
    by_contra hfx
    have hpos : 0 < f x := lt_of_le_of_ne (hnonneg x hx) (Ne.symm hfx)
    have hcont_at : ContinuousAt f x := hf.continuousAt (hopen.mem_nhds hx)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp
      (Filter.eventually_and.mpr
        ⟨hopen.mem_nhds hx, hcont_at.eventually (lt_mem_nhds (half_lt_self hpos))⟩)
    have hcball_le : ∀ y ∈ Metric.closedBall x (r / 3), f x / 2 ≤ f y := fun y hy =>
      (hr_sub (lt_of_le_of_lt hy (by linarith))).2.le
    have hcball_sub : Metric.closedBall x (r / 3) ⊆ openBox3 a b := fun y hy =>
      (hr_sub (lt_of_le_of_lt hy (by linarith))).1
    have hcball_pos : (0 : ℝ≥0∞) < volume (Metric.closedBall x (r / 3)) :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume x (by linarith : 0 < r / 4))
        (measure_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith))))
    have hfin : volume (openBox3 a b) < ⊤ :=
      lt_of_le_of_lt (measure_mono subset_closure) hcompact.measure_lt_top
    have hcball_fin : volume (Metric.closedBall x (r / 3)) < ⊤ :=
      lt_of_le_of_lt (measure_mono hcball_sub) hfin
    have h1 : (∫ y in Metric.closedBall x (r / 3), f x / 2) ≤
        ∫ y in Metric.closedBall x (r / 3), f y := by
      refine setIntegral_mono_on (integrableOn_const (hs := hcball_fin.ne)) ?_
        measurableSet_closedBall hcball_le
      exact (hf.mono hcball_sub).integrableOn_compact (isCompact_closedBall x (r / 3))
    have h3 : (∫ y in Metric.closedBall x (r / 3), f x / 2) =
        volume.real (Metric.closedBall x (r / 3)) * (f x / 2) := by
      simp [smul_eq_mul]
    have hvol_real : 0 < volume.real (Metric.closedBall x (r / 3)) :=
      ENNReal.toReal_pos hcball_pos.ne' hcball_fin.ne
    have hball_pos_int : 0 < ∫ y in Metric.closedBall x (r / 3), f y := by
      linarith [mul_pos hvol_real (half_pos hpos)]
    let g : Vec3 → ℝ := (openBox3 a b).indicator f
    have hg_int : IntegrableOn g (openBox3 a b) :=
      hf_int.congr_fun (fun y hy => (Set.indicator_of_mem hy f).symm) hopen.measurableSet
    have h2 : (∫ y in Metric.closedBall x (r / 3), g y) ≤ ∫ y in openBox3 a b, g y :=
      setIntegral_mono_set hg_int (ae_of_all _ fun y => Set.indicator_nonneg hnonneg y)
        hcball_sub.eventuallySubset
    have hg_ball : (∫ y in Metric.closedBall x (r / 3), g y) =
        ∫ y in Metric.closedBall x (r / 3), f y :=
      setIntegral_congr_fun measurableSet_closedBall fun y hy =>
        Set.indicator_of_mem (hcball_sub hy) f
    have hg_box : (∫ y in openBox3 a b, g y) = ∫ y in openBox3 a b, f y :=
      setIntegral_congr_fun hopen.measurableSet fun y hy => Set.indicator_of_mem hy f
    linarith
  boundaryFlux_eq_zero_of_normal_dot_eq_zero := boxSixFaceFlux_eq_zero_of_normal_dot hab
  div_thm := box_div_thm a b hab

@[simp] theorem boxDomainFlux_domain (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i) :
    (boxDomainFlux a b hab).domain = openBox3 a b := by rfl

@[simp] theorem boxDomainFlux_boundary (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i) :
    (boxDomainFlux a b hab).boundary = boxBoundary3 a b := by rfl

@[simp] theorem boxDomainFlux_normal (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i) :
    (boxDomainFlux a b hab).normal = boxNormal a b := by rfl

@[simp] theorem boxDomainFlux_boundaryFlux (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i) :
    (boxDomainFlux a b hab).boundaryFlux = boxSixFaceFlux a b := by rfl

/-! ### 3. Tensor Integration by Parts and Stress-Balance Theorem -/

/-- Integration by parts identity for a symmetric tensor field $\tau$ and vector field $U$ on a
`DomainFlux` $\Omega$ (`\eqref{DecompPDE}`, lines 236–239). -/
theorem integral_tensorContract_symmGrad_eq (Ω : DomainFlux) (τ : Vec3 → Tensor3)
    (hτ_symm : ∀ x, (τ x).IsSymm) (hτ_c1 : ContDiff ℝ 1 τ)
    (U : Vec3 → Vec3) (hU_c1 : ContDiff ℝ 1 U)
    (hint1 : IntegrableOn (fun x => inner ℝ (tensorDiv τ x) (U x)) Ω.domain)
    (hint2 : IntegrableOn (fun x => tensorContract (τ x) (symmGrad U x)) Ω.domain) :
    (∫ x in Ω.domain, tensorContract (τ x) (symmGrad U x)) =
      Ω.boundaryFlux (fun x => tensorMulVec (τ x) (U x)) -
        ∫ x in Ω.domain, inner ℝ (tensorDiv τ x) (U x) := by
  have hF_c1 : ContDiff ℝ 1 (fun x => tensorMulVec (τ x) (U x)) := by
    refine contDiff_vec3_of_coords fun i => ?_
    simp only [tensorMulVec_apply, Fin.sum_univ_three]
    have ht : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => τ x i j * U x j) := fun j =>
      (contDiff_pi.mp (contDiff_pi.mp hτ_c1 i) j).mul (contDiff_vec3_coord hU_c1 j)
    exact ((ht 0).add (ht 1)).add (ht 2)
  have hdiv := Ω.div_thm (fun x => tensorMulVec (τ x) (U x)) hF_c1
  have hleib : ∀ x, vecDiv (fun y => tensorMulVec (τ y) (U y)) x =
      inner ℝ (tensorDiv τ x) (U x) + tensorContract (τ x) (symmGrad U x) := fun x =>
    vecDiv_tensorMulVec_eq τ hτ_symm U x
      (fun i j =>
        ((contDiff_pi.mp (contDiff_pi.mp hτ_c1 i) j).differentiable one_ne_zero).differentiableAt)
      (hU_c1.differentiable one_ne_zero).differentiableAt
  simp_rw [hleib] at hdiv
  rw [integral_add hint1 hint2] at hdiv
  linarith

/-- **Stress-balance theorem** (Section 2, lines 155–160): Any equilibrium
($\mathrm{Div}\,\sigma = 0$), no-traction ($\sigma \cdot n = 0$ on $\partial\Omega$) stress field
has zero volume integral $\int_\Omega \sigma \, \mathrm{d}V = 0$ (hence zero volume-averaged stress
$\bar\sigma = 0$). -/
theorem averageStress_eq_zero (Ω : DomainFlux) (σ : Vec3 → Tensor3)
    (hσ_c1 : ContDiff ℝ 1 σ)
    (heq : ∀ x ∈ Ω.domain, tensorDiv σ x = 0)
    (hbc : ∀ x ∈ Ω.boundary, tensorMulVec (σ x) (Ω.normal x) = 0)
    (i k : Fin 3) :
    (∫ x in Ω.domain, σ x i k) = 0 := by
  let F : Vec3 → Vec3 := fun x => x k • WithLp.toLp 2 (fun j => σ x i j)
  have hF_c1 : ContDiff ℝ 1 F := by
    have hxk : ContDiff ℝ 1 (fun x : Vec3 => x k) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) k).contDiff
    have hrow : ContDiff ℝ 1 (fun x : Vec3 => WithLp.toLp 2 (fun j => σ x i j)) :=
      contDiff_vec3_of_coords fun j => contDiff_pi.mp (contDiff_pi.mp hσ_c1 i) j
    exact ContDiff.smul (E := Vec3) (F := Vec3) hxk hrow
  have hflux0 : Ω.boundaryFlux F = 0 := by
    refine Ω.boundaryFlux_eq_zero_of_normal_dot_eq_zero F fun x hx => ?_
    have hrow_dot : inner ℝ (WithLp.toLp 2 (fun j => σ x i j)) (Ω.normal x) =
        tensorMulVec (σ x) (Ω.normal x) i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        tensorMulVec_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [F, inner_smul_left, RCLike.conj_to_real, hrow_dot, hbc x hx, PiLp.zero_apply,
      mul_zero]
  have hdiv_eq : ∀ x ∈ Ω.domain, vecDiv F x = σ x i k := by
    intro x hx
    rw [vecDiv_def]
    have hterm : ∀ j : Fin 3,
        partialDeriv j (fun y => F y j) x =
          (if j = k then 1 else 0) * σ x i j + x k * partialDeriv j (fun y => σ y i j) x := by
      intro j
      have hfj : (fun y => F y j) = ((fun y => y k) * (fun y => σ y i j)) := by
        ext y; simp [F]
      rw [hfj, partialDeriv_def, partialDeriv_def]
      have hxk_diff : DifferentiableAt ℝ (fun y : Vec3 => y k) x :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) k).differentiableAt
      have hσ_diff : DifferentiableAt ℝ (fun y => σ y i j) x :=
        ((contDiff_pi.mp (contDiff_pi.mp hσ_c1 i) j).differentiable one_ne_zero).differentiableAt
      have hmul := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 j)) (fderiv_mul hxk_diff hσ_diff)
      have hdxk : fderiv ℝ (fun y : Vec3 => y k) x (basisVec3 j) = if j = k then 1 else 0 := by
        have hproj : (fun y : Vec3 => y k) = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) k) := rfl
        rw [hproj, ContinuousLinearMap.fderiv]
        simp [PiLp.proj_apply, basisVec3_apply, eq_comm]
      rw [add_comm]
      simpa [smul_eq_mul, hdxk, mul_comm] using hmul
    simp_rw [hterm, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hdiv_i : ∑ j : Fin 3, partialDeriv j (fun y => σ y i j) x = 0 := by
      simpa [tensorDiv_apply] using congr_arg (fun v : Vec3 => v i) (heq x hx)
    rw [hdiv_i, mul_zero, add_zero]
  have hdiv_thm := Ω.div_thm F hF_c1
  rw [hflux0, setIntegral_congr_fun Ω.isOpen_domain.measurableSet hdiv_eq] at hdiv_thm
  exact hdiv_thm

end Papers.arxiv_2502_14873
