module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_22457.GainFramework

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# $C_{3h}$-Symmetric Gain Frameworks, Octahedral Covering Graph, and General Example

This module formalizes the $C_{3h}$ group setup, Figure 2, Example 3.4, and the triangular-prism
vertex placement $p$ in Section 3.3 of Kastis and Kitson under standard Lean axioms. We construct
the symmetry group $\Gamma = \mathbb{Z}_2 \times \mathbb{Z}_3$, the two-loop gain graph and its
octahedral covering graph $K_{2,2,2}$, the real and complex $C_{3h}$ isometric representations,
and the dual character parametrization $\chi_{j,k}$; we establish the orbit-matrix, RUM-spectrum,
and joint-spectral translation formulas for the general two-loop framework, and define the vertex
placement $p$ used by the Euclidean and cylindrical examples in `C3hEuclidean` and
`C3hCylindrical`.

## Main declarations

- `Papers.arxiv_2503_22457.C3hGroup`, `Papers.arxiv_2503_22457.c3hGraph`,
  `Papers.arxiv_2503_22457.c3hGain`, `Papers.arxiv_2503_22457.c3hCoveringGraph`,
  `Papers.arxiv_2503_22457.c3hCoveringGraph_adj_iff_ne_antipode`,
  `Papers.arxiv_2503_22457.c3hCoveringGraph_degree`
- `Papers.arxiv_2503_22457.c3hTauReal`, `Papers.arxiv_2503_22457.c3hTau`,
  `Papers.arxiv_2503_22457.c3hEta`, `Papers.arxiv_2503_22457.c3hChar`,
  `Papers.arxiv_2503_22457.c3hChar_bijective`
- `Papers.arxiv_2503_22457.c3hGainFramework`,
  `Papers.arxiv_2503_22457.c3hGainFramework_orbitMatrix_apply`,
  `Papers.arxiv_2503_22457.c3h_rumSpectrum_eq_univ`,
  `Papers.arxiv_2503_22457.isPointGroupGeneratingTuple_c3h`,
  `Papers.arxiv_2503_22457.jointSpectrum_c3hTuple`,
  `Papers.arxiv_2503_22457.jointSpectralPoints_c3hTau`,
  `Papers.arxiv_2503_22457.span_c3hJointSpectralVecs_eq_translationSubmodule`
- `Papers.arxiv_2503_22457.c3hPlacement`, `Papers.arxiv_2503_22457.c3hPlacement_values`,
  `Papers.arxiv_2503_22457.dotFunctional`, `Papers.arxiv_2503_22457.vec3Re`,
  `Papers.arxiv_2503_22457.vec3Im`

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`:
- Section 3.3, Figure 2, lines 748–830: `C3hGroup`, `c3hGraph`,
  `c3hGain`, `c3hCoveringGraph`, `c3hCoveringGraph_adj_iff_ne_antipode`, `c3hCoveringGraph_degree`,
  `c3hTauReal`, `c3hTau`, `c3hEta`, `c3hChar`, `c3hChar_bijective`.
- Example 3.4 (`\label{Ex:2loops}`, `\eqref{Ex:2loopsOrbit}`), lines 831–860: `c3hGainFramework`,
  `c3hGainFramework_orbitMatrix_apply`, `c3h_rumSpectrum_eq_univ`,
  `isPointGroupGeneratingTuple_c3h`, `jointSpectrum_c3hTuple`, `jointSpectralPoints_c3hTau`,
  `span_c3hJointSpectralVecs_eq_translationSubmodule`.
- Triangular-prism placement $p$, lines 863–870: `c3hPlacement`, `c3hPlacement_values`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Function Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2503_22457

/-! ### Section 3.3: The $C_{3h}$ group, covering graph, representation, and characters -/

/-- The symmetry group $\Gamma = \mathbb{Z}_2 \times \mathbb{Z}_3$ of a $C_{3h}$-symmetric
framework, endowed with the discrete topology. -/
structure C3hGroup where
  /-- The $\mathbb{Z}_2$ reflection coordinate. -/
  fst : ZMod 2
  /-- The $\mathbb{Z}_3$ rotation coordinate. -/
  snd : ZMod 3
  deriving DecidableEq

/-- Equivalence between `C3hGroup` and `ZMod 2 × ZMod 3`. -/
def c3hGroupEquiv : C3hGroup ≃ ZMod 2 × ZMod 3 where
  toFun g := (g.fst, g.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem c3hGroupEquiv_apply (g : C3hGroup) : c3hGroupEquiv g = (g.fst, g.snd) := by rfl

@[simp, grind =]
theorem c3hGroupEquiv_symm_apply (p : ZMod 2 × ZMod 3) :
    c3hGroupEquiv.symm p = ⟨p.1, p.2⟩ := by rfl

instance instFintypeC3hGroup : Fintype C3hGroup :=
  Fintype.ofEquiv (ZMod 2 × ZMod 3) c3hGroupEquiv.symm

instance instAddCommGroupC3hGroup : AddCommGroup C3hGroup :=
  c3hGroupEquiv.addCommGroup

instance instTopologicalSpaceC3hGroup : TopologicalSpace C3hGroup := ⊥

instance instDiscreteTopologyC3hGroup : DiscreteTopology C3hGroup := ⟨rfl⟩

@[ext]
theorem C3hGroup.ext {a b : C3hGroup} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

@[simp, grind =] theorem C3hGroup.zero_fst : (0 : C3hGroup).fst = 0 := by rfl
@[simp, grind =] theorem C3hGroup.zero_snd : (0 : C3hGroup).snd = 0 := by rfl
@[simp, grind =] theorem C3hGroup.add_fst (a b : C3hGroup) : (a + b).fst = a.fst + b.fst := by rfl
@[simp, grind =] theorem C3hGroup.add_snd (a b : C3hGroup) : (a + b).snd = a.snd + b.snd := by rfl
@[simp, grind =] theorem C3hGroup.neg_fst (a : C3hGroup) : (-a).fst = -a.fst := by rfl
@[simp, grind =] theorem C3hGroup.neg_snd (a : C3hGroup) : (-a).snd = -a.snd := by rfl
@[simp, grind =] theorem C3hGroup.sub_fst (a b : C3hGroup) : (a - b).fst = a.fst - b.fst := by
  change (c3hGroupEquiv.symm (c3hGroupEquiv a - c3hGroupEquiv b)).fst = _; rfl
@[simp, grind =] theorem C3hGroup.sub_snd (a b : C3hGroup) : (a - b).snd = a.snd - b.snd := by
  change (c3hGroupEquiv.symm (c3hGroupEquiv a - c3hGroupEquiv b)).snd = _; rfl

private theorem zmod2_cases (l : ZMod 2) : l = 0 ∨ l = 1 := by
  fin_cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod3_cases (m : ZMod 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  fin_cases m
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem zmod2_val_one : (1 : ZMod 2).val = 1 := by decide
private theorem zmod3_val_one : (1 : ZMod 3).val = 1 := by decide
private theorem zmod3_val_two : (2 : ZMod 3).val = 2 := by decide

private theorem c3hGroup_ofAdd_decomp (l : ZMod 2) (m : ZMod 3) :
    Multiplicative.ofAdd (⟨l, m⟩ : C3hGroup) =
      Multiplicative.ofAdd (⟨1, 0⟩ : C3hGroup) ^ l.val *
      Multiplicative.ofAdd (⟨0, 1⟩ : C3hGroup) ^ m.val := by
  rcases zmod2_cases l with rfl | rfl <;> rcases zmod3_cases m with rfl | rfl | rfl
  · simp [show (⟨0, 0⟩ : C3hGroup) = 0 from rfl]
  · simp [zmod3_val_one]
  · simp only [ZMod.val_zero, pow_zero, one_mul, zmod3_val_two, pow_two, ← ofAdd_add]; rfl
  · simp [zmod2_val_one]
  · simp only [zmod2_val_one, zmod3_val_one, pow_one, ← ofAdd_add]; rfl
  · simp only [zmod2_val_one, zmod3_val_two, pow_one, pow_two, ← ofAdd_add]; rfl

/-- The single-vertex directed multigraph with two loops $e_1 = 0$ and $e_2 = 1$. -/
def c3hGraph : DirectedMultigraph Unit (Fin 2) where
  src _ := ()
  tgt _ := ()

theorem c3hGraph_def : c3hGraph = ⟨fun _ ↦ (), fun _ ↦ ()⟩ := by rfl

@[simp, grind =]
theorem c3hGraph_src (e : Fin 2) : c3hGraph.src e = () := by rfl

@[simp, grind =]
theorem c3hGraph_tgt (e : Fin 2) : c3hGraph.tgt e = () := by rfl

/-- The gain assignment $m(e_1) = (0, 1)$, $m(e_2) = (1, 1)$ on the two-loop graph. -/
def c3hGain : Fin 2 → C3hGroup :=
  ![⟨0, 1⟩, ⟨1, 1⟩]

theorem c3hGain_def : c3hGain = ![⟨0, 1⟩, ⟨1, 1⟩] := by rfl

@[simp, grind =]
theorem c3hGain_zero : c3hGain 0 = ⟨0, 1⟩ := by rfl

@[simp, grind =]
theorem c3hGain_one : c3hGain 1 = ⟨1, 1⟩ := by rfl

/-- The covering graph of $(G_0, m)$ on vertex set $\Gamma = \mathbb{Z}_2 \times \mathbb{Z}_3$:
vertices $v$ and $w$ are adjacent when $w - v = \pm m(e_i)$ for $i \in \{0, 1\}$. -/
def c3hCoveringGraph : SimpleGraph C3hGroup where
  Adj v w := ∃ e : Fin 2, w - v = c3hGain e ∨ v - w = c3hGain e
  symm := ⟨fun _ _ ⟨e, h⟩ ↦ ⟨e, h.symm⟩⟩
  loopless := ⟨fun v ⟨e, h⟩ ↦ by
    rw [sub_self] at h
    fin_cases e <;>
      rcases h with h | h <;> exact absurd (congrArg C3hGroup.snd h) (by decide)⟩

theorem c3hCoveringGraph_def :
    c3hCoveringGraph.Adj =
      fun v w ↦ ∃ e : Fin 2, w - v = c3hGain e ∨ v - w = c3hGain e := by rfl

@[simp, grind =]
theorem c3hCoveringGraph_adj_iff (v w : C3hGroup) :
    c3hCoveringGraph.Adj v w ↔ ∃ e : Fin 2, w - v = c3hGain e ∨ v - w = c3hGain e := by rfl

/-- The covering graph is the octahedral graph $K_{2,2,2}$: two vertices are adjacent if and only
if they are distinct and not antipodal (i.e. $v - w \neq (1, 0)$). -/
theorem c3hCoveringGraph_adj_iff_ne_antipode (v w : C3hGroup) :
    c3hCoveringGraph.Adj v w ↔ v ≠ w ∧ v - w ≠ ⟨1, 0⟩ := by
  rcases v with ⟨l₁, m₁⟩
  rcases w with ⟨l₂, m₂⟩
  simp only [c3hCoveringGraph_adj_iff, Fin.exists_fin_two, c3hGain_zero, c3hGain_one,
    C3hGroup.ext_iff, C3hGroup.sub_fst, C3hGroup.sub_snd, ne_eq]
  rcases zmod2_cases l₁ with rfl | rfl <;> rcases zmod3_cases m₁ with rfl | rfl | rfl <;>
    rcases zmod2_cases l₂ with rfl | rfl <;> rcases zmod3_cases m₂ with rfl | rfl | rfl <;>
    decide

/-- Decidability of adjacency in the covering graph `c3hCoveringGraph`. -/
scoped instance instDecidableRelC3hCoveringGraphAdj : DecidableRel c3hCoveringGraph.Adj :=
  fun v w ↦ decidable_of_iff (v ≠ w ∧ v - w ≠ ⟨1, 0⟩)
    (c3hCoveringGraph_adj_iff_ne_antipode v w).symm

/-- Every vertex of the octahedral covering graph has degree $4$. -/
theorem c3hCoveringGraph_degree (v : C3hGroup) : c3hCoveringGraph.degree v = 4 := by
  have hcard : Fintype.card C3hGroup = 6 := by
    rw [Fintype.card_congr c3hGroupEquiv]; decide
  have hnb : c3hCoveringGraph.neighborFinset v =
      (Finset.univ.erase v).erase (v + ⟨1, 0⟩) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, c3hCoveringGraph_adj_iff_ne_antipode,
      Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    rcases v with ⟨l₁, m₁⟩; rcases w with ⟨l₂, m₂⟩
    simp only [C3hGroup.ext_iff, C3hGroup.sub_fst, C3hGroup.sub_snd, C3hGroup.add_fst,
      C3hGroup.add_snd]
    rcases zmod2_cases l₁ with rfl | rfl <;> rcases zmod3_cases m₁ with rfl | rfl | rfl <;>
      rcases zmod2_cases l₂ with rfl | rfl <;> rcases zmod3_cases m₂ with rfl | rfl | rfl <;>
      decide
  have hne : v + ⟨1, 0⟩ ≠ v := by
    rcases v with ⟨l, m⟩
    rcases zmod2_cases l with rfl | rfl <;> rcases zmod3_cases m with rfl | rfl | rfl <;> decide
  rw [SimpleGraph.degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]

/-! ### Complex and real $C_{3h}$ representations and dual characters -/

/-- The primitive cube root of unity $\eta = e^{2\pi i / 3}$. -/
def c3hEta : ℂ := Complex.exp (2 * Real.pi * I / 3)

theorem c3hEta_def : c3hEta = Complex.exp (2 * Real.pi * I / 3) := by rfl

/-- Explicit rectangular form $\eta = -\frac{1}{2} + \frac{\sqrt{3}}{2} i$. -/
theorem c3hEta_eq : c3hEta = -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I := by
  rw [c3hEta_def]
  have harg : (2 * (Real.pi : ℂ) * I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring

/-- $\bar{\eta} = -\frac{1}{2} - \frac{\sqrt{3}}{2} i$. -/
theorem star_c3hEta_eq : star c3hEta = -1 / 2 - (Real.sqrt 3 / 2 : ℝ) * I := by
  rw [c3hEta_eq]
  simp only [Complex.star_def, map_add, map_div₀, map_neg, map_one, map_ofNat, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- $\eta^3 = 1$. -/
theorem c3hEta_cube : c3hEta ^ 3 = 1 := by
  rw [c3hEta_def, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * (Real.pi : ℂ) * I / 3) = 2 * Real.pi * I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- $1 + \eta + \eta^2 = 0$. -/
theorem one_add_c3hEta_add_sq : 1 + c3hEta + c3hEta ^ 2 = 0 := by
  rw [c3hEta_eq]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : (Real.sqrt 3 : ℂ) ^ 2 * I ^ 2 = -3 := by rw [hsq, Complex.I_sq]; norm_num
  push_cast; linear_combination (1 / 4 : ℂ) * h1

/-- $\eta^2 = \bar{\eta}$. -/
theorem c3hEta_sq_eq_star : c3hEta ^ 2 = star c3hEta := by
  rw [star_c3hEta_eq, c3hEta_eq]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : (Real.sqrt 3 : ℂ) ^ 2 * I ^ 2 = -3 := by rw [hsq, Complex.I_sq]; norm_num
  push_cast; linear_combination (1 / 4 : ℂ) * h1

/-- $\eta \bar{\eta} = 1$. -/
theorem c3hEta_mul_star : c3hEta * star c3hEta = 1 := by
  rw [← c3hEta_sq_eq_star, ← pow_succ', c3hEta_cube]

/-- $\bar{\eta} \eta = 1$. -/
theorem star_mul_c3hEta : star c3hEta * c3hEta = 1 := by
  rw [mul_comm, c3hEta_mul_star]

/-- $1 + 2\eta = i\sqrt{3}$. -/
theorem one_add_two_mul_c3hEta : 1 + 2 * c3hEta = I * (Real.sqrt 3 : ℂ) := by
  rw [c3hEta_eq]; push_cast; ring

/-- $1 + 2\bar{\eta} = -i\sqrt{3}$. -/
theorem one_add_two_mul_star_c3hEta : 1 + 2 * star c3hEta = -(I * (Real.sqrt 3 : ℂ)) := by
  rw [star_c3hEta_eq]; push_cast; ring

/-- $\eta \neq 1$. -/
theorem c3hEta_ne_one : c3hEta ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [c3hEta_eq] at hre; simp at hre; linarith

/-- $\bar{\eta} \neq 1$. -/
theorem star_c3hEta_ne_one : star c3hEta ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [star_c3hEta_eq] at hre; simp at hre; linarith

/-- $\eta \neq \bar{\eta}$. -/
theorem c3hEta_ne_star : c3hEta ≠ star c3hEta := by
  intro h
  have him := congrArg Complex.im h
  rw [star_c3hEta_eq, c3hEta_eq] at him
  simp at him
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Helper constructing a vector in `EuclideanSpace 𝕜 (Fin 3)` from three coordinates. -/
def vec3 {𝕜 : Type*} (x y z : 𝕜) : EuclideanSpace 𝕜 (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

theorem vec3_def {𝕜 : Type*} (x y z : 𝕜) :
    vec3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl

@[simp, grind =]
theorem vec3_zero {𝕜 : Type*} (x y z : 𝕜) : vec3 x y z 0 = x := by rfl

@[simp, grind =]
theorem vec3_one {𝕜 : Type*} (x y z : 𝕜) : vec3 x y z 1 = y := by rfl

@[simp, grind =]
theorem vec3_two {𝕜 : Type*} (x y z : 𝕜) : vec3 x y z 2 = z := by rfl

/-- Real orthogonal reflection across the $xy$-plane: $(x, y, z) \mapsto (x, y, -z)$. -/
def c3hReflReal : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun a := vec3 (a 0) (a 1) (-a 2)
  invFun a := vec3 (a 0) (a 1) (-a 2)
  map_add' a b := by ext i; fin_cases i <;> simp; ring
  map_smul' c a := by ext i; fin_cases i <;> simp
  left_inv a := by ext i; fin_cases i <;> simp
  right_inv a := by ext i; fin_cases i <;> simp
  norm_map' a := by
    change ‖vec3 (a 0) (a 1) (-a 2)‖ = ‖a‖
    have hsq : ‖vec3 (a 0) (a 1) (-a 2)‖ ^ 2 = ‖a‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [norm_nonneg (vec3 (a 0) (a 1) (-a 2)), norm_nonneg a]

@[simp, grind =]
theorem c3hReflReal_apply (a : EuclideanSpace ℝ (Fin 3)) :
    c3hReflReal a = vec3 (a 0) (a 1) (-a 2) := by rfl

/-- Real clockwise rotation by $2\pi/3$ about the $z$-axis:
$(x, y, z) \mapsto (-\frac{1}{2} x + \frac{\sqrt{3}}{2} y,
-\frac{\sqrt{3}}{2} x - \frac{1}{2} y, z)$. -/
def c3hRotReal : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun a := vec3
    (-(1 / 2 : ℝ) * a 0 + (Real.sqrt 3 / 2) * a 1)
    (-(Real.sqrt 3 / 2) * a 0 - (1 / 2 : ℝ) * a 1)
    (a 2)
  invFun a := vec3
    (-(1 / 2 : ℝ) * a 0 - (Real.sqrt 3 / 2) * a 1)
    ((Real.sqrt 3 / 2) * a 0 - (1 / 2 : ℝ) * a 1)
    (a 2)
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring
  left_inv a := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i <;> simp
    · linear_combination (1 / 4 : ℝ) * a 0 * hs
    · linear_combination (1 / 4 : ℝ) * a 1 * hs
  right_inv a := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i <;> simp
    · linear_combination (1 / 4 : ℝ) * a 0 * hs
    · linear_combination (1 / 4 : ℝ) * a 1 * hs
  norm_map' a := by
    change ‖vec3 (-(1 / 2 : ℝ) * a 0 + (Real.sqrt 3 / 2) * a 1)
      (-(Real.sqrt 3 / 2) * a 0 - (1 / 2 : ℝ) * a 1) (a 2)‖ = ‖a‖
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : ‖vec3 (-(1 / 2 : ℝ) * a 0 + (Real.sqrt 3 / 2) * a 1)
        (-(Real.sqrt 3 / 2) * a 0 - (1 / 2 : ℝ) * a 1) (a 2)‖ ^ 2 = ‖a‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two,
        Real.norm_eq_abs, sq_abs]
      linear_combination ((1 / 4 : ℝ) * a 0 ^ 2 + (1 / 4 : ℝ) * a 1 ^ 2) * hs
    nlinarith [norm_nonneg (vec3 (-(1 / 2 : ℝ) * a 0 + (Real.sqrt 3 / 2) * a 1)
      (-(Real.sqrt 3 / 2) * a 0 - (1 / 2 : ℝ) * a 1) (a 2)), norm_nonneg a]

@[simp, grind =]
theorem c3hRotReal_apply (a : EuclideanSpace ℝ (Fin 3)) :
    c3hRotReal a = vec3
      (-(1 / 2 : ℝ) * a 0 + (Real.sqrt 3 / 2) * a 1)
      (-(Real.sqrt 3 / 2) * a 0 - (1 / 2 : ℝ) * a 1)
      (a 2) := by rfl

private theorem c3hReflReal_sq : c3hReflReal * c3hReflReal = 1 := by
  ext a i; fin_cases i <;> simp

private theorem c3hRotReal_cube : c3hRotReal ^ 3 = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext a i
  change (c3hRotReal (c3hRotReal (c3hRotReal a))) i = a i
  fin_cases i
  · simp only [Fin.zero_eta, c3hRotReal_apply, vec3_zero, vec3_one, vec3_two]
    linear_combination (3 / 8 : ℝ) * a 0 * hs - (Real.sqrt 3 / 8) * a 1 * hs
  · simp only [Fin.mk_one, c3hRotReal_apply, vec3_zero, vec3_one, vec3_two]
    linear_combination (Real.sqrt 3 / 8) * a 0 * hs + (3 / 8 : ℝ) * a 1 * hs
  · simp only [Fin.reduceFinMk, c3hRotReal_apply, vec3_two]

private theorem commute_c3hReflReal_c3hRotReal : Commute c3hReflReal c3hRotReal := by
  ext a i; fin_cases i <;> simp

private def c3hHomOfGenerators {M : Type*} [Monoid M] (r s : M)
    (hr : r ^ 2 = 1) (hs : s ^ 3 = 1) (hcomm : Commute r s) :
    Multiplicative C3hGroup →* M where
  toFun g := r ^ (Multiplicative.toAdd g).fst.val * s ^ (Multiplicative.toAdd g).snd.val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    let l₁ := (Multiplicative.toAdd g₁).fst; let m₁ := (Multiplicative.toAdd g₁).snd
    let l₂ := (Multiplicative.toAdd g₂).fst; let m₂ := (Multiplicative.toAdd g₂).snd
    have hc : Commute (s ^ m₁.val) (r ^ l₂.val) :=
      (hcomm.symm.pow_left m₁.val).pow_right l₂.val
    have hl : r ^ (l₁ + l₂).val = r ^ (l₁.val + l₂.val) := by
      rw [ZMod.val_add]
      conv_rhs => rw [← Nat.div_add_mod (l₁.val + l₂.val) 2, pow_add, pow_mul, hr, one_pow,
        one_mul]
    have hm : s ^ (m₁ + m₂).val = s ^ (m₁.val + m₂.val) := by
      rw [ZMod.val_add]
      conv_rhs => rw [← Nat.div_add_mod (m₁.val + m₂.val) 3, pow_add, pow_mul, hs, one_pow,
        one_mul]
    change r ^ (l₁ + l₂).val * s ^ (m₁ + m₂).val =
      r ^ l₁.val * s ^ m₁.val * (r ^ l₂.val * s ^ m₂.val)
    rw [hl, hm, pow_add, pow_add, mul_assoc (r ^ l₁.val), ← mul_assoc (r ^ l₂.val), ← hc.eq,
      mul_assoc, mul_assoc]

/-- The real $C_{3h}$ linear isometric representation $\Gamma \to O(3)$ sending $(1, 0)$ to
reflection in the $xy$-plane and $(0, 1)$ to clockwise $2\pi/3$ rotation about the $z$-axis. -/
def c3hTauReal :
    Multiplicative C3hGroup →* (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  c3hHomOfGenerators c3hReflReal c3hRotReal (by simpa [sq] using c3hReflReal_sq)
    c3hRotReal_cube commute_c3hReflReal_c3hRotReal

theorem c3hTauReal_def (g : Multiplicative C3hGroup) :
    c3hTauReal g =
      c3hReflReal ^ (Multiplicative.toAdd g).fst.val *
        c3hRotReal ^ (Multiplicative.toAdd g).snd.val := by rfl

@[simp, grind =]
theorem c3hTauReal_ofAdd (l : ZMod 2) (m : ZMod 3) :
    c3hTauReal (Multiplicative.ofAdd ⟨l, m⟩) = c3hReflReal ^ l.val * c3hRotReal ^ m.val := by rfl

theorem c3hTauReal_one_zero :
    c3hTauReal (Multiplicative.ofAdd ⟨1, 0⟩) = c3hReflReal := by
  rw [c3hTauReal_ofAdd]; simp [zmod2_val_one]

theorem c3hTauReal_zero_one :
    c3hTauReal (Multiplicative.ofAdd ⟨0, 1⟩) = c3hRotReal := by
  rw [c3hTauReal_ofAdd]; simp [zmod3_val_one]

/-- Complex orthogonal reflection across the $xy$-plane: $(x, y, z) \mapsto (x, y, -z)$. -/
def c3hRefl : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun a := vec3 (a 0) (a 1) (-a 2)
  invFun a := vec3 (a 0) (a 1) (-a 2)
  map_add' a b := by ext i; fin_cases i <;> simp; ring
  map_smul' c a := by ext i; fin_cases i <;> simp
  left_inv a := by ext i; fin_cases i <;> simp
  right_inv a := by ext i; fin_cases i <;> simp
  norm_map' a := by
    change ‖vec3 (a 0) (a 1) (-a 2)‖ = ‖a‖
    have hsq : ‖vec3 (a 0) (a 1) (-a 2)‖ ^ 2 = ‖a‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [norm_nonneg (vec3 (a 0) (a 1) (-a 2)), norm_nonneg a]

@[simp, grind =]
theorem c3hRefl_apply (a : EuclideanSpace ℂ (Fin 3)) :
    c3hRefl a = vec3 (a 0) (a 1) (-a 2) := by rfl

/-- Complexified clockwise rotation by $2\pi/3$ about the $z$-axis. -/
def c3hRot : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun a := vec3
    (-(1 / 2 : ℂ) * a 0 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 1)
    (-((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 0 - (1 / 2 : ℂ) * a 1)
    (a 2)
  invFun a := vec3
    (-(1 / 2 : ℂ) * a 0 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 1)
    (((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 0 - (1 / 2 : ℂ) * a 1)
    (a 2)
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring
  left_inv a := by
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ext i; fin_cases i <;> simp
    · linear_combination (1 / 4 : ℂ) * a 0 * hs
    · linear_combination (1 / 4 : ℂ) * a 1 * hs
  right_inv a := by
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ext i; fin_cases i <;> simp
    · linear_combination (1 / 4 : ℂ) * a 0 * hs
    · linear_combination (1 / 4 : ℂ) * a 1 * hs
  norm_map' a := by
    change ‖vec3
      (-(1 / 2 : ℂ) * a 0 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 1)
      (-((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 0 - (1 / 2 : ℂ) * a 1)
      (a 2)‖ = ‖a‖
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : ‖vec3
        (-(1 / 2 : ℂ) * a 0 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 1)
        (-((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 0 - (1 / 2 : ℂ) * a 1)
        (a 2)‖ ^ 2 = ‖a‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im]
      linear_combination ((1 / 4 : ℝ) * (a 0).re ^ 2 + (1 / 4 : ℝ) * (a 0).im ^ 2 +
        (1 / 4 : ℝ) * (a 1).re ^ 2 + (1 / 4 : ℝ) * (a 1).im ^ 2) * hs
    nlinarith [norm_nonneg (vec3
      (-(1 / 2 : ℂ) * a 0 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 1)
      (-((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 0 - (1 / 2 : ℂ) * a 1)
      (a 2)), norm_nonneg a]

@[simp, grind =]
theorem c3hRot_apply (a : EuclideanSpace ℂ (Fin 3)) :
    c3hRot a = vec3
      (-(1 / 2 : ℂ) * a 0 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 1)
      (-((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 0 - (1 / 2 : ℂ) * a 1)
      (a 2) := by rfl

private theorem c3hRefl_sq : c3hRefl * c3hRefl = 1 := by
  ext a i; fin_cases i <;> simp

private theorem c3hRot_cube : c3hRot ^ 3 = 1 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ext a i
  change (c3hRot (c3hRot (c3hRot a))) i = a i
  fin_cases i
  · simp only [Fin.zero_eta, c3hRot_apply, vec3_zero, vec3_one, vec3_two]
    push_cast; linear_combination (3 / 8 : ℂ) * a 0 * hs - ((Real.sqrt 3 : ℂ) / 8) * a 1 * hs
  · simp only [Fin.mk_one, c3hRot_apply, vec3_zero, vec3_one, vec3_two]
    push_cast; linear_combination ((Real.sqrt 3 : ℂ) / 8) * a 0 * hs + (3 / 8 : ℂ) * a 1 * hs
  · simp only [Fin.reduceFinMk, c3hRot_apply, vec3_two]

private theorem commute_c3hRefl_c3hRot : Commute c3hRefl c3hRot := by
  ext a i; fin_cases i <;> simp

/-- The complex unitary representation $\tau_{\mathrm{lin}} : \Gamma \to U(\mathbb{C}^3)$ for the
$C_{3h}$ group. -/
def c3hTauLinear :
    Multiplicative C3hGroup →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  c3hHomOfGenerators c3hRefl c3hRot (by simpa [sq] using c3hRefl_sq)
    c3hRot_cube commute_c3hRefl_c3hRot

/-- The affine isometric representation $\tau : \Gamma \to \mathrm{Isom}(\mathbb{C}^3)$ of the
$C_{3h}$ group, which is linear ($\tau(\gamma)(0) = 0$ and $d\tau = \tau$). -/
def c3hTau :
    Multiplicative C3hGroup →* (EuclideanSpace ℂ (Fin 3) ≃ᵃⁱ[ℂ] EuclideanSpace ℂ (Fin 3)) where
  toFun g := (c3hTauLinear g).toAffineIsometryEquiv
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp [map_mul]

theorem c3hTau_def (g : Multiplicative C3hGroup) :
    c3hTau g = (c3hTauLinear g).toAffineIsometryEquiv := by rfl

@[simp, grind =]
theorem c3hTau_apply (g : Multiplicative C3hGroup) (x : EuclideanSpace ℂ (Fin 3)) :
    c3hTau g x = c3hTauLinear g x := by rfl

theorem c3hTau_zero (g : Multiplicative C3hGroup) : c3hTau g 0 = 0 := by
  simp [c3hTau_apply]

/-- Since $\tau$ is linear, $d\tau(\gamma) = \tau(\gamma)$ for every $\gamma \in \Gamma$. -/
@[simp, grind =]
theorem dτ_c3hTau_apply (g : Multiplicative C3hGroup) (x : EuclideanSpace ℂ (Fin 3)) :
    dτ c3hTau g x = c3hTau g x := by
  rw [dτ_apply_eq_sub, c3hTau_zero, sub_zero]

theorem dτ_c3hTau_ofAdd_apply (l : ZMod 2) (m : ZMod 3) (x : EuclideanSpace ℂ (Fin 3)) :
    dτ c3hTau (Multiplicative.ofAdd ⟨l, m⟩) x =
      (c3hRefl ^ l.val * c3hRot ^ m.val) x := by
  rw [dτ_c3hTau_apply, c3hTau_apply]; rfl

theorem dτ_c3hTau_one_zero (x : EuclideanSpace ℂ (Fin 3)) :
    dτ c3hTau (Multiplicative.ofAdd ⟨1, 0⟩) x = c3hRefl x := by
  rw [dτ_c3hTau_ofAdd_apply]; simp [zmod2_val_one]

theorem dτ_c3hTau_zero_one (x : EuclideanSpace ℂ (Fin 3)) :
    dτ c3hTau (Multiplicative.ofAdd ⟨0, 1⟩) x = c3hRot x := by
  rw [dτ_c3hTau_ofAdd_apply]; simp [zmod3_val_one]

theorem dτ_c3hTau_one_one (x : EuclideanSpace ℂ (Fin 3)) :
    dτ c3hTau (Multiplicative.ofAdd ⟨1, 1⟩) x = c3hRefl (c3hRot x) := by
  rw [dτ_c3hTau_ofAdd_apply]; simp [zmod2_val_one, zmod3_val_one]

/-- Explicit matrix entries of $\tau(1, 0)$ in the standard basis of $\mathbb{C}^3$:
$\mathrm{diag}(1, 1, -1)$. -/
theorem c3hTau_one_zero_matrix (i j : Fin 3) :
    c3hTau (Multiplicative.ofAdd ⟨1, 0⟩) (EuclideanSpace.single j (1 : ℂ)) i =
      (!![(1 : ℂ), 0, 0; 0, 1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  rw [← dτ_c3hTau_apply, dτ_c3hTau_one_zero]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix entries of $\tau(0, 1)$ in the standard basis of $\mathbb{C}^3$:
clockwise $2\pi/3$ rotation about the $z$-axis. -/
theorem c3hTau_zero_one_matrix (i j : Fin 3) :
    c3hTau (Multiplicative.ofAdd ⟨0, 1⟩) (EuclideanSpace.single j (1 : ℂ)) i =
      (!![-(1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0;
          -((Real.sqrt 3 / 2 : ℝ) : ℂ), -(1 / 2 : ℂ), 0;
          0, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  rw [← dτ_c3hTau_apply, dτ_c3hTau_zero_one]
  fin_cases i <;> fin_cases j <;> simp

/-- The character $\chi_{j, k} \in \widehat{\Gamma}$ on $\Gamma = \mathbb{Z}_2 \times \mathbb{Z}_3$
given by $\chi_{j,k}(l, m) = (-1)^{jl} \eta^{km}$. -/
def c3hChar (j : ZMod 2) (k : ZMod 3) : PontryaginDual (Multiplicative C3hGroup) where
  toFun g := ZMod.toCircle (j * (Multiplicative.toAdd g).fst) *
    ZMod.toCircle (k * (Multiplicative.toAdd g).snd)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [toAdd_mul, C3hGroup.add_fst, C3hGroup.add_snd, mul_add, AddChar.map_add_eq_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun := continuous_of_discreteTopology

theorem c3hChar_def (j : ZMod 2) (k : ZMod 3) (g : Multiplicative C3hGroup) :
    c3hChar j k g = ZMod.toCircle (j * (Multiplicative.toAdd g).fst) *
      ZMod.toCircle (k * (Multiplicative.toAdd g).snd) := by rfl

@[simp, grind =]
theorem c3hChar_apply (j : ZMod 2) (k : ZMod 3) (l : ZMod 2) (m : ZMod 3) :
    c3hChar j k (Multiplicative.ofAdd ⟨l, m⟩) =
      ZMod.toCircle (j * l) * ZMod.toCircle (k * m) := by rfl

private theorem zmod2_toCircle_coe (a : ZMod 2) :
    (ZMod.toCircle a : ℂ) = (-1 : ℂ) ^ a.val := by
  rcases zmod2_cases a with rfl | rfl
  · simp
  · rw [zmod2_val_one, pow_one, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) from rfl,
      ZMod.toCircle_natCast]
    have h : 2 * (Real.pi : ℂ) * I * ((1 : ℕ) : ℂ) / (2 : ℕ) = Real.pi * I := by
      push_cast; ring
    rw [h, Complex.exp_pi_mul_I]

private theorem zmod3_toCircle_coe (a : ZMod 3) :
    (ZMod.toCircle a : ℂ) = c3hEta ^ a.val := by
  have ha : a = (a.val : ZMod 3) := (ZMod.natCast_zmod_val a).symm
  conv_lhs => rw [ha]
  rw [ZMod.toCircle_natCast, c3hEta_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Complex value of $\chi_{j,k}(l, m) = (-1)^{jl} \eta^{km}$. -/
theorem c3hChar_coe_ofAdd (j : ZMod 2) (k : ZMod 3) (l : ZMod 2) (m : ZMod 3) :
    (c3hChar j k (Multiplicative.ofAdd ⟨l, m⟩) : ℂ) =
      (-1 : ℂ) ^ (j.val * l.val) * c3hEta ^ (k.val * m.val) := by
  rw [c3hChar_apply, Circle.coe_mul, zmod2_toCircle_coe, zmod3_toCircle_coe]
  congr 1
  · rw [show j * l = ((j.val * l.val : ℕ) : ZMod 2) by simp, ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod (j.val * l.val) 2, pow_add, pow_mul,
      show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  · rw [show k * m = ((k.val * m.val : ℕ) : ZMod 3) by simp, ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod (k.val * m.val) 3, pow_add, pow_mul, c3hEta_cube,
      one_pow, one_mul]

/-- The map $(j, k) \mapsto \chi_{j, k}$ is a bijection from $\mathbb{Z}_2 \times \mathbb{Z}_3$ onto
the Pontryagin dual $\widehat{\Gamma}$. -/
theorem c3hChar_bijective :
    Function.Bijective (Function.uncurry c3hChar) := by
  constructor
  · rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
    have h10 := congrArg (fun χ : PontryaginDual (Multiplicative C3hGroup) ↦
      (χ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ)) h
    have h01 := congrArg (fun χ : PontryaginDual (Multiplicative C3hGroup) ↦
      (χ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ)) h
    simp only [Function.uncurry_apply_pair, c3hChar_coe_ofAdd, zmod2_val_one, zmod3_val_one,
      ZMod.val_zero, mul_one, mul_zero, pow_zero, one_mul] at h10 h01
    have hj : j₁ = j₂ := by
      rcases zmod2_cases j₁ with rfl | rfl <;> rcases zmod2_cases j₂ with rfl | rfl <;>
        simp_all [zmod2_val_one] <;> norm_num at h10
    have hk : k₁ = k₂ := by
      rcases zmod3_cases k₁ with rfl | rfl | rfl <;> rcases zmod3_cases k₂ with rfl | rfl | rfl
      · rfl
      · exact absurd (by simpa [zmod3_val_one] using h01.symm) c3hEta_ne_one
      · exact absurd (by simpa [zmod3_val_two, c3hEta_sq_eq_star] using h01.symm)
          star_c3hEta_ne_one
      · exact absurd (by simpa [zmod3_val_one] using h01) c3hEta_ne_one
      · rfl
      · exact absurd (by simpa [zmod3_val_one, zmod3_val_two, c3hEta_sq_eq_star] using h01)
          c3hEta_ne_star
      · exact absurd (by simpa [zmod3_val_two, c3hEta_sq_eq_star] using h01) star_c3hEta_ne_one
      · exact absurd (by simpa [zmod3_val_one, zmod3_val_two, c3hEta_sq_eq_star] using h01.symm)
          c3hEta_ne_star
      · rfl
    exact Prod.ext hj hk
  · intro χ
    set α : ℂ := (χ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ)
    set β : ℂ := (χ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ)
    have hα2 : α ^ 2 = 1 := by
      have h := congrArg (fun g ↦ (χ g : ℂ))
        (show Multiplicative.ofAdd (⟨1, 0⟩ : C3hGroup) *
            Multiplicative.ofAdd (⟨1, 0⟩ : C3hGroup) = 1 by
          rw [← ofAdd_add]; rfl)
      simp only [map_mul, Circle.coe_mul, map_one, Circle.coe_one] at h
      simpa [sq] using h
    have hβ3 : β ^ 3 = 1 := by
      have h := congrArg (fun g ↦ (χ g : ℂ))
        (show Multiplicative.ofAdd (⟨0, 1⟩ : C3hGroup) *
            Multiplicative.ofAdd (⟨0, 1⟩ : C3hGroup) *
            Multiplicative.ofAdd (⟨0, 1⟩ : C3hGroup) = 1 by
          rw [← ofAdd_add, ← ofAdd_add]; rfl)
      simp only [map_mul, Circle.coe_mul, map_one, Circle.coe_one] at h
      calc β ^ 3 = β * β * β := by ring
        _ = 1 := h
    have hj_ex : ∃ j : ZMod 2, (-1 : ℂ) ^ j.val = α := by
      rcases mul_eq_zero.mp (show (α - 1) * (α + 1) = 0 by linear_combination hα2) with h1 | h2
      · exact ⟨0, by simp [sub_eq_zero.mp h1]⟩
      · exact ⟨1, by simp [zmod2_val_one, eq_neg_of_add_eq_zero_left h2]⟩
    have hk_ex : ∃ k : ZMod 3, c3hEta ^ k.val = β := by
      have hprod : (β - 1) * (β - c3hEta) * (β - c3hEta ^ 2) = 0 := by
        linear_combination hβ3 - c3hEta_cube - β ^ 2 * one_add_c3hEta_add_sq +
          β * c3hEta * one_add_c3hEta_add_sq
      rcases mul_eq_zero.mp hprod with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact ⟨0, by simp [sub_eq_zero.mp h1]⟩
        · exact ⟨1, by simp [zmod3_val_one, sub_eq_zero.mp h2]⟩
      · exact ⟨2, by simp [zmod3_val_two, sub_eq_zero.mp h3]⟩
    obtain ⟨j, hj⟩ := hj_ex
    obtain ⟨k, hk⟩ := hk_ex
    refine ⟨(j, k), ?_⟩
    ext g
    have hg : g = Multiplicative.ofAdd ⟨(Multiplicative.toAdd g).fst,
        (Multiplicative.toAdd g).snd⟩ := rfl
    rw [hg]
    change (c3hChar j k (Multiplicative.ofAdd _) : ℂ) = (χ (Multiplicative.ofAdd _) : ℂ)
    rw [c3hChar_coe_ofAdd, pow_mul, pow_mul, hj, hk, c3hGroup_ofAdd_decomp,
      map_mul, Circle.coe_mul, map_pow, map_pow, Circle.coe_pow, Circle.coe_pow]

/-! ### Example 3.4: General two-loop $C_{3h}$-gain framework -/

/-- The general two-loop $C_{3h}$-gain framework $\mathcal{G}_0 = (G_0, m, \varphi, \tau)$ for an
arbitrary pair $\varphi = (\varphi_{e_1}, \varphi_{e_2})$ of linear functionals on $\mathbb{C}^3$.
-/
def c3hGainFramework
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    GainFramework C3hGroup Unit (Fin 2) (EuclideanSpace ℂ (Fin 3)) ℂ where
  G₀ := c3hGraph
  m := c3hGain
  φ := φ
  τ := c3hTau

theorem c3hGainFramework_def (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    c3hGainFramework φ = ⟨c3hGraph, c3hGain, φ, c3hTau⟩ := by rfl

@[simp]
theorem c3hGainFramework_tau (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    (c3hGainFramework φ).τ = c3hTau := by rfl

/-- Explicit rows of the orbit matrix $O_{\mathcal{G}_0}(\chi_{j,k})$ of the general two-loop
$C_{3h}$-gain framework. -/
theorem c3hGainFramework_orbitMatrix_apply
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ))
    (j : ZMod 2) (k : ZMod 3) (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3))) :
    (c3hGainFramework φ).orbitMatrix (c3hChar j k) a 0 =
        φ 0 (a () - c3hEta ^ k.val • c3hRot (a ())) ∧
      (c3hGainFramework φ).orbitMatrix (c3hChar j k) a 1 =
        φ 1 (a () - ((-1 : ℂ) ^ j.val * c3hEta ^ k.val) • c3hRefl (c3hRot (a ()))) := by
  constructor
  · rw [GainFramework.orbitMatrix_apply]
    change φ 0 (a () -
      (c3hChar j k (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ) •
        dτ c3hTau (Multiplicative.ofAdd ⟨0, 1⟩) (a ())) = _
    rw [c3hChar_coe_ofAdd, dτ_c3hTau_zero_one]
    simp [zmod3_val_one]
  · rw [GainFramework.orbitMatrix_apply]
    change φ 1 (a () -
      (c3hChar j k (Multiplicative.ofAdd ⟨1, 1⟩) : ℂ) •
        dτ c3hTau (Multiplicative.ofAdd ⟨1, 1⟩) (a ())) = _
    rw [c3hChar_coe_ofAdd, dτ_c3hTau_one_one]
    simp [zmod2_val_one, zmod3_val_one]

/-- Explicit vertex evaluation of a $\chi_{j,k}$-symmetric vector on `c3hGainFramework φ`. -/
theorem c3hGainFramework_chiSymVec_apply
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ))
    (j : ZMod 2) (k : ZMod 3) (u : EuclideanSpace ℂ (Fin 3)) (l : ZMod 2) (m : ZMod 3) :
    (c3hGainFramework φ).chiSymVec (c3hChar j k) (constVec Unit u) ⟨l, m⟩ () =
      ((-1 : ℂ) ^ (j.val * l.val) * c3hEta ^ (k.val * m.val)) •
        (c3hRefl ^ l.val * c3hRot ^ m.val) u := by
  rw [GainFramework.chiSymVec_apply, constVec_apply, c3hGainFramework_tau,
    c3hChar_coe_ofAdd, dτ_c3hTau_ofAdd_apply]

/-- Evaluation of the six $C_{3h}$ linear group actions on a vector $u \in \mathbb{C}^3$. -/
theorem c3hRefl_pow_mul_c3hRot_pow_cases (u : EuclideanSpace ℂ (Fin 3)) :
    (c3hRefl ^ (0 : ZMod 2).val * c3hRot ^ (0 : ZMod 3).val) u = u ∧
      (c3hRefl ^ (0 : ZMod 2).val * c3hRot ^ (1 : ZMod 3).val) u = c3hRot u ∧
      (c3hRefl ^ (0 : ZMod 2).val * c3hRot ^ (2 : ZMod 3).val) u = c3hRot (c3hRot u) ∧
      (c3hRefl ^ (1 : ZMod 2).val * c3hRot ^ (0 : ZMod 3).val) u = c3hRefl u ∧
      (c3hRefl ^ (1 : ZMod 2).val * c3hRot ^ (1 : ZMod 3).val) u = c3hRefl (c3hRot u) ∧
      (c3hRefl ^ (1 : ZMod 2).val * c3hRot ^ (2 : ZMod 3).val) u =
        c3hRefl (c3hRot (c3hRot u)) := by
  refine ⟨by simp, by simp [zmod3_val_one], ?_, by simp [zmod2_val_one], ?_, ?_⟩
  · simp only [ZMod.val_zero, pow_zero, one_mul, zmod3_val_two, pow_two]; rfl
  · simp only [zmod2_val_one, zmod3_val_one, pow_one]; rfl
  · simp only [zmod2_val_one, pow_one, zmod3_val_two, pow_two]; rfl

/-- Dimension of the vertex space $\mathbb{C}^3$ in the single-vertex $C_{3h}$ framework. -/
theorem finrank_piLp_unit_c3h :
    Module.finrank ℂ (PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3))) = 3 := by
  rw [(WithLp.linearEquiv 2 ℂ (Unit → EuclideanSpace ℂ (Fin 3))).finrank_eq,
    Module.finrank_pi_fintype]
  simp

/-- Dimension of the edge space $\mathbb{C}^2$ in the two-loop $C_{3h}$ framework. -/
private theorem finrank_piLp_fin2_c3h :
    Module.finrank ℂ (PiLp 2 (fun _ : Fin 2 ↦ ℂ)) = 2 := by
  rw [(WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).finrank_eq, Module.finrank_pi_fintype]; simp

/-- If a linear map $\mathbb{C}^3 \to \mathbb{C}^2$ is surjective, then its kernel is
$1$-dimensional. -/
theorem finrank_ker_eq_one_of_surjective_c3h
    (f : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ] PiLp 2 (fun _ : Fin 2 ↦ ℂ))
    (hsurj : Function.Surjective f) :
    Module.finrank ℂ (LinearMap.ker f) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_piLp_fin2_c3h,
    finrank_piLp_unit_c3h] at hrn
  omega

/-- If $\dim_{\mathbb{C}} W = 1$ and $0 \neq u \in W$, then $W = \mathbb{C} \cdot u$. -/
theorem eq_span_singleton_of_finrank_eq_one
    {E : Type*} [AddCommGroup E] [Module ℂ E] {W : Submodule ℂ E}
    (hdim : Module.finrank ℂ W = 1) {u : E} (hu : u ∈ W) (hne : u ≠ 0) :
    Submodule.span ℂ {u} = W := by
  have hfinW : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
    (by rw [finrank_span_singleton hne, hdim])

/-- The scalar $1 + (-1)^j \eta^k$ is nonzero whenever $(j, k) \neq (1, 0)$. -/
theorem one_add_sign_c3hEta_ne_zero {j : ZMod 2} {k : ZMod 3}
    (hjk : (⟨j, k⟩ : C3hGroup) ≠ ⟨1, 0⟩) :
    (1 : ℂ) + (-1 : ℂ) ^ j.val * c3hEta ^ k.val ≠ 0 := by
  rcases zmod2_cases j with rfl | rfl <;> rcases zmod3_cases k with rfl | rfl | rfl
  · simp
  · simp only [ZMod.val_zero, zmod3_val_one, pow_zero, one_mul, pow_one]
    intro h; have hre := congrArg Complex.re h; rw [c3hEta_eq] at hre; simp at hre; linarith
  · simp only [ZMod.val_zero, pow_zero, one_mul, zmod3_val_two, c3hEta_sq_eq_star]
    intro h; have hre := congrArg Complex.re h; rw [star_c3hEta_eq] at hre; simp at hre; linarith
  · exact absurd rfl hjk
  · simp only [zmod2_val_one, zmod3_val_one, pow_one, neg_one_mul]
    exact fun h ↦ c3hEta_ne_one (by linear_combination -h)
  · simp only [zmod2_val_one, pow_one, zmod3_val_two, c3hEta_sq_eq_star, neg_one_mul]
    exact fun h ↦ star_c3hEta_ne_one (by linear_combination -h)

/-- For any pair $\varphi = (\varphi_{e_1}, \varphi_{e_2})$ of linear functionals on $\mathbb{C}^3$,
the RUM spectrum of the general two-loop $C_{3h}$-gain framework equals $\widehat{\Gamma}$. -/
theorem c3h_rumSpectrum_eq_univ
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    (c3hGainFramework φ).rumSpectrum = Set.univ := by
  ext χ; simp only [Set.mem_univ, iff_true]
  rw [GainFramework.rumSpectrum_def, Set.mem_ofPred_eq]
  intro hker
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  rw [finrank_piLp_unit_c3h, finrank_piLp_fin2_c3h] at hle; omega

/-- The generating pair $T = (\tau(1, 0), \tau(0, 1))$ of the $C_{3h}$ point group. -/
def c3hGenPair : Fin 2 → C3hGroup := ![⟨1, 0⟩, ⟨0, 1⟩]

@[simp, grind =] theorem c3hGenPair_zero : c3hGenPair 0 = ⟨1, 0⟩ := by rfl
@[simp, grind =] theorem c3hGenPair_one : c3hGenPair 1 = ⟨0, 1⟩ := by rfl

/-- The pair $T = (d\tau(1, 0), d\tau(0, 1))$ generates the point group $d\tau(\Gamma)$. -/
theorem isPointGroupGeneratingTuple_c3h :
    IsPointGroupGeneratingTuple c3hTau c3hGenPair := by
  rw [isPointGroupGeneratingTuple_iff]
  apply le_antisymm
  · rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩; exact ⟨Multiplicative.ofAdd (c3hGenPair j), rfl⟩
  · rintro _ ⟨g, rfl⟩
    have hg : g = Multiplicative.ofAdd ⟨(Multiplicative.toAdd g).fst,
        (Multiplicative.toAdd g).snd⟩ := rfl
    rw [hg, c3hGroup_ofAdd_decomp, map_mul, map_pow, map_pow]
    exact Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨0, by simp⟩)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨1, by simp⟩)) _)

/-- First joint eigenvector $a_{\lambda_1} = (0, 0, 1)$ of $T = (\tau(1,0), \tau(0,1))$. -/
def c3hEigVec1 : EuclideanSpace ℂ (Fin 3) := vec3 0 0 1
/-- Second joint eigenvector $a_{\lambda_2} = (-i, 1, 0)$ of $T = (\tau(1,0), \tau(0,1))$. -/
def c3hEigVec2 : EuclideanSpace ℂ (Fin 3) := vec3 (-I) 1 0
/-- Third joint eigenvector $a_{\lambda_3} = (i, 1, 0)$ of $T = (\tau(1,0), \tau(0,1))$. -/
def c3hEigVec3 : EuclideanSpace ℂ (Fin 3) := vec3 I 1 0

theorem c3hEigVec1_def : c3hEigVec1 = vec3 0 0 1 := by rfl
theorem c3hEigVec2_def : c3hEigVec2 = vec3 (-I) 1 0 := by rfl
theorem c3hEigVec3_def : c3hEigVec3 = vec3 I 1 0 := by rfl

theorem isJointEigenvector_c3hEigVec1 :
    IsJointEigenvector (dτTuple c3hTau c3hGenPair) ![-1, 1] c3hEigVec1 := by
  rw [isJointEigenvector_iff]
  refine ⟨fun h ↦ by simpa [c3hEigVec1_def] using congrArg (fun v ↦ v 2) h, fun j ↦ ?_⟩
  fin_cases j
  · simp only [Fin.zero_eta, dτCLM_apply, c3hGenPair_zero, dτ_c3hTau_one_zero,
      Matrix.cons_val_zero]
    ext i; fin_cases i <;> simp [c3hEigVec1_def]
  · simp only [Fin.mk_one, dτCLM_apply, c3hGenPair_one, dτ_c3hTau_zero_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ext i; fin_cases i <;> simp [c3hEigVec1_def]

theorem isJointEigenvector_c3hEigVec2 :
    IsJointEigenvector (dτTuple c3hTau c3hGenPair) ![1, c3hEta] c3hEigVec2 := by
  rw [isJointEigenvector_iff]
  refine ⟨fun h ↦ by simpa [c3hEigVec2_def] using congrArg (fun v ↦ v 1) h, fun j ↦ ?_⟩
  fin_cases j
  · simp only [Fin.zero_eta, dτCLM_apply, c3hGenPair_zero, dτ_c3hTau_one_zero,
      Matrix.cons_val_zero]
    ext i; fin_cases i <;> simp [c3hEigVec2_def]
  · simp only [Fin.mk_one, dτCLM_apply, c3hGenPair_one, dτ_c3hTau_zero_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, c3hRot_apply, c3hEigVec2_def, vec3_zero, vec3_one,
        PiLp.smul_apply, smul_eq_mul, c3hEta_eq]
      push_cast; linear_combination (Real.sqrt 3 / 2 : ℂ) * Complex.I_sq
    · simp only [Fin.mk_one, c3hRot_apply, c3hEigVec2_def, vec3_zero, vec3_one,
        PiLp.smul_apply, smul_eq_mul, c3hEta_eq]
      push_cast; ring
    · simp [c3hEigVec2_def]

theorem isJointEigenvector_c3hEigVec3 :
    IsJointEigenvector (dτTuple c3hTau c3hGenPair) ![1, star c3hEta] c3hEigVec3 := by
  rw [isJointEigenvector_iff]
  refine ⟨fun h ↦ by simpa [c3hEigVec3_def] using congrArg (fun v ↦ v 1) h, fun j ↦ ?_⟩
  fin_cases j
  · simp only [Fin.zero_eta, dτCLM_apply, c3hGenPair_zero, dτ_c3hTau_one_zero,
      Matrix.cons_val_zero]
    ext i; fin_cases i <;> simp [c3hEigVec3_def]
  · simp only [Fin.mk_one, dτCLM_apply, c3hGenPair_one, dτ_c3hTau_zero_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, c3hRot_apply, c3hEigVec3_def, vec3_zero, vec3_one,
        PiLp.smul_apply, smul_eq_mul, star_c3hEta_eq]
      push_cast; linear_combination (Real.sqrt 3 / 2 : ℂ) * Complex.I_sq
    · simp only [Fin.mk_one, c3hRot_apply, c3hEigVec3_def, vec3_zero, vec3_one,
        PiLp.smul_apply, smul_eq_mul, star_c3hEta_eq]
      push_cast; ring
    · simp [c3hEigVec3_def]

/-- The joint spectrum of $T = (\tau(1,0), \tau(0,1))$ is
$\{(-1, 1), (1, \eta), (1, \bar{\eta})\}$. -/
theorem jointSpectrum_c3hTuple :
    jointSpectrum (dτTuple c3hTau c3hGenPair) =
      {![-1, 1], ![1, c3hEta], ![1, star c3hEta]} := by
  ext μ
  simp only [mem_jointSpectrum_iff, isJointEigenvector_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha_ne, ha_eig⟩
    have h0_0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) (ha_eig 0)
    have h0_1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) (ha_eig 0)
    have h0_2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) (ha_eig 0)
    have h1_0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) (ha_eig 1)
    have h1_1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) (ha_eig 1)
    have h1_2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) (ha_eig 1)
    simp only [c3hGenPair_zero, c3hGenPair_one, dτCLM_apply, dτ_c3hTau_one_zero,
      dτ_c3hTau_zero_one, c3hRefl_apply, c3hRot_apply, vec3_zero, vec3_one, vec3_two,
      PiLp.smul_apply, smul_eq_mul] at h0_0 h0_1 h0_2 h1_0 h1_1 h1_2
    by_cases ha2 : a 2 ≠ 0
    · left
      have hμ0 : μ 0 = -1 := eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp (show (μ 0 + 1) * a 2 = 0 by linear_combination -h0_2)).resolve_right ha2)
      have hμ1 : μ 1 = 1 := sub_eq_zero.mp
        ((mul_eq_zero.mp (show (μ 1 - 1) * a 2 = 0 by linear_combination -h1_2)).resolve_right ha2)
      ext j; fin_cases j <;> simp [hμ0, hμ1]
    · push Not at ha2
      have hxy : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
        by_contra hall; push Not at hall; apply ha_ne
        ext i; fin_cases i <;> simp [hall.1, hall.2, ha2]
      have hμ0 : μ 0 = 1 := by
        rcases hxy with ha0 | ha1
        · exact sub_eq_zero.mp ((mul_eq_zero.mp
            (show (μ 0 - 1) * a 0 = 0 by linear_combination -h0_0)).resolve_right ha0)
        · exact sub_eq_zero.mp ((mul_eq_zero.mp
            (show (μ 0 - 1) * a 1 = 0 by linear_combination -h0_1)).resolve_right ha1)
      have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hquad : μ 1 ^ 2 + μ 1 + 1 = 0 := by
        have heq0 : (μ 1 + 1 / 2) * a 0 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 1 = 0 := by
          linear_combination -h1_0
        have heq1 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * a 0 + (μ 1 + 1 / 2) * a 1 = 0 := by
          linear_combination -h1_1
        push_cast at heq0 heq1
        rcases hxy with ha0 | ha1
        · exact (mul_eq_zero.mp (show (μ 1 ^ 2 + μ 1 + 1) * a 0 = 0 by
            linear_combination (μ 1 + 1 / 2) * heq0 + ((Real.sqrt 3 : ℂ) / 2) * heq1 -
              (1 / 4 : ℂ) * a 0 * hs)).resolve_right ha0
        · exact (mul_eq_zero.mp (show (μ 1 ^ 2 + μ 1 + 1) * a 1 = 0 by
            linear_combination -((Real.sqrt 3 : ℂ) / 2) * heq0 + (μ 1 + 1 / 2) * heq1 -
              (1 / 4 : ℂ) * a 1 * hs)).resolve_right ha1
      have hfac : (μ 1 - c3hEta) * (μ 1 - star c3hEta) = 0 := by
        have hsum : c3hEta + star c3hEta = -1 := by rw [star_c3hEta_eq, c3hEta_eq]; ring
        linear_combination hquad - μ 1 * hsum + c3hEta_mul_star
      rcases mul_eq_zero.mp hfac with hη | hηs
      · right; left; ext j; fin_cases j <;> simp [hμ0, sub_eq_zero.mp hη]
      · right; right; ext j; fin_cases j <;> simp [hμ0, sub_eq_zero.mp hηs]
  · rintro (rfl | rfl | rfl)
    · exact ⟨c3hEigVec1, isJointEigenvector_iff.mp isJointEigenvector_c3hEigVec1⟩
    · exact ⟨c3hEigVec2, isJointEigenvector_iff.mp isJointEigenvector_c3hEigVec2⟩
    · exact ⟨c3hEigVec3, isJointEigenvector_iff.mp isJointEigenvector_c3hEigVec3⟩

private theorem c3h_char_ext_generators
    {χ₁ χ₂ : PontryaginDual (Multiplicative C3hGroup)}
    (h10 : (χ₁ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ) = (χ₂ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ))
    (h01 : (χ₁ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ) = (χ₂ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ)) :
    χ₁ = χ₂ := by
  ext g
  have hg : g = Multiplicative.ofAdd ⟨(Multiplicative.toAdd g).fst,
      (Multiplicative.toAdd g).snd⟩ := rfl
  rw [hg, c3hGroup_ofAdd_decomp]
  change (χ₁ _ : ℂ) = (χ₂ _ : ℂ)
  simp only [map_mul, Circle.coe_mul, map_pow, Circle.coe_pow, h10, h01]

/-- The three joint spectral characters satisfy $\bar{\chi}_{\lambda_1} = \chi_{1,0}$,
$\bar{\chi}_{\lambda_2} = \chi_{0,2}$, and $\bar{\chi}_{\lambda_3} = \chi_{0,1}$. -/
theorem jointSpectralChar_c3h_eq :
    jointSpectralChar isPointGroupGeneratingTuple_c3h
        (mem_jointSpectrum_iff.mpr ⟨c3hEigVec1, isJointEigenvector_c3hEigVec1⟩) =
        c3hChar 1 0 ∧
      jointSpectralChar isPointGroupGeneratingTuple_c3h
        (mem_jointSpectrum_iff.mpr ⟨c3hEigVec2, isJointEigenvector_c3hEigVec2⟩) =
        c3hChar 0 2 ∧
      jointSpectralChar isPointGroupGeneratingTuple_c3h
        (mem_jointSpectrum_iff.mpr ⟨c3hEigVec3, isJointEigenvector_c3hEigVec3⟩) =
        c3hChar 0 1 := by
  refine ⟨c3h_char_ext_generators ?_ ?_, c3h_char_ext_generators ?_ ?_,
    c3h_char_ext_generators ?_ ?_⟩
  · rw [c3hChar_coe_ofAdd]; simpa [zmod2_val_one] using jointSpectralChar_coe_ofAdd_gen
      isPointGroupGeneratingTuple_c3h
      (mem_jointSpectrum_iff.mpr ⟨c3hEigVec1, isJointEigenvector_c3hEigVec1⟩) 0
  · rw [c3hChar_coe_ofAdd]; simpa using jointSpectralChar_coe_ofAdd_gen
      isPointGroupGeneratingTuple_c3h
      (mem_jointSpectrum_iff.mpr ⟨c3hEigVec1, isJointEigenvector_c3hEigVec1⟩) 1
  · rw [c3hChar_coe_ofAdd]; simpa using jointSpectralChar_coe_ofAdd_gen
      isPointGroupGeneratingTuple_c3h
      (mem_jointSpectrum_iff.mpr ⟨c3hEigVec2, isJointEigenvector_c3hEigVec2⟩) 0
  · rw [c3hChar_coe_ofAdd]; simpa [zmod3_val_two, zmod3_val_one, c3hEta_sq_eq_star] using
      jointSpectralChar_coe_ofAdd_gen isPointGroupGeneratingTuple_c3h
        (mem_jointSpectrum_iff.mpr ⟨c3hEigVec2, isJointEigenvector_c3hEigVec2⟩) 1
  · rw [c3hChar_coe_ofAdd]; simpa using jointSpectralChar_coe_ofAdd_gen
      isPointGroupGeneratingTuple_c3h
      (mem_jointSpectrum_iff.mpr ⟨c3hEigVec3, isJointEigenvector_c3hEigVec3⟩) 0
  · rw [c3hChar_coe_ofAdd]; simpa [zmod3_val_one] using jointSpectralChar_coe_ofAdd_gen
      isPointGroupGeneratingTuple_c3h
      (mem_jointSpectrum_iff.mpr ⟨c3hEigVec3, isJointEigenvector_c3hEigVec3⟩) 1

/-- The joint spectral points in the RUM spectrum are
$\Omega_{js}(\tau) = \{\chi_{1,0}, \chi_{0,2}, \chi_{0,1}\}$. -/
theorem jointSpectralPoints_c3hTau :
    jointSpectralPoints c3hTau = {c3hChar 1 0, c3hChar 0 2, c3hChar 0 1} := by
  rw [jointSpectralPoints_eq_tuple isPointGroupGeneratingTuple_c3h]
  obtain ⟨h1, h2, h3⟩ := jointSpectralChar_c3h_eq
  ext χ; simp only [mem_jointSpectralPointsTuple_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    rw [jointSpectrum_c3hTuple] at hμ
    rcases hμ with rfl | rfl | rfl
    · left; exact h1
    · right; left; exact h2
    · right; right; exact h3
  · rintro (rfl | rfl | rfl)
    · exact ⟨![-1, 1], mem_jointSpectrum_iff.mpr ⟨c3hEigVec1, isJointEigenvector_c3hEigVec1⟩, h1⟩
    · exact ⟨![1, c3hEta],
        mem_jointSpectrum_iff.mpr ⟨c3hEigVec2, isJointEigenvector_c3hEigVec2⟩, h2⟩
    · exact ⟨![1, star c3hEta],
        mem_jointSpectrum_iff.mpr ⟨c3hEigVec3, isJointEigenvector_c3hEigVec3⟩, h3⟩

/-- The three joint spectral $\chi$-symmetric vectors are the constant translations with values
$a_{\lambda_1}, a_{\lambda_2}, a_{\lambda_3}$. -/
theorem c3hGainFramework_chiSymVec_jointSpectral
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) (γ : C3hGroup) :
    (c3hGainFramework φ).chiSymVec (c3hChar 1 0) (constVec Unit c3hEigVec1) γ =
        constVec Unit c3hEigVec1 ∧
      (c3hGainFramework φ).chiSymVec (c3hChar 0 2) (constVec Unit c3hEigVec2) γ =
        constVec Unit c3hEigVec2 ∧
      (c3hGainFramework φ).chiSymVec (c3hChar 0 1) (constVec Unit c3hEigVec3) γ =
        constVec Unit c3hEigVec3 := by
  obtain ⟨h1, h2, h3⟩ := jointSpectralChar_c3h_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1]; exact (c3hGainFramework φ).chiSymVec_jointSpectralChar_constVec_apply
      isPointGroupGeneratingTuple_c3h
      (mem_jointSpectrum_iff.mpr ⟨c3hEigVec1, isJointEigenvector_c3hEigVec1⟩)
      isJointEigenvector_c3hEigVec1 γ
  · rw [← h2]; exact (c3hGainFramework φ).chiSymVec_jointSpectralChar_constVec_apply
      isPointGroupGeneratingTuple_c3h
      (mem_jointSpectrum_iff.mpr ⟨c3hEigVec2, isJointEigenvector_c3hEigVec2⟩)
      isJointEigenvector_c3hEigVec2 γ
  · rw [← h3]; exact (c3hGainFramework φ).chiSymVec_jointSpectralChar_constVec_apply
      isPointGroupGeneratingTuple_c3h
      (mem_jointSpectrum_iff.mpr ⟨c3hEigVec3, isJointEigenvector_c3hEigVec3⟩)
      isJointEigenvector_c3hEigVec3 γ

/-- The three joint spectral $\chi$-symmetric vectors span the $3$-dimensional translation space
$Z_{\mathcal{G}_0}$. -/
theorem span_c3hJointSpectralVecs_eq_translationSubmodule
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    Submodule.span ℂ
        {(c3hGainFramework φ).chiSymVec (c3hChar 1 0) (constVec Unit c3hEigVec1),
          (c3hGainFramework φ).chiSymVec (c3hChar 0 2) (constVec Unit c3hEigVec2),
          (c3hGainFramework φ).chiSymVec (c3hChar 0 1) (constVec Unit c3hEigVec3)} =
        (c3hGainFramework φ).translationSubmodule ∧
      Module.finrank ℂ (c3hGainFramework φ).translationSubmodule = 3 := by
  have htr : ∀ (a : EuclideanSpace ℂ (Fin 3)),
      a = (a 2) • c3hEigVec1 + ((a 1 + I * a 0) / 2) • c3hEigVec2 +
        ((a 1 - I * a 0) / 2) • c3hEigVec3 := by
    intro a; ext i; fin_cases i <;> simp [c3hEigVec1_def, c3hEigVec2_def, c3hEigVec3_def]
    · linear_combination a 0 * Complex.I_sq
    · ring
  have h1eq : (c3hGainFramework φ).chiSymVec (c3hChar 1 0) (constVec Unit c3hEigVec1) =
      translationVec C3hGroup Unit c3hEigVec1 := by
    ext γ v i; rw [translationVec_apply]
    exact congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x v i)
      (c3hGainFramework_chiSymVec_jointSpectral φ γ).1
  have h2eq : (c3hGainFramework φ).chiSymVec (c3hChar 0 2) (constVec Unit c3hEigVec2) =
      translationVec C3hGroup Unit c3hEigVec2 := by
    ext γ v i; rw [translationVec_apply]
    exact congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x v i)
      (c3hGainFramework_chiSymVec_jointSpectral φ γ).2.1
  have h3eq : (c3hGainFramework φ).chiSymVec (c3hChar 0 1) (constVec Unit c3hEigVec3) =
      translationVec C3hGroup Unit c3hEigVec3 := by
    ext γ v i; rw [translationVec_apply]
    exact congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x v i)
      (c3hGainFramework_chiSymVec_jointSpectral φ γ).2.2
  constructor
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro f (rfl | rfl | rfl) <;>
        rw [SetLike.mem_coe, GainFramework.mem_translationSubmodule_iff,
          GainFramework.isTranslation_iff_exists_translationVec]
      · exact ⟨c3hEigVec1, h1eq⟩
      · exact ⟨c3hEigVec2, h2eq⟩
      · exact ⟨c3hEigVec3, h3eq⟩
    · intro f hf
      rw [GainFramework.mem_translationSubmodule_iff,
        GainFramework.isTranslation_iff_exists_translationVec] at hf
      obtain ⟨a, rfl⟩ := hf
      have hf_eq : translationVec C3hGroup Unit a =
          (a 2) • (c3hGainFramework φ).chiSymVec (c3hChar 1 0) (constVec Unit c3hEigVec1) +
          ((a 1 + I * a 0) / 2) •
            (c3hGainFramework φ).chiSymVec (c3hChar 0 2) (constVec Unit c3hEigVec2) +
          ((a 1 - I * a 0) / 2) •
            (c3hGainFramework φ).chiSymVec (c3hChar 0 1) (constVec Unit c3hEigVec3) := by
        rw [h1eq, h2eq, h3eq, ← translationVec_smul, ← translationVec_smul,
          ← translationVec_smul, ← translationVec_add, ← translationVec_add, ← htr a]
      rw [hf_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [GainFramework.finrank_translationSubmodule, finrank_euclideanSpace_fin]

/-! ### Triangular prism placement $p$ and coordinate helpers -/

/-- The real vertex placement $p : \Gamma \to \mathbb{R}^3$ of the triangular-prism covering
framework with $p(v_{0,0}) = (-\sqrt{3}, -1, 1)$ and $p(v_{l,m}) = \tau(l, m) p(v_{0,0})$. -/
def c3hPlacement (v : C3hGroup) : EuclideanSpace ℝ (Fin 3) :=
  c3hTauReal (Multiplicative.ofAdd v) (vec3 (-Real.sqrt 3) (-1) 1)

theorem c3hPlacement_def (v : C3hGroup) :
    c3hPlacement v = c3hTauReal (Multiplicative.ofAdd v) (vec3 (-Real.sqrt 3) (-1) 1) := by rfl

/-- Explicit coordinates of all six vertices $p(v_{l,m})$ of the triangular prism. -/
theorem c3hPlacement_values :
    c3hPlacement ⟨0, 0⟩ = vec3 (-Real.sqrt 3) (-1) 1 ∧
      c3hPlacement ⟨1, 0⟩ = vec3 (-Real.sqrt 3) (-1) (-1) ∧
      c3hPlacement ⟨0, 1⟩ = vec3 0 2 1 ∧
      c3hPlacement ⟨1, 1⟩ = vec3 0 2 (-1) ∧
      c3hPlacement ⟨0, 2⟩ = vec3 (Real.sqrt 3) (-1) 1 ∧
      c3hPlacement ⟨1, 2⟩ = vec3 (Real.sqrt 3) (-1) (-1) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrot1 : c3hRotReal (vec3 (-Real.sqrt 3) (-1) 1) = vec3 0 2 1 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, c3hRotReal_apply, vec3_zero, vec3_one]; ring
    · simp only [Fin.mk_one, c3hRotReal_apply, vec3_zero, vec3_one]
      linear_combination (1 / 2 : ℝ) * hs
    · simp
  have hrot2 : c3hRotReal (vec3 0 2 1) = vec3 (Real.sqrt 3) (-1) 1 := by
    ext i; fin_cases i <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [c3hPlacement_def]
  · ext i; rw [c3hPlacement_def, c3hTauReal_one_zero]; fin_cases i <;> simp
  · rw [c3hPlacement_def, c3hTauReal_zero_one, hrot1]
  · rw [c3hPlacement_def, c3hTauReal_ofAdd, zmod2_val_one, zmod3_val_one, pow_one, pow_one]
    change c3hReflReal (c3hRotReal (vec3 (-Real.sqrt 3) (-1) 1)) = _
    rw [hrot1]; ext i; fin_cases i <;> simp
  · rw [c3hPlacement_def, c3hTauReal_ofAdd, ZMod.val_zero, pow_zero, one_mul, zmod3_val_two,
      pow_two]
    change c3hRotReal (c3hRotReal (vec3 (-Real.sqrt 3) (-1) 1)) = _
    rw [hrot1, hrot2]
  · rw [c3hPlacement_def, c3hTauReal_ofAdd, zmod2_val_one, pow_one, zmod3_val_two, pow_two]
    change c3hReflReal (c3hRotReal (c3hRotReal (vec3 (-Real.sqrt 3) (-1) 1))) = _
    rw [hrot1, hrot2]; ext i; fin_cases i <;> simp

/-- Bilinear dot-product functional $a \mapsto w_0 a_0 + w_1 a_1 + w_2 a_2$ on $\mathbb{C}^3$. -/
def dotFunctional (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (w 0 : ℂ) * a 0 + (w 1 : ℂ) * a 1 + (w 2 : ℂ) * a 2
      map_add' := fun a b ↦ by simp; ring
      map_smul' := fun c a ↦ by simp; ring }

@[simp, grind =]
theorem dotFunctional_apply (w : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℂ (Fin 3)) :
    dotFunctional w a = (w 0 : ℂ) * a 0 + (w 1 : ℂ) * a 1 + (w 2 : ℂ) * a 2 := by rfl

/-- Coordinatewise real part of a vector in `EuclideanSpace ℂ (Fin 3)`. -/
def vec3Re (a : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (a 0).re (a 1).re (a 2).re

/-- Coordinatewise imaginary part of a vector in `EuclideanSpace ℂ (Fin 3)`. -/
def vec3Im (a : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (a 0).im (a 1).im (a 2).im

@[simp, grind =]
theorem vec3Re_apply (a : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    vec3Re a i = (a i).re := by fin_cases i <;> rfl

@[simp, grind =]
theorem vec3Im_apply (a : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    vec3Im a i = (a i).im := by fin_cases i <;> rfl

end Papers.arxiv_2503_22457
