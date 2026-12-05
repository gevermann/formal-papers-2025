module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2507_21227.CosmologyEMT
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# 2D Lorentzian Moving Frames and FLRW Spacetime Geometry

Formalizes the shared 2D Lorentzian moving-frame infrastructure and the 2D FLRW spacetime slice
geometry from Appendix A of Simão Correia, José Natário, and Jorge Drumond Silva,
*"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`, using standard Lean axioms:

1. **2D Lorentzian moving-frame and diagonal metric infrastructure**: signature tuple
   `lorentzSign2 = ![-1, 1]`, coordinate projections `projE2`, diagonal Lorentzian bilinear forms
   `diagBilin2CLM`, frame linear independence, Koszul evaluation, Cartan exterior derivative
   reduction, and sectional curvature evaluation on pseudo-orthonormal 2-frames.
2. **2D FLRW spacetime slice**: global smooth Lorentzian metric `flrw2DMetric` (`-dt² + a(t)² dx²`),
   moving frame `E₀ = ∂_t`, `E₁ = a(t)⁻¹ ∂_x`, Levi-Civita connection, Cartan connection 1-forms
   `ω⁰₁ = ω¹₀ = ȧ dx`, curvature 2-form `dω⁰₁(E₀, E₁) = ä/a`, and the bridge identifying the
   sectional curvature of `flrw2DMetric` with `flrwCurvature a (x 0)`.

## Main declarations

- `Papers.«arxiv-2507.21227».lorentzSign2`, `projE2`, `diagBilin2CLM`, `linearIndependent_frame2`,
  `eq_of_forall_frame2_eq`, `coeff_frame2`, `sectionalCurvature_frame2`,
  `isLocalFrameOn_of_basis2`, `leviCivitaConnection_frame2_koszul`,
  `mextDeriv_connectionForm_one_zero_of_diag_zero`.
- `Papers.«arxiv-2507.21227».flrw2DMetric`, `flrw2DFrame`, `flrw2DBasis`,
  `isLocalFrameOn_flrw2DFrame`, `mlieBracket_flrw2DFrame`, `flrw2DConnFrame`,
  `leviCivitaConnection_flrw2DFrame`, `connectionForm_flrw2DFrame`,
  `sectionalCurvature_flrw2DMetric`, `mextDeriv_connectionForm_flrw2DFrame`,
  `sectionalCurvature_flrw2DMetric_eq_flrwCurvature`.

## Source correspondence

- `Expanding_rod.tex`, Section 1 (`\label{section1}`): lines 138–145 (`\eqref{FLRWmetric2D}`).
- `Expanding_rod.tex`, Appendix A (`\label{appendixA}`): lines 796–818 (`\eqref{Gausscurvature}`).

## Formalization notes

Appendix A line 798 omits the `-` sign on `(ω⁰)²` typographically, while lines 803–818 and
`\eqref{FLRWmetric2D}` compute with Lorentzian signature `ds² = -(ω⁰)² + (ω¹)²`; we formalize the
genuine Lorentzian metric.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Bundle CovariantDerivative Filter Function LinearMap.BilinForm Manifold
open Set TauCeti.Manifold Topology VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Shared 2D Lorentzian Moving-Frame and Metric Infrastructure -/

/-- Causal sign tuple `![-1, 1]` of 2D Lorentzian signature `(1, 1)` on `ℝ²`. -/
def lorentzSign2 : Fin 2 → ℝ := ![-1, 1]

theorem lorentzSign2_def : lorentzSign2 = ![-1, 1] := by rfl

@[simp] theorem lorentzSign2_zero : lorentzSign2 0 = -1 := by rfl

@[simp] theorem lorentzSign2_one : lorentzSign2 1 = 1 := by rfl

@[simp] theorem lorentzSign2_sq (i : Fin 2) : lorentzSign2 i ^ 2 = 1 := by
  fin_cases i <;> norm_num

theorem lorentzSign2_ne_zero (i : Fin 2) : lorentzSign2 i ≠ 0 := by
  fin_cases i <;> norm_num

/-- Continuous linear coordinate projection `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ` at index `i`. -/
def projE2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i

theorem projE2_def (i : Fin 2) : projE2 i = EuclideanSpace.proj i := by rfl

@[simp] theorem projE2_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : projE2 i x = x i := by rfl

/-- Diagonal 2D Lorentzian bilinear form `-u₀ v₀ + c u₁ v₁` on `EuclideanSpace ℝ (Fin 2)`. -/
def diagBilin2CLM (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  -(projE2 0).smulRight (projE2 0) + c • (projE2 1).smulRight (projE2 1)

theorem diagBilin2CLM_def (c : ℝ) :
    diagBilin2CLM c = -(projE2 0).smulRight (projE2 0) + c • (projE2 1).smulRight (projE2 1) := by
  rfl

@[simp] theorem diagBilin2CLM_apply (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    diagBilin2CLM c u v = -(u 0 * v 0) + c * (u 1 * v 1) := by
  simp only [diagBilin2CLM_def, _root_.add_apply, _root_.neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, projE2_apply, smul_eq_mul]

/-- Symmetry of the diagonal Lorentzian bilinear form `diagBilin2CLM c`. -/
theorem diagBilin2CLM_isSymm (c : ℝ) : (diagBilin2CLM c).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, diagBilin2CLM_apply]; ring⟩

/-- Nondegeneracy of `diagBilin2CLM c` whenever `c ≠ 0`. -/
theorem diagBilin2CLM_nondegenerate {c : ℝ} (hc : c ≠ 0) :
    (diagBilin2CLM c).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 2),
      (∀ v, (diagBilin2CLM c).toBilinForm u v = 0) → u = 0 := fun u hu ↦ by
    ext i; have hi := hu (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, diagBilin2CLM_apply] at hi
    fin_cases i <;> simpa [PiLp.single_apply, hc] using hi
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(diagBilin2CLM_isSymm c).eq]; exact hv u⟩

/-- Linear independence of any pseudo-orthonormal 2-frame `(F 0 x, F 1 x)` with respect to a
2D Lorentzian metric `g`. -/
theorem linearIndependent_frame2
    (g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)))
    (F : Fin 2 → Π x : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
    (hF : ∀ x i j, g x (F i x) (F j x) = if i = j then lorentzSign2 i else 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ F i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hj := congrArg (fun u ↦ g x u (F j x)) hc
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, hF, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero, _root_.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_right (lorentzSign2_ne_zero j)

/-- Extensionality of tangent vectors on `ℝ²` against a pointwise basis using a nondegenerate
metric `g`. -/
theorem eq_of_forall_frame2_eq
    (g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)))
    (B : (x : EuclideanSpace ℝ (Fin 2)) →
      Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x))
    {x : EuclideanSpace ℝ (Fin 2)} {u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (h : ∀ k : Fin 2, g x u (B x k) = g x v (B x k)) : u = v := by
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun w ↦ ?_
  rw [← (B x).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, map_sub, LinearMap.sub_apply,
    ContinuousLinearMap.toBilinForm_apply, h, sub_self, mul_zero, Finset.sum_const_zero]

/-- Frame coefficient evaluation `hs.coeff l x v` for a decomposed tangent vector
`v = c₀ • F 0 x + c₁ • F 1 x`. -/
theorem coeff_frame2
    {F : Fin 2 → Π x : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (hs : IsLocalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 F Set.univ)
    {x : EuclideanSpace ℝ (Fin 2)}
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x} {c₀ c₁ : ℝ}
    (hv : v = c₀ • F 0 x + c₁ • F 1 x) (l : Fin 2) :
    hs.coeff l x v = match l with | 0 => c₀ | 1 => c₁ := by
  have hcoef : hs.coeff l x v = ((hs.toBasisAt (Set.mem_univ x)).repr v) l :=
    hs.coeff_apply_of_mem (Set.mem_univ x) (fun _ ↦ v) l
  have hdual (k : Fin 2) : ((hs.toBasisAt (Set.mem_univ x)).repr (F k x)) l =
      if k = l then 1 else 0 := by
    rw [← hs.toBasisAt_coe (Set.mem_univ x) k, Module.Basis.repr_self_apply]
  rw [hcoef, hv]
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hdual]
  fin_cases l <;> simp

/-- Sectional curvature of a 2D Lorentzian pseudo-orthonormal frame `(F 0, F 1)` from
`R(F 0, F 1) F 1 = K • F 0`. -/
theorem sectionalCurvature_frame2
    (g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)))
    {F : Fin 2 → Π x : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (hF0 : CMDiff ∞ (T% (F 0))) (hF1 : CMDiff ∞ (T% (F 1)))
    (hframe : ∀ x i j, g x (F i x) (F j x) = if i = j then lorentzSign2 i else 0)
    (x : EuclideanSpace ℝ (Fin 2)) {K : ℝ}
    (hcurv : g.leviCivitaConnection.curvatureOperator (F 0) (F 1) (F 1) x = K • F 0 x) :
    g.sectionalCurvature g.leviCivitaConnection x (F 0 x) (F 1 x) = K := by
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_def,
    g.leviCivitaConnection.curvatureTensor_apply x hF0 hF1 hF1, hcurv]
  have hdisc : g.planeDisc x (F 0 x) (F 1 x) = -1 := by
    rw [ContMDiffNondegenerateMetric.planeDisc_def, hframe, hframe, hframe]; norm_num
  rw [hdisc, map_smul, smul_apply, smul_eq_mul, hframe]; simp

/-- Constructs a global smooth `IsLocalFrameOn` on `ℝ²` from pointwise bases and smoothness. -/
theorem isLocalFrameOn_of_basis2
    {F : Fin 2 → Π x : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (hli : ∀ x, LinearIndependent ℝ (fun i : Fin 2 ↦ F i x))
    (hB : ∀ x, Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x))
    (hBeq : ∀ x i, hB x i = F i x) (hcmd : ∀ i, CMDiff ∞ (T% (F i))) :
    IsLocalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 F Set.univ where
  linearIndependent {x} _ := hli x
  generating {x} _ := by
    rw [← (hB x).span_eq]
    exact Submodule.span_mono fun v ⟨i, hi⟩ ↦ ⟨i, by simp [hBeq, ← hi]⟩
  contMDiffOn i := ((hcmd i).of_le (by simp)).contMDiffOn

/-- Koszul evaluation of the Levi-Civita connection `∇_{F i} F j` on a pseudo-orthonormal
2-frame `(F 0, F 1)`. -/
theorem leviCivitaConnection_frame2_koszul
    (g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)))
    (F : Fin 2 → Π x : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
    (hF : ∀ i, CMDiff ∞ (T% (F i)))
    (hframe : ∀ x i j, g x (F i x) (F j x) = if i = j then lorentzSign2 i else 0)
    (B : (x : EuclideanSpace ℝ (Fin 2)) →
      Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x))
    (hB : ∀ x i, B x i = F i x)
    (C : Fin 2 → Fin 2 → Π x : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
    (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (hkos_eq : ∀ k : Fin 2,
      g x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (F i) (F j) x) (F k x) -
        g x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (F j) (F k) x) (F i x) +
        g x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (F k) (F i) x) (F j x) =
      2 * g x (C i j x) (F k x)) :
    g.leviCivitaConnection (F j) x (F i x) = C i j x := by
  refine eq_of_forall_frame2_eq g B fun k ↦ ?_
  have hkos := g.two_apply_leviCivitaConnection_eq_koszul (X := F i) (Y := F j) (Z := F k)
    ((hF i).mdifferentiableAt (x := x) (by simp))
    ((hF j).mdifferentiableAt (x := x) (by simp))
    ((hF k).mdifferentiableAt (x := x) (by simp))
  have hconst (p q : Fin 2) :
      (fun y ↦ g y (F p y) (F q y)) = fun _ ↦ if p = q then lorentzSign2 p else 0 :=
    funext fun y ↦ hframe y p q
  rw [ContMDiffNondegenerateMetric.koszul_apply, hconst j k, hconst k i, hconst i j,
    mlieBracket_swap_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (V := F i) (W := F k),
    map_neg, _root_.neg_apply] at hkos
  simp only [mvfderiv_const, _root_.zero_apply, add_zero, sub_zero, zero_add] at hkos
  have h2 : 2 * g x (g.leviCivitaConnection (F j) x (F i x)) (B x k) =
      2 * g x (C i j x) (B x k) := by
    rw [hB x k, hkos]; linarith [hkos_eq k]
  linarith

/-- Cartan's second structure equation for a 2-frame whose diagonal connection 1-forms vanish:
`dω¹₀(F 0, F 1) = ω⁰(R(F 0, F 1) F 1)`. -/
theorem mextDeriv_connectionForm_one_zero_of_diag_zero
    (g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)))
    {F : Fin 2 → Π x : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (hs : IsLocalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 F Set.univ)
    (x : EuclideanSpace ℝ (Fin 2))
    (hdiag0 : hs.connectionForm g.leviCivitaConnection 0 0 x ![F 0 x] = 0 ∧
      hs.connectionForm g.leviCivitaConnection 0 0 x ![F 1 x] = 0)
    (hdiag1 : hs.connectionForm g.leviCivitaConnection 1 1 x ![F 0 x] = 0 ∧
      hs.connectionForm g.leviCivitaConnection 1 1 x ![F 1 x] = 0) :
    TauCeti.mextDeriv (hs.connectionForm g.leviCivitaConnection 1 0) x ![F 0 x, F 1 x] =
      hs.coeff 0 x (g.leviCivitaConnection.curvatureOperator (F 0) (F 1) (F 1) x) := by
  let _ : ContMDiffCovariantDerivativeOn (EuclideanSpace ℝ (Fin 2)) 1
      g.leviCivitaConnection.toFun Set.univ :=
    (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
      (by simp)).contMDiff
  have hcart := hs.coeff_curvatureOperator_eq_mextDeriv_add_wedge g.leviCivitaConnection
    le_rfl isOpen_univ (Set.mem_univ x) ((hs.contMDiffOn 0).of_le one_le_two)
    ((hs.contMDiffOn 1).of_le one_le_two) 1 0
  have hwedge : ∑ m : Fin 2,
      ((hs.connectionForm g.leviCivitaConnection m 0).wedge
        (hs.connectionForm g.leviCivitaConnection 1 m)) x ![F 0 x, F 1 x] = 0 := by
    rw [Fin.sum_univ_two, TauCeti.RoughForm.wedge_apply_one_one,
      TauCeti.RoughForm.wedge_apply_one_one]
    change ((hs.connectionForm g.leviCivitaConnection 0 0 x ![F 0 x]) *
          (hs.connectionForm g.leviCivitaConnection 1 0 x ![F 1 x]) -
        (hs.connectionForm g.leviCivitaConnection 0 0 x ![F 1 x]) *
          (hs.connectionForm g.leviCivitaConnection 1 0 x ![F 0 x])) +
      ((hs.connectionForm g.leviCivitaConnection 1 0 x ![F 0 x]) *
          (hs.connectionForm g.leviCivitaConnection 1 1 x ![F 1 x]) -
        (hs.connectionForm g.leviCivitaConnection 1 0 x ![F 1 x]) *
          (hs.connectionForm g.leviCivitaConnection 1 1 x ![F 0 x])) = 0
    rw [hdiag0.1, hdiag0.2, hdiag1.1, hdiag1.2]; ring
  rw [hwedge, add_zero] at hcart; exact hcart.symm

/-! ### 2. Appendix A: 2D FLRW Metric, Cartan Connection Forms, and Gauss Curvature -/

private lemma contMDiff_flrw2DBilinCLM {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    let A : (x : EuclideanSpace ℝ (Fin 2)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ :=
      fun x ↦ diagBilin2CLM (a (x 0) ^ 2)
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        x (A x)) := by
  intro A
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (W := fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ) A).2 fun X hX ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (W := Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) ℝ) (fun y ↦ A y (X y))).2 fun Y hY ↦ ?_
  let X' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := X
  let Y' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Y
  have hXd : ContDiff ℝ ∞ X' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
  have hYd : ContDiff ℝ ∞ Y' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hY
  have hf : ContDiff ℝ ∞ (fun x ↦ A x (X x) (Y x)) := by
    have heq : (fun x ↦ A x (X x) (Y x)) = fun x ↦
        -(X' x 0 * Y' x 0) + a (x 0) ^ 2 * (X' x 1 * Y' x 1) :=
      funext fun x ↦ diagBilin2CLM_apply (a (x 0) ^ 2) (X' x) (Y' x)
    rw [heq]
    exact ((((projE2 0).contDiff.comp hXd).mul ((projE2 0).contDiff.comp hYd)).neg).add
      (((ha.comp (projE2 0).contDiff).pow 2).mul
        (((projE2 1).contDiff.comp hXd).mul ((projE2 1).contDiff.comp hYd)))
  intro x; rw [contMDiffAt_totalSpace_iff]; exact ⟨contMDiffAt_id, hf.contMDiff.contMDiffAt⟩

/-- Global smooth 2D FLRW metric `ds² = -dt² + a(t)² dx²` (`\eqref{FLRWmetric2D}`). -/
def flrw2DMetric (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) where
  toContMDiffSection := ⟨fun x ↦ diagBilin2CLM (a (x 0) ^ 2), contMDiff_flrw2DBilinCLM ha⟩
  symm x := diagBilin2CLM_isSymm (a (x 0) ^ 2)
  nondegenerate x := diagBilin2CLM_nondegenerate (pow_ne_zero 2 (hapos (x 0)).ne')

theorem flrw2DMetric_def (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (x u v : EuclideanSpace ℝ (Fin 2)) :
    flrw2DMetric a ha hapos x u v = -(u 0 * v 0) + a (x 0) ^ 2 * (u 1 * v 1) :=
  diagBilin2CLM_apply (a (x 0) ^ 2) u v

@[simp] theorem flrw2DMetric_apply (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (x u v : EuclideanSpace ℝ (Fin 2)) :
    flrw2DMetric a ha hapos x u v = -(u 0 * v 0) + a (x 0) ^ 2 * (u 1 * v 1) :=
  diagBilin2CLM_apply (a (x 0) ^ 2) u v

private def flrw2DFrameVec (a : ℝ → ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => EuclideanSpace.single (0 : Fin 2) 1
  | 1 => (a (x 0))⁻¹ • EuclideanSpace.single (1 : Fin 2) 1

/-- Pseudo-orthonormal moving frame `E₀ = ∂_t`, `E₁ = a(t)⁻¹ ∂_x` for `flrw2DMetric`. -/
def flrw2DFrame (a : ℝ → ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  flrw2DFrameVec a i x

theorem flrw2DFrame_def (a : ℝ → ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    flrw2DFrame a i x =
      match i with
      | 0 => (EuclideanSpace.single (0 : Fin 2) 1 : EuclideanSpace ℝ (Fin 2))
      | 1 => ((a (x 0))⁻¹ • EuclideanSpace.single (1 : Fin 2) 1 : EuclideanSpace ℝ (Fin 2)) := by
  fin_cases i <;> rfl

theorem contMDiff_flrw2DFrame {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (i : Fin 2) : CMDiff ∞ (T% (flrw2DFrame a i)) := by
  refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 ?_
  fin_cases i
  · exact contDiff_const
  · exact ((ha.comp (projE2 0).contDiff).inv fun x ↦ (hapos (projE2 0 x)).ne').smul contDiff_const

/-- Pseudo-orthonormality `g(E_i, E_j) = diag(-1, 1)` of `flrw2DFrame`. -/
theorem flrw2DMetric_frame (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    flrw2DMetric a ha hapos x (flrw2DFrame a i x) (flrw2DFrame a j x) =
      if i = j then lorentzSign2 i else 0 := by
  change diagBilin2CLM (a (x 0) ^ 2) (flrw2DFrameVec a i x) (flrw2DFrameVec a j x) = _
  rw [diagBilin2CLM_apply]
  fin_cases i <;> fin_cases j <;> simp [flrw2DFrameVec]
  field_simp [(hapos (x 0)).ne']

theorem linearIndependent_flrw2DFrame (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ flrw2DFrame a i x) :=
  linearIndependent_frame2 (flrw2DMetric a ha hapos) (flrw2DFrame a)
    (flrw2DMetric_frame a ha hapos) x

/-- Pointwise basis formed by `flrw2DFrame`. -/
def flrw2DBasis (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_flrw2DFrame a ha hapos x)
    (by simp [TauCeti.finrank_tangentSpace])

@[simp] theorem flrw2DBasis_apply (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    flrw2DBasis a ha hapos x i = flrw2DFrame a i x := by simp [flrw2DBasis]

/-- `flrw2DFrame` forms a smooth global frame (`IsLocalFrameOn ... 2 ... univ`) on `ℝ²`. -/
theorem isLocalFrameOn_flrw2DFrame {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t) :
    IsLocalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2
      (flrw2DFrame a) Set.univ :=
  isLocalFrameOn_of_basis2 (linearIndependent_flrw2DFrame a ha hapos)
    (flrw2DBasis a ha hapos) (flrw2DBasis_apply a ha hapos) (contMDiff_flrw2DFrame ha hapos)

private lemma flrw2D_vec_decomp {a : ℝ → ℝ} (hapos : ∀ t, 0 < a t)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    let v' := NormedSpace.fromTangentSpace x v
    v = v' 0 • flrw2DFrame a 0 x + (a (x 0) * v' 1) • flrw2DFrame a 1 x := by
  intro v'; apply (NormedSpace.fromTangentSpace x).injective; ext i
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change v' i = v' 0 * flrw2DFrameVec a 0 x i + a (x 0) * v' 1 * flrw2DFrameVec a 1 x i
  fin_cases i <;> simp [flrw2DFrameVec]; field_simp [(hapos (x 0)).ne']

private lemma coeff_isLocalFrameOn_flrw2DFrame {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hapos : ∀ t, 0 < a t) (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (l : Fin 2) :
    (isLocalFrameOn_flrw2DFrame ha hapos).coeff l x v =
      match l with
      | 0 => NormedSpace.fromTangentSpace x v 0
      | 1 => a (x 0) * NormedSpace.fromTangentSpace x v 1 :=
  coeff_frame2 (isLocalFrameOn_flrw2DFrame ha hapos) (flrw2D_vec_decomp hapos x v) l

private lemma fderiv_flrw2DFrameVec {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (j : Fin 2) (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (flrw2DFrameVec a j) x v =
      match j with
      | 0 => 0
      | 1 => (-(deriv a (x 0) / a (x 0)) * v 0) • flrw2DFrameVec a 1 x := by
  fin_cases j
  · change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x v = 0
    simp
  · let ginv : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (a (projE2 0 y))⁻¹
    have hinv : HasFDerivAt (fun y ↦ ginv y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) _ x :=
      (((hasDerivAt_inv (hapos (x 0)).ne').comp (x 0)
        ((ha.differentiable (by simp) (x 0)).hasDerivAt)).hasFDerivAt.comp x
        (projE2 0).hasFDerivAt).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    change fderiv ℝ (fun y ↦ ginv y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x v = _
    rw [hinv.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, projE2_apply, smul_eq_mul,
      flrw2DFrameVec, smul_smul]
    congr 1; field_simp [(hapos (x 0)).ne']

/-- Exact Lie bracket table `[E_i, E_j]` of `flrw2DFrame`. -/
@[simp] theorem mlieBracket_flrw2DFrame {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (flrw2DFrame a i) (flrw2DFrame a j) x =
      match i, j with
      | 0, 1 => (-(deriv a (x 0) / a (x 0))) • flrw2DFrame a 1 x
      | 1, 0 => (deriv a (x 0) / a (x 0)) • flrw2DFrame a 1 x
      | _, _ => 0 := by
  apply (NormedSpace.fromTangentSpace x).injective
  have heq : NormedSpace.fromTangentSpace x
      (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (flrw2DFrame a i) (flrw2DFrame a j) x) =
      fderiv ℝ (flrw2DFrameVec a j) x (flrw2DFrameVec a i x) -
        fderiv ℝ (flrw2DFrameVec a i) x (flrw2DFrameVec a j x) := by
    rw [NormedSpace.fromTangentSpace_apply, mlieBracket_eq_lieBracket]; rfl
  rw [heq, fderiv_flrw2DFrameVec ha hapos, fderiv_flrw2DFrameVec ha hapos]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [map_zero, sub_self]
  · rw [map_smul, NormedSpace.fromTangentSpace_apply, flrw2DFrame_def]
    simp [flrw2DFrameVec]
  · rw [map_smul, NormedSpace.fromTangentSpace_apply, flrw2DFrame_def]
    simp [flrw2DFrameVec]
  · simp only [map_zero, sub_self]

/-- Closed-form Levi-Civita covariant derivative table `∇_{E_i} E_j` of `flrw2DMetric`. -/
def flrw2DConnFrame (a : ℝ → ℝ) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  match i, j with
  | 1, 0 => (deriv a (x 0) / a (x 0)) • flrw2DFrame a 1 x
  | 1, 1 => (deriv a (x 0) / a (x 0)) • flrw2DFrame a 0 x
  | _, _ => 0

theorem flrw2DConnFrame_def (a : ℝ → ℝ) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    flrw2DConnFrame a i j x =
      match i, j with
      | 1, 0 => (deriv a (x 0) / a (x 0)) • flrw2DFrame a 1 x
      | 1, 1 => (deriv a (x 0) / a (x 0)) • flrw2DFrame a 0 x
      | _, _ => 0 := by rfl

/-- Exact evaluation of `(flrw2DMetric a ha hapos).leviCivitaConnection` on `flrw2DFrame`. -/
@[simp] theorem leviCivitaConnection_flrw2DFrame {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hapos : ∀ t, 0 < a t) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (flrw2DMetric a ha hapos).leviCivitaConnection (flrw2DFrame a j) x (flrw2DFrame a i x) =
      flrw2DConnFrame a i j x := by
  refine leviCivitaConnection_frame2_koszul (flrw2DMetric a ha hapos) (flrw2DFrame a)
    (contMDiff_flrw2DFrame ha hapos) (flrw2DMetric_frame a ha hapos) (flrw2DBasis a ha hapos)
    (flrw2DBasis_apply a ha hapos) (flrw2DConnFrame a) i j x fun k ↦ ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [mlieBracket_flrw2DFrame ha hapos, flrw2DConnFrame_def, flrw2DMetric_frame] <;> ring

/-- **Cartan connection 1-forms of 2D FLRW** (Appendix A, line 809):
`ω⁰₀ = 0`, `ω¹₁ = 0`, `ω⁰₁ = ω¹₀ = ȧ dx`. -/
theorem connectionForm_flrw2DFrame {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hapos : ∀ t, 0 < a t)
    (j l : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    (isLocalFrameOn_flrw2DFrame ha hapos).connectionForm
        (flrw2DMetric a ha hapos).leviCivitaConnection j l x ![v] =
      if j = l then 0 else deriv a (x 0) * NormedSpace.fromTangentSpace x v 1 := by
  rw [IsLocalFrameOn.connectionForm_apply, Matrix.cons_val_zero]
  conv_lhs => arg 2; arg 2; rw [flrw2D_vec_decomp hapos x v]
  simp only [map_add, map_smul, leviCivitaConnection_flrw2DFrame ha hapos, flrw2DConnFrame_def,
    coeff_isLocalFrameOn_flrw2DFrame ha hapos]
  have hc (m n : Fin 2) :
      NormedSpace.fromTangentSpace x (flrw2DFrame a m x) n =
        if m = n then (if m = 0 then 1 else (a (x 0))⁻¹) else 0 := by
    change flrw2DFrameVec a m x n = _; fin_cases m <;> fin_cases n <;> simp [flrw2DFrameVec]
  fin_cases j <;> fin_cases l
  · simp [hc]
  · simp [hc, mul_assoc]; field_simp [(hapos (x 0)).ne']
  · simp [hc, mul_assoc]; field_simp [(hapos (x 0)).ne']
  · simp [hc]

private lemma flrw2D_curvatureOperator_zero_one_one {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hapos : ∀ t, 0 < a t) (x : EuclideanSpace ℝ (Fin 2)) :
    (flrw2DMetric a ha hapos).leviCivitaConnection.curvatureOperator
        (flrw2DFrame a 0) (flrw2DFrame a 1) (flrw2DFrame a 1) x =
      (deriv (deriv a) (x 0) / a (x 0)) • flrw2DFrame a 0 x := by
  let g := flrw2DMetric a ha hapos; let cov := g.leviCivitaConnection
  have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ cov (flrw2DFrame a 1) y (flrw2DFrame a 1 y)) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ deriv a (y 0) / a (y 0)) • flrw2DFrame a 0 :=
    funext fun y ↦ by rw [leviCivitaConnection_flrw2DFrame ha hapos 1 1 y]; rfl
  have h2 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      cov (flrw2DFrame a 1) y (flrw2DFrame a 0 y)) = 0 :=
    funext fun y ↦ by rw [leviCivitaConnection_flrw2DFrame ha hapos 0 1 y]; rfl
  have hq_md : MDiffAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ deriv a (y 0) / a (y 0)) x :=
    (((((contDiff_infty_iff_deriv.mp ha).2.div ha fun t ↦ (hapos t).ne').comp
      (projE2 0).contDiff).contMDiff x)).mdifferentiableAt (by simp)
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz
    ((contMDiff_flrw2DFrame ha hapos 0).mdifferentiableAt (by simp)) hq_md (Set.mem_univ x)
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ deriv a (y 0) / a (y 0)) x (flrw2DFrame a 0 x) =
      (deriv (deriv a) (x 0) * a (x 0) - deriv a (x 0) ^ 2) / a (x 0) ^ 2 := by
    have hq := ((((contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp)
        (x 0)).hasDerivAt.div ((ha.differentiable (by simp) (x 0)).hasDerivAt)
        (hapos (x 0)).ne').hasFDerivAt.comp x (projE2 0).hasFDerivAt)
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ ((deriv a / a) ∘ projE2 0) x (flrw2DFrameVec a 0 x) = _
    rw [hq.fderiv]; simp [projE2_apply, flrw2DFrameVec, mul_comm]; ring
  rw [curvatureOperator_apply, h1, h2, cov.zero, Pi.zero_apply, _root_.zero_apply, sub_zero,
    hleib, _root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    leviCivitaConnection_flrw2DFrame ha hapos 0 0 x]
  change (deriv a (x 0) / a (x 0)) • flrw2DConnFrame a 0 0 x + _ - _ = _
  rw [show flrw2DConnFrame a 0 0 x = 0 from rfl, smul_zero, zero_add, hmv,
    mlieBracket_flrw2DFrame ha hapos 0 1 x]
  change _ - cov (flrw2DFrame a 1) x ((-(deriv a (x 0) / a (x 0))) • flrw2DFrame a 1 x) = _
  rw [map_smul, leviCivitaConnection_flrw2DFrame ha hapos 1 1 x, flrw2DConnFrame_def]
  change _ - (-(deriv a (x 0) / a (x 0))) • ((deriv a (x 0) / a (x 0)) • flrw2DFrame a 0 x) = _
  rw [smul_smul, ← sub_smul]; congr 1; field_simp [(hapos (x 0)).ne']; ring

/-- **Gauss / sectional curvature of 2D FLRW** (`\eqref{Gausscurvature}`, line 817):
`K = ä / a`. -/
@[simp] theorem sectionalCurvature_flrw2DMetric {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hapos : ∀ t, 0 < a t) (x : EuclideanSpace ℝ (Fin 2)) :
    (flrw2DMetric a ha hapos).sectionalCurvature
        (flrw2DMetric a ha hapos).leviCivitaConnection x
        (flrw2DFrame a 0 x) (flrw2DFrame a 1 x) =
      deriv (deriv a) (x 0) / a (x 0) :=
  sectionalCurvature_frame2 (flrw2DMetric a ha hapos) (contMDiff_flrw2DFrame ha hapos 0)
    (contMDiff_flrw2DFrame ha hapos 1) (flrw2DMetric_frame a ha hapos) x
    (flrw2D_curvatureOperator_zero_one_one ha hapos x)

/-- **Bridge (Section 1 to Appendix A)**: the sectional curvature of `flrw2DMetric a ha hapos`
on the pseudo-orthonormal frame `(E₀, E₁)` equals `flrwCurvature a (x 0)`. -/
theorem sectionalCurvature_flrw2DMetric_eq_flrwCurvature {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hapos : ∀ t, 0 < a t) (x : EuclideanSpace ℝ (Fin 2)) :
    (flrw2DMetric a ha hapos).sectionalCurvature
        (flrw2DMetric a ha hapos).leviCivitaConnection x
        (flrw2DFrame a 0 x) (flrw2DFrame a 1 x) =
      flrwCurvature a (x 0) := by
  rw [sectionalCurvature_flrw2DMetric, flrwCurvature_apply]

/-- Sectional curvature of `flrw2DMetric` on any nondegenerate 2-plane at `x` equals
`flrwCurvature a (x 0)`. -/
theorem sectionalCurvature_flrw2DMetric_of_isNonDegeneratePlane {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hapos : ∀ t, 0 < a t) (x : EuclideanSpace ℝ (Fin 2))
    {u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (hnd : (flrw2DMetric a ha hapos).IsNonDegeneratePlane x u v) :
    (flrw2DMetric a ha hapos).sectionalCurvature
        (flrw2DMetric a ha hapos).leviCivitaConnection x u v =
      flrwCurvature a (x 0) := by
  let g := flrw2DMetric a ha hapos
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  let B := flrw2DBasis a ha hapos x
  let u₀ := B.repr u 0; let u₁ := B.repr u 1
  let v₀ := B.repr v 0; let v₁ := B.repr v 1
  have hu : u = u₀ • flrw2DFrame a 0 x + u₁ • flrw2DFrame a 1 x := by
    conv_lhs => rw [← B.sum_repr u, Fin.sum_univ_two]; simp [B]
  have hv : v = v₀ • flrw2DFrame a 0 x + v₁ • flrw2DFrame a 1 x := by
    conv_lhs => rw [← B.sum_repr v, Fin.sum_univ_two]; simp [B]
  have hdet : u₀ * v₁ - u₁ * v₀ ≠ 0 := by
    intro h0
    have hdisc : g.planeDisc x u v = 0 := by
      rw [hu, hv, g.planeDisc_linear_comb, h0, zero_pow two_ne_zero, zero_mul]
    exact (g.isNonDegeneratePlane_iff x u v).mp hnd hdisc
  have hsc : g.sectionalCurvature g.leviCivitaConnection x u v =
      g.sectionalCurvature g.leviCivitaConnection x (flrw2DFrame a 0 x) (flrw2DFrame a 1 x) := by
    rw [hu, hv]
    rcases eq_or_ne u₀ 0 with hu0 | hu0
    · have hu1 : u₁ ≠ 0 := fun h ↦ hdet (by simp [hu0, h])
      have hv0 : v₀ ≠ 0 := fun h ↦ hdet (by simp [hu0, h])
      rw [hu0, zero_smul, zero_add, g.sectionalCurvature_smul_left _ x hu1,
        hmc.sectionalCurvature_comm, hmc.sectionalCurvature_add_smul_left,
        g.sectionalCurvature_smul_left _ x hv0, hmc.sectionalCurvature_comm]
    · have hred : v₀ • flrw2DFrame a 0 x + v₁ • flrw2DFrame a 1 x =
          ((v₁ - v₀ * u₁ / u₀) • flrw2DFrame a 1 x) +
            (v₀ / u₀) • (u₀ • flrw2DFrame a 0 x + u₁ • flrw2DFrame a 1 x) := by
        rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hu0,
          show (v₀ / u₀ * u₁) • flrw2DFrame a 1 x = (v₀ * u₁ / u₀) • flrw2DFrame a 1 x by
            ring_nf]
        module
      have hc : v₁ - v₀ * u₁ / u₀ ≠ 0 := by
        intro h; apply hdet
        calc u₀ * v₁ - u₁ * v₀ = u₀ * (v₁ - v₀ * u₁ / u₀) := by field_simp [hu0]
          _ = 0 := by rw [h, mul_zero]
      rw [hred, hmc.sectionalCurvature_add_smul_right,
        hmc.sectionalCurvature_smul_right x hc, hmc.sectionalCurvature_comm,
        hmc.sectionalCurvature_add_smul_right, hmc.sectionalCurvature_comm,
        g.sectionalCurvature_smul_left _ x hu0]
  rw [hsc, sectionalCurvature_flrw2DMetric_eq_flrwCurvature]

/-- **Cartan's second structure equation for 2D FLRW** (line 813): `dω⁰₁(E₀, E₁) = ä / a`. -/
theorem mextDeriv_connectionForm_flrw2DFrame {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hapos : ∀ t, 0 < a t) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.mextDeriv
        ((isLocalFrameOn_flrw2DFrame ha hapos).connectionForm
          (flrw2DMetric a ha hapos).leviCivitaConnection 1 0)
        x ![flrw2DFrame a 0 x, flrw2DFrame a 1 x] =
      deriv (deriv a) (x 0) / a (x 0) := by
  rw [mextDeriv_connectionForm_one_zero_of_diag_zero (flrw2DMetric a ha hapos)
    (isLocalFrameOn_flrw2DFrame ha hapos) x
    ⟨by rw [connectionForm_flrw2DFrame]; rfl, by rw [connectionForm_flrw2DFrame]; rfl⟩
    ⟨by rw [connectionForm_flrw2DFrame]; rfl, by rw [connectionForm_flrw2DFrame]; rfl⟩,
    flrw2D_curvatureOperator_zero_one_one ha hapos x, map_smul, smul_eq_mul,
    coeff_isLocalFrameOn_flrw2DFrame ha hapos]
  have hc0 : NormedSpace.fromTangentSpace x (flrw2DFrame a 0 x) 0 = 1 := by
    change flrw2DFrameVec a 0 x 0 = 1; simp [flrw2DFrameVec]
  rw [hc0, mul_one]

end Papers.arxiv_2507_21227
