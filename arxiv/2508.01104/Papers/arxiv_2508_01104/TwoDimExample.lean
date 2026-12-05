module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Braun and Filipe Fernandes,
   "Bifurcations of polynomial functions with diffeomorphic fibers", arXiv:2508.01104
   (2025-08-01), https://arxiv.org/abs/2508.01104. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Geometry.Manifold.Submersion
public import Papers.arxiv_2508_01104.AdmissiblePolynomial
public import Papers.arxiv_2508_01104.Fibration
public import Papers.arxiv_2508_01104.PuncturedDiff

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Two-Dimensional Polynomial Submersion with Disconnected Diffeomorphic Fibers

Formalization of Braun and Fernandes (`arXiv:2508.01104`): a polynomial
submersion $h : \mathbb{R}^2 \to \mathbb{R}$ having $0 \in B(h)$ as a bifurcation value while all
nearby fibers $h^{-1}(c)$ ($c \in (-\varepsilon, \varepsilon)$) are mutually smoothly diffeomorphic
(each diffeomorphic to $\mathbb{R} \setminus \{1, 2, 3\}$ with $4$ connected components).

## Main declarations

- `Papers.arxiv_2508_01104.gamma2`, `Papers.arxiv_2508_01104.U2`: the $x$-axis
  $\Gamma = \{(x, 0) \mid x \in \mathbb{R}\}$ and its open complement
  $U_2 = \mathbb{R}^2 \setminus \Gamma$.
- `Papers.arxiv_2508_01104.tildeH`, `Papers.arxiv_2508_01104.isRegularValue_tildeH`,
  `Papers.arxiv_2508_01104.isSubmersion_tildeH`,
  `Papers.arxiv_2508_01104.diffeomorphTildeHFiber`: the planar submersion
  $\tilde{h}(x,y) = y - p(x)$ and diffeomorphism of its fibers with $\mathbb{R}$.
- `Papers.arxiv_2508_01104.g2`, `Papers.arxiv_2508_01104.J2`,
  `Papers.arxiv_2508_01104.h2`, `Papers.arxiv_2508_01104.h2MvPoly`: the restriction
  $g_2 = \tilde{h}|_{U_2}$, self-diffeomorphism $J(x,y) = (x y^2, y)$ of $U_2$, polynomial
  $h(x,y) = \tilde{h}(x y^2, y)$, and explicit `MvPolynomial (Fin 2) ℝ` witness `h2MvPoly p`.
- `Papers.arxiv_2508_01104.isRegularValue_h2`, `Papers.arxiv_2508_01104.isSubmersion_h2`,
  `Papers.arxiv_2508_01104.fderiv_h2_on_gamma2_apply_e1`: everywhere-submersion property of
  `h2 p`.
- `Papers.arxiv_2508_01104.h2_preimage_singleton_eq`,
  `Papers.arxiv_2508_01104.h2_preimage_Ioo_subset_U2`,
  `Papers.arxiv_2508_01104.h2_preimage_Ioo_eq`,
  `Papers.arxiv_2508_01104.fibers_h2_over_Ioo`: preimage decompositions via $J^{-1}$,
  $4$-component disconnected fibers over $(-\varepsilon, \varepsilon)$, and mutual smooth
  diffeomorphism of nearby fibers.
- `Papers.arxiv_2508_01104.zero_mem_bifurcationSet_g2`,
  `Papers.arxiv_2508_01104.zero_mem_bifurcationSet_h2`,
  `Papers.arxiv_2508_01104.h2_vanishing_and_splitting`,
  `Papers.arxiv_2508_01104.twoDim_bifurcation_counterexample_of_admissible`,
  `Papers.arxiv_2508_01104.twoDim_bifurcation_counterexample_concretePoly`,
  `Papers.arxiv_2508_01104.exists_polynomial_submersion_R2_disconnected_fibers`:
  bifurcation at $0$ via the splitting/vanishing obstruction and concrete instantiation on
  `concretePoly`.

## Source correspondence

- `Example_Arxiv.tex` (`arXiv:2508.01104`):
  - Line 76 and `\label{456}` (lines 165–190): `tildeH`, `isSubmersion_tildeH`, `gamma2`, `U2`,
    `J2`, `h2`, `h2MvPoly`, `isRegularValue_h2`, `isSubmersion_h2`, `h2_preimage_singleton_eq`,
    `h2_preimage_Ioo_subset_U2`, `h2_preimage_Ioo_eq`, `fibers_h2_over_Ioo`,
    `zero_mem_bifurcationSet_h2`, `h2_vanishing_and_splitting`,
    `twoDim_bifurcation_counterexample_of_admissible`,
    `twoDim_bifurcation_counterexample_concretePoly`,
    `exists_polynomial_submersion_R2_disconnected_fibers`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_01104

open Filter Function Polynomial Set TopologicalSpace Topology
open scoped ContDiff Manifold unitInterval

/-! ### 1. Planar Submanifolds, `tildeH`, Diffeomorphism `J2`, and Polynomial `h2` -/

private def coordProj2' (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i

private lemma coordProj2'_apply (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    coordProj2' i w = w i := rfl

private lemma contDiff_coordProj2' (i : Fin 2) :
    ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) :=
  (coordProj2' i).contDiff

private lemma contDiff_eval_poly2 (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma contDiff_toLp2' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g0 g1 : F → ℝ} (h0 : ContDiff ℝ ∞ g0) (h1 : ContDiff ℝ ∞ g1) :
    ContDiff ℝ ∞ (fun x : F ↦ WithLp.toLp 2 ![g0 x, g1 x]) := by
  change ContDiff ℝ ∞ (fun x : F ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![g0 x, g1 x])
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact h0
  · exact h1

/-- The `x`-axis `{(x, 0) | x ∈ ℝ}` in `ℝ^2`. -/
def gamma2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0}

/-- Explicit set-comprehension unfolding of `gamma2`. -/
theorem gamma2_def : gamma2 = {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} := by
  rw [gamma2]

/-- Membership characterization for `gamma2`. -/
@[simp, grind =]
theorem mem_gamma2_iff {w : EuclideanSpace ℝ (Fin 2)} : w ∈ gamma2 ↔ w 1 = 0 := by
  rw [gamma2_def]
  rfl

/-- The `x`-axis `gamma2` is closed in `ℝ^2`. -/
theorem isClosed_gamma2 : IsClosed gamma2 :=
  isClosed_eq (coordProj2' 1).continuous continuous_const

/-- The open complement `U2 = ℝ^2 \ gamma2`. -/
def U2 : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨gamma2ᶜ, isClosed_gamma2.isOpen_compl⟩

/-- Explicit constructor unfolding of `U2`. -/
theorem U2_def : U2 = ⟨gamma2ᶜ, isClosed_gamma2.isOpen_compl⟩ := by
  rw [U2]

/-- The underlying set of `U2` is `gamma2ᶜ`. -/
@[simp]
theorem coe_U2 : (U2 : Set (EuclideanSpace ℝ (Fin 2))) = gamma2ᶜ := by
  rw [U2_def]
  rfl

/-- A point belongs to `U2` iff its second coordinate is nonzero. -/
@[simp, grind =]
theorem mem_U2_iff {w : EuclideanSpace ℝ (Fin 2)} : w ∈ U2 ↔ w 1 ≠ 0 := by
  change w ∉ gamma2 ↔ w 1 ≠ 0
  rw [mem_gamma2_iff]

/-- Auxiliary planar function `tildeH p (x, y) = y - p(x)`. -/
def tildeH (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  w 1 - p.eval (w 0)

/-- Definitional unfolding of `tildeH`. -/
theorem tildeH_def (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    tildeH p w = w 1 - p.eval (w 0) := by
  rw [tildeH]

/-- Evaluation formula for `tildeH`. -/
@[simp, grind =]
theorem tildeH_apply (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    tildeH p w = w 1 - p.eval (w 0) := by
  rw [tildeH_def]

/-- `tildeH p` is `C^∞` on `ℝ^2`. -/
theorem contDiff_tildeH (p : Polynomial ℝ) : ContDiff ℝ ∞ (tildeH p) :=
  (contDiff_coordProj2' 1).sub ((contDiff_eval_poly2 p).comp (contDiff_coordProj2' 0))

/-- `tildeH p` is `C^∞` as a manifold map `ℝ^2 → ℝ`. -/
theorem contMDiff_tildeH (p : Polynomial ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (tildeH p) :=
  (contDiff_tildeH p).contMDiff

private lemma hasFDerivAt_tildeH (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (tildeH p) (coordProj2' 1 - p.derivative.eval (w 0) • coordProj2' 0) w := by
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p.eval (z 0))
      (p.derivative.eval (w 0) • coordProj2' 0) w := by
    have hcomp := (p.hasDerivAt (w 0)).hasFDerivAt.comp w (coordProj2' 0).hasFDerivAt
    exact hcomp.congr_fderiv (by ext v; simp [coordProj2', smul_eq_mul, mul_comm])
  exact (coordProj2' 1).hasFDerivAt.sub hp

/-- Every point of `ℝ^2` is a regular point of `tildeH p`. -/
theorem isRegularPoint_tildeH (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) (tildeH p) w := by
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_tildeH p w).fderiv]
  intro c
  refine ⟨WithLp.toLp 2 ![0, c], ?_⟩
  simp [coordProj2']

/-- Every real number is a regular value of `tildeH p`. -/
theorem isRegularValue_tildeH (p : Polynomial ℝ) (c : ℝ) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) (tildeH p) c :=
  TauCeti.isRegularValue_iff.mpr fun w _ ↦ isRegularPoint_tildeH p w

/-- `tildeH p : ℝ^2 → ℝ` is a smooth manifold submersion (`Manifold.IsSubmersion`). -/
theorem isSubmersion_tildeH (p : Polynomial ℝ) :
    Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (tildeH p) :=
  (TauCeti.submersion_iff_split_mfderiv (contMDiff_tildeH p) (by simp)).mpr fun w ↦
    TauCeti.isDiffSubmersionAt_iff_isRegularPoint.mpr (isRegularPoint_tildeH p w)

/-- Every level `{w : ℝ^2 // tildeH p w = c}` is `C^∞` diffeomorphic to `ℝ`. -/
def diffeomorphTildeHFiber (p : Polynomial ℝ) (c : ℝ) :
    let _ := TauCeti.regularLevelChartedSpace (n := 1)
      (fun x _ ↦ ((contMDiff_tildeH p) x).of_le (by simp))
      (isRegularValue_tildeH p c) (by simp)
    ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, Fin 1 → ℝ)⟯ {w : EuclideanSpace ℝ (Fin 2) // tildeH p w = c} :=
  regularLevelDiffeomorphOfMaps (contMDiff_tildeH p) (isRegularValue_tildeH p c)
    (by simp)
    (fun x : ℝ ↦ WithLp.toLp 2 ![x, p.eval x + c])
    (by exact (contDiff_toLp2' contDiff_id ((contDiff_eval_poly2 p).add contDiff_const)).contMDiff)
    (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
    (by exact (contDiff_coordProj2' 0).contMDiff)
    (fun x ↦ by simp [tildeH])
    (fun x ↦ by simp)
    (fun w hw ↦ by
      have hy : w 1 = p.eval (w 0) + c := sub_eq_iff_eq_add'.mp hw
      ext i
      fin_cases i <;> simp [hy])

/-- Restriction `g2 p` of `tildeH p` to `U2 = ℝ^2 \ gamma2`. -/
def g2 (p : Polynomial ℝ) (w : U2) : ℝ :=
  tildeH p w.1

/-- Definitional unfolding of `g2`. -/
theorem g2_def (p : Polynomial ℝ) (w : U2) : g2 p w = tildeH p w.1 := by
  rw [g2]

/-- Evaluation formula for `g2`. -/
@[simp, grind =]
theorem g2_apply (p : Polynomial ℝ) (w : U2) : g2 p w = w.1 1 - p.eval (w.1 0) := by
  rw [g2_def, tildeH_apply]

/-- `g2 p` is `C^∞` on `U2`. -/
theorem contMDiff_g2 (p : Polynomial ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (g2 p) :=
  (contMDiff_tildeH p).comp contMDiff_subtype_val

/-- Every real number is a regular value of `g2 p`. -/
theorem isRegularValue_g2 (p : Polynomial ℝ) (c : ℝ) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) (g2 p) c :=
  (isRegularValue_tildeH p c).restrict U2

/-- The self-diffeomorphism `J2 : U2 ≃ₘ^∞ U2` given by `(x, y) ↦ (x * y^2, y)`. -/
def J2 :
    U2 ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ U2 where
  toFun w := ⟨WithLp.toLp 2 ![w.1 0 * w.1 1 ^ 2, w.1 1], by
    simpa [mem_U2_iff] using mem_U2_iff.mp w.2⟩
  invFun w := ⟨WithLp.toLp 2 ![w.1 0 / w.1 1 ^ 2, w.1 1], by
    simpa [mem_U2_iff] using mem_U2_iff.mp w.2⟩
  left_inv w := by
    apply Subtype.ext
    have hne : w.1 1 ^ 2 ≠ 0 := pow_ne_zero 2 (mem_U2_iff.mp w.2)
    ext i
    fin_cases i <;> simp [mul_div_cancel_right₀ _ hne]
  right_inv w := by
    apply Subtype.ext
    have hne : w.1 1 ^ 2 ≠ 0 := pow_ne_zero 2 (mem_U2_iff.mp w.2)
    ext i
    fin_cases i <;> simp [div_mul_cancel₀ _ hne]
  contMDiff_toFun := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff U2 _).mp ?_
    have hpoly : ContDiff ℝ ∞
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![w 0 * w 1 ^ 2, w 1]) :=
      contDiff_toLp2'
        ((contDiff_coordProj2' 0).mul ((contDiff_coordProj2' 1).pow 2))
        (contDiff_coordProj2' 1)
    exact hpoly.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff U2 _).mp (fun w ↦ ?_)
    have hne : w.1 1 ^ 2 ≠ 0 := pow_ne_zero 2 (mem_U2_iff.mp w.2)
    have hdiv : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![z 0 / z 1 ^ 2, z 1]) w.1 := by
      have h0 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / z 1 ^ 2) w.1 :=
        (contDiff_coordProj2' 0).contDiffAt.div ((contDiff_coordProj2' 1).pow 2).contDiffAt hne
      change ContDiffAt ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z 0 / z 1 ^ 2, z 1]) w.1
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w.1
        (contDiffAt_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact h0
      · exact (contDiff_coordProj2' 1).contDiffAt
    exact hdiv.contMDiffAt.comp w (contMDiff_subtype_val w)

/-- Explicit evaluation of `J2` in ambient `ℝ^2` coordinates. -/
@[simp]
theorem coe_J2_apply (w : U2) :
    (J2 w : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![w.1 0 * w.1 1 ^ 2, w.1 1] := by
  rw [J2]
  rfl

/-- Explicit evaluation of `J2.symm` in ambient `ℝ^2` coordinates. -/
@[simp]
theorem coe_J2_symm_apply (w : U2) :
    (J2.symm w : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![w.1 0 / w.1 1 ^ 2, w.1 1] := by
  rw [J2]
  rfl

/-- The planar polynomial `h2 p (x, y) = y - p(x * y^2)` on `ℝ^2`. -/
def h2 (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  tildeH p (WithLp.toLp 2 ![w 0 * w 1 ^ 2, w 1])

/-- Definitional unfolding of `h2`. -/
theorem h2_def (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    h2 p w = tildeH p (WithLp.toLp 2 ![w 0 * w 1 ^ 2, w 1]) := by
  rw [h2]

/-- Explicit coordinate formula for `h2`. -/
@[simp, grind =]
theorem h2_apply (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    h2 p w = w 1 - p.eval (w 0 * w 1 ^ 2) := by
  rw [h2_def, tildeH_apply]
  rfl

/-- On `U2`, `h2 p` equals `g2 p ∘ J2`. -/
theorem h2_eq_g2_J2 (p : Polynomial ℝ) (w : U2) : h2 p w.1 = g2 p (J2 w) := by
  rw [h2_def, g2_def, coe_J2_apply]

/-- On `gamma2`, `h2 p` takes the constant value `-p.eval 0`. -/
theorem h2_mem_gamma2 (p : Polynomial ℝ) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ gamma2) :
    h2 p w = -p.eval 0 := by
  rw [mem_gamma2_iff] at hw
  simp [h2_apply, hw]

/-- Multivariate polynomial element in `MvPolynomial (Fin 2) ℝ` representing `h2 p`. -/
def h2MvPoly (p : Polynomial ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 - Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) p

/-- Definitional unfolding of `h2MvPoly`. -/
theorem h2MvPoly_def (p : Polynomial ℝ) :
    h2MvPoly p =
      MvPolynomial.X 1 -
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) p := by
  rw [h2MvPoly]

/-- Evaluating `h2MvPoly p` at `w : ℝ^2` yields `h2 p w`. -/
@[simp]
theorem eval_h2MvPoly (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (fun i ↦ w i) (h2MvPoly p) = h2 p w := by
  rw [h2MvPoly_def, h2_apply, map_sub, MvPolynomial.eval_X,
    Polynomial.hom_eval₂ _ MvPolynomial.C (MvPolynomial.eval fun i ↦ w i)]
  have hcomp : (MvPolynomial.eval fun i ↦ w i).comp MvPolynomial.C = RingHom.id ℝ := by
    ext a
    simp
  rw [hcomp, Polynomial.eval₂_id]
  simp only [map_mul, map_pow, MvPolynomial.eval_X]

/-! ### 2. `h2 p` is a Submersion Everywhere on `ℝ^2` -/

/-- `h2 p` is `C^∞` on `ℝ^2`. -/
theorem contDiff_h2 (p : Polynomial ℝ) : ContDiff ℝ ∞ (h2 p) :=
  (contDiff_tildeH p).comp (contDiff_toLp2'
    ((contDiff_coordProj2' 0).mul ((contDiff_coordProj2' 1).pow 2))
    (contDiff_coordProj2' 1))

/-- `h2 p` is `C^∞` as a manifold map `ℝ^2 → ℝ`. -/
theorem contMDiff_h2 (p : Polynomial ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (h2 p) :=
  (contDiff_h2 p).contMDiff

private lemma hasFDerivAt_h2 (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (h2 p)
      (coordProj2' 1 -
        p.derivative.eval (w 0 * w 1 ^ 2) •
          ((w 1 ^ 2) • coordProj2' 0 + (2 * w 0 * w 1) • coordProj2' 1)) w := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2)
      ((2 * w 1) • coordProj2' 1) w :=
    ((coordProj2' 1).hasFDerivAt (x := w)).pow 2 |>.congr_fderiv (by
      ext v
      simp only [smul_apply, smul_eq_mul, coordProj2'_apply]
      ring)
  have harg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1 ^ 2)
      ((w 1 ^ 2) • coordProj2' 0 + (2 * w 0 * w 1) • coordProj2' 1) w := by
    have hm := (coordProj2' 0).hasFDerivAt.mul hsq
    exact hm.congr_fderiv (by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, coordProj2'_apply]
      ring)
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p.eval (z 0 * z 1 ^ 2))
      (p.derivative.eval (w 0 * w 1 ^ 2) •
        ((w 1 ^ 2) • coordProj2' 0 + (2 * w 0 * w 1) • coordProj2' 1)) w := by
    have hcomp := (p.hasDerivAt (w 0 * w 1 ^ 2)).hasFDerivAt.comp w harg
    exact hcomp.congr_fderiv (by
      ext v
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring)
  exact (coordProj2' 1).hasFDerivAt.sub hp

/-- Along `gamma2`, the partial derivative of `h2 p` with respect to `y` equals `1`. -/
theorem fderiv_h2_on_gamma2_apply_e1 (p : Polynomial ℝ) (x : ℝ) :
    fderiv ℝ (h2 p) (WithLp.toLp 2 ![x, 0]) (WithLp.toLp 2 ![0, 1]) = 1 := by
  rw [(hasFDerivAt_h2 p _).fderiv]
  simp [coordProj2']

/-- Every point of `ℝ^2` is a regular point of `h2 p` (`h2 p` is a submersion). -/
theorem isRegularPoint_h2 (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) (h2 p) w := by
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_h2 p w).fderiv]
  set L := coordProj2' 1 -
    p.derivative.eval (w 0 * w 1 ^ 2) •
      ((w 1 ^ 2) • coordProj2' 0 + (2 * w 0 * w 1) • coordProj2' 1)
  have he0 : L (WithLp.toLp 2 ![1, 0]) = -(p.derivative.eval (w 0 * w 1 ^ 2) * w 1 ^ 2) := by
    simp [L, coordProj2']
  have he1 : L (WithLp.toLp 2 ![0, 1]) =
      1 - p.derivative.eval (w 0 * w 1 ^ 2) * (2 * w 0 * w 1) := by
    simp [L, coordProj2']
  by_cases h0 : L (WithLp.toLp 2 ![1, 0]) = 0
  · rw [he0, neg_eq_zero, mul_eq_zero] at h0
    have h1 : L (WithLp.toLp 2 ![0, 1]) = 1 := by
      rcases h0 with hd | hw1sq
      · simp [he1, hd]
      · have hw1 : w 1 = 0 := sq_eq_zero_iff.mp hw1sq
        simp [he1, hw1]
    intro c
    exact ⟨c • WithLp.toLp 2 ![0, 1], by simp [map_smul, h1]⟩
  · intro c
    refine ⟨(c / L (WithLp.toLp 2 ![1, 0])) • WithLp.toLp 2 ![1, 0], ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0]

/-- Every real value is a regular value of `h2 p`. -/
theorem isRegularValue_h2 (p : Polynomial ℝ) (c : ℝ) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) (h2 p) c :=
  TauCeti.isRegularValue_iff.mpr fun w _ ↦ isRegularPoint_h2 p w

/-- `h2 p : ℝ^2 → ℝ` is a smooth manifold submersion (`Manifold.IsSubmersion`). -/
theorem isSubmersion_h2 (p : Polynomial ℝ) :
    Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (h2 p) :=
  (TauCeti.submersion_iff_split_mfderiv (contMDiff_h2 p) (by simp)).mpr fun w ↦
    TauCeti.isDiffSubmersionAt_iff_isRegularPoint.mpr (isRegularPoint_h2 p w)

/-! ### 3. Fibers with `4` Connected Components and Mutual Diffeomorphism -/

private lemma h2_preimage_eq_of_subset_U2 (p : Polynomial ℝ) {S : Set ℝ}
    (hsub : h2 p ⁻¹' S ⊆ (U2 : Set (EuclideanSpace ℝ (Fin 2)))) :
    h2 p ⁻¹' S = (Subtype.val : U2 → EuclideanSpace ℝ (Fin 2)) '' (J2.symm '' (g2 p ⁻¹' S)) := by
  ext w
  simp only [Set.mem_preimage, Set.mem_image, exists_exists_and_eq_and]
  constructor
  · intro hw
    have hwU : w ∈ U2 := hsub hw
    refine ⟨J2 ⟨w, hwU⟩, ?_, ?_⟩
    · show g2 p (J2 ⟨w, hwU⟩) ∈ S
      rw [← h2_eq_g2_J2 p ⟨w, hwU⟩]
      exact hw
    · simp
  · rintro ⟨v, hv, rfl⟩
    rw [h2_eq_g2_J2 p (J2.symm v), J2.apply_symm_apply]
    exact hv

/-- Decomposition of the fiber `h2 p ⁻¹' {c}` for `|c| < |p.eval 0|` (`arXiv:2508.01104`, line
182): `h2 p ⁻¹' {c}` is disjoint from `gamma2` and equals
`J2.symm '' (g2 p ⁻¹' {c})`. -/
theorem h2_preimage_singleton_eq (p : Polynomial ℝ) {c : ℝ} (hc : |c| < |p.eval 0|) :
    h2 p ⁻¹' {c} ∩ gamma2 = ∅ ∧
      h2 p ⁻¹' {c} =
        (Subtype.val : U2 → EuclideanSpace ℝ (Fin 2)) '' (J2.symm '' (g2 p ⁻¹' {c})) := by
  have hdisj : h2 p ⁻¹' {c} ∩ gamma2 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hwc, hwgam⟩
    have hval : h2 p w = -p.eval 0 := h2_mem_gamma2 p hwgam
    have hceq : c = -p.eval 0 := (Set.mem_singleton_iff.mp hwc).symm.trans hval
    rw [hceq, abs_neg] at hc
    exact lt_irrefl _ hc
  have hsub : h2 p ⁻¹' {c} ⊆ (U2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro w hw
    by_contra hnot
    have hwgam : w ∈ gamma2 := by simpa [coe_U2] using hnot
    exact Set.notMem_empty w (hdisj ▸ ⟨hw, hwgam⟩)
  exact ⟨hdisj, h2_preimage_eq_of_subset_U2 p hsub⟩

/-- For `ε ≤ |p.eval 0|`, the preimage `h2 p ⁻¹' Set.Ioo (-ε) ε` is contained in `U2`. -/
theorem h2_preimage_Ioo_subset_U2 (p : Polynomial ℝ) {ε : ℝ} (hε0 : ε ≤ |p.eval 0|) :
    h2 p ⁻¹' Set.Ioo (-ε) ε ⊆ (U2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro w hw
  by_contra hnot
  have hgam : w ∈ gamma2 := by simpa [coe_U2] using hnot
  have hval : h2 p w = -p.eval 0 := h2_mem_gamma2 p hgam
  have habs : |h2 p w| < ε := abs_lt.mpr hw
  rw [hval, abs_neg] at habs
  linarith

/-- For `ε ≤ |p.eval 0|`, the preimage `h2 p ⁻¹' Set.Ioo (-ε) ε` equals
`J2.symm '' (g2 p ⁻¹' Set.Ioo (-ε) ε)` (`arXiv:2508.01104`, line 182). -/
theorem h2_preimage_Ioo_eq (p : Polynomial ℝ) {ε : ℝ} (hε0 : ε ≤ |p.eval 0|) :
    h2 p ⁻¹' Set.Ioo (-ε) ε =
      (Subtype.val : U2 → EuclideanSpace ℝ (Fin 2)) '' (J2.symm '' (g2 p ⁻¹' Set.Ioo (-ε) ε)) :=
  h2_preimage_eq_of_subset_U2 p (h2_preimage_Ioo_subset_U2 p hε0)

private noncomputable def diffeomorphG2FiberOfRoots {p : Polynomial ℝ} {c x₁ x₂ x₃ : ℝ}
    (hxset : {x : ℝ | p.eval x + c = 0} = {x₁, x₂, x₃}) :
    let _ := TauCeti.regularLevelChartedSpace (n := 1)
      (fun x _ ↦ ((contMDiff_g2 p) x).of_le (by simp))
      (isRegularValue_g2 p c) (by simp)
    {w : U2 // g2 p w = c} ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, ℝ)⟯
      realPuncturedOpens {x₁, x₂, x₃} (by simp) :=
  let _ := TauCeti.regularLevelChartedSpace (n := 1)
    (fun x _ ↦ ((contMDiff_g2 p) x).of_le (by simp))
    (isRegularValue_g2 p c) (by simp)
  let U := realPuncturedOpens {x₁, x₂, x₃} (by simp)
  have hmem : ∀ x : U, p.eval x.1 + c ≠ 0 := fun x hx0 ↦ by
    have hxset_mem : x.1 ∈ ({x₁, x₂, x₃} : Set ℝ) := hxset ▸ hx0
    exact (mem_realPuncturedOpens_iff.mp x.2) hxset_mem
  (regularLevelDiffeomorphOpensOfMaps (contMDiff_g2 p) (isRegularValue_g2 p c)
    (by simp) U
    (fun x : U ↦ ⟨WithLp.toLp 2 ![x.1, p.eval x.1 + c], mem_U2_iff.mpr (by simpa using hmem x)⟩)
    ((TauCeti.ContMDiff.subtypeVal_comp_iff U2 _).mp
      ((contDiff_toLp2' contDiff_id ((contDiff_eval_poly2 p).add contDiff_const)).contMDiff.comp
        contMDiff_subtype_val))
    (fun w : U2 ↦ w.1 0)
    ((contDiff_coordProj2' 0).contMDiff.comp contMDiff_subtype_val)
    (fun x ↦ by simp [g2_apply])
    (fun w hw ↦ by
      rw [mem_realPuncturedOpens_iff]
      have hy : w.1 1 = p.eval (w.1 0) + c := sub_eq_iff_eq_add'.mp hw
      have hw1 : w.1 1 ≠ 0 := mem_U2_iff.mp w.2
      intro hxmem
      have hx0 : p.eval (w.1 0) + c = 0 := show w.1 0 ∈ {x : ℝ | p.eval x + c = 0} from
        hxset.symm ▸ hxmem
      exact hw1 (hy.trans hx0))
    (fun x ↦ by simp)
    (fun w hw ↦ by
      apply Subtype.ext
      have hy : w.1 1 = p.eval (w.1 0) + c := sub_eq_iff_eq_add'.mp hw
      ext i
      fin_cases i <;> simp [hy])).symm

private noncomputable def diffeomorphH2FiberOfRoots {p : Polynomial ℝ} {c x₁ x₂ x₃ : ℝ}
    (hsub : h2 p ⁻¹' {c} ⊆ (U2 : Set (EuclideanSpace ℝ (Fin 2))))
    (hxset : {x : ℝ | p.eval x + c = 0} = {x₁, x₂, x₃}) :
    let _ := TauCeti.regularLevelChartedSpace (n := 1)
      (fun x _ ↦ ((contMDiff_h2 p) x).of_le (by simp))
      (isRegularValue_h2 p c) (by simp)
    {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, ℝ)⟯
      realPuncturedOpens {x₁, x₂, x₃} (by simp) :=
  let _ := TauCeti.regularLevelChartedSpace (n := 1)
    (fun x _ ↦ ((contMDiff_h2 p) x).of_le (by simp))
    (isRegularValue_h2 p c) (by simp)
  let U := realPuncturedOpens {x₁, x₂, x₃} (by simp)
  have hmem : ∀ x : U, p.eval x.1 + c ≠ 0 := fun x hx0 ↦ by
    have hxset_mem : x.1 ∈ ({x₁, x₂, x₃} : Set ℝ) := hxset ▸ hx0
    exact (mem_realPuncturedOpens_iff.mp x.2) hxset_mem
  let φ : U → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![x.1 / (p.eval x.1 + c) ^ 2, p.eval x.1 + c]
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w 0 * w 1 ^ 2
  have hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ := by
    intro x
    have hden : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (p.eval t + c) ^ 2) x.1 :=
      (((contDiff_eval_poly2 p).add contDiff_const).pow 2).contDiffAt
    have h0 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t / (p.eval t + c) ^ 2) x.1 :=
      contDiffAt_id.div hden (pow_ne_zero 2 (hmem x))
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ p.eval t + c) x.1 :=
      ((contDiff_eval_poly2 p).add contDiff_const).contDiffAt
    have hpi : ContDiffAt ℝ ∞ (fun t : ℝ ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t / (p.eval t + c) ^ 2, p.eval t + c]) x.1 := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp x.1
        (contDiffAt_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact h0
      · exact h1
    exact hpi.contMDiffAt.comp x (contMDiff_subtype_val x)
  have hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ ψ :=
    ((contDiff_coordProj2' 0).mul ((contDiff_coordProj2' 1).pow 2)).contMDiff
  (regularLevelDiffeomorphOpensOfMaps (contMDiff_h2 p) (isRegularValue_h2 p c)
    (by simp) U φ hφ ψ hψ
    (fun x ↦ by
      have hne := pow_ne_zero 2 (hmem x)
      simp only [φ, h2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_mul_cancel₀ _ hne]
      ring)
    (fun w hw ↦ by
      rw [mem_realPuncturedOpens_iff]
      have hw1 : w 1 ≠ 0 := mem_U2_iff.mp (hsub (show h2 p w = c from hw))
      have hy : w 1 = p.eval (w 0 * w 1 ^ 2) + c := sub_eq_iff_eq_add'.mp hw
      intro hxmem
      have hx0 : p.eval (w 0 * w 1 ^ 2) + c = 0 :=
        show w 0 * w 1 ^ 2 ∈ {x : ℝ | p.eval x + c = 0} from hxset.symm ▸ hxmem
      exact hw1 (hy.trans hx0))
    (fun x ↦ by
      have hne := pow_ne_zero 2 (hmem x)
      simp [ψ, φ, div_mul_cancel₀ _ hne])
    (fun w hw ↦ by
      have hw1 : w 1 ≠ 0 := mem_U2_iff.mp (hsub (show h2 p w = c from hw))
      have hne : w 1 ^ 2 ≠ 0 := pow_ne_zero 2 hw1
      have hy : w 1 = p.eval (w 0 * w 1 ^ 2) + c := sub_eq_iff_eq_add'.mp hw
      ext i
      fin_cases i
      · simp [φ, ψ, ← hy, mul_div_cancel_right₀ _ hne]
      · change p.eval (w 0 * w 1 ^ 2) + c = w 1
        exact hy.symm)).symm

private def connectedComponentsEquivOfHomeomorph {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) :
    ConnectedComponents α ≃ ConnectedComponents β where
  toFun := Continuous.connectedComponentsLift (ConnectedComponents.continuous_coe.comp e.continuous)
  invFun :=
    Continuous.connectedComponentsLift (ConnectedComponents.continuous_coe.comp e.symm.continuous)
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    simp

/-- Every level `{w : ℝ^2 // h2 p w = c}` is a `C^∞` `1`-manifold under
`TauCeti.regularLevelChartedSpace`. -/
theorem isManifold_h2_fiber (p : Polynomial ℝ) (c : ℝ) :
    let _ := TauCeti.regularLevelChartedSpace (n := 1)
      (fun x _ ↦ ((contMDiff_h2 p) x).of_le (by simp))
      (isRegularValue_h2 p c) (by simp)
    IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} :=
  TauCeti.isManifold_regularLevel (by simp)
    (fun x _ ↦ contMDiff_h2 p x) (isRegularValue_h2 p c) (by simp)

/-- For an admissible polynomial `p`, there exists `ε > 0` such that over `(-ε, ε)`:
(1) `h2 p ⁻¹' (-ε, ε) ⊆ U2`; (2) every fiber `{w : ℝ^2 // h2 p w = c}` is `C^∞` diffeomorphic
to `realPuncturedOpens {1, 2, 3}`, has `4` connected components, and is disconnected; and
(3) any two fibers over `(-ε, ε)` are mutually `C^∞` diffeomorphic. -/
theorem fibers_h2_over_Ioo {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ ε > 0, ε ≤ |p.eval 0| ∧
      h2 p ⁻¹' Set.Ioo (-ε) ε ⊆ (U2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ c ∈ Set.Ioo (-ε) ε,
        let _ := TauCeti.regularLevelChartedSpace (n := 1)
          (fun x _ ↦ ((contMDiff_h2 p) x).of_le (by simp))
          (isRegularValue_h2 p c) (by simp)
        Nat.card (ConnectedComponents {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c}) = 4 ∧
        ¬ ConnectedSpace {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} ∧
        Nonempty ({w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} ≃ₘ^∞⟮
          𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, ℝ)⟯ realPuncturedOpens {1, 2, 3} (by simp)) ∧
        ∀ c' ∈ Set.Ioo (-ε) ε,
          let _ := TauCeti.regularLevelChartedSpace (n := 1)
            (fun x _ ↦ ((contMDiff_h2 p) x).of_le (by simp))
            (isRegularValue_h2 p c') (by simp)
          Nonempty ({w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} ≃ₘ^∞⟮
            𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, Fin 1 → ℝ)⟯
            {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c'}) := by
  obtain ⟨ε, hε, hε0, _, _, hroots⟩ := hp.exists_eps_three_roots
  have hpre_Ioo : h2 p ⁻¹' Set.Ioo (-ε) ε ⊆ (U2 : Set (EuclideanSpace ℝ (Fin 2))) :=
    h2_preimage_Ioo_subset_U2 p hε0
  have hfib : ∀ c ∈ Set.Ioo (-ε) ε,
      let _ := TauCeti.regularLevelChartedSpace (n := 1)
        (fun x _ ↦ ((contMDiff_h2 p) x).of_le (by simp))
        (isRegularValue_h2 p c) (by simp)
      Nonempty ({w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} ≃ₘ^∞⟮
        𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, ℝ)⟯ realPuncturedOpens {1, 2, 3} (by simp)) := by
    intro c hc _
    obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hxset, _⟩ := hroots c hc
    have hsub : h2 p ⁻¹' {c} ⊆ (U2 : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun _ hw ↦ hpre_Ioo (show h2 p _ ∈ Set.Ioo (-ε) ε by rw [hw]; exact hc)
    let Φ := diffeomorphRealPuncturedThree hx₁₂ hx₂₃ (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < 3)
    exact ⟨(diffeomorphH2FiberOfRoots hsub hxset).trans Φ⟩
  refine ⟨ε, hε, hε0, hpre_Ioo, fun c hc ↦ ?_⟩
  intro _
  obtain ⟨e₁⟩ := hfib c hc
  have hcard :
      Nat.card (ConnectedComponents {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c}) = 4 := by
    have hcongr := Nat.card_congr (connectedComponentsEquivOfHomeomorph e₁.toHomeomorph)
    exact hcongr.trans (card_connectedComponents_realPuncturedThree (by norm_num) (by norm_num))
  have hnot_conn : ¬ ConnectedSpace {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} := by
    intro hconn
    have hpre := hconn.toPreconnectedSpace
    have hle :
        Nat.card (ConnectedComponents {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c}) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  refine ⟨hcard, hnot_conn, ⟨e₁⟩, fun c' hc' ↦ ?_⟩
  intro _
  obtain ⟨e₂⟩ := hfib c' hc'
  exact ⟨e₁.trans e₂.symm⟩

/-- For an admissible polynomial `p` and `c ∈ (-ε, ε)`, `g2 p` fibers have `4` connected
components. -/
theorem card_connectedComponents_g2_fiber {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ ε > 0, ∀ c ∈ Set.Ioo (-ε) ε,
      Nat.card (ConnectedComponents {w : U2 // g2 p w = c}) = 4 := by
  obtain ⟨ε, hε, _, _, _, hroots⟩ := hp.exists_eps_three_roots
  refine ⟨ε, hε, fun c hc ↦ ?_⟩
  obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hxset, _⟩ := hroots c hc
  let _ := TauCeti.regularLevelChartedSpace (n := 1)
    (fun x _ ↦ ((contMDiff_g2 p) x).of_le (by simp))
    (isRegularValue_g2 p c) (by simp)
  let e := diffeomorphG2FiberOfRoots hxset
  exact (Nat.card_congr (connectedComponentsEquivOfHomeomorph e.toHomeomorph)).trans
    (card_connectedComponents_realPuncturedThree hx₁₂ hx₂₃)

/-! ### 4. Bifurcation at `0` via Splitting/Vanishing and Headline Theorems -/

/-- For an admissible polynomial `p`, `0` is a bifurcation value of `g2 p = tildeH p|_{U2}`. -/
theorem zero_mem_bifurcationSet_g2 {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    (0 : ℝ) ∈ bifurcationSet (g2 p) := by
  obtain ⟨r, hr, hxm_pos⟩ := hp.exists_xm_pos_neighborhood
  let V : Set U2 := {w : U2 | w.1 0 ∈ Set.Ioo (xm - r) (xm + r)}
  have hV : IsOpen V :=
    isOpen_Ioo.preimage ((coordProj2' 0).continuous.comp continuous_subtype_val)
  let x₁ : ℝ := xm - r / 2
  let x₂ : ℝ := xm + r / 2
  have hx₁_Ioo : x₁ ∈ Set.Ioo (xm - r) (xm + r) :=
    ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂_Ioo : x₂ ∈ Set.Ioo (xm - r) (xm + r) :=
    ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hp₁_pos : 0 < p.eval x₁ := by
    have h := hxm_pos x₁ hx₁_Ioo
    refine lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp ?_))
    dsimp [x₁]; linarith
  have hp₂_pos : 0 < p.eval x₂ := by
    have h := hxm_pos x₂ hx₂_Ioo
    refine lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp ?_))
    dsimp [x₂]; linarith
  let p₁ : {w : U2 // g2 p w = 0} :=
    ⟨⟨WithLp.toLp 2 ![x₁, p.eval x₁], mem_U2_iff.mpr (by simpa using hp₁_pos.ne')⟩,
      by simp [g2_apply]⟩
  let p₂ : {w : U2 // g2 p w = 0} :=
    ⟨⟨WithLp.toLp 2 ![x₂, p.eval x₂], mem_U2_iff.mpr (by simpa using hp₂_pos.ne')⟩,
      by simp [g2_apply]⟩
  have hp₁_V : p₁.1 ∈ V := hx₁_Ioo
  have hp₂_V : p₂.1 ∈ V := hx₂_Ioo
  have hdisj : ¬ JoinedIn (g2 p ⁻¹' {0}) p₁.1 p₂.1 := by
    rintro ⟨γ, hγ⟩
    let α : ℝ → ℝ := fun t ↦ (γ (projIcc 0 1 zero_le_one t)).1.1 0
    have hα_cont : ContinuousOn α (Set.Icc 0 1) := by
      refine Continuous.continuousOn ?_
      exact (coordProj2' 0).continuous.comp (continuous_subtype_val.comp
        (γ.continuous.comp continuous_projIcc))
    have hα0 : α 0 = x₁ := by
      simp only [α, projIcc_left]
      simp [p₁]
    have hα1 : α 1 = x₂ := by
      simp only [α, projIcc_right]
      simp [p₂]
    have hxm_mem : xm ∈ Set.Icc (α 0) (α 1) := ⟨by rw [hα0]; dsimp [x₁]; linarith,
      by rw [hα1]; dsimp [x₂]; linarith⟩
    obtain ⟨t, ht, hαt⟩ := intermediate_value_Icc zero_le_one hα_cont hxm_mem
    let tI : unitInterval := ⟨t, ht⟩
    have ht0 : (γ tI).1.1 0 = xm := by
      simpa [α, tI, projIcc_of_mem zero_le_one ht] using hαt
    have hgt : g2 p (γ tI) = 0 := hγ tI
    rw [g2_apply, ht0, hp.eval_xm, sub_zero] at hgt
    exact mem_U2_iff.mp (γ tI).2 hgt
  refine zero_mem_bifurcationSet_of_splitting (g2 p) hV hp₁_V hp₂_V hdisj one_pos ?_
  intro c hc q₁ hq₁ q₂ hq₂
  have hc_pos : 0 < c := hc.1
  let hx_t : unitInterval → ℝ := fun t ↦
    (1 - (t : ℝ)) * q₁.1 0 + (t : ℝ) * q₂.1 0
  have hx_Ioo : ∀ t : unitInterval, hx_t t ∈ Set.Ioo (xm - r) (xm + r) := fun t ↦ by
    have hs0 : 0 ≤ (t : ℝ) := t.2.1
    have hs1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hlt1 : 0 < (1 - (t : ℝ)) * (q₁.1 0 - (xm - r)) + (t : ℝ) * (q₂.1 0 - (xm - r)) := by
      by_cases ht : (t : ℝ) = 0
      · simp only [ht, sub_zero, one_mul, zero_mul, add_zero]
        linarith [hq₁.1.1]
      · have htp : 0 < (t : ℝ) := lt_of_le_of_ne hs0 (Ne.symm ht)
        exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 (sub_pos.mpr hq₁.1.1).le)
          (mul_pos htp (sub_pos.mpr hq₂.1.1))
    have hlt2 : 0 < (1 - (t : ℝ)) * ((xm + r) - q₁.1 0) + (t : ℝ) * ((xm + r) - q₂.1 0) := by
      by_cases ht : (t : ℝ) = 0
      · simp only [ht, sub_zero, one_mul, zero_mul, add_zero]
        linarith [hq₁.1.2]
      · have htp : 0 < (t : ℝ) := lt_of_le_of_ne hs0 (Ne.symm ht)
        exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 (sub_pos.mpr hq₁.1.2).le)
          (mul_pos htp (sub_pos.mpr hq₂.1.2))
    exact ⟨by dsimp [hx_t]; linarith, by dsimp [hx_t]; linarith⟩
  have hy_pos : ∀ t : unitInterval, 0 < p.eval (hx_t t) + c := fun t ↦
    add_pos_of_nonneg_of_pos (hxm_pos (hx_t t) (hx_Ioo t)).1 hc_pos
  have hU2 : ∀ t : unitInterval, WithLp.toLp 2 ![hx_t t, p.eval (hx_t t) + c] ∈ U2 := fun t ↦
    mem_U2_iff.mpr (by simpa using (hy_pos t).ne')
  let γ : Path q₁ q₂ :=
    { toFun := fun t ↦ ⟨WithLp.toLp 2 ![hx_t t, p.eval (hx_t t) + c], hU2 t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ hU2
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
        have hxc : Continuous hx_t := by dsimp [hx_t]; fun_prop
        fin_cases i
        · exact hxc
        · exact (p.differentiable.continuous.comp hxc).add continuous_const
      source' := by
        apply Subtype.ext
        have hy1 : q₁.1 1 = p.eval (q₁.1 0) + c := sub_eq_iff_eq_add'.mp hq₁.2
        ext i; fin_cases i <;> simp [hx_t, hy1]
      target' := by
        apply Subtype.ext
        have hy2 : q₂.1 1 = p.eval (q₂.1 0) + c := sub_eq_iff_eq_add'.mp hq₂.2
        ext i; fin_cases i <;> simp [hx_t, hy2] }
  exact ⟨γ, fun t ↦ by simp [γ, g2_apply]⟩

/-- For an admissible polynomial `p`, `0` is a bifurcation value of `h2 p : ℝ^2 → ℝ`. -/
theorem zero_mem_bifurcationSet_h2 {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    (0 : ℝ) ∈ bifurcationSet (h2 p) := by
  obtain ⟨ε, hε, hε0, _, _, _⟩ := hp.exists_eps_three_roots
  rw [mem_bifurcationSet_iff_of_preimage_subset isOpen_Ioo (by constructor <;> linarith)
    U2 (h2_preimage_Ioo_subset_U2 p hε0) J2.toHomeomorph (fun w ↦ (h2_eq_g2_J2 p w).symm)]
  exact zero_mem_bifurcationSet_g2 hp

/-- Explicit vanishing and splitting witnesses for `h2 p` at `0`: near `(xm, 0)` the `y < 0`
branch present for negative levels `c < 0` vanishes for `c > 0` while the `c = 0` fiber splits into
two disconnected pieces that join for `c > 0`, and symmetrically near `(xM, 0)` the `y > 0` branch
vanishes for `c < 0`. -/
theorem h2_vanishing_and_splitting {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ r > 0, ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧
      (∃ q₁ ∈ V ∩ h2 p ⁻¹' {0}, ∃ q₂ ∈ V ∩ h2 p ⁻¹' {0},
        ¬ JoinedIn (h2 p ⁻¹' {0}) q₁ q₂ ∧
        ∀ c > 0, ∀ w₁ ∈ V ∩ h2 p ⁻¹' {c}, ∀ w₂ ∈ V ∩ h2 p ⁻¹' {c},
          JoinedIn (h2 p ⁻¹' {c}) w₁ w₂) ∧
      (∀ c : ℝ, c ≠ 0 → ∃ w ∈ h2 p ⁻¹' {c}, w 0 * w 1 ^ 2 = xm ∧ w 1 = c) ∧
      (∀ c > 0, ∀ w ∈ h2 p ⁻¹' {c}, w 0 * w 1 ^ 2 ∈ Set.Ioo (xm - r) (xm + r) → 0 < w 1) ∧
      (∃ rM > 0,
        (∀ c : ℝ, c ≠ 0 → ∃ w ∈ h2 p ⁻¹' {c}, w 0 * w 1 ^ 2 = xM ∧ w 1 = c) ∧
        (∀ c < 0, ∀ w ∈ h2 p ⁻¹' {c},
          w 0 * w 1 ^ 2 ∈ Set.Ioo (xM - rM) (xM + rM) → w 1 < 0)) := by
  obtain ⟨r, hr, hxm_pos⟩ := hp.exists_xm_pos_neighborhood
  obtain ⟨rM, hrM, hxM_neg⟩ := hp.exists_xM_neg_neighborhood
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | w 1 ≠ 0 ∧ w 0 * w 1 ^ 2 ∈ Set.Ioo (xm - r) (xm + r)}
  have hV : IsOpen V :=
    isOpen_ne.preimage (coordProj2' 1).continuous |>.inter
      (isOpen_Ioo.preimage ((coordProj2' 0).continuous.mul ((coordProj2' 1).continuous.pow 2)))
  let x₁ : ℝ := xm - r / 2
  let x₂ : ℝ := xm + r / 2
  have hx₁ : x₁ ∈ Set.Ioo (xm - r) (xm + r) := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂ : x₂ ∈ Set.Ioo (xm - r) (xm + r) := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hp₁ : 0 < p.eval x₁ := lt_of_le_of_ne (hxm_pos x₁ hx₁).1
    (Ne.symm (mt (hxm_pos x₁ hx₁).2.mp (by dsimp [x₁]; linarith)))
  have hp₂ : 0 < p.eval x₂ := lt_of_le_of_ne (hxm_pos x₂ hx₂).1
    (Ne.symm (mt (hxm_pos x₂ hx₂).2.mp (by dsimp [x₂]; linarith)))
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁ / p.eval x₁ ^ 2, p.eval x₁]
  let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₂ / p.eval x₂ ^ 2, p.eval x₂]
  have hq₁_V : q₁ ∈ V := ⟨by simpa [q₁] using hp₁.ne', by
    simpa [q₁, div_mul_cancel₀ _ (pow_ne_zero 2 hp₁.ne')] using hx₁⟩
  have hq₂_V : q₂ ∈ V := ⟨by simpa [q₂] using hp₂.ne', by
    simpa [q₂, div_mul_cancel₀ _ (pow_ne_zero 2 hp₂.ne')] using hx₂⟩
  have hq₁_fib : q₁ ∈ h2 p ⁻¹' {0} := by
    simp [q₁, h2_apply, div_mul_cancel₀ _ (pow_ne_zero 2 hp₁.ne')]
  have hq₂_fib : q₂ ∈ h2 p ⁻¹' {0} := by
    simp [q₂, h2_apply, div_mul_cancel₀ _ (pow_ne_zero 2 hp₂.ne')]
  have hdisj : ¬ JoinedIn (h2 p ⁻¹' {0}) q₁ q₂ := by
    rintro ⟨γ, hγ⟩
    let α : ℝ → ℝ := fun t ↦
      (γ (projIcc 0 1 zero_le_one t)) 0 * (γ (projIcc 0 1 zero_le_one t)) 1 ^ 2
    have hα_cont : ContinuousOn α (Set.Icc 0 1) := Continuous.continuousOn <|
      ((coordProj2' 0).continuous.comp (γ.continuous.comp continuous_projIcc)).mul
        (((coordProj2' 1).continuous.comp (γ.continuous.comp continuous_projIcc)).pow 2)
    have hα0 : α 0 = x₁ := by
      simp [α, projIcc_left, q₁, div_mul_cancel₀ _ (pow_ne_zero 2 hp₁.ne')]
    have hα1 : α 1 = x₂ := by
      simp [α, projIcc_right, q₂, div_mul_cancel₀ _ (pow_ne_zero 2 hp₂.ne')]
    have hxm_mem : xm ∈ Set.Icc (α 0) (α 1) :=
      ⟨by rw [hα0]; dsimp [x₁]; linarith, by rw [hα1]; dsimp [x₂]; linarith⟩
    obtain ⟨t, ht, hαt⟩ := intermediate_value_Icc zero_le_one hα_cont hxm_mem
    let tI : unitInterval := ⟨t, ht⟩
    have harg : (γ tI) 0 * (γ tI) 1 ^ 2 = xm := by
      simpa [α, tI, projIcc_of_mem zero_le_one ht] using hαt
    have hgt : h2 p (γ tI) = 0 := hγ tI
    have hy0 : (γ tI) 1 = 0 := by
      rw [h2_apply, harg, hp.eval_xm, sub_zero] at hgt
      exact hgt
    rw [h2_apply, hy0] at hgt
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_sub, neg_eq_zero] at hgt
    exact hp.eval_zero_ne_zero hgt
  refine ⟨r, hr, V, hV, ⟨q₁, ⟨hq₁_V, hq₁_fib⟩, q₂, ⟨hq₂_V, hq₂_fib⟩, hdisj, ?_⟩, ?_, ?_,
    rM, hrM, ?_, ?_⟩
  · intro c hc w₁ hw₁ w₂ hw₂
    let hx_t : unitInterval → ℝ := fun t ↦
      (1 - (t : ℝ)) * (w₁ 0 * w₁ 1 ^ 2) + (t : ℝ) * (w₂ 0 * w₂ 1 ^ 2)
    have hx_Ioo : ∀ t : unitInterval, hx_t t ∈ Set.Ioo (xm - r) (xm + r) := fun t ↦ by
      have hs0 : 0 ≤ (t : ℝ) := t.2.1
      have hs1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      have hlt1 : 0 < (1 - (t : ℝ)) * (w₁ 0 * w₁ 1 ^ 2 - (xm - r)) +
          (t : ℝ) * (w₂ 0 * w₂ 1 ^ 2 - (xm - r)) := by
        by_cases ht : (t : ℝ) = 0
        · simp only [ht, sub_zero, one_mul, zero_mul, add_zero]
          linarith [hw₁.1.2.1]
        · have htp : 0 < (t : ℝ) := lt_of_le_of_ne hs0 (Ne.symm ht)
          exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 (sub_pos.mpr hw₁.1.2.1).le)
            (mul_pos htp (sub_pos.mpr hw₂.1.2.1))
      have hlt2 : 0 < (1 - (t : ℝ)) * ((xm + r) - w₁ 0 * w₁ 1 ^ 2) +
          (t : ℝ) * ((xm + r) - w₂ 0 * w₂ 1 ^ 2) := by
        by_cases ht : (t : ℝ) = 0
        · simp only [ht, sub_zero, one_mul, zero_mul, add_zero]
          linarith [hw₁.1.2.2]
        · have htp : 0 < (t : ℝ) := lt_of_le_of_ne hs0 (Ne.symm ht)
          exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 (sub_pos.mpr hw₁.1.2.2).le)
            (mul_pos htp (sub_pos.mpr hw₂.1.2.2))
      exact ⟨by dsimp [hx_t]; linarith, by dsimp [hx_t]; linarith⟩
    have hy_pos : ∀ t : unitInterval, 0 < p.eval (hx_t t) + c := fun t ↦
      add_pos_of_nonneg_of_pos (hxm_pos (hx_t t) (hx_Ioo t)).1 hc
    have hxc : Continuous hx_t := by dsimp [hx_t]; fun_prop
    refine ⟨{
      toFun := fun t ↦ WithLp.toLp 2 ![hx_t t / (p.eval (hx_t t) + c) ^ 2, p.eval (hx_t t) + c]
      continuous_toFun := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact hxc.div (((p.differentiable.continuous.comp hxc).add continuous_const).pow 2)
            fun t ↦ pow_ne_zero 2 (hy_pos t).ne'
        · exact (p.differentiable.continuous.comp hxc).add continuous_const
      source' := by
        have hy1 : w₁ 1 = p.eval (w₁ 0 * w₁ 1 ^ 2) + c := sub_eq_iff_eq_add'.mp hw₁.2
        have h1ne : w₁ 1 ^ 2 ≠ 0 := pow_ne_zero 2 hw₁.1.1
        have hx0 : hx_t 0 = w₁ 0 * w₁ 1 ^ 2 := by simp [hx_t]
        ext i; fin_cases i
        · change hx_t 0 / (p.eval (hx_t 0) + c) ^ 2 = w₁ 0
          rw [hx0, ← hy1, mul_div_cancel_right₀ _ h1ne]
        · change p.eval (hx_t 0) + c = w₁ 1
          rw [hx0, ← hy1]
      target' := by
        have hy2 : w₂ 1 = p.eval (w₂ 0 * w₂ 1 ^ 2) + c := sub_eq_iff_eq_add'.mp hw₂.2
        have h2ne : w₂ 1 ^ 2 ≠ 0 := pow_ne_zero 2 hw₂.1.1
        have hx1 : hx_t 1 = w₂ 0 * w₂ 1 ^ 2 := by simp [hx_t]
        ext i; fin_cases i
        · change hx_t 1 / (p.eval (hx_t 1) + c) ^ 2 = w₂ 0
          rw [hx1, ← hy2, mul_div_cancel_right₀ _ h2ne]
        · change p.eval (hx_t 1) + c = w₂ 1
          rw [hx1, ← hy2]
    }, fun t ↦ by
      have hne : (p.eval (hx_t t) + c) ^ 2 ≠ 0 := pow_ne_zero 2 (hy_pos t).ne'
      change (p.eval (hx_t t) + c) -
        p.eval (hx_t t / (p.eval (hx_t t) + c) ^ 2 * (p.eval (hx_t t) + c) ^ 2) = c
      rw [div_mul_cancel₀ _ hne, add_sub_cancel_left]⟩
  · intro c hc0
    refine ⟨WithLp.toLp 2 ![xm / c ^ 2, c], ?_, ?_, by simp⟩
    · simp [h2_apply, div_mul_cancel₀ _ (pow_ne_zero 2 hc0), hp.eval_xm]
    · simp [div_mul_cancel₀ _ (pow_ne_zero 2 hc0)]
  · intro c hc w hw hxw
    have hy : w 1 = p.eval (w 0 * w 1 ^ 2) + c := sub_eq_iff_eq_add'.mp hw
    rw [hy]
    exact add_pos_of_nonneg_of_pos (hxm_pos _ hxw).1 hc
  · intro c hc0
    refine ⟨WithLp.toLp 2 ![xM / c ^ 2, c], ?_, ?_, by simp⟩
    · simp [h2_apply, div_mul_cancel₀ _ (pow_ne_zero 2 hc0), hp.eval_xM]
    · simp [div_mul_cancel₀ _ (pow_ne_zero 2 hc0)]
  · intro c hc w hw hxw
    have hy : w 1 = p.eval (w 0 * w 1 ^ 2) + c := sub_eq_iff_eq_add'.mp hw
    rw [hy]
    exact add_neg_of_nonpos_of_neg (hxM_neg _ hxw).1 hc

/-- **Main planar construction (`ℝ^2`)**: for every admissible polynomial `p`,
`h2 p : ℝ^2 → ℝ` is a polynomial submersion with `0 ∈ bifurcationSet (h2 p)` whose fibers over
`(-ε, ε)` are mutually `C^∞` diffeomorphic (each having `4` connected components, hence
disconnected). -/
theorem twoDim_bifurcation_counterexample_of_admissible {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (h2 p) ∧
      (∀ c : ℝ, TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) (h2 p) c) ∧
      (0 : ℝ) ∈ bifurcationSet (h2 p) ∧
      ∃ ε > 0, ∀ c ∈ Set.Ioo (-ε) ε,
        let _ := TauCeti.regularLevelChartedSpace (n := 1)
          (fun x _ ↦ ((contMDiff_h2 p) x).of_le (by simp))
          (isRegularValue_h2 p c) (by simp)
        Nat.card (ConnectedComponents {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c}) = 4 ∧
        ¬ ConnectedSpace {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} ∧
        Nonempty ({w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} ≃ₘ^∞⟮
          𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, ℝ)⟯ realPuncturedOpens {1, 2, 3} (by simp)) ∧
        ∀ c' ∈ Set.Ioo (-ε) ε,
          let _ := TauCeti.regularLevelChartedSpace (n := 1)
            (fun x _ ↦ ((contMDiff_h2 p) x).of_le (by simp))
            (isRegularValue_h2 p c') (by simp)
          Nonempty ({w : EuclideanSpace ℝ (Fin 2) // h2 p w = c} ≃ₘ^∞⟮
            𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, Fin 1 → ℝ)⟯
            {w : EuclideanSpace ℝ (Fin 2) // h2 p w = c'}) := by
  obtain ⟨ε, hε, _, _, hfib⟩ := fibers_h2_over_Ioo hp
  exact ⟨isSubmersion_h2 p, isRegularValue_h2 p, zero_mem_bifurcationSet_h2 hp, ε, hε, hfib⟩

/-- **Concrete instantiation** on `concretePoly(x) = (x - 3)^2 * (x - 2) * (x - 1)^2` for the
planar counterexample `h2 concretePoly : ℝ^2 → ℝ`. -/
theorem twoDim_bifurcation_counterexample_concretePoly :
    Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (h2 concretePoly) ∧
      (∀ c : ℝ, TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) (h2 concretePoly) c) ∧
      (0 : ℝ) ∈ bifurcationSet (h2 concretePoly) ∧
      ∃ ε > 0, ∀ c ∈ Set.Ioo (-ε) ε,
        let _ := TauCeti.regularLevelChartedSpace (n := 1)
          (fun x _ ↦ ((contMDiff_h2 concretePoly) x).of_le (by simp))
          (isRegularValue_h2 concretePoly c) (by simp)
        Nat.card (ConnectedComponents {w : EuclideanSpace ℝ (Fin 2) // h2 concretePoly w = c}) = 4 ∧
        ¬ ConnectedSpace {w : EuclideanSpace ℝ (Fin 2) // h2 concretePoly w = c} ∧
        Nonempty ({w : EuclideanSpace ℝ (Fin 2) // h2 concretePoly w = c} ≃ₘ^∞⟮
          𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, ℝ)⟯ realPuncturedOpens {1, 2, 3} (by simp)) ∧
        ∀ c' ∈ Set.Ioo (-ε) ε,
          let _ := TauCeti.regularLevelChartedSpace (n := 1)
            (fun x _ ↦ ((contMDiff_h2 concretePoly) x).of_le (by simp))
            (isRegularValue_h2 concretePoly c') (by simp)
          Nonempty ({w : EuclideanSpace ℝ (Fin 2) // h2 concretePoly w = c} ≃ₘ^∞⟮
            𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, Fin 1 → ℝ)⟯
            {w : EuclideanSpace ℝ (Fin 2) // h2 concretePoly w = c'}) :=
  twoDim_bifurcation_counterexample_of_admissible isAdmissibleBifurcationPoly_concretePoly

/-- **Existence theorem in `ℝ^2`**: there exists a polynomial function `h : ℝ^2 → ℝ` (realized by
`P : MvPolynomial (Fin 2) ℝ`) that is everywhere a submersion, has `0 ∈ bifurcationSet h`, and
whose fibers over an open neighborhood `(-ε, ε)` of `0` are mutually `C^∞` diffeomorphic (each
disconnected with `4` connected components). -/
theorem exists_polynomial_submersion_R2_disconnected_fibers :
    ∃ P : MvPolynomial (Fin 2) ℝ,
      let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ MvPolynomial.eval (fun i ↦ w i) P
      ∃ hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ h,
      ∃ hreg : ∀ c : ℝ,
          TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) h c,
        Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ h ∧
        (0 : ℝ) ∈ bifurcationSet h ∧
        ∃ ε > 0, ∀ c ∈ Set.Ioo (-ε) ε,
          let _ := TauCeti.regularLevelChartedSpace (n := 1)
            (fun x _ ↦ (hh x).of_le (by simp)) (hreg c) (by simp)
          Nat.card (ConnectedComponents {w : EuclideanSpace ℝ (Fin 2) // h w = c}) = 4 ∧
          ¬ ConnectedSpace {w : EuclideanSpace ℝ (Fin 2) // h w = c} ∧
          Nonempty ({w : EuclideanSpace ℝ (Fin 2) // h w = c} ≃ₘ^∞⟮
            𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, ℝ)⟯ realPuncturedOpens {1, 2, 3} (by simp)) ∧
          ∀ c' ∈ Set.Ioo (-ε) ε,
            let _ := TauCeti.regularLevelChartedSpace (n := 1)
              (fun x _ ↦ (hh x).of_le (by simp)) (hreg c') (by simp)
            Nonempty ({w : EuclideanSpace ℝ (Fin 2) // h w = c} ≃ₘ^∞⟮
              𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, Fin 1 → ℝ)⟯
              {w : EuclideanSpace ℝ (Fin 2) // h w = c'}) := by
  refine ⟨h2MvPoly concretePoly, ?_⟩
  have hheq : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        MvPolynomial.eval (fun i ↦ w i) (h2MvPoly concretePoly)) =
      h2 concretePoly :=
    funext (eval_h2MvPoly concretePoly)
  change ∃ hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          MvPolynomial.eval (fun i ↦ w i) (h2MvPoly concretePoly)),
    ∃ hreg : ∀ c : ℝ, TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ)
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          MvPolynomial.eval (fun i ↦ w i) (h2MvPoly concretePoly)) c,
      Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
          (fun w : EuclideanSpace ℝ (Fin 2) ↦
            MvPolynomial.eval (fun i ↦ w i) (h2MvPoly concretePoly)) ∧
        (0 : ℝ) ∈ bifurcationSet (fun w : EuclideanSpace ℝ (Fin 2) ↦
            MvPolynomial.eval (fun i ↦ w i) (h2MvPoly concretePoly)) ∧
        ∃ ε > 0, ∀ c ∈ Set.Ioo (-ε) ε, _
  rw [hheq]
  obtain ⟨hsubm, hreg, hbif, ε, hε, hfib⟩ := twoDim_bifurcation_counterexample_concretePoly
  exact ⟨contMDiff_h2 concretePoly, hreg, hsubm, hbif, ε, hε, hfib⟩

end Papers.arxiv_2508_01104
