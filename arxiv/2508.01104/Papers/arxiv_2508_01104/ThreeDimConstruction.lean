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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Three-Dimensional Polynomial Submersion with Connected Diffeomorphic Fibers and Bifurcation

Formalization of Braun and Fernandes (`arXiv:2508.01104`): construction of a
polynomial submersion $f : \mathbb{R}^3 \to \mathbb{R}$ having $0 \in B(f)$ as a bifurcation value
while all fibers $f^{-1}(c)$ for $c \in (-\varepsilon, \varepsilon)$ are connected, smoothly
diffeomorphic to $\mathbb{R}^2$ minus $3$ points (`canonicalPuncturedPlane`), and hence mutually
diffeomorphic.

## Main declarations

- `Papers.arxiv_2508_01104.gamma3`, `Papers.arxiv_2508_01104.U3`: the line
  $\Gamma = \{(x,0,0)\}$ and its open complement $U_3 = \mathbb{R}^3 \setminus \Gamma$.
- `Papers.arxiv_2508_01104.tildeF`, `Papers.arxiv_2508_01104.isRegularValue_tildeF`,
  `Papers.arxiv_2508_01104.isSubmersion_tildeF`,
  `Papers.arxiv_2508_01104.diffeomorphTildeFFiber`: the auxiliary submersion
  $\tilde{f}(x,y,z) = y - p(x)$ and global diffeomorphism of its fibers with $\mathbb{R}^2$.
- `Papers.arxiv_2508_01104.g3`, `Papers.arxiv_2508_01104.T3`,
  `Papers.arxiv_2508_01104.f3`, `Papers.arxiv_2508_01104.f3MvPoly`: the restriction
  $g = \tilde{f}|_{U_3}$, self-diffeomorphism $T(x,y,z) = (x(y^2 + z^2), y, z)$ of $U_3$,
  polynomial $f(x,y,z) = \tilde{f}(x(y^2+z^2), y, z)$, and explicit `MvPolynomial (Fin 3) ℝ`
  witness `f3MvPoly p`.
- `Papers.arxiv_2508_01104.isRegularValue_f3`, `Papers.arxiv_2508_01104.isSubmersion_f3`,
  `Papers.arxiv_2508_01104.fderiv_f3_on_gamma3_apply_e1`: everywhere-submersion property of
  `f3 p`.
- `Papers.arxiv_2508_01104.tildeF_inter_gamma3_ncard`,
  `Papers.arxiv_2508_01104.transversal_tildeF_gamma3_iff`,
  `Papers.arxiv_2508_01104.transversal_tildeF_gamma3_of_ne_zero`,
  `Papers.arxiv_2508_01104.tangent_tildeF_zero_xm`,
  `Papers.arxiv_2508_01104.tangent_tildeF_zero_xM`,
  `Papers.arxiv_2508_01104.transversal_tildeF_zero_xb`,
  `Papers.arxiv_2508_01104.not_transversal_tildeF_zero_erratumPoly`,
  `Papers.arxiv_2508_01104.not_forall_admissible_transversal_tildeF_zero`: intersections of
  $\tilde{f}^{-1}(c)$ with $\Gamma$ and transversality versus tangency analysis.
- `Papers.arxiv_2508_01104.f3_preimage_singleton_eq`,
  `Papers.arxiv_2508_01104.f3_preimage_Ioo_subset_U3`,
  `Papers.arxiv_2508_01104.f3_preimage_Ioo_eq`,
  `Papers.arxiv_2508_01104.fibers_f3_over_Ioo`: preimage decompositions via $T^{-1}$, fiber
  diffeomorphisms, and connectedness over $(-\varepsilon, \varepsilon)$.
- `Papers.arxiv_2508_01104.zero_mem_bifurcationSet_g3`,
  `Papers.arxiv_2508_01104.zero_mem_bifurcationSet_f3`,
  `Papers.arxiv_2508_01104.threeDim_bifurcation_counterexample_of_admissible`,
  `Papers.arxiv_2508_01104.exists_polynomial_submersion_R3_connected_fibers`:
  bifurcation at $0$ via the loop-contraction obstruction and unconditional concrete instantiation
  via `concretePoly`.

## Source correspondence

- `Example_Arxiv.tex` (`arXiv:2508.01104`):
  - Lines 88–90 (negative answer to the polynomial-function question of Joița and Tibăr):
    `exists_polynomial_submersion_R3_connected_fibers`.
  - Lines 96–103 (main construction properties `\label{R3}`):
    `threeDim_bifurcation_counterexample_of_admissible`.
  - Lines 112–123: `tildeF`, `isRegularValue_tildeF`, `isSubmersion_tildeF`,
    `diffeomorphTildeFFiber`, `gamma3`, `U3`, `tildeF_inter_gamma3_ncard`.
  - Lines 124–127: `nonempty_diffeomorph_g3_fiber_canonicalPuncturedPlane`,
    `transversal_tildeF_gamma3_of_ne_zero`, `tangent_tildeF_zero_xm`, `tangent_tildeF_zero_xM`,
    `transversal_tildeF_zero_xb`, `not_forall_admissible_transversal_tildeF_zero`.
  - Lines 129–148: `T3`, `f3`, `f3MvPoly`, `f3_eq_g3_T3`,
    `fderiv_f3_on_gamma3_apply_e1`, `isRegularValue_f3`, `isSubmersion_f3`,
    `f3_preimage_singleton_eq`, `f3_preimage_Ioo_subset_U3`, `fibers_f3_over_Ioo`.
  - Lines 150–163: `zero_mem_bifurcationSet_g3`, `f3_preimage_Ioo_eq`, `zero_mem_bifurcationSet_f3`.

## Formalization Notes

Statement discrepancy for `arXiv:2508.01104`, `\label{R3}` (line 127):

- Transversality of $\tilde{f}^{-1}(0)$ with $\Gamma$ at $(x_b, 0, 0)$ requires
  `p.derivative.eval xb ≠ 0` (`transversal_tildeF_gamma3_iff`), proved explicitly in
  `transversal_tildeF_zero_xb`. For `erratumPoly`, which satisfies `IsAdmissibleBifurcationPoly`
  at `(3, 2, 1)`, $\tilde{f}^{-1}(0)$ fails to meet $\Gamma$ transversally at `(2, 0, 0)`
  (`not_transversal_tildeF_zero_erratumPoly`, `not_forall_admissible_transversal_tildeF_zero`),
  whereas `concretePoly` satisfies transversality (`transversal_tildeF_zero_concretePoly`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_01104

open Filter Function Polynomial Set TopologicalSpace Topology
open scoped ContDiff Manifold Real unitInterval

/-! ### 1. Submanifolds, Auxiliary Submersion, Diffeomorphism `T`, and Polynomial `f` -/

private def coordProj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i

private lemma coordProj3_apply (i : Fin 3) (w : EuclideanSpace ℝ (Fin 3)) :
    coordProj3 i w = w i := rfl

private def coordProj2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i

private lemma contDiff_coordProj3 (i : Fin 3) :
    ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) :=
  (coordProj3 i).contDiff

private lemma contDiff_coordProj2 (i : Fin 2) :
    ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u i) :=
  (coordProj2 i).contDiff

private lemma contDiff_eval_poly (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma contDiff_toLp3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g0 g1 g2 : F → ℝ} (h0 : ContDiff ℝ ∞ g0) (h1 : ContDiff ℝ ∞ g1) (h2 : ContDiff ℝ ∞ g2) :
    ContDiff ℝ ∞ (fun x : F ↦ WithLp.toLp 2 ![g0 x, g1 x, g2 x]) := by
  change ContDiff ℝ ∞ (fun x : F ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![g0 x, g1 x, g2 x])
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma contDiff_toLp2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g0 g1 : F → ℝ} (h0 : ContDiff ℝ ∞ g0) (h1 : ContDiff ℝ ∞ g1) :
    ContDiff ℝ ∞ (fun x : F ↦ WithLp.toLp 2 ![g0 x, g1 x]) := by
  change ContDiff ℝ ∞ (fun x : F ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![g0 x, g1 x])
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact h0
  · exact h1

/-- The `x`-axis `{(x, 0, 0) | x ∈ ℝ}` in `ℝ^3`. -/
def gamma3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w : EuclideanSpace ℝ (Fin 3) | w 1 = 0 ∧ w 2 = 0}

/-- Explicit set-comprehension unfolding of `gamma3`. -/
theorem gamma3_def : gamma3 = {w : EuclideanSpace ℝ (Fin 3) | w 1 = 0 ∧ w 2 = 0} := by
  rw [gamma3]

/-- Membership characterization for `gamma3`. -/
@[simp, grind =]
theorem mem_gamma3_iff {w : EuclideanSpace ℝ (Fin 3)} : w ∈ gamma3 ↔ w 1 = 0 ∧ w 2 = 0 := by
  rw [gamma3_def]
  rfl

/-- The `x`-axis `gamma3` is closed in `ℝ^3`. -/
theorem isClosed_gamma3 : IsClosed gamma3 :=
  (isClosed_eq (coordProj3 1).continuous continuous_const).inter
    (isClosed_eq (coordProj3 2).continuous continuous_const)

/-- The open complement `U3 = ℝ^3 \ gamma3`. -/
def U3 : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨gamma3ᶜ, isClosed_gamma3.isOpen_compl⟩

/-- Explicit constructor unfolding of `U3`. -/
theorem U3_def : U3 = ⟨gamma3ᶜ, isClosed_gamma3.isOpen_compl⟩ := by
  rw [U3]

/-- The underlying set of `U3` is `gamma3ᶜ`. -/
@[simp]
theorem coe_U3 : (U3 : Set (EuclideanSpace ℝ (Fin 3))) = gamma3ᶜ := by
  rw [U3_def]
  rfl

/-- A point belongs to `U3` iff at least one of its last two coordinates is nonzero. -/
@[simp, grind =]
theorem mem_U3_iff {w : EuclideanSpace ℝ (Fin 3)} : w ∈ U3 ↔ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
  change w ∉ gamma3 ↔ w 1 ≠ 0 ∨ w 2 ≠ 0
  simp only [mem_gamma3_iff]
  tauto

/-- A point belongs to `U3` iff `0 < w 1 ^ 2 + w 2 ^ 2`. -/
theorem mem_U3_iff_sq_add_sq_pos {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ U3 ↔ 0 < w 1 ^ 2 + w 2 ^ 2 := by
  rw [mem_U3_iff]
  constructor
  · rintro (h | h) <;> positivity
  · intro hpos
    by_contra hnot
    rw [not_or, not_ne_iff, not_ne_iff] at hnot
    rw [hnot.1, hnot.2] at hpos
    linarith

private lemma sq_add_sq_ne_zero_of_mem_U3 {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ U3) :
    w 1 ^ 2 + w 2 ^ 2 ≠ 0 :=
  (mem_U3_iff_sq_add_sq_pos.mp hw).ne'

/-- Auxiliary function `tildeF p (x, y, z) = y - p(x)` on `ℝ^3`. -/
def tildeF (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  w 1 - p.eval (w 0)

/-- Definitional unfolding of `tildeF`. -/
theorem tildeF_def (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    tildeF p w = w 1 - p.eval (w 0) := by
  rw [tildeF]

/-- Evaluation formula for `tildeF`. -/
@[simp, grind =]
theorem tildeF_apply (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    tildeF p w = w 1 - p.eval (w 0) := by
  rw [tildeF_def]

/-- `tildeF p` is `C^∞` in the ambient Euclidean space `ℝ^3`. -/
theorem contDiff_tildeF (p : Polynomial ℝ) : ContDiff ℝ ∞ (tildeF p) :=
  (contDiff_coordProj3 1).sub ((contDiff_eval_poly p).comp (contDiff_coordProj3 0))

/-- `tildeF p` is `C^∞` as a manifold map `ℝ^3 → ℝ`. -/
theorem contMDiff_tildeF (p : Polynomial ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ (tildeF p) :=
  (contDiff_tildeF p).contMDiff

private lemma hasFDerivAt_tildeF (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (tildeF p) (coordProj3 1 - p.derivative.eval (w 0) • coordProj3 0) w := by
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ p.eval (z 0))
      (p.derivative.eval (w 0) • coordProj3 0) w := by
    have hcomp := (p.hasDerivAt (w 0)).hasFDerivAt.comp w (coordProj3 0).hasFDerivAt
    exact hcomp.congr_fderiv (by ext v; simp [coordProj3, smul_eq_mul, mul_comm])
  exact (coordProj3 1).hasFDerivAt.sub hp

/-- Every point of `ℝ^3` is a regular point of `tildeF p`. -/
theorem isRegularPoint_tildeF (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) (tildeF p) w := by
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_tildeF p w).fderiv]
  intro c
  refine ⟨WithLp.toLp 2 ![0, c, 0], ?_⟩
  simp [coordProj3]

/-- Every real number is a regular value of `tildeF p`. -/
theorem isRegularValue_tildeF (p : Polynomial ℝ) (c : ℝ) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) (tildeF p) c :=
  TauCeti.isRegularValue_iff.mpr fun w _ ↦ isRegularPoint_tildeF p w

/-- `tildeF p : ℝ^3 → ℝ` is a smooth manifold submersion (`Manifold.IsSubmersion`). -/
theorem isSubmersion_tildeF (p : Polynomial ℝ) :
    Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ (tildeF p) :=
  (TauCeti.submersion_iff_split_mfderiv (contMDiff_tildeF p) (by simp)).mpr fun w ↦
    TauCeti.isDiffSubmersionAt_iff_isRegularPoint.mpr (isRegularPoint_tildeF p w)

/-- For every `c : ℝ`, the level set `{w : ℝ^3 // tildeF p w = c}` is `C^∞` diffeomorphic to
`ℝ^2`. -/
def diffeomorphTildeFFiber (p : Polynomial ℝ) (c : ℝ) :
    let _ := TauCeti.regularLevelChartedSpace (n := 2)
      (fun x _ ↦ ((contMDiff_tildeF p) x).of_le (by simp))
      (isRegularValue_tildeF p c) (by simp)
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, Fin 2 → ℝ)⟯
      {w : EuclideanSpace ℝ (Fin 3) // tildeF p w = c} :=
  regularLevelDiffeomorphOfMaps (contMDiff_tildeF p) (isRegularValue_tildeF p c)
    (by simp)
    (fun u : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![u 0, p.eval (u 0) + c, u 1])
    (by
      exact (contDiff_toLp3 (contDiff_coordProj2 0)
        (((contDiff_eval_poly p).comp (contDiff_coordProj2 0)).add contDiff_const)
        (contDiff_coordProj2 1)).contMDiff)
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![w 0, w 2])
    (by exact (contDiff_toLp2 (contDiff_coordProj3 0) (contDiff_coordProj3 2)).contMDiff)
    (fun u ↦ by simp [tildeF])
    (fun u ↦ by ext i; fin_cases i <;> simp)
    (fun w hw ↦ by
      have hy : w 1 = p.eval (w 0) + c := sub_eq_iff_eq_add'.mp hw
      ext i
      fin_cases i <;> simp [hy])

/-- Restriction `g3 p` of `tildeF p` to the open submanifold `U3 = ℝ^3 \ gamma3`. -/
def g3 (p : Polynomial ℝ) (w : U3) : ℝ :=
  tildeF p w.1

/-- Definitional unfolding of `g3`. -/
theorem g3_def (p : Polynomial ℝ) (w : U3) : g3 p w = tildeF p w.1 := by
  rw [g3]

/-- Evaluation formula for `g3`. -/
@[simp, grind =]
theorem g3_apply (p : Polynomial ℝ) (w : U3) : g3 p w = w.1 1 - p.eval (w.1 0) := by
  rw [g3_def, tildeF_apply]

/-- `g3 p` is `C^∞` on `U3`. -/
theorem contMDiff_g3 (p : Polynomial ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ (g3 p) :=
  (contMDiff_tildeF p).comp contMDiff_subtype_val

/-- Every real number is a regular value of `g3 p`. -/
theorem isRegularValue_g3 (p : Polynomial ℝ) (c : ℝ) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) (g3 p) c :=
  (isRegularValue_tildeF p c).restrict U3

/-- The self-diffeomorphism `T3 : U3 ≃ₘ^∞ U3` given by `(x, y, z) ↦ (x * (y^2 + z^2), y, z)`. -/
def T3 :
    U3 ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ U3 where
  toFun w := ⟨WithLp.toLp 2 ![w.1 0 * (w.1 1 ^ 2 + w.1 2 ^ 2), w.1 1, w.1 2], by
    simpa [mem_U3_iff] using mem_U3_iff.mp w.2⟩
  invFun w := ⟨WithLp.toLp 2 ![w.1 0 / (w.1 1 ^ 2 + w.1 2 ^ 2), w.1 1, w.1 2], by
    simpa [mem_U3_iff] using mem_U3_iff.mp w.2⟩
  left_inv w := by
    apply Subtype.ext
    have hne := sq_add_sq_ne_zero_of_mem_U3 w.2
    ext i
    fin_cases i <;> simp [mul_div_cancel_right₀ _ hne]
  right_inv w := by
    apply Subtype.ext
    have hne := sq_add_sq_ne_zero_of_mem_U3 w.2
    ext i
    fin_cases i <;> simp [div_mul_cancel₀ _ hne]
  contMDiff_toFun := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff U3 _).mp ?_
    have hpoly : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ![w 0 * (w 1 ^ 2 + w 2 ^ 2), w 1, w 2]) :=
      contDiff_toLp3
        ((contDiff_coordProj3 0).mul
          (((contDiff_coordProj3 1).pow 2).add ((contDiff_coordProj3 2).pow 2)))
        (contDiff_coordProj3 1) (contDiff_coordProj3 2)
    exact hpoly.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff U3 _).mp (fun w ↦ ?_)
    have hdiv : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ![z 0 / (z 1 ^ 2 + z 2 ^ 2), z 1, z 2]) w.1 := by
      have hden : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1 ^ 2 + z 2 ^ 2) w.1 :=
        (((contDiff_coordProj3 1).pow 2).add ((contDiff_coordProj3 2).pow 2)).contDiffAt
      have h0 : ContDiffAt ℝ ∞
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 / (z 1 ^ 2 + z 2 ^ 2)) w.1 :=
        (contDiff_coordProj3 0).contDiffAt.div hden (sq_add_sq_ne_zero_of_mem_U3 w.2)
      change ContDiffAt ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
          ![z 0 / (z 1 ^ 2 + z 2 ^ 2), z 1, z 2]) w.1
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp w.1
        (contDiffAt_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact h0
      · exact (contDiff_coordProj3 1).contDiffAt
      · exact (contDiff_coordProj3 2).contDiffAt
    exact hdiv.contMDiffAt.comp w (contMDiff_subtype_val w)

/-- Explicit evaluation of `T3` in ambient `ℝ^3` coordinates. -/
@[simp]
theorem coe_T3_apply (w : U3) :
    (T3 w : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![w.1 0 * (w.1 1 ^ 2 + w.1 2 ^ 2), w.1 1, w.1 2] := by
  rw [T3]
  rfl

/-- Explicit evaluation of `T3.symm` in ambient `ℝ^3` coordinates. -/
@[simp]
theorem coe_T3_symm_apply (w : U3) :
    (T3.symm w : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![w.1 0 / (w.1 1 ^ 2 + w.1 2 ^ 2), w.1 1, w.1 2] := by
  rw [T3]
  rfl

/-- The polynomial function `f3 p (x, y, z) = y - p(x * (y^2 + z^2))` on `ℝ^3`. -/
def f3 (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  tildeF p (WithLp.toLp 2 ![w 0 * (w 1 ^ 2 + w 2 ^ 2), w 1, w 2])

/-- Definitional unfolding of `f3`. -/
theorem f3_def (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    f3 p w = tildeF p (WithLp.toLp 2 ![w 0 * (w 1 ^ 2 + w 2 ^ 2), w 1, w 2]) := by
  rw [f3]

/-- Explicit coordinate formula for `f3`. -/
@[simp, grind =]
theorem f3_apply (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    f3 p w = w 1 - p.eval (w 0 * (w 1 ^ 2 + w 2 ^ 2)) := by
  rw [f3_def, tildeF_apply]
  rfl

/-- On `U3`, `f3 p` equals `g3 p ∘ T3`. -/
theorem f3_eq_g3_T3 (p : Polynomial ℝ) (w : U3) : f3 p w.1 = g3 p (T3 w) := by
  rw [f3_def, g3_def, coe_T3_apply]

/-- On `gamma3`, `f3 p` takes the constant value `-p.eval 0`. -/
theorem f3_mem_gamma3 (p : Polynomial ℝ) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ gamma3) :
    f3 p w = -p.eval 0 := by
  rw [mem_gamma3_iff] at hw
  simp [f3_apply, hw.1, hw.2]

/-- Multivariate polynomial element in `MvPolynomial (Fin 3) ℝ` representing `f3 p`. -/
def f3MvPoly (p : Polynomial ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 1 -
    Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.X 0 * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2)) p

/-- Definitional unfolding of `f3MvPoly`. -/
theorem f3MvPoly_def (p : Polynomial ℝ) :
    f3MvPoly p =
      MvPolynomial.X 1 -
        Polynomial.eval₂ MvPolynomial.C
          (MvPolynomial.X 0 * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2)) p := by
  rw [f3MvPoly]

/-- Evaluating `f3MvPoly p` at `w : ℝ^3` yields `f3 p w`. -/
@[simp]
theorem eval_f3MvPoly (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval (fun i ↦ w i) (f3MvPoly p) = f3 p w := by
  rw [f3MvPoly_def, f3_apply, map_sub, MvPolynomial.eval_X,
    Polynomial.hom_eval₂ _ MvPolynomial.C (MvPolynomial.eval fun i ↦ w i)]
  have hcomp : (MvPolynomial.eval fun i ↦ w i).comp MvPolynomial.C = RingHom.id ℝ := by
    ext a
    simp
  rw [hcomp, Polynomial.eval₂_id]
  simp only [map_mul, map_add, map_pow, MvPolynomial.eval_X]

/-! ### 2. `f3 p` is a Submersion Everywhere on `ℝ^3` -/

/-- `f3 p` is `C^∞` on `ℝ^3`. -/
theorem contDiff_f3 (p : Polynomial ℝ) : ContDiff ℝ ∞ (f3 p) :=
  (contDiff_tildeF p).comp (contDiff_toLp3
    ((contDiff_coordProj3 0).mul
      (((contDiff_coordProj3 1).pow 2).add ((contDiff_coordProj3 2).pow 2)))
    (contDiff_coordProj3 1) (contDiff_coordProj3 2))

/-- `f3 p` is `C^∞` as a manifold map `ℝ^3 → ℝ`. -/
theorem contMDiff_f3 (p : Polynomial ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ (f3 p) :=
  (contDiff_f3 p).contMDiff

private lemma hasFDerivAt_f3 (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (f3 p)
      (coordProj3 1 -
        p.derivative.eval (w 0 * (w 1 ^ 2 + w 2 ^ 2)) •
          ((w 1 ^ 2 + w 2 ^ 2) • coordProj3 0 +
            (2 * w 0 * w 1) • coordProj3 1 +
            (2 * w 0 * w 2) • coordProj3 2)) w := by
  have hr2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1 ^ 2 + z 2 ^ 2)
      ((2 * w 1) • coordProj3 1 + (2 * w 2) • coordProj3 2) w := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1 ^ 2)
        ((2 * w 1) • coordProj3 1) w :=
      ((coordProj3 1).hasFDerivAt (x := w)).pow 2 |>.congr_fderiv (by
        ext v
        simp only [smul_apply, smul_eq_mul, coordProj3_apply]
        ring)
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2 ^ 2)
        ((2 * w 2) • coordProj3 2) w :=
      ((coordProj3 2).hasFDerivAt (x := w)).pow 2 |>.congr_fderiv (by
        ext v
        simp only [smul_apply, smul_eq_mul, coordProj3_apply]
        ring)
    exact h1.add h2
  have harg : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 * (z 1 ^ 2 + z 2 ^ 2))
      ((w 1 ^ 2 + w 2 ^ 2) • coordProj3 0 +
        (2 * w 0 * w 1) • coordProj3 1 + (2 * w 0 * w 2) • coordProj3 2) w := by
    have hm := (coordProj3 0).hasFDerivAt.mul hr2
    exact hm.congr_fderiv (by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, coordProj3_apply]
      ring)
  have hp : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ p.eval (z 0 * (z 1 ^ 2 + z 2 ^ 2)))
      (p.derivative.eval (w 0 * (w 1 ^ 2 + w 2 ^ 2)) •
        ((w 1 ^ 2 + w 2 ^ 2) • coordProj3 0 +
          (2 * w 0 * w 1) • coordProj3 1 + (2 * w 0 * w 2) • coordProj3 2)) w := by
    have hcomp := (p.hasDerivAt (w 0 * (w 1 ^ 2 + w 2 ^ 2))).hasFDerivAt.comp w harg
    exact hcomp.congr_fderiv (by
      ext v
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring)
  exact (coordProj3 1).hasFDerivAt.sub hp

/-- Along `gamma3`, the partial derivative of `f3 p` with respect to `y` equals `1`, matching
the `y`-directional derivative of `tildeF p` at `0`. -/
theorem fderiv_f3_on_gamma3_apply_e1 (p : Polynomial ℝ) (x : ℝ) :
    fderiv ℝ (f3 p) (WithLp.toLp 2 ![x, 0, 0]) (WithLp.toLp 2 ![0, 1, 0]) = 1 ∧
      fderiv ℝ (tildeF p) 0 (WithLp.toLp 2 ![0, 1, 0]) = 1 := by
  rw [(hasFDerivAt_f3 p _).fderiv, (hasFDerivAt_tildeF p 0).fderiv]
  simp [coordProj3]

/-- Every point of `ℝ^3` is a regular point of `f3 p` (`f3 p` is a submersion). -/
theorem isRegularPoint_f3 (p : Polynomial ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) (f3 p) w := by
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_f3 p w).fderiv]
  set L := coordProj3 1 -
    p.derivative.eval (w 0 * (w 1 ^ 2 + w 2 ^ 2)) •
      ((w 1 ^ 2 + w 2 ^ 2) • coordProj3 0 +
        (2 * w 0 * w 1) • coordProj3 1 + (2 * w 0 * w 2) • coordProj3 2)
  have he0 : L (WithLp.toLp 2 ![1, 0, 0]) =
      -(p.derivative.eval (w 0 * (w 1 ^ 2 + w 2 ^ 2)) * (w 1 ^ 2 + w 2 ^ 2)) := by
    simp [L, coordProj3]
  have he1 : L (WithLp.toLp 2 ![0, 1, 0]) =
      1 - p.derivative.eval (w 0 * (w 1 ^ 2 + w 2 ^ 2)) * (2 * w 0 * w 1) := by
    simp [L, coordProj3]
  by_cases h0 : L (WithLp.toLp 2 ![1, 0, 0]) = 0
  · rw [he0, neg_eq_zero, mul_eq_zero] at h0
    have h1 : L (WithLp.toLp 2 ![0, 1, 0]) = 1 := by
      rcases h0 with hd | hr2
      · simp [he1, hd]
      · have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
        simp [he1, hw1]
    intro c
    exact ⟨c • WithLp.toLp 2 ![0, 1, 0], by simp [map_smul, h1]⟩
  · intro c
    refine ⟨(c / L (WithLp.toLp 2 ![1, 0, 0])) • WithLp.toLp 2 ![1, 0, 0], ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0]

/-- Every real value is a regular value of `f3 p`. -/
theorem isRegularValue_f3 (p : Polynomial ℝ) (c : ℝ) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) (f3 p) c :=
  TauCeti.isRegularValue_iff.mpr fun w _ ↦ isRegularPoint_f3 p w

/-- `f3 p : ℝ^3 → ℝ` is a smooth manifold submersion (`Manifold.IsSubmersion`). -/
theorem isSubmersion_f3 (p : Polynomial ℝ) :
    Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ (f3 p) :=
  (TauCeti.submersion_iff_split_mfderiv (contMDiff_f3 p) (by simp)).mpr fun w ↦
    TauCeti.isDiffSubmersionAt_iff_isRegularPoint.mpr (isRegularPoint_f3 p w)

/-! ### 3. Intersections of `tildeF⁻¹(c)` with `gamma3` and Transversality -/

/-- A point `w : ℝ^3` lies in `tildeF p ⁻¹' {c} ∩ gamma3` iff `w = (x, 0, 0)` with
`p.eval x + c = 0`. -/
theorem mem_tildeF_preimage_inter_gamma3_iff (p : Polynomial ℝ) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    w ∈ tildeF p ⁻¹' {c} ∩ gamma3 ↔
      ∃ x : ℝ, w = WithLp.toLp 2 ![x, 0, 0] ∧ p.eval x + c = 0 := by
  constructor
  · rintro ⟨hwc, hw1, hw2⟩
    refine ⟨w 0, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [hw1, hw2]
    · have h : w 1 - p.eval (w 0) = c := hwc
      rw [hw1] at h
      linarith
  · rintro ⟨x, rfl, hx⟩
    refine ⟨?_, by simp, by simp⟩
    change 0 - p.eval x = c
    linarith

/-- For an admissible polynomial `p` and `c ∈ (-ε, ε)`, `tildeF p ⁻¹' {c} ∩ gamma3` has
cardinality `3`. -/
theorem tildeF_inter_gamma3_ncard {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ ε > 0, ε ≤ |p.eval 0| ∧ ∀ c ∈ Set.Ioo (-ε) ε,
      (tildeF p ⁻¹' {c} ∩ gamma3).Finite ∧ (tildeF p ⁻¹' {c} ∩ gamma3).ncard = 3 := by
  obtain ⟨ε, hε, hε0, _, _, hroots⟩ := hp.exists_eps_three_roots
  refine ⟨ε, hε, hε0, fun c hc ↦ ?_⟩
  obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hxset, _⟩ := hroots c hc
  let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₁, 0, 0]
  let q₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₂, 0, 0]
  let q₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₃, 0, 0]
  have heq : tildeF p ⁻¹' {c} ∩ gamma3 = {q₁, q₂, q₃} := by
    ext w
    rw [mem_tildeF_preimage_inter_gamma3_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl, hx⟩
      have hmem : x ∈ ({x₁, x₂, x₃} : Set ℝ) := hxset ▸ hx
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨x₁, rfl, show x₁ ∈ {x : ℝ | p.eval x + c = 0} from hxset.symm ▸ by simp⟩
      · exact ⟨x₂, rfl, show x₂ ∈ {x : ℝ | p.eval x + c = 0} from hxset.symm ▸ by simp⟩
      · exact ⟨x₃, rfl, show x₃ ∈ {x : ℝ | p.eval x + c = 0} from hxset.symm ▸ by simp⟩
  have h12 : q₁ ≠ q₂ := fun h ↦
    hx₁₂.ne (by simpa [q₁, q₂] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h)
  have h13 : q₁ ≠ q₃ := fun h ↦
    (hx₁₂.trans hx₂₃).ne
      (by simpa [q₁, q₃] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h)
  have h23 : q₂ ≠ q₃ := fun h ↦
    hx₂₃.ne (by simpa [q₂, q₃] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h)
  rw [heq]
  refine ⟨by simp, ?_⟩
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]) ((Set.finite_singleton q₃).insert q₂),
    Set.ncard_insert_of_notMem (by simp [h23]) (Set.finite_singleton q₃),
    Set.ncard_singleton]

/-- Transversality of `ker (fderiv ℝ (tildeF p) (x, 0, 0))` and `span {(1, 0, 0)}` in `ℝ^3` is
equivalent to `p.derivative.eval x ≠ 0`. -/
theorem transversal_tildeF_gamma3_iff (p : Polynomial ℝ) (x : ℝ) :
    LinearMap.ker (fderiv ℝ (tildeF p) (WithLp.toLp 2 ![x, 0, 0]) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ⊔
        Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} = ⊤ ↔
      p.derivative.eval x ≠ 0 := by
  have hfderiv : fderiv ℝ (tildeF p) (WithLp.toLp 2 ![x, 0, 0]) =
      coordProj3 1 - p.derivative.eval x • coordProj3 0 := by
    simpa using (hasFDerivAt_tildeF p (WithLp.toLp 2 ![x, 0, 0])).fderiv
  rw [hfderiv]
  set e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  set L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (coordProj3 1 - p.derivative.eval x • coordProj3 0).toLinearMap
  have hLe0 : L e0 = -p.derivative.eval x := by simp [L, e0, coordProj3]
  constructor
  · intro htop hd
    have he0_mem : e0 ∈ LinearMap.ker L := by simp [LinearMap.mem_ker, hLe0, hd]
    have hsup : LinearMap.ker L ⊔ Submodule.span ℝ {e0} = LinearMap.ker L :=
      sup_of_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr he0_mem)
    rw [htop] at hsup
    have he1_ker : WithLp.toLp 2 ![0, (1 : ℝ), 0] ∈ LinearMap.ker L := by
      rw [← hsup]; trivial
    have h1 : L (WithLp.toLp 2 ![0, (1 : ℝ), 0]) = 1 := by simp [L, coordProj3]
    rw [LinearMap.mem_ker, h1] at he1_ker
    exact one_ne_zero he1_ker
  · intro hd
    have hLe0_ne : L e0 ≠ 0 := by simpa [hLe0] using neg_ne_zero.mpr hd
    rw [Submodule.eq_top_iff']
    intro v
    rw [Submodule.mem_sup]
    refine ⟨v - (L v / L e0) • e0, ?_, (L v / L e0) • e0,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
      sub_add_cancel v _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLe0_ne, sub_self]

/-- At any point `w₀ : {w : ℝ^3 // tildeF p w = c}`, the tangent space of the regular level
submanifold `{w // tildeF p w = c}` (identified with ambient `ℝ^3` via
`NormedSpace.fromTangentSpace`) coincides with `(fderiv ℝ (tildeF p) w₀.1).ker`. -/
theorem range_mfderiv_tildeF_level (p : Polynomial ℝ) (c : ℝ) :
    let _ := TauCeti.regularLevelChartedSpace (n := 2)
      (fun x _ ↦ ((contMDiff_tildeF p) x).of_le (by simp))
      (isRegularValue_tildeF p c) (by simp)
    ∀ w₀ : {w : EuclideanSpace ℝ (Fin 3) // tildeF p w = c},
      Submodule.map (NormedSpace.fromTangentSpace w₀.1).toLinearMap
          (LinearMap.range
            (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (Subtype.val :
                {w : EuclideanSpace ℝ (Fin 3) // tildeF p w = c} →
                  EuclideanSpace ℝ (Fin 3)) w₀ :
              TangentSpace 𝓘(ℝ, Fin 2 → ℝ) w₀ →ₗ[ℝ]
                TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) w₀.1)) =
        LinearMap.ker (fderiv ℝ (tildeF p) w₀.1 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) := by
  intro inst w₀
  let _ := inst
  have h1 := TauCeti.range_mfderiv_coe_regularLevel (n := 2)
    (fun x _ ↦ ((contMDiff_tildeF p) x).of_le (by simp))
    (isRegularValue_tildeF p c) (by simp) w₀
  rw [h1, mfderiv_eq_fderiv]
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h0 : (NormedSpace.fromTangentSpace (tildeF p w₀.1)).symm
        (fderiv ℝ (tildeF p) w₀.1 ((NormedSpace.fromTangentSpace w₀.1) u)) = 0 := hu
    exact (NormedSpace.fromTangentSpace (tildeF p w₀.1)).symm.injective (by rw [map_zero]; exact h0)
  · intro hv
    refine ⟨(NormedSpace.fromTangentSpace w₀.1).symm v, ?_, by simp⟩
    rw [ContinuousLinearEquiv.apply_symm_apply, hv, map_zero]

/-- For `c ∈ (-ε, ε) \ {0}`, every intersection of `tildeF p ⁻¹' {c}` with `gamma3` is
transversal. -/
theorem transversal_tildeF_gamma3_of_ne_zero {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ ε > 0, ε ≤ |p.eval 0| ∧ ∀ c ∈ Set.Ioo (-ε) ε, c ≠ 0 →
      ∀ w ∈ tildeF p ⁻¹' {c} ∩ gamma3,
        LinearMap.ker (fderiv ℝ (tildeF p) w : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ⊔
          Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} = ⊤ := by
  obtain ⟨ε, hε, hε0, _, _, hroots⟩ := hp.exists_eps_three_roots
  refine ⟨ε, hε, hε0, fun c hc hc0 w hw ↦ ?_⟩
  obtain ⟨x, rfl, hpx⟩ := (mem_tildeF_preimage_inter_gamma3_iff p c w).mp hw
  obtain ⟨x₁, x₂, x₃, _, _, _, hxset, hderivs⟩ := hroots c hc
  obtain ⟨hd₁, hd₂, hd₃⟩ := hderivs hc0
  have hxmem : x ∈ ({x₁, x₂, x₃} : Set ℝ) := hxset ▸ hpx
  rw [transversal_tildeF_gamma3_iff]
  rcases hxmem with rfl | rfl | rfl <;> assumption

/-- At `(xm, 0, 0)`, `gamma3` is tangent to `tildeF p ⁻¹' {0}` and not transversal. -/
theorem tangent_tildeF_zero_xm {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} ≤
        LinearMap.ker (fderiv ℝ (tildeF p) (WithLp.toLp 2 ![xm, 0, 0]) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ∧
      LinearMap.ker (fderiv ℝ (tildeF p) (WithLp.toLp 2 ![xm, 0, 0]) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ⊔
        Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} ≠ ⊤ := by
  constructor
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
      (hasFDerivAt_tildeF p _).fderiv]
    simp [coordProj3, hp.derivative_eval_xm]
  · rw [ne_eq, transversal_tildeF_gamma3_iff, not_not]
    exact hp.derivative_eval_xm

/-- At `(xM, 0, 0)`, `gamma3` is tangent to `tildeF p ⁻¹' {0}` and not transversal. -/
theorem tangent_tildeF_zero_xM {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} ≤
        LinearMap.ker (fderiv ℝ (tildeF p) (WithLp.toLp 2 ![xM, 0, 0]) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ∧
      LinearMap.ker (fderiv ℝ (tildeF p) (WithLp.toLp 2 ![xM, 0, 0]) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ⊔
        Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} ≠ ⊤ := by
  constructor
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
      (hasFDerivAt_tildeF p _).fderiv]
    simp [coordProj3, hp.derivative_eval_xM]
  · rw [ne_eq, transversal_tildeF_gamma3_iff, not_not]
    exact hp.derivative_eval_xM

/-- At `(xb, 0, 0)`, `tildeF p ⁻¹' {0}` meets `gamma3` transversally when
`p.derivative.eval xb ≠ 0`. -/
theorem transversal_tildeF_zero_xb (p : Polynomial ℝ) (xb : ℝ) (hxb : p.derivative.eval xb ≠ 0) :
    LinearMap.ker (fderiv ℝ (tildeF p) (WithLp.toLp 2 ![xb, 0, 0]) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ⊔
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} = ⊤ :=
  (transversal_tildeF_gamma3_iff p xb).mpr hxb

/-- For `concretePoly`, `tildeF concretePoly ⁻¹' {0}` meets `gamma3` transversally
at `(2, 0, 0)`. -/
theorem transversal_tildeF_zero_concretePoly :
    LinearMap.ker (fderiv ℝ (tildeF concretePoly) (WithLp.toLp 2 ![2, 0, 0]) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ⊔
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} = ⊤ :=
  transversal_tildeF_zero_xb concretePoly 2
    (by rw [derivative_eval_two_concretePoly]; exact one_ne_zero)

/-- Counterexample in `ℝ^3`: `erratumPoly` satisfies `IsAdmissibleBifurcationPoly` at
`(3, 2, 1)`, yet `tildeF erratumPoly ⁻¹' {0}` does not meet `gamma3` transversally at
`(2, 0, 0)`. -/
theorem not_transversal_tildeF_zero_erratumPoly :
    LinearMap.ker (fderiv ℝ (tildeF erratumPoly) (WithLp.toLp 2 ![2, 0, 0]) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ⊔
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} ≠ ⊤ := by
  rw [ne_eq, transversal_tildeF_gamma3_iff, not_not]
  exact derivative_eval_two_erratumPoly

/-- Formal refutation of the unqualified transversality claim for `tildeF⁻¹(0) ∩ Γ` at
`(xb, 0, 0)` (`arXiv:2508.01104`, line 127). -/
theorem not_forall_admissible_transversal_tildeF_zero :
    ¬ ∀ (p : Polynomial ℝ) (xm xb xM : ℝ), IsAdmissibleBifurcationPoly p xm xb xM →
      LinearMap.ker (fderiv ℝ (tildeF p) (WithLp.toLp 2 ![xb, 0, 0]) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ⊔
        Submodule.span ℝ {WithLp.toLp 2 ![1, 0, 0]} = ⊤ :=
  fun h ↦ not_transversal_tildeF_zero_erratumPoly (h erratumPoly 3 2 1
    isAdmissibleBifurcationPoly_erratumPoly)

/-! ### 4. Fibers of `f3 p` and `g3 p` for `c ∈ (-ε, ε)` -/

private lemma f3_preimage_eq_of_subset_U3 (p : Polynomial ℝ) {S : Set ℝ}
    (hsub : f3 p ⁻¹' S ⊆ (U3 : Set (EuclideanSpace ℝ (Fin 3)))) :
    f3 p ⁻¹' S = (Subtype.val : U3 → EuclideanSpace ℝ (Fin 3)) '' (T3.symm '' (g3 p ⁻¹' S)) := by
  ext w
  simp only [Set.mem_preimage, Set.mem_image, exists_exists_and_eq_and]
  constructor
  · intro hw
    have hwU : w ∈ U3 := hsub hw
    refine ⟨T3 ⟨w, hwU⟩, ?_, ?_⟩
    · show g3 p (T3 ⟨w, hwU⟩) ∈ S
      rw [← f3_eq_g3_T3 p ⟨w, hwU⟩]
      exact hw
    · simp
  · rintro ⟨v, hv, rfl⟩
    rw [f3_eq_g3_T3 p (T3.symm v), T3.apply_symm_apply]
    exact hv

/-- Decomposition of the fiber `f3 p ⁻¹' {c}` for `|c| < |p.eval 0|` (`arXiv:2508.01104`,
`\eqref{dfr}`): `f3 p ⁻¹' {c}` is disjoint from `gamma3` and equals `T3.symm '' (g3 p ⁻¹' {c})`. -/
theorem f3_preimage_singleton_eq (p : Polynomial ℝ) {c : ℝ} (hc : |c| < |p.eval 0|) :
    f3 p ⁻¹' {c} ∩ gamma3 = ∅ ∧
      f3 p ⁻¹' {c} =
        (Subtype.val : U3 → EuclideanSpace ℝ (Fin 3)) '' (T3.symm '' (g3 p ⁻¹' {c})) := by
  have hdisj : f3 p ⁻¹' {c} ∩ gamma3 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hwc, hwgam⟩
    have hval : f3 p w = -p.eval 0 := f3_mem_gamma3 p hwgam
    have hceq : c = -p.eval 0 := (Set.mem_singleton_iff.mp hwc).symm.trans hval
    rw [hceq, abs_neg] at hc
    exact lt_irrefl _ hc
  have hsub : f3 p ⁻¹' {c} ⊆ (U3 : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro w hw
    by_contra hnot
    have hwgam : w ∈ gamma3 := by simpa [coe_U3] using hnot
    exact Set.notMem_empty w (hdisj ▸ ⟨hw, hwgam⟩)
  exact ⟨hdisj, f3_preimage_eq_of_subset_U3 p hsub⟩

/-- For `ε ≤ |p.eval 0|`, the preimage `f3 p ⁻¹' Set.Ioo (-ε) ε` is disjoint from `gamma3`, hence
contained in `U3`. -/
theorem f3_preimage_Ioo_subset_U3 (p : Polynomial ℝ) {ε : ℝ} (hε0 : ε ≤ |p.eval 0|) :
    f3 p ⁻¹' Set.Ioo (-ε) ε ⊆ (U3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro w hw
  by_contra hnot
  have hgam : w ∈ gamma3 := by simpa [coe_U3] using hnot
  have hval : f3 p w = -p.eval 0 := f3_mem_gamma3 p hgam
  have habs : |f3 p w| < ε := abs_lt.mpr hw
  rw [hval, abs_neg] at habs
  linarith

/-- For `ε ≤ |p.eval 0|`, the preimage `f3 p ⁻¹' Set.Ioo (-ε) ε` equals
`T3.symm '' (g3 p ⁻¹' Set.Ioo (-ε) ε)` (`arXiv:2508.01104`, `\eqref{dfr}`). -/
theorem f3_preimage_Ioo_eq (p : Polynomial ℝ) {ε : ℝ} (hε0 : ε ≤ |p.eval 0|) :
    f3 p ⁻¹' Set.Ioo (-ε) ε =
      (Subtype.val : U3 → EuclideanSpace ℝ (Fin 3)) '' (T3.symm '' (g3 p ⁻¹' Set.Ioo (-ε) ε)) :=
  f3_preimage_eq_of_subset_U3 p (f3_preimage_Ioo_subset_U3 p hε0)

private noncomputable def threePunctures2D (x₁ x₂ x₃ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![x₁, 0], WithLp.toLp 2 ![x₂, 0], WithLp.toLp 2 ![x₃, 0]}

private lemma finite_threePunctures2D (x₁ x₂ x₃ : ℝ) : (threePunctures2D x₁ x₂ x₃).Finite := by
  simp [threePunctures2D]

private lemma ncard_threePunctures2D {x₁ x₂ x₃ : ℝ} (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    (threePunctures2D x₁ x₂ x₃).ncard = 3 := by
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, 0]
  let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₂, 0]
  let q₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₃, 0]
  have h12 : q₁ ≠ q₂ := fun h ↦
    hx₁₂.ne (by simpa [q₁, q₂] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
  have h13 : q₁ ≠ q₃ := fun h ↦
    (hx₁₂.trans hx₂₃).ne
      (by simpa [q₁, q₃] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
  have h23 : q₂ ≠ q₃ := fun h ↦
    hx₂₃.ne (by simpa [q₂, q₃] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
  change ({q₁, q₂, q₃} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]) ((Set.finite_singleton q₃).insert q₂),
    Set.ncard_insert_of_notMem (by simp [h23]) (Set.finite_singleton q₃),
    Set.ncard_singleton]

private lemma mem_threePunctures2D_iff {p : Polynomial ℝ} {c x₁ x₂ x₃ : ℝ}
    (hxset : {x : ℝ | p.eval x + c = 0} = {x₁, x₂, x₃}) (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ puncturedOpens (threePunctures2D x₁ x₂ x₃) (finite_threePunctures2D x₁ x₂ x₃) ↔
      (p.eval (u 0) + c) ^ 2 + u 1 ^ 2 ≠ 0 := by
  rw [mem_puncturedOpens_iff, threePunctures2D]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have hsq : (p.eval (u 0) + c) ^ 2 + u 1 ^ 2 ≠ 0 ↔ p.eval (u 0) + c ≠ 0 ∨ u 1 ≠ 0 := by
    constructor
    · intro hne
      by_contra hnot
      rw [not_or, not_ne_iff, not_ne_iff] at hnot
      simp [hnot.1, hnot.2] at hne
    · rintro (h | h) <;> positivity
  rw [hsq]
  have hxiff : p.eval (u 0) + c = 0 ↔ u 0 = x₁ ∨ u 0 = x₂ ∨ u 0 = x₃ := by
    have hmem : u 0 ∈ {x : ℝ | p.eval x + c = 0} ↔ u 0 ∈ ({x₁, x₂, x₃} : Set ℝ) := by
      rw [hxset]
    simpa [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hu1 : u 1 = 0
    · left
      intro hpx
      rcases hxiff.mp hpx with hu0 | hu0 | hu0
      · exact h1 (by ext i; fin_cases i <;> simp [hu0, hu1])
      · exact h2 (by ext i; fin_cases i <;> simp [hu0, hu1])
      · exact h3 (by ext i; fin_cases i <;> simp [hu0, hu1])
    · exact Or.inr hu1
  · intro hne
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩ <;>
      · have hu0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
        have hu1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu0 hu1
        rcases hne with hpx | hnz
        · exact hpx (hxiff.mpr (by tauto))
        · exact hnz hu1

private noncomputable def diffeomorphG3FiberOfRoots {p : Polynomial ℝ} {c x₁ x₂ x₃ : ℝ}
    (hxset : {x : ℝ | p.eval x + c = 0} = {x₁, x₂, x₃}) :
    let _ := TauCeti.regularLevelChartedSpace (n := 2)
      (fun x _ ↦ ((contMDiff_g3 p) x).of_le (by simp))
      (isRegularValue_g3 p c) (by simp)
    {w : U3 // g3 p w = c} ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      puncturedOpens (threePunctures2D x₁ x₂ x₃) (finite_threePunctures2D x₁ x₂ x₃) :=
  let _ := TauCeti.regularLevelChartedSpace (n := 2)
    (fun x _ ↦ ((contMDiff_g3 p) x).of_le (by simp))
    (isRegularValue_g3 p c) (by simp)
  let U := puncturedOpens (threePunctures2D x₁ x₂ x₃) (finite_threePunctures2D x₁ x₂ x₃)
  have hmemU : ∀ u : U,
      WithLp.toLp 2 ![u.1 0, p.eval (u.1 0) + c, u.1 1] ∈ U3 := fun u ↦ by
    rw [mem_U3_iff_sq_add_sq_pos]
    exact lt_of_le_of_ne (by positivity) ((mem_threePunctures2D_iff hxset u.1).mp u.2).symm
  (regularLevelDiffeomorphOpensOfMaps (contMDiff_g3 p) (isRegularValue_g3 p c)
    (by simp) U
    (fun u : U ↦ ⟨WithLp.toLp 2 ![u.1 0, p.eval (u.1 0) + c, u.1 1], hmemU u⟩)
    ((TauCeti.ContMDiff.subtypeVal_comp_iff U3 _).mp
      ((contDiff_toLp3 (contDiff_coordProj2 0)
        (((contDiff_eval_poly p).comp (contDiff_coordProj2 0)).add contDiff_const)
        (contDiff_coordProj2 1)).contMDiff.comp contMDiff_subtype_val))
    (fun w : U3 ↦ WithLp.toLp 2 ![w.1 0, w.1 2])
    ((contDiff_toLp2 (contDiff_coordProj3 0) (contDiff_coordProj3 2)).contMDiff.comp
      contMDiff_subtype_val)
    (fun u ↦ by simp [g3_apply])
    (fun w hw ↦ by
      rw [mem_threePunctures2D_iff hxset]
      have hy : w.1 1 = p.eval (w.1 0) + c := sub_eq_iff_eq_add'.mp hw
      have hwpos := mem_U3_iff_sq_add_sq_pos.mp w.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hy]
      exact hwpos.ne')
    (fun u ↦ by ext i; fin_cases i <;> simp)
    (fun w hw ↦ by
      apply Subtype.ext
      have hy : w.1 1 = p.eval (w.1 0) + c := sub_eq_iff_eq_add'.mp hw
      ext i
      fin_cases i <;> simp [hy])).symm

private noncomputable def diffeomorphF3FiberOfRoots {p : Polynomial ℝ} {c x₁ x₂ x₃ : ℝ}
    (hsub : f3 p ⁻¹' {c} ⊆ (U3 : Set (EuclideanSpace ℝ (Fin 3))))
    (hxset : {x : ℝ | p.eval x + c = 0} = {x₁, x₂, x₃}) :
    let _ := TauCeti.regularLevelChartedSpace (n := 2)
      (fun x _ ↦ ((contMDiff_f3 p) x).of_le (by simp))
      (isRegularValue_f3 p c) (by simp)
    {w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} ≃ₘ^∞⟮
      𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      puncturedOpens (threePunctures2D x₁ x₂ x₃) (finite_threePunctures2D x₁ x₂ x₃) :=
  let _ := TauCeti.regularLevelChartedSpace (n := 2)
    (fun x _ ↦ ((contMDiff_f3 p) x).of_le (by simp))
    (isRegularValue_f3 p c) (by simp)
  let U := puncturedOpens (threePunctures2D x₁ x₂ x₃) (finite_threePunctures2D x₁ x₂ x₃)
  let φ : U → EuclideanSpace ℝ (Fin 3) := fun u ↦
    WithLp.toLp 2 ![u.1 0 / ((p.eval (u.1 0) + c) ^ 2 + u.1 1 ^ 2),
      p.eval (u.1 0) + c, u.1 1]
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun w ↦
    WithLp.toLp 2 ![w 0 * (w 1 ^ 2 + w 2 ^ 2), w 2]
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ := by
    intro u
    have hden : ContDiffAt ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (p.eval (z 0) + c) ^ 2 + z 1 ^ 2) u.1 :=
      ((((contDiff_eval_poly p).comp (contDiff_coordProj2 0)).add contDiff_const).pow 2 |>.add
        ((contDiff_coordProj2 1).pow 2)).contDiffAt
    have h0 : ContDiffAt ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / ((p.eval (z 0) + c) ^ 2 + z 1 ^ 2)) u.1 :=
      (contDiff_coordProj2 0).contDiffAt.div hden
        ((mem_threePunctures2D_iff hxset u.1).mp u.2)
    have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ p.eval (z 0) + c) u.1 :=
      (((contDiff_eval_poly p).comp (contDiff_coordProj2 0)).add contDiff_const).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) u.1 :=
      (contDiff_coordProj2 1).contDiffAt
    have hpi : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
          ![z 0 / ((p.eval (z 0) + c) ^ 2 + z 1 ^ 2), p.eval (z 0) + c, z 1]) u.1 := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp u.1
        (contDiffAt_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    exact hpi.contMDiffAt.comp u (contMDiff_subtype_val u)
  have hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ :=
    (contDiff_toLp2
      ((contDiff_coordProj3 0).mul
        (((contDiff_coordProj3 1).pow 2).add ((contDiff_coordProj3 2).pow 2)))
      (contDiff_coordProj3 2)).contMDiff
  (regularLevelDiffeomorphOpensOfMaps (contMDiff_f3 p) (isRegularValue_f3 p c)
    (by simp) U φ hφ ψ hψ
    (fun u ↦ by
      have hden := (mem_threePunctures2D_iff hxset u.1).mp u.2
      have h0 : (φ u) 0 = u.1 0 / ((p.eval (u.1 0) + c) ^ 2 + u.1 1 ^ 2) := rfl
      have h1 : (φ u) 1 = p.eval (u.1 0) + c := rfl
      have h2 : (φ u) 2 = u.1 1 := rfl
      rw [f3_apply, h0, h1, h2, div_mul_cancel₀ _ hden]
      ring)
    (fun w hw ↦ by
      rw [mem_threePunctures2D_iff hxset]
      have hwU : w ∈ U3 := hsub (show f3 p w = c from hw)
      have hsq : w 1 ^ 2 + w 2 ^ 2 ≠ 0 := sq_add_sq_ne_zero_of_mem_U3 hwU
      have hy : w 1 = p.eval (w 0 * (w 1 ^ 2 + w 2 ^ 2)) + c :=
        sub_eq_iff_eq_add'.mp hw
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hy]
      exact hsq)
    (fun u ↦ by
      have hden := (mem_threePunctures2D_iff hxset u.1).mp u.2
      ext i
      fin_cases i
      · simp [ψ, φ, div_mul_cancel₀ _ hden]
      · simp [ψ, φ])
    (fun w hw ↦ by
      have hwU : w ∈ U3 := hsub (show f3 p w = c from hw)
      have hsq : w 1 ^ 2 + w 2 ^ 2 ≠ 0 := sq_add_sq_ne_zero_of_mem_U3 hwU
      have hy : w 1 = p.eval (w 0 * (w 1 ^ 2 + w 2 ^ 2)) + c :=
        sub_eq_iff_eq_add'.mp hw
      ext i
      fin_cases i
      · simp [φ, ψ, ← hy, mul_div_cancel_right₀ _ hsq]
      · change p.eval (w 0 * (w 1 ^ 2 + w 2 ^ 2)) + c = w 1
        exact hy.symm
      · simp [φ, ψ])).symm

/-- Every level `{w : ℝ^3 // f3 p w = c}` is a `C^∞` manifold of dimension `2` under
`TauCeti.regularLevelChartedSpace`. -/
theorem isManifold_f3_fiber (p : Polynomial ℝ) (c : ℝ) :
    let _ := TauCeti.regularLevelChartedSpace (n := 2)
      (fun x _ ↦ ((contMDiff_f3 p) x).of_le (by simp))
      (isRegularValue_f3 p c) (by simp)
    IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ {w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} :=
  TauCeti.isManifold_regularLevel (by simp)
    (fun x _ ↦ contMDiff_f3 p x) (isRegularValue_f3 p c) (by simp)

/-- For an admissible polynomial `p`, there exists `ε > 0` such that every fiber of `g3 p` over
`c ∈ (-ε, ε)` is `C^∞` diffeomorphic to `canonicalPuncturedPlane`. -/
theorem nonempty_diffeomorph_g3_fiber_canonicalPuncturedPlane {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ ε > 0, ε ≤ |p.eval 0| ∧ ∀ c ∈ Set.Ioo (-ε) ε,
      let _ := TauCeti.regularLevelChartedSpace (n := 2)
        (fun x _ ↦ ((contMDiff_g3 p) x).of_le (by simp))
        (isRegularValue_g3 p c) (by simp)
      Nonempty ({w : U3 // g3 p w = c} ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
        canonicalPuncturedPlane) := by
  obtain ⟨ε, hε, hε0, _, _, hroots⟩ := hp.exists_eps_three_roots
  refine ⟨ε, hε, hε0, fun c hc ↦ ?_⟩
  intro _
  obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hxset, _⟩ := hroots c hc
  obtain ⟨Φ⟩ := nonempty_diffeomorph_canonicalPuncturedPlane
    (finite_threePunctures2D x₁ x₂ x₃) (ncard_threePunctures2D hx₁₂ hx₂₃)
  exact ⟨(diffeomorphG3FiberOfRoots hxset).trans Φ⟩

/-- For an admissible polynomial `p`, there exists `ε > 0` such that for every `c ∈ (-ε, ε)`:
(1) `f3 p ⁻¹' (-ε, ε) ⊆ U3`; (2) `{w : ℝ^3 // f3 p w = c}` is `C^∞` diffeomorphic to
`canonicalPuncturedPlane` and connected; and (3) any two fibers over `(-ε, ε)` are mutually
`C^∞` diffeomorphic. -/
theorem fibers_f3_over_Ioo {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ ε > 0, ε ≤ |p.eval 0| ∧
      f3 p ⁻¹' Set.Ioo (-ε) ε ⊆ (U3 : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∀ c ∈ Set.Ioo (-ε) ε,
        let _ := TauCeti.regularLevelChartedSpace (n := 2)
          (fun x _ ↦ ((contMDiff_f3 p) x).of_le (by simp))
          (isRegularValue_f3 p c) (by simp)
        ConnectedSpace {w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} ∧
        Nonempty ({w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} ≃ₘ^∞⟮
          𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ canonicalPuncturedPlane) ∧
        ∀ c' ∈ Set.Ioo (-ε) ε,
          let _ := TauCeti.regularLevelChartedSpace (n := 2)
            (fun x _ ↦ ((contMDiff_f3 p) x).of_le (by simp))
            (isRegularValue_f3 p c') (by simp)
          Nonempty ({w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} ≃ₘ^∞⟮
            𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯
            {w : EuclideanSpace ℝ (Fin 3) // f3 p w = c'}) := by
  obtain ⟨ε, hε, hε0, _, _, hroots⟩ := hp.exists_eps_three_roots
  have hpre_Ioo : f3 p ⁻¹' Set.Ioo (-ε) ε ⊆ (U3 : Set (EuclideanSpace ℝ (Fin 3))) :=
    f3_preimage_Ioo_subset_U3 p hε0
  have hfib : ∀ c ∈ Set.Ioo (-ε) ε,
      let _ := TauCeti.regularLevelChartedSpace (n := 2)
        (fun x _ ↦ ((contMDiff_f3 p) x).of_le (by simp))
        (isRegularValue_f3 p c) (by simp)
      Nonempty ({w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} ≃ₘ^∞⟮
        𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ canonicalPuncturedPlane) := by
    intro c hc _
    obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hxset, _⟩ := hroots c hc
    have hsub : f3 p ⁻¹' {c} ⊆ (U3 : Set (EuclideanSpace ℝ (Fin 3))) :=
      fun _ hw ↦ hpre_Ioo (show f3 p _ ∈ Set.Ioo (-ε) ε by rw [hw]; exact hc)
    obtain ⟨Φ⟩ := nonempty_diffeomorph_canonicalPuncturedPlane
      (finite_threePunctures2D x₁ x₂ x₃) (ncard_threePunctures2D hx₁₂ hx₂₃)
    exact ⟨(diffeomorphF3FiberOfRoots hsub hxset).trans Φ⟩
  refine ⟨ε, hε, hε0, hpre_Ioo, fun c hc ↦ ?_⟩
  intro _
  obtain ⟨e₁⟩ := hfib c hc
  have hconn : ConnectedSpace {w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} :=
    (Homeomorph.connectedSpace_iff e₁.toHomeomorph).mpr connectedSpace_canonicalPuncturedPlane
  refine ⟨hconn, ⟨e₁⟩, fun c' hc' ↦ ?_⟩
  intro _
  obtain ⟨e₂⟩ := hfib c' hc'
  exact ⟨e₁.trans e₂.symm⟩

/-! ### 5. Bifurcation at `0` via Loop Contraction and Headline Theorems -/

private lemma mem_Ioo_convex {a b x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (s : unitInterval) : (1 - (s : ℝ)) * x + (s : ℝ) * y ∈ Set.Ioo a b := by
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  have hlt1 : 0 < (1 - (s : ℝ)) * (x - a) + (s : ℝ) * (y - a) := by
    by_cases hs : (s : ℝ) = 0
    · simp only [hs, sub_zero, one_mul, zero_mul, add_zero]
      linarith [hx.1]
    · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs)
      exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 (sub_pos.mpr hx.1).le)
        (mul_pos hsp (sub_pos.mpr hy.1))
  have hlt2 : 0 < (1 - (s : ℝ)) * (b - x) + (s : ℝ) * (b - y) := by
    by_cases hs : (s : ℝ) = 0
    · simp only [hs, sub_zero, one_mul, zero_mul, add_zero]
      linarith [hx.2]
    · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs)
      exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 (sub_pos.mpr hx.2).le)
        (mul_pos hsp (sub_pos.mpr hy.2))
  exact ⟨by linarith, by linarith⟩

/-- For an admissible polynomial `p`, `0` is a bifurcation value of `g3 p = tildeF p|_{U3}`. -/
theorem zero_mem_bifurcationSet_g3 {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    (0 : ℝ) ∈ bifurcationSet (g3 p) := by
  obtain ⟨r, hr, hxm_pos⟩ := hp.exists_xm_pos_neighborhood
  let V : Set U3 := {w : U3 | w.1 0 ∈ Set.Ioo (xm - r) (xm + r)}
  have hV : IsOpen V :=
    isOpen_Ioo.preimage ((coordProj3 0).continuous.comp continuous_subtype_val)
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let x₀ : unitInterval → ℝ := fun t ↦ xm + ρ * Real.cos (2 * π * t)
  let z₀ : unitInterval → ℝ := fun t ↦ ρ * Real.sin (2 * π * t)
  have hx₀_Ioo : ∀ t : unitInterval, x₀ t ∈ Set.Ioo (xm - r) (xm + r) := fun t ↦ by
    have hcos : |Real.cos (2 * π * t)| ≤ 1 := Real.abs_cos_le_one _
    have hbd : |ρ * Real.cos (2 * π * t)| ≤ ρ := by
      simpa [abs_mul, abs_of_pos hρ] using mul_le_of_le_one_right hρ.le hcos
    obtain ⟨h1, h2⟩ := abs_le.mp hbd
    dsimp only [x₀, ρ] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hγ₀_U3 : ∀ t : unitInterval,
      WithLp.toLp 2 ![x₀ t, p.eval (x₀ t), z₀ t] ∈ U3 := fun t ↦ by
    rw [mem_U3_iff]
    by_cases hz : z₀ t = 0
    · left
      have hsin : Real.sin (2 * π * t) = 0 := (mul_eq_zero.mp hz).resolve_left hρ.ne'
      have hcos2 := Real.cos_sq_add_sin_sq (2 * π * t)
      rw [hsin, zero_pow two_ne_zero, add_zero] at hcos2
      have hcos_ne : Real.cos (2 * π * t) ≠ 0 := fun h ↦ by simp [h] at hcos2
      have hne_xm : x₀ t ≠ xm := by
        dsimp [x₀]
        exact fun h ↦ hcos_ne ((mul_eq_zero.mp (by linarith)).resolve_left hρ.ne')
      exact fun hp0 ↦ hne_xm ((hxm_pos (x₀ t) (hx₀_Ioo t)).2.mp hp0)
    · exact Or.inr hz
  have hx₀_cont : Continuous x₀ := by dsimp [x₀]; fun_prop
  have hz₀_cont : Continuous z₀ := by dsimp [z₀]; fun_prop
  have hγ₀_cont : Continuous (fun t : unitInterval ↦
      (⟨WithLp.toLp 2 ![x₀ t, p.eval (x₀ t), z₀ t], hγ₀_U3 t⟩ : U3)) := by
    refine Continuous.subtype_mk ?_ hγ₀_U3
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact hx₀_cont
    · exact p.differentiable.continuous.comp hx₀_cont
    · exact hz₀_cont
  have hγ₀_0 : (⟨WithLp.toLp 2 ![x₀ 0, p.eval (x₀ 0), z₀ 0], hγ₀_U3 0⟩ : U3) =
      ⟨WithLp.toLp 2 ![xm + ρ, p.eval (xm + ρ), 0], by simpa [x₀, z₀] using hγ₀_U3 0⟩ := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [x₀, z₀]
  have hγ₀_1 : (⟨WithLp.toLp 2 ![x₀ 1, p.eval (x₀ 1), z₀ 1], hγ₀_U3 1⟩ : U3) =
      ⟨WithLp.toLp 2 ![xm + ρ, p.eval (xm + ρ), 0], by simpa [x₀, z₀] using hγ₀_U3 0⟩ := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [x₀, z₀]
  let w₀ : {w : U3 // g3 p w = 0} :=
    ⟨⟨WithLp.toLp 2 ![xm + ρ, p.eval (xm + ρ), 0], by simpa [x₀, z₀] using hγ₀_U3 0⟩, by
      simp [g3_apply]⟩
  let γ₀ : Path w₀ w₀ :=
    { toFun := fun t ↦ ⟨⟨WithLp.toLp 2 ![x₀ t, p.eval (x₀ t), z₀ t], hγ₀_U3 t⟩, by
        simp [g3_apply]⟩
      continuous_toFun := hγ₀_cont.subtype_mk (fun t ↦ by simp [g3_apply])
      source' := Subtype.ext hγ₀_0
      target' := Subtype.ext hγ₀_1 }
  have hγ₀_V : ∀ t, (γ₀ t).1 ∈ V := fun t ↦ by
    dsimp only [V, γ₀]
    exact hx₀_Ioo t
  let ζ : {w : U3 // g3 p w = 0} → ℂ := fun w ↦
    ((w.1.1 0 - xm : ℝ) : ℂ) + (w.1.1 2 : ℝ) * Complex.I
  have hζ_ne : ∀ w : {w : U3 // g3 p w = 0}, ζ w ≠ 0 := by
    intro w hzw
    have hre : w.1.1 0 - xm = 0 := by simpa [ζ] using congrArg Complex.re hzw
    have him : w.1.1 2 = 0 := by simpa [ζ] using congrArg Complex.im hzw
    have hx : w.1.1 0 = xm := sub_eq_zero.mp hre
    have hw1 : w.1.1 1 = 0 := by
      have hg : w.1.1 1 - p.eval (w.1.1 0) = 0 := w.2
      rw [hx, hp.eval_xm, sub_zero] at hg
      exact hg
    rcases mem_U3_iff.mp w.1.2 with h | h
    · exact h hw1
    · exact h him
  let π₀ : C({w : U3 // g3 p w = 0}, Circle) :=
    { toFun := fun w ↦ ⟨ζ w / ‖ζ w‖, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr (hζ_ne w))])⟩
      continuous_toFun := Continuous.subtype_mk
        ((by dsimp [ζ]; fun_prop : Continuous ζ).div
          (Complex.continuous_ofReal.comp (by dsimp [ζ]; fun_prop : Continuous ζ).norm)
          fun w ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hζ_ne w))) _ }
  have hdeg : Circle.degree (γ₀.map π₀.continuous) ≠ 0 := by
    have hpow := Circle.degree_eq_of_forall_eq_pow (γ₀.map π₀.continuous)
      (a := ρ) (b := ρ) (mul_pos hρ hρ) 1 (fun t ↦ by
        rw [Path.map_coe, Function.comp_apply]
        change ζ (γ₀ t) / (‖ζ (γ₀ t)‖ : ℂ) = _
        have h0 : (γ₀ t).1.1 0 = x₀ t := rfl
        have h2 : (γ₀ t).1.1 2 = z₀ t := rfl
        simp only [ζ, h0, h2, x₀, z₀, add_sub_cancel_left, pow_one])
    rw [hpow]
    exact one_ne_zero
  refine zero_mem_bifurcationSet_of_loop_contractible (g3 p) hV γ₀ hγ₀_V π₀ hdeg one_pos ?_
  intro c hc γc hγc_loop hγc_prop
  have hc_pos : 0 < c := hc.1
  let hx_st : unitInterval × unitInterval → ℝ := fun q ↦
    (1 - (q.1 : ℝ)) * ((γc q.2).1 0) + (q.1 : ℝ) * xm
  let hz_st : unitInterval × unitInterval → ℝ := fun q ↦
    (1 - (q.1 : ℝ)) * ((γc q.2).1 2)
  have hx_st_Ioo : ∀ q, hx_st q ∈ Set.Ioo (xm - r) (xm + r) := fun q ↦
    mem_Ioo_convex (hγc_prop q.2).1 ⟨by linarith, by linarith⟩ q.1
  have hy_st_pos : ∀ q, 0 < p.eval (hx_st q) + c := fun q ↦
    add_pos_of_nonneg_of_pos (hxm_pos (hx_st q) (hx_st_Ioo q)).1 hc_pos
  have hH_U3 : ∀ q : unitInterval × unitInterval,
      WithLp.toLp 2 ![hx_st q, p.eval (hx_st q) + c, hz_st q] ∈ U3 := fun q ↦
    (mem_U3_iff.mpr (Or.inl (hy_st_pos q).ne'))
  let y₁ : U3 := ⟨WithLp.toLp 2 ![xm, c, 0], mem_U3_iff.mpr (Or.inl hc_pos.ne')⟩
  let H : C(unitInterval × unitInterval, U3) :=
    { toFun := fun q ↦ ⟨WithLp.toLp 2 ![hx_st q, p.eval (hx_st q) + c, hz_st q], hH_U3 q⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ hH_U3
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
        have hx_cont : Continuous hx_st := by dsimp [hx_st]; fun_prop
        have hz_cont : Continuous hz_st := by dsimp [hz_st]; fun_prop
        fin_cases i
        · exact hx_cont
        · exact (p.differentiable.continuous.comp hx_cont).add continuous_const
        · exact hz_cont }
  refine ⟨y₁, H, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun q ↦ ?_⟩
  · apply Subtype.ext
    have hy0 : (γc t).1 1 = p.eval ((γc t).1 0) + c :=
      sub_eq_iff_eq_add'.mp (hγc_prop t).2
    ext i; fin_cases i <;> simp [H, hx_st, hz_st, hy0]
  · apply Subtype.ext; ext i; fin_cases i <;> simp [H, y₁, hx_st, hz_st, hp.eval_xm]
  · apply Subtype.ext; ext i; fin_cases i <;> simp [H, hx_st, hz_st, hγc_loop]
  · simp [H, g3_apply]

/-- For an admissible polynomial `p`, `0` is a bifurcation value of `f3 p : ℝ^3 → ℝ`. -/
theorem zero_mem_bifurcationSet_f3 {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    (0 : ℝ) ∈ bifurcationSet (f3 p) := by
  obtain ⟨ε, hε, hε0, _, _, _⟩ := hp.exists_eps_three_roots
  rw [mem_bifurcationSet_iff_of_preimage_subset isOpen_Ioo (by constructor <;> linarith)
    U3 (f3_preimage_Ioo_subset_U3 p hε0) T3.toHomeomorph (fun w ↦ (f3_eq_g3_T3 p w).symm)]
  exact zero_mem_bifurcationSet_g3 hp

/-- **Main construction of Braun–Fernandes (`R^3`)**: for every admissible polynomial `p`,
`f3 p : ℝ^3 → ℝ` is a polynomial submersion with `0 ∈ bifurcationSet (f3 p)` whose fibers over
`(-ε, ε)` are all connected, `C^∞` diffeomorphic to `canonicalPuncturedPlane`, and mutually
`C^∞` diffeomorphic. -/
theorem threeDim_bifurcation_counterexample_of_admissible {p : Polynomial ℝ} {xm xb xM : ℝ}
    (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ (f3 p) ∧
      (∀ c : ℝ, TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) (f3 p) c) ∧
      (0 : ℝ) ∈ bifurcationSet (f3 p) ∧
      ∃ ε > 0, ∀ c ∈ Set.Ioo (-ε) ε,
        let _ := TauCeti.regularLevelChartedSpace (n := 2)
          (fun x _ ↦ ((contMDiff_f3 p) x).of_le (by simp))
          (isRegularValue_f3 p c) (by simp)
        ConnectedSpace {w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} ∧
        Nonempty ({w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} ≃ₘ^∞⟮
          𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ canonicalPuncturedPlane) ∧
        ∀ c' ∈ Set.Ioo (-ε) ε,
          let _ := TauCeti.regularLevelChartedSpace (n := 2)
            (fun x _ ↦ ((contMDiff_f3 p) x).of_le (by simp))
            (isRegularValue_f3 p c') (by simp)
          Nonempty ({w : EuclideanSpace ℝ (Fin 3) // f3 p w = c} ≃ₘ^∞⟮
            𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯
            {w : EuclideanSpace ℝ (Fin 3) // f3 p w = c'}) := by
  obtain ⟨ε, hε, _, _, hfib⟩ := fibers_f3_over_Ioo hp
  exact ⟨isSubmersion_f3 p, isRegularValue_f3 p, zero_mem_bifurcationSet_f3 hp, ε, hε, hfib⟩

/-- **Concrete instantiation** on `concretePoly(x) = (x - 3)^2 * (x - 2) * (x - 1)^2`: verifies
joint satisfiability of the admissibility hypotheses and produces an explicit polynomial submersion
`f3 concretePoly : ℝ^3 → ℝ` with connected, mutually diffeomorphic nearby fibers and `0` in its
bifurcation set. -/
theorem threeDim_bifurcation_counterexample_concretePoly :
    Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ (f3 concretePoly) ∧
      (∀ c : ℝ, TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) (f3 concretePoly) c) ∧
      (0 : ℝ) ∈ bifurcationSet (f3 concretePoly) ∧
      ∃ ε > 0, ∀ c ∈ Set.Ioo (-ε) ε,
        let _ := TauCeti.regularLevelChartedSpace (n := 2)
          (fun x _ ↦ ((contMDiff_f3 concretePoly) x).of_le (by simp))
          (isRegularValue_f3 concretePoly c) (by simp)
        ConnectedSpace {w : EuclideanSpace ℝ (Fin 3) // f3 concretePoly w = c} ∧
        Nonempty ({w : EuclideanSpace ℝ (Fin 3) // f3 concretePoly w = c} ≃ₘ^∞⟮
          𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ canonicalPuncturedPlane) ∧
        ∀ c' ∈ Set.Ioo (-ε) ε,
          let _ := TauCeti.regularLevelChartedSpace (n := 2)
            (fun x _ ↦ ((contMDiff_f3 concretePoly) x).of_le (by simp))
            (isRegularValue_f3 concretePoly c') (by simp)
          Nonempty ({w : EuclideanSpace ℝ (Fin 3) // f3 concretePoly w = c} ≃ₘ^∞⟮
            𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯
            {w : EuclideanSpace ℝ (Fin 3) // f3 concretePoly w = c'}) :=
  threeDim_bifurcation_counterexample_of_admissible isAdmissibleBifurcationPoly_concretePoly

/-- **Existence theorem**: there exists a polynomial function `f : ℝ^3 → ℝ` (realized by
`P : MvPolynomial (Fin 3) ℝ`) that is everywhere a submersion, has `0 ∈ bifurcationSet f`, and
whose fibers over an open neighborhood `(-ε, ε)` of `0` are all connected, `C^∞` diffeomorphic to
`canonicalPuncturedPlane`, and mutually `C^∞` diffeomorphic. -/
theorem exists_polynomial_submersion_R3_connected_fibers :
    ∃ P : MvPolynomial (Fin 3) ℝ,
      let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ MvPolynomial.eval (fun i ↦ w i) P
      ∃ hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ f,
      ∃ hreg : ∀ c : ℝ,
          TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) f c,
        Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ f ∧
        (0 : ℝ) ∈ bifurcationSet f ∧
        ∃ ε > 0, ∀ c ∈ Set.Ioo (-ε) ε,
          let _ := TauCeti.regularLevelChartedSpace (n := 2)
            (fun x _ ↦ (hf x).of_le (by simp)) (hreg c) (by simp)
          ConnectedSpace {w : EuclideanSpace ℝ (Fin 3) // f w = c} ∧
          Nonempty ({w : EuclideanSpace ℝ (Fin 3) // f w = c} ≃ₘ^∞⟮
            𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ canonicalPuncturedPlane) ∧
          ∀ c' ∈ Set.Ioo (-ε) ε,
            let _ := TauCeti.regularLevelChartedSpace (n := 2)
              (fun x _ ↦ (hf x).of_le (by simp)) (hreg c') (by simp)
            Nonempty ({w : EuclideanSpace ℝ (Fin 3) // f w = c} ≃ₘ^∞⟮
              𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯
              {w : EuclideanSpace ℝ (Fin 3) // f w = c'}) := by
  refine ⟨f3MvPoly concretePoly, ?_⟩
  have hfeq : (fun w : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (fun i ↦ w i) (f3MvPoly concretePoly)) =
      f3 concretePoly :=
    funext (eval_f3MvPoly concretePoly)
  change ∃ hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
        (fun w : EuclideanSpace ℝ (Fin 3) ↦
          MvPolynomial.eval (fun i ↦ w i) (f3MvPoly concretePoly)),
    ∃ hreg : ∀ c : ℝ, TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ)
        (fun w : EuclideanSpace ℝ (Fin 3) ↦
          MvPolynomial.eval (fun i ↦ w i) (f3MvPoly concretePoly)) c,
      Manifold.IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
          (fun w : EuclideanSpace ℝ (Fin 3) ↦
            MvPolynomial.eval (fun i ↦ w i) (f3MvPoly concretePoly)) ∧
        (0 : ℝ) ∈ bifurcationSet (fun w : EuclideanSpace ℝ (Fin 3) ↦
            MvPolynomial.eval (fun i ↦ w i) (f3MvPoly concretePoly)) ∧
        ∃ ε > 0, ∀ c ∈ Set.Ioo (-ε) ε, _
  rw [hfeq]
  obtain ⟨hsubm, hreg, hbif, ε, hε, hfib⟩ := threeDim_bifurcation_counterexample_concretePoly
  exact ⟨contMDiff_f3 concretePoly, hreg, hsubm, hbif, ε, hε, hfib⟩

end Papers.arxiv_2508_01104
