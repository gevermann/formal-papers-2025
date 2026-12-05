module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Sebastiano Segreto,
   "Generalized Uncertainty Principle theory with a single constraint", arXiv:2511.20440,
   https://arxiv.org/abs/2511.20440, DOI: https://doi.org/10.1142/S021988782650115X. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Manifold.RegularValue.Rank
public import TauCeti.Geometry.Manifold.Submersion.Split
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import TauCeti.Topology.Algebra.UnitaryGroup
public import Papers.arxiv_2511_20440.GUPAlgebra
public import Papers.arxiv_2511_20440.InvariantBundles
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Two-Dimensional Rotationally Invariant GUP Algebra and Symplectic Reduction

Formalization of Subsection 2.1 (`\label{Sec:2-d}`, `main.tex` lines 158–259) of Matteo Bruno and
Sebastiano Segreto, *"Generalized Uncertainty Principle theory with a single constraint"*
(`arXiv:2511.20440`).

## Main declarations

* `Papers.arxiv_2511_20440.configSpace2D` and `Papers.arxiv_2511_20440.phaseSpace2D`:
  punctured configuration space $\mathbb{R}^2 \setminus \{0\}$ and 2D phase space
  $\mathcal{M}_2 = (\mathbb{R}^2 \setminus \{0\}) \times \mathbb{R}^2$.
* `Papers.arxiv_2511_20440.leviCivita2`, `Papers.arxiv_2511_20440.angMom2D`, and
  `Papers.arxiv_2511_20440.maggioreL2D`: 2D Levi-Civita symbol, deformed angular momentum $J$
  (eq. `(2.6)`), and Maggiore noncommutativity matrix $L_{ij} = a(p) J \varepsilon_{ij}$.
* `Papers.arxiv_2511_20440.maggioreTwoForm2D`,
  `Papers.arxiv_2511_20440.maggioreTwoForm2D_isSymplectic`, and
  `Papers.arxiv_2511_20440.gaussianMaggiore_witness`: closedness and symplecticity of $\omega_2$
  (eq. `(2.7)`) under $f \partial_{p_i} f = -a p_i$, instantiated on the Gaussian witness.
* `Papers.arxiv_2511_20440.so2EquivCircle`,
  `Papers.arxiv_2511_20440.so2_action_free_on_phaseSpace2D`, and
  `Papers.arxiv_2511_20440.maggioreTwoForm2D_smul_invariant`: Lie group identification
  $SO(2) \simeq S^1$, smooth proper free action on $\mathcal{M}_2$, and $SO(2)$-invariance.
* `Papers.arxiv_2511_20440.so2Gen`, `Papers.arxiv_2511_20440.so2LieEquiv`,
  `Papers.arxiv_2511_20440.maggioreTwoForm2D_isMomentMap`, and
  `Papers.arxiv_2511_20440.maggiore2D_eq210_repaired`: generator of $\mathfrak{so}(2)$,
  fundamental vector field (eq. `(2.9)`), Hamiltonian moment-map proof, and eq. `(2.10)` repair.
* `Papers.arxiv_2511_20440.angMomOnPhaseSpace2D_mfderivRank_eq_one`,
  `Papers.arxiv_2511_20440.constraintSurface2D`, and
  `Papers.arxiv_2511_20440.mem_constraintSurface2D_iff_collinear`: constant rank $1$ of $J$,
  the 3D embedded submanifold $S_2 = J^{-1}(0)$, and its collinearity characterization.

## Source correspondence

* Subsection 2.1 (`\label{Sec:2-d}`, `main.tex` lines 158–259).

## Formalization Notes

* Eq. `(2.10)` (`main.tex` line 210) prints $dp_1, dp_2$ in place of $dq_1, dq_2$ in the first two
  terms and $+ (a / f^2) p_1 J$ / $+ (a / f^2) p_2 J$ in place of $- (a / f) p_1 J$ /
  $+ (a / f) p_2 J$; formalized as both the sharp repaired identity and an explicit counterexample
  at $f \equiv 1, a \equiv 0$.
-/

public section

open Set Function TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2511_20440

/-! ### 1. Two-dimensional Maggiore GUP algebra and symplectic phase space -/

/-- Punctured 2D configuration space $B_2 = \mathbb{R}^2 \setminus \{0\}$ (`main.tex`, line 174). -/
def configSpace2D : Opens (Fin 2 → ℝ) :=
  ⟨{q | q ≠ 0}, isOpen_ne⟩

@[simp]
lemma mem_configSpace2D (q : Fin 2 → ℝ) : q ∈ configSpace2D ↔ q ≠ 0 := by
  rfl

/-- Punctured 2D phase space $\mathcal{M}_2 = (\mathbb{R}^2 \setminus \{0\}) \times \mathbb{R}^2$
(`main.tex`, line 174). -/
def phaseSpace2D : Opens ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  ⟨{x | x.1 ≠ 0}, isOpen_ne.preimage continuous_fst⟩

@[simp]
lemma mem_phaseSpace2D (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : x ∈ phaseSpace2D ↔ x.1 ≠ 0 := by
  rfl

/-- Two-dimensional Levi-Civita symbol $\varepsilon_{ij}$ (`0 1 ↦ 1`, `1 0 ↦ -1`, diagonal `0`). -/
def leviCivita2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

@[simp] lemma leviCivita2_zero_zero : leviCivita2 0 0 = 0 := by rfl
@[simp] lemma leviCivita2_zero_one : leviCivita2 0 1 = 1 := by rfl
@[simp] lemma leviCivita2_one_zero : leviCivita2 1 0 = -1 := by rfl
@[simp] lemma leviCivita2_one_one : leviCivita2 1 1 = 0 := by rfl

/-- Skew-symmetry $\varepsilon^{\mathsf{T}} = -\varepsilon$ of `leviCivita2`. -/
theorem leviCivita2_transpose : leviCivita2.transpose = -leviCivita2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leviCivita2]

/-- Deformed 2D angular momentum $J(q, p) = f(p)^{-1} (q_0 p_1 - q_1 p_0)$ of eq. `(2.6)`
(`main.tex`, line 172). -/
noncomputable def angMom2D (f : (Fin 2 → ℝ) → ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (f x.2)⁻¹ * (x.1 0 * x.2 1 - x.1 1 * x.2 0)

@[simp]
lemma angMom2D_apply (f : (Fin 2 → ℝ) → ℝ) (q p : Fin 2 → ℝ) :
    angMom2D f (q, p) = (f p)⁻¹ * (q 0 * p 1 - q 1 * p 0) := by
  rfl

/-- Restriction of the deformed angular momentum $J$ to $\mathcal{M}_2$ (`phaseSpace2D`). -/
noncomputable def angMomOnPhaseSpace2D (f : (Fin 2 → ℝ) → ℝ) (x : phaseSpace2D) : ℝ :=
  angMom2D f x.1

@[simp]
lemma angMomOnPhaseSpace2D_apply (f : (Fin 2 → ℝ) → ℝ) (x : phaseSpace2D) :
    angMomOnPhaseSpace2D f x = angMom2D f x.1 := by
  rfl

/-- Noncommutativity matrix $L_{ij}(q, p) = a(p) J(q, p) \varepsilon_{ij}$ of the 2D Maggiore GUP
algebra (`main.tex`, eq. `\eqref{maggiore_algebra}`, line 165). -/
noncomputable def maggioreL2D (a f : (Fin 2 → ℝ) → ℝ)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (a x.2 * angMom2D f x) • leviCivita2

@[simp]
lemma maggioreL2D_apply (a f : (Fin 2 → ℝ) → ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i j : Fin 2) :
    maggioreL2D a f x i j = a x.2 * angMom2D f x * leviCivita2 i j := by
  rfl

/-- Skew-symmetry of `maggioreL2D`. -/
theorem maggioreL2D_transpose (a f : (Fin 2 → ℝ) → ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (maggioreL2D a f x).transpose = -maggioreL2D a f x := by
  rw [maggioreL2D, Matrix.transpose_smul, leviCivita2_transpose, smul_neg]

/-- Fundamental momentum-momentum bracket $\{p_i, p_j\} = 0$ of eq. `\eqref{maggiore_algebra}`. -/
theorem maggiorePoissonBracket_p_p (a f : (Fin 2 → ℝ) → ℝ) (i j : Fin 2)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    gupPoissonBracket (fun y ↦ f y.2) (maggioreL2D a f)
      (fun y ↦ y.2 i) (fun y ↦ y.2 j) x = 0 :=
  gupPoissonBracket_p_p _ _ i j x

/-- Fundamental position-position bracket $\{q_i, q_j\} = a(p) J \varepsilon_{ij}$ of
eq. `\eqref{maggiore_algebra}` (`{q_0, q_1} = a(p) J` for $i = 0, j = 1$). -/
theorem maggiorePoissonBracket_q_q (a f : (Fin 2 → ℝ) → ℝ) (i j : Fin 2)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    gupPoissonBracket (fun y ↦ f y.2) (maggioreL2D a f)
      (fun y ↦ y.1 i) (fun y ↦ y.1 j) x = a x.2 * angMom2D f x * leviCivita2 i j :=
  gupPoissonBracket_q_q _ _ i j x

/-- Off-diagonal specialization $\{q_0, q_1\} = a(p) J$ of eq. `\eqref{maggiore_algebra}`. -/
theorem maggiorePoissonBracket_q0_q1 (a f : (Fin 2 → ℝ) → ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    gupPoissonBracket (fun y ↦ f y.2) (maggioreL2D a f)
      (fun y ↦ y.1 0) (fun y ↦ y.1 1) x = a x.2 * angMom2D f x := by
  simpa using maggiorePoissonBracket_q_q a f 0 1 x

/-- Fundamental position-momentum bracket $\{q_i, p_j\} = f(p) \delta_{ij}$ of
eq. `\eqref{maggiore_algebra}`. -/
theorem maggiorePoissonBracket_q_p (a f : (Fin 2 → ℝ) → ℝ) (i j : Fin 2)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    gupPoissonBracket (fun y ↦ f y.2) (maggioreL2D a f)
      (fun y ↦ y.1 i) (fun y ↦ y.2 j) x = if i = j then f x.2 else 0 :=
  gupPoissonBracket_q_p _ _ i j x

private lemma hasFDerivAt_cross2D (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let dq₀ := (ContinuousLinearMap.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
    let dq₁ := (ContinuousLinearMap.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
    let dp₀ := (ContinuousLinearMap.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
    let dp₁ := (ContinuousLinearMap.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
    HasFDerivAt (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.1 0 * y.2 1 - y.1 1 * y.2 0)
      (x.2 1 • dq₀ - x.2 0 • dq₁ - x.1 1 • dp₀ + x.1 0 • dp₁) x := by
  dsimp only
  let dq₀ := (ContinuousLinearMap.proj (0 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let dq₁ := (ContinuousLinearMap.proj (1 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let dp₀ := (ContinuousLinearMap.proj (0 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let dp₁ := (ContinuousLinearMap.proj (1 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  refine HasFDerivAt.congr_fderiv
    ((dq₀.hasFDerivAt.mul dp₁.hasFDerivAt).sub (dq₁.hasFDerivAt.mul dp₀.hasFDerivAt))
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [dq₀, dq₁, dp₀, dp₁]
  ring

private lemma fderiv_apply_fin2 (f : (Fin 2 → ℝ) → ℝ) (p u : Fin 2 → ℝ) :
    fderiv ℝ f p u = u 0 * fderiv ℝ f p (Pi.single 0 1) +
      u 1 * fderiv ℝ f p (Pi.single 1 1) := by
  have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hu]
  simp [map_add, map_smul, smul_eq_mul]

private lemma hasFDerivAt_angMom2D_raw {f : (Fin 2 → ℝ) → ℝ}
    {x : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hf : DifferentiableAt ℝ f x.2) (hf0 : f x.2 ≠ 0) :
    HasFDerivAt (angMom2D f)
      (((f x.2)⁻¹ •
          ((x.2 1 • ((ContinuousLinearMap.proj (0 : Fin 2)).comp
              (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) -
            x.2 0 • ((ContinuousLinearMap.proj (1 : Fin 2)).comp
              (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) -
            x.1 1 • ((ContinuousLinearMap.proj (0 : Fin 2)).comp
              (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) +
            x.1 0 • ((ContinuousLinearMap.proj (1 : Fin 2)).comp
              (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))))) -
        ((x.1 0 * x.2 1 - x.1 1 * x.2 0) / (f x.2) ^ 2) •
          ((fderiv ℝ f x.2).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))) x := by
  have hfp : HasFDerivAt (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ f y.2)
      ((fderiv ℝ f x.2).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) x :=
    hf.hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt
  have hinv : HasFDerivAt (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (f y.2)⁻¹)
      (-((f x.2) ^ 2)⁻¹ •
        ((fderiv ℝ f x.2).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))) x := by
    refine HasFDerivAt.congr_fderiv ((hasDerivAt_inv hf0).comp_hasFDerivAt x hfp)
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  refine HasFDerivAt.congr_fderiv (hinv.mul (hasFDerivAt_cross2D x))
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [div_eq_mul_inv, sq]
  ring

private lemma fderiv_angMom2D_of_ode {a f : (Fin 2 → ℝ) → ℝ}
    {x : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hf : DifferentiableAt ℝ f x.2) (hf0 : f x.2 ≠ 0)
    (hode : ∀ i : Fin 2, f x.2 * fderiv ℝ f x.2 (Pi.single i 1) = -a x.2 * x.2 i)
    (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ (angMom2D f) x v =
      (f x.2)⁻¹ * (x.2 1 * v.1 0 - x.2 0 * v.1 1 -
        (x.1 1 - (a x.2 / f x.2) * x.2 0 * angMom2D f x) * v.2 0 +
        (x.1 0 + (a x.2 / f x.2) * x.2 1 * angMom2D f x) * v.2 1) := by
  rw [(hasFDerivAt_angMom2D_raw hf hf0).fderiv]
  have hd0 : fderiv ℝ f x.2 (Pi.single 0 1) = -(a x.2 * x.2 0) / f x.2 := by
    rw [eq_div_iff hf0]
    linarith [hode 0]
  have hd1 : fderiv ℝ f x.2 (Pi.single 1 1) = -(a x.2 * x.2 1) / f x.2 := by
    rw [eq_div_iff hf0]
    linarith [hode 1]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [fderiv_apply_fin2 f x.2 v.2, hd0, hd1, angMom2D]
  field_simp [hf0]
  ring

/-- Rotation-generator momentum Poisson bracket $\{J, p_i\} = \sum_j \varepsilon_{ij} p_j$
(`main.tex`, line 168) whenever $f$ is differentiable at $p$ and $f(p) \neq 0$. -/
theorem maggiorePoissonBracket_J_p (a f : (Fin 2 → ℝ) → ℝ)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (hf : DifferentiableAt ℝ f x.2) (hf0 : f x.2 ≠ 0)
    (i : Fin 2) :
    gupPoissonBracket (fun y ↦ f y.2) (maggioreL2D a f)
      (angMom2D f) (fun y ↦ y.2 i) x = ∑ j : Fin 2, leviCivita2 i j * x.2 j := by
  have hp (k : Fin 2) (b : Fin 2 ⊕ Fin 2) :
      fderiv ℝ (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.2 k) x (gupCoordVec b) =
        ((ContinuousLinearMap.proj k).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) (gupCoordVec b) := by
    let clm : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
    change fderiv ℝ clm x (gupCoordVec b) = clm (gupCoordVec b)
    rw [clm.fderiv]
  rw [gupPoissonBracket_def]
  simp only [hp, (hasFDerivAt_angMom2D_raw hf hf0).fderiv, Fintype.sum_sum_type,
    Fin.sum_univ_two, gupCoordVec_inl, gupCoordVec_inr, gupPoissonMatrix_inl_inl,
    gupPoissonMatrix_inl_inr, gupPoissonMatrix_inr_inl, gupPoissonMatrix_inr_inr,
    sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, map_zero, mul_zero, zero_mul]
  fin_cases i <;>
    · simp
      field_simp [hf0]

/-- Rotation-generator position Poisson bracket $\{J, q_i\} = \sum_j \varepsilon_{ij} q_j$
(`main.tex`, line 168) whenever $f(p) \neq 0$ and the closure ODE
$f(p) \partial_{p_k} f(p) = -a(p) p_k$ of eq. `(2.8)` (`main.tex`, line 185) holds. -/
theorem maggiorePoissonBracket_J_q (a f : (Fin 2 → ℝ) → ℝ)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (hf : DifferentiableAt ℝ f x.2) (hf0 : f x.2 ≠ 0)
    (hode : ∀ k : Fin 2, f x.2 * fderiv ℝ f x.2 (Pi.single k 1) = -a x.2 * x.2 k)
    (i : Fin 2) :
    gupPoissonBracket (fun y ↦ f y.2) (maggioreL2D a f)
      (angMom2D f) (fun y ↦ y.1 i) x = ∑ j : Fin 2, leviCivita2 i j * x.1 j := by
  have hq (k : Fin 2) (b : Fin 2 ⊕ Fin 2) :
      fderiv ℝ (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.1 k) x (gupCoordVec b) =
        ((ContinuousLinearMap.proj k).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) (gupCoordVec b) := by
    let clm : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
    change fderiv ℝ clm x (gupCoordVec b) = clm (gupCoordVec b)
    rw [clm.fderiv]
  rw [gupPoissonBracket_def]
  simp only [hq, fderiv_angMom2D_of_ode hf hf0 hode, Fintype.sum_sum_type,
    Fin.sum_univ_two, gupCoordVec_inl, gupCoordVec_inr, gupPoissonMatrix_inl_inl,
    gupPoissonMatrix_inl_inr, gupPoissonMatrix_inr_inl, gupPoissonMatrix_inr_inr]
  fin_cases i <;>
    · simp [maggioreL2D]
      field_simp [hf0]
      ring

private lemma contDiff_maggioreL2D {a f : (Fin 2 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ maggioreL2D a f x i j) := by
  have hqp : ContDiff ℝ ∞ (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      x.1 0 * x.2 1 - x.1 1 * x.2 0) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      contDiff_fst).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        contDiff_snd)).sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        contDiff_fst).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
          contDiff_snd))
  have hJ : ContDiff ℝ ∞ (angMom2D f) :=
    ((hf.comp contDiff_snd).inv fun x ↦ hf0 x.2).mul hqp
  exact ((ha.comp contDiff_snd).mul hJ).mul contDiff_const

/-- Ambient smooth differential two-form on $\mathbb{R}^2 \times \mathbb{R}^2$ associated with the
2D Maggiore GUP algebra (eq. `(2.7)`, `main.tex` lines 176–181). -/
noncomputable def maggioreAmbientTwoForm2D (a f : (Fin 2 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  gupSmoothTwoForm 2 (fun x ↦ f x.2) (maggioreL2D a f)
    (hf.comp contDiff_snd) (fun x ↦ hf0 x.2) (contDiff_maggioreL2D ha hf hf0)

/-- Restriction of the 2D Maggiore smooth two-form $\omega_2$ to the punctured phase space
$\mathcal{M}_2 = (\mathbb{R}^2 \setminus \{0\}) \times \mathbb{R}^2$ (`phaseSpace2D`, eq. `(2.7)`).
-/
noncomputable def maggioreTwoForm2D (a f : (Fin 2 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) phaseSpace2D :=
  TauCeti.SmoothForm.mpullback (Subtype.val : phaseSpace2D → (Fin 2 → ℝ) × (Fin 2 → ℝ))
    contMDiff_subtype_val (maggioreAmbientTwoForm2D a f ha hf hf0)

/-- Explicit $4 \times 4$ matrix entries of `gupSymplecticMatrix 2 (f x.2) (maggioreL2D a f x)`
matching eq. `(2.7)` (`main.tex`, lines 176–181). -/
theorem maggioreSymplecticMatrix2D_entries (a f : (Fin 2 → ℝ) → ℝ)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (hf0 : f x.2 ≠ 0) :
    gupSymplecticMatrix 2 (f x.2) (maggioreL2D a f x) (Sum.inl 0) (Sum.inr 0) = -(f x.2)⁻¹ ∧
    gupSymplecticMatrix 2 (f x.2) (maggioreL2D a f x) (Sum.inl 1) (Sum.inr 1) = -(f x.2)⁻¹ ∧
    gupSymplecticMatrix 2 (f x.2) (maggioreL2D a f x) (Sum.inr 0) (Sum.inl 0) = (f x.2)⁻¹ ∧
    gupSymplecticMatrix 2 (f x.2) (maggioreL2D a f x) (Sum.inr 1) (Sum.inl 1) = (f x.2)⁻¹ ∧
    gupSymplecticMatrix 2 (f x.2) (maggioreL2D a f x) (Sum.inr 0) (Sum.inr 1) =
      (f x.2)⁻¹ * ((a x.2 / f x.2) * angMom2D f x) ∧
    gupSymplecticMatrix 2 (f x.2) (maggioreL2D a f x) (Sum.inr 1) (Sum.inr 0) =
      -(f x.2)⁻¹ * ((a x.2 / f x.2) * angMom2D f x) := by
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩ <;>
    · simp [maggioreL2D]
      field_simp [hf0]

/-- Pointwise evaluation of `maggioreTwoForm2D` on tangent vectors of `phaseSpace2D`. -/
theorem maggioreTwoForm2D_eval₂ (a f : (Fin 2 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (x : phaseSpace2D) (v w : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x) :
    TauCeti.SmoothBundleForm.eval₂ (maggioreTwoForm2D a f ha hf hf0) x v w =
      gupBilinForm 2 (f x.1.2) (maggioreL2D a f x.1)
        (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v))
        (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x w)) := by
  rw [maggioreTwoForm2D, TauCeti.SmoothForm.eval₂_mpullback, TauCeti.Manifold.mfderiv_subtype_val,
    maggioreAmbientTwoForm2D, gupSmoothTwoForm_eval₂ 2 _ _ _ _ _ (maggioreL2D_transpose a f)]
  rfl

private noncomputable def maggioreLiouvilleC0 (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    C^∞⟮𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)), (Fin 2 → ℝ) × (Fin 2 → ℝ); ℝ⟯ :=
  ⟨fun x ↦ -(f x.2)⁻¹ * x.1 0,
    ((((hf.comp contDiff_snd).inv fun x ↦ hf0 x.2).neg).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        contDiff_fst)).contMDiff⟩

private noncomputable def maggioreLiouvilleC1 (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    C^∞⟮𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)), (Fin 2 → ℝ) × (Fin 2 → ℝ); ℝ⟯ :=
  ⟨fun x ↦ -(f x.2)⁻¹ * x.1 1,
    ((((hf.comp contDiff_snd).inv fun x ↦ hf0 x.2).neg).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        contDiff_fst)).contMDiff⟩

private noncomputable def maggioreLiouvilleOneForm2D (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.SmoothForm 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ 1 :=
  let dp₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ (0 : Fin 1)
      ((ContinuousLinearMap.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
  let dp₁ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ (0 : Fin 1)
      ((ContinuousLinearMap.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
  TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleC0 f hf hf0) (TauCeti.SmoothForm.const dp₀) +
    TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleC1 f hf hf0) (TauCeti.SmoothForm.const dp₁)

private lemma maggioreLiouvilleOneForm2D_apply (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (y u : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (maggioreLiouvilleOneForm2D f hf hf0).1 y (fun _ ↦ u) =
      -(f y.2)⁻¹ * (y.1 0 * u.2 0 + y.1 1 * u.2 1) := by
  let dp₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ (0 : Fin 1)
      ((ContinuousLinearMap.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
  let dp₁ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ (0 : Fin 1)
      ((ContinuousLinearMap.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
  let u₀ : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) y := u
  change (TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleC0 f hf hf0)
        (TauCeti.SmoothForm.const dp₀) +
      TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleC1 f hf hf0)
        (TauCeti.SmoothForm.const dp₁)).1 y (fun _ ↦ u₀) = _
  rw [TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  have hsm₀ :
      (TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleC0 f hf hf0)
          (TauCeti.SmoothForm.const dp₀)).1 y (fun _ ↦ u₀) =
        -(f y.2)⁻¹ * y.1 0 * u.2 0 := by
    change (TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleC0 f hf hf0)
        (TauCeti.SmoothForm.const dp₀) :
        TauCeti.RoughForm 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ 1)
        y (fun _ ↦ u₀) = _
    rw [TauCeti.SmoothForm.coe_funSMulₗ]
    dsimp only
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      TauCeti.SmoothForm.const_apply (A := dp₀) (x := y) (v := fun _ ↦ u₀)]
    have hfr : NormedSpace.fromTangentSpace y u₀ = u := rfl
    rw [hfr]
    simp [dp₀, maggioreLiouvilleC0]
  have hsm₁ :
      (TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleC1 f hf hf0)
          (TauCeti.SmoothForm.const dp₁)).1 y (fun _ ↦ u₀) =
        -(f y.2)⁻¹ * y.1 1 * u.2 1 := by
    change (TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleC1 f hf hf0)
        (TauCeti.SmoothForm.const dp₁) :
        TauCeti.RoughForm 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ 1)
        y (fun _ ↦ u₀) = _
    rw [TauCeti.SmoothForm.coe_funSMulₗ]
    dsimp only
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      TauCeti.SmoothForm.const_apply (A := dp₁) (x := y) (v := fun _ ↦ u₀)]
    have hfr : NormedSpace.fromTangentSpace y u₀ = u := rfl
    rw [hfr]
    simp [dp₁, maggioreLiouvilleC1]
  rw [hsm₀, hsm₁]
  ring

private lemma maggioreAmbientTwoForm2D_eq_mextDerivₗ {a f : (Fin 2 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hode : ∀ p (i : Fin 2), f p * fderiv ℝ f p (Pi.single i 1) = -a p * p i) :
    maggioreAmbientTwoForm2D a f ha hf hf0 =
      TauCeti.mextDerivₗ 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 1
        (maggioreLiouvilleOneForm2D f hf hf0) := by
  set θ := maggioreLiouvilleOneForm2D f hf hf0
  apply TauCeti.SmoothBundleForm.ext_eval₂
  intro x v w
  set v₀ := NormedSpace.fromTangentSpace x v
  set w₀ := NormedSpace.fromTangentSpace x w
  have hv₀ : v₀ = v := rfl
  have hw₀ : w₀ = w := rfl
  rw [maggioreAmbientTwoForm2D,
    gupSmoothTwoForm_eval₂ 2 _ _ _ _ _ (maggioreL2D_transpose a f) x v w,
    TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.mextDerivₗ_apply,
    TauCeti.mextDeriv_eq_extDeriv]
  have hθ_apply (y u : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
      θ.1 y (fun _ ↦ u) = -(f y.2)⁻¹ * (y.1 0 * u.2 0 + y.1 1 * u.2 1) :=
    maggioreLiouvilleOneForm2D_apply f hf hf0 y u
  let θ₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →
      ((Fin 2 → ℝ) × (Fin 2 → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ := θ.1
  have hθ_cont : ContDiff ℝ ∞ θ₀ := TauCeti.isSmoothForm_modelSpace_iff.mp θ.isSmoothForm
  have hθ_diff : DifferentiableAt ℝ θ₀ x := hθ_cont.differentiable (by simp) x
  change _ = extDeriv θ₀ x ![v₀, w₀]
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hθ_diff]
  have hderiv_pair (u z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
      fderiv ℝ (fun y ↦ θ.1 y (fun _ ↦ u)) x z =
        ((f x.2) ^ 2)⁻¹ * fderiv ℝ f x.2 z.2 * (x.1 0 * u.2 0 + x.1 1 * u.2 1) -
          (f x.2)⁻¹ * (z.1 0 * u.2 0 + z.1 1 * u.2 1) := by
    have hfun : (fun y ↦ θ.1 y (fun _ ↦ u)) =
        fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ -(f y.2)⁻¹ * (y.1 0 * u.2 0 + y.1 1 * u.2 1) :=
      funext fun y ↦ hθ_apply y u
    rw [hfun]
    have hfp : HasFDerivAt (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ f y.2)
        ((fderiv ℝ f x.2).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) x :=
      (hf.differentiable (by simp) x.2).hasFDerivAt.comp x
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt
    have hinv : HasFDerivAt (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ -(f y.2)⁻¹)
        (((f x.2) ^ 2)⁻¹ •
          ((fderiv ℝ f x.2).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))) x := by
      refine HasFDerivAt.congr_fderiv (((hasDerivAt_inv (hf0 x.2)).comp_hasFDerivAt x hfp).neg)
        (ContinuousLinearMap.ext fun t ↦ ?_)
      simp [sq]
    let linU : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
      u.2 0 • ((ContinuousLinearMap.proj (0 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) +
        u.2 1 • ((ContinuousLinearMap.proj (1 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
    have hlin : HasFDerivAt (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.1 0 * u.2 0 + y.1 1 * u.2 1)
        linU x := by
      refine linU.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [linU, mul_comm]
    rw [(hinv.fun_mul hlin).fderiv]
    simp [linU]
    ring
  rw [show (fun y ↦ θ₀ y fun _ ↦ w₀) = fun y ↦ θ.1 y fun _ ↦ w₀ from rfl,
    show (fun y ↦ θ₀ y fun _ ↦ v₀) = fun y ↦ θ.1 y fun _ ↦ v₀ from rfl,
    hderiv_pair w₀ v₀, hderiv_pair v₀ w₀]
  have hd0 : fderiv ℝ f x.2 (Pi.single 0 1) = -(a x.2 * x.2 0) / f x.2 := by
    rw [eq_div_iff (hf0 x.2)]
    linarith [hode x.2 0]
  have hd1 : fderiv ℝ f x.2 (Pi.single 1 1) = -(a x.2 * x.2 1) / f x.2 := by
    rw [eq_div_iff (hf0 x.2)]
    linarith [hode x.2 1]
  rw [fderiv_apply_fin2 f x.2 v₀.2, fderiv_apply_fin2 f x.2 w₀.2, hd0, hd1,
    gupBilinForm_apply, hv₀, hw₀,
    show NormedSpace.fromTangentSpace x v = v from rfl,
    show NormedSpace.fromTangentSpace x w = w from rfl]
  simp only [Fin.sum_univ_two, maggioreL2D_apply, angMom2D, leviCivita2_zero_zero,
    leviCivita2_zero_one, leviCivita2_one_zero, leviCivita2_one_one]
  have hf_ne : f x.2 ≠ 0 := hf0 x.2
  field_simp [hf_ne]
  ring

/-- `maggioreTwoForm2D` is closed ($d\omega_2 = 0$) on $\mathcal{M}_2$ whenever $f$ is smooth,
everywhere nonvanishing, and satisfies eq. `(2.8)` (`f(p) \partial_{p_i} f(p) = -a(p) p_i`,
`main.tex` line 185). -/
theorem maggioreTwoForm2D_isClosed (a f : (Fin 2 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hode : ∀ p (i : Fin 2), f p * fderiv ℝ f p (Pi.single i 1) = -a p * p i) :
    TauCeti.SmoothForm.IsClosed (maggioreTwoForm2D a f ha hf hf0) := by
  have hamb : TauCeti.SmoothForm.IsClosed (maggioreAmbientTwoForm2D a f ha hf hf0) := by
    rw [maggioreAmbientTwoForm2D_eq_mextDerivₗ ha hf hf0 hode]
    exact TauCeti.SmoothForm.isClosed_mextDerivₗ (maggioreLiouvilleOneForm2D f hf hf0)
  exact hamb.mpullback _ contMDiff_subtype_val

/-- `maggioreTwoForm2D` is a symplectic form (closed and fiberwise nondegenerate) on
$\mathcal{M}_2$ whenever $f$ is smooth, everywhere nonvanishing, and satisfies eq. `(2.8)`. -/
theorem maggioreTwoForm2D_isSymplectic (a f : (Fin 2 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hode : ∀ p (i : Fin 2), f p * fderiv ℝ f p (Pi.single i 1) = -a p * p i) :
    TauCeti.SmoothTwoForm.IsSymplectic (maggioreTwoForm2D a f ha hf hf0) := by
  have hamb : TauCeti.SmoothTwoForm.IsSymplectic (maggioreAmbientTwoForm2D a f ha hf hf0) :=
    ⟨by
      rw [maggioreAmbientTwoForm2D_eq_mextDerivₗ ha hf hf0 hode]
      exact TauCeti.SmoothForm.isClosed_mextDerivₗ (maggioreLiouvilleOneForm2D f hf hf0),
     gupSmoothTwoForm_isNondegenerate 2 _ _ (hf.comp contDiff_snd) (fun x ↦ hf0 x.2)
       (contDiff_maggioreL2D ha hf hf0) (maggioreL2D_transpose a f)⟩
  exact hamb.mpullback_subtype_val phaseSpace2D

/-- Gaussian Maggiore deformation function $f_\beta(p) = \exp(-\frac{\beta}{2} (p_0^2 + p_1^2))$,
providing a smooth radial non-Darboux GUP witness for $\beta > 0$. -/
noncomputable def gaussianMaggioreF (β : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2))

/-- Paired Gaussian Maggiore noncommutativity coefficient
$a_\beta(p) = \beta \exp(-\beta (p_0^2 + p_1^2))$ satisfying $f_\beta \partial_{p_i} f_\beta =
-a_\beta p_i$. -/
noncomputable def gaussianMaggioreA (β : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  β * Real.exp (-β * (p 0 ^ 2 + p 1 ^ 2))

/-- Joint non-vacuity and symplecticity witness for the 2D Maggiore GUP algebra: for every
$\beta > 0$, $(a_\beta, f_\beta)$ are $C^\infty$, everywhere nonvanishing, satisfy the closure ODE
eq. `(2.8)`, define a symplectic form on $\mathcal{M}_2$, and have genuinely nonvanishing position
noncommutativity $\{q_0, q_1\} \neq 0$. -/
theorem gaussianMaggiore_witness {β : ℝ} (hβ : 0 < β) :
    ∃ (ha : ContDiff ℝ ∞ (gaussianMaggioreA β)) (hf : ContDiff ℝ ∞ (gaussianMaggioreF β))
      (hf0 : ∀ p, gaussianMaggioreF β p ≠ 0),
      (∀ p (i : Fin 2),
        gaussianMaggioreF β p * fderiv ℝ (gaussianMaggioreF β) p (Pi.single i 1) =
          -gaussianMaggioreA β p * p i) ∧
      TauCeti.SmoothTwoForm.IsSymplectic
        (maggioreTwoForm2D (gaussianMaggioreA β) (gaussianMaggioreF β) ha hf hf0) ∧
      gupPoissonBracket (fun y ↦ gaussianMaggioreF β y.2)
        (maggioreL2D (gaussianMaggioreA β) (gaussianMaggioreF β))
        (fun y ↦ y.1 0) (fun y ↦ y.1 1) (![1, 0], ![0, 1]) ≠ 0 := by
  let proj₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let proj₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hp2 : ContDiff ℝ ∞ (fun p : Fin 2 → ℝ ↦ p 0 ^ 2 + p 1 ^ 2) :=
    (proj₀.contDiff.pow 2).add (proj₁.contDiff.pow 2)
  have ha : ContDiff ℝ ∞ (gaussianMaggioreA β) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hp2))
  have hf : ContDiff ℝ ∞ (gaussianMaggioreF β) :=
    Real.contDiff_exp.comp (contDiff_const.mul hp2)
  have hf0 : ∀ p, gaussianMaggioreF β p ≠ 0 := fun p ↦ Real.exp_ne_zero _
  have hode : ∀ p (i : Fin 2),
      gaussianMaggioreF β p * fderiv ℝ (gaussianMaggioreF β) p (Pi.single i 1) =
        -gaussianMaggioreA β p * p i := by
    intro p i
    let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hquad : HasFDerivAt (fun q : Fin 2 → ℝ ↦ -(β / 2) * (q 0 ^ 2 + q 1 ^ 2))
        ((-(β / 2)) • ((2 * p 0) • p₀ + (2 * p 1) • p₁)) p := by
      have h0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0 ^ 2) ((2 * p 0) • p₀) p := by
        simpa [p₀] using p₀.hasFDerivAt.pow 2
      have h1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1 ^ 2) ((2 * p 1) • p₁) p := by
        simpa [p₁] using p₁.hasFDerivAt.pow 2
      exact (h0.add h1).const_mul (-(β / 2))
    have hexp := (Real.hasDerivAt_exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2))).comp_hasFDerivAt p hquad
    change gaussianMaggioreF β p *
        fderiv ℝ (Real.exp ∘ fun q : Fin 2 → ℝ ↦ -(β / 2) * (q 0 ^ 2 + q 1 ^ 2))
          p (Pi.single i 1) = -gaussianMaggioreA β p * p i
    rw [hexp.fderiv]
    have hexp_add : Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)) *
        Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)) = Real.exp (-β * (p 0 ^ 2 + p 1 ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    fin_cases i
    · simp only [gaussianMaggioreF, gaussianMaggioreA, smul_apply, add_apply,
        ContinuousLinearMap.proj_apply, p₀, p₁, Pi.single_apply, smul_eq_mul, Fin.isValue]
      calc
        Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)) *
            (Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)) *
              (-(β / 2) * (2 * p 0 * 1 + 2 * p 1 * 0)))
          = -(β * (Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)) *
              Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)))) * p 0 := by ring
        _ = -(β * Real.exp (-β * (p 0 ^ 2 + p 1 ^ 2))) * p 0 := by rw [hexp_add]
    · simp only [gaussianMaggioreF, gaussianMaggioreA, smul_apply, add_apply,
        ContinuousLinearMap.proj_apply, p₀, p₁, Pi.single_apply, smul_eq_mul, Fin.isValue]
      calc
        Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)) *
            (Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)) *
              (-(β / 2) * (2 * p 0 * 0 + 2 * p 1 * 1)))
          = -(β * (Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)) *
              Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2)))) * p 1 := by ring
        _ = -(β * Real.exp (-β * (p 0 ^ 2 + p 1 ^ 2))) * p 1 := by rw [hexp_add]
  refine ⟨ha, hf, hf0, hode, maggioreTwoForm2D_isSymplectic _ _ ha hf hf0 hode, ?_⟩
  rw [maggiorePoissonBracket_q0_q1]
  simp only [gaussianMaggioreA, gaussianMaggioreF, angMom2D, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hpos : 0 < β * Real.exp (-β * (0 ^ 2 + 1 ^ 2)) *
      ((Real.exp (-(β / 2) * (0 ^ 2 + 1 ^ 2)))⁻¹ * (1 * 1 - 0 * 0)) := by
    positivity
  exact hpos.ne'

/-! ### 2. $SO(2)$ Lie group structure, smooth proper free action, and invariance -/

local notation "SO2" => Matrix.specialOrthogonalGroup (Fin 2) ℝ

private lemma so2_norm_one (g : SO2) :
    ‖(g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I‖ = 1 := by
  have hg := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.2
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I,
    hg.2.2, Real.sqrt_one]

private lemma circle_mem_so2 (z : Circle) :
    !![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re] ∈ SO2 := by
  rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, (neg_neg _).symm, ?_⟩
  rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq]
  simp [Circle.norm_coe]

/-- Explicit continuous group isomorphism $SO(2) \simeq S^1 \subset \mathbb{C}$ matching the
parameterization of `main.tex`, lines 190–196 (`g ↦ g.1 0 0 + g.1 0 1 * i`). -/
noncomputable def so2EquivCircle : SO2 ≃ₜ* Circle where
  toFun g :=
    ⟨(g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I, mem_sphere_zero_iff_norm.mpr (so2_norm_one g)⟩
  invFun z := ⟨!![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re], circle_mem_so2 z⟩
  left_inv g := by
    have hg := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hg.1, hg.2.1]
  right_inv z := by
    ext
    simp
  map_mul' g h := by
    have hh := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h.2
    apply Subtype.ext
    change ((g * h).1 0 0 : ℂ) + ((g * h).1 0 1 : ℂ) * Complex.I =
      ((g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I) *
        ((h.1 0 0 : ℂ) + (h.1 0 1 : ℂ) * Complex.I)
    apply Complex.ext <;>
      simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hh.1, hh.2.1]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (Complex.continuous_ofReal.comp ?_).add
      ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    · exact (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
    · exact (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    have hcoe : Continuous fun z : Circle ↦ (z : ℂ) := continuous_subtype_val
    fin_cases i <;> fin_cases j
    · exact Complex.continuous_re.comp hcoe
    · exact Complex.continuous_im.comp hcoe
    · exact (Complex.continuous_im.comp hcoe).neg
    · exact Complex.continuous_re.comp hcoe

@[simp]
lemma so2EquivCircle_apply (g : SO2) :
    (so2EquivCircle g : ℂ) = (g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I := by
  rfl

@[simp]
lemma so2EquivCircle_symm_val (z : Circle) :
    (so2EquivCircle.symm z : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re] := by
  rfl

/-- Charted space structure on $SO(2)$ pulled back from $S^1$. -/
noncomputable local instance instChartedSpaceSO2 :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) SO2 :=
  so2EquivCircle.toHomeomorph.pullbackChartedSpace

local instance instIsManifoldSO2 : IsManifold (𝓡 1) ∞ SO2 :=
  so2EquivCircle.toHomeomorph.pullback_isManifold (𝓡 1) ∞

local instance instLieGroupSO2 : LieGroup (𝓡 1) ∞ SO2 :=
  so2EquivCircle.lieGroup_pullbackChartedSpace

local instance instLieGroupMinSO2 : LieGroup (𝓡 1) (minSmoothness ℝ 3) SO2 :=
  LieGroup.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)

/-- Smooth $C^\infty$ diffeomorphism $SO(2) \simeq^\infty S^1$ induced by `so2EquivCircle`. -/
noncomputable def so2DiffeomorphCircle : SO2 ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
  so2EquivCircle.toHomeomorph.pullbackDiffeomorph (𝓡 1) ∞

@[simp]
lemma so2DiffeomorphCircle_apply (g : SO2) : so2DiffeomorphCircle g = so2EquivCircle g :=
  congrFun (so2EquivCircle.toHomeomorph.coe_pullbackDiffeomorph (𝓡 1) ∞) g

@[simp]
lemma so2DiffeomorphCircle_symm_apply (z : Circle) :
    so2DiffeomorphCircle.symm z = so2EquivCircle.symm z :=
  congrFun (so2EquivCircle.toHomeomorph.coe_pullbackDiffeomorph_symm (𝓡 1) ∞) z

/-- Standard left action of $SO(2)$ on $\mathbb{R}^2$. -/
local instance instMulActionSO2Vec : MulAction SO2 (Fin 2 → ℝ) where
  smul g q := Matrix.mulVec g.1 q
  one_smul q := Matrix.one_mulVec q
  mul_smul g h q := by
    change Matrix.mulVec (g.1 * h.1) q = Matrix.mulVec g.1 (Matrix.mulVec h.1 q)
    rw [Matrix.mulVec_mulVec]

@[simp]
lemma so2_smul_vec (g : SO2) (q : Fin 2 → ℝ) : g • q = Matrix.mulVec g.1 q := rfl

@[simp]
lemma so2_smul_prod (g : SO2) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : g • x = (g • x.1, g • x.2) := rfl

/-- Multiplication by any $g \in SO(2)$ preserves nonvanishing vectors in $\mathbb{R}^2$. -/
lemma so2_mulVec_ne_zero (g : SO2) {q : Fin 2 → ℝ} (hq : q ≠ 0) : Matrix.mulVec g.1 q ≠ 0 := by
  intro h0
  apply hq
  calc
    q = Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) q := (Matrix.one_mulVec q).symm
    _ = Matrix.mulVec ((g⁻¹).1 * g.1) q := by
          have hinv : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
          rw [hinv]
    _ = Matrix.mulVec (g⁻¹).1 (Matrix.mulVec g.1 q) := (Matrix.mulVec_mulVec q (g⁻¹).1 g.1).symm
    _ = Matrix.mulVec (g⁻¹).1 0 := by rw [h0]
    _ = 0 := Matrix.mulVec_zero _

/-- The $SO(2)$-action preserves nonvanishing vectors in $\mathbb{R}^2$. -/
lemma so2_smul_vec_ne_zero {g : SO2} {q : Fin 2 → ℝ} (hq : q ≠ 0) : g • q ≠ 0 := by
  rw [so2_smul_vec]
  exact so2_mulVec_ne_zero g hq

/-- Induced $SO(2)$-action on punctured configuration space $\mathbb{R}^2 \setminus \{0\}$. -/
local instance instMulActionSO2Config : MulAction SO2 configSpace2D where
  smul g q :=
    ⟨g • q.1, (mem_configSpace2D _).mpr (so2_smul_vec_ne_zero ((mem_configSpace2D _).mp q.2))⟩
  one_smul q := Subtype.ext (one_smul SO2 q.1)
  mul_smul g h q := Subtype.ext (mul_smul g h q.1)

@[simp]
lemma so2_smul_config_val (g : SO2) (q : configSpace2D) : (g • q).1 = g • q.1 := rfl

/-- Induced diagonal $SO(2)$-action on phase space $\mathcal{M}_2$. -/
local instance instMulActionSO2Phase : MulAction SO2 phaseSpace2D where
  smul g x :=
    ⟨g • x.1, (mem_phaseSpace2D _).mpr (so2_smul_vec_ne_zero ((mem_phaseSpace2D _).mp x.2))⟩
  one_smul x := Subtype.ext (one_smul SO2 x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

@[simp]
lemma so2_smul_phase_val (g : SO2) (x : phaseSpace2D) : (g • x).1 = g • x.1 := rfl

local instance instFinrankRealComplex : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by rw [Complex.finrank_real_complex]⟩

private lemma contMDiff_so2_entry00 : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun g : SO2 ↦ g.1 0 0 := by
  have hre : (fun g : SO2 ↦ g.1 0 0) =
      fun g : SO2 ↦ Complex.reCLM ((so2DiffeomorphCircle g : Circle) : ℂ) := by
    funext g
    simp
  rw [hre]
  exact Complex.reCLM.contDiff.contMDiff.comp
    ((contMDiff_coe_sphere.of_le le_top).comp so2DiffeomorphCircle.contMDiff)

private lemma contMDiff_so2_entry01 : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun g : SO2 ↦ g.1 0 1 := by
  have him : (fun g : SO2 ↦ g.1 0 1) =
      fun g : SO2 ↦ Complex.imCLM ((so2DiffeomorphCircle g : Circle) : ℂ) := by
    funext g
    simp
  rw [him]
  exact Complex.imCLM.contDiff.contMDiff.comp
    ((contMDiff_coe_sphere.of_le le_top).comp so2DiffeomorphCircle.contMDiff)

local instance instContMDiffSMulSO2Vec :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ SO2 (Fin 2 → ℝ) where
  contMDiff_smul := by
    have hfst : ContMDiff ((𝓡 1).prod 𝓘(ℝ, Fin 2 → ℝ)) (𝓡 1) ∞
        (Prod.fst : SO2 × (Fin 2 → ℝ) → SO2) := contMDiff_fst
    have hsnd : ContMDiff ((𝓡 1).prod 𝓘(ℝ, Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (Prod.snd : SO2 × (Fin 2 → ℝ) → Fin 2 → ℝ) := contMDiff_snd
    have h00 := contMDiff_so2_entry00.comp hfst
    have h01 := contMDiff_so2_entry01.comp hfst
    have hq0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contMDiff.comp hsnd
    have hq1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contMDiff.comp hsnd
    have hcomp :
        (fun p : SO2 × (Fin 2 → ℝ) ↦ p.1 • p.2) =
          fun p : SO2 × (Fin 2 → ℝ) ↦
            (p.1.1 0 0 * p.2 0 + p.1.1 0 1 * p.2 1) • (Pi.single 0 1 : Fin 2 → ℝ) +
              (-p.1.1 0 1 * p.2 0 + p.1.1 0 0 * p.2 1) • (Pi.single 1 1 : Fin 2 → ℝ) := by
      funext ⟨g, q⟩
      have hg := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.2
      ext i
      fin_cases i <;> simp [so2_smul_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg.1, hg.2.1]
    rw [hcomp]
    exact (((h00.mul hq0).add (h01.mul hq1)).smul contMDiff_const).add
      ((((h01.neg).mul hq0).add (h00.mul hq1)).smul contMDiff_const)

local instance instContMDiffSMulSO2Prod :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞ SO2 ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  contMDiff_smul := by
    have hp1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))) (𝓡 1) ∞
        (Prod.fst : SO2 × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → SO2) := contMDiff_fst
    have hp2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)))
        𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞
        (Prod.snd : SO2 × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      contMDiff_snd
    have hq1 : ContMDiff 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (Prod.fst : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) := contDiff_fst.contMDiff
    have hq2 : ContMDiff 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (Prod.snd : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) := contDiff_snd.contMDiff
    have hsm := contMDiff_smul (I := 𝓡 1) (I' := 𝓘(ℝ, Fin 2 → ℝ)) (G := SO2) (M := Fin 2 → ℝ)
      (n := ∞)
    have hfun : (fun p : SO2 × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ p.1 • p.2) =
        fun p ↦ ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) (p.1 • p.2.1) +
          ContinuousLinearMap.inr ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) (p.1 • p.2.2) := by
      funext ⟨g, q⟩
      ext <;> simp
    rw [hfun]
    exact ((ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).contDiff.contMDiff.comp
        (hsm.comp (hp1.prodMk (hq1.comp hp2)))).add
      ((ContinuousLinearMap.inr ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).contDiff.contMDiff.comp
        (hsm.comp (hp1.prodMk (hq2.comp hp2))))

local instance instContMDiffSMulSO2Config :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ SO2 configSpace2D where
  contMDiff_smul := by
    have hp1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, Fin 2 → ℝ)) (𝓡 1) ∞
        (Prod.fst : SO2 × configSpace2D → SO2) := contMDiff_fst
    have hp2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, Fin 2 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (Prod.snd : SO2 × configSpace2D → configSpace2D) := contMDiff_snd
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff configSpace2D _).mp
      ((contMDiff_smul (I := 𝓡 1) (I' := 𝓘(ℝ, Fin 2 → ℝ)) (G := SO2)
        (M := Fin 2 → ℝ)).comp (hp1.prodMk (contMDiff_subtype_val.comp hp2)))

local instance instContMDiffSMulSO2Phase :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞ SO2 phaseSpace2D where
  contMDiff_smul := by
    have hp1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))) (𝓡 1) ∞
        (Prod.fst : SO2 × phaseSpace2D → SO2) := contMDiff_fst
    have hp2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)))
        𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞
        (Prod.snd : SO2 × phaseSpace2D → phaseSpace2D) := contMDiff_snd
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff phaseSpace2D _).mp
      ((contMDiff_smul (I := 𝓡 1) (I' := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))) (G := SO2)
        (M := (Fin 2 → ℝ) × (Fin 2 → ℝ))).comp
        (hp1.prodMk (contMDiff_subtype_val.comp hp2)))

local instance instProperSMulSO2Phase : ProperSMul SO2 phaseSpace2D := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨ContMDiffSMul.continuousSMul (I := 𝓡 1) (I' := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (G := SO2) (M := phaseSpace2D) ∞, fun 𝒰 _ _ _ ↦ ?_⟩
  obtain ⟨g, -, hg⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map Prod.fst) (by simp)
  exact ⟨g, hg⟩

private lemma eq_zero_of_sq_add_sq_eq_zero {q : Fin 2 → ℝ} (h : q 0 ^ 2 + q 1 ^ 2 = 0) : q = 0 := by
  have h0 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  ext i
  fin_cases i <;> simp [sq_eq_zero_iff.mp h0.1, sq_eq_zero_iff.mp h0.2]

/-- Freeness of the defining $SO(2)$-action on $\mathbb{R}^2 \setminus \{0\}$: any rotation
fixing a nonzero vector is the identity. -/
theorem so2_action_free_on_vec {g : SO2} {q : Fin 2 → ℝ} (hq : q ≠ 0) (hgq : g • q = q) :
    g = 1 := by
  have hg := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.2
  have h0 : (g.1 0 0 - 1) * q 0 + g.1 0 1 * q 1 = 0 := by
    have h := congr_fun hgq 0
    simp only [so2_smul_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    linarith
  have h1 : -g.1 0 1 * q 0 + (g.1 0 0 - 1) * q 1 = 0 := by
    have h := congr_fun hgq 1
    simp only [so2_smul_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    rw [← hg.1, show g.1 1 0 = -g.1 0 1 by linarith [hg.2.1]] at h
    linarith
  have hqnorm : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := fun hz ↦ hq (eq_zero_of_sq_add_sq_eq_zero hz)
  have hsq : ((g.1 0 0 - 1) ^ 2 + g.1 0 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2) = 0 := by
    linear_combination ((g.1 0 0 - 1) * q 0 + g.1 0 1 * q 1) * h0 +
      (-g.1 0 1 * q 0 + (g.1 0 0 - 1) * q 1) * h1
  have hg0 : (g.1 0 0 - 1) ^ 2 + g.1 0 1 ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_right hqnorm
  have hg_sq := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hg0
  have h00 : g.1 0 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hg_sq.1)
  have h01 : g.1 0 1 = 0 := sq_eq_zero_iff.mp hg_sq.2
  have h11 : g.1 1 1 = 1 := by linarith [hg.1, h00]
  have h10 : g.1 1 0 = 0 := by linarith [hg.2.1, h01]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- Freeness of the $SO(2)$-action on $\mathcal{M}_2 = (\mathbb{R}^2 \setminus \{0\}) \times
\mathbb{R}^2$ (`main.tex`, line 212). -/
theorem so2_action_free_on_phaseSpace2D {g : SO2} {x : phaseSpace2D} (hgx : g • x = x) :
    g = 1 :=
  so2_action_free_on_vec ((mem_phaseSpace2D _).mp x.2)
    (congr_arg (fun y : phaseSpace2D ↦ y.1.1) hgx)

/-- $SO(2)$-invariance of the deformed angular momentum $J$ when $f$ is rotationally invariant. -/
theorem angMom2D_smul {f : (Fin 2 → ℝ) → ℝ} (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p)
    (g : SO2) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    angMom2D f (g • x) = angMom2D f x := by
  have hg := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.2
  rw [so2_smul_prod, angMom2D_apply, hf_inv]
  simp only [so2_smul_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hg.1,
    show g.1 1 0 = -g.1 0 1 by linarith [hg.2.1]]
  have hcross : (g.1 0 0 * x.1 0 + g.1 0 1 * x.1 1) * (-g.1 0 1 * x.2 0 + g.1 0 0 * x.2 1) -
      (-g.1 0 1 * x.1 0 + g.1 0 0 * x.1 1) * (g.1 0 0 * x.2 0 + g.1 0 1 * x.2 1) =
      (g.1 0 0 ^ 2 + g.1 0 1 ^ 2) * (x.1 0 * x.2 1 - x.1 1 * x.2 0) := by ring
  rw [hcross, hg.2.2, one_mul, angMom2D_apply]

/-- $SO(2)$-invariance of `angMomOnPhaseSpace2D` on $\mathcal{M}_2$. -/
theorem angMomOnPhaseSpace2D_smul {f : (Fin 2 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p) (g : SO2) (x : phaseSpace2D) :
    angMomOnPhaseSpace2D f (g • x) = angMomOnPhaseSpace2D f x :=
  angMom2D_smul hf_inv g x.1

private noncomputable def so2ActionCLM (g : SO2) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.mulVecLin g.1).prodMap (Matrix.mulVecLin g.1))

/-- $SO(2)$-invariance of the 2D Maggiore symplectic form $\omega_2$ whenever $a$ and $f$ are
rotationally invariant. -/
theorem maggioreTwoForm2D_smul_invariant {a f : (Fin 2 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (ha_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), a (g • p) = a p)
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p) (g : SO2) :
    TauCeti.SmoothForm.mpullback (fun x : phaseSpace2D ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1)
          (I' := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))) (G := SO2) (M := phaseSpace2D) (n := ∞) g)
        (maggioreTwoForm2D a f ha hf hf0) =
      maggioreTwoForm2D a f ha hf hf0 := by
  apply TauCeti.SmoothBundleForm.ext_eval₂
  intro x v w
  rw [TauCeti.SmoothForm.eval₂_mpullback, maggioreTwoForm2D_eval₂, maggioreTwoForm2D_eval₂]
  have hmf (u : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x) :
      NormedSpace.fromTangentSpace (g • x).1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (g • x)
          (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
            𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (fun y : phaseSpace2D ↦ g • y) x u)) =
        g • NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x u) := by
    have hcomp : Subtype.val ∘ (fun y : phaseSpace2D ↦ g • y) =
        (so2ActionCLM g : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∘
          Subtype.val := rfl
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply hcomp]
    rw [mfderiv_eq_fderiv, (so2ActionCLM g).fderiv]
    rfl
  rw [hmf v, hmf w]
  have hg := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.2
  set v₀ := NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v)
  set w₀ := NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x w)
  rw [so2_smul_phase_val]
  simp only [gupBilinForm_apply, maggioreL2D_apply]
  rw [angMom2D_smul hf_inv, so2_smul_prod, hf_inv, ha_inv]
  simp only [so2_smul_prod, Fin.sum_univ_two, leviCivita2_zero_zero, leviCivita2_zero_one,
    leviCivita2_one_zero, leviCivita2_one_one, so2_smul_vec, Matrix.mulVec, dotProduct, ← hg.1,
    show g.1 1 0 = -g.1 0 1 by linarith [hg.2.1]]
  have h1 : (g.1 0 0 * v₀.1 0 + g.1 0 1 * v₀.1 1) * (g.1 0 0 * w₀.2 0 + g.1 0 1 * w₀.2 1) +
      (-g.1 0 1 * v₀.1 0 + g.1 0 0 * v₀.1 1) * (-g.1 0 1 * w₀.2 0 + g.1 0 0 * w₀.2 1) =
      (g.1 0 0 ^ 2 + g.1 0 1 ^ 2) * (v₀.1 0 * w₀.2 0 + v₀.1 1 * w₀.2 1) := by ring
  have h2 : (g.1 0 0 * v₀.2 0 + g.1 0 1 * v₀.2 1) * (g.1 0 0 * w₀.1 0 + g.1 0 1 * w₀.1 1) +
      (-g.1 0 1 * v₀.2 0 + g.1 0 0 * v₀.2 1) * (-g.1 0 1 * w₀.1 0 + g.1 0 0 * w₀.1 1) =
      (g.1 0 0 ^ 2 + g.1 0 1 ^ 2) * (v₀.2 0 * w₀.1 0 + v₀.2 1 * w₀.1 1) := by ring
  have h3 : (g.1 0 0 * v₀.2 0 + g.1 0 1 * v₀.2 1) * (-g.1 0 1 * w₀.2 0 + g.1 0 0 * w₀.2 1) -
      (-g.1 0 1 * v₀.2 0 + g.1 0 0 * v₀.2 1) * (g.1 0 0 * w₀.2 0 + g.1 0 1 * w₀.2 1) =
      (g.1 0 0 ^ 2 + g.1 0 1 ^ 2) * (v₀.2 0 * w₀.2 1 - v₀.2 1 * w₀.2 0) := by ring
  rw [h1, h2]
  linear_combination
    (f x.1.2 ^ 2)⁻¹ * (a x.1.2 * angMom2D f x.1) * h3 +
    (hg.2.2) * (-(f x.1.2)⁻¹ * (v₀.1 0 * w₀.2 0 + v₀.1 1 * w₀.2 1) +
      (f x.1.2)⁻¹ * (v₀.2 0 * w₀.1 0 + v₀.2 1 * w₀.1 1) +
      (f x.1.2 ^ 2)⁻¹ * (a x.1.2 * angMom2D f x.1) * (v₀.2 0 * w₀.2 1 - v₀.2 1 * w₀.2 0))

/-! ### 3. $\mathfrak{so}(2)$ generator, fundamental vector field, moment map, and eq. `(2.10)` -/

/-- One-parameter rotation subgroup $\theta \mapsto R(\theta) \in SO(2)$
(`main.tex`, lines 190–196). -/
noncomputable def so2Rot (θ : ℝ) : SO2 :=
  so2EquivCircle.symm (Circle.exp θ)

@[simp]
lemma so2Rot_val (θ : ℝ) :
    (so2Rot θ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by
  simp [so2Rot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

@[simp] lemma so2Rot_zero : so2Rot 0 = 1 := by simp [so2Rot, Circle.exp_zero]

/-- Smoothness of the one-parameter subgroup $\theta \mapsto R(\theta) \in SO(2)$. -/
theorem contMDiff_so2Rot : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ so2Rot := by
  have hcomp : so2Rot = fun θ : ℝ ↦ so2DiffeomorphCircle.symm (Circle.exp θ) := by
    funext θ; simp [so2Rot]
  rw [hcomp]
  exact so2DiffeomorphCircle.symm.contMDiff.comp (contMDiff_circleExp.of_le le_top)

/-- Derivative at $\theta = 0$ of $\theta \mapsto R(\theta)$ equals the matrix
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ (`leviCivita2`, `main.tex` lines 198–201). -/
theorem hasDerivAt_so2Rot_val :
    HasDerivAt (fun θ : ℝ ↦ (so2Rot θ : Matrix (Fin 2) (Fin 2) ℝ)) leviCivita2 0 := by
  have h00 : HasDerivAt (fun θ ↦ Real.cos θ) 0 0 := by simpa using Real.hasDerivAt_cos 0
  have h01 : HasDerivAt (fun θ ↦ Real.sin θ) 1 0 := by simpa using Real.hasDerivAt_sin 0
  refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, so2Rot_val, leviCivita2,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · exact h00
  · exact h01
  · exact h01.neg
  · exact h00

/-- Canonical generator $\xi_0 \in \mathfrak{so}(2)$ corresponding to
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ (`main.tex`, lines 198–201). -/
noncomputable def so2Gen : GroupLieAlgebra (𝓡 1) SO2 :=
  mfderiv 𝓘(ℝ) (𝓡 1) so2Rot 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)

/-- Nonvanishing of the canonical $\mathfrak{so}(2)$ generator `so2Gen`. -/
theorem so2Gen_ne_zero : so2Gen ≠ 0 := by
  let u₁ : TangentSpace 𝓘(ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  have hu₁ : NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ) u₁ = (1 : ℝ) :=
    ContinuousLinearEquiv.apply_symm_apply _ 1
  have hcomp : (fun θ : ℝ ↦ (so2Rot θ).1 0 1) = Real.sin := by
    funext θ
    simp [so2Rot_val]
  have hd : mvfderiv 𝓘(ℝ) (fun θ : ℝ ↦ (so2Rot θ).1 0 1) 0 u₁ = 1 := by
    rw [hcomp, TauCeti.mvfderiv_eq_fderiv_apply]
    have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    rw [hsin.hasFDerivAt.fderiv, ← NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (0 : ℝ) u₁, hu₁]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hchain : mvfderiv 𝓘(ℝ) (fun θ : ℝ ↦ (so2Rot θ).1 0 1) 0 u₁ =
      mvfderiv (𝓡 1) (fun g : SO2 ↦ g.1 0 1) 1 so2Gen := by
    have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ) (fun g : SO2 ↦ g.1 0 1) (so2Rot 0) :=
      contMDiff_so2_entry01.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ) (𝓡 1) so2Rot 0 := contMDiff_so2Rot.mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply 0 h1 h2 u₁
    have heq : ∀ (g₁ g₂ : SO2), g₁ = g₂ →
        ∀ (v₁ : TangentSpace (𝓡 1) g₁) (v₂ : TangentSpace (𝓡 1) g₂),
        (v₁ : EuclideanSpace ℝ (Fin 1)) = v₂ →
        mfderiv (𝓡 1) 𝓘(ℝ) (fun g : SO2 ↦ g.1 0 1) g₁ v₁ =
          mfderiv (𝓡 1) 𝓘(ℝ) (fun g : SO2 ↦ g.1 0 1) g₂ v₂ := by
      rintro g₁ _ rfl v₁ _ rfl
      rfl
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
    exact hc.trans (heq (so2Rot 0) 1 so2Rot_zero _ so2Gen rfl)
  intro h0
  rw [hchain, h0, map_zero] at hd
  exact one_ne_zero hd.symm

/-- Trivial Lie ring structure on $\mathbb{R}$ for $\mathfrak{so}(2) \simeq \mathbb{R}$. -/
local instance instLieRingReal : LieRing ℝ := LieRing.ofAssociativeRing

/-- Trivial real Lie algebra structure on $\mathbb{R}$. -/
local instance instLieAlgebraReal : LieAlgebra ℝ ℝ := LieAlgebra.ofAssociativeAlgebra

/-- Lie algebra isomorphism $\mathbb{R} \simeq_{\mathrm{Lie}} \mathfrak{so}(2)$ sending
$1 \mapsto \xi_0$ (`main.tex`, line 198). -/
noncomputable def so2LieEquiv : ℝ ≃ₗ⁅ℝ⁆ GroupLieAlgebra (𝓡 1) SO2 :=
  let f : ℝ →ₗ[ℝ] GroupLieAlgebra (𝓡 1) SO2 := LinearMap.toSpanSingleton ℝ _ so2Gen
  have hinj : Function.Injective f := fun a b h ↦ by
    have h0 : (a - b) • so2Gen = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h
    by_contra hab
    exact so2Gen_ne_zero ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hab))
  have hfin : Module.finrank ℝ ℝ = Module.finrank ℝ (GroupLieAlgebra (𝓡 1) SO2) := by
    simp [GroupLieAlgebra, Module.finrank_self]
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  { LinearEquiv.ofBijective f ⟨hinj, hsurj⟩ with
    map_lie' := fun {x y} ↦ by
      change f (x * y - y * x) = ⁅x • so2Gen, y • so2Gen⁆
      rw [mul_comm y x, sub_self, map_zero, lie_smul, smul_lie, lie_self, smul_zero, smul_zero] }

@[simp]
lemma so2LieEquiv_apply (c : ℝ) : so2LieEquiv c = c • so2Gen := by rfl

/-- `so2LieEquiv` maps $1 \in \mathbb{R}$ to the generator $\xi_0 \in \mathfrak{so}(2)$. -/
lemma so2LieEquiv_one : so2LieEquiv 1 = so2Gen := by simp [so2LieEquiv_apply]

/-- Fundamental vector field of `so2Gen` on `(Fin 2 → ℝ) × (Fin 2 → ℝ)` matching eq. `(2.9)`
(`main.tex`, lines 203–206). -/
theorem fundamentalVectorField_so2Gen_prod (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    TauCeti.fundamentalVectorField 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) so2Gen x =
      (![x.1 1, -x.1 0], ![x.2 1, -x.2 0]) := by
  let u₁ : TangentSpace 𝓘(ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  have hu₁ : NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ) u₁ = (1 : ℝ) :=
    ContinuousLinearEquiv.apply_symm_apply _ 1
  have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (fun g : SO2 ↦ g • x) (so2Rot 0) :=
    (ContMDiffSMul.contMDiff_smul_const (I := 𝓡 1)
      (I' := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))) (G := SO2) (n := ∞) x).mdifferentiableAt
      (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ) (𝓡 1) so2Rot 0 := contMDiff_so2Rot.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply 0 h1 h2 u₁
  rw [← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply] at hc
  have hfd : HasFDerivAt (fun θ : ℝ ↦ so2Rot θ • x)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (![x.1 1, -x.1 0], ![x.2 1, -x.2 0])) 0 := by
    have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
    have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hvec (v : Fin 2 → ℝ) :
        HasDerivAt (fun θ : ℝ ↦ so2Rot θ • v) ![v 1, -v 0] 0 := by
      refine hasDerivAt_pi.2 fun i ↦ ?_
      fin_cases i
      · simp only [so2_smul_vec, so2Rot_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simpa [mul_zero, zero_add, add_zero, one_mul] using
          (hcos.mul_const (v 0)).fun_add (hsin.mul_const (v 1))
      · simp only [so2_smul_vec, so2Rot_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simpa [mul_zero, zero_add, add_zero, one_mul, neg_zero] using
          (hsin.fun_neg.mul_const (v 0)).fun_add (hcos.mul_const (v 1))
    exact ((hvec x.1).prodMk (hvec x.2)).hasFDerivAt
  have hgen : ∀ (g₁ g₂ : SO2), g₁ = g₂ →
      ∀ (v₁ : TangentSpace (𝓡 1) g₁) (v₂ : TangentSpace (𝓡 1) g₂),
      (v₁ : EuclideanSpace ℝ (Fin 1)) = v₂ →
      mvfderiv (𝓡 1) (fun g : SO2 ↦ g • x) g₁ v₁ =
        mvfderiv (𝓡 1) (fun g : SO2 ↦ g • x) g₂ v₂ := by
    rintro g₁ _ rfl v₁ _ rfl; rfl
  have heq := hgen 1 (so2Rot 0) so2Rot_zero.symm so2Gen (mfderiv 𝓘(ℝ) (𝓡 1) so2Rot 0 u₁) rfl
  have hres : mvfderiv (𝓡 1) (fun g : SO2 ↦ g • x) 1 so2Gen =
      (![x.1 1, -x.1 0], ![x.2 1, -x.2 0]) := by
    rw [heq, ← hc]
    change mvfderiv 𝓘(ℝ) (fun θ : ℝ ↦ so2Rot θ • x) 0 u₁ = _
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hfd.fderiv,
      ← NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (0 : ℝ) u₁, hu₁]
    simp
  rw [TauCeti.fundamentalVectorField_apply]
  exact (mvfderiv_apply_eq_mfderiv_apply (fun g : SO2 ↦ g • x) 1 so2Gen).symm.trans hres

/-- Fundamental vector field of `so2Gen` on $\mathcal{M}_2$ (`phaseSpace2D`), matching
eq. `(2.9)` (`main.tex`, lines 203–206). -/
theorem fundamentalVectorField_so2Gen_phaseSpace2D (x : phaseSpace2D) :
    TauCeti.Manifold.tangentSpaceOpenEquiv x
        (TauCeti.fundamentalVectorField 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) so2Gen x) =
      (![x.1.1 1, -x.1.1 0], ![x.1.2 1, -x.1.2 0]) := by
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.fundamentalVectorField_apply]
  have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (fun g : SO2 ↦ g • x) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (I := 𝓡 1)
      (I' := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))) (G := SO2) (n := ∞) x).mdifferentiableAt
      (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
      𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (Subtype.val : phaseSpace2D → (Fin 2 → ℝ) × (Fin 2 → ℝ))
      ((1 : SO2) • x) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hcomp : Subtype.val ∘ (fun g : SO2 ↦ g • x) = fun g : SO2 ↦ g • x.1 := rfl
  have hc := mfderiv_comp_apply (1 : SO2) h2 h1 so2Gen
  rw [hcomp, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hc
  have hprod := fundamentalVectorField_so2Gen_prod x.1
  rw [TauCeti.fundamentalVectorField_apply] at hprod
  exact hc.symm.trans hprod

/-- Smoothness of `angMom2D f` on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem contDiff_angMom2D {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    ContDiff ℝ ∞ (angMom2D f) :=
  ((hf.comp contDiff_snd).inv fun y ↦ hf0 y.2).mul
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      contDiff_fst).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        contDiff_snd)).sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        contDiff_fst).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
          contDiff_snd)))

/-- Smoothness of `angMomOnPhaseSpace2D f` on $\mathcal{M}_2$ (`phaseSpace2D`). -/
theorem contMDiff_angMomOnPhaseSpace2D {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    ContMDiff 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) ∞ (angMomOnPhaseSpace2D f) :=
  (contDiff_angMom2D hf hf0).contMDiff.comp contMDiff_subtype_val

private lemma mvfderiv_angMomOnPhaseSpace2D {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (x : phaseSpace2D)
    (v : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x) :
    mvfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (angMomOnPhaseSpace2D f) x v =
      fderiv ℝ (angMom2D f) x.1
        (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v)) := by
  have hcomp : angMomOnPhaseSpace2D f = angMom2D f ∘ Subtype.val := rfl
  have hcd : ContMDiff 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) ∞ (angMom2D f) :=
    (contDiff_angMom2D hf hf0).contMDiff
  have hfd : MDifferentiableAt 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) (angMom2D f) x.1 :=
    hcd.mdifferentiableAt (by simp)
  rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, mfderiv_comp_apply x hfd
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v,
    TauCeti.Manifold.mfderiv_subtype_val, mfderiv_eq_fderiv]
  rfl

/-- Moment map $\mu : \mathcal{M}_2 \to \mathfrak{so}(2)^*$ dualizing `angMomOnPhaseSpace2D`
via `so2LieEquiv` (`main.tex`, lines 197–210). -/
noncomputable def maggioreMomentMap2D (f : (Fin 2 → ℝ) → ℝ) (x : phaseSpace2D) :
    Module.Dual ℝ (GroupLieAlgebra (𝓡 1) SO2) :=
  angMomOnPhaseSpace2D f x • so2LieEquiv.symm.toLinearMap

@[simp]
lemma maggioreMomentMap2D_so2Gen (f : (Fin 2 → ℝ) → ℝ) (x : phaseSpace2D) :
    maggioreMomentMap2D f x so2Gen = angMomOnPhaseSpace2D f x := by
  have h : so2LieEquiv.symm so2Gen = 1 := by
    rw [← so2LieEquiv_one, so2LieEquiv.symm_apply_apply]
  simp [maggioreMomentMap2D, h]

/-- Repaired eq. `(2.10)` (`main.tex`, line 210): contraction $\xi_0 \mathbin{\lrcorner} \omega_2$
with the fundamental vector field equals $dJ$ in coordinates. -/
theorem maggiore2D_eq210_repaired {a f : (Fin 2 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hode : ∀ p (i : Fin 2), f p * fderiv ℝ f p (Pi.single i 1) = -a p * p i)
    (x : phaseSpace2D) (v : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x) :
    TauCeti.SmoothBundleForm.eval₂ (maggioreTwoForm2D a f ha hf hf0) x
        (TauCeti.fundamentalVectorField 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) so2Gen x) v =
      mvfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (angMomOnPhaseSpace2D f) x v ∧
    mvfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (angMomOnPhaseSpace2D f) x v =
      (f x.1.2)⁻¹ * (x.1.2 1 * v.1 0 - x.1.2 0 * v.1 1 -
        (x.1.1 1 - (a x.1.2 / f x.1.2) * x.1.2 0 * angMom2D f x.1) * v.2 0 +
        (x.1.1 0 + (a x.1.2 / f x.1.2) * x.1.2 1 * angMom2D f x.1) * v.2 1) := by
  let v' : (Fin 2 → ℝ) × (Fin 2 → ℝ) := v
  have hv₀ : NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v) = v' :=
    (NormedSpace.fromTangentSpace_apply x.1 _).trans
      (TauCeti.Manifold.tangentSpaceOpenEquiv_apply x v)
  have hm := mvfderiv_angMomOnPhaseSpace2D hf hf0 x v
  have hrd : fderiv ℝ (angMom2D f) x.1
      (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v)) =
      (f x.1.2)⁻¹ * (x.1.2 1 * v.1 0 - x.1.2 0 * v.1 1 -
        (x.1.1 1 - (a x.1.2 / f x.1.2) * x.1.2 0 * angMom2D f x.1) * v.2 0 +
        (x.1.1 0 + (a x.1.2 / f x.1.2) * x.1.2 1 * angMom2D f x.1) * v.2 1) := by
    rw [fderiv_angMom2D_of_ode (hf.differentiable (by simp) x.1.2) (hf0 x.1.2) (hode x.1.2), hv₀]
  refine ⟨?_, hm.trans hrd⟩
  have hfv :
      NormedSpace.fromTangentSpace x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv x
            (TauCeti.fundamentalVectorField 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) so2Gen x)) =
        (![x.1.1 1, -x.1.1 0], ![x.1.2 1, -x.1.2 0]) := by
    rw [fundamentalVectorField_so2Gen_phaseSpace2D]
    exact NormedSpace.fromTangentSpace_apply x.1 _
  rw [hm, hrd, maggioreTwoForm2D_eval₂, hfv, hv₀]
  simp only [gupBilinForm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, maggioreL2D_apply, leviCivita2_zero_zero, leviCivita2_zero_one,
    leviCivita2_one_zero, leviCivita2_one_one]
  have hf_ne : f x.1.2 ≠ 0 := hf0 x.1.2
  field_simp [hf_ne]
  ring

/-- Counterexample showing the printed eq. `(2.10)` (`main.tex`, line 210) differs from $dJ$ at
$f \equiv 1$, $a \equiv 0$, $(q, p) = ((1, 0), (0, 1))$, and $v = ((1, 0), (0, 0))$. -/
theorem maggiore2D_eq210_printed_counterexample :
    let f : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let a : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let x : phaseSpace2D := ⟨(![1, 0], ![0, 1]), by simp⟩
    let v : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x := (![1, 0], ![0, 0])
    let printedEq210 : ℝ :=
      (f x.1.2)⁻¹ * (x.1.2 1 * v.2 0 - x.1.2 0 * v.2 1 -
        (x.1.1 1 + (a x.1.2 / f x.1.2 ^ 2) * x.1.2 0 * angMom2D f x.1) * v.2 0 +
        (x.1.1 0 + (a x.1.2 / f x.1.2 ^ 2) * x.1.2 1 * angMom2D f x.1) * v.2 1)
    (∀ p (i : Fin 2), f p * fderiv ℝ f p (Pi.single i 1) = -a p * p i) ∧
      printedEq210 = 0 ∧
      mvfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (angMomOnPhaseSpace2D f) x v = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro p i
    simp
  · simp
  · have hrep := (maggiore2D_eq210_repaired (a := fun _ ↦ 0) (f := fun _ ↦ 1) contDiff_const
      contDiff_const (fun _ ↦ one_ne_zero) (fun p i ↦ by simp)
      ⟨(![1, 0], ![0, 1]), by simp⟩ (![1, 0], ![0, 0])).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_mul, mul_zero,
      sub_zero, zero_mul, add_zero, div_one] at hrep
    exact hrep

/-- `maggioreMomentMap2D` is a moment map (`TauCeti.SmoothTwoForm.IsMomentMap`) for the
$SO(2)$-action on $(\mathcal{M}_2, \omega_2)$ (`main.tex`, lines 197–210). -/
theorem maggioreTwoForm2D_isMomentMap {a f : (Fin 2 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hode : ∀ p (i : Fin 2), f p * fderiv ℝ f p (Pi.single i 1) = -a p * p i) :
    (maggioreTwoForm2D a f ha hf hf0).IsMomentMap
      (TauCeti.InfinitesimalAction.fundamental (𝓡 1) SO2 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
        phaseSpace2D)
      (maggioreMomentMap2D f) := by
  have hJ := contMDiff_angMomOnPhaseSpace2D hf hf0
  rw [TauCeti.SmoothTwoForm.isMomentMap_iff]
  intro Z
  set c : ℝ := so2LieEquiv.symm Z
  have hZ : Z = c • so2Gen := by
    rw [← so2LieEquiv_apply, so2LieEquiv.apply_symm_apply]
  have hfun : (fun x : phaseSpace2D ↦ maggioreMomentMap2D f x Z) =
      fun x : phaseSpace2D ↦ c • angMomOnPhaseSpace2D f x := by
    funext x
    simp [maggioreMomentMap2D, c, mul_comm, smul_eq_mul]
  rw [hfun]
  refine ⟨(contMDiff_const (I := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (I' := 𝓘(ℝ)) (c := c)).smul hJ, ?_⟩
  rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff]
  intro x v
  rw [TauCeti.InfinitesimalAction.fundamental_apply, hZ, TauCeti.fundamentalVectorField_smul,
    Pi.smul_apply, TauCeti.SmoothBundleForm.eval₂_smul_left, smul_eq_mul,
    (maggiore2D_eq210_repaired ha hf hf0 hode x v).1]
  have hmv := congrArg (fun L : _ →L[ℝ] ℝ ↦ L v)
    (TauCeti.mvfderiv_const_smul (I := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (hJ.mdifferentiableAt (by simp)) c)
  rw [← smul_eq_mul, hmv]
  rfl

/-! ### 4. Constant rank, constraint surface $S_2 = J^{-1}(0)$, and collinearity -/

/-- Every point of $\mathcal{M}_2$ is a regular point of $J$ (`main.tex`, line 212). -/
theorem angMomOnPhaseSpace2D_isRegularPoint {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (x : phaseSpace2D) :
    TauCeti.IsRegularPoint 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) (angMomOnPhaseSpace2D f) x := by
  rw [TauCeti.isRegularPoint_iff_mvfderiv_ne_zero]
  intro h0
  have heval (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : fderiv ℝ (angMom2D f) x.1 v = 0 := by
    have hv : NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv x
          (v : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x)) = v :=
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 _).trans
        (TauCeti.Manifold.tangentSpaceOpenEquiv_apply x v)
    have hm := mvfderiv_angMomOnPhaseSpace2D hf hf0 x v
    rw [hv] at hm
    have h0v : mvfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (angMomOnPhaseSpace2D f) x v = 0 := by
      rw [h0]
      rfl
    exact hm.symm.trans h0v
  have hraw := (hasFDerivAt_angMom2D_raw (hf.differentiable (by simp) x.1.2) (hf0 x.1.2)).fderiv
  by_cases hp : x.1.2 = 0
  · have hq := heval (0, ![-x.1.1 1, x.1.1 0])
    rw [hraw] at hq
    simp only [hp, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero,
      zero_sub, zero_mul, sub_zero, zero_div] at hq
    have hsum : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : (f 0)⁻¹ * (x.1.1 0 ^ 2 + x.1.1 1 ^ 2) = 0)).resolve_left
        (inv_ne_zero (hf0 0))
    exact ((mem_phaseSpace2D _).mp x.2) (eq_zero_of_sq_add_sq_eq_zero hsum)
  · have hqv := heval (![x.1.2 1, -x.1.2 0], 0)
    rw [hraw] at hqv
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
      smul_eq_mul] at hqv
    have hsum : x.1.2 0 ^ 2 + x.1.2 1 ^ 2 = 0 :=
      (mul_eq_zero.mp
        (by linarith : (f x.1.2)⁻¹ * (x.1.2 0 ^ 2 + x.1.2 1 ^ 2) = 0)).resolve_left
        (inv_ne_zero (hf0 x.1.2))
    exact hp (eq_zero_of_sq_add_sq_eq_zero hsum)

/-- Constant rank $1$ of $J : \mathcal{M}_2 \to \mathbb{R}$ (`main.tex`, line 212). -/
theorem angMomOnPhaseSpace2D_mfderivRank_eq_one {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (x : phaseSpace2D) :
    TauCeti.mfderivRank 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) (angMomOnPhaseSpace2D f) x = 1 := by
  have h := (TauCeti.isRegularPoint_iff_mfderivRank_eq
    (I := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))) (J := 𝓘(ℝ))).mp
    (angMomOnPhaseSpace2D_isRegularPoint hf hf0 x)
  simpa using h

/-- $0 \in \mathbb{R}$ is a regular value of $J : \mathcal{M}_2 \to \mathbb{R}$. -/
theorem angMomOnPhaseSpace2D_isRegularValue {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.IsRegularValue 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) (angMomOnPhaseSpace2D f) 0 :=
  TauCeti.isRegularValue_iff.mpr fun x _ ↦ angMomOnPhaseSpace2D_isRegularPoint hf hf0 x

/-- The constraint surface $S_2 = J^{-1}(0) \subset \mathcal{M}_2$ (`main.tex`, lines 212–214). -/
abbrev constraintSurface2D (f : (Fin 2 → ℝ) → ℝ) : Type :=
  {x : phaseSpace2D // angMomOnPhaseSpace2D f x = 0}

/-- Collinearity characterization of $S_2 = J^{-1}(0)$ (`main.tex`, lines 214–215):
$J(q, p) = 0 \iff \exists \alpha \in \mathbb{R},\, p = \alpha q$. -/
theorem mem_constraintSurface2D_iff_exists_smul {f : (Fin 2 → ℝ) → ℝ} (hf0 : ∀ p, f p ≠ 0)
    (x : phaseSpace2D) :
    angMomOnPhaseSpace2D f x = 0 ↔ ∃ α : ℝ, x.1.2 = α • x.1.1 := by
  constructor
  · intro hJ
    have hdet : x.1.1 0 * x.1.2 1 - x.1.1 1 * x.1.2 0 = 0 :=
      (mul_eq_zero.mp hJ).resolve_left (inv_ne_zero (hf0 x.1.2))
    have hqnorm : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 ≠ 0 :=
      fun h0 ↦ ((mem_phaseSpace2D _).mp x.2) (eq_zero_of_sq_add_sq_eq_zero h0)
    refine ⟨(x.1.1 0 * x.1.2 0 + x.1.1 1 * x.1.2 1) / (x.1.1 0 ^ 2 + x.1.1 1 ^ 2), ?_⟩
    ext i
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      field_simp [hqnorm]
      linear_combination -x.1.1 1 * hdet
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      field_simp [hqnorm]
      linear_combination x.1.1 0 * hdet
  · rintro ⟨α, hp⟩
    rw [angMomOnPhaseSpace2D_apply, angMom2D_apply, hp]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Collinearity characterization in subspace form: $J(q, p) = 0 \iff p \in \mathrm{span}(q)$
(`main.tex`, eq. `(2.11)`). -/
theorem mem_constraintSurface2D_iff_collinear {f : (Fin 2 → ℝ) → ℝ} (hf0 : ∀ p, f p ≠ 0)
    (x : phaseSpace2D) :
    angMomOnPhaseSpace2D f x = 0 ↔ x.1.2 ∈ Submodule.span ℝ {x.1.1} := by
  rw [mem_constraintSurface2D_iff_exists_smul hf0, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- Preferred $3$-dimensional manifold charted-space structure on $S_2 = J^{-1}(0)$. -/
@[instance_reducible]
noncomputable def constraintSurface2DChartedSpace {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    ChartedSpace (Fin 3 → ℝ) (constraintSurface2D f) :=
  TauCeti.regularLevelChartedSpace
    (fun _ _ ↦ (contMDiff_angMomOnPhaseSpace2D hf hf0).contMDiffAt.of_le (by simp))
    (angMomOnPhaseSpace2D_isRegularValue hf hf0)
    (by simp [Module.finrank_prod])

/-- $S_2 = J^{-1}(0)$ is a smooth $3$-dimensional manifold (`main.tex`, lines 212–216). -/
theorem constraintSurface2D_isManifold {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    let _ := constraintSurface2DChartedSpace hf hf0
    IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ (constraintSurface2D f) :=
  TauCeti.isManifold_regularLevel (by simp)
    (fun _ _ ↦ (contMDiff_angMomOnPhaseSpace2D hf hf0).contMDiffAt)
    (angMomOnPhaseSpace2D_isRegularValue hf hf0)
    (by simp [Module.finrank_prod])

/-- The inclusion $S_2 \hookrightarrow \mathcal{M}_2$ is a $C^\infty$ smooth embedding
(`main.tex`, lines 212–213). -/
theorem constraintSurface2D_isSmoothEmbedding {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    let _ := constraintSurface2DChartedSpace hf hf0
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞
      (Subtype.val : constraintSurface2D f → phaseSpace2D) :=
  TauCeti.isSmoothEmbedding_coe_regularLevel (by simp)
    (fun _ _ ↦ (contMDiff_angMomOnPhaseSpace2D hf hf0).contMDiffAt)
    (angMomOnPhaseSpace2D_isRegularValue hf hf0)
    (by simp [Module.finrank_prod])

/-- The tangent space of $S_2 = J^{-1}(0)$ embeds onto $\ker(dJ_x)$. -/
theorem constraintSurface2D_range_mfderiv {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (x : constraintSurface2D f) :
    let _ := constraintSurface2DChartedSpace hf hf0
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (Subtype.val : constraintSurface2D f → phaseSpace2D) x).range =
      (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) (angMomOnPhaseSpace2D f) x.1).ker :=
  TauCeti.range_mfderiv_coe_regularLevel _ _ _ x

end Papers.arxiv_2511_20440

end
