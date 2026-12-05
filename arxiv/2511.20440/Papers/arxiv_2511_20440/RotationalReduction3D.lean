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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Projection
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Opens
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue.Rank
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.Topology.Algebra.OrthogonalGroup
public import Papers.arxiv_2511_20440.GUPAlgebra
public import Papers.arxiv_2511_20440.InvariantBundles
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Three-Dimensional Rotationally Invariant GUP Algebra, Moment Map, and Rank Analysis

Formalization of Subsection 2.2 (`\label{Sec:3-d}`, `main.tex` L260–303, 318) of Matteo Bruno and
Sebastiano Segreto, *"Generalized Uncertainty Principle theory with a single constraint"*
(`arXiv:2511.20440`). The collinear bundle trivialization and symplectic quotient
$\mathcal{M}_3 \sslash SO(3)$ (`main.tex` L303–332) continue in `SymplecticQuotient3D`.

## Main declarations

* `leviCivita3`, `phaseSpace3D`, `maggioreJ3D`, `maggioreL3D`, `maggioreTwoForm3D`: 3D Maggiore
  GUP phase space $\mathcal{M}_3 = (\mathbb{R}^3 \setminus \{0\}) \times \mathbb{R}^3$, angular
  momentum $J_i = f(p)^{-1} \epsilon_{ijk} q_j p_k$, and deformed symplectic two-form `(2.17)`.
* `maggiore3D_poissonBracket_q_q`, `_J_q`, `_J_p`, `_J_J`, `maggioreTwoForm3D_isSymplectic`,
  `gaussianMaggiore3D_witness`: 3D Maggiore Poisson algebra, symplecticity under radial $a, f$
  with $f \partial_{p_i} f = -a p_i$, and Gaussian witness.
* `SO3`, `so3Gen`, `maggioreMomentMap3D`, `maggioreTwoForm3D_isMomentMap`,
  `maggioreTwoForm3D_isEquivariantMomentMap`: smooth proper non-free $SO(3) \curvearrowright
  \mathcal{M}_3$, $\mathfrak{so}(3)$ basis $T_i$, and equivariant moment map $\mu$.
* `maggiore3D_eq220_repaired`, `maggiore3D_eq220_printed_counterexample`,
  `maggiore3D_eq221_repaired`, `maggiore3D_eq221_printed_counterexample`: repaired differential
  identities and counterexamples to the printed $dq$-block signs in eqs. `(2.20)`–`(2.21)`.
* `maggioreJ3D_zero_not_isRegularValue`, `maggioreJ3D_mfderivRank_eq_two`,
  `stabilizer_phaseSpace3D_conj_so2`: singularity of $0$, constant rank $2$ on $\mu^{-1}(0)$, and
  stabilizer conjugacy to $SO(2) \subset SO(3)$.

## Source correspondence

Subsection 2.2 (`\label{Sec:3-d}`, `main.tex` L260–303, 318), eqs. `(2.17)`–`(2.21)`, and
Appendix B (`\label{App:B}`, L585–601).

## Formalization Notes

Eq. `(2.20)` (`main.tex` L293) prints $-\epsilon_{ijk} \xi^i p_k dq_j$ instead of
$+\epsilon_{ijk} \xi^i p_k dq_j$, and eq. `(2.21)` (`main.tex` L297–301) negates the $dq$-block
and omits $f(p)^{-1}$. Both repaired identities and counterexamples to the printed formulas are
proved below.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2511_20440

/-! ### 1. 3D Levi-Civita symbol, cross product, and $SO(3)$ identities -/

/-- Three-dimensional Levi-Civita symbol $\epsilon_{ijk}$ on `Fin 3`. -/
def leviCivita3 (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

/-- Unfolding lemma for `leviCivita3`. -/
lemma leviCivita3_def (i j k : Fin 3) : leviCivita3 i j k =
    if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
    else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
    else 0 := by rfl
/-- Antisymmetry of `leviCivita3` in its first two indices. -/
theorem leviCivita3_swap12 (i j k : Fin 3) : leviCivita3 j i k = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]
/-- Antisymmetry of `leviCivita3` in its last two indices. -/
theorem leviCivita3_swap23 (i j k : Fin 3) : leviCivita3 i k j = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]
/-- Cyclic invariance of `leviCivita3`. -/
theorem leviCivita3_cyclic (i j k : Fin 3) : leviCivita3 j k i = leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]
/-- Contraction identity $\sum_k \epsilon_{ijk} \epsilon_{lmk} = \delta_{il}\delta_{jm} -
\delta_{im}\delta_{jl}$. -/
theorem leviCivita3_contract_last (i j l m : Fin 3) :
    (∑ k : Fin 3, leviCivita3 i j k * leviCivita3 l m k) =
      (if i = l then (1 : ℝ) else 0) * (if j = m then 1 else 0) -
        (if i = m then 1 else 0) * (if j = l then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp [leviCivita3]
/-- Bridge between $\sum_{j,k} \epsilon_{ijk} u_j v_k$ and `crossProduct u v` on `Fin 3 → ℝ`. -/
theorem leviCivita3_cross_eq_crossProduct (u v : Fin 3 → ℝ) :
    (fun i : Fin 3 ↦ ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u j * v k) =
      crossProduct u v := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three, leviCivita3, crossProduct] <;> ring
private lemma transpose_mulVec_cross_eq_det_smul (A : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : Fin 3 → ℝ) : Aᵀ *ᵥ crossProduct (A *ᵥ u) (A *ᵥ v) = A.det • crossProduct u v := by
  ext l; fin_cases l <;>
    simp [Matrix.det_fin_three, Fin.sum_univ_three, Matrix.mulVec, dotProduct, crossProduct] <;>
    ring
/-- Rotational covariance $(R u) \times (R v) = R (u \times v)$ for
$R \in SO(3)$ (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`). -/
theorem so3_crossProduct_mulVec (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : Fin 3 → ℝ) : crossProduct (g.1 *ᵥ u) (g.1 *ᵥ v) = g.1 *ᵥ crossProduct u v := by
  have hmul : g.1 * g.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 g.2.1
  have hdet : g.1.det = 1 := by simpa using g.2.2
  have h1 := congr_arg (g.1 *ᵥ ·) (transpose_mulVec_cross_eq_det_smul g.1 u v)
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, hdet, one_smul] at h1; exact h1
/-- Norm-square preservation $\sum_i (R v)_i^2 = \sum_i v_i^2$ for $R \in SO(3)$. -/
theorem so3_sum_sq_mulVec (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    (∑ i : Fin 3, (g.1 *ᵥ v) i ^ 2) = ∑ i : Fin 3, v i ^ 2 := by
  simpa only [dotProduct, sq] using
    (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec).1 g.2.1 v v
private lemma vec3_sq_sum_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 := fun h0 ↦ hv <| funext fun i ↦ by
  have _ := sq_nonneg (v 0); have _ := sq_nonneg (v 1); have _ := sq_nonneg (v 2)
  fin_cases i <;> exact sq_eq_zero_iff.mp (by dsimp; linarith)

/-! ### 2. 3D Maggiore GUP algebra, Poisson brackets, and symplectic form on $\mathcal{M}_3$ -/

/-- Punctured 3D configuration space $B_3 = \mathbb{R}^3 \setminus \{0\}$. -/
def configSpace3D : TopologicalSpace.Opens (Fin 3 → ℝ) := ⟨{q | q ≠ 0}, isOpen_ne⟩
@[simp] lemma mem_configSpace3D_iff (q : Fin 3 → ℝ) : q ∈ configSpace3D ↔ q ≠ 0 := by rfl
/-- Punctured 3D phase space $\mathcal{M}_3 = (\mathbb{R}^3 \setminus \{0\}) \times \mathbb{R}^3$
(`main.tex` L266). -/
def phaseSpace3D : TopologicalSpace.Opens ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  ⟨{x | x.1 ≠ 0}, isOpen_ne.preimage continuous_fst⟩
@[simp] lemma mem_phaseSpace3D_iff (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    x ∈ phaseSpace3D ↔ x.1 ≠ 0 := by rfl
/-- Momentum-dependent GUP deformation factor $f(q, p) = f_{\mathrm{mom}}(p)$. -/
def maggioreF3D (f_mom : (Fin 3 → ℝ) → ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := f_mom x.2
@[simp] lemma maggioreF3D_apply (f_mom : (Fin 3 → ℝ) → ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    maggioreF3D f_mom x = f_mom x.2 := by rfl
/-- Deformed 3D angular momentum $J_i(q, p) = f(p)^{-1} \sum_{j,k} \epsilon_{ijk} q_j p_k$
(`main.tex` L274). -/
noncomputable def maggioreJ3D (f_mom : (Fin 3 → ℝ) → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) : ℝ :=
  (f_mom x.2)⁻¹ * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * x.1 j * x.2 k
/-- Unfolding lemma for `maggioreJ3D`. -/
lemma maggioreJ3D_def (f_mom : (Fin 3 → ℝ) → ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) :
    maggioreJ3D f_mom x i =
      (f_mom x.2)⁻¹ * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * x.1 j * x.2 k := by rfl
/-- Vector expression $J(q, p) = f(p)^{-1} (q \times p)$. -/
theorem maggioreJ3D_eq_inv_smul_crossProduct (f_mom : (Fin 3 → ℝ) → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    maggioreJ3D f_mom x = (f_mom x.2)⁻¹ • crossProduct x.1 x.2 := by
  ext i; rw [maggioreJ3D_def, Pi.smul_apply, smul_eq_mul, ← leviCivita3_cross_eq_crossProduct]
/-- Noncommutativity matrix $L_{ij}(q, p) = a(p) \sum_k \epsilon_{ijk} J_k(q, p)$
(eq. `\eqref{Maggiore-GUP}`, `main.tex` L268–273). -/
noncomputable def maggioreL3D (f_mom a_mom : (Fin 3 → ℝ) → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ a_mom x.2 * ∑ k : Fin 3, leviCivita3 i j k * maggioreJ3D f_mom x k
@[simp] lemma maggioreL3D_apply (f_mom a_mom : (Fin 3 → ℝ) → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i j : Fin 3) :
    maggioreL3D f_mom a_mom x i j =
      a_mom x.2 * ∑ k : Fin 3, leviCivita3 i j k * maggioreJ3D f_mom x k := by rfl
/-- Wedge-difference identity $L_{ij}(q, p) = a(p) f(p)^{-1} (q_i p_j - q_j p_i)$. -/
theorem maggioreL3D_apply_eq_sub (f_mom a_mom : (Fin 3 → ℝ) → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i j : Fin 3) :
    maggioreL3D f_mom a_mom x i j =
      a_mom x.2 * (f_mom x.2)⁻¹ * (x.1 i * x.2 j - x.1 j * x.2 i) := by
  fin_cases i <;> fin_cases j <;>
    simp [maggioreL3D, maggioreJ3D_def, Fin.sum_univ_three, leviCivita3] <;> ring
/-- Skew-symmetry $L(q, p)^{\mathsf{T}} = -L(q, p)$ of `maggioreL3D`. -/
theorem maggioreL3D_transpose (f_mom a_mom : (Fin 3 → ℝ) → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (maggioreL3D f_mom a_mom x).transpose = -maggioreL3D f_mom a_mom x := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, maggioreL3D_apply_eq_sub]; ring
/-- Fundamental 3D Maggiore momentum bracket $\{p_i, p_j\} = 0$ (eq. `(2.17)`). -/
theorem maggiore3D_poissonBracket_p_p (f_mom a_mom : (Fin 3 → ℝ) → ℝ)
    (i j : Fin 3) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    gupPoissonBracket (maggioreF3D f_mom) (maggioreL3D f_mom a_mom)
      (fun y ↦ y.2 i) (fun y ↦ y.2 j) x = 0 := gupPoissonBracket_p_p _ _ i j x

/-- Fundamental 3D Maggiore position bracket $\{q_i, q_j\} = a(p) \sum_k \epsilon_{ijk} J_k$
(eq. `(2.17)`). -/
theorem maggiore3D_poissonBracket_q_q (f_mom a_mom : (Fin 3 → ℝ) → ℝ)
    (i j : Fin 3) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    gupPoissonBracket (maggioreF3D f_mom) (maggioreL3D f_mom a_mom)
      (fun y ↦ y.1 i) (fun y ↦ y.1 j) x =
      a_mom x.2 * ∑ k : Fin 3, leviCivita3 i j k * maggioreJ3D f_mom x k :=
  gupPoissonBracket_q_q _ _ i j x

/-- Fundamental 3D Maggiore position-momentum bracket $\{q_i, p_j\} = f(p) \delta_{ij}$
(eq. `(2.17)`). -/
theorem maggiore3D_poissonBracket_q_p (f_mom a_mom : (Fin 3 → ℝ) → ℝ)
    (i j : Fin 3) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    gupPoissonBracket (maggioreF3D f_mom) (maggioreL3D f_mom a_mom)
      (fun y ↦ y.1 i) (fun y ↦ y.2 j) x = if i = j then f_mom x.2 else 0 :=
  gupPoissonBracket_q_p _ _ i j x

private noncomputable def proj3 (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
private noncomputable def dq3 (k : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (proj3 k).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))
private noncomputable def dp3 (k : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (proj3 k).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))
private lemma fderiv_qCoord3D (j : Fin 3) (x v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.1 j) x v = v.1 j :=
  congrArg (· v) (dq3 j).fderiv
private lemma fderiv_pCoord3D (j : Fin 3) (x v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.2 j) x v = v.2 j :=
  congrArg (· v) (dp3 j).fderiv

private lemma fderiv_maggioreJ3D_apply {f_mom : (Fin 3 → ℝ) → ℝ}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hf_diff : DifferentiableAt ℝ f_mom x.2)
    (hf0 : f_mom x.2 ≠ 0) (i : Fin 3) (v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (fun y ↦ maggioreJ3D f_mom y i) x v =
      (f_mom x.2)⁻¹ * ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita3 i j k * (v.1 j * x.2 k + x.1 j * v.2 k) -
      (f_mom x.2)⁻¹ * fderiv ℝ f_mom x.2 v.2 * maggioreJ3D f_mom x i := by
  have hcross : HasFDerivAt
      (fun y ↦ ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * dq3 j y * dp3 k y)
      (∑ j : Fin 3, ∑ k : Fin 3,
        ((leviCivita3 i j k * dq3 j x) • dp3 k + dp3 k x • (leviCivita3 i j k • dq3 j))) x :=
    HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun k _ ↦
      ((dq3 j).hasFDerivAt.const_mul (leviCivita3 i j k)).fun_mul (dp3 k).hasFDerivAt
  rw [show (fun y ↦ maggioreJ3D f_mom y i) = fun y ↦ ((fun z ↦ z⁻¹) ∘ f_mom ∘ Prod.snd) y *
        ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * dq3 j y * dp3 k y from rfl,
    (((hasDerivAt_inv hf0).comp_hasFDerivAt x (hf_diff.hasFDerivAt.comp x
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt)).fun_mul hcross).fderiv]
  simp [dq3, dp3, proj3, maggioreJ3D_def, sq, Fin.sum_univ_three]; ring

private lemma fderiv_maggioreJ3D_inl {f_mom : (Fin 3 → ℝ) → ℝ}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hf_diff : DifferentiableAt ℝ f_mom x.2)
    (hf0 : f_mom x.2 ≠ 0) (i l : Fin 3) :
    fderiv ℝ (fun y ↦ maggioreJ3D f_mom y i) x (gupCoordVec (Sum.inl l)) =
      (f_mom x.2)⁻¹ * ∑ k : Fin 3, leviCivita3 i l k * x.2 k := by
  rw [fderiv_maggioreJ3D_apply hf_diff hf0]
  simp only [gupCoordVec_inl, Pi.zero_apply, mul_zero, add_zero, map_zero, zero_mul, sub_zero]
  congr 1; rw [Finset.sum_comm]; simp [Pi.single_apply]

private lemma fderiv_maggioreJ3D_inr {f_mom a_mom : (Fin 3 → ℝ) → ℝ}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hf_diff : DifferentiableAt ℝ f_mom x.2)
    (hf0 : f_mom x.2 ≠ 0)
    (hlink : ∀ l : Fin 3, f_mom x.2 * fderiv ℝ f_mom x.2 (Pi.single l 1) = -a_mom x.2 * x.2 l)
    (i l : Fin 3) :
    fderiv ℝ (fun y ↦ maggioreJ3D f_mom y i) x (gupCoordVec (Sum.inr l)) =
      (f_mom x.2)⁻¹ * (∑ j : Fin 3, leviCivita3 i j l * x.1 j) +
        a_mom x.2 * ((f_mom x.2) ^ 2)⁻¹ * x.2 l * maggioreJ3D f_mom x i := by
  rw [fderiv_maggioreJ3D_apply hf_diff hf0]
  have hdl : fderiv ℝ f_mom x.2 (Pi.single l 1) = -(a_mom x.2 * x.2 l) / f_mom x.2 := by
    rw [eq_div_iff hf0]; linarith [hlink l]
  simp only [gupCoordVec_inr, Pi.zero_apply, zero_mul, zero_add, hdl, div_eq_mul_inv,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma maggiore3D_J_left_alg (q p dq dp : Fin 3 → ℝ) (a f : ℝ) (hf0 : f ≠ 0) (i : Fin 3) :
    (∑ u : Fin 3, (∑ b : Fin 3,
      (f⁻¹ * ∑ k : Fin 3, leviCivita3 i u k * p k) * (a * f⁻¹ * (q u * p b - q b * p u)) * dq b +
      ∑ b : Fin 3, (f⁻¹ * ∑ k : Fin 3, leviCivita3 i u k * p k) * (if u = b then f else 0) *
        dp b)) +
    ∑ u : Fin 3, (∑ b : Fin 3,
      (f⁻¹ * (∑ j : Fin 3, leviCivita3 i j u * q j) + a * (f ^ 2)⁻¹ * p u *
        (f⁻¹ * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * q j * p k)) *
        (if u = b then -f else 0) * dq b + ∑ _b : Fin 3, (0 : ℝ)) =
    (∑ k : Fin 3, (∑ m : Fin 3, leviCivita3 i k m * q m) * dq k) +
      ∑ k : Fin 3, (∑ m : Fin 3, leviCivita3 i k m * p m) * dp k := by
  fin_cases i <;> · simp [Fin.sum_univ_three, leviCivita3]; field_simp [hf0]; ring

/-- General derivation formula for $\{J_i, G\}(q, p)$ in the 3D Maggiore GUP algebra when
$f(p) \neq 0$ and $f(p) \partial_{p_l} f(p) = -a(p) p_l$. -/
theorem maggiore3D_poissonBracket_J_left {f_mom a_mom : (Fin 3 → ℝ) → ℝ}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hf_diff : DifferentiableAt ℝ f_mom x.2)
    (hf0 : f_mom x.2 ≠ 0)
    (hlink : ∀ l : Fin 3, f_mom x.2 * fderiv ℝ f_mom x.2 (Pi.single l 1) = -a_mom x.2 * x.2 l)
    (i : Fin 3) (G : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ) :
    gupPoissonBracket (maggioreF3D f_mom) (maggioreL3D f_mom a_mom)
        (fun y ↦ maggioreJ3D f_mom y i) G x =
      (∑ k : Fin 3, (∑ m : Fin 3, leviCivita3 i k m * x.1 m) *
          fderiv ℝ G x (gupCoordVec (Sum.inl k))) +
        ∑ k : Fin 3, (∑ m : Fin 3, leviCivita3 i k m * x.2 m) *
          fderiv ℝ G x (gupCoordVec (Sum.inr k)) := by
  rw [gupPoissonBracket_def]
  simp only [Fintype.sum_sum_type, gupPoissonMatrix_inl_inl, gupPoissonMatrix_inl_inr,
    gupPoissonMatrix_inr_inl, gupPoissonMatrix_inr_inr, maggioreF3D_apply, mul_zero, zero_mul]
  simp_rw [fderiv_maggioreJ3D_inl hf_diff hf0, fderiv_maggioreJ3D_inr hf_diff hf0 hlink,
    maggioreL3D_apply_eq_sub, maggioreJ3D_def]
  exact maggiore3D_J_left_alg x.1 x.2 (fun k ↦ fderiv ℝ G x (gupCoordVec (Sum.inl k)))
    (fun k ↦ fderiv ℝ G x (gupCoordVec (Sum.inr k))) (a_mom x.2) (f_mom x.2) hf0 i

/-- Angular-momentum/momentum bracket $\{J_i, p_j\} = \sum_k \epsilon_{ijk} p_k$. -/
theorem maggiore3D_poissonBracket_J_p {f_mom a_mom : (Fin 3 → ℝ) → ℝ}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hf_diff : DifferentiableAt ℝ f_mom x.2)
    (hf0 : f_mom x.2 ≠ 0) (i j : Fin 3) :
    gupPoissonBracket (maggioreF3D f_mom) (maggioreL3D f_mom a_mom)
        (fun y ↦ maggioreJ3D f_mom y i) (fun y ↦ y.2 j) x =
      ∑ k : Fin 3, leviCivita3 i j k * x.2 k := by
  rw [gupPoissonBracket_def]; simp only [Fintype.sum_sum_type, fderiv_pCoord3D,
    gupPoissonMatrix_inl_inr, gupPoissonMatrix_inr_inr, maggioreF3D_apply, mul_zero]
  simp_rw [fderiv_maggioreJ3D_inl hf_diff hf0]
  simp only [gupCoordVec_inl, gupCoordVec_inr, Pi.zero_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add,
    add_zero, Finset.sum_ite_eq']
  rw [mul_comm _ (f_mom x.2), ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]

/-- Angular-momentum/position bracket $\{J_i, q_j\} = \sum_k \epsilon_{ijk} q_k$ under
$f \partial_{p_l} f = -a p_l$. -/
theorem maggiore3D_poissonBracket_J_q {f_mom a_mom : (Fin 3 → ℝ) → ℝ}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hf_diff : DifferentiableAt ℝ f_mom x.2)
    (hf0 : f_mom x.2 ≠ 0)
    (hlink : ∀ l : Fin 3, f_mom x.2 * fderiv ℝ f_mom x.2 (Pi.single l 1) = -a_mom x.2 * x.2 l)
    (i j : Fin 3) :
    gupPoissonBracket (maggioreF3D f_mom) (maggioreL3D f_mom a_mom)
        (fun y ↦ maggioreJ3D f_mom y i) (fun y ↦ y.1 j) x =
      ∑ k : Fin 3, leviCivita3 i j k * x.1 k := by
  rw [maggiore3D_poissonBracket_J_left hf_diff hf0 hlink i]
  simp [fderiv_qCoord3D, Pi.single_apply]

private lemma maggiore3D_J_J_alg (q p : Fin 3 → ℝ) (a f : ℝ) (hf0 : f ≠ 0) (i j : Fin 3) :
    (∑ k : Fin 3, (∑ m : Fin 3, leviCivita3 i k m * q m) *
        (f⁻¹ * ∑ n : Fin 3, leviCivita3 j k n * p n)) +
      ∑ k : Fin 3, (∑ m : Fin 3, leviCivita3 i k m * p m) *
        (f⁻¹ * (∑ n : Fin 3, leviCivita3 j n k * q n) + a * (f ^ 2)⁻¹ * p k *
          (f⁻¹ * ∑ u : Fin 3, ∑ v : Fin 3, leviCivita3 j u v * q u * p v)) =
    ∑ k : Fin 3, leviCivita3 i j k *
      (f⁻¹ * ∑ u : Fin 3, ∑ v : Fin 3, leviCivita3 k u v * q u * p v) := by
  fin_cases i <;> fin_cases j <;> · simp [Fin.sum_univ_three, leviCivita3]; field_simp [hf0]; ring

/-- Angular-momentum $\mathfrak{so}(3)$ Poisson bracket $\{J_i, J_j\} = \sum_k \epsilon_{ijk} J_k$
under $f \partial_{p_l} f = -a p_l$. -/
theorem maggiore3D_poissonBracket_J_J {f_mom a_mom : (Fin 3 → ℝ) → ℝ}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hf_diff : DifferentiableAt ℝ f_mom x.2)
    (hf0 : f_mom x.2 ≠ 0)
    (hlink : ∀ l : Fin 3, f_mom x.2 * fderiv ℝ f_mom x.2 (Pi.single l 1) = -a_mom x.2 * x.2 l)
    (i j : Fin 3) :
    gupPoissonBracket (maggioreF3D f_mom) (maggioreL3D f_mom a_mom)
        (fun y ↦ maggioreJ3D f_mom y i) (fun y ↦ maggioreJ3D f_mom y j) x =
      ∑ k : Fin 3, leviCivita3 i j k * maggioreJ3D f_mom x k := by
  rw [maggiore3D_poissonBracket_J_left hf_diff hf0 hlink i]
  simp_rw [fderiv_maggioreJ3D_inl hf_diff hf0, fderiv_maggioreJ3D_inr hf_diff hf0 hlink,
    maggioreJ3D_def]
  exact maggiore3D_J_J_alg x.1 x.2 (a_mom x.2) (f_mom x.2) hf0 i j

/-! ### 3. 3D Maggiore symplectic two-form $\omega_3$, Liouville $1$-form, and Gaussian witness -/

private lemma contDiff_maggioreL3D {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ maggioreL3D f_mom a_mom x i j) := by
  rw [show (fun x ↦ maggioreL3D f_mom a_mom x i j) =
      fun x ↦ a_mom x.2 * (f_mom x.2)⁻¹ * (x.1 i * x.2 j - x.1 j * x.2 i) from
    funext fun x ↦ maggioreL3D_apply_eq_sub f_mom a_mom x i j]
  exact ((ha.comp contDiff_snd).mul ((hf.comp contDiff_snd).inv fun x ↦ hf0 x.2)).mul
    (((dq3 i).contDiff.mul (dp3 j).contDiff).sub ((dq3 j).contDiff.mul (dp3 i).contDiff))

/-- Ambient smooth differential two-form on $\mathbb{R}^3 \times \mathbb{R}^3$
(eq. `\eqref{Sp-form}`, `main.tex` L267–274). -/
noncomputable def maggioreAmbientTwoForm3D (a_mom f_mom : (Fin 3 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  gupSmoothTwoForm 3 (fun x ↦ f_mom x.2) (maggioreL3D f_mom a_mom)
    (hf.comp contDiff_snd) (fun x ↦ hf0 x.2) (contDiff_maggioreL3D ha hf hf0)

/-- Restriction of `maggioreAmbientTwoForm3D` to $\mathcal{M}_3$ (`phaseSpace3D`). -/
noncomputable def maggioreTwoForm3D (a_mom f_mom : (Fin 3 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) phaseSpace3D :=
  TauCeti.SmoothForm.mpullback (Subtype.val : phaseSpace3D → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    contMDiff_subtype_val (maggioreAmbientTwoForm3D a_mom f_mom ha hf hf0)

/-- Pointwise evaluation of `maggioreTwoForm3D` on tangent vectors of `phaseSpace3D`. -/
theorem maggioreTwoForm3D_eval₂ (a_mom f_mom : (Fin 3 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (x : phaseSpace3D) (v w : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x) :
    TauCeti.SmoothBundleForm.eval₂ (maggioreTwoForm3D a_mom f_mom ha hf hf0) x v w =
      gupBilinForm 3 (f_mom x.1.2) (maggioreL3D f_mom a_mom x.1)
        (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v))
        (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x w)) := by
  rw [maggioreTwoForm3D, TauCeti.SmoothForm.eval₂_mpullback, TauCeti.Manifold.mfderiv_subtype_val,
    maggioreAmbientTwoForm3D,
    gupSmoothTwoForm_eval₂ 3 _ _ _ _ _ (maggioreL3D_transpose f_mom a_mom)]; rfl

private noncomputable def maggioreLiouvilleCoeff (f_mom : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) (i : Fin 3) :
    C^∞⟮𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)), (Fin 3 → ℝ) × (Fin 3 → ℝ); ℝ⟯ :=
  ⟨fun x ↦ -(f_mom x.2)⁻¹ * x.1 i,
    (((hf.comp contDiff_snd).inv fun x ↦ hf0 x.2).neg.mul (dq3 i).contDiff).contMDiff⟩

private noncomputable def maggioreLiouvilleOneForm3D (f_mom : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) :
    TauCeti.SmoothForm 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ℝ 1 :=
  ∑ i : Fin 3, TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleCoeff f_mom hf hf0 i)
    (TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ
      ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ℝ (0 : Fin 1) (dp3 i)))

private lemma maggioreLiouvilleOneForm3D_apply (f_mom : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) (y u : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (maggioreLiouvilleOneForm3D f_mom hf hf0).1 y (fun _ ↦ u) =
      -(f_mom y.2)⁻¹ * ∑ i : Fin 3, y.1 i * u.2 i := by
  let u₀ : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) y := u
  have hterm (i : Fin 3) : ((TauCeti.SmoothForm.funSMulₗ (maggioreLiouvilleCoeff f_mom hf hf0 i)
      (TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ
        ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ℝ (0 : Fin 1) (dp3 i)))).1 y (fun _ ↦ u₀)) =
      -(f_mom y.2)⁻¹ * (y.1 i * u.2 i) := by
    rw [TauCeti.SmoothForm.coe_funSMulₗ]; dsimp only
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, TauCeti.SmoothForm.const_apply]
    change (-(f_mom y.2)⁻¹ * y.1 i) * u.2 i = _; ring
  change (maggioreLiouvilleOneForm3D f_mom hf hf0).1 y (fun _ ↦ u₀) = _
  simp only [maggioreLiouvilleOneForm3D, Fin.sum_univ_three, TauCeti.SmoothForm.add_toRoughForm,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, hterm]; ring

private lemma fderiv_of_ode {f_mom a_mom : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} (hf0 : f_mom p ≠ 0)
    (hode : ∀ i : Fin 3, f_mom p * fderiv ℝ f_mom p (Pi.single i 1) = -a_mom p * p i)
    (v : Fin 3 → ℝ) :
    fderiv ℝ f_mom p v = -(a_mom p / f_mom p) * ∑ m : Fin 3, p m * v m := by
  have hfin : fderiv ℝ f_mom p v = ∑ i : Fin 3, v i * fderiv ℝ f_mom p (Pi.single i 1) := by
    conv_lhs => rw [show v = ∑ i : Fin 3, v i • Pi.single i 1 by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, smul_eq_mul]
  have hd (i : Fin 3) : fderiv ℝ f_mom p (Pi.single i 1) = -(a_mom p * p i) / f_mom p := by
    rw [eq_div_iff hf0]; linarith [hode i]
  rw [hfin]; simp_rw [hd]; simp only [Fin.sum_univ_three]; field_simp [hf0]; ring

private lemma maggioreAmbientTwoForm3D_eq_mextDerivₗ {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hode : ∀ p (i : Fin 3), f_mom p * fderiv ℝ f_mom p (Pi.single i 1) = -a_mom p * p i) :
    maggioreAmbientTwoForm3D a_mom f_mom ha hf hf0 =
      TauCeti.mextDerivₗ 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) 1
        (maggioreLiouvilleOneForm3D f_mom hf hf0) := by
  set θ := maggioreLiouvilleOneForm3D f_mom hf hf0
  let Θ : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ := θ.1
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro x v w
  rw [maggioreAmbientTwoForm3D,
    gupSmoothTwoForm_eval₂ 3 _ _ _ _ _ (maggioreL3D_transpose f_mom a_mom) x v w,
    TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.mextDerivₗ_apply, TauCeti.mextDeriv_eq_extDeriv]
  change _ = extDeriv Θ x ![NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w]
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt
    ((TauCeti.isSmoothForm_modelSpace_iff.mp θ.isSmoothForm).differentiable (by simp) x)]
  have hderiv_pair (u z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
      fderiv ℝ (fun y ↦ Θ y (fun _ ↦ u)) x z =
        ((f_mom x.2) ^ 2)⁻¹ * fderiv ℝ f_mom x.2 z.2 * (∑ i : Fin 3, x.1 i * u.2 i) -
          (f_mom x.2)⁻¹ * (∑ i : Fin 3, z.1 i * u.2 i) := by
    have hinv : HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -(f_mom y.2)⁻¹)
        (((f_mom x.2) ^ 2)⁻¹ •
          ((fderiv ℝ f_mom x.2).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) x :=
      HasFDerivAt.congr_fderiv (((hasDerivAt_inv (hf0 x.2)).comp_hasFDerivAt x
        ((hf.differentiable (by simp) x.2).hasFDerivAt.comp x
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt)).neg)
        (ContinuousLinearMap.ext fun _ ↦ by simp [sq])
    let linU : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ := ∑ i : Fin 3, u.2 i • dq3 i
    have hlin : HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ ∑ i : Fin 3, y.1 i * u.2 i)
        linU x := linU.hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [linU, dq3, proj3, mul_comm])
    rw [show (fun y ↦ Θ y (fun _ ↦ u)) = fun y ↦ -(f_mom y.2)⁻¹ * ∑ i : Fin 3, y.1 i * u.2 i
        from funext fun y ↦ maggioreLiouvilleOneForm3D_apply f_mom hf hf0 y u,
      (hinv.fun_mul hlin).fderiv]; simp [linU, dq3, proj3, mul_comm]; ring
  change _ = fderiv ℝ (fun y ↦ Θ y (fun _ ↦ w)) x v - fderiv ℝ (fun y ↦ Θ y (fun _ ↦ v)) x w
  rw [hderiv_pair w v, hderiv_pair v w, fderiv_of_ode (hf0 x.2) (hode x.2),
    fderiv_of_ode (hf0 x.2) (hode x.2), gupBilinForm_apply]
  have hf_ne : f_mom x.2 ≠ 0 := hf0 x.2
  simp only [NormedSpace.fromTangentSpace_apply, maggioreL3D_apply_eq_sub, Fin.sum_univ_three]
  field_simp [hf_ne]; ring

/-- `maggioreTwoForm3D` is closed ($d\omega_3 = 0$) when $f \partial_{p_i} f = -a p_i$. -/
theorem maggioreTwoForm3D_isClosed (a_mom f_mom : (Fin 3 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hode : ∀ p (i : Fin 3), f_mom p * fderiv ℝ f_mom p (Pi.single i 1) = -a_mom p * p i) :
    TauCeti.SmoothForm.IsClosed (maggioreTwoForm3D a_mom f_mom ha hf hf0) :=
  (maggioreAmbientTwoForm3D_eq_mextDerivₗ ha hf hf0 hode ▸
    TauCeti.SmoothForm.isClosed_mextDerivₗ (maggioreLiouvilleOneForm3D f_mom hf hf0)).mpullback _
    contMDiff_subtype_val

/-- `maggioreTwoForm3D` is symplectic on $\mathcal{M}_3$ when $f \partial_{p_i} f = -a p_i$. -/
theorem maggioreTwoForm3D_isSymplectic (a_mom f_mom : (Fin 3 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hode : ∀ p (i : Fin 3), f_mom p * fderiv ℝ f_mom p (Pi.single i 1) = -a_mom p * p i) :
    TauCeti.SmoothTwoForm.IsSymplectic (maggioreTwoForm3D a_mom f_mom ha hf hf0) :=
  (⟨maggioreAmbientTwoForm3D_eq_mextDerivₗ ha hf hf0 hode ▸
      TauCeti.SmoothForm.isClosed_mextDerivₗ (maggioreLiouvilleOneForm3D f_mom hf hf0),
    gupSmoothTwoForm_isNondegenerate 3 _ _ (hf.comp contDiff_snd) (fun x ↦ hf0 x.2)
      (contDiff_maggioreL3D ha hf hf0) (maggioreL3D_transpose f_mom a_mom)⟩ :
    TauCeti.SmoothTwoForm.IsSymplectic (maggioreAmbientTwoForm3D a_mom f_mom ha hf hf0)
    ).mpullback_subtype_val phaseSpace3D

/-- 3D Gaussian Maggiore deformation $f_\beta(p) = \exp(-\frac{\beta}{2}\|p\|_2^2)$. -/
noncomputable def gaussianMaggioreF3D (β : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))

/-- 3D Gaussian Maggiore coefficient $a_\beta(p) = \beta \exp(-\beta \|p\|_2^2)$. -/
noncomputable def gaussianMaggioreA3D (β : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  β * Real.exp (-β * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))

/-- Joint non-vacuity and symplecticity witness for the 3D Maggiore GUP algebra ($\beta > 0$). -/
theorem gaussianMaggiore3D_witness {β : ℝ} (hβ : 0 < β) :
    ∃ (ha : ContDiff ℝ ∞ (gaussianMaggioreA3D β)) (hf : ContDiff ℝ ∞ (gaussianMaggioreF3D β))
      (hf0 : ∀ p, gaussianMaggioreF3D β p ≠ 0),
      (∀ p (i : Fin 3),
        gaussianMaggioreF3D β p * fderiv ℝ (gaussianMaggioreF3D β) p (Pi.single i 1) =
          -gaussianMaggioreA3D β p * p i) ∧
      TauCeti.SmoothTwoForm.IsSymplectic
        (maggioreTwoForm3D (gaussianMaggioreA3D β) (gaussianMaggioreF3D β) ha hf hf0) ∧
      gupPoissonBracket (maggioreF3D (gaussianMaggioreF3D β))
        (maggioreL3D (gaussianMaggioreF3D β) (gaussianMaggioreA3D β))
        (fun y ↦ y.1 0) (fun y ↦ y.1 1) (![1, 0, 0], ![0, 1, 0]) ≠ 0 := by
  have hp2 : ContDiff ℝ ∞ (fun p : Fin 3 → ℝ ↦ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) :=
    (((proj3 0).contDiff.pow 2).add ((proj3 1).contDiff.pow 2)).add ((proj3 2).contDiff.pow 2)
  have ha : ContDiff ℝ ∞ (gaussianMaggioreA3D β) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hp2))
  have hf : ContDiff ℝ ∞ (gaussianMaggioreF3D β) :=
    Real.contDiff_exp.comp (contDiff_const.mul hp2)
  have hf0 : ∀ p, gaussianMaggioreF3D β p ≠ 0 := fun _ ↦ Real.exp_ne_zero _
  have hode : ∀ p (i : Fin 3),
      gaussianMaggioreF3D β p * fderiv ℝ (gaussianMaggioreF3D β) p (Pi.single i 1) =
        -gaussianMaggioreA3D β p * p i := fun p i ↦ by
    have hsq (k : Fin 3) : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q k ^ 2) ((2 * p k) • proj3 k) p := by
      simpa [proj3] using (proj3 k).hasFDerivAt.pow 2
    have hexp := (Real.hasDerivAt_exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))).comp_hasFDerivAt
      p ((((hsq 0).fun_add (hsq 1)).fun_add (hsq 2)).const_mul (-(β / 2)))
    rw [show gaussianMaggioreF3D β = Real.exp ∘ fun q : Fin 3 → ℝ ↦
      -(β / 2) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) from rfl, hexp.fderiv]
    have hdot : ((2 * p 0) • proj3 0 + (2 * p 1) • proj3 1 + (2 * p 2) • proj3 2)
        (Pi.single i 1) = 2 * p i := by fin_cases i <;> simp [proj3]
    have hexp_add : Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) *
        Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) =
        Real.exp (-β * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    simp only [Function.comp_apply, smul_apply, smul_eq_mul, hdot, gaussianMaggioreA3D]
    rw [show Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) *
        (Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) * (-(β / 2) * (2 * p i))) =
        -(β * p i) * (Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) *
          Real.exp (-(β / 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))) by ring, hexp_add]; ring
  refine ⟨ha, hf, hf0, hode, maggioreTwoForm3D_isSymplectic _ _ ha hf hf0 hode, ?_⟩
  rw [maggiore3D_poissonBracket_q_q, ← maggioreL3D_apply, maggioreL3D_apply_eq_sub]
  simp only [gaussianMaggioreA3D, gaussianMaggioreF3D, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
  exact (by positivity : 0 < β * Real.exp (-β * (0 ^ 2 + 1 ^ 2 + 0 ^ 2)) *
    (Real.exp (-(β / 2) * (0 ^ 2 + 1 ^ 2 + 0 ^ 2)))⁻¹).ne'

/-! ### 4. $SO(3)$ Lie group structure, proper action, $\mathfrak{so}(3)$, and moment map -/

/-- Euclidean norm $\|v\|_2 = \sqrt{v_0^2 + v_1^2 + v_2^2}$ on `Fin 3 → ℝ`. -/
noncomputable def euclidNorm3 (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)

/-- Squared Euclidean norm $\|v\|_2^2 = v_0^2 + v_1^2 + v_2^2$. -/
lemma euclidNorm3_sq (v : Fin 3 → ℝ) : euclidNorm3 v ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 :=
  Real.sq_sqrt (by positivity)
/-- Nonnegativity of the Euclidean norm on $\mathbb{R}^3$. -/
lemma euclidNorm3_nonneg (v : Fin 3 → ℝ) : 0 ≤ euclidNorm3 v := Real.sqrt_nonneg _
/-- Positivity criterion $\|v\|_2 > 0 \iff v \neq 0$ on $\mathbb{R}^3$. -/
lemma euclidNorm3_pos_iff (v : Fin 3 → ℝ) : 0 < euclidNorm3 v ↔ v ≠ 0 := by
  rw [euclidNorm3, Real.sqrt_pos]; exact ⟨fun h h0 ↦ by simp [h0] at h,
    fun hv ↦ lt_of_le_of_ne (by positivity) (vec3_sq_sum_ne_zero hv).symm⟩
/-- Identification of `euclidNorm3` with the `EuclideanSpace` norm via `WithLp.toLp 2`. -/
lemma euclidNorm3_eq_norm_toLp (v : Fin 3 → ℝ) : euclidNorm3 v = ‖WithLp.toLp 2 v‖ := by
  rw [euclidNorm3, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

/-- Rotational invariance $\|R v\|_2 = \|v\|_2$ for $R \in SO(3)$. -/
theorem so3_euclidNorm3_mulVec (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    euclidNorm3 (g.1 *ᵥ v) = euclidNorm3 v := by
  rw [euclidNorm3, euclidNorm3, ← Fin.sum_univ_three (f := fun i ↦ (g.1 *ᵥ v) i ^ 2),
    ← Fin.sum_univ_three (f := fun i ↦ v i ^ 2), so3_sum_sq_mulVec]

/-- Three-dimensional special orthogonal group $SO(3)$. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Closed unit-matrix realization of $SO(3)$ inside $\mathrm{GL}_3(\mathbb{R})$. -/
noncomputable abbrev SO3UnitsRange : Subgroup (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (TauCeti.realCliffordForm 3 0 : QuadraticForm ℝ (Fin 3 → ℝ)))

/-- Lie-algebra model space $\mathfrak{so}(3)$ used for Cartan subgroup charts on $SO(3)$. -/
abbrev SO3LieModel : Type :=
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) SO3UnitsRange)

/-- Continuous multiplicative equivalence $SO(3) \simeqₜ^* \mathrm{SO3UnitsRange}$. -/
noncomputable def so3EquivUnitsRange : SO3 ≃ₜ* SO3UnitsRange :=
  (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3).trans
    (TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalContinuousMulEquivRange 3)

private lemma coe_so3EquivUnitsRange_eq_coe (g : SO3) :
    (((so3EquivUnitsRange g : SO3UnitsRange) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :
      Matrix (Fin 3) (Fin 3) ℝ) = g.1 := by
  let e1 := TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3
  have h1 := congrArg (fun u : SO3UnitsRange ↦
      ((u : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ))
    (TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalContinuousMulEquivRange_apply 3 (e1 g))
  ext i j; have h2 := congrFun (congrFun h1 i) j; dsimp only at h2
  have hmat : ((e1 g : TauCeti.QuadraticMap.specialOrthogonalGroup
      (TauCeti.realCliffordForm 3 0)) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (Pi.single j 1) =
      Matrix.toLin' g.1 (Pi.single j 1) := by
    convert TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_apply
      3 g (Pi.single j 1)
  exact h2.trans <| by
    rw [QuadraticMap.specialOrthogonalToGeneralLinear_apply, hmat, Matrix.toLin'_apply,
      Matrix.mulVec_single_one, Matrix.col_apply]

/-- Charted space structure on $SO(3)$ pulled back from `SO3UnitsRange`. -/
@[instance_reducible] noncomputable def so3ChartedSpace : ChartedSpace SO3LieModel SO3 :=
  so3EquivUnitsRange.toHomeomorph.pullbackChartedSpace
/-- Local charted-space instance on $SO(3)$. -/
noncomputable local instance instSO3ChartedSpace : ChartedSpace SO3LieModel SO3 := so3ChartedSpace

/-- Smooth Lie group structure on $SO(3)$ pulled back along `so3EquivUnitsRange`. -/
theorem so3LieGroup : LieGroup 𝓘(ℝ, SO3LieModel) ∞ SO3 :=
  so3EquivUnitsRange.lieGroup_pullbackChartedSpace
noncomputable local instance instSO3LieGroup : LieGroup 𝓘(ℝ, SO3LieModel) ∞ SO3 := so3LieGroup

/-- Compactness of $SO(3)$. -/
theorem so3CompactSpace : CompactSpace SO3 :=
  (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm
    3).symm.toHomeomorph.compactSpace
noncomputable local instance instSO3CompactSpace : CompactSpace SO3 := so3CompactSpace

private def so3ToUnitsHom : SO3 →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ where
  toFun g := ⟨g.1, g.1ᵀ, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 g.2.1,
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 g.2.1⟩
  map_one' := Units.ext rfl; map_mul' _ _ := Units.ext rfl

/-- Smoothness of the matrix inclusion `SO3 → Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem contMDiff_so3_coe :
    ContMDiff 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (fun g : SO3 ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) :=
  Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom so3ToUnitsHom
    (Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩))

/-- Defining linear action of $SO(3)$ on $\mathbb{R}^3$. -/
@[instance_reducible] def so3MulActionVec3 : MulAction SO3 (Fin 3 → ℝ) where
  smul g v := g.1 *ᵥ v
  one_smul := Matrix.one_mulVec; mul_smul _ _ _ := (Matrix.mulVec_mulVec _ _ _).symm
/-- Local $SO(3)$ action instance on $\mathbb{R}^3$. -/
local instance instSO3MulActionVec3 : MulAction SO3 (Fin 3 → ℝ) := so3MulActionVec3
/-- Formula `(g • v) = g.1 *ᵥ v` for the $SO(3)$ action on $\mathbb{R}^3$. -/
lemma so3_smul_vec3_def (g : SO3) (v : Fin 3 → ℝ) : g • v = g.1 *ᵥ v := by rfl

private noncomputable def matrixMulVecCLM :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A.mulVecLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext _ _; simp
      map_smul' := fun _ _ ↦ by ext _ _; simp }

/-- Smoothness of the defining action $SO(3) \curvearrowright \mathbb{R}^3$. -/
theorem so3ContMDiffSMulVec3 :
    ContMDiffSMul 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Fin 3 → ℝ) ∞ SO3 (Fin 3 → ℝ) :=
  ⟨((matrixMulVecCLM.contDiff.comp_contMDiff
    (contMDiff_so3_coe.comp contMDiff_fst)).clm_apply contMDiff_snd).congr fun _ ↦ rfl⟩
local instance instSO3ContMDiffSMulVec3 :
    ContMDiffSMul 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Fin 3 → ℝ) ∞ SO3 (Fin 3 → ℝ) := so3ContMDiffSMulVec3

/-- Smoothness of $SO(3) \curvearrowright \mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem so3ContMDiffSMulPhaseProd :
    ContMDiffSMul 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞
      SO3 ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  ⟨(contMDiff_smul.comp (contMDiff_fst.prodMk
    (contDiff_fst.contMDiff.comp contMDiff_snd))).prodMk_space
    (contMDiff_smul.comp (contMDiff_fst.prodMk (contDiff_snd.contMDiff.comp contMDiff_snd)))⟩
local instance instSO3ContMDiffSMulPhaseProd :
    ContMDiffSMul 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞
      SO3 ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := so3ContMDiffSMulPhaseProd

/-- Defining action of $SO(3)$ on `configSpace3D` ($\mathbb{R}^3 \setminus \{0\}$). -/
@[instance_reducible] def so3MulActionConfigSpace3D : MulAction SO3 configSpace3D where
  smul g q := ⟨g • q.1, by
    simpa only [mem_configSpace3D_iff, ← euclidNorm3_pos_iff, so3_smul_vec3_def,
      so3_euclidNorm3_mulVec] using q.2⟩
  one_smul _ := Subtype.ext (one_smul SO3 _); mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
/-- Local $SO(3)$ action instance on `configSpace3D`. -/
local instance instSO3MulActionConfigSpace3D : MulAction SO3 configSpace3D :=
  so3MulActionConfigSpace3D
@[simp] lemma coe_so3_smul_configSpace3D (g : SO3) (q : configSpace3D) :
    ((g • q : configSpace3D) : Fin 3 → ℝ) = g.1 *ᵥ q.1 := by rfl

/-- Smoothness of $SO(3) \curvearrowright B_3$ (`configSpace3D`). -/
theorem so3ContMDiffSMulConfigSpace3D :
    ContMDiffSMul 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Fin 3 → ℝ) ∞ SO3 configSpace3D :=
  ⟨(ContMDiff.subtypeVal_comp_iff configSpace3D _).mp (contMDiff_smul.comp
    (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)))⟩
local instance instSO3ContMDiffSMulConfigSpace3D :
    ContMDiffSMul 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Fin 3 → ℝ) ∞ SO3 configSpace3D :=
  so3ContMDiffSMulConfigSpace3D

/-- Diagonal action of $SO(3)$ on $\mathcal{M}_3$ (`phaseSpace3D`, `main.tex` L275). -/
@[instance_reducible] def so3MulActionPhaseSpace3D : MulAction SO3 phaseSpace3D where
  smul g x := ⟨g • x.1, by
    rw [mem_phaseSpace3D_iff]; exact show g • x.1.1 ≠ 0 from (euclidNorm3_pos_iff _).mp
      (by rw [so3_smul_vec3_def, so3_euclidNorm3_mulVec]; exact (euclidNorm3_pos_iff _).mpr x.2)⟩
  one_smul _ := Subtype.ext (one_smul SO3 _); mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
/-- Local $SO(3)$ action instance on `phaseSpace3D`. -/
local instance instSO3MulActionPhaseSpace3D : MulAction SO3 phaseSpace3D :=
  so3MulActionPhaseSpace3D
@[simp] lemma coe_so3_smul_phaseSpace3D (g : SO3) (x : phaseSpace3D) :
    ((g • x : phaseSpace3D) : (Fin 3 → ℝ) × (Fin 3 → ℝ)) = (g.1 *ᵥ x.1.1, g.1 *ᵥ x.1.2) := by rfl

/-- Smoothness of $SO(3) \curvearrowright \mathcal{M}_3$ (`phaseSpace3D`). -/
theorem so3ContMDiffSMulPhaseSpace3D :
    ContMDiffSMul 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞ SO3 phaseSpace3D :=
  ⟨(ContMDiff.subtypeVal_comp_iff phaseSpace3D _).mp (contMDiff_smul.comp
    (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)))⟩
local instance instSO3ContMDiffSMulPhaseSpace3D :
    ContMDiffSMul 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞ SO3 phaseSpace3D :=
  so3ContMDiffSMulPhaseSpace3D

/-- Properness of $SO(3) \curvearrowright \mathcal{M}_3$ (`main.tex` L295). -/
theorem so3ProperSMulPhaseSpace3D : ProperSMul SO3 phaseSpace3D := by
  have : ContinuousSMul SO3 phaseSpace3D := ContMDiffSMul.continuousSMul
    (I := 𝓘(ℝ, SO3LieModel)) (I' := 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))) ∞
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 _ _ _ ↦ ?_⟩
  obtain ⟨g, -, hg⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map Prod.fst) (by simp)
  exact ⟨g, hg⟩
local instance instSO3ProperSMulPhaseSpace3D : ProperSMul SO3 phaseSpace3D :=
  so3ProperSMulPhaseSpace3D

private def so3Diag (a b c : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hdet : a * b * c = 1) : SO3 :=
  ⟨Matrix.diagonal ![a, b, c], (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, ← sq, ha, hb, hc]),
    by simp [Fin.prod_univ_three, hdet]⟩

/-- Every nonzero $q \in \mathbb{R}^3$ can be rotated onto $\|q\|_2 e_3$ by some $h \in SO(3)$. -/
theorem exists_so3_smul_eq_norm_e3 {q : Fin 3 → ℝ} (hq : q ≠ 0) :
    ∃ h : SO3, h.1 *ᵥ q = euclidNorm3 q • (Pi.single 2 1 : Fin 3 → ℝ) := by
  set r : ℝ := euclidNorm3 q; have hr : 0 < r := (euclidNorm3_pos_iff q).mpr hq
  let e3 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 (Pi.single 2 1 : Fin 3 → ℝ), by
      rw [Metric.mem_sphere, dist_zero_right, ← euclidNorm3_eq_norm_toLp]; simp [euclidNorm3]⟩
  let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨r⁻¹ • WithLp.toLp 2 q, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      ← euclidNorm3_eq_norm_toLp]; exact inv_mul_cancel₀ hr.ne'⟩
  by_cases hy : y ≠ -e3
  · refine ⟨(TauCeti.sphereRotation e3 y)⁻¹, ?_⟩
    have hmul : ((TauCeti.sphereRotation e3 y)⁻¹ : SO3) • ((TauCeti.sphereRotation e3 y : SO3) •
        WithLp.ofLp (e3 : EuclideanSpace ℝ (Fin 3))) = WithLp.ofLp _ := inv_smul_smul _ _
    change ((TauCeti.sphereRotation e3 y)⁻¹ : SO3).1 *ᵥ
        ((TauCeti.sphereRotation e3 y : SO3).1 *ᵥ (Pi.single 2 1 : Fin 3 → ℝ)) = _ at hmul
    rw [show (e3 : EuclideanSpace ℝ (Fin 3)).ofLp = (Pi.single 2 1 : Fin 3 → ℝ) from rfl,
      TauCeti.sphereRotation_mulVec hy] at hmul
    conv_lhs => rw [show q = r • (r⁻¹ • q) by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul],
      Matrix.mulVec_smul, show r⁻¹ • q = y.1.ofLp from rfl, hmul]
  · push Not at hy
    let R_ant := so3Diag (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨R_ant, ?_⟩
    have hq_neg : r⁻¹ • q = -(Pi.single 2 1 : Fin 3 → ℝ) :=
      congrArg WithLp.ofLp (congrArg Subtype.val hy)
    calc R_ant.1 *ᵥ q = (-r) • (R_ant.1 *ᵥ (Pi.single 2 1 : Fin 3 → ℝ)) := by
          rw [show q = r • (r⁻¹ • q) by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul],
            hq_neg, smul_neg, ← neg_smul, Matrix.mulVec_smul]
      _ = r • (Pi.single 2 1 : Fin 3 → ℝ) := by
          ext i; fin_cases i <;> simp [R_ant, so3Diag]

/-- Non-freeness of $SO(3) \curvearrowright \mathcal{M}_3$ on collinear points
(`main.tex` L295). -/
theorem so3_action_not_free_collinear (q : Fin 3 → ℝ) (hq : q ≠ 0) (α : ℝ) :
    ∃ g : SO3, g ≠ 1 ∧
      g • (⟨(q, α • q), (mem_phaseSpace3D_iff _).mpr hq⟩ : phaseSpace3D) =
        ⟨(q, α • q), (mem_phaseSpace3D_iff _).mpr hq⟩ := by
  obtain ⟨h, hh⟩ := exists_so3_smul_eq_norm_e3 hq
  let g₀ := so3Diag (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hg₀_ne : g₀ ≠ 1 := fun heq ↦ by
    have h00 := congrFun (congrFun (congrArg Subtype.val heq) 0) 0
    simp [g₀, so3Diag] at h00; norm_num at h00
  have hg₀_e3 : g₀ • (Pi.single 2 1 : Fin 3 → ℝ) = Pi.single 2 1 := by
    rw [so3_smul_vec3_def]; ext i; fin_cases i <;> simp [g₀, so3Diag]
  have hh' : h • q = euclidNorm3 q • (Pi.single 2 1 : Fin 3 → ℝ) := hh
  have hfix : (h⁻¹ * g₀ * h) • q = q := by
    conv_lhs => rw [mul_smul, mul_smul, hh']
    rw [so3_smul_vec3_def g₀, Matrix.mulVec_smul, ← so3_smul_vec3_def g₀, hg₀_e3, ← hh',
      inv_smul_smul]
  refine ⟨h⁻¹ * g₀ * h, fun heq ↦ hg₀_ne (by calc g₀ = h * (h⁻¹ * g₀ * h) * h⁻¹ := by group
    _ = 1 := by rw [heq]; group), Subtype.ext (Prod.ext hfix ?_)⟩
  change (h⁻¹ * g₀ * h) • (α • q) = α • q
  rw [so3_smul_vec3_def, Matrix.mulVec_smul, ← so3_smul_vec3_def, hfix]

/-! ### 4b. $\mathfrak{so}(3)$ Lie algebra, fundamental vector field, equivariance, and moment map
-/

noncomputable local instance instSO3LieGroupMin :
    LieGroup 𝓘(ℝ, SO3LieModel) (minSmoothness ℝ 3) SO3 :=
  LieGroup.of_le (I := 𝓘(ℝ, SO3LieModel)) (G := SO3) (m := minSmoothness ℝ 3) (n := ∞) (by simp)
noncomputable local instance instSO3LieGroupOne :
    LieGroup 𝓘(ℝ, SO3LieModel) 1 SO3 :=
  LieGroup.of_le (I := 𝓘(ℝ, SO3LieModel)) (G := SO3) (m := 1) (n := minSmoothness ℝ 3)
    ((by norm_num : (1 : ℕ∞ω) ≤ 3).trans le_minSmoothness)

private noncomputable def so3ToRangeCMH : SO3 →ₜ* SO3UnitsRange :=
  ⟨so3EquivUnitsRange.toMulEquiv.toMonoidHom, so3EquivUnitsRange.continuous_toFun⟩
private noncomputable def rangeToSO3CMH : SO3UnitsRange →ₜ* SO3 :=
  ⟨so3EquivUnitsRange.symm.toMulEquiv.toMonoidHom, so3EquivUnitsRange.symm.continuous_toFun⟩

private noncomputable def so3ToRangeLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, SO3LieModel) SO3 ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, SO3LieModel) SO3UnitsRange where
  toLieHom := ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, SO3LieModel)) (I' := 𝓘(ℝ, SO3LieModel))
    so3ToRangeCMH
  invFun := ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, SO3LieModel)) (I' := 𝓘(ℝ, SO3LieModel))
    rangeToSO3CMH
  left_inv X := by
    have h1 := ContinuousMonoidHom.lieMap_comp (I := 𝓘(ℝ, SO3LieModel)) (I' := 𝓘(ℝ, SO3LieModel))
      (I'' := 𝓘(ℝ, SO3LieModel)) so3ToRangeCMH rangeToSO3CMH
    rw [show rangeToSO3CMH.comp so3ToRangeCMH = ContinuousMonoidHom.id SO3 from
      DFunLike.ext _ _ so3EquivUnitsRange.symm_apply_apply, ContinuousMonoidHom.lieMap_id] at h1
    exact DFunLike.congr_fun h1.symm X
  right_inv Y := by
    have h1 := ContinuousMonoidHom.lieMap_comp (I := 𝓘(ℝ, SO3LieModel)) (I' := 𝓘(ℝ, SO3LieModel))
      (I'' := 𝓘(ℝ, SO3LieModel)) rangeToSO3CMH so3ToRangeCMH
    rw [show so3ToRangeCMH.comp rangeToSO3CMH = ContinuousMonoidHom.id SO3UnitsRange from
      DFunLike.ext _ _ so3EquivUnitsRange.apply_symm_apply, ContinuousMonoidHom.lieMap_id] at h1
    exact DFunLike.congr_fun h1.symm Y

/-- Canonical Lie-algebra isomorphism $\mathrm{Lie}(SO(3)) \simeq_{\mathrm{Lie}}
\mathfrak{so}(3)$. -/
noncomputable def so3GroupLieAlgebraEquivSo :
    GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3 ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, SO3LieModel)) (G := SO3)
    BoundarylessManifold.isInteriorPoint).symm).trans
    (so3ToRangeLieEquiv.trans (TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo 3))

/-- Linear isomorphism $\mathbb{R}^3 \simeq_{\mathbb{R}} \mathfrak{so}(3)$ sending $u$ to
$-\hat{u}$ (`(so3VecEquivSo u)_{jk} = \sum_i \epsilon_{ijk} u_i`, `main.tex` L586–600). -/
noncomputable def so3VecEquivSo : (Fin 3 → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toFun u := -TauCeti.soThreeEquiv ℝ u
  invFun A := -(TauCeti.soThreeEquiv ℝ).symm A
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp [add_comm]
  map_smul' _ _ := by simp

@[simp] lemma coe_so3VecEquivSo (u : Fin 3 → ℝ) :
    ((so3VecEquivSo u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      -TauCeti.crossProductMatrix ℝ u := by
  change ((-TauCeti.soThreeEquiv ℝ u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ) = _; simp [TauCeti.coe_soThreeEquiv]

/-- Matrix entry $(u)_{jk} = \sum_i \epsilon_{ijk} u_i$ of `so3VecEquivSo u`. -/
lemma so3VecEquivSo_entry (u : Fin 3 → ℝ) (j k : Fin 3) :
    ((so3VecEquivSo u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) j k =
      ∑ i : Fin 3, leviCivita3 i j k * u i := by
  rw [coe_so3VecEquivSo, Matrix.neg_apply, TauCeti.crossProductMatrix_apply]
  fin_cases j <;> fin_cases k <;> simp [leviCivita3]
/-- Action of `so3VecEquivSo u` on `v` in Levi-Civita coordinates. -/
lemma so3VecEquivSo_mulVec (u v : Fin 3 → ℝ) (j : Fin 3) :
    (((so3VecEquivSo u : LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) j =
      ∑ i : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * v k := by
  rw [coe_so3VecEquivSo, Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec]
  simp only [Pi.neg_apply, crossProduct, LinearMap.mk₂_apply]
  fin_cases j <;> simp [leviCivita3, Fin.sum_univ_three] <;> ring
/-- Lie bracket identity `[so3VecEquivSo u, so3VecEquivSo v] = -so3VecEquivSo (u × v)`. -/
lemma so3VecEquivSo_bracket (u v : Fin 3 → ℝ) :
    ⁅so3VecEquivSo u, so3VecEquivSo v⁆ = -so3VecEquivSo (crossProduct u v) := by
  change ⁅-TauCeti.soThreeEquiv ℝ u, -TauCeti.soThreeEquiv ℝ v⁆ =
    -(-TauCeti.soThreeEquiv ℝ (crossProduct u v)); simp [TauCeti.lie_soThreeEquiv]
/-- Basis generators $T_i \in \mathrm{Lie}(SO(3))$ ($i = 0, 1, 2$) matching `main.tex` L275,
586–600 (`(T_i)_{jk} = \epsilon_{ijk}`). -/
noncomputable def so3Gen (i : Fin 3) : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3 :=
  so3GroupLieAlgebraEquivSo.symm (so3VecEquivSo (Pi.single i 1))
@[simp] lemma so3GroupLieAlgebraEquivSo_so3Gen (i : Fin 3) :
    so3GroupLieAlgebraEquivSo (so3Gen i) = so3VecEquivSo (Pi.single i 1) :=
  so3GroupLieAlgebraEquivSo.apply_symm_apply _
private lemma coe_mulInvariantExp_so3 (X : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3) (t : ℝ) :
    ((mulInvariantExp (I := 𝓘(ℝ, SO3LieModel)) (G := SO3) (t • X) : SO3) :
        Matrix (Fin 3) (Fin 3) ℝ) =
      NormedSpace.exp (t • ((so3GroupLieAlgebraEquivSo X : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)) := by
  let d3 := TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalEmbeddedLieSubgroupData 3
  let h1 := BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, SO3LieModel)) (x := (1 : SO3))
  let D := (leftInvariantDerivationLieEquivGroupLieAlgebra h1).symm X
  rw [show t • X = leftInvariantDerivationEquivGroupLieAlgebra h1 (t • D) by
      rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]; simp [D],
    ← lieExp_eq_mulInvariantExp, ← coe_so3EquivUnitsRange_eq_coe,
    show (so3EquivUnitsRange (lieExp (t • D)) : SO3UnitsRange) = so3ToRangeCMH (lieExp (t • D))
      from rfl, ← d3.subtypeVal_apply,
    ContinuousMonoidHom.map_lieExp (I := 𝓘(ℝ, SO3LieModel)) (I' := 𝓘(ℝ, SO3LieModel)),
    map_smul, d3.coe_lieExp_smul, ← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply,
    ← TauCeti.CliffordAlgebra.coe_realCliffordSpecialOrthogonalLieEquivSo_apply 3]; rfl
/-- Differential of `SO3 → Matrix (Fin 3) (Fin 3) ℝ` at `1` agrees with
`so3GroupLieAlgebraEquivSo`. -/
theorem mfderiv_so3_coe_one (X : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3) :
    mfderiv 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
        (fun g : SO3 ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) 1 X =
      ((so3GroupLieAlgebraEquivSo X : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) := by
  have h1 := ((contMDiff_so3_coe.mdifferentiableAt (x := (1 : SO3))
    (by simp)).hasMFDerivAt).hasDerivAt_comp_mulInvariantExp_smul_zero X
  rw [show (fun t : ℝ ↦ ((mulInvariantExp (I := 𝓘(ℝ, SO3LieModel)) (G := SO3) (t • X) : SO3) :
      Matrix (Fin 3) (Fin 3) ℝ)) = fun t : ℝ ↦ NormedSpace.exp (t •
        ((so3GroupLieAlgebraEquivSo X : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ)) from funext (coe_mulInvariantExp_so3 X)] at h1
  exact h1.unique (by simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    hasDerivAt_exp_smul_const (((so3GroupLieAlgebraEquivSo X :
      LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) (0 : ℝ))
private lemma so3_coe_inv (g : SO3) : (g⁻¹ : SO3).1 = g.1ᵀ := by
  rw [← Matrix.one_mul (g⁻¹ : SO3).1, ← (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 g.2.1,
    Matrix.mul_assoc, show g.1 * (g⁻¹ : SO3).1 = 1 from congrArg Subtype.val (mul_inv_cancel g),
    Matrix.mul_one]
/-- Adjoint action on `GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3` in $\mathfrak{so}(3)$ matrix
coordinates: $\mathrm{Ad}_g(X) \mapsto g X g^{\mathsf{T}}$. -/
theorem so3GroupLieAlgebraEquivSo_adjoint (g : SO3)
    (X : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3) :
    ((so3GroupLieAlgebraEquivSo (TauCeti.Lie.adjointContinuousLinearMap g X) :
        LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      g.1 * ((so3GroupLieAlgebraEquivSo X : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * g.1ᵀ := by
  let A := ((so3GroupLieAlgebraEquivSo X : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ)
  let A' := ((so3GroupLieAlgebraEquivSo (TauCeti.Lie.adjointContinuousLinearMap g X) :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A (0 : ℝ) := by
    have h0 := hasDerivAt_exp_smul_const A (0 : ℝ)
    rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h0
  have h1 : HasDerivAt (fun t : ℝ ↦ g.1 * NormedSpace.exp (t • A) * g.1ᵀ)
      (g.1 * A * g.1ᵀ) (0 : ℝ) := (hexp.const_mul g.1).mul_const g.1ᵀ
  rw [show (fun t : ℝ ↦ g.1 * NormedSpace.exp (t • A) * g.1ᵀ) = fun t ↦ NormedSpace.exp (t • A')
    from funext fun t ↦ by
      have hc := congrArg Subtype.val (TauCeti.Lie.conj_mulInvariantExp g (t • X))
      rwa [Submonoid.coe_mul, Submonoid.coe_mul, so3_coe_inv g, coe_mulInvariantExp_so3,
        TauCeti.Lie.tangentAd_apply, map_smul, coe_mulInvariantExp_so3] at hc] at h1
  have hexp' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A')) A' (0 : ℝ) := by
    have h0 := hasDerivAt_exp_smul_const A' (0 : ℝ)
    rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h0
  exact hexp'.unique h1
/-- Adjoint equivariance of `so3VecEquivSo.symm ∘ so3GroupLieAlgebraEquivSo` on `SO3`. -/
lemma so3VecEquivSo_symm_adjoint (g : SO3) (X : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3) :
    so3VecEquivSo.symm (so3GroupLieAlgebraEquivSo (TauCeti.Lie.adjointContinuousLinearMap g X)) =
      g.1 *ᵥ so3VecEquivSo.symm (so3GroupLieAlgebraEquivSo X) := by
  apply so3VecEquivSo.injective; apply Subtype.ext
  rw [so3VecEquivSo.apply_symm_apply, coe_so3VecEquivSo, so3GroupLieAlgebraEquivSo_adjoint g X,
    ← so3VecEquivSo.apply_symm_apply (so3GroupLieAlgebraEquivSo X), coe_so3VecEquivSo]
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    TauCeti.crossProductMatrix_mulVec]
  rw [← so3_crossProduct_mulVec g, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 g.2.1, Matrix.one_mulVec,
    so3VecEquivSo.symm_apply_apply]
/-- Fundamental vector field of $X \in \mathrm{Lie}(SO(3))$ on $\mathcal{M}_3$ (`phaseSpace3D`,
eq. `(2.19)`, `main.tex` L288). -/
theorem fundamentalVectorField_so3_phaseSpace3D (X : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3)
    (x : phaseSpace3D) :
    TauCeti.Manifold.tangentSpaceOpenEquiv x
        (TauCeti.fundamentalVectorField 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) X x) =
      (((so3GroupLieAlgebraEquivSo X : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.1.1,
        ((so3GroupLieAlgebraEquivSo X : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.1.2) := by
  let Lx : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (A *ᵥ x.1.1, A *ᵥ x.1.2)
        map_add' := fun A B ↦ Prod.ext (Matrix.add_mulVec A B x.1.1) (Matrix.add_mulVec A B x.1.2)
        map_smul' := fun c A ↦
          Prod.ext (Matrix.smul_mulVec c A x.1.1) (Matrix.smul_mulVec c A x.1.2) }
  have hl := mfderiv_comp_of_eq ((contMDiff_subtype_val (I := 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)))
      (n := ∞) (U := phaseSpace3D)).mdifferentiableAt (x := x) (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, SO3LieModel))
      (I' := 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))) (G := SO3) (n := ∞) x).mdifferentiableAt
        (x := (1 : SO3)) (by simp)) (one_smul SO3 x)
  rw [one_smul SO3 x] at hl
  have hcomp : (Subtype.val ∘ fun g : SO3 ↦ g • x) =
      (Lx ∘ fun g : SO3 ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) := funext fun g ↦ rfl
  have hmf := congrArg (fun L : TangentSpace 𝓘(ℝ, SO3LieModel) (1 : SO3) →L[ℝ]
      TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x.1 ↦ L X)
    (hl.symm.trans (hcomp ▸
      mfderiv_comp (1 : SO3) Lx.differentiableAt.mdifferentiableAt
        (contMDiff_so3_coe.mdifferentiableAt (x := (1 : SO3)) (by simp))))
  simp only [TauCeti.Manifold.mfderiv_subtype_val, mfderiv_eq_fderiv, Lx.fderiv] at hmf
  change (TauCeti.Manifold.tangentSpaceOpenEquiv x)
      ((mfderiv 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) (fun g : SO3 ↦ g • x) 1) X) =
    Lx ((mfderiv 𝓘(ℝ, SO3LieModel) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      (fun g : SO3 ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) 1) X) at hmf
  rw [← TauCeti.fundamentalVectorField_apply, mfderiv_so3_coe_one] at hmf; exact hmf
/-- Momentum map $\mu : \mathcal{M}_3 \to \mathfrak{so}(3)^*$ (`main.tex` L276–280). -/
noncomputable def maggioreMomentMap3D (f_mom : (Fin 3 → ℝ) → ℝ) (x : phaseSpace3D) :
    Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3) where
  toFun X := maggioreJ3D f_mom x.1 ⬝ᵥ so3VecEquivSo.symm (so3GroupLieAlgebraEquivSo X)
  map_add' _ _ := by simp [map_add, dotProduct_add]
  map_smul' _ _ := by simp [map_smul, dotProduct_smul]
@[simp] lemma maggioreMomentMap3D_apply (f_mom : (Fin 3 → ℝ) → ℝ) (x : phaseSpace3D)
    (X : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3) : maggioreMomentMap3D f_mom x X =
      maggioreJ3D f_mom x.1 ⬝ᵥ so3VecEquivSo.symm (so3GroupLieAlgebraEquivSo X) := by rfl
/-- Evaluation of `maggioreMomentMap3D` on the basis generator `so3Gen i`. -/
lemma maggioreMomentMap3D_so3Gen (f_mom : (Fin 3 → ℝ) → ℝ) (x : phaseSpace3D)
    (i : Fin 3) : maggioreMomentMap3D f_mom x (so3Gen i) = maggioreJ3D f_mom x.1 i := by
  simp [maggioreMomentMap3D_apply]
/-- Zero-locus characterization: $\mu(q, p) = 0$ if and only if $J(q, p) = 0$. -/
theorem maggioreMomentMap3D_eq_zero_iff (f_mom : (Fin 3 → ℝ) → ℝ) (x : phaseSpace3D) :
    maggioreMomentMap3D f_mom x = 0 ↔ maggioreJ3D f_mom x.1 = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ LinearMap.ext fun X ↦ ?_⟩
  · have hi := LinearMap.congr_fun h (so3Gen i)
    rwa [maggioreMomentMap3D_so3Gen, LinearMap.zero_apply] at hi
  · simp [maggioreMomentMap3D_apply, h]
/-- $SO(3)$-equivariance of $J(q, p)$ whenever $f$ is $SO(3)$-invariant (`main.tex` L284). -/
theorem maggioreJ3D_so3_equivariant {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p)
    (g : SO3) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    maggioreJ3D f_mom (g.1 *ᵥ x.1, g.1 *ᵥ x.2) = g.1 *ᵥ maggioreJ3D f_mom x := by
  rw [maggioreJ3D_eq_inv_smul_crossProduct, maggioreJ3D_eq_inv_smul_crossProduct, hf_inv,
    so3_crossProduct_mulVec]; exact (g.1.mulVecLin.map_smul _ _).symm
/-- Smoothness of `maggioreJ3D f_mom` on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem contDiff_maggioreJ3D {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) : ContDiff ℝ ∞ (maggioreJ3D f_mom) := by
  rw [contDiff_pi]; intro i
  exact ((hf.comp contDiff_snd).inv fun x ↦ hf0 x.2).mul (ContDiff.sum fun j _ ↦
    ContDiff.sum fun k _ ↦ (contDiff_const.mul (dq3 j).contDiff).mul (dp3 k).contDiff)
private lemma mvfderiv_comp_phaseSpace3D_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : phaseSpace3D → F} {h : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → F}
    (hg : ∀ y : phaseSpace3D, g y = h y.1) (x : phaseSpace3D)
    (v : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x) :
    mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) g x v = fderiv ℝ h x.1 v := by
  let v' : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x.1 := v
  rw [Filter.EventuallyEq.mvfderiv_eq (Filter.Eventually.of_forall hg)]
  exact ((mvfderiv_apply_eq_mfderiv_apply (h ∘ Subtype.val) x v).trans
    (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (v := v))).trans
    ((mvfderiv_apply_eq_mfderiv_apply h x.1 v').symm.trans
      (TauCeti.mvfderiv_eq_fderiv_apply h x.1 v'))
private lemma maggiore3D_contract_eq_dJ (q p dq dp u : Fin 3 → ℝ) (a f : ℝ) (hf0 : f ≠ 0) :
    gupBilinForm 3 f (maggioreL3D (fun _ ↦ f) (fun _ ↦ a) (q, p))
        ((-TauCeti.crossProductMatrix ℝ u) *ᵥ q, (-TauCeti.crossProductMatrix ℝ u) *ᵥ p)
        (dq, dp) =
      f⁻¹ * ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * q j * dp k) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * p k * dq j) +
        (a / f) * (∑ i : Fin 3, u i *
          (f⁻¹ * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * q j * p k)) *
          (∑ m : Fin 3, p m * dp m)) := by
  have h1 : (∑ j : Fin 3, (-(u ⨯₃ q)) j * dp j) =
      -(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * q j * dp k) := by
    simp [Fin.sum_univ_three, crossProduct, leviCivita3]; ring
  have h2 : (∑ j : Fin 3, (-(u ⨯₃ p)) j * dq j) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * p k * dq j := by
    simp [Fin.sum_univ_three, crossProduct, leviCivita3]; ring
  have h3 : (∑ j : Fin 3, ∑ k : Fin 3,
      (-(u ⨯₃ p)) j * (a * f⁻¹ * (q j * p k - q k * p j)) * dp k) =
      a * (∑ i : Fin 3, u i * (f⁻¹ * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * q j * p k)) *
        (∑ m : Fin 3, p m * dp m) := by
    simp [Fin.sum_univ_three, crossProduct, leviCivita3]; field_simp [hf0]; ring
  rw [gupBilinForm_apply]; simp_rw [Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec,
    maggioreL3D_apply_eq_sub]; rw [h1, h2, h3]; field_simp [hf0]
/-- Repaired coordinate identity for eq. `(2.20)` (`main.tex` L293): both the contraction
$X_{\mathcal{M}_3} \mathbin{\lrcorner} \omega_3$ and $d\langle \mu, X \rangle$ carry a **`+`**
sign on the $dq_j$ term. -/
theorem maggiore3D_eq220_repaired {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hode : ∀ p (i : Fin 3), f_mom p * fderiv ℝ f_mom p (Pi.single i 1) = -a_mom p * p i)
    (X : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3) (x : phaseSpace3D)
    (v : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x) :
    let u := so3VecEquivSo.symm (so3GroupLieAlgebraEquivSo X)
    TauCeti.SmoothBundleForm.eval₂ (maggioreTwoForm3D a_mom f_mom ha hf hf0) x
        (TauCeti.fundamentalVectorField 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) X x) v =
      mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
        (fun y : phaseSpace3D ↦ maggioreMomentMap3D f_mom y X) x v ∧
    mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
        (fun y : phaseSpace3D ↦ maggioreMomentMap3D f_mom y X) x v =
      (f_mom x.1.2)⁻¹ * (
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * x.1.1 j * v.2 k) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * x.1.2 k * v.1 j) +
        (a_mom x.1.2 / f_mom x.1.2) * (∑ i : Fin 3, u i * maggioreJ3D f_mom x.1 i) *
          (∑ m : Fin 3, x.1.2 m * v.2 m)) := by
  dsimp only; set u := so3VecEquivSo.symm (so3GroupLieAlgebraEquivSo X)
  let v' : (Fin 3 → ℝ) × (Fin 3 → ℝ) := v
  have hv₀ : NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v) = v' :=
    (NormedSpace.fromTangentSpace_apply x.1 _).trans
      (TauCeti.Manifold.tangentSpaceOpenEquiv_apply x v)
  let g_amb : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun y ↦ ∑ i : Fin 3, maggioreJ3D f_mom y i * u i
  have hm : mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
      (fun y : phaseSpace3D ↦ maggioreMomentMap3D f_mom y X) x v = fderiv ℝ g_amb x.1 v' :=
    mvfderiv_comp_phaseSpace3D_val
      (fun y ↦ by simp [g_amb, maggioreMomentMap3D_apply, u, dotProduct]) x v
  have hrd : fderiv ℝ g_amb x.1 v' = (f_mom x.1.2)⁻¹ * (
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * x.1.1 j * v.2 k) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * x.1.2 k * v.1 j) +
      (a_mom x.1.2 / f_mom x.1.2) * (∑ i : Fin 3, u i * maggioreJ3D f_mom x.1 i) *
        (∑ m : Fin 3, x.1.2 m * v.2 m)) := by
    have hdiff_j (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ maggioreJ3D f_mom y i) x.1 :=
      (contDiff_pi.mp (contDiff_maggioreJ3D hf hf0) i).differentiable (by simp) x.1
    rw [show g_amb = ∑ i : Fin 3, (fun y ↦ maggioreJ3D f_mom y i * u i) from funext fun y ↦
        (Finset.sum_apply y Finset.univ fun i y ↦ maggioreJ3D f_mom y i * u i).symm,
      fderiv_sum fun i _ ↦ (hdiff_j i).mul_const (u i)]
    simp only [FunLike.coe_sum, Finset.sum_apply,
      fun i ↦ congrArg (fun L : _ →L[ℝ] ℝ ↦ L v') (fderiv_mul_const (hdiff_j i) (u i)),
      smul_apply, smul_eq_mul, mul_comm (u _)]
    simp_rw [fderiv_maggioreJ3D_apply (hf.differentiable (by simp) x.1.2) (hf0 x.1.2),
      fderiv_of_ode (hf0 x.1.2) (hode x.1.2), maggioreJ3D_def]
    simp only [Fin.sum_univ_three, v']; field_simp [hf0 x.1.2]; ring
  refine ⟨?_, hm.trans hrd⟩
  rw [hm, hrd, maggioreTwoForm3D_eval₂, fundamentalVectorField_so3_phaseSpace3D, hv₀,
    show ((so3GroupLieAlgebraEquivSo X : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) = -TauCeti.crossProductMatrix ℝ u from by
      rw [← so3VecEquivSo.apply_symm_apply (so3GroupLieAlgebraEquivSo X)]
      exact coe_so3VecEquivSo u,
    show maggioreL3D f_mom a_mom x.1 =
        maggioreL3D (fun _ ↦ f_mom x.1.2) (fun _ ↦ a_mom x.1.2) (x.1.1, x.1.2) from by
      ext i j; simp [maggioreL3D_apply, maggioreJ3D_def]]
  exact maggiore3D_contract_eq_dJ x.1.1 x.1.2 v.1 v.2 u (a_mom x.1.2) (f_mom x.1.2) (hf0 x.1.2)
/-- `maggioreMomentMap3D` is a moment map (`TauCeti.SmoothTwoForm.IsMomentMap`) for the
$SO(3)$-action on $(\mathcal{M}_3, \omega_3)$ (`main.tex` L276–294). -/
theorem maggioreTwoForm3D_isMomentMap {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hode : ∀ p (i : Fin 3), f_mom p * fderiv ℝ f_mom p (Pi.single i 1) = -a_mom p * p i) :
    (maggioreTwoForm3D a_mom f_mom ha hf hf0).IsMomentMap
      (TauCeti.InfinitesimalAction.fundamental 𝓘(ℝ, SO3LieModel) SO3
        𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) phaseSpace3D)
      (maggioreMomentMap3D f_mom) := by
  rw [TauCeti.SmoothTwoForm.isMomentMap_iff]; intro X
  refine ⟨?_, TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_⟩
  · rw [show (fun x : phaseSpace3D ↦ maggioreMomentMap3D f_mom x X) = fun x ↦ ∑ i : Fin 3,
        (maggioreJ3D f_mom x.1 i * so3VecEquivSo.symm (so3GroupLieAlgebraEquivSo X) i) from
      funext fun x ↦ by simp [maggioreMomentMap3D_apply, dotProduct]]
    exact ContMDiff.sum fun i _ ↦ ((proj3 i).contDiff.contMDiff.comp
      ((contDiff_maggioreJ3D hf hf0).contMDiff.comp contMDiff_subtype_val)).mul contMDiff_const
  · rw [TauCeti.InfinitesimalAction.fundamental_apply]
    exact (maggiore3D_eq220_repaired ha hf hf0 hode X x v).1
/-- `maggioreMomentMap3D` is an $SO(3)$-equivariant moment map whenever $f$ is $SO(3)$-invariant
(`main.tex` L282–285). -/
theorem maggioreTwoForm3D_isEquivariantMomentMap {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hode : ∀ p (i : Fin 3), f_mom p * fderiv ℝ f_mom p (Pi.single i 1) = -a_mom p * p i)
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p) :
    (maggioreTwoForm3D a_mom f_mom ha hf hf0).IsEquivariantMomentMap
      (maggioreMomentMap3D f_mom) where
  toIsMomentMap := maggioreTwoForm3D_isMomentMap ha hf hf0 hode
  apply_smul g x := LinearMap.ext fun X ↦ by
    rw [TauCeti.Lie.coadjointRepresentation_apply, maggioreMomentMap3D_apply,
      maggioreMomentMap3D_apply, coe_so3_smul_phaseSpace3D, maggioreJ3D_so3_equivariant hf_inv,
      so3VecEquivSo_symm_adjoint]
    change (g.1 *ᵥ _) ⬝ᵥ _ = _ ⬝ᵥ ((g⁻¹ : SO3).1 *ᵥ _)
    rw [so3_coe_inv g, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-! ### 5. Eqs. `(2.20)` & `(2.21)` printed sign discrepancies and Jacobian repair -/

/-- Literal right-hand side of eq. `(2.20)` as printed (`main.tex` L293). -/
noncomputable def printedEq220RHS (a_mom f_mom : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ)
    (x : phaseSpace3D) (v : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x) : ℝ :=
  (f_mom x.1.2)⁻¹ * (
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * x.1.1 j * v.2 k) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * u i * x.1.2 k * v.1 j) +
    (a_mom x.1.2 / f_mom x.1.2) * (∑ i : Fin 3, u i * maggioreJ3D f_mom x.1 i) *
      (∑ m : Fin 3, x.1.2 m * v.2 m))
/-- Counterexample showing printed eq. `(2.20)` differs from $d\langle \mu, \xi \rangle$. -/
theorem maggiore3D_eq220_printed_counterexample :
    let f : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
    let a : (Fin 3 → ℝ) → ℝ := fun _ ↦ 0
    let X : GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3 := so3Gen 0
    let u := so3VecEquivSo.symm (so3GroupLieAlgebraEquivSo X)
    let x : phaseSpace3D := ⟨(![0, 1, 0], ![0, 0, 1]), by intro h; simpa using congr_fun h 1⟩
    let v : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x := (![0, 1, 0], 0)
    (∀ p (i : Fin 3), f p * fderiv ℝ f p (Pi.single i 1) = -a p * p i) ∧
      printedEq220RHS a f u x v = -1 ∧ mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
        (fun y : phaseSpace3D ↦ maggioreMomentMap3D f y X) x v = 1 := by
  dsimp only
  have hrep := (maggiore3D_eq220_repaired (a_mom := fun _ ↦ 0) (f_mom := fun _ ↦ 1)
    contDiff_const contDiff_const (fun _ ↦ one_ne_zero) (fun _ _ ↦ by simp) (so3Gen 0)
    ⟨(![0, 1, 0], ![0, 0, 1]), by intro h; simpa using congr_fun h 1⟩ (![0, 1, 0], 0)).2
  refine ⟨fun _ _ ↦ by simp, by simp [printedEq220RHS, Fin.sum_univ_three, leviCivita3], ?_⟩
  simpa [Fin.sum_univ_three, leviCivita3] using hrep
/-- Repaired $3 \times 6$ Jacobian matrix $d_x\mu$ at $x \in \mu^{-1}(0)$ (`main.tex` (2.21)):
restores $f(p)^{-1}$ and corrects the $dq$-block sign from $+\widehat{p}$ to $-\widehat{p}$. -/
noncomputable def repairedEq221Matrix (f_mom : (Fin 3 → ℝ) → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun i ↦ Sum.elim ((f_mom x.2)⁻¹ • TauCeti.crossProductMatrix ℝ (-x.2) i)
    ((f_mom x.2)⁻¹ • TauCeti.crossProductMatrix ℝ x.1 i)
/-- Literal $3 \times 6$ Jacobian matrix printed in eq. `(2.21)` (`main.tex` L297–301). -/
def printedEq221Matrix (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun i ↦ Sum.elim (TauCeti.crossProductMatrix ℝ x.2 i)
    (TauCeti.crossProductMatrix ℝ x.1 i)
/-- Explicit matrix entries of `printedEq221Matrix`. -/
lemma printedEq221Matrix_entries (q p : Fin 3 → ℝ) :
    printedEq221Matrix (q, p) = Matrix.of ![
      Sum.elim ![0, -p 2, p 1] ![0, -q 2, q 1], Sum.elim ![p 2, 0, -p 0] ![q 2, 0, -q 0],
      Sum.elim ![-p 1, p 0, 0] ![-q 1, q 0, 0]] := by
  ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [printedEq221Matrix, TauCeti.crossProductMatrix_apply]

/-- Repaired coordinate Jacobian identity for eq. `(2.21)` on $\mu^{-1}(0)$. -/
theorem maggiore3D_eq221_repaired {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) {x : phaseSpace3D} (hx0 : maggioreMomentMap3D f_mom x = 0)
    (v : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x) (i : Fin 3) :
    mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
        (fun y : phaseSpace3D ↦ maggioreMomentMap3D f_mom y (so3Gen i)) x v =
      (repairedEq221Matrix f_mom x.1 *ᵥ Sum.elim v.1 v.2) i := by
  let v' : (Fin 3 → ℝ) × (Fin 3 → ℝ) := v
  rw [mvfderiv_comp_phaseSpace3D_val (h := fun y ↦ maggioreJ3D f_mom y i)
      (fun y ↦ maggioreMomentMap3D_so3Gen f_mom y i) x v]
  change fderiv ℝ (fun y ↦ maggioreJ3D f_mom y i) x.1 v' = _
  rw [fderiv_maggioreJ3D_apply (hf.differentiable (by simp) x.1.2) (hf0 x.1.2),
    (maggioreMomentMap3D_eq_zero_iff f_mom x).mp hx0]
  simp only [Pi.zero_apply, mul_zero, sub_zero, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    repairedEq221Matrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    TauCeti.crossProductMatrix_apply, v']
  fin_cases i <;> · simp [Fin.sum_univ_three, leviCivita3]; ring

/-- Counterexample showing the literal printed eq. `(2.21)` matrix disagrees with $d_x\mu$. -/
theorem maggiore3D_eq221_printed_counterexample :
    let f : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
    let x : phaseSpace3D := ⟨(![0, 0, 1], ![0, 0, 1]), by intro h; simpa using congr_fun h 2⟩
    let v : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x := (![0, 1, 0], 0)
    maggioreMomentMap3D f x = 0 ∧ (printedEq221Matrix x.1 *ᵥ Sum.elim v.1 v.2) 0 = -1 ∧
      mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
        (fun y : phaseSpace3D ↦ maggioreMomentMap3D f y (so3Gen 0)) x v = 1 := by
  dsimp only
  let x₀ : phaseSpace3D := ⟨(![0, 0, 1], ![0, 0, 1]), by intro h; simpa using congr_fun h 2⟩
  have hx0 : maggioreMomentMap3D (fun _ ↦ 1) x₀ = 0 := by
    rw [maggioreMomentMap3D_eq_zero_iff]; ext i
    fin_cases i <;> simp [x₀, maggioreJ3D_def, Fin.sum_univ_three, leviCivita3]
  refine ⟨hx0, by simp [printedEq221Matrix_entries, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_three], ?_⟩
  simpa [x₀, repairedEq221Matrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_three, TauCeti.crossProductMatrix_apply] using
    maggiore3D_eq221_repaired contDiff_const (fun _ ↦ one_ne_zero) hx0 (![0, 1, 0], 0) 0

/-! ### 6. Singularity of $0$, rank $2$ on $\mu^{-1}(0)$, and $SO(2)$-conjugate stabilizers -/

/-- For $a \neq 0$ in $\mathbb{R}^3$, $a \times b = 0 \iff \exists \alpha,\, b = \alpha a$. -/
theorem crossProduct_eq_zero_iff_exists_smul {a : Fin 3 → ℝ} (ha : a ≠ 0) (b : Fin 3 → ℝ) :
    crossProduct a b = 0 ↔ ∃ α : ℝ, b = α • a := by
  refine ⟨fun h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · have hna := vec3_sq_sum_ne_zero ha
    refine ⟨(a 0 * b 0 + a 1 * b 1 + a 2 * b 2) / (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2),
      funext fun i ↦ ?_⟩
    have h0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [crossProduct] using congr_fun h 0
    have h1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [crossProduct] using congr_fun h 1
    have h2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [crossProduct] using congr_fun h 2
    fin_cases i <;> · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Pi.smul_apply, smul_eq_mul]; field_simp [hna]; first
      | linear_combination a 2 * h1 - a 1 * h2 | linear_combination a 0 * h2 - a 2 * h0
      | linear_combination a 1 * h0 - a 0 * h1
  · subst hα; ext i; fin_cases i <;> · dsimp [crossProduct]; ring

/-- Equivalence $J(q, p) = 0 \iff q \times p = 0$ whenever $f(p) \neq 0$. -/
theorem maggioreJ3D_eq_zero_iff {f_mom : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ p, f_mom p ≠ 0)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    maggioreJ3D f_mom x = 0 ↔ crossProduct x.1 x.2 = 0 := by
  rw [maggioreJ3D_eq_inv_smul_crossProduct, smul_eq_zero, or_iff_right (inv_ne_zero (hf0 x.2))]

/-- Coordinate representative $J : \mathcal{M}_3 \to \mathbb{R}^3$ of `maggioreMomentMap3D`. -/
noncomputable def maggioreJOnPhase3D (f_mom : (Fin 3 → ℝ) → ℝ) (x : phaseSpace3D) : Fin 3 → ℝ :=
  maggioreJ3D f_mom x.1
@[simp] lemma maggioreJOnPhase3D_apply (f_mom : (Fin 3 → ℝ) → ℝ) (x : phaseSpace3D) :
    maggioreJOnPhase3D f_mom x = maggioreJ3D f_mom x.1 := by rfl

private lemma mvfderiv_maggioreJOnPhase3D_at_zero {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) {x : phaseSpace3D}
    (hx0 : maggioreJOnPhase3D f_mom x = 0)
    (v : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x) :
    mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) (maggioreJOnPhase3D f_mom) x v =
      (f_mom x.1.2)⁻¹ • (crossProduct v.1 x.1.2 + crossProduct x.1.1 v.2) := by
  let v' : (Fin 3 → ℝ) × (Fin 3 → ℝ) := v
  rw [mvfderiv_comp_phaseSpace3D_val (g := maggioreJOnPhase3D f_mom) (h := maggioreJ3D f_mom)
    (fun _ ↦ rfl) x v]
  change fderiv ℝ (maggioreJ3D f_mom) x.1 v' = _; ext i
  have hpi := congrArg (fun L : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] Fin 3 → ℝ ↦ L v' i)
    (fderiv_pi (φ := fun j y ↦ maggioreJ3D f_mom y j) fun j ↦
      ((contDiff_pi.mp (contDiff_maggioreJ3D hf hf0) j).differentiable (by simp) x.1))
  simp only [ContinuousLinearMap.coe_pi'] at hpi
  rw [hpi, fderiv_maggioreJ3D_apply (hf.differentiable (by simp) x.1.2) (hf0 x.1.2),
    show maggioreJ3D f_mom x.1 = 0 from hx0]
  simp only [Pi.zero_apply, mul_zero, sub_zero, Pi.smul_apply, smul_eq_mul]; congr 1
  fin_cases i <;> · simp [Fin.sum_univ_three, leviCivita3, crossProduct]; ring

/-- Along the entire constraint locus $\mu^{-1}(0)$, $d_x J$ has constant rank $2$ (`main.tex`
L303). -/
theorem maggioreJ3D_mfderivRank_eq_two {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) {x : phaseSpace3D} (hx0 : maggioreJOnPhase3D f_mom x = 0) :
    TauCeti.mfderivRank 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) 𝓘(ℝ, Fin 3 → ℝ)
      (maggioreJOnPhase3D f_mom) x = 2 := by
  obtain ⟨α, hα⟩ := (crossProduct_eq_zero_iff_exists_smul ((mem_phaseSpace3D_iff _).mp x.2)
    x.1.2).mp ((maggioreJ3D_eq_zero_iff hf0 x.1).mp hx0)
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun w ↦ (f_mom x.1.2)⁻¹ • crossProduct x.1.1 w
      map_add' := fun _ _ ↦ by simp [map_add, smul_add]
      map_smul' := fun _ _ ↦ by rw [map_smul, smul_comm]; rfl }
  have hrange : LinearMap.range
      (mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) (maggioreJOnPhase3D f_mom) x).toLinearMap =
      LinearMap.range T := by
    ext y; refine ⟨fun ⟨v, hv⟩ ↦ ⟨v.2 - α • v.1, ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    · rw [← hv]; change _ = mvfderiv _ (maggioreJOnPhase3D f_mom) x v
      rw [mvfderiv_maggioreJOnPhase3D_at_zero hf hf0 hx0]
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]; rw [hα]; congr 1; ext i
      fin_cases i <;> · simp [crossProduct]; ring
    · let v₀ : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x := ((0, w) : _ × _)
      refine ⟨v₀, ?_⟩; change mvfderiv _ (maggioreJOnPhase3D f_mom) x v₀ = _
      rw [mvfderiv_maggioreJOnPhase3D_at_zero hf hf0 hx0, ← hw]; simp [T, v₀, crossProduct]
  have hker : LinearMap.ker T = Submodule.span ℝ {x.1.1} := by
    ext w; simp only [LinearMap.mem_ker, T, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_zero,
      or_iff_right (inv_ne_zero (hf0 x.1.2)),
      crossProduct_eq_zero_iff_exists_smul ((mem_phaseSpace3D_iff _).mp x.2),
      Submodule.mem_span_singleton]; exact exists_congr fun _ ↦ eq_comm
  have hnull := LinearMap.finrank_range_add_finrank_ker T
  rw [hker, finrank_span_singleton ((mem_phaseSpace3D_iff _).mp x.2), Module.finrank_fin_fun]
    at hnull
  have hrm := congrArg (fun S : Submodule ℝ (Fin 3 → ℝ) ↦ Module.finrank ℝ S)
    (TauCeti.range_mvfderiv (I := 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)))
      (g := maggioreJOnPhase3D f_mom) (x := x))
  rw [(NormedSpace.fromTangentSpace (maggioreJOnPhase3D f_mom x)).toLinearEquiv.finrank_map_eq,
    ← TauCeti.mfderivRank_def] at hrm
  rw [← hrm, hrange]; omega

/-- $0 \in \mathbb{R}^3$ is **not** a regular value of $J : \mathcal{M}_3 \to \mathbb{R}^3$
(`main.tex` L295). -/
theorem maggioreJ3D_zero_not_isRegularValue {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) : ¬ TauCeti.IsRegularValue 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
      𝓘(ℝ, Fin 3 → ℝ) (maggioreJOnPhase3D f_mom) 0 := fun hreg ↦ by
  let x₀ : phaseSpace3D := ⟨(![0, 0, 1], 0), by intro h; simpa using congr_fun h 2⟩
  have hx₀ : maggioreJOnPhase3D f_mom x₀ = 0 := by ext i; simp [x₀, maggioreJ3D_def]
  have hrk := (TauCeti.isRegularPoint_iff_mfderivRank_eq
    (I := 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))) (J := 𝓘(ℝ, Fin 3 → ℝ))).mp
    ((TauCeti.isRegularValue_iff.mp hreg) x₀ hx₀)
  rw [maggioreJ3D_mfderivRank_eq_two hf hf0 hx₀, Module.finrank_fin_fun] at hrk; omega

private noncomputable def so3LieEquivVec :
    GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  so3GroupLieAlgebraEquivSo.toLinearEquiv.trans so3VecEquivSo.symm
private noncomputable def vecToSo3Dual (w : Fin 3 → ℝ) :
    Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3) where
  toFun X := w ⬝ᵥ so3LieEquivVec X
  map_add' _ _ := by rw [map_add, dotProduct_add]
  map_smul' _ _ := by simp [map_smul, dotProduct_smul]
private noncomputable def so3DualToVec :
    Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, SO3LieModel) SO3) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun φ i := φ (so3Gen i); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma so3DualToVec_bijective : Function.Bijective so3DualToVec := by
  refine ⟨fun φ₁ φ₂ h ↦ LinearMap.ext fun X ↦ ?_, fun w ↦ ⟨vecToSo3Dual w, funext fun i ↦ ?_⟩⟩
  · have heq := (Pi.basisFun ℝ (Fin 3)).ext (f₁ := φ₁ ∘ₗ so3LieEquivVec.symm.toLinearMap)
      (f₂ := φ₂ ∘ₗ so3LieEquivVec.symm.toLinearMap) fun i ↦ by
        have hi : so3LieEquivVec.symm (Pi.single i 1) = so3Gen i :=
          so3LieEquivVec.symm_apply_eq.mpr (by simp [so3LieEquivVec])
        simpa [hi, so3DualToVec] using congr_fun h i
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using LinearMap.congr_fun heq (so3LieEquivVec X)
  · change w ⬝ᵥ so3VecEquivSo.symm (so3GroupLieAlgebraEquivSo (so3Gen i)) = w i
    rw [so3GroupLieAlgebraEquivSo_so3Gen, so3VecEquivSo.symm_apply_apply]
    simp [dotProduct, Pi.single_apply]

/-- Constant rank $2$ and non-surjectivity of `IsMomentMap.differential` along $\mu^{-1}(0)$
(`main.tex` L295–303). -/
theorem maggioreMomentMap3D_rank_eq_two {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hode : ∀ p (i : Fin 3), f_mom p * fderiv ℝ f_mom p (Pi.single i 1) = -a_mom p * p i)
    {x : phaseSpace3D} (hx0 : maggioreMomentMap3D f_mom x = 0) :
    let hm := maggioreTwoForm3D_isMomentMap ha hf hf0 hode
    Module.finrank ℝ (LinearMap.range (hm.differential x)) = 2 ∧
      ¬ Function.Surjective (hm.differential x) := by
  dsimp only; let hm := maggioreTwoForm3D_isMomentMap ha hf hf0 hode
  let ψ := LinearEquiv.ofBijective so3DualToVec so3DualToVec_bijective
  have hcomp : so3DualToVec ∘ₗ hm.differential x =
      (mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) (maggioreJOnPhase3D f_mom) x).toLinearMap := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change (hm.differential x v) (so3Gen i) =
      (mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) (maggioreJOnPhase3D f_mom) x v) i
    have hev : (fun y ↦ maggioreMomentMap3D f_mom y (so3Gen i)) =ᶠ[𝓝 x]
        (proj3 i ∘ maggioreJOnPhase3D f_mom) :=
      Filter.Eventually.of_forall fun y ↦ maggioreMomentMap3D_so3Gen f_mom y i
    have hd : MDifferentiableAt 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) 𝓘(ℝ, Fin 3 → ℝ)
        (maggioreJOnPhase3D f_mom) x :=
      ((contDiff_maggioreJ3D hf hf0).contMDiff.comp contMDiff_subtype_val).mdifferentiableAt
        (by simp)
    rw [TauCeti.SmoothTwoForm.IsMomentMap.differential_apply, hev.mvfderiv_eq,
      (proj3 i).mvfderiv_comp_apply hd v]; rfl
  have hrk : Module.finrank ℝ (LinearMap.range (hm.differential x)) = 2 := by
    have hrm := congrArg (fun S : Submodule ℝ (Fin 3 → ℝ) ↦ Module.finrank ℝ S)
      (TauCeti.range_mvfderiv (I := 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)))
        (g := maggioreJOnPhase3D f_mom) (x := x))
    rw [(NormedSpace.fromTangentSpace (maggioreJOnPhase3D f_mom x)).toLinearEquiv.finrank_map_eq,
      ← TauCeti.mfderivRank_def, ← hcomp, show so3DualToVec = ψ.toLinearMap from rfl,
      LinearMap.range_comp, ψ.finrank_map_eq] at hrm
    exact hrm.trans (maggioreJ3D_mfderivRank_eq_two hf hf0
      ((maggioreMomentMap3D_eq_zero_iff f_mom x).mp hx0))
  refine ⟨hrk, fun hsurj ↦ ?_⟩
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ψ.finrank_eq, Module.finrank_fin_fun] at hrk
  omega

/-- Canonical $SO(2) \subset SO(3)$ subgroup stabilizing $e_3 = (0, 0, 1)$. -/
def so2SubgroupSO3 : Subgroup SO3 := MulAction.stabilizer SO3 (Pi.single 2 1 : Fin 3 → ℝ)

/-- Characterization of `so2SubgroupSO3` as block-diagonal rotations (`main.tex` L295). -/
theorem mem_so2SubgroupSO3_iff_block (g : SO3) :
    g ∈ so2SubgroupSO3 ↔
      ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ g.1 = !![c, s, 0; -s, c, 0; 0, 0, 1] := by
  refine ⟨fun hg ↦ ?_, fun ⟨c, s, _, hmat⟩ ↦ ?_⟩
  · have hcol : g.1 *ᵥ (Pi.single 2 1 : Fin 3 → ℝ) = Pi.single 2 1 :=
      MulAction.mem_stabilizer_iff.mp hg
    have h02 : g.1 0 2 = 0 := by simpa using congr_fun hcol 0
    have h12 : g.1 1 2 = 0 := by simpa using congr_fun hcol 1
    have h22 : g.1 2 2 = 1 := by simpa using congr_fun hcol 2
    have hmt : g.1 * g.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 g.2.1
    have htm : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 g.2.1
    have hcolT : g.1ᵀ *ᵥ (Pi.single 2 1 : Fin 3 → ℝ) = Pi.single 2 1 := by
      calc g.1ᵀ *ᵥ Pi.single 2 1 = g.1ᵀ *ᵥ (g.1 *ᵥ Pi.single 2 1) := by rw [hcol]
        _ = Pi.single 2 1 := by rw [Matrix.mulVec_mulVec, htm, Matrix.one_mulVec]
    have h20 : g.1 2 0 = 0 := by simpa using congr_fun hcolT 0
    have h21 : g.1 2 1 = 0 := by simpa using congr_fun hcolT 1
    have hr0 := congrFun (congrFun hmt 0) 0
    have hc0 := congrFun (congrFun htm 0) 0
    have hc1 := congrFun (congrFun htm 1) 1
    have hc01 := congrFun (congrFun htm 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, h02, h20, h21,
      mul_zero, add_zero, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at hr0 hc0 hc1 hc01
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have h : g.1.det = 1 := by simpa using g.2.2
      simp only [Matrix.det_fin_three, h02, h12, h20, h21, h22] at h; linarith
    have h11 : g.1 1 1 = g.1 0 0 := by
      linear_combination g.1 0 0 * hc1 - g.1 0 1 * hc01 - g.1 1 1 * hdet
    have h10 : g.1 1 0 = -g.1 0 1 := by
      linear_combination -g.1 0 1 * hc0 + g.1 0 0 * hc01 - g.1 1 0 * hdet
    refine ⟨g.1 0 0, g.1 0 1, by linear_combination hr0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h02, h12, h20, h21, h22, h10, h11]
  · change g.1 *ᵥ (Pi.single 2 1 : Fin 3 → ℝ) = Pi.single 2 1
    ext i; fin_cases i <;> simp [hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Every $x \in \mu^{-1}(0)$ has stabilizer subgroup in $SO(3)$ conjugate to `so2SubgroupSO3`
(`main.tex` L295, 318). -/
theorem stabilizer_phaseSpace3D_conj_so2 {f_mom : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ p, f_mom p ≠ 0)
    {x : phaseSpace3D} (hx0 : maggioreMomentMap3D f_mom x = 0) :
    ∃ h : SO3, MulAction.stabilizer SO3 x = so2SubgroupSO3.map (MulAut.conj h⁻¹).toMonoidHom := by
  obtain ⟨α, hα⟩ := (crossProduct_eq_zero_iff_exists_smul ((mem_phaseSpace3D_iff _).mp x.2)
    x.1.2).mp ((maggioreJ3D_eq_zero_iff hf0 x.1).mp ((maggioreMomentMap3D_eq_zero_iff f_mom x).mp
      hx0))
  obtain ⟨h, hh⟩ := exists_so3_smul_eq_norm_e3 ((mem_phaseSpace3D_iff _).mp x.2)
  have hh' : h • x.1.1 = euclidNorm3 x.1.1 • (Pi.single 2 1 : Fin 3 → ℝ) := hh
  have hr_ne : euclidNorm3 x.1.1 ≠ 0 :=
    ((euclidNorm3_pos_iff x.1.1).mpr ((mem_phaseSpace3D_iff _).mp x.2)).ne'
  have hsmul (k : SO3) (c : ℝ) (v : Fin 3 → ℝ) : c • (k • v) = k • (c • v) :=
    (Matrix.mulVec_smul k.1 c v).symm
  refine ⟨h, Subgroup.ext fun g ↦ ?_⟩
  have hq_iff : g • x = x ↔ g • x.1.1 = x.1.1 :=
    ⟨congr_arg fun y : phaseSpace3D ↦ y.1.1, fun hq ↦ Subtype.ext (Prod.ext hq (by
      change g • x.1.2 = x.1.2; rw [hα, ← hsmul, hq]))⟩
  have he3_iff : g • x.1.1 = x.1.1 ↔ h * g * h⁻¹ ∈ so2SubgroupSO3 :=
    ⟨fun hgq ↦ MulAction.mem_stabilizer_iff.mpr (smul_right_injective (Fin 3 → ℝ) hr_ne (by
      dsimp only
      rw [hsmul, ← hh', ← mul_smul, show (h * g * h⁻¹) * h = h * g by group, mul_smul,
        hgq, hh'])),
      fun hstab ↦ calc g • x.1.1 = (h⁻¹ * (h * g * h⁻¹) * h) • x.1.1 := by congr 1; group
        _ = h⁻¹ • (euclidNorm3 x.1.1 • ((h * g * h⁻¹) • (Pi.single 2 1 : Fin 3 → ℝ))) := by
              rw [mul_smul, mul_smul, hh', hsmul]
        _ = x.1.1 := by rw [MulAction.mem_stabilizer_iff.mp hstab, ← hh', inv_smul_smul]⟩
  rw [MulAction.mem_stabilizer_iff, hq_iff, he3_iff, Subgroup.mem_map]
  exact ⟨fun hm ↦ ⟨h * g * h⁻¹, hm, by dsimp [MulAut.conj_apply]; group⟩,
    fun ⟨k, hk, heq⟩ ↦ by
      subst heq; rwa [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        show h * (h⁻¹ * k * h) * h⁻¹ = k by group]⟩

end Papers.arxiv_2511_20440

end
