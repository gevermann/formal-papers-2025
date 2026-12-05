module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Pere, "On the compatibility
   conditions of finite deformations", arXiv:2509.10525 (v1), https://arxiv.org/abs/2509.10525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_10525.CurvilinearFrames

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Curvilinear Double-Curl Expansion and the Christoffel–Riemann Curvature Tensor

Derivation of the finite-deformation compatibility integrand in general curvilinear coordinate
systems in three-dimensional Euclidean space, expressing the right double-curl
`r(R) ∘ ∇₀ × ∇₀` and its contraction against an elementary surface vector `dA` in terms of the
Christoffel–Riemann curvature tensor.

## Main declarations

- `deformedPos`, `firstPartialCoeff`, `partialVec3_deformedPos_eq`, `covariantDerivBracket`,
  `doubleCurlBracket`, `doubleCurl_expansion_eq`, `partialMatrix3_doubleCurl_eq`: first and
  second curvilinear partial derivatives of `r = x^i g_i` and the right double-curl expansion.
- `curvilinearSurfaceElement`, `curvilinearSurfaceElement_eq_sum`,
  `cross_contra_dot_curvilinearSurfaceElement`, `christoffelRiemann`,
  `christoffelRiemann_eq_riemannOfJet`, `christoffelRiemann_eq_riemannOfJet_of_symm`,
  `doubleCurlBracket_sub_swap`, `doubleCurl_dot_surfaceElement_eq`,
  `surfaceIntegral_doubleCurl_eq_christoffelRiemann`,
  `surfaceIntegral_partialMatrix3_doubleCurl_eq_christoffelRiemann`,
  `christoffelRiemann_eq_zero_of_flat_frame`, `christoffelRiemann_of_contDiff_frame_eq_zero`,
  `christoffelRiemann_cylindrical_eq_zero`: elementary surface vector expansion,
  Christoffel–Riemann curvature tensor bridged to `TauCeti.Manifold.riemannOfJet`, contraction of
  the double-curl with `dA`, surface-patch integral identity, flatness of smooth Euclidean frames,
  and vanishing curvature of cylindrical coordinates.

## Source correspondence

- `PB_Cikk_en.tex` (`arXiv:2509.10525v1`):
  - Section 3, `\eqref{eq:r_diad_nabla_kereszt_nabla}` (lines 101–115): `deformedPos`,
    `firstPartialCoeff`, `partialVec3_deformedPos_eq`, `doubleCurlBracket`,
    `doubleCurl_expansion_eq`, `partialMatrix3_doubleCurl_eq`.
  - Section 3, `\eqref{eq:dA}` (lines 116–119): `curvilinearSurfaceElement`,
    `curvilinearSurfaceElement_eq_sum`, `cross_contra_dot_curvilinearSurfaceElement`.
  - Section 3, `\eqref{eq:Ch-R-1}` (lines 120–124): `christoffelRiemann`,
    `christoffelRiemann_eq_riemannOfJet`, `doubleCurlBracket_sub_swap`,
    `doubleCurl_dot_surfaceElement_eq`, `surfaceIntegral_doubleCurl_eq_christoffelRiemann`,
    `surfaceIntegral_partialMatrix3_doubleCurl_eq_christoffelRiemann`,
    `christoffelRiemann_eq_zero_of_flat_frame`, `christoffelRiemann_of_contDiff_frame_eq_zero`,
    `christoffelRiemann_cylindrical_eq_zero`.
-/

public section

namespace Papers.arxiv_2509_10525

open scoped Matrix
open MeasureTheory

/-! ### First and Second Derivatives of `r = x^i g_i` and Double-Curl Expansion -/

/-- Position vector `r = ∑ i, x^i g_i` in the deformed configuration expressed in current
curvilinear coordinates `x` and current covariant basis vectors `gCov`. -/
def deformedPos (x : Vec3) (gCov : Fin 3 → Vec3) : Vec3 :=
  ∑ i : Fin 3, x i • gCov i

/-- Defining formula for `deformedPos`. -/
theorem deformedPos_def (x : Vec3) (gCov : Fin 3 → Vec3) :
    deformedPos x gCov = ∑ i : Fin 3, x i • gCov i := by rfl

/-- Component `(∂r/∂X^J)^m = ∑ i, (∂x^i/∂X^J) (δ^m_i + ∑ l, x^l Γ^m_{li})` of the first partial
derivative of `r = x^i g_i` along `g_m`. -/
def firstPartialCoeff (x : Fin 3 → ℝ) (dx : Fin 3 → Fin 3 → ℝ)
    (γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (m J : Fin 3) : ℝ :=
  ∑ i : Fin 3, dx i J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i)

/-- Defining formula for `firstPartialCoeff`. -/
theorem firstPartialCoeff_def (x : Fin 3 → ℝ) (dx : Fin 3 → Fin 3 → ℝ)
    (γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (m J : Fin 3) :
    firstPartialCoeff x dx γ m J =
      ∑ i : Fin 3, dx i J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i) := by rfl

/-- Genuine calculus expansion of `∂(x^i g_i)/∂X^J` along the current covariant basis `g_m`. -/
theorem partialVec3_deformedPos_eq {x : Vec3 → Vec3} {g : Vec3 → DualFrame3} {X : Vec3}
    (hx : DifferentiableAt ℝ x X)
    (hg : ∀ l : Fin 3, DifferentiableAt ℝ (fun y ↦ (g y).cov l) (x X)) (J : Fin 3) :
    partialVec3 (fun Y ↦ deformedPos (x Y) (g (x Y)).cov) J X =
      ∑ m : Fin 3,
        firstPartialCoeff (x X) (fun i A ↦ partialVec3 (fun Y ↦ x Y i) A X)
          (christoffelSecond (g (x X))
            (fun l i ↦ partialVec3 (fun y ↦ (g y).cov l) i (x X))) m J •
          (g (x X)).cov m := by
  have hxi (l : Fin 3) : DifferentiableAt ℝ (fun Y ↦ x Y l) X :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) l).differentiableAt.comp X hx)
  have hgi (l : Fin 3) : DifferentiableAt ℝ (fun Y ↦ (g (x Y)).cov l) X :=
    (hg l).comp X hx
  have hterm_diff (l : Fin 3) : DifferentiableAt ℝ (fun Y ↦ x Y l • (g (x Y)).cov l) X :=
    (hxi l).smul (hgi l)
  simp only [deformedPos_def]
  rw [partialVec3_finset_sum Finset.univ (fun l _ ↦ hterm_diff l) J]
  let dx : Fin 3 → Fin 3 → ℝ := fun i A ↦ partialVec3 (fun Y ↦ x Y i) A X
  let dCov_g : Fin 3 → Fin 3 → Vec3 := fun l i ↦ partialVec3 (fun y ↦ (g y).cov l) i (x X)
  let γ := christoffelSecond (g (x X)) dCov_g
  have hterm (l : Fin 3) :
      partialVec3 (fun Y ↦ x Y l • (g (x Y)).cov l) J X =
        ∑ m : Fin 3, (dx l J * kron3 m l + ∑ i : Fin 3, dx i J * (x X l * γ m l i)) •
          (g (x X)).cov m := by
    rw [partialVec3_smul (hxi l) (hgi l) J, partialVec3_comp (hg l) hx J]
    have h1 : dx l J • (g (x X)).cov l =
        ∑ m : Fin 3, (dx l J * kron3 m l) • (g (x X)).cov m := by
      conv_lhs => rw [(g (x X)).basis_expand ((g (x X)).cov l)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [(g (x X)).cov_dot_contra l m, kron3_symm, smul_smul]
    have h2 : x X l • ∑ i : Fin 3, dx i J • dCov_g l i =
        ∑ m : Fin 3, (∑ i : Fin 3, dx i J * (x X l * γ m l i)) • (g (x X)).cov m := by
      simp_rw [dCov_eq_sum_christoffel (g (x X)) dCov_g l, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      ring
    change dx l J • (g (x X)).cov l + x X l • ∑ i : Fin 3, dx i J • dCov_g l i = _
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_smul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [firstPartialCoeff_def]
  simp only [Fin.sum_univ_three]
  ring

/-- Exact covariant-derivative coefficient of `g_m ⊗ G^J` in `∂_K (∑ N, (∂_N r) ⊗ G^N)` prior to
contracting with `× G^K` (carrying the minus sign from `∂_K G^N = -∑ J, Γ^N_{JK} G^J`). -/
def covariantDerivBracket (x : Fin 3 → ℝ) (dx : Fin 3 → Fin 3 → ℝ)
    (ddx : Fin 3 → Fin 3 → Fin 3 → ℝ) (γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (m J K : Fin 3) : ℝ :=
  (∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i)) +
    (∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
      (γ m i p + γ m p i + (∑ l : Fin 3, x l * dγ m l i p) +
        ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p)) -
    ∑ i : Fin 3, ∑ N : Fin 3, dx i N * (kron3 m i + ∑ l : Fin 3, x l * γ m l i) * Γ N J K

/-- Defining formula for `covariantDerivBracket`. -/
theorem covariantDerivBracket_def (x : Fin 3 → ℝ) (dx : Fin 3 → Fin 3 → ℝ)
    (ddx : Fin 3 → Fin 3 → Fin 3 → ℝ) (γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (m J K : Fin 3) :
    covariantDerivBracket x dx ddx γ dγ Γ m J K =
      (∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i)) +
        (∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
          (γ m i p + γ m p i + (∑ l : Fin 3, x l * dγ m l i p) +
            ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p)) -
        ∑ i : Fin 3, ∑ N : Fin 3,
          dx i N * (kron3 m i + ∑ l : Fin 3, x l * γ m l i) * Γ N J K := by rfl

/-- Coefficient of `g_m ⊗ (G^J × G^K)` in the curvilinear double-curl expansion of
`∂_K ((∂_J (x^i g_i)) ⊗ G^J) × G^K`. -/
def doubleCurlBracket (x : Fin 3 → ℝ) (dx : Fin 3 → Fin 3 → ℝ)
    (ddx : Fin 3 → Fin 3 → Fin 3 → ℝ) (γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (m J K : Fin 3) : ℝ :=
  (∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i)) +
    (∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
      (γ m i p + γ m p i + (∑ l : Fin 3, x l * dγ m l i p) +
        ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p)) +
    ∑ i : Fin 3, ∑ N : Fin 3, dx i N * (kron3 m i + ∑ l : Fin 3, x l * γ m l i) * Γ N K J

/-- Defining formula for `doubleCurlBracket`. -/
theorem doubleCurlBracket_def (x : Fin 3 → ℝ) (dx : Fin 3 → Fin 3 → ℝ)
    (ddx : Fin 3 → Fin 3 → Fin 3 → ℝ) (γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (m J K : Fin 3) :
    doubleCurlBracket x dx ddx γ dγ Γ m J K =
      (∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i)) +
        (∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
          (γ m i p + γ m p i + (∑ l : Fin 3, x l * dγ m l i p) +
            ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p)) +
        ∑ i : Fin 3, ∑ N : Fin 3,
          dx i N * (kron3 m i + ∑ l : Fin 3, x l * γ m l i) * Γ N K J := by rfl

private theorem sum_symm_smul_vecMulVec_cross_eq_zero {S : Fin 3 → Fin 3 → ℝ}
    (hS : ∀ J K : Fin 3, S K J = S J K) (u : Vec3) (v : Fin 3 → Vec3) :
    ∑ J : Fin 3, ∑ K : Fin 3, S K J • Matrix.vecMulVec u (v J ⨯₃ v K) = 0 := by
  ext a b
  rw [Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, cross_apply]
  simp only [Matrix.zero_apply, Fin.sum_univ_three]
  rw [hS 1 0, hS 2 0, hS 2 1]
  fin_cases b <;> dsimp <;> ring

private theorem covariantDeriv_dyad_step (g G : DualFrame3) (x : Fin 3 → ℝ)
    (dx : Fin 3 → Fin 3 → ℝ) (ddx : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (K : Fin 3) :
    (∑ J : Fin 3,
      (Matrix.vecMulVec
        (∑ m : Fin 3,
          ((∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i)) +
            ∑ i : Fin 3, dx i J *
              (∑ p : Fin 3, dx p K * (γ m p i + ∑ l : Fin 3, x l * dγ m l i p))) • g.cov m +
          ∑ n : Fin 3, firstPartialCoeff x dx γ n J •
            ∑ p : Fin 3, dx p K • ∑ m : Fin 3, γ m n p • g.cov m)
        (G.contra J) +
      Matrix.vecMulVec (∑ m : Fin 3, firstPartialCoeff x dx γ m J • g.cov m)
        (-∑ N : Fin 3, Γ J N K • G.contra N))) =
      ∑ m : Fin 3, ∑ J : Fin 3,
        covariantDerivBracket x dx ddx γ dγ Γ m J K •
          Matrix.vecMulVec (g.cov m) (G.contra J) := by
  have hvec (J : Fin 3) :
      (∑ n : Fin 3, firstPartialCoeff x dx γ n J •
        ∑ p : Fin 3, dx p K • ∑ m : Fin 3, γ m n p • g.cov m) =
        ∑ m : Fin 3,
          (∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
            (γ m i p + ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p)) • g.cov m := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hlhs :
        (∑ n : Fin 3, firstPartialCoeff x dx γ n J *
          ∑ p : Fin 3, dx p K * ∑ m : Fin 3, γ m n p * g.cov m a) =
          ∑ m : Fin 3, (∑ n : Fin 3, ∑ p : Fin 3,
            firstPartialCoeff x dx γ n J * dx p K * γ m n p) * g.cov m a := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hlhs]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    have hcoeff :
        (∑ n : Fin 3, ∑ p : Fin 3, firstPartialCoeff x dx γ n J * dx p K * γ m n p) =
          ∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
            ((∑ n : Fin 3, kron3 n i * γ m n p) +
              ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p) := by
      simp only [firstPartialCoeff_def, Fin.sum_univ_three]
      ring
    rw [hcoeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_kron3_mul (fun n ↦ γ m n p) i]
  simp_rw [hvec]
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hsplit :
      (∑ J : Fin 3,
        (((∑ m : Fin 3,
          ((∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i)) +
            ∑ i : Fin 3, dx i J *
              (∑ p : Fin 3, dx p K * (γ m p i + ∑ l : Fin 3, x l * dγ m l i p))) * g.cov m a) +
          ∑ m : Fin 3,
            (∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
              (γ m i p + ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p)) * g.cov m a) *
          G.contra J b +
        (∑ m : Fin 3, firstPartialCoeff x dx γ m J * g.cov m a) *
          (-∑ N : Fin 3, Γ J N K * G.contra N b))) =
      ∑ m : Fin 3, ∑ J : Fin 3,
        (((∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i)) +
          ∑ i : Fin 3, dx i J *
            (∑ p : Fin 3, dx p K * (γ m p i + ∑ l : Fin 3, x l * dγ m l i p)) +
          ∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
            (γ m i p + ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p) -
          ∑ N : Fin 3, firstPartialCoeff x dx γ m N * Γ N J K) *
          (g.cov m a * G.contra J b)) := by
    simp only [Fin.sum_univ_three]
    ring
  rw [hsplit]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  congr 1
  rw [covariantDerivBracket_def]
  have hmid :
      (∑ i : Fin 3, dx i J * ∑ p : Fin 3, dx p K * (γ m p i + ∑ l : Fin 3, x l * dγ m l i p)) +
        (∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
          (γ m i p + ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p)) =
        ∑ i : Fin 3, ∑ p : Fin 3, dx i J * dx p K *
          (γ m i p + γ m p i + (∑ l : Fin 3, x l * dγ m l i p) +
            ∑ l : Fin 3, ∑ n : Fin 3, x l * γ n l i * γ m n p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hlast :
      ∑ N : Fin 3, firstPartialCoeff x dx γ m N * Γ N J K =
        ∑ i : Fin 3, ∑ N : Fin 3,
          dx i N * (kron3 m i + ∑ l : Fin 3, x l * γ m l i) * Γ N J K := by
    simp_rw [firstPartialCoeff_def, Finset.sum_mul]
    exact Finset.sum_comm
  rw [add_assoc, hmid, hlast]

/-- Algebraic second-derivative and right-cross-product expansion: combining the derivative of the
first-partial coefficients, the current basis derivative, and the reciprocal-basis derivative for
a symmetric reference connection `Γ N K J = Γ N J K` yields the `doubleCurlBracket` sum over
`g_m ⊗ (G^J × G^K)`. -/
theorem doubleCurl_expansion_eq (g G : DualFrame3) (x : Fin 3 → ℝ)
    (dx : Fin 3 → Fin 3 → ℝ) (ddx : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hΓ : ∀ N K J : Fin 3, Γ N K J = Γ N J K) :
    (∑ K : Fin 3,
      matrixCrossRight
        (∑ J : Fin 3,
          (Matrix.vecMulVec
            (∑ m : Fin 3,
              ((∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x l * γ m l i)) +
                ∑ i : Fin 3, dx i J *
                  (∑ p : Fin 3, dx p K * (γ m p i + ∑ l : Fin 3, x l * dγ m l i p))) • g.cov m +
              ∑ n : Fin 3, firstPartialCoeff x dx γ n J •
                ∑ p : Fin 3, dx p K • ∑ m : Fin 3, γ m n p • g.cov m)
            (G.contra J) +
          Matrix.vecMulVec (∑ m : Fin 3, firstPartialCoeff x dx γ m J • g.cov m)
            (-∑ N : Fin 3, Γ J N K • G.contra N)))
        (G.contra K)) =
      ∑ m : Fin 3, ∑ J : Fin 3, ∑ K : Fin 3,
        doubleCurlBracket x dx ddx γ dγ Γ m J K •
          Matrix.vecMulVec (g.cov m) (G.contra J ⨯₃ G.contra K) := by
  simp_rw [covariantDeriv_dyad_step g G x dx ddx γ dγ Γ, matrixCrossRight_sum_left,
    matrixCrossRight_smul_left, matrixCrossRight_vecMulVec]
  have hswap :
      (∑ K : Fin 3, ∑ m : Fin 3, ∑ J : Fin 3,
        covariantDerivBracket x dx ddx γ dγ Γ m J K •
          Matrix.vecMulVec (g.cov m) (G.contra J ⨯₃ G.contra K)) =
        ∑ m : Fin 3, ∑ J : Fin 3, ∑ K : Fin 3,
          covariantDerivBracket x dx ddx γ dγ Γ m J K •
            Matrix.vecMulVec (g.cov m) (G.contra J ⨯₃ G.contra K) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdiff :
      (∑ J : Fin 3, ∑ K : Fin 3,
        doubleCurlBracket x dx ddx γ dγ Γ m J K •
          Matrix.vecMulVec (g.cov m) (G.contra J ⨯₃ G.contra K)) -
      (∑ J : Fin 3, ∑ K : Fin 3,
        covariantDerivBracket x dx ddx γ dγ Γ m J K •
          Matrix.vecMulVec (g.cov m) (G.contra J ⨯₃ G.contra K)) =
        ∑ J : Fin 3, ∑ K : Fin 3,
          (∑ i : Fin 3, ∑ N : Fin 3,
            dx i N * (kron3 m i + ∑ l : Fin 3, x l * γ m l i) * (Γ N K J + Γ N J K)) •
            Matrix.vecMulVec (g.cov m) (G.contra J ⨯₃ G.contra K) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← sub_smul]
    congr 1
    simp only [doubleCurlBracket_def, covariantDerivBracket_def, Fin.sum_univ_three]
    ring
  have hzero :
      ∑ J : Fin 3, ∑ K : Fin 3,
        (∑ i : Fin 3, ∑ N : Fin 3,
           dx i N * (kron3 m i + ∑ l : Fin 3, x l * γ m l i) * (Γ N K J + Γ N J K)) •
          Matrix.vecMulVec (g.cov m) (G.contra J ⨯₃ G.contra K) = 0 := by
    refine sum_symm_smul_vecMulVec_cross_eq_zero (fun J K ↦ ?_) (g.cov m) G.contra
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [hΓ N K J, add_comm]
  exact (sub_eq_zero.mp (hdiff.trans hzero)).symm

/-- Genuine calculus double-curl expansion: for `C²` deformed coordinates `x : Vec3 → Vec3`,
`C²` current frame `g : Vec3 → DualFrame3`, and `C¹` reference frame `G : Vec3 → DualFrame3` with
symmetric Christoffel symbols `Γ N K J = Γ N J K`, differentiating `∑ J, (∂_J r) ⊗ G^J` entrywise
with respect to `X^K` and taking the right cross product with `G^K` produces the
`doubleCurlBracket` expansion. -/
theorem partialMatrix3_doubleCurl_eq {x : Vec3 → Vec3} {g G : Vec3 → DualFrame3} {X : Vec3}
    (hx : ContDiff ℝ 2 x)
    (hg_cov : ∀ l : Fin 3, ContDiff ℝ 2 (fun y ↦ (g y).cov l))
    (hg_contra : ∀ m : Fin 3, ContDiff ℝ 1 (fun y ↦ (g y).contra m))
    (hG_cov : ∀ N : Fin 3, DifferentiableAt ℝ (fun Y ↦ (G Y).cov N) X)
    (hG_contra : ∀ J : Fin 3, DifferentiableAt ℝ (fun Y ↦ (G Y).contra J) X)
    (hΓ : ∀ N K J : Fin 3,
      christoffelSecond (G X) (fun A B ↦ partialVec3 (fun Y ↦ (G Y).cov A) B X) N K J =
        christoffelSecond (G X) (fun A B ↦ partialVec3 (fun Y ↦ (G Y).cov A) B X) N J K) :
    let r : Vec3 → Vec3 := fun Y ↦ deformedPos (x Y) (g (x Y)).cov
    let dx : Fin 3 → Fin 3 → ℝ := fun i A ↦ partialVec3 (fun Y ↦ x Y i) A X
    let ddx : Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun i B A ↦ partialVec3 (fun Y ↦ partialVec3 (fun Z ↦ x Z i) A Y) B X
    let γ : Fin 3 → Fin 3 → Fin 3 → ℝ :=
      christoffelSecond (g (x X)) (fun l i ↦ partialVec3 (fun y ↦ (g y).cov l) i (x X))
    let dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun m l i p ↦
        partialVec3
          (fun y ↦ christoffelSecond (g y)
            (fun a b ↦ partialVec3 (fun z ↦ (g z).cov a) b y) m l i)
          p (x X)
    let Γ : Fin 3 → Fin 3 → Fin 3 → ℝ :=
      christoffelSecond (G X) (fun A B ↦ partialVec3 (fun Y ↦ (G Y).cov A) B X)
    (∑ K : Fin 3,
      matrixCrossRight
        (partialMatrix3
          (fun Y ↦ ∑ J : Fin 3, Matrix.vecMulVec (partialVec3 r J Y) ((G Y).contra J))
          K X)
        ((G X).contra K)) =
      ∑ m : Fin 3, ∑ J : Fin 3, ∑ K : Fin 3,
        doubleCurlBracket (x X) dx ddx γ dγ Γ m J K •
          Matrix.vecMulVec ((g (x X)).cov m) ((G X).contra J ⨯₃ (G X).contra K) := by
  intro r dx ddx γ dγ Γ
  have hdx_diff (i A : Fin 3) :
      DifferentiableAt ℝ (fun Y ↦ partialVec3 (fun Z ↦ x Z i) A Y) X := by
    have hxi : ContDiff ℝ 2 (fun Z ↦ x Z i) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hx)
    have hc1 : ContDiff ℝ 1
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single A 1)) ∘ fderiv ℝ (fun Z ↦ x Z i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single A 1)).contDiff.comp
        (hxi.fderiv_right (m := 1) le_rfl)
    exact hc1.differentiable one_ne_zero X
  have hγ_fn_diff (m l i : Fin 3) :
      DifferentiableAt ℝ
        (fun y ↦ christoffelSecond (g y)
           (fun a b ↦ partialVec3 (fun z ↦ (g z).cov a) b y) m l i)
        (x X) := by
    have hdgl : ContDiff ℝ 1
        ((ContinuousLinearMap.apply ℝ Vec3 (Pi.single i 1)) ∘ fderiv ℝ (fun z ↦ (g z).cov l)) :=
      (ContinuousLinearMap.apply ℝ Vec3 (Pi.single i 1)).contDiff.comp
        ((hg_cov l).fderiv_right (m := 1) le_rfl)
    change DifferentiableAt ℝ
      (fun y ↦ ∑ q : Fin 3, partialVec3 (fun z ↦ (g z).cov l) i y q * (g y).contra m q) (x X)
    refine diffAt_finset_sum Finset.univ fun q _ ↦ ?_
    have h1 : DifferentiableAt ℝ (fun y ↦ partialVec3 (fun z ↦ (g z).cov l) i y q) (x X) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) q).differentiableAt.comp
        (x X) (hdgl.differentiable one_ne_zero (x X)))
    have h2 : DifferentiableAt ℝ (fun y ↦ (g y).contra m q) (x X) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) q).differentiableAt.comp
        (x X) ((hg_contra m).differentiable one_ne_zero (x X)))
    exact h1.mul h2
  let γField : Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun y m l i ↦
    christoffelSecond (g y) (fun a b ↦ partialVec3 (fun z ↦ (g z).cov a) b y) m l i
  let CField : Fin 3 → Fin 3 → Vec3 → ℝ := fun m J Y ↦
    firstPartialCoeff (x Y) (fun i A ↦ partialVec3 (fun Z ↦ x Z i) A Y) (γField (x Y)) m J
  have hx1 : Differentiable ℝ x := hx.differentiable (by decide)
  have hg1 (l : Fin 3) : Differentiable ℝ (fun y ↦ (g y).cov l) :=
    (hg_cov l).differentiable (by decide)
  have hdr_eq (J : Fin 3) (Y : Vec3) :
      partialVec3 r J Y = ∑ m : Fin 3, CField m J Y • (g (x Y)).cov m :=
    partialVec3_deformedPos_eq (hx1 Y) (fun l ↦ hg1 l (x Y)) J
  have hC_diff (m J : Fin 3) : DifferentiableAt ℝ (CField m J) X := by
    simp only [CField, firstPartialCoeff_def]
    refine diffAt_finset_sum Finset.univ fun i _ ↦ (hdx_diff i J).mul ?_
    refine (differentiableAt_const _).add (diffAt_finset_sum Finset.univ fun l _ ↦ ?_)
    have hxl : DifferentiableAt ℝ (fun Y ↦ x Y l) X :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) l).differentiableAt.comp
        X (hx1 X))
    exact hxl.mul ((hγ_fn_diff m l i).comp X (hx1 X))
  have hdr_diff (J : Fin 3) : DifferentiableAt ℝ (fun Y ↦ partialVec3 r J Y) X := by
    have hfun : (fun Y ↦ partialVec3 r J Y) =
        fun Y ↦ ∑ m : Fin 3, CField m J Y • (g (x Y)).cov m := funext (hdr_eq J)
    rw [hfun]
    exact diffAt_finset_sum Finset.univ fun m _ ↦
      (hC_diff m J).smul ((hg1 m (x X)).comp X (hx1 X))
  have hC_deriv (m J K : Fin 3) :
      partialVec3 (CField m J) K X =
        (∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x X l * γ m l i)) +
          ∑ i : Fin 3, dx i J *
            (∑ p : Fin 3, dx p K * (γ m p i + ∑ l : Fin 3, x X l * dγ m l i p)) := by
    have hxl (l : Fin 3) : DifferentiableAt ℝ (fun Y ↦ x Y l) X :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) l).differentiableAt.comp
        X (hx1 X))
    have hγc (l i : Fin 3) : DifferentiableAt ℝ (fun Y ↦ γField (x Y) m l i) X :=
      (hγ_fn_diff m l i).comp X (hx1 X)
    have hsum_l (i : Fin 3) :
        DifferentiableAt ℝ (fun Y ↦ ∑ l : Fin 3, x Y l * γField (x Y) m l i) X :=
      diffAt_finset_sum Finset.univ fun l _ ↦ (hxl l).mul (hγc l i)
    have hinner (i : Fin 3) :
        DifferentiableAt ℝ (fun Y ↦ kron3 m i + ∑ l : Fin 3, x Y l * γField (x Y) m l i) X :=
      (differentiableAt_const _).add (hsum_l i)
    have hprod_i (i : Fin 3) :
        DifferentiableAt ℝ
          (fun Y ↦ partialVec3 (fun Z ↦ x Z i) J Y *
            (kron3 m i + ∑ l : Fin 3, x Y l * γField (x Y) m l i)) X :=
      (hdx_diff i J).mul (hinner i)
    change partialVec3
      (fun Y ↦ ∑ i : Fin 3, partialVec3 (fun Z ↦ x Z i) J Y *
        (kron3 m i + ∑ l : Fin 3, x Y l * γField (x Y) m l i)) K X = _
    rw [partialVec3_finset_sum (f := fun i Y ↦ partialVec3 (fun Z ↦ x Z i) J Y *
        (kron3 m i + ∑ l : Fin 3, x Y l * γField (x Y) m l i))
      Finset.univ (fun i _ ↦ hprod_i i) K]
    have hinner_d (i : Fin 3) :
        partialVec3 (fun Y ↦ kron3 m i + ∑ l : Fin 3, x Y l * γField (x Y) m l i) K X =
          ∑ p : Fin 3, dx p K * (γ m p i + ∑ l : Fin 3, x X l * dγ m l i p) := by
      rw [partialVec3_add (differentiableAt_const _) (hsum_l i) K]
      have hc0 : partialVec3 (fun _ : Vec3 ↦ kron3 m i) K X = 0 := by
        simp [partialVec3_def, fderiv_const_apply]
      have hprod_l (l : Fin 3) : DifferentiableAt ℝ (fun Y ↦ x Y l * γField (x Y) m l i) X :=
        (hxl l).mul (hγc l i)
      rw [hc0, zero_add,
        partialVec3_finset_sum Finset.univ (fun l _ ↦ hprod_l l) K]
      have hl_step (l : Fin 3) :
          partialVec3 (fun Y ↦ x Y l * γField (x Y) m l i) K X =
            dx l K * γ m l i + ∑ p : Fin 3, x X l * (dx p K * dγ m l i p) := by
        rw [partialVec3_mul (hxl l) (hγc l i) K, partialVec3_comp (hγ_fn_diff m l i) (hx1 X) K]
        simp only [Finset.mul_sum, smul_eq_mul]
        rfl
      simp_rw [hl_step]
      simp only [Fin.sum_univ_three]
      ring
    simp_rw [partialVec3_mul (hdx_diff _ J) (hinner _) K, hinner_d]
    rw [Finset.sum_add_distrib]
  have hdr_deriv (J K : Fin 3) :
      partialVec3 (fun Y ↦ partialVec3 r J Y) K X =
        (∑ m : Fin 3,
          ((∑ i : Fin 3, ddx i K J * (kron3 m i + ∑ l : Fin 3, x X l * γ m l i)) +
            ∑ i : Fin 3, dx i J *
              (∑ p : Fin 3, dx p K * (γ m p i + ∑ l : Fin 3, x X l * dγ m l i p))) •
            (g (x X)).cov m) +
        ∑ n : Fin 3, firstPartialCoeff (x X) dx γ n J •
          ∑ p : Fin 3, dx p K • ∑ m : Fin 3, γ m n p • (g (x X)).cov m := by
    have hfun : (fun Y ↦ partialVec3 r J Y) =
        fun Y ↦ ∑ n : Fin 3, CField n J Y • (g (x Y)).cov n := funext (hdr_eq J)
    have hg_comp (n : Fin 3) : DifferentiableAt ℝ (fun Y ↦ (g (x Y)).cov n) X :=
      (hg1 n (x X)).comp X (hx1 X)
    have hsmul_n (n : Fin 3) :
        DifferentiableAt ℝ (fun Y ↦ CField n J Y • (g (x Y)).cov n) X :=
      (hC_diff n J).smul (hg_comp n)
    rw [hfun, partialVec3_finset_sum (f := fun n Y ↦ CField n J Y • (g (x Y)).cov n)
      Finset.univ (fun n _ ↦ hsmul_n n) K]
    have hstep (n : Fin 3) :
        partialVec3 (fun Y ↦ CField n J Y • (g (x Y)).cov n) K X =
          partialVec3 (CField n J) K X • (g (x X)).cov n +
            firstPartialCoeff (x X) dx γ n J •
              ∑ p : Fin 3, dx p K • ∑ m : Fin 3, γ m n p • (g (x X)).cov m := by
      rw [partialVec3_smul (hC_diff n J) (hg_comp n) K,
        partialVec3_comp (hg1 n (x X)) (hx1 X) K]
      congr 2
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [dCov_eq_sum_christoffel (g (x X))
        (fun a b ↦ partialVec3 (fun y ↦ (g y).cov a) b (x X)) n p]
    simp_rw [hstep, Finset.sum_add_distrib, hC_deriv]
  have hdyad_deriv (K : Fin 3) :
      partialMatrix3
        (fun Y ↦ ∑ J : Fin 3, Matrix.vecMulVec (partialVec3 r J Y) ((G Y).contra J)) K X =
        ∑ J : Fin 3,
          (Matrix.vecMulVec (partialVec3 (fun Y ↦ partialVec3 r J Y) K X) ((G X).contra J) +
            Matrix.vecMulVec (∑ m : Fin 3, firstPartialCoeff (x X) dx γ m J • (g (x X)).cov m)
              (-∑ N : Fin 3, Γ J N K • (G X).contra N)) := by
    have hentry (J : Fin 3) (a b : Fin 3) :
        DifferentiableAt ℝ
          (fun Y ↦ Matrix.vecMulVec (partialVec3 r J Y) ((G Y).contra J) a b) X := by
      simp only [Matrix.vecMulVec_apply]
      have h1 : DifferentiableAt ℝ (fun Y ↦ partialVec3 r J Y a) X :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).differentiableAt.comp
          X (hdr_diff J))
      have h2 : DifferentiableAt ℝ (fun Y ↦ (G Y).contra J b) X :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).differentiableAt.comp
          X (hG_contra J))
      exact h1.mul h2
    rw [partialMatrix3_finset_sum Finset.univ (fun J _ ↦ hentry J) K]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [partialMatrix3_vecMulVec (hdr_diff J) (hG_contra J) K, hdr_eq J X,
      partialVec3_contra_eq_neg_sum_christoffel hG_cov hG_contra J K]
  simp_rw [hdyad_deriv, hdr_deriv]
  exact doubleCurl_expansion_eq (g (x X)) (G X) (x X) dx ddx γ dγ Γ hΓ

/-! ### Elementary Surface Vector and the Christoffel–Riemann Curvature Tensor -/

/-- Elementary surface area vector `dA = (∑ I, dX₁^I G_I) × (∑ J, dX₂^J G_J)` spanned by two
tangent coordinate increments `dX₁` and `dX₂` in a dual frame `G`. -/
def curvilinearSurfaceElement (G : DualFrame3) (dX₁ dX₂ : Vec3) : Vec3 :=
  (∑ I : Fin 3, dX₁ I • G.cov I) ⨯₃ (∑ J : Fin 3, dX₂ J • G.cov J)

/-- Defining formula for `curvilinearSurfaceElement`. -/
theorem curvilinearSurfaceElement_def (G : DualFrame3) (dX₁ dX₂ : Vec3) :
    curvilinearSurfaceElement G dX₁ dX₂ =
      (∑ I : Fin 3, dX₁ I • G.cov I) ⨯₃ (∑ J : Fin 3, dX₂ J • G.cov J) := by rfl

/-- Bilinear basis expansion `dA = ∑ I, ∑ J, (dX₁^I dX₂^J) (G_I × G_J)` of the elementary
surface vector. -/
theorem curvilinearSurfaceElement_eq_sum (G : DualFrame3) (dX₁ dX₂ : Vec3) :
    curvilinearSurfaceElement G dX₁ dX₂ =
      ∑ I : Fin 3, ∑ J : Fin 3, (dX₁ I * dX₂ J) • (G.cov I ⨯₃ G.cov J) := by
  rw [curvilinearSurfaceElement_def, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [LinearMap.map_smul₂, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [map_smul, smul_smul]

/-- Contraction of `G^J × G^K` against the elementary surface vector `dA`:
`(G^J × G^K) · dA = dX₁^J dX₂^K - dX₁^K dX₂^J`. -/
theorem cross_contra_dot_curvilinearSurfaceElement (G : DualFrame3) (dX₁ dX₂ : Vec3)
    (J K : Fin 3) :
    (G.contra J ⨯₃ G.contra K) ⬝ᵥ curvilinearSurfaceElement G dX₁ dX₂ =
       dX₁ J * dX₂ K - dX₁ K * dX₂ J := by
  rw [curvilinearSurfaceElement_eq_sum, dotProduct_sum]
  simp_rw [dotProduct_sum, dotProduct_smul, G.cross_contra_dot_cross_cov, smul_eq_mul]
  simp only [Fin.sum_univ_three, kron3_def]
  fin_cases J <;> fin_cases K <;> dsimp <;> ring

/-- Components of the Christoffel–Riemann curvature tensor
`R^m_{lpi} = ∂Γ^m_{li}/∂x^p - ∂Γ^m_{lp}/∂x^i + ∑ n, (Γ^n_{li} Γ^m_{np} - Γ^n_{lp} Γ^m_{ni})`. -/
def christoffelRiemann (γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (m l p i : Fin 3) : ℝ :=
  dγ m l i p - dγ m l p i + ∑ n : Fin 3, (γ n l i * γ m n p - γ n l p * γ m n i)

/-- Defining formula for `christoffelRiemann`. -/
theorem christoffelRiemann_def (γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (m l p i : Fin 3) :
    christoffelRiemann γ dγ m l p i =
      dγ m l i p - dγ m l p i + ∑ n : Fin 3, (γ n l i * γ m n p - γ n l p * γ m n i) := by rfl

/-- Skew-symmetry of `christoffelRiemann` in its last two covariant indices `(p, i)`. -/
theorem christoffelRiemann_antisymm (γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (m l p i : Fin 3) :
    christoffelRiemann γ dγ m l i p = -christoffelRiemann γ dγ m l p i := by
  simp only [christoffelRiemann_def, Fin.sum_univ_three]
  ring

@[simp]
theorem christoffelRiemann_self_zero (γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (m l i : Fin 3) :
    christoffelRiemann γ dγ m l i i = 0 := by
  simp [christoffelRiemann_def]

/-- Exact bridge from `christoffelRiemann` to `TauCeti.Manifold.riemannOfJet` on any coordinate
metric jet `(g, dg, ddg)`, identifying `R^m_{lpi}` with `riemannOfJet g dg ddg p i l m`. -/
theorem christoffelRiemann_eq_riemannOfJet (g : Matrix (Fin 3) (Fin 3) ℝ)
    (dg : Fin 3 → Fin 3 → Fin 3 → ℝ) (ddg : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (m l p i : Fin 3) :
    christoffelRiemann
        (fun a b c ↦ TauCeti.Manifold.christoffelOfJet g dg c b a)
        (fun a b c r ↦ TauCeti.Manifold.christoffelDerivOfJet g dg ddg r c b a)
        m l p i =
      TauCeti.Manifold.riemannOfJet g dg ddg p i l m := by
  rw [christoffelRiemann_def, TauCeti.Manifold.riemannOfJet_def]

/-- Symmetric-metric bridge from `christoffelRiemann` to `TauCeti.Manifold.riemannOfJet`: when
`dg` and `ddg` are symmetric in the two metric indices, the lower-index order of
`christoffelOfJet` and `christoffelDerivOfJet` is immaterial. -/
theorem christoffelRiemann_eq_riemannOfJet_of_symm (g : Matrix (Fin 3) (Fin 3) ℝ)
    (dg : Fin 3 → Fin 3 → Fin 3 → ℝ) (ddg : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hdg : ∀ k a b : Fin 3, dg k a b = dg k b a)
    (hddg : ∀ r k a b : Fin 3, ddg r k a b = ddg r k b a)
    (m l p i : Fin 3) :
    christoffelRiemann
        (fun a b c ↦ TauCeti.Manifold.christoffelOfJet g dg b c a)
        (fun a b c r ↦ TauCeti.Manifold.christoffelDerivOfJet g dg ddg r b c a)
        m l p i =
      TauCeti.Manifold.riemannOfJet g dg ddg p i l m := by
  have hchr :
      (fun a b c ↦ TauCeti.Manifold.christoffelOfJet g dg b c a) =
        fun a b c ↦ TauCeti.Manifold.christoffelOfJet g dg c b a := by
    ext a b c
    simp only [TauCeti.Manifold.christoffelOfJet_def]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hdg q b c]
    ring
  have hdchr :
      (fun a b c r ↦ TauCeti.Manifold.christoffelDerivOfJet g dg ddg r b c a) =
        fun a b c r ↦ TauCeti.Manifold.christoffelDerivOfJet g dg ddg r c b a := by
    ext a b c r
    simp only [TauCeti.Manifold.christoffelDerivOfJet_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hddg r q b c]
    have hq (s : Fin 3) :
        TauCeti.Manifold.christoffelOfJet g dg b c s =
          TauCeti.Manifold.christoffelOfJet g dg c b s :=
      congr_fun (congr_fun (congr_fun hchr s) b) c
    simp_rw [hq]
    ring
  rw [hchr, hdchr]
  exact christoffelRiemann_eq_riemannOfJet g dg ddg m l p i

/-- Antisymmetrizing `doubleCurlBracket` in `(J, K)` cancels the symmetric second partials
`ddx i K J = ddx i J K`, the symmetric Christoffel terms `γ m i p + γ m p i` and
`Γ N K J = Γ N J K`, and isolates `∑ l, ∑ i, ∑ p, x^l (∂x^i/∂X^J) (∂x^p/∂X^K) R^m_{lpi}`. -/
theorem doubleCurlBracket_sub_swap (x : Fin 3 → ℝ) (dx : Fin 3 → Fin 3 → ℝ)
    (ddx : Fin 3 → Fin 3 → Fin 3 → ℝ) (γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (m J K : Fin 3) (hddx : ∀ i : Fin 3, ddx i K J = ddx i J K)
    (hΓ : ∀ N : Fin 3, Γ N K J = Γ N J K) :
    doubleCurlBracket x dx ddx γ dγ Γ m J K - doubleCurlBracket x dx ddx γ dγ Γ m K J =
      ∑ l : Fin 3, ∑ i : Fin 3, ∑ p : Fin 3,
        x l * dx i J * dx p K * christoffelRiemann γ dγ m l p i := by
  simp only [doubleCurlBracket_def, christoffelRiemann_def]
  simp_rw [hddx, hΓ]
  simp only [Fin.sum_univ_three]
  ring

/-- Contraction of the curvilinear double-curl tensor against the elementary surface vector `dA`
yields `∑ m, (∑ l, ∑ i, ∑ p, x^l R^m_{lpi} dx₁^i dx₂^p) g_m`, where `dx₁^i = ∑ J, dx^i_J dX₁^J`
and `dx₂^p = ∑ K, dx^p_K dX₂^K`. -/
theorem doubleCurl_dot_surfaceElement_eq (g G : DualFrame3) (x dX₁ dX₂ : Vec3)
    (dx : Fin 3 → Fin 3 → ℝ) (ddx : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hddx : ∀ i K J : Fin 3, ddx i K J = ddx i J K)
    (hΓ : ∀ N K J : Fin 3, Γ N K J = Γ N J K) :
    (∑ m : Fin 3, ∑ J : Fin 3, ∑ K : Fin 3,
      doubleCurlBracket x dx ddx γ dγ Γ m J K •
        Matrix.vecMulVec (g.cov m) (G.contra J ⨯₃ G.contra K)) *ᵥ
      curvilinearSurfaceElement G dX₁ dX₂ =
      ∑ m : Fin 3,
        (∑ l : Fin 3, ∑ i : Fin 3, ∑ p : Fin 3,
          x l * christoffelRiemann γ dγ m l p i *
            (∑ J : Fin 3, dx i J * dX₁ J) * (∑ K : Fin 3, dx p K * dX₂ K)) • g.cov m := by
  simp_rw [Matrix.sum_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real,
    cross_contra_dot_curvilinearSurfaceElement]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hscalar :
      ∑ J : Fin 3, ∑ K : Fin 3,
        doubleCurlBracket x dx ddx γ dγ Γ m J K • (dX₁ J * dX₂ K - dX₁ K * dX₂ J) • g.cov m =
        (∑ J : Fin 3, ∑ K : Fin 3,
          (doubleCurlBracket x dx ddx γ dγ Γ m J K -
            doubleCurlBracket x dx ddx γ dγ Γ m K J) * dX₁ J * dX₂ K) • g.cov m := by
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [Fin.sum_univ_three]
    ring
  rw [hscalar]
  congr 1
  have hswap (J K : Fin 3) :=
    doubleCurlBracket_sub_swap x dx ddx γ dγ Γ m J K (fun i ↦ hddx i K J) (fun N ↦ hΓ N K J)
  simp_rw [hswap]
  simp only [Fin.sum_univ_three]
  ring

/-- Surface-patch integral form of the curvature compatibility equation: integrating the negative
contraction `-((r ∘ ∇₀ × ∇₀) · dA)` over `[u₀, u₁] × [v₀, v₁]` equals the negative surface
integral of `∑ m, (∑ l, ∑ i, ∑ p, x^l R^m_{lpi} d˜x^i dˆx^p) g_m`. -/
theorem surfaceIntegral_doubleCurl_eq_christoffelRiemann
    (g G : Vec3 → DualFrame3) (x : Vec3 → Vec3) (S : ℝ × ℝ → Vec3)
    (dx : Vec3 → Fin 3 → Fin 3 → ℝ) (ddx : Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (γ : Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (dγ : Vec3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dX₁ dX₂ : ℝ × ℝ → Vec3)
    (hddx : ∀ X i K J, ddx X i K J = ddx X i J K)
    (hΓ : ∀ X N K J, Γ X N K J = Γ X N J K)
    (u₀ u₁ v₀ v₁ : ℝ) :
    (-∫ u in u₀..u₁, ∫ v in v₀..v₁,
      (∑ m : Fin 3, ∑ J : Fin 3, ∑ K : Fin 3,
        doubleCurlBracket (x (S (u, v))) (dx (S (u, v))) (ddx (S (u, v)))
          (γ (x (S (u, v)))) (dγ (x (S (u, v)))) (Γ (S (u, v))) m J K •
          Matrix.vecMulVec ((g (x (S (u, v)))).cov m)
            ((G (S (u, v))).contra J ⨯₃ (G (S (u, v))).contra K)) *ᵥ
        curvilinearSurfaceElement (G (S (u, v))) (dX₁ (u, v)) (dX₂ (u, v))) =
      -∫ u in u₀..u₁, ∫ v in v₀..v₁,
        ∑ m : Fin 3,
          (∑ l : Fin 3, ∑ i : Fin 3, ∑ p : Fin 3,
            x (S (u, v)) l *
              christoffelRiemann (γ (x (S (u, v)))) (dγ (x (S (u, v)))) m l p i *
              (∑ J : Fin 3, dx (S (u, v)) i J * dX₁ (u, v) J) *
              (∑ K : Fin 3, dx (S (u, v)) p K * dX₂ (u, v) K)) •
            (g (x (S (u, v)))).cov m := by
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  exact doubleCurl_dot_surfaceElement_eq (g (x (S (u, v)))) (G (S (u, v)))
    (x (S (u, v))) (dX₁ (u, v)) (dX₂ (u, v)) (dx (S (u, v))) (ddx (S (u, v)))
    (γ (x (S (u, v)))) (dγ (x (S (u, v)))) (Γ (S (u, v)))
    (hddx (S (u, v))) (hΓ (S (u, v)))

/-- Flatness of Euclidean curvilinear frames: if `∂_i g_l = ∑ m, γ^m_{li} g_m`, the second
partials satisfy `ddCov l i p = ∑ m, dγ^m_{lip} g_m + ∑ n, γ^n_{li} ∂_p g_n`, and mixed second
partials commute (`ddCov l i p = ddCov l p i`), then `R^m_{lpi} = 0`. -/
theorem christoffelRiemann_eq_zero_of_flat_frame (g : DualFrame3)
    (dCov : Fin 3 → Fin 3 → Vec3) (ddCov : Fin 3 → Fin 3 → Fin 3 → Vec3)
    (γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (dγ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hdCov : ∀ l i : Fin 3, dCov l i = ∑ m : Fin 3, γ m l i • g.cov m)
    (hddCov : ∀ l i p : Fin 3,
      ddCov l i p = (∑ m : Fin 3, dγ m l i p • g.cov m) + ∑ n : Fin 3, γ n l i • dCov n p)
    (hcomm : ∀ l i p : Fin 3, ddCov l i p = ddCov l p i)
    (m l p i : Fin 3) :
    christoffelRiemann γ dγ m l p i = 0 := by
  have heval (a b : Fin 3) :
      ddCov l a b ⬝ᵥ g.contra m = dγ m l a b + ∑ n : Fin 3, γ n l a * γ m n b := by
    rw [hddCov l a b, add_dotProduct, sum_dotProduct, sum_dotProduct]
    have h1 : ∑ k : Fin 3, (dγ k l a b • g.cov k) ⬝ᵥ g.contra m = dγ m l a b := by
      simp_rw [smul_dotProduct, g.cov_dot_contra, smul_eq_mul]
      simpa [mul_comm] using sum_kron3_mul (fun k ↦ dγ k l a b) m
    have h2 : ∑ n : Fin 3, (γ n l a • dCov n b) ⬝ᵥ g.contra m =
        ∑ n : Fin 3, γ n l a * γ m n b := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hdCov n b, Finset.smul_sum, sum_dotProduct]
      simp_rw [smul_smul, smul_dotProduct, g.cov_dot_contra, smul_eq_mul]
      have hk := sum_kron3_mul (fun k ↦ γ n l a * γ k n b) m
      simpa [mul_comm] using hk
    rw [h1, h2]
  have hsub : ddCov l i p ⬝ᵥ g.contra m - ddCov l p i ⬝ᵥ g.contra m = 0 := by
    rw [hcomm l i p, sub_self]
  rw [heval i p, heval p i] at hsub
  rw [christoffelRiemann_def, ← hsub]
  simp only [Fin.sum_univ_three]
  ring

/-- Genuine calculus flatness of `C²` Euclidean curvilinear frames: for any `g : Vec3 → DualFrame3`
with `C²` covariant basis vectors and `C¹` reciprocal basis vectors, the Christoffel–Riemann
curvature tensor built from `partialVec3` derivatives vanishes identically at every `y : Vec3`. -/
theorem christoffelRiemann_of_contDiff_frame_eq_zero {g : Vec3 → DualFrame3}
    (hg_cov : ∀ l : Fin 3, ContDiff ℝ 2 (fun y ↦ (g y).cov l))
    (hg_contra : ∀ m : Fin 3, ContDiff ℝ 1 (fun y ↦ (g y).contra m))
    (y : Vec3) (m l p i : Fin 3) :
    christoffelRiemann
      (christoffelSecond (g y) (fun a b ↦ partialVec3 (fun z ↦ (g z).cov a) b y))
      (fun a b c r ↦
        partialVec3
          (fun z ↦ christoffelSecond (g z)
            (fun u v ↦ partialVec3 (fun w ↦ (g w).cov u) v z) a b c) r y)
      m l p i = 0 := by
  let γField : Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun z a b c ↦
    christoffelSecond (g z) (fun u v ↦ partialVec3 (fun w ↦ (g w).cov u) v z) a b c
  have hg1 (a : Fin 3) : Differentiable ℝ (fun z ↦ (g z).cov a) :=
    (hg_cov a).differentiable (by decide)
  have hγ_diff (a b c : Fin 3) : DifferentiableAt ℝ (fun z ↦ γField z a b c) y := by
    have hdg : ContDiff ℝ 1
        ((ContinuousLinearMap.apply ℝ Vec3 (Pi.single c 1)) ∘ fderiv ℝ (fun w ↦ (g w).cov b)) :=
      (ContinuousLinearMap.apply ℝ Vec3 (Pi.single c 1)).contDiff.comp
        ((hg_cov b).fderiv_right (m := 1) le_rfl)
    change DifferentiableAt ℝ
      (fun z ↦ ∑ q : Fin 3, partialVec3 (fun w ↦ (g w).cov b) c z q * (g z).contra a q) y
    refine diffAt_finset_sum Finset.univ fun q _ ↦ ?_
    have h1 : DifferentiableAt ℝ (fun z ↦ partialVec3 (fun w ↦ (g w).cov b) c z q) y :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) q).differentiableAt.comp
        y (hdg.differentiable one_ne_zero y))
    have h2 : DifferentiableAt ℝ (fun z ↦ (g z).contra a q) y :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) q).differentiableAt.comp
        y ((hg_contra a).differentiable one_ne_zero y))
    exact h1.mul h2
  refine christoffelRiemann_eq_zero_of_flat_frame (g y)
    (fun a b ↦ partialVec3 (fun z ↦ (g z).cov a) b y)
    (fun a b c ↦ partialVec3 (fun z ↦ partialVec3 (fun w ↦ (g w).cov a) b z) c y)
    (γField y) (fun a b c r ↦ partialVec3 (fun z ↦ γField z a b c) r y)
    (fun a b ↦
      dCov_eq_sum_christoffel (g y) (fun a b ↦ partialVec3 (fun z ↦ (g z).cov a) b y) a b)
    (fun a b c ↦ ?_)
    (fun a b c ↦ partialVec3_comm ((hg_cov a).contDiffAt) b c) m l p i
  have hfun : (fun z ↦ partialVec3 (fun w ↦ (g w).cov a) b z) =
      fun z ↦ ∑ k : Fin 3, γField z k a b • (g z).cov k :=
    funext fun z ↦
      dCov_eq_sum_christoffel (g z) (fun a b ↦ partialVec3 (fun w ↦ (g w).cov a) b z) a b
  have hsmul_k (k : Fin 3) :
      DifferentiableAt ℝ (fun z ↦ γField z k a b • (g z).cov k) y :=
    (hγ_diff k a b).smul (hg1 k y)
  rw [hfun, partialVec3_finset_sum Finset.univ (fun k _ ↦ hsmul_k k) c]
  simp_rw [partialVec3_smul (hγ_diff _ a b) (hg1 _ y) c, Finset.sum_add_distrib]

/-- Complete genuine-calculus form of `\eqref{eq:Ch-R-1}` (`PB_Cikk_en.tex:122`): for `C²`
deformed curvilinear coordinates `x`, `C²` current frame `g`, `C¹` reference frame `G` with
symmetric Christoffel symbols, and parametrized surface `S : ℝ × ℝ → Vec3`, the surface integral of
the actual differential double-curl `-((r ∘ ∇₀ × ∇₀) · dA)` equals the surface integral of
`∑ m, (∑ l, ∑ i, ∑ p, x^l R^m_{lpi} d˜x^i dˆx^p) g_m` computed from true `partialVec3`
derivatives. -/
theorem surfaceIntegral_partialMatrix3_doubleCurl_eq_christoffelRiemann
    {x : Vec3 → Vec3} {g G : Vec3 → DualFrame3} (S : ℝ × ℝ → Vec3)
    (hx : ContDiff ℝ 2 x)
    (hg_cov : ∀ l : Fin 3, ContDiff ℝ 2 (fun y ↦ (g y).cov l))
    (hg_contra : ∀ m : Fin 3, ContDiff ℝ 1 (fun y ↦ (g y).contra m))
    (hG_cov : ∀ X N, DifferentiableAt ℝ (fun Y ↦ (G Y).cov N) X)
    (hG_contra : ∀ X J, DifferentiableAt ℝ (fun Y ↦ (G Y).contra J) X)
    (hΓ : ∀ X N K J,
      christoffelSecond (G X) (fun A B ↦ partialVec3 (fun Y ↦ (G Y).cov A) B X) N K J =
        christoffelSecond (G X) (fun A B ↦ partialVec3 (fun Y ↦ (G Y).cov A) B X) N J K)
    (u₀ u₁ v₀ v₁ : ℝ) :
    let r : Vec3 → Vec3 := fun Y ↦ deformedPos (x Y) (g (x Y)).cov
    let dX₁ : ℝ × ℝ → Vec3 := fun p ↦ fderiv ℝ S p (1, 0)
    let dX₂ : ℝ × ℝ → Vec3 := fun p ↦ fderiv ℝ S p (0, 1)
    let γ : Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun y ↦
      christoffelSecond (g y) (fun a b ↦ partialVec3 (fun z ↦ (g z).cov a) b y)
    let dγ : Vec3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun y m l i p ↦
      partialVec3 (fun z ↦ γ z m l i) p y
    (-∫ u in u₀..u₁, ∫ v in v₀..v₁,
      (∑ K : Fin 3,
        matrixCrossRight
          (partialMatrix3
            (fun Y ↦ ∑ J : Fin 3, Matrix.vecMulVec (partialVec3 r J Y) ((G Y).contra J))
            K (S (u, v)))
          ((G (S (u, v))).contra K)) *ᵥ
        curvilinearSurfaceElement (G (S (u, v))) (dX₁ (u, v)) (dX₂ (u, v))) =
      -∫ u in u₀..u₁, ∫ v in v₀..v₁,
        ∑ m : Fin 3,
          (∑ l : Fin 3, ∑ i : Fin 3, ∑ p : Fin 3,
            x (S (u, v)) l *
              christoffelRiemann (γ (x (S (u, v)))) (dγ (x (S (u, v)))) m l p i *
              (∑ J : Fin 3,
                partialVec3 (fun Y ↦ x Y i) J (S (u, v)) * dX₁ (u, v) J) *
              (∑ K : Fin 3,
                partialVec3 (fun Y ↦ x Y p) K (S (u, v)) * dX₂ (u, v) K)) •
            (g (x (S (u, v)))).cov m := by
  intro r dX₁ dX₂ γ dγ
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  let X := S (u, v)
  have hexp := partialMatrix3_doubleCurl_eq (X := X) hx hg_cov hg_contra
    (hG_cov X) (hG_contra X) (hΓ X)
  dsimp only at hexp
  rw [hexp]
  refine doubleCurl_dot_surfaceElement_eq (g (x X)) (G X) (x X) (dX₁ (u, v)) (dX₂ (u, v))
    (fun i A ↦ partialVec3 (fun Y ↦ x Y i) A X)
    (fun i B A ↦ partialVec3 (fun Y ↦ partialVec3 (fun Z ↦ x Z i) A Y) B X)
    (γ (x X)) (dγ (x X))
    (christoffelSecond (G X) (fun A B ↦ partialVec3 (fun Y ↦ (G Y).cov A) B X))
    (fun i K J ↦ ?_) (hΓ X)
  have hxi : ContDiffAt ℝ 2 (fun Z ↦ x Z i) X :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hx).contDiffAt)
  exact partialVec3_comm hxi J K

/-- Despite non-vanishing Christoffel symbols and non-vanishing Christoffel derivatives, the
Christoffel–Riemann curvature tensor of cylindrical coordinates on `ℝ³` vanishes identically for
every radius `r ≠ 0` and all `81` index quadruples `(m, l, p, i)`. -/
theorem christoffelRiemann_cylindrical_eq_zero (r : ℝ) (hr : r ≠ 0) (m l p i : Fin 3) :
    christoffelRiemann (cylindricalChristoffel r) (cylindricalChristoffelDeriv r) m l p i = 0 := by
  rw [christoffelRiemann_def, cylindricalChristoffel_def, cylindricalChristoffelDeriv_def]
  fin_cases m <;> fin_cases l <;> fin_cases p <;> fin_cases i <;>
    simp [Fin.sum_univ_three] <;>
    field_simp [hr] <;>
    ring

end Papers.arxiv_2509_10525
