module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Thomas Elze, "The Dirac Equation, Mass
   and Arithmetic by Permutations of Automaton States", arXiv:2504.06883 (v1),
   https://arxiv.org/abs/2504.06883v1, DOI: https://doi.org/10.3390/e27040395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Continuum Real $1+1$D Dirac Equation and Staggered Discrete Dirac Evolution

This module formalizes Section 2.2 (lines 330--386) of Hans-Thomas Elze, *The Dirac Equation,
Mass and Arithmetic by Permutations of Automaton States* (`arXiv:2504.06883v1`):

1. Pauli consistency between `QuantumInformation.pauliZMat`, `QuantumInformation.pauliYMat`, and
   `TauCeti.pauli`, together with the Kauffman--Noyes real mass matrix `diracMassMatrix`
   satisfying $-i\sigma_y = \mathrm{diracMassMatrix}$.
2. The Kauffman--Noyes real $1+1$D Dirac equation `SatisfiesContinuumDirac`, its complex-Pauli and
   coupled-component forms, the continuum second-order Klein--Gordon wave equation for $C^2$
   solutions, and a non-trivial relativistic plane-wave witness `continuumDiracPlaneWave`.
3. The staggered discrete massive Dirac operator `discreteDiracStep` and trajectory
   `discreteDiracOrbit` over any `CommRing R` on periodic chiral chains of length $S$.
4. Exact second-order discrete Klein--Gordon finite-difference equations for both chiral components
   of `discreteDiracOrbit`, and $T \to 0$ ($T \ne 0$) consistency of `kleinGordonStencil`.
5. Deterministic backward evolution `discreteDiracEquiv` when $1 + \mu^2$ is a unit in $R$,
   specialized over $\mathbb{R}$, over $\mathrm{ZMod}(2S + 1)$ at $\mu = 1$, and over $\mathbb{Z}$
   at $\mu = 1$ (injectivity, exact recovery, and failure of $\{-1, 1\}$ Ising spin closure).

## Main declarations

- `Papers.arxiv_2504_06883.diracMassMatrix`, `Papers.arxiv_2504_06883.partialX`,
  `Papers.arxiv_2504_06883.partialT`
- `Papers.arxiv_2504_06883.SatisfiesContinuumDirac`,
  `Papers.arxiv_2504_06883.satisfiesContinuumDirac_iff_components`,
  `Papers.arxiv_2504_06883.satisfiesContinuumDirac_kleinGordon`,
  `Papers.arxiv_2504_06883.continuumDiracPlaneWave`
- `Papers.arxiv_2504_06883.discreteDiracStep`, `Papers.arxiv_2504_06883.discreteDiracOrbit`,
  `Papers.arxiv_2504_06883.discreteDiracOrbit_kleinGordon_fst`,
  `Papers.arxiv_2504_06883.discreteDiracOrbit_kleinGordon_snd`,
  `Papers.arxiv_2504_06883.tendsto_kleinGordonStencil`
- `Papers.arxiv_2504_06883.discreteDiracEquiv`,
  `Papers.arxiv_2504_06883.discreteDiracRealEquiv`,
  `Papers.arxiv_2504_06883.discreteDiracModEquiv`,
  `Papers.arxiv_2504_06883.discreteDiracStep_int_one_injective`,
  `Papers.arxiv_2504_06883.discreteDiracStep_int_one_not_mem_ising_fst`

## Source correspondence

- `entropy-3548001.tex` (`arXiv:2504.06883v1`, Section 2.2):
  - `\label{KauffmanNoyesI}` (Eq. (7), lines 340--345): `pauliZMat_map_ofReal_eq_pauli`,
    `pauliYMat_eq_pauli`, `diracMassMatrix`, `neg_I_smul_pauliYMat`, `SatisfiesContinuumDirac`,
    `satisfiesContinuumDirac_iff_complexPauli`, `continuumDiracPlaneWave`,
    `exists_nontrivial_continuumDirac`.
  - `\label{Psi1}`, `\label{Psi2}` (Eqs. (8)--(9), lines 348--352):
    `satisfiesContinuumDirac_iff_components`.
  - `\label{Lmoverm}`, `\label{Rmoverm}` (Eqs. (10)--(11), lines 361--371) and `\label{rhsRmoverm}`
    (Eq. (19), lines 476--480): `discreteDiracStep`, `discreteDiracStep_fst_apply`,
    `discreteDiracStep_snd_apply`, `discreteDiracStep_snd_add_one`, `discreteDiracStep_zero`,
    `discreteDiracOrbit`.
  - Second-order wave and finite-difference equations (line 373): `partialT_partialX_comm`,
    `satisfiesContinuumDirac_kleinGordon`, `discreteDiracOrbit_kleinGordon_fst`,
    `discreteDiracOrbit_kleinGordon_snd`, `kleinGordonStencil`, `tendsto_kleinGordonStencil`.
  - Deterministic backward evolution and integer/Ising arithmetic at $\mu = 1$ (lines 373--378):
    `discreteDiracEquiv`, `isUnit_one_add_sq_real`, `discreteDiracRealEquiv`,
    `isUnit_two_zmod_odd`, `discreteDiracModEquiv`, `discreteDiracStep_int_one_recover_fst`,
    `discreteDiracStep_int_one_recover_snd`, `discreteDiracStep_int_one_injective`,
    `discreteDiracStep_int_one_not_mem_ising_fst`, `discreteDiracStep_int_one_not_mem_ising_snd`,
    `exists_ising_not_mem_discreteDiracStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_06883

open Matrix Complex Filter
open scoped Topology

/-! ### Pauli Matrix Bridges and Kauffman--Noyes Real Mass Matrix -/

/-- Consistency between `QuantumInformation.pauliZMat` over $\mathbb{C}$ and
`TauCeti.pauli ![0, 0, 1]`. -/
theorem pauliZMat_map_ofReal_eq_pauli :
    QuantumInformation.pauliZMat.map Complex.ofReal = TauCeti.pauli ![0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Consistency between `QuantumInformation.pauliYMat` and `TauCeti.pauli ![0, 1, 0]`. -/
theorem pauliYMat_eq_pauli :
    QuantumInformation.pauliYMat = TauCeti.pauli ![0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- The real antisymmetric $2 \times 2$ Kauffman--Noyes mass matrix
$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ representing $-i\sigma_y$. -/
def diracMassMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

lemma diracMassMatrix_def : diracMassMatrix = Matrix.of ![![0, -1], ![1, 0]] := by rfl

@[simp, grind =] lemma diracMassMatrix_apply_zero_zero : diracMassMatrix 0 0 = 0 := by rfl
@[simp, grind =] lemma diracMassMatrix_apply_zero_one : diracMassMatrix 0 1 = -1 := by rfl
@[simp, grind =] lemma diracMassMatrix_apply_one_zero : diracMassMatrix 1 0 = 1 := by rfl
@[simp, grind =] lemma diracMassMatrix_apply_one_one : diracMassMatrix 1 1 = 0 := by rfl

/-- Multiplying the complex Pauli matrix $\sigma_y$ by $-i$ yields `diracMassMatrix` over
$\mathbb{C}$. -/
theorem neg_I_smul_pauliYMat :
    -Complex.I • QuantumInformation.pauliYMat = diracMassMatrix.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### Continuum Real $1+1$D Dirac Equation and Second-Order Wave Equation -/

/-- Spatial partial derivative $\partial_x f(x, t)$ of $f : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ with respect to its first coordinate. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ f (x', t)) x

/-- Temporal partial derivative $\partial_t f(x, t)$ of $f : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ with respect to its second coordinate. -/
noncomputable def partialT (f : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t' ↦ f (x, t')) t

lemma partialX_def (f : ℝ × ℝ → ℝ) (x t : ℝ) : partialX f x t = deriv (fun x' ↦ f (x', t)) x := by
  rfl

lemma partialT_def (f : ℝ × ℝ → ℝ) (x t : ℝ) : partialT f x t = deriv (fun t' ↦ f (x, t')) t := by
  rfl

@[simp] lemma partialX_const (c x t : ℝ) : partialX (fun _ ↦ c) x t = 0 := by exact deriv_const x c
@[simp] lemma partialT_const (c x t : ℝ) : partialT (fun _ ↦ c) x t = 0 := by exact deriv_const t c

@[simp] lemma partialX_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX (fun p ↦ c * f p) x t = c * partialX f x t := by exact deriv_const_mul_field c

@[simp] lemma partialT_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT (fun p ↦ c * f p) x t = c * partialT f x t := by exact deriv_const_mul_field c

private lemma partialX_sub {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x t : ℝ) : partialX (fun p ↦ f p - g p) x t = partialX f x t - partialX g x t :=
  deriv_sub ((hf (x, t)).comp x (differentiableAt_id.prodMk (differentiableAt_const t)))
    ((hg (x, t)).comp x (differentiableAt_id.prodMk (differentiableAt_const t)))

private lemma partialT_sub {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x t : ℝ) : partialT (fun p ↦ f p - g p) x t = partialT f x t - partialT g x t :=
  deriv_sub ((hf (x, t)).comp t ((differentiableAt_const x).prodMk differentiableAt_id))
    ((hg (x, t)).comp t ((differentiableAt_const x).prodMk differentiableAt_id))

private lemma partialX_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x t : ℝ) :
    partialX f x t = fderiv ℝ f (x, t) (1, 0) :=
  ((hf (x, t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv

private lemma partialT_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x t : ℝ) :
    partialT f x t = fderiv ℝ f (x, t) (0, 1) :=
  ((hf (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv

private lemma differentiable_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hfun : (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ f :=
    funext fun p ↦ partialX_eq_fderiv hf1 p.1 p.2
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiable.comp hfd

/-- Symmetry of mixed second partial derivatives $\partial_t \partial_x f = \partial_x \partial_t f$
for any $C^2$ scalar field $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
theorem partialT_partialX_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x t : ℝ) :
    partialT (fun p ↦ partialX f p.1 p.2) x t = partialX (fun p ↦ partialT f p.1 p.2) x t := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (x, t) :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) (x, t)
  have htx : HasDerivAt (fun t' ↦ partialX f x t')
      (fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (1, 0)) t := by
    rw [show (fun t' ↦ partialX f x t') =
      fun t' ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ f (x, t')) from
      funext fun t' ↦ partialX_eq_fderiv hf1 x t']
    exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t)
      hfd.hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
  have hxt : HasDerivAt (fun x' ↦ partialT f x' t)
      (fderiv ℝ (fderiv ℝ f) (x, t) (1, 0) (0, 1)) x := by
    rw [show (fun x' ↦ partialT f x' t) =
      fun x' ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ f (x', t)) from
      funext fun x' ↦ partialT_eq_fderiv hf1 x' t]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, t)
      hfd.hasFDerivAt).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)))
  rw [partialT_def, partialX_def, htx.deriv, hxt.deriv]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-- Kauffman--Noyes real $1+1$-dimensional Dirac equation
$\partial_t \Psi = (\sigma_z \partial_x - i\mu\sigma_y)\Psi$ for a differentiable two-component
real spinor field $\Psi : \mathbb{R} \times \mathbb{R} \to (\mathrm{Fin}\,2 \to \mathbb{R})$. -/
def SatisfiesContinuumDirac (μ : ℝ) (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) : Prop :=
  Differentiable ℝ Ψ ∧
    ∀ x t : ℝ,
      (fun i ↦ partialT (fun p ↦ Ψ p i) x t) =
        QuantumInformation.pauliZMat *ᵥ (fun i ↦ partialX (fun p ↦ Ψ p i) x t) +
          μ • (diracMassMatrix *ᵥ Ψ (x, t))

@[simp, grind =]
lemma satisfiesContinuumDirac_iff (μ : ℝ) (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) :
    SatisfiesContinuumDirac μ Ψ ↔
      Differentiable ℝ Ψ ∧
        ∀ x t : ℝ,
          (fun i ↦ partialT (fun p ↦ Ψ p i) x t) =
            QuantumInformation.pauliZMat *ᵥ (fun i ↦ partialX (fun p ↦ Ψ p i) x t) +
              μ • (diracMassMatrix *ᵥ Ψ (x, t)) := by rfl

/-- Complex-Pauli formulation of `SatisfiesContinuumDirac` via
`QuantumInformation.pauliZMat.map Complex.ofReal` and
`-Complex.I • ((μ : ℂ) • QuantumInformation.pauliYMat)`. -/
theorem satisfiesContinuumDirac_iff_complexPauli (μ : ℝ) (Ψ : ℝ × ℝ → (Fin 2 → ℝ)) :
    SatisfiesContinuumDirac μ Ψ ↔
      Differentiable ℝ Ψ ∧
        ∀ x t : ℝ,
          (fun i ↦ (partialT (fun p ↦ Ψ p i) x t : ℂ)) =
            (QuantumInformation.pauliZMat.map Complex.ofReal) *ᵥ
                (fun i ↦ (partialX (fun p ↦ Ψ p i) x t : ℂ)) +
              (-Complex.I • ((μ : ℂ) • QuantumInformation.pauliYMat)) *ᵥ
                (fun i ↦ (Ψ (x, t) i : ℂ)) := by
  rw [satisfiesContinuumDirac_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x t ↦ ?_
  have hY : -Complex.I • ((μ : ℂ) • QuantumInformation.pauliYMat) =
      (μ : ℂ) • diracMassMatrix.map Complex.ofReal := by rw [smul_comm, neg_I_smul_pauliYMat]
  rw [hY, funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← Complex.ofReal_inj]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring_nf

/-- Equivalence between `SatisfiesContinuumDirac μ Ψ` (for differentiable $\Psi$) and the coupled
real component equations $\partial_t \Psi_1 = \partial_x \Psi_1 - \mu \Psi_2$ and
$\partial_t \Psi_2 = -\partial_x \Psi_2 + \mu \Psi_1$. -/
theorem satisfiesContinuumDirac_iff_components (μ : ℝ) {Ψ : ℝ × ℝ → (Fin 2 → ℝ)}
    (hΨ : Differentiable ℝ Ψ) :
    SatisfiesContinuumDirac μ Ψ ↔
      ∀ x t : ℝ,
        partialT (fun p ↦ Ψ p 0) x t = partialX (fun p ↦ Ψ p 0) x t - μ * Ψ (x, t) 1 ∧
        partialT (fun p ↦ Ψ p 1) x t = -partialX (fun p ↦ Ψ p 1) x t + μ * Ψ (x, t) 0 := by
  rw [satisfiesContinuumDirac_iff, and_iff_right hΨ]
  refine forall₂_congr fun x t ↦ ?_
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    QuantumInformation.pauliZMat_apply_zero_zero, QuantumInformation.pauliZMat_apply_zero_one,
    QuantumInformation.pauliZMat_apply_one_zero, QuantumInformation.pauliZMat_apply_one_one,
    diracMassMatrix_apply_zero_zero, diracMassMatrix_apply_zero_one,
    diracMassMatrix_apply_one_zero, diracMassMatrix_apply_one_one, smul_eq_mul]
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨by linarith, by linarith⟩

/-- Every $C^2$ solution $\Psi$ of `SatisfiesContinuumDirac μ` satisfies the continuum second-order
Klein--Gordon wave equation $\partial_t^2 \Psi_i - \partial_x^2 \Psi_i + \mu^2 \Psi_i = 0$ in both
components $i \in \mathrm{Fin}\,2$. -/
theorem satisfiesContinuumDirac_kleinGordon (μ : ℝ) {Ψ : ℝ × ℝ → (Fin 2 → ℝ)}
    (hC2 : ContDiff ℝ 2 Ψ) (hDirac : SatisfiesContinuumDirac μ Ψ) (i : Fin 2) (x t : ℝ) :
    partialT (fun p ↦ partialT (fun q ↦ Ψ q i) p.1 p.2) x t -
      partialX (fun p ↦ partialX (fun q ↦ Ψ q i) p.1 p.2) x t +
      μ ^ 2 * Ψ (x, t) i = 0 := by
  have hcomp := (satisfiesContinuumDirac_iff_components μ hDirac.1).mp hDirac
  have hC2_0 : ContDiff ℝ 2 (fun p ↦ Ψ p 0) := contDiff_pi.mp hC2 0
  have hC2_1 : ContDiff ℝ 2 (fun p ↦ Ψ p 1) := contDiff_pi.mp hC2 1
  have hD_0 : Differentiable ℝ (fun p ↦ Ψ p 0) := hC2_0.differentiable two_ne_zero
  have hD_1 : Differentiable ℝ (fun p ↦ Ψ p 1) := hC2_1.differentiable two_ne_zero
  have hDX_0 := differentiable_partialX hC2_0
  have hDX_1 := differentiable_partialX hC2_1
  revert i; rw [Fin.forall_fin_two]; constructor
  · have heqT : (fun p : ℝ × ℝ ↦ partialT (fun q ↦ Ψ q 0) p.1 p.2) =
        fun p ↦ partialX (fun q ↦ Ψ q 0) p.1 p.2 - μ * Ψ p 1 := funext fun p ↦ (hcomp p.1 p.2).1
    have htt : partialT (fun p ↦ partialT (fun q ↦ Ψ q 0) p.1 p.2) x t =
        partialT (fun p ↦ partialX (fun q ↦ Ψ q 0) p.1 p.2) x t -
          μ * partialT (fun q ↦ Ψ q 1) x t := by
      rw [heqT, partialT_sub hDX_0 (hD_1.const_mul μ), partialT_const_mul]
    have hxt : partialX (fun p ↦ partialT (fun q ↦ Ψ q 0) p.1 p.2) x t =
        partialX (fun p ↦ partialX (fun q ↦ Ψ q 0) p.1 p.2) x t -
          μ * partialX (fun q ↦ Ψ q 1) x t := by
      rw [heqT, partialX_sub hDX_0 (hD_1.const_mul μ), partialX_const_mul]
    rw [htt, partialT_partialX_comm hC2_0 x t, hxt, (hcomp x t).2]; ring
  · have heqT : (fun p : ℝ × ℝ ↦ partialT (fun q ↦ Ψ q 1) p.1 p.2) =
        fun p ↦ μ * Ψ p 0 - partialX (fun q ↦ Ψ q 1) p.1 p.2 :=
      funext fun p ↦ by linarith [(hcomp p.1 p.2).2]
    have htt : partialT (fun p ↦ partialT (fun q ↦ Ψ q 1) p.1 p.2) x t =
        μ * partialT (fun q ↦ Ψ q 0) x t -
          partialT (fun p ↦ partialX (fun q ↦ Ψ q 1) p.1 p.2) x t := by
      rw [heqT, partialT_sub (hD_0.const_mul μ) hDX_1, partialT_const_mul]
    have hxt : partialX (fun p ↦ partialT (fun q ↦ Ψ q 1) p.1 p.2) x t =
        μ * partialX (fun q ↦ Ψ q 0) x t -
          partialX (fun p ↦ partialX (fun q ↦ Ψ q 1) p.1 p.2) x t := by
      rw [heqT, partialX_sub (hD_0.const_mul μ) hDX_1, partialX_const_mul]
    rw [htt, partialT_partialX_comm hC2_1 x t, hxt, (hcomp x t).1]; ring

/-- Dispersive relativistic traveling-wave spinor mode for the real $1+1$D Dirac equation with mass
parameter $\mu$, wavenumber $k$, and relativistic frequency $\omega = \sqrt{k^2 + \mu^2}$. -/
noncomputable def continuumDiracPlaneWave (μ k : ℝ) (p : ℝ × ℝ) : Fin 2 → ℝ :=
  let freq := Real.sqrt (k ^ 2 + μ ^ 2)
  ![(freq + k) * Real.cos (k * p.1 + freq * p.2), μ * Real.sin (k * p.1 + freq * p.2)]

/-- Smoothness ($C^2$) of `continuumDiracPlaneWave μ k` on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_continuumDiracPlaneWave (μ k : ℝ) :
    ContDiff ℝ 2 (continuumDiracPlaneWave μ k) := by
  let freq := Real.sqrt (k ^ 2 + μ ^ 2)
  have hphase : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ k * p.1 + freq * p.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  rw [contDiff_pi, Fin.forall_fin_two]
  exact ⟨by simpa [continuumDiracPlaneWave, freq] using
      contDiff_const.mul (Real.contDiff_cos.comp hphase),
    by simpa [continuumDiracPlaneWave, freq] using
      contDiff_const.mul (Real.contDiff_sin.comp hphase)⟩

/-- For all $\mu, k \in \mathbb{R}$, `continuumDiracPlaneWave μ k` solves
`SatisfiesContinuumDirac μ`. -/
theorem satisfiesContinuumDirac_planeWave (μ k : ℝ) :
    SatisfiesContinuumDirac μ (continuumDiracPlaneWave μ k) := by
  rw [satisfiesContinuumDirac_iff_components μ
    ((contDiff_continuumDiracPlaneWave μ k).differentiable two_ne_zero)]
  intro x t
  let freq := Real.sqrt (k ^ 2 + μ ^ 2)
  have hωsq : freq ^ 2 = k ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hpx : HasDerivAt (fun x' : ℝ ↦ k * x' + freq * t) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const (freq * t)
  have hpt : HasDerivAt (fun t' : ℝ ↦ k * x + freq * t') freq t := by
    simpa using ((hasDerivAt_id t).const_mul freq).const_add (k * x)
  have ht0 : partialT (fun p ↦ continuumDiracPlaneWave μ k p 0) x t =
      (freq + k) * (-Real.sin (k * x + freq * t) * freq) :=
    (((Real.hasDerivAt_cos (k * x + freq * t)).comp t hpt).const_mul (freq + k)).deriv
  have hx0 : partialX (fun p ↦ continuumDiracPlaneWave μ k p 0) x t =
      (freq + k) * (-Real.sin (k * x + freq * t) * k) :=
    (((Real.hasDerivAt_cos (k * x + freq * t)).comp x hpx).const_mul (freq + k)).deriv
  have hv1_fun : (fun p ↦ continuumDiracPlaneWave μ k p 1) =
      fun p ↦ μ * Real.sin (k * p.1 + freq * p.2) := by
    ext p; simp [continuumDiracPlaneWave, freq]
  have ht1 : partialT (fun p ↦ continuumDiracPlaneWave μ k p 1) x t =
      μ * (Real.cos (k * x + freq * t) * freq) := by
    rw [hv1_fun]
    exact (((Real.hasDerivAt_sin (k * x + freq * t)).comp t hpt).const_mul μ).deriv
  have hx1 : partialX (fun p ↦ continuumDiracPlaneWave μ k p 1) x t =
      μ * (Real.cos (k * x + freq * t) * k) := by
    rw [hv1_fun]
    exact (((Real.hasDerivAt_sin (k * x + freq * t)).comp x hpx).const_mul μ).deriv
  have hv0 : continuumDiracPlaneWave μ k (x, t) 0 =
      (freq + k) * Real.cos (k * x + freq * t) := by rfl
  rw [ht0, hx0, ht1, hx1, hv0, congr_fun hv1_fun (x, t)]
  exact ⟨by linear_combination -Real.sin (k * x + freq * t) * hωsq, by ring⟩

/-- Non-vanishing of `continuumDiracPlaneWave μ k` whenever $\mu > 0$. -/
theorem continuumDiracPlaneWave_ne_zero {μ : ℝ} (hμ : 0 < μ) (k : ℝ) :
    continuumDiracPlaneWave μ k ≠ 0 := by
  intro h0
  have hval := congr_fun (congr_fun h0 (0, 0)) 0
  simp only [continuumDiracPlaneWave, mul_zero, add_zero, Real.cos_zero, mul_one,
    Matrix.cons_val_zero, Pi.zero_apply] at hval
  have habs : |k| < Real.sqrt (k ^ 2 + μ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg k) (by linarith [sq_pos_of_pos hμ])
  linarith [neg_le_abs k]

/-- Existence of a non-trivial $C^2$ solution of `SatisfiesContinuumDirac μ` for every $\mu > 0$. -/
theorem exists_nontrivial_continuumDirac {μ : ℝ} (hμ : 0 < μ) :
    ∃ Ψ : ℝ × ℝ → (Fin 2 → ℝ), ContDiff ℝ 2 Ψ ∧ SatisfiesContinuumDirac μ Ψ ∧ Ψ ≠ 0 :=
  ⟨continuumDiracPlaneWave μ 1, contDiff_continuumDiracPlaneWave μ 1,
    satisfiesContinuumDirac_planeWave μ 1, continuumDiracPlaneWave_ne_zero hμ 1⟩

/-! ### Staggered Discrete Massive Dirac Evolution Over a Commutative Ring -/

/-- One-step staggered discrete massive Dirac operator on a periodic $2S$-site chain over a
commutative ring $R$, acting on $(s^L, s^R) \in (\mathrm{ZMod}\,S \to R)^2$ by
$s^L_{n+1}(k) = s^L_n(k + 1) - \mu s^R_n(k)$ and $s^R_{n+1}(k) = s^R_n(k - 1) + \mu s^L_n(k)$. -/
def discreteDiracStep (S : ℕ) {R : Type*} [CommRing R] (μ : R) :
    ((ZMod S → R) × (ZMod S → R)) →ₗ[R] ((ZMod S → R) × (ZMod S → R)) where
  toFun p := (fun k ↦ p.1 (k + 1) - μ * p.2 k, fun k ↦ p.2 (k - 1) + μ * p.1 k)
  map_add' p q := by ext k <;> simp <;> ring
  map_smul' c p := by ext k <;> simp <;> ring

lemma discreteDiracStep_def (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p : (ZMod S → R) × (ZMod S → R)) :
    discreteDiracStep S μ p =
      (fun k ↦ p.1 (k + 1) - μ * p.2 k, fun k ↦ p.2 (k - 1) + μ * p.1 k) := by rfl

/-- Left-mover discrete update $s^L_{n+1}(k) = s^L_n(k + 1) - \mu s^R_n(k)$. -/
@[simp, grind =]
lemma discreteDiracStep_fst_apply (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p : (ZMod S → R) × (ZMod S → R)) (k : ZMod S) :
    (discreteDiracStep S μ p).1 k = p.1 (k + 1) - μ * p.2 k := by rfl

/-- Right-mover discrete update $s^R_{n+1}(k) = s^R_n(k - 1) + \mu s^L_n(k)$. -/
@[simp, grind =]
lemma discreteDiracStep_snd_apply (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p : (ZMod S → R) × (ZMod S → R)) (k : ZMod S) :
    (discreteDiracStep S μ p).2 k = p.2 (k - 1) + μ * p.1 k := by rfl

/-- Shifted right-mover update $(s^R_{n+1})(k + 1) = s^R_n(k) + \mu s^L_n(k + 1)$. -/
theorem discreteDiracStep_snd_add_one (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p : (ZMod S → R) × (ZMod S → R)) (k : ZMod S) :
    (discreteDiracStep S μ p).2 (k + 1) = p.2 k + μ * p.1 (k + 1) := by simp

/-- At $\mu = 0$, `discreteDiracStep` reduces to decoupled massless lattice shifts. -/
theorem discreteDiracStep_zero (S : ℕ) {R : Type*} [CommRing R]
    (p : (ZMod S → R) × (ZMod S → R)) :
    discreteDiracStep S (0 : R) p = (fun k ↦ p.1 (k + 1), fun k ↦ p.2 (k - 1)) := by
  ext k <;> simp

/-- Discrete time trajectory $n \mapsto (s^L_n, s^R_n)$ generated by $n$ iterations of
`discreteDiracStep S μ` from initial chiral state $p_0$. -/
def discreteDiracOrbit (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p₀ : (ZMod S → R) × (ZMod S → R)) (n : ℕ) : (ZMod S → R) × (ZMod S → R) :=
  ((discreteDiracStep S μ)^[n]) p₀

lemma discreteDiracOrbit_def (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p₀ : (ZMod S → R) × (ZMod S → R)) (n : ℕ) :
    discreteDiracOrbit S μ p₀ n = ((discreteDiracStep S μ)^[n]) p₀ := by rfl

@[simp, grind =]
lemma discreteDiracOrbit_zero (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p₀ : (ZMod S → R) × (ZMod S → R)) :
    discreteDiracOrbit S μ p₀ 0 = p₀ := by rfl

@[simp, grind =]
lemma discreteDiracOrbit_succ (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p₀ : (ZMod S → R) × (ZMod S → R)) (n : ℕ) :
    discreteDiracOrbit S μ p₀ (n + 1) =
      discreteDiracStep S μ (discreteDiracOrbit S μ p₀ n) := by
  exact Function.iterate_succ_apply' (discreteDiracStep S μ) n p₀

/-! ### Second-Order Discrete Klein--Gordon Equations and Continuum Stencil Consistency -/

/-- Exact second-order discrete Klein--Gordon finite-difference equation satisfied by the
left-mover component of `discreteDiracOrbit` over any commutative ring $R$. -/
theorem discreteDiracOrbit_kleinGordon_fst (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p₀ : (ZMod S → R) × (ZMod S → R)) (n : ℕ) (k : ZMod S) :
    ((discreteDiracOrbit S μ p₀ (n + 2)).1 k -
        2 * (discreteDiracOrbit S μ p₀ (n + 1)).1 k +
        (discreteDiracOrbit S μ p₀ n).1 k) -
      ((discreteDiracOrbit S μ p₀ (n + 1)).1 (k + 1) -
        2 * (discreteDiracOrbit S μ p₀ (n + 1)).1 k +
        (discreteDiracOrbit S μ p₀ (n + 1)).1 (k - 1)) +
      μ ^ 2 * (discreteDiracOrbit S μ p₀ n).1 k = 0 := by
  rw [show n + 2 = (n + 1) + 1 by rfl]
  simp only [discreteDiracOrbit_succ, discreteDiracStep_fst_apply, discreteDiracStep_snd_apply,
    sub_add_cancel]
  ring

/-- Exact second-order discrete Klein--Gordon finite-difference equation satisfied by the
right-mover component of `discreteDiracOrbit` over any commutative ring $R$. -/
theorem discreteDiracOrbit_kleinGordon_snd (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (p₀ : (ZMod S → R) × (ZMod S → R)) (n : ℕ) (k : ZMod S) :
    ((discreteDiracOrbit S μ p₀ (n + 2)).2 k -
        2 * (discreteDiracOrbit S μ p₀ (n + 1)).2 k +
        (discreteDiracOrbit S μ p₀ n).2 k) -
      ((discreteDiracOrbit S μ p₀ (n + 1)).2 (k + 1) -
        2 * (discreteDiracOrbit S μ p₀ (n + 1)).2 k +
        (discreteDiracOrbit S μ p₀ (n + 1)).2 (k - 1)) +
      μ ^ 2 * (discreteDiracOrbit S μ p₀ n).2 k = 0 := by
  rw [show n + 2 = (n + 1) + 1 by rfl]
  simp only [discreteDiracOrbit_succ, discreteDiracStep_fst_apply, discreteDiracStep_snd_apply,
    add_sub_cancel_right]
  ring

/-- Rescaled second-order Klein--Gordon centered finite-difference stencil with physical mass $m$
and lattice spacing $T$ around $(x, t)$. -/
noncomputable def kleinGordonStencil (m : ℝ) (u : ℝ × ℝ → ℝ) (x t T : ℝ) : ℝ :=
  (u (x, t + T) - 2 * u (x, t) + u (x, t - T)) / T ^ 2 -
    (u (x + T, t) - 2 * u (x, t) + u (x - T, t)) / T ^ 2 +
    m ^ 2 * u (x, t - T)

lemma kleinGordonStencil_def (m : ℝ) (u : ℝ × ℝ → ℝ) (x t T : ℝ) :
    kleinGordonStencil m u x t T =
      (u (x, t + T) - 2 * u (x, t) + u (x, t - T)) / T ^ 2 -
        (u (x + T, t) - 2 * u (x, t) + u (x - T, t)) / T ^ 2 +
        m ^ 2 * u (x, t - T) := by rfl

private lemma tendsto_central_second_diff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ (f (s₀ + T) - 2 * f s₀ + f (s₀ - T)) / T ^ 2)
      (𝓝[≠] 0) (𝓝 (deriv (deriv f) s₀)) := by
  have ho := taylor_isLittleO_univ (f := f) (x₀ := s₀) (n := 2) hf
  have hplus_lim : Tendsto (fun T : ℝ ↦ s₀ + T) (𝓝 0) (𝓝 s₀) := by
    simpa using (show Continuous fun T : ℝ ↦ s₀ + T from
      continuous_const.add continuous_id).tendsto 0
  have hminus_lim : Tendsto (fun T : ℝ ↦ s₀ - T) (𝓝 0) (𝓝 s₀) := by
    simpa using (show Continuous fun T : ℝ ↦ s₀ - T from
      continuous_const.sub continuous_id).tendsto 0
  have ho_plus : (fun T : ℝ ↦ f (s₀ + T) - taylorWithinEval f 2 Set.univ s₀ (s₀ + T)) =o[𝓝 0]
      fun T : ℝ ↦ T ^ 2 :=
    (ho.comp_tendsto hplus_lim).congr' EventuallyEq.rfl
      (Eventually.of_forall fun T ↦ by dsimp only [Function.comp_apply]; ring)
  have ho_minus : (fun T : ℝ ↦ f (s₀ - T) - taylorWithinEval f 2 Set.univ s₀ (s₀ - T)) =o[𝓝 0]
      fun T : ℝ ↦ T ^ 2 :=
    (ho.comp_tendsto hminus_lim).congr' EventuallyEq.rfl
      (Eventually.of_forall fun T ↦ by dsimp only [Function.comp_apply]; ring)
  have ho_sum : (fun T : ℝ ↦ f (s₀ + T) - 2 * f s₀ + f (s₀ - T) -
      deriv (deriv f) s₀ * T ^ 2) =o[𝓝 0] fun T : ℝ ↦ T ^ 2 := by
    refine (ho_plus.add ho_minus).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun T ↦ by simp only [TauCeti.taylorWithinEval_univ_two]; ring
  have hdiv : Tendsto (fun T : ℝ ↦
      (f (s₀ + T) - 2 * f s₀ + f (s₀ - T) - deriv (deriv f) s₀ * T ^ 2) / T ^ 2)
      (𝓝[≠] 0) (𝓝 0) :=
    ho_sum.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have hadd := hdiv.add (tendsto_const_nhds (x := deriv (deriv f) s₀))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hT), sub_add_cancel]

/-- Continuum consistency of the second-order discrete Klein--Gordon stencil: for any $C^2$ real
spacetime field $u$ and physical mass $m$, `kleinGordonStencil m u x t T` converges as $T \to 0$
($T \ne 0$) to $\partial_t^2 u(x, t) - \partial_x^2 u(x, t) + m^2 u(x, t)$. -/
theorem tendsto_kleinGordonStencil (m : ℝ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (x t : ℝ) :
    Tendsto (kleinGordonStencil m u x t) (𝓝[≠] 0)
      (𝓝 (partialT (fun p ↦ partialT u p.1 p.2) x t -
        partialX (fun p ↦ partialX u p.1 p.2) x t +
        m ^ 2 * u (x, t))) := by
  have hut : ContDiff ℝ 2 (fun t' : ℝ ↦ u (x, t')) :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hux : ContDiff ℝ 2 (fun x' : ℝ ↦ u (x', t)) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  have hmass : Tendsto (fun T : ℝ ↦ m ^ 2 * u (x, t - T)) (𝓝[≠] 0) (𝓝 (m ^ 2 * u (x, t))) := by
    simpa using (show Continuous fun T : ℝ ↦ m ^ 2 * u (x, t - T) from
      continuous_const.mul (hu.continuous.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id)))).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  exact ((tendsto_central_second_diff hut t).sub (tendsto_central_second_diff hux x)).add hmass

/-! ### Deterministic Backward Evolution and Modular/Integer Arithmetic at $\mu = 1$ -/

/-- Two-sided linear equivalence for staggered discrete Dirac evolution over a commutative ring $R$
whenever $1 + \mu^2$ is a unit in $R$, giving deterministic backward evolution from
$(s^L_{n+1}, s^R_{n+1})$ to $(s^L_n, s^R_n)$. -/
noncomputable def discreteDiracEquiv (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (hμ : IsUnit (1 + μ ^ 2)) :
    ((ZMod S → R) × (ZMod S → R)) ≃ₗ[R] ((ZMod S → R) × (ZMod S → R)) where
  toLinearMap := discreteDiracStep S μ
  invFun q :=
    (fun k ↦ (↑hμ.unit⁻¹ : R) * (q.1 (k - 1) + μ * q.2 k),
     fun k ↦ (↑hμ.unit⁻¹ : R) * (q.2 (k + 1) - μ * q.1 k))
  left_inv p := by
    have hinv : (↑hμ.unit⁻¹ : R) * (1 + μ ^ 2) = 1 := hμ.val_inv_mul
    ext k
    · dsimp only [discreteDiracStep]; simp only [sub_add_cancel]; linear_combination p.1 k * hinv
    · dsimp only [discreteDiracStep]; simp only [add_sub_cancel_right]
      linear_combination p.2 k * hinv
  right_inv q := by
    have hinv : (↑hμ.unit⁻¹ : R) * (1 + μ ^ 2) = 1 := hμ.val_inv_mul
    ext k
    · dsimp only [discreteDiracStep]; simp only [add_sub_cancel_right]
      linear_combination q.1 k * hinv
    · dsimp only [discreteDiracStep]; simp only [sub_add_cancel]; linear_combination q.2 k * hinv

@[simp, grind =]
lemma discreteDiracEquiv_apply (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (hμ : IsUnit (1 + μ ^ 2)) (p : (ZMod S → R) × (ZMod S → R)) :
    discreteDiracEquiv S μ hμ p = discreteDiracStep S μ p := by rfl

@[simp, grind =]
lemma discreteDiracEquiv_symm_fst_apply (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (hμ : IsUnit (1 + μ ^ 2)) (q : (ZMod S → R) × (ZMod S → R)) (k : ZMod S) :
    ((discreteDiracEquiv S μ hμ).symm q).1 k =
      (↑hμ.unit⁻¹ : R) * (q.1 (k - 1) + μ * q.2 k) := by rfl

@[simp, grind =]
lemma discreteDiracEquiv_symm_snd_apply (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (hμ : IsUnit (1 + μ ^ 2)) (q : (ZMod S → R) × (ZMod S → R)) (k : ZMod S) :
    ((discreteDiracEquiv S μ hμ).symm q).2 k =
      (↑hμ.unit⁻¹ : R) * (q.2 (k + 1) - μ * q.1 k) := by rfl

@[simp]
lemma discreteDiracEquiv_symm_step (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (hμ : IsUnit (1 + μ ^ 2)) (p : (ZMod S → R) × (ZMod S → R)) :
    (discreteDiracEquiv S μ hμ).symm (discreteDiracStep S μ p) = p := by
  rw [← discreteDiracEquiv_apply S μ hμ, LinearEquiv.symm_apply_apply]

/-- Deterministic backward one-step recovery along any `discreteDiracOrbit` when $1 + \mu^2$ is a
unit in $R$. -/
theorem discreteDiracEquiv_symm_orbit_succ (S : ℕ) {R : Type*} [CommRing R] (μ : R)
    (hμ : IsUnit (1 + μ ^ 2)) (p₀ : (ZMod S → R) × (ZMod S → R)) (n : ℕ) :
    (discreteDiracEquiv S μ hμ).symm (discreteDiracOrbit S μ p₀ (n + 1)) =
      discreteDiracOrbit S μ p₀ n := by
  simp

/-- Over $\mathbb{R}$, $1 + \mu^2 > 0$ is invertible for every $\mu \in \mathbb{R}$. -/
theorem isUnit_one_add_sq_real (μ : ℝ) : IsUnit (1 + μ ^ 2) :=
  IsUnit.mk0 (1 + μ ^ 2) (by positivity)

/-- Real-valued staggered discrete Dirac evolution equivalence for arbitrary $\mu \in \mathbb{R}$.
-/
noncomputable def discreteDiracRealEquiv (S : ℕ) (μ : ℝ) :
    ((ZMod S → ℝ) × (ZMod S → ℝ)) ≃ₗ[ℝ] ((ZMod S → ℝ) × (ZMod S → ℝ)) :=
  discreteDiracEquiv S μ (isUnit_one_add_sq_real μ)

@[simp, grind =]
lemma discreteDiracRealEquiv_apply (S : ℕ) (μ : ℝ) (p : (ZMod S → ℝ) × (ZMod S → ℝ)) :
    discreteDiracRealEquiv S μ p = discreteDiracStep S μ p := by rfl

private lemma two_mul_half_zmod_odd (S : ℕ) :
    (1 + (1 : ZMod (2 * S + 1)) ^ 2) * ((S : ZMod (2 * S + 1)) + 1) = 1 := by
  calc
    (1 + (1 : ZMod (2 * S + 1)) ^ 2) * ((S : ZMod (2 * S + 1)) + 1)
      = ((2 * S + 1 : ℕ) : ZMod (2 * S + 1)) + 1 := by push_cast; ring
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

/-- In $\mathrm{ZMod}(2S + 1)$, $1 + 1^2 = 2$ is a unit with inverse $S + 1$. -/
theorem isUnit_two_zmod_odd (S : ℕ) : IsUnit (1 + (1 : ZMod (2 * S + 1)) ^ 2) :=
  IsUnit.of_mul_eq_one ((S : ZMod (2 * S + 1)) + 1) (two_mul_half_zmod_odd S)

private lemma isUnit_two_zmod_odd_inv (S : ℕ) :
    (↑(isUnit_two_zmod_odd S).unit⁻¹ : ZMod (2 * S + 1)) = (S : ZMod (2 * S + 1)) + 1 := by
  linear_combination
    ((S : ZMod (2 * S + 1)) + 1) * (isUnit_two_zmod_odd S).val_inv_mul -
      (↑(isUnit_two_zmod_odd S).unit⁻¹ : ZMod (2 * S + 1)) * two_mul_half_zmod_odd S

/-- Bijective linear equivalence for staggered discrete Dirac evolution at $\mu = 1$ on transverse
modular fibers $\mathrm{ZMod}(2S + 1)$. -/
noncomputable def discreteDiracModEquiv (S : ℕ) :
    ((ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) ≃ₗ[ZMod (2 * S + 1)]
      ((ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :=
  discreteDiracEquiv S 1 (isUnit_two_zmod_odd S)

@[simp, grind =]
lemma discreteDiracModEquiv_apply (S : ℕ)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    discreteDiracModEquiv S p = discreteDiracStep S 1 p := by rfl

/-- Explicit inverse formula for the left-mover component of `discreteDiracModEquiv S`. -/
theorem discreteDiracModEquiv_symm_fst_apply (S : ℕ)
    (q : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (k : ZMod S) :
    ((discreteDiracModEquiv S).symm q).1 k =
      ((S : ZMod (2 * S + 1)) + 1) * (q.1 (k - 1) + q.2 k) := by
  rw [discreteDiracModEquiv, discreteDiracEquiv_symm_fst_apply, isUnit_two_zmod_odd_inv, one_mul]

/-- Explicit inverse formula for the right-mover component of `discreteDiracModEquiv S`. -/
theorem discreteDiracModEquiv_symm_snd_apply (S : ℕ)
    (q : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (k : ZMod S) :
    ((discreteDiracModEquiv S).symm q).2 k =
      ((S : ZMod (2 * S + 1)) + 1) * (q.2 (k + 1) - q.1 k) := by
  rw [discreteDiracModEquiv, discreteDiracEquiv_symm_snd_apply, isUnit_two_zmod_odd_inv, one_mul]

/-- Exact backward recovery of the integer left-mover $s^L_n(k)$ from $(s^L_{n+1}, s^R_{n+1})$ at
$\mu = 1$ via division of the even sum $s^L_{n+1}(k - 1) + s^R_{n+1}(k) = 2 s^L_n(k)$ by $2$. -/
theorem discreteDiracStep_int_one_recover_fst (S : ℕ)
    (p : (ZMod S → ℤ) × (ZMod S → ℤ)) (k : ZMod S) :
    ((discreteDiracStep S (1 : ℤ) p).1 (k - 1) +
        (discreteDiracStep S (1 : ℤ) p).2 k) / 2 = p.1 k := by
  have hsum : (discreteDiracStep S (1 : ℤ) p).1 (k - 1) +
      (discreteDiracStep S (1 : ℤ) p).2 k = 2 * p.1 k := by
    simp only [discreteDiracStep_fst_apply, discreteDiracStep_snd_apply, sub_add_cancel]; ring
  rw [hsum]; omega

/-- Exact backward recovery of the integer right-mover $s^R_n(k)$ from $(s^L_{n+1}, s^R_{n+1})$ at
$\mu = 1$ via division of $s^R_{n+1}(k + 1) - s^L_{n+1}(k) = 2 s^R_n(k)$ by $2$. -/
theorem discreteDiracStep_int_one_recover_snd (S : ℕ)
    (p : (ZMod S → ℤ) × (ZMod S → ℤ)) (k : ZMod S) :
    ((discreteDiracStep S (1 : ℤ) p).2 (k + 1) -
        (discreteDiracStep S (1 : ℤ) p).1 k) / 2 = p.2 k := by
  have hdiff : (discreteDiracStep S (1 : ℤ) p).2 (k + 1) -
      (discreteDiracStep S (1 : ℤ) p).1 k = 2 * p.2 k := by
    simp only [discreteDiracStep_fst_apply, discreteDiracStep_snd_apply, add_sub_cancel_right]; ring
  rw [hdiff]; omega

/-- Deterministic backward uniqueness over $\mathbb{Z}$ at $\mu = 1$:
`discreteDiracStep S (1 : ℤ)` is injective. -/
theorem discreteDiracStep_int_one_injective (S : ℕ) :
    Function.Injective (discreteDiracStep S (1 : ℤ)) := by
  intro p q hpq
  ext k
  · rw [← discreteDiracStep_int_one_recover_fst S p k, hpq,
      discreteDiracStep_int_one_recover_fst S q k]
  · rw [← discreteDiracStep_int_one_recover_snd S p k, hpq,
      discreteDiracStep_int_one_recover_snd S q k]

/-- Non-invariance of two-state Ising values $\{-1, 1\}$ for the left-mover component at $\mu = 1$:
for every $\pm 1$-valued configuration $p$ and site $k$, $(s^L_{n+1})(k) \notin \{-1, 1\}$. -/
theorem discreteDiracStep_int_one_not_mem_ising_fst (S : ℕ)
    {p : (ZMod S → ℤ) × (ZMod S → ℤ)}
    (hp : ∀ k : ZMod S, (p.1 k = 1 ∨ p.1 k = -1) ∧ (p.2 k = 1 ∨ p.2 k = -1)) (k : ZMod S) :
    (discreteDiracStep S (1 : ℤ) p).1 k ∉ ({-1, 1} : Set ℤ) := by
  rcases (hp (k + 1)).1 with h1 | h1 <;> rcases (hp k).2 with h2 | h2 <;>
    simp only [discreteDiracStep_fst_apply, one_mul, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    omega

/-- Non-invariance of two-state Ising values $\{-1, 1\}$ for the right-mover component at $\mu = 1$:
for every $\pm 1$-valued configuration $p$ and site $k$, $(s^R_{n+1})(k) \notin \{-1, 1\}$. -/
theorem discreteDiracStep_int_one_not_mem_ising_snd (S : ℕ)
    {p : (ZMod S → ℤ) × (ZMod S → ℤ)}
    (hp : ∀ k : ZMod S, (p.1 k = 1 ∨ p.1 k = -1) ∧ (p.2 k = 1 ∨ p.2 k = -1)) (k : ZMod S) :
    (discreteDiracStep S (1 : ℤ) p).2 k ∉ ({-1, 1} : Set ℤ) := by
  rcases (hp k).1 with h1 | h1 <;> rcases (hp (k - 1)).2 with h2 | h2 <;>
    simp only [discreteDiracStep_snd_apply, one_mul, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    omega

/-- Concrete witness that two-state Ising values $\{-1, 1\}$ are not preserved by a single step of
`discreteDiracStep S (1 : ℤ)`. -/
theorem exists_ising_not_mem_discreteDiracStep (S : ℕ) :
    ∃ p : (ZMod S → ℤ) × (ZMod S → ℤ),
      (∀ k : ZMod S, (p.1 k = 1 ∨ p.1 k = -1) ∧ (p.2 k = 1 ∨ p.2 k = -1)) ∧
        (discreteDiracStep S (1 : ℤ) p).1 0 ∉ ({-1, 1} : Set ℤ) :=
  ⟨(fun _ ↦ 1, fun _ ↦ 1), fun _ ↦ ⟨Or.inl rfl, Or.inl rfl⟩,
    discreteDiracStep_int_one_not_mem_ising_fst S (fun _ ↦ ⟨Or.inl rfl, Or.inl rfl⟩) 0⟩

end Papers.arxiv_2504_06883
