module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2503_09397.GoursatKernel
public import Papers.arxiv_2503_09397.PovznerWienholtz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Vishik Boundary Triple, Fundamental Matrix Solutions, and Boundary-Control Systems

Vishik boundary-triple operators $(\mathcal{K}; \Gamma_1, \Gamma_2)$, canonical fundamental matrix
solutions $K(x)$ and $K_1(x) = (L^{-1} K)(x)$, the control-space isomorphisms $\lambda$ and
$\Lambda^T$, and the equivalence and energy uniqueness of the abstract and PDE boundary-control
dynamical systems $\alpha^T$ and $\alpha^T_{\mathrm{v}}$ for a positive-definite minimal matrix
Schrödinger operator $L_0$:

* Finite-dimensionality, completeness, and orthogonal projection structure on
  $\mathcal{K} = \ker L_{\max}$, together with the Vishik boundary operators
  $\Gamma_1 = L^{-1} L_0^* - I$ (`Gamma1`) and $\Gamma_2 = P_{\mathcal{K}} L_0^*$ (`Gamma2`),
  their action on Vishik decompositions, joint surjectivity onto $\mathcal{K} \times \mathcal{K}$,
  kernel characterizations of $\mathrm{Dom}\,L$ and $\mathrm{Dom}\,L_0$, and the abstract Green
  identity (`green_identity_vishik_triple`).
* Non-degeneracy $\det K(0) \neq 0$ for every basis of $\mathcal{K}$, the canonical
  matrix-operator solutions $K(x)$ (`KOp`, `KMat`) and $K_1(x) = (L^{-1} K)(x)$ (`K1Op`, `K1Mat`)
  with derivatives `KDerivOp`, `K1DerivOp`, invertibility of $K_1'(0)$ (`K1DerivZeroEquiv`,
  `isUnit_det_K1DerivMat_zero`), and the explicit pointwise representations `Gamma1_rep_eq` and
  `Gamma2_rep_eq`.
* The continuous linear equivalence $\lambda : \mathbb{C}^n \xrightarrow{\sim} \mathcal{K}$
  (`lambdaCLE`), outer Hilbert space $\mathcal{F}^T = L^2((0,T); \mathcal{K})$ (`OuterSpaceL2`),
  and lifted $L^2$ isomorphism $\Lambda^T : \mathcal{F}^T_{\mathrm{v}} \xrightarrow{\sim}
  \mathcal{F}^T$ (`LambdaTCLE`), together with smooth outer controls (`IsSmoothOuterControl`).
* Abstract and concrete dynamical systems $\alpha^T$ (`IsAlphaSolutionOn`) and
  $\alpha^T_{\mathrm{v}}$ (`IsAlphaVSolutionOn`), their exact equivalence under $f = \Lambda^T
  f_{\mathrm{v}}$ (`isAlphaSolutionOn_iff_isAlphaVSolutionOn`), and energy uniqueness on $[0, T]$
  (`isAlphaSolutionOn_unique`, `isAlphaVSolutionOn_unique`).

## Main declarations

* `Papers.arxiv_2503_09397.Gamma1`, `Papers.arxiv_2503_09397.Gamma2`,
  `Papers.arxiv_2503_09397.Gamma1_of_vishik_decomp`,
  `Papers.arxiv_2503_09397.Gamma2_of_vishik_decomp`,
  `Papers.arxiv_2503_09397.Gamma_prod_surjective`,
  `Papers.arxiv_2503_09397.Gamma1_eq_zero_iff`,
  `Papers.arxiv_2503_09397.Gamma1_eq_zero_and_Gamma2_eq_zero_iff`,
  `Papers.arxiv_2503_09397.green_identity_vishik_triple`.
* `Papers.arxiv_2503_09397.KOp`, `Papers.arxiv_2503_09397.KMat`,
  `Papers.arxiv_2503_09397.KDerivOp`, `Papers.arxiv_2503_09397.KDerivMat`,
  `Papers.arxiv_2503_09397.KColBasis`, `Papers.arxiv_2503_09397.K1Op`,
  `Papers.arxiv_2503_09397.K1Mat`, `Papers.arxiv_2503_09397.K1DerivOp`,
  `Papers.arxiv_2503_09397.K1DerivMat`, `Papers.arxiv_2503_09397.K1DerivZeroEquiv`,
  `Papers.arxiv_2503_09397.Gamma1_rep_eq`, `Papers.arxiv_2503_09397.Gamma2_rep_eq`.
* `Papers.arxiv_2503_09397.lambdaCLE`, `Papers.arxiv_2503_09397.OuterSpaceL2`,
  `Papers.arxiv_2503_09397.LambdaTCLE`, `Papers.arxiv_2503_09397.IsSmoothOuterControl`.
* `Papers.arxiv_2503_09397.IsAlphaSolutionOn`, `Papers.arxiv_2503_09397.IsAlphaVSolutionOn`,
  `Papers.arxiv_2503_09397.isAlphaSolutionOn_iff_isAlphaVSolutionOn`,
  `Papers.arxiv_2503_09397.isAlphaSolutionOn_unique`,
  `Papers.arxiv_2503_09397.isAlphaVSolutionOn_unique`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`):
  Sections 1–2, lines 112–218, equations `\eqref{alpha1}`–`\eqref{alpha4}`,
  `\eqref{alpha_v1}`–`\eqref{alpha_v4}`, `\eqref{Lambda}`, and `\eqref{relation btw W}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Interval LinearPMap Topology

variable {n : ℕ} {q : ℝ → Mat n}

/-! ### 1. Vishik Boundary Triple $(\mathcal{K}; \Gamma_1, \Gamma_2)$ -/

private lemma evalBoundary_kerLMax_injective (hq : IsLocallySummablePotential q) :
    Function.Injective
      ((evalBoundary hq).comp (Submodule.inclusion (kerLMax_le_LMaxOp_domain hq))) := by
  intro u₁ u₂ hEq
  let w : kerLMax hq := u₁ - u₂
  let wMax : (LMaxOp hq).domain := ⟨(w : HalfLineL2 n), w.2.1⟩
  have hw_bdry : evalBoundary hq wMax = 0 := by
    change ((evalBoundary hq).comp (Submodule.inclusion (kerLMax_le_LMaxOp_domain hq)))
      (u₁ - u₂) = 0
    rw [map_sub, hEq, sub_self]
  have hw0 : maxRep wMax 0 = 0 := congrArg Prod.fst hw_bdry
  have hw'0 : maxRepDeriv wMax 0 = 0 := congrArg Prod.snd hw_bdry
  have hw_LMax : LMaxOp hq wMax = 0 := w.2.2
  have hrep_zero : ∀ x ≥ 0, maxRep wMax x = 0 := fun x hx ↦ by
    have hb : (0 : ℝ) ≤ x + 1 := by linarith
    have hsol0 := isCarathODESolHalfLine_maxRep wMax (x + 1) hb
    rw [hw_LMax] at hsol0
    have hsol : IsCarathODESolOn q 0 0 (x + 1) (maxRep wMax) (maxRepDeriv wMax) :=
      isCarathODESolOn_congr_ae_f le_rfl hsol0
        (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ))))
    exact (isCarathODESolOn_unique hq le_rfl integrableOn_zero ⟨le_rfl, hb⟩ hsol
      (isCarathODESolOn_zero hb) hw0 hw'0 x ⟨hx, by linarith⟩).1
  have hw_eq : (w : HalfLineL2 n) = 0 := by
    apply Lp.ext
    refine (ae_eq_maxRep wMax).trans ?_
    refine (?_ : maxRep wMax =ᵐ[volume.restrict (Ioi (0 : ℝ))] (0 : ℝ → Vec n)).trans
      (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hrep_zero x (le_of_lt hx)
  exact sub_eq_zero.mp (Subtype.ext hw_eq)

/-- The maximal kernel $\mathcal{K} = \ker L_{\max}$ is finite-dimensional over $\mathbb{C}$ for
every locally summable potential. -/
instance instFiniteDimensionalKerLMax (hq : IsLocallySummablePotential q) :
    FiniteDimensional ℂ (kerLMax hq) :=
  FiniteDimensional.of_injective _ (evalBoundary_kerLMax_injective hq)

/-- Being finite-dimensional over $\mathbb{C}$, the kernel $\mathcal{K} = \ker L_{\max}$ is a
complete complex Hilbert space. -/
instance instCompleteSpaceKerLMax (hq : IsLocallySummablePotential q) :
    CompleteSpace (kerLMax hq) :=
  FiniteDimensional.completeSpace ℂ (kerLMax hq)

/-- Explicit theorem form of completeness of $\mathcal{K} = \ker L_{\max}$. -/
theorem completeSpace_kerLMax (hq : IsLocallySummablePotential q) :
    CompleteSpace (kerLMax hq) :=
  inferInstance

/-- Orthogonal projection structure on $\mathcal{K} = \ker L_{\max}$ inside
$\mathcal{H} = L^2((0,\infty); \mathbb{C}^n)$. -/
instance instHasOrthogonalProjectionKerLMax (hq : IsLocallySummablePotential q) :
    (kerLMax hq).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (kerLMax hq)

/-- Explicit theorem form of `HasOrthogonalProjection` for $\mathcal{K} = \ker L_{\max}$. -/
theorem hasOrthogonalProjection_kerLMax (hq : IsLocallySummablePotential q) :
    (kerLMax hq).HasOrthogonalProjection :=
  inferInstance

/-- Elements in the range of $L_0$ are orthogonal to $\mathcal{K} = \ker L_{\max}$. -/
theorem inner_L0Op_kerLMax_eq_zero (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (u₀ : (L0Op hq).domain) (k : kerLMax hq) :
    ⟪L0Op hq u₀, (k : HalfLineL2 n)⟫_ℂ = 0 := by
  have hk : (k : HalfLineL2 n) ∈ (LinearMap.range (L0Op hq).toFun)ᗮ := by
    rw [range_L0Op_orthogonal_eq_kerLMax hq hherm]
    exact k.2
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp hk (L0Op hq u₀) ⟨u₀, rfl⟩)

theorem inner_kerLMax_L0Op_eq_zero (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (k : kerLMax hq) (u₀ : (L0Op hq).domain) :
    ⟪(k : HalfLineL2 n), L0Op hq u₀⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp (inner_L0Op_kerLMax_eq_zero hq hherm u₀ k)

/-- Symmetry of the bounded Friedrichs inverse $L^{-1}$ with respect to the complex inner product
on $\mathcal{H}$. -/
theorem inner_friedrichsInv_left (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (x y : HalfLineL2 n) :
    ⟪friedrichsInv hq hherm hpos x, y⟫_ℂ = ⟪x, friedrichsInv hq hherm hpos y⟫_ℂ := by
  have hsym := (LFriedrichs_isSelfAdjoint hq hherm hpos).isFormalAdjoint
    ⟨_, friedrichsInv_mem_domain hq hherm hpos x⟩
    ⟨_, friedrichsInv_mem_domain hq hherm hpos y⟩
  rw [LFriedrichs_friedrichsInv, LFriedrichs_friedrichsInv] at hsym
  exact hsym.symm

/-- For every $y \in \mathrm{Dom}\,L_{\max}$, the vector $L^{-1} L_{\max} y - y$ lies in
$\mathcal{K} = \ker L_{\max}$. -/
theorem friedrichsInv_LMaxOp_sub_mem_kerLMax (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (y : (LMaxOp hq).domain) :
    friedrichsInv hq hherm hpos (LMaxOp hq y) - (y : HalfLineL2 n) ∈ kerLMax hq := by
  let v := friedrichsInv hq hherm hpos (LMaxOp hq y)
  have hv_F : v ∈ (LFriedrichs hq hherm hpos).domain :=
    friedrichsInv_mem_domain hq hherm hpos (LMaxOp hq y)
  have hv_M : v ∈ (LMaxOp hq).domain := (LFriedrichs_le_LMaxOp hq hherm hpos).1 hv_F
  refine ⟨(LMaxOp hq).domain.sub_mem hv_M y.2, ?_⟩
  have hvL : LMaxOp hq ⟨v, hv_M⟩ = LMaxOp hq y := by
    rw [← (LFriedrichs_le_LMaxOp hq hherm hpos).2 (x := ⟨v, hv_F⟩) (y := ⟨v, hv_M⟩) rfl,
      LFriedrichs_friedrichsInv]
  change LMaxOp hq (⟨v, hv_M⟩ - y) = 0
  rw [LinearPMap.map_sub, hvL, sub_self]

/-- First Vishik boundary operator $\Gamma_1 = L^{-1} L_0^* - I : \mathrm{Dom}\,L_{\max} \to
\mathcal{K}$. -/
def Gamma1 (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : (LMaxOp hq).domain →ₗ[ℂ] kerLMax hq where
  toFun y := ⟨friedrichsInv hq hherm hpos (LMaxOp hq y) - (y : HalfLineL2 n),
    friedrichsInv_LMaxOp_sub_mem_kerLMax hq hherm hpos y⟩
  map_add' u v := Subtype.ext <| by
    simp only [Submodule.coe_add, LinearPMap.map_add, map_add]
    abel
  map_smul' c u := Subtype.ext <| by
    simp only [RingHom.id_apply, SetLike.val_smul, LinearPMap.map_smul, map_smul, smul_sub]

theorem Gamma1_def (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    (Gamma1 hq hherm hpos : (LMaxOp hq).domain → kerLMax hq) =
      fun y ↦ ⟨friedrichsInv hq hherm hpos (LMaxOp hq y) - (y : HalfLineL2 n),
        friedrichsInv_LMaxOp_sub_mem_kerLMax hq hherm hpos y⟩ := by rfl

@[simp, grind =]
theorem coe_Gamma1_apply (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (y : (LMaxOp hq).domain) :
    (Gamma1 hq hherm hpos y : HalfLineL2 n) =
      friedrichsInv hq hherm hpos (LMaxOp hq y) - (y : HalfLineL2 n) := by rfl

/-- Second Vishik boundary operator $\Gamma_2 = P_{\mathcal{K}} L_0^* : \mathrm{Dom}\,L_{\max} \to
\mathcal{K}$. -/
def Gamma2 (hq : IsLocallySummablePotential q) : (LMaxOp hq).domain →ₗ[ℂ] kerLMax hq :=
  (kerLMax hq).orthogonalProjectionOnto.toLinearMap.comp (LMaxOp hq).toFun

theorem Gamma2_def (hq : IsLocallySummablePotential q) :
    Gamma2 hq = (kerLMax hq).orthogonalProjectionOnto.toLinearMap.comp (LMaxOp hq).toFun := by
  rfl

@[simp, grind =]
theorem Gamma2_apply (hq : IsLocallySummablePotential q) (y : (LMaxOp hq).domain) :
    Gamma2 hq y = (kerLMax hq).orthogonalProjectionOnto (LMaxOp hq y) := by rfl

theorem coe_Gamma2_apply (hq : IsLocallySummablePotential q) (y : (LMaxOp hq).domain) :
    (Gamma2 hq y : HalfLineL2 n) = (kerLMax hq).starProjection (LMaxOp hq y) := by rfl

/-- Action of $\Gamma_1$ on a Vishik decomposition $y = u_0 + L^{-1} g + h$: $\Gamma_1 y = -h$. -/
theorem Gamma1_of_vishik_decomp (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (y : (LMaxOp hq).domain) (u₀ : (L0Op hq).domain) (g h : kerLMax hq)
    (heq : (y : HalfLineL2 n) = (u₀ : HalfLineL2 n) +
      friedrichsInv hq hherm hpos (g : HalfLineL2 n) + (h : HalfLineL2 n)) :
    Gamma1 hq hherm hpos y = -h := by
  apply Subtype.ext
  rw [coe_Gamma1_apply, LMaxOp_apply_of_vishik_decomp hq hherm hpos y u₀ g h heq, map_add]
  have hu₀_F : (u₀ : HalfLineL2 n) ∈ (LFriedrichs hq hherm hpos).domain :=
    (L0Op_le_LFriedrichs hq hherm hpos).1 u₀.2
  have hLF_u₀ : LFriedrichs hq hherm hpos ⟨(u₀ : HalfLineL2 n), hu₀_F⟩ = L0Op hq u₀ :=
    ((L0Op_le_LFriedrichs hq hherm hpos).2 (x := u₀) (y := ⟨_, hu₀_F⟩) rfl).symm
  rw [← hLF_u₀, friedrichsInv_LFriedrichs, heq, Submodule.coe_neg]
  abel

/-- Action of $\Gamma_2$ on a Vishik decomposition $y = u_0 + L^{-1} g + h$: $\Gamma_2 y = g$. -/
theorem Gamma2_of_vishik_decomp (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (y : (LMaxOp hq).domain) (u₀ : (L0Op hq).domain) (g h : kerLMax hq)
    (heq : (y : HalfLineL2 n) = (u₀ : HalfLineL2 n) +
      friedrichsInv hq hherm hpos (g : HalfLineL2 n) + (h : HalfLineL2 n)) :
    Gamma2 hq y = g := by
  apply Subtype.ext
  rw [coe_Gamma2_apply, LMaxOp_apply_of_vishik_decomp hq hherm hpos y u₀ g h heq]
  have horth : L0Op hq u₀ ∈ (kerLMax hq)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro k hk
    exact inner_L0Op_kerLMax_eq_zero hq hherm u₀ ⟨k, hk⟩
  exact Submodule.eq_starProjection_of_mem_orthogonal' g.2 horth (add_comm _ _)

/-- Joint surjectivity of the Vishik boundary map $y \mapsto (\Gamma_1 y, \Gamma_2 y)$ onto
$\mathcal{K} \times \mathcal{K}$. -/
theorem Gamma_prod_surjective (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    Function.Surjective
      (fun y : (LMaxOp hq).domain ↦ (Gamma1 hq hherm hpos y, Gamma2 hq y)) := by
  rintro ⟨k₁, k₂⟩
  have hinv_M : friedrichsInv hq hherm hpos (k₂ : HalfLineL2 n) ∈ (LMaxOp hq).domain :=
    (LFriedrichs_le_LMaxOp hq hherm hpos).1 (friedrichsInv_mem_domain hq hherm hpos _)
  let y : (LMaxOp hq).domain :=
    ⟨friedrichsInv hq hherm hpos (k₂ : HalfLineL2 n) + ((-k₁ : kerLMax hq) : HalfLineL2 n),
      (LMaxOp hq).domain.add_mem hinv_M (-k₁).2.1⟩
  have heq : (y : HalfLineL2 n) = ((0 : (L0Op hq).domain) : HalfLineL2 n) +
      friedrichsInv hq hherm hpos (k₂ : HalfLineL2 n) + ((-k₁ : kerLMax hq) : HalfLineL2 n) := by
    simp [y]
  refine ⟨y, Prod.ext ?_ ?_⟩
  · dsimp only
    rw [Gamma1_of_vishik_decomp hq hherm hpos y 0 k₂ (-k₁) heq, neg_neg]
  · exact Gamma2_of_vishik_decomp hq hherm hpos y 0 k₂ (-k₁) heq

/-- Kernel characterization of $\Gamma_1$: $\ker \Gamma_1 = \mathrm{Dom}\,L$. -/
theorem Gamma1_eq_zero_iff (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (y : (LMaxOp hq).domain) :
    Gamma1 hq hherm hpos y = 0 ↔ (y : HalfLineL2 n) ∈ (LFriedrichs hq hherm hpos).domain := by
  constructor
  · intro h0
    have hsub : friedrichsInv hq hherm hpos (LMaxOp hq y) - (y : HalfLineL2 n) = 0 := by
      simpa using congrArg (fun k : kerLMax hq ↦ (k : HalfLineL2 n)) h0
    rw [← sub_eq_zero.mp hsub]
    exact friedrichsInv_mem_domain hq hherm hpos (LMaxOp hq y)
  · intro hy
    apply Subtype.ext
    rw [coe_Gamma1_apply, Submodule.coe_zero,
      ← (LFriedrichs_le_LMaxOp hq hherm hpos).2 (x := ⟨_, hy⟩) (y := y) rfl,
      friedrichsInv_LFriedrichs, sub_self]

theorem friedrichsInv_LMaxOp_eq_of_Gamma1_eq_zero (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {y : (LMaxOp hq).domain} (hy : Gamma1 hq hherm hpos y = 0) :
    friedrichsInv hq hherm hpos (LMaxOp hq y) = (y : HalfLineL2 n) :=
  sub_eq_zero.mp (by simpa using congrArg (fun k : kerLMax hq ↦ (k : HalfLineL2 n)) hy)

/-- Joint kernel characterization of $(\Gamma_1, \Gamma_2)$:
$\ker \Gamma_1 \cap \ker \Gamma_2 = \mathrm{Dom}\,L_0$. -/
theorem Gamma1_eq_zero_and_Gamma2_eq_zero_iff (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (y : (LMaxOp hq).domain) :
    Gamma1 hq hherm hpos y = 0 ∧ Gamma2 hq y = 0 ↔
      (y : HalfLineL2 n) ∈ (L0Op hq).domain := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨u₀, g, h⟩, heq, _⟩ := existsUnique_vishik_decomp hq hherm hpos y
    have hh : h = 0 := neg_eq_zero.mp
      ((Gamma1_of_vishik_decomp hq hherm hpos y u₀ g h heq).symm.trans h1)
    have hg : g = 0 := (Gamma2_of_vishik_decomp hq hherm hpos y u₀ g h heq).symm.trans h2
    rw [heq, hg, hh, Submodule.coe_zero, map_zero, add_zero, add_zero]
    exact u₀.2
  · intro hy0
    have heq : (y : HalfLineL2 n) = (⟨(y : HalfLineL2 n), hy0⟩ : (L0Op hq).domain) +
        friedrichsInv hq hherm hpos ((0 : kerLMax hq) : HalfLineL2 n) +
        ((0 : kerLMax hq) : HalfLineL2 n) := by
      simp
    exact ⟨by simpa using Gamma1_of_vishik_decomp hq hherm hpos y ⟨y.1, hy0⟩ 0 0 heq,
      Gamma2_of_vishik_decomp hq hherm hpos y ⟨y.1, hy0⟩ 0 0 heq⟩

/-- **Abstract Green identity** for the Vishik boundary triple
$(\mathcal{K}; \Gamma_1, \Gamma_2)$:
$\langle L_0^* u, v \rangle - \langle u, L_0^* v \rangle =
\langle \Gamma_1 u, \Gamma_2 v \rangle - \langle \Gamma_2 u, \Gamma_1 v \rangle$. -/
theorem green_identity_vishik_triple (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (u v : (LMaxOp hq).domain) :
    ⟪LMaxOp hq u, (v : HalfLineL2 n)⟫_ℂ - ⟪(u : HalfLineL2 n), LMaxOp hq v⟫_ℂ =
      ⟪(Gamma1 hq hherm hpos u : HalfLineL2 n), (Gamma2 hq v : HalfLineL2 n)⟫_ℂ -
        ⟪(Gamma2 hq u : HalfLineL2 n), (Gamma1 hq hherm hpos v : HalfLineL2 n)⟫_ℂ := by
  let R := friedrichsInv hq hherm hpos
  have hu_decomp : (u : HalfLineL2 n) =
      R (LMaxOp hq u) - (Gamma1 hq hherm hpos u : HalfLineL2 n) := by
    rw [coe_Gamma1_apply]; abel
  have hv_decomp : (v : HalfLineL2 n) =
      R (LMaxOp hq v) - (Gamma1 hq hherm hpos v : HalfLineL2 n) := by
    rw [coe_Gamma1_apply]; abel
  have hsym : ⟪LMaxOp hq u, R (LMaxOp hq v)⟫_ℂ = ⟪R (LMaxOp hq u), LMaxOp hq v⟫_ℂ :=
    (inner_friedrichsInv_left hq hherm hpos (LMaxOp hq u) (LMaxOp hq v)).symm
  have horth_u : ⟪LMaxOp hq u - (Gamma2 hq u : HalfLineL2 n),
      (Gamma1 hq hherm hpos v : HalfLineL2 n)⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero (LMaxOp hq u) _ (Gamma1 hq hherm hpos v).2
  have horth_v : ⟪(Gamma1 hq hherm hpos u : HalfLineL2 n),
      LMaxOp hq v - (Gamma2 hq v : HalfLineL2 n)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp <|
      Submodule.starProjection_inner_eq_zero (LMaxOp hq v) _ (Gamma1 hq hherm hpos u).2
  have hproj_u : ⟪LMaxOp hq u, (Gamma1 hq hherm hpos v : HalfLineL2 n)⟫_ℂ =
      ⟪(Gamma2 hq u : HalfLineL2 n), (Gamma1 hq hherm hpos v : HalfLineL2 n)⟫_ℂ :=
    sub_eq_zero.mp (by rw [← inner_sub_left]; exact horth_u)
  have hproj_v : ⟪(Gamma1 hq hherm hpos u : HalfLineL2 n), LMaxOp hq v⟫_ℂ =
      ⟪(Gamma1 hq hherm hpos u : HalfLineL2 n), (Gamma2 hq v : HalfLineL2 n)⟫_ℂ :=
    sub_eq_zero.mp (by rw [← inner_sub_right]; exact horth_v)
  rw [hu_decomp, hv_decomp, inner_sub_right, inner_sub_left, hsym, hproj_u, hproj_v]
  ring

/-! ### 2. Fundamental Matrix Solutions $K(x)$, $K_1(x)$ and Explicit Boundary Formulas -/

/-- For every $\mathbb{C}$-basis $b$ of $\mathcal{K} = \ker L_{\max}$, the boundary-value matrix
$(b_j(0)_i)_{i,j}$ has unit determinant. -/
theorem isUnit_det_evalZeroKer_basis (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (b : Module.Basis (Fin n) ℂ (kerLMax hq)) :
    IsUnit (Matrix.of (fun i j : Fin n ↦ evalZeroKer hq (b j) i)).det := by
  let stdB := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  have hEq : Matrix.of (fun i j : Fin n ↦ evalZeroKer hq (b j) i) =
      LinearMap.toMatrix b stdB (kerLMaxEquiv hq hherm hpos) := by
    ext i j
    rw [Matrix.of_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    rfl
  rw [hEq]
  exact LinearEquiv.isUnit_det (kerLMaxEquiv hq hherm hpos) b stdB

/-- Non-vanishing determinant $\det K(0) \neq 0$ for the boundary values of any basis of
$\mathcal{K}$. -/
theorem det_evalZeroKer_basis_ne_zero (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (b : Module.Basis (Fin n) ℂ (kerLMax hq)) :
    (Matrix.of (fun i j : Fin n ↦ evalZeroKer hq (b j) i)).det ≠ 0 :=
  (isUnit_det_evalZeroKer_basis hq hherm hpos b).ne_zero

private def evalMaxRepCLM (hq : IsLocallySummablePotential q)
    (φ : Vec n →ₗ[ℂ] (LMaxOp hq).domain) (x : ℝ) : OpMat n :=
  if hx : 0 ≤ x then
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ maxRep (φ v) x
        map_add' := fun u v ↦ by rw [map_add, maxRep_add (φ u) (φ v) hx]
        map_smul' := fun c v ↦ by
          dsimp only [RingHom.id_apply]
          rw [map_smul, maxRep_smul c (φ v) hx] }
  else 0

private def evalMaxRepDerivCLM (hq : IsLocallySummablePotential q)
    (φ : Vec n →ₗ[ℂ] (LMaxOp hq).domain) (x : ℝ) : OpMat n :=
  if hx : 0 ≤ x then
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ maxRepDeriv (φ v) x
        map_add' := fun u v ↦ by rw [map_add, maxRepDeriv_add (φ u) (φ v) hx]
        map_smul' := fun c v ↦ by
          dsimp only [RingHom.id_apply]
          rw [map_smul, maxRepDeriv_smul c (φ v) hx] }
  else 0

private lemma evalMaxRepCLM_apply_of_nonneg (hq : IsLocallySummablePotential q)
    (φ : Vec n →ₗ[ℂ] (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) (v : Vec n) :
    evalMaxRepCLM hq φ x v = maxRep (φ v) x := by
  simp [evalMaxRepCLM, hx]

private lemma evalMaxRepDerivCLM_apply_of_nonneg (hq : IsLocallySummablePotential q)
    (φ : Vec n →ₗ[ℂ] (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) (v : Vec n) :
    evalMaxRepDerivCLM hq φ x v = maxRepDeriv (φ v) x := by
  simp [evalMaxRepDerivCLM, hx]

private def KColLM (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : Vec n →ₗ[ℂ] (LMaxOp hq).domain :=
  (Submodule.inclusion (kerLMax_le_LMaxOp_domain hq)).comp
    (kerLMaxEquiv hq hherm hpos).symm.toLinearMap

private def K1ColLM (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : Vec n →ₗ[ℂ] (LMaxOp hq).domain where
  toFun v := ⟨friedrichsInv hq hherm hpos
      (((kerLMaxEquiv hq hherm hpos).symm v : kerLMax hq) : HalfLineL2 n),
    (LFriedrichs_le_LMaxOp hq hherm hpos).1 (friedrichsInv_mem_domain hq hherm hpos _)⟩
  map_add' u v := Subtype.ext <| by simp [map_add]
  map_smul' c v := Subtype.ext <| by simp [map_smul]

/-- Canonical operator-valued fundamental solution $K(x) \in \mathcal{B}(\mathbb{C}^n)$ of
$-K'' + q K = 0$ on $[0, \infty)$ normalized by $K(0) = I$ and columns spanning $\mathcal{K}$. -/
def KOp (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) : OpMat n :=
  evalMaxRepCLM hq (KColLM hq hherm hpos) x

/-- Canonical spatial derivative $K'(x) \in \mathcal{B}(\mathbb{C}^n)$ of `KOp`. -/
def KDerivOp (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) : OpMat n :=
  evalMaxRepDerivCLM hq (KColLM hq hherm hpos) x

/-- Matrix representation $K(x) \in \mathbb{M}^n_{\mathbb{C}}$ of `KOp`. -/
def KMat (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) : Mat n :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (KOp hq hherm hpos x)

/-- Matrix representation $K'(x) \in \mathbb{M}^n_{\mathbb{C}}$ of `KDerivOp`. -/
def KDerivMat (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) : Mat n :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (KDerivOp hq hherm hpos x)

theorem KMat_def (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) :
    KMat hq hherm hpos x =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (KOp hq hherm hpos x) := by rfl

@[simp, grind =]
theorem toEuclideanCLM_KMat (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (KMat hq hherm hpos x) =
      KOp hq hherm hpos x :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply _

@[simp, grind =]
theorem toEuclideanCLM_KDerivMat (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (KDerivMat hq hherm hpos x) =
      KDerivOp hq hherm hpos x :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply _

theorem KOp_apply_of_nonneg (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {x : ℝ} (hx : 0 ≤ x) (v : Vec n) :
    KOp hq hherm hpos x v =
      maxRep ⟨((kerLMaxEquiv hq hherm hpos).symm v : HalfLineL2 n),
        ((kerLMaxEquiv hq hherm hpos).symm v).2.1⟩ x :=
  evalMaxRepCLM_apply_of_nonneg hq (KColLM hq hherm hpos) hx v

theorem KDerivOp_apply_of_nonneg (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {x : ℝ} (hx : 0 ≤ x) (v : Vec n) :
    KDerivOp hq hherm hpos x v =
      maxRepDeriv ⟨((kerLMaxEquiv hq hherm hpos).symm v : HalfLineL2 n),
        ((kerLMaxEquiv hq hherm hpos).symm v).2.1⟩ x :=
  evalMaxRepDerivCLM_apply_of_nonneg hq (KColLM hq hherm hpos) hx v

theorem maxRep_kerLMax_eq_KOp (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (k : kerLMax hq) {x : ℝ} (hx : 0 ≤ x) :
    maxRep ⟨(k : HalfLineL2 n), k.2.1⟩ x =
      KOp hq hherm hpos x (evalZero hq ⟨(k : HalfLineL2 n), k.2.1⟩) := by
  rw [KOp_apply_of_nonneg hq hherm hpos hx]
  have hk : (kerLMaxEquiv hq hherm hpos).symm (evalZero hq ⟨(k : HalfLineL2 n), k.2.1⟩) = k :=
    (kerLMaxEquiv hq hherm hpos).symm_apply_apply k
  simp_rw [hk]

theorem maxRepDeriv_kerLMax_eq_KDerivOp (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (k : kerLMax hq) {x : ℝ} (hx : 0 ≤ x) :
    maxRepDeriv ⟨(k : HalfLineL2 n), k.2.1⟩ x =
      KDerivOp hq hherm hpos x (evalZero hq ⟨(k : HalfLineL2 n), k.2.1⟩) := by
  rw [KDerivOp_apply_of_nonneg hq hherm hpos hx]
  have hk : (kerLMaxEquiv hq hherm hpos).symm (evalZero hq ⟨(k : HalfLineL2 n), k.2.1⟩) = k :=
    (kerLMaxEquiv hq hherm hpos).symm_apply_apply k
  simp_rw [hk]

/-- Normalization $K(0) = I$ at the operator level. -/
@[simp, grind =]
theorem KOp_zero (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    KOp hq hherm hpos 0 = ContinuousLinearMap.id ℂ (Vec n) := by
  ext v i
  rw [KOp_apply_of_nonneg hq hherm hpos le_rfl v, ContinuousLinearMap.id_apply]
  change evalZero hq ⟨((kerLMaxEquiv hq hherm hpos).symm v : HalfLineL2 n), _⟩ i = v i
  rw [← kerLMaxEquiv_apply hq hherm hpos, LinearEquiv.apply_symm_apply]

/-- Normalization $K(0) = I_{\mathbb{M}^n_{\mathbb{C}}}$ at the matrix level. -/
@[simp, grind =]
theorem KMat_zero (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    KMat hq hherm hpos 0 = 1 := by
  rw [KMat_def, KOp_zero]
  exact map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm

/-- Every column/vector trajectory $x \mapsto K(x) v$ solves the homogeneous Carathéodory ODE
$-y'' + q(x) y = 0$ on $[0, \infty)$ with derivative $x \mapsto K'(x) v$. -/
theorem isCarathODESolHalfLine_KOp (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (v : Vec n) :
    IsCarathODESolHalfLine q 0 (fun x ↦ KOp hq hherm hpos x v)
      (fun x ↦ KDerivOp hq hherm hpos x v) := by
  intro b hb
  let kv := (kerLMaxEquiv hq hherm hpos).symm v
  let uMax : (LMaxOp hq).domain := ⟨(kv : HalfLineL2 n), kv.2.1⟩
  have hsol0 := isCarathODESolHalfLine_maxRep uMax b hb
  rw [kv.2.2] at hsol0
  have hsol : IsCarathODESolOn q 0 0 b (maxRep uMax) (maxRepDeriv uMax) :=
    isCarathODESolOn_congr_ae_f le_rfl hsol0
      (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ))))
  exact hsol.congr (fun _ _ ↦ rfl)
    (fun x hx ↦ (KOp_apply_of_nonneg hq hherm hpos hx.1 v).symm)
    (fun x hx ↦ (KDerivOp_apply_of_nonneg hq hherm hpos hx.1 v).symm)

/-- The canonical $\mathbb{C}$-basis $(k_1, \dots, k_n)$ of $\mathcal{K} = \ker L_{\max}$ formed
by the columns of $K(x)$. -/
def KColBasis (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : Module.Basis (Fin n) ℂ (kerLMax hq) :=
  (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.map (kerLMaxEquiv hq hherm hpos).symm

@[simp, grind =]
theorem KColBasis_apply (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (j : Fin n) :
    KColBasis hq hherm hpos j =
      (kerLMaxEquiv hq hherm hpos).symm (EuclideanSpace.basisFun (Fin n) ℂ j) :=
  Module.Basis.map_apply _ _ j

theorem maxRep_KColBasis (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (j : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    maxRep ⟨(KColBasis hq hherm hpos j : HalfLineL2 n), (KColBasis hq hherm hpos j).2.1⟩ x =
      KOp hq hherm hpos x (EuclideanSpace.basisFun (Fin n) ℂ j) := by
  rw [KOp_apply_of_nonneg hq hherm hpos hx]
  simp only [KColBasis_apply]

/-- Operator-valued solution $K_1(x) = (L^{-1} K)(x) \in \mathcal{B}(\mathbb{C}^n)$ obtained by
applying the Friedrichs inverse $L^{-1}$ columnwise to $K$. -/
def K1Op (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) : OpMat n :=
  evalMaxRepCLM hq (K1ColLM hq hherm hpos) x

/-- Spatial derivative $K_1'(x) \in \mathcal{B}(\mathbb{C}^n)$ of `K1Op`. -/
def K1DerivOp (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) : OpMat n :=
  evalMaxRepDerivCLM hq (K1ColLM hq hherm hpos) x

/-- Matrix representation $K_1(x) \in \mathbb{M}^n_{\mathbb{C}}$ of `K1Op`. -/
def K1Mat (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) : Mat n :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (K1Op hq hherm hpos x)

/-- Matrix representation $K_1'(x) \in \mathbb{M}^n_{\mathbb{C}}$ of `K1DerivOp`. -/
def K1DerivMat (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) : Mat n :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (K1DerivOp hq hherm hpos x)

theorem K1DerivMat_def (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) :
    K1DerivMat hq hherm hpos x =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (K1DerivOp hq hherm hpos x) := by rfl

@[simp, grind =]
theorem toEuclideanCLM_K1Mat (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (K1Mat hq hherm hpos x) =
      K1Op hq hherm hpos x :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply _

@[simp, grind =]
theorem toEuclideanCLM_K1DerivMat (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (x : ℝ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (K1DerivMat hq hherm hpos x) =
      K1DerivOp hq hherm hpos x :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply _

theorem K1Op_apply_of_nonneg (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {x : ℝ} (hx : 0 ≤ x) (v : Vec n) :
    K1Op hq hherm hpos x v =
      maxRep ⟨friedrichsInv hq hherm hpos
          (((kerLMaxEquiv hq hherm hpos).symm v : kerLMax hq) : HalfLineL2 n),
        (LFriedrichs_le_LMaxOp hq hherm hpos).1 (friedrichsInv_mem_domain hq hherm hpos _)⟩ x :=
  evalMaxRepCLM_apply_of_nonneg hq (K1ColLM hq hherm hpos) hx v

theorem K1DerivOp_apply_of_nonneg (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {x : ℝ} (hx : 0 ≤ x) (v : Vec n) :
    K1DerivOp hq hherm hpos x v =
      maxRepDeriv ⟨friedrichsInv hq hherm hpos
          (((kerLMaxEquiv hq hherm hpos).symm v : kerLMax hq) : HalfLineL2 n),
        (LFriedrichs_le_LMaxOp hq hherm hpos).1 (friedrichsInv_mem_domain hq hherm hpos _)⟩ x :=
  evalMaxRepDerivCLM_apply_of_nonneg hq (K1ColLM hq hherm hpos) hx v

/-- Dirichlet boundary condition $K_1(0) = 0$ at the operator level. -/
@[simp, grind =]
theorem K1Op_zero (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    K1Op hq hherm hpos 0 = 0 := by
  ext v i
  rw [K1Op_apply_of_nonneg hq hherm hpos le_rfl v, zero_apply]
  have hD : friedrichsInv hq hherm hpos
      (((kerLMaxEquiv hq hherm hpos).symm v : kerLMax hq) : HalfLineL2 n) ∈
      dirichletDomain hq :=
    LDirichlet_domain hq ▸ LFriedrichs_eq_LDirichlet hq hherm hpos ▸
      friedrichsInv_mem_domain hq hherm hpos _
  change evalZero hq ⟨_, _⟩ i = (0 : Vec n) i
  rw [hD.2]

/-- Dirichlet boundary condition $K_1(0) = 0$ at the matrix level. -/
@[simp, grind =]
theorem K1Mat_zero (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    K1Mat hq hherm hpos 0 = 0 := by
  simp [K1Mat]

/-- Columnwise inhomogeneous ODE $-K_1'' + q K_1 = K$ on $[0, \infty)$. -/
theorem isCarathODESolHalfLine_K1Op (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (v : Vec n) :
    IsCarathODESolHalfLine q (fun x ↦ KOp hq hherm hpos x v)
      (fun x ↦ K1Op hq hherm hpos x v) (fun x ↦ K1DerivOp hq hherm hpos x v) := by
  intro b hb
  let kv := (kerLMaxEquiv hq hherm hpos).symm v
  have hF := friedrichsInv_mem_domain hq hherm hpos (kv : HalfLineL2 n)
  let uMax : (LMaxOp hq).domain :=
    ⟨friedrichsInv hq hherm hpos (kv : HalfLineL2 n),
      (LFriedrichs_le_LMaxOp hq hherm hpos).1 hF⟩
  have hLu : LMaxOp hq uMax = (kv : HalfLineL2 n) := by
    rw [← (LFriedrichs_le_LMaxOp hq hherm hpos).2 (x := ⟨_, hF⟩) (y := uMax) rfl,
      LFriedrichs_friedrichsInv]
  have hsol0 := isCarathODESolHalfLine_maxRep uMax b hb
  rw [hLu] at hsol0
  have hae : ((kv : HalfLineL2 n) : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x ↦ KOp hq hherm hpos x v := by
    filter_upwards [ae_eq_maxRep ⟨(kv : HalfLineL2 n), kv.2.1⟩,
      ae_restrict_mem measurableSet_Ioi] with x hx hmem
    exact hx.trans (KOp_apply_of_nonneg hq hherm hpos (le_of_lt hmem) v).symm
  exact (isCarathODESolOn_congr_ae_f le_rfl hsol0 hae).congr (fun _ _ ↦ rfl)
    (fun x hx ↦ (K1Op_apply_of_nonneg hq hherm hpos hx.1 v).symm)
    (fun x hx ↦ (K1DerivOp_apply_of_nonneg hq hherm hpos hx.1 v).symm)

/-- Continuous linear equivalence $K_1'(0) : \mathbb{C}^n \xrightarrow{\sim} \mathbb{C}^n$
representing the invertible boundary derivative matrix of $K_1 = L^{-1} K$. -/
def K1DerivZeroEquiv (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : Vec n ≃L[ℂ] Vec n :=
  ((kerLMaxEquiv hq hherm hpos).symm.trans
    (kerLMaxDerivInvEquiv hq hherm hpos)).toContinuousLinearEquiv

@[simp, grind =]
theorem K1DerivZeroEquiv_apply (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (v : Vec n) :
    K1DerivZeroEquiv hq hherm hpos v =
      kerLMaxDerivInvEquiv hq hherm hpos ((kerLMaxEquiv hq hherm hpos).symm v) := by rfl

@[simp, grind =]
theorem K1DerivZeroEquiv_symm_apply (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (w : Vec n) :
    (K1DerivZeroEquiv hq hherm hpos).symm w =
      kerLMaxEquiv hq hherm hpos ((kerLMaxDerivInvEquiv hq hherm hpos).symm w) := by rfl

/-- Identification $K_1'(0) = \mathrm{K1DerivZeroEquiv}$ as bounded operators on
$\mathbb{C}^n$. -/
@[simp, grind =]
theorem K1DerivOp_zero (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    K1DerivOp hq hherm hpos 0 = (K1DerivZeroEquiv hq hherm hpos : OpMat n) := by
  ext v i
  rw [K1DerivOp_apply_of_nonneg hq hherm hpos le_rfl v]
  rfl

/-- Invertibility $\det K_1'(0) \in \mathbb{C}^\times$ of the matrix $K_1'(0)$. -/
theorem isUnit_det_K1DerivMat_zero (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    IsUnit (K1DerivMat hq hherm hpos 0).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, K1DerivMat_def, K1DerivOp_zero]
  let e := K1DerivZeroEquiv hq hherm hpos
  have hu : IsUnit (e : OpMat n) :=
    ⟨⟨(e : OpMat n), (e.symm : OpMat n),
      ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x,
      ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x⟩, rfl⟩
  exact hu.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.toRingEquiv

/-- Non-vanishing determinant $\det K_1'(0) \neq 0$. -/
theorem det_K1DerivMat_zero_ne_zero (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) :
    (K1DerivMat hq hherm hpos 0).det ≠ 0 :=
  (isUnit_det_K1DerivMat_zero hq hherm hpos).ne_zero

/-- Exact operator identity $\Gamma_1 y = -\mathrm{kerLMaxEquiv}^{-1}(y(0))$ in $\mathcal{K}$. -/
theorem Gamma1_eq_neg_kerLMaxEquiv_symm_evalZero (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (y : (LMaxOp hq).domain) :
    Gamma1 hq hherm hpos y = -(kerLMaxEquiv hq hherm hpos).symm (evalZero hq y) := by
  obtain ⟨⟨u₀, g, h⟩, heq, _⟩ := existsUnique_vishik_decomp hq hherm hpos y
  have hy0 : evalZero hq y = kerLMaxEquiv hq hherm hpos h :=
    evalZero_of_vishik_decomp hq hherm hpos y u₀ g h heq
  rw [Gamma1_of_vishik_decomp hq hherm hpos y u₀ g h heq, hy0, LinearEquiv.symm_apply_apply]

/-- Exact operator identity $\Gamma_2 y = \mathrm{kerLMaxEquiv}^{-1}((K_1'(0))^{-1}(y'(0) -
K'(0) y(0)))$ in $\mathcal{K}$. -/
theorem Gamma2_eq_kerLMaxEquiv_symm_K1DerivZeroEquiv_symm (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (y : (LMaxOp hq).domain) :
    Gamma2 hq y =
      (kerLMaxEquiv hq hherm hpos).symm
        ((K1DerivZeroEquiv hq hherm hpos).symm
          (evalDerivZero hq y - KDerivOp hq hherm hpos 0 (evalZero hq y))) := by
  obtain ⟨⟨u₀, g, h⟩, heq, _⟩ := existsUnique_vishik_decomp hq hherm hpos y
  have hy0 : evalZero hq y = evalZero hq ⟨(h : HalfLineL2 n), h.2.1⟩ :=
    evalZero_of_vishik_decomp hq hherm hpos y u₀ g h heq
  have hy'0 : evalDerivZero hq y =
      kerLMaxDerivInvEquiv hq hherm hpos g + evalDerivZero hq ⟨(h : HalfLineL2 n), h.2.1⟩ :=
    evalDerivZero_of_vishik_decomp hq hherm hpos y u₀ g h heq
  have hh'0 : evalDerivZero hq ⟨(h : HalfLineL2 n), h.2.1⟩ =
      KDerivOp hq hherm hpos 0 (evalZero hq y) := by
    rw [hy0]
    exact maxRepDeriv_kerLMax_eq_KDerivOp hq hherm hpos h le_rfl
  have hdiff : evalDerivZero hq y - KDerivOp hq hherm hpos 0 (evalZero hq y) =
      kerLMaxDerivInvEquiv hq hherm hpos g := by
    rw [hy'0, hh'0, add_sub_cancel_right]
  rw [Gamma2_of_vishik_decomp hq hherm hpos y u₀ g h heq, hdiff, K1DerivZeroEquiv_symm_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- **Explicit pointwise representation of $\Gamma_1$**:
$(\Gamma_1 y)(x) = -K(x) y(0)$ for all $x \ge 0$. -/
theorem Gamma1_rep_eq (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (y : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRep ⟨(Gamma1 hq hherm hpos y : HalfLineL2 n), (Gamma1 hq hherm hpos y).2.1⟩ x =
      -KOp hq hherm hpos x (evalZero hq y) := by
  have hEq := Gamma1_eq_neg_kerLMaxEquiv_symm_evalZero hq hherm hpos y
  let k := (kerLMaxEquiv hq hherm hpos).symm (evalZero hq y)
  have hMax : (⟨(Gamma1 hq hherm hpos y : HalfLineL2 n), (Gamma1 hq hherm hpos y).2.1⟩ :
      (LMaxOp hq).domain) = -⟨(k : HalfLineL2 n), k.2.1⟩ :=
    Subtype.ext (by simpa [k] using congrArg (fun u : kerLMax hq ↦ (u : HalfLineL2 n)) hEq)
  rw [hMax, maxRep_neg _ hx, ← KOp_apply_of_nonneg hq hherm hpos hx]

/-- **Explicit pointwise representation of $\Gamma_2$**:
$(\Gamma_2 y)(x) = K(x) (K_1'(0))^{-1} (y'(0) - K'(0) y(0))$ for all $x \ge 0$. -/
theorem Gamma2_rep_eq (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (y : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRep ⟨(Gamma2 hq y : HalfLineL2 n), (Gamma2 hq y).2.1⟩ x =
      KOp hq hherm hpos x
        ((K1DerivZeroEquiv hq hherm hpos).symm
          (evalDerivZero hq y - KDerivOp hq hherm hpos 0 (evalZero hq y))) := by
  set c := (K1DerivZeroEquiv hq hherm hpos).symm
    (evalDerivZero hq y - KDerivOp hq hherm hpos 0 (evalZero hq y))
  have hEq := Gamma2_eq_kerLMaxEquiv_symm_K1DerivZeroEquiv_symm hq hherm hpos y
  let k := (kerLMaxEquiv hq hherm hpos).symm c
  have hMax : (⟨(Gamma2 hq y : HalfLineL2 n), (Gamma2 hq y).2.1⟩ : (LMaxOp hq).domain) =
      ⟨(k : HalfLineL2 n), k.2.1⟩ :=
    Subtype.ext (congrArg (fun u : kerLMax hq ↦ (u : HalfLineL2 n)) hEq)
  rw [hMax, ← KOp_apply_of_nonneg hq hherm hpos hx]

/-! ### 3. Control-Space Isomorphisms $\lambda, \Lambda^T$ and Dynamical Systems $\alpha^T,
\alpha^T_{\mathrm{v}}$ -/

/-- Continuous linear isomorphism $\lambda : \mathbb{C}^n \xrightarrow{\sim} \mathcal{K}$ sending
$v \mapsto (\lambda v)(x) = -K(x) v$. -/
def lambdaCLE (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) : Vec n ≃L[ℂ] kerLMax hq :=
  ((LinearEquiv.neg ℂ).trans (kerLMaxEquiv hq hherm hpos).symm).toContinuousLinearEquiv

theorem lambdaCLE_def (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) :
    lambdaCLE hq hherm hpos =
      ((LinearEquiv.neg ℂ).trans (kerLMaxEquiv hq hherm hpos).symm).toContinuousLinearEquiv := by
  rfl

@[simp, grind =]
theorem lambdaCLE_apply (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (v : Vec n) :
    lambdaCLE hq hherm hpos v = -(kerLMaxEquiv hq hherm hpos).symm v := by
  change (kerLMaxEquiv hq hherm hpos).symm (-v) = _
  exact map_neg _ v

@[simp, grind =]
theorem lambdaCLE_symm_apply (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (k : kerLMax hq) :
    (lambdaCLE hq hherm hpos).symm k = -evalZero hq ⟨(k : HalfLineL2 n), k.2.1⟩ := by rfl

/-- Pointwise formula $(\lambda v)(x) = -K(x) v$ for all $x \ge 0$. -/
theorem lambdaCLE_rep_eq (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (v : Vec n) {x : ℝ} (hx : 0 ≤ x) :
    maxRep ⟨(lambdaCLE hq hherm hpos v : HalfLineL2 n), (lambdaCLE hq hherm hpos v).2.1⟩ x =
      -KOp hq hherm hpos x v := by
  let kv := (kerLMaxEquiv hq hherm hpos).symm v
  have hMax : (⟨(lambdaCLE hq hherm hpos v : HalfLineL2 n),
      (lambdaCLE hq hherm hpos v).2.1⟩ : (LMaxOp hq).domain) = -⟨(kv : HalfLineL2 n), kv.2.1⟩ :=
    Subtype.ext (by simp [kv])
  rw [hMax, maxRep_neg _ hx, ← KOp_apply_of_nonneg hq hherm hpos hx]

/-- Fundamental boundary relation $\Gamma_1 y = \lambda(y(0))$ linking $\alpha^T$ and
$\alpha^T_{\mathrm{v}}$. -/
theorem Gamma1_eq_lambdaCLE_evalZero (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    (y : (LMaxOp hq).domain) :
    Gamma1 hq hherm hpos y = lambdaCLE hq hherm hpos (evalZero hq y) := by
  rw [Gamma1_eq_neg_kerLMaxEquiv_symm_evalZero, lambdaCLE_apply]

/-- Outer Hilbert space $\mathcal{F}^T = L^2((0, T); \mathcal{K})$ of the boundary-control system
$\alpha^T$. -/
abbrev OuterSpaceL2 {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (T : ℝ) :=
  Lp (kerLMax hq) 2 (volume.restrict (Ioo (0 : ℝ) T))

/-- Lifted continuous linear equivalence $\Lambda^T : L^2((0,T); \mathbb{C}^n) \xrightarrow{\sim}
L^2((0,T); \mathcal{K})$ acting pointwise a.e. by $(\Lambda^T f_{\mathrm{v}})(t) =
\lambda(f_{\mathrm{v}}(t))$. -/
def LambdaTCLE (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) :
    IntervalL2 n T ≃L[ℂ] OuterSpaceL2 hq T :=
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  let F := (lambdaCLE hq hherm hpos).toContinuousLinearMap.compLpL 2 μ
  let G := (lambdaCLE hq hherm hpos).symm.toContinuousLinearMap.compLpL 2 μ
  ContinuousLinearEquiv.equivOfInverse F G
    (fun fv ↦ Lp.ext <| by
      filter_upwards [(lambdaCLE hq hherm hpos).symm.toContinuousLinearMap.coeFn_compLpL (F fv),
        (lambdaCLE hq hherm hpos).toContinuousLinearMap.coeFn_compLpL fv] with t htG htF
      rw [htG, htF]
      exact (lambdaCLE hq hherm hpos).symm_apply_apply (fv t))
    (fun f ↦ Lp.ext <| by
      filter_upwards [(lambdaCLE hq hherm hpos).toContinuousLinearMap.coeFn_compLpL (G f),
        (lambdaCLE hq hherm hpos).symm.toContinuousLinearMap.coeFn_compLpL f] with t htF htG
      rw [htF, htG]
      exact (lambdaCLE hq hherm hpos).apply_symm_apply (f t))

theorem coeFn_LambdaTCLE (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) (fv : IntervalL2 n T) :
    ((LambdaTCLE hq hherm hpos T fv : OuterSpaceL2 hq T) : ℝ → kerLMax hq)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ lambdaCLE hq hherm hpos ((fv : ℝ → Vec n) t) :=
  (lambdaCLE hq hherm hpos).toContinuousLinearMap.coeFn_compLpL fv

theorem coeFn_LambdaTCLE_symm (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) (f : OuterSpaceL2 hq T) :
    (((LambdaTCLE hq hherm hpos T).symm f : IntervalL2 n T) : ℝ → Vec n)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ (lambdaCLE hq hherm hpos).symm ((f : ℝ → kerLMax hq) t) :=
  (lambdaCLE hq hherm hpos).symm.toContinuousLinearMap.coeFn_compLpL f

/-- Compatibility of `LambdaTCLE` with `MemLp.toLp` on pointwise functions. -/
theorem LambdaTCLE_toLp (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) {fv : ℝ → Vec n}
    (hfv : MemLp fv 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    LambdaTCLE hq hherm hpos T (hfv.toLp fv) =
      ((lambdaCLE hq hherm hpos).toContinuousLinearMap.comp_memLp' hfv).toLp _ := by
  apply Lp.ext
  filter_upwards [coeFn_LambdaTCLE hq hherm hpos T (hfv.toLp fv), hfv.coeFn_toLp,
    ((lambdaCLE hq hherm hpos).toContinuousLinearMap.comp_memLp' hfv).coeFn_toLp] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- Smooth boundary control $f \in C^\infty([0, \infty); \mathcal{K})$ vanishing near $t = 0$. -/
def IsSmoothOuterControl (hq : IsLocallySummablePotential q) (f : ℝ → kerLMax hq) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, f t = 0

theorem isSmoothOuterControl_def (hq : IsLocallySummablePotential q) (f : ℝ → kerLMax hq) :
    IsSmoothOuterControl hq f =
      (ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, f t = 0) := by rfl

@[simp, grind =]
theorem isSmoothOuterControl_iff (hq : IsLocallySummablePotential q) (f : ℝ → kerLMax hq) :
    IsSmoothOuterControl hq f ↔
      ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, f t = 0 := by rfl

/-- Exact correspondence between smooth $\mathbb{C}^n$-valued controls and smooth
$\mathcal{K}$-valued controls under $f(t) = \lambda(f_{\mathrm{v}}(t))$. -/
theorem isSmoothOuterControl_comp_lambdaCLE_iff (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (fv : ℝ → Vec n) :
    IsSmoothOuterControl hq (fun t ↦ lambdaCLE hq hherm hpos (fv t)) ↔ IsSmoothControl fv := by
  let L₁ : Vec n →L[ℝ] kerLMax hq :=
    (lambdaCLE hq hherm hpos).toContinuousLinearMap.restrictScalars ℝ
  let L₂ : kerLMax hq →L[ℝ] Vec n :=
    (lambdaCLE hq hherm hpos).symm.toContinuousLinearMap.restrictScalars ℝ
  constructor
  · rintro ⟨hc, δ, hδ, hz⟩
    refine ⟨(L₂.contDiff.comp_contDiffOn hc).congr fun t _ ↦
        ((lambdaCLE hq hherm hpos).symm_apply_apply (fv t)).symm,
      δ, hδ, fun t ht ↦ ?_⟩
    exact (lambdaCLE hq hherm hpos).injective (by simpa using hz t ht)
  · rintro ⟨hc, δ, hδ, hz⟩
    exact ⟨L₁.contDiff.comp_contDiffOn hc, δ, hδ,
      fun t ht ↦ by dsimp only; rw [hz t ht, map_zero]⟩

/-- Solution predicate for the abstract boundary-control dynamical system $\alpha^T$ on $[0, T]$:
$u(t) \in \mathrm{Dom}\,L_0^*$, $u''(t) + L_0^* u(t) = 0$ on $(0, T)$, $u(0) = u'(0) = 0$, and
$\Gamma_1 u(t) = f(t)$ on $[0, T]$. -/
def IsAlphaSolutionOn (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) (f : ℝ → kerLMax hq)
    (u : ℝ → HalfLineL2 n) : Prop :=
  ∃ (hu : ∀ t ∈ Icc 0 T, u t ∈ (LMaxOp hq).domain) (u' u'' : ℝ → HalfLineL2 n),
    ContinuousOn u' (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt u' (u'' t) t) ∧
    (∀ (t : ℝ) (ht : t ∈ Ioo 0 T),
      u'' t + LMaxOp hq ⟨u t, hu t (Ioo_subset_Icc_self ht)⟩ = 0) ∧
    u 0 = 0 ∧ u' 0 = 0 ∧
    (∀ (t : ℝ) (ht : t ∈ Icc 0 T), Gamma1 hq hherm hpos ⟨u t, hu t ht⟩ = f t)

theorem isAlphaSolutionOn_def (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) (f : ℝ → kerLMax hq)
    (u : ℝ → HalfLineL2 n) :
    IsAlphaSolutionOn hq hherm hpos T f u =
      (∃ (hu : ∀ t ∈ Icc 0 T, u t ∈ (LMaxOp hq).domain) (u' u'' : ℝ → HalfLineL2 n),
        ContinuousOn u' (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt u' (u'' t) t) ∧
        (∀ (t : ℝ) (ht : t ∈ Ioo 0 T),
          u'' t + LMaxOp hq ⟨u t, hu t (Ioo_subset_Icc_self ht)⟩ = 0) ∧
        u 0 = 0 ∧ u' 0 = 0 ∧
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T), Gamma1 hq hherm hpos ⟨u t, hu t ht⟩ = f t)) := by rfl

@[simp, grind =]
theorem isAlphaSolutionOn_iff (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) (f : ℝ → kerLMax hq)
    (u : ℝ → HalfLineL2 n) :
    IsAlphaSolutionOn hq hherm hpos T f u ↔
      ∃ (hu : ∀ t ∈ Icc 0 T, u t ∈ (LMaxOp hq).domain) (u' u'' : ℝ → HalfLineL2 n),
        ContinuousOn u' (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt u' (u'' t) t) ∧
        (∀ (t : ℝ) (ht : t ∈ Ioo 0 T),
          u'' t + LMaxOp hq ⟨u t, hu t (Ioo_subset_Icc_self ht)⟩ = 0) ∧
        u 0 = 0 ∧ u' 0 = 0 ∧
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T), Gamma1 hq hherm hpos ⟨u t, hu t ht⟩ = f t) := by rfl

/-- Reformulation of `IsAlphaSolutionOn` directly in terms of the operator adjoint $(L_0)^*$. -/
theorem isAlphaSolutionOn_iff_adjoint (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (T : ℝ)
    (f : ℝ → kerLMax hq) (u : ℝ → HalfLineL2 n) :
    IsAlphaSolutionOn hq hherm hpos T f u ↔
      ∃ (hu : ∀ t ∈ Icc 0 T, u t ∈ (L0Op hq)†.domain) (u' u'' : ℝ → HalfLineL2 n),
        ContinuousOn u' (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt u' (u'' t) t) ∧
        (∀ (t : ℝ) (ht : t ∈ Ioo 0 T),
          u'' t + (L0Op hq)† ⟨u t, hu t (Ioo_subset_Icc_self ht)⟩ = 0) ∧
        u 0 = 0 ∧ u' 0 = 0 ∧
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T),
          Gamma1 hq hherm hpos ⟨u t, (le_of_eq (L0Op_adjoint_eq_LMaxOp hq hherm)).1 (hu t ht)⟩ =
            f t) := by
  have heq := L0Op_adjoint_eq_LMaxOp hq hherm
  constructor
  · rintro ⟨hu, u', u'', hc, hd1, hd2, hode, h0, h0', hbc⟩
    refine ⟨fun t ht ↦ (le_of_eq heq.symm).1 (hu t ht), u', u'', hc, hd1, hd2, fun t ht ↦ ?_,
      h0, h0', hbc⟩
    rw [(le_of_eq heq).2 (x := ⟨u t, _⟩) (y := ⟨u t, hu t (Ioo_subset_Icc_self ht)⟩) rfl]
    exact hode t ht
  · rintro ⟨hu, u', u'', hc, hd1, hd2, hode, h0, h0', hbc⟩
    refine ⟨fun t ht ↦ (le_of_eq heq).1 (hu t ht), u', u'', hc, hd1, hd2, fun t ht ↦ ?_,
      h0, h0', hbc⟩
    rw [← (le_of_eq heq).2 (x := ⟨u t, hu t (Ioo_subset_Icc_self ht)⟩) (y := ⟨u t, _⟩) rfl]
    exact hode t ht

/-- Solution predicate for the concrete Schrödinger boundary-control system
$\alpha^T_{\mathrm{v}}$ on $[0, T]$ with Dirichlet boundary control $u(0, t) =
f_{\mathrm{v}}(t)$. -/
def IsAlphaVSolutionOn (hq : IsLocallySummablePotential q) (T : ℝ)
    (fv : ℝ → Vec n) (u : ℝ → HalfLineL2 n) : Prop :=
  ∃ (hu : ∀ t ∈ Icc 0 T, u t ∈ (LMaxOp hq).domain) (u' u'' : ℝ → HalfLineL2 n),
    ContinuousOn u' (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt u' (u'' t) t) ∧
    (∀ (t : ℝ) (ht : t ∈ Ioo 0 T),
      (u'' t : ℝ → Vec n) + (LMaxOp hq ⟨u t, hu t (Ioo_subset_Icc_self ht)⟩ : ℝ → Vec n)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) ∧
    u 0 = 0 ∧ u' 0 = 0 ∧
    (∀ (t : ℝ) (ht : t ∈ Icc 0 T), evalZero hq ⟨u t, hu t ht⟩ = fv t)

theorem isAlphaVSolutionOn_def (hq : IsLocallySummablePotential q) (T : ℝ)
    (fv : ℝ → Vec n) (u : ℝ → HalfLineL2 n) :
    IsAlphaVSolutionOn hq T fv u =
      (∃ (hu : ∀ t ∈ Icc 0 T, u t ∈ (LMaxOp hq).domain) (u' u'' : ℝ → HalfLineL2 n),
        ContinuousOn u' (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt u' (u'' t) t) ∧
        (∀ (t : ℝ) (ht : t ∈ Ioo 0 T),
          (u'' t : ℝ → Vec n) + (LMaxOp hq ⟨u t, hu t (Ioo_subset_Icc_self ht)⟩ : ℝ → Vec n)
            =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) ∧
        u 0 = 0 ∧ u' 0 = 0 ∧
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T), evalZero hq ⟨u t, hu t ht⟩ = fv t)) := by rfl

@[simp, grind =]
theorem isAlphaVSolutionOn_iff (hq : IsLocallySummablePotential q) (T : ℝ)
    (fv : ℝ → Vec n) (u : ℝ → HalfLineL2 n) :
    IsAlphaVSolutionOn hq T fv u ↔
      ∃ (hu : ∀ t ∈ Icc 0 T, u t ∈ (LMaxOp hq).domain) (u' u'' : ℝ → HalfLineL2 n),
        ContinuousOn u' (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt u' (u'' t) t) ∧
        (∀ (t : ℝ) (ht : t ∈ Ioo 0 T),
          (u'' t : ℝ → Vec n) + (LMaxOp hq ⟨u t, hu t (Ioo_subset_Icc_self ht)⟩ : ℝ → Vec n)
            =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) ∧
        u 0 = 0 ∧ u' 0 = 0 ∧
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T), evalZero hq ⟨u t, hu t ht⟩ = fv t) := by rfl

private lemma halfLineL2_add_eq_zero_iff {a b : HalfLineL2 n} :
    a + b = 0 ↔
      (a : ℝ → Vec n) + (b : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ (Lp.coeFn_add a b).symm.trans
      (h.trans (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ))))),
    fun h ↦ (Lp.coeFn_add a b).trans
      (h.trans (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))).symm)⟩

/-- **Exact equivalence between $\alpha^T$ and $\alpha^T_{\mathrm{v}}$** under the
boundary-control parametrization $f(t) = \lambda(f_{\mathrm{v}}(t))$ on $[0, T]$. -/
theorem isAlphaSolutionOn_iff_isAlphaVSolutionOn (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (T : ℝ)
    {f : ℝ → kerLMax hq} {fv : ℝ → Vec n}
    (hf : ∀ t ∈ Icc 0 T, f t = lambdaCLE hq hherm hpos (fv t))
    (u : ℝ → HalfLineL2 n) :
    IsAlphaSolutionOn hq hherm hpos T f u ↔ IsAlphaVSolutionOn hq T fv u := by
  constructor
  · rintro ⟨hu, u', u'', hc, hd1, hd2, hode, h0, h0', hbc⟩
    refine ⟨hu, u', u'', hc, hd1, hd2, fun t ht ↦ halfLineL2_add_eq_zero_iff.mp (hode t ht),
      h0, h0', fun t ht ↦ ?_⟩
    have hEq := hbc t ht
    rw [Gamma1_eq_lambdaCLE_evalZero, hf t ht] at hEq
    exact (lambdaCLE hq hherm hpos).injective hEq
  · rintro ⟨hu, u', u'', hc, hd1, hd2, hode, h0, h0', hbc⟩
    refine ⟨hu, u', u'', hc, hd1, hd2, fun t ht ↦ halfLineL2_add_eq_zero_iff.mpr (hode t ht),
      h0, h0', fun t ht ↦ ?_⟩
    rw [Gamma1_eq_lambdaCLE_evalZero, hbc t ht, hf t ht]

/-- **Energy uniqueness for $\alpha^T$**: any two solutions of `IsAlphaSolutionOn` on $[0, T]$
with the same boundary control $f$ coincide at every $t \in [0, T]$. -/
theorem isAlphaSolutionOn_unique (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (T : ℝ)
    {f : ℝ → kerLMax hq} {u₁ u₂ : ℝ → HalfLineL2 n}
    (h₁ : IsAlphaSolutionOn hq hherm hpos T f u₁)
    (h₂ : IsAlphaSolutionOn hq hherm hpos T f u₂) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t := by
  rcases h₁ with ⟨hu₁, u₁', u₁'', hc₁, hd1₁, hd2₁, hode₁, h0₁, h0'₁, hbc₁⟩
  rcases h₂ with ⟨hu₂, u₂', u₂'', hc₂, hd1₂, hd2₂, hode₂, h0₂, h0'₂, hbc₂⟩
  let R := friedrichsInv hq hherm hpos
  let RL : HalfLineL2 n →L[ℝ] HalfLineL2 n := R.restrictScalars ℝ
  let w : ℝ → HalfLineL2 n := fun t ↦ u₁ t - u₂ t
  let w' : ℝ → HalfLineL2 n := fun t ↦ u₁' t - u₂' t
  let w'' : ℝ → HalfLineL2 n := fun t ↦ u₁'' t - u₂'' t
  let z : ℝ → HalfLineL2 n := fun t ↦ R (w' t)
  let E : ℝ → ℝ := fun t ↦ (⟪z t, z t⟫_ℂ).re + (⟪R (w t), w t⟫_ℂ).re
  have hw_dom : ∀ t ∈ Icc 0 T, w t ∈ (LMaxOp hq).domain :=
    fun t ht ↦ (LMaxOp hq).domain.sub_mem (hu₁ t ht) (hu₂ t ht)
  have hw_R : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      R (LMaxOp hq ⟨w t, hw_dom t ht⟩) = w t := fun t ht ↦ by
    apply friedrichsInv_LMaxOp_eq_of_Gamma1_eq_zero hq hherm hpos
    change Gamma1 hq hherm hpos (⟨u₁ t, hu₁ t ht⟩ - ⟨u₂ t, hu₂ t ht⟩) = 0
    rw [map_sub, hbc₁ t ht, hbc₂ t ht, sub_self]
  have hw_ode : ∀ (t : ℝ) (ht : t ∈ Ioo 0 T), R (w'' t) = -w t := fun t ht ↦ by
    have htIcc := Ioo_subset_Icc_self ht
    have hL : LMaxOp hq ⟨w t, hw_dom t htIcc⟩ = -w'' t := by
      change LMaxOp hq (⟨u₁ t, hu₁ t htIcc⟩ - ⟨u₂ t, hu₂ t htIcc⟩) = -(u₁'' t - u₂'' t)
      have h1 := eq_neg_of_add_eq_zero_right (hode₁ t ht)
      have h2 := eq_neg_of_add_eq_zero_right (hode₂ t ht)
      rw [LinearPMap.map_sub, h1, h2]
      abel
    have hR := hw_R t htIcc
    rw [hL, map_neg] at hR
    exact neg_eq_iff_eq_neg.mp hR
  have hw_derivWithin : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (w' t) (Icc 0 T) t :=
    fun t ht ↦ (hd1₁ t ht).sub (hd1₂ t ht)
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    fun t ht ↦ (hw_derivWithin t ht).continuousWithinAt
  have hw'_cont : ContinuousOn w' (Icc 0 T) := hc₁.sub hc₂
  have hz_cont : ContinuousOn z (Icc 0 T) := R.continuous.comp_continuousOn hw'_cont
  have hRw_cont : ContinuousOn (fun t ↦ R (w t)) (Icc 0 T) :=
    R.continuous.comp_continuousOn hw_cont
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    (Complex.reCLM.continuous.comp_continuousOn (hz_cont.inner hz_cont)).add
      (Complex.reCLM.continuous.comp_continuousOn (hRw_cont.inner hw_cont))
  have hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E 0 t := fun t ht ↦ by
    have hwd : HasDerivAt w (w' t) t :=
      (hw_derivWithin t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hRwd : HasDerivAt (fun s ↦ R (w s)) (R (w' t)) t :=
      RL.hasFDerivAt.comp_hasDerivAt t hwd
    have hw'd : HasDerivAt w' (w'' t) t := (hd2₁ t ht).sub (hd2₂ t ht)
    have hzd : HasDerivAt z (-w t) t := by
      rw [← hw_ode t ht]
      exact RL.hasFDerivAt.comp_hasDerivAt t hw'd
    have hd_z : HasDerivAt (fun s ↦ (⟪z s, z s⟫_ℂ).re) ((⟪z t, -w t⟫_ℂ + ⟪-w t, z t⟫_ℂ).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hzd.inner ℂ hzd)
    have hd_w : HasDerivAt (fun s ↦ (⟪R (w s), w s⟫_ℂ).re)
        ((⟪R (w t), w' t⟫_ℂ + ⟪R (w' t), w t⟫_ℂ).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hRwd.inner ℂ hwd)
    refine (hd_z.add hd_w).congr_deriv ?_
    have hsym := inner_friedrichsInv_left hq hherm hpos (w t) (w' t)
    change (⟪R (w' t), -w t⟫_ℂ + ⟪-w t, R (w' t)⟫_ℂ).re +
      (⟪R (w t), w' t⟫_ℂ + ⟪R (w' t), w t⟫_ℂ).re = 0
    rw [inner_neg_right, inner_neg_left, hsym]
    simp [Complex.neg_re]
    ring
  intro t ht
  have hE0 : E 0 = 0 := by
    simp [E, z, w, w', h0₁, h0₂, h0'₁, h0'₂]
  have hEt : E t = 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hE0
    · obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ (0 : ℝ)) ht_pos
        (hE_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hE_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      have hdiv : E t / t = 0 := by
        simpa [hE0] using hc_eq.symm
      exact (div_eq_zero_iff.mp hdiv).resolve_right ht_pos.ne'
  obtain ⟨hγ_pos, hγ_lb⟩ := LFriedrichs_hasLowerBound_pos hq hherm hpos
  let xF : (LFriedrichs hq hherm hpos).domain :=
    ⟨R (w t), friedrichsInv_mem_domain hq hherm hpos (w t)⟩
  have hlb : Classical.choose hpos * ‖R (w t)‖ ^ 2 ≤ (⟪R (w t), w t⟫_ℂ).re := by
    have h1 := hγ_lb xF
    rw [LFriedrichs_friedrichsInv] at h1
    simpa only [RCLike.re_to_complex] using h1
  have hz_nonneg : 0 ≤ (⟪z t, z t⟫_ℂ).re := by
    have h1 : (⟪z t, z t⟫_ℂ).re = ‖z t‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (z t)
    rw [h1]
    exact sq_nonneg _
  have hnorm_le : ‖R (w t)‖ ^ 2 ≤ 0 := by
    have hmul_le : Classical.choose hpos * ‖R (w t)‖ ^ 2 ≤ 0 := by
      change (⟪z t, z t⟫_ℂ).re + (⟪R (w t), w t⟫_ℂ).re = 0 at hEt
      linarith
    nlinarith
  have hRw_zero : R (w t) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _)))
  have hw_zero : w t = 0 :=
    friedrichsInv_injective hq hherm hpos (hRw_zero.trans (map_zero R).symm)
  exact sub_eq_zero.mp hw_zero

/-- **Energy uniqueness for $\alpha^T_{\mathrm{v}}$**: any two solutions of `IsAlphaVSolutionOn`
on $[0, T]$ with the same Dirichlet boundary control $f_{\mathrm{v}}$ coincide on $[0, T]$. -/
theorem isAlphaVSolutionOn_unique (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (T : ℝ)
    {fv : ℝ → Vec n} {u₁ u₂ : ℝ → HalfLineL2 n}
    (h₁ : IsAlphaVSolutionOn hq T fv u₁)
    (h₂ : IsAlphaVSolutionOn hq T fv u₂) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t := by
  let f : ℝ → kerLMax hq := fun t ↦ lambdaCLE hq hherm hpos (fv t)
  exact isAlphaSolutionOn_unique hq hherm hpos T
    ((isAlphaSolutionOn_iff_isAlphaVSolutionOn hq hherm hpos T (fun _ _ ↦ rfl) u₁).mpr h₁)
    ((isAlphaSolutionOn_iff_isAlphaVSolutionOn hq hherm hpos T (fun _ _ ↦ rfl) u₂).mpr h₂)

end Papers.arxiv_2503_09397
