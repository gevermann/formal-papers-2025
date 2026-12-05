module

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2509_19520.Defs

import Papers.arxiv_2509_19520.MainTheorem
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Linear Interaction Characterization and Spatially Homogeneous ODE Comparison

This module formalizes the linear-interaction specialization and the spatially homogeneous ordinary
differential equation comparison for the cubed-Laplacian convection-diffusion-reaction system in
Messoud Efendiev and Vitali Vougalter (`arXiv:2509.19520v1`):

1. **Linear interaction characterization**: when the reaction map is linear, $F(u) = L u$ for a
   constant matrix $L \in M_N(\mathbb{R})$, the boundary quasi-nonpositivity condition
   `Papers.«arxiv-2509.19520».IsQuasiNonpos (fun u ↦ L.toEuclideanLin u)` holds if and only if $-L$
   is a Metzler (essentially nonnegative) matrix, i.e., $L$ is essentially nonpositive
   ($L_{i,j} \le 0$ for all $i \ne j$). Combining this equivalence with the main theorem yields
   necessary conditions for nonnegativity preservation under linear reaction $F(u) = L u$ in both
   $L^2$ and classical settings.
2. **Spatially homogeneous ODE comparison**: on spatially constant profiles, the cubed-Laplacian
   convection-diffusion-reaction PDE reduces to the autonomous ordinary differential equation
   $u'(t) = -F(u(t))$ on $[0, \infty)$. Every solution of $u'(t) = -F(u(t))$ lifts to a spatially
   constant classical solution of the PDE
   (`Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`), existence of
   nonnegative global ODE trajectories from `ODE.nonnegOrthant (Fin N)` forces
   `Papers.«arxiv-2509.19520».IsQuasiNonpos F` (witnessed on $\mathbb{R}^2$ by a non-diagonal
   Metzler cooperative matrix exponential), and conversely for
   $F \in C^1(\mathbb{R}^N, \mathbb{R}^N)$, `Papers.«arxiv-2509.19520».IsQuasiNonpos F` guarantees
   forward invariance of `ODE.nonnegOrthant (Fin N)` along every homogeneous ODE trajectory on
   $[0, \infty)$.

## Main declarations

* `Papers.«arxiv-2509.19520».isQuasiNonpos_toEuclideanLin_iff_offDiag_nonpos`,
  `Papers.«arxiv-2509.19520».isQuasiNonpos_toEuclideanLin_iff`:
  equivalence between `Papers.«arxiv-2509.19520».IsQuasiNonpos (fun u ↦ L.toEuclideanLin u)`,
  off-diagonal nonpositivity $\forall i \ne j,\; L_{i,j} \le 0$, and `(-L).IsMetzler`.
* `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_linear_l2`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_linear_classical`:
  necessary conditions for nonnegativity preservation ($A$ diagonal, all $\Gamma^i$ diagonal,
  $-L$ Metzler, and $L_{i,j} \le 0$ for $i \ne j$) when $F(u) = L u$.
* `Papers.«arxiv-2509.19520».IsHomogeneousODESolution`,
  `Papers.«arxiv-2509.19520».isHomogeneousODESolution_def`,
  `Papers.«arxiv-2509.19520».isHomogeneousODESolution_iff`,
  `Papers.«arxiv-2509.19520».IsHomogeneousODESolution.init_eq`,
  `Papers.«arxiv-2509.19520».IsHomogeneousODESolution.hasDerivWithinAt`,
  `Papers.«arxiv-2509.19520».IsHomogeneousODESolution.continuousOn_Ici`,
  `Papers.«arxiv-2509.19520».isHomogeneousODESolution_zero`:
  spatially homogeneous ODE solution predicate $u(0) = u_0$, $u'(t) = -F(u(t))$ along $[0, \infty)$.
* `Papers.«arxiv-2509.19520».cubedLaplacianRHS_const`,
  `Papers.«arxiv-2509.19520».isClassicalCubedLaplacianSolution_const_of_isHomogeneousODESolution`:
  reduction of `Papers.«arxiv-2509.19520».cubedLaplacianRHS` on spatially constant profiles to
  $-F(c)$ and embedding of spatially homogeneous ODE solutions into
  `Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`.
* `Papers.«arxiv-2509.19520».isQuasiNonpos_of_homogeneousODE_nonneg`,
  `Papers.«arxiv-2509.19520».exists_nontrivial_homogeneousODE_nonneg_system`: necessity of
  `Papers.«arxiv-2509.19520».IsQuasiNonpos F` for existence of nonnegative homogeneous ODE
  solutions on $[0, \infty)$ from nonnegative initial data, together with a concrete $2 \times 2$
  non-diagonal cooperative witness.
* `Papers.«arxiv-2509.19520».mem_nonnegOrthant_of_isHomogeneousODESolution`: forward invariance of
  `ODE.nonnegOrthant (Fin N)` on $[0, \infty)$ for $C^1$ reaction fields satisfying
  `Papers.«arxiv-2509.19520».IsQuasiNonpos F`.

## Source correspondence

* `bioc.tex`, Remark 1 (lines 270–275):
  `Papers.«arxiv-2509.19520».isQuasiNonpos_toEuclideanLin_iff_offDiag_nonpos`,
  `Papers.«arxiv-2509.19520».isQuasiNonpos_toEuclideanLin_iff`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_linear_l2`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_linear_classical`.
* `bioc.tex`, Remark 2 (lines 279–284):
  `Papers.«arxiv-2509.19520».IsHomogeneousODESolution`,
  `Papers.«arxiv-2509.19520».isHomogeneousODESolution_def`,
  `Papers.«arxiv-2509.19520».isHomogeneousODESolution_iff`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_const`,
  `Papers.«arxiv-2509.19520».isClassicalCubedLaplacianSolution_const_of_isHomogeneousODESolution`,
  `Papers.«arxiv-2509.19520».isQuasiNonpos_of_homogeneousODE_nonneg`,
  `Papers.«arxiv-2509.19520».exists_nontrivial_homogeneousODE_nonneg_system`,
  `Papers.«arxiv-2509.19520».mem_nonnegOrthant_of_isHomogeneousODESolution`.
-/

public section

namespace Papers.arxiv_2509_19520

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

/-!
## 1. Linear Interaction Term $F(u) = L u$ and Essentially Nonpositive Matrices
-/

section LinearInteraction

/-- A linear reaction map $u \mapsto L u$ on $\mathbb{R}^N$ satisfies
`Papers.«arxiv-2509.19520».IsQuasiNonpos` if and
only if $L$ is essentially nonpositive, i.e., every off-diagonal entry satisfies $L_{i,j} \le 0$
for $i \ne j$. -/
theorem isQuasiNonpos_toEuclideanLin_iff_offDiag_nonpos {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) :
    IsQuasiNonpos (fun u ↦ L.toEuclideanLin u) ↔
      ∀ i j : Fin N, i ≠ j → L i j ≤ 0 := by
  refine ⟨fun hL i j hij ↦ ?_, fun hOff ↦ ?_⟩
  · let s : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
    have hs_nonneg : ∀ l : Fin N, l ≠ i → 0 ≤ s l := by
      intro l _
      by_cases hlj : l = j
      · subst hlj
        simp [s]
      · simp [s, hlj]
    have hsi : s i = 0 := by
      simp [s, hij]
    have hval : (L.toEuclideanLin s) i ≤ 0 := hL.apply_nonpos hs_nonneg hsi
    have heval : (L.toEuclideanLin s) i = L i j := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
      simp [s]
    rwa [heval] at hval
  · rw [isQuasiNonpos_iff]
    intro k s hs hsk
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp [hsk]
    · exact mul_nonpos_of_nonpos_of_nonneg (hOff k j (Ne.symm hjk)) (hs j hjk)

/-- A linear reaction map $u \mapsto L u$ on $\mathbb{R}^N$ satisfies
`Papers.«arxiv-2509.19520».IsQuasiNonpos` if and
only if $-L$ is a Metzler (essentially nonnegative) matrix. -/
theorem isQuasiNonpos_toEuclideanLin_iff {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) :
    IsQuasiNonpos (fun u ↦ L.toEuclideanLin u) ↔ (-L).IsMetzler := by
  rw [isQuasiNonpos_toEuclideanLin_iff_offDiag_nonpos, Matrix.isMetzler_iff]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  simp

/-- **Necessary condition for nonnegativity preservation with linear interaction ($L^2$
solutions).** Combining Theorem 1 and Remark 1 (`bioc.tex`, lines 248–275), if $F(u) = L u$ for a
constant matrix $L \in M_N(\mathbb{R})$ and every nonnegative $C_c^\infty$ initial profile admits an
almost-everywhere nonnegative $L^2$ cubed-Laplacian solution on $[0, \infty)$, then $A$ and all
$\Gamma^i$ are diagonal, $-L$ is Metzler, and $L_{i,j} \le 0$ for all $i \ne j$. -/
theorem nonnegativity_preservation_necessary_linear_l2 {d N : ℕ} [NeZero d]
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {L : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsMetzler)
    (h_pres : ∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ → (∀ x k, 0 ≤ u₀ x k) →
      ∃ u, IsL2CubedLaplacianSolution A Γ (fun y ↦ L.toEuclideanLin y) u₀ u ∧
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ x ∂MeasureTheory.volume, ∀ k : Fin N, 0 ≤ u t x k) :
    A.IsDiag ∧ (∀ i : Fin d, (Γ i).IsDiag) ∧ (-L).IsMetzler ∧ ∀ i j : Fin N, i ≠ j → L i j ≤ 0 := by
  have hF : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ L.toEuclideanLin y) :=
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) L).contDiff
  obtain ⟨hA_diag, hΓ_diag, hq⟩ := nonnegativity_preservation_necessary_l2 hF hA h_pres
  exact ⟨hA_diag, hΓ_diag, (isQuasiNonpos_toEuclideanLin_iff L).mp hq,
    (isQuasiNonpos_toEuclideanLin_iff_offDiag_nonpos L).mp hq⟩

/-- **Necessary condition for nonnegativity preservation with linear interaction (classical
solutions).** Combining Theorem 1 and Remark 1 (`bioc.tex`, lines 248–275), if $F(u) = L u$ for a
constant matrix $L \in M_N(\mathbb{R})$ and every nonnegative $C_c^\infty$ initial profile admits a
pointwise-nonnegative classical cubed-Laplacian solution on $[0, \infty)$, then $A$ and all
$\Gamma^i$ are diagonal, $-L$ is Metzler, and $L_{i,j} \le 0$ for all $i \ne j$. -/
theorem nonnegativity_preservation_necessary_linear_classical {d N : ℕ} [NeZero d]
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {L : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsMetzler)
    (h_pres : ∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ → (∀ x k, 0 ≤ u₀ x k) →
      ∃ u, IsClassicalCubedLaplacianSolution A Γ (fun y ↦ L.toEuclideanLin y) u₀ u ∧
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ x k, 0 ≤ u t x k) :
    A.IsDiag ∧ (∀ i : Fin d, (Γ i).IsDiag) ∧ (-L).IsMetzler ∧ ∀ i j : Fin N, i ≠ j → L i j ≤ 0 := by
  have hF : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ L.toEuclideanLin y) :=
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) L).contDiff
  obtain ⟨hA_diag, hΓ_diag, hq⟩ := nonnegativity_preservation_necessary_classical hF hA h_pres
  exact ⟨hA_diag, hΓ_diag, (isQuasiNonpos_toEuclideanLin_iff L).mp hq,
    (isQuasiNonpos_toEuclideanLin_iff_offDiag_nonpos L).mp hq⟩

end LinearInteraction

/-!
## 2. Spatially Homogeneous ODE $u'(t) = -F(u(t))$ and Cone Invariance
-/

section HomogeneousODE

/-- A curve $u : \mathbb{R} \to \mathbb{R}^N$ is a solution on $[0, \infty)$ of the spatially
homogeneous reaction ordinary differential equation $u'(t) = -F(u(t))$ with initial value $u_0$ if
$u(0) = u_0$ and $u$ has within-ray derivative $-F(u(t))$ along $[0, \infty)$ at every $t \ge 0$. -/
def IsHomogeneousODESolution {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u₀ : EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (-F (u t)) (Set.Ici (0 : ℝ)) t

/-- Definitional expansion of `Papers.«arxiv-2509.19520».IsHomogeneousODESolution`. -/
theorem isHomogeneousODESolution_def {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u₀ : EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsHomogeneousODESolution F u₀ u ↔
      u 0 = u₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (-F (u t)) (Set.Ici (0 : ℝ)) t := by
  rfl

/-- Logical characterization of `Papers.«arxiv-2509.19520».IsHomogeneousODESolution`. -/
@[simp, grind =]
theorem isHomogeneousODESolution_iff {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsHomogeneousODESolution F u₀ u ↔
      u 0 = u₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (-F (u t)) (Set.Ici (0 : ℝ)) t := by
  rfl

/-- Extract the initial-value identity $u(0) = u_0$ from
`Papers.«arxiv-2509.19520».IsHomogeneousODESolution`. -/
theorem IsHomogeneousODESolution.init_eq {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsHomogeneousODESolution F u₀ u) :
    u 0 = u₀ := by
  exact hu.1

/-- Extract the within-ray derivative relation $u'(t) = -F(u(t))$ along $[0, \infty)$ from
`Papers.«arxiv-2509.19520».IsHomogeneousODESolution`. -/
theorem IsHomogeneousODESolution.hasDerivWithinAt {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsHomogeneousODESolution F u₀ u) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt u (-F (u t)) (Set.Ici (0 : ℝ)) t := by
  exact hu.2 t ht

/-- Every homogeneous ODE solution on $[0, \infty)$ is continuous on $[0, \infty)$. -/
theorem IsHomogeneousODESolution.continuousOn_Ici {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsHomogeneousODESolution F u₀ u) :
    ContinuousOn u (Set.Ici (0 : ℝ)) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt

/-- Equilibrium witness: whenever $F(0) = 0$, the identically zero curve solves $u'(t) = -F(u(t))$
on $[0, \infty)$ with initial datum $0$. -/
theorem isHomogeneousODESolution_zero {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF : F 0 = 0) :
    IsHomogeneousODESolution F 0 0 := by
  refine ⟨rfl, fun t _ ↦ ?_⟩
  rw [Pi.zero_apply, hF, neg_zero]
  exact hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin N))

/-- On a spatially constant profile $x \mapsto c$, both the cubed Laplacian and all first-order
convective derivatives vanish, so `Papers.«arxiv-2509.19520».cubedLaplacianRHS` reduces to $-F(c)$.
-/
theorem cubedLaplacianRHS_const {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin d)) :
    cubedLaplacianRHS A Γ F (fun _ ↦ c) x = -F c := by
  have hlap :
      InnerProductSpace.iteratedLaplacian 3 (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
    rw [InnerProductSpace.iteratedLaplacian_const (by omega : 1 ≤ 3) c, Pi.zero_apply]
  have hcd (i : Fin d) :
      TauCeti.coordinateDeriv [i] (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
    rw [TauCeti.coordinateDeriv_const c (List.cons_ne_nil i []), Pi.zero_apply]
  simp [cubedLaplacianRHS_apply, hlap, hcd]

/-- Every solution $u$ of the spatially homogeneous ODE $u'(t) = -F(u(t))$ on $[0, \infty)$ lifts to
a spatially constant classical solution $(t, x) \mapsto u(t)$ of the cubed-Laplacian
convection-diffusion-reaction system for arbitrary diffusion matrix $A$ and convection matrices
$\Gamma$. -/
theorem isClassicalCubedLaplacianSolution_const_of_isHomogeneousODESolution {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsHomogeneousODESolution F u₀ u) :
    IsClassicalCubedLaplacianSolution A Γ F
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ u₀)
      (fun t (_ : EuclideanSpace ℝ (Fin d)) ↦ u t) := by
  rw [isClassicalCubedLaplacianSolution_iff]
  refine ⟨funext fun _ ↦ hu.init_eq, fun _ _ ↦ contDiff_const, fun t ht x ↦ ?_⟩
  simpa only [cubedLaplacianRHS_const] using hu.hasDerivWithinAt ht

/-- **Necessity of `Papers.«arxiv-2509.19520».IsQuasiNonpos F` for the spatially homogeneous ODE**:
if for every initial
vector $u_0$ in the nonnegative orthant there exists a solution $u$ of $u'(t) = -F(u(t))$ on
$[0, \infty)$ remaining in the nonnegative orthant for all $t \ge 0$, then $F$ satisfies
`Papers.«arxiv-2509.19520».IsQuasiNonpos`. -/
theorem isQuasiNonpos_of_homogeneousODE_nonneg {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hinv : ∀ u₀ ∈ ODE.nonnegOrthant (Fin N),
      ∃ u : ℝ → EuclideanSpace ℝ (Fin N),
        IsHomogeneousODESolution F u₀ u ∧
        ∀ t ∈ Set.Ici (0 : ℝ), u t ∈ ODE.nonnegOrthant (Fin N)) :
    IsQuasiNonpos F := by
  rw [isQuasiNonpos_iff]
  intro k s hs hsk
  have hs_orth : s ∈ ODE.nonnegOrthant (Fin N) := by
    rw [ODE.mem_nonnegOrthant_iff]
    intro l
    by_cases hlk : l = k
    · subst hlk
      exact hsk ▸ le_rfl
    · exact hs l hlk
  obtain ⟨u, hu_sol, hu_orth⟩ := hinv s hs_orth
  let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hderiv0 : HasDerivWithinAt (fun t ↦ u t k) ((-F s) k) (Set.Ici (0 : ℝ)) 0 := by
    have hu0 := hu_sol.hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ))
    rw [hu_sol.init_eq] at hu0
    exact pk.hasFDerivAt.comp_hasDerivWithinAt 0 hu0
  have hdiff_set : Set.Ici (0 : ℝ) \ {(0 : ℝ)} = Set.Ioi (0 : ℝ) := by
    ext t
    simp [lt_iff_le_and_ne, eq_comm]
  have hslope : Tendsto (slope (fun t ↦ u t k) 0) (𝓝[>] (0 : ℝ)) (𝓝 ((-F s) k)) := by
    simpa only [hdiff_set] using hasDerivWithinAt_iff_tendsto_slope.mp hderiv0
  have hnonneg : 0 ≤ (-F s) k := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hut : 0 ≤ u t k := ODE.mem_nonnegOrthant_iff.mp (hu_orth t ht_pos.le) k
    have hu0k : u 0 k = 0 := by rw [hu_sol.init_eq, hsk]
    simpa [slope, hu0k, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht_pos.le) hut
  simpa using hnonneg

/-- Helper: the closed hypercube `ODE.boxCube (Fin N) l r` is compact in
`EuclideanSpace ℝ (Fin N)`. -/
private theorem isCompact_boxCube {N : ℕ} (l r : ℝ) :
    IsCompact (ODE.boxCube (Fin N) l r) := by
  refine Metric.isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin N) l r) ?_
  let M : ℝ := max |l| |r|
  have hM : 0 ≤ M := le_trans (abs_nonneg l) (le_max_left _ _)
  refine isBounded_iff_forall_norm_le.mpr ⟨(N : ℝ) * M, fun y hy ↦ ?_⟩
  have hNM : 0 ≤ (N : ℝ) * M := mul_nonneg (Nat.cast_nonneg N) hM
  rw [← sq_le_sq₀ (norm_nonneg y) hNM, EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : Fin N, y i ^ 2 ≤ ∑ _ : Fin N, M ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi := ODE.mem_boxCube_iff.mp hy i
    have habs : |y i| ≤ M := abs_le.mpr
      ⟨le_trans (neg_le_neg (le_max_left |l| |r|)) (le_trans (neg_abs_le l) hyi.1),
       le_trans hyi.2 (le_trans (le_abs_self r) (le_max_right |l| |r|))⟩
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr habs
  refine hsum.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hnat : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_right hNsq (sq_nonneg M)

/-- **Sufficiency of `Papers.«arxiv-2509.19520».IsQuasiNonpos F` for the spatially homogeneous ODE**
(Kamke–Müller orthant
invariance): if $F : \mathbb{R}^N \to \mathbb{R}^N$ is $C^1$ and satisfies
`Papers.«arxiv-2509.19520».IsQuasiNonpos F`,
then every solution $u$ of $u'(t) = -F(u(t))$ on $[0, \infty)$ starting at
$u_0 \in \mathrm{nonnegOrthant}$ remains in $\mathrm{nonnegOrthant}$ for all $t \ge 0$. -/
theorem mem_nonnegOrthant_of_isHomogeneousODESolution {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) (hq : IsQuasiNonpos F)
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin N))
    (hu : IsHomogeneousODESolution F u₀ u) :
    ∀ t ∈ Set.Ici (0 : ℝ), u t ∈ ODE.nonnegOrthant (Fin N) := by
  intro T hT
  rcases eq_or_lt_of_le (show 0 ≤ T from hT) with rfl | hT_pos
  · exact hu.init_eq ▸ hu₀
  · have hu_cont : ContinuousOn u (Icc 0 T) :=
      hu.continuousOn_Ici.mono Icc_subset_Ici_self
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
    let R : ℝ := max B 0 + 1
    have hR0 : 0 ≤ R := by positivity
    have hR : -R ≤ R := by linarith
    have hu_box : ∀ s ∈ Icc 0 T, u s ∈ ODE.boxCube (Fin N) (-R) R := by
      intro s hs
      rw [ODE.mem_boxCube_iff]
      intro i
      have hnorm : |u s i| ≤ B := by
        calc |u s i| = ‖u s i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖u s‖ := PiLp.norm_apply_le (u s) i
          _ ≤ B := hB s hs
      have hBR : B ≤ R := by
        dsimp only [R]
        linarith [le_max_left B 0]
      exact abs_le.mp (hnorm.trans hBR)
    obtain ⟨K, hK_lip⟩ :=
      hF.neg.contDiffOn.exists_lipschitzOnWith one_ne_zero
        (ODE.convex_boxCube (Fin N) (-R) R) (isCompact_boxCube (-R) R)
    let v : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun _ y ↦ -F (ODE.clampCube hR y)
    have hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (v s (u s)) s := by
      intro s hs
      have hd : HasDerivAt u (-F (u s)) s :=
        (hu.hasDerivWithinAt hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      have hclamp : v s (u s) = -F (u s) := by
        dsimp only [v]
        rw [ODE.clampCube_eq_self hR (hu_box s (Ioo_subset_Icc_self hs))]
      exact hclamp.symm ▸ hd
    have hv_lip : ∀ s ∈ Ioo 0 T, ∀ y z, ‖v s y - v s z‖ ≤ (K : ℝ) * ‖y - z‖ := by
      intro _ _ y z
      have h1 := hK_lip.norm_sub_le (ODE.clampCube_mem_boxCube hR y)
        (ODE.clampCube_mem_boxCube hR z)
      have h2 : ‖ODE.clampCube hR y - ODE.clampCube hR z‖ ≤ ‖y - z‖ := by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
          (ODE.lipschitzWith_one_clampCube hR).dist_le_mul y z
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
    have hv_inward :
        ∀ s ∈ Ioo 0 T, ∀ y ∈ ODE.nonnegOrthant (Fin N), ∀ i, y i = 0 → 0 ≤ v s y i := by
      intro _ _ y hy i hyi
      let z : EuclideanSpace ℝ (Fin N) := ODE.clampCube hR y
      have hzi : z i = 0 := by
        change ODE.clampCube hR y i = 0
        rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem hR ⟨by linarith, hR0⟩]
      have hzl : ∀ l : Fin N, l ≠ i → 0 ≤ z l := by
        intro l _
        change 0 ≤ ODE.clampCube hR y l
        rw [ODE.clampCube_apply, Set.coe_projIcc]
        exact le_trans (le_min hR0 (ODE.mem_nonnegOrthant_iff.mp hy l)) (le_max_right _ _)
      have hFz : F z i ≤ 0 := hq.apply_nonpos hzl hzi
      simpa [v, z] using hFz
    exact ODE.mem_nonnegOrthant_of_inward hu_cont hu_deriv (hu.init_eq ▸ hu₀)
      hv_lip hv_inward T ⟨hT_pos.le, le_rfl⟩

/-- Commutation of `Matrix.toEuclideanCLM` with `NormedSpace.exp`. -/
private lemma toEuclideanCLM_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_clm : Summable (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (e A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (e A)
  have hhas_mat : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • A ^ k)
      (e.symm (∑' k : ℕ, (k.factorial⁻¹ : ℝ) • (e A) ^ k)) := by
    have h := hsum_clm.hasSum.map e.symm.toAddMonoidHom Matrix.continuous_toEuclideanCLM_symm
    refine h.congr_fun fun k ↦ ?_
    change (k.factorial⁻¹ : ℝ) • A ^ k = e.symm ((k.factorial⁻¹ : ℝ) • (e A) ^ k)
    rw [map_smul, map_pow, e.symm_apply_apply]
  rw [hhas_mat.tsum_eq, e.apply_symm_apply]

/-- Non-degenerate $N = 2$ non-vacuity witness for
`Papers.«arxiv-2509.19520».isQuasiNonpos_of_homogeneousODE_nonneg`: the cooperative matrix
$L = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$ is non-diagonal with $-L$ Metzler, induces a
nonzero $C^1$ linear vector field $y \mapsto L y$, and generates explicit global trajectories
$u(t) = \exp(-t L) u_0$ solving $u'(t) = -L u(t)$ while preserving `ODE.nonnegOrthant (Fin 2)` on
$[0, \infty)$. -/
theorem exists_nontrivial_homogeneousODE_nonneg_system :
    ∃ (L : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ L.IsDiag ∧
      (-L).IsMetzler ∧
      ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin y) ∧
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin y) ≠ 0 ∧
      ∀ u₀ ∈ ODE.nonnegOrthant (Fin 2),
        ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
          IsHomogeneousODESolution (fun y ↦ L.toEuclideanLin y) u₀ u ∧
          ∀ t ∈ Set.Ici (0 : ℝ), u t ∈ ODE.nonnegOrthant (Fin 2) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1
  have hL_not_diag : ¬ L.IsDiag := by
    intro h
    have h01 : L 0 1 = 0 := h (by decide)
    simp [L] at h01
  have hL_metzler : (-L).IsMetzler := by
    rw [Matrix.isMetzler_iff]
    intro i j hij
    simp [L, hij]
  have hL_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin y) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) L).contDiff
  have hL_ne : (fun y : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin y) ≠ 0 := by
    intro h
    have h0 : L.toEuclideanLin (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := by
      have := congrFun h (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      simp [this]
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply,
      Fin.sum_univ_two] at h0
    simp [L] at h0
  refine ⟨L, hL_not_diag, hL_metzler, hL_cd, hL_ne, fun u₀ hu₀ ↦ ?_⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (NormedSpace.exp ((-t) • L)).toEuclideanLin u₀
  refine ⟨u, ?_, ?_⟩
  · rw [isHomogeneousODESolution_iff]
    refine ⟨by simp [u], fun t _ ↦ ?_⟩
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) L
    let E : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ NormedSpace.exp (s • (-T))
    have hu_eq : u = fun s ↦ E s u₀ := by
      funext s
      have hmat : (-s) • L = s • (-L) := by rw [neg_smul, smul_neg]
      dsimp only [u, E, T]
      rw [hmat, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), toEuclideanCLM_exp, map_smul, map_neg]
    have hE : HasDerivAt E ((-T) * E t) t := hasDerivAt_exp_smul_const' (-T) t
    have hderiv : HasDerivAt (fun s ↦ E s u₀) (((-T) * E t) u₀) t := by
      simpa using hE.clm_apply (hasDerivAt_const t u₀)
    have hrhs : ((-T) * E t) u₀ = -L.toEuclideanLin (u t) := by
      rw [hu_eq]
      simp [T, E]
    rw [← hrhs, hu_eq]
    exact hderiv.hasDerivWithinAt
  · intro t ht
    rw [ODE.mem_nonnegOrthant_iff]
    intro k
    have hexp :=
      (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg (-L)).mp hL_metzler t ht u₀.ofLp
        (fun j ↦ ODE.mem_nonnegOrthant_iff.mp hu₀ j) k
    have hsmul : (-t) • L = t • (-L) := by rw [neg_smul, smul_neg]
    simp only [u, Matrix.toLpLin_apply, hsmul]
    exact hexp

end HomogeneousODE

end Papers.arxiv_2509_19520
