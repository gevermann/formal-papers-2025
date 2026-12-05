module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Carlo Fischione,
   "Decentralized Fairness Aware Multi Task Federated Learning for VR Network", arXiv:2512.02513
   (v1), https://arxiv.org/abs/2512.02513. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02513.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Decentralized Fairness-Aware Multi-Task Federated Learning: Optimization and Algorithm

Formalization of the regularized empirical PAC minimization problem, generalized discrepancy
subgradient, Euclidean simplex projection, and Decentralized Multi-Task Federated Learning (DMTFL)
algorithm from Tharakan and Fischione, *Decentralized Fairness Aware Multi Task Federated Learning
for VR Network* (`arXiv:2512.02513v1`), Section III-A (`main.tex` lines 286–364).

## Main declarations

* `Papers.arxiv_2512_02513.euclNorm`, `Papers.arxiv_2512_02513.regSurrogateObjective`,
  `Papers.arxiv_2512_02513.empWeightedCrossLoss_add_penalty_le_regSurrogateObjective`
* `Papers.arxiv_2512_02513.empDiscrepancySubgrad`,
  `Papers.arxiv_2512_02513.hasFDerivAt_empBsDiscrepancy_of_gt`,
  `Papers.arxiv_2512_02513.hasFDerivAt_empBsDiscrepancy_of_lt`,
  `Papers.arxiv_2512_02513.empDiscrepancySubgrad_subgradient_of_eq`
* `Papers.arxiv_2512_02513.isClosed_simplexSet`, `Papers.arxiv_2512_02513.convex_simplexSet`,
  `Papers.arxiv_2512_02513.simplexProj`, `Papers.arxiv_2512_02513.simplexProj_mem`,
  `Papers.arxiv_2512_02513.simplexProj_eq_self`
* `Papers.arxiv_2512_02513.DmtflState`, `Papers.arxiv_2512_02513.dmtflInnerStep`,
  `Papers.arxiv_2512_02513.dmtflOuterStep`, `Papers.arxiv_2512_02513.dmtflRun`,
  `Papers.arxiv_2512_02513.isMixingMatrix_dmtflOuterStep`,
  `Papers.arxiv_2512_02513.isMixingMatrix_dmtflRun`,
  `Papers.arxiv_2512_02513.empBsDiscrepancy_update_mem_Icc`

## Source correspondence

* `main.tex` (`arXiv:2512.02513v1`):
  - Section III-A, Eq. (5) (`\label{eq:min_prob}`, lines 289–298): `euclNorm`,
    `regSurrogateObjective`, `empWeightedCrossLoss_add_penalty_le_regSurrogateObjective`.
  - Section III-A, Algorithm 1 (`\label{alg:depe_fl_algo}`, lines 300–341): `simplexProj`,
    `DmtflState`, `dmtflInnerStep`, `dmtflOuterStep`, `dmtflRun`,
    `isMixingMatrix_dmtflOuterStep`, `isMixingMatrix_dmtflRun`,
    `empBsDiscrepancy_update_mem_Icc`.
  - Section III-A, generalized discrepancy subgradient (lines 346–362): `empDiscrepancySubgrad`,
    `hasFDerivAt_empBsDiscrepancy_of_gt`, `hasFDerivAt_empBsDiscrepancy_of_lt`,
    `empDiscrepancySubgrad_subgradient_of_eq`.
-/

public section
noncomputable section

open Set
open scoped BigOperators

namespace Papers.arxiv_2512_02513

/-! ### 1. Regularized Empirical PAC Objective (Eq. (5)) -/

section RegularizedObjective

variable {B F : ℕ}

/-- Euclidean $\ell_2$ norm $\|\bm{\phi}\|_2 = \sqrt{\sum_{f=1}^F \phi_f^2}$ on $\mathbb{R}^F$
(Eq. (5)). -/
def euclNorm (ϕ : Fin F → ℝ) : ℝ :=
  Real.sqrt (∑ f : Fin F, (ϕ f) ^ 2)

/-- Definitional expansion of `euclNorm`. -/
theorem euclNorm_def (ϕ : Fin F → ℝ) :
    euclNorm ϕ = Real.sqrt (∑ f : Fin F, (ϕ f) ^ 2) := by
  rfl

/-- Nonnegativity of `euclNorm`. -/
theorem euclNorm_nonneg (ϕ : Fin F → ℝ) : 0 ≤ euclNorm ϕ :=
  Real.sqrt_nonneg _

/-- The Euclidean norm of the zero vector vanishes. -/
@[simp, grind =]
theorem euclNorm_zero : euclNorm (0 : Fin F → ℝ) = 0 := by
  simp [euclNorm_def]

/-- Squared Euclidean norm equals the sum of squared coordinates. -/
theorem euclNorm_sq (ϕ : Fin F → ℝ) :
    euclNorm ϕ ^ 2 = ∑ f : Fin F, (ϕ f) ^ 2 := by
  rw [euclNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun f _ ↦ sq_nonneg (ϕ f))

/-- Regularized empirical PAC surrogate objective
$\widehat{\Theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S) =
  \widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S) +
  \sum_{b=1}^B \rho_b \|\bm{\phi}_b\|_2 + H \, \mathcal{P}(\mathbf{w}, \bm{\alpha})$
(Eq. (5), `main.tex` lines 289–298). -/
def regSurrogateObjective {X Y : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (H ε δ : ℝ) (Λ : Set (Fin B → ℝ)) (v : Fin B → Fin B → ℝ)
    (ρ : Fin B → ℝ) (Φ : Fin B → Fin F → ℝ) (w : Fin B → ℝ)
    (α : Fin B → Fin B → ℝ) : ℝ :=
  empWeightedCrossLoss S h ℓ Φ w α +
    ∑ b : Fin B, ρ b * euclNorm (Φ b) +
    H * pacPenalty m H ε δ Λ v w α

/-- Definitional expansion of `regSurrogateObjective`. -/
theorem regSurrogateObjective_def {X Y : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (H ε δ : ℝ) (Λ : Set (Fin B → ℝ)) (v : Fin B → Fin B → ℝ)
    (ρ : Fin B → ℝ) (Φ : Fin B → Fin F → ℝ) (w : Fin B → ℝ)
    (α : Fin B → Fin B → ℝ) :
    regSurrogateObjective S h ℓ H ε δ Λ v ρ Φ w α =
      empWeightedCrossLoss S h ℓ Φ w α +
        ∑ b : Fin B, ρ b * euclNorm (Φ b) +
        H * pacPenalty m H ε δ Λ v w α := by
  rfl

/-- For nonnegative regularization weights `0 ≤ ρ b`, `regSurrogateObjective` upper-bounds the
unregularized empirical PAC surrogate $\widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S) +
H\,\mathcal{P}(\mathbf{w}, \bm{\alpha})$ (Eq. (5)). -/
theorem empWeightedCrossLoss_add_penalty_le_regSurrogateObjective {X Y : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (H ε δ : ℝ) (Λ : Set (Fin B → ℝ)) (v : Fin B → Fin B → ℝ)
    {ρ : Fin B → ℝ} (hρ : ∀ b, 0 ≤ ρ b) (Φ : Fin B → Fin F → ℝ) (w : Fin B → ℝ)
    (α : Fin B → Fin B → ℝ) :
    empWeightedCrossLoss S h ℓ Φ w α + H * pacPenalty m H ε δ Λ v w α ≤
      regSurrogateObjective S h ℓ H ε δ Λ v ρ Φ w α := by
  rw [regSurrogateObjective_def]
  have hsum : 0 ≤ ∑ b : Fin B, ρ b * euclNorm (Φ b) :=
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (hρ b) (euclNorm_nonneg (Φ b))
  linarith

/-- When all regularization parameters vanish (`ρ = 0`), `regSurrogateObjective` reduces to
$\widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S) + H\,\mathcal{P}(\mathbf{w}, \bm{\alpha})$. -/
theorem regSurrogateObjective_zero_reg {X Y : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (H ε δ : ℝ) (Λ : Set (Fin B → ℝ)) (v : Fin B → Fin B → ℝ)
    (Φ : Fin B → Fin F → ℝ) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    regSurrogateObjective S h ℓ H ε δ Λ v 0 Φ w α =
      empWeightedCrossLoss S h ℓ Φ w α + H * pacPenalty m H ε δ Λ v w α := by
  simp [regSurrogateObjective_def]

end RegularizedObjective

/-! ### 2. Generalized Subgradient of Empirical Discrepancy (`main.tex` lines 346–362) -/

section DiscrepancySubgradient

variable {X Y C E : Type*} [AddCommGroup E] [Module ℝ E] {B : ℕ} {m : Fin B → ℕ}

/-- Generalized subgradient of the empirical discrepancy $\widehat{\Delta}_{b,i}(\bm{\phi}, S)$
(`main.tex` lines 354–362):
$$\partial_{\bm{\phi}}(\Delta_{b,i}(\bm{\phi})) =
  (\nabla \widehat{\mathcal{L}}(\bm{\phi}, S_b) - \nabla \widehat{\mathcal{L}}(\bm{\phi}, S_i))
    \mathbf{1}\{\widehat{\mathcal{L}}(\bm{\phi}, S_b) > \widehat{\mathcal{L}}(\bm{\phi}, S_i)\} -
  (\nabla \widehat{\mathcal{L}}(\bm{\phi}, S_b) - \nabla \widehat{\mathcal{L}}(\bm{\phi}, S_i))
    \mathbf{1}\{\widehat{\mathcal{L}}(\bm{\phi}, S_b) \le \widehat{\mathcal{L}}(\bm{\phi}, S_i)\}.$$
-/
def empDiscrepancySubgrad
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → C → E) (b i : Fin B) (ϕ : C) : E :=
  by
    classical
    exact
      (if empiricalBsLoss (S i) h ℓ ϕ < empiricalBsLoss (S b) h ℓ ϕ then (1 : ℝ) else 0) •
        (gradEmpLoss b ϕ - gradEmpLoss i ϕ) -
      (if empiricalBsLoss (S b) h ℓ ϕ ≤ empiricalBsLoss (S i) h ℓ ϕ then (1 : ℝ) else 0) •
        (gradEmpLoss b ϕ - gradEmpLoss i ϕ)

/-- Definitional expansion of `empDiscrepancySubgrad`. -/
theorem empDiscrepancySubgrad_def
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → C → E) (b i : Fin B) (ϕ : C) :
    empDiscrepancySubgrad S h ℓ gradEmpLoss b i ϕ =
      by
        classical
        exact
          (if empiricalBsLoss (S i) h ℓ ϕ < empiricalBsLoss (S b) h ℓ ϕ then (1 : ℝ) else 0) •
            (gradEmpLoss b ϕ - gradEmpLoss i ϕ) -
          (if empiricalBsLoss (S b) h ℓ ϕ ≤ empiricalBsLoss (S i) h ℓ ϕ then (1 : ℝ) else 0) •
            (gradEmpLoss b ϕ - gradEmpLoss i ϕ) := by
  rfl

/-- Evaluation of `empDiscrepancySubgrad` when $\widehat{\mathcal{L}}(\bm{\phi}, S_b) >
\widehat{\mathcal{L}}(\bm{\phi}, S_i)$. -/
theorem empDiscrepancySubgrad_of_lt
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → C → E) {b i : Fin B} {ϕ : C}
    (hlt : empiricalBsLoss (S i) h ℓ ϕ < empiricalBsLoss (S b) h ℓ ϕ) :
    empDiscrepancySubgrad S h ℓ gradEmpLoss b i ϕ = gradEmpLoss b ϕ - gradEmpLoss i ϕ := by
  classical
  have hnle : ¬ empiricalBsLoss (S b) h ℓ ϕ ≤ empiricalBsLoss (S i) h ℓ ϕ := not_le.mpr hlt
  simp [empDiscrepancySubgrad_def, hlt, hnle]

/-- Evaluation of `empDiscrepancySubgrad` when $\widehat{\mathcal{L}}(\bm{\phi}, S_b) \le
\widehat{\mathcal{L}}(\bm{\phi}, S_i)$. -/
theorem empDiscrepancySubgrad_of_le
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → C → E) {b i : Fin B} {ϕ : C}
    (hle : empiricalBsLoss (S b) h ℓ ϕ ≤ empiricalBsLoss (S i) h ℓ ϕ) :
    empDiscrepancySubgrad S h ℓ gradEmpLoss b i ϕ = -(gradEmpLoss b ϕ - gradEmpLoss i ϕ) := by
  classical
  have hnlt : ¬ empiricalBsLoss (S i) h ℓ ϕ < empiricalBsLoss (S b) h ℓ ϕ := not_lt.mpr hle
  simp [empDiscrepancySubgrad_def, hle, hnlt]

/-- Branching characterization of `empDiscrepancySubgrad`. -/
theorem empDiscrepancySubgrad_eq_ite
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → C → E) (b i : Fin B) (ϕ : C)
    [Decidable (empiricalBsLoss (S i) h ℓ ϕ < empiricalBsLoss (S b) h ℓ ϕ)] :
    empDiscrepancySubgrad S h ℓ gradEmpLoss b i ϕ =
      if empiricalBsLoss (S i) h ℓ ϕ < empiricalBsLoss (S b) h ℓ ϕ then
        gradEmpLoss b ϕ - gradEmpLoss i ϕ
      else
        -(gradEmpLoss b ϕ - gradEmpLoss i ϕ) := by
  split_ifs with hlt
  · exact empDiscrepancySubgrad_of_lt S h ℓ gradEmpLoss hlt
  · exact empDiscrepancySubgrad_of_le S h ℓ gradEmpLoss (not_lt.mp hlt)

/-- On the open region $\widehat{\mathcal{L}}(\bm{\phi}, S_b) >
\widehat{\mathcal{L}}(\bm{\phi}, S_i)$, $\widehat{\Delta}_{b,i}(\cdot, S)$ is Fréchet
differentiable with derivative `empDiscrepancySubgrad S h ℓ g b i ϕ`. -/
theorem hasFDerivAt_empBsDiscrepancy_of_gt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : F → X → Y) (ℓ : Y → Y → ℝ)
    (g : Fin B → F → F →L[ℝ] ℝ) {b i : Fin B} {ϕ : F}
    (hg_b : HasFDerivAt (empiricalBsLoss (S b) h ℓ) (g b ϕ) ϕ)
    (hg_i : HasFDerivAt (empiricalBsLoss (S i) h ℓ) (g i ϕ) ϕ)
    (hgt : empiricalBsLoss (S i) h ℓ ϕ < empiricalBsLoss (S b) h ℓ ϕ) :
    HasFDerivAt (fun ψ ↦ empBsDiscrepancy S h ℓ b i ψ)
      (empDiscrepancySubgrad S h ℓ g b i ϕ) ϕ := by
  have hd : HasFDerivAt (fun ψ ↦ empiricalBsLoss (S b) h ℓ ψ - empiricalBsLoss (S i) h ℓ ψ)
      (g b ϕ - g i ϕ) ϕ := hg_b.sub hg_i
  have hpos : 0 < empiricalBsLoss (S b) h ℓ ϕ - empiricalBsLoss (S i) h ℓ ϕ := sub_pos.mpr hgt
  have hev : (fun ψ ↦ empBsDiscrepancy S h ℓ b i ψ) =ᶠ[nhds ϕ]
      (fun ψ ↦ empiricalBsLoss (S b) h ℓ ψ - empiricalBsLoss (S i) h ℓ ψ) := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with ψ hψ
    rw [empBsDiscrepancy_def]
    exact abs_of_pos hψ
  rw [empDiscrepancySubgrad_of_lt S h ℓ g hgt]
  exact hd.congr_of_eventuallyEq hev

/-- On the open region $\widehat{\mathcal{L}}(\bm{\phi}, S_b) <
\widehat{\mathcal{L}}(\bm{\phi}, S_i)$, $\widehat{\Delta}_{b,i}(\cdot, S)$ is Fréchet
differentiable with derivative `empDiscrepancySubgrad S h ℓ g b i ϕ`. -/
theorem hasFDerivAt_empBsDiscrepancy_of_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : F → X → Y) (ℓ : Y → Y → ℝ)
    (g : Fin B → F → F →L[ℝ] ℝ) {b i : Fin B} {ϕ : F}
    (hg_b : HasFDerivAt (empiricalBsLoss (S b) h ℓ) (g b ϕ) ϕ)
    (hg_i : HasFDerivAt (empiricalBsLoss (S i) h ℓ) (g i ϕ) ϕ)
    (hlt : empiricalBsLoss (S b) h ℓ ϕ < empiricalBsLoss (S i) h ℓ ϕ) :
    HasFDerivAt (fun ψ ↦ empBsDiscrepancy S h ℓ b i ψ)
      (empDiscrepancySubgrad S h ℓ g b i ϕ) ϕ := by
  have hd : HasFDerivAt (fun ψ ↦ -(empiricalBsLoss (S b) h ℓ ψ - empiricalBsLoss (S i) h ℓ ψ))
      (-(g b ϕ - g i ϕ)) ϕ := (hg_b.sub hg_i).neg
  have hneg : empiricalBsLoss (S b) h ℓ ϕ - empiricalBsLoss (S i) h ℓ ϕ < 0 := sub_neg.mpr hlt
  have hev : (fun ψ ↦ empBsDiscrepancy S h ℓ b i ψ) =ᶠ[nhds ϕ]
      (fun ψ ↦ -(empiricalBsLoss (S b) h ℓ ψ - empiricalBsLoss (S i) h ℓ ψ)) := by
    filter_upwards [(hg_b.sub hg_i).continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)]
      with ψ hψ
    rw [empBsDiscrepancy_def]
    exact abs_of_neg hψ
  rw [empDiscrepancySubgrad_of_le S h ℓ g (le_of_lt hlt)]
  exact hd.congr_of_eventuallyEq hev

/-- Hilbert-space gradient version of Fréchet differentiability of `empBsDiscrepancy` away from
tie points (`empiricalBsLoss (S b) h ℓ ϕ ≠ empiricalBsLoss (S i) h ℓ ϕ`). -/
theorem hasFDerivAt_empBsDiscrepancy_of_ne {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : F → X → Y) (ℓ : Y → Y → ℝ)
    (grad : Fin B → F → F) {b i : Fin B} {ϕ : F}
    (hg_b : HasFDerivAt (empiricalBsLoss (S b) h ℓ)
      (InnerProductSpace.toDual ℝ F (grad b ϕ)) ϕ)
    (hg_i : HasFDerivAt (empiricalBsLoss (S i) h ℓ)
      (InnerProductSpace.toDual ℝ F (grad i ϕ)) ϕ)
    (hne : empiricalBsLoss (S b) h ℓ ϕ ≠ empiricalBsLoss (S i) h ℓ ϕ) :
    HasFDerivAt (fun ψ ↦ empBsDiscrepancy S h ℓ b i ψ)
      (InnerProductSpace.toDual ℝ F (empDiscrepancySubgrad S h ℓ grad b i ϕ)) ϕ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hasFDerivAt_empBsDiscrepancy_of_lt S h ℓ
      (fun k ψ ↦ InnerProductSpace.toDual ℝ F (grad k ψ)) hg_b hg_i hlt
    rw [empDiscrepancySubgrad_of_le S h ℓ _ (le_of_lt hlt)] at h1 ⊢
    simpa only [map_neg, map_sub] using h1
  · have h1 := hasFDerivAt_empBsDiscrepancy_of_gt S h ℓ
      (fun k ψ ↦ InnerProductSpace.toDual ℝ F (grad k ψ)) hg_b hg_i hgt
    rw [empDiscrepancySubgrad_of_lt S h ℓ _ hgt] at h1 ⊢
    simpa only [map_sub] using h1

/-- At any tie point $\widehat{\mathcal{L}}(\bm{\phi}, S_b) =
\widehat{\mathcal{L}}(\bm{\phi}, S_i)$, the empirical discrepancy satisfies
$\widehat{\Delta}_{b,i}(\psi, S) - \widehat{\Delta}_{b,i}(\bm{\phi}, S) \ge
  -(\widehat{\mathcal{L}}(\psi, S_b) - \widehat{\mathcal{L}}(\psi, S_i))$
for every $\psi$ (`main.tex` lines 354–362). -/
theorem empDiscrepancySubgrad_subgradient_of_eq
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    {b i : Fin B} {ϕ : C}
    (heq : empiricalBsLoss (S b) h ℓ ϕ = empiricalBsLoss (S i) h ℓ ϕ) (ψ : C) :
    -(empiricalBsLoss (S b) h ℓ ψ - empiricalBsLoss (S i) h ℓ ψ) ≤
      empBsDiscrepancy S h ℓ b i ψ - empBsDiscrepancy S h ℓ b i ϕ := by
  rw [empBsDiscrepancy_def, empBsDiscrepancy_def, heq, sub_self, abs_zero, sub_zero]
  exact neg_le_abs _

/-- At a tie point $\widehat{\mathcal{L}}(\bm{\phi}, S_b) = \widehat{\mathcal{L}}(\bm{\phi}, S_i)$
where $d(\psi) = \widehat{\mathcal{L}}(\psi, S_b) - \widehat{\mathcal{L}}(\psi, S_i)$ satisfies
$d(\psi) - d(\bm{\phi}) \le (g_b(\bm{\phi}) - g_i(\bm{\phi}))(\psi - \bm{\phi})$,
`empDiscrepancySubgrad S h ℓ g b i ϕ` is a subgradient of $\widehat{\Delta}_{b,i}(\cdot, S)$. -/
theorem empDiscrepancySubgrad_subgradient_of_eq_of_concave
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : F → X → Y) (ℓ : Y → Y → ℝ)
    (g : Fin B → F → F →L[ℝ] ℝ) {b i : Fin B} {ϕ : F}
    (heq : empiricalBsLoss (S b) h ℓ ϕ = empiricalBsLoss (S i) h ℓ ϕ) {ψ : F}
    (hconc :
      (empiricalBsLoss (S b) h ℓ ψ - empiricalBsLoss (S i) h ℓ ψ) -
        (empiricalBsLoss (S b) h ℓ ϕ - empiricalBsLoss (S i) h ℓ ϕ) ≤
      (g b ϕ - g i ϕ) (ψ - ϕ)) :
    empDiscrepancySubgrad S h ℓ g b i ϕ (ψ - ϕ) ≤
      empBsDiscrepancy S h ℓ b i ψ - empBsDiscrepancy S h ℓ b i ϕ := by
  rw [empDiscrepancySubgrad_of_le S h ℓ g (le_of_eq heq), neg_apply]
  have h1 := empDiscrepancySubgrad_subgradient_of_eq S h ℓ heq ψ
  rw [heq, sub_self, sub_zero] at hconc
  linarith

end DiscrepancySubgradient

/-! ### 3. Euclidean Simplex Projection and DMTFL Algorithm (Algorithm 1) -/

section SimplexProjectionAndDmtfl

/-- Membership characterization for `simplexSet B`. -/
theorem mem_simplexSet_iff {B : ℕ} {w : Fin B → ℝ} :
    w ∈ simplexSet B ↔ (∀ b, 0 ≤ w b) ∧ ∑ b, w b = 1 := by
  rw [simplexSet_eq_range_stdSimplex]
  simp [Convexity.StdSimplex.range_toFun_comp_weights]

/-- The standard probability simplex `simplexSet B` is closed in `Fin B → ℝ`. -/
theorem isClosed_simplexSet (B : ℕ) : IsClosed (simplexSet B) := by
  have heq : simplexSet B =
      (⋂ b : Fin B, {w : Fin B → ℝ | 0 ≤ w b}) ∩ {w : Fin B → ℝ | ∑ b : Fin B, w b = 1} := by
    ext w
    simp [mem_simplexSet_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun b ↦ ?_) ?_
  · exact isClosed_Ici.preimage (continuous_apply b)
  · exact isClosed_singleton.preimage (by fun_prop)

/-- The standard probability simplex `simplexSet B` is convex in `Fin B → ℝ`. -/
theorem convex_simplexSet (B : ℕ) : Convex ℝ (simplexSet B) := by
  intro x hx y hy a b ha hb hab
  rw [mem_simplexSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hx.2, hy.2]
  linarith

/-- The standard probability simplex embedded in `EuclideanSpace ℝ (Fin B)`. -/
def euclideanSimplexSet (B : ℕ) : Set (EuclideanSpace ℝ (Fin B)) :=
  {x | IsSimplexWeight (WithLp.equiv 2 (Fin B → ℝ) x)}

/-- Membership characterization for `euclideanSimplexSet B`. -/
@[simp, grind =]
theorem mem_euclideanSimplexSet_iff {B : ℕ} {x : EuclideanSpace ℝ (Fin B)} :
    x ∈ euclideanSimplexSet B ↔ IsSimplexWeight (WithLp.equiv 2 (Fin B → ℝ) x) :=
  Iff.rfl

/-- `euclideanSimplexSet B` is closed in `EuclideanSpace ℝ (Fin B)`. -/
theorem isClosed_euclideanSimplexSet (B : ℕ) : IsClosed (euclideanSimplexSet B) := by
  have heq : euclideanSimplexSet B = (WithLp.equiv 2 (Fin B → ℝ)) ⁻¹' simplexSet B := by
    ext x
    simp [mem_euclideanSimplexSet_iff, isSimplexWeight_iff, mem_simplexSet_iff]
  rw [heq]
  exact (isClosed_simplexSet B).preimage (by fun_prop)

/-- `euclideanSimplexSet B` is convex in `EuclideanSpace ℝ (Fin B)`. -/
theorem convex_euclideanSimplexSet (B : ℕ) : Convex ℝ (euclideanSimplexSet B) := by
  intro x hx y hy a b ha hb hab
  rw [mem_euclideanSimplexSet_iff, isSimplexWeight_iff] at hx hy ⊢
  have h1 : x.ofLp ∈ simplexSet B := mem_simplexSet_iff.mpr hx
  have h2 : y.ofLp ∈ simplexSet B := mem_simplexSet_iff.mpr hy
  exact mem_simplexSet_iff.mp (convex_simplexSet B h1 h2 ha hb hab)

/-- For `NeZero B`, `euclideanSimplexSet B` is nonempty. -/
theorem nonempty_euclideanSimplexSet (B : ℕ) [NeZero B] : (euclideanSimplexSet B).Nonempty := by
  refine ⟨(WithLp.equiv 2 (Fin B → ℝ)).symm (fun _ ↦ (B : ℝ)⁻¹), ?_⟩
  rw [mem_euclideanSimplexSet_iff, isSimplexWeight_iff]
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg B), ?_⟩
  simp [mul_inv_cancel₀ hB]

/-- Orthogonal Euclidean projection $\Pi_{\Delta_B} : \mathbb{R}^B \to \Delta_B$ onto the
standard probability simplex (Algorithm 1, `main.tex` line 333). -/
def simplexProj (B : ℕ) [NeZero B] (x : Fin B → ℝ) : Fin B → ℝ :=
  WithLp.equiv 2 (Fin B → ℝ)
    (Classical.choose
      (exists_norm_eq_iInf_of_complete_convex
        (nonempty_euclideanSimplexSet B)
        (isClosed_euclideanSimplexSet B).isComplete
        (convex_euclideanSimplexSet B)
        ((WithLp.equiv 2 (Fin B → ℝ)).symm x)))

/-- The Euclidean simplex projection `simplexProj B x` always belongs to $\Delta_B$. -/
theorem simplexProj_mem (B : ℕ) [NeZero B] (x : Fin B → ℝ) :
    IsSimplexWeight (simplexProj B x) :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex
      (nonempty_euclideanSimplexSet B)
      (isClosed_euclideanSimplexSet B).isComplete
      (convex_euclideanSimplexSet B)
      ((WithLp.equiv 2 (Fin B → ℝ)).symm x))).1

/-- `simplexProj B` acts as the identity on vectors already in the simplex $\Delta_B$. -/
theorem simplexProj_eq_self {B : ℕ} [NeZero B] {x : Fin B → ℝ} (hx : IsSimplexWeight x) :
    simplexProj B x = x := by
  let xE : EuclideanSpace ℝ (Fin B) := (WithLp.equiv 2 (Fin B → ℝ)).symm x
  have hex := exists_norm_eq_iInf_of_complete_convex
    (nonempty_euclideanSimplexSet B)
    (isClosed_euclideanSimplexSet B).isComplete
    (convex_euclideanSimplexSet B) xE
  have hxE : xE ∈ euclideanSimplexSet B := by
    rw [mem_euclideanSimplexSet_iff]
    simpa [xE] using hx
  have hbdd : BddBelow (range fun w' : euclideanSimplexSet B ↦ ‖xE - w'‖) :=
    ⟨0, forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  have hle : ‖xE - Classical.choose hex‖ ≤ 0 := by
    calc
      ‖xE - Classical.choose hex‖ = ⨅ w' : euclideanSimplexSet B, ‖xE - w'‖ :=
        (Classical.choose_spec hex).2
      _ ≤ ‖xE - xE‖ := ciInf_le hbdd ⟨xE, hxE⟩
      _ = 0 := by simp
  have hzero : xE - Classical.choose hex = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hw_eq : Classical.choose hex = xE := (sub_eq_zero.mp hzero).symm
  change WithLp.equiv 2 (Fin B → ℝ) (Classical.choose hex) = x
  rw [hw_eq]
  simp [xE]

/-- State of the Decentralized Multi-Task Federated Learning (DMTFL) algorithm at outer
iteration `t` (Algorithm 1, `main.tex` lines 300–341). -/
@[ext]
structure DmtflState (B F : ℕ) where
  /-- Pairwise discrepancy estimate matrix $v \in \mathbb{R}^{B \times B}$. -/
  v : Fin B → Fin B → ℝ
  /-- Per-base-station policy parameter vectors $\Phi = (\bm{\phi}_1, \ldots, \bm{\phi}_B)$. -/
  Φ : Fin B → Fin F → ℝ
  /-- Row-stochastic neighbor mixing matrix $\bm{\alpha} \in \mathbb{R}^{B \times B}$. -/
  α : Fin B → Fin B → ℝ

/-- Initial state of DMTFL (`main.tex` line 306): sets $v_{b,i}^0 = 1$ for all `b, i` together
with initial policy tuple $\Phi^0$ and mixing matrix $\bm{\alpha}^0$. -/
def DmtflState.init (B F : ℕ) (Φ₀ : Fin B → Fin F → ℝ) (α₀ : Fin B → Fin B → ℝ) :
    DmtflState B F where
  v := fun _ _ ↦ 1
  Φ := Φ₀
  α := α₀

/-- Single inner subgradient-ascent step of DMTFL for ordered pair `(b, i)` (`main.tex` lines
317–324): when `b ≠ i`, sets $v_{b,i} = \widehat{\Delta}_{b,i}(\bm{\phi}_b, S)$ and ascends
$\bm{\phi}_b$ along $\mu \, \partial_{\bm{\phi}} \Delta_{b,i}(\bm{\phi}_b)$. -/
def dmtflInnerStep {X Y : Type*} {B F : ℕ} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ)) (μ : ℝ)
    (b i : Fin B) (st : DmtflState B F) : DmtflState B F :=
  by
    classical
    exact if b = i then st else
      { v := fun b' i' ↦
          if b' = b ∧ i' = i then empBsDiscrepancy S h ℓ b i (st.Φ b) else st.v b' i'
        Φ := fun k ↦
          if k = b then
            st.Φ b + μ • empDiscrepancySubgrad S h ℓ gradEmpLoss b i (st.Φ b)
          else
            st.Φ k
        α := st.α }

/-- When `b ≠ i`, `dmtflInnerStep` updates entry `(b, i)` of `v` to
`empBsDiscrepancy S h ℓ b i (st.Φ b)`. -/
theorem dmtflInnerStep_v_self_of_ne {X Y : Type*} {B F : ℕ} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ)) (μ : ℝ)
    {b i : Fin B} (hbi : b ≠ i) (st : DmtflState B F) :
    (dmtflInnerStep S h ℓ gradEmpLoss μ b i st).v b i = empBsDiscrepancy S h ℓ b i (st.Φ b) := by
  classical
  simp [dmtflInnerStep, hbi]

/-- `dmtflInnerStep` leaves the mixing matrix `α` unchanged. -/
theorem dmtflInnerStep_α {X Y : Type*} {B F : ℕ} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ)) (μ : ℝ)
    (b i : Fin B) (st : DmtflState B F) :
    (dmtflInnerStep S h ℓ gradEmpLoss μ b i st).α = st.α := by
  classical
  by_cases hbi : b = i <;> simp [dmtflInnerStep, hbi]

/-- `N`-step inner subgradient-ascent loop of DMTFL for ordered pair `(b, i)`
(`main.tex` lines 310–325). -/
def dmtflInnerLoop {X Y : Type*} {B F : ℕ} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ)) (μ : ℝ)
    (b i : Fin B) : ℕ → DmtflState B F → DmtflState B F
  | 0, st => st
  | n + 1, st =>
    dmtflInnerStep S h ℓ gradEmpLoss μ b i (dmtflInnerLoop S h ℓ gradEmpLoss μ b i n st)

/-- `dmtflInnerLoop` leaves the mixing matrix `α` unchanged after any number of steps `N`. -/
theorem dmtflInnerLoop_α {X Y : Type*} {B F : ℕ} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ)) (μ : ℝ)
    (b i : Fin B) (N : ℕ) (st : DmtflState B F) :
    (dmtflInnerLoop S h ℓ gradEmpLoss μ b i N st).α = st.α := by
  induction N with
  | zero => rfl
  | succ n ih => simp [dmtflInnerLoop, dmtflInnerStep_α, ih]

/-- Full inner discrepancy estimation sweep across all base-station pairs `(b, i)`
(`main.tex` lines 308–326). -/
def dmtflInnerSweep {X Y : Type*} {B F : ℕ} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ)) (μ : ℝ)
    (N : ℕ) (st : DmtflState B F) : DmtflState B F :=
  (List.finRange B).foldl
    (fun acc b ↦
      (List.finRange B).foldl
        (fun acc' i ↦ dmtflInnerLoop S h ℓ gradEmpLoss μ b i N acc') acc)
    st

/-- `dmtflInnerSweep` leaves the mixing matrix `α` unchanged. -/
theorem dmtflInnerSweep_α {X Y : Type*} {B F : ℕ} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ)) (μ : ℝ)
    (N : ℕ) (st : DmtflState B F) :
    (dmtflInnerSweep S h ℓ gradEmpLoss μ N st).α = st.α := by
  unfold dmtflInnerSweep
  have hrow : ∀ (l : List (Fin B)) (b : Fin B) (s : DmtflState B F),
      (l.foldl (fun acc' i ↦ dmtflInnerLoop S h ℓ gradEmpLoss μ b i N acc') s).α = s.α := by
    intro l b
    induction l with
    | nil => intro s; rfl
    | cons i is ih =>
      intro s
      simp only [List.foldl_cons, ih, dmtflInnerLoop_α]
  have houter : ∀ (l : List (Fin B)) (s : DmtflState B F),
      (l.foldl (fun acc b ↦
        (List.finRange B).foldl
          (fun acc' i ↦ dmtflInnerLoop S h ℓ gradEmpLoss μ b i N acc') acc) s).α = s.α := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons b bs ih =>
      intro s
      simp only [List.foldl_cons, ih, hrow]
  exact houter (List.finRange B) st

/-- Outer primal-dual gradient step of DMTFL (`main.tex` lines 327–335): updates each BS
policy $\bm{\phi}_b^{t+1} = \bm{\phi}_b^t - \eta \nabla_{\bm{\phi}_b} \widehat{\Theta}$
and projects each updated mixing row onto the probability simplex
$\alpha_b^{t+1} = \Pi_{\Delta_B}(\alpha_b^t - \upsilon \nabla_{\alpha_b} \widehat{\Theta})$. -/
def dmtflOuterStep {B F : ℕ} [NeZero B]
    (gradPhi : DmtflState B F → Fin B → Fin F → ℝ)
    (gradAlpha : (Fin B → Fin F → ℝ) → (Fin B → Fin B → ℝ) → Fin B → Fin B → ℝ)
    (η υ : ℝ) (st : DmtflState B F) : DmtflState B F :=
  let Φ' : Fin B → Fin F → ℝ := fun b ↦ st.Φ b - η • gradPhi st b
  { v := st.v
    Φ := Φ'
    α := fun b ↦ simplexProj B (st.α b - υ • gradAlpha Φ' st.α b) }

/-- One complete outer iteration `t` of DMTFL combining the inner discrepancy sweep and the
outer primal-dual gradient step (`main.tex` lines 307–337). -/
def dmtflRound {X Y : Type*} {B F : ℕ} [NeZero B] {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ))
    (gradPhi : DmtflState B F → Fin B → Fin F → ℝ)
    (gradAlpha : (Fin B → Fin F → ℝ) → (Fin B → Fin B → ℝ) → Fin B → Fin B → ℝ)
    (μ η : ℝ) (υ : ℕ → ℝ) (N t : ℕ) (st : DmtflState B F) : DmtflState B F :=
  dmtflOuterStep gradPhi gradAlpha η (υ t)
    (dmtflInnerSweep S h ℓ gradEmpLoss μ N st)

/-- Multi-round execution of DMTFL over `T` outer iterations (`main.tex` lines 307–338). -/
def dmtflRun {X Y : Type*} {B F : ℕ} [NeZero B] {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ))
    (gradPhi : DmtflState B F → Fin B → Fin F → ℝ)
    (gradAlpha : (Fin B → Fin F → ℝ) → (Fin B → Fin B → ℝ) → Fin B → Fin B → ℝ)
    (μ η : ℝ) (υ : ℕ → ℝ) (N : ℕ) : ℕ → DmtflState B F → DmtflState B F
  | 0, st₀ => st₀
  | t + 1, st₀ =>
    dmtflRound S h ℓ gradEmpLoss gradPhi gradAlpha μ η υ N t
      (dmtflRun S h ℓ gradEmpLoss gradPhi gradAlpha μ η υ N t st₀)

/-- Every outer step `dmtflOuterStep` produces a row-stochastic mixing matrix `IsMixingMatrix α`. -/
theorem isMixingMatrix_dmtflOuterStep {B F : ℕ} [NeZero B]
    (gradPhi : DmtflState B F → Fin B → Fin F → ℝ)
    (gradAlpha : (Fin B → Fin F → ℝ) → (Fin B → Fin B → ℝ) → Fin B → Fin B → ℝ)
    (η υ : ℝ) (st : DmtflState B F) :
    IsMixingMatrix (dmtflOuterStep gradPhi gradAlpha η υ st).α := by
  rw [isMixingMatrix_iff]
  intro b
  exact isSimplexWeight_iff.mp (simplexProj_mem B _)

/-- Starting from a valid mixing matrix `IsMixingMatrix st₀.α`, the DMTFL iterate after any
number `T` of outer rounds maintains `IsMixingMatrix (dmtflRun ... T st₀).α` (Algorithm 1). -/
theorem isMixingMatrix_dmtflRun {X Y : Type*} {B F : ℕ} [NeZero B] {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : (Fin F → ℝ) → X → Y) (ℓ : Y → Y → ℝ)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ))
    (gradPhi : DmtflState B F → Fin B → Fin F → ℝ)
    (gradAlpha : (Fin B → Fin F → ℝ) → (Fin B → Fin B → ℝ) → Fin B → Fin B → ℝ)
    (μ η : ℝ) (υ : ℕ → ℝ) (N T : ℕ) {st₀ : DmtflState B F} (hα₀ : IsMixingMatrix st₀.α) :
    IsMixingMatrix (dmtflRun S h ℓ gradEmpLoss gradPhi gradAlpha μ η υ N T st₀).α := by
  cases T with
  | zero => exact hα₀
  | succ t => exact isMixingMatrix_dmtflOuterStep _ _ _ _ _

/-- Under a `[0, H]`-bounded loss `ℓ` and positive sample sizes `0 < m i`, the empirical
discrepancy $\widehat{\Delta}_{b,i}(\bm{\phi}, S)$ lies in `[0, H]`. -/
theorem empBsDiscrepancy_mem_Icc {X Y C : Type*} {B : ℕ} {m : Fin B → ℕ}
    (hm : ∀ i, 0 < m i) (S : ∀ i : Fin B, Fin (m i) → X × Y)
    {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hℓ : IsBoundedLoss ℓ H)
    (b i : Fin B) (ϕ : C) :
    empBsDiscrepancy S h ℓ b i ϕ ∈ Icc (0 : ℝ) H := by
  rw [empBsDiscrepancy_def]
  have hb := empiricalBsLoss_mem_Icc (h := h) (hm b) (S b) hℓ ϕ
  have hi := empiricalBsLoss_mem_Icc (h := h) (hm i) (S i) hℓ ϕ
  refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hb.1, hi.2]
  · linarith [hb.2, hi.1]

/-- Under `IsBoundedLoss ℓ H` and `∀ i, 0 < m i`, every updated discrepancy estimate
$v_{b,i}^{n+1} = \widehat{\Delta}_{b,i}(\bm{\phi}_b^n, S)$ in DMTFL (`main.tex` line 319) lies in
`[0, H]`. -/
theorem empBsDiscrepancy_update_mem_Icc {X Y : Type*} {B F : ℕ} {m : Fin B → ℕ}
    (hm : ∀ i, 0 < m i) (S : ∀ i : Fin B, Fin (m i) → X × Y)
    {h : (Fin F → ℝ) → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hℓ : IsBoundedLoss ℓ H)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ)) (μ : ℝ)
    {b i : Fin B} (hbi : b ≠ i) (st : DmtflState B F) :
    (dmtflInnerStep S h ℓ gradEmpLoss μ b i st).v b i ∈ Icc (0 : ℝ) H := by
  rw [dmtflInnerStep_v_self_of_ne S h ℓ gradEmpLoss μ hbi st]
  exact empBsDiscrepancy_mem_Icc hm S hℓ b i (st.Φ b)

/-- After `n + 1` inner subgradient-ascent steps on pair `(b, i)` (`b ≠ i`), the updated
discrepancy estimate $v_{b,i}^{n+1}$ remains in `[0, H]`. -/
theorem empBsDiscrepancy_innerLoop_mem_Icc {X Y : Type*} {B F : ℕ} {m : Fin B → ℕ}
    (hm : ∀ i, 0 < m i) (S : ∀ i : Fin B, Fin (m i) → X × Y)
    {h : (Fin F → ℝ) → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hℓ : IsBoundedLoss ℓ H)
    (gradEmpLoss : Fin B → (Fin F → ℝ) → (Fin F → ℝ)) (μ : ℝ)
    {b i : Fin B} (hbi : b ≠ i) (n : ℕ) (st : DmtflState B F) :
    (dmtflInnerLoop S h ℓ gradEmpLoss μ b i (n + 1) st).v b i ∈ Icc (0 : ℝ) H :=
  empBsDiscrepancy_update_mem_Icc hm S hℓ gradEmpLoss μ hbi _

end SimplexProjectionAndDmtfl

end Papers.arxiv_2512_02513
