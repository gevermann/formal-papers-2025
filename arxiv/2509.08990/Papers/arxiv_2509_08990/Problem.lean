module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Thomas Lewis, Dustin Nichols, "Numerical Approximation and Bifurcation
Results for an Elliptic Problem with Superlinear Subcritical Nonlinearity on the Boundary",
arXiv:2509.08990, https://arxiv.org/abs/2509.08990v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2509_08990.Grid
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Boundary Value Problems, Cutoff Nonlinearities, and Order Box

This module formalizes the finite-difference boundary value problems for the single elliptic
equation and coupled elliptic system with nonlinear boundary conditions on an $N$-dimensional
rectangular grid `RectGrid N`, together with the truncated cutoff nonlinearity $\widetilde{f}$,
the discrete supersolution $\overline{u}_h$, subsolution $\underline{u}_h$, order box
$\overline{\underline{S}}(\mathcal{T}_h)$, and the superlinear subcritical growth hypothesis
$\mathrm{(H)}_\infty$.

## Main declarations

* `Papers.arxiv_2509_08990.IsSingleFDSolution`: discrete single-equation finite
  difference solution predicate (`-Δ_h u_h + u_h = 0` in the interior and
  `∇_h^* u_h · n̂ - λ f(u_h) = 0` on the smooth boundary), with zero-solution and active-node
  congruence lemmas.
* `Papers.arxiv_2509_08990.cutoffFun`: boundary nonlinearity cutoff $\widetilde{f}$
  clamping `f` to $[\rho / \lambda, K / (\lambda h^*)]$, with `min`/`max` representation, range
  bounds, identity-on-range, and continuity preservation.
* `Papers.arxiv_2509_08990.IsModifiedSingleFDSolution`: discrete modified single
  equation solution predicate using `cutoffFun`, and equivalence with `IsSingleFDSolution` when
  `f` agrees with `cutoffFun` on the smooth boundary.
* `Papers.arxiv_2509_08990.superBoundM`, `superSol`, `subSol`, `orderBox`:
  supersolution constant $M_K = 2 N K / h_*^2$, supersolution $\overline{u}_h$, subsolution
  $\underline{u}_h = 0$, and the compact convex order box
  $\overline{\underline{S}}(\mathcal{T}_h) = \{v_h \mid \underline{u}_h \le v_h \le
  \overline{u}_h\}$.
* `Papers.arxiv_2509_08990.IsSubcriticalExp`, `SatisfiesGrowthInfty`: superlinear
  subcritical growth condition $\mathrm{(H)}_\infty$, together with the divergence
  $f(s)/s \to +\infty$ and existence of the a priori constant $C > 0$ with
  $f(s)/s > M$ for all $s > C$ (specialized to $M = 1 / (\lambda h_*)$).
* `Papers.arxiv_2509_08990.IsCoupledFDSolution`, `IsModifiedCoupledFDSolution`:
  discrete coupled system finite difference solution predicates with cross-coupled boundary
  nonlinearities, with zero-solution, active-node congruence, and cutoff equivalence lemmas.

## Source correspondence

`3-main-arXiv.tex`:
* Superlinear subcritical growth hypothesis $\mathrm{(H)}_\infty$ (Section 1):
  `IsSubcriticalExp`, `SatisfiesGrowthInfty`.
* Discrete single equation (`\eqref{d_sol_single}`, Section 2.2): `IsSingleFDSolution`,
  `isSingleFDSolution_zero_of_map_zero`, `isSingleFDSolution_congr_active`.
* Cutoff nonlinearity (`\eqref{f_tilde}`, Section 2.2): `cutoffFun`, `cutoffFun_eq_min_max`,
  `cutoffFun_mem_Icc`, `mul_cutoffFun_mem_Icc`, `cutoffFun_eq_self_of_mem_Icc`,
  `continuousOn_cutoffFun`.
* Modified single equation (`\eqref{d_sol_single_tilde}`, Section 2.2):
  `IsModifiedSingleFDSolution`,
  `isSingleFDSolution_iff_of_cutoffFun_eq`.
* Supersolution, subsolution, and order box (proof of `\label{thm:admissibile}`, Section 2.2):
  `superBoundM`, `superSol`, `subSol`, `orderBox`, `convex_orderBox`, `isCompact_orderBox`.
* A priori superlinearity bound (`\eqref{a_priori_bound}`, Section 2.2):
  `tendsto_div_id_atTop_of_satisfiesGrowthInfty`, `exists_apriori_const_of_satisfiesGrowthInfty`.
* Discrete coupled system (`\eqref{d_sol}`, Section 4): `IsCoupledFDSolution`,
  `isCoupledFDSolution_zero_of_map_zero`, `isCoupledFDSolution_congr_active`,
  `IsModifiedCoupledFDSolution`, `isCoupledFDSolution_iff_of_cutoffFun_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_08990

section SingleProblem

variable {N : ℕ}

/-- Predicate stating that a grid function $u_h : \mathrm{Node}(G) \to \mathbb{R}$ solves the
discrete single-equation boundary value problem
$-\Delta_h u_h + u_h = 0$ on interior nodes and
$\nabla_h^* u_h \cdot \widehat{n} - \lambda f(u_h) = 0$ on smooth boundary nodes. -/
def IsSingleFDSolution (G : RectGrid N) (lam : ℝ) (f : ℝ → ℝ) (u : G.Node → ℝ) : Prop :=
  (∀ α, G.IsInterior α → -G.laplacian u α + u α = 0) ∧
    (∀ α, G.IsSmoothBoundary α → G.normalDeriv u α - lam * f (u α) = 0)

lemma isSingleFDSolution_def (G : RectGrid N) (lam : ℝ) (f : ℝ → ℝ) (u : G.Node → ℝ) :
    IsSingleFDSolution G lam f u ↔
      (∀ α, G.IsInterior α → -G.laplacian u α + u α = 0) ∧
        (∀ α, G.IsSmoothBoundary α → G.normalDeriv u α - lam * f (u α) = 0) := Iff.rfl

@[simp, grind =]
lemma isSingleFDSolution_iff (G : RectGrid N) (lam : ℝ) (f : ℝ → ℝ) (u : G.Node → ℝ) :
    IsSingleFDSolution G lam f u ↔
      (∀ α, G.IsInterior α → -G.laplacian u α + u α = 0) ∧
        (∀ α, G.IsSmoothBoundary α → G.normalDeriv u α - lam * f (u α) = 0) := Iff.rfl

/-- If $f(0) = 0$, then the zero grid function solves the discrete single-equation problem. -/
lemma isSingleFDSolution_zero_of_map_zero (G : RectGrid N) (lam : ℝ) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    IsSingleFDSolution G lam f 0 := by
  refine ⟨fun α _ ↦ ?_, fun α _ ↦ ?_⟩
  · simp
  · simp [hf0]

/-- Being a discrete single-equation solution depends only on the values at active nodes. -/
lemma isSingleFDSolution_congr_active (G : RectGrid N) (lam : ℝ) (f : ℝ → ℝ) {u v : G.Node → ℝ}
    (huv : ∀ α, G.IsActive α → u α = v α) :
    IsSingleFDSolution G lam f u ↔ IsSingleFDSolution G lam f v := by
  simp only [isSingleFDSolution_iff]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun α hα ↦ ?_
    rw [G.laplacian_congr_of_eqOn_isActive huv hα, huv α (Or.inl hα)]
  · refine forall₂_congr fun α hα ↦ ?_
    rw [G.normalDeriv_congr_of_eqOn_isActive huv hα, huv α (Or.inr hα)]

end SingleProblem

section CutoffNonlinearity

/-- Cutoff nonlinearity $\widetilde{f}$ obtained by clamping $f(s)$ to the closed interval
$[\rho / \lambda, K / (\lambda h^*)]$. -/
noncomputable def cutoffFun (lam hMax ρ K : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if f s > K / (lam * hMax) then K / (lam * hMax)
  else if f s < ρ / lam then ρ / lam
  else f s

lemma cutoffFun_def (lam hMax ρ K : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    cutoffFun lam hMax ρ K f s =
      if f s > K / (lam * hMax) then K / (lam * hMax)
      else if f s < ρ / lam then ρ / lam
      else f s := rfl

/-- When $\lambda > 0$ and $\rho \le K / h^*$, the cutoff nonlinearity equals
$\max(\rho / \lambda, \min(f(s), K / (\lambda h^*)))$. -/
lemma cutoffFun_eq_min_max {lam hMax ρ K : ℝ} (hlam : 0 < lam)
    (hρK : ρ ≤ K / hMax) (f : ℝ → ℝ) (s : ℝ) :
    cutoffFun lam hMax ρ K f s = max (ρ / lam) (min (f s) (K / (lam * hMax))) := by
  have hle : ρ / lam ≤ K / (lam * hMax) := by
    have h1 : ρ / lam ≤ (K / hMax) / lam := div_le_div_of_nonneg_right hρK hlam.le
    rw [div_div, mul_comm hMax lam] at h1
    exact h1
  rw [cutoffFun_def]
  split_ifs with hhi hlo
  · rw [min_eq_right hhi.le, max_eq_right hle]
  · rw [min_eq_left (le_of_not_gt hhi), max_eq_left hlo.le]
  · rw [min_eq_left (le_of_not_gt hhi), max_eq_right (le_of_not_gt hlo)]

/-- When $\lambda > 0$ and $\rho \le K / h^*$, every value of `cutoffFun` lies in
$[\rho / \lambda, K / (\lambda h^*)]$. -/
lemma cutoffFun_mem_Icc {lam hMax ρ K : ℝ} (hlam : 0 < lam)
    (hρK : ρ ≤ K / hMax) (f : ℝ → ℝ) (s : ℝ) :
    ρ / lam ≤ cutoffFun lam hMax ρ K f s ∧ cutoffFun lam hMax ρ K f s ≤ K / (lam * hMax) := by
  have hle : ρ / lam ≤ K / (lam * hMax) := by
    have h1 : ρ / lam ≤ (K / hMax) / lam := div_le_div_of_nonneg_right hρK hlam.le
    rw [div_div, mul_comm hMax lam] at h1
    exact h1
  rw [cutoffFun_eq_min_max hlam hρK]
  exact ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩

/-- Scaled range bounds $\rho \le \lambda \widetilde{f}(s) \le K / h^*$ for `cutoffFun`. -/
lemma mul_cutoffFun_mem_Icc {lam hMax ρ K : ℝ} (hlam : 0 < lam) (hh : 0 < hMax)
    (hρK : ρ ≤ K / hMax) (f : ℝ → ℝ) (s : ℝ) :
    ρ ≤ lam * cutoffFun lam hMax ρ K f s ∧ lam * cutoffFun lam hMax ρ K f s ≤ K / hMax := by
  obtain ⟨hlo, hhi⟩ := cutoffFun_mem_Icc hlam hρK f s
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hh_ne : hMax ≠ 0 := hh.ne'
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlo hlam.le
    have hlhs : lam * (ρ / lam) = ρ := by field_simp [hlam_ne]
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hhi hlam.le
    have hrhs : lam * (K / (lam * hMax)) = K / hMax := by field_simp [hlam_ne, hh_ne]
    linarith

/-- Whenever $f(s)$ already lies in $[\rho / \lambda, K / (\lambda h^*)]$, `cutoffFun` returns
$f(s)$ unchanged. -/
lemma cutoffFun_eq_self_of_mem_Icc {lam hMax ρ K : ℝ} {f : ℝ → ℝ} {s : ℝ}
    (hlo : ρ / lam ≤ f s) (hhi : f s ≤ K / (lam * hMax)) :
    cutoffFun lam hMax ρ K f s = f s := by
  rw [cutoffFun_def]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hhi),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlo)]

/-- Clamping a function continuous on a set $s \subseteq \mathbb{R}$ preserves continuity on $s$. -/
lemma continuousOn_cutoffFun {lam hMax ρ K : ℝ} (hlam : 0 < lam)
    (hρK : ρ ≤ K / hMax) {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (cutoffFun lam hMax ρ K f) s := by
  have heq : cutoffFun lam hMax ρ K f = fun x ↦ max (ρ / lam) (min (f x) (K / (lam * hMax))) :=
    funext fun x ↦ cutoffFun_eq_min_max hlam hρK f x
  rw [heq]
  exact ContinuousOn.sup continuousOn_const (ContinuousOn.inf hf continuousOn_const)

end CutoffNonlinearity

section ModifiedSingleProblem

variable {N : ℕ}

/-- Predicate stating that a grid function $u_h$ solves the modified discrete single-equation
problem with $f$ replaced by the cutoff nonlinearity `cutoffFun lam G.hMax ρ K f`. -/
def IsModifiedSingleFDSolution (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (u : G.Node → ℝ) : Prop :=
  IsSingleFDSolution G lam (cutoffFun lam G.hMax ρ K f) u

lemma isModifiedSingleFDSolution_def (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (u : G.Node → ℝ) :
    IsModifiedSingleFDSolution G lam ρ K f u ↔
      IsSingleFDSolution G lam (cutoffFun lam G.hMax ρ K f) u := Iff.rfl

@[simp, grind =]
lemma isModifiedSingleFDSolution_iff (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (u : G.Node → ℝ) :
    IsModifiedSingleFDSolution G lam ρ K f u ↔
      IsSingleFDSolution G lam (cutoffFun lam G.hMax ρ K f) u := Iff.rfl

/-- If $f(u_h(x_\alpha)) = \widetilde{f}(u_h(x_\alpha))$ on all smooth boundary nodes, then $u_h$
solves the modified discrete problem if and only if it solves the original discrete problem. -/
lemma isSingleFDSolution_iff_of_cutoffFun_eq (G : RectGrid N) [NeZero N] (lam ρ K : ℝ)
    (f : ℝ → ℝ) (u : G.Node → ℝ)
    (heq : ∀ α, G.IsSmoothBoundary α → f (u α) = cutoffFun lam G.hMax ρ K f (u α)) :
    IsSingleFDSolution G lam f u ↔ IsModifiedSingleFDSolution G lam ρ K f u := by
  simp only [isModifiedSingleFDSolution_iff, isSingleFDSolution_iff]
  refine and_congr Iff.rfl (forall₂_congr fun α hα ↦ ?_)
  rw [heq α hα]

end ModifiedSingleProblem

section SuperSubSolutions

variable {N : ℕ}

/-- Supersolution interior height $M_K = 2 N K / h_*^2$. -/
noncomputable def superBoundM (G : RectGrid N) [NeZero N] (K : ℝ) : ℝ :=
  2 * (N : ℝ) * (K / G.hMin ^ 2)

lemma superBoundM_def (G : RectGrid N) [NeZero N] (K : ℝ) :
    superBoundM G K = 2 * (N : ℝ) * (K / G.hMin ^ 2) := rfl

/-- When $K > 0$, the supersolution constant $M_K = 2 N K / h_*^2$ is strictly positive. -/
lemma superBoundM_pos (G : RectGrid N) [NeZero N] {K : ℝ} (hK : 0 < K) :
    0 < superBoundM G K := by
  rw [superBoundM_def]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hh : 0 < G.hMin := G.hMin_pos
  positivity

/-- Discrete supersolution $\overline{u}_h$, equal to $M_K$ on interior nodes and $M_K + K$ on
boundary nodes. -/
noncomputable def superSol (G : RectGrid N) [NeZero N] (K : ℝ) (α : G.Node) : ℝ :=
  if G.IsInterior α then superBoundM G K else superBoundM G K + K

lemma superSol_def (G : RectGrid N) [NeZero N] (K : ℝ) (α : G.Node) :
    superSol G K α = if G.IsInterior α then superBoundM G K else superBoundM G K + K := rfl

/-- On interior nodes, `superSol G K` evaluates to `superBoundM G K`. -/
lemma superSol_of_isInterior (G : RectGrid N) [NeZero N] (K : ℝ) {α : G.Node}
    (hα : G.IsInterior α) : superSol G K α = superBoundM G K := by
  rw [superSol_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hα h

/-- On boundary nodes, `superSol G K` evaluates to `superBoundM G K + K`. -/
lemma superSol_of_isBoundary (G : RectGrid N) [NeZero N] (K : ℝ) {α : G.Node}
    (hα : G.IsBoundary α) : superSol G K α = superBoundM G K + K := by
  have hnot : ¬ G.IsInterior α := (G.isBoundary_iff_not_isInterior α).mp hα
  rw [superSol_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- When $K > 0$, the supersolution $\overline{u}_h$ is strictly positive at every grid node. -/
lemma superSol_pos (G : RectGrid N) [NeZero N] {K : ℝ} (hK : 0 < K) (α : G.Node) :
    0 < superSol G K α := by
  rw [superSol_def]
  have hM : 0 < superBoundM G K := superBoundM_pos G hK
  split_ifs <;> linarith

/-- Discrete subsolution $\underline{u}_h \equiv 0$. -/
def subSol (G : RectGrid N) : G.Node → ℝ := 0

lemma subSol_def (G : RectGrid N) : subSol G = 0 := rfl

/-- When $K > 0$, the subsolution $\underline{u}_h = 0$ lies pointwise below the supersolution
$\overline{u}_h$. -/
lemma subSol_le_superSol (G : RectGrid N) [NeZero N] {K : ℝ} (hK : 0 < K) (α : G.Node) :
    subSol G α ≤ superSol G K α := by
  rw [subSol_def, Pi.zero_apply]
  exact (superSol_pos G hK α).le

/-- Order box $\overline{\underline{S}}(\mathcal{T}_h) =
\{v_h : \mathrm{Node}(G) \to \mathbb{R} \mid \underline{u}_h \le v_h \le \overline{u}_h\}$. -/
def orderBox (G : RectGrid N) [NeZero N] (K : ℝ) : Set (G.Node → ℝ) :=
  {v | ∀ α, subSol G α ≤ v α ∧ v α ≤ superSol G K α}

lemma orderBox_def (G : RectGrid N) [NeZero N] (K : ℝ) :
    orderBox G K = {v | ∀ α, subSol G α ≤ v α ∧ v α ≤ superSol G K α} := rfl

@[simp, grind =]
lemma mem_orderBox_iff (G : RectGrid N) [NeZero N] (K : ℝ) (v : G.Node → ℝ) :
    v ∈ orderBox G K ↔ ∀ α, subSol G α ≤ v α ∧ v α ≤ superSol G K α := Iff.rfl

/-- When $K > 0$, the subsolution $\underline{u}_h$ belongs to `orderBox G K`. -/
lemma subSol_mem_orderBox (G : RectGrid N) [NeZero N] {K : ℝ} (hK : 0 < K) :
    subSol G ∈ orderBox G K :=
  fun α ↦ ⟨le_rfl, subSol_le_superSol G hK α⟩

/-- When $K > 0$, the supersolution $\overline{u}_h$ belongs to `orderBox G K`. -/
lemma superSol_mem_orderBox (G : RectGrid N) [NeZero N] {K : ℝ} (hK : 0 < K) :
    superSol G K ∈ orderBox G K :=
  fun α ↦ ⟨subSol_le_superSol G hK α, le_rfl⟩

/-- When $K > 0$, the order box `orderBox G K` is nonempty. -/
lemma orderBox_nonempty (G : RectGrid N) [NeZero N] {K : ℝ} (hK : 0 < K) :
    (orderBox G K).Nonempty :=
  ⟨subSol G, subSol_mem_orderBox G hK⟩

/-- The order box `orderBox G K` is a convex subset of `G.Node → ℝ`. -/
lemma convex_orderBox (G : RectGrid N) [NeZero N] (K : ℝ) :
    Convex ℝ (orderBox G K) := by
  have heq : orderBox G K = Set.pi Set.univ (fun α ↦ Set.Icc (subSol G α) (superSol G K α)) := by
    ext v
    simp only [mem_orderBox_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  rw [heq]
  exact convex_pi fun α _ ↦ convex_Icc (subSol G α) (superSol G K α)

/-- The order box `orderBox G K` is a compact subset of `G.Node → ℝ`. -/
lemma isCompact_orderBox (G : RectGrid N) [NeZero N] (K : ℝ) :
    IsCompact (orderBox G K) := by
  have heq : orderBox G K = Set.pi Set.univ (fun α ↦ Set.Icc (subSol G α) (superSol G K α)) := by
    ext v
    simp only [mem_orderBox_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  rw [heq]
  exact isCompact_univ_pi fun α ↦ isCompact_Icc

end SuperSubSolutions

section GrowthHypothesis

/-- Superlinear subcritical exponent condition: $N \ge 1$, $p > 1$, and additionally
$p < N / (N - 2)$ when $N \ge 3$. -/
def IsSubcriticalExp (N : ℕ) (p : ℝ) : Prop :=
  1 ≤ N ∧ 1 < p ∧ (3 ≤ N → p < (N : ℝ) / ((N : ℝ) - 2))

lemma isSubcriticalExp_def (N : ℕ) (p : ℝ) :
    IsSubcriticalExp N p ↔ 1 ≤ N ∧ 1 < p ∧ (3 ≤ N → p < (N : ℝ) / ((N : ℝ) - 2)) := Iff.rfl

@[simp, grind =]
lemma isSubcriticalExp_iff (N : ℕ) (p : ℝ) :
    IsSubcriticalExp N p ↔ 1 ≤ N ∧ 1 < p ∧ (3 ≤ N → p < (N : ℝ) / ((N : ℝ) - 2)) := Iff.rfl

/-- Superlinear subcritical asymptotic growth hypothesis $\mathrm{(H)}_\infty$: $p$ is subcritical,
$b > 0$, and $\lim_{s \to +\infty} f(s) / s^p = b$. -/
def SatisfiesGrowthInfty (N : ℕ) (f : ℝ → ℝ) (p b : ℝ) : Prop :=
  IsSubcriticalExp N p ∧ 0 < b ∧ Filter.Tendsto (fun s : ℝ ↦ f s / s ^ p) Filter.atTop (nhds b)

lemma satisfiesGrowthInfty_def (N : ℕ) (f : ℝ → ℝ) (p b : ℝ) :
    SatisfiesGrowthInfty N f p b ↔
      IsSubcriticalExp N p ∧ 0 < b ∧
        Filter.Tendsto (fun s : ℝ ↦ f s / s ^ p) Filter.atTop (nhds b) := Iff.rfl

@[simp, grind =]
lemma satisfiesGrowthInfty_iff (N : ℕ) (f : ℝ → ℝ) (p b : ℝ) :
    SatisfiesGrowthInfty N f p b ↔
      IsSubcriticalExp N p ∧ 0 < b ∧
        Filter.Tendsto (fun s : ℝ ↦ f s / s ^ p) Filter.atTop (nhds b) := Iff.rfl

/-- Under hypothesis $\mathrm{(H)}_\infty$, the ratio $f(s) / s$ diverges to $+\infty$ as
$s \to +\infty$. -/
lemma tendsto_div_id_atTop_of_satisfiesGrowthInfty {N : ℕ} {f : ℝ → ℝ} {p b : ℝ}
    (h : SatisfiesGrowthInfty N f p b) :
    Filter.Tendsto (fun s : ℝ ↦ f s / s) Filter.atTop Filter.atTop := by
  obtain ⟨⟨_, hp1, _⟩, hb, hlim⟩ := h
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hpow : Filter.Tendsto (fun s : ℝ ↦ s ^ (p - 1)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hp_sub
  have hprod :
      Filter.Tendsto (fun s : ℝ ↦ (f s / s ^ p) * s ^ (p - 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop hb hlim hpow
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  have hs_ne : s ≠ 0 := hs.ne'
  have hrpow : s ^ (p - 1) = s ^ p / s := by
    rw [Real.rpow_sub hs, Real.rpow_one]
  rw [hrpow]
  have hsp_ne : s ^ p ≠ 0 := (Real.rpow_pos_of_pos hs p).ne'
  field_simp [hs_ne, hsp_ne]

/-- Under hypothesis $\mathrm{(H)}_\infty$, for any threshold $M \in \mathbb{R}$ there exists a
strictly positive constant $C > 0$ such that $f(s) / s > M$ for all $s > C$. -/
lemma exists_apriori_const_of_satisfiesGrowthInfty {N : ℕ} {f : ℝ → ℝ} {p b : ℝ}
    (h : SatisfiesGrowthInfty N f p b) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s > C, f s / s > M := by
  have htend := tendsto_div_id_atTop_of_satisfiesGrowthInfty h
  have hev : ∀ᶠ s in Filter.atTop, M < f s / s :=
    htend.eventually (Filter.eventually_gt_atTop M)
  obtain ⟨C₀, hC₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1), fun s hs ↦ ?_⟩
  exact hC₀ s (le_of_lt (lt_of_le_of_lt (le_max_left C₀ 1) hs))

end GrowthHypothesis

section CoupledSystem

variable {N : ℕ}

/-- Predicate stating that a pair of grid functions $(u_{1,h}, u_{2,h})$ solves the discrete
coupled boundary value system with cross-coupled boundary nonlinearities $\lambda f(u_{2,h})$ and
$\lambda g(u_{1,h})$. -/
def IsCoupledFDSolution (G : RectGrid N) (lam : ℝ) (f g : ℝ → ℝ) (u₁ u₂ : G.Node → ℝ) : Prop :=
  (∀ α, G.IsInterior α → -G.laplacian u₁ α + u₁ α = 0) ∧
    (∀ α, G.IsInterior α → -G.laplacian u₂ α + u₂ α = 0) ∧
    (∀ α, G.IsSmoothBoundary α → G.normalDeriv u₁ α - lam * f (u₂ α) = 0) ∧
    (∀ α, G.IsSmoothBoundary α → G.normalDeriv u₂ α - lam * g (u₁ α) = 0)

lemma isCoupledFDSolution_def (G : RectGrid N) (lam : ℝ) (f g : ℝ → ℝ) (u₁ u₂ : G.Node → ℝ) :
    IsCoupledFDSolution G lam f g u₁ u₂ ↔
      (∀ α, G.IsInterior α → -G.laplacian u₁ α + u₁ α = 0) ∧
        (∀ α, G.IsInterior α → -G.laplacian u₂ α + u₂ α = 0) ∧
        (∀ α, G.IsSmoothBoundary α → G.normalDeriv u₁ α - lam * f (u₂ α) = 0) ∧
        (∀ α, G.IsSmoothBoundary α → G.normalDeriv u₂ α - lam * g (u₁ α) = 0) := Iff.rfl

@[simp, grind =]
lemma isCoupledFDSolution_iff (G : RectGrid N) (lam : ℝ) (f g : ℝ → ℝ) (u₁ u₂ : G.Node → ℝ) :
    IsCoupledFDSolution G lam f g u₁ u₂ ↔
      (∀ α, G.IsInterior α → -G.laplacian u₁ α + u₁ α = 0) ∧
        (∀ α, G.IsInterior α → -G.laplacian u₂ α + u₂ α = 0) ∧
        (∀ α, G.IsSmoothBoundary α → G.normalDeriv u₁ α - lam * f (u₂ α) = 0) ∧
        (∀ α, G.IsSmoothBoundary α → G.normalDeriv u₂ α - lam * g (u₁ α) = 0) := Iff.rfl

/-- If $f(0) = 0$ and $g(0) = 0$, then $(0, 0)$ solves the discrete coupled system. -/
lemma isCoupledFDSolution_zero_of_map_zero (G : RectGrid N) (lam : ℝ) {f g : ℝ → ℝ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    IsCoupledFDSolution G lam f g 0 0 := by
  refine ⟨fun α _ ↦ ?_, fun α _ ↦ ?_, fun α _ ↦ ?_, fun α _ ↦ ?_⟩
  · simp
  · simp
  · simp [hf0]
  · simp [hg0]

/-- Being a discrete coupled-system solution depends only on the values at active nodes. -/
lemma isCoupledFDSolution_congr_active (G : RectGrid N) (lam : ℝ) (f g : ℝ → ℝ)
    {u₁ v₁ u₂ v₂ : G.Node → ℝ}
    (hu : ∀ α, G.IsActive α → u₁ α = v₁ α)
    (hv : ∀ α, G.IsActive α → u₂ α = v₂ α) :
    IsCoupledFDSolution G lam f g u₁ u₂ ↔ IsCoupledFDSolution G lam f g v₁ v₂ := by
  simp only [isCoupledFDSolution_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine forall₂_congr fun α hα ↦ ?_
    rw [G.laplacian_congr_of_eqOn_isActive hu hα, hu α (Or.inl hα)]
  · refine forall₂_congr fun α hα ↦ ?_
    rw [G.laplacian_congr_of_eqOn_isActive hv hα, hv α (Or.inl hα)]
  · refine forall₂_congr fun α hα ↦ ?_
    rw [G.normalDeriv_congr_of_eqOn_isActive hu hα, hv α (Or.inr hα)]
  · refine forall₂_congr fun α hα ↦ ?_
    rw [G.normalDeriv_congr_of_eqOn_isActive hv hα, hu α (Or.inr hα)]

/-- Predicate stating that $(u_{1,h}, u_{2,h})$ solves the modified discrete coupled system with
both boundary nonlinearities clamped by `cutoffFun`. -/
def IsModifiedCoupledFDSolution (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f g : ℝ → ℝ)
    (u₁ u₂ : G.Node → ℝ) : Prop :=
  IsCoupledFDSolution G lam (cutoffFun lam G.hMax ρ K f) (cutoffFun lam G.hMax ρ K g) u₁ u₂

lemma isModifiedCoupledFDSolution_def (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f g : ℝ → ℝ)
    (u₁ u₂ : G.Node → ℝ) :
    IsModifiedCoupledFDSolution G lam ρ K f g u₁ u₂ ↔
      IsCoupledFDSolution G lam (cutoffFun lam G.hMax ρ K f)
        (cutoffFun lam G.hMax ρ K g) u₁ u₂ := Iff.rfl

@[simp, grind =]
lemma isModifiedCoupledFDSolution_iff (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f g : ℝ → ℝ)
    (u₁ u₂ : G.Node → ℝ) :
    IsModifiedCoupledFDSolution G lam ρ K f g u₁ u₂ ↔
      IsCoupledFDSolution G lam (cutoffFun lam G.hMax ρ K f)
        (cutoffFun lam G.hMax ρ K g) u₁ u₂ := Iff.rfl

/-- If $f(u_{2,h}(x_\alpha)) = \widetilde{f}(u_{2,h}(x_\alpha))$ and
$g(u_{1,h}(x_\alpha)) = \widetilde{g}(u_{1,h}(x_\alpha))$ on all smooth boundary nodes, then
$(u_{1,h}, u_{2,h})$ solves the modified coupled system if and only if it solves the original
coupled system. -/
lemma isCoupledFDSolution_iff_of_cutoffFun_eq (G : RectGrid N) [NeZero N] (lam ρ K : ℝ)
    (f g : ℝ → ℝ) (u₁ u₂ : G.Node → ℝ)
    (hf : ∀ α, G.IsSmoothBoundary α → f (u₂ α) = cutoffFun lam G.hMax ρ K f (u₂ α))
    (hg : ∀ α, G.IsSmoothBoundary α → g (u₁ α) = cutoffFun lam G.hMax ρ K g (u₁ α)) :
    IsCoupledFDSolution G lam f g u₁ u₂ ↔ IsModifiedCoupledFDSolution G lam ρ K f g u₁ u₂ := by
  simp only [isModifiedCoupledFDSolution_iff, isCoupledFDSolution_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · refine forall₂_congr fun α hα ↦ ?_
    rw [hf α hα]
  · refine forall₂_congr fun α hα ↦ ?_
    rw [hg α hα]

end CoupledSystem

end Papers.arxiv_2509_08990
