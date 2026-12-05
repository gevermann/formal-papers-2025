module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, "Degradation-based Energy
   Management for Microgrids in the Presence of Energy Storage Elements", arXiv:2503.09028 (v1),
   https://arxiv.org/abs/2503.09028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2503_09028.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# High-Level Decentralized Resource Allocation and Dual Consensus Control

Formalization of the high-level control layer for inverter-based resources (IBRs) from
Satish Vedula, *Degradation-based Energy Management for Microgrids in the Presence of Energy
Storage Elements* (`arXiv:2503.09028v1`), under standard Lean axioms:

- **Part 1 (Resource Allocation & Dual Decomposition)**: Primal resource allocation objective,
  Lagrangian separability into local subproblems, strong convexity, first-order optimality,
  existence and uniqueness of local primal minimizers, weak duality, supergradients and concavity
  of the dual function, strong duality under power balance, and equivalence between centralized
  and connected-graph consensus dual problems.
- **Part 2 (Primal Gradient Descent, Complexity & Step-Size Analysis)**: Contraction of 1D
  strongly monotone Lipschitz gradient steps, linear convergence of scalar and vector primal
  iterations, exact optimal step size minimizing the contraction factor (independent of penalty
  weight `β > 0`), iteration complexity `O(κ log(1/ε))`, and a concrete counterexample to the
  paper's stated step size `α = 2 / (L + μ β)`.
- **Part 3 (Quadratic Closed-Form Current Reference, Dual Consensus & 3-IBR Witness)**:
  Closed-form quadratic allocation showing inverse-penalty power sharing, exact `-1 / β`
  factorization and strict monotonicity of the reference current magnitude in `β > 0`, sum
  conservation and balance at fixed points of the dual consensus update, kernel characterization
  of the graph Laplacian and weight matrix on connected graphs, and the 3-IBR path-graph
  fault-reallocation witness.

## Source correspondence

From `chapter6.tex` (`arXiv:2503.09028v1`, lines 150-239):
- Lines 151-194 (`\label{Main_Opt}`, `\label{Reactive_opt}`, `\label{Main_Dual}`,
  `\label{Second_Dual}`): `ibrResourceObjective`, `ibrLagrangian`, `ibrLocalObj`,
  `ibrLagrangian_separable`, `strongConvexOn_ibrLocalObj`, `isMinOn_ibrLocalObj_iff`,
  `ibrLocalObj_min_unique`, `exists_isMinOn_ibrLocalObj`, `ibrDualFun`, `ibrLocalDualFun`,
  `ibrDualFun_eq_sum_local`, `ibr_weak_duality`, `ibrDualFun_supergradient`,
  `concaveOn_ibrDualFun`, `ibr_strong_duality_of_balance`, `eq_const_of_connected_adj_eq`,
  `consensus_dual_equiv_centralized`.
- Lines 206-221 (`\label{Network_Opt}`, `\label{convergence}`): `primalGradStep`,
  `primalGradIter`, `gradStep_contraction_1d`, `primalGradStep_contraction`,
  `primalGradIter_linear_convergence`, `primalGradIter_vec_linear_convergence`,
  `optimal_stepSize_minimizes_contraction`, `primalGradIter_complexity`,
  `chapter6_stepSize_counterexample`.
- Lines 206-238 (`\label{current_ref}`, `\label{closed_current_ref}`, `\label{Sim}`):
  `quad_primal_min_eq`, `quad_resource_allocation_closed_form`, `refCurrent_quad_eq`,
  `paperRefCurrent_quad_eq`, `norm_refCurrent_quad_eq`, `norm_refCurrent_strictAnti_beta`,
  `dualConsensusStep`, `dualConsensusStep_sum`, `dualConsensusStep_fixedPoint_balance`,
  `lapMatrix_mulVec_eq_zero_iff_const_of_connected`, `laplacianWeightMatrix_fixedPoint_iff_const`,
  `ibrPathGraph3`, `ibrPathGraph3_connected`, `ibrPathGraph3_laplacianWeightMatrix`,
  `ibrFault3_reallocation`.
-/

public section

namespace Papers.arxiv_2503_09028

open Real Set Finset Matrix Filter
open scoped RealInnerProductSpace BigOperators

/-! ### Part 1: Resource Allocation Problem & Decentralized Dual Decomposition -/

/-- Weighted aggregate cost objective `∑ᵢ (βᵢ / 2) fᵢ(pᵢ)` for `n` inverter-based resources. -/
noncomputable def ibrResourceObjective {n : ℕ} (β : Fin n → ℝ) (f : Fin n → ℝ → ℝ)
    (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (β i / 2) * f i (p i)

theorem ibrResourceObjective_def {n : ℕ} (β : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (p : Fin n → ℝ) :
    ibrResourceObjective β f p = ∑ i : Fin n, (β i / 2) * f i (p i) := by rfl

/-- Equality-constrained Lagrangian `∑ᵢ (βᵢ / 2) fᵢ(pᵢ) + λ (∑ᵢ pᵢ - pA)`. -/
noncomputable def ibrLagrangian {n : ℕ} (β : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (pA : ℝ)
    (p : Fin n → ℝ) (lam : ℝ) : ℝ :=
  ∑ i : Fin n, (β i / 2) * f i (p i) + lam * (∑ i : Fin n, p i - pA)

theorem ibrLagrangian_def {n : ℕ} (β : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (pA : ℝ) (p : Fin n → ℝ)
    (lam : ℝ) :
    ibrLagrangian β f pA p lam =
      ∑ i : Fin n, (β i / 2) * f i (p i) + lam * (∑ i : Fin n, p i - pA) := by rfl

/-- Local primal objective `(βᵢ / 2) fᵢ(pᵢ) + λᵢ pᵢ` for an individual inverter. -/
noncomputable def ibrLocalObj (βi : ℝ) (fi : ℝ → ℝ) (lami : ℝ) (pi : ℝ) : ℝ :=
  (βi / 2) * fi pi + lami * pi

theorem ibrLocalObj_def (βi : ℝ) (fi : ℝ → ℝ) (lami : ℝ) (pi : ℝ) :
    ibrLocalObj βi fi lami pi = (βi / 2) * fi pi + lami * pi := by rfl

/-- The global Lagrangian separates additively across individual inverters up to `-λ pA`. -/
theorem ibrLagrangian_separable {n : ℕ} (β : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (pA : ℝ)
    (p : Fin n → ℝ) (lam : ℝ) :
    ibrLagrangian β f pA p lam =
      ∑ i : Fin n, ibrLocalObj (β i) (f i) lam (p i) - lam * pA := by
  simp only [ibrLagrangian_def, ibrLocalObj_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Scaling a `μ`-strongly convex cost by `βᵢ / 2 > 0` and adding a linear term preserves strong
convexity with modulus `(βᵢ / 2) * μ`. -/
theorem strongConvexOn_ibrLocalObj {μ βi : ℝ} {fi : ℝ → ℝ} (hβ : 0 < βi)
    (hf : StrongConvexOn Set.univ μ fi) (lami : ℝ) :
    StrongConvexOn Set.univ ((βi / 2) * μ) (ibrLocalObj βi fi lami) := by
  rw [strongConvexOn_iff_convex] at hf ⊢
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (βi / 2) * (fi x - μ / 2 * ‖x‖ ^ 2)) :=
    hf.smul (by positivity)
  have h2 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ lami * x) :=
    (LinearMap.mul ℝ ℝ lami).convexOn convex_univ
  convert h1.add h2 using 1
  ext x
  simp only [ibrLocalObj_def, Pi.add_apply]
  ring

private lemma hasDerivAt_ibrLocalObj {βi : ℝ} {fi fi' : ℝ → ℝ} {lami x : ℝ}
    (h : HasDerivAt fi (fi' x) x) :
    HasDerivAt (ibrLocalObj βi fi lami) ((βi / 2) * fi' x + lami) x := by
  have h1 : HasDerivAt (fun p ↦ (βi / 2) * fi p) ((βi / 2) * fi' x) x := h.const_mul (βi / 2)
  have h2 : HasDerivAt (fun p ↦ lami * p) lami x := by
    simpa using (hasDerivAt_id x).const_mul lami
  convert h1.fun_add h2 using 1
  ext p
  exact ibrLocalObj_def βi fi lami p

private lemma hasFDerivAt_real_of_hasDerivAt {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) :
    HasFDerivAt g (innerSL ℝ g') x := by
  convert h.hasFDerivAt using 1
  ext
  simp

/-- First-order characterization of global minimizers of the strongly convex local objective. -/
theorem isMinOn_ibrLocalObj_iff {μ βi : ℝ} {fi fi' : ℝ → ℝ}
    (hμ : 0 < μ) (hβ : 0 < βi) (hf : StrongConvexOn Set.univ μ fi)
    (hdf : ∀ x : ℝ, HasDerivAt fi (fi' x) x) (lami pStar : ℝ) :
    IsMinOn (ibrLocalObj βi fi lami) Set.univ pStar ↔ (βi / 2) * fi' pStar + lami = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin (ibrLocalObj βi fi lami) pStar :=
      hmin.isLocalMin Filter.univ_mem
    exact hloc.hasDerivAt_eq_zero (hasDerivAt_ibrLocalObj (hdf pStar))
  · intro hzero y _
    have hsc := strongConvexOn_ibrLocalObj hβ hf lami
    have hfd : HasFDerivAt (ibrLocalObj βi fi lami)
        (innerSL ℝ ((βi / 2) * fi' pStar + lami)) pStar :=
      hasFDerivAt_real_of_hasDerivAt (hasDerivAt_ibrLocalObj (hdf pStar))
    have hineq := hsc.add_inner_add_half_le_of_hasFDerivAt
      (g := fun _ ↦ (βi / 2) * fi' pStar + lami) hfd y
    rw [hzero] at hineq
    simp only [inner_zero_left, add_zero] at hineq
    have hpos : 0 ≤ (βi / 2) * μ / 2 * ‖y - pStar‖ ^ 2 := by positivity
    change ibrLocalObj βi fi lami pStar ≤ ibrLocalObj βi fi lami y
    linarith

/-- The global minimizer of `ibrLocalObj` is unique whenever `μ > 0` and `βᵢ > 0`. -/
theorem ibrLocalObj_min_unique {μ βi : ℝ} {fi : ℝ → ℝ} (hμ : 0 < μ) (hβ : 0 < βi)
    (hf : StrongConvexOn Set.univ μ fi) (lami : ℝ) {p₁ p₂ : ℝ}
    (h₁ : IsMinOn (ibrLocalObj βi fi lami) Set.univ p₁)
    (h₂ : IsMinOn (ibrLocalObj βi fi lami) Set.univ p₂) :
    p₁ = p₂ := by
  have hsc := strongConvexOn_ibrLocalObj hβ hf lami
  have hquad := hsc.half_mul_norm_sub_sq_le_of_isMin h₁ p₂
  have hle : ibrLocalObj βi fi lami p₂ ≤ ibrLocalObj βi fi lami p₁ := h₂ (Set.mem_univ p₁)
  have hc : 0 < (βi / 2) * μ / 2 := by positivity
  have hnsq : ‖p₂ - p₁‖ ^ 2 ≤ 0 := by nlinarith
  have hn0 : ‖p₂ - p₁‖ = 0 := by nlinarith [norm_nonneg (p₂ - p₁)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn0)).symm

private lemma convexOn_ray_lower_bound {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h)
    {t s : ℝ} (ht : 1 ≤ t) :
    h 0 - (h 0 - h s) * t ≤ h (t * s) := by
  have htpos : 0 < t := by linarith
  have ha : 0 ≤ 1 / t := by positivity
  have hb : 0 ≤ 1 - 1 / t := by
    have : 1 / t ≤ 1 := by rw [div_le_one htpos]; exact ht
    linarith
  have hcomb : (1 / t) • (t * s) + (1 - 1 / t) • (0 : ℝ) = s := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp [htpos.ne']
  have hineq := hh.2 (Set.mem_univ (t * s)) (Set.mem_univ (0 : ℝ)) ha hb (by ring)
  rw [hcomb] at hineq
  simp only [smul_eq_mul] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq htpos.le
  have h1 : t * (1 / t * h (t * s) + (1 - 1 / t) * h 0) = h (t * s) + (t - 1) * h 0 := by
    field_simp [htpos.ne']
  linarith

private lemma convexOn_linear_lower_bound {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ |x| → h 0 - C * |x| ≤ h x := by
  refine ⟨max |h 0 - h 1| |h 0 - h (-1)|, le_trans (abs_nonneg _) (le_max_left _ _), ?_⟩
  intro x hx
  set C := max |h 0 - h 1| |h 0 - h (-1)|
  rcases le_or_gt 0 x with hx0 | hx0
  · have hx1 : 1 ≤ x := by rwa [abs_of_nonneg hx0] at hx
    have hray := convexOn_ray_lower_bound hh (s := 1) hx1
    have hC : h 0 - h 1 ≤ C := (le_abs_self _).trans (le_max_left _ _)
    rw [mul_one] at hray
    rw [abs_of_nonneg hx0]
    nlinarith
  · have hx1 : 1 ≤ -x := by rwa [abs_of_neg hx0] at hx
    have hray := convexOn_ray_lower_bound hh (s := -1) hx1
    have hC : h 0 - h (-1) ≤ C := (le_abs_self _).trans (le_max_right _ _)
    rw [show -x * (-1 : ℝ) = x by ring] at hray
    rw [abs_of_neg hx0]
    nlinarith

/-- Every strongly convex local objective (`μ > 0, βᵢ > 0`) attains a global minimizer on `ℝ`. -/
theorem exists_isMinOn_ibrLocalObj {μ βi : ℝ} {fi : ℝ → ℝ} (hμ : 0 < μ) (hβ : 0 < βi)
    (hf : StrongConvexOn Set.univ μ fi) (lami : ℝ) :
    ∃ pStar : ℝ, IsMinOn (ibrLocalObj βi fi lami) Set.univ pStar := by
  set g : ℝ → ℝ := ibrLocalObj βi fi lami
  set m : ℝ := (βi / 2) * μ
  have hm : 0 < m := by positivity
  have hsc : StrongConvexOn Set.univ m g := strongConvexOn_ibrLocalObj hβ hf lami
  have hconv_h : ConvexOn ℝ Set.univ (fun x : ℝ ↦ g x - m / 2 * ‖x‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hsc
  have hcont_g : Continuous g := by
    have hconv_g : ConvexOn ℝ Set.univ g := hsc.convexOn (fun _ ↦ by positivity)
    exact continuousOn_univ.mp (hconv_g.continuousOn isOpen_univ)
  obtain ⟨C, _, hC⟩ := convexOn_linear_lower_bound hconv_h
  set R : ℝ := max 1 (2 * C / m)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨pStar, _, hpStar_min⟩ := isCompact_Icc.exists_isMinOn hne hcont_g.continuousOn
  refine ⟨pStar, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-R) R
  · exact hpStar_min hx
  · have habs : R < |x| := by
      by_contra hle
      push Not at hle
      exact hx (abs_le.mp hle)
    have hlow := hC x (le_trans hR1 habs.le)
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, Real.norm_eq_abs,
      sq_abs] at hlow
    have hCR : C ≤ m / 2 * |x| := by
      have hlt : 2 * C / m ≤ |x| := le_trans (le_max_right _ _) habs.le
      have := mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ m / 2)
      have heq : m / 2 * (2 * C / m) = C := by field_simp [hm.ne']
      linarith
    have hgx : g 0 ≤ g x := by
      have hpos : 0 ≤ (m / 2 * |x| - C) * |x| := mul_nonneg (by linarith) (abs_nonneg x)
      have hident : m / 2 * x ^ 2 - C * |x| = (m / 2 * |x| - C) * |x| := by
        rw [← sq_abs x, sq |x|]; ring
      linarith
    exact le_trans (hpStar_min ⟨by linarith, by linarith⟩) hgx

/-- Global Lagrangian dual function evaluated along a primal minimizer map `pStar`. -/
noncomputable def ibrDualFun {n : ℕ} (β : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (pA : ℝ)
    (pStar : ℝ → Fin n → ℝ) (lam : ℝ) : ℝ :=
  ibrLagrangian β f pA (pStar lam) lam

theorem ibrDualFun_def {n : ℕ} (β : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (pA : ℝ)
    (pStar : ℝ → Fin n → ℝ) (lam : ℝ) :
    ibrDualFun β f pA pStar lam = ibrLagrangian β f pA (pStar lam) lam := by rfl

/-- Local dual function `gᵢ(λᵢ) = (βᵢ / 2) fᵢ(pᵢ*(λᵢ)) + λᵢ (pᵢ*(λᵢ) - p_{A,i})`. -/
noncomputable def ibrLocalDualFun (βi : ℝ) (fi : ℝ → ℝ) (pA_i : ℝ) (pStar_i : ℝ → ℝ)
    (lami : ℝ) : ℝ :=
  ibrLocalObj βi fi lami (pStar_i lami) - lami * pA_i

theorem ibrLocalDualFun_def (βi : ℝ) (fi : ℝ → ℝ) (pA_i : ℝ) (pStar_i : ℝ → ℝ) (lami : ℝ) :
    ibrLocalDualFun βi fi pA_i pStar_i lami =
      ibrLocalObj βi fi lami (pStar_i lami) - lami * pA_i := by rfl

/-- For any local reference split `pA_vec` summing to `pA`, the global dual function decomposes
as the sum of the local dual functions. -/
theorem ibrDualFun_eq_sum_local {n : ℕ} (β : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (pA : ℝ)
    (pA_vec : Fin n → ℝ) (hpA : ∑ i : Fin n, pA_vec i = pA)
    (pStar : ℝ → Fin n → ℝ) (lam : ℝ) :
    ibrDualFun β f pA pStar lam =
      ∑ i : Fin n, ibrLocalDualFun (β i) (f i) (pA_vec i) (fun l ↦ pStar l i) lam := by
  rw [ibrDualFun_def, ibrLagrangian_separable]
  simp only [ibrLocalDualFun_def, Finset.sum_sub_distrib, ← Finset.mul_sum, hpA]

/-- Specializing the dual decomposition to the first-node reference assignment (`pA` at index `0`
and `0` elsewhere) when `0 < n`. -/
theorem ibrDualFun_eq_sum_local_nodeZero {n : ℕ} (hn : 0 < n) (β : Fin n → ℝ)
    (f : Fin n → ℝ → ℝ) (pA : ℝ) (pStar : ℝ → Fin n → ℝ) (lam : ℝ) :
    ibrDualFun β f pA pStar lam =
      ∑ i : Fin n,
        ibrLocalDualFun (β i) (f i) (if i.val = 0 then pA else 0) (fun l ↦ pStar l i) lam := by
  apply ibrDualFun_eq_sum_local
  have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi
    have hne : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
    simp [hne]
  · intro h; exact absurd h0 h

/-- Weak duality: the dual function lower-bounds the primal objective on every feasible allocation
`∑ᵢ pᵢ = pA`. -/
theorem ibr_weak_duality {n : ℕ} {β : Fin n → ℝ} {f : Fin n → ℝ → ℝ} {pA : ℝ}
    {pStar : ℝ → Fin n → ℝ} {lam : ℝ}
    (hmin : ∀ i : Fin n, IsMinOn (ibrLocalObj (β i) (f i) lam) Set.univ (pStar lam i))
    {p : Fin n → ℝ} (hfeas : ∑ i : Fin n, p i = pA) :
    ibrDualFun β f pA pStar lam ≤ ibrResourceObjective β f p := by
  rw [ibrDualFun_def, ibrLagrangian_separable]
  have hsum : ∑ i : Fin n, ibrLocalObj (β i) (f i) lam (pStar lam i) ≤
      ∑ i : Fin n, ibrLocalObj (β i) (f i) lam (p i) :=
    Finset.sum_le_sum fun i _ ↦ hmin i (Set.mem_univ (p i))
  have hlag : ibrLagrangian β f pA p lam = ibrResourceObjective β f p := by
    rw [ibrLagrangian_def, ibrResourceObjective_def, hfeas, sub_self, mul_zero, add_zero]
  rw [ibrLagrangian_separable] at hlag
  linarith

/-- The aggregate power residual `∑ᵢ pᵢ*(λ) - pA` is a supergradient of the dual function at `λ`.
-/
theorem ibrDualFun_supergradient {n : ℕ} {β : Fin n → ℝ} {f : Fin n → ℝ → ℝ} {pA : ℝ}
    {pStar : ℝ → Fin n → ℝ} {lam lam' : ℝ}
    (hmin' : ∀ i : Fin n, IsMinOn (ibrLocalObj (β i) (f i) lam') Set.univ (pStar lam' i)) :
    ibrDualFun β f pA pStar lam' ≤
      ibrDualFun β f pA pStar lam + (∑ i : Fin n, pStar lam i - pA) * (lam' - lam) := by
  rw [ibrDualFun_def, ibrDualFun_def, ibrLagrangian_separable]
  have hsum : ∑ i : Fin n, ibrLocalObj (β i) (f i) lam' (pStar lam' i) ≤
      ∑ i : Fin n, ibrLocalObj (β i) (f i) lam' (pStar lam i) :=
    Finset.sum_le_sum fun i _ ↦ hmin' i (Set.mem_univ (pStar lam i))
  have hrew : ∑ i : Fin n, ibrLocalObj (β i) (f i) lam' (pStar lam i) - lam' * pA =
      ibrLagrangian β f pA (pStar lam) lam + (∑ i : Fin n, pStar lam i - pA) * (lam' - lam) := by
    rw [← ibrLagrangian_separable, ibrLagrangian_def, ibrLagrangian_def]
    ring
  linarith

/-- The Lagrangian dual function `λ ↦ g(λ)` is concave on `ℝ`. -/
theorem concaveOn_ibrDualFun {n : ℕ} {β : Fin n → ℝ} {f : Fin n → ℝ → ℝ} {pA : ℝ}
    {pStar : ℝ → Fin n → ℝ}
    (hmin : ∀ lam : ℝ, ∀ i : Fin n,
      IsMinOn (ibrLocalObj (β i) (f i) lam) Set.univ (pStar lam i)) :
    ConcaveOn ℝ Set.univ (ibrDualFun β f pA pStar) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set lam := a * x + b * y
  have hx : ibrDualFun β f pA pStar x ≤ ibrLagrangian β f pA (pStar lam) x := by
    rw [ibrDualFun_def, ibrLagrangian_separable, ibrLagrangian_separable]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      hmin x i (Set.mem_univ (pStar lam i))
    linarith
  have hy : ibrDualFun β f pA pStar y ≤ ibrLagrangian β f pA (pStar lam) y := by
    rw [ibrDualFun_def, ibrLagrangian_separable, ibrLagrangian_separable]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      hmin y i (Set.mem_univ (pStar lam i))
    linarith
  have haff : a * ibrLagrangian β f pA (pStar lam) x + b * ibrLagrangian β f pA (pStar lam) y =
      ibrDualFun β f pA pStar lam := by
    rw [ibrDualFun_def, ibrLagrangian_def, ibrLagrangian_def, ibrLagrangian_def]
    dsimp only [lam]
    linear_combination (∑ i : Fin n, (β i / 2) * f i (pStar lam i)) * hab
  simp only [smul_eq_mul]
  calc a * ibrDualFun β f pA pStar x + b * ibrDualFun β f pA pStar y
      ≤ a * ibrLagrangian β f pA (pStar lam) x + b * ibrLagrangian β f pA (pStar lam) y := by
        nlinarith
    _ = ibrDualFun β f pA pStar (a * x + b * y) := haff

/-- Strong duality under power balance: if the primal minimizer at `λ*` satisfies
`∑ᵢ pᵢ*(λ*) = pA`, then the duality gap vanishes, `p*(λ*)` solves the primal problem, and `λ*`
maximizes the dual function. -/
theorem ibr_strong_duality_of_balance {n : ℕ} {β : Fin n → ℝ} {f : Fin n → ℝ → ℝ} {pA : ℝ}
    {pStar : ℝ → Fin n → ℝ} {lamStar : ℝ}
    (hmin : ∀ lam : ℝ, ∀ i : Fin n,
      IsMinOn (ibrLocalObj (β i) (f i) lam) Set.univ (pStar lam i))
    (hbal : ∑ i : Fin n, pStar lamStar i = pA) :
    ibrDualFun β f pA pStar lamStar = ibrResourceObjective β f (pStar lamStar) ∧
      (∀ p : Fin n → ℝ, ∑ i : Fin n, p i = pA →
        ibrResourceObjective β f (pStar lamStar) ≤ ibrResourceObjective β f p) ∧
      IsMaxOn (ibrDualFun β f pA pStar) Set.univ lamStar := by
  have heq : ibrDualFun β f pA pStar lamStar = ibrResourceObjective β f (pStar lamStar) := by
    rw [ibrDualFun_def, ibrLagrangian_def, ibrResourceObjective_def, hbal, sub_self, mul_zero,
      add_zero]
  refine ⟨heq, ?_, ?_⟩
  · intro p hp
    rw [← heq]
    exact ibr_weak_duality (hmin lamStar) hp
  · intro lam _
    calc ibrDualFun β f pA pStar lam
        ≤ ibrResourceObjective β f (pStar lamStar) := ibr_weak_duality (hmin lam) hbal
      _ = ibrDualFun β f pA pStar lamStar := heq.symm

/-- On a connected graph, any node-valued function constant across every edge is globally
constant. -/
theorem eq_const_of_connected_adj_eq {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {lam : V → ℝ} (hadj : ∀ i j : V, G.Adj i j → lam i = lam j) (i j : V) :
    lam i = lam j := by
  obtain ⟨w⟩ := hG i j
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

/-- On a connected graph `G`, maximizing `∑ᵢ gᵢ(λᵢ)` subject to edge-wise consensus `λᵢ = λⱼ` is
equivalent to maximizing the centralized dual objective `∑ᵢ gᵢ(c)` over `c ∈ ℝ`. -/
theorem consensus_dual_equiv_centralized {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (g : V → ℝ → ℝ) (cStar : ℝ) :
    IsMaxOn (fun lam : V → ℝ ↦ ∑ i : V, g i (lam i))
      {lam : V → ℝ | ∀ i j : V, G.Adj i j → lam i = lam j} (fun _ ↦ cStar) ↔
      IsMaxOn (fun c : ℝ ↦ ∑ i : V, g i c) Set.univ cStar := by
  constructor
  · intro hmax c _
    have hmem : (fun _ : V ↦ c) ∈ {lam : V → ℝ | ∀ i j : V, G.Adj i j → lam i = lam j} :=
      fun _ _ _ ↦ rfl
    exact hmax hmem
  · intro hmax lam hlam
    obtain ⟨v0⟩ := hG.nonempty
    have hconst : ∀ i : V, lam i = lam v0 :=
      fun i ↦ eq_const_of_connected_adj_eq hG hlam i v0
    have hrew : ∑ i : V, g i (lam i) = ∑ i : V, g i (lam v0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hconst i]
    change ∑ i : V, g i (lam i) ≤ ∑ i : V, g i cStar
    rw [hrew]
    exact hmax (Set.mem_univ (lam v0))

/-! ### Part 2: Primal Gradient-Descent Contraction, Complexity & Step-Size Analysis -/

/-- One gradient-descent step on the local primal objective `(βᵢ / 2) fᵢ(p) + λᵢ p`. -/
noncomputable def primalGradStep (α βi lami : ℝ) (fi' : ℝ → ℝ) (p : ℝ) : ℝ :=
  p - α * ((βi / 2) * fi' p + lami)

theorem primalGradStep_def (α βi lami : ℝ) (fi' : ℝ → ℝ) (p : ℝ) :
    primalGradStep α βi lami fi' p = p - α * ((βi / 2) * fi' p + lami) := by rfl

/-- `N`-step primal gradient-descent iterate starting from `p0`. -/
noncomputable def primalGradIter (α βi lami : ℝ) (fi' : ℝ → ℝ) (N : ℕ) (p0 : ℝ) : ℝ :=
  (primalGradStep α βi lami fi')^[N] p0

theorem primalGradIter_def (α βi lami : ℝ) (fi' : ℝ → ℝ) (N : ℕ) (p0 : ℝ) :
    primalGradIter α βi lami fi' N p0 = (primalGradStep α βi lami fi')^[N] p0 := by rfl

@[simp]
theorem primalGradIter_zero (α βi lami : ℝ) (fi' : ℝ → ℝ) (p0 : ℝ) :
    primalGradIter α βi lami fi' 0 p0 = p0 := by
  simp [primalGradIter_def]

@[simp]
theorem primalGradIter_succ (α βi lami : ℝ) (fi' : ℝ → ℝ) (N : ℕ) (p0 : ℝ) :
    primalGradIter α βi lami fi' (N + 1) p0 =
      primalGradStep α βi lami fi' (primalGradIter α βi lami fi' N p0) := by
  simp [primalGradIter_def, Function.iterate_succ_apply']

/-- Exact 1D contraction bound for a gradient step `x ↦ x - α g(x)` when `g` has two-sided
slope bounds `m (x - y) ≤ g(x) - g(y) ≤ M (x - y)`. -/
theorem gradStep_contraction_1d {m M α : ℝ} {g : ℝ → ℝ} (hα : 0 ≤ α)
    (hg : ∀ x y : ℝ, y ≤ x → m * (x - y) ≤ g x - g y ∧ g x - g y ≤ M * (x - y))
    (x y : ℝ) :
    |(x - α * g x) - (y - α * g y)| ≤ max |1 - α * m| |1 - α * M| * |x - y| := by
  have haux : ∀ a b : ℝ, b ≤ a →
      |(a - α * g a) - (b - α * g b)| ≤ max |1 - α * m| |1 - α * M| * (a - b) := by
    intro a b hba
    set ρ := max |1 - α * m| |1 - α * M|
    have hgm := (hg a b hba).1
    have hgM := (hg a b hba).2
    have hlow : (1 - α * M) * (a - b) ≤ (a - α * g a) - (b - α * g b) := by
      have : α * (g a - g b) ≤ α * (M * (a - b)) := mul_le_mul_of_nonneg_left hgM hα
      linarith
    have hup : (a - α * g a) - (b - α * g b) ≤ (1 - α * m) * (a - b) := by
      have : α * (m * (a - b)) ≤ α * (g a - g b) := mul_le_mul_of_nonneg_left hgm hα
      linarith
    have hρ1 : 1 - α * m ≤ ρ := (le_abs_self _).trans (le_max_left _ _)
    have hρ2 : -ρ ≤ 1 - α * M := by
      have : -(1 - α * M) ≤ ρ := (neg_le_abs _).trans (le_max_right _ _)
      linarith
    rw [abs_le]
    constructor <;> nlinarith
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact haux x y hyx
  · rw [abs_sub_comm (x - α * g x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact haux y x hxy

/-- Contraction bound for `primalGradStep` when `fᵢ` is `μ`-strongly convex and `L`-smooth. -/
theorem primalGradStep_contraction {μ L βi α : ℝ} {fi fi' : ℝ → ℝ}
    (hβ : 0 < βi) (hα : 0 ≤ α)
    (hf : StrongConvexOn Set.univ μ fi)
    (hdf : ∀ x : ℝ, HasDerivAt fi (fi' x) x)
    (hL : ∀ x y : ℝ, |fi' x - fi' y| ≤ L * |x - y|)
    (lami x y : ℝ) :
    |primalGradStep α βi lami fi' x - primalGradStep α βi lami fi' y| ≤
      max |1 - α * ((βi / 2) * μ)| |1 - α * ((βi / 2) * L)| * |x - y| := by
  have hg : ∀ a b : ℝ, b ≤ a →
      ((βi / 2) * μ) * (a - b) ≤ ((βi / 2) * fi' a + lami) - ((βi / 2) * fi' b + lami) ∧
      ((βi / 2) * fi' a + lami) - ((βi / 2) * fi' b + lami) ≤ ((βi / 2) * L) * (a - b) := by
    intro a b hba
    have hmono : μ * (a - b) ≤ fi' a - fi' b := by
      rcases eq_or_lt_of_le hba with rfl | hlt
      · simp
      · have hfd : ∀ z : ℝ, HasFDerivAt fi (innerSL ℝ (fi' z)) z :=
          fun z ↦ hasFDerivAt_real_of_hasDerivAt (hdf z)
        have hsc := strongConvex_inner_sub_grad_ge hf hfd a b
        simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at hsc
        have hpos : 0 < a - b := sub_pos.mpr hlt
        nlinarith
    have hlip : fi' a - fi' b ≤ L * (a - b) := by
      have h1 := (le_abs_self (fi' a - fi' b)).trans (hL a b)
      rwa [abs_of_nonneg (sub_nonneg.mpr hba)] at h1
    constructor <;> nlinarith
  simpa only [primalGradStep_def] using gradStep_contraction_1d hα hg x y

/-- Strict contraction (`ρ < 1`) whenever `0 < α < 4 / (βᵢ L)` with `0 < μ ≤ L` and `0 < βᵢ`. -/
theorem primalGradStep_contraction_lt_one {μ L βi α : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 0 < βi) (hα0 : 0 < α) (hα : α < 4 / (βi * L)) :
    max |1 - α * ((βi / 2) * μ)| |1 - α * ((βi / 2) * L)| < 1 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hαβL : α * (βi * L) < 4 := (lt_div_iff₀ (mul_pos hβ hL)).mp hα
  have hμpos : 0 < α * ((βi / 2) * μ) := by positivity
  have hLpos : 0 < α * ((βi / 2) * L) := by positivity
  have hμle : α * ((βi / 2) * μ) ≤ α * ((βi / 2) * L) := by nlinarith
  have h1 : |1 - α * ((βi / 2) * μ)| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h2 : |1 - α * ((βi / 2) * L)| < 1 := by rw [abs_lt]; constructor <;> linarith
  exact max_lt h1 h2

/-- Linear convergence of scalar primal gradient descent to the unique minimizer `p*`, together
with the `ρ^(N - 1)` bound when `1 ≤ N` and `ρ ≤ 1`. -/
theorem primalGradIter_linear_convergence {μ L βi α : ℝ} {fi fi' : ℝ → ℝ}
    (hμ : 0 < μ) (hβ : 0 < βi) (hα : 0 ≤ α)
    (hf : StrongConvexOn Set.univ μ fi)
    (hdf : ∀ x : ℝ, HasDerivAt fi (fi' x) x)
    (hL : ∀ x y : ℝ, |fi' x - fi' y| ≤ L * |x - y|)
    {lami pStar : ℝ} (hmin : IsMinOn (ibrLocalObj βi fi lami) Set.univ pStar)
    (N : ℕ) (p0 : ℝ) :
    let ρ := max |1 - α * ((βi / 2) * μ)| |1 - α * ((βi / 2) * L)|
    |primalGradIter α βi lami fi' N p0 - pStar| ≤ ρ ^ N * |p0 - pStar| ∧
      (1 ≤ N → ρ ≤ 1 → |primalGradIter α βi lami fi' N p0 - pStar| ≤ ρ ^ (N - 1) * |p0 - pStar|)
    := by
  dsimp only
  set ρ := max |1 - α * ((βi / 2) * μ)| |1 - α * ((βi / 2) * L)|
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hfix : primalGradStep α βi lami fi' pStar = pStar := by
    have hzero := (isMinOn_ibrLocalObj_iff hμ hβ hf hdf lami pStar).mp hmin
    rw [primalGradStep_def, hzero, mul_zero, sub_zero]
  have hmain : ∀ k : ℕ, |primalGradIter α βi lami fi' k p0 - pStar| ≤ ρ ^ k * |p0 - pStar| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc |primalGradIter α βi lami fi' (k + 1) p0 - pStar|
          = |primalGradStep α βi lami fi' (primalGradIter α βi lami fi' k p0) -
              primalGradStep α βi lami fi' pStar| := by rw [primalGradIter_succ, hfix]
        _ ≤ ρ * |primalGradIter α βi lami fi' k p0 - pStar| :=
            primalGradStep_contraction hβ hα hf hdf hL lami _ pStar
        _ ≤ ρ * (ρ ^ k * |p0 - pStar|) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * |p0 - pStar| := by rw [pow_succ']; ring
  refine ⟨hmain N, ?_⟩
  intro hN hρ1
  have hpow : ρ ^ N ≤ ρ ^ (N - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    simp only [Nat.add_sub_cancel, pow_succ]
    nlinarith [pow_nonneg hρ0 k]
  exact le_trans (hmain N) (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))

/-- Vector-level linear convergence in Euclidean norm across `n` decoupled IBR primal subproblems.
-/
theorem primalGradIter_vec_linear_convergence {n : ℕ} {μ L α ρ : ℝ}
    {β lam : Fin n → ℝ} {f f' : Fin n → ℝ → ℝ}
    (hμ : 0 < μ) (hβ : ∀ i : Fin n, 0 < β i) (hα : 0 ≤ α)
    (hf : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    (hdf : ∀ i : Fin n, ∀ x : ℝ, HasDerivAt (f i) (f' i x) x)
    (hL : ∀ i : Fin n, ∀ x y : ℝ, |f' i x - f' i y| ≤ L * |x - y|)
    (hρ : ∀ i : Fin n, max |1 - α * ((β i / 2) * μ)| |1 - α * ((β i / 2) * L)| ≤ ρ)
    (hρ0 : 0 ≤ ρ)
    {pStar : EuclideanSpace ℝ (Fin n)}
    (hmin : ∀ i : Fin n, IsMinOn (ibrLocalObj (β i) (f i) (lam i)) Set.univ (pStar.ofLp i))
    (N : ℕ) (p0 : EuclideanSpace ℝ (Fin n)) :
    let pN : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ primalGradIter α (β i) (lam i) (f' i) N (p0.ofLp i)
    ‖pN - pStar‖ ≤ ρ ^ N * ‖p0 - pStar‖ ∧
      (1 ≤ N → ρ ≤ 1 → ‖pN - pStar‖ ≤ ρ ^ (N - 1) * ‖p0 - pStar‖) := by
  dsimp only
  set pN : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ primalGradIter α (β i) (lam i) (f' i) N (p0.ofLp i)
  have hcoord : ∀ i : Fin n, |pN.ofLp i - pStar.ofLp i| ≤ ρ ^ N * |p0.ofLp i - pStar.ofLp i| := by
    intro i
    have hi := (primalGradIter_linear_convergence hμ (hβ i) hα (hf i) (hdf i) (hL i) (hmin i)
      N (p0.ofLp i)).1
    have hρi0 : 0 ≤ max |1 - α * ((β i / 2) * μ)| |1 - α * ((β i / 2) * L)| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    have hpow := pow_le_pow_left₀ hρi0 (hρ i) N
    exact le_trans hi (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
  have hsq : ‖pN - pStar‖ ^ 2 ≤ (ρ ^ N * ‖p0 - pStar‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    simpa [mul_pow, sq_abs] using h2
  have hmain : ‖pN - pStar‖ ≤ ρ ^ N * ‖p0 - pStar‖ := by
    have hnonneg : 0 ≤ ρ ^ N * ‖p0 - pStar‖ := mul_nonneg (pow_nonneg hρ0 N) (norm_nonneg _)
    nlinarith [norm_nonneg (pN - pStar)]
  refine ⟨hmain, ?_⟩
  intro hN hρ1
  have hpow : ρ ^ N ≤ ρ ^ (N - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    simp only [Nat.add_sub_cancel, pow_succ]
    nlinarith [pow_nonneg hρ0 k]
  exact le_trans hmain (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

/-- Exact minimization of the 1D contraction factor `α ↦ max |1 - α m| |1 - α M|`: the unique
optimal step size `α* = 2 / (m + M)` achieves `(M - m) / (M + m)`. -/
theorem optimal_stepSize_minimizes_contraction {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    max |1 - (2 / (m + M)) * m| |1 - (2 / (m + M)) * M| = (M - m) / (M + m) ∧
      ∀ α : ℝ, (M - m) / (M + m) ≤ max |1 - α * m| |1 - α * M| := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hsum : 0 < m + M := by linarith
  have h1 : 1 - (2 / (m + M)) * m = (M - m) / (M + m) := by field_simp [hsum.ne']; ring
  have h2 : 1 - (2 / (m + M)) * M = -((M - m) / (M + m)) := by field_simp [hsum.ne']; ring
  have hratio : 0 ≤ (M - m) / (M + m) := div_nonneg (by linarith) (by linarith)
  constructor
  · rw [h1, h2, abs_neg, abs_of_nonneg hratio, max_self]
  · intro α
    set r := max |1 - α * m| |1 - α * M|
    have hr1 : 1 - α * m ≤ r := (le_abs_self _).trans (le_max_left _ _)
    have hr2 : α * M - 1 ≤ r := by
      have : -(1 - α * M) ≤ r := (neg_le_abs _).trans (le_max_right _ _)
      linarith
    rw [div_le_iff₀ (by linarith : 0 < M + m)]
    nlinarith

/-- Optimal step size for the `(β / 2) f` primal objective is `α* = 4 / (β (L + μ))`, yielding
contraction factor `(L - μ) / (L + μ)` and condition number `κ = L / μ` independent of `β > 0`. -/
theorem optimal_stepSize_half_beta {μ L β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 0 < β) :
    max |1 - (4 / (β * (L + μ))) * ((β / 2) * μ)| |1 - (4 / (β * (L + μ))) * ((β / 2) * L)| =
      (L - μ) / (L + μ) ∧
    (L - μ) / (L + μ) = (L / μ - 1) / (L / μ + 1) ∧
    ∀ α : ℝ, (L - μ) / (L + μ) ≤ max |1 - α * ((β / 2) * μ)| |1 - α * ((β / 2) * L)| := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hopt := optimal_stepSize_minimizes_contraction
    (m := (β / 2) * μ) (M := (β / 2) * L) (by positivity) (by nlinarith)
  have hα : 2 / ((β / 2) * μ + (β / 2) * L) = 4 / (β * (L + μ)) := by
    field_simp [hβ.ne', (by linarith : L + μ ≠ 0)]
    ring
  have hρ : ((β / 2) * L - (β / 2) * μ) / ((β / 2) * L + (β / 2) * μ) = (L - μ) / (L + μ) := by
    field_simp [hβ.ne', (by linarith : L + μ ≠ 0)]
  have hκ : (L - μ) / (L + μ) = (L / μ - 1) / (L / μ + 1) := by
    field_simp [hμ.ne', (by linarith : L + μ ≠ 0)]
  rw [hα, hρ] at hopt
  exact ⟨hopt.1, hκ, hopt.2⟩

/-- Optimal step size for the unhalved `β f` scaling (`m = β μ, M = β L`) is
`α* = 2 / (β (L + μ))`, likewise giving contraction factor `(L - μ) / (L + μ)` independent of
`β > 0`. -/
theorem optimal_stepSize_full_beta {μ L β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 0 < β) :
    max |1 - (2 / (β * (L + μ))) * (β * μ)| |1 - (2 / (β * (L + μ))) * (β * L)| =
      (L - μ) / (L + μ) ∧
    ∀ α : ℝ, (L - μ) / (L + μ) ≤ max |1 - α * (β * μ)| |1 - α * (β * L)| := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hopt := optimal_stepSize_minimizes_contraction
    (m := β * μ) (M := β * L) (by positivity) (by nlinarith)
  have hα : 2 / (β * μ + β * L) = 2 / (β * (L + μ)) := by congr 1; ring
  have hρ : (β * L - β * μ) / (β * L + β * μ) = (L - μ) / (L + μ) := by
    field_simp [hβ.ne', (by linarith : L + μ ≠ 0)]
  rw [hα, hρ] at hopt
  exact hopt

/-- Iteration complexity `O(κ log(d₀ / ε))` for the optimal contraction factor
`ρ = (L - μ) / (L + μ)` with condition number `κ = L / μ`. -/
theorem primalGradIter_complexity {μ L d0 ε : ℝ} {N : ℕ}
    (hμ : 0 < μ) (hμL : μ < L) (hd0 : 0 < d0) (hε : 0 < ε)
    (hN : ((L / μ + 1) / 2) * Real.log (d0 / ε) ≤ (N : ℝ)) :
    ((L - μ) / (L + μ)) ^ N * d0 ≤ ε := by
  have hL : 0 < L := lt_trans hμ hμL
  have hsum : 0 < L + μ := by linarith
  have hκ1 : 0 < L / μ + 1 := by positivity
  have hρ_nonneg : 0 ≤ (L - μ) / (L + μ) := div_nonneg (by linarith) hsum.le
  have hρ_eq : (L - μ) / (L + μ) = -(2 / (L / μ + 1)) + 1 := by
    field_simp [hμ.ne', hsum.ne']; ring
  have hρ_exp : (L - μ) / (L + μ) ≤ Real.exp (-(2 / (L / μ + 1))) := by
    rw [hρ_eq]; exact Real.add_one_le_exp (-(2 / (L / μ + 1)))
  have hpow : ((L - μ) / (L + μ)) ^ N ≤ Real.exp (-((N : ℝ) * (2 / (L / μ + 1)))) := by
    calc ((L - μ) / (L + μ)) ^ N
        ≤ (Real.exp (-(2 / (L / μ + 1)))) ^ N := pow_le_pow_left₀ hρ_nonneg hρ_exp N
      _ = Real.exp ((N : ℝ) * (-(2 / (L / μ + 1)))) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (-((N : ℝ) * (2 / (L / μ + 1)))) := by ring_nf
  have hlog : Real.log (d0 / ε) ≤ (N : ℝ) * (2 / (L / μ + 1)) := by
    have hmul := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 2 / (L / μ + 1))
    have hcancel : (L / μ + 1) / 2 * Real.log (d0 / ε) * (2 / (L / μ + 1)) =
        Real.log (d0 / ε) := by field_simp [hκ1.ne']
    linarith
  have hexp_le : Real.exp (-((N : ℝ) * (2 / (L / μ + 1)))) ≤ ε / d0 := by
    have hneg : -((N : ℝ) * (2 / (L / μ + 1))) ≤ Real.log (ε / d0) := by
      rw [Real.log_div hε.ne' hd0.ne']
      rw [Real.log_div hd0.ne' hε.ne'] at hlog
      linarith
    calc Real.exp (-((N : ℝ) * (2 / (L / μ + 1))))
        ≤ Real.exp (Real.log (ε / d0)) := Real.exp_le_exp.mpr hneg
      _ = ε / d0 := Real.exp_log (div_pos hε hd0)
  have hmul := mul_le_mul_of_nonneg_right (le_trans hpow hexp_le) hd0.le
  rwa [div_mul_cancel₀ ε hd0.ne'] at hmul

/-- Concrete counterexample showing that the step size `α = 2 / (L + μ β)` fails to contract for
valid `1`-strongly convex, `3`-smooth `f(p) = (3 / 2) p²` with `β = 10`: both `|1 - α L β| =
47 / 13 > 1` and `|1 - α (β / 2) L| = 17 / 13 > 1`, so primal gradient descent diverges
geometrically. -/
theorem chapter6_stepSize_counterexample :
    let μ : ℝ := 1
    let L : ℝ := 3
    let β : ℝ := 10
    let α : ℝ := 2 / (L + μ * β)
    let f : ℝ → ℝ := fun p ↦ (3 / 2) * p ^ 2
    let f' : ℝ → ℝ := fun p ↦ 3 * p
    StrongConvexOn Set.univ μ f ∧
      (∀ x : ℝ, HasDerivAt f (f' x) x) ∧
      (∀ x y : ℝ, |f' x - f' y| ≤ L * |x - y|) ∧
      |1 - α * L * β| = 47 / 13 ∧ 1 < |1 - α * L * β| ∧
      |1 - α * ((β / 2) * L)| = 17 / 13 ∧ 1 < |1 - α * ((β / 2) * L)| ∧
      (∀ (N : ℕ) (p0 : ℝ),
        |primalGradIter α β 0 f' N p0| = (17 / 13 : ℝ) ^ N * |p0|) ∧
      Tendsto (fun N : ℕ ↦ |primalGradIter α β 0 f' N 1|) atTop atTop := by
  dsimp only
  have hsc : StrongConvexOn Set.univ (1 : ℝ) (fun p : ℝ ↦ (3 / 2) * p ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have hsq : ConvexOn ℝ Set.univ (fun p : ℝ ↦ p ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        linear_combination -(a * x ^ 2 + b * y ^ 2) * hab
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    convert hsq using 1
    ext p
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hdf : ∀ x : ℝ, HasDerivAt (fun p : ℝ ↦ (3 / 2) * p ^ 2) (3 * x) x := fun x ↦ by
    have h := (hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ)
    convert h using 1
    ring
  have hlip : ∀ x y : ℝ, |3 * x - 3 * y| ≤ 3 * |x - y| := fun x y ↦ by
    rw [show 3 * x - 3 * y = 3 * (x - y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hstep : ∀ p : ℝ,
      primalGradStep (2 / (3 + 1 * 10)) 10 0 (fun x ↦ 3 * x) p = (-17 / 13) * p := fun p ↦ by
    rw [primalGradStep_def]; ring
  have hiter : ∀ (N : ℕ) (p0 : ℝ),
      primalGradIter (2 / (3 + 1 * 10)) 10 0 (fun x ↦ 3 * x) N p0 = (-17 / 13) ^ N * p0 := by
    intro N p0
    induction N with
    | zero => simp
    | succ N ih => rw [primalGradIter_succ, hstep, ih, pow_succ']; ring
  have habs_iter : ∀ (N : ℕ) (p0 : ℝ),
      |primalGradIter (2 / (3 + 1 * 10)) 10 0 (fun x ↦ 3 * x) N p0| =
        (17 / 13 : ℝ) ^ N * |p0| := fun N p0 ↦ by
    rw [hiter, abs_mul, abs_pow, show |(-17 / 13 : ℝ)| = 17 / 13 by norm_num]
  have htend : Tendsto (fun N : ℕ ↦
      |primalGradIter (2 / (3 + 1 * 10)) 10 0 (fun x ↦ 3 * x) N 1|) atTop atTop := by
    have hrew : (fun N : ℕ ↦ |primalGradIter (2 / (3 + 1 * 10)) 10 0 (fun x ↦ 3 * x) N 1|) =
        fun N : ℕ ↦ (17 / 13 : ℝ) ^ N := by
      ext N; rw [habs_iter, abs_one, mul_one]
    rw [hrew]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨hsc, hdf, hlip, by norm_num, by norm_num, by norm_num, by norm_num, habs_iter, htend⟩

/-! ### Part 3: Quadratic Closed-Form Current Reference, Dual Consensus & 3-IBR Witness -/

/-- For quadratic cost `fᵢ(p) = p²` and `βᵢ > 0`, the unique global minimizer of
`(βᵢ / 2) p² + λᵢ p` is `-λᵢ / βᵢ`. -/
theorem quad_primal_min_eq {βi : ℝ} (hβ : 0 < βi) (lami pStar : ℝ) :
    IsMinOn (ibrLocalObj βi (fun p ↦ p ^ 2) lami) Set.univ pStar ↔ pStar = -lami / βi := by
  have hsq : ∀ p : ℝ,
      ibrLocalObj βi (fun x ↦ x ^ 2) lami p =
        (βi / 2) * (p + lami / βi) ^ 2 - lami ^ 2 / (2 * βi) := fun p ↦ by
    rw [ibrLocalObj_def]; field_simp [hβ.ne']; ring
  constructor
  · intro hmin
    have hle : ibrLocalObj βi (fun x ↦ x ^ 2) lami pStar ≤
        ibrLocalObj βi (fun x ↦ x ^ 2) lami (-lami / βi) :=
      hmin (Set.mem_univ (-lami / βi))
    rw [hsq pStar, hsq (-lami / βi)] at hle
    have h0 : -lami / βi + lami / βi = 0 := by ring
    rw [h0, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hle
    have hsq0 : (pStar + lami / βi) ^ 2 ≤ 0 := by nlinarith
    have hsum0 : pStar + lami / βi = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    linarith
  · rintro rfl p _
    change ibrLocalObj βi (fun x ↦ x ^ 2) lami (-lami / βi) ≤
      ibrLocalObj βi (fun x ↦ x ^ 2) lami p
    rw [hsq (-lami / βi), hsq p]
    have h0 : -lami / βi + lami / βi = 0 := by ring
    rw [h0, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    have hpos : 0 ≤ (βi / 2) * (p + lami / βi) ^ 2 := by positivity
    linarith

/-- Closed-form optimal quadratic resource allocation: with `S = ∑ⱼ βⱼ⁻¹`, `λ* = -pA / S` and
`pᵢ* = (βᵢ⁻¹ / S) pA` uniquely minimize `∑ᵢ (βᵢ / 2) pᵢ²` subject to `∑ᵢ pᵢ = pA`, and healthier
inverters (smaller `βᵢ`) receive a larger power share (`|pⱼ*| ≤ |pᵢ*|`). -/
theorem quad_resource_allocation_closed_form {n : ℕ} (hn : 0 < n) {β : Fin n → ℝ}
    (hβ : ∀ i : Fin n, 0 < β i) (pA : ℝ) :
    let S : ℝ := ∑ j : Fin n, (β j)⁻¹
    let lamStar : ℝ := -pA / S
    let pStar : Fin n → ℝ := fun i ↦ (β i)⁻¹ / S * pA
    0 < S ∧
      (∑ i : Fin n, pStar i = pA) ∧
      (∀ i : Fin n, pStar i = -lamStar / β i) ∧
      (∀ p : Fin n → ℝ, ∑ i : Fin n, p i = pA →
        ibrResourceObjective β (fun _ x ↦ x ^ 2) pStar ≤
          ibrResourceObjective β (fun _ x ↦ x ^ 2) p) ∧
      (∀ p : Fin n → ℝ, ∑ i : Fin n, p i = pA →
        ibrResourceObjective β (fun _ x ↦ x ^ 2) p =
          ibrResourceObjective β (fun _ x ↦ x ^ 2) pStar → p = pStar) ∧
      (∀ i j : Fin n, β i ≤ β j → |pStar j| ≤ |pStar i|) := by
  dsimp only
  set S : ℝ := ∑ j : Fin n, (β j)⁻¹
  set lamStar : ℝ := -pA / S
  set pStar : Fin n → ℝ := fun i ↦ (β i)⁻¹ / S * pA
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hβ i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hbal : ∑ i : Fin n, pStar i = pA := by
    simp only [pStar, ← Finset.sum_mul, ← Finset.sum_div]
    rw [div_self hS.ne', one_mul]
  have hrel : ∀ i : Fin n, pStar i = -lamStar / β i := fun i ↦ by
    simp only [pStar, lamStar]; field_simp [(hβ i).ne', hS.ne']
  have hdiff : ∀ p : Fin n → ℝ, ∑ i : Fin n, p i = pA →
      ibrResourceObjective β (fun _ x ↦ x ^ 2) p -
        ibrResourceObjective β (fun _ x ↦ x ^ 2) pStar =
        ∑ i : Fin n, (β i / 2) * (p i - pStar i) ^ 2 := by
    intro p hp
    simp only [ibrResourceObjective_def, ← Finset.sum_sub_distrib]
    have hcross : ∑ i : Fin n, β i * pStar i * (p i - pStar i) = 0 := by
      have hterm : ∀ i : Fin n, β i * pStar i * (p i - pStar i) =
          (-lamStar) * (p i - pStar i) := fun i ↦ by
        rw [hrel i]; field_simp [(hβ i).ne']
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp, hbal, sub_self, mul_zero]
    have hrew : ∑ i : Fin n, ((β i / 2) * p i ^ 2 - (β i / 2) * pStar i ^ 2) -
        ∑ i : Fin n, (β i / 2) * (p i - pStar i) ^ 2 =
        ∑ i : Fin n, β i * pStar i * (p i - pStar i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hopt : ∀ p : Fin n → ℝ, ∑ i : Fin n, p i = pA →
      ibrResourceObjective β (fun _ x ↦ x ^ 2) pStar ≤
        ibrResourceObjective β (fun _ x ↦ x ^ 2) p := fun p hp ↦ by
    have hd := hdiff p hp
    have hnonneg : 0 ≤ ∑ i : Fin n, (β i / 2) * (p i - pStar i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by have := hβ i; positivity
    linarith
  have huniq : ∀ p : Fin n → ℝ, ∑ i : Fin n, p i = pA →
      ibrResourceObjective β (fun _ x ↦ x ^ 2) p =
        ibrResourceObjective β (fun _ x ↦ x ^ 2) pStar → p = pStar := fun p hp heq ↦ by
    have hsum0 : ∑ i : Fin n, (β i / 2) * (p i - pStar i) ^ 2 = 0 := by linarith [hdiff p hp]
    ext i
    have hi0 : (β i / 2) * (p i - pStar i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by have := hβ j; positivity).mp
        hsum0 i (Finset.mem_univ i)
    have hsq0 : (p i - pStar i) ^ 2 = 0 := (mul_eq_zero.mp hi0).resolve_left (by linarith [hβ i])
    linarith [sq_eq_zero_iff.mp hsq0]
  have hmono : ∀ i j : Fin n, β i ≤ β j → |pStar j| ≤ |pStar i| := fun i j hij ↦ by
    have hinv : (β j)⁻¹ ≤ (β i)⁻¹ := inv_anti₀ (hβ i) hij
    have hpos_i : 0 ≤ (β i)⁻¹ / S := div_nonneg (inv_nonneg.mpr (hβ i).le) hS.le
    have hpos_j : 0 ≤ (β j)⁻¹ / S := div_nonneg (inv_nonneg.mpr (hβ j).le) hS.le
    simp only [pStar, abs_mul, abs_of_nonneg hpos_i, abs_of_nonneg hpos_j]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hinv hS.le) (abs_nonneg pA)
  exact ⟨hS, hbal, hrel, hopt, huniq, hmono⟩

/-- Substituting the quadratic primal minimizers `p = -λ / β, q = -ν / β` into `refCurrent`
factors out `-(1 / β)`. -/
theorem refCurrent_quad_eq (v : EuclideanSpace ℝ (Fin 2)) (β lam nu : ℝ) :
    refCurrent v (-lam / β) (-nu / β) = -(1 / β) • refCurrent v lam nu := by
  rw [refCurrent_def, refCurrent_def, smul_sub, smul_smul, smul_smul]
  congr 1 <;> (congr 1; ring)

/-- Substituting `p = -λ / β, q = -ν / β` into `paperRefCurrent` factors out `-(1 / β)`. -/
theorem paperRefCurrent_quad_eq (v : EuclideanSpace ℝ (Fin 2)) (β lam nu : ℝ) :
    paperRefCurrent v (-lam / β) (-nu / β) = -(1 / β) • paperRefCurrent v lam nu := by
  rw [paperRefCurrent_def, paperRefCurrent_def, smul_add, smul_smul, smul_smul]
  congr 1 <;> (congr 1; ring)

private lemma norm_refCurrent_eq {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (p q : ℝ) :
    ‖refCurrent v p q‖ = Real.sqrt (p ^ 2 + q ^ 2) / ‖v‖ := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : ‖refCurrent v p q‖ ^ 2 = (p ^ 2 + q ^ 2) / ‖v‖ ^ 2 := by
    rw [refCurrent_def, norm_sub_sq_real, norm_smul, norm_smul, norm_skewJVec,
      inner_smul_left, inner_smul_right, inner_skewJVec_self]
    simp only [Real.norm_eq_abs, mul_zero, mul_pow, sq_abs]
    field_simp [hnv.ne']
    ring
  have hrhs : 0 ≤ Real.sqrt (p ^ 2 + q ^ 2) / ‖v‖ := div_nonneg (Real.sqrt_nonneg _) hnv.le
  have hsq_rhs : (Real.sqrt (p ^ 2 + q ^ 2) / ‖v‖) ^ 2 = (p ^ 2 + q ^ 2) / ‖v‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (refCurrent v p q)]

/-- Magnitude of the quadratic closed-form reference current:
`‖i_ref‖ = √(λ² + ν²) / (β ‖v‖)` for `β > 0` and `v ≠ 0`. -/
theorem norm_refCurrent_quad_eq {v : EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    (hv : v ≠ 0) (hβ : 0 < β) (lam nu : ℝ) :
    ‖refCurrent v (-lam / β) (-nu / β)‖ = Real.sqrt (lam ^ 2 + nu ^ 2) / (β * ‖v‖) := by
  rw [refCurrent_quad_eq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (one_div_pos.mpr hβ), norm_refCurrent_eq hv lam nu]
  ring

/-- The reference current magnitude `β ↦ ‖refCurrent v (-λ / β) (-ν / β)‖` is strictly
decreasing on `(0, ∞)` whenever `v ≠ 0` and `(λ, ν) ≠ (0, 0)`. -/
theorem norm_refCurrent_strictAnti_beta {v : EuclideanSpace ℝ (Fin 2)} {lam nu : ℝ}
    (hv : v ≠ 0) (hln : lam ≠ 0 ∨ nu ≠ 0) :
    StrictAntiOn (fun β : ℝ ↦ ‖refCurrent v (-lam / β) (-nu / β)‖) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hβ₁' : 0 < β₁ := hβ₁
  have hβ₂' : 0 < β₂ := hβ₂
  dsimp only
  rw [norm_refCurrent_quad_eq hv hβ₁' lam nu, norm_refCurrent_quad_eq hv hβ₂' lam nu]
  have hnum_pos : 0 < Real.sqrt (lam ^ 2 + nu ^ 2) := by
    apply Real.sqrt_pos.mpr
    rcases hln with hl | hn
    · linarith [sq_pos_of_ne_zero hl, sq_nonneg nu]
    · linarith [sq_pos_of_ne_zero hn, sq_nonneg lam]
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact div_lt_div_of_pos_left hnum_pos (mul_pos hβ₁' hnv) (mul_lt_mul_of_pos_right hlt hnv)

/-- Consensus dual ascent update `λ⁺ = W λ + α (p - pA_vec)`. -/
def dualConsensusStep {V : Type*} [Fintype V] (W : Matrix V V ℝ) (α : ℝ)
    (pA_vec p lam : V → ℝ) : V → ℝ :=
  W *ᵥ lam + α • (p - pA_vec)

theorem dualConsensusStep_def {V : Type*} [Fintype V] (W : Matrix V V ℝ) (α : ℝ)
    (pA_vec p lam : V → ℝ) :
    dualConsensusStep W α pA_vec p lam = W *ᵥ lam + α • (p - pA_vec) := by rfl

/-- For any column-stochastic weight matrix `W`, summing the dual consensus update yields the
exact aggregate balance increment `∑ᵢ λᵢ⁺ = ∑ᵢ λᵢ + α (∑ᵢ pᵢ - ∑ᵢ p_{A,i})`. -/
theorem dualConsensusStep_sum {V : Type*} [Fintype V] {W : Matrix V V ℝ}
    (hcol : ∀ j : V, ∑ i : V, W i j = 1) (α : ℝ) (pA_vec p lam : V → ℝ) :
    ∑ i : V, dualConsensusStep W α pA_vec p lam i =
      (∑ i : V, lam i) + α * (∑ i : V, p i - ∑ i : V, pA_vec i) := by
  simp only [dualConsensusStep_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hW : ∑ i : V, (W *ᵥ lam) i = ∑ j : V, lam j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hcol j, one_mul]
  rw [hW]

/-- Every fixed point of the dual consensus update with `α ≠ 0` and column-stochastic `W`
enforces exact aggregate power balance `∑ᵢ pᵢ = ∑ᵢ p_{A,i}`. -/
theorem dualConsensusStep_fixedPoint_balance {V : Type*} [Fintype V] {W : Matrix V V ℝ}
    (hcol : ∀ j : V, ∑ i : V, W i j = 1) {α : ℝ} (hα : α ≠ 0) {pA_vec p lam : V → ℝ}
    (hfix : dualConsensusStep W α pA_vec p lam = lam) :
    ∑ i : V, p i = ∑ i : V, pA_vec i := by
  have hsum : ∑ i : V, dualConsensusStep W α pA_vec p lam i = ∑ i : V, lam i := by rw [hfix]
  rw [dualConsensusStep_sum hcol] at hsum
  have hmul : α * (∑ i : V, p i - ∑ i : V, pA_vec i) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα)

/-- On a connected finite simple graph, the kernel of the real Laplacian matrix consists
precisely of the constant vectors. -/
theorem lapMatrix_mulVec_eq_zero_iff_const_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (lam : V → ℝ) :
    G.lapMatrix ℝ *ᵥ lam = 0 ↔ ∀ i j : V, lam i = lam j := by
  rw [G.lapMatrix_mulVec_eq_zero_iff_forall_adj]
  exact ⟨fun hadj i j ↦ eq_const_of_connected_adj_eq hG hadj i j, fun hc i j _ ↦ hc i j⟩

/-- On a connected finite simple graph with `τ ≠ 0`, the fixed points of the Laplacian weight
matrix `W = I - τ⁻¹ L` are precisely the constant (consensus) vectors. -/
theorem laplacianWeightMatrix_fixedPoint_iff_const {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {τ : ℝ} (hτ : τ ≠ 0)
    (lam : V → ℝ) :
    laplacianWeightMatrix G τ *ᵥ lam = lam ↔ ∀ i j : V, lam i = lam j := by
  rw [← lapMatrix_mulVec_eq_zero_iff_const_of_connected hG, laplacianWeightMatrix_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  constructor
  · intro h
    have h0 : τ⁻¹ • (G.lapMatrix ℝ *ᵥ lam) = 0 := by
      ext i
      have hi := congr_fun h i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hτ)
  · intro h
    rw [h, smul_zero, sub_zero]

/-! ### Concrete 3-IBR Path-Graph Network Witness -/

/-- Three-inverter path graph `0 — 1 — 2`. -/
def ibrPathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0] at h1⟩

@[simp]
theorem ibrPathGraph3_adj (i j : Fin 3) :
    ibrPathGraph3.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by rfl

/-- Decidability of adjacency on `ibrPathGraph3`. -/
instance instDecidableRelIbrPathGraph3Adj : DecidableRel ibrPathGraph3.Adj := fun i j ↦
  decidable_of_iff
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    (ibrPathGraph3_adj i j).symm

/-- The 3-IBR path graph `0 — 1 — 2` is connected. -/
theorem ibrPathGraph3_connected : ibrPathGraph3.Connected := by
  refine ⟨fun i j ↦ ?_⟩
  have h01 : ibrPathGraph3.Adj 0 1 := by simp
  have h10 : ibrPathGraph3.Adj 1 0 := by simp
  have h12 : ibrPathGraph3.Adj 1 2 := by simp
  have h21 : ibrPathGraph3.Adj 2 1 := by simp
  fin_cases i <;> fin_cases j
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons h01 SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil)⟩
  · exact ⟨SimpleGraph.Walk.cons h10 SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons h21 (SimpleGraph.Walk.cons h10 SimpleGraph.Walk.nil)⟩
  · exact ⟨SimpleGraph.Walk.cons h21 SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.nil⟩

private lemma ibrPathGraph3_degree_zero : ibrPathGraph3.degree 0 = 1 := by decide
private lemma ibrPathGraph3_degree_one : ibrPathGraph3.degree 1 = 2 := by decide
private lemma ibrPathGraph3_degree_two : ibrPathGraph3.degree 2 = 1 := by decide

/-- Exact Laplacian weight matrix `W = I - (1 / 3) L` for the 3-IBR path graph, together with
symmetry and double stochasticity. -/
theorem ibrPathGraph3_laplacianWeightMatrix :
    laplacianWeightMatrix ibrPathGraph3 3 =
      ![![(2 / 3 : ℝ), 1 / 3, 0], ![1 / 3, 1 / 3, 1 / 3], ![0, 1 / 3, 2 / 3]] ∧
      (laplacianWeightMatrix ibrPathGraph3 3).IsSymm ∧
      (∀ i : Fin 3, ∑ j : Fin 3, laplacianWeightMatrix ibrPathGraph3 3 i j = 1) ∧
      (∀ j : Fin 3, ∑ i : Fin 3, laplacianWeightMatrix ibrPathGraph3 3 i j = 1) ∧
      (∀ i j : Fin 3, 0 ≤ laplacianWeightMatrix ibrPathGraph3 3 i j) := by
  have hdeg : ∀ v : Fin 3, (ibrPathGraph3.degree v : ℝ) ≤ 3 := fun v ↦ by
    fin_cases v <;>
      simp [ibrPathGraph3_degree_zero, ibrPathGraph3_degree_one, ibrPathGraph3_degree_two]
    norm_num
  have hmat : laplacianWeightMatrix ibrPathGraph3 3 =
      ![![(2 / 3 : ℝ), 1 / 3, 0], ![1 / 3, 1 / 3, 1 / 3], ![0, 1 / 3, 2 / 3]] := by
    ext i j
    rw [laplacianWeightMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    fin_cases i <;> fin_cases j <;>
      simp [ibrPathGraph3_degree_zero, ibrPathGraph3_degree_one, ibrPathGraph3_degree_two] <;>
      norm_num
  exact ⟨hmat,
    laplacianWeightMatrix_isSymm ibrPathGraph3 3,
    laplacianWeightMatrix_row_sum ibrPathGraph3 3,
    laplacianWeightMatrix_col_sum ibrPathGraph3 3,
    laplacianWeightMatrix_nonneg ibrPathGraph3 (by norm_num) hdeg⟩

/-- Concrete 3-IBR fault reallocation witness: when Inverter-3 suffers a fault
(`β = ![1, 1, 10000]`), the healthy inverters share `10000 / 20001` of `pA` each while
Inverter-3 takes `1 / 20001` of `pA`. -/
theorem ibrFault3_reallocation (pA : ℝ) :
    let β : Fin 3 → ℝ := ![1, 1, 10000]
    let pStar : Fin 3 → ℝ := fun i ↦ (β i)⁻¹ / (∑ j : Fin 3, (β j)⁻¹) * pA
    pStar 0 = 10000 / 20001 * pA ∧
      pStar 1 = 10000 / 20001 * pA ∧
      pStar 2 = 1 / 20001 * pA ∧
      ∑ i : Fin 3, pStar i = pA ∧
      (∀ p : Fin 3 → ℝ, ∑ i : Fin 3, p i = pA →
        ibrResourceObjective β (fun _ x ↦ x ^ 2) pStar ≤
          ibrResourceObjective β (fun _ x ↦ x ^ 2) p) := by
  dsimp only
  set β : Fin 3 → ℝ := ![1, 1, 10000]
  have hβ : ∀ i : Fin 3, 0 < β i := fun i ↦ by fin_cases i <;> norm_num [β]
  have hcf := quad_resource_allocation_closed_form (by norm_num : 0 < 3) hβ pA
  have hS : ∑ j : Fin 3, (β j)⁻¹ = 20001 / 10000 := by
    simp only [Fin.sum_univ_three, β, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  refine ⟨?_, ?_, ?_, hcf.2.1, hcf.2.2.2.1⟩
  · simp [hS, β]
  · simp [hS, β]
  · have hβ2 : β 2 = 10000 := rfl
    rw [hS, hβ2]
    ring

end Papers.arxiv_2503_09028
