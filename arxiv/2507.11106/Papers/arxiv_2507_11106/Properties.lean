module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Inmaculada Espejo, Raúl
   Páez, Antonio M. Rodríguez-Chía, "A Mathematical Optimization Approach to Multisphere
   Support Vector Data Description", arXiv:2507.11106, https://arxiv.org/abs/2507.11106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11106.Primal

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Structural Properties of Primal MSVDD: Symmetry, Cluster Allocation, and Radii

Formalization of Propositions 3.1, 3.2, and 3.3 of Blanco, Espejo, Páez, and Rodríguez-Chía
(`arXiv:2507.11106`, Section 3, `\label{sec:msvdd}`):

1. **Permutation symmetry (Proposition 3.1)**: permuting the sphere index set `κ` by any
   `σ : Equiv.Perm κ` preserves primal feasibility, the objective value `msvddPrimalObj`, and
   optimality (`permute_isMSVDDPrimalFeasible`, `msvddPrimalObj_permute`,
   `permute_isMSVDDPrimalOptimal`), yielding symmetry-breaking solutions with $R_0 \le \dots \le
   R_{p-1}$ (`exists_isMSVDDPrimalOptimal_symmetryBreaking`).
2. **Non-empty cluster allocation (Proposition 3.2, `\label{prop:allocation}`)**:
   - Any empty cluster $\sum_{i \in N} \bar{z}_{i j_0} = 0$ at optimality has zero squared radius
     $\bar{R}_{j_0} = 0$ (`radius_eq_zero_of_sum_z_eq_zero_of_isMSVDDPrimalOptimal`).
   - Whenever $C > 0$ and at least one observation has positive outlier slack $\bar{\xi}_{i_0} > 0$,
     every optimal solution allocates at least one observation to every sphere:
     $\sum_{i \in N} \bar{z}_{ij} \ge 1$ (`one_le_sum_z_of_isMSVDDPrimalOptimal_of_exists_xi_pos`).
   - In general (including zero-slack configurations where $\bar{\xi}_i = 0$ for all $i \in N$),
     whenever $C \ge 0$ and $|\kappa| \le |\iota|$, there exists an optimal solution satisfying
     $\sum_{i \in N} \hat{z}_{ij} \ge 1$ for all $j \in \kappa$
     (`exists_isMSVDDPrimalOptimal_one_le_sum_z`).
3. **Non-negativity of radii in the $R$-unconstrained relaxation (Proposition 3.3,
   `\label{propo:C}`)**:
   - When $C > 0$ and $\sum_{i \in N} \bar{z}_{ij} > 1/C$ (with valid big-$M$ bounds), every
     optimal solution of the radius-unconstrained relaxation satisfies $\bar{R}_j \ge 0$
     (`radius_nonneg_of_isMSVDDRelaxedOptimal_of_gt`).
   - At the threshold $\sum_{i \in N} \bar{z}_{ij} = 1/C$, there exists an optimal solution with
     $\hat{R}_j = 0$ (`exists_isMSVDDRelaxedOptimal_radius_eq_zero`).

## Main declarations

- `Papers.«arxiv-2507.11106».permute_isMSVDDPrimalFeasible`,
  `Papers.«arxiv-2507.11106».msvddPrimalObj_permute`,
  `Papers.«arxiv-2507.11106».permute_isMSVDDPrimalOptimal`,
  `Papers.«arxiv-2507.11106».exists_isMSVDDPrimalOptimal_symmetryBreaking`.
- `Papers.«arxiv-2507.11106».exists_mem_convexHull_norm_sub_le`,
  `Papers.«arxiv-2507.11106».exists_isMSVDDPrimalFeasible_of_isMSVDDBilinearFeasible`,
  `Papers.«arxiv-2507.11106».isMSVDDBilinearOptimal_of_isMSVDDPrimalOptimal_msvddBigM`,
  `Papers.«arxiv-2507.11106».exists_isMSVDDPrimalOptimal_of_isMSVDDBilinearOptimal`,
  `Papers.«arxiv-2507.11106».isMSVDDPrimalOptimal_iff_isMSVDDBilinearOptimal_of_bigM`,
  `Papers.«arxiv-2507.11106».radius_eq_zero_of_sum_z_eq_zero_of_isMSVDDPrimalOptimal`,
  `Papers.«arxiv-2507.11106».one_le_sum_z_of_isMSVDDPrimalOptimal_of_exists_xi_pos`,
  `Papers.«arxiv-2507.11106».exists_isMSVDDPrimalOptimal_one_le_sum_z`.
- `Papers.«arxiv-2507.11106».IsMSVDDRelaxedFeasible`,
  `Papers.«arxiv-2507.11106».IsMSVDDRelaxedOptimal`,
  `Papers.«arxiv-2507.11106».radius_nonneg_of_isMSVDDRelaxedOptimal_of_gt`,
  `Papers.«arxiv-2507.11106».exists_isMSVDDRelaxedOptimal_radius_eq_zero`.

## Source correspondence

Anchored to `MSVDD_arxiv.tex` (`arXiv:2507.11106`, Section 3):
- Proposition 3.1 & symmetry-breaking inequalities: `permute_isMSVDDPrimalFeasible`,
  `msvddPrimalObj_permute`, `permute_isMSVDDPrimalOptimal`,
  `exists_isMSVDDPrimalOptimal_symmetryBreaking`.
- Section `\label{sec:msvdd}` (bilinear-to-big-$M$ optimality equivalence):
  `exists_isMSVDDPrimalFeasible_of_isMSVDDBilinearFeasible`,
  `isMSVDDBilinearOptimal_of_isMSVDDPrimalOptimal_msvddBigM`,
  `exists_isMSVDDPrimalOptimal_of_isMSVDDBilinearOptimal`,
  `isMSVDDPrimalOptimal_iff_isMSVDDBilinearOptimal_of_bigM`.
- Proposition 3.2 (`\label{prop:allocation}`):
  `radius_eq_zero_of_sum_z_eq_zero_of_isMSVDDPrimalOptimal`,
  `one_le_sum_z_of_isMSVDDPrimalOptimal_of_exists_xi_pos`,
  `exists_isMSVDDPrimalOptimal_one_le_sum_z`.
- Proposition 3.3 (`\label{propo:C}`): `IsMSVDDRelaxedFeasible`, `IsMSVDDRelaxedOptimal`,
  `radius_nonneg_of_isMSVDDRelaxedOptimal_of_gt`,
  `exists_isMSVDDRelaxedOptimal_radius_eq_zero`.

## Formalization notes

See `Papers/arxiv-2507.11106/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2507.11106/Witnesses.lean` for formal counterexamples to the unconditioned universal
statements of Proposition 3.2 (when $\bar{\xi}_i = 0$ for all $i$) and Proposition 3.3 (at
equality $\sum_{i \in N} \bar{z}_{ij} = 1/C$).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_11106

/-! ### Proposition 3.1: Permutation Symmetry and Symmetry Breaking -/

section PermutationSymmetry

variable {ι κ H : Type*} [NormedAddCommGroup H]

/-- Permuting the sphere indices by `σ : Equiv.Perm κ` preserves primal feasibility in
$\mathrm{(F_{MSVDD})}$. -/
theorem permute_isMSVDDPrimalFeasible [Fintype κ] {x : ι → H} {Δ : ι → ℝ}
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hfeas : IsMSVDDPrimalFeasible x Δ R c ξ z) (σ : Equiv.Perm κ) :
    IsMSVDDPrimalFeasible x Δ (R ∘ σ) (c ∘ σ) ξ (fun i j ↦ z i (σ j)) := by
  rcases hfeas with ⟨hR, hξ, hzbin, hzsum, hball⟩
  refine ⟨fun j ↦ hR (σ j), hξ, fun i j ↦ hzbin i (σ j), fun i ↦ ?_, fun i j ↦ hball i (σ j)⟩
  simpa only [Equiv.sum_comp] using hzsum i

/-- Permuting the sphere indices by `σ : Equiv.Perm κ` leaves the primal objective value
unchanged. -/
theorem msvddPrimalObj_permute [Fintype ι] [Fintype κ] (C : ℝ) (R : κ → ℝ) (ξ : ι → ℝ)
    (σ : Equiv.Perm κ) :
    msvddPrimalObj C (R ∘ σ) ξ = msvddPrimalObj C R ξ := by
  rw [msvddPrimalObj_def, msvddPrimalObj_def]
  congr 1
  exact Equiv.sum_comp σ R

/-- Permuting the sphere indices by `σ : Equiv.Perm κ` preserves optimality in
$\mathrm{(F_{MSVDD})}$. -/
theorem permute_isMSVDDPrimalOptimal [Fintype ι] [Fintype κ] {x : ι → H} {Δ : ι → ℝ} {C : ℝ}
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDPrimalOptimal x Δ C R c ξ z) (σ : Equiv.Perm κ) :
    IsMSVDDPrimalOptimal x Δ C (R ∘ σ) (c ∘ σ) ξ (fun i j ↦ z i (σ j)) := by
  refine ⟨permute_isMSVDDPrimalFeasible hopt.1 σ, fun R' c' ξ' z' hfeas' ↦ ?_⟩
  rw [msvddPrimalObj_permute]
  exact hopt.2 R' c' ξ' z' hfeas'

/-- From any optimal solution of $\mathrm{(F_{MSVDD})}$ indexed by `Fin p`, sorting the spheres by
nondecreasing squared radius produces an optimal solution satisfying the symmetry-breaking
constraints $R_0 \le R_1 \le \dots \le R_{p-1}$. -/
theorem exists_isMSVDDPrimalOptimal_symmetryBreaking [Fintype ι] {p : ℕ}
    {x : ι → H} {Δ : ι → ℝ} {C : ℝ}
    {R : Fin p → ℝ} {c : Fin p → H} {ξ : ι → ℝ} {z : ι → Fin p → ℝ}
    (hopt : IsMSVDDPrimalOptimal x Δ C R c ξ z) :
    ∃ (R' : Fin p → ℝ) (c' : Fin p → H) (z' : ι → Fin p → ℝ),
      IsMSVDDPrimalOptimal x Δ C R' c' ξ z' ∧ msvddSymmetryBreaking R' := by
  let σ : Equiv.Perm (Fin p) := Tuple.sort R
  refine ⟨R ∘ σ, c ∘ σ, fun i j ↦ z i (σ j), permute_isMSVDDPrimalOptimal hopt σ, fun j hj ↦ ?_⟩
  exact Tuple.monotone_sort R (Fin.le_def.mpr (Nat.le_succ j.1))

end PermutationSymmetry

/-! ### Convex-Hull Center Projection and Proposition 3.2 (Cluster Allocation) -/

section ClusterAllocation

variable {ι κ H : Type*} [NormedAddCommGroup H]

/-- Orthogonal projection of any point $\mathbf{c} \in H$ onto the compact convex hull of a
nonempty finite sample $\{\mathbf{x}_i : i \in \iota\}$ lies in `convexHull ℝ (Set.range x)` and
satisfies the Pythagoras-type inequality
$\|\mathbf{x}_i - \mathbf{p}\|^2 + \|\mathbf{p} - \mathbf{c}\|^2 \le \|\mathbf{x}_i -
\mathbf{c}\|^2$ for every $i \in \iota$. -/
theorem exists_mem_convexHull_norm_sub_sq_add_le [InnerProductSpace ℝ H] [Finite ι] [Nonempty ι]
    (x : ι → H) (c : H) :
    ∃ p ∈ convexHull ℝ (Set.range x),
      ∀ i : ι, ‖x i - p‖ ^ 2 + ‖p - c‖ ^ 2 ≤ ‖x i - c‖ ^ 2 := by
  let K : Set H := convexHull ℝ (Set.range x)
  have hK_ne : K.Nonempty := (Set.range_nonempty x).convexHull
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range x)
  have hK_comp : IsCompact K := (Set.finite_range x).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨p, hpK, hpmin⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_const.sub continuous_id').norm.continuousOn
  refine ⟨p, hpK, fun i ↦ ?_⟩
  have hxi : x i ∈ K := subset_convexHull ℝ (Set.range x) ⟨i, rfl⟩
  set u : H := c - p
  set v : H := x i - p
  have hnorm_le : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖u‖ ^ 2 ≤ ‖u - t • v‖ ^ 2 := by
    intro t ht0 ht1
    have hcomb : (1 - t) • p + t • x i ∈ K :=
      hK_conv hpK hxi (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hle : ‖u‖ ≤ ‖c - ((1 - t) • p + t • x i)‖ := hpmin hcomb
    have hid : c - ((1 - t) • p + t • x i) = u - t • v := by
      calc
        c - ((1 - t) • p + t • x i) = (1 - t + t) • c - ((1 - t) • p + t • x i) := by
          rw [sub_add_cancel, one_smul]
        _ = (c - p) - t • (x i - p) := by
          simp only [add_smul, sub_smul, one_smul, smul_sub]
          abel
    rw [hid] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have huv_expand : ∀ t : ℝ, ‖u - t • v‖ ^ 2 =
      ‖u‖ ^ 2 - t * (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) + t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    have h1 := norm_sub_sq_real u v
    have h2 := norm_sub_sq_real u (t • v)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
    linear_combination h2 - t * h1
  have hdot_nonpos : ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 ≤ 0 := by
    by_contra! hpos
    by_cases hv0 : ‖v‖ = 0
    · have h1 := hnorm_le 1 zero_lt_one le_rfl
      rw [huv_expand 1, hv0] at h1
      rw [hv0] at hpos
      linarith
    · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hv0
      set t : ℝ := min (1 / 2) ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / (2 * ‖v‖ ^ 2))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos (by positivity))
      have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have ht_le : t ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / (2 * ‖v‖ ^ 2) := min_le_right _ _
      have ht_mul : t * (2 * ‖v‖ ^ 2) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 :=
        (le_div_iff₀ (by positivity)).mp ht_le
      have h1 := hnorm_le t ht0 ht1
      rw [huv_expand t] at h1
      nlinarith
  have hid_xc : x i - c = v - u := by simp only [u, v]; abel
  have hsym : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
  have hpc : ‖p - c‖ = ‖u‖ := norm_sub_rev p c
  change ‖v‖ ^ 2 + ‖p - c‖ ^ 2 ≤ ‖x i - c‖ ^ 2
  rw [hid_xc, hsym, hpc]
  linarith

/-- Orthogonal projection of any point $\mathbf{c} \in H$ onto the compact convex hull of a
nonempty finite sample $\{\mathbf{x}_i : i \in \iota\}$ lies in `convexHull ℝ (Set.range x)` and
simultaneously does not increase $\|\mathbf{x}_i - \mathbf{c}\|$ for any $i \in \iota$. -/
theorem exists_mem_convexHull_norm_sub_le [InnerProductSpace ℝ H] [Finite ι] [Nonempty ι]
    (x : ι → H) (c : H) :
    ∃ p ∈ convexHull ℝ (Set.range x), ∀ i : ι, ‖x i - p‖ ≤ ‖x i - c‖ := by
  obtain ⟨p, hpK, hsq⟩ := exists_mem_convexHull_norm_sub_sq_add_le x c
  refine ⟨p, hpK, fun i ↦ ?_⟩
  have hle : ‖x i - p‖ ^ 2 ≤ ‖x i - c‖ ^ 2 := by linarith [hsq i, sq_nonneg ‖p - c‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Projecting all centers $\mathbf{c}_j$ of a feasible solution onto `convexHull ℝ (Set.range x)`
preserves primal feasibility with respect to `msvddBigM x` and leaves the objective unchanged. -/
theorem exists_isMSVDDPrimalFeasible_mem_convexHull [InnerProductSpace ℝ H] [Fintype ι] [Nonempty ι]
    [Fintype κ] {x : ι → H} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hfeas : IsMSVDDPrimalFeasible x (msvddBigM x) R c ξ z) :
    ∃ c' : κ → H, (∀ j : κ, c' j ∈ convexHull ℝ (Set.range x)) ∧
      IsMSVDDPrimalFeasible x (msvddBigM x) R c' ξ z := by
  classical
  choose c' hc'mem hc'le using fun j : κ ↦ exists_mem_convexHull_norm_sub_le x (c j)
  rcases hfeas with ⟨hR, hξ, hzbin, hzsum, hball⟩
  refine ⟨c', hc'mem, hR, hξ, hzbin, hzsum, fun i j ↦ ?_⟩
  have hsq : ‖x i - c' j‖ ^ 2 ≤ ‖x i - c j‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hc'le j i) 2
  exact hsq.trans (hball i j)

/-- Projecting all centers $\mathbf{c}_j$ of any bilinearly feasible tuple
`IsMSVDDBilinearFeasible x R c ξ z` onto `convexHull ℝ (Set.range x)` yields primal feasibility
`IsMSVDDPrimalFeasible x (msvddBigM x) R c' ξ z` with respect to the canonical big-$M$ constants
`msvddBigM x`. -/
theorem exists_isMSVDDPrimalFeasible_of_isMSVDDBilinearFeasible [InnerProductSpace ℝ H]
    [Fintype ι] [Nonempty ι] [Fintype κ]
    {x : ι → H} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hfeas : IsMSVDDBilinearFeasible x R c ξ z) :
    ∃ c' : κ → H, (∀ j : κ, c' j ∈ convexHull ℝ (Set.range x)) ∧
      IsMSVDDPrimalFeasible x (msvddBigM x) R c' ξ z := by
  classical
  choose c' hc'mem hc'le using fun j : κ ↦ exists_mem_convexHull_norm_sub_le x (c j)
  rcases hfeas with ⟨hR, hξ, hzbin, hzsum, hbil⟩
  have hbigM' : ∀ i : ι, ∀ j : κ, ‖x i - c' j‖ ^ 2 ≤ msvddBigM x i :=
    fun i j ↦ norm_sub_sq_le_msvddBigM_of_mem_convexHull x i (hc'mem j)
  refine ⟨c', hc'mem, (isMSVDDPrimalFeasible_iff_bilinear hbigM').mpr
    ⟨hR, hξ, hzbin, hzsum, fun i j ↦ ?_⟩⟩
  have hz_nn : 0 ≤ z i j := by
    rcases hzbin i j with hz0 | hz1 <;> linarith
  have hsq : ‖x i - c' j‖ ^ 2 ≤ ‖x i - c j‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hc'le j i) 2
  exact (mul_le_mul_of_nonneg_right hsq hz_nn).trans (hbil i j)

/-- Any global optimal solution of the big-$M$ primal formulation $\mathrm{(F_{MSVDD})}$ with
`msvddBigM x` is globally optimal for the bilinear MSVDD formulation `IsMSVDDBilinearOptimal`. -/
theorem isMSVDDBilinearOptimal_of_isMSVDDPrimalOptimal_msvddBigM [InnerProductSpace ℝ H]
    [Fintype ι] [Nonempty ι] [Fintype κ]
    {x : ι → H} {C : ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z) :
    IsMSVDDBilinearOptimal x C R c ξ z := by
  refine ⟨isMSVDDBilinearFeasible_of_isMSVDDPrimalFeasible hopt.1,
    fun R' c' ξ' z' hfeas' ↦ ?_⟩
  obtain ⟨c'', _, hprimal'⟩ := exists_isMSVDDPrimalFeasible_of_isMSVDDBilinearFeasible hfeas'
  exact hopt.2 R' c'' ξ' z' hprimal'

/-- Any global optimal solution of the bilinear MSVDD formulation yields, upon projecting its
centers onto `convexHull ℝ (Set.range x)`, a global optimal solution of the big-$M$ primal
formulation $\mathrm{(F_{MSVDD})}$ with `msvddBigM x`. -/
theorem exists_isMSVDDPrimalOptimal_of_isMSVDDBilinearOptimal [InnerProductSpace ℝ H]
    [Fintype ι] [Nonempty ι] [Fintype κ]
    {x : ι → H} {C : ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDBilinearOptimal x C R c ξ z) :
    ∃ c' : κ → H, (∀ j : κ, c' j ∈ convexHull ℝ (Set.range x)) ∧
      IsMSVDDPrimalOptimal x (msvddBigM x) C R c' ξ z := by
  obtain ⟨c', hc'mem, hprimal'⟩ := exists_isMSVDDPrimalFeasible_of_isMSVDDBilinearFeasible hopt.1
  refine ⟨c', hc'mem, hprimal', fun R'' c'' ξ'' z'' hfeas'' ↦ ?_⟩
  exact hopt.2 R'' c'' ξ'' z'' (isMSVDDBilinearFeasible_of_isMSVDDPrimalFeasible hfeas'')

/-- Under valid big-$M$ bounds $\|\mathbf{x}_i - \mathbf{c}_j\|^2 \le \Delta_i$ for
`Δ i = msvddBigM x i`, global optimality in the primal big-$M$ formulation
$\mathrm{(F_{MSVDD})}$ is equivalent to global optimality in the bilinear MSVDD formulation. -/
theorem isMSVDDPrimalOptimal_iff_isMSVDDBilinearOptimal_of_bigM [InnerProductSpace ℝ H]
    [Fintype ι] [Nonempty ι] [Fintype κ]
    {x : ι → H} {C : ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ msvddBigM x i) :
    IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z ↔
      IsMSVDDBilinearOptimal x C R c ξ z := by
  constructor
  · exact isMSVDDBilinearOptimal_of_isMSVDDPrimalOptimal_msvddBigM
  · intro hopt
    refine ⟨(isMSVDDPrimalFeasible_iff_bilinear hbigM).mpr hopt.1,
      fun R' c' ξ' z' hfeas' ↦ ?_⟩
    exact hopt.2 R' c' ξ' z' (isMSVDDBilinearFeasible_of_isMSVDDPrimalFeasible hfeas')

private lemma z_nonneg_of_bin {z : ι → κ → ℝ} (hzbin : ∀ i j, z i j = 0 ∨ z i j = 1)
    (i : ι) (j : κ) : 0 ≤ z i j := by
  rcases hzbin i j with h0 | h1 <;> linarith

private lemma sum_z_eq_zero_imp [Fintype ι] {z : ι → κ → ℝ}
    (hzbin : ∀ i j, z i j = 0 ∨ z i j = 1) {j : κ} (hsum : ∑ i : ι, z i j = 0) (i : ι) :
    z i j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun k _ ↦ z_nonneg_of_bin hzbin k j)).mp hsum i (Finset.mem_univ i)

private lemma one_le_sum_z_of_ne_zero [Fintype ι] {z : ι → κ → ℝ}
    (hzbin : ∀ i j, z i j = 0 ∨ z i j = 1) {j : κ} (hne : ∑ i : ι, z i j ≠ 0) :
    1 ≤ ∑ i : ι, z i j := by
  by_contra! hlt
  have hcases : ∀ i ∈ (Finset.univ : Finset ι), z i j = 0 := by
    intro i _
    rcases hzbin i j with h0 | h1
    · exact h0
    · exfalso
      have hle : z i j ≤ ∑ k ∈ (Finset.univ : Finset ι), z k j :=
        Finset.single_le_sum (f := fun k : ι ↦ z k j)
          (fun k _ ↦ z_nonneg_of_bin hzbin k j) (Finset.mem_univ i)
      linarith
  exact hne (Finset.sum_eq_zero hcases)

/-- At an optimal solution of $\mathrm{(F_{MSVDD})}$ with $C > 0$ and big-$M$ bounds `msvddBigM x`,
the center $\bar{\mathbf{c}}_{j_0}$ of every nonempty hypersphere ($\sum_{i \in N} \bar{z}_{i j_0}
\ne 0$) belongs to `convexHull ℝ (Set.range x)`. -/
theorem mem_convexHull_of_isMSVDDPrimalOptimal_of_sum_ne_zero [InnerProductSpace ℝ H] [Fintype ι]
    [Nonempty ι] [Fintype κ] {x : ι → H} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z)
    {j₀ : κ} (hne : ∑ i : ι, z i j₀ ≠ 0) :
    c j₀ ∈ convexHull ℝ (Set.range x) := by
  classical
  by_contra hcj₀
  rcases hopt with ⟨⟨hR, hξ, hzbin, hzsum, hball⟩, hmin⟩
  choose c' hc'mem hc'sq using fun j : κ ↦ exists_mem_convexHull_norm_sub_sq_add_le x (c j)
  have hbigM' : ∀ (i : ι) (j : κ), ‖x i - c' j‖ ^ 2 ≤ msvddBigM x i :=
    fun i j ↦ norm_sub_sq_le_msvddBigM_of_mem_convexHull x i (hc'mem j)
  have hc'le_sq : ∀ (j : κ) (i : ι), ‖x i - c' j‖ ^ 2 ≤ ‖x i - c j‖ ^ 2 :=
    fun j i ↦ by linarith [hc'sq j i, sq_nonneg ‖c' j - c j‖]
  have hpne : c' j₀ - c j₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hcj₀ (h ▸ hc'mem j₀)
  set δ : ℝ := ‖c' j₀ - c j₀‖ ^ 2
  have hδ : 0 < δ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hpne)
  have hj₀_sq : ∀ i : ι, ‖x i - c' j₀‖ ^ 2 ≤ ‖x i - c j₀‖ ^ 2 - δ :=
    fun i ↦ by linarith [hc'sq j₀ i]
  by_cases hRpos : 0 < R j₀
  · let R' : κ → ℝ := Function.update R j₀ (max 0 (R j₀ - δ))
    have hfeas' : IsMSVDDPrimalFeasible x (msvddBigM x) R' c' ξ z := by
      refine ⟨fun j ↦ ?_, hξ, hzbin, hzsum, fun i j ↦ ?_⟩
      · by_cases hj : j = j₀
        · subst hj; simp [R']
        · simp [R', hj, hR j]
      · by_cases hj : j = j₀
        · subst hj
          simp only [R', Function.update_self]
          rcases hzbin i j with hz0 | hz1
          · rw [hz0, sub_zero, mul_one]
            have h0 : 0 ≤ max 0 (R j - δ) := le_max_left _ _
            have h1 : 0 ≤ ξ i := hξ i
            linarith [hbigM' i j]
          · rw [hz1, sub_self, mul_zero, add_zero]
            have hb := hball i j
            rw [hz1, sub_self, mul_zero, add_zero] at hb
            have hle : R j - δ ≤ max 0 (R j - δ) := le_max_right _ _
            linarith [hj₀_sq i]
        · simp only [R', Function.update_of_ne hj]
          exact (hc'le_sq j i).trans (hball i j)
    have hobj_lt : msvddPrimalObj C R' ξ < msvddPrimalObj C R ξ := by
      rw [msvddPrimalObj_def, msvddPrimalObj_def]
      have hsum : ∑ j : κ, R' j < ∑ j : κ, R j := by
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
        · by_cases hj : j = j₀
          · subst hj
            simp only [R', Function.update_self]
            exact max_le (hR j) (by linarith)
          · simp [R', hj]
        · simp only [R', Function.update_self]
          exact max_lt hRpos (sub_lt_self _ hδ)
      linarith
    linarith [hmin R' c' ξ z hfeas']
  · have hR0 : R j₀ = 0 := le_antisymm (not_lt.mp hRpos) (hR j₀)
    by_cases hex_xi : ∃ i₁ : ι, z i₁ j₀ = 1 ∧ 0 < ξ i₁
    · rcases hex_xi with ⟨i₁, hz1, hξpos⟩
      let ξ' : ι → ℝ := Function.update ξ i₁ (max 0 (ξ i₁ - δ))
      have hfeas' : IsMSVDDPrimalFeasible x (msvddBigM x) R c' ξ' z := by
        refine ⟨hR, fun i ↦ ?_, hzbin, hzsum, fun i j ↦ ?_⟩
        · by_cases hi : i = i₁
          · subst hi; simp [ξ']
          · simp [ξ', hi, hξ i]
        · by_cases hi : i = i₁
          · subst hi
            by_cases hj : j = j₀
            · subst hj
              simp only [ξ', Function.update_self, hz1, sub_self, mul_zero, add_zero]
              have hb := hball i j
              rw [hz1, sub_self, mul_zero, add_zero, hR0, zero_add] at hb
              have hle : ξ i - δ ≤ max 0 (ξ i - δ) := le_max_right _ _
              linarith [hj₀_sq i]
            · have hzj : z i j = 0 := by
                rcases hzbin i j with h0 | h1
                · exact h0
                · exfalso
                  have hle : z i j₀ + z i j ≤ ∑ k : κ, z i k :=
                    Finset.add_le_sum (fun k _ ↦ z_nonneg_of_bin hzbin i k)
                      (Finset.mem_univ j₀) (Finset.mem_univ j) (Ne.symm hj)
                  linarith [hzsum i]
              simp only [ξ', Function.update_self, hzj, sub_zero, mul_one]
              have h0 : 0 ≤ R j := hR j
              have h1 : 0 ≤ max 0 (ξ i - δ) := le_max_left _ _
              linarith [hbigM' i j]
          · simp only [ξ', Function.update_of_ne hi]
            exact (hc'le_sq j i).trans (hball i j)
      have hobj_lt : msvddPrimalObj C R ξ' < msvddPrimalObj C R ξ := by
        rw [msvddPrimalObj_def, msvddPrimalObj_def]
        have hsum : ∑ i : ι, C * ξ' i < ∑ i : ι, C * ξ i := by
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₁, Finset.mem_univ i₁, ?_⟩
          · by_cases hi : i = i₁
            · subst hi
              simp only [ξ', Function.update_self]
              exact mul_le_mul_of_nonneg_left (max_le (hξ i) (by linarith)) hC.le
            · simp [ξ', hi]
          · simp only [ξ', Function.update_self]
            exact mul_lt_mul_of_pos_left (max_lt hξpos (sub_lt_self _ hδ)) hC
        linarith
      linarith [hmin R c' ξ' z hfeas']
    · push Not at hex_xi
      have hex_i : ∃ i₁ : ι, z i₁ j₀ = 1 := by
        by_contra! hall
        have h0 : ∀ i ∈ (Finset.univ : Finset ι), z i j₀ = 0 :=
          fun i _ ↦ (hzbin i j₀).resolve_right (hall i)
        exact hne (Finset.sum_eq_zero h0)
      rcases hex_i with ⟨i₁, hz1⟩
      have hξ0 : ξ i₁ = 0 := le_antisymm (hex_xi i₁ hz1) (hξ i₁)
      have hb := hball i₁ j₀
      rw [hz1, sub_self, mul_zero, add_zero, hR0, hξ0, add_zero] at hb
      have hnorm0 : ‖x i₁ - c j₀‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
      have hceq : c j₀ = x i₁ := (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
      exact hcj₀ (hceq ▸ subset_convexHull ℝ (Set.range x) ⟨i₁, rfl⟩)

private lemma exists_isMSVDDPrimalOptimal_mem_convexHull_eq_of_sum_ne_zero
    [InnerProductSpace ℝ H] [Fintype ι] [Fintype κ]
    {x : ι → H} {C : ℝ} (hC : 0 < C) {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z) (i₀ : ι) :
    ∃ c' : κ → H,
      (∀ j : κ, ∑ i : ι, z i j ≠ 0 → c' j = c j) ∧
      (∀ j : κ, c' j ∈ convexHull ℝ (Set.range x)) ∧
      IsMSVDDPrimalOptimal x (msvddBigM x) C R c' ξ z := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  rcases hopt with ⟨⟨hR, hξ, hzbin, hzsum, hball⟩, hmin⟩
  have hopt₀ : IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z :=
    ⟨⟨hR, hξ, hzbin, hzsum, hball⟩, hmin⟩
  refine ⟨fun j ↦ if ∑ i : ι, z i j = 0 then x i₀ else c j,
    fun j hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    fun j ↦ ?_, ⟨⟨hR, hξ, hzbin, hzsum, fun i j ↦ ?_⟩, hmin⟩⟩
  · by_cases hempty : ∑ i : ι, z i j = 0
    · simp only [hempty, ↓reduceIte]
      exact subset_convexHull ℝ (Set.range x) ⟨i₀, rfl⟩
    · simp only [hempty, ↓reduceIte]
      exact mem_convexHull_of_isMSVDDPrimalOptimal_of_sum_ne_zero hC hopt₀ hempty
  · by_cases hempty : ∑ k : ι, z k j = 0
    · have hzij : z i j = 0 := sum_z_eq_zero_imp hzbin hempty i
      simp only [hempty, ↓reduceIte, hzij, sub_zero, mul_one]
      have h0 : 0 ≤ R j := hR j
      have h1 : 0 ≤ ξ i := hξ i
      linarith [norm_sub_sq_le_msvddBigM x i i₀]
    · simp only [hempty, ↓reduceIte]
      exact hball i j

/-- At an optimal solution of $\mathrm{(F_{MSVDD})}$ with $C > 0$ and big-$M$ bounds `msvddBigM x`,
every observation $i_0$ assigned to hypersphere $j_0$ ($z_{i_0 j_0} = 1$) satisfies
$\xi_{i_0} = \max\{0, \|\mathbf{x}_{i_0} - \mathbf{c}_{j_0}\|^2 - R_{j_0}\}$ without any
external big-$M$ hypothesis. -/
theorem xi_eq_max_zero_sub_of_isMSVDDPrimalOptimal_msvddBigM [InnerProductSpace ℝ H] [Fintype ι]
    [Fintype κ] {x : ι → H} {C : ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hC : 0 < C) (hopt : IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z)
    {i₀ : ι} {j₀ : κ} (hz : z i₀ j₀ = 1) :
    ξ i₀ = max 0 (‖x i₀ - c j₀‖ ^ 2 - R j₀) := by
  obtain ⟨c', hc'eq, hc'hull, hopt'⟩ :=
    exists_isMSVDDPrimalOptimal_mem_convexHull_eq_of_sum_ne_zero hC hopt i₀
  have hle : z i₀ j₀ ≤ ∑ i : ι, z i j₀ :=
    Finset.single_le_sum (f := fun i : ι ↦ z i j₀)
      (fun i _ ↦ z_nonneg_of_bin hopt.1.2.2.1 i j₀) (Finset.mem_univ i₀)
  have hne : ∑ i : ι, z i j₀ ≠ 0 := by linarith
  have hres := xi_eq_max_zero_sub_of_isMSVDDPrimalOptimal hC hopt' hz
    (fun j ↦ norm_sub_sq_le_msvddBigM_of_mem_convexHull x i₀ (hc'hull j))
  rwa [hc'eq j₀ hne] at hres

/-- In any optimal solution of $\mathrm{(F_{MSVDD})}$ with big-$M$ bounds `msvddBigM x`, any
unassigned hypersphere ($\sum_{i \in N} \bar{z}_{i j_0} = 0$) must have zero squared radius
$\bar{R}_{j_0} = 0$. -/
theorem radius_eq_zero_of_sum_z_eq_zero_of_isMSVDDPrimalOptimal [Fintype ι] [Nonempty ι] [Fintype κ]
    {x : ι → H} {C : ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z)
    {j₀ : κ} (hempty : ∑ i : ι, z i j₀ = 0) :
    R j₀ = 0 := by
  classical
  rcases hopt with ⟨⟨hR, hξ, hzbin, hzsum, hball⟩, hmin⟩
  refine le_antisymm ?_ (hR j₀)
  by_contra! hpos
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let R' : κ → ℝ := Function.update R j₀ 0
  let c' : κ → H := Function.update c j₀ (x i₀)
  have hfeas' : IsMSVDDPrimalFeasible x (msvddBigM x) R' c' ξ z := by
    refine ⟨fun j ↦ ?_, hξ, hzbin, hzsum, fun i j ↦ ?_⟩
    · by_cases hj : j = j₀
      · subst hj; simp [R']
      · simp [R', hj, hR j]
    · by_cases hj : j = j₀
      · subst hj
        have hzij : z i j = 0 := sum_z_eq_zero_imp hzbin hempty i
        simp only [R', c', Function.update_self, hzij, sub_zero, mul_one, zero_add]
        have h0 : 0 ≤ ξ i := hξ i
        linarith [norm_sub_sq_le_msvddBigM x i i₀]
      · simp only [R', c', Function.update_of_ne hj]
        exact hball i j
  have hobj_lt : msvddPrimalObj C R' ξ < msvddPrimalObj C R ξ := by
    rw [msvddPrimalObj_def, msvddPrimalObj_def]
    refine add_lt_add_left ?_ _
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · by_cases hj : j = j₀
      · subst hj; simp only [R', Function.update_self]; exact hpos.le
      · simp [R', hj]
    · simp only [R', Function.update_self]
      exact hpos
  linarith [hmin R' c' ξ z hfeas']

/-- When $C > 0$ and at least one observation $i_0$ has strictly positive outlier slack
$\bar{\xi}_{i_0} > 0$ (with valid big-$M$ bounds), every optimal solution of
$\mathrm{(F_{MSVDD})}$ allocates at least one observation to every hypersphere:
$\sum_{i \in N} \bar{z}_{ij} \ge 1$ for all $j \in P$. -/
theorem one_le_sum_z_of_isMSVDDPrimalOptimal_of_exists_xi_pos [Fintype ι] [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {C : ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hC : 0 < C) (hopt : IsMSVDDPrimalOptimal x Δ C R c ξ z)
    {i₀ : ι} (hξpos : 0 < ξ i₀)
    (hbigM : ∀ j : κ, ‖x i₀ - c j‖ ^ 2 ≤ Δ i₀)
    (hΔ : ∀ i : ι, ‖x i - x i₀‖ ^ 2 ≤ Δ i) (j₀ : κ) :
    1 ≤ ∑ i : ι, z i j₀ := by
  classical
  rcases hopt with ⟨⟨hR, hξ, hzbin, hzsum, hball⟩, hmin⟩
  refine one_le_sum_z_of_ne_zero hzbin fun hempty ↦ ?_
  let R' : κ → ℝ := Function.update R j₀ 0
  let c' : κ → H := Function.update c j₀ (x i₀)
  let ξ' : ι → ℝ := Function.update ξ i₀ 0
  let z' : ι → κ → ℝ := fun i j ↦ if i = i₀ then (if j = j₀ then 1 else 0) else z i j
  have hfeas' : IsMSVDDPrimalFeasible x Δ R' c' ξ' z' := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · by_cases hj : j = j₀
      · subst hj; simp [R']
      · simp [R', hj, hR j]
    · by_cases hi : i = i₀
      · subst hi; simp [ξ']
      · simp [ξ', hi, hξ i]
    · by_cases hi : i = i₀ <;> by_cases hj : j = j₀
      · simp only [z', hi, hj, ↓reduceIte, or_true]
      · simp only [z', hi, hj, ↓reduceIte, true_or]
      · simp only [z', hi, ↓reduceIte]; exact hzbin i _
      · simp only [z', hi, ↓reduceIte]; exact hzbin i _
    · by_cases hi : i = i₀
      · simp [z', hi]
      · simp [z', hi, hzsum i]
    · by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = j₀
        · subst hj; simp [R', c', ξ', z']
        · simp only [R', c', ξ', z', hj, ↓reduceIte, Function.update_of_ne hj,
            Function.update_self, sub_zero, mul_one, add_zero]
          have h0 : 0 ≤ R j := hR j
          linarith [hbigM j]
      · by_cases hj : j = j₀
        · subst hj
          have hzij : z i j = 0 := sum_z_eq_zero_imp hzbin hempty i
          simp only [R', c', ξ', z', hi, ↓reduceIte, Function.update_self,
            Function.update_of_ne hi, hzij, sub_zero, mul_one, zero_add]
          have h0 : 0 ≤ ξ i := hξ i
          linarith [hΔ i]
        · simp only [R', c', ξ', z', hi, ↓reduceIte, Function.update_of_ne hj,
            Function.update_of_ne hi]
          exact hball i j
  have hR_sum : ∑ j : κ, R' j ≤ ∑ j : κ, R j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj; simp only [R', Function.update_self]; exact hR j
    · simp [R', hj]
  have hξ_sum : ∑ i : ι, C * ξ' i < ∑ i : ι, C * ξ i := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : i = i₀
      · subst hi; simp only [ξ', Function.update_self, mul_zero]; exact mul_nonneg hC.le (hξ i)
      · simp [ξ', hi]
    · simp only [ξ', Function.update_self, mul_zero]
      exact mul_pos hC hξpos
  have hobj_lt : msvddPrimalObj C R' ξ' < msvddPrimalObj C R ξ := by
    rw [msvddPrimalObj_def, msvddPrimalObj_def]
    exact add_lt_add_of_le_of_lt hR_sum hξ_sum
  linarith [hmin R' c' ξ' z' hfeas']

/-- When $C > 0$ and at least one observation $i_0$ has strictly positive outlier slack
$\bar{\xi}_{i_0} > 0$, every optimal solution of $\mathrm{(F_{MSVDD})}$ with big-$M$ bounds
`msvddBigM x` allocates at least one observation to every hypersphere without any external
big-$M$ hypothesis. -/
theorem one_le_sum_z_of_isMSVDDPrimalOptimal_of_exists_xi_pos_msvddBigM [InnerProductSpace ℝ H]
    [Fintype ι] [Fintype κ] {x : ι → H} {C : ℝ}
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hC : 0 < C) (hopt : IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z)
    {i₀ : ι} (hξpos : 0 < ξ i₀) (j₀ : κ) :
    1 ≤ ∑ i : ι, z i j₀ := by
  obtain ⟨c', _, hc'hull, hopt'⟩ :=
    exists_isMSVDDPrimalOptimal_mem_convexHull_eq_of_sum_ne_zero hC hopt i₀
  exact one_le_sum_z_of_isMSVDDPrimalOptimal_of_exists_xi_pos hC hopt' hξpos
    (fun j ↦ norm_sub_sq_le_msvddBigM_of_mem_convexHull x i₀ (hc'hull j))
    (fun i ↦ norm_sub_sq_le_msvddBigM x i i₀) j₀

private lemma exists_reassign_empty_cluster [NormedSpace ℝ H] [Fintype ι] [Fintype κ]
    {x : ι → H} {C : ℝ} (hC : 0 ≤ C) (hcard : Fintype.card κ ≤ Fintype.card ι)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hc_hull : ∀ j : κ, c j ∈ convexHull ℝ (Set.range x))
    (hfeas : IsMSVDDPrimalFeasible x (msvddBigM x) R c ξ z)
    {j₀ : κ} (hempty : ∑ i : ι, z i j₀ = 0) :
    ∃ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
      (∀ j : κ, c' j ∈ convexHull ℝ (Set.range x)) ∧
      IsMSVDDPrimalFeasible x (msvddBigM x) R' c' ξ' z' ∧
      msvddPrimalObj C R' ξ' ≤ msvddPrimalObj C R ξ ∧
      (Finset.univ.filter fun j : κ ↦ ∑ i : ι, z' i j = 0).card <
        (Finset.univ.filter fun j : κ ↦ ∑ i : ι, z i j = 0).card := by
  classical
  rcases hfeas with ⟨hR, hξ, hzbin, hzsum, hball⟩
  have hex_j : ∀ i : ι, ∃ j : κ, z i j = 1 := by
    intro i
    by_contra! hall
    have h0 : ∀ j ∈ (Finset.univ : Finset κ), z i j = 0 := fun j _ ↦
      (hzbin i j).resolve_right (hall j)
    have hs := Finset.sum_eq_zero h0
    linarith [hzsum i]
  choose f hf using hex_j
  have hf_ne : ∀ i : ι, f i ≠ j₀ := by
    intro i hfeq
    have hz1 : z i j₀ = 1 := hfeq ▸ hf i
    have hz0 : z i j₀ = 0 := sum_z_eq_zero_imp hzbin hempty i
    linarith
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    let g : ι → {j : κ // j ≠ j₀} := fun i ↦ ⟨f i, hf_ne i⟩
    have hginj : Function.Injective g := fun i₁ i₂ h ↦ hinj (congrArg Subtype.val h)
    have hle : Fintype.card ι ≤ Fintype.card {j : κ // j ≠ j₀} :=
      Fintype.card_le_of_injective g hginj
    have hsub : Fintype.card {j : κ // j ≠ j₀} < Fintype.card κ :=
      Fintype.card_subtype_lt (p := fun j : κ ↦ j ≠ j₀) (x := j₀) (by simp)
    omega
  obtain ⟨i₀, i₁, hfeq, hne_i⟩ := Function.not_injective_iff.mp hnot_inj
  let R' : κ → ℝ := Function.update R j₀ 0
  let c' : κ → H := Function.update c j₀ (x i₀)
  let ξ' : ι → ℝ := Function.update ξ i₀ 0
  let z' : ι → κ → ℝ := fun i j ↦ if i = i₀ then (if j = j₀ then 1 else 0) else z i j
  have hc'_hull : ∀ j : κ, c' j ∈ convexHull ℝ (Set.range x) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [c', Function.update_self]
      exact subset_convexHull ℝ (Set.range x) ⟨i₀, rfl⟩
    · simp only [c', Function.update_of_ne hj]
      exact hc_hull j
  have hfeas' : IsMSVDDPrimalFeasible x (msvddBigM x) R' c' ξ' z' := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · by_cases hj : j = j₀
      · subst hj; simp [R']
      · simp [R', hj, hR j]
    · by_cases hi : i = i₀
      · subst hi; simp [ξ']
      · simp [ξ', hi, hξ i]
    · by_cases hi : i = i₀ <;> by_cases hj : j = j₀
      · simp only [z', hi, hj, ↓reduceIte, or_true]
      · simp only [z', hi, hj, ↓reduceIte, true_or]
      · simp only [z', hi, ↓reduceIte]; exact hzbin i _
      · simp only [z', hi, ↓reduceIte]; exact hzbin i _
    · by_cases hi : i = i₀
      · simp [z', hi]
      · simp [z', hi, hzsum i]
    · by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = j₀
        · subst hj; simp [R', c', ξ', z']
        · simp only [R', c', ξ', z', hj, ↓reduceIte, Function.update_of_ne hj,
            Function.update_self, sub_zero, mul_one, add_zero]
          have h0 : 0 ≤ R j := hR j
          linarith [norm_sub_sq_le_msvddBigM_of_mem_convexHull x i (hc_hull j)]
      · by_cases hj : j = j₀
        · subst hj
          have hzij : z i j = 0 := sum_z_eq_zero_imp hzbin hempty i
          simp only [R', c', ξ', z', hi, ↓reduceIte, Function.update_self,
            Function.update_of_ne hi, hzij, sub_zero, mul_one, zero_add]
          have h0 : 0 ≤ ξ i := hξ i
          linarith [norm_sub_sq_le_msvddBigM x i i₀]
        · simp only [R', c', ξ', z', hi, ↓reduceIte, Function.update_of_ne hj,
            Function.update_of_ne hi]
          exact hball i j
  have hobj_le : msvddPrimalObj C R' ξ' ≤ msvddPrimalObj C R ξ := by
    rw [msvddPrimalObj_def, msvddPrimalObj_def]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
    · by_cases hj : j = j₀
      · subst hj; simp only [R', Function.update_self]; exact hR j
      · simp [R', hj]
    · by_cases hi : i = i₀
      · subst hi; simp only [ξ', Function.update_self, mul_zero]; exact mul_nonneg hC (hξ i)
      · simp [ξ', hi]
  have hz'j₀_pos : 0 < ∑ i : ι, z' i j₀ := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : i = i₀ <;> simp [z', hi, z_nonneg_of_bin hzbin i j₀]
    · simp [z']
  have hsub : (Finset.univ.filter fun j : κ ↦ ∑ i : ι, z' i j = 0) ⊂
      (Finset.univ.filter fun j : κ ↦ ∑ i : ι, z i j = 0) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun j hjmem ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjmem ⊢
      have hne_j₀ : j ≠ j₀ := by
        intro hjeq
        rw [hjeq] at hjmem
        linarith
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hzi : z' i j = 0 := sum_z_eq_zero_imp hfeas'.2.2.1 hjmem i
      by_cases hi : i = i₀
      · have hfne : f i ≠ j := by
          intro hfeq_j
          have hfi₁ : f i₁ = j := hfeq.symm.trans (hi ▸ hfeq_j)
          have hzi₁ : z i₁ j = 1 := hfi₁ ▸ hf i₁
          have hzi₁' : z' i₁ j = 0 := sum_z_eq_zero_imp hfeas'.2.2.1 hjmem i₁
          have hne_i₁ : i₁ ≠ i₀ := Ne.symm hne_i
          simp only [z', hne_i₁, ↓reduceIte] at hzi₁'
          linarith
        exact (hzbin i j).resolve_right fun h1 ↦ hfne (by
          by_contra hne
          have hle : z i (f i) + z i j ≤ ∑ k : κ, z i k :=
            Finset.add_le_sum (fun k _ ↦ z_nonneg_of_bin hzbin i k)
              (Finset.mem_univ (f i)) (Finset.mem_univ j) hne
          linarith [hf i, hzsum i])
      · simpa [z', hi] using hzi
    · have hj₀_in : j₀ ∈ Finset.univ.filter fun j : κ ↦ ∑ i : ι, z i j = 0 := by
        simp [hempty]
      rw [← heq] at hj₀_in
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_in
      linarith
  exact ⟨R', c', ξ', z', hc'_hull, hfeas', hobj_le, Finset.card_lt_card hsub⟩

/-- Whenever $C \ge 0$ and $|\kappa| \le |\iota|$ (in particular whenever $p < n$), from any
optimal solution of $\mathrm{(F_{MSVDD})}$ with big-$M$ bounds `msvddBigM x`, there exists an
optimal solution $(\hat{\mathbf{R}}, \hat{\mathbf{c}}, \hat{\boldsymbol{\xi}}, \hat{\mathbf{z}})$
allocating at least one observation to every hypersphere: $\sum_{i \in N} \hat{z}_{ij} \ge 1$ for
all $j \in P$. -/
theorem exists_isMSVDDPrimalOptimal_one_le_sum_z [InnerProductSpace ℝ H] [Fintype ι] [Nonempty ι]
    [Fintype κ] {x : ι → H} {C : ℝ} (hC : 0 ≤ C) (hcard : Fintype.card κ ≤ Fintype.card ι)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z) :
    ∃ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
      IsMSVDDPrimalOptimal x (msvddBigM x) C R' c' ξ' z' ∧
      ∀ j : κ, 1 ≤ ∑ i : ι, z' i j := by
  classical
  obtain ⟨c₀, hc₀_hull, hfeas₀⟩ := exists_isMSVDDPrimalFeasible_mem_convexHull hopt.1
  have hopt₀ : IsMSVDDPrimalOptimal x (msvddBigM x) C R c₀ ξ z := ⟨hfeas₀, hopt.2⟩
  suffices h : ∀ (m : ℕ) (R₁ : κ → ℝ) (c₁ : κ → H) (ξ₁ : ι → ℝ) (z₁ : ι → κ → ℝ),
      (Finset.univ.filter fun j : κ ↦ ∑ i : ι, z₁ i j = 0).card = m →
      (∀ j : κ, c₁ j ∈ convexHull ℝ (Set.range x)) →
      IsMSVDDPrimalOptimal x (msvddBigM x) C R₁ c₁ ξ₁ z₁ →
      ∃ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
        IsMSVDDPrimalOptimal x (msvddBigM x) C R' c' ξ' z' ∧
        ∀ j : κ, 1 ≤ ∑ i : ι, z' i j from
    h _ R c₀ ξ z rfl hc₀_hull hopt₀
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro R₁ c₁ ξ₁ z₁ hm hc₁ hopt₁
    by_cases hm0 : m = 0
    · refine ⟨R₁, c₁, ξ₁, z₁, hopt₁, fun j ↦ ?_⟩
      refine one_le_sum_z_of_ne_zero hopt₁.1.2.2.1 fun hempty ↦ ?_
      have hmem : j ∈ Finset.univ.filter fun k : κ ↦ ∑ i : ι, z₁ i k = 0 := by simp [hempty]
      have hpos : 0 < (Finset.univ.filter fun k : κ ↦ ∑ i : ι, z₁ i k = 0).card :=
        Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    · have hpos : 0 < (Finset.univ.filter fun k : κ ↦ ∑ i : ι, z₁ i k = 0).card := by omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
      obtain ⟨R₂, c₂, ξ₂, z₂, hc₂, hfeas₂, hobj₂, hcard_lt⟩ :=
        exists_reassign_empty_cluster hC hcard hc₁ hopt₁.1 hj₀
      have hopt₂ : IsMSVDDPrimalOptimal x (msvddBigM x) C R₂ c₂ ξ₂ z₂ :=
        ⟨hfeas₂, fun R' c' ξ' z' hfeas' ↦ hobj₂.trans (hopt₁.2 R' c' ξ' z' hfeas')⟩
      rw [hm] at hcard_lt
      exact ih _ hcard_lt R₂ c₂ ξ₂ z₂ rfl hc₂ hopt₂

/-- Strict-inequality variant ($|\kappa| < |\iota|$, matching $p < n$ in `MSVDD_arxiv.tex`) of
`exists_isMSVDDPrimalOptimal_one_le_sum_z`, deriving `[Nonempty ι]` automatically from
$|\kappa| < |\iota|$. -/
theorem exists_isMSVDDPrimalOptimal_one_le_sum_z_of_lt [InnerProductSpace ℝ H] [Fintype ι]
    [Fintype κ] {x : ι → H} {C : ℝ} (hC : 0 ≤ C) (hcard : Fintype.card κ < Fintype.card ι)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z) :
    ∃ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
      IsMSVDDPrimalOptimal x (msvddBigM x) C R' c' ξ' z' ∧
      ∀ j : κ, 1 ≤ ∑ i : ι, z' i j := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact exists_isMSVDDPrimalOptimal_one_le_sum_z hC hcard.le hopt

end ClusterAllocation

/-! ### Proposition 3.3: Non-Negativity of Radii in the Relaxed Formulation -/

section RelaxedRadii

variable {ι κ H : Type*} [NormedAddCommGroup H]

/-- Feasibility predicate for the $R$-unconstrained relaxation of $\mathrm{(F_{MSVDD})}$ (omitting
constraints $R_j \ge 0$). -/
def IsMSVDDRelaxedFeasible [Fintype κ] (x : ι → H) (Δ : ι → ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ ξ i) ∧
  (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧
  (∀ i : ι, ∑ j : κ, z i j = 1) ∧
  (∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j))

lemma isMSVDDRelaxedFeasible_def [Fintype κ] (x : ι → H) (Δ : ι → ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsMSVDDRelaxedFeasible x Δ R c ξ z =
      ((∀ i : ι, 0 ≤ ξ i) ∧
        (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧
        (∀ i : ι, ∑ j : κ, z i j = 1) ∧
        (∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j))) := rfl

/-- Optimality predicate for the $R$-unconstrained relaxation of $\mathrm{(F_{MSVDD})}$ with
cluster-size lower bounds $\sum_{i \in N} z_{ij} \ge 1/C$. -/
def IsMSVDDRelaxedOptimal [Fintype ι] [Fintype κ] (x : ι → H) (Δ : ι → ℝ) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) : Prop :=
  (IsMSVDDRelaxedFeasible x Δ R c ξ z ∧ ∀ j : κ, 1 / C ≤ ∑ i : ι, z i j) ∧
    ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
      IsMSVDDRelaxedFeasible x Δ R' c' ξ' z' →
        (∀ j : κ, 1 / C ≤ ∑ i : ι, z' i j) →
        msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ'

lemma isMSVDDRelaxedOptimal_def [Fintype ι] [Fintype κ] (x : ι → H) (Δ : ι → ℝ) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsMSVDDRelaxedOptimal x Δ C R c ξ z =
      ((IsMSVDDRelaxedFeasible x Δ R c ξ z ∧ ∀ j : κ, 1 / C ≤ ∑ i : ι, z i j) ∧
        ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
          IsMSVDDRelaxedFeasible x Δ R' c' ξ' z' →
            (∀ j : κ, 1 / C ≤ ∑ i : ι, z' i j) →
            msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ') := rfl

/-- Unconstrained-allocation optimality predicate for the $R$-unconstrained relaxation of
$\mathrm{(F_{MSVDD})}$ (without cluster-size lower bounds $\sum_{i \in N} z_{ij} \ge 1/C$). -/
def IsMSVDDRelaxedUnconstrainedOptimal [Fintype ι] [Fintype κ] (x : ι → H) (Δ : ι → ℝ) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) : Prop :=
  IsMSVDDRelaxedFeasible x Δ R c ξ z ∧
    ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
      IsMSVDDRelaxedFeasible x Δ R' c' ξ' z' →
        msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ'

lemma isMSVDDRelaxedUnconstrainedOptimal_def [Fintype ι] [Fintype κ]
    (x : ι → H) (Δ : ι → ℝ) (C : ℝ) (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsMSVDDRelaxedUnconstrainedOptimal x Δ C R c ξ z =
      (IsMSVDDRelaxedFeasible x Δ R c ξ z ∧
        ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
          IsMSVDDRelaxedFeasible x Δ R' c' ξ' z' →
            msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ') := rfl

private lemma mem_convexHull_of_relaxed_opt_aux [InnerProductSpace ℝ H] [Fintype ι] [Nonempty ι]
    [Fintype κ] {x : ι → H} {Δ : ι → ℝ} {C : ℝ}
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hfeas : IsMSVDDRelaxedFeasible x Δ R c ξ z)
    (hmin : ∀ (R' : κ → ℝ) (c' : κ → H),
      IsMSVDDRelaxedFeasible x Δ R' c' ξ z → msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ)
    (j₀ : κ) :
    c j₀ ∈ convexHull ℝ (Set.range x) := by
  classical
  by_contra hcj₀
  obtain ⟨p, hp_hull, hpsq⟩ := exists_mem_convexHull_norm_sub_sq_add_le x (c j₀)
  have hpne : p - c j₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hcj₀ (h ▸ hp_hull)
  set δ : ℝ := ‖p - c j₀‖ ^ 2
  have hδ : 0 < δ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hpne)
  rcases hfeas with ⟨hξ, hzbin, hzsum, hball⟩
  let R' : κ → ℝ := Function.update R j₀ (R j₀ - δ)
  let c' : κ → H := Function.update c j₀ p
  have hfeas' : IsMSVDDRelaxedFeasible x Δ R' c' ξ z := by
    refine ⟨hξ, hzbin, hzsum, fun i j ↦ ?_⟩
    by_cases hj : j = j₀
    · subst hj
      simp only [R', c', Function.update_self]
      linarith [hpsq i, hball i j]
    · simp only [R', c', Function.update_of_ne hj]
      exact hball i j
  have hobj_lt : msvddPrimalObj C R' ξ < msvddPrimalObj C R ξ := by
    rw [msvddPrimalObj_def, msvddPrimalObj_def]
    have hsum : ∑ j : κ, R' j < ∑ j : κ, R j := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · by_cases hj : j = j₀
        · subst hj; simp only [R', Function.update_self]; linarith
        · simp [R', hj]
      · simp only [R', Function.update_self]; linarith
    linarith
  linarith [hmin R' c' hfeas']

/-- Every center $\bar{\mathbf{c}}_{j_0}$ in an optimal solution of the $R$-unconstrained
relaxation `IsMSVDDRelaxedOptimal` lies in `convexHull ℝ (Set.range x)`. -/
theorem mem_convexHull_of_isMSVDDRelaxedOptimal [InnerProductSpace ℝ H] [Fintype ι] [Nonempty ι]
    [Fintype κ] {x : ι → H} {Δ : ι → ℝ} {C : ℝ}
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedOptimal x Δ C R c ξ z) (j₀ : κ) :
    c j₀ ∈ convexHull ℝ (Set.range x) :=
  mem_convexHull_of_relaxed_opt_aux hopt.1.1
    (fun R' c' hfeas' ↦ hopt.2 R' c' ξ z hfeas' hopt.1.2) j₀

/-- Every center $\bar{\mathbf{c}}_{j_0}$ in an optimal solution of
`IsMSVDDRelaxedUnconstrainedOptimal` lies in `convexHull ℝ (Set.range x)`. -/
theorem mem_convexHull_of_isMSVDDRelaxedUnconstrainedOptimal [InnerProductSpace ℝ H] [Fintype ι]
    [Nonempty ι] [Fintype κ] {x : ι → H} {Δ : ι → ℝ} {C : ℝ}
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedUnconstrainedOptimal x Δ C R c ξ z) (j₀ : κ) :
    c j₀ ∈ convexHull ℝ (Set.range x) :=
  mem_convexHull_of_relaxed_opt_aux hopt.1 (fun R' c' hfeas' ↦ hopt.2 R' c' ξ z hfeas') j₀

private lemma simultaneous_relaxed_radius_shift [Fintype ι] [Fintype κ] {x : ι → H} {Δ : ι → ℝ}
    {C : ℝ} (hC : 0 < C) {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hfeas : IsMSVDDRelaxedFeasible x Δ R c ξ z)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ Δ i)
    (hminC : ∀ j : κ, 1 / C ≤ ∑ i : ι, z i j) :
    let R' : κ → ℝ := fun j ↦ max 0 (R j)
    let ξ' : ι → ℝ := fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j
    IsMSVDDRelaxedFeasible x Δ R' c ξ' z ∧
      msvddPrimalObj C R' ξ' - msvddPrimalObj C R ξ =
        ∑ j : κ, min 0 (R j) * (C * (∑ i : ι, z i j) - 1) ∧
      msvddPrimalObj C R' ξ' ≤ msvddPrimalObj C R ξ := by
  classical
  rcases hfeas with ⟨hξ, hzbin, hzsum, hball⟩
  dsimp only
  have hex_j : ∀ i : ι, ∃ j₀ : κ, z i j₀ = 1 := by
    intro i
    by_contra! hall
    have h0 : ∀ j ∈ (Finset.univ : Finset κ), z i j = 0 := fun j _ ↦
      (hzbin i j).resolve_right (hall j)
    linarith [Finset.sum_eq_zero h0, hzsum i]
  have hsum_single : ∀ i : ι, ∀ j₂ : κ, z i j₂ = 1 →
      ∑ j : κ, min 0 (R j) * z i j = min 0 (R j₂) := by
    intro i j₂ hz1
    rw [Finset.sum_eq_single j₂]
    · rw [hz1, mul_one]
    · intro j _ hjne
      have hz0 : z i j = 0 := by
        rcases hzbin i j with h0 | h1
        · exact h0
        · exfalso
          have hle : z i j₂ + z i j ≤ ∑ k : κ, z i k :=
            Finset.add_le_sum (fun k _ ↦ z_nonneg_of_bin hzbin i k)
              (Finset.mem_univ j₂) (Finset.mem_univ j) (Ne.symm hjne)
          linarith [hzsum i]
      rw [hz0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j₂) hnot
  have hξ'_nn : ∀ i : ι, 0 ≤ ξ i + ∑ j : κ, min 0 (R j) * z i j := by
    intro i
    obtain ⟨j₁, hz1⟩ := hex_j i
    rw [hsum_single i j₁ hz1]
    rcases le_total 0 (R j₁) with hR0 | hR0
    · rw [min_eq_left hR0, add_zero]; exact hξ i
    · rw [min_eq_right hR0]
      have hb := hball i j₁
      rw [hz1, sub_self, mul_zero, add_zero] at hb
      linarith [sq_nonneg ‖x i - c j₁‖]
  have hfeas' : IsMSVDDRelaxedFeasible x Δ (fun j ↦ max 0 (R j)) c
      (fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j) z := by
    refine ⟨hξ'_nn, hzbin, hzsum, fun i j ↦ ?_⟩
    dsimp only
    rcases hzbin i j with hz0 | hz1
    · rw [hz0, sub_zero, mul_one]
      have h0 : 0 ≤ max 0 (R j) := le_max_left _ _
      have h1 : 0 ≤ ξ i + ∑ k : κ, min 0 (R k) * z i k := hξ'_nn i
      linarith [hbigM i j]
    · rw [hz1, sub_self, mul_zero, add_zero, hsum_single i j hz1]
      have hmaxmin : max 0 (R j) + min 0 (R j) = 0 + R j := max_add_min 0 (R j)
      have hb := hball i j
      rw [hz1, sub_self, mul_zero, add_zero] at hb
      linarith
  have hdiff : msvddPrimalObj C (fun j ↦ max 0 (R j))
      (fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j) - msvddPrimalObj C R ξ =
      ∑ j : κ, min 0 (R j) * (C * (∑ i : ι, z i j) - 1) := by
    rw [msvddPrimalObj_def, msvddPrimalObj_def]
    have hR_part : ∑ j : κ, max 0 (R j) - ∑ j : κ, R j = -∑ j : κ, min 0 (R j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmm := max_add_min 0 (R j)
      linarith
    have hξ_part :
        ∑ i : ι, C * (ξ i + ∑ j : κ, min 0 (R j) * z i j) - ∑ i : ι, C * ξ i =
          ∑ j : κ, min 0 (R j) * (C * ∑ i : ι, z i j) := by
      rw [← Finset.sum_sub_distrib]
      have h1 :
          ∑ i : ι, (C * (ξ i + ∑ j : κ, min 0 (R j) * z i j) - C * ξ i) =
            ∑ i : ι, ∑ j : κ, min 0 (R j) * (C * z i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_add, add_sub_cancel_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [← Finset.mul_sum]
    calc
      (∑ j : κ, max 0 (R j) + ∑ i : ι, C * (ξ i + ∑ j : κ, min 0 (R j) * z i j)) -
          (∑ j : κ, R j + ∑ i : ι, C * ξ i) =
        (∑ j : κ, max 0 (R j) - ∑ j : κ, R j) +
          (∑ i : ι, C * (ξ i + ∑ j : κ, min 0 (R j) * z i j) - ∑ i : ι, C * ξ i) := by ring
      _ = -∑ j : κ, min 0 (R j) + ∑ j : κ, min 0 (R j) * (C * ∑ i : ι, z i j) := by
        rw [hR_part, hξ_part]
      _ = ∑ j : κ, min 0 (R j) * (C * ∑ i : ι, z i j - 1) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hle : msvddPrimalObj C (fun j ↦ max 0 (R j))
      (fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j) ≤ msvddPrimalObj C R ξ := by
    have hnonpos : ∑ j : κ, min 0 (R j) * (C * (∑ i : ι, z i j) - 1) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hm0 : min 0 (R j) ≤ 0 := min_le_left _ _
      have hc0 : 0 ≤ C * (∑ i : ι, z i j) - 1 := by
        have h1 : 1 ≤ C * ∑ i : ι, z i j := by
          have := (div_le_iff₀' hC).mp (hminC j)
          linarith
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hm0 hc0
    linarith
  exact ⟨hfeas', hdiff, hle⟩

private lemma radius_nonneg_of_relaxed_opt_aux [Fintype ι] [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hfeas : IsMSVDDRelaxedFeasible x Δ R c ξ z)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ Δ i)
    (hminC : ∀ j : κ, 1 / C ≤ ∑ i : ι, z i j)
    (hmin : IsMSVDDRelaxedFeasible x Δ (fun j ↦ max 0 (R j)) c
        (fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j) z →
      msvddPrimalObj C R ξ ≤
        msvddPrimalObj C (fun j ↦ max 0 (R j))
          (fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j))
    {j₀ : κ} (hgt : 1 / C < ∑ i : ι, z i j₀) :
    0 ≤ R j₀ := by
  by_contra! hRneg
  obtain ⟨hfeas', hdiff, _⟩ := simultaneous_relaxed_radius_shift hC hfeas hbigM hminC
  have hlt : ∑ j : κ, min 0 (R j) * (C * (∑ i : ι, z i j) - 1) < 0 := by
    have hzero : ∑ _j : κ, (0 : ℝ) = 0 := Finset.sum_const_zero
    calc
      ∑ j : κ, min 0 (R j) * (C * (∑ i : ι, z i j) - 1) < ∑ _j : κ, (0 : ℝ) := by
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
        · have hm0 : min 0 (R j) ≤ 0 := min_le_left _ _
          have hc0 : 0 ≤ C * (∑ i : ι, z i j) - 1 := by
            have h1 : 1 ≤ C * ∑ i : ι, z i j := by
              have := (div_le_iff₀' hC).mp (hminC j)
              linarith
            linarith
          exact mul_nonpos_of_nonpos_of_nonneg hm0 hc0
        · have hm_neg : min 0 (R j₀) < 0 := by rwa [min_eq_right hRneg.le]
          have hc_pos : 0 < C * (∑ i : ι, z i j₀) - 1 := by
            have h1 : 1 < C * ∑ i : ι, z i j₀ := by
              have := (div_lt_iff₀' hC).mp hgt
              linarith
            linarith
          exact mul_neg_of_neg_of_pos hm_neg hc_pos
      _ = 0 := hzero
  have hobj_lt : msvddPrimalObj C (fun j ↦ max 0 (R j))
      (fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j) < msvddPrimalObj C R ξ := by
    linarith
  linarith [hmin hfeas']

/-- If $C > 0$ and $\Delta_i$ bounds $\|\mathbf{x}_i - \bar{\mathbf{c}}_j\|^2$ in an optimal
solution of the $R$-unconstrained relaxation `IsMSVDDRelaxedOptimal`, then any hypersphere $j_0$
with strict allocation $\sum_{i \in N} \bar{z}_{i j_0} > 1/C$ satisfies $\bar{R}_{j_0} \ge 0$. -/
theorem radius_nonneg_of_isMSVDDRelaxedOptimal_of_gt [Fintype ι] [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedOptimal x Δ C R c ξ z)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ Δ i)
    {j₀ : κ} (hgt : 1 / C < ∑ i : ι, z i j₀) :
    0 ≤ R j₀ :=
  radius_nonneg_of_relaxed_opt_aux hC hopt.1.1 hbigM hopt.1.2
    (fun hfeas' ↦ hopt.2 _ _ _ _ hfeas' hopt.1.2) hgt

/-- If $C > 0$ in an optimal solution of `IsMSVDDRelaxedOptimal` with big-$M$ bounds `msvddBigM x`,
then any hypersphere $j_0$ with strict allocation $\sum_{i \in N} \bar{z}_{i j_0} > 1/C$
satisfies $\bar{R}_{j_0} \ge 0$ without any external big-$M$ hypothesis. -/
theorem radius_nonneg_of_isMSVDDRelaxedOptimal_of_gt_msvddBigM [InnerProductSpace ℝ H]
    [Fintype ι] [Fintype κ] {x : ι → H} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedOptimal x (msvddBigM x) C R c ξ z)
    {j₀ : κ} (hgt : 1 / C < ∑ i : ι, z i j₀) :
    0 ≤ R j₀ := by
  have : Nonempty ι := by
    by_contra! hempty
    have hsum0 : ∑ i : ι, z i j₀ = 0 := by simp
    linarith [one_div_pos.mpr hC]
  exact radius_nonneg_of_isMSVDDRelaxedOptimal_of_gt hC hopt
    (fun i j ↦ norm_sub_sq_le_msvddBigM_of_mem_convexHull x i
      (mem_convexHull_of_isMSVDDRelaxedOptimal hopt j))
    hgt

/-- Whenever $C > 0$ and $\Delta_i$ bounds $\|\mathbf{x}_i - \bar{\mathbf{c}}_j\|^2$ in an optimal
solution of `IsMSVDDRelaxedOptimal`, there exists an optimal solution $(\hat{\mathbf{R}},
\bar{\mathbf{c}}, \hat{\boldsymbol{\xi}}, \bar{\mathbf{z}})$ with $\hat{R}_j \ge 0$ for all
$j \in P$, and in particular $\hat{R}_{j_0} = 0$ whenever $\bar{R}_{j_0} \le 0$. -/
theorem exists_isMSVDDRelaxedOptimal_radius_eq_zero [Fintype ι] [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedOptimal x Δ C R c ξ z)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ Δ i)
    {j₀ : κ} (hRnonpos : R j₀ ≤ 0) :
    ∃ (R' : κ → ℝ) (ξ' : ι → ℝ),
      IsMSVDDRelaxedOptimal x Δ C R' c ξ' z ∧ (∀ j : κ, 0 ≤ R' j) ∧ R' j₀ = 0 := by
  obtain ⟨hfeas', _, hle⟩ := simultaneous_relaxed_radius_shift hC hopt.1.1 hbigM hopt.1.2
  refine ⟨fun j ↦ max 0 (R j), fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j,
    ⟨⟨hfeas', hopt.1.2⟩,
      fun R'' c'' ξ'' z'' hfeas'' hzC'' ↦ hle.trans (hopt.2 R'' c'' ξ'' z'' hfeas'' hzC'')⟩,
    fun j ↦ le_max_left _ _, max_eq_left hRnonpos⟩

/-- Whenever $C > 0$ in an optimal solution of `IsMSVDDRelaxedOptimal` with big-$M$ bounds
`msvddBigM x` and $\bar{R}_{j_0} \le 0$, there exists an optimal solution $(\hat{\mathbf{R}},
\bar{\mathbf{c}}, \hat{\boldsymbol{\xi}}, \bar{\mathbf{z}})$ with $\hat{R}_j \ge 0$ for all
$j \in P$ and $\hat{R}_{j_0} = 0$ without any external big-$M$ hypothesis. -/
theorem exists_isMSVDDRelaxedOptimal_radius_eq_zero_msvddBigM [InnerProductSpace ℝ H]
    [Fintype ι] [Fintype κ] {x : ι → H} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedOptimal x (msvddBigM x) C R c ξ z)
    {j₀ : κ} (hRnonpos : R j₀ ≤ 0) :
    ∃ (R' : κ → ℝ) (ξ' : ι → ℝ),
      IsMSVDDRelaxedOptimal x (msvddBigM x) C R' c ξ' z ∧
        (∀ j : κ, 0 ≤ R' j) ∧ R' j₀ = 0 := by
  have : Nonempty ι := by
    by_contra! hempty
    have hsum0 : ∑ i : ι, z i j₀ = 0 := by simp
    linarith [one_div_pos.mpr hC, hopt.1.2 j₀]
  exact exists_isMSVDDRelaxedOptimal_radius_eq_zero hC hopt
    (fun i j ↦ norm_sub_sq_le_msvddBigM_of_mem_convexHull x i
      (mem_convexHull_of_isMSVDDRelaxedOptimal hopt j))
    hRnonpos

/-- Whenever $C > 0$, $\Delta_i$ bounds $\|\mathbf{x}_i - \bar{\mathbf{c}}_j\|^2$, and
$\sum_{i \in N} \bar{z}_{i j_0} = 1/C$ in an optimal solution of `IsMSVDDRelaxedOptimal` (for any
sign of $\bar{R}_{j_0}$), there exists an optimal solution $(\hat{\mathbf{R}}, \bar{\mathbf{c}},
\hat{\boldsymbol{\xi}}, \bar{\mathbf{z}})$ with $\hat{R}_j \ge 0$ for all $j \in P$ and
$\hat{R}_{j_0} = 0$. -/
theorem exists_isMSVDDRelaxedOptimal_radius_eq_zero_of_eq [Fintype ι] [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedOptimal x Δ C R c ξ z)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ Δ i)
    {j₀ : κ} (heq : ∑ i : ι, z i j₀ = 1 / C) :
    ∃ (R' : κ → ℝ) (ξ' : ι → ℝ),
      IsMSVDDRelaxedOptimal x Δ C R' c ξ' z ∧ (∀ j : κ, 0 ≤ R' j) ∧ R' j₀ = 0 := by
  classical
  rcases le_total (R j₀) 0 with hRnonpos | hRnonneg
  · exact exists_isMSVDDRelaxedOptimal_radius_eq_zero hC hopt hbigM hRnonpos
  · rcases hopt with ⟨⟨⟨hξ, hzbin, hzsum, hball⟩, hzC⟩, hmin⟩
    let R₁ : κ → ℝ := Function.update R j₀ 0
    let ξ₁ : ι → ℝ := fun i ↦ ξ i + R j₀ * z i j₀
    have hfeas₁ : IsMSVDDRelaxedFeasible x Δ R₁ c ξ₁ z := by
      refine ⟨fun i ↦ add_nonneg (hξ i) (mul_nonneg hRnonneg (z_nonneg_of_bin hzbin i j₀)),
        hzbin, hzsum, fun i j ↦ ?_⟩
      by_cases hj : j = j₀
      · subst hj
        simp only [R₁, Function.update_self]
        dsimp only [ξ₁]
        rcases hzbin i j with hz0 | hz1
        · rw [hz0, mul_zero, add_zero, sub_zero, mul_one]
          have h1 : 0 ≤ ξ i := hξ i
          linarith [hbigM i j]
        · rw [hz1, mul_one, sub_self, mul_zero, add_zero]
          have hb := hball i j
          rw [hz1, sub_self, mul_zero, add_zero] at hb
          linarith
      · simp only [R₁, Function.update_of_ne hj]
        have hle : ξ i ≤ ξ i + R j₀ * z i j₀ :=
          le_add_of_nonneg_right (mul_nonneg hRnonneg (z_nonneg_of_bin hzbin i j₀))
        linarith [hball i j]
    have hobj₁ : msvddPrimalObj C R₁ ξ₁ = msvddPrimalObj C R ξ := by
      rw [msvddPrimalObj_def, msvddPrimalObj_def]
      have hR_sum : ∑ j : κ, R₁ j = ∑ j : κ, R j - R j₀ := by
        rw [← Finset.add_sum_erase _ R₁ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ R (Finset.mem_univ j₀)]
        simp only [R₁, Function.update_self, zero_add]
        have herase : ∑ j ∈ Finset.univ.erase j₀, Function.update R j₀ 0 j =
            ∑ j ∈ Finset.univ.erase j₀, R j :=
          Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hj) 0 R
        rw [herase]
        ring
      have hξ_sum : ∑ i : ι, C * (ξ i + R j₀ * z i j₀) = ∑ i : ι, C * ξ i + R j₀ := by
        have h1 : ∑ i : ι, C * (ξ i + R j₀ * z i j₀) =
            ∑ i : ι, C * ξ i + R j₀ * (C * ∑ i : ι, z i j₀) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1, heq, mul_one_div_cancel hC.ne', mul_one]
      linarith
    have hopt₁ : IsMSVDDRelaxedOptimal x Δ C R₁ c ξ₁ z :=
      ⟨⟨hfeas₁, hzC⟩, fun R'' c'' ξ'' z'' hfeas'' hzC'' ↦
        hobj₁.le.trans (hmin R'' c'' ξ'' z'' hfeas'' hzC'')⟩
    exact exists_isMSVDDRelaxedOptimal_radius_eq_zero hC hopt₁ hbigM (by simp [R₁])

/-- Whenever $C > 0$ and $\sum_{i \in N} \bar{z}_{i j_0} = 1/C$ in an optimal solution of
`IsMSVDDRelaxedOptimal` with big-$M$ bounds `msvddBigM x` (for any sign of $\bar{R}_{j_0}$),
there exists an optimal solution $(\hat{\mathbf{R}}, \bar{\mathbf{c}}, \hat{\boldsymbol{\xi}},
\bar{\mathbf{z}})$ with $\hat{R}_j \ge 0$ for all $j \in P$ and $\hat{R}_{j_0} = 0$ without any
external big-$M$ hypothesis. -/
theorem exists_isMSVDDRelaxedOptimal_radius_eq_zero_of_eq_msvddBigM [InnerProductSpace ℝ H]
    [Fintype ι] [Fintype κ] {x : ι → H} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedOptimal x (msvddBigM x) C R c ξ z)
    {j₀ : κ} (heq : ∑ i : ι, z i j₀ = 1 / C) :
    ∃ (R' : κ → ℝ) (ξ' : ι → ℝ),
      IsMSVDDRelaxedOptimal x (msvddBigM x) C R' c ξ' z ∧
        (∀ j : κ, 0 ≤ R' j) ∧ R' j₀ = 0 := by
  have : Nonempty ι := by
    by_contra! hempty
    have hsum0 : ∑ i : ι, z i j₀ = 0 := by simp
    linarith [one_div_pos.mpr hC]
  exact exists_isMSVDDRelaxedOptimal_radius_eq_zero_of_eq hC hopt
    (fun i j ↦ norm_sub_sq_le_msvddBigM_of_mem_convexHull x i
      (mem_convexHull_of_isMSVDDRelaxedOptimal hopt j))
    heq

/-- Unconstrained-allocation counterpart of `radius_nonneg_of_isMSVDDRelaxedOptimal_of_gt` for
`IsMSVDDRelaxedUnconstrainedOptimal`. -/
theorem radius_nonneg_of_isMSVDDRelaxedUnconstrainedOptimal_of_gt [Fintype ι] [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedUnconstrainedOptimal x Δ C R c ξ z)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ Δ i)
    (hminC : ∀ j : κ, 1 / C ≤ ∑ i : ι, z i j)
    {j₀ : κ} (hgt : 1 / C < ∑ i : ι, z i j₀) :
    0 ≤ R j₀ :=
  radius_nonneg_of_relaxed_opt_aux hC hopt.1 hbigM hminC (fun hfeas' ↦ hopt.2 _ _ _ _ hfeas') hgt

/-- Unconstrained-allocation counterpart of `exists_isMSVDDRelaxedOptimal_radius_eq_zero` for
`IsMSVDDRelaxedUnconstrainedOptimal`. -/
theorem exists_isMSVDDRelaxedUnconstrainedOptimal_radius_eq_zero [Fintype ι] [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsMSVDDRelaxedUnconstrainedOptimal x Δ C R c ξ z)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ Δ i)
    (hminC : ∀ j : κ, 1 / C ≤ ∑ i : ι, z i j)
    {j₀ : κ} (hRnonpos : R j₀ ≤ 0) :
    ∃ (R' : κ → ℝ) (ξ' : ι → ℝ),
      IsMSVDDRelaxedUnconstrainedOptimal x Δ C R' c ξ' z ∧
        (∀ j : κ, 0 ≤ R' j) ∧ R' j₀ = 0 := by
  obtain ⟨hfeas', _, hle⟩ := simultaneous_relaxed_radius_shift hC hopt.1 hbigM hminC
  refine ⟨fun j ↦ max 0 (R j), fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j,
    ⟨hfeas', fun R'' c'' ξ'' z'' hfeas'' ↦ hle.trans (hopt.2 R'' c'' ξ'' z'' hfeas'')⟩,
    fun j ↦ le_max_left _ _, max_eq_left hRnonpos⟩

end RelaxedRadii

end Papers.arxiv_2507_11106
