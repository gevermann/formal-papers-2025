module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuliang Bai, Rui Li, Shuang Liu, Xin Lai,
   "Ricci Flow on Weighted Digraphs with Balancing Factor", arXiv:2509.19989v1,
   https://arxiv.org/abs/2509.19989v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2509_19989.Preliminaries

/-!
# Balancing Transition Kernels, Lazy Random Walks, Laplacian, and Optimal Transport

This module formalizes Section 3.1 and the optimal-transport portion of Section 3.2 of Bai, Li,
Liu, and Lai (*Ricci Flow on Weighted Digraphs with Balancing Factor*, `arXiv:2509.19989v1`):

1. **Probability distributions and node-wise balancing transition kernels**
   (`ProbabilityTheory.IsProbDist`, `outProbKernel`, `inProbKernel`, `balancingProbKernel`,
   `degRatioBalance`), including exact support characterizations, row stochasticity,
   positive-scaling invariance, and the uniform $\ell^1$ Lipschitz estimate in edge weights used in
   Theorem 4.2.
2. **Lazy random walks and directed Laplace operator** (`lazyProbDist`, `lazyProbPMF`,
   `laplaceOp`, `negLaplaceOp`), boundedness, continuity, and the expectation identity relating
   $\mu_x^\alpha$ to $\Delta f(x)$.
3. **Directed $1$-Wasserstein optimal transport** (`MeasureTheory.IsDiscreteCoupling`,
   `wassersteinDist`, `probWassersteinDist`), primal attainment, Kantorovich–Rubinstein duality,
   and joint convexity.

## Main declarations

- `Papers.arxiv_2509_19989.outProbKernel`, `Papers.arxiv_2509_19989.inProbKernel`,
  `Papers.arxiv_2509_19989.balancingProbKernel`, `Papers.arxiv_2509_19989.degRatioBalance`
- `Papers.arxiv_2509_19989.support_outProbKernel`,
  `Papers.arxiv_2509_19989.support_inProbKernel`,
  `Papers.arxiv_2509_19989.support_balancingProbKernel_of_mem_Ioo`,
  `Papers.arxiv_2509_19989.sum_balancingProbKernel_eq_one`,
  `Papers.arxiv_2509_19989.sum_abs_balancingProbKernel_sub_le`
- `Papers.arxiv_2509_19989.lazyProbDist`, `Papers.arxiv_2509_19989.lazyProbPMF`,
  `Papers.arxiv_2509_19989.laplaceOp`, `Papers.arxiv_2509_19989.negLaplaceOp`,
  `Papers.arxiv_2509_19989.sum_mul_lazyProbDist_eq`
- `Papers.arxiv_2509_19989.wassersteinDist`,
  `Papers.arxiv_2509_19989.probWassersteinDist`,
  `Papers.arxiv_2509_19989.probWassersteinDist_eq_dual`,
  `Papers.arxiv_2509_19989.probWassersteinDist_convex`

## Source correspondence

- Section 3.1 (`\label{sec:directed_curvature}`, Definitions 3.1, 3.4, 3.5, Remarks 3.2, 3.3),
  Section 3.2 (Definition 3.6, Lemma 3.7), and Section 4 (Proof of Theorem 4.2, kernel Lipschitz
  bound) of `arXiv:2509.19989v1`.

## Formalization Notes

In Definition 3.1, the concluding sentence prints $\mathrm{supp}\,\mathcal{P}'(x, \cdot) =
\mathcal{N}(x)$ (with a prime typo for $\mathcal{P}$). For positive weights,
$\mathrm{supp}\,\mathcal{P}(x, \cdot) = \mathcal{N}(x)$ holds whenever $\beta(x) \in (0, 1)$
(`support_balancingProbKernel_of_mem_Ioo`), whereas at the boundary values $\beta(x) \in \{0, 1\}$
on a vertex with distinct nonempty in- and out-neighborhoods, the support reduces to
$\mathcal{N}^{\mathrm{in}}(x)$ or $\mathcal{N}^{\mathrm{out}}(x)$
(`support_balancingProbKernel_zero`, `support_balancingProbKernel_one`).
-/

public section

open Digraph Filter Finset Function MeasureTheory ProbabilityTheory Relation Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2509_19989

/-! ### 1. Probability Distributions on Finite Vertex Sets -/

section ProbDist

variable {V : Type*} [Fintype V]

private noncomputable def pmfOfSimplex (x₀ : V) (p : V → ℝ) : PMF V :=
  if h : (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 then
    PMF.ofFintype (fun z ↦ ENNReal.ofReal (p z)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ h.1 z, h.2, ENNReal.ofReal_one]
  else
    PMF.pure x₀

private theorem pmfOfSimplex_apply {x₀ : V} {p : V → ℝ}
    (hp : (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1) (z : V) :
    (pmfOfSimplex x₀ p z).toReal = p z := by
  simp [pmfOfSimplex, hp]

end ProbDist

/-! ### 2. Balancing Probability Transition Kernels -/

section TransitionKernels

variable {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]

/-- Total outgoing edge weight `∑_{u ∈ 𝒩^{out}(x)} w_{xu}` from vertex `x`. -/
noncomputable def outWeightSum (w : V → V → ℝ) (x : V) : ℝ :=
  ∑ u ∈ outNeighbors D x, w x u

/-- Definitional unfolding of `outWeightSum`. -/
theorem outWeightSum_def (w : V → V → ℝ) (x : V) :
    outWeightSum D w x = ∑ u ∈ outNeighbors D x, w x u := by rfl

/-- Total incoming edge weight `∑_{u ∈ 𝒩^{in}(x)} w_{ux}` into vertex `x`. -/
noncomputable def inWeightSum (w : V → V → ℝ) (x : V) : ℝ :=
  ∑ u ∈ inNeighbors D x, w u x

/-- Definitional unfolding of `inWeightSum`. -/
theorem inWeightSum_def (w : V → V → ℝ) (x : V) :
    inWeightSum D w x = ∑ u ∈ inNeighbors D x, w u x := by rfl

/-- Out-neighbor probability transition kernel `P(x, z)` on a weighted digraph `D`. -/
noncomputable def outProbKernel (w : V → V → ℝ) (x z : V) : ℝ :=
  if D.Adj x z then w x z / outWeightSum D w x else 0

/-- Definitional unfolding of `outProbKernel`. -/
theorem outProbKernel_def (w : V → V → ℝ) (x z : V) :
    outProbKernel D w x z = if D.Adj x z then w x z / outWeightSum D w x else 0 := by rfl

/-- In-neighbor probability transition kernel `P'(x, z)` on a weighted digraph `D`. -/
noncomputable def inProbKernel (w : V → V → ℝ) (x z : V) : ℝ :=
  if D.Adj z x then w z x / inWeightSum D w x else 0

/-- Definitional unfolding of `inProbKernel`. -/
theorem inProbKernel_def (w : V → V → ℝ) (x z : V) :
    inProbKernel D w x z = if D.Adj z x then w z x / inWeightSum D w x else 0 := by rfl

/-- Balancing probability transition kernel `𝒫(x, z)` with node-wise balancing factor `β`. -/
noncomputable def balancingProbKernel (w : V → V → ℝ) (β : V → ℝ) (x z : V) : ℝ :=
  if ¬ (inNeighbors D x).Nonempty ∧ (outNeighbors D x).Nonempty then
    outProbKernel D w x z
  else if (inNeighbors D x).Nonempty ∧ ¬ (outNeighbors D x).Nonempty then
    inProbKernel D w x z
  else
    β x * outProbKernel D w x z + (1 - β x) * inProbKernel D w x z

/-- Definitional unfolding of `balancingProbKernel`. -/
theorem balancingProbKernel_def (w : V → V → ℝ) (β : V → ℝ) (x z : V) :
    balancingProbKernel D w β x z =
      if ¬ (inNeighbors D x).Nonempty ∧ (outNeighbors D x).Nonempty then
        outProbKernel D w x z
      else if (inNeighbors D x).Nonempty ∧ ¬ (outNeighbors D x).Nonempty then
        inProbKernel D w x z
      else
        β x * outProbKernel D w x z + (1 - β x) * inProbKernel D w x z := by rfl

/-- Degree-ratio balancing factor `β(x) = deg^{out}_x / deg_x` (using `Digraph.outDegree`). -/
noncomputable def degRatioBalance (x : V) : ℝ := (D.outDegree x : ℝ) / (degree D x : ℝ)

/-- Definitional unfolding of `degRatioBalance`. -/
theorem degRatioBalance_def (x : V) :
    degRatioBalance D x = (D.outDegree x : ℝ) / (degree D x : ℝ) := by rfl

/-- The degree-ratio balancing factor `degRatioBalance D x` lies in `[0, 1]` for all `x`. -/
theorem degRatioBalance_mem_Icc (x : V) : degRatioBalance D x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [degRatioBalance_def]
  refine ⟨by positivity, ?_⟩
  have hle : D.outDegree x ≤ degree D x := by
    rw [← card_outNeighbors_eq_outDegree D x, degree_def]
    exact Finset.card_le_card fun z hz ↦
      (mem_neighbors_iff D x z).2 (Or.inr ((mem_outNeighbors_iff D x z).1 hz))
  by_cases hdeg : degree D x = 0
  · simp [hdeg, Nat.eq_zero_of_le_zero (hdeg ▸ hle)]
  · exact (div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hdeg))).2 (Nat.cast_le.2 hle)

/-- When `inNeighbors D x = ∅` and `outNeighbors D x` is nonempty, `balancingProbKernel` equals
`outProbKernel`. -/
theorem balancingProbKernel_eq_outProbKernel_of_inNeighbors_eq_empty (w : V → V → ℝ) (β : V → ℝ)
    {x : V} (hin : inNeighbors D x = ∅) (hout : (outNeighbors D x).Nonempty) (z : V) :
    balancingProbKernel D w β x z = outProbKernel D w x z := by
  simp [balancingProbKernel_def, hin, hout]

/-- When `inNeighbors D x` is nonempty and `outNeighbors D x = ∅`, `balancingProbKernel` equals
`inProbKernel`. -/
theorem balancingProbKernel_eq_inProbKernel_of_outNeighbors_eq_empty (w : V → V → ℝ) (β : V → ℝ)
    {x : V} (hin : (inNeighbors D x).Nonempty) (hout : outNeighbors D x = ∅) (z : V) :
    balancingProbKernel D w β x z = inProbKernel D w x z := by
  simp [balancingProbKernel_def, hin, hout]

/-- When `x` has both incoming and outgoing arcs, `balancingProbKernel` equals
`β x * outProbKernel D w x z + (1 - β x) * inProbKernel D w x z`. -/
theorem balancingProbKernel_eq_of_nonempty (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hin : (inNeighbors D x).Nonempty) (hout : (outNeighbors D x).Nonempty) (z : V) :
    balancingProbKernel D w β x z =
      β x * outProbKernel D w x z + (1 - β x) * inProbKernel D w x z := by
  simp [balancingProbKernel_def, hin, hout]

/-- For any non-isolated vertex `x` (`degree D x ≠ 0`), `degRatioBalance D` unifies all three
cases of `balancingProbKernel` into `β(x) * P(x, z) + (1 - β(x)) * P'(x, z)`. -/
theorem balancingProbKernel_degRatio_eq (w : V → V → ℝ) {x : V} (hx : degree D x ≠ 0) (z : V) :
    balancingProbKernel D w (degRatioBalance D) x z =
      degRatioBalance D x * outProbKernel D w x z +
        (1 - degRatioBalance D x) * inProbKernel D w x z := by
  classical
  have hdeg_pos : (0 : ℝ) < degree D x := Nat.cast_pos.2 (Nat.pos_of_ne_zero hx)
  have hne_nb : (neighbors D x).Nonempty := Finset.card_ne_zero.1 (degree_def D x ▸ hx)
  by_cases hin : inNeighbors D x = ∅ <;> by_cases hout : outNeighbors D x = ∅
  · rw [neighbors_eq_union D x, hin, hout, Finset.empty_union] at hne_nb
    exact (Finset.not_nonempty_empty hne_nb).elim
  · have hker := balancingProbKernel_eq_outProbKernel_of_inNeighbors_eq_empty D w
      (degRatioBalance D) hin (Finset.nonempty_iff_ne_empty.2 hout) z
    have hdeg_eq : (degree D x : ℝ) = (D.outDegree x : ℝ) := by
      rw [degree_def, ← card_outNeighbors_eq_outDegree D x, neighbors_eq_union D x, hin,
        Finset.empty_union]
    have hβ_one : degRatioBalance D x = 1 := by
      rw [degRatioBalance_def, ← hdeg_eq, div_self hdeg_pos.ne']
    rw [hker, hβ_one, one_mul, sub_self, zero_mul, add_zero]
  · have hker := balancingProbKernel_eq_inProbKernel_of_outNeighbors_eq_empty D w
      (degRatioBalance D) (Finset.nonempty_iff_ne_empty.2 hin) hout z
    have hβ_zero : degRatioBalance D x = 0 := by
      rw [degRatioBalance_def, ← card_outNeighbors_eq_outDegree D x, hout, Finset.card_empty,
        Nat.cast_zero, zero_div]
    rw [hker, hβ_zero, zero_mul, sub_zero, one_mul, zero_add]
  · exact balancingProbKernel_eq_of_nonempty D w (degRatioBalance D)
      (Finset.nonempty_iff_ne_empty.2 hin) (Finset.nonempty_iff_ne_empty.2 hout) z

/-- When `inNeighbors D x` and `outNeighbors D x` are disjoint and `degree D x ≠ 0`,
`1 - degRatioBalance D x = deg^{in}_x / deg_x`. -/
theorem one_sub_degRatioBalance_eq_of_disjoint {x : V} (hx : degree D x ≠ 0)
    (hdisj : Disjoint (inNeighbors D x) (outNeighbors D x)) :
    1 - degRatioBalance D x = (D.inDegree x : ℝ) / (degree D x : ℝ) := by
  classical
  have hdeg_ne : (degree D x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hx
  have hcard : degree D x = D.inDegree x + D.outDegree x := by
    rw [degree_def, ← card_inNeighbors_eq_inDegree D x, ← card_outNeighbors_eq_outDegree D x,
      neighbors_eq_union D x, Finset.card_union_of_disjoint hdisj]
  have hcardR : (degree D x : ℝ) = (D.inDegree x : ℝ) + (D.outDegree x : ℝ) := by
    exact_mod_cast hcard
  rw [degRatioBalance_def]; field_simp; linarith

/-- Disjoint-neighborhood degree-ratio formula
`𝒫(x, z) = (deg^{out}_x / deg_x) P(x, z) + (deg^{in}_x / deg_x) P'(x, z)`. -/
theorem balancingProbKernel_degRatio_eq_of_disjoint (w : V → V → ℝ) {x : V}
    (hdisj : Disjoint (inNeighbors D x) (outNeighbors D x)) (z : V) :
    balancingProbKernel D w (degRatioBalance D) x z =
      ((D.outDegree x : ℝ) / (degree D x : ℝ)) * outProbKernel D w x z +
        ((D.inDegree x : ℝ) / (degree D x : ℝ)) * inProbKernel D w x z := by
  by_cases hx : degree D x = 0
  · classical
    have hnb_empty : neighbors D x = ∅ := Finset.card_eq_zero.1 (degree_def D x ▸ hx)
    have hna : ¬ D.Adj z x ∧ ¬ D.Adj x z := by
      have hzmem : z ∉ neighbors D x := hnb_empty ▸ Finset.notMem_empty z
      simpa [mem_neighbors_iff, not_or] using hzmem
    simp [balancingProbKernel_def, outProbKernel_def, inProbKernel_def, hna.1, hna.2]
  · rw [balancingProbKernel_degRatio_eq D w hx z,
      one_sub_degRatioBalance_eq_of_disjoint D hx hdisj, degRatioBalance_def]

/-- On a strongly connected digraph, `balancingProbKernel` takes the convex-combination form
`β(x) * P(x, z) + (1 - β(x)) * P'(x, z)` at every vertex `x`. -/
theorem balancingProbKernel_eq_of_isStronglyConnected (hD : D.IsStronglyConnected)
    (w : V → V → ℝ) (β : V → ℝ) (x z : V) :
    balancingProbKernel D w β x z =
      β x * outProbKernel D w x z + (1 - β x) * inProbKernel D w x z := by
  by_cases hnt : Nontrivial V
  · exact balancingProbKernel_eq_of_nonempty D w β
      (@inNeighbors_nonempty_of_isStronglyConnected V _ D _ hnt hD x)
      (@outNeighbors_nonempty_of_isStronglyConnected V _ D _ hnt hD x) z
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.1 hnt
    by_cases hadj : D.Adj x x
    · exact balancingProbKernel_eq_of_nonempty D w β
        ⟨x, (mem_inNeighbors_iff D x x).2 hadj⟩ ⟨x, (mem_outNeighbors_iff D x x).2 hadj⟩ z
    · have hni : ¬ (inNeighbors D x).Nonempty := by
        rintro ⟨u, hu⟩
        rw [Subsingleton.elim u x] at hu
        exact hadj ((mem_inNeighbors_iff D x x).1 hu)
      have hno : ¬ (outNeighbors D x).Nonempty := by
        rintro ⟨u, hu⟩
        rw [Subsingleton.elim u x] at hu
        exact hadj ((mem_outNeighbors_iff D x x).1 hu)
      simp [balancingProbKernel_def, hni, hno]

/-- Nonnegativity of `outProbKernel` for nonnegative arc weights. -/
theorem outProbKernel_nonneg {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 ≤ w u v) (x z : V) :
    0 ≤ outProbKernel D w x z := by
  rw [outProbKernel_def]
  split_ifs with h
  · exact div_nonneg (hw x z h)
      (Finset.sum_nonneg fun u hu ↦ hw x u ((mem_outNeighbors_iff D x u).1 hu))
  · exact le_rfl

/-- Nonnegativity of `inProbKernel` for nonnegative arc weights. -/
theorem inProbKernel_nonneg {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 ≤ w u v) (x z : V) :
    0 ≤ inProbKernel D w x z := by
  rw [inProbKernel_def]
  split_ifs with h
  · exact div_nonneg (hw z x h)
      (Finset.sum_nonneg fun u hu ↦ hw u x ((mem_inNeighbors_iff D x u).1 hu))
  · exact le_rfl

/-- Nonnegativity of `balancingProbKernel` for nonnegative arc weights and `β x ∈ [0, 1]`. -/
theorem balancingProbKernel_nonneg {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 ≤ w u v)
    {β : V → ℝ} {x : V} (hβ : β x ∈ Set.Icc (0 : ℝ) 1) (z : V) :
    0 ≤ balancingProbKernel D w β x z := by
  rw [balancingProbKernel_def]
  split_ifs
  · exact outProbKernel_nonneg D hw x z
  · exact inProbKernel_nonneg D hw x z
  · exact add_nonneg (mul_nonneg hβ.1 (outProbKernel_nonneg D hw x z))
      (mul_nonneg (sub_nonneg.2 hβ.2) (inProbKernel_nonneg D hw x z))

/-- On a loopless digraph, `balancingProbKernel` vanishes on the diagonal (`𝒫(x, x) = 0`). -/
@[simp]
theorem balancingProbKernel_self_of_isLoopless (hloop : D.IsLoopless) (w : V → V → ℝ)
    (β : V → ℝ) (x : V) :
    balancingProbKernel D w β x x = 0 := by
  have hxx : ¬ D.Adj x x := hloop x
  simp [balancingProbKernel_def, outProbKernel_def, inProbKernel_def, hxx]

/-- Strict positivity of `outWeightSum` when `outNeighbors D x` is nonempty and weights are
positive. -/
theorem outWeightSum_pos_of_nonempty {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    {x : V} (hout : (outNeighbors D x).Nonempty) :
    0 < outWeightSum D w x :=
  Finset.sum_pos (fun u hu ↦ hw x u ((mem_outNeighbors_iff D x u).1 hu)) hout

/-- Strict positivity of `inWeightSum` when `inNeighbors D x` is nonempty and weights are
positive. -/
theorem inWeightSum_pos_of_nonempty {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    {x : V} (hin : (inNeighbors D x).Nonempty) :
    0 < inWeightSum D w x :=
  Finset.sum_pos (fun u hu ↦ hw u x ((mem_inNeighbors_iff D x u).1 hu)) hin

/-- Strict positivity of `outProbKernel D w x z` on outgoing arcs `x → z` for positive weights. -/
theorem outProbKernel_pos_of_adj {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    {x z : V} (hxz : D.Adj x z) :
    0 < outProbKernel D w x z := by
  simp only [outProbKernel_def, hxz, ↓reduceIte]
  exact div_pos (hw x z hxz)
    (outWeightSum_pos_of_nonempty D hw ⟨z, (mem_outNeighbors_iff D x z).2 hxz⟩)

/-- Strict positivity of `inProbKernel D w x z` on incoming arcs `z → x` for positive weights. -/
theorem inProbKernel_pos_of_adj {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    {x z : V} (hzx : D.Adj z x) :
    0 < inProbKernel D w x z := by
  simp only [inProbKernel_def, hzx, ↓reduceIte]
  exact div_pos (hw z x hzx)
    (inWeightSum_pos_of_nonempty D hw ⟨z, (mem_inNeighbors_iff D x z).2 hzx⟩)

/-- Exact non-vanishing characterization for `outProbKernel` under positive edge weights. -/
theorem outProbKernel_ne_zero_iff_mem_outNeighbors {w : V → V → ℝ}
    (hw : ∀ u v, D.Adj u v → 0 < w u v) (x z : V) :
    outProbKernel D w x z ≠ 0 ↔ z ∈ outNeighbors D x := by
  rw [mem_outNeighbors_iff]
  refine ⟨fun hne ↦ ?_, fun hxz ↦ (outProbKernel_pos_of_adj D hw hxz).ne'⟩
  by_contra hna
  simp [outProbKernel_def, hna] at hne

/-- Support identity `supp P(x, ·) = 𝒩^{out}(x)` under positive edge weights. -/
theorem support_outProbKernel {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v) (x : V) :
    Function.support (outProbKernel D w x) = (outNeighbors D x : Set V) := by
  ext z
  simpa [Function.mem_support] using outProbKernel_ne_zero_iff_mem_outNeighbors D hw x z

/-- Exact non-vanishing characterization for `inProbKernel` under positive edge weights. -/
theorem inProbKernel_ne_zero_iff_mem_inNeighbors {w : V → V → ℝ}
    (hw : ∀ u v, D.Adj u v → 0 < w u v) (x z : V) :
    inProbKernel D w x z ≠ 0 ↔ z ∈ inNeighbors D x := by
  rw [mem_inNeighbors_iff]
  refine ⟨fun hne ↦ ?_, fun hzx ↦ (inProbKernel_pos_of_adj D hw hzx).ne'⟩
  by_contra hna
  simp [inProbKernel_def, hna] at hne

/-- Support identity `supp P'(x, ·) = 𝒩^{in}(x)` under positive edge weights. -/
theorem support_inProbKernel {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v) (x : V) :
    Function.support (inProbKernel D w x) = (inNeighbors D x : Set V) := by
  ext z
  simpa [Function.mem_support] using inProbKernel_ne_zero_iff_mem_inNeighbors D hw x z

/-- Support upper bound: `balancingProbKernel D w β x y = 0` whenever `y ∉ neighbors D x`. -/
theorem balancingProbKernel_eq_zero_of_not_mem_neighbors (w : V → V → ℝ) (β : V → ℝ)
    {x y : V} (hy : y ∉ neighbors D x) :
    balancingProbKernel D w β x y = 0 := by
  have hadj : ¬ D.Adj y x ∧ ¬ D.Adj x y := by simpa [mem_neighbors_iff, not_or] using hy
  simp [balancingProbKernel_def, outProbKernel_def, inProbKernel_def, hadj.1, hadj.2]

/-- Exact non-vanishing characterization `𝒫(x, z) ≠ 0 ↔ z ∈ 𝒩(x)` when edge weights are positive
and `β(x) ∈ (0, 1)`. -/
theorem balancingProbKernel_ne_zero_iff_mem_neighbors {w : V → V → ℝ}
    (hw : ∀ u v, D.Adj u v → 0 < w u v) {β : V → ℝ} {x : V}
    (hβ : β x ∈ Set.Ioo (0 : ℝ) 1) (z : V) :
    balancingProbKernel D w β x z ≠ 0 ↔ z ∈ neighbors D x := by
  refine ⟨fun hne ↦ by_contra fun hz ↦
    hne (balancingProbKernel_eq_zero_of_not_mem_neighbors D w β hz), fun hz ↦ ?_⟩
  have hpos : 0 < balancingProbKernel D w β x z := by
    have hw_nn : ∀ u v, D.Adj u v → 0 ≤ w u v := fun u v h ↦ (hw u v h).le
    have hβ_pos : 0 < β x := hβ.1
    have h1β_pos : 0 < 1 - β x := sub_pos.2 hβ.2
    rcases (mem_neighbors_iff D x z).1 hz with hzx | hxz
    · have hin : (inNeighbors D x).Nonempty := ⟨z, (mem_inNeighbors_iff D x z).2 hzx⟩
      by_cases hout : (outNeighbors D x).Nonempty
      · rw [balancingProbKernel_eq_of_nonempty D w β hin hout z]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg hβ_pos.le (outProbKernel_nonneg D hw_nn x z))
          (mul_pos h1β_pos (inProbKernel_pos_of_adj D hw hzx))
      · rw [balancingProbKernel_def]
        simp [hin, hout, inProbKernel_pos_of_adj D hw hzx]
    · have hout : (outNeighbors D x).Nonempty := ⟨z, (mem_outNeighbors_iff D x z).2 hxz⟩
      by_cases hin : (inNeighbors D x).Nonempty
      · rw [balancingProbKernel_eq_of_nonempty D w β hin hout z]
        exact add_pos_of_pos_of_nonneg
          (mul_pos hβ_pos (outProbKernel_pos_of_adj D hw hxz))
          (mul_nonneg h1β_pos.le (inProbKernel_nonneg D hw_nn x z))
      · rw [balancingProbKernel_def]
        simp [hin, hout, outProbKernel_pos_of_adj D hw hxz]
  exact hpos.ne'

/-- Support identity `supp 𝒫(x, ·) = 𝒩(x)` under positive edge weights and interior balancing
factor `β(x) ∈ (0, 1)`. -/
theorem support_balancingProbKernel_of_mem_Ioo {w : V → V → ℝ}
    (hw : ∀ u v, D.Adj u v → 0 < w u v) {β : V → ℝ} {x : V}
    (hβ : β x ∈ Set.Ioo (0 : ℝ) 1) :
    Function.support (balancingProbKernel D w β x) = (neighbors D x : Set V) := by
  ext z
  simpa [Function.mem_support] using balancingProbKernel_ne_zero_iff_mem_neighbors D hw hβ z

/-- Boundary support identity at `β(x) = 0`: when `x` has at least one incoming arc,
`supp 𝒫(x, ·) = 𝒩^{in}(x)`. -/
theorem support_balancingProbKernel_zero {w : V → V → ℝ}
    (hw : ∀ u v, D.Adj u v → 0 < w u v) {β : V → ℝ} {x : V}
    (hβ : β x = 0) (hin : (inNeighbors D x).Nonempty) :
    Function.support (balancingProbKernel D w β x) = (inNeighbors D x : Set V) := by
  have hker : balancingProbKernel D w β x = inProbKernel D w x := by
    ext z
    by_cases hout : (outNeighbors D x).Nonempty
    · simp [balancingProbKernel_eq_of_nonempty D w β hin hout z, hβ]
    · simp [balancingProbKernel_def, hin, hout]
  rw [hker, support_inProbKernel D hw x]

/-- Boundary support identity at `β(x) = 1`: when `x` has at least one outgoing arc,
`supp 𝒫(x, ·) = 𝒩^{out}(x)`. -/
theorem support_balancingProbKernel_one {w : V → V → ℝ}
    (hw : ∀ u v, D.Adj u v → 0 < w u v) {β : V → ℝ} {x : V}
    (hβ : β x = 1) (hout : (outNeighbors D x).Nonempty) :
    Function.support (balancingProbKernel D w β x) = (outNeighbors D x : Set V) := by
  have hker : balancingProbKernel D w β x = outProbKernel D w x := by
    ext z
    by_cases hin : (inNeighbors D x).Nonempty
    · simp [balancingProbKernel_eq_of_nonempty D w β hin hout z, hβ]
    · simp [balancingProbKernel_def, hin, hout]
  rw [hker, support_outProbKernel D hw x]

/-- Row sum of `outProbKernel` equals `1` whenever `outWeightSum` is nonzero. -/
theorem sum_outProbKernel_eq_one {w : V → V → ℝ} {x : V} (hsum : outWeightSum D w x ≠ 0) :
    ∑ z : V, outProbKernel D w x z = 1 := by
  simp only [outProbKernel_def, ← Finset.sum_filter, ← outNeighbors_def, ← Finset.sum_div]
  exact div_self hsum

/-- Row sum of `inProbKernel` equals `1` whenever `inWeightSum` is nonzero. -/
theorem sum_inProbKernel_eq_one {w : V → V → ℝ} {x : V} (hsum : inWeightSum D w x ≠ 0) :
    ∑ z : V, inProbKernel D w x z = 1 := by
  simp only [inProbKernel_def, ← Finset.sum_filter, ← inNeighbors_def, ← Finset.sum_div]
  exact div_self hsum

/-- Row stochasticity `∑ z, 𝒫(x, z) = 1` at any non-isolated vertex `x` (`degree D x ≠ 0`) when
edge weights are strictly positive. -/
theorem sum_balancingProbKernel_eq_one_of_degree_ne_zero {w : V → V → ℝ}
    (hw : ∀ u v, D.Adj u v → 0 < w u v) (β : V → ℝ) {x : V} (hx : degree D x ≠ 0) :
    ∑ z : V, balancingProbKernel D w β x z = 1 := by
  classical
  have hne_nb : (neighbors D x).Nonempty := Finset.card_ne_zero.1 (degree_def D x ▸ hx)
  by_cases hin : inNeighbors D x = ∅ <;> by_cases hout : outNeighbors D x = ∅
  · rw [neighbors_eq_union D x, hin, hout, Finset.empty_union] at hne_nb
    exact (Finset.not_nonempty_empty hne_nb).elim
  · have hout_ne : (outNeighbors D x).Nonempty := Finset.nonempty_iff_ne_empty.2 hout
    simp_rw [balancingProbKernel_eq_outProbKernel_of_inNeighbors_eq_empty D w β hin hout_ne]
    exact sum_outProbKernel_eq_one D (outWeightSum_pos_of_nonempty D hw hout_ne).ne'
  · have hin_ne : (inNeighbors D x).Nonempty := Finset.nonempty_iff_ne_empty.2 hin
    simp_rw [balancingProbKernel_eq_inProbKernel_of_outNeighbors_eq_empty D w β hin_ne hout]
    exact sum_inProbKernel_eq_one D (inWeightSum_pos_of_nonempty D hw hin_ne).ne'
  · have hin_ne : (inNeighbors D x).Nonempty := Finset.nonempty_iff_ne_empty.2 hin
    have hout_ne : (outNeighbors D x).Nonempty := Finset.nonempty_iff_ne_empty.2 hout
    simp_rw [balancingProbKernel_eq_of_nonempty D w β hin_ne hout_ne, Finset.sum_add_distrib,
      ← Finset.mul_sum,
      sum_outProbKernel_eq_one D (outWeightSum_pos_of_nonempty D hw hout_ne).ne',
      sum_inProbKernel_eq_one D (inWeightSum_pos_of_nonempty D hw hin_ne).ne']
    ring

/-- On a nontrivial strongly connected digraph with positive edge weights, `balancingProbKernel` is
row-stochastic (`∑ z, 𝒫(x, z) = 1`). -/
theorem sum_balancingProbKernel_eq_one [Nontrivial V] (hD : D.IsStronglyConnected)
    {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v) (β : V → ℝ) (x : V) :
    ∑ z : V, balancingProbKernel D w β x z = 1 :=
  sum_balancingProbKernel_eq_one_of_degree_ne_zero D hw β
    (degree_pos_of_isStronglyConnected D hD x).ne'

/-- On a nontrivial strongly connected digraph with positive weights and `β x ∈ [0, 1]`,
`balancingProbKernel D w β x` is a probability distribution. -/
theorem isProbDist_balancingProbKernel [Nontrivial V] (hD : D.IsStronglyConnected)
    {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    {β : V → ℝ} {x : V} (hβ : β x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (balancingProbKernel D w β x) :=
  ⟨balancingProbKernel_nonneg D (fun u v h ↦ (hw u v h).le) hβ,
    sum_balancingProbKernel_eq_one D hD hw β x⟩

/-- Nonzero scaling of edge weights leaves `balancingProbKernel` invariant. -/
theorem balancingProbKernel_smul (w : V → V → ℝ) (β : V → ℝ) {c : ℝ} (hc : c ≠ 0) (x z : V) :
    balancingProbKernel D (fun u v ↦ c * w u v) β x z = balancingProbKernel D w β x z := by
  have hout : outProbKernel D (fun u v ↦ c * w u v) x z = outProbKernel D w x z := by
    simp only [outProbKernel_def, outWeightSum_def, ← Finset.mul_sum]
    split_ifs <;> [exact mul_div_mul_left _ _ hc; rfl]
  have hin : inProbKernel D (fun u v ↦ c * w u v) x z = inProbKernel D w x z := by
    simp only [inProbKernel_def, inWeightSum_def, ← Finset.mul_sum]
    split_ifs <;> [exact mul_div_mul_left _ _ hc; rfl]
  simp only [balancingProbKernel_def, hout, hin]

/-- Two weight functions agreeing on all directed edges induce identical `balancingProbKernel`. -/
theorem balancingProbKernel_eq_of_eq_on_adj {w₁ w₂ : V → V → ℝ}
    (hw : ∀ u v, D.Adj u v → w₁ u v = w₂ u v) (β : V → ℝ) (x z : V) :
    balancingProbKernel D w₁ β x z = balancingProbKernel D w₂ β x z := by
  have hout_sum : outWeightSum D w₁ x = outWeightSum D w₂ x :=
    Finset.sum_congr rfl fun a ha ↦ hw x a ((mem_outNeighbors_iff D x a).1 ha)
  have hin_sum : inWeightSum D w₁ x = inWeightSum D w₂ x :=
    Finset.sum_congr rfl fun a ha ↦ hw a x ((mem_inNeighbors_iff D x a).1 ha)
  have hout : outProbKernel D w₁ x z = outProbKernel D w₂ x z := by
    simp only [outProbKernel_def, hout_sum]
    split_ifs with h <;> [rw [hw x z h]; rfl]
  have hin : inProbKernel D w₁ x z = inProbKernel D w₂ x z := by
    simp only [inProbKernel_def, hin_sum]
    split_ifs with h <;> [rw [hw z x h]; rfl]
  simp only [balancingProbKernel_def, hout, hin]

/-- Uniform `ℓ¹` Lipschitz bound for `balancingProbKernel` on `[δ, ∞)^E` (`δ > 0`). -/
theorem sum_abs_balancingProbKernel_sub_le [Nontrivial V] (hD : D.IsStronglyConnected)
    {w w' : V → V → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ u v, D.Adj u v → δ ≤ w u v) (hw' : ∀ u v, D.Adj u v → δ ≤ w' u v)
    {β : V → ℝ} {z : V} (hβ : β z ∈ Set.Icc (0 : ℝ) 1)
    {M : ℝ} (hM : ∀ u v, D.Adj u v → |w u v - w' u v| ≤ M) :
    ∑ u : V, |balancingProbKernel D w β z u - balancingProbKernel D w' β z u| ≤ (2 / δ) * M := by
  have hwpos : ∀ a b, D.Adj a b → 0 < w a b := fun a b hab ↦ hδ.trans_le (hw a b hab)
  have hw'pos : ∀ a b, D.Adj a b → 0 < w' a b := fun a b hab ↦ hδ.trans_le (hw' a b hab)
  let Nout := outNeighbors D z
  let Nin := inNeighbors D z
  have hout_ne : Nout.Nonempty := outNeighbors_nonempty_of_isStronglyConnected D hD z
  have hin_ne : Nin.Nonempty := inNeighbors_nonempty_of_isStronglyConnected D hD z
  have hM0 : 0 ≤ M := by
    obtain ⟨u, hu⟩ := hout_ne
    exact (abs_nonneg _).trans (hM z u ((mem_outNeighbors_iff D z u).1 hu))
  have hout_sum_ge : (Nout.card : ℝ) * δ ≤ outWeightSum D w z := by
    rw [outWeightSum_def, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u hu ↦ hw z u ((mem_outNeighbors_iff D z u).1 hu)
  have hin_sum_ge : (Nin.card : ℝ) * δ ≤ inWeightSum D w z := by
    rw [inWeightSum_def, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u hu ↦ hw u z ((mem_inNeighbors_iff D z u).1 hu)
  have hout_diff : |outWeightSum D w z - outWeightSum D w' z| ≤ (Nout.card : ℝ) * M := by
    rw [outWeightSum_def, outWeightSum_def, ← Finset.sum_sub_distrib, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun u hu ↦ hM z u ((mem_outNeighbors_iff D z u).1 hu))
  have hin_diff : |inWeightSum D w z - inWeightSum D w' z| ≤ (Nin.card : ℝ) * M := by
    rw [inWeightSum_def, inWeightSum_def, ← Finset.sum_sub_distrib, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun u hu ↦ hM u z ((mem_inNeighbors_iff D z u).1 hu))
  have hout_bound :
      ∑ u : V, |outProbKernel D w z u - outProbKernel D w' z u| ≤ (2 / δ) * M := by
    let b := outWeightSum D w z
    let b' := outWeightSum D w' z
    have hfilt :
        ∑ u : V, |outProbKernel D w z u - outProbKernel D w' z u| =
          ∑ u ∈ Nout, |w z u / b - w' z u / b'| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (D.Adj z)]
      have hzero :
          ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ D.Adj z u),
            |outProbKernel D w z u - outProbKernel D w' z u| = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hna : ¬ D.Adj z u := (Finset.mem_filter.1 hu).2
        simp [outProbKernel_def, hna]
      rw [hzero, add_zero, ← outNeighbors_def]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have ha : D.Adj z u := (mem_outNeighbors_iff D z u).1 hu
      simp [outProbKernel_def, ha, b, b']
    rw [hfilt]
    have hcard_pos : (0 : ℝ) < Nout.card := Nat.cast_pos.2 hout_ne.card_pos
    have hb_pos : 0 < b := outWeightSum_pos_of_nonempty D hwpos hout_ne
    have hb'_pos : 0 < b' := outWeightSum_pos_of_nonempty D hw'pos hout_ne
    have hterm : ∀ u ∈ Nout,
        |w z u / b - w' z u / b'| ≤
          |w z u - w' z u| / b + (w' z u / b') * (|b - b'| / b) := fun u hu ↦ by
      have ha : D.Adj z u := (mem_outNeighbors_iff D z u).1 hu
      have ha'0 : 0 ≤ w' z u := (hw'pos z u ha).le
      have hid : w z u / b - w' z u / b' =
          (w z u - w' z u) / b + (w' z u / b') * ((b' - b) / b) := by
        field_simp; ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hb_pos, abs_mul, abs_of_nonneg (div_nonneg ha'0 hb'_pos.le),
        abs_div, abs_of_pos hb_pos, abs_sub_comm b' b]
    have hsum1 : ∑ u ∈ Nout, |w z u - w' z u| / b ≤ M / δ := by
      rw [← Finset.sum_div]
      have hnum : ∑ u ∈ Nout, |w z u - w' z u| ≤ (Nout.card : ℝ) * M := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun u hu ↦ hM z u ((mem_outNeighbors_iff D z u).1 hu)
      calc (∑ u ∈ Nout, |w z u - w' z u|) / b
          ≤ ((Nout.card : ℝ) * M) / ((Nout.card : ℝ) * δ) := by gcongr
        _ = M / δ := mul_div_mul_left M δ hcard_pos.ne'
    have hsum2 : ∑ u ∈ Nout, (w' z u / b') * (|b - b'| / b) ≤ M / δ := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      have hb'_eq : ∑ u ∈ Nout, w' z u = b' := (outWeightSum_def D w' z).symm
      rw [hb'_eq, div_self hb'_pos.ne', one_mul]
      calc |b - b'| / b
          ≤ ((Nout.card : ℝ) * M) / ((Nout.card : ℝ) * δ) := by gcongr
        _ = M / δ := mul_div_mul_left M δ hcard_pos.ne'
    calc ∑ u ∈ Nout, |w z u / b - w' z u / b'|
        ≤ ∑ u ∈ Nout, (|w z u - w' z u| / b + (w' z u / b') * (|b - b'| / b)) :=
          Finset.sum_le_sum hterm
      _ = (∑ u ∈ Nout, |w z u - w' z u| / b) +
            (∑ u ∈ Nout, (w' z u / b') * (|b - b'| / b)) := Finset.sum_add_distrib
      _ ≤ M / δ + M / δ := add_le_add hsum1 hsum2
      _ = (2 / δ) * M := by ring
  have hin_bound :
      ∑ u : V, |inProbKernel D w z u - inProbKernel D w' z u| ≤ (2 / δ) * M := by
    let b := inWeightSum D w z
    let b' := inWeightSum D w' z
    have hfilt :
        ∑ u : V, |inProbKernel D w z u - inProbKernel D w' z u| =
          ∑ u ∈ Nin, |w u z / b - w' u z / b'| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ D.Adj u z)]
      have hzero :
          ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ D.Adj u z),
            |inProbKernel D w z u - inProbKernel D w' z u| = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hna : ¬ D.Adj u z := (Finset.mem_filter.1 hu).2
        simp [inProbKernel_def, hna]
      rw [hzero, add_zero, ← inNeighbors_def]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have ha : D.Adj u z := (mem_inNeighbors_iff D z u).1 hu
      simp [inProbKernel_def, ha, b, b']
    rw [hfilt]
    have hcard_pos : (0 : ℝ) < Nin.card := Nat.cast_pos.2 hin_ne.card_pos
    have hb_pos : 0 < b := inWeightSum_pos_of_nonempty D hwpos hin_ne
    have hb'_pos : 0 < b' := inWeightSum_pos_of_nonempty D hw'pos hin_ne
    have hterm : ∀ u ∈ Nin,
        |w u z / b - w' u z / b'| ≤
          |w u z - w' u z| / b + (w' u z / b') * (|b - b'| / b) := fun u hu ↦ by
      have ha : D.Adj u z := (mem_inNeighbors_iff D z u).1 hu
      have ha'0 : 0 ≤ w' u z := (hw'pos u z ha).le
      have hid : w u z / b - w' u z / b' =
          (w u z - w' u z) / b + (w' u z / b') * ((b' - b) / b) := by
        field_simp; ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hb_pos, abs_mul, abs_of_nonneg (div_nonneg ha'0 hb'_pos.le),
        abs_div, abs_of_pos hb_pos, abs_sub_comm b' b]
    have hsum1 : ∑ u ∈ Nin, |w u z - w' u z| / b ≤ M / δ := by
      rw [← Finset.sum_div]
      have hnum : ∑ u ∈ Nin, |w u z - w' u z| ≤ (Nin.card : ℝ) * M := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun u hu ↦ hM u z ((mem_inNeighbors_iff D z u).1 hu)
      calc (∑ u ∈ Nin, |w u z - w' u z|) / b
          ≤ ((Nin.card : ℝ) * M) / ((Nin.card : ℝ) * δ) := by gcongr
        _ = M / δ := mul_div_mul_left M δ hcard_pos.ne'
    have hsum2 : ∑ u ∈ Nin, (w' u z / b') * (|b - b'| / b) ≤ M / δ := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      have hb'_eq : ∑ u ∈ Nin, w' u z = b' := (inWeightSum_def D w' z).symm
      rw [hb'_eq, div_self hb'_pos.ne', one_mul]
      calc |b - b'| / b
          ≤ ((Nin.card : ℝ) * M) / ((Nin.card : ℝ) * δ) := by gcongr
        _ = M / δ := mul_div_mul_left M δ hcard_pos.ne'
    calc ∑ u ∈ Nin, |w u z / b - w' u z / b'|
        ≤ ∑ u ∈ Nin, (|w u z - w' u z| / b + (w' u z / b') * (|b - b'| / b)) :=
          Finset.sum_le_sum hterm
      _ = (∑ u ∈ Nin, |w u z - w' u z| / b) +
            (∑ u ∈ Nin, (w' u z / b') * (|b - b'| / b)) := Finset.sum_add_distrib
      _ ≤ M / δ + M / δ := add_le_add hsum1 hsum2
      _ = (2 / δ) * M := by ring
  have h1 : 0 ≤ β z := hβ.1
  have h2 : 0 ≤ 1 - β z := sub_nonneg.2 hβ.2
  calc ∑ u : V, |balancingProbKernel D w β z u - balancingProbKernel D w' β z u|
      = ∑ u : V, |β z * (outProbKernel D w z u - outProbKernel D w' z u) +
          (1 - β z) * (inProbKernel D w z u - inProbKernel D w' z u)| := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [balancingProbKernel_eq_of_nonempty D w β hin_ne hout_ne u,
          balancingProbKernel_eq_of_nonempty D w' β hin_ne hout_ne u]
        ring_nf
    _ ≤ ∑ u : V, (β z * |outProbKernel D w z u - outProbKernel D w' z u| +
          (1 - β z) * |inProbKernel D w z u - inProbKernel D w' z u|) := by
        refine Finset.sum_le_sum fun u _ ↦ (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
    _ = β z * ∑ u : V, |outProbKernel D w z u - outProbKernel D w' z u| +
          (1 - β z) * ∑ u : V, |inProbKernel D w z u - inProbKernel D w' z u| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ β z * ((2 / δ) * M) + (1 - β z) * ((2 / δ) * M) :=
        add_le_add (mul_le_mul_of_nonneg_left hout_bound h1)
          (mul_le_mul_of_nonneg_left hin_bound h2)
    _ = (2 / δ) * M := by ring

end TransitionKernels

/-! ### 3. Lazy Random-Walk Distributions and Directed Laplace Operator -/

section LazyAndLaplacian

variable {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]

/-- The `α`-lazy probability distribution `μ_x^α` at vertex `x`. -/
noncomputable def lazyProbDist [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) (x : V) (α : ℝ)
    (z : V) : ℝ :=
  if z = x then α + (1 - α) * balancingProbKernel D w β x x
  else (1 - α) * balancingProbKernel D w β x z

/-- Definitional unfolding of `lazyProbDist`. -/
theorem lazyProbDist_def [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) (x : V) (α : ℝ) (z : V) :
    lazyProbDist D w β x α z =
      if z = x then α + (1 - α) * balancingProbKernel D w β x x
      else (1 - α) * balancingProbKernel D w β x z := by rfl

/-- Evaluation of `lazyProbDist` at the center vertex `x` in general. -/
theorem lazyProbDist_self_eq [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) (x : V) (α : ℝ) :
    lazyProbDist D w β x α x = α + (1 - α) * balancingProbKernel D w β x x := by
  rw [lazyProbDist_def]; simp

/-- On a loopless digraph, `lazyProbDist D w β x α x = α`. -/
@[simp]
theorem lazyProbDist_self [DecidableEq V] (hloop : D.IsLoopless) (w : V → V → ℝ) (β : V → ℝ)
    (x : V) (α : ℝ) :
    lazyProbDist D w β x α x = α := by
  rw [lazyProbDist_self_eq D w β x α, balancingProbKernel_self_of_isLoopless D hloop w β x,
    mul_zero, add_zero]

/-- For `z ≠ x`, `lazyProbDist D w β x α z = (1 - α) * balancingProbKernel D w β x z`. -/
theorem lazyProbDist_ne [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) {x z : V} (hz : z ≠ x)
    (α : ℝ) :
    lazyProbDist D w β x α z = (1 - α) * balancingProbKernel D w β x z := by
  rw [lazyProbDist_def]; split_ifs <;> [contradiction; rfl]

/-- Under nonnegativity and row stochasticity of `balancingProbKernel`, `lazyProbDist D w β x α`
is a probability distribution for all `α ∈ [0, 1]`. -/
theorem isProbDist_lazyProbDist [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (lazyProbDist D w β x α) := by
  have h1 : 0 ≤ α := hα.1
  have h2 : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [lazyProbDist_def]
    split_ifs
    · exact add_nonneg h1 (mul_nonneg h2 (hP_nonneg x))
    · exact mul_nonneg h2 (hP_nonneg z)
  · have hsplit :
        ∑ z : V, lazyProbDist D w β x α z =
          ∑ z : V, ((if z = x then α else 0) + (1 - α) * balancingProbKernel D w β x z) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [lazyProbDist_def]; by_cases hzx : z = x <;> simp [hzx]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, hP_sum]
    simp only [Finset.mem_univ, ↓reduceIte]; ring

/-- On a nontrivial strongly connected digraph with positive weights and `β x, α ∈ [0, 1]`,
`lazyProbDist D w β x α` is a probability distribution. -/
theorem isProbDist_lazyProbDist_of_isStronglyConnected [DecidableEq V] [Nontrivial V]
    (hD : D.IsStronglyConnected) {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    {β : V → ℝ} {x : V} (hβ : β x ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (lazyProbDist D w β x α) :=
  isProbDist_lazyProbDist D w β (balancingProbKernel_nonneg D (fun u v h ↦ (hw u v h).le) hβ)
    (sum_balancingProbKernel_eq_one D hD hw β x) hα

/-- Probability mass function `PMF V` representing `lazyProbDist D w β x α` (defaulting to
`PMF.pure x` outside the probability parameter domain). -/
noncomputable def lazyProbPMF [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) (x : V) (α : ℝ) :
    PMF V :=
  pmfOfSimplex x (lazyProbDist D w β x α)

/-- Point-mass evaluation of `lazyProbPMF` on `α ∈ [0, 1]` under row-stochastic
`balancingProbKernel`. -/
theorem lazyProbPMF_toReal_eq_lazyProbDist [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ)
    {x : V} (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (z : V) :
    (lazyProbPMF D w β x α z).toReal = lazyProbDist D w β x α z := by
  have hp := isProbDist_lazyProbDist D w β hP_nonneg hP_sum hα
  exact pmfOfSimplex_apply hp z

/-- `(isProbDist_lazyProbDist ...).toPMF` recovers `lazyProbPMF`. -/
theorem toPMF_lazyProbDist [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (isProbDist_lazyProbDist D w β hP_nonneg hP_sum hα).toPMF = lazyProbPMF D w β x α := by
  ext z
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z),
    IsProbDist.toReal_toPMF_apply, lazyProbPMF_toReal_eq_lazyProbDist D w β hP_nonneg hP_sum hα z]

/-- At `α = 1`, `lazyProbPMF` reduces to the Dirac mass `PMF.pure x`. -/
theorem lazyProbPMF_one [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1) :
    lazyProbPMF D w β x 1 = PMF.pure x := by
  ext z
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z),
    lazyProbPMF_toReal_eq_lazyProbDist D w β hP_nonneg hP_sum ⟨zero_le_one, le_rfl⟩ z,
    lazyProbDist_def, PMF.pure_apply]
  split_ifs <;> simp

/-- Convex combinations of `lazyProbPMF` correspond to convex combinations of the laziness
parameter `α ∈ [0, 1]`. -/
theorem lazyProbPMF_convexComb [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    {α₁ α₂ t : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lazyProbPMF D w β x ((1 - t) * α₁ + t * α₂) =
      pmfConvexComb (lazyProbPMF D w β x α₁) (lazyProbPMF D w β x α₂) ht := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h2 : 0 ≤ t := ht.1
  have hα : (1 - t) * α₁ + t * α₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hα₁.1, hα₂.1], by nlinarith [hα₁.2, hα₂.2]⟩
  ext z
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z),
    pmfConvexComb_apply,
    lazyProbPMF_toReal_eq_lazyProbDist D w β hP_nonneg hP_sum hα z,
    lazyProbPMF_toReal_eq_lazyProbDist D w β hP_nonneg hP_sum hα₁ z,
    lazyProbPMF_toReal_eq_lazyProbDist D w β hP_nonneg hP_sum hα₂ z,
    lazyProbDist_def, lazyProbDist_def, lazyProbDist_def]
  split_ifs <;> ring

/-- Nonzero scaling of edge weights leaves `lazyProbPMF` invariant. -/
theorem lazyProbPMF_smul [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : V) (α : ℝ) :
    lazyProbPMF D (fun u v ↦ c * w u v) β x α = lazyProbPMF D w β x α := by
  have hdist : lazyProbDist D (fun u v ↦ c * w u v) β x α = lazyProbDist D w β x α := by
    ext z
    simp [lazyProbDist_def, balancingProbKernel_smul D w β hc]
  simp [lazyProbPMF, hdist]

/-- Directed graph Laplace operator `ℒ f(x) = f(x) - ∑ y, 𝒫(x, y) f(y)`. -/
noncomputable def laplaceOp (w : V → V → ℝ) (β : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  f x - ∑ y : V, balancingProbKernel D w β x y * f y

/-- Definitional unfolding of `laplaceOp`. -/
theorem laplaceOp_def (w : V → V → ℝ) (β : V → ℝ) (f : V → ℝ) (x : V) :
    laplaceOp D w β f x = f x - ∑ y : V, balancingProbKernel D w β x y * f y := by rfl

/-- Sign-reversed directed graph Laplace operator `Δ f(x) = -ℒ f(x)`. -/
noncomputable def negLaplaceOp (w : V → V → ℝ) (β : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  -laplaceOp D w β f x

/-- Definitional unfolding of `negLaplaceOp`. -/
theorem negLaplaceOp_def (w : V → V → ℝ) (β : V → ℝ) (f : V → ℝ) (x : V) :
    negLaplaceOp D w β f x = -laplaceOp D w β f x := by rfl

/-- Relation `Δ f(x) = -ℒ f(x)`. -/
theorem negLaplaceOp_eq_neg_laplaceOp (w : V → V → ℝ) (β : V → ℝ) (f : V → ℝ) (x : V) :
    negLaplaceOp D w β f x = -laplaceOp D w β f x := by rfl

/-- Expression of `laplaceOp` as `f(x) - ∑ y ∈ neighbors D x, 𝒫(x, y) f(y)`. -/
theorem laplaceOp_eq_sub_sum (w : V → V → ℝ) (β : V → ℝ) (f : V → ℝ) (x : V) :
    laplaceOp D w β f x = f x - ∑ y ∈ neighbors D x, balancingProbKernel D w β x y * f y := by
  rw [laplaceOp_def]
  have hsub :
      ∑ y ∈ neighbors D x, balancingProbKernel D w β x y * f y =
        ∑ y : V, balancingProbKernel D w β x y * f y := by
    refine Finset.sum_subset (Finset.subset_univ (neighbors D x)) fun y _ hy ↦ ?_
    rw [balancingProbKernel_eq_zero_of_not_mem_neighbors D w β hy, zero_mul]
  rw [hsub]

/-- Expression of `laplaceOp` as `∑ y ∈ neighbors D x, 𝒫(x, y) (f(x) - f(y))`. -/
theorem laplaceOp_eq_sum_neighbors (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hP_sum : ∑ y : V, balancingProbKernel D w β x y = 1) (f : V → ℝ) :
    laplaceOp D w β f x =
      ∑ y ∈ neighbors D x, balancingProbKernel D w β x y * (f x - f y) := by
  have hsum_nb : ∑ y ∈ neighbors D x, balancingProbKernel D w β x y = 1 := by
    rw [← hP_sum]
    exact Finset.sum_subset (Finset.subset_univ (neighbors D x)) fun y _ hy ↦
      balancingProbKernel_eq_zero_of_not_mem_neighbors D w β hy
  rw [laplaceOp_eq_sub_sum D w β f x]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_nb, one_mul]

/-- Adding a constant to `f` leaves `laplaceOp` unchanged when `balancingProbKernel` sums to `1`.
-/
theorem laplaceOp_add_const (w : V → V → ℝ) (β : V → ℝ)
    (hP_sum : ∀ x, ∑ y : V, balancingProbKernel D w β x y = 1) (f : V → ℝ) (c : ℝ) (x : V) :
    laplaceOp D w β (fun z ↦ f z + c) x = laplaceOp D w β f x := by
  simp only [laplaceOp_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP_sum x, one_mul]
  ring

/-- Subtracting a constant from `f` leaves `laplaceOp` unchanged when `balancingProbKernel` sums
to `1`. -/
theorem laplaceOp_sub_const (w : V → V → ℝ) (β : V → ℝ)
    (hP_sum : ∀ x, ∑ y : V, balancingProbKernel D w β x y = 1) (f : V → ℝ) (c : ℝ) (x : V) :
    laplaceOp D w β (fun z ↦ f z - c) x = laplaceOp D w β f x := by
  simpa [sub_eq_add_neg] using laplaceOp_add_const D w β hP_sum f (-c) x

/-- Lipschitz continuity bound `|ℒ f(x) - ℒ g(x)| ≤ 2 * M` when `|f(z) - g(z)| ≤ M` for all
`z : V`. -/
theorem abs_laplaceOp_sub_le (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (f g : V → ℝ) {M : ℝ} (hM : ∀ z : V, |f z - g z| ≤ M) :
    |laplaceOp D w β f x - laplaceOp D w β g x| ≤ 2 * M := by
  have hdiff :
      laplaceOp D w β f x - laplaceOp D w β g x =
        (f x - g x) - ∑ z : V, balancingProbKernel D w β x z * (f z - g z) := by
    rw [laplaceOp_def, laplaceOp_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hsum_le : |∑ z : V, balancingProbKernel D w β x z * (f z - g z)| ≤ M := by
    calc |∑ z : V, balancingProbKernel D w β x z * (f z - g z)|
        ≤ ∑ z : V, |balancingProbKernel D w β x z * (f z - g z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : V, balancingProbKernel D w β x z * M := Finset.sum_le_sum fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg (hP_nonneg z)]
          exact mul_le_mul_of_nonneg_left (hM z) (hP_nonneg z)
      _ = M := by rw [← Finset.sum_mul, hP_sum, one_mul]
  rw [hdiff]
  calc |(f x - g x) - ∑ z : V, balancingProbKernel D w β x z * (f z - g z)|
      ≤ |f x - g x| + |∑ z : V, balancingProbKernel D w β x z * (f z - g z)| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM x) hsum_le
    _ = 2 * M := by ring

/-- Supremum-over-vertices Lipschitz bound `|ℒ f(x) - ℒ g(x)| ≤ 2 * sup_z |f(z) - g(z)|`. -/
theorem abs_laplaceOp_sub_le_sup' [Nonempty V] (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1) (f g : V → ℝ) :
    |laplaceOp D w β f x - laplaceOp D w β g x| ≤
      2 * Finset.univ.sup' Finset.univ_nonempty (fun z ↦ |f z - g z|) :=
  abs_laplaceOp_sub_le D w β hP_nonneg hP_sum f g fun z ↦
    Finset.le_sup' (fun u ↦ |f u - g u|) (Finset.mem_univ z)

/-- Uniform-norm Lipschitz bound `|ℒ f(x) - ℒ g(x)| ≤ 2 * ‖f - g‖`. -/
theorem abs_laplaceOp_sub_le_norm (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1) (f g : V → ℝ) :
    |laplaceOp D w β f x - laplaceOp D w β g x| ≤ 2 * ‖f - g‖ :=
  abs_laplaceOp_sub_le D w β hP_nonneg hP_sum f g fun z ↦
    Real.norm_eq_abs (f z - g z) ▸ norm_le_pi_norm (f - g) z

/-- Continuity of the evaluation map `f ↦ ℒ f(x)` on `V → ℝ`. -/
theorem continuous_laplaceOp (w : V → V → ℝ) (β : V → ℝ) (x : V) :
    Continuous fun f : V → ℝ ↦ laplaceOp D w β f x := by
  simp_rw [laplaceOp_def]
  exact (continuous_apply x).sub
    (continuous_finsetSum Finset.univ fun z _ ↦ continuous_const.mul (continuous_apply z))

/-- Expectation of `f` against `lazyProbDist D w β x α` expressed via `laplaceOp`:
`∑ y, f y * μ_x^α(y) = f(x) - (1 - α) * ℒ f(x)`. -/
theorem sum_mul_lazyProbDist_eq_sub_laplaceOp [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ)
    (f : V → ℝ) (x : V) (α : ℝ) :
    ∑ y : V, f y * lazyProbDist D w β x α y = f x - (1 - α) * laplaceOp D w β f x := by
  have hterm : ∀ y : V,
      f y * lazyProbDist D w β x α y =
        (if y = x then α * f x else 0) + (1 - α) * (balancingProbKernel D w β x y * f y) := by
    intro y; rw [lazyProbDist_def]; split_ifs with hy <;> [subst hy; skip] <;> ring
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ← Finset.mul_sum, laplaceOp_def]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Expectation of `f` against `lazyProbDist D w β x α` expressed via `negLaplaceOp`:
`∑ y, f y * μ_x^α(y) = f(x) + (1 - α) * Δ f(x)`. -/
theorem sum_mul_lazyProbDist_eq [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ)
    (f : V → ℝ) (x : V) (α : ℝ) :
    ∑ y : V, f y * lazyProbDist D w β x α y = f x + (1 - α) * negLaplaceOp D w β f x := by
  rw [sum_mul_lazyProbDist_eq_sub_laplaceOp D w β f x α, negLaplaceOp_eq_neg_laplaceOp]; ring

/-- Expectation of `f` against `lazyProbPMF` on `α ∈ [0, 1]`. -/
theorem sum_mul_lazyProbPMF_eq [DecidableEq V] (w : V → V → ℝ) (β : V → ℝ) {x : V}
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (f : V → ℝ) :
    ∑ y : V, f y * (lazyProbPMF D w β x α y).toReal = f x - (1 - α) * laplaceOp D w β f x := by
  simp_rw [lazyProbPMF_toReal_eq_lazyProbDist D w β hP_nonneg hP_sum hα]
  exact sum_mul_lazyProbDist_eq_sub_laplaceOp D w β f x α

end LazyAndLaplacian

/-! ### 4. Directed Optimal Transport, Kantorovich–Rubinstein Duality, and Convexity -/

section OptimalTransport

variable {V : Type*} [Fintype V]

/-- Bridge between `ProbabilityTheory.IsProbDist` and `MeasureTheory.IsWeightVec`. -/
theorem isWeightVec_of_isProbDist {μ : V → ℝ} (hμ : IsProbDist μ) : IsWeightVec μ :=
  ⟨hμ.1, hμ.2⟩

/-- The product coupling `fun x y ↦ μ x * ν y` belongs to `IsDiscreteCoupling μ ν` for
probability distributions. -/
theorem isDiscreteCoupling_mul_of_isProbDist {μ ν : V → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsDiscreteCoupling μ ν (fun x y ↦ μ x * ν y) :=
  isDiscreteCoupling_mul (isWeightVec_of_isProbDist hμ) (isWeightVec_of_isProbDist hν)

variable (d : V → V → ℝ)

/-- Directed $1$-Wasserstein distance `W₁(μ, ν)` between probability mass functions on `V`. -/
noncomputable def wassersteinDist (μ ν : PMF V) : ℝ := directedWasserstein d μ ν

/-- Definitional unfolding of `wassersteinDist`. -/
theorem wassersteinDist_def (μ ν : PMF V) :
    wassersteinDist d μ ν = directedWasserstein d μ ν := by rfl

private lemma sum_prod_mul_eq_cost (g : V × V → ℝ) :
    ∑ q : V × V, d q.1 q.2 * g q = ∑ x : V, ∑ y : V, g (x, y) * d x y := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- Primal infimum characterization of `wassersteinDist` over `MeasureTheory.IsDiscreteCoupling`. -/
theorem wassersteinDist_eq_sInf (μ ν : PMF V) :
    wassersteinDist d μ ν =
      sInf { r : ℝ | ∃ π : V → V → ℝ,
        IsDiscreteCoupling μ.toProbDist ν.toProbDist π ∧
          r = ∑ x : V, ∑ y : V, π x y * d x y } := by
  rw [wassersteinDist_def, directedWasserstein_def]; congr 1; ext r; constructor
  · rintro ⟨A, rfl⟩; dsimp only
    exact ⟨fun x y ↦ A.toRealFun (x, y),
      ⟨fun x y ↦ A.toRealFun_nonneg (x, y), A.sum_toRealFun_row, A.sum_toRealFun_col⟩,
      by rw [A.cost_def, sum_prod_mul_eq_cost]⟩
  · rintro ⟨π, hπ, rfl⟩
    rw [isDiscreteCoupling_iff] at hπ
    refine ⟨TransportMatrix.ofRealFun ⟨fun q ↦ hπ.1 q.1 q.2, hπ.2.1, hπ.2.2⟩, ?_⟩
    dsimp only; rw [TransportMatrix.cost_ofRealFun, sum_prod_mul_eq_cost]

/-- Directed $1$-Wasserstein distance on real-valued probability distributions `μ, ν : V → ℝ`. -/
noncomputable def probWassersteinDist (μ ν : V → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ π : V → V → ℝ,
    IsDiscreteCoupling μ ν π ∧ r = ∑ x : V, ∑ y : V, π x y * d x y }

/-- Definitional unfolding of `probWassersteinDist`. -/
theorem probWassersteinDist_def (μ ν : V → ℝ) :
    probWassersteinDist d μ ν =
      sInf { r : ℝ | ∃ π : V → V → ℝ, IsDiscreteCoupling μ ν π ∧
        r = ∑ x : V, ∑ y : V, π x y * d x y } := by rfl

/-- Agreement of `probWassersteinDist` with `wassersteinDist` via `IsProbDist.toPMF`. -/
theorem probWassersteinDist_eq_wassersteinDist {μ ν : V → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    probWassersteinDist d μ ν = wassersteinDist d hμ.toPMF hν.toPMF := by
  rw [probWassersteinDist_def, wassersteinDist_eq_sInf]
  simp only [IsProbDist.toProbDist_toPMF]

/-- Agreement of `wassersteinDist` with `probWassersteinDist` on point-mass functions. -/
theorem wassersteinDist_eq_probWassersteinDist (μ ν : PMF V) :
    wassersteinDist d μ ν = probWassersteinDist d μ.toProbDist ν.toProbDist :=
  wassersteinDist_eq_sInf d μ ν

section MetricProperties

variable [IsDirectedMetric d]

/-- **Primal attainment** for `wassersteinDist`. -/
theorem exists_optimalTransportPlan (μ ν : PMF V) :
    ∃ π : V → V → ℝ,
      IsDiscreteCoupling μ.toProbDist ν.toProbDist π ∧
        ∑ x : V, ∑ y : V, π x y * d x y = wassersteinDist d μ ν := by
  obtain ⟨A, hA⟩ := exists_transportMatrix_cost_eq_directedWasserstein d μ ν
  refine ⟨fun x y ↦ A.toRealFun (x, y),
    ⟨fun x y ↦ A.toRealFun_nonneg (x, y), A.sum_toRealFun_row, A.sum_toRealFun_col⟩, ?_⟩
  rw [wassersteinDist_def, ← hA, A.cost_def, sum_prod_mul_eq_cost]

/-- **Strong Kantorovich–Rubinstein duality** for `wassersteinDist` over `LipOne d`. -/
theorem wassersteinDist_eq_dual (μ ν : PMF V) :
    wassersteinDist d μ ν =
      sSup ((fun f : V → ℝ ↦ ∑ x : V, f x * ((ν x).toReal - (μ x).toReal)) '' LipOne d) := by
  rw [wassersteinDist_def, directedWasserstein_eq_sSup_directedLipschitz d μ ν]
  congr 1; ext r; simp [mem_lipOne_iff, eq_comm]

/-- **Convexity** of `wassersteinDist` in both marginals. -/
theorem wassersteinDist_convex (μ₁ μ₂ ν₁ ν₂ : PMF V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    wassersteinDist d (pmfConvexComb μ₁ ν₁ ht) (pmfConvexComb μ₂ ν₂ ht) ≤
      (1 - t) * wassersteinDist d μ₁ μ₂ + t * wassersteinDist d ν₁ ν₂ := by
  exact directedWasserstein_convex d μ₁ μ₂ ν₁ ν₂ ht

/-- Nonnegativity of `wassersteinDist`. -/
theorem wassersteinDist_nonneg (μ ν : PMF V) : 0 ≤ wassersteinDist d μ ν := by
  exact directedWasserstein_nonneg d μ ν

/-- Vanishing of `wassersteinDist` on identical distributions. -/
@[simp]
theorem wassersteinDist_self (μ : PMF V) : wassersteinDist d μ μ = 0 := by
  exact directedWasserstein_self d μ

/-- Evaluation of `wassersteinDist` on Dirac distributions `PMF.pure x` and `PMF.pure y`. -/
@[simp]
theorem wassersteinDist_pure (x y : V) : wassersteinDist d (PMF.pure x) (PMF.pure y) = d x y := by
  exact directedWasserstein_pure d x y

/-- **Directed triangle inequality** for `wassersteinDist`. -/
theorem wassersteinDist_triangle (μ₁ μ₂ μ₃ : PMF V) :
    wassersteinDist d μ₁ μ₃ ≤ wassersteinDist d μ₁ μ₂ + wassersteinDist d μ₂ μ₃ := by
  exact directedWasserstein_triangle d μ₁ μ₂ μ₃

/-- Primal attainment for `probWassersteinDist` on `IsProbDist` distributions. -/
theorem exists_optimalTransportPlan_of_isProbDist {μ ν : V → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    ∃ π : V → V → ℝ,
      IsDiscreteCoupling μ ν π ∧ ∑ x : V, ∑ y : V, π x y * d x y = probWassersteinDist d μ ν := by
  obtain ⟨π, hπ, hcost⟩ := exists_optimalTransportPlan d hμ.toPMF hν.toPMF
  exact ⟨π, by simpa only [IsProbDist.toProbDist_toPMF] using hπ,
    hcost.trans (probWassersteinDist_eq_wassersteinDist d hμ hν).symm⟩

/-- Strong Kantorovich–Rubinstein duality for `probWassersteinDist` over `LipOne d`. -/
theorem probWassersteinDist_eq_dual {μ ν : V → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    probWassersteinDist d μ ν =
      sSup ((fun f : V → ℝ ↦ ∑ x : V, f x * (ν x - μ x)) '' LipOne d) := by
  rw [probWassersteinDist_eq_wassersteinDist d hμ hν, wassersteinDist_eq_dual]
  simp only [IsProbDist.toReal_toPMF_apply]

private lemma isProbDist_convexComb {μ ν : V → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist fun x ↦ (1 - t) * μ x + t * ν x := by
  rw [isProbDist_iff] at hμ hν ⊢
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h2 : 0 ≤ t := ht.1
  refine ⟨fun x ↦ add_nonneg (mul_nonneg h1 (hμ.1 x)) (mul_nonneg h2 (hν.1 x)), ?_⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hμ.2, hν.2]; ring

private lemma toPMF_convexComb {μ ν : V → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (isProbDist_convexComb hμ hν ht).toPMF = pmfConvexComb hμ.toPMF hν.toPMF ht := by
  ext x
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ x),
    IsProbDist.toReal_toPMF_apply, pmfConvexComb_apply,
    IsProbDist.toReal_toPMF_apply, IsProbDist.toReal_toPMF_apply]

/-- Convexity of `probWassersteinDist` in both marginals. -/
theorem probWassersteinDist_convex {μ₁ μ₂ ν₁ ν₂ : V → ℝ}
    (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) (hν₁ : IsProbDist ν₁) (hν₂ : IsProbDist ν₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    probWassersteinDist d (fun x ↦ (1 - t) * μ₁ x + t * ν₁ x)
        (fun x ↦ (1 - t) * μ₂ x + t * ν₂ x) ≤
      (1 - t) * probWassersteinDist d μ₁ μ₂ + t * probWassersteinDist d ν₁ ν₂ := by
  rw [probWassersteinDist_eq_wassersteinDist d
      (isProbDist_convexComb hμ₁ hν₁ ht) (isProbDist_convexComb hμ₂ hν₂ ht),
    toPMF_convexComb hμ₁ hν₁ ht, toPMF_convexComb hμ₂ hν₂ ht,
    probWassersteinDist_eq_wassersteinDist d hμ₁ hμ₂,
    probWassersteinDist_eq_wassersteinDist d hν₁ hν₂]
  exact wassersteinDist_convex d _ _ _ _ ht

/-- Nonnegativity of `probWassersteinDist`. -/
theorem probWassersteinDist_nonneg {μ ν : V → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    0 ≤ probWassersteinDist d μ ν := by
  rw [probWassersteinDist_eq_wassersteinDist d hμ hν]; exact wassersteinDist_nonneg d _ _

/-- Vanishing of `probWassersteinDist` on identical probability distributions. -/
theorem probWassersteinDist_self {μ : V → ℝ} (hμ : IsProbDist μ) :
    probWassersteinDist d μ μ = 0 := by
  rw [probWassersteinDist_eq_wassersteinDist d hμ hμ, wassersteinDist_self]

/-- Directed triangle inequality for `probWassersteinDist`. -/
theorem probWassersteinDist_triangle {μ₁ μ₂ μ₃ : V → ℝ}
    (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) (hμ₃ : IsProbDist μ₃) :
    probWassersteinDist d μ₁ μ₃ ≤ probWassersteinDist d μ₁ μ₂ + probWassersteinDist d μ₂ μ₃ := by
  rw [probWassersteinDist_eq_wassersteinDist d hμ₁ hμ₃,
    probWassersteinDist_eq_wassersteinDist d hμ₁ hμ₂,
    probWassersteinDist_eq_wassersteinDist d hμ₂ hμ₃]
  exact wassersteinDist_triangle d _ _ _

end MetricProperties

end OptimalTransport

end Papers.arxiv_2509_19989
