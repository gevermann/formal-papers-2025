module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Exact inequalities and
   optimal recovery by inaccurate information", arXiv:2504.09139,
   https://arxiv.org/abs/2504.09139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Convex Hull Envelope, Supporting Hyperplanes, and Carathéodory Simplices

This module develops the finite-dimensional convex-analytic, linear-programming duality, and
Carathéodory simplex machinery underlying exact optimal recovery and exact Carlson-type
inequalities for families of weighted multiplier and differential operators, proved in Lean with
standard axioms.

Given exponents $\alpha^1, \ldots, \alpha^N \in \mathbb{R}^k$ and error bounds
$\delta_1, \ldots, \delta_N$, we lift the vertices to
$Q = \mathrm{co}\{(\alpha^1, \ln(1/\delta_1)), \ldots, (\alpha^N, \ln(1/\delta_N))\}
\subset \mathbb{R}^k \times \mathbb{R}$ and study its concave upper envelope $S(\alpha^0)$.
Because $Q$ is a finitely generated convex polytope, we prove via algebraic elimination (Farkas
duality) that at every point $\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots, \alpha^N\}$—including
boundary points—the graph of $S$ admits a non-vertical supporting hyperplane
$z = \langle \alpha, \widehat{\eta} \rangle + \widehat{a}$. Applying Carathéodory's theorem on the
active face yields an affinely independent simplex of $l \le k + 1$ lifted vertices on the
supporting hyperplane, together with the exponential duality formula for $e^{-S(\alpha^0)}$, the
attained minimum for general nonnegative norms (including zero norms and the one-dimensional
two-point reduction), and the pointwise weighted convexity inequality for multiplier moduli.

## Main declarations

* `Papers.arxiv_2504_09139.hullVertex`: the lifted vertex $(\alpha^j, \ln(1/\delta_j))$.
* `Papers.arxiv_2504_09139.hullSet`: the convex polytope
  $Q = \mathrm{co}\{(\alpha^j, \ln(1/\delta_j))\}_{j=1}^N$.
* `Papers.arxiv_2504_09139.upperEnvelopeEReal`, `Papers.arxiv_2504_09139.upperEnvelope`: the
  extended-real and real upper envelope $S(\alpha)$ on $\mathbb{R}^k$.
* `Papers.arxiv_2504_09139.isGreatest_upperEnvelope`: compactness of fibers and attainment of the
  maximum defining $S(\alpha^0)$ for $\alpha^0 \in \mathrm{co}\,\mathcal{A}$.
* `Papers.arxiv_2504_09139.IsSupportHyperplane`,
  `Papers.arxiv_2504_09139.exists_isSupportHyperplane`: characterization and unconditional
  existence of a supporting hyperplane to $S$ at every $\alpha^0 \in \mathrm{co}\,\mathcal{A}$.
* `Papers.arxiv_2504_09139.IsSupportSimplex`,
  `Papers.arxiv_2504_09139.exists_isSupportSimplex`: Carathéodory active simplex of $1 \le l \le
  k + 1$ affinely independent vertices on a supporting hyperplane, with $l = 2$ when $k = 1$ and
  $\alpha^0 \notin \mathcal{A}$.
* `Papers.arxiv_2504_09139.convexComboProds`,
  `Papers.arxiv_2504_09139.isLeast_convexComboProds_exp_neg_upperEnvelope`,
  `Papers.arxiv_2504_09139.exists_simplex_isLeast_convexComboProds`,
  `Papers.arxiv_2504_09139.twoPointComboProds`,
  `Papers.arxiv_2504_09139.isLeast_twoPointComboProds`: primal-dual attainment of
  $\min \prod_j d_j^{\theta_j}$ for positive $\delta_j$ and general nonnegative $d_j$, plus the
  one-dimensional two-point minimum reduction.
* `Papers.arxiv_2504_09139.supportLambda`,
  `Papers.arxiv_2504_09139.IsSupportSimplex.rpow_prod_le_sum_supportLambda_mul`: the auxiliary
  weights $\widehat{\lambda}_{j_s}$ and the pointwise multiplier convexity inequality valid for all
  nonnegative moduli (including zeros).

## Source correspondence

* Section 2, Equation `\eqref{510ss}` (lines 121–128): `hullVertex`, `hullSet`,
  `upperEnvelopeEReal`, `upperEnvelope`, `isGreatest_upperEnvelope`, `upperEnvelopeEReal_eq_coe`,
  `upperEnvelopeEReal_eq_bot`.
* Section 2, Equation `\eqref{510th}` and lines 129–136, 208–210: `IsSupportHyperplane`,
  `isSupportHyperplane_iff_vertex`, `exists_isSupportHyperplane`, `supportHyperplaneIndices`,
  `IsSupportSimplex`, `exists_isSupportSimplex`.
* Section 2, lines 275–303 and 329–365: `supportLambda`,
  `IsSupportSimplex.supportLambda_eq_theta_mul_exp`,
  `IsSupportSimplex.sum_supportLambda_mul_rpow`,
  `IsSupportSimplex.rpow_prod_le_sum_supportLambda_mul`,
  `IsSupportSimplex.prod_le_sum_supportLambda_one_mul`.
* Section 2, Equation `\eqref{EI}` (lines 368–375) and Section 3 (lines 428–451):
  `IsSupportSimplex.exp_neg_upperEnvelope_eq_prod`, `exp_neg_upperEnvelope_le_prod`,
  `isLeast_convexComboProds_exp_neg_upperEnvelope`, `exists_simplex_isLeast_convexComboProds`,
  `isLeast_twoPointComboProds`.
* Section 4, Corollary 2 setup (lines 526–529): `IsSupportSimplex.eq_two_of_notMem_range`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_09139

/-! ### Convex hull `Q` and upper envelope `S` -/

section HullAndEnvelope

variable {k N : ℕ}

/-- The `j`-th lifted vertex `(α j, log (1 / δ j))` in `(Fin k → ℝ) × ℝ`. -/
noncomputable def hullVertex (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (j : Fin N) :
    (Fin k → ℝ) × ℝ :=
  (α j, Real.log (1 / δ j))

/-- Unfolding identity for `hullVertex`. -/
theorem hullVertex_def (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (j : Fin N) :
    hullVertex α δ j = (α j, Real.log (1 / δ j)) := by rfl

/-- First coordinate of `hullVertex`. -/
@[simp, grind =]
theorem hullVertex_fst (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (j : Fin N) :
    (hullVertex α δ j).1 = α j := by rfl

/-- Second coordinate of `hullVertex`. -/
@[simp, grind =]
theorem hullVertex_snd (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (j : Fin N) :
    (hullVertex α δ j).2 = Real.log (1 / δ j) := by rfl

/-- The vertical coordinate of `hullVertex` equals `-Real.log (δ j)`. -/
theorem hullVertex_snd_eq_neg_log (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (j : Fin N) :
    (hullVertex α δ j).2 = -Real.log (δ j) := by
  simp [hullVertex, one_div, Real.log_inv]

/-- The convex polytope `Q = co { (α^1, ln(1/δ_1)), ..., (α^N, ln(1/δ_N)) }` in
`(Fin k → ℝ) × ℝ`. -/
noncomputable def hullSet (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) : Set ((Fin k → ℝ) × ℝ) :=
  convexHull ℝ (Set.range (hullVertex α δ))

/-- Unfolding identity for `hullSet`. -/
theorem hullSet_def (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) :
    hullSet α δ = convexHull ℝ (Set.range (hullVertex α δ)) := by rfl

/-- The polytope `hullSet α δ` is convex over `ℝ`. -/
theorem convex_hullSet (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) : Convex ℝ (hullSet α δ) := by
  exact convex_convexHull ℝ _

/-- Every lifted vertex belongs to `hullSet α δ`. -/
theorem hullVertex_mem_hullSet (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (j : Fin N) :
    hullVertex α δ j ∈ hullSet α δ := by exact subset_convexHull ℝ _ (Set.mem_range_self j)

/-- The polytope `hullSet α δ` is compact as the convex hull of finitely many points. -/
theorem isCompact_hullSet (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) : IsCompact (hullSet α δ) := by
  exact (Set.finite_range (hullVertex α δ)).isCompact_convexHull ℝ

/-- The polytope `hullSet α δ` is closed. -/
theorem isClosed_hullSet (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) : IsClosed (hullSet α δ) := by
  exact (isCompact_hullSet α δ).isClosed

/-- Explicit convex-combination characterization of membership in `convexHull ℝ (Set.range α)`. -/
theorem mem_convexHull_range_iff {α : Fin N → Fin k → ℝ} {β : Fin k → ℝ} :
    β ∈ convexHull ℝ (Set.range α) ↔
      ∃ θ : Fin N → ℝ, (∀ j, 0 ≤ θ j) ∧ ∑ j, θ j = 1 ∧ ∑ j, θ j • α j = β := by
  classical
  rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, w, hw₀, hw₁, rfl⟩
    refine ⟨fun j ↦ if j ∈ s then w j else 0, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs with hj
      · exact hw₀ j hj
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter, hw₁]
    · rw [Finset.affineCombination_eq_linear_combination s α w hw₁]
      simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨θ, hθ₀, hθ₁, rfl⟩
    refine ⟨Finset.univ, θ, fun j _ ↦ hθ₀ j, hθ₁, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ α θ hθ₁]

/-- Explicit convex-combination characterization of membership in `hullSet α δ`. -/
theorem mem_hullSet_iff {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {β : Fin k → ℝ} {z : ℝ} :
    (β, z) ∈ hullSet α δ ↔
      ∃ θ : Fin N → ℝ, (∀ j, 0 ≤ θ j) ∧ ∑ j, θ j = 1 ∧
        ∑ j, θ j • α j = β ∧ ∑ j, θ j * Real.log (1 / δ j) = z := by
  classical
  rw [hullSet_def, convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, w, hw₀, hw₁, hcomb⟩
    rw [Finset.affineCombination_eq_linear_combination s (hullVertex α δ) w hw₁] at hcomb
    refine ⟨fun j ↦ if j ∈ s then w j else 0, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs with hj
      · exact hw₀ j hj
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter, hw₁]
    · have h1 := congrArg Prod.fst hcomb
      simp only [Prod.fst_sum, Prod.smul_fst, hullVertex_fst] at h1
      simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, h1]
    · have h2 := congrArg Prod.snd hcomb
      simp only [Prod.snd_sum, Prod.smul_snd, hullVertex_snd, smul_eq_mul] at h2
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, h2]
  · rintro ⟨θ, hθ₀, hθ₁, hβ, hz⟩
    refine ⟨Finset.univ, θ, fun j _ ↦ hθ₀ j, hθ₁, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ (hullVertex α δ) θ hθ₁]
    ext : 1
    · simpa [Prod.fst_sum] using hβ
    · simpa [Prod.snd_sum, smul_eq_mul] using hz

/-- The vertical fiber `{ z : ℝ | (β, z) ∈ hullSet α δ }` is nonempty if and only if
`β ∈ convexHull ℝ (Set.range α)`. -/
theorem nonempty_hullFiber_iff {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {β : Fin k → ℝ} :
    { z : ℝ | (β, z) ∈ hullSet α δ }.Nonempty ↔ β ∈ convexHull ℝ (Set.range α) := by
  simp only [Set.Nonempty, Set.mem_ofPred_eq, mem_hullSet_iff, mem_convexHull_range_iff]
  constructor
  · rintro ⟨z, θ, hθ₀, hθ₁, hβ, -⟩
    exact ⟨θ, hθ₀, hθ₁, hβ⟩
  · rintro ⟨θ, hθ₀, hθ₁, hβ⟩
    exact ⟨∑ j, θ j * Real.log (1 / δ j), θ, hθ₀, hθ₁, hβ, rfl⟩

/-- For `α₀ ∈ convexHull ℝ (Set.range α)`, the fiber `{ z : ℝ | (α₀, z) ∈ hullSet α δ }` is
nonempty. -/
theorem nonempty_hullFiber {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    { z : ℝ | (α₀, z) ∈ hullSet α δ }.Nonempty := by
  exact nonempty_hullFiber_iff.mpr hα₀

/-- For every `β : Fin k → ℝ`, the vertical fiber `{ z : ℝ | (β, z) ∈ hullSet α δ }` is
compact. -/
theorem isCompact_hullFiber (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (β : Fin k → ℝ) :
    IsCompact { z : ℝ | (β, z) ∈ hullSet α δ } := by
  refine IsCompact.of_isClosed_subset ((isCompact_hullSet α δ).image continuous_snd)
    ((isClosed_hullSet α δ).preimage (Continuous.prodMk_right β)) ?_
  intro z hz
  exact ⟨(β, z), hz, rfl⟩

/-- For every `β : Fin k → ℝ`, the vertical fiber `{ z : ℝ | (β, z) ∈ hullSet α δ }` is bounded
above. -/
theorem bddAbove_hullFiber (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (β : Fin k → ℝ) :
    BddAbove { z : ℝ | (β, z) ∈ hullSet α δ } := by
  exact (isCompact_hullFiber α δ β).bddAbove

/-- Extended-real upper envelope `S(β) ∈ [-∞, +∞]` of `hullSet α δ`, taking value `⊥` (`-∞`) when
`{ z : ℝ | (β, z) ∈ hullSet α δ }` is empty. -/
noncomputable def upperEnvelopeEReal (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ)
    (β : Fin k → ℝ) : EReal :=
  sSup ((fun z : ℝ ↦ (z : EReal)) '' { z : ℝ | (β, z) ∈ hullSet α δ })

/-- Unfolding identity for `upperEnvelopeEReal`. -/
theorem upperEnvelopeEReal_def (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (β : Fin k → ℝ) :
    upperEnvelopeEReal α δ β =
      sSup ((fun z : ℝ ↦ (z : EReal)) '' { z : ℝ | (β, z) ∈ hullSet α δ }) := by
  rfl

/-- Real-valued upper envelope `S(β) = sup { z : ℝ | (β, z) ∈ hullSet α δ }` of `hullSet α δ`. -/
noncomputable def upperEnvelope (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (β : Fin k → ℝ) : ℝ :=
  sSup { z : ℝ | (β, z) ∈ hullSet α δ }

/-- Unfolding identity for `upperEnvelope`. -/
theorem upperEnvelope_def (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (β : Fin k → ℝ) :
    upperEnvelope α δ β = sSup { z : ℝ | (β, z) ∈ hullSet α δ } := by
  rfl

/-- Any point `(β, z)` in `hullSet α δ` lies at or below `upperEnvelope α δ β`. -/
theorem le_upperEnvelope {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {β : Fin k → ℝ} {z : ℝ}
    (hz : (β, z) ∈ hullSet α δ) :
    z ≤ upperEnvelope α δ β := by
  exact le_csSup (bddAbove_hullFiber α δ β) hz

/-- At each vertex `α j`, the upper envelope is at least `log (1 / δ j)`. -/
theorem log_inv_le_upperEnvelope (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (j : Fin N) :
    Real.log (1 / δ j) ≤ upperEnvelope α δ (α j) := by
  exact le_upperEnvelope (hullVertex_mem_hullSet α δ j)

/-- For `α₀ ∈ convexHull ℝ (Set.range α)`, `upperEnvelope α δ α₀` belongs to the vertical fiber,
so `(α₀, upperEnvelope α δ α₀) ∈ hullSet α δ`. -/
theorem mem_hullSet_upperEnvelope {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    (α₀, upperEnvelope α δ α₀) ∈ hullSet α δ := by
  exact (isCompact_hullFiber α δ α₀).sSup_mem (nonempty_hullFiber hα₀)

/-- For `α₀ ∈ convexHull ℝ (Set.range α)`, `upperEnvelope α δ α₀` is the greatest element of
`{ z : ℝ | (α₀, z) ∈ hullSet α δ }`. -/
theorem isGreatest_upperEnvelope {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    IsGreatest { z : ℝ | (α₀, z) ∈ hullSet α δ } (upperEnvelope α δ α₀) := by
  exact ⟨mem_hullSet_upperEnvelope hα₀, fun _ hz ↦ le_upperEnvelope hz⟩

/-- For `β ∈ convexHull ℝ (Set.range α)`, the extended-real upper envelope equals the coercion of
`upperEnvelope α δ β`. -/
theorem upperEnvelopeEReal_eq_coe {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {β : Fin k → ℝ}
    (hβ : β ∈ convexHull ℝ (Set.range α)) :
    upperEnvelopeEReal α δ β = (upperEnvelope α δ β : EReal) := by
  have hmax := isGreatest_upperEnvelope (δ := δ) hβ
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hmax.2 hz)
  · exact le_sSup ⟨upperEnvelope α δ β, hmax.1, rfl⟩

/-- Outside `convexHull ℝ (Set.range α)`, the extended-real upper envelope equals `⊥` (`-∞`). -/
theorem upperEnvelopeEReal_eq_bot {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {β : Fin k → ℝ}
    (hβ : β ∉ convexHull ℝ (Set.range α)) :
    upperEnvelopeEReal α δ β = ⊥ := by
  have hemp : { z : ℝ | (β, z) ∈ hullSet α δ } = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    exact hβ (nonempty_hullFiber_iff.mp ⟨z, hz⟩)
  simp [upperEnvelopeEReal, hemp]

/-- Concavity inequality for `upperEnvelope` on `convexHull ℝ (Set.range α)`. -/
theorem le_upperEnvelope_combo {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {β₁ β₂ : Fin k → ℝ}
    (hβ₁ : β₁ ∈ convexHull ℝ (Set.range α)) (hβ₂ : β₂ ∈ convexHull ℝ (Set.range α))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t * upperEnvelope α δ β₁ + (1 - t) * upperEnvelope α δ β₂ ≤
      upperEnvelope α δ (t • β₁ + (1 - t) • β₂) := by
  have hm₁ := mem_hullSet_upperEnvelope (δ := δ) hβ₁
  have hm₂ := mem_hullSet_upperEnvelope (δ := δ) hβ₂
  have hcomb : (t • β₁ + (1 - t) • β₂,
      t * upperEnvelope α δ β₁ + (1 - t) * upperEnvelope α δ β₂) ∈ hullSet α δ := by
    simpa [Prod.smul_mk, smul_eq_mul] using
      (convex_hullSet α δ) hm₁ hm₂ ht₀ (sub_nonneg.mpr ht₁) (add_sub_cancel t 1)
  exact le_upperEnvelope hcomb

/-- The upper envelope `upperEnvelope α δ` is concave on `convexHull ℝ (Set.range α)`. -/
theorem concaveOn_upperEnvelope (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) :
    ConcaveOn ℝ (convexHull ℝ (Set.range α)) (upperEnvelope α δ) := by
  refine ⟨convex_convexHull ℝ _, ?_⟩
  intro β₁ hβ₁ β₂ hβ₂ a b ha hb hab
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq
  exact le_upperEnvelope_combo hβ₁ hβ₂ ha (by linarith)

end HullAndEnvelope

/-! ### Supporting hyperplanes and algebraic Farkas existence -/

section SupportHyperplane

variable {k N : ℕ}

/-- Predicate stating that `z = ⟨β, η⟩ + a` is a supporting hyperplane to the upper envelope `S`
of `hullSet α δ` at `α₀`. -/
def IsSupportHyperplane (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (α₀ η : Fin k → ℝ)
    (a : ℝ) : Prop :=
  (∀ β ∈ convexHull ℝ (Set.range α), upperEnvelope α δ β ≤ (∑ s, β s * η s) + a) ∧
    upperEnvelope α δ α₀ = (∑ s, α₀ s * η s) + a

/-- Unfolding identity for `IsSupportHyperplane`. -/
theorem isSupportHyperplane_def (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (α₀ η : Fin k → ℝ)
    (a : ℝ) :
    IsSupportHyperplane α δ α₀ η a ↔
      (∀ β ∈ convexHull ℝ (Set.range α), upperEnvelope α δ β ≤ (∑ s, β s * η s) + a) ∧
        upperEnvelope α δ α₀ = (∑ s, α₀ s * η s) + a := by
  rfl

/-- Upper bound property of a supporting hyperplane on `convexHull ℝ (Set.range α)`. -/
theorem IsSupportHyperplane.upperEnvelope_le {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} (h : IsSupportHyperplane α δ α₀ η a) {β : Fin k → ℝ}
    (hβ : β ∈ convexHull ℝ (Set.range α)) :
    upperEnvelope α δ β ≤ (∑ s, β s * η s) + a := by
  exact h.1 β hβ

/-- Equality of a supporting hyperplane with `upperEnvelope` at the support point `α₀`. -/
theorem IsSupportHyperplane.upperEnvelope_eq {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} (h : IsSupportHyperplane α δ α₀ η a) :
    upperEnvelope α δ α₀ = (∑ s, α₀ s * η s) + a := by
  exact h.2

/-- Every point `(β, z)` of `hullSet α δ` lies at or below any supporting hyperplane. -/
theorem IsSupportHyperplane.hullSet_le {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} (h : IsSupportHyperplane α δ α₀ η a) {β : Fin k → ℝ} {z : ℝ}
    (hz : (β, z) ∈ hullSet α δ) :
    z ≤ (∑ s, β s * η s) + a := by
  exact (le_upperEnvelope hz).trans (h.upperEnvelope_le (nonempty_hullFiber_iff.mp ⟨z, hz⟩))

/-- Every lifted vertex `(α j, log (1 / δ j))` satisfies the supporting-hyperplane inequality. -/
theorem IsSupportHyperplane.vertex_le {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} (h : IsSupportHyperplane α δ α₀ η a) (j : Fin N) :
    Real.log (1 / δ j) ≤ (∑ s, α j s * η s) + a := by
  exact h.hullSet_le (hullVertex_mem_hullSet α δ j)

/-- A hyperplane `z = ⟨β, η⟩ + a` supports `upperEnvelope α δ` at `α₀` if and only if it lies
above all `N` lifted vertices `(α j, log (1 / δ j))` and equals `upperEnvelope α δ α₀` at `α₀`. -/
theorem isSupportHyperplane_iff_vertex {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} :
    IsSupportHyperplane α δ α₀ η a ↔
      (∀ j : Fin N, Real.log (1 / δ j) ≤ (∑ s, α j s * η s) + a) ∧
        upperEnvelope α δ α₀ = (∑ s, α₀ s * η s) + a := by
  refine ⟨fun h ↦ ⟨h.vertex_le, h.upperEnvelope_eq⟩, fun ⟨hvert, heq⟩ ↦ ⟨?_, heq⟩⟩
  intro β hβ
  have hm := mem_hullSet_upperEnvelope (δ := δ) hβ
  obtain ⟨θ, hθ₀, hθ₁, rfl, hS⟩ := mem_hullSet_iff.mp hm
  rw [← hS]
  calc
    ∑ j, θ j * Real.log (1 / δ j)
      ≤ ∑ j, θ j * ((∑ s, α j s * η s) + a) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvert j) (hθ₀ j)
    _ = (∑ j, θ j * ∑ s, α j s * η s) + (∑ j, θ j) * a := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (∑ s, (∑ j, θ j • α j) s * η s) + a := by
        rw [hθ₁, one_mul]
        congr 1
        simp_rw [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          mul_assoc]
        exact Finset.sum_comm

private def pairVal (y v : (Fin k → ℝ) × ℝ) : ℝ :=
  (∑ r, v.1 r * y.1 r) + v.2 * y.2

private lemma pairVal_zero_left (v : (Fin k → ℝ) × ℝ) :
    pairVal (k := k) 0 v = 0 := by
  simp [pairVal]

private lemma pairVal_add_right (y v₁ v₂ : (Fin k → ℝ) × ℝ) :
    pairVal y (v₁ + v₂) = pairVal y v₁ + pairVal y v₂ := by
  simp only [pairVal, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma pairVal_smul_right (y : (Fin k → ℝ) × ℝ) (c : ℝ) (v : (Fin k → ℝ) × ℝ) :
    pairVal y (c • v) = c * pairVal y v := by
  simp only [pairVal, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

private lemma pairVal_add_left (y₁ y₂ v : (Fin k → ℝ) × ℝ) :
    pairVal (y₁ + y₂) v = pairVal y₁ v + pairVal y₂ v := by
  simp only [pairVal, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma pairVal_smul_left (c : ℝ) (y v : (Fin k → ℝ) × ℝ) :
    pairVal (c • y) v = c * pairVal y v := by
  simp only [pairVal, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  · ring

private lemma pairVal_self_pos {v : (Fin k → ℝ) × ℝ} (hv : v ≠ 0) :
    0 < pairVal v v := by
  have hsum_nn : 0 ≤ ∑ r : Fin k, v.1 r * v.1 r :=
    Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (v.1 r)
  have hsnd_nn : 0 ≤ v.2 * v.2 := mul_self_nonneg v.2
  have hnonneg : 0 ≤ pairVal v v := add_nonneg hsum_nn hsnd_nn
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hv ?_
  have hzero' : (∑ r : Fin k, v.1 r * v.1 r) + v.2 * v.2 = 0 := hzero.symm
  have hsnd : v.2 * v.2 = 0 := by linarith
  have hsum : ∑ r : Fin k, v.1 r * v.1 r = 0 := by linarith
  have hfst : ∀ r : Fin k, v.1 r = 0 := by
    intro r
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v.1 i)).mp hsum r
      (Finset.mem_univ r)
    exact mul_self_eq_zero.mp hr
  ext r
  · exact hfst r
  · exact mul_self_eq_zero.mp hsnd

/-- Tucker's algebraic elimination lemma on `(Fin k → ℝ) × ℝ` for a finite family indexed by
`insert i₀ s`. -/
private lemma farkas_finset {ι : Type*} [DecidableEq ι] (i₀ : ι) (s : Finset ι)
    (v : ι → (Fin k → ℝ) × ℝ) :
    ∃ (x : ι → ℝ) (y : (Fin k → ℝ) × ℝ),
      (∀ j ∈ insert i₀ s, 0 ≤ x j ∧ 0 ≤ pairVal y (v j)) ∧
      ∑ j ∈ insert i₀ s, x j • v j = 0 ∧
      0 < x i₀ + pairVal y (v i₀) := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    by_cases hv : v i₀ = 0
    · refine ⟨Pi.single i₀ 1, 0, ?_, ?_, ?_⟩
      · simp [pairVal_zero_left]
      · simp [hv]
      · simp [pairVal_zero_left]
    · refine ⟨0, v i₀, ?_, ?_, ?_⟩
      · simp [(pairVal_self_pos hv).le]
      · simp
      · simpa using pairVal_self_pos hv
  | insert n s hn ih =>
    by_cases hni₀ : n = i₀
    · subst hni₀
      simpa only [Finset.insert_idem] using ih v
    have hn' : n ∉ insert i₀ s := by simp [hn, hni₀]
    have hne : ∀ j ∈ insert i₀ s, j ≠ n := fun j hj h ↦ hn' (h ▸ hj)
    rw [Finset.insert_comm]
    obtain ⟨x, y, hxy, hsum, hpos⟩ := ih v
    by_cases hy : 0 ≤ pairVal y (v n)
    · refine ⟨Function.update x n 0, y, ?_, ?_, ?_⟩
      · rw [Finset.forall_mem_insert]
        exact ⟨⟨by simp, hy⟩, fun j hj ↦ by simpa [Function.update_of_ne (hne j hj)] using hxy j hj⟩
      · rw [Finset.sum_insert hn', Function.update_self, zero_smul, zero_add, ← hsum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (hne j hj)]
      · rwa [Function.update_of_ne (Ne.symm hni₀)]
    · push Not at hy
      set d : ℝ := pairVal y (v n)
      have hd : d ≠ 0 := hy.ne
      set c : ι → ℝ := fun j ↦ -pairVal y (v j) / d
      have hc : ∀ j ∈ insert i₀ s, 0 ≤ c j := fun j hj ↦
        div_nonneg_of_nonpos (neg_nonpos.mpr (hxy j hj).2) hy.le
      obtain ⟨u, z, huz, hsum', hpos'⟩ := ih fun j ↦ v j + c j • v n
      set w : (Fin k → ℝ) × ℝ := z + (-pairVal z (v n) / d) • y
      have hw : ∀ j, pairVal w (v j) = pairVal z (v j + c j • v n) := by
        intro j
        rw [pairVal_add_left, pairVal_smul_left, pairVal_add_right, pairVal_smul_right]
        simp only [c, d]
        field_simp [hd]
      have hwn : pairVal w (v n) = 0 := by
        rw [pairVal_add_left, pairVal_smul_left]
        change pairVal z (v n) + -pairVal z (v n) / d * d = 0
        rw [div_mul_cancel₀ _ hd]
        ring
      refine ⟨Function.update u n (∑ j ∈ insert i₀ s, c j * u j), w, ?_, ?_, ?_⟩
      · rw [Finset.forall_mem_insert]
        refine ⟨⟨?_, hwn.ge⟩, fun j hj ↦ ?_⟩
        · rw [Function.update_self]
          exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hc j hj) (huz j hj).1
        · simpa only [Function.update_of_ne (hne j hj), hw] using huz j hj
      · rw [Finset.sum_insert hn', Function.update_self, ← hsum', Finset.sum_smul]
        simp only [smul_add, smul_smul, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (hne j hj)]
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
      · simpa only [Function.update_of_ne (Ne.symm hni₀), hw] using hpos'

/-- For any `α`, `δ`, and `α₀`, there exist `η : Fin k → ℝ` and `a : ℝ` satisfying
`IsSupportHyperplane α δ α₀ η a`; when `α₀ ∈ convexHull ℝ (Set.range α)`, this yields a
non-vertical supporting hyperplane to `hullSet α δ` at `(α₀, upperEnvelope α δ α₀)` (including at
boundary points of the polytope). -/
theorem exists_isSupportHyperplane (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (α₀ : Fin k → ℝ) :
    ∃ (η : Fin k → ℝ) (a : ℝ), IsSupportHyperplane α δ α₀ η a := by
  classical
  set S₀ : ℝ := upperEnvelope α δ α₀
  let v : Option (Fin N) → (Fin k → ℝ) × ℝ
    | none => (0, 1)
    | some j => (α j - α₀, S₀ - Real.log (1 / δ j))
  obtain ⟨x, y, hxy, hsum, hpos⟩ :=
    farkas_finset (none : Option (Fin N)) (Finset.univ.erase none) v
  rw [Finset.insert_erase (Finset.mem_univ none)] at hxy hsum
  have hx_none : x none = 0 := by
    by_contra hx_ne
    have hx_pos : 0 < x none := lt_of_le_of_ne (hxy none (Finset.mem_univ none)).1 (Ne.symm hx_ne)
    rw [Fintype.sum_option] at hsum
    have hfst := congrArg Prod.fst hsum
    have hsnd := congrArg Prod.snd hsum
    simp only [v, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, Prod.fst_sum,
      Prod.fst_zero] at hfst
    simp only [v, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, Prod.snd_sum,
      Prod.snd_zero] at hsnd
    set C : ℝ := ∑ j : Fin N, x (some j)
    have hC_nonneg : ∀ j : Fin N, 0 ≤ x (some j) :=
      fun j ↦ (hxy (some j) (Finset.mem_univ _)).1
    have hC_ne : C ≠ 0 := by
      intro hC0
      have hx0 : ∀ j : Fin N, x (some j) = 0 :=
        fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hC_nonneg i).mp hC0 j
          (Finset.mem_univ j)
      simp only [hx0, zero_mul, Finset.sum_const_zero, add_zero] at hsnd
      exact hx_ne hsnd
    have hC_pos : 0 < C :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hC_nonneg j) hC_ne.symm
    let θ : Fin N → ℝ := fun j ↦ x (some j) / C
    have hθ₀ : ∀ j, 0 ≤ θ j := fun j ↦ div_nonneg (hC_nonneg j) hC_pos.le
    have hθ₁ : ∑ j, θ j = 1 := by
      simp_rw [θ, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hC_ne
    have hθ_α : ∑ j, θ j • α j = α₀ := by
      ext r
      have hfr := congrFun hfst r
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hfr
      have hxr : ∑ j : Fin N, x (some j) * α j r = C * α₀ r := sub_eq_zero.mp hfr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, θ]
      calc
        ∑ j : Fin N, x (some j) / C * α j r
          = (∑ j : Fin N, x (some j) * α j r) * C⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = α₀ r := by
            rw [hxr, mul_comm C (α₀ r), mul_assoc, mul_inv_cancel₀ hC_ne, mul_one]
    have hmem : (α₀, ∑ j, θ j * Real.log (1 / δ j)) ∈ hullSet α δ :=
      mem_hullSet_iff.mpr ⟨θ, hθ₀, hθ₁, hθ_α, rfl⟩
    have hle : ∑ j, θ j * Real.log (1 / δ j) ≤ S₀ := le_upperEnvelope hmem
    have hstrict : S₀ < ∑ j, θ j * Real.log (1 / δ j) := by
      have hsum_log : ∑ j : Fin N, x (some j) * Real.log (1 / δ j) = C * S₀ + x none := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsnd
        linarith
      have hdiv_log : ∑ j : Fin N, θ j * Real.log (1 / δ j) = S₀ + x none / C := by
        calc
          ∑ j : Fin N, θ j * Real.log (1 / δ j)
            = (∑ j : Fin N, x (some j) * Real.log (1 / δ j)) / C := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [θ, div_eq_mul_inv]
              ring
          _ = (C * S₀ + x none) / C := by rw [hsum_log]
          _ = S₀ + x none / C := by rw [add_div, mul_div_cancel_left₀ _ hC_ne]
      linarith [div_pos hx_pos hC_pos]
    exact lt_irrefl _ (hle.trans_lt hstrict)
  have hy_pos : 0 < y.2 := by
    rw [hx_none, zero_add] at hpos
    simpa [pairVal, v] using hpos
  let η : Fin k → ℝ := fun s ↦ y.1 s / y.2
  let a : ℝ := S₀ - ∑ s, α₀ s * η s
  refine ⟨η, a, isSupportHyperplane_iff_vertex.mpr ⟨?_, by simp [a, S₀]⟩⟩
  intro j
  have hj := (hxy (some j) (Finset.mem_univ (some j))).2
  simp only [pairVal, v, Pi.sub_apply] at hj
  have hdiv : Real.log (1 / δ j) - S₀ ≤ ∑ s, (α j s - α₀ s) * η s := by
    have hj' : (Real.log (1 / δ j) - S₀) * y.2 ≤ ∑ s, (α j s - α₀ s) * y.1 s := by linarith
    have hj'' := (le_div_iff₀ hy_pos).mpr hj'
    refine hj''.trans_eq ?_
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [η, div_eq_mul_inv]
    ring
  have hexp : ∑ s, (α j s - α₀ s) * η s = (∑ s, α j s * η s) - ∑ s, α₀ s * η s := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  dsimp only [a]
  linarith
end SupportHyperplane

/-! ### Carathéodory active simplex on a supporting hyperplane -/

section SupportSimplex

variable {k N : ℕ}

/-- Finset of indices `j : Fin N` whose lifted vertex `(α j, log (1 / δ j))` lies on the
hyperplane `z = ⟨β, η⟩ + a`. -/
noncomputable def supportHyperplaneIndices (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ)
    (η : Fin k → ℝ) (a : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ Real.log (1 / δ j) = (∑ s, α j s * η s) + a

/-- Unfolding identity for `supportHyperplaneIndices`. -/
theorem supportHyperplaneIndices_def (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ)
    (η : Fin k → ℝ) (a : ℝ) :
    supportHyperplaneIndices α δ η a =
      Finset.univ.filter fun j : Fin N ↦ Real.log (1 / δ j) = (∑ s, α j s * η s) + a := by rfl

/-- Membership characterization for `supportHyperplaneIndices`. -/
@[simp, grind =]
theorem mem_supportHyperplaneIndices {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {η : Fin k → ℝ} {a : ℝ} {j : Fin N} :
    j ∈ supportHyperplaneIndices α δ η a ↔ Real.log (1 / δ j) = (∑ s, α j s * η s) + a := by
  simp [supportHyperplaneIndices]

/-- If `z = ⟨β, η⟩ + a` supports `upperEnvelope α δ` at `α₀ ∈ convexHull ℝ (Set.range α)`, then
`α₀` lies in the convex hull of the active vertices `α j` on that hyperplane. -/
theorem mem_convexHull_supportHyperplaneIndices {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a) :
    α₀ ∈ convexHull ℝ (α '' (supportHyperplaneIndices α δ η a : Set (Fin N))) := by
  classical
  obtain ⟨θ, hθ₀, hθ₁, hθ_α, hθ_S⟩ := mem_hullSet_iff.mp (mem_hullSet_upperEnvelope (δ := δ) hα₀)
  have hdiff_nonneg : ∀ j : Fin N, 0 ≤ θ j * ((∑ s, α j s * η s) + a - Real.log (1 / δ j)) :=
    fun j ↦ mul_nonneg (hθ₀ j) (sub_nonneg.mpr (hsupp.vertex_le j))
  have hdiff_sum : ∑ j : Fin N, θ j * ((∑ s, α j s * η s) + a - Real.log (1 / δ j)) = 0 := by
    calc
      ∑ j : Fin N, θ j * ((∑ s, α j s * η s) + a - Real.log (1 / δ j))
        = (∑ j, θ j * ∑ s, α j s * η s) + (∑ j, θ j) * a -
            ∑ j, θ j * Real.log (1 / δ j) := by
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul]
      _ = (∑ s, α₀ s * η s) + a - upperEnvelope α δ α₀ := by
          rw [hθ₁, one_mul, hθ_S, ← hθ_α]
          congr 2
          simp_rw [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
            mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by rw [hsupp.upperEnvelope_eq]; ring
  have hon : ∀ j : Fin N, θ j ≠ 0 → j ∈ supportHyperplaneIndices α δ η a := by
    intro j hθj
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hdiff_nonneg i).mp hdiff_sum j
      (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj0 with h0 | hsub
    · exact False.elim (hθj h0)
    · exact mem_supportHyperplaneIndices.mpr (sub_eq_zero.mp hsub).symm
  let active : Finset (Fin N) := Finset.univ.filter fun j ↦ θ j ≠ 0
  have hsum_active : ∑ j ∈ active, θ j = 1 := by rw [Finset.sum_filter_ne_zero, hθ₁]
  have hcombo_active : ∑ j ∈ active, θ j • α j = α₀ := by
    rw [← hθ_α]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at hj
    simp [hj]
  rw [← hcombo_active]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hθ₀ j) hsum_active fun j hj ↦
    subset_convexHull ℝ _ ⟨j, Finset.mem_coe.mpr (hon j (Finset.mem_filter.mp hj).2), rfl⟩

/-- Predicate stating that `(l, idx, θ)` is a Carathéodory active simplex of `1 ≤ l ≤ k + 1`
affinely independent vertices `α (idx s)` whose lifted vertices lie on the supporting hyperplane
`z = ⟨β, η⟩ + a` and whose positive convex combination with weights `θ` equals `α₀`. -/
def IsSupportSimplex (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (α₀ η : Fin k → ℝ) (a : ℝ)
    (l : ℕ) (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ) : Prop :=
  1 ≤ l ∧ l ≤ k + 1 ∧ (∀ s : Fin l, 0 < θ s) ∧ ∑ s : Fin l, θ s = 1 ∧
  ∑ s : Fin l, θ s • α (idx s) = α₀ ∧
  (∀ s : Fin l, Real.log (1 / δ (idx s)) = (∑ r, α (idx s) r * η r) + a) ∧
  AffineIndependent ℝ (fun s : Fin l ↦ α (idx s))

/-- Unfolding identity for `IsSupportSimplex`. -/
theorem isSupportSimplex_def (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (α₀ η : Fin k → ℝ)
    (a : ℝ) (l : ℕ) (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ) :
    IsSupportSimplex α δ α₀ η a l idx θ ↔
      1 ≤ l ∧ l ≤ k + 1 ∧ (∀ s : Fin l, 0 < θ s) ∧ ∑ s : Fin l, θ s = 1 ∧
      ∑ s : Fin l, θ s • α (idx s) = α₀ ∧
      (∀ s : Fin l, Real.log (1 / δ (idx s)) = (∑ r, α (idx s) r * η r) + a) ∧
      AffineIndependent ℝ (fun s : Fin l ↦ α (idx s)) := by rfl

section SupportSimplexProjections

variable {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {α₀ η : Fin k → ℝ} {a : ℝ} {l : ℕ}
  {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}

/-- A support simplex has at least one vertex (`1 ≤ l`). -/
theorem IsSupportSimplex.one_le (h : IsSupportSimplex α δ α₀ η a l idx θ) : 1 ≤ l := by exact h.1

/-- A support simplex has positive cardinality (`0 < l`). -/
theorem IsSupportSimplex.pos (h : IsSupportSimplex α δ α₀ η a l idx θ) : 0 < l := by
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one h.1

/-- Carathéodory upper bound `l ≤ k + 1` on the number of active simplex vertices. -/
theorem IsSupportSimplex.le_succ (h : IsSupportSimplex α δ α₀ η a l idx θ) : l ≤ k + 1 := by
  exact h.2.1

/-- Strict positivity `0 < θ s` of each active simplex weight. -/
theorem IsSupportSimplex.theta_pos (h : IsSupportSimplex α δ α₀ η a l idx θ) (s : Fin l) :
    0 < θ s := by exact h.2.2.1 s

/-- Nonnegativity `0 ≤ θ s` of each active simplex weight. -/
theorem IsSupportSimplex.theta_nonneg (h : IsSupportSimplex α δ α₀ η a l idx θ) (s : Fin l) :
    0 ≤ θ s := by exact (h.theta_pos s).le

/-- Active simplex weights sum to `1`. -/
theorem IsSupportSimplex.sum_theta (h : IsSupportSimplex α δ α₀ η a l idx θ) :
    ∑ s : Fin l, θ s = 1 := by exact h.2.2.2.1

/-- The weighted combination of active simplex vertices equals `α₀`. -/
theorem IsSupportSimplex.combo_alpha (h : IsSupportSimplex α δ α₀ η a l idx θ) :
    ∑ s : Fin l, θ s • α (idx s) = α₀ := by exact h.2.2.2.2.1

/-- Coordinatewise form of `IsSupportSimplex.combo_alpha`. -/
theorem IsSupportSimplex.combo_alpha_apply (h : IsSupportSimplex α δ α₀ η a l idx θ)
    (r : Fin k) : ∑ s : Fin l, θ s * α (idx s) r = α₀ r := by
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h.combo_alpha r

/-- Every active simplex vertex lies on the supporting hyperplane `z = ⟨β, η⟩ + a`. -/
theorem IsSupportSimplex.on_hyperplane (h : IsSupportSimplex α δ α₀ η a l idx θ) (s : Fin l) :
    Real.log (1 / δ (idx s)) = (∑ r, α (idx s) r * η r) + a := by exact h.2.2.2.2.2.1 s

/-- The active simplex vertices `α (idx s)` are affinely independent over `ℝ`. -/
theorem IsSupportSimplex.affineIndependent (h : IsSupportSimplex α δ α₀ η a l idx θ) :
    AffineIndependent ℝ (fun s : Fin l ↦ α (idx s)) := by exact h.2.2.2.2.2.2

/-- Any point admitting a support simplex lies in `convexHull ℝ (Set.range α)`. -/
theorem IsSupportSimplex.mem_convexHull (h : IsSupportSimplex α δ α₀ η a l idx θ) :
    α₀ ∈ convexHull ℝ (Set.range α) := by
  exact mem_convexHull_of_exists_fintype θ (fun s ↦ α (idx s)) h.theta_nonneg h.sum_theta
    (fun s ↦ Set.mem_range_self (idx s)) h.combo_alpha

end SupportSimplexProjections

/-- On a supporting hyperplane, the convex combination of active vertex heights equals
`upperEnvelope α δ α₀`. -/
theorem IsSupportSimplex.sum_theta_log_inv_delta {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} {l : ℕ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hsupp : IsSupportHyperplane α δ α₀ η a) (h : IsSupportSimplex α δ α₀ η a l idx θ) :
    ∑ s : Fin l, θ s * Real.log (1 / δ (idx s)) = upperEnvelope α δ α₀ := by
  calc
    ∑ s : Fin l, θ s * Real.log (1 / δ (idx s))
      = ∑ s : Fin l, θ s * ((∑ r, α (idx s) r * η r) + a) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [h.on_hyperplane s]
    _ = (∑ s : Fin l, θ s * ∑ r, α (idx s) r * η r) + (∑ s : Fin l, θ s) * a := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (∑ r, α₀ r * η r) + a := by
        rw [h.sum_theta, one_mul]
        congr 1
        calc
          ∑ s : Fin l, θ s * ∑ r, α (idx s) r * η r
            = ∑ s : Fin l, ∑ r, θ s * α (idx s) r * η r := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              ring
          _ = ∑ r, (∑ s : Fin l, θ s * α (idx s) r) * η r := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
          _ = ∑ r, α₀ r * η r := by simp_rw [h.combo_alpha_apply]
    _ = upperEnvelope α δ α₀ := hsupp.upperEnvelope_eq.symm

/-- **Carathéodory active-simplex theorem**: for any `α₀ ∈ convexHull ℝ (Set.range α)` and any
supporting hyperplane `z = ⟨β, η⟩ + a` to `upperEnvelope α δ` at `α₀`, there exist `1 ≤ l ≤ k + 1`,
an embedding `idx : Fin l ↪ Fin N`, and positive weights `θ : Fin l → ℝ` forming a support
simplex. -/
theorem exists_isSupportSimplex {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} {α₀ η : Fin k → ℝ}
    {a : ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) (hsupp : IsSupportHyperplane α δ α₀ η a) :
    ∃ (l : ℕ) (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ),
      IsSupportSimplex α δ α₀ η a l idx θ := by
  classical
  have hmem := mem_convexHull_supportHyperplaneIndices hα₀ hsupp
  obtain ⟨ι, _, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hw_combo⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp at hw_sum
  set l : ℕ := Fintype.card ι
  have hl_pos : 1 ≤ l := Fintype.card_pos
  have hl_le : l ≤ k + 1 := by
    calc
      l ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := hz_aff.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (Fin k → ℝ) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = k + 1 := by rw [Module.finrank_fin_fun]
  let e : Fin l ≃ ι := (Fintype.equivFin ι).symm
  have hex : ∀ s : Fin l, ∃ j ∈ supportHyperplaneIndices α δ η a, α j = z (e s) := by
    intro s
    obtain ⟨j, hj, hj_eq⟩ := hz_sub (Set.mem_range_self (e s))
    exact ⟨j, Finset.mem_coe.mp hj, hj_eq⟩
  let idxFun : Fin l → Fin N := fun s ↦ (hex s).choose
  have hidx_mem : ∀ s : Fin l, idxFun s ∈ supportHyperplaneIndices α δ η a :=
    fun s ↦ (hex s).choose_spec.1
  have hidx_eq : ∀ s : Fin l, α (idxFun s) = z (e s) :=
    fun s ↦ (hex s).choose_spec.2
  have haff : AffineIndependent ℝ (fun s : Fin l ↦ α (idxFun s)) := by
    have hfun : (fun s : Fin l ↦ α (idxFun s)) = z ∘ e := funext hidx_eq
    rw [hfun]
    exact hz_aff.comp_embedding e.toEmbedding
  have hinj : Function.Injective idxFun :=
    Function.Injective.of_comp (f := α) haff.injective
  let idx : Fin l ↪ Fin N := ⟨idxFun, hinj⟩
  let θ : Fin l → ℝ := fun s ↦ w (e s)
  refine ⟨l, idx, θ, hl_pos, hl_le, fun s ↦ hw_pos (e s), ?_, ?_, ?_, haff⟩
  · exact (Equiv.sum_comp e w).trans hw_sum
  · calc
      ∑ s : Fin l, θ s • α (idx s)
        = ∑ s : Fin l, w (e s) • z (e s) :=
          Finset.sum_congr rfl fun s _ ↦ by simp [θ, idx, hidx_eq]
      _ = ∑ i : ι, w i • z i := Equiv.sum_comp e fun i ↦ w i • z i
      _ = α₀ := hw_combo
  · intro s
    exact mem_supportHyperplaneIndices.mp (hidx_mem s)

/-- Combined existence of a supporting hyperplane and a Carathéodory support simplex for any
`α₀ ∈ convexHull ℝ (Set.range α)`. -/
theorem exists_supportHyperplane_and_simplex {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    ∃ (η : Fin k → ℝ) (a : ℝ) (l : ℕ) (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ),
      IsSupportHyperplane α δ α₀ η a ∧ IsSupportSimplex α δ α₀ η a l idx θ := by
  obtain ⟨η, a, hsupp⟩ := exists_isSupportHyperplane α δ α₀
  obtain ⟨l, idx, θ, hsimp⟩ := exists_isSupportSimplex hα₀ hsupp
  exact ⟨η, a, l, idx, θ, hsupp, hsimp⟩

/-- In one dimension (`k = 1`), if `α₀ ∉ Set.range α`, every Carathéodory support simplex at `α₀`
has cardinality `l = 2`. -/
theorem IsSupportSimplex.eq_two_of_notMem_range {α : Fin N → Fin 1 → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin 1 → ℝ} {a : ℝ} {l : ℕ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (h : IsSupportSimplex α δ α₀ η a l idx θ) (hnot : α₀ ∉ Set.range α) :
    l = 2 := by
  have h1 : 1 ≤ l := h.one_le
  have h2 : l ≤ 2 := h.le_succ
  rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
  · exfalso
    have hθ0 : θ 0 = 1 := by simpa using h.sum_theta
    have hα0 : α (idx 0) = α₀ := by simpa [hθ0] using h.combo_alpha
    exact hnot ⟨idx 0, hα0⟩
  · rfl

/-- When `l = 2`, the second simplex weight satisfies `θ 1 = 1 - θ 0`. -/
theorem IsSupportSimplex.theta_one_eq_sub {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} {idx : Fin 2 ↪ Fin N} {θ : Fin 2 → ℝ}
    (h : IsSupportSimplex α δ α₀ η a 2 idx θ) :
    θ 1 = 1 - θ 0 := by
  have hsum : θ 0 + θ 1 = 1 := by simpa [Fin.sum_univ_two] using h.sum_theta
  linarith

/-- When `l = 2`, `α₀ = θ 0 • α (idx 0) + (1 - θ 0) • α (idx 1)`. -/
theorem IsSupportSimplex.combo_alpha_two {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} {idx : Fin 2 ↪ Fin N} {θ : Fin 2 → ℝ}
    (h : IsSupportSimplex α δ α₀ η a 2 idx θ) :
    θ 0 • α (idx 0) + (1 - θ 0) • α (idx 1) = α₀ := by
  have hcomb : θ 0 • α (idx 0) + θ 1 • α (idx 1) = α₀ := by
    simpa [Fin.sum_univ_two] using h.combo_alpha
  rwa [h.theta_one_eq_sub] at hcomb

end SupportSimplex

/-! ### Exponential duality, nonnegative Carlson minimum, and two-point reduction -/

section DualityAndCarlsonMinimum

variable {k N : ℕ}

/-- The set of weighted geometric products `∏ j, d j ^ w j` over all convex combinations `w` of
`α` equal to `α₀`. -/
noncomputable def convexComboProds (α : Fin N → Fin k → ℝ) (d : Fin N → ℝ)
    (α₀ : Fin k → ℝ) : Set ℝ :=
  { val : ℝ | ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
    ∑ j, w j • α j = α₀ ∧ val = ∏ j : Fin N, d j ^ w j }

/-- Unfolding identity for `convexComboProds`. -/
theorem convexComboProds_def (α : Fin N → Fin k → ℝ) (d : Fin N → ℝ) (α₀ : Fin k → ℝ) :
    convexComboProds α d α₀ =
      { val : ℝ | ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        ∑ j, w j • α j = α₀ ∧ val = ∏ j : Fin N, d j ^ w j } := by
  rfl

/-- Membership characterization for `convexComboProds`. -/
@[simp, grind =]
theorem mem_convexComboProds {α : Fin N → Fin k → ℝ} {d : Fin N → ℝ} {α₀ : Fin k → ℝ}
    {val : ℝ} :
    val ∈ convexComboProds α d α₀ ↔
      ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        ∑ j, w j • α j = α₀ ∧ val = ∏ j : Fin N, d j ^ w j := by rfl

/-- For positive `δ`, `exp (-upperEnvelope α δ α₀)` equals the active simplex product
`∏ s, δ (idx s) ^ θ s`. -/
theorem IsSupportSimplex.exp_neg_upperEnvelope_eq_prod {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a : ℝ} {l : ℕ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hδ : ∀ j, 0 < δ j) (hsupp : IsSupportHyperplane α δ α₀ η a)
    (h : IsSupportSimplex α δ α₀ η a l idx θ) :
    Real.exp (-upperEnvelope α δ α₀) = ∏ s : Fin l, δ (idx s) ^ θ s := by
  rw [← h.sum_theta_log_inv_delta hsupp]
  have hneg : -(∑ s : Fin l, θ s * Real.log (1 / δ (idx s))) =
      ∑ s : Fin l, Real.log (δ (idx s)) * θ s := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [one_div, Real.log_inv]
    ring
  rw [hneg, Real.exp_sum]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [← Real.rpow_def_of_pos (hδ (idx s))]

/-- Extending simplex weights `θ : Fin l → ℝ` along `idx : Fin l ↪ Fin N` by zero preserves
nonnegativity, unit sum, the convex combination of `α`, and the product `∏ d ^ w`. -/
private lemma extend_simplex_spec {l : ℕ} (α : Fin N → Fin k → ℝ) (d : Fin N → ℝ)
    {α₀ : Fin k → ℝ} (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ)
    (hθ₀ : ∀ s, 0 ≤ θ s) (hθ₁ : ∑ s, θ s = 1) (hcomb : ∑ s, θ s • α (idx s) = α₀) :
    ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • α j = α₀ ∧
      ∏ j : Fin N, d j ^ w j = ∏ s : Fin l, d (idx s) ^ θ s := by
  classical
  let z0 : Fin N → ℝ := 0
  let w : Fin N → ℝ := Function.extend idx θ z0
  have hw_idx : ∀ s : Fin l, w (idx s) = θ s := fun s ↦ idx.injective.extend_apply θ z0 s
  have hw_not : ∀ j : Fin N, j ∉ Finset.univ.map idx → w j = 0 := by
    intro j hj
    refine Function.extend_apply' θ z0 j fun ⟨s, hs⟩ ↦ hj ?_
    exact Finset.mem_map.mpr ⟨s, Finset.mem_univ s, hs⟩
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Finset.univ.map idx
    · obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hj
      rw [hw_idx]
      exact hθ₀ s
    · rw [hw_not j hj]
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map idx))
      fun j _ hj ↦ hw_not j hj, Finset.sum_map]
    simpa [hw_idx] using hθ₁
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map idx))
      fun j _ hj ↦ by simp [hw_not j hj], Finset.sum_map]
    simpa [hw_idx] using hcomb
  · rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map idx))
      fun j _ hj ↦ by simp [hw_not j hj], Finset.prod_map]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [hw_idx]

/-- For positive `δ`, every convex combination `w` of `α` equal to `α₀` satisfies
`exp (-upperEnvelope α δ α₀) ≤ ∏ j, δ j ^ w j`. -/
theorem exp_neg_upperEnvelope_le_prod {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ : Fin k → ℝ} (hδ : ∀ j, 0 < δ j) {w : Fin N → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) (hw_α : ∑ j, w j • α j = α₀) :
    Real.exp (-upperEnvelope α δ α₀) ≤ ∏ j : Fin N, δ j ^ w j := by
  have hmem : (α₀, ∑ j, w j * Real.log (1 / δ j)) ∈ hullSet α δ :=
    mem_hullSet_iff.mpr ⟨w, hw₀, hw₁, hw_α, rfl⟩
  have hle : -(upperEnvelope α δ α₀) ≤ ∑ j, Real.log (δ j) * w j := by
    have h1 := le_upperEnvelope hmem
    have h2 : -(∑ j, w j * Real.log (1 / δ j)) = ∑ j, Real.log (δ j) * w j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_div, Real.log_inv]
      ring
    linarith
  calc
    Real.exp (-upperEnvelope α δ α₀)
      ≤ Real.exp (∑ j, Real.log (δ j) * w j) := Real.exp_le_exp.mpr hle
    _ = ∏ j : Fin N, Real.exp (Real.log (δ j) * w j) := Real.exp_sum _ _
    _ = ∏ j : Fin N, δ j ^ w j :=
        Finset.prod_congr rfl fun j _ ↦ (Real.rpow_def_of_pos (hδ j) (w j)).symm

/-- For positive `δ` and `α₀ ∈ convexHull ℝ (Set.range α)`, `exp (-upperEnvelope α δ α₀)` is the
least element of `convexComboProds α δ α₀`. -/
theorem isLeast_convexComboProds_exp_neg_upperEnvelope {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ : Fin k → ℝ} (hδ : ∀ j, 0 < δ j) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    IsLeast (convexComboProds α δ α₀) (Real.exp (-upperEnvelope α δ α₀)) := by
  obtain ⟨η, a, l, idx, θ, hsupp, hsimp⟩ := exists_supportHyperplane_and_simplex (δ := δ) hα₀
  obtain ⟨w, hw₀, hw₁, hw_α, hw_prod⟩ :=
    extend_simplex_spec α δ idx θ hsimp.theta_nonneg hsimp.sum_theta hsimp.combo_alpha
  refine ⟨⟨w, hw₀, hw₁, hw_α, ?_⟩, ?_⟩
  · rw [hsimp.exp_neg_upperEnvelope_eq_prod hδ hsupp, hw_prod]
  · rintro _ ⟨w', hw₀', hw₁', hw_α', rfl⟩
    exact exp_neg_upperEnvelope_le_prod hδ hw₀' hw₁' hw_α'

/-- For positive `δ` and `α₀ ∈ convexHull ℝ (Set.range α)`, `sInf (convexComboProds α δ α₀)` equals
`exp (-upperEnvelope α δ α₀)`. -/
theorem sInf_convexComboProds_eq_exp_neg_upperEnvelope {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ : Fin k → ℝ} (hδ : ∀ j, 0 < δ j) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    sInf (convexComboProds α δ α₀) = Real.exp (-upperEnvelope α δ α₀) := by
  exact (isLeast_convexComboProds_exp_neg_upperEnvelope hδ hα₀).csInf_eq

/-- For any nonnegative `d : Fin N → ℝ` (`∀ j, 0 ≤ d j`) and `α₀ ∈ convexHull ℝ (Set.range α)`,
there exists an affinely independent simplex of `1 ≤ l ≤ k + 1` vertices with positive weights
achieving the minimum of `convexComboProds α d α₀`. -/
theorem exists_simplex_isLeast_convexComboProds {α : Fin N → Fin k → ℝ} {d : Fin N → ℝ}
    {α₀ : Fin k → ℝ} (hd : ∀ j, 0 ≤ d j) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    ∃ (l : ℕ) (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ),
      1 ≤ l ∧ l ≤ k + 1 ∧ (∀ s, 0 < θ s) ∧ ∑ s, θ s = 1 ∧ ∑ s, θ s • α (idx s) = α₀ ∧
      AffineIndependent ℝ (fun s ↦ α (idx s)) ∧
      IsLeast (convexComboProds α d α₀) (∏ s : Fin l, d (idx s) ^ θ s) := by
  classical
  by_cases hzero : ∃ (w : Fin N → ℝ), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∑ j, w j • α j = α₀ ∧ ∃ j₀, 0 < w j₀ ∧ d j₀ = 0
  · obtain ⟨w₀, hw₀_nonneg, hw₀_sum, hw₀_α, j₀, hw₀_pos, hdj₀⟩ := hzero
    let δ_aux : Fin N → ℝ := fun j ↦ if d j = 0 then Real.exp (-1) else 1
    have hlog_aux : ∀ j : Fin N, Real.log (1 / δ_aux j) = if d j = 0 then 1 else 0 := by
      intro j
      simp only [δ_aux]
      split_ifs
      · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      · simp
    obtain ⟨η, a, l, idx, θ, hsupp, hsimp⟩ :=
      exists_supportHyperplane_and_simplex (δ := δ_aux) hα₀
    have hS_pos : 0 < upperEnvelope α δ_aux α₀ := by
      have hm : (α₀, ∑ j, w₀ j * Real.log (1 / δ_aux j)) ∈ hullSet α δ_aux :=
        mem_hullSet_iff.mpr ⟨w₀, hw₀_nonneg, hw₀_sum, hw₀_α, rfl⟩
      refine lt_of_lt_of_le ?_ (le_upperEnvelope hm)
      have hterm_nonneg : ∀ j : Fin N, 0 ≤ w₀ j * Real.log (1 / δ_aux j) := by
        intro j
        rw [hlog_aux]
        split_ifs
        · exact mul_nonneg (hw₀_nonneg j) zero_le_one
        · simp
      refine lt_of_lt_of_le (b := w₀ j₀ * Real.log (1 / δ_aux j₀)) ?_
        (Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ j₀))
      rw [hlog_aux j₀, ite_eq_left hdj₀, mul_one]
      exact hw₀_pos
    have hsum_pos : 0 < ∑ s : Fin l, θ s * Real.log (1 / δ_aux (idx s)) := by
      rwa [hsimp.sum_theta_log_inv_delta hsupp]
    have hex_zero : ∃ s₀ : Fin l, d (idx s₀) = 0 := by
      by_contra hall
      push Not at hall
      have hzero_sum : ∑ s : Fin l, θ s * Real.log (1 / δ_aux (idx s)) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [hlog_aux (idx s), ite_eq_right (hall s), mul_zero]
      linarith
    obtain ⟨s₀, hs₀⟩ := hex_zero
    have hprod_zero : ∏ s : Fin l, d (idx s) ^ θ s = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀)
        (by rw [hs₀, Real.zero_rpow (hsimp.theta_pos s₀).ne'])
    obtain ⟨w_ext, hw_ext₀, hw_ext₁, hw_ext_α, hw_ext_prod⟩ :=
      extend_simplex_spec α d idx θ hsimp.theta_nonneg hsimp.sum_theta hsimp.combo_alpha
    refine ⟨l, idx, θ, hsimp.one_le, hsimp.le_succ, hsimp.theta_pos, hsimp.sum_theta,
      hsimp.combo_alpha, hsimp.affineIndependent, ⟨⟨w_ext, hw_ext₀, hw_ext₁, hw_ext_α,
      hw_ext_prod.symm⟩, ?_⟩⟩
    rintro _ ⟨w', -, -, -, rfl⟩
    rw [hprod_zero]
    exact Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hd j) (w' j)
  · push Not at hzero
    let δ_pos : Fin N → ℝ := fun j ↦ if 0 < d j then d j else 1
    have hδ_pos : ∀ j : Fin N, 0 < δ_pos j := by
      intro j
      simp only [δ_pos]
      split_ifs with h
      · exact h
      · exact zero_lt_one
    have hprod_eq : ∀ w : Fin N → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → ∑ j, w j • α j = α₀ →
        ∏ j : Fin N, d j ^ w j = ∏ j : Fin N, δ_pos j ^ w j := by
      intro w hw₀ hw₁ hw_α
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rcases eq_or_lt_of_le (hw₀ j) with hwj0 | hwj_pos
      · simp [← hwj0]
      · have hdj_ne : d j ≠ 0 := hzero w hw₀ hw₁ hw_α j hwj_pos
        have hdj_pos : 0 < d j := lt_of_le_of_ne (hd j) hdj_ne.symm
        simp [δ_pos, hdj_pos]
    obtain ⟨η, a, l, idx, θ, hsupp, hsimp⟩ :=
      exists_supportHyperplane_and_simplex (δ := δ_pos) hα₀
    obtain ⟨w_ext, hw_ext₀, hw_ext₁, hw_ext_α, hw_ext_prod_d⟩ :=
      extend_simplex_spec α d idx θ hsimp.theta_nonneg hsimp.sum_theta hsimp.combo_alpha
    have hw_ext_prod_pos : ∏ j : Fin N, δ_pos j ^ w_ext j = ∏ s : Fin l, δ_pos (idx s) ^ θ s := by
      have hidx_eq : ∀ s : Fin l, d (idx s) ^ θ s = δ_pos (idx s) ^ θ s := by
        intro s
        have hdj_ne : d (idx s) ≠ 0 := by
          by_contra h0
          have hp0 : ∏ j : Fin N, d j ^ w_ext j = 0 := by
            rw [hw_ext_prod_d]
            exact Finset.prod_eq_zero (Finset.mem_univ s)
              (by rw [h0, Real.zero_rpow (hsimp.theta_pos s).ne'])
          obtain ⟨j₁, -, hj₁⟩ := Finset.prod_eq_zero_iff.mp hp0
          have hw₁_ne : w_ext j₁ ≠ 0 := fun h ↦ by simp [h] at hj₁
          have hw₁_pos : 0 < w_ext j₁ := lt_of_le_of_ne (hw_ext₀ j₁) hw₁_ne.symm
          have hdj₁_ne : d j₁ ≠ 0 := hzero w_ext hw_ext₀ hw_ext₁ hw_ext_α j₁ hw₁_pos
          have hdj₁_pos : 0 < d j₁ := lt_of_le_of_ne (hd j₁) hdj₁_ne.symm
          exact (Real.rpow_pos_of_pos hdj₁_pos (w_ext j₁)).ne' hj₁
        have hdj_pos : 0 < d (idx s) := lt_of_le_of_ne (hd (idx s)) hdj_ne.symm
        simp [δ_pos, hdj_pos]
      rw [← hprod_eq w_ext hw_ext₀ hw_ext₁ hw_ext_α, hw_ext_prod_d]
      exact Finset.prod_congr rfl fun s _ ↦ hidx_eq s
    have hleast_pos := isLeast_convexComboProds_exp_neg_upperEnvelope hδ_pos hα₀
    have hexp_eq := hsimp.exp_neg_upperEnvelope_eq_prod hδ_pos hsupp
    have hprod_d_eq_pos : ∏ s : Fin l, d (idx s) ^ θ s = ∏ s : Fin l, δ_pos (idx s) ^ θ s := by
      rw [← hw_ext_prod_d, ← hw_ext_prod_pos]
      exact hprod_eq w_ext hw_ext₀ hw_ext₁ hw_ext_α
    refine ⟨l, idx, θ, hsimp.one_le, hsimp.le_succ, hsimp.theta_pos, hsimp.sum_theta,
      hsimp.combo_alpha, hsimp.affineIndependent, ⟨⟨w_ext, hw_ext₀, hw_ext₁, hw_ext_α,
      hw_ext_prod_d.symm⟩, ?_⟩⟩
    rintro _ ⟨w', hw₀', hw₁', hw_α', rfl⟩
    rw [hprod_d_eq_pos, ← hexp_eq, hprod_eq w' hw₀' hw₁' hw_α']
    exact hleast_pos.2 ⟨w', hw₀', hw₁', hw_α', rfl⟩

/-- For any nonnegative `d : Fin N → ℝ` and `α₀ ∈ convexHull ℝ (Set.range α)`, the set
`convexComboProds α d α₀` attains its greatest lower bound `sInf (convexComboProds α d α₀)`. -/
theorem isLeast_sInf_convexComboProds {α : Fin N → Fin k → ℝ} {d : Fin N → ℝ}
    {α₀ : Fin k → ℝ} (hd : ∀ j, 0 ≤ d j) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    IsLeast (convexComboProds α d α₀) (sInf (convexComboProds α d α₀)) := by
  obtain ⟨l, idx, θ, -, -, -, -, -, -, hleast⟩ := exists_simplex_isLeast_convexComboProds hd hα₀
  rwa [hleast.csInf_eq]

/-- Universal lower-bound characterization of `sInf (convexComboProds α d α₀)`. -/
theorem le_sInf_convexComboProds_iff {α : Fin N → Fin k → ℝ} {d : Fin N → ℝ}
    {α₀ : Fin k → ℝ} (hd : ∀ j, 0 ≤ d j) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) {c : ℝ} :
    c ≤ sInf (convexComboProds α d α₀) ↔
      ∀ w : Fin N → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → ∑ j, w j • α j = α₀ →
        c ≤ ∏ j : Fin N, d j ^ w j := by
  have hleast := isLeast_sInf_convexComboProds hd hα₀
  constructor
  · intro hc w hw₀ hw₁ hw_α
    exact hc.trans (hleast.2 ⟨w, hw₀, hw₁, hw_α, rfl⟩)
  · intro hall
    obtain ⟨w, hw₀, hw₁, hw_α, heq⟩ := hleast.1
    rw [heq]
    exact hall w hw₀ hw₁ hw_α

/-- The set of two-point weighted geometric products `d j₁ ^ lam * d j₂ ^ (1 - lam)` over
`j₁, j₂ : Fin N` and `lam ∈ [0, 1]` with `lam • α j₁ + (1 - lam) • α j₂ = α₀`, appearing in
one-dimensional Carlson-type inequalities (`k = 1`). -/
noncomputable def twoPointComboProds (α : Fin N → Fin 1 → ℝ) (d : Fin N → ℝ)
    (α₀ : Fin 1 → ℝ) : Set ℝ :=
  { val : ℝ | ∃ (j₁ j₂ : Fin N) (lam : ℝ), 0 ≤ lam ∧ lam ≤ 1 ∧
    lam • α j₁ + (1 - lam) • α j₂ = α₀ ∧ val = d j₁ ^ lam * d j₂ ^ (1 - lam) }

/-- Unfolding identity for `twoPointComboProds`. -/
theorem twoPointComboProds_def (α : Fin N → Fin 1 → ℝ) (d : Fin N → ℝ) (α₀ : Fin 1 → ℝ) :
    twoPointComboProds α d α₀ =
      { val : ℝ | ∃ (j₁ j₂ : Fin N) (lam : ℝ), 0 ≤ lam ∧ lam ≤ 1 ∧
        lam • α j₁ + (1 - lam) • α j₂ = α₀ ∧ val = d j₁ ^ lam * d j₂ ^ (1 - lam) } := by
  rfl

/-- Membership characterization for `twoPointComboProds`. -/
@[simp, grind =]
theorem mem_twoPointComboProds {α : Fin N → Fin 1 → ℝ} {d : Fin N → ℝ} {α₀ : Fin 1 → ℝ}
    {val : ℝ} :
    val ∈ twoPointComboProds α d α₀ ↔
      ∃ (j₁ j₂ : Fin N) (lam : ℝ), 0 ≤ lam ∧ lam ≤ 1 ∧
        lam • α j₁ + (1 - lam) • α j₂ = α₀ ∧ val = d j₁ ^ lam * d j₂ ^ (1 - lam) := by rfl

/-- Every two-point weighted geometric product belongs to `convexComboProds α d α₀`. -/
theorem twoPointComboProds_subset_convexComboProds {α : Fin N → Fin 1 → ℝ} {d : Fin N → ℝ}
    {α₀ : Fin 1 → ℝ} (hd : ∀ j, 0 ≤ d j) :
    twoPointComboProds α d α₀ ⊆ convexComboProds α d α₀ := by
  classical
  rintro _ ⟨j₁, j₂, lam, hlam₀, hlam₁, hcomb, rfl⟩
  by_cases hjj : j₁ = j₂
  · subst hjj
    have hα_eq : α j₁ = α₀ := by
      have h1 : (lam + (1 - lam)) • α j₁ = α₀ := by rwa [add_smul]
      simpa using h1
    refine ⟨Pi.single j₁ 1, fun j ↦ ?_, by simp, ?_, ?_⟩
    · by_cases h : j = j₁ <;> simp [h]
    · rw [Fintype.sum_eq_single j₁ (fun j hj ↦ by simp [hj])]
      simpa using hα_eq
    · rw [Finset.prod_eq_single j₁ (fun j _ hj ↦ by simp [hj]) (by simp)]
      rw [Pi.single_eq_same, ← Real.rpow_add_of_nonneg (hd j₁) hlam₀ (sub_nonneg.mpr hlam₁),
        add_sub_cancel]
  · let w : Fin N → ℝ := fun j ↦ if j = j₁ then lam else if j = j₂ then 1 - lam else 0
    have hw_not : ∀ j : Fin N, j ∉ ({j₁, j₂} : Finset (Fin N)) → w j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [w, hj.1, hj.2]
    refine ⟨w, fun j ↦ ?_, ?_, ?_, ?_⟩
    · simp only [w]
      split_ifs <;> linarith
    · rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin N)))
        fun j _ hj ↦ hw_not j hj, Finset.sum_pair hjj]
      simp [w, Ne.symm hjj]
    · rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin N)))
        fun j _ hj ↦ by simp [hw_not j hj], Finset.sum_pair hjj]
      simpa [w, Ne.symm hjj] using hcomb
    · rw [← Finset.prod_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin N)))
        fun j _ hj ↦ by simp [hw_not j hj], Finset.prod_pair hjj]
      simp [w, Ne.symm hjj]

/-- In one dimension (`k = 1`), the `N`-variable minimum of `convexComboProds α d α₀` is attained
by a two-point combination `(j₁, j₂, lam)` in `twoPointComboProds α d α₀`. -/
theorem exists_twoPoint_isLeast_convexComboProds {α : Fin N → Fin 1 → ℝ} {d : Fin N → ℝ}
    {α₀ : Fin 1 → ℝ} (hd : ∀ j, 0 ≤ d j) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    ∃ (j₁ j₂ : Fin N) (lam : ℝ), 0 ≤ lam ∧ lam ≤ 1 ∧
      lam • α j₁ + (1 - lam) • α j₂ = α₀ ∧
      IsLeast (convexComboProds α d α₀) (d j₁ ^ lam * d j₂ ^ (1 - lam)) ∧
      IsLeast (twoPointComboProds α d α₀) (d j₁ ^ lam * d j₂ ^ (1 - lam)) := by
  obtain ⟨l, idx, θ, hl₁, hl₂, hθ_pos, hθ_sum, hcomb, -, hleast⟩ :=
    exists_simplex_isLeast_convexComboProds hd hα₀
  have hsub := twoPointComboProds_subset_convexComboProds (α := α) (α₀ := α₀) hd
  rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
  · have hθ0 : θ 0 = 1 := by simpa using hθ_sum
    have hα0 : α (idx 0) = α₀ := by simpa [hθ0] using hcomb
    have hprod : ∏ s : Fin 1, d (idx s) ^ θ s =
        d (idx 0) ^ (1 : ℝ) * d (idx 0) ^ (1 - (1 : ℝ)) := by
      simp [hθ0]
    rw [hprod] at hleast
    have hmem2 : d (idx 0) ^ (1 : ℝ) * d (idx 0) ^ (1 - (1 : ℝ)) ∈ twoPointComboProds α d α₀ :=
      ⟨idx 0, idx 0, 1, zero_le_one, le_rfl, by simp [hα0], rfl⟩
    exact ⟨idx 0, idx 0, 1, zero_le_one, le_rfl, by simp [hα0], hleast,
      ⟨hmem2, fun x hx ↦ hleast.2 (hsub hx)⟩⟩
  · have hθ01 : θ 0 + θ 1 = 1 := by simpa [Fin.sum_univ_two] using hθ_sum
    have hθ1_eq : θ 1 = 1 - θ 0 := by linarith
    have hlam0 : 0 ≤ θ 0 := (hθ_pos 0).le
    have hlam1 : θ 0 ≤ 1 := by linarith [hθ_pos 1]
    have hcomb2 : θ 0 • α (idx 0) + (1 - θ 0) • α (idx 1) = α₀ := by
      have hc : θ 0 • α (idx 0) + θ 1 • α (idx 1) = α₀ := by
        simpa [Fin.sum_univ_two] using hcomb
      rwa [hθ1_eq] at hc
    have hprod : ∏ s : Fin 2, d (idx s) ^ θ s = d (idx 0) ^ θ 0 * d (idx 1) ^ (1 - θ 0) := by
      simp [Fin.prod_univ_two, hθ1_eq]
    rw [hprod] at hleast
    have hmem2 : d (idx 0) ^ θ 0 * d (idx 1) ^ (1 - θ 0) ∈ twoPointComboProds α d α₀ :=
      ⟨idx 0, idx 1, θ 0, hlam0, hlam1, hcomb2, rfl⟩
    exact ⟨idx 0, idx 1, θ 0, hlam0, hlam1, hcomb2, hleast,
      ⟨hmem2, fun x hx ↦ hleast.2 (hsub hx)⟩⟩

/-- In one dimension (`k = 1`), `sInf (convexComboProds α d α₀)` is the least element of
`twoPointComboProds α d α₀`. -/
theorem isLeast_twoPointComboProds {α : Fin N → Fin 1 → ℝ} {d : Fin N → ℝ}
    {α₀ : Fin 1 → ℝ} (hd : ∀ j, 0 ≤ d j) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    IsLeast (twoPointComboProds α d α₀) (sInf (convexComboProds α d α₀)) := by
  obtain ⟨j₁, j₂, lam, -, -, -, hleastN, hleast2⟩ :=
    exists_twoPoint_isLeast_convexComboProds hd hα₀
  rwa [hleastN.csInf_eq]

/-- In one dimension (`k = 1`), `sInf (twoPointComboProds α d α₀)` equals
`sInf (convexComboProds α d α₀)`. -/
theorem sInf_twoPointComboProds_eq {α : Fin N → Fin 1 → ℝ} {d : Fin N → ℝ}
    {α₀ : Fin 1 → ℝ} (hd : ∀ j, 0 ≤ d j) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    sInf (twoPointComboProds α d α₀) = sInf (convexComboProds α d α₀) := by
  exact (isLeast_twoPointComboProds hd hα₀).csInf_eq

end DualityAndCarlsonMinimum

/-! ### Auxiliary weights `\widehat{\lambda}_s` and pointwise multiplier convexity inequality -/

section SupportLambda

variable {k l N : ℕ}

/-- Auxiliary weight `(θ s / δ (idx s) ^ p) * exp (-p * S₀)` associated with the `s`-th vertex of
an active support simplex. -/
noncomputable def supportLambda (δ : Fin N → ℝ) (S₀ p : ℝ) (idx : Fin l ↪ Fin N)
    (θ : Fin l → ℝ) (s : Fin l) : ℝ :=
  (θ s / δ (idx s) ^ p) * Real.exp (-p * S₀)

/-- Unfolding identity for `supportLambda`. -/
theorem supportLambda_def (δ : Fin N → ℝ) (S₀ p : ℝ) (idx : Fin l ↪ Fin N)
    (θ : Fin l → ℝ) (s : Fin l) :
    supportLambda δ S₀ p idx θ s = (θ s / δ (idx s) ^ p) * Real.exp (-p * S₀) := by
  rfl

/-- Positivity of `supportLambda` whenever `0 < δ (idx s)` and `0 < θ s`. -/
theorem supportLambda_pos_of_pos {δ : Fin N → ℝ} {S₀ p : ℝ} {idx : Fin l ↪ Fin N}
    {θ : Fin l → ℝ} {s : Fin l} (hδ : 0 < δ (idx s)) (hθ : 0 < θ s) :
    0 < supportLambda δ S₀ p idx θ s := by
  exact mul_pos (div_pos hθ (Real.rpow_pos_of_pos hδ p)) (Real.exp_pos _)

/-- Positivity of `supportLambda` on a support simplex when `∀ j, 0 < δ j`. -/
theorem IsSupportSimplex.supportLambda_pos {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a p : ℝ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (h : IsSupportSimplex α δ α₀ η a l idx θ) (hδ : ∀ j, 0 < δ j) (s : Fin l) :
    0 < supportLambda δ (upperEnvelope α δ α₀) p idx θ s := by
  exact supportLambda_pos_of_pos (hδ (idx s)) (h.theta_pos s)

/-- On a supporting hyperplane, `supportLambda δ (upperEnvelope α δ α₀) p idx θ s` equals
`θ s * exp (p * ∑ r, (α (idx s) r - α₀ r) * η r)`. -/
theorem IsSupportSimplex.supportLambda_eq_theta_mul_exp {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a p : ℝ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hsupp : IsSupportHyperplane α δ α₀ η a) (h : IsSupportSimplex α δ α₀ η a l idx θ)
    (hδ : ∀ j, 0 < δ j) (s : Fin l) :
    supportLambda δ (upperEnvelope α δ α₀) p idx θ s =
      θ s * Real.exp (p * ∑ r : Fin k, (α (idx s) r - α₀ r) * η r) := by
  rw [supportLambda_def, div_eq_mul_inv, mul_assoc]
  congr 1
  rw [Real.rpow_def_of_pos (hδ (idx s)), ← Real.exp_neg, ← Real.exp_add]
  congr 1
  have hlog : -Real.log (δ (idx s)) = Real.log (1 / δ (idx s)) := by
    rw [one_div, Real.log_inv]
  have hdiff : Real.log (1 / δ (idx s)) - upperEnvelope α δ α₀ =
      ∑ r : Fin k, (α (idx s) r - α₀ r) * η r := by
    rw [h.on_hyperplane s, hsupp.upperEnvelope_eq]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  calc
    -(Real.log (δ (idx s)) * p) + -p * upperEnvelope α δ α₀
      = p * (-Real.log (δ (idx s)) - upperEnvelope α δ α₀) := by ring
    _ = p * (Real.log (1 / δ (idx s)) - upperEnvelope α δ α₀) := by rw [hlog]
    _ = p * ∑ r : Fin k, (α (idx s) r - α₀ r) * η r := by rw [hdiff]

/-- Normalization identity `∑ s, supportLambda δ S₀ p idx θ s * δ (idx s) ^ p = exp (-p * S₀)`
whenever `∀ j, 0 < δ j` and `∑ s, θ s = 1`. -/
theorem sum_supportLambda_mul_rpow_of_sum_eq_one {δ : Fin N → ℝ} {S₀ p : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ} (hδ : ∀ j, 0 < δ j) (hsum : ∑ s, θ s = 1) :
    ∑ s : Fin l, supportLambda δ S₀ p idx θ s * δ (idx s) ^ p = Real.exp (-p * S₀) := by
  calc
    ∑ s : Fin l, supportLambda δ S₀ p idx θ s * δ (idx s) ^ p
      = ∑ s : Fin l, θ s * Real.exp (-p * S₀) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hpos : δ (idx s) ^ p ≠ 0 := (Real.rpow_pos_of_pos (hδ (idx s)) p).ne'
        simp only [supportLambda_def]
        field_simp [hpos]
    _ = (∑ s : Fin l, θ s) * Real.exp (-p * S₀) := (Finset.sum_mul _ _ _).symm
    _ = Real.exp (-p * S₀) := by rw [hsum, one_mul]

/-- Normalization identity `∑ s, supportLambda ... * δ (idx s) ^ p = exp (-p * S(α₀))` on a
support simplex. -/
theorem IsSupportSimplex.sum_supportLambda_mul_rpow {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ}
    {α₀ η : Fin k → ℝ} {a p : ℝ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (h : IsSupportSimplex α δ α₀ η a l idx θ) (hδ : ∀ j, 0 < δ j) :
    ∑ s : Fin l, supportLambda δ (upperEnvelope α δ α₀) p idx θ s * δ (idx s) ^ p =
      Real.exp (-p * upperEnvelope α δ α₀) := by
  exact sum_supportLambda_mul_rpow_of_sum_eq_one hδ h.sum_theta

/-- **Pointwise multiplier convexity inequality**: for any `0 < p`, nonnegative exponent vectors
`α`, positive error bounds `δ`, and arbitrary nonnegative moduli `u : Fin k → ℝ` (including when
some coordinates `u r` vanish),
`(∏ r, u r ^ α₀ r) ^ p ≤ ∑ s, supportLambda δ (upperEnvelope α δ α₀) p idx θ s *
  (∏ r, u r ^ α (idx s) r) ^ p`. -/
theorem IsSupportSimplex.rpow_prod_le_sum_supportLambda_mul {α : Fin N → Fin k → ℝ}
    {δ : Fin N → ℝ} {α₀ η : Fin k → ℝ} {a p : ℝ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hsupp : IsSupportHyperplane α δ α₀ η a) (h : IsSupportSimplex α δ α₀ η a l idx θ)
    (hδ : ∀ j, 0 < δ j) (hα : ∀ j r, 0 ≤ α j r) (hp : 0 < p) {u : Fin k → ℝ}
    (hu : ∀ r, 0 ≤ u r) :
    (∏ r : Fin k, u r ^ α₀ r) ^ p ≤
      ∑ s : Fin l, supportLambda δ (upperEnvelope α δ α₀) p idx θ s *
        (∏ r : Fin k, u r ^ α (idx s) r) ^ p := by
  classical
  by_cases hzero : ∃ r₀ : Fin k, u r₀ = 0 ∧ α₀ r₀ ≠ 0
  · obtain ⟨r₀, hur₀, hα₀r₀⟩ := hzero
    have hprod0 : ∏ r : Fin k, u r ^ α₀ r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [hur₀, Real.zero_rpow hα₀r₀])
    rw [hprod0, Real.zero_rpow hp.ne']
    refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (h.supportLambda_pos hδ s).le ?_
    exact Real.rpow_nonneg (Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg (hu r) _) p
  · push Not at hzero
    let u' : Fin k → ℝ := fun r ↦ if u r = 0 then 1 else u r
    have hu'_pos : ∀ r : Fin k, 0 < u' r := by
      intro r
      simp only [u']
      split_ifs with hr
      · exact zero_lt_one
      · exact lt_of_le_of_ne (hu r) (Ne.symm hr)
    have hα_zero_of_u_zero : ∀ (r : Fin k) (s : Fin l), u r = 0 → α (idx s) r = 0 := by
      intro r s hur
      have hsum0 : ∑ i : Fin l, θ i * α (idx i) r = 0 := by
        rw [h.combo_alpha_apply r, hzero r hur]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (h.theta_nonneg i) (hα (idx i) r)).mp hsum0 s (Finset.mem_univ s)
      rcases mul_eq_zero.mp hterm0 with hθ0 | hα0
      · exact False.elim ((h.theta_pos s).ne' hθ0)
      · exact hα0
    have hlhs_eq : ∏ r : Fin k, u r ^ α₀ r = ∏ r : Fin k, u' r ^ α₀ r := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hr : u r = 0
      · simp [u', hr, hzero r hr]
      · simp [u', hr]
    have hrhs_eq : ∀ s : Fin l, ∏ r : Fin k, u r ^ α (idx s) r =
        ∏ r : Fin k, u' r ^ α (idx s) r := by
      intro s
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hr : u r = 0
      · simp [u', hr, hα_zero_of_u_zero r s hr]
      · simp [u', hr]
    rw [hlhs_eq]
    simp_rw [hrhs_eq]
    let L : Fin k → ℝ := fun r ↦ Real.log (u' r)
    have hexp_prod : ∀ β : Fin k → ℝ, (∏ r : Fin k, u' r ^ β r) ^ p =
        Real.exp (p * ∑ r : Fin k, β r * L r) := by
      intro β
      have hp1 : ∏ r : Fin k, u' r ^ β r = Real.exp (∑ r : Fin k, β r * L r) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Real.rpow_def_of_pos (hu'_pos r), mul_comm]
      rw [hp1, ← Real.exp_mul, mul_comm]
    rw [hexp_prod α₀]
    simp_rw [hexp_prod, h.supportLambda_eq_theta_mul_exp hsupp hδ]
    have hfactor : ∑ s : Fin l, θ s * Real.exp (p * ∑ r : Fin k, (α (idx s) r - α₀ r) * η r) *
          Real.exp (p * ∑ r : Fin k, α (idx s) r * L r) =
        Real.exp (p * ∑ r : Fin k, α₀ r * L r) *
          ∑ s : Fin l, θ s *
            Real.exp (p * ∑ r : Fin k, (α (idx s) r - α₀ r) * (η r + L r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp _), ← Real.exp_add]
      congr 2
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hfactor]
    refine le_mul_of_one_le_right (Real.exp_nonneg _) ?_
    have hlin : ∑ s : Fin l, θ s *
        (p * (∑ r : Fin k, (α (idx s) r - α₀ r) * (η r + L r)) + 1) = 1 := by
      have hterm : ∀ s : Fin l,
          θ s * (p * (∑ r : Fin k, (α (idx s) r - α₀ r) * (η r + L r)) + 1) =
            p * (∑ r : Fin k, θ s * (α (idx s) r - α₀ r) * (η r + L r)) + θ s := by
        intro s
        rw [mul_add, mul_one, ← mul_assoc, mul_comm (θ s) p, mul_assoc, Finset.mul_sum]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, h.sum_theta]
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin k,
          ∑ s : Fin l, θ s * (α (idx s) r - α₀ r) * (η r + L r) = 0 := by
        intro r
        rw [← Finset.sum_mul]
        have hv : ∑ s : Fin l, θ s * (α (idx s) r - α₀ r) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            h.combo_alpha_apply r, h.sum_theta, one_mul, sub_self]
        rw [hv, zero_mul]
      simp [hinner]
    rw [← hlin]
    exact Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (h.theta_nonneg s)

/-- Specialization of `IsSupportSimplex.rpow_prod_le_sum_supportLambda_mul` to `p = 1` (also used
in the `L_∞` construction). -/
theorem IsSupportSimplex.prod_le_sum_supportLambda_one_mul {α : Fin N → Fin k → ℝ}
    {δ : Fin N → ℝ} {α₀ η : Fin k → ℝ} {a : ℝ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hsupp : IsSupportHyperplane α δ α₀ η a) (h : IsSupportSimplex α δ α₀ η a l idx θ)
    (hδ : ∀ j, 0 < δ j) (hα : ∀ j r, 0 ≤ α j r) {u : Fin k → ℝ} (hu : ∀ r, 0 ≤ u r) :
    ∏ r : Fin k, u r ^ α₀ r ≤
      ∑ s : Fin l, supportLambda δ (upperEnvelope α δ α₀) 1 idx θ s *
        ∏ r : Fin k, u r ^ α (idx s) r := by
  simpa using h.rpow_prod_le_sum_supportLambda_mul hsupp hδ hα zero_lt_one hu

end SupportLambda

end Papers.arxiv_2504_09139
