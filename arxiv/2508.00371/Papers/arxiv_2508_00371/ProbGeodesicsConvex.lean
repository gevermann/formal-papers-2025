module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00371.PositiveDensitiesGeodesics
public import Papers.arxiv_2508_00371.ProbAlphaConnections
public import Papers.arxiv_2508_00371.ProbGeodesicsBlowup
public import Papers.arxiv_2508_00371.ProbMetricityNonmetric
public import Papers.arxiv_2508_00371.ProbMetricityOne

/-!
# Unified Geodesic Convexity of $(\mathrm{Prob}(M), \overline{\nabla}^{(\alpha)})$ for All $\alpha$

Combines the $\alpha = 1$ exponential-connection completeness (`ProbMetricityOne`) and the
$\alpha \neq 1$ radial-projection geodesic theory (`ProbGeodesicsBlowup`) to establish
**Corollary 4.10** of `arXiv:2508.00371v1` (`alpha_v2.tex`, lines
943–947) uniformly for all $\alpha \in \mathbb{R}$, together with a concrete joint instantiation on
the circle `AddCircle (1 : ℝ)` exercising the main positive-density and probability-density
theorems simultaneously, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00371.existsUnique_probAlphaGeodesic_ivp`: maximal-domain IVP existence and
  uniqueness of $\overline{\nabla}^{(\alpha)}$-geodesics on $\mathrm{Prob}(M)$ for all
  $\alpha \in \mathbb{R}$.
- `Papers.arxiv_2508_00371.existsUnique_probAlphaGeodesic_bvp`: unique geodesic convexity of
  $(\mathrm{Prob}(M), \overline{\nabla}^{(\alpha)})$ for all $\alpha \in \mathbb{R}$.
- `Papers.arxiv_2508_00371.addCircle_joint_main_witness`: unconditional joint instantiation of
  Theorem 3.3, Theorem 4.2, and Corollary 4.10 on `AddCircle (1 : ℝ)`.

## Source correspondence

- `arXiv:2508.00371v1` (`alpha_v2.tex`, Section 4.2, lines 943–947,
  Corollary 4.10): `existsUnique_probAlphaGeodesic_ivp`, `existsUnique_probAlphaGeodesic_bvp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Manifold Set TauCeti
open scoped ContDiff Manifold

section AllAlphaConvexity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- **Corollary 4.10 (Unified IVP existence and uniqueness for all $\alpha \in \mathbb{R}$).**
For every $\alpha \in \mathbb{R}$, $\mu_0 \in \mathrm{Prob}(M)$, and
$a \in T_{\mu_0}\mathrm{Prob}(M)$, there exists an open convex interval $J \subseteq \mathbb{R}$
containing $0$ and a $\overline{\nabla}^{(\alpha)}$-geodesic $\mu : J \to \mathrm{Prob}(M)$ with
$\mu(0) = \mu_0$ and $\dot{\mu}(0) = a$, such that every $\overline{\nabla}^{(\alpha)}$-geodesic
on a convex domain $S \ni 0$ with the same initial data satisfies $S \subseteq J$ and agrees with
$\mu$ on $S$. -/
theorem existsUnique_probAlphaGeodesic_ivp [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ₀ : ProbabilityDensity o) {a : SmoothForm I M ℝ k} (ha : IsProbTangent o a) :
    ∃ (J : Set ℝ) (μ : ℝ → ProbabilityDensity o),
      IsOpen J ∧ Convex ℝ J ∧ (0 : ℝ) ∈ J ∧
      IsProbAlphaGeodesic o α μ J ∧ μ 0 = μ₀ ∧
      HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0 ∧
      ∀ (S : Set ℝ) (μ₁ : ℝ → ProbabilityDensity o),
        Convex ℝ S → (0 : ℝ) ∈ S → IsProbAlphaGeodesic o α μ₁ S → μ₁ 0 = μ₀ →
        HasSmoothFormDerivAt (fun t ↦ (μ₁ t).toSmoothForm) a 0 →
        S ⊆ J ∧ ∀ t ∈ S, μ₁ t = μ t := by
  by_cases hα : α = 1
  · subst hα
    have hivp := existsUnique_probAlphaGeodesic_one_ivp o μ₀ ha convex_univ (mem_univ 0)
    refine ⟨Set.univ, probExpGeodesicOne o μ₀ a, isOpen_univ, convex_univ, mem_univ 0,
      hivp.1, hivp.2.1, hivp.2.2.1, fun S μ₁ hS h0S hgeo h10 h1'0 ↦ ⟨subset_univ S, ?_⟩⟩
    exact (existsUnique_probAlphaGeodesic_one_ivp o μ₀ ha hS h0S).2.2.2 μ₁ hgeo h10 h1'0
  · exact existsUnique_probAlphaGeodesic_ne_one_ivp o hα μ₀ a ha

/-- **Corollary 4.10 (Unique geodesic convexity of
$(\mathrm{Prob}(M), \overline{\nabla}^{(\alpha)})$ for all $\alpha \in \mathbb{R}$).**
For every $\alpha \in \mathbb{R}$ and any two probability densities
$\mu_0, \mu_1 \in \mathrm{Prob}(M)$, there exists a $\overline{\nabla}^{(\alpha)}$-geodesic
$\mu$ on $[0, 1]$ joining $\mu_0$ to $\mu_1$, and any other
$\overline{\nabla}^{(\alpha)}$-geodesic on $[0, 1]$ with the same endpoints agrees with
$\mu$ on $[0, 1]$. -/
theorem existsUnique_probAlphaGeodesic_bvp [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ₀ μ₁ : ProbabilityDensity o) :
    ∃ μ : ℝ → ProbabilityDensity o,
      IsProbAlphaGeodesic o α μ (Icc (0 : ℝ) 1) ∧ μ 0 = μ₀ ∧ μ 1 = μ₁ ∧
      ∀ ν : ℝ → ProbabilityDensity o,
        IsProbAlphaGeodesic o α ν (Icc (0 : ℝ) 1) → ν 0 = μ₀ → ν 1 = μ₁ →
        ∀ t ∈ Icc (0 : ℝ) 1, ν t = μ t := by
  by_cases hα : α = 1
  · subst hα
    have hbvp := existsUnique_probAlphaGeodesic_one_bvp o μ₀ μ₁
    exact ⟨_, hbvp.1, hbvp.2.1, hbvp.2.2.1, hbvp.2.2.2⟩
  · exact existsUnique_probAlphaGeodesic_ne_one_bvp o hα μ₀ μ₁

/-- Unconditional joint instantiation of the paper's main manifold theorems (Theorem 3.3,
Theorem 4.2, and Corollary 4.10) on the closed oriented circle `AddCircle (1 : ℝ)`. -/
theorem addCircle_joint_main_witness (α : ℝ) :
    let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let o := AddCircle.orientation (1 : ℝ)
    let lam := addCircleProbDensity
    IsDensLeviCivita o (alphaFisherRaoMetric o α lam.toPositiveDensity) (densAlphaConn o α) ∧
      ((∃ G, IsProbRiemannianMetric o G ∧ IsProbLeviCivita o G (probAlphaConn o α)) ↔
        α = -1 ∨ α = 0 ∨ α = 1) ∧
      (∀ μ₀ μ₁ : ProbabilityDensity o,
        ∃ μ : ℝ → ProbabilityDensity o,
          IsProbAlphaGeodesic o α μ (Icc (0 : ℝ) 1) ∧ μ 0 = μ₀ ∧ μ 1 = μ₁ ∧
          ∀ ν : ℝ → ProbabilityDensity o,
            IsProbAlphaGeodesic o α ν (Icc (0 : ℝ) 1) → ν 0 = μ₀ → ν 1 = μ₁ →
            ∀ t ∈ Icc (0 : ℝ) 1, ν t = μ t) := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact ⟨isDensLeviCivita_alphaFisherRao_densAlphaConn (AddCircle.orientation (1 : ℝ)) α
      addCircleProbDensity.toPositiveDensity,
    alpha_nonmetric_iff (AddCircle.orientation (1 : ℝ)) α,
    fun μ₀ μ₁ ↦ existsUnique_probAlphaGeodesic_bvp (AddCircle.orientation (1 : ℝ)) α μ₀ μ₁⟩

end AllAlphaConvexity

end Papers.arxiv_2508_00371

end
