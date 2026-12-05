module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Mohammad
   Pirani, "On the Design of Resilient Distributed Single Time-Scale Estimators: A
   Graph-Theoretic Approach", arXiv:2505.01757 (v1), https://arxiv.org/abs/2505.01757. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MetropolisWalk
public import Papers.arxiv_2505_01757.EstimatorDesign

/-!
# Bridge Between Local Metropolis–Hastings Matrix and `Matrix.metropolisHastings`

This leaf module bridges the Footnote 2 consensus weight matrix `metropolisHastingsMatrix` from
`Papers.arxiv_2505_01757.EstimatorDesign` to the canonical `Matrix.metropolisHastings` carrier
in `PaperLib.Combinatorics.SpectralGraph.MetropolisWalk` on simple graphs.
-/

public section

namespace Papers.arxiv_2505_01757

open Matrix

/-- On any finite simple graph `G`, `metropolisHastingsMatrix G.toDigraph` equals the canonical
`Matrix.metropolisHastings` transition matrix with uniform weights `1` and lazy-normalized
proposal `K i j = if G.Adj i j then (G.degree i + 1)⁻¹ else 0`. -/
theorem metropolisHastingsMatrix_toDigraph_eq_metropolisHastings {m : Type*} [Fintype m]
    [DecidableEq m] (G : SimpleGraph m) [DecidableRel G.Adj] :
    metropolisHastingsMatrix G.toDigraph =
      Matrix.metropolisHastings
        (Matrix.of fun i j ↦ if G.Adj i j then ((G.degree i + 1 : ℕ) : ℝ)⁻¹ else 0) 1 := by
  classical
  have hdeg : ∀ v : m, G.toDigraph.outDegree v = G.degree v := fun v ↦ by
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  let K : Matrix m m ℝ :=
    Matrix.of fun i j ↦ if G.Adj i j then ((G.degree i + 1 : ℕ) : ℝ)⁻¹ else 0
  have hoff : ∀ {i k : m}, i ≠ k →
      metropolisHastingsOffDiag G.toDigraph i k =
        min (K i k) ((1 : m → ℝ) k / (1 : m → ℝ) i * K k i) := by
    intro i k hik
    simp only [Pi.one_apply, div_one, one_mul, K, Matrix.of_apply, metropolisHastingsOffDiag_def,
      SimpleGraph.toDigraph_adj, hdeg]
    by_cases hadj : G.Adj i k
    · have hadj' : G.Adj k i := hadj.symm
      simp only [hadj, hadj', hik, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rcases le_total (G.degree i) (G.degree k) with hle | hle
      · rw [max_eq_right hle, min_eq_right]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
      · rw [max_eq_left hle, min_eq_left]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
    · have hnadj' : ¬ G.Adj k i := fun h ↦ hadj h.symm
      simp [hadj, hnadj']
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [metropolisHastingsMatrix_apply, ↓reduceIte, Matrix.metropolisHastings_apply_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), metropolisHastingsOffDiag_self, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ hoff (Finset.ne_of_mem_erase hk).symm
  · rw [metropolisHastingsMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      Matrix.metropolisHastings_apply_of_ne K 1 hij]
    exact hoff hij

end Papers.arxiv_2505_01757
