module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Cristina Dalfó, Miquel Àngel
   Fiol, "The Shannon Capacity of Graph Powers", arXiv:2510.16151v1,
   https://arxiv.org/abs/2510.16151, DOI: https://doi.org/10.1109/tit.2025.3628011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SimpleGraph.Antipodal
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.PowerInertia
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Core Definitions for *The Shannon Capacity of Graph Powers*

Core predicates, spectral indexing, minor/Shannon polynomial feasibility and optimality,
Lovász primal formulations, and Haemers matrix-fitting definitions for Abiad–Dalfó–Fiol
(`arXiv:2510.16151v1`).
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2510_16151

/-! ### 1. Partial Distance-Regularity (§2) -/

section PartialDistanceRegular

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is `k`-partially distance-regular if it is nonempty, connected, and
for all `i, j, l ≤ k`, the intersection count `|S_i(u) ∩ S_j(v)|` depends only on `i, j, l`
for vertices `u, v` at distance `l`. -/
@[nolint defsWithUnderscore]
def IsPartiallyDistanceRegular (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty V ∧ G.Connected ∧
    ∀ i j l : ℕ, i ≤ k → j ≤ k → l ≤ k →
      ∃ p : ℕ, ∀ u v : V, G.edist u v = (l : ℕ∞) →
        let _ : DecidableEq V := Classical.decEq V
        (G.distSphereFinset u i ∩ G.distSphereFinset v j).card = p

/-- Definitional expansion of `IsPartiallyDistanceRegular`. -/
theorem isPartiallyDistanceRegular_def (G : SimpleGraph V) (k : ℕ) :
    IsPartiallyDistanceRegular G k =
      (Nonempty V ∧ G.Connected ∧
        ∀ i j l : ℕ, i ≤ k → j ≤ k → l ≤ k →
          ∃ p : ℕ, ∀ u v : V, G.edist u v = (l : ℕ∞) →
            let _ : DecidableEq V := Classical.decEq V
            (G.distSphereFinset u i ∩ G.distSphereFinset v j).card = p) := by
  rfl

/-- Characterization of `IsPartiallyDistanceRegular`. -/
theorem isPartiallyDistanceRegular_iff [DecidableEq V] {G : SimpleGraph V} {k : ℕ} :
    IsPartiallyDistanceRegular G k ↔
      Nonempty V ∧ G.Connected ∧
        ∀ i j l : ℕ, i ≤ k → j ≤ k → l ≤ k →
          ∃ p : ℕ, ∀ u v : V, G.edist u v = (l : ℕ∞) →
            (G.distSphereFinset u i ∩ G.distSphereFinset v j).card = p := by
  have hinter : ∀ s t : Finset V,
      (let _ : DecidableEq V := Classical.decEq V; (s ∩ t).card) = (s ∩ t).card := fun s t ↦ by
    dsimp only; congr 1; ext x; simp [Finset.mem_inter]
  simp_rw [isPartiallyDistanceRegular_def, hinter]

/-- Connectedness extracted from `IsPartiallyDistanceRegular`. -/
theorem IsPartiallyDistanceRegular.connected {G : SimpleGraph V} {k : ℕ}
    (h : IsPartiallyDistanceRegular G k) : G.Connected :=
  h.2.1

/-- Nonemptiness extracted from `IsPartiallyDistanceRegular`. -/
theorem IsPartiallyDistanceRegular.nonempty {G : SimpleGraph V} {k : ℕ}
    (h : IsPartiallyDistanceRegular G k) : Nonempty V :=
  h.1

/-- Downward monotonicity of partial distance-regularity in the distance cutoff `k`. -/
theorem IsPartiallyDistanceRegular.anti {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsPartiallyDistanceRegular G k₂) (hk : k₁ ≤ k₂) :
    IsPartiallyDistanceRegular G k₁ :=
  ⟨h.1, h.2.1, fun i j l hi hj hl ↦
    h.2.2 i j l (hi.trans hk) (hj.trans hk) (hl.trans hk)⟩

end PartialDistanceRegular

/-! ### 2. Distinct Ordered Eigenvalues and Spectral Traces (§2–§3) -/

section DistinctSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of distinct real adjacency eigenvalues of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def distinctEigenvalueFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset ℝ :=
  ((G.adjMatrix ℝ).charpoly).roots.toFinset

/-- Definitional expansion of `distinctEigenvalueFinset`. -/
theorem distinctEigenvalueFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    distinctEigenvalueFinset G = ((G.adjMatrix ℝ).charpoly).roots.toFinset := by
  rfl

/-- Membership characterization for `distinctEigenvalueFinset`. -/
@[simp]
theorem mem_distinctEigenvalueFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {θ : ℝ} :
    θ ∈ distinctEigenvalueFinset G ↔ 0 < G.eigenvalueMultiplicity θ := by
  rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, ← G.spectrumMultiset_def,
    ← Multiset.count_pos, G.count_spectrumMultiset_eq_eigenvalueMultiplicity]

/-- The number of distinct real eigenvalues of `G` (equal to `d + 1` in the paper). -/
@[nolint defsWithUnderscore]
noncomputable def numDistinctEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (distinctEigenvalueFinset G).card

/-- Definitional expansion of `numDistinctEigenvalues`. -/
theorem numDistinctEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    numDistinctEigenvalues G = (distinctEigenvalueFinset G).card := by
  rfl

/-- On any nonempty finite graph, `distinctEigenvalueFinset` is nonempty. -/
theorem distinctEigenvalueFinset_nonempty [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (distinctEigenvalueFinset G).Nonempty := by
  have hmem : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ∈ distinctEigenvalueFinset G := by
    rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, G.roots_charpoly_adjMatrix_real,
      Multiset.mem_map]
    exact ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  exact ⟨_, hmem⟩

/-- On any nonempty finite graph, `1 ≤ numDistinctEigenvalues G`. -/
theorem one_le_numDistinctEigenvalues [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    1 ≤ numDistinctEigenvalues G := by
  rw [numDistinctEigenvalues_def]
  exact Finset.card_pos.mpr (distinctEigenvalueFinset_nonempty G)

/-- The distinct real eigenvalues `θ_0 > θ_1 > ⋯ > θ_d` of `G` indexed in strictly
decreasing order. -/
@[nolint defsWithUnderscore]
noncomputable def distinctEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (numDistinctEigenvalues G) → ℝ :=
  fun i ↦ (distinctEigenvalueFinset G).orderEmbOfFin (numDistinctEigenvalues_def G).symm i.rev

/-- Definitional expansion of `distinctEigenvalues`. -/
theorem distinctEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    distinctEigenvalues G =
      fun i ↦ (distinctEigenvalueFinset G).orderEmbOfFin
        (numDistinctEigenvalues_def G).symm i.rev := by
  rfl

/-- `distinctEigenvalues G` is strictly antitone (`θ_0 > θ_1 > ⋯ > θ_d`). -/
theorem distinctEigenvalues_strictAnti (G : SimpleGraph V) [DecidableRel G.Adj] :
    StrictAnti (distinctEigenvalues G) := by
  intro i j hij
  rw [distinctEigenvalues_def]
  exact ((distinctEigenvalueFinset G).orderEmbOfFin _).strictMono (Fin.rev_lt_rev.mpr hij)

/-- `distinctEigenvalues G` is injective. -/
theorem distinctEigenvalues_injective (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (distinctEigenvalues G) :=
  (distinctEigenvalues_strictAnti G).injective

/-- Every indexed distinct eigenvalue belongs to `distinctEigenvalueFinset G`. -/
theorem distinctEigenvalues_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (numDistinctEigenvalues G)) :
    distinctEigenvalues G i ∈ distinctEigenvalueFinset G := by
  rw [distinctEigenvalues_def]
  exact Finset.orderEmbOfFin_mem _ _ i.rev

/-- Every distinct eigenvalue has positive multiplicity. -/
@[simp]
theorem eigenvalueMultiplicity_distinctEigenvalues_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (numDistinctEigenvalues G)) :
    0 < G.eigenvalueMultiplicity (distinctEigenvalues G i) :=
  mem_distinctEigenvalueFinset_iff.mp (distinctEigenvalues_mem G i)

/-- Every element of `distinctEigenvalueFinset G` appears in `distinctEigenvalues G`. -/
theorem mem_distinctEigenvalueFinset_iff_exists {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : ℝ} :
    θ ∈ distinctEigenvalueFinset G ↔ ∃ i, distinctEigenvalues G i = θ := by
  constructor
  · intro hθ
    have hmem : θ ∈ Set.range ((distinctEigenvalueFinset G).orderEmbOfFin
        (numDistinctEigenvalues_def G).symm) := by
      rw [Finset.range_orderEmbOfFin]
      exact hθ
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j.rev, ?_⟩
    rw [distinctEigenvalues_def]
    simpa using hj
  · rintro ⟨i, rfl⟩
    exact distinctEigenvalues_mem G i

/-- Every eigenvalue `G.adjEigenvalues i` equals `distinctEigenvalues G j` for a unique `j`. -/
theorem exists_distinctEigenvalues_eq_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    ∃ j, distinctEigenvalues G j = G.adjEigenvalues i := by
  apply mem_distinctEigenvalueFinset_iff_exists.mp
  rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, G.roots_charpoly_adjMatrix_real,
    Multiset.mem_map]
  exact ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩

/-- The index `0` distinct eigenvalue equals the largest adjacency eigenvalue `λ_1`. -/
theorem distinctEigenvalues_zero_eq_max [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩ =
      G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
  have h1 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤
      distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩ := by
    obtain ⟨j, hj⟩ := exists_distinctEigenvalues_eq_adjEigenvalues G ⟨0, Fintype.card_pos⟩
    rw [← hj]
    exact (distinctEigenvalues_strictAnti G).antitone (Nat.zero_le _)
  have h2 : distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩ ≤
      G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    have hmem := distinctEigenvalues_mem G ⟨0, one_le_numDistinctEigenvalues G⟩
    rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, G.roots_charpoly_adjMatrix_real,
      Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]
    exact G.adjEigenvalues_antitone (Nat.zero_le _)
  exact le_antisymm h2 h1

/-- The last distinct eigenvalue `θ_d` equals the least adjacency eigenvalue `λ_n`. -/
theorem distinctEigenvalues_last_eq_min [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    distinctEigenvalues G ⟨numDistinctEigenvalues G - 1,
        Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩ =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  have h1 : G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
      distinctEigenvalues G ⟨numDistinctEigenvalues G - 1,
        Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩ := by
    have hmem := distinctEigenvalues_mem G ⟨numDistinctEigenvalues G - 1,
      Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
    rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, G.roots_charpoly_adjMatrix_real,
      Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]
    exact G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)
  have h2 : distinctEigenvalues G ⟨numDistinctEigenvalues G - 1,
        Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩ ≤
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
    obtain ⟨j, hj⟩ := exists_distinctEigenvalues_eq_adjEigenvalues G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    rw [← hj]
    exact (distinctEigenvalues_strictAnti G).antitone (Nat.le_sub_one_of_lt j.isLt)
  exact le_antisymm h2 h1

/-- Sum over distinct eigenvalues weighted by multiplicities equals the trace of `p(A)`. -/
theorem sum_eigenvalueMultiplicity_mul_eval_eq_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) :
    ∑ i : Fin (numDistinctEigenvalues G),
        (G.eigenvalueMultiplicity (distinctEigenvalues G i) : ℝ) *
          p.eval (distinctEigenvalues G i) =
      (Polynomial.aeval (G.adjMatrix ℝ) p).trace := by
  rw [SimpleGraph.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues]
  have heq : (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i)) =
      ∑ θ ∈ distinctEigenvalueFinset G,
        (G.eigenvalueMultiplicity θ : ℝ) * p.eval θ := by
    have hfib : (Finset.univ : Finset (Fin (Fintype.card V))) =
        (distinctEigenvalueFinset G).biUnion fun θ ↦
          Finset.univ.filter fun i ↦ G.adjEigenvalues i = θ := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      obtain ⟨j, hj⟩ := exists_distinctEigenvalues_eq_adjEigenvalues G i
      exact ⟨distinctEigenvalues G j, distinctEigenvalues_mem G j, hj.symm⟩
    have hdisj : Set.PairwiseDisjoint (distinctEigenvalueFinset G : Set ℝ)
        (fun θ ↦ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = θ)) := by
      intro a _ b _ hab
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
        true_and]
      intro i ha hb
      exact hab (ha.symm.trans hb)
    conv_lhs => rw [hfib, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun j ↦ G.adjEigenvalues j = θ),
        p.eval (G.adjEigenvalues i) = p.eval θ := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]
  rw [heq]
  refine Finset.sum_bij (fun i _ ↦ distinctEigenvalues G i)
    (fun i _ ↦ distinctEigenvalues_mem G i)
    (fun i _ j _ hij ↦ distinctEigenvalues_injective G hij)
    (fun θ hθ ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨i, hi⟩ := mem_distinctEigenvalueFinset_iff_exists.mp hθ
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- The eigenvalue multiplicities sum to `Fintype.card V`. -/
theorem sum_eigenvalueMultiplicity_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (numDistinctEigenvalues G),
      G.eigenvalueMultiplicity (distinctEigenvalues G i) = Fintype.card V := by
  have htr := sum_eigenvalueMultiplicity_mul_eval_eq_trace G 1
  simp only [Polynomial.eval_one, mul_one, map_one, Matrix.trace_one] at htr
  exact_mod_cast htr

/-- The trace identity `∑ m_i θ_i = 0` over distinct eigenvalues. -/
theorem sum_eigenvalueMultiplicity_mul_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (numDistinctEigenvalues G),
      (G.eigenvalueMultiplicity (distinctEigenvalues G i) : ℝ) *
        distinctEigenvalues G i = 0 := by
  have htr := sum_eigenvalueMultiplicity_mul_eval_eq_trace G Polynomial.X
  simp only [Polynomial.eval_X, Polynomial.aeval_X, SimpleGraph.trace_adjMatrix] at htr
  exact htr

/-- On a `δ`-regular graph, `∑ m_i θ_i^2 = n * δ`. -/
theorem sum_eigenvalueMultiplicity_mul_sq_eq {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hreg : G.IsRegularOfDegree δ) :
    ∑ i : Fin (numDistinctEigenvalues G),
      (G.eigenvalueMultiplicity (distinctEigenvalues G i) : ℝ) *
        distinctEigenvalues G i ^ 2 = (Fintype.card V : ℝ) * (δ : ℝ) := by
  have htr := sum_eigenvalueMultiplicity_mul_eval_eq_trace G (Polynomial.X ^ 2)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at htr
  rw [htr, Matrix.trace]
  have hdiag : ∀ v : V, ((G.adjMatrix ℝ) ^ 2) v v = (δ : ℝ) := fun v ↦ by
    rw [sq, Matrix.mul_apply]
    have hrow : ∑ w : V, G.adjMatrix ℝ v w * G.adjMatrix ℝ w v = (G.degree v : ℝ) := by
      have hterm : ∀ w : V, G.adjMatrix ℝ v w * G.adjMatrix ℝ w v =
          if w ∈ G.neighborFinset v then 1 else 0 := fun w ↦ by
        by_cases hvw : G.Adj v w
        · simp [SimpleGraph.adjMatrix_apply, hvw, hvw.symm]
        · simp [SimpleGraph.adjMatrix_apply, hvw]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        G.card_neighborFinset_eq_degree]
    rw [hrow, hreg.degree_eq v]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If every vertex belongs to `n_t` triangles, `∑ m_i θ_i^3 = 2 * n * n_t`. -/
theorem sum_eigenvalueMultiplicity_mul_cube_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {n_t : ℕ} (htri : ∀ v : V, (G.trianglesAt v).card = n_t) :
    ∑ i : Fin (numDistinctEigenvalues G),
      (G.eigenvalueMultiplicity (distinctEigenvalues G i) : ℝ) *
        distinctEigenvalues G i ^ 3 = 2 * (Fintype.card V : ℝ) * (n_t : ℝ) := by
  have htr := sum_eigenvalueMultiplicity_mul_eval_eq_trace G (Polynomial.X ^ 3)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at htr
  rw [htr, Matrix.trace]
  have hdiag : ∀ v : V, ((G.adjMatrix ℝ) ^ 3) v v = 2 * (n_t : ℝ) := fun v ↦ by
    rw [SimpleGraph.adjMatrix_cube_apply_self, htri v]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- For a nonempty `δ`-regular graph, the largest eigenvalue `θ_0` equals `δ`. -/
theorem distinctEigenvalues_zero_eq_degree [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hreg : G.IsRegularOfDegree δ) :
    distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩ = (δ : ℝ) := by
  have h1 : (δ : ℝ) ≤ distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩ := by
    have heig : G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ) =
        (δ : ℝ) • Function.const V (1 : ℝ) := by
      ext v; simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hmem : (δ : ℝ) ∈ G.spectrumMultiset :=
      (G.mem_spectrumMultiset_iff_exists_eigenvector (δ : ℝ)).mpr
        ⟨Function.const V 1, fun h ↦ one_ne_zero (congrFun h v₀),
          (G.mem_eigenspace_iff (δ : ℝ) _).mpr heig⟩
    rw [G.spectrumMultiset_def, ← Multiset.mem_toFinset, ← distinctEigenvalueFinset_def] at hmem
    obtain ⟨j, hj⟩ := mem_distinctEigenvalueFinset_iff_exists.mp hmem
    rw [← hj]
    exact (distinctEigenvalues_strictAnti G).antitone (Nat.zero_le _)
  have h2 : distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩ ≤ (δ : ℝ) := by
    have hmem := distinctEigenvalues_mem G ⟨0, one_le_numDistinctEigenvalues G⟩
    rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, ← G.spectrumMultiset_def] at hmem
    obtain ⟨v, hv_ne, hv_eig⟩ := (G.mem_spectrumMultiset_iff_exists_eigenvector _).mp hmem
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
    obtain ⟨u, _, hu⟩ :=
      Finset.exists_max_image Finset.univ (fun w ↦ |v w|) Finset.univ_nonempty
    have hu_pos : 0 < |v u| := (abs_pos.mpr hu₀).trans_le (hu u₀ (Finset.mem_univ _))
    have hprod : distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩ * |v u| ≤
        (δ : ℝ) * |v u| := by
      have hAv : (G.adjMatrix ℝ *ᵥ v) u =
          distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩ * v u := by
        have hv' := (G.mem_eigenspace_iff _ _).mp hv_eig
        exact congrFun hv' u
      have habs : |distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩| * |v u| ≤
          (δ : ℝ) * |v u| := by
        rw [← abs_mul, ← hAv, SimpleGraph.adjMatrix_mulVec_apply]
        calc |∑ w ∈ G.neighborFinset u, v w|
            ≤ ∑ w ∈ G.neighborFinset u, |v w| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _w ∈ G.neighborFinset u, |v u| :=
              Finset.sum_le_sum fun w _ ↦ hu w (Finset.mem_univ _)
          _ = (G.degree u : ℝ) * |v u| := by
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
          _ = (δ : ℝ) * |v u| := by rw [hreg.degree_eq u]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans habs
    exact le_of_mul_le_mul_right hprod hu_pos
  exact le_antisymm h2 h1

end DistinctSpectrum

/-! ### 3. Minor Polynomials and Linear Program Eq. (2) (§3.1) -/

section MinorPolynomials

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The objective value `Ψ(p) = tr(p(A)) = ∑ m_i p(θ_i)` of a polynomial `p` on `G`. -/
@[nolint defsWithUnderscore]
noncomputable def minorPolyTrace (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) : ℝ :=
  (Polynomial.aeval (G.adjMatrix ℝ) p).trace

/-- Definitional expansion of `minorPolyTrace`. -/
theorem minorPolyTrace_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    minorPolyTrace G p = (Polynomial.aeval (G.adjMatrix ℝ) p).trace := by
  rfl

/-- Evaluation of `minorPolyTrace` as `∑ m_i p(θ_i)`. -/
theorem minorPolyTrace_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    minorPolyTrace G p =
      ∑ i : Fin (numDistinctEigenvalues G),
        (G.eigenvalueMultiplicity (distinctEigenvalues G i) : ℝ) *
          p.eval (distinctEigenvalues G i) :=
  (sum_eigenvalueMultiplicity_mul_eval_eq_trace G p).symm

/-- Scalar homogeneity of `minorPolyTrace`. -/
@[simp]
theorem minorPolyTrace_smul (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (p : ℝ[X]) :
    minorPolyTrace G (c • p) = c * minorPolyTrace G p := by
  simp [minorPolyTrace_def, map_smul, Matrix.trace_smul, smul_eq_mul]

/-- Scalar-polynomial homogeneity of `minorPolyTrace`. -/
@[simp]
theorem minorPolyTrace_C_mul (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (p : ℝ[X]) :
    minorPolyTrace G (Polynomial.C c * p) = c * minorPolyTrace G p := by
  rw [← Polynomial.smul_eq_C_mul, minorPolyTrace_smul]

/-- Trace of the constant polynomial `1` equals `Fintype.card V`. -/
@[simp]
theorem minorPolyTrace_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    minorPolyTrace G 1 = (Fintype.card V : ℝ) := by
  simp [minorPolyTrace_def]

/-- Feasibility for the minor-polynomial linear program Eq. (2) of degree `k`:
`deg p ≤ k`, `p(θ_0) = 1`, and `p(θ_i) ≥ 0` on the entire spectrum. -/
@[nolint defsWithUnderscore]
def IsMinorPolyFeasible (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (p : ℝ[X]) : Prop :=
  Nonempty V ∧ p.natDegree ≤ k ∧
    (∀ [Nonempty V], p.eval (distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩) = 1) ∧
    ∀ i : Fin (numDistinctEigenvalues G), 0 ≤ p.eval (distinctEigenvalues G i)

/-- Definitional expansion of `IsMinorPolyFeasible`. -/
theorem isMinorPolyFeasible_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (p : ℝ[X]) :
    IsMinorPolyFeasible G k p ↔
      p.natDegree ≤ k ∧
        p.eval (distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩) = 1 ∧
        ∀ i : Fin (numDistinctEigenvalues G), 0 ≤ p.eval (distinctEigenvalues G i) := by
  simp only [IsMinorPolyFeasible]
  exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨‹_›, h1, h2, h3⟩⟩

/-- Degree bound extracted from `IsMinorPolyFeasible`. -/
theorem IsMinorPolyFeasible.natDegree_le {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {p : ℝ[X]} (hp : IsMinorPolyFeasible G k p) : p.natDegree ≤ k :=
  hp.2.1

/-- Normalization `p(θ_0) = 1` extracted from `IsMinorPolyFeasible`. -/
theorem IsMinorPolyFeasible.eval_zero [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : IsMinorPolyFeasible G k p) :
    p.eval (distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩) = 1 :=
  hp.2.2.1

/-- Nonnegativity on the spectrum extracted from `IsMinorPolyFeasible`. -/
theorem IsMinorPolyFeasible.eval_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {p : ℝ[X]} (hp : IsMinorPolyFeasible G k p) (i : Fin (numDistinctEigenvalues G)) :
    0 ≤ p.eval (distinctEigenvalues G i) :=
  hp.2.2.2 i

/-- A `k`-minor polynomial `f_k` of `G` is a feasible solution to Eq. (2) minimizing
`tr(p(A))` among all `k`-minor feasible polynomials. -/
@[nolint defsWithUnderscore]
def IsMinorPolynomial (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (f : ℝ[X]) : Prop :=
  IsMinorPolyFeasible G k f ∧
    ∀ p : ℝ[X], IsMinorPolyFeasible G k p → minorPolyTrace G f ≤ minorPolyTrace G p

/-- Definitional expansion of `IsMinorPolynomial`. -/
theorem isMinorPolynomial_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (f : ℝ[X]) :
    IsMinorPolynomial G k f ↔
      IsMinorPolyFeasible G k f ∧
        ∀ p : ℝ[X], IsMinorPolyFeasible G k p → minorPolyTrace G f ≤ minorPolyTrace G p :=
  Iff.rfl

/-- Explicit `1`-minor polynomial `(x - θ_d) / (θ_0 - θ_d)`. -/
@[nolint defsWithUnderscore]
noncomputable def minorPolyOne (θ₀ θd : ℝ) : ℝ[X] :=
  Polynomial.C ((θ₀ - θd)⁻¹) * (Polynomial.X - Polynomial.C θd)

/-- Definitional expansion of `minorPolyOne`. -/
theorem minorPolyOne_def (θ₀ θd : ℝ) :
    minorPolyOne θ₀ θd = Polynomial.C ((θ₀ - θd)⁻¹) * (Polynomial.X - Polynomial.C θd) := by
  rfl

/-- Degree bound for `minorPolyOne`. -/
theorem natDegree_minorPolyOne_le (θ₀ θd : ℝ) : (minorPolyOne θ₀ θd).natDegree ≤ 1 := by
  rw [minorPolyOne_def]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)

/-- Evaluation of `minorPolyOne`. -/
@[simp]
theorem eval_minorPolyOne (θ₀ θd x : ℝ) :
    (minorPolyOne θ₀ θd).eval x = (x - θd) / (θ₀ - θd) := by
  rw [minorPolyOne_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, div_eq_inv_mul]

/-- Explicit `2`-minor polynomial `(x - a)(x - b) / ((θ_0 - a)(θ_0 - b))`. -/
@[nolint defsWithUnderscore]
noncomputable def minorPolyTwo (θ₀ a b : ℝ) : ℝ[X] :=
  Polynomial.C (((θ₀ - a) * (θ₀ - b))⁻¹) *
    ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))

/-- Definitional expansion of `minorPolyTwo`. -/
theorem minorPolyTwo_def (θ₀ a b : ℝ) :
    minorPolyTwo θ₀ a b =
      Polynomial.C (((θ₀ - a) * (θ₀ - b))⁻¹) *
        ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) := by
  rfl

/-- Degree bound for `minorPolyTwo`. -/
theorem natDegree_minorPolyTwo_le (θ₀ a b : ℝ) : (minorPolyTwo θ₀ a b).natDegree ≤ 2 := by
  rw [minorPolyTwo_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  have ha := Polynomial.natDegree_X_sub_C_le a
  have hb := Polynomial.natDegree_X_sub_C_le b
  omega

/-- Evaluation of `minorPolyTwo`. -/
@[simp]
theorem eval_minorPolyTwo (θ₀ a b x : ℝ) :
    (minorPolyTwo θ₀ a b).eval x = ((x - a) * (x - b)) / ((θ₀ - a) * (θ₀ - b)) := by
  simp only [minorPolyTwo_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  ring

/-- Explicit `3`-minor candidate polynomial `(x - a)(x - b)(x - c) / ((θ_0 - a)(θ_0 - b)(θ_0 - c))`.
-/
@[nolint defsWithUnderscore]
noncomputable def minorPolyThree (θ₀ a b c : ℝ) : ℝ[X] :=
  Polynomial.C (((θ₀ - a) * (θ₀ - b) * (θ₀ - c))⁻¹) *
    ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c))

/-- Definitional expansion of `minorPolyThree`. -/
theorem minorPolyThree_def (θ₀ a b c : ℝ) :
    minorPolyThree θ₀ a b c =
      Polynomial.C (((θ₀ - a) * (θ₀ - b) * (θ₀ - c))⁻¹) *
        ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
          (Polynomial.X - Polynomial.C c)) := by
  rfl

/-- Degree bound for `minorPolyThree`. -/
theorem natDegree_minorPolyThree_le (θ₀ a b c : ℝ) :
    (minorPolyThree θ₀ a b c).natDegree ≤ 3 := by
  rw [minorPolyThree_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)).natDegree ≤ 2 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have ha := Polynomial.natDegree_X_sub_C_le a
    have hb := Polynomial.natDegree_X_sub_C_le b
    omega
  have hc := Polynomial.natDegree_X_sub_C_le c
  omega

/-- Evaluation of `minorPolyThree`. -/
@[simp]
theorem eval_minorPolyThree (θ₀ a b c x : ℝ) :
    (minorPolyThree θ₀ a b c).eval x =
      ((x - a) * (x - b) * (x - c)) / ((θ₀ - a) * (θ₀ - b) * (θ₀ - c)) := by
  simp only [minorPolyThree_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  ring

/-- Hoffman polynomial `H(x)` normalized so `H(θ_0) = n` and `H(θ_i) = 0` for `i ≥ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def hoffmanPoly (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ[X] :=
  (Fintype.card V : ℝ) •
    Polynomial.C ((∏ i ∈ Finset.univ.filter (fun i : Fin (numDistinctEigenvalues G) ↦ 0 < i.val),
      (distinctEigenvalues G ⟨0, Nat.zero_lt_of_lt i.isLt⟩ -
        distinctEigenvalues G i))⁻¹) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin (numDistinctEigenvalues G) ↦ 0 < i.val),
      (Polynomial.X - Polynomial.C (distinctEigenvalues G i))

/-- Definitional expansion of `hoffmanPoly`. -/
theorem hoffmanPoly_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    hoffmanPoly G =
      (Fintype.card V : ℝ) •
        Polynomial.C ((∏ i ∈ Finset.univ.filter
            (fun i : Fin (numDistinctEigenvalues G) ↦ 0 < i.val),
          (distinctEigenvalues G ⟨0, Nat.zero_lt_of_lt i.isLt⟩ -
            distinctEigenvalues G i))⁻¹) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (numDistinctEigenvalues G) ↦ 0 < i.val),
          (Polynomial.X - Polynomial.C (distinctEigenvalues G i)) := by
  rfl

/-- Evaluation of `hoffmanPoly` at `θ_0` equals `Fintype.card V`. -/
@[simp]
theorem eval_hoffmanPoly_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (hoffmanPoly G).eval (distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩) =
      (Fintype.card V : ℝ) := by
  rw [hoffmanPoly_def, Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_C,
    Polynomial.eval_prod]
  have hne : (∏ i ∈ Finset.univ.filter (fun i : Fin (numDistinctEigenvalues G) ↦ 0 < i.val),
      (distinctEigenvalues G ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - distinctEigenvalues G i)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hipos : (0 : ℕ) < i.val := (Finset.mem_filter.mp hi).2
    exact sub_ne_zero.mpr ((distinctEigenvalues_strictAnti G) hipos).ne'
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Evaluation of `hoffmanPoly` at `θ_i` vanishes for every `i > 0`. -/
@[simp]
theorem eval_hoffmanPoly_of_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {i : Fin (numDistinctEigenvalues G)} (hi : 0 < i.val) :
    (hoffmanPoly G).eval (distinctEigenvalues G i) = 0 := by
  rw [hoffmanPoly_def, Polynomial.eval_mul, Polynomial.eval_prod]
  have himem : i ∈ Finset.univ.filter (fun j : Fin (numDistinctEigenvalues G) ↦ 0 < j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hzero :
      (∏ j ∈ Finset.univ.filter (fun j : Fin (numDistinctEigenvalues G) ↦ 0 < j.val),
        (Polynomial.X - Polynomial.C (distinctEigenvalues G j)).eval (distinctEigenvalues G i)) =
        0 :=
    Finset.prod_eq_zero himem (by simp)
  rw [hzero, mul_zero]

/-- Degree bound `natDegree (hoffmanPoly G) ≤ numDistinctEigenvalues G - 1`. -/
theorem natDegree_hoffmanPoly_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    (hoffmanPoly G).natDegree ≤ numDistinctEigenvalues G - 1 := by
  rw [hoffmanPoly_def, Polynomial.smul_eq_C_mul, ← Polynomial.C_mul]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le
    (Finset.univ.filter (fun i : Fin (numDistinctEigenvalues G) ↦ 0 < i.val))
    (fun i ↦ Polynomial.X - Polynomial.C (distinctEigenvalues G i))).trans ?_
  have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin (numDistinctEigenvalues G) ↦ 0 < i.val),
      (Polynomial.X - Polynomial.C (distinctEigenvalues G i)).natDegree ≤ 1 := fun i _ ↦
    Polynomial.natDegree_X_sub_C_le (distinctEigenvalues G i)
  refine (Finset.sum_le_sum hsub).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  by_cases hpos : 0 < numDistinctEigenvalues G
  · have heq : Finset.univ.filter (fun i : Fin (numDistinctEigenvalues G) ↦ 0 < i.val) =
        Finset.univ.erase ⟨0, hpos⟩ := by
      ext i
      simp [Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  · have h0 : numDistinctEigenvalues G = 0 := by omega
    rw [Finset.filter_eq_empty_iff.mpr (fun i _ ↦ absurd i.isLt (by omega))]
    simp [h0]

/-- Ratio-type closed-form upper bound `H_1 = n * (-θ_d) / (δ - θ_d)`. -/
@[nolint defsWithUnderscore]
noncomputable def hoffmanRatioBound (n : ℕ) (δ θd : ℝ) : ℝ :=
  (n : ℝ) * (-θd) / (δ - θd)

/-- Definitional expansion of `hoffmanRatioBound`. -/
theorem hoffmanRatioBound_def (n : ℕ) (δ θd : ℝ) :
    hoffmanRatioBound n δ θd = (n : ℝ) * (-θd) / (δ - θd) := by
  rfl

/-- Ratio-type closed-form upper bound `H_2 = n * (δ + θ_i θ_{i-1}) / ((δ - θ_i)(δ - θ_{i-1}))`.
-/
@[nolint defsWithUnderscore]
noncomputable def ratioBoundTwo (n : ℕ) (δ a b : ℝ) : ℝ :=
  (n : ℝ) * (δ + a * b) / ((δ - a) * (δ - b))

/-- Definitional expansion of `ratioBoundTwo`. -/
theorem ratioBoundTwo_def (n : ℕ) (δ a b : ℝ) :
    ratioBoundTwo n δ a b = (n : ℝ) * (δ + a * b) / ((δ - a) * (δ - b)) := by
  rfl

/-- Ratio-type closed-form upper bound `H_3` from Kavi–Newman (Eq. (6)). -/
@[nolint defsWithUnderscore]
noncomputable def ratioBoundThree (n n_t : ℕ) (δ a b c : ℝ) : ℝ :=
  (n : ℝ) * (2 * (n_t : ℝ) - δ * (a + b + c) - a * b * c) /
    ((δ - a) * (δ - b) * (δ - c))

/-- Definitional expansion of `ratioBoundThree`. -/
theorem ratioBoundThree_def (n n_t : ℕ) (δ a b c : ℝ) :
    ratioBoundThree n n_t δ a b c =
      (n : ℝ) * (2 * (n_t : ℝ) - δ * (a + b + c) - a * b * c) /
        ((δ - a) * (δ - b) * (δ - c)) := by
  rfl

end MinorPolynomials

/-! ### 4. Lovász Primal SDP Set (§3.2) -/

section LovaszPrimal

variable {V : Type*}

/-- The primal Lovász matrix set: symmetric `V × V` real matrices with `A_{uu} = 1` and
`A_{uv} = 1` whenever `¬ G.Adj u v`. -/
@[nolint defsWithUnderscore]
def LovaszPrimalSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  { A : Matrix V V ℝ | A.IsSymm ∧ (∀ u : V, A u u = 1) ∧ ∀ u v : V, ¬ G.Adj u v → A u v = 1 }

/-- Definitional expansion of `LovaszPrimalSet`. -/
theorem lovaszPrimalSet_def (G : SimpleGraph V) :
    LovaszPrimalSet G =
      { A : Matrix V V ℝ | A.IsSymm ∧ (∀ u : V, A u u = 1) ∧
        ∀ u v : V, ¬ G.Adj u v → A u v = 1 } := by
  rfl

/-- Membership characterization for `LovaszPrimalSet`. -/
@[simp]
theorem mem_lovaszPrimalSet_iff {G : SimpleGraph V} {A : Matrix V V ℝ} :
    A ∈ LovaszPrimalSet G ↔
      A.IsSymm ∧ (∀ u : V, A u u = 1) ∧ ∀ u v : V, ¬ G.Adj u v → A u v = 1 :=
  Iff.rfl

end LovaszPrimal

/-! ### 5. Haemers Fitting Matrices and Shannon Polynomials (§4) -/

section HaemersAndShannonPoly

/-- A matrix `B : Matrix V V F` fits a graph `G` (`B ∝ G`) if every diagonal entry `B i i` is
nonzero and `B i j = 0` whenever `i ≠ j` and `¬ G.Adj i j`. -/
@[nolint defsWithUnderscore]
def FitsGraph {V F : Type*} [Zero F] (G : SimpleGraph V) (B : Matrix V V F) : Prop :=
  (∀ i : V, B i i ≠ 0) ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → B i j = 0

/-- Definitional expansion of `FitsGraph`. -/
theorem fitsGraph_def {V F : Type*} [Zero F] (G : SimpleGraph V) (B : Matrix V V F) :
    FitsGraph G B ↔ (∀ i : V, B i i ≠ 0) ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → B i j = 0 :=
  Iff.rfl

/-- Diagonal nonvanishing extracted from `FitsGraph`. -/
theorem FitsGraph.diag_ne_zero {V F : Type*} [Zero F] {G : SimpleGraph V} {B : Matrix V V F}
    (hB : FitsGraph G B) (i : V) : B i i ≠ 0 :=
  hB.1 i

/-- Off-diagonal vanishing on non-edges extracted from `FitsGraph`. -/
theorem FitsGraph.apply_eq_zero {V F : Type*} [Zero F] {G : SimpleGraph V} {B : Matrix V V F}
    (hB : FitsGraph G B) {i j : V} (hne : i ≠ j) (hnadj : ¬ G.Adj i j) : B i j = 0 :=
  hB.2 i j hne hnadj

/-- Haemers minimum rank `R_F(G) = min_{B ∝ G} rank(B)` over a field `F`. -/
@[nolint defsWithUnderscore]
noncomputable def haemersMinRank {V : Type*} (F : Type*) [Fintype V] [Field F]
    (G : SimpleGraph V) : ℕ :=
  sInf { r : ℕ | ∃ B : Matrix V V F, FitsGraph G B ∧ B.rank = r }

/-- Definitional expansion of `haemersMinRank`. -/
theorem haemersMinRank_def {V : Type*} (F : Type*) [Fintype V] [Field F] (G : SimpleGraph V) :
    haemersMinRank F G = sInf { r : ℕ | ∃ B : Matrix V V F, FitsGraph G B ∧ B.rank = r } := by
  rfl

/-- Polynomial rank-type upper bound for `G^k`:
`min { rank(p(A)) | deg p ≤ k, ∀ i, p(A)_{ii} ≠ 0 }`. -/
@[nolint defsWithUnderscore]
noncomputable def polyRankBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf { r : ℕ | ∃ p : ℝ[X], p.natDegree ≤ k ∧
    (∀ i : V, (Polynomial.aeval (G.adjMatrix ℝ) p) i i ≠ 0) ∧
    (Polynomial.aeval (G.adjMatrix ℝ) p).rank = r }

/-- Definitional expansion of `polyRankBound`. -/
theorem polyRankBound_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    polyRankBound G k =
      sInf { r : ℕ | ∃ p : ℝ[X], p.natDegree ≤ k ∧
        (∀ i : V, (Polynomial.aeval (G.adjMatrix ℝ) p) i i ≠ 0) ∧
        (Polynomial.aeval (G.adjMatrix ℝ) p).rank = r } := by
  rfl

/-- Monic polynomial `∏ i ∈ I, (X - C θ_i)` vanishing on a subset `I` of distinct eigenvalues. -/
@[nolint defsWithUnderscore]
noncomputable def monicSubsetPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) : ℝ[X] :=
  ∏ i ∈ I, (Polynomial.X - Polynomial.C (distinctEigenvalues G i))

/-- Definitional expansion of `monicSubsetPoly`. -/
theorem monicSubsetPoly_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) :
    monicSubsetPoly G I = ∏ i ∈ I, (Polynomial.X - Polynomial.C (distinctEigenvalues G i)) := by
  rfl

/-- Evaluation of `monicSubsetPoly`. -/
@[simp]
theorem eval_monicSubsetPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) (x : ℝ) :
    (monicSubsetPoly G I).eval x = ∏ i ∈ I, (x - distinctEigenvalues G i) := by
  simp [monicSubsetPoly_def, Polynomial.eval_prod]

/-- Degree bound for `monicSubsetPoly`. -/
theorem natDegree_monicSubsetPoly_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) :
    (monicSubsetPoly G I).natDegree ≤ I.card := by
  rw [monicSubsetPoly_def]
  refine (Polynomial.natDegree_prod_le I
    (fun i ↦ Polynomial.X - Polynomial.C (distinctEigenvalues G i))).trans ?_
  have hsub : ∀ i ∈ I, (Polynomial.X - Polynomial.C (distinctEigenvalues G i)).natDegree ≤ 1 :=
    fun i _ ↦ Polynomial.natDegree_X_sub_C_le (distinctEigenvalues G i)
  refine (Finset.sum_le_sum hsub).trans ?_
  simp

/-- Trace `T_I = ∑_j m_j p_I(θ_j)` of `monicSubsetPoly G I` evaluated at `A(G)`. -/
@[nolint defsWithUnderscore]
noncomputable def monicSubsetTrace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) : ℝ :=
  ∑ j : Fin (numDistinctEigenvalues G),
    (G.eigenvalueMultiplicity (distinctEigenvalues G j) : ℝ) *
      (monicSubsetPoly G I).eval (distinctEigenvalues G j)

/-- Definitional expansion of `monicSubsetTrace`. -/
theorem monicSubsetTrace_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) :
    monicSubsetTrace G I =
      ∑ j : Fin (numDistinctEigenvalues G),
        (G.eigenvalueMultiplicity (distinctEigenvalues G j) : ℝ) *
          (monicSubsetPoly G I).eval (distinctEigenvalues G j) := by
  rfl

/-- `monicSubsetTrace` equals `minorPolyTrace G (monicSubsetPoly G I)`. -/
theorem monicSubsetTrace_eq_minorPolyTrace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) :
    monicSubsetTrace G I = minorPolyTrace G (monicSubsetPoly G I) := by
  rw [monicSubsetTrace_def, minorPolyTrace_eq_sum]

/-- Feasibility in the Shannon polynomial MILP Eq. (13):
`I` has size `k`, `s = γ • ∏_{i ∈ I} (X - θ_i)`, and `∑_j m_j s(θ_j) = 1`. -/
@[nolint defsWithUnderscore]
def IsShannonPolyFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (I : Finset (Fin (numDistinctEigenvalues G))) (s : ℝ[X]) : Prop :=
  I.card = k ∧
    (∃ γ : ℝ, s = Polynomial.C γ * monicSubsetPoly G I) ∧
    ∑ j : Fin (numDistinctEigenvalues G),
      (G.eigenvalueMultiplicity (distinctEigenvalues G j) : ℝ) *
        s.eval (distinctEigenvalues G j) = 1

/-- Definitional expansion of `IsShannonPolyFeasible`. -/
theorem isShannonPolyFeasible_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (I : Finset (Fin (numDistinctEigenvalues G))) (s : ℝ[X]) :
    IsShannonPolyFeasible G k I s ↔
      I.card = k ∧
        (∃ γ : ℝ, s = Polynomial.C γ * monicSubsetPoly G I) ∧
        ∑ j : Fin (numDistinctEigenvalues G),
          (G.eigenvalueMultiplicity (distinctEigenvalues G j) : ℝ) *
            s.eval (distinctEigenvalues G j) = 1 :=
  Iff.rfl

/-- An optimal Shannon polynomial `s_k` solves Eq. (13) by maximizing
`∑_{i ∈ I} m_i` over all feasible `(I, s)`. -/
@[nolint defsWithUnderscore]
def IsShannonPolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (I : Finset (Fin (numDistinctEigenvalues G))) (s : ℝ[X]) : Prop :=
  IsShannonPolyFeasible G k I s ∧
    ∀ I' s', IsShannonPolyFeasible G k I' s' →
      ∑ i ∈ I', G.eigenvalueMultiplicity (distinctEigenvalues G i) ≤
        ∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i)

/-- Definitional expansion of `IsShannonPolynomial`. -/
theorem isShannonPolynomial_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (I : Finset (Fin (numDistinctEigenvalues G))) (s : ℝ[X]) :
    IsShannonPolynomial G k I s ↔
      IsShannonPolyFeasible G k I s ∧
        ∀ I' s', IsShannonPolyFeasible G k I' s' →
          ∑ i ∈ I', G.eigenvalueMultiplicity (distinctEigenvalues G i) ≤
            ∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i) :=
  Iff.rfl

end HaemersAndShannonPoly

end Papers.arxiv_2510_16151
