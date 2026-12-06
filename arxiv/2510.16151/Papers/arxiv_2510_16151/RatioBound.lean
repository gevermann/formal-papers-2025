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

public import Papers.arxiv_2510_16151.Defs

/-!
# Ratio-Type Bounds, Partial Walk-Regularity, and Minor Polynomials

Formalization of the ratio-type bound for $k$-independence numbers, girth and distance-regularity
criteria for partial walk-regularity, divided-difference equivalence and dual-SDP upper bounds on
the Shannon capacity of graph powers via minor polynomials, explicit optimal minor polynomials
for small degrees and the Hoffman polynomial, and the $r$-antipodal distance-regular graph
proposition, all under standard Lean axioms.
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2510_16151

/-! ### 0. Shared Spectral Helpers -/

section SpectralHelpers
open Polynomial (X C aeval eval eval_add)
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isSymm_aeval_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    (aeval (G.adjMatrix ℝ) p).IsSymm := by
  rw [Matrix.IsSymm, G.aeval_eq_sum_eval_smul_spectralProj p, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [Matrix.transpose_smul, G.spectralProj_transpose]

omit [DecidableEq V] in
private lemma adjMatrix_mulVec_ones {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hreg : G.IsRegularOfDegree δ) : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (δ : ℝ) • (1 : V → ℝ) := by
  ext v; simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)

private lemma dotProduct_aeval_eq_sum_spectralProj (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) (y : V → ℝ) : y ⬝ᵥ (aeval (G.adjMatrix ℝ) p *ᵥ y) =
      ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset,
        p.eval θ * ((G.spectralProj θ *ᵥ y) ⬝ᵥ (G.spectralProj θ *ᵥ y)) := by
  rw [G.aeval_eq_sum_eval_smul_spectralProj p, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1; conv_lhs => rw [← G.spectralProj_mul_self θ, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← G.spectralProj_transpose θ, Matrix.vecMul_transpose,
    G.spectralProj_transpose θ]

omit [DecidableEq V] in
private lemma nonempty_of_regular_pos [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hreg : G.IsRegularOfDegree δ) (hδ : 1 ≤ δ) : Nontrivial V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree v ▸ (hreg v).symm ▸ hδ)
  exact ⟨⟨v, w, ((G.mem_neighborFinset v w).mp hw).ne⟩⟩

private lemma spectralProj_mulVec_zero_of_dot (G : SimpleGraph V) [DecidableRel G.Adj]
    {θ : ℝ} {v w : V → ℝ} (hmult : G.eigenvalueMultiplicity θ = 1) (hv : v ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ v = θ • v) (hdot : v ⬝ᵥ w = 0) : G.spectralProj θ *ᵥ w = 0 := by
  have hc : ((G.adjMatrix ℝ).charpoly).roots.count θ = 1 :=
    G.spectrumMultiset_def ▸ G.count_spectrumMultiset_eq_eigenvalueMultiplicity θ ▸ hmult
  ext x; simp only [Matrix.mulVec, G.spectralProj_apply_of_count_roots_eq_one hc hv heig x,
    Pi.zero_apply]
  rw [show (fun j ↦ v x * v j / (v ⬝ᵥ v)) = (v x / (v ⬝ᵥ v)) • v from funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring, smul_dotProduct, hdot, smul_zero]

private lemma le_dotProduct_aeval_of_spectralProj [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) (y : V → ℝ) (c : ℝ)
    (h0 : G.spectralProj (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) *ᵥ y = 0 ∨
      c ≤ p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩))
    (hpos : ∀ i : Fin (Fintype.card V), 0 < i.val → c ≤ p.eval (G.adjEigenvalues i)) :
    c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (aeval (G.adjMatrix ℝ) p *ᵥ y) := by
  have hs := dotProduct_aeval_eq_sum_spectralProj G 1 y
  simp only [map_one, Matrix.one_mulVec, Polynomial.eval_one, one_mul] at hs
  rw [hs, Finset.mul_sum, dotProduct_aeval_eq_sum_spectralProj G p y]
  refine Finset.sum_le_sum fun θ hθ ↦ ?_
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp
    (G.roots_charpoly_adjMatrix_real ▸ Multiset.mem_toFinset.mp hθ)
  have hnn : 0 ≤ (G.spectralProj (G.adjEigenvalues i) *ᵥ y) ⬝ᵥ
      (G.spectralProj (G.adjEigenvalues i) *ᵥ y) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · obtain rfl : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
    rcases h0 with hE | hle
    · rw [hE, dotProduct_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right hle hnn
  · exact mul_le_mul_of_nonneg_right (hpos i hipos) hnn

private lemma dotProduct_aeval_ortho_decomp [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hreg : G.IsRegularOfDegree δ) (p : ℝ[X]) {x y : V → ℝ}
    (hy : y = x - ((x ⬝ᵥ (1 : V → ℝ)) / Fintype.card V) • (1 : V → ℝ)) :
    y ⬝ᵥ (1 : V → ℝ) = 0 ∧ y ⬝ᵥ y = x ⬝ᵥ x - (x ⬝ᵥ (1 : V → ℝ)) ^ 2 / Fintype.card V ∧
      x ⬝ᵥ (aeval (G.adjMatrix ℝ) p *ᵥ x) = y ⬝ᵥ (aeval (G.adjMatrix ℝ) p *ᵥ y) +
        p.eval (δ : ℝ) * ((x ⬝ᵥ (1 : V → ℝ)) ^ 2 / Fintype.card V) := by
  have hpow : ∀ k : ℕ, ((G.adjMatrix ℝ) ^ k) *ᵥ (1 : V → ℝ) = (δ : ℝ) ^ k • (1 : V → ℝ) :=
    Nat.rec (by simp) fun k ih ↦ by rw [pow_succ, ← Matrix.mulVec_mulVec,
      adjMatrix_mulVec_ones hreg, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hM1 : aeval (G.adjMatrix ℝ) p *ᵥ (1 : V → ℝ) = p.eval (δ : ℝ) • (1 : V → ℝ) := by
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq => simp only [map_add, Matrix.add_mulVec, eval_add, add_smul, hp, hq]
    | monomial k a => simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow,
        smul_smul]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = Fintype.card V := by simp [dotProduct]
  have hM1x : (1 : V → ℝ) ⬝ᵥ (aeval (G.adjMatrix ℝ) p *ᵥ x) = p.eval (δ : ℝ) * (x ⬝ᵥ 1) := by
    rw [Matrix.dotProduct_mulVec, ← (isSymm_aeval_adjMatrix G p).eq, Matrix.vecMul_transpose,
      hM1, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hquad : y ⬝ᵥ (aeval (G.adjMatrix ℝ) p *ᵥ y) = x ⬝ᵥ (aeval (G.adjMatrix ℝ) p *ᵥ x) -
      p.eval (δ : ℝ) * ((x ⬝ᵥ 1) ^ 2 / Fintype.card V) := by
    rw [hy]; simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hM1, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, hM1x, h11]; ring
  exact ⟨by rw [hy]; simp [sub_dotProduct, smul_dotProduct, h11, div_mul_cancel₀ _ hn],
    by rw [hy]; simp [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h11,
      dotProduct_comm (1 : V → ℝ) x]; ring, eq_add_of_sub_eq hquad.symm⟩

end SpectralHelpers

/-! ### 1. Ratio-Type Bound -/

section RatioBoundSection
open Polynomial (X C aeval eval eval_X)
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The minimum value `min_{i ≥ 1} p(λ_i)` of `p` over the non-principal adjacency eigenvalues
of a nontrivial finite simple graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def minNonPrincipalEval [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) : ℝ :=
  (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < i.val)).inf'
    ⟨⟨1, Fintype.one_lt_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩⟩
    fun i ↦ p.eval (G.adjEigenvalues i)

/-- Definitional expansion of `minNonPrincipalEval`. -/
theorem minNonPrincipalEval_def [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) : minNonPrincipalEval G p =
      (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < i.val)).inf'
        ⟨⟨1, Fintype.one_lt_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩⟩
        fun i ↦ p.eval (G.adjEigenvalues i) := by rfl

/-- Lower bound `minNonPrincipalEval G p ≤ p(λ_i)` for every `i ≥ 1`. -/
theorem minNonPrincipalEval_le [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    minNonPrincipalEval G p ≤ p.eval (G.adjEigenvalues i) :=
  minNonPrincipalEval_def G p ▸ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Some index `i ≥ 1` attains `minNonPrincipalEval G p`. -/
theorem exists_eq_minNonPrincipalEval [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) : ∃ i : Fin (Fintype.card V), 0 < i.val ∧
      p.eval (G.adjEigenvalues i) = minNonPrincipalEval G p := by
  obtain ⟨i, hi, heq⟩ := (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
    0 < i.val)).exists_mem_eq_inf' _ fun i ↦ p.eval (G.adjEigenvalues i)
  exact ⟨i, (Finset.mem_filter.mp hi).2, minNonPrincipalEval_def G p ▸ heq.symm⟩

/-- Specialization `minNonPrincipalEval G X = λ_n`. -/
@[simp]
theorem minNonPrincipalEval_X [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    minNonPrincipalEval G Polynomial.X =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  refine le_antisymm ?_ ?_
  · simpa using minNonPrincipalEval_le G X
      (i := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)
      (Nat.sub_pos_of_lt Fintype.one_lt_card)
  · obtain ⟨i, _, hi⟩ := exists_eq_minNonPrincipalEval G X
    rw [← hi, eval_X]; exact G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)

/-- Spectral lower bound on `1^\perp` for a regular graph: if `y ⬝ᵥ 1 = 0`, then
`minNonPrincipalEval G p * (y ⬝ᵥ y) ≤ y ⬝ᵥ (p(A) *ᵥ y)`. -/
theorem minNonPrincipalEval_mul_dotProduct_le [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ : ℕ} (hreg : G.IsRegularOfDegree δ) (p : ℝ[X]) {y : V → ℝ}
    (hy : y ⬝ᵥ (1 : V → ℝ) = 0) :
    minNonPrincipalEval G p * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Polynomial.aeval (G.adjMatrix ℝ) p *ᵥ y) := by
  have h0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (δ : ℝ) := by
    rw [← distinctEigenvalues_zero_eq_max, distinctEigenvalues_zero_eq_degree hreg]
  refine le_dotProduct_aeval_of_spectralProj G p y _ ?_ fun _ hi ↦ minNonPrincipalEval_le G p hi
  rcases eq_or_lt_of_le (h0 ▸ G.adjEigenvalues_antitone (Nat.zero_le 1) :
      G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ ≤ δ) with heq | hlt
  · exact Or.inr (by rw [h0, ← heq]; exact minNonPrincipalEval_le G p Nat.zero_lt_one)
  · have hmult : G.eigenvalueMultiplicity (δ : ℝ) = 1 := by
      rw [G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues, Finset.card_eq_one]
      refine ⟨⟨0, Fintype.card_pos⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simpa using h0,
        fun i hi ↦ Fin.ext <| Nat.eq_zero_of_not_pos fun hip ↦ by
          linarith [(Finset.mem_filter.mp hi).2,
            G.adjEigenvalues_antitone (show ⟨1, Fintype.one_lt_card⟩ ≤ i from hip)]⟩⟩
    exact Or.inl (h0 ▸ spectralProj_mulVec_zero_of_dot G hmult
      (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary V)))
      (adjMatrix_mulVec_ones hreg) (dotProduct_comm _ y ▸ hy))

/-- **Ratio-type bound** (Abiad–Coutinho–Fiol): for any `δ`-regular graph `G` on `n ≥ 2`
vertices and any real polynomial `p` of degree at most `k` with `λ(p) < p(δ)`,
`α_k(G) ≤ n * (W(p) - λ(p)) / (p(δ) - λ(p))`. -/
theorem ratioBound_acf19 [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] {δ k : ℕ}
    (hreg : G.IsRegularOfDegree δ) {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hlt : minNonPrincipalEval G p < p.eval (δ : ℝ)) :
    (G.distIndepNum k : ℝ) ≤ (Fintype.card V : ℝ) * (G.diagMax p - minNonPrincipalEval G p) /
      (p.eval (δ : ℝ) - minNonPrincipalEval G p) := by
  obtain ⟨S, hS⟩ := G.exists_isNDistIndepSet_distIndepNum k
  let n : ℝ := Fintype.card V; let s : ℝ := S.card; let lamP := minNonPrincipalEval G p
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < s := Nat.cast_pos.mpr (hS.card_eq.symm ▸ G.distIndepNum_pos k)
  let x : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
  have hxx : x ⬝ᵥ x = s ∧ x ⬝ᵥ (1 : V → ℝ) = s := by simp [dotProduct, x, s]
  obtain ⟨hy1, hyy, hquad⟩ := dotProduct_aeval_ortho_decomp hreg p (x := x) rfl
  rw [hxx.2] at hy1 hyy hquad; rw [hxx.1] at hyy
  have hub : x ⬝ᵥ (aeval (G.adjMatrix ℝ) p *ᵥ x) ≤ s * G.diagMax p := by
    rw [show x ⬝ᵥ (aeval (G.adjMatrix ℝ) p *ᵥ x) = ∑ u ∈ S, (aeval (G.adjMatrix ℝ) p) u u by
      simp only [dotProduct, Matrix.mulVec, x, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_congr rfl fun u hu ↦ Finset.sum_eq_single u (fun v hv hvu ↦
        SimpleGraph.aeval_adjMatrix_apply_eq_zero_of_lt_edist hp (SimpleGraph.isDistIndepSet_iff
          |>.mp hS.isDistIndepSet (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hvu.symm))
        fun h ↦ absurd hu h]
    exact (Finset.sum_le_sum fun u _ ↦ G.le_diagMax p u).trans (by simp [s])
  have hc : lamP * (s - s ^ 2 / n) + p.eval (δ : ℝ) * (s ^ 2 / n) ≤ s * G.diagMax p := by
    rw [← hyy]; linarith [minNonPrincipalEval_mul_dotProduct_le hreg p hy1]
  have hne : n ≠ 0 := hn.ne'; rw [← hS.card_eq, le_div_iff₀ (sub_pos.mpr hlt)]
  refine le_of_mul_le_mul_left ?_ hs
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hn.le (sub_nonpos.mpr hc),
    show s * (s * (p.eval (δ : ℝ) - lamP)) - s * (n * (G.diagMax p - lamP)) = n * (lamP *
      (s - s ^ 2 / n) + p.eval (δ : ℝ) * (s ^ 2 / n) - s * G.diagMax p) by field_simp; ring]

/-- Specialization of `ratioBound_acf19` to `k = 1` and `p = X`, recovering Hoffman's ratio
bound `α(G) ≤ n * (-λ_n) / (δ - λ_n)` for any nonempty `δ`-regular graph with `1 ≤ δ`. -/
theorem hoffmanRatioBound_le_of_acf19 [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hreg : G.IsRegularOfDegree δ) (hδ : 1 ≤ δ) :
    (G.indepNum : ℝ) ≤ hoffmanRatioBound (Fintype.card V) δ
      (G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) := by
  have : Nontrivial V := nonempty_of_regular_pos hreg hδ
  have hdiagX : G.diagMax X = 0 := le_antisymm (G.diagMax_le_iff.mpr fun u ↦ by
      simp [SimpleGraph.adjMatrix_apply]) (‹Nonempty V›.elim fun u ↦ by
      simpa [SimpleGraph.adjMatrix_apply] using G.le_diagMax X u)
  have hlt : minNonPrincipalEval G X < X.eval (δ : ℝ) := by
    rw [minNonPrincipalEval_X, eval_X]
    exact (by simpa [SimpleGraph.adjEigenvalues_def] using
      G.eigenvalues₀_last_adjMatrix_lt_zero hreg hδ :
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < 0).trans_le
      (Nat.cast_nonneg δ)
  simpa [SimpleGraph.distIndepNum_one, hdiagX, minNonPrincipalEval_X, eval_X,
    hoffmanRatioBound_def, zero_sub] using ratioBound_acf19 hreg (k := 1) (p := X) (by simp) hlt

end RatioBoundSection

/-! ### 2. Partial Walk-Regularity Criteria -/

section PartialWalkRegularityCriteria
open SimpleGraph (Walk IsDistanceRegular IntersectionArray edist_comm adj_comm)

private def treeWalkCount (δ : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, _ + 1 => 0 | l + 1, 0 => δ * treeWalkCount δ l 1
  | l + 1, d + 1 => treeWalkCount δ l d + (δ - 1) * treeWalkCount δ l (d + 2)

private lemma treeWalkCount_eq_zero_of_lt {δ : ℕ} : ∀ {l d : ℕ}, l < d → treeWalkCount δ l d = 0
  | 0, 0, h | l + 1, 0, h => (Nat.not_lt_zero _ h).elim | 0, _ + 1, _ => rfl
  | l + 1, d + 1, h => by simp [treeWalkCount, treeWalkCount_eq_zero_of_lt (by omega : l < d),
      treeWalkCount_eq_zero_of_lt (by omega : l < d + 2)]

private lemma diff_dist_adj_symm {V : Type*} {G : SimpleGraph V} {u x y : V} (h : G.Adj x y) :
    G.dist x u = G.dist y u ∨ G.dist x u + 1 = G.dist y u ∨ G.dist y u + 1 = G.dist x u := by
  have := h.diff_dist_adj (u := u); have := G.dist_comm (u := x) (v := u)
  have := G.dist_comm (u := y) (v := u); omega

private lemma isPath_concat_of_dist_eq {V : Type*} {G : SimpleGraph V} {u x y : V}
    {p : Walk G u x} (hp : p.IsPath) (hxy : G.Adj x y) (hpy : p.length = G.dist u x)
    (hdist : G.dist u x + 1 = G.dist u y) : (p.concat hxy).IsPath := by
  classical
  refine hp.concat (fun hy ↦ ?_) hxy
  have := SimpleGraph.dist_le (p.takeUntil y hy); have := p.length_takeUntil_le_length hy; omega

private lemma ne_of_dist_add_one_lt_egirth {V : Type*} {G : SimpleGraph V} {u x y : V}
    (hx : G.Reachable x u) (hy : G.Reachable y u) (hxy : G.Adj x y)
    (heg : (G.dist x u + G.dist y u + 1 : ℕ∞) < G.egirth) : G.dist x u ≠ G.dist y u := by
  classical
  intro heq; obtain ⟨p, hp, _⟩ := hx.symm.exists_path_of_dist
  obtain ⟨q, hq, _⟩ := hy.symm.exists_path_of_dist
  have := G.dist_comm (u := x) (v := u); have := G.dist_comm (u := y) (v := u)
  have hny : y ∉ p.support := fun hm ↦ by
    have := SimpleGraph.dist_le (p.takeUntil y hm); have := p.length_takeUntil_le_length hm
    have hsp := congrArg Walk.length (p.take_spec hm); rw [Walk.length_append] at hsp
    have : 0 < (p.dropUntil y hm).length := by
      cases p.dropUntil y hm <;> [exact absurd rfl hxy.ne.symm; simp]
    omega
  obtain ⟨_, -, -, c, hc, hcl⟩ := (hp.concat hny hxy).exists_isCycle_length_le_add_of_ne hq
    fun h ↦ by have hl := congrArg Walk.length h; simp only [Walk.length_concat] at hl; omega
  simp only [Walk.length_concat] at hcl
  exact (not_lt_of_ge hc.egirth_le_length)
    (lt_of_le_of_lt (Nat.cast_le.mpr (by omega : c.length ≤ G.dist x u + G.dist y u + 1)) heg)

private lemma unique_parent_of_two_mul_dist_lt_egirth {V : Type*} {G : SimpleGraph V} {u y : V}
    (hy : G.Reachable y u) (hpos : 0 < G.dist y u)
    (heg : ((2 * G.dist y u : ℕ) : ℕ∞) < G.egirth) :
    ∃! x : V, G.Adj y x ∧ G.dist x u + 1 = G.dist y u := by
  obtain ⟨q, _, _⟩ := hy.symm.exists_path_of_dist; have := G.dist_comm (u := y) (v := u)
  have hx₀ := q.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))
  have hd₀ : G.dist q.penultimate u + 1 = G.dist y u := by
    have := SimpleGraph.dist_le q.dropLast; have := q.length_dropLast
    have := diff_dist_adj_symm (u := u) hx₀; have := G.dist_comm (u := q.penultimate) (v := u)
    omega
  refine ⟨q.penultimate, ⟨hx₀.symm, hd₀⟩, fun x₁ ⟨hadj₁, hd₁⟩ ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨p₀, hp₀, hl₀⟩ := (hy.symm.trans hx₀.symm.reachable).exists_path_of_dist
  obtain ⟨p₁, hp₁, hl₁⟩ := (hy.symm.trans hadj₁.reachable).exists_path_of_dist
  have := G.dist_comm (u := q.penultimate) (v := u); have := G.dist_comm (u := x₁) (v := u)
  obtain ⟨_, -, -, c, hc, hcl⟩ := (isPath_concat_of_dist_eq hp₀ hx₀ hl₀ (by omega)
    ).exists_isCycle_length_le_add_of_ne (isPath_concat_of_dist_eq hp₁ hadj₁.symm hl₁
      (by omega)) fun h ↦ hne (by simpa using (congrArg Walk.penultimate h).symm)
  simp only [Walk.length_concat] at hcl
  exact (not_lt_of_ge hc.egirth_le_length) (lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) heg)

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_walk_eq_treeWalkCount {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hreg : G.IsRegularOfDegree δ) (u : V) : ∀ (l : ℕ) (v : V), G.Reachable v u →
      ((l + G.dist v u : ℕ) : ℕ∞) < G.egirth →
      Fintype.card {w : Walk G v u // w.length = l} = treeWalkCount δ l (G.dist v u)
  | 0, v, hr, _ => by
    rcases Nat.eq_zero_or_pos (G.dist v u) with hd | hd
    · obtain rfl := hr.dist_eq_zero_iff.mp hd; rw [hd, treeWalkCount, Fintype.card_eq_one_iff]
      exact ⟨⟨.nil, rfl⟩, fun ⟨w, hw⟩ ↦ by cases w <;> [rfl; simp at hw]⟩
    · rw [show G.dist v u = G.dist v u - 1 + 1 by omega, treeWalkCount,
        Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨w, hw⟩ ↦ absurd (hw ▸ SimpleGraph.dist_le w) (by omega)⟩
  | l + 1, v, hr, heg => by
    let S := G.neighborFinset v
    have hSc : S.card = δ := (G.card_neighborFinset_eq_degree v).trans (hreg v)
    let toF : {w : Walk G v u // w.length = l + 1} →
        Σ x : S, {w' : Walk G x.1 u // w'.length = l} := fun ⟨w, hw⟩ ↦ by
      cases w; · simp at hw
      · rename_i h w'; exact ⟨⟨_, (G.mem_neighborFinset v _).mpr h⟩, ⟨w', by simpa using hw⟩⟩
    have hsplit : Fintype.card {w : Walk G v u // w.length = l + 1} =
        ∑ x ∈ S, treeWalkCount δ l (G.dist x u) := by
      rw [Fintype.card_congr ⟨toF, fun ⟨x, w', hw'⟩ ↦ ⟨.cons ((G.mem_neighborFinset v x.1).mp
        x.2) w', by simp [hw']⟩, fun ⟨w, hw⟩ ↦ by cases w <;> [simp at hw; rfl],
        fun ⟨_, _, _⟩ ↦ rfl⟩, Fintype.card_sigma, Finset.sum_coe_sort S fun x ↦
        Fintype.card {w' : Walk G x u // w'.length = l}]
      refine Finset.sum_congr rfl fun x hx ↦ ?_; have hadj := (G.mem_neighborFinset v x).mp hx
      have := diff_dist_adj_symm (u := u) hadj; exact card_walk_eq_treeWalkCount hreg u l x
        (hadj.symm.reachable.trans hr) (lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) heg)
    rw [hsplit]; rcases Nat.eq_zero_or_pos (G.dist v u) with hd0 | hdpos
    · obtain rfl := hr.dist_eq_zero_iff.mp hd0; rw [hd0, treeWalkCount, Finset.sum_congr rfl
        fun x hx ↦ by rw [SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v x).mp
          hx).symm], Finset.sum_const, hSc, smul_eq_mul]
    · obtain ⟨d, hd⟩ : ∃ d, G.dist v u = d + 1 := ⟨G.dist v u - 1, by omega⟩
      rw [hd, treeWalkCount]; by_cases hld : l < d
      · rw [Finset.sum_eq_zero fun x hx ↦ treeWalkCount_eq_zero_of_lt <| by
          have := diff_dist_adj_symm (u := u) ((G.mem_neighborFinset v x).mp hx); omega,
          treeWalkCount_eq_zero_of_lt hld, treeWalkCount_eq_zero_of_lt (by omega), mul_zero,
          add_zero]
      · obtain ⟨x₀, ⟨hx₀_a, _⟩, hx₀_u⟩ := unique_parent_of_two_mul_dist_lt_egirth hr hdpos
          (lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) heg)
        have hx₀_m : x₀ ∈ S := (G.mem_neighborFinset v x₀).mpr hx₀_a
        rw [← Finset.add_sum_erase S _ hx₀_m, show G.dist x₀ u = d by omega]; congr 1
        rw [Finset.sum_congr rfl (g := fun _ ↦ treeWalkCount δ l (d + 2)) fun x hx ↦ ?_,
          Finset.sum_const, Finset.card_erase_of_mem hx₀_m, hSc, smul_eq_mul]
        obtain ⟨hx_ne, hx_m⟩ := Finset.mem_erase.mp hx
        have hxa := (G.mem_neighborFinset v x).mp hx_m
        rcases diff_dist_adj_symm (u := u) hxa with heq | _ | _
        · by_cases hdl : d = l
          · rw [treeWalkCount_eq_zero_of_lt (by omega), treeWalkCount_eq_zero_of_lt (by omega)]
          · exact absurd heq (ne_of_dist_add_one_lt_egirth hr (hxa.symm.reachable.trans hr) hxa
              (lt_of_le_of_lt (by exact_mod_cast (by omega :
                G.dist v u + G.dist x u + 1 ≤ l + 1 + G.dist v u)) heg))
        · rw [show G.dist x u = d + 2 by omega]
        · exact absurd (hx₀_u x ⟨hxa, by omega⟩) hx_ne

/-- Every `δ`-regular graph is `k`-partially walk-regular whenever `(k : ℕ∞) < G.egirth`. -/
theorem IsRegularOfDegree.isPartiallyWalkRegular_of_lt_egirth {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ k : ℕ} (hreg : G.IsRegularOfDegree δ)
    (hk : (k : ℕ∞) < G.egirth) : G.IsPartiallyWalkRegular k := by
  rw [SimpleGraph.isPartiallyWalkRegular_iff_card_walk]; intro l hl u v
  have hlt : ∀ w : V, ((l + G.dist w w : ℕ) : ℕ∞) < G.egirth := fun w ↦ by
    rw [SimpleGraph.dist_self, add_zero]; exact lt_of_le_of_lt (Nat.cast_le.mpr hl) hk
  rw [card_walk_eq_treeWalkCount hreg u l u SimpleGraph.Reachable.rfl (hlt u),
    card_walk_eq_treeWalkCount hreg v l v SimpleGraph.Reachable.rfl (hlt v),
    SimpleGraph.dist_self, SimpleGraph.dist_self]

/-- Every `δ`-regular graph of girth `g` is `2 * ⌊(g - 1) / 2⌋`-partially walk-regular. -/
theorem IsRegularOfDegree.isPartiallyWalkRegular_girth {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hreg : G.IsRegularOfDegree δ) :
    G.IsPartiallyWalkRegular (2 * ((G.girth - 1) / 2)) := by
  by_cases hacyc : G.IsAcyclic
  · rw [hacyc.girth_eq_zero]; exact G.isPartiallyWalkRegular_zero
  · have := Nat.pos_of_ne_zero (mt SimpleGraph.girth_eq_zero.mp hacyc)
    exact IsRegularOfDegree.isPartiallyWalkRegular_of_lt_egirth hreg
      (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) G.natCast_girth_le_egirth)

omit [DecidableEq V] in
private lemma sum_univ_eq_sum_range_distSphereFinset {G : SimpleGraph V} (hconn : G.Connected)
    (u : V) (m : ℕ) (f : V → ℝ) (hf : ∀ w : V, m < G.dist u w → f w = 0) :
    ∑ w : V, f w = ∑ i ∈ Finset.range (m + 1), ∑ w ∈ G.distSphereFinset u i, f w := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w ↦ G.dist u w ≤ m),
    Finset.sum_eq_zero fun w hw ↦ hf w (Nat.lt_of_not_ge (Finset.mem_filter.mp hw).2),
    add_zero, ← Finset.sum_biUnion]
  · congr 1; ext w; simp [Finset.mem_biUnion, hconn.mem_distSphereFinset_iff]
  · exact fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij
      ((hconn.mem_distSphereFinset_iff.mp hwi).symm.trans (hconn.mem_distSphereFinset_iff.mp hwj))

private lemma adjMatrix_pow_entry_const_of_isPartiallyDistanceRegular {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hPDR : IsPartiallyDistanceRegular G k) :
    ∀ m : ℕ, m ≤ k → ∀ j : ℕ, j ≤ k →
      ∃ c : ℝ, ∀ u v : V, G.edist u v = (j : ℕ∞) → ((G.adjMatrix ℝ) ^ m) u v = c
  | 0, _, j, _ => by
    by_cases hj : j = 0
    · subst hj; exact ⟨1, fun u v h ↦ by obtain rfl := SimpleGraph.edist_eq_zero_iff.mp h; simp⟩
    · exact ⟨0, fun u v h ↦ Matrix.one_apply_ne fun (h' : u = v) ↦ by
        subst h'; simp at h; exact hj (Nat.cast_injective h.symm)⟩
  | m + 1, hm, j, hj => by
    obtain ⟨_, hconn, hPDR'⟩ := isPartiallyDistanceRegular_iff.mp hPDR
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have hIH := fun i (hi : i ≤ k) ↦
      adjMatrix_pow_entry_const_of_isPartiallyDistanceRegular hPDR m hm_le i hi
    let c : ℕ → ℝ := fun i ↦ if hi : i ≤ k then (hIH i hi).choose else 0
    let p : ℕ → ℕ := fun i ↦ if hi : i ≤ k then (hPDR' i 1 j hi (by omega) hj).choose else 0
    refine ⟨∑ i ∈ Finset.range (m + 1), c i * (p i : ℝ), fun u v huv ↦ ?_⟩
    rw [pow_succ, Matrix.mul_apply, sum_univ_eq_sum_range_distSphereFinset hconn u m _ fun w hlt ↦
      by rw [SimpleGraph.adjMatrix_pow_apply_eq_zero_of_lt_edist (by
        rw [← (hconn u w).coe_dist_eq_edist]; exact Nat.cast_lt.mpr hlt), zero_mul]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hm_le
    rw [Finset.sum_congr rfl (g := fun w ↦ if w ∈ G.distSphereFinset v 1 then c i else 0)
      fun w hw ↦ by simp only [c, hi_le, ↓reduceDIte, SimpleGraph.adjMatrix_apply,
        SimpleGraph.mem_distSphereFinset, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj,
        adj_comm, mul_ite, mul_one, mul_zero,
        (hIH i hi_le).choose_spec u w (SimpleGraph.mem_distSphereFinset.mp hw)],
      Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp [p, hi_le, (hPDR' i 1 j hi_le (by omega) hj).choose_spec u v huv]

/-- Every `k`-partially distance-regular graph is `(2 * k)`-partially walk-regular. -/
theorem IsPartiallyDistanceRegular.isPartiallyWalkRegular_two_mul {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hPDR : IsPartiallyDistanceRegular G k) :
    G.IsPartiallyWalkRegular (2 * k) := by
  rw [SimpleGraph.isPartiallyWalkRegular_def]; intro l hl u v
  obtain ⟨_, hconn, hPDR'⟩ := isPartiallyDistanceRegular_iff.mp hPDR
  let a := min l k; let b := l - a
  have ha : a ≤ k := min_le_right l k; have hb : b ≤ k := by omega
  let c : ℕ → ℕ → ℝ := fun m i ↦ if h : m ≤ k ∧ i ≤ k then
    (adjMatrix_pow_entry_const_of_isPartiallyDistanceRegular hPDR m h.1 i h.2).choose else 0
  have hdiag : ∀ x : V, ((G.adjMatrix ℝ) ^ l) x x = ∑ i ∈ Finset.range (a + 1), (c a i * c b i) *
      (if hi : i ≤ k then ((hPDR' i i 0 hi hi (Nat.zero_le k)).choose : ℝ) else 0) := fun x ↦ by
    rw [show l = a + b by omega, pow_add, Matrix.mul_apply]
    have ht : ((G.adjMatrix ℝ) ^ b)ᵀ = (G.adjMatrix ℝ) ^ b := by
      rw [Matrix.transpose_pow, G.transpose_adjMatrix]
    simp_rw [show ∀ w : V, ((G.adjMatrix ℝ) ^ b) w x = ((G.adjMatrix ℝ) ^ b) x w from fun w ↦ by
      simpa using congrFun (congrFun ht x) w]
    rw [sum_univ_eq_sum_range_distSphereFinset hconn x a _ fun w hlt ↦ by
      rw [SimpleGraph.adjMatrix_pow_apply_eq_zero_of_lt_edist (by
        rw [← (hconn x w).coe_dist_eq_edist]; exact Nat.cast_lt.mpr hlt), zero_mul]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans ha
    have hself := (hPDR' i i 0 hik hik (Nat.zero_le k)).choose_spec x x SimpleGraph.edist_self
    simp only [Finset.inter_self] at hself
    rw [Finset.sum_congr rfl (g := fun _ ↦ c a i * c b i) fun w hw ↦ by
        rw [SimpleGraph.mem_distSphereFinset] at hw; simp only [c, ha, hb, hik, and_self,
          ↓reduceDIte, (adjMatrix_pow_entry_const_of_isPartiallyDistanceRegular hPDR a ha i
            hik).choose_spec x w hw, (adjMatrix_pow_entry_const_of_isPartiallyDistanceRegular
            hPDR b hb i hik).choose_spec x w hw],
      Finset.sum_const, nsmul_eq_mul, mul_comm]; simp [hik, hself]
  rw [hdiag u, hdiag v]

omit [Fintype V] [DecidableEq V] in
private lemma distMatrix_eq_zero_of_diam_lt {G : SimpleGraph V} {ρ i : ℕ}
    (hediam : G.ediam = (ρ : ℕ∞)) (hi : ρ < i) : G.distMatrix i = 0 := by
  ext u v; exact SimpleGraph.distMatrix_apply_of_edist_ne fun h ↦
    absurd (Nat.cast_le.mp (h ▸ (hediam ▸ SimpleGraph.edist_le_ediam))) (by omega)

omit [DecidableEq V] in
private lemma distMatrix_one_mul_eq {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hDR : IsDistanceRegular G k ρ arr) (j : ℕ) :
    G.distMatrix 1 * G.distMatrix j =
      (if j = 0 then 0 else (arr.bVal (j - 1) : ℝ) • G.distMatrix (j - 1)) +
        (arr.aVal k j : ℝ) • G.distMatrix j + (arr.cVal (j + 1) : ℝ) • G.distMatrix (j + 1) := by
  ext u v; rw [SimpleGraph.distMatrix_one_mul_apply]
  obtain ⟨l, hl⟩ : ∃ l : ℕ, G.dist v u = l := ⟨_, rfl⟩
  have hed : G.edist u v = (l : ℕ∞) := by
    rw [edist_comm, ← (hDR.connected v u).coe_dist_eq_edist, hl]
  have hcast : ∀ t : ℕ, G.distMatrix t u v = if t = l then (1 : ℝ) else 0 := fun t ↦ by
    split_ifs with ht <;> [exact ht ▸ SimpleGraph.distMatrix_apply_of_edist_eq hed;
      exact SimpleGraph.distMatrix_apply_of_edist_ne fun h ↦
        ht (Nat.cast_injective (hed ▸ h)).symm]
  simp only [Matrix.add_apply, apply_ite (fun M : Matrix V V ℝ ↦ M u v), Matrix.zero_apply,
    Matrix.smul_apply, smul_eq_mul, hcast]
  by_cases h1 : j = l + 1
  · subst h1; simp [hDR.bVal_spec (u := v) (v := u) hl, show l + 1 + 1 ≠ l by omega]
  · by_cases h2 : j = l
    · subst h2; rw [hDR.aVal_spec (u := v) (v := u) hl]
      by_cases hj0 : j = 0 <;> [simp [hj0]; simp [hj0, show j - 1 ≠ j by omega]]
    · by_cases h3 : j + 1 = l
      · have hcv := hDR.cVal_spec (by omega : 0 < l) (u := v) (v := u) hl
        rw [show l - 1 = j by omega] at hcv; rw [hcv, ← h3]; simp [show j - 1 ≠ j + 1 by omega]
      · rw [show G.neighborSphereCount v u j = 0 from by
          rw [SimpleGraph.neighborSphereCount_eq_card_neighborSphereFinset, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]; intro w hw
          rw [hDR.connected.mem_neighborSphereFinset_iff] at hw
          have := hw.1.diff_dist_adj (u := v); rw [hw.2, hl] at this
          rcases this with _ | _ | _ <;> omega]
        rcases eq_or_ne j 0 with rfl | hj0 <;>
          [simp [h2, h3]; simp [hj0, h2, h3, show j - 1 ≠ l by omega]]

omit [DecidableEq V] in
private lemma distMatrix_mul_mem_span {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hDR : IsDistanceRegular G k ρ arr) :
    ∀ i j : ℕ, G.distMatrix i * G.distMatrix j ∈
      Submodule.span ℝ (Set.range fun t : Fin (ρ + 1) ↦ G.distMatrix t.val) := by
  classical
  let S := Submodule.span ℝ (Set.range fun t : Fin (ρ + 1) ↦ G.distMatrix t.val)
  have hmem (m : ℕ) : G.distMatrix m ∈ S := if hm : m ≤ ρ then
    Submodule.subset_span ⟨⟨m, Nat.lt_succ_of_le hm⟩, rfl⟩ else by
      rw [distMatrix_eq_zero_of_diam_lt hDR.ediam_eq (by omega)]; exact S.zero_mem
  have hmul1 (M : Matrix V V ℝ) (hM : M ∈ S) : G.distMatrix 1 * M ∈ S := by
    induction hM using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨t, rfl⟩ := hx; rw [distMatrix_one_mul_eq hDR t.val]
      refine S.add_mem (S.add_mem ?_ (S.smul_mem _ (hmem _))) (S.smul_mem _ (hmem _))
      split_ifs; exacts [S.zero_mem, S.smul_mem _ (hmem _)]
    | zero => simp [S.zero_mem]
    | add _ _ _ _ hx hy => rw [Matrix.mul_add]; exact S.add_mem hx hy
    | smul a _ _ hx => rw [Matrix.mul_smul]; exact S.smul_mem a hx
  intro i j; induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i
    · rw [SimpleGraph.distMatrix_zero, one_mul]; exact hmem j
    · exact hmul1 _ (hmem j)
    · by_cases hi : i + 2 ≤ ρ
      · have hc : (arr.cVal (i + 2) : ℝ) ≠ 0 := by
          obtain ⟨u, v, huv⟩ := hDR.connected.exists_dist_eq_of_le_diam (l := i + 2)
            (hDR.diam_eq.symm ▸ hi)
          obtain ⟨p, hp⟩ := hDR.connected.exists_walk_length_eq_dist u v
          have hadj := p.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))
          have hw_d : G.dist u p.penultimate = i + 1 := by
            have := SimpleGraph.dist_le p.dropLast; have := p.length_dropLast
            have := hadj.diff_dist_adj (u := u); omega
          have hspec := hDR.cVal_spec (u := u) (v := v) (l := i + 2) (Nat.succ_pos _) huv
          rw [show i + 2 - 1 = i + 1 by omega] at hspec
          refine (Nat.cast_pos.mpr ?_).ne'
          rw [← hspec, SimpleGraph.neighborSphereCount_def]
          exact (Set.ncard_pos (Set.toFinite _)).mpr
            ⟨p.penultimate, hadj.symm, hDR.connected.mem_distSphere_iff.mpr hw_d⟩
        have hrec := congrArg (· * G.distMatrix j) (distMatrix_one_mul_eq hDR (i + 1))
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc] at hrec
        have hrhs : (arr.cVal (i + 2) : ℝ) • (G.distMatrix (i + 2) * G.distMatrix j) ∈ S := by
          rw [show (arr.cVal (i + 2) : ℝ) • (G.distMatrix (i + 2) * G.distMatrix j) =
            G.distMatrix 1 * (G.distMatrix (i + 1) * G.distMatrix j) -
            (arr.bVal i : ℝ) • (G.distMatrix i * G.distMatrix j) -
            (arr.aVal k (i + 1) : ℝ) • (G.distMatrix (i + 1) * G.distMatrix j) by
              rw [show i + 1 + 1 = i + 2 from rfl] at hrec; rw [hrec]; abel]
          exact S.sub_mem (S.sub_mem (hmul1 _ (ih (i + 1) (by omega)))
            (S.smul_mem _ (ih i (by omega)))) (S.smul_mem _ (ih (i + 1) (by omega)))
        simpa [hc] using S.smul_mem (arr.cVal (i + 2) : ℝ)⁻¹ hrhs
      · rw [distMatrix_eq_zero_of_diam_lt hDR.ediam_eq (by omega), Matrix.zero_mul]
        exact S.zero_mem

omit [DecidableEq V] in
/-- Every distance-regular graph is `m`-partially distance-regular for every `m : ℕ`. -/
theorem IsDistanceRegular.isPartiallyDistanceRegular {G : SimpleGraph V} {k ρ : ℕ}
    {arr : SimpleGraph.IntersectionArray ρ} (hDR : G.IsDistanceRegular k ρ arr) (m : ℕ) :
    IsPartiallyDistanceRegular G m := by
  classical
  rw [isPartiallyDistanceRegular_iff]
  refine ⟨hDR.connected.nonempty, hDR.connected, fun i j l _ _ _ ↦ ?_⟩
  have hconst : ∀ M ∈ Submodule.span ℝ (Set.range fun t : Fin (ρ + 1) ↦ G.distMatrix t.val),
      ∀ u v u' v' : V, G.edist u v = G.edist u' v' → M u v = M u' v' := fun M hM ↦ by
    induction hM using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨t, rfl⟩ := hx; exact fun _ _ _ _ h ↦ by simp [SimpleGraph.distMatrix_apply, h]
    | zero => exact fun _ _ _ _ _ ↦ rfl
    | add _ _ _ _ hx hy => exact fun u v u' v' h ↦ by simp [hx u v u' v' h, hy u v u' v' h]
    | smul _ _ _ hx => exact fun u v u' v' h ↦ by simp [hx u v u' v' h]
  have heval (u v : V) : (G.distMatrix i * G.distMatrix j) u v =
      ((G.distSphereFinset u i ∩ G.distSphereFinset v j).card : ℝ) := by
    rw [SimpleGraph.distMatrix_mul_apply]; congr 2; ext w
    simp [SimpleGraph.mem_distSphereFinset, edist_comm]
  rcases em (∃ u₀ v₀ : V, G.edist u₀ v₀ = (l : ℕ∞)) with ⟨u₀, v₀, huv₀⟩ | hex
  · exact ⟨_, fun u v huv ↦ Nat.cast_injective ((heval u v).symm.trans ((hconst _
      (distMatrix_mul_mem_span hDR i j) u v u₀ v₀ (huv.trans huv₀.symm)).trans (heval u₀ v₀)))⟩
  · exact ⟨0, fun u v huv ↦ absurd ⟨u, v, huv⟩ hex⟩

end PartialWalkRegularityCriteria

/-! ### 3. Divided Differences, Dual SDP, and Minor Polynomials -/

section MinorPolynomialTheory
open Polynomial (X C aeval eval natDegree eval_X eval_C eval_add eval_sub eval_mul
  eval_finsetSum aeval_X natDegree_smul_le)
open Lagrange (dividedDiff interpolate)
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma degree_lt_nat_succ {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    p.degree < ((k + 1 : ℕ) : WithBot ℕ) :=
  Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))

private lemma dividedDiff_eq_coeff_of_natDegree_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : m < numDistinctEigenvalues G) (Q : ℝ[X])
    (hQ : Q.natDegree ≤ m) (g : ℝ → ℝ) (hg : ∀ j : Fin (m + 1), Q.eval (distinctEigenvalues G
      (Fin.castLE (Nat.succ_le_of_lt hm) j)) = g (distinctEigenvalues G (Fin.castLE
        (Nat.succ_le_of_lt hm) j))) :
    dividedDiff (distinctEigenvalues G ∘ Fin.castLE (Nat.succ_le_of_lt hm)) g = Q.coeff m := by
  have hi := (distinctEigenvalues_injective G).comp (Fin.castLE_injective (Nat.succ_le_of_lt hm))
  rw [Lagrange.dividedDiff_eq_coeff_interpolate hi g, Nat.succ_sub_one]
  exact congrArg (·.coeff m) (Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) (f := Q) _
    hi.injOn (by simpa using degree_lt_nat_succ hQ) fun j _ ↦ hg j).symm

private lemma natDegree_le_of_dividedDiff_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.natDegree < numDistinctEigenvalues G)
    (g : ℝ → ℝ) (hg : ∀ i, p.eval (distinctEigenvalues G i) = g (distinctEigenvalues G i))
    (hdiv : ∀ m : ℕ, k + 1 ≤ m → (hm : m < numDistinctEigenvalues G) →
      dividedDiff (distinctEigenvalues G ∘ Fin.castLE (Nat.succ_le_of_lt hm)) g = 0) :
    p.natDegree ≤ k := by
  by_contra hlt; have hk1 : k + 1 ≤ p.natDegree := by omega
  have hc := hdiv p.natDegree hk1 hp
  rw [dividedDiff_eq_coeff_of_natDegree_le G hp p le_rfl _ fun _ ↦ hg _] at hc
  exact (Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hk1) hc

private lemma eq_interpolate_distinct [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k < numDistinctEigenvalues G) {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (x : Fin (numDistinctEigenvalues G) → ℝ)
    (hpx : ∀ i : Fin (numDistinctEigenvalues G), p.eval (distinctEigenvalues G i) = x i) :
    p = interpolate Finset.univ (distinctEigenvalues G) x :=
  Lagrange.eq_interpolate_of_eval_eq (f := p) _ (distinctEigenvalues_injective G).injOn
    (by simpa [Nat.sub_add_cancel (one_le_numDistinctEigenvalues G)] using
      degree_lt_nat_succ (Nat.le_sub_one_of_lt (lt_of_le_of_lt hp hk))) fun i _ ↦ hpx i

/-- Characterization of minor-polynomial feasibility for a polynomial `p` of degree strictly
less than `d + 1` in terms of vanishing divided differences. -/
theorem isMinorPolyFeasible_iff_natDegree_lt_and_dividedDiff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k < numDistinctEigenvalues G) (p : ℝ[X]) :
    IsMinorPolyFeasible G k p ↔
      p.natDegree < numDistinctEigenvalues G ∧
        p.eval (distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩) = 1 ∧
        (∀ i : Fin (numDistinctEigenvalues G), 0 ≤ p.eval (distinctEigenvalues G i)) ∧
        ∀ m : ℕ, k + 1 ≤ m → (hm : m < numDistinctEigenvalues G) →
          Lagrange.dividedDiff
            (distinctEigenvalues G ∘ Fin.castLE (Nat.succ_le_of_lt hm)) (fun θ ↦ p.eval θ) =
            0 := by
  refine ⟨fun hp ↦ ⟨lt_of_le_of_lt hp.natDegree_le hk, hp.eval_zero, hp.eval_nonneg,
    fun m hm hmlt ↦ ?_⟩, fun ⟨hdeg, h0, hnn, hdiv⟩ ↦ (isMinorPolyFeasible_def G k p).mpr
      ⟨natDegree_le_of_dividedDiff_eq_zero G hdeg _ (fun _ ↦ rfl) hdiv, h0, hnn⟩⟩
  rw [dividedDiff_eq_coeff_of_natDegree_le G hmlt p (hp.natDegree_le.trans (by omega)) _
    fun _ ↦ rfl]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp.natDegree_le hm)

/-- Exact equivalence between linear-program divided-difference constraints on `(x_0, ..., x_d)`
and `IsMinorPolyFeasible G k p`. -/
theorem isMinorPolyFeasible_iff_dividedDiff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (x : Fin (numDistinctEigenvalues G) → ℝ) :
    (∃ p : ℝ[X], IsMinorPolyFeasible G k p ∧
        ∀ i : Fin (numDistinctEigenvalues G), p.eval (distinctEigenvalues G i) = x i) ↔
      x ⟨0, one_le_numDistinctEigenvalues G⟩ = 1 ∧
        (∀ i : Fin (numDistinctEigenvalues G), 0 < i.val → 0 ≤ x i) ∧
        ∀ m : ℕ, k + 1 ≤ m → (hm : m < numDistinctEigenvalues G) →
          Lagrange.dividedDiff (distinctEigenvalues G ∘ Fin.castLE (Nat.succ_le_of_lt hm))
            (Function.extend (distinctEigenvalues G) x 0) = 0 := by
  have hinj := distinctEigenvalues_injective G; constructor
  · rintro ⟨p, hp, hpe⟩; refine ⟨(hpe _).symm.trans hp.eval_zero, fun i _ ↦ (hpe i) ▸
      hp.eval_nonneg i, fun m hm hmlt ↦ ?_⟩
    rw [dividedDiff_eq_coeff_of_natDegree_le G hmlt p (hp.natDegree_le.trans (by omega)) _
      fun j ↦ by rw [hinj.extend_apply, hpe]]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp.natDegree_le hm)
  · rintro ⟨hx0, hxnn, hdiv⟩; let L := interpolate Finset.univ (distinctEigenvalues G) x
    have hLe i : L.eval (distinctEigenvalues G i) = x i :=
      Lagrange.eval_interpolate_at_node _ hinj.injOn (Finset.mem_univ i)
    have hLd : L.natDegree < numDistinctEigenvalues G := by
      have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ) x hinj.injOn
      by_cases h0 : L = 0
      · rw [h0, Polynomial.natDegree_zero]; exact one_le_numDistinctEigenvalues G
      · rw [Polynomial.degree_eq_natDegree h0] at hlt; simpa using WithBot.coe_lt_coe.mp hlt
    refine ⟨L, (isMinorPolyFeasible_def G k L).mpr ⟨?_, by rw [hLe, hx0], fun i ↦ ?_⟩, hLe⟩
    · by_cases hk : k < numDistinctEigenvalues G
      · exact natDegree_le_of_dividedDiff_eq_zero G hLd _
          (fun _ ↦ by rw [hLe, hinj.extend_apply]) hdiv
      · exact hLd.le.trans (not_lt.mp hk)
    · rcases Nat.eq_zero_or_pos i.val with hi | hip
      · rw [hLe, show i = ⟨0, one_le_numDistinctEigenvalues G⟩ from Fin.ext hi, hx0]
        exact zero_le_one
      · exact (hLe i).symm ▸ hxnn i hip

/-- Bijection between `IsMinorPolyFeasible G k p` and divided-difference feasible vectors
for `k < numDistinctEigenvalues G`. -/
@[nolint defsWithUnderscore]
noncomputable def isMinorPolyFeasibleEquivDividedDiff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k < numDistinctEigenvalues G) :
    { p : ℝ[X] // IsMinorPolyFeasible G k p } ≃
      { x : Fin (numDistinctEigenvalues G) → ℝ //
        x ⟨0, one_le_numDistinctEigenvalues G⟩ = 1 ∧
        (∀ i : Fin (numDistinctEigenvalues G), 0 < i.val → 0 ≤ x i) ∧
        ∀ m : ℕ, k + 1 ≤ m → (hm : m < numDistinctEigenvalues G) →
          Lagrange.dividedDiff (distinctEigenvalues G ∘ Fin.castLE (Nat.succ_le_of_lt hm))
            (Function.extend (distinctEigenvalues G) x 0) = 0 } where
  toFun p := ⟨fun i ↦ p.1.eval (distinctEigenvalues G i),
    (isMinorPolyFeasible_iff_dividedDiff G k _).mp ⟨p.1, p.2, fun _ ↦ rfl⟩⟩
  invFun x := ⟨interpolate Finset.univ (distinctEigenvalues G) x.1, by
    rcases (isMinorPolyFeasible_iff_dividedDiff G k x.1).mpr x.2 with ⟨p, hp, hpe⟩
    rwa [← eq_interpolate_distinct G hk hp.natDegree_le x.1 hpe]⟩
  left_inv p := Subtype.ext (eq_interpolate_distinct G hk p.2.natDegree_le _ fun _ ↦ rfl).symm
  right_inv x := Subtype.ext (funext fun i ↦ Lagrange.eval_interpolate_at_node _
    (distinctEigenvalues_injective G).injOn (Finset.mem_univ i))

/-- In a connected `δ`-regular graph, the principal eigenvalue `δ` has multiplicity `1`. -/
theorem IsRegularOfDegree.eigenvalueMultiplicity_zero_eq_one [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ) :
    G.eigenvalueMultiplicity (δ : ℝ) = 1 := by
  rw [← distinctEigenvalues_zero_eq_degree hreg, distinctEigenvalues_zero_eq_max,
    ← G.adjSpectralRadius_eq_adjEigenvalues_zero]
  exact hconn.eigenvalueMultiplicity_adjSpectralRadius

/-- In a connected `δ`-regular graph, the principal spectral projection equals `(1 / n) • J`. -/
theorem spectralProj_zero_eq_inv_card_smul_allOnes [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ) :
    G.spectralProj (δ : ℝ) = ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have hcnt : ((G.adjMatrix ℝ).charpoly).roots.count (δ : ℝ) = 1 :=
    G.spectrumMultiset_def ▸ G.count_spectrumMultiset_eq_eigenvalueMultiplicity (δ : ℝ) ▸
      IsRegularOfDegree.eigenvalueMultiplicity_zero_eq_one hconn hreg
  ext u v; rw [G.spectralProj_apply_of_count_roots_eq_one hcnt
    (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary V))) (adjMatrix_mulVec_ones hreg) u v,
    show (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) by simp [dotProduct]]; simp

/-- Dual-SDP matrix positive semidefiniteness `n • f(A) - J ⪰ 0` for any `k`-minor feasible
polynomial `f` on a `δ`-regular graph. -/
theorem posSemidef_card_smul_aeval_sub_allOnes [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ k : ℕ} (hreg : G.IsRegularOfDegree δ) {f : ℝ[X]}
    (hf : IsMinorPolyFeasible G k f) :
    ((Fintype.card V : ℝ) • Polynomial.aeval (G.adjMatrix ℝ) f -
      Matrix.of fun _ _ : V ↦ (1 : ℝ)).PosSemidef := by
  let n : ℝ := Fintype.card V; let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (show (n • aeval (G.adjMatrix ℝ) f -
      J).IsSymm from by rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
        isSymm_aeval_adjMatrix]; rfl).isHermitian fun x ↦ ?_
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos; have hne : n ≠ 0 := hn.ne'
  let y := x - ((x ⬝ᵥ (1 : V → ℝ)) / n) • (1 : V → ℝ)
  obtain ⟨_, _, hqx⟩ := dotProduct_aeval_ortho_decomp hreg f (x := x) rfl
  have hJx : x ⬝ᵥ (J *ᵥ x) = (x ⬝ᵥ 1) ^ 2 := by rw [show J *ᵥ x = (x ⬝ᵥ 1) • (1 : V → ℝ) from
    funext fun u ↦ by simp [J, Matrix.mulVec, dotProduct], dotProduct_smul, smul_eq_mul, sq]
  rw [show star x ⬝ᵥ ((n • aeval (G.adjMatrix ℝ) f - J) *ᵥ x) = n * (y ⬝ᵥ (aeval (G.adjMatrix ℝ)
      f *ᵥ y)) from by simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hJx, hqx,
        (distinctEigenvalues_zero_eq_degree hreg) ▸ hf.eval_zero, one_mul]; field_simp; ring,
    dotProduct_aeval_eq_sum_spectralProj G f y]
  refine mul_nonneg hn.le (Finset.sum_nonneg fun θ hθ ↦ ?_)
  obtain ⟨i, rfl⟩ := mem_distinctEigenvalueFinset_iff_exists.mp (mem_distinctEigenvalueFinset_iff
    |>.mpr ((G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity _).mp
      (G.spectrumMultiset_def ▸ Multiset.mem_toFinset.mp hθ)))
  exact mul_nonneg (hf.eval_nonneg i) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Dual-SDP Lovász theta upper bound `ϑ(G^k) ≤ tr(f(A))` for regular `k`-PWR graphs. -/
theorem lovaszTheta_graphPower_le_minorPolyTrace_of_dual [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ k : ℕ} (hreg : G.IsRegularOfDegree δ)
    (hpwr : G.IsPartiallyWalkRegular k) {f : ℝ[X]} (hf : IsMinorPolyFeasible G k f) :
    (G.graphPower k).lovaszTheta ≤ minorPolyTrace G f := by
  refine SimpleGraph.lovaszTheta_le_of_dual_certificate (M := (Fintype.card V : ℝ) • aeval
      (G.adjMatrix ℝ) f) (t := minorPolyTrace G f) (fun u ↦ ?_) (fun u v huv hnon ↦ ?_)
    (posSemidef_card_smul_aeval_sub_allOnes hreg hf)
  · simp only [Matrix.smul_apply, smul_eq_mul]; rw [hpwr.aeval_apply_diag_eq_sum_eval_div
      hf.natDegree_le u, ← G.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues f,
      ← minorPolyTrace_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · rw [SimpleGraph.graphPower_adj, not_and, not_le] at hnon; simp only [Matrix.smul_apply,
      smul_eq_mul, SimpleGraph.aeval_adjMatrix_apply_eq_zero_of_lt_edist hf.natDegree_le
        (hnon huv), mul_zero]

/-- **Minor-polynomial Shannon capacity bound** (Fiol): for any regular `k`-partially walk-regular
graph `G` and `k`-minor feasible polynomial `f`, `Θ(G^k) ≤ tr(f(A))`. -/
theorem shannonCapacity_graphPower_le_minorPolyTrace [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ k : ℕ} (hreg : G.IsRegularOfDegree δ)
    (hpwr : G.IsPartiallyWalkRegular k) {f : ℝ[X]} (hf : IsMinorPolyFeasible G k f) :
    (G.graphPower k).shannonCapacity ≤ minorPolyTrace G f :=
  (SimpleGraph.shannonCapacity_le_lovaszTheta (G.graphPower k)).trans
    (lovaszTheta_graphPower_le_minorPolyTrace_of_dual hreg hpwr hf)

/-- Base case `k = 0`: `Θ(G^0) = |V| = tr(1)`. -/
theorem shannonCapacity_graphPower_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.graphPower 0).shannonCapacity = (Fintype.card V : ℝ) ∧
      (Fintype.card V : ℝ) = minorPolyTrace G 1 := by
  rw [SimpleGraph.graphPower_zero, SimpleGraph.shannonCapacity_bot, minorPolyTrace_one]
  exact ⟨rfl, rfl⟩

private lemma exists_induced_path_three_of_ne_top {W : Type*} {G : SimpleGraph W}
    (hconn : G.Connected) (hntop : G ≠ ⊤) :
    ∃ u v w : W, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  obtain ⟨u₀, v₀, huv₀, hnuv₀⟩ : ∃ u v : W, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra h; push Not at h; exact hntop (by ext u v; exact ⟨fun a ↦ a.ne, h u v⟩)
  suffices ∀ {n : ℕ} {a b : W} (q : G.Walk a b), q.length = n → a ≠ b → ¬ G.Adj a b →
      ∃ u v w : W, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w from
    this (hconn u₀ v₀).some rfl huv₀ hnuv₀
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  rintro a b (_ | ⟨h1, _ | ⟨h2, s⟩⟩) hlen hab hnab
  · exact absurd rfl hab
  · exact absurd h1 hnab
  · rename_i v c; by_cases hac : a = c
    · subst hac; exact ih s.length (by simp [← hlen]) s rfl hab hnab
    · by_cases hadj : G.Adj a c <;> [exact ih (s.length + 1) (by simp [← hlen])
        (.cons hadj s) rfl hab hnab; exact ⟨a, v, c, h1.ne, h2.ne, hac, h1, h2, hadj⟩]

/-- Induced `P_3` Cauchy interlacing bounds on adjacency eigenvalues: for any connected `G ≠ ⊤`,
`|V| ≥ 3`, `0 ≤ λ_2`, and `λ_n ≤ -√2 < -1`. -/
theorem noncomplete_connected_adjEigenvalues_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hntop : G ≠ ⊤) :
    ∃ hcard : 3 ≤ Fintype.card V,
      0 ≤ G.adjEigenvalues ⟨1, by omega⟩ ∧
      G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ ≤ -Real.sqrt 2 := by
  obtain ⟨a, b, d, hab, hbd, had, h1, h2, hnad⟩ :=
    exists_induced_path_three_of_ne_top hconn hntop
  have hc3 : 3 ≤ Fintype.card V := (by rw [Finset.card_insert_of_notMem (by simp [hab, had]),
    Finset.card_pair hbd] : ({a, b, d} : Finset V).card = 3) ▸ Finset.card_le_univ _
  have : Nonempty V := hconn.nonempty
  obtain ⟨α, hα_pos, _, hα_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  let y : V → ℝ := α d • Pi.single a 1 - α a • Pi.single d 1
  have hda : ¬ G.Adj d a := (hnad ·.symm)
  have hy_pos : 0 < y ⬝ᵥ y := lt_of_lt_of_le (by
      rw [show y a = α d by simp [y, had.symm]]; exact mul_self_pos.mpr (hα_pos d).ne')
    (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ a))
  have hE0y : G.spectralProj G.adjSpectralRadius *ᵥ y = 0 := spectralProj_mulVec_zero_of_dot G
    hconn.eigenvalueMultiplicity_adjSpectralRadius (fun h0 ↦ (hα_pos a).ne' (congrFun h0 a))
    hα_eig (by simp [y, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_comm])
  have hAy0 : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 0 := by simp [y, Matrix.mulVec_sub,
    Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hnad, hda]
  refine ⟨hc3, ?_, ?_⟩
  · have hle := le_dotProduct_aeval_of_spectralProj G (-X) y (-G.adjEigenvalues ⟨1, by omega⟩)
      (Or.inl (G.adjSpectralRadius_eq_adjEigenvalues_zero ▸ hE0y)) fun j hj ↦ by
        simp only [Polynomial.eval_neg, eval_X, neg_le_neg_iff]
        exact G.adjEigenvalues_antitone (Fin.le_def.mpr hj)
    simp only [map_neg, aeval_X, Matrix.neg_mulVec, dotProduct_neg, hAy0, neg_zero] at hle
    exact nonneg_of_mul_nonneg_left (by linarith) hy_pos
  · let z : V → ℝ := Pi.single a 1 - Real.sqrt 2 • Pi.single b 1 + Pi.single d 1
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hz_n : z ⬝ᵥ z = 4 := by simp [z, dotProduct_add, dotProduct_sub, dotProduct_smul, hab,
      hab.symm, hbd, hbd.symm, had, had.symm]; linarith
    have hz_q : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = -4 * Real.sqrt 2 := by
      simp [z, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h1.symm,
        h2, h2.symm, hnad, hda]; ring
    have hge := le_dotProduct_aeval_of_spectralProj G X z (G.adjEigenvalues ⟨Fintype.card V - 1,
        by omega⟩) (Or.inr (by rw [eval_X]; exact G.adjEigenvalues_antitone (Nat.zero_le _)))
      fun j _ ↦ by rw [eval_X]; exact G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt j.isLt)
    simp only [aeval_X, hz_n, hz_q] at hge; linarith

private lemma numDistinctEigenvalues_top_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (htop : G = ⊤) : numDistinctEigenvalues G ≤ 2 := by
  subst htop; rw [numDistinctEigenvalues_def]
  refine (Finset.card_le_card (t := {(Fintype.card V : ℝ) - 1, -1}) fun θ hθ ↦ ?_).trans
    Finset.card_le_two
  rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, ← SimpleGraph.spectrumMultiset_def,
    SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector] at hθ
  obtain ⟨v, hv_ne, hv_mem⟩ := hθ
  have hM : (⊤ : SimpleGraph V).adjMatrix ℝ = Matrix.of (fun _ _ : V ↦ (1 : ℝ)) - 1 := by
    ext a b; by_cases hab : a = b <;> simp [SimpleGraph.adjMatrix_apply, hab]
  have hrow : ∀ x : V, (∑ y : V, v y) - v x = θ * v x := fun x ↦ by
    have hx := congrFun (((⊤ : SimpleGraph V).mem_eigenspace_iff θ v).mp hv_mem) x
    rw [hM, Matrix.sub_mulVec, Matrix.one_mulVec] at hx; simpa [Matrix.mulVec, dotProduct] using hx
  simp only [Finset.mem_insert, Finset.mem_singleton]; by_cases hsum : ∑ y : V, v y = 0
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne; exact Or.inr (mul_right_cancel₀ hx (by
      linarith [hrow x]))
  · have htot := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hrow x; simp only
      [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      at htot; exact Or.inl (mul_right_cancel₀ hsum (by linarith))

/-- Distinct-eigenvalue bounds for a connected graph with at least `3` distinct eigenvalues:
`0 ≤ θ_1` and `θ_d ≤ -√2 < -1`. -/
theorem noncomplete_connected_eigenvalues_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hd : 3 ≤ numDistinctEigenvalues G) :
    0 ≤ distinctEigenvalues G ⟨1, by omega⟩ ∧
      distinctEigenvalues G ⟨numDistinctEigenvalues G - 1, by omega⟩ ≤ -Real.sqrt 2 ∧
      distinctEigenvalues G ⟨numDistinctEigenvalues G - 1, by omega⟩ < -1 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨hcard, hlam1, hlamN⟩ := noncomplete_connected_adjEigenvalues_bounds hconn
    fun h ↦ by have := numDistinctEigenvalues_top_le_two G h; omega
  have h1c : 1 < Fintype.card V := by omega
  obtain ⟨j, hj⟩ := exists_distinctEigenvalues_eq_adjEigenvalues G ⟨1, h1c⟩
  have hj_pos : 1 ≤ j.val := by
    by_contra hlt
    have hj0 : j = ⟨0, one_le_numDistinctEigenvalues G⟩ := Fin.ext (by dsimp; omega)
    rw [hj0, distinctEigenvalues_zero_eq_max, ← G.adjSpectralRadius_eq_adjEigenvalues_zero] at hj
    have h2 : 1 < (Finset.univ.filter fun i ↦ G.adjEigenvalues i = G.adjSpectralRadius).card :=
      Finset.one_lt_card.mpr ⟨⟨0, Fintype.card_pos⟩,
        by simp [G.adjSpectralRadius_eq_adjEigenvalues_zero], ⟨1, h1c⟩, by simp [hj],
        fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)⟩
    rw [← G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues,
      hconn.eigenvalueMultiplicity_adjSpectralRadius] at h2; omega
  have hθd : distinctEigenvalues G ⟨numDistinctEigenvalues G - 1, by omega⟩ ≤ -Real.sqrt 2 := by
    simpa [distinctEigenvalues_last_eq_min] using hlamN
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact ⟨hlam1.trans (hj ▸ (distinctEigenvalues_strictAnti G).antitone (show (⟨1, by omega⟩ :
    Fin (numDistinctEigenvalues G)) ≤ j from hj_pos)), hθd, by linarith⟩

private lemma minorPolyTrace_le_of_strictAnti (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {v : Fin (k + 1) → ℝ} (hv : StrictAnti v) {f p : ℝ[X]} (hf_deg : f.natDegree ≤ k)
    (hf0 : f.eval (v 0) = 1) (hf_s : ∀ j : Fin k, f.eval (v j.succ) = 0)
    (hp_deg : p.natDegree ≤ k) (hp0 : p.eval (v 0) = 1)
    (hp_nn : ∀ j : Fin k, 0 ≤ p.eval (v j.succ)) (htr : ∀ j : Fin k, 0 ≤ (-1 : ℝ) ^ (j.val + 1) *
      minorPolyTrace G (∏ m ∈ Finset.univ.erase j.succ, (X - C (v m)))) :
    minorPolyTrace G f ≤ minorPolyTrace G p := by
  let q := f + ∑ j : Fin k, C (p.eval (v j.succ)) * Lagrange.basis Finset.univ v j.succ
  have hqd : q.degree < ((k + 1 : ℕ) : WithBot ℕ) := (Polynomial.degree_add_le _ _).trans_lt <|
    max_lt (degree_lt_nat_succ hf_deg) <| (Polynomial.degree_sum_le _ _).trans_lt <|
      (Finset.sup_lt_iff (by simp)).mpr fun j _ ↦ degree_lt_nat_succ <|
        (Polynomial.natDegree_C_mul_le _ _).trans <| by
          simp [Lagrange.natDegree_basis hv.injective.injOn (Finset.mem_univ _)]
  have hpq : p = q := Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hv.injective.injOn
    (by simpa using degree_lt_nat_succ hp_deg) (by simpa using hqd) fun i _ ↦ by
      simp only [q, eval_add, eval_finsetSum, eval_mul, eval_C]
      refine Fin.cases (by simp [hp0, hf0, Lagrange.eval_basis_of_ne]) (fun l ↦ ?_) i
      rw [hf_s l, zero_add, Finset.sum_eq_single l (fun j _ hjl ↦ by simp
        [Lagrange.eval_basis_of_ne ((Fin.succ_injective _).ne hjl) (Finset.mem_univ _)])
        (fun h ↦ absurd (Finset.mem_univ l) h),
        Lagrange.eval_basis_self hv.injective.injOn (Finset.mem_univ _), mul_one]
  rw [hpq]; simp only [q, minorPolyTrace_def, map_add, map_sum, Matrix.trace_add,
    Matrix.trace_sum, le_add_iff_nonneg_right]; refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [← minorPolyTrace_def, minorPolyTrace_C_mul]; refine mul_nonneg (hp_nn j) ?_
  let S := Finset.univ.erase j.succ
  have hpr : 0 < (-1 : ℝ) ^ (j.val + 1) * ∏ m ∈ S, (v j.succ - v m) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· < j.succ), ← mul_assoc]
    refine mul_pos ?_ (Finset.prod_pos fun m hm ↦ sub_pos.mpr (hv (lt_of_le_of_ne (not_lt.mp
      (Finset.mem_filter.mp hm).2) (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1.symm)))
    rw [← show (S.filter (· < j.succ)).card = j.val + 1 by rw [show S.filter (· < j.succ) =
      Finset.Iio j.succ from Finset.ext fun _ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
          Finset.mem_Iio, and_iff_right_iff_imp]
        exact fun h ↦ h.ne,
      Fin.card_Iio, Fin.val_succ], ← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
    exact Finset.prod_pos fun m hm ↦ by linarith [hv (Finset.mem_filter.mp hm).2]
  have hi := inv_pos.mpr hpr; rw [mul_inv, ← inv_pow, inv_neg, inv_one] at hi
  rw [show Lagrange.basis Finset.univ v j.succ = C ((∏ m ∈ S, (v j.succ - v m))⁻¹) *
      ∏ m ∈ S, (X - C (v m)) from by simp [S, Lagrange.basis, Lagrange.basisDivisor,
        Finset.prod_mul_distrib, ← Finset.prod_inv_distrib], minorPolyTrace_C_mul]
  simpa [mul_mul_mul_comm, ← mul_pow] using mul_nonneg hi.le (htr j)

private lemma sum_mult_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (numDistinctEigenvalues G), (G.eigenvalueMultiplicity (distinctEigenvalues G i) : ℝ)
      = (Fintype.card V : ℝ) := by exact_mod_cast sum_eigenvalueMultiplicity_eq_card G

private lemma minorPolyTrace_X_sub_C (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    minorPolyTrace G (X - C a) = -(Fintype.card V : ℝ) * a := by
  simp [minorPolyTrace_eq_sum, mul_sub, Finset.sum_sub_distrib,
    sum_eigenvalueMultiplicity_mul_eq_zero, ← Finset.sum_mul, sum_mult_real]

private lemma minorPolyTrace_quad {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hreg : G.IsRegularOfDegree δ) (a b : ℝ) :
    minorPolyTrace G ((X - C a) * (X - C b)) = (Fintype.card V : ℝ) * ((δ : ℝ) + a * b) := by
  have hex (m t : ℝ) : m * ((t - a) * (t - b)) = m * t ^ 2 - (a + b) * (m * t) + a * b * m := by
    ring
  rw [minorPolyTrace_eq_sum]; simp only [eval_mul, eval_sub, eval_X, eval_C, hex, sum_mult_real,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_eigenvalueMultiplicity_mul_sq_eq hreg, sum_eigenvalueMultiplicity_mul_eq_zero]; ring

private lemma consec_eig_prod_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : Fin (numDistinctEigenvalues G)} (hab : a.val + 1 = b.val)
    (j : Fin (numDistinctEigenvalues G)) : 0 ≤ (distinctEigenvalues G j - distinctEigenvalues G a)
      * (distinctEigenvalues G j - distinctEigenvalues G b) := by
  have hA := (distinctEigenvalues_strictAnti G).antitone
  rcases le_or_gt j a with hj | hj
  · exact mul_nonneg (sub_nonneg.mpr (hA hj))
      (sub_nonneg.mpr (hA (hj.trans (Fin.le_def.mpr (by omega)))))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hA (Fin.le_def.mpr (by omega))))
      (sub_nonpos.mpr (hA (Fin.le_def.mpr (by change a.val < j.val at hj; omega))))

/-- The constant polynomial `1` is the `0`-minor polynomial of `G` with trace `|V|`. -/
theorem isMinorPolynomial_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMinorPolynomial G 0 1 ∧ minorPolyTrace G 1 = (Fintype.card V : ℝ) := by
  refine ⟨(isMinorPolynomial_def _ _ _).mpr ⟨(isMinorPolyFeasible_def G 0 1).mpr
    ⟨by simp, by simp, fun _ ↦ by simp⟩, fun p hp ↦ ?_⟩, minorPolyTrace_one G⟩
  have hC := Polynomial.eq_C_of_natDegree_le_zero hp.natDegree_le
  have he := hp.eval_zero; rw [hC, eval_C] at he; rw [hC, he, map_one]

/-- `minorPolyOne δ θ_d` is a `1`-minor polynomial of any nonempty `δ`-regular graph with `1 ≤ δ`,
with trace `hoffmanRatioBound n δ θ_d`. -/
theorem isMinorPolynomial_one [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hreg : G.IsRegularOfDegree δ) (hδ : 1 ≤ δ) :
    let θd := distinctEigenvalues G
      ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
    IsMinorPolynomial G 1 (minorPolyOne (δ : ℝ) θd) ∧
      minorPolyTrace G (minorPolyOne (δ : ℝ) θd) = hoffmanRatioBound (Fintype.card V) δ θd := by
  intro θd; have : Nontrivial V := nonempty_of_regular_pos hreg hδ
  have hθd : θd < 0 := by simpa [θd, distinctEigenvalues_last_eq_min,
    SimpleGraph.adjEigenvalues_def] using G.eigenvalues₀_last_adjMatrix_lt_zero hreg hδ
  have hden : 0 < (δ : ℝ) - θd := by linarith [show (0 : ℝ) < δ from Nat.cast_pos.mpr hδ]
  have hθ₀ := distinctEigenvalues_zero_eq_degree hreg
  refine ⟨(isMinorPolynomial_def _ _ _).mpr ⟨(isMinorPolyFeasible_def G 1 _).mpr
    ⟨natDegree_minorPolyOne_le _ _, by simp [hθ₀, hden.ne'], fun j ↦ (eval_minorPolyOne _ _ _)
      |>.symm ▸ div_nonneg (sub_nonneg.mpr ((distinctEigenvalues_strictAnti G).antitone
        (Nat.le_sub_one_of_lt j.isLt))) hden.le⟩, fun p hp ↦ ?_⟩, by rw [minorPolyOne_def,
    minorPolyTrace_C_mul, minorPolyTrace_X_sub_C, hoffmanRatioBound_def]; ring⟩
  let v : Fin 2 → ℝ := ![(δ : ℝ), θd]
  have hv : StrictAnti v :=
    Fin.strictAnti_iff_succ_lt.mpr fun a ↦ by fin_cases a; simp [v]; linarith
  refine minorPolyTrace_le_of_strictAnti G hv (natDegree_minorPolyOne_le _ _)
    (by dsimp [v]; rw [eval_minorPolyOne, div_self hden.ne']) (fun j ↦ by fin_cases j; simp [v])
    hp.natDegree_le (by simpa [v, hθ₀] using hp.eval_zero)
    (fun j ↦ by fin_cases j; exact hp.eval_nonneg _) fun j ↦ by
      fin_cases j; dsimp; rw [show Finset.univ.erase (1 : Fin 2) = {0} from by decide,
        Finset.prod_singleton, minorPolyTrace_X_sub_C]
      dsimp [v]; simp only [pow_one, neg_mul, mul_neg, one_mul, neg_neg]; positivity

private lemma two_le_of_smallest_le_neg_one {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ) (hd : 3 ≤ numDistinctEigenvalues G)
    {i : Fin (numDistinctEigenvalues G)} (hi : distinctEigenvalues G i ≤ -1) : 2 ≤ i.val := by
  have : Nonempty V := hconn.nonempty; by_contra hlt
  rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, distinctEigenvalues_zero_eq_degree hreg] at hi
    linarith [Nat.cast_nonneg (α := ℝ) δ]
  · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1] at hi
    linarith [(noncomplete_connected_eigenvalues_bounds hconn hd).1]

/-- Existence of the optimal `2`-minor polynomial index `i` (smallest index with `θ_i ≤ -1`). -/
theorem exists_smallest_index_le_neg_one {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ) (hd : 3 ≤ numDistinctEigenvalues G) :
    ∃ i : Fin (numDistinctEigenvalues G), 2 ≤ i.val ∧ distinctEigenvalues G i ≤ -1 ∧
      ∀ j : Fin (numDistinctEigenvalues G), distinctEigenvalues G j ≤ -1 → i ≤ j := by
  let S := Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦ distinctEigenvalues G j ≤ -1
  have hl : ⟨numDistinctEigenvalues G - 1, by omega⟩ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (noncomplete_connected_eigenvalues_bounds hconn hd).2.2.le⟩
  have hm := (Finset.mem_filter.mp (S.min'_mem ⟨_, hl⟩)).2
  exact ⟨S.min' ⟨_, hl⟩, two_le_of_smallest_le_neg_one hconn hreg hd hm, hm,
    fun j hj ↦ Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

/-- `minorPolyTwo δ θ_{i-1} θ_i` is a `2`-minor polynomial of any connected `δ`-regular graph
with at least `3` distinct eigenvalues when `i` is the smallest index with `θ_i ≤ -1`. -/
theorem isMinorPolynomial_two {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ) (hd : 3 ≤ numDistinctEigenvalues G)
    (i : Fin (numDistinctEigenvalues G)) (hi : distinctEigenvalues G i ≤ -1)
    (hmin : ∀ j : Fin (numDistinctEigenvalues G), distinctEigenvalues G j ≤ -1 → i ≤ j) :
    let iPrev : Fin (numDistinctEigenvalues G) := ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩
    let θi := distinctEigenvalues G i
    let θp := distinctEigenvalues G iPrev
    2 ≤ i.val ∧ IsMinorPolynomial G 2 (minorPolyTwo (δ : ℝ) θp θi) ∧
      minorPolyTrace G (minorPolyTwo (δ : ℝ) θp θi) =
        ratioBoundTwo (Fintype.card V) δ θi θp := by
  intro iPrev θi θp; have : Nonempty V := hconn.nonempty
  have hi2 := two_le_of_smallest_le_neg_one hconn hreg hd hi
  have hiP : iPrev < i := by change i.val - 1 < i.val; omega
  have hθ₀ := distinctEigenvalues_zero_eq_degree hreg
  have hθp_gt : -1 < θp := not_le.mp fun h ↦ (not_le_of_gt hiP) (hmin iPrev h)
  have hθi_lt : θi < θp := distinctEigenvalues_strictAnti G hiP
  have hθp_lt : θp < (δ : ℝ) :=
    hθ₀ ▸ distinctEigenvalues_strictAnti G (by change 0 < i.val - 1; omega)
  have hden : 0 < ((δ : ℝ) - θp) * ((δ : ℝ) - θi) := mul_pos (by linarith) (by linarith)
  refine ⟨hi2, (isMinorPolynomial_def _ _ _).mpr ⟨(isMinorPolyFeasible_def G 2 _).mpr
    ⟨natDegree_minorPolyTwo_le _ _ _, by simp [hθ₀, hden.ne'], fun j ↦ (eval_minorPolyTwo _ _ _
      _).symm ▸ div_nonneg (consec_eig_prod_nonneg G (by dsimp [iPrev]; omega) j) hden.le⟩,
    fun p hp ↦ ?_⟩, by rw [minorPolyTwo_def, minorPolyTrace_C_mul, minorPolyTrace_quad hreg,
    ratioBoundTwo_def]; ring⟩
  let v : Fin 3 → ℝ := ![(δ : ℝ), θp, θi]
  have hv : StrictAnti v := Fin.strictAnti_iff_succ_lt.mpr fun a ↦ by
    fin_cases a <;> simp [v, hθp_lt, hθi_lt]
  refine minorPolyTrace_le_of_strictAnti G hv (natDegree_minorPolyTwo_le _ _ _)
    (by dsimp [v]; rw [eval_minorPolyTwo, div_self hden.ne'])
    (fun j ↦ by fin_cases j <;> simp [v]) hp.natDegree_le (by simpa [v, hθ₀] using hp.eval_zero)
    (fun j ↦ by fin_cases j <;> exact hp.eval_nonneg _) fun j ↦ ?_
  have hnd : (0 : ℝ) ≤ (Fintype.card V : ℝ) * δ := by positivity
  fin_cases j <;> dsimp <;>
    [rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide];
      rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide]] <;>
  · dsimp [v]; rw [Finset.prod_pair (by decide), minorPolyTrace_quad hreg]; norm_num; nlinarith

/-- Kavi–Newman threshold `T^* = -(δ^2 + δ * θ_d - 2 * n_t) / (δ * (θ_d + 1))` for the `3`-minor
polynomial of a regular graph with common triangle count `n_t`. -/
@[nolint defsWithUnderscore]
noncomputable def kaviNewmanThreshold [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ n_t : ℕ) : ℝ :=
  let θd := distinctEigenvalues G
    ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩;
  -((δ : ℝ) ^ 2 + (δ : ℝ) * θd - 2 * (n_t : ℝ)) / ((δ : ℝ) * (θd + 1))

/-- Definitional expansion of `kaviNewmanThreshold`. -/
theorem kaviNewmanThreshold_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ n_t : ℕ) :
    kaviNewmanThreshold G δ n_t =
      let θd := distinctEigenvalues G
        ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩;
      -((δ : ℝ) ^ 2 + (δ : ℝ) * θd - 2 * (n_t : ℝ)) / ((δ : ℝ) * (θd + 1)) := by rfl

private lemma kaviNewman_cubic_trace {G : SimpleGraph V} [DecidableRel G.Adj] {δ n_t : ℕ}
    (hreg : G.IsRegularOfDegree δ) (htri : ∀ v : V, (G.trianglesAt v).card = n_t) (a b c : ℝ) :
    minorPolyTrace G ((X - C a) * (X - C b) * (X - C c)) =
      (Fintype.card V : ℝ) * (2 * (n_t : ℝ) - (δ : ℝ) * (a + b + c) - a * b * c) := by
  have hex (m t : ℝ) : m * ((t - a) * (t - b) * (t - c)) = m * t ^ 3 -
      (a + b + c) * (m * t ^ 2) + (a * b + a * c + b * c) * (m * t) - a * b * c * m := by ring
  rw [minorPolyTrace_eq_sum]; simp only [eval_mul, eval_sub, eval_X, eval_C, hex, sum_mult_real,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_eigenvalueMultiplicity_mul_cube_eq htri, sum_eigenvalueMultiplicity_mul_sq_eq hreg,
    sum_eigenvalueMultiplicity_mul_eq_zero]; ring

private lemma kaviNewman_cubic_eq [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ n_t : ℕ} (hreg : G.IsRegularOfDegree δ) (htri : ∀ v : V, (G.trianglesAt v).card = n_t)
    (hδ_ne : (δ : ℝ) ≠ 0) (hθd_ne : distinctEigenvalues G ⟨numDistinctEigenvalues G - 1,
      Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩ + 1 ≠ 0) (a : ℝ) :
    let θd := distinctEigenvalues G
      ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
    minorPolyTrace G ((X - C (δ : ℝ)) * (X - C a) * (X - C θd)) =
      (Fintype.card V : ℝ) * (-(δ : ℝ) * (θd + 1)) * (a - kaviNewmanThreshold G δ n_t) := by
  intro θd; rw [kaviNewman_cubic_trace hreg htri, kaviNewmanThreshold_def]
  have hne : (δ : ℝ) * (θd + 1) ≠ 0 := mul_ne_zero hδ_ne hθd_ne; field_simp; ring

private lemma cubic_trace_sign [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hreg : G.IsRegularOfDegree δ) (s a : ℝ) (hmid : ∀ j : Fin (numDistinctEigenvalues G),
      0 < j.val → j.val + 1 < numDistinctEigenvalues G → s * (distinctEigenvalues G j - a) ≤ 0)
    (w : Fin (numDistinctEigenvalues G)) (hw0 : 0 < w.val)
    (hwd : w.val + 1 < numDistinctEigenvalues G) (hwa : s * (distinctEigenvalues G w - a) < 0) :
    0 < s * minorPolyTrace G ((X - C (δ : ℝ)) * (X - C a) * (X - C (distinctEigenvalues G
      ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩))) := by
  let θd := distinctEigenvalues G
    ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
  have hθ₀ := distinctEigenvalues_zero_eq_degree hreg; have hA := distinctEigenvalues_strictAnti G
  rw [minorPolyTrace_eq_sum, Finset.mul_sum]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨w, Finset.mem_univ _, ?_⟩ <;> (
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [mul_left_comm s, show ∀ x : ℝ, s * ((x - δ) * (x - a) * (x - θd)) =
      (x - δ) * (x - θd) * (s * (x - a)) from fun _ ↦ by ring])
  · refine mul_nonneg (Nat.cast_nonneg _) ?_; rcases Nat.eq_zero_or_pos j.val with hj0 | hj0
    · rw [show j = ⟨0, one_le_numDistinctEigenvalues G⟩ from Fin.ext hj0, hθ₀]; simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt j.isLt) with hjd | hjd
      · rw [show j = ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G)
          one_pos⟩ from Fin.ext (by dsimp; omega)]; simp [θd]
      · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (hθ₀ ▸ hA.antitone (Nat.zero_le _))) (sub_nonneg.mpr (hA.antitone
          (Nat.le_sub_one_of_lt j.isLt)))) (hmid j hj0 hjd)
  · exact mul_pos (Nat.cast_pos.mpr (eigenvalueMultiplicity_distinctEigenvalues_pos G _))
      (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr (hθ₀ ▸ hA hw0)) (sub_pos.mpr
        (hA (Fin.mk_lt_mk.mpr (by omega) : w < ⟨numDistinctEigenvalues G - 1, _⟩)))) hwa)

private lemma kaviNewman_between {G : SimpleGraph V} [DecidableRel G.Adj] {δ n_t : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ)
    (htri : ∀ v : V, (G.trianglesAt v).card = n_t) (hd : 4 ≤ numDistinctEigenvalues G) :
    have : Nonempty V := hconn.nonempty
    let θd := distinctEigenvalues G
      ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
    let T := kaviNewmanThreshold G δ n_t
    0 < (δ : ℝ) ∧ θd < -1 ∧ distinctEigenvalues G ⟨numDistinctEigenvalues G - 2, by omega⟩ < T ∧
      T < distinctEigenvalues G ⟨1, by omega⟩ := by
  have : Nonempty V := hconn.nonempty; let n := numDistinctEigenvalues G
  let θd := distinctEigenvalues G ⟨n - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩
  have hθd_lt : θd < -1 := (noncomplete_connected_eigenvalues_bounds hconn (by omega)).2.2
  have hθ₀ := distinctEigenvalues_zero_eq_degree hreg; have hA := distinctEigenvalues_strictAnti G
  have hδ_pos : (0 : ℝ) < δ := by
    linarith [hθ₀, (noncomplete_connected_eigenvalues_bounds hconn (by omega)).1,
      hA (show (⟨0, by omega⟩ : Fin _) < ⟨1, by omega⟩ from Nat.zero_lt_one)]
  have hQ1 := cubic_trace_sign hreg 1 (distinctEigenvalues G ⟨1, by omega⟩)
    (fun j hj _ ↦ by simpa using hA.antitone hj) ⟨2, by omega⟩ Nat.zero_lt_two (by dsimp; omega)
    (by simpa using hA (show (⟨1, by omega⟩ : Fin _) < ⟨2, by omega⟩ from Nat.one_lt_two))
  have hQp := cubic_trace_sign hreg (-1) (distinctEigenvalues G ⟨n - 2, by omega⟩)
    (fun j _ _ ↦ by linarith [hA.antitone (show j ≤ ⟨n - 2, by omega⟩ from
      Nat.le_sub_of_add_le (by omega))]) ⟨1, by omega⟩ Nat.zero_lt_one (by dsimp; omega)
    (by linarith [hA (show (⟨1, by omega⟩ : Fin _) < ⟨n - 2, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))])
  rw [one_mul] at hQ1; rw [kaviNewman_cubic_eq hreg htri hδ_pos.ne' (by linarith)] at hQ1 hQp
  have hden : 0 < (Fintype.card V : ℝ) * (-(δ : ℝ) * (θd + 1)) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by nlinarith)
  exact ⟨hδ_pos, hθd_lt, by nlinarith, by nlinarith⟩

/-- Index bounds `1 ≤ s.val` and `s.val + 2 ≤ d - 1` for the largest index `s` with
`kaviNewmanThreshold G δ n_t ≤ θ_s`. -/
theorem kaviNewman_index_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {δ n_t : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ)
    (htri : ∀ v : V, (G.trianglesAt v).card = n_t) (hd : 4 ≤ numDistinctEigenvalues G)
    {s : Fin (numDistinctEigenvalues G)}
    (hs : have : Nonempty V := hconn.nonempty
      kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G s)
    (hmax : have : Nonempty V := hconn.nonempty
      ∀ j : Fin (numDistinctEigenvalues G),
        kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G j → j ≤ s) :
    1 ≤ s.val ∧ s.val + 2 ≤ numDistinctEigenvalues G - 1 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨_, _, _, h1⟩ := kaviNewman_between hconn hreg htri hd
  have hs1 : (⟨1, by omega⟩ : Fin (numDistinctEigenvalues G)) ≤ s := hmax ⟨1, by omega⟩ h1.le
  have hs2 : s < ⟨numDistinctEigenvalues G - 2, by omega⟩ := not_le.mp fun hle ↦ by
    linarith [((distinctEigenvalues_strictAnti G).antitone hle).trans' hs]
  change 1 ≤ s.val at hs1; change s.val < numDistinctEigenvalues G - 2 at hs2; omega

/-- Existence of the Kavi–Newman index `s` for the `3`-minor polynomial. -/
theorem exists_kaviNewman_index {G : SimpleGraph V} [DecidableRel G.Adj] {δ n_t : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ)
    (htri : ∀ v : V, (G.trianglesAt v).card = n_t) (hd : 4 ≤ numDistinctEigenvalues G) :
    have : Nonempty V := hconn.nonempty
    ∃ s : Fin (numDistinctEigenvalues G),
      1 ≤ s.val ∧ s.val + 2 ≤ numDistinctEigenvalues G - 1 ∧
        kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G s ∧
        ∀ j : Fin (numDistinctEigenvalues G),
          kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G j → j ≤ s := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨_, _, _, h1⟩ := kaviNewman_between hconn hreg htri hd
  let S := Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦
    kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G j
  have hm1 : (⟨1, by omega⟩ : Fin _) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.le⟩
  let s := S.max' ⟨_, hm1⟩; have hs := (Finset.mem_filter.mp (S.max'_mem ⟨_, hm1⟩)).2
  have hmax : ∀ j, kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G j → j ≤ s :=
    fun j hj ↦ Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  obtain ⟨hs1, hs2⟩ := kaviNewman_index_bounds hconn hreg htri hd hs hmax
  exact ⟨s, hs1, hs2, hs, hmax⟩

/-- `minorPolyThree δ θ_s θ_{s+1} θ_d` is a `3`-minor polynomial (Kavi–Newman) with trace
`ratioBoundThree n n_t δ θ_s θ_{s+1} θ_d`. -/
theorem isMinorPolynomial_three {G : SimpleGraph V} [DecidableRel G.Adj] {δ n_t : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ)
    (htri : ∀ v : V, (G.trianglesAt v).card = n_t) (hd : 4 ≤ numDistinctEigenvalues G)
    (s : Fin (numDistinctEigenvalues G))
    (hs : have : Nonempty V := hconn.nonempty
      kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G s)
    (hmax : have : Nonempty V := hconn.nonempty
      ∀ j : Fin (numDistinctEigenvalues G),
        kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G j → j ≤ s) :
    let θd := distinctEigenvalues G ⟨numDistinctEigenvalues G - 1, by omega⟩
    let θs := distinctEigenvalues G s
    1 ≤ s.val ∧ ∃ hs2 : s.val + 2 ≤ numDistinctEigenvalues G - 1,
      let θs1 := distinctEigenvalues G ⟨s.val + 1, by omega⟩
      IsMinorPolynomial G 3 (minorPolyThree (δ : ℝ) θs θs1 θd) ∧
        minorPolyTrace G (minorPolyThree (δ : ℝ) θs θs1 θd) =
          ratioBoundThree (Fintype.card V) n_t δ θs θs1 θd := by
  intro θd θs; have : Nonempty V := hconn.nonempty
  obtain ⟨hs1, hs2⟩ := kaviNewman_index_bounds hconn hreg htri hd hs hmax
  obtain ⟨hδ_pos, hθd_lt, _, _⟩ := kaviNewman_between hconn hreg htri hd
  refine ⟨hs1, hs2, ?_, by rw [minorPolyThree_def, minorPolyTrace_C_mul,
    kaviNewman_cubic_trace hreg htri, ratioBoundThree_def]; ring⟩
  let s1 : Fin (numDistinctEigenvalues G) := ⟨s.val + 1, by omega⟩
  let θs1 := distinctEigenvalues G s1; have hθ₀ := distinctEigenvalues_zero_eq_degree hreg
  have hA := distinctEigenvalues_strictAnti G
  have hθs_lt : θs < (δ : ℝ) := hθ₀ ▸ hA (show (⟨0, by omega⟩ : Fin _) < s from hs1)
  have hθs1_lt : θs1 < θs := hA (show s < s1 from Nat.lt_succ_self s.val)
  have hθd_lt_s1 : θd < θs1 :=
    hA (Fin.mk_lt_mk.mpr (by omega) : s1 < ⟨numDistinctEigenvalues G - 1, by omega⟩)
  have hden : 0 < ((δ : ℝ) - θs) * ((δ : ℝ) - θs1) * ((δ : ℝ) - θd) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  refine (isMinorPolynomial_def _ _ _).mpr ⟨(isMinorPolyFeasible_def G 3 _).mpr
    ⟨natDegree_minorPolyThree_le _ _ _ _, by rw [hθ₀, eval_minorPolyThree, div_self hden.ne'],
      fun j ↦ (eval_minorPolyThree _ _ _ _ _).symm ▸ div_nonneg (mul_nonneg
        (consec_eig_prod_nonneg G (a := s) (b := s1) rfl j)
        (sub_nonneg.mpr (hA.antitone (Nat.le_sub_one_of_lt j.isLt)))) hden.le⟩, fun p hp ↦ ?_⟩
  let v : Fin 4 → ℝ := ![(δ : ℝ), θs, θs1, θd]
  have hv : StrictAnti v := Fin.strictAnti_iff_succ_lt.mpr fun a ↦ by
    fin_cases a <;> simp [v, hθs_lt, hθs1_lt, hθd_lt_s1]
  have hden_n : 0 < (Fintype.card V : ℝ) * (-(δ : ℝ) * (θd + 1)) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by nlinarith)
  have hθs1_T : θs1 < kaviNewmanThreshold G δ n_t :=
    not_le.mp fun hle ↦ (not_le_of_gt (Nat.lt_succ_self s.val)) (hmax s1 hle)
  have hceq := kaviNewman_cubic_eq hreg htri hδ_pos.ne' (by linarith : θd + 1 ≠ 0)
  refine minorPolyTrace_le_of_strictAnti G hv (natDegree_minorPolyThree_le _ _ _ _)
    (by dsimp [v]; rw [eval_minorPolyThree, div_self hden.ne'])
    (fun j ↦ by fin_cases j <;> simp [v, θs1, s1]) hp.natDegree_le
    (by simpa [v, hθ₀] using hp.eval_zero) (fun j ↦ by fin_cases j <;> exact hp.eval_nonneg _)
    fun j ↦ ?_
  fin_cases j <;> dsimp
  · rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} from by decide, Finset.prod_insert
      (by decide), Finset.prod_pair (by decide), ← mul_assoc]; dsimp [v]; rw [hceq θs1]; nlinarith
  · rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} from by decide, Finset.prod_insert
      (by decide), Finset.prod_pair (by decide), ← mul_assoc]; dsimp [v]; rw [hceq θs]; nlinarith
  · rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} from by decide, Finset.prod_insert
      (by decide), Finset.prod_pair (by decide), minorPolyTrace_eq_sum]
    simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num, neg_one_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun k _ ↦ neg_nonneg.mpr ?_; simp only [eval_mul, eval_sub, eval_X,
      eval_C]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (hθ₀ ▸ sub_nonpos.mpr (hA.antitone (Nat.zero_le k.val)))
        (consec_eig_prod_nonneg G (a := s) (b := s1) rfl k))

/-- The normalized Hoffman polynomial `(n⁻¹) • hoffmanPoly G` is a `d`-minor polynomial of any
connected graph `G` with trace `1`. -/
theorem isMinorPolynomial_hoffman {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    IsMinorPolynomial G (numDistinctEigenvalues G - 1)
      (((Fintype.card V : ℝ)⁻¹) • hoffmanPoly G) ∧
      minorPolyTrace G (((Fintype.card V : ℝ)⁻¹) • hoffmanPoly G) = 1 := by
  have : Nonempty V := hconn.nonempty; let f : ℝ[X] := (Fintype.card V : ℝ)⁻¹ • hoffmanPoly G
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm0 : G.eigenvalueMultiplicity (distinctEigenvalues G ⟨0, one_le_numDistinctEigenvalues G⟩)
      = 1 := by
    rw [distinctEigenvalues_zero_eq_max, ← G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact hconn.eigenvalueMultiplicity_adjSpectralRadius
  have htr : minorPolyTrace G f = 1 := by
    rw [minorPolyTrace_eq_sum, Finset.sum_eq_single ⟨0, one_le_numDistinctEigenvalues G⟩
      (fun i _ hi ↦ by simp [f, eval_hoffmanPoly_of_pos G (Nat.pos_of_ne_zero fun h0 ↦
        hi (Fin.ext h0))]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hm0, f, hn_ne]
  refine ⟨(isMinorPolynomial_def _ _ _).mpr ⟨(isMinorPolyFeasible_def G _ f).mpr
    ⟨(natDegree_smul_le _ _).trans (natDegree_hoffmanPoly_le G), by simp [f, hn_ne], fun i ↦ by
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · rw [show i = ⟨0, one_le_numDistinctEigenvalues G⟩ from Fin.ext hi0]; simp [f, hn_ne]
      · simp [f, eval_hoffmanPoly_of_pos G hipos]⟩, fun p hp ↦ ?_⟩, htr⟩
  rw [htr, minorPolyTrace_eq_sum]
  simpa [hm0, hp.eval_zero] using Finset.single_le_sum (f := fun i ↦
    (G.eigenvalueMultiplicity (distinctEigenvalues G i) : ℝ) * p.eval (distinctEigenvalues G i))
    (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hp.eval_nonneg i))
    (Finset.mem_univ ⟨0, one_le_numDistinctEigenvalues G⟩)

/-- Hoffman-type bound `Θ(G) ≤ H_1 = n * (-θ_d) / (δ - θ_d)` via `1`-minor polynomial. -/
theorem coro_Sha_Hoff_one [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hreg : G.IsRegularOfDegree δ) (hδ : 1 ≤ δ) :
    G.shannonCapacity ≤ hoffmanRatioBound (Fintype.card V) δ (distinctEigenvalues G
      ⟨numDistinctEigenvalues G - 1, Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩) := by
  obtain ⟨hmp, htr⟩ := isMinorPolynomial_one hreg hδ
  simpa [G.graphPower_one, htr] using shannonCapacity_graphPower_le_minorPolyTrace hreg
    G.isPartiallyWalkRegular_one ((isMinorPolynomial_def _ _ _).mp hmp).1

/-- Sharp second-power bound `Θ(G^2) ≤ H_2 = n * (δ + θ_i θ_{i-1}) / ((δ - θ_i)(δ - θ_{i-1}))`
repaired with `3 ≤ numDistinctEigenvalues G`. -/
theorem coro_Sha_Hoff_two {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ) (hd : 3 ≤ numDistinctEigenvalues G)
    (i : Fin (numDistinctEigenvalues G)) (hi : distinctEigenvalues G i ≤ -1)
    (hmin : ∀ j : Fin (numDistinctEigenvalues G), distinctEigenvalues G j ≤ -1 → i ≤ j) :
    (G.graphPower 2).shannonCapacity ≤ ratioBoundTwo (Fintype.card V) δ
      (distinctEigenvalues G i) (distinctEigenvalues G ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨_, hmp, htr⟩ := isMinorPolynomial_two hconn hreg hd i hi hmin
  exact htr ▸ shannonCapacity_graphPower_le_minorPolyTrace hreg
    (SimpleGraph.IsRegularOfDegree.isPartiallyWalkRegular_two hreg)
    ((isMinorPolynomial_def _ _ _).mp hmp).1

/-- Sharp third-power bound `Θ(G^3) ≤ H_3` repaired with `4 ≤ numDistinctEigenvalues G` and the
`2 * n_t` triangle count term. -/
theorem coro_Sha_Hoff_three {G : SimpleGraph V} [DecidableRel G.Adj] {δ n_t : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ)
    (htri : ∀ v : V, (G.trianglesAt v).card = n_t) (hd : 4 ≤ numDistinctEigenvalues G)
    (s : Fin (numDistinctEigenvalues G))
    (hs : have : Nonempty V := hconn.nonempty
      kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G s)
    (hmax : have : Nonempty V := hconn.nonempty
      ∀ j : Fin (numDistinctEigenvalues G),
        kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G j → j ≤ s) :
    (G.graphPower 3).shannonCapacity ≤
      ratioBoundThree (Fintype.card V) n_t δ (distinctEigenvalues G s)
        (distinctEigenvalues G ⟨s.val + 1,
          by have := kaviNewman_index_bounds hconn hreg htri hd hs hmax; omega⟩)
        (distinctEigenvalues G ⟨numDistinctEigenvalues G - 1, by omega⟩) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨_, _, hmp, htr⟩ := isMinorPolynomial_three hconn hreg htri hd s hs hmax
  refine htr ▸ shannonCapacity_graphPower_le_minorPolyTrace hreg (fun l hl u v ↦ ?_)
    ((isMinorPolynomial_def _ _ _).mp hmp).1
  rcases (by omega : l ≤ 2 ∨ l = 3) with h2 | rfl
  · exact hreg.isPartiallyWalkRegular_two l h2 u v
  · rw [G.adjMatrix_cube_apply_self (R := ℝ) u, G.adjMatrix_cube_apply_self (R := ℝ) v,
      htri u, htri v]

/-- Equality `Θ(G) = H_1` whenever `α(G) = H_1`. -/
theorem coro_Shannon_eq_Hoffman_one [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hreg : G.IsRegularOfDegree δ) (hδ : 1 ≤ δ)
    (heq : (G.distIndepNum 1 : ℝ) =
      hoffmanRatioBound (Fintype.card V) δ
        (distinctEigenvalues G ⟨numDistinctEigenvalues G - 1,
          Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩)) :
    G.shannonCapacity =
      hoffmanRatioBound (Fintype.card V) δ
        (distinctEigenvalues G ⟨numDistinctEigenvalues G - 1,
          Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩) := by
  rw [SimpleGraph.distIndepNum_one] at heq
  exact le_antisymm (coro_Sha_Hoff_one hreg hδ) (heq ▸ SimpleGraph.indepNum_le_shannonCapacity G)

/-- Equality `Θ(G^2) = H_2` whenever `α_2(G) = H_2` under sharp second-power hypotheses. -/
theorem coro_Shannon_eq_Hoffman_two {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ) (hd : 3 ≤ numDistinctEigenvalues G)
    (i : Fin (numDistinctEigenvalues G)) (hi : distinctEigenvalues G i ≤ -1)
    (hmin : ∀ j : Fin (numDistinctEigenvalues G), distinctEigenvalues G j ≤ -1 → i ≤ j)
    (heq : (G.distIndepNum 2 : ℝ) =
      ratioBoundTwo (Fintype.card V) δ (distinctEigenvalues G i)
        (distinctEigenvalues G ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩)) :
    (G.graphPower 2).shannonCapacity =
      ratioBoundTwo (Fintype.card V) δ (distinctEigenvalues G i)
        (distinctEigenvalues G ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩) := by
  rw [SimpleGraph.distIndepNum_def] at heq; exact le_antisymm
    (coro_Sha_Hoff_two hconn hreg hd i hi hmin)
    (heq ▸ SimpleGraph.indepNum_le_shannonCapacity (G.graphPower 2))

/-- Equality `Θ(G^3) = H_3` whenever `α_3(G) = H_3` under sharp third-power hypotheses. -/
theorem coro_Shannon_eq_Hoffman_three {G : SimpleGraph V} [DecidableRel G.Adj] {δ n_t : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree δ)
    (htri : ∀ v : V, (G.trianglesAt v).card = n_t) (hd : 4 ≤ numDistinctEigenvalues G)
    (s : Fin (numDistinctEigenvalues G))
    (hs : have : Nonempty V := hconn.nonempty
      kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G s)
    (hmax : have : Nonempty V := hconn.nonempty
      ∀ j : Fin (numDistinctEigenvalues G),
        kaviNewmanThreshold G δ n_t ≤ distinctEigenvalues G j → j ≤ s)
    (heq : (G.distIndepNum 3 : ℝ) =
      ratioBoundThree (Fintype.card V) n_t δ (distinctEigenvalues G s)
        (distinctEigenvalues G ⟨s.val + 1,
          by have := kaviNewman_index_bounds hconn hreg htri hd hs hmax; omega⟩)
        (distinctEigenvalues G ⟨numDistinctEigenvalues G - 1, by omega⟩)) :
    (G.graphPower 3).shannonCapacity =
      ratioBoundThree (Fintype.card V) n_t δ (distinctEigenvalues G s)
        (distinctEigenvalues G ⟨s.val + 1,
          by have := kaviNewman_index_bounds hconn hreg htri hd hs hmax; omega⟩)
        (distinctEigenvalues G ⟨numDistinctEigenvalues G - 1, by omega⟩) := by
  rw [SimpleGraph.distIndepNum_def] at heq; exact le_antisymm
    (coro_Sha_Hoff_three hconn hreg htri hd s hs hmax)
    (heq ▸ SimpleGraph.indepNum_le_shannonCapacity (G.graphPower 3))

end MinorPolynomialTheory

/-! ### 4. Antipodal Distance-Regular Graph Powers -/

section AntipodalDRG
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma antipodal_graphPower_adj_iff [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hd : 2 ≤ G.diam) {u v : V} : (G.graphPower (G.diam - 1)).Adj u v ↔ ¬ G.antipodalRel u v := by
  rw [SimpleGraph.graphPower_adj, hconn.antipodalRel_iff, not_or, ← (hconn u v).coe_dist_eq_edist,
    Nat.cast_le]; have := hconn.dist_le_diam_of_finite u v
  exact ⟨fun h ↦ ⟨h.1, by omega⟩, fun h ↦ ⟨h.1, by omega⟩⟩

/-- For an `r`-antipodal distance-regular graph `G` of diameter `d = ρ` (`2 ≤ d` by
`IsAntipodal.two_le_diam`), `G^{d - 1}` is strongly regular with parameters
`(n, n - r; n - 2r, n - r)`. -/
theorem antipodal_distanceRegular_graphPower_isSRGWith {G : SimpleGraph V}
    {k ρ r : ℕ} {arr : SimpleGraph.IntersectionArray ρ}
    (hDR : G.IsDistanceRegular k ρ arr) (hAnt : G.IsAntipodal)
    (hfib : ∀ u : V, (G.antipodalFiberFinset u).card = r)
    [DecidableRel (G.graphPower (G.diam - 1)).Adj] :
    (G.graphPower (G.diam - 1)).IsSRGWith (Fintype.card V) (Fintype.card V - r)
      (Fintype.card V - 2 * r) (Fintype.card V - r) := by
  classical
  have hc := hDR.connected; have hd : 2 ≤ G.diam := hAnt.two_le_diam
  let H := G.graphPower (G.diam - 1); have heqv := hAnt.equivalence
  refine ⟨rfl, fun u ↦ ?_, fun v w hadj ↦ ?_, fun v w _ hnadj ↦ ?_⟩
  · rw [← H.card_neighborFinset_eq_degree, ← hfib u, ← Finset.card_compl]
    refine congrArg Finset.card (Finset.ext fun w ↦ ?_)
    simp only [H, SimpleGraph.mem_neighborFinset, Finset.mem_compl,
      SimpleGraph.mem_antipodalFiberFinset]
    exact antipodal_graphPower_adj_iff hc hd
  · have hdisj : Disjoint (G.antipodalFiberFinset v) (G.antipodalFiberFinset w) :=
      Finset.disjoint_left.mpr fun u huv huw ↦ (antipodal_graphPower_adj_iff hc hd).mp hadj
        (heqv.trans (SimpleGraph.mem_antipodalFiberFinset.mp huv)
          (heqv.symm (SimpleGraph.mem_antipodalFiberFinset.mp huw)))
    rw [Fintype.card_of_subtype (G.antipodalFiberFinset v ∪ G.antipodalFiberFinset w)ᶜ fun u ↦ by
        simp only [Finset.mem_compl, Finset.mem_union, SimpleGraph.mem_antipodalFiberFinset,
          not_or, SimpleGraph.mem_commonNeighbors, antipodal_graphPower_adj_iff hc hd],
      Finset.card_compl, Finset.card_union_of_disjoint hdisj, hfib v, hfib w, two_mul]
  · have hvw := not_not.mp ((antipodal_graphPower_adj_iff hc hd).not.mp hnadj)
    rw [Fintype.card_of_subtype (G.antipodalFiberFinset v)ᶜ fun u ↦ by
        simp only [Finset.mem_compl, SimpleGraph.mem_antipodalFiberFinset,
          SimpleGraph.mem_commonNeighbors, antipodal_graphPower_adj_iff hc hd]
        exact ⟨fun h ↦ ⟨h, fun hwu ↦ h (heqv.trans hvw hwu)⟩, fun h ↦ h.1⟩,
      Finset.card_compl, hfib v]

/-- For an `r`-antipodal distance-regular graph `G` of diameter `d = ρ`, the Shannon capacity of
`G^{d - 1}` equals `r`. -/
theorem antipodal_distanceRegular_graphPower_shannonCapacity {G : SimpleGraph V}
    {k ρ r : ℕ} {arr : SimpleGraph.IntersectionArray ρ}
    (hDR : G.IsDistanceRegular k ρ arr) (hAnt : G.IsAntipodal)
    (hfib : ∀ u : V, (G.antipodalFiberFinset u).card = r) :
    (G.graphPower (G.diam - 1)).shannonCapacity = (r : ℝ) := by
  classical
  have : Nonempty V := hDR.connected.nonempty; let H := G.graphPower (G.diam - 1)
  have hSRG := antipodal_distanceRegular_graphPower_isSRGWith hDR hAnt hfib
  have hbounds : 2 ≤ r ∧ 2 * r ≤ Fintype.card V := by
    have hc := hAnt.connected; have hd := hAnt.two_le_diam
    obtain ⟨u, v, huv⟩ := hc.exists_dist_eq_of_le_diam (l := G.diam) le_rfl
    obtain ⟨x, y, hxy⟩ := hc.exists_dist_eq_of_le_diam (l := 1) (by omega)
    have hdisj : Disjoint (G.antipodalFiberFinset x) (G.antipodalFiberFinset y) :=
      Finset.disjoint_left.mpr fun z hzx hzy ↦ by rcases hc.antipodalRel_iff.mp (hAnt.equivalence
        |>.trans (SimpleGraph.mem_antipodalFiberFinset.mp hzx) (hAnt.equivalence.symm
          (SimpleGraph.mem_antipodalFiberFinset.mp hzy))) with rfl | _ <;> [simp at hxy; omega]
    have hu := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_univ _)
    have := (hfib u).symm.trans (hc.card_antipodalFiberFinset (by omega) u)
    rw [hfib x, hfib y] at hu; have := Finset.card_pos.mpr ⟨v, hc.mem_distSphereFinset_iff.mpr huv⟩
    omega
  have hμ : 0 < Fintype.card V - r := by omega
  have h3 := hSRG.hasThreeEigenvalues hμ (by omega)
  have hc1 : ((Fintype.card V - 2 * r : ℕ) : ℝ) = Fintype.card V - 2 * (r : ℝ) := by
    rw [Nat.cast_sub hbounds.2]; push_cast; ring
  have hc2 : ((Fintype.card V - r : ℕ) : ℝ) = Fintype.card V - (r : ℝ) := Nat.cast_sub (by omega)
  have hsrg : SimpleGraph.srgEigNeg (Fintype.card V - r) (Fintype.card V - 2 * r)
      (Fintype.card V - r) = -(r : ℝ) := by
    rw [SimpleGraph.srgEigNeg_def, show SimpleGraph.srgDiscriminant (Fintype.card V - r)
      (Fintype.card V - 2 * r) (Fintype.card V - r) = (r : ℝ) ^ 2 by
        rw [SimpleGraph.srgDiscriminant_def, hc1, hc2]; ring,
      Real.sqrt_sq (Nat.cast_nonneg r), hc1, hc2]; ring
  have hmin : H.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ =
      -(r : ℝ) := hsrg ▸ le_antisymm
    (by obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp (H.spectrumMultiset_eq_map_adjEigenvalues ▸
        h3.mem_θ₂); exact hj ▸ H.adjEigenvalues_antitone (Nat.le_sub_one_of_lt j.isLt))
    (by rcases h3.mem_spectrum_imp _ (H.spectrumMultiset_eq_map_adjEigenvalues ▸
        Multiset.mem_map.mpr ⟨_, by simp, rfl⟩) with h | h | h <;>
          linarith [h3.lt_left, h3.lt_right])
  refine le_antisymm ?_ ?_
  · have hle := (SimpleGraph.shannonCapacity_le_lovaszTheta H).trans
      (H.lovaszTheta_le_hoffman_ratio hSRG.regular hμ)
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← H.adjEigenvalues_def, hmin, hc2] at hle; exact hle.trans_eq (by field_simp; ring)
  · obtain ⟨u₀⟩ := ‹Nonempty V›
    have hind : H.IsIndepSet (G.antipodalFiberFinset u₀ : Set V) := fun x hx y hy _ ↦ by
      rw [Finset.mem_coe, SimpleGraph.mem_antipodalFiberFinset] at hx hy
      rw [antipodal_graphPower_adj_iff hDR.connected hAnt.two_le_diam, not_not]
      exact hAnt.equivalence.trans (hAnt.equivalence.symm hx) hy
    exact (show (r : ℝ) ≤ H.indepNum by exact_mod_cast (hfib u₀) ▸ hind.card_le_indepNum).trans
      (SimpleGraph.indepNum_le_shannonCapacity H)

end AntipodalDRG

end Papers.arxiv_2510_16151

