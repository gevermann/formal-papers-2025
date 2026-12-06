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
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.PowerInertia
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Haemers Rank Bounds and Shannon Polynomials

Formalization of Haemers' minimum-rank bound on Shannon capacity, the polynomial rank-type bound
on distance powers, the spectral rank formula for matrix polynomials, feasibility and greedy
optimality of Shannon polynomials, the corrected Shannon-polynomial capacity bound for partially
walk-regular graphs, and strongly regular / elliptic-quadric rank bounds from Abiad–Dalfó–Fiol
(`arXiv:2510.16151v1`).
-/

public section

open scoped Finset Matrix Polynomial Kronecker

namespace Papers.arxiv_2510_16151

/-! ### 1. Haemers Minimum Rank Bound -/

section HaemersBound

/-- Kronecker powers preserve graph fitting onto strong graph powers. -/
theorem fitsGraph_kroneckerPower {V F : Type*} [CommMonoidWithZero F] [NoZeroDivisors F]
    [Nontrivial F] {G : SimpleGraph V} {B : Matrix V V F} (hB : FitsGraph G B) (m : ℕ) :
    FitsGraph (G.strongPow m) (B.kroneckerPower (Fin m)) := by
  rw [fitsGraph_def]
  refine ⟨fun u ↦ ?_, fun u v hne hnadj ↦ ?_⟩
  · rw [Matrix.kroneckerPower_apply, Finset.prod_ne_zero_iff]
    intro i _
    exact hB.diag_ne_zero (u i)
  · rw [SimpleGraph.strongPow_adj, not_and, not_forall] at hnadj
    obtain ⟨i, hi⟩ := hnadj hne
    rw [not_or] at hi
    rw [Matrix.kroneckerPower_apply]
    have h0 : B (u i) (v i) = 0 := hB.apply_eq_zero hi.1 hi.2
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0

/-- Rank multiplicativity for `Matrix.kroneckerPower`:
`rank (B.kroneckerPower (Fin m)) = B.rank ^ m`. -/
theorem rank_kroneckerPower {V F : Type*} [Fintype V] [Field F] (B : Matrix V V F) (m : ℕ) :
    (B.kroneckerPower (Fin m)).rank = B.rank ^ m := by
  induction m with
  | zero =>
    classical
    have h1 : B.kroneckerPower (Fin 0) = (1 : Matrix (Fin 0 → V) (Fin 0 → V) F) := by
      ext u v
      rw [Subsingleton.elim u v, Matrix.kroneckerPower_apply, Finset.univ_eq_empty,
        Finset.prod_empty, Matrix.one_apply_eq]
    rw [h1, Matrix.rank_one, Fintype.card_unique, pow_zero]
  | succ m ih =>
    let e : V × (Fin m → V) ≃ (Fin (m + 1) → V) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun u ↦ Fin.cons_self_tail u }
    have hrec : B.kroneckerPower (Fin (m + 1)) =
        Matrix.reindex e e (B ⊗ₖ B.kroneckerPower (Fin m)) := by
      ext u v
      dsimp only [e]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
        Matrix.kronecker_apply, Matrix.kroneckerPower_apply, Fin.prod_univ_succ]
      rfl
    rw [hrec, Matrix.rank_reindex, Matrix.rank_kronecker, ih, pow_succ']

/-- If a matrix `M` over a field `F` fits `H`, then `H.indepNum ≤ M.rank`. -/
theorem indepNum_le_rank_of_fitsGraph {W F : Type*} [Fintype W] [Field F]
    {H : SimpleGraph W} {M : Matrix W W F} (hM : FitsGraph H M) :
    H.indepNum ≤ M.rank := by
  classical
  obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum
  let Msub : Matrix S S F := M.submatrix Subtype.val Subtype.val
  have hdiag : Msub = Matrix.diagonal (fun i : S ↦ M i.1 i.1) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Msub]
    · have hne : (i : W) ≠ (j : W) := fun h ↦ hij (Subtype.ext h)
      have hnadj : ¬ H.Adj i.1 j.1 := fun hadj ↦
        hS.isIndepSet (Finset.mem_coe.mpr i.2) (Finset.mem_coe.mpr j.2) hne hadj
      simp [Msub, hij, hM.apply_eq_zero hne hnadj]
  have hrank_sub : Msub.rank = S.card := by
    rw [hdiag, Matrix.rank_diagonal]
    have hcard : Fintype.card {i : S // M i.1 i.1 ≠ 0} = Fintype.card S :=
      Fintype.card_congr ⟨Subtype.val, fun i ↦ ⟨i, hM.diag_ne_zero i.1⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcard, Fintype.card_coe]
  calc H.indepNum = S.card := hS.card_eq.symm
    _ = Msub.rank := hrank_sub.symm
    _ ≤ M.rank := Matrix.rank_submatrix_le M Subtype.val Subtype.val

/-- The identity matrix fits every simple graph. -/
theorem fitsGraph_one {V F : Type*} [DecidableEq V] [MulZeroOneClass F] [Nontrivial F]
    (G : SimpleGraph V) : FitsGraph G (1 : Matrix V V F) := by
  rw [fitsGraph_def]
  refine ⟨fun i ↦ by simp, fun i j hne _ ↦ by simp [hne]⟩

/-- The set of ranks of matrices fitting `G` is nonempty, witnessed by `1`. -/
theorem haemersMinRank_set_nonempty {V : Type*} (F : Type*) [Fintype V] [Field F]
    (G : SimpleGraph V) :
    {r : ℕ | ∃ B : Matrix V V F, FitsGraph G B ∧ B.rank = r}.Nonempty := by
  classical
  exact ⟨Fintype.card V, 1, fitsGraph_one G, Matrix.rank_one⟩

/-- There exists a matrix fitting `G` whose rank attains `haemersMinRank F G`. -/
theorem exists_fitsGraph_haemersMinRank {V : Type*} (F : Type*) [Fintype V] [Field F]
    (G : SimpleGraph V) :
    ∃ B : Matrix V V F, FitsGraph G B ∧ B.rank = haemersMinRank F G := by
  rw [haemersMinRank_def]
  exact Nat.sInf_mem (haemersMinRank_set_nonempty F G)

/-- `haemersMinRank F G ≤ B.rank` for every matrix `B` fitting `G`. -/
theorem haemersMinRank_le_rank {V F : Type*} [Fintype V] [Field F] {G : SimpleGraph V}
    {B : Matrix V V F} (hB : FitsGraph G B) : haemersMinRank F G ≤ B.rank := by
  rw [haemersMinRank_def]
  exact Nat.sInf_le ⟨B, hB, rfl⟩

/-- Trivial upper bound `haemersMinRank F G ≤ Fintype.card V`. -/
theorem haemersMinRank_le_card {V : Type*} (F : Type*) [Fintype V] [Field F]
    (G : SimpleGraph V) : haemersMinRank F G ≤ Fintype.card V := by
  classical
  exact (haemersMinRank_le_rank (fitsGraph_one (F := F) G)).trans_eq Matrix.rank_one

/-- **Haemers rank bound**: if `B` fits `G`, then `G.shannonCapacity ≤ (B.rank : ℝ)`. -/
theorem shannonCapacity_le_rank_of_fitsGraph {V F : Type*} [Fintype V] [Field F]
    {G : SimpleGraph V} {B : Matrix V V F} (hB : FitsGraph G B) :
    G.shannonCapacity ≤ (B.rank : ℝ) := by
  rw [SimpleGraph.shannonCapacity_def]
  refine csSup_le ⟨_, 1, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfit : FitsGraph (G.strongPow m) (B.kroneckerPower (Fin m)) :=
    fitsGraph_kroneckerPower hB m
  have hle : ((G.strongPow m).indepNum : ℝ) ≤ (B.rank : ℝ) ^ m := by
    exact_mod_cast (indepNum_le_rank_of_fitsGraph hfit).trans_eq (rank_kroneckerPower B m)
  have hrpow : ((G.strongPow m).indepNum : ℝ) ^ (1 / (m : ℝ)) ≤
      ((B.rank : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
  refine hrpow.trans_eq ?_
  rw [← Real.rpow_natCast (B.rank : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div, mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]

/-- **Haemers minimum rank bound**: `G.shannonCapacity ≤ (haemersMinRank F G : ℝ)` over any field
`F`. -/
theorem shannonCapacity_le_haemersMinRank {V : Type*} (F : Type*) [Fintype V] [Field F]
    (G : SimpleGraph V) : G.shannonCapacity ≤ (haemersMinRank F G : ℝ) := by
  obtain ⟨B, hB, hr⟩ := exists_fitsGraph_haemersMinRank F G
  rw [← hr]
  exact shannonCapacity_le_rank_of_fitsGraph hB

end HaemersBound

/-! ### 2. Rank-Type Bound on Graph Powers -/

section RankTypeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any real polynomial `p` of degree at most `k` with all diagonal entries of `p(A)` nonzero
yields a matrix `p(A)` fitting the `k`-th distance power `G.graphPower k`. -/
theorem aeval_adjMatrix_fitsGraph_graphPower {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k)
    (hdiag : ∀ i : V, (Polynomial.aeval (G.adjMatrix ℝ) p) i i ≠ 0) :
    FitsGraph (G.graphPower k) (Polynomial.aeval (G.adjMatrix ℝ) p) := by
  rw [fitsGraph_def]
  refine ⟨hdiag, fun u v hne hnadj ↦ ?_⟩
  rw [SimpleGraph.graphPower_adj, not_and, not_le] at hnadj
  exact G.aeval_adjMatrix_apply_eq_zero_of_lt_edist hp (hnadj hne)

/-- The set of ranks defining `polyRankBound G k` is nonempty, witnessed by `p = 1`. -/
theorem polyRankBound_set_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    {r : ℕ | ∃ p : ℝ[X], p.natDegree ≤ k ∧
      (∀ i : V, (Polynomial.aeval (G.adjMatrix ℝ) p) i i ≠ 0) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) p).rank = r}.Nonempty := by
  refine ⟨Fintype.card V, 1, by simp, fun i ↦ by simp, ?_⟩
  simp [Matrix.rank_one]

/-- There exists a polynomial `p` of degree at most `k` attaining `polyRankBound G k`. -/
theorem exists_polyRankBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧
      (∀ i : V, (Polynomial.aeval (G.adjMatrix ℝ) p) i i ≠ 0) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) p).rank = polyRankBound G k := by
  rw [polyRankBound_def]
  exact Nat.sInf_mem (polyRankBound_set_nonempty G k)

/-- Upper bound `polyRankBound G k ≤ rank (p(A))` for any admissible polynomial `p`. -/
theorem polyRankBound_le_rank {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℝ[X]} {k : ℕ}
    (hp : p.natDegree ≤ k) (hdiag : ∀ i : V, (Polynomial.aeval (G.adjMatrix ℝ) p) i i ≠ 0) :
    polyRankBound G k ≤ (Polynomial.aeval (G.adjMatrix ℝ) p).rank := by
  rw [polyRankBound_def]
  exact Nat.sInf_le ⟨p, hp, hdiag, rfl⟩

/-- `haemersMinRank ℝ (G.graphPower k) ≤ polyRankBound G k`. -/
theorem haemersMinRank_graphPower_le_polyRankBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : haemersMinRank ℝ (G.graphPower k) ≤ polyRankBound G k := by
  obtain ⟨p, hp, hdiag, hr⟩ := exists_polyRankBound G k
  rw [← hr]
  exact haemersMinRank_le_rank (aeval_adjMatrix_fitsGraph_graphPower hp hdiag)

/-- Capacity bound `(G.graphPower k).shannonCapacity ≤ (rank (p(A)) : ℝ)` for any admissible
polynomial `p`. -/
theorem shannonCapacity_graphPower_le_rank_aeval {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k)
    (hdiag : ∀ i : V, (Polynomial.aeval (G.adjMatrix ℝ) p) i i ≠ 0) :
    (G.graphPower k).shannonCapacity ≤ ((Polynomial.aeval (G.adjMatrix ℝ) p).rank : ℝ) :=
  shannonCapacity_le_rank_of_fitsGraph (aeval_adjMatrix_fitsGraph_graphPower hp hdiag)

/-- **Rank-type bound on graph powers**: `α_k(G) ≤ Θ(G^k) ≤ polyRankBound G k`, together with
`Θ(G^k) ≤ rank (p(A))` for every degree-bounded polynomial with nonvanishing diagonal. -/
theorem rankTypeBound_graphPower (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (G.distIndepNum k : ℝ) ≤ (G.graphPower k).shannonCapacity ∧
      (G.graphPower k).shannonCapacity ≤ (polyRankBound G k : ℝ) ∧
      ∀ p : ℝ[X], p.natDegree ≤ k →
        (∀ i : V, (Polynomial.aeval (G.adjMatrix ℝ) p) i i ≠ 0) →
        (G.graphPower k).shannonCapacity ≤ ((Polynomial.aeval (G.adjMatrix ℝ) p).rank : ℝ) := by
  refine ⟨?_, ?_, fun _ hp hdiag ↦ shannonCapacity_graphPower_le_rank_aeval hp hdiag⟩
  · rw [G.distIndepNum_def]
    exact (G.graphPower k).indepNum_le_shannonCapacity
  · have hle : (haemersMinRank ℝ (G.graphPower k) : ℝ) ≤ (polyRankBound G k : ℝ) := by
      exact_mod_cast haemersMinRank_graphPower_le_polyRankBound G k
    exact (shannonCapacity_le_haemersMinRank ℝ (G.graphPower k)).trans hle

end RankTypeBound

/-! ### 3. Matrix Polynomial Rank, Greedy Shannon Polynomial, and Spectral Rank Bound -/

section ShannonPolynomials

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma diagonal_pow {R : Type*} [CommSemiring R] (d : V → R) (k : ℕ) :
    (Matrix.diagonal d) ^ k = Matrix.diagonal (fun v ↦ d v ^ k) := by
  induction k with
  | zero => ext u v; by_cases huv : u = v <;> simp [huv]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    ext u v; by_cases huv : u = v <;> simp [huv, pow_succ]

private lemma aeval_diagonal {R : Type*} [CommSemiring R] (d : V → R) (p : R[X]) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun v ↦ p.eval (d v)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq, Matrix.diagonal_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, diagonal_pow]
    ext u v; by_cases huv : u = v <;> simp [huv, Polynomial.eval_monomial]

private lemma card_filter_hermitianEigenvalues_eq_multiplicity
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (Finset.univ.filter fun v : V ↦ G.isHermitian_adjMatrix_real.eigenvalues v = θ).card =
      G.eigenvalueMultiplicity θ := by
  let hA := G.isHermitian_adjMatrix_real
  have hroots : G.spectrumMultiset = Multiset.map hA.eigenvalues Finset.univ.val := by
    rw [G.spectrumMultiset_def, hA.roots_charpoly_eq_eigenvalues]; simp
  rw [G.eigenvalueMultiplicity_def, hroots, Multiset.count_map, Finset.card_def]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private lemma rank_aeval_adjMatrix_eq_card_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) :
    (Polynomial.aeval (G.adjMatrix ℝ) p).rank =
      Fintype.card {v : V // p.eval (G.isHermitian_adjMatrix_real.eigenvalues v) ≠ 0} := by
  let hA := G.isHermitian_adjMatrix_real
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let Ustar : Matrix V V ℝ := star U
  have hspec : G.adjMatrix ℝ =
      Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal hA.eigenvalues) := by
    simpa [Function.comp_def] using hA.spectral_theorem
  have haev : Polynomial.aeval (G.adjMatrix ℝ) p =
      U * Matrix.diagonal (fun v ↦ p.eval (hA.eigenvalues v)) * Ustar := by
    conv_lhs => rw [hspec]
    let φ : Matrix V V ℝ →ₐ[ℝ] Matrix V V ℝ :=
      (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary).toAlgEquiv.toAlgHom
    change Polynomial.aeval (φ (Matrix.diagonal hA.eigenvalues)) p = _
    rw [Polynomial.aeval_algHom_apply, aeval_diagonal]; rfl
  have hU_unit : IsUnit U.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact ⟨⟨U, Ustar, Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩, rfl⟩
  have hUstar_unit : IsUnit Ustar.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact ⟨⟨Ustar, U, Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩, rfl⟩
  rw [haev, Matrix.rank_mul_eq_left_of_isUnit_det Ustar _ hUstar_unit,
    Matrix.rank_mul_eq_right_of_isUnit_det U _ hU_unit, Matrix.rank_diagonal]

/-- Rank of `p(A)` in terms of distinct eigenvalues and their multiplicities. -/
theorem rank_aeval_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    (Polynomial.aeval (G.adjMatrix ℝ) p).rank =
      ∑ i : Fin (numDistinctEigenvalues G),
        if p.eval (distinctEigenvalues G i) ≠ 0 then
          G.eigenvalueMultiplicity (distinctEigenvalues G i)
        else 0 := by
  let hA := G.isHermitian_adjMatrix_real
  rw [rank_aeval_adjMatrix_eq_card_ne_zero, Fintype.card_subtype]
  have hfib : (Finset.univ.filter fun v : V ↦ p.eval (hA.eigenvalues v) ≠ 0) =
      (Finset.univ.filter fun i : Fin (numDistinctEigenvalues G) ↦
          p.eval (distinctEigenvalues G i) ≠ 0).biUnion
        (fun i ↦ Finset.univ.filter fun v : V ↦ hA.eigenvalues v = distinctEigenvalues G i) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    refine ⟨fun hv ↦ ?_, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
    have hmem : hA.eigenvalues v ∈ distinctEigenvalueFinset G := by
      rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, hA.roots_charpoly_eq_eigenvalues,
        Multiset.mem_map]
      exact ⟨v, Finset.mem_val.mpr (Finset.mem_univ v), rfl⟩
    obtain ⟨i, hi⟩ := mem_distinctEigenvalueFinset_iff_exists.mp hmem
    exact ⟨i, ⟨hi.symm ▸ hv, hi.symm⟩⟩
  have hdisj : Set.PairwiseDisjoint
      (Finset.univ.filter fun i : Fin (numDistinctEigenvalues G) ↦
        p.eval (distinctEigenvalues G i) ≠ 0 : Set (Fin (numDistinctEigenvalues G)))
      (fun i ↦ Finset.univ.filter fun v : V ↦ hA.eigenvalues v = distinctEigenvalues G i) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hvi hvj; exact hij (distinctEigenvalues_injective G (hvi.symm.trans hvj))
  rw [hfib, Finset.card_biUnion hdisj, ← Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦
    card_filter_hermitianEigenvalues_eq_multiplicity G (distinctEigenvalues G i)

/-- Filtered-sum form of `rank_aeval_adjMatrix`. -/
theorem rank_aeval_adjMatrix_eq_sum_filter (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    (Polynomial.aeval (G.adjMatrix ℝ) p).rank =
      ∑ i ∈ Finset.univ.filter (fun i ↦ p.eval (distinctEigenvalues G i) ≠ 0),
        G.eigenvalueMultiplicity (distinctEigenvalues G i) := by
  rw [rank_aeval_adjMatrix, Finset.sum_filter]

/-- Rank of `A - r • 1` equals `|V| - m(r)`. -/
theorem rank_adjMatrix_sub_smul (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    (G.adjMatrix ℝ - r • (1 : Matrix V V ℝ)).rank =
      Fintype.card V - G.eigenvalueMultiplicity r := by
  have haev : G.adjMatrix ℝ - r • (1 : Matrix V V ℝ) =
      Polynomial.aeval (G.adjMatrix ℝ) (Polynomial.X - Polynomial.C r) := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [haev, rank_aeval_adjMatrix_eq_card_ne_zero, Fintype.card_subtype]
  have heq : (Finset.univ.filter fun v : V ↦
        (Polynomial.X - Polynomial.C r).eval (G.isHermitian_adjMatrix_real.eigenvalues v) ≠ 0) =
      (Finset.univ.filter fun v : V ↦
        G.isHermitian_adjMatrix_real.eigenvalues v = r)ᶜ := by
    ext v; simp [sub_ne_zero]
  rw [heq, Finset.card_compl, card_filter_hermitianEigenvalues_eq_multiplicity]

/-- The index set of the `k` smallest eigenvalues `{i | numDistinctEigenvalues G - k ≤ i.val}`. -/
@[nolint defsWithUnderscore]
noncomputable def smallestEigenIndexSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Finset (Fin (numDistinctEigenvalues G)) :=
  Finset.univ.filter fun i : Fin (numDistinctEigenvalues G) ↦
    numDistinctEigenvalues G - k ≤ i.val

/-- Definitional expansion of `smallestEigenIndexSet`. -/
theorem smallestEigenIndexSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    smallestEigenIndexSet G k =
      Finset.univ.filter fun i : Fin (numDistinctEigenvalues G) ↦
        numDistinctEigenvalues G - k ≤ i.val := by
  rfl

/-- Cardinality of `smallestEigenIndexSet G k` when `k ≤ numDistinctEigenvalues G`. -/
theorem card_smallestEigenIndexSet (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ numDistinctEigenvalues G) :
    (smallestEigenIndexSet G k).card = k := by
  rw [smallestEigenIndexSet_def]
  have himg : (Finset.univ.filter fun i : Fin (numDistinctEigenvalues G) ↦
        numDistinctEigenvalues G - k ≤ i.val) =
      (Finset.Ico (numDistinctEigenvalues G - k) (numDistinctEigenvalues G)).attachFin
        (fun _ hx ↦ (Finset.mem_Ico.mp hx).2) := by
    ext i; simp [Finset.mem_Ico, i.isLt]
  rw [himg, Finset.card_attachFin, Nat.card_Ico]; omega

/-- For `k ≤ numDistinctEigenvalues G - 1` on a nonempty graph, `monicSubsetTrace` on the `k`
smallest eigenvalues is strictly positive. -/
theorem monicSubsetTrace_smallestEigenIndexSet_pos [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ numDistinctEigenvalues G - 1) :
    0 < monicSubsetTrace G (smallestEigenIndexSet G k) := by
  rw [monicSubsetTrace_def]
  have hk_lt : 1 ≤ numDistinctEigenvalues G - k := by
    have hpos := one_le_numDistinctEigenvalues G; omega
  have hnonneg : ∀ j : Fin (numDistinctEigenvalues G),
      0 ≤ (G.eigenvalueMultiplicity (distinctEigenvalues G j) : ℝ) *
        (monicSubsetPoly G (smallestEigenIndexSet G k)).eval (distinctEigenvalues G j) := by
    intro j; rw [eval_monicSubsetPoly]
    by_cases hj : j ∈ smallestEigenIndexSet G k
    · rw [Finset.prod_eq_zero hj (sub_self _), mul_zero]
    · have hj_lt : j.val < numDistinctEigenvalues G - k := by
        simpa only [smallestEigenIndexSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] using hj
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i hi ↦ ?_)
      have hi_ge : numDistinctEigenvalues G - k ≤ i.val := by
        simpa only [smallestEigenIndexSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
          using hi
      exact sub_nonneg.mpr
        ((distinctEigenvalues_strictAnti G (Nat.lt_of_lt_of_le hj_lt hi_ge)).le)
  let j₀ : Fin (numDistinctEigenvalues G) := ⟨0, one_le_numDistinctEigenvalues G⟩
  have hj₀_pos : 0 < (G.eigenvalueMultiplicity (distinctEigenvalues G j₀) : ℝ) *
      (monicSubsetPoly G (smallestEigenIndexSet G k)).eval (distinctEigenvalues G j₀) := by
    rw [eval_monicSubsetPoly]
    refine mul_pos (Nat.cast_pos.mpr (eigenvalueMultiplicity_distinctEigenvalues_pos G j₀))
      (Finset.prod_pos fun i hi ↦ ?_)
    have hi_ge : numDistinctEigenvalues G - k ≤ i.val := by
      simpa only [smallestEigenIndexSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
        using hi
    exact sub_pos.mpr (distinctEigenvalues_strictAnti G (Nat.lt_of_lt_of_le hk_lt hi_ge))
  exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩

private lemma trace_C_mul_monicSubsetPoly (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : ℝ) (I : Finset (Fin (numDistinctEigenvalues G))) :
    ∑ j : Fin (numDistinctEigenvalues G),
        (G.eigenvalueMultiplicity (distinctEigenvalues G j) : ℝ) *
          (Polynomial.C γ * monicSubsetPoly G I).eval (distinctEigenvalues G j) =
      γ * monicSubsetTrace G I := by
  have hterm : ∀ j : Fin (numDistinctEigenvalues G),
      (G.eigenvalueMultiplicity (distinctEigenvalues G j) : ℝ) *
          (Polynomial.C γ * monicSubsetPoly G I).eval (distinctEigenvalues G j) =
        γ * ((G.eigenvalueMultiplicity (distinctEigenvalues G j) : ℝ) *
          (monicSubsetPoly G I).eval (distinctEigenvalues G j)) := fun j ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← monicSubsetTrace_def]

/-- Feasibility existence: whenever `k ≤ numDistinctEigenvalues G - 1` on a nonempty graph,
there exists `(I, s)` satisfying `IsShannonPolyFeasible G k I s`. -/
theorem exists_isShannonPolyFeasible [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ numDistinctEigenvalues G - 1) :
    ∃ I s, IsShannonPolyFeasible G k I s := by
  let I := smallestEigenIndexSet G k
  let T := monicSubsetTrace G I
  have hT_pos : 0 < T := monicSubsetTrace_smallestEigenIndexSet_pos G hk
  have hN := one_le_numDistinctEigenvalues G
  refine ⟨I, Polynomial.C T⁻¹ * monicSubsetPoly G I, ?_⟩
  rw [isShannonPolyFeasible_def]
  refine ⟨card_smallestEigenIndexSet G (by omega), ⟨T⁻¹, rfl⟩, ?_⟩
  rw [trace_C_mul_monicSubsetPoly, inv_mul_cancel₀ hT_pos.ne']

private noncomputable def eigenLt (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : Fin (numDistinctEigenvalues G)) : Prop :=
  G.eigenvalueMultiplicity (distinctEigenvalues G j) <
      G.eigenvalueMultiplicity (distinctEigenvalues G i) ∨
    (G.eigenvalueMultiplicity (distinctEigenvalues G i) =
      G.eigenvalueMultiplicity (distinctEigenvalues G j) ∧ i < j)

private lemma eigenLt_trans (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : Fin (numDistinctEigenvalues G)}
    (hab : eigenLt G a b) (hbc : eigenLt G b c) : eigenLt G a c := by
  rcases hab with hab | ⟨hab_eq, hab_lt⟩ <;> rcases hbc with hbc | ⟨hbc_eq, hbc_lt⟩
  · exact Or.inl (hbc.trans hab)
  · exact Or.inl (hbc_eq ▸ hab)
  · exact Or.inl (hab_eq ▸ hbc)
  · exact Or.inr ⟨hab_eq.trans hbc_eq, hab_lt.trans hbc_lt⟩

private lemma eigenLt_trichotomous (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : Fin (numDistinctEigenvalues G)) :
    eigenLt G a b ∨ a = b ∨ eigenLt G b a := by
  rcases lt_trichotomy
      (G.eigenvalueMultiplicity (distinctEigenvalues G b))
      (G.eigenvalueMultiplicity (distinctEigenvalues G a)) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (Or.inr ⟨heq.symm, hab⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq, hba⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma multiplicity_le_of_eigenLt (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : Fin (numDistinctEigenvalues G)} (hab : eigenLt G a b) :
    G.eigenvalueMultiplicity (distinctEigenvalues G b) ≤
      G.eigenvalueMultiplicity (distinctEigenvalues G a) := by
  rcases hab with h | ⟨h, _⟩
  · exact h.le
  · exact h.symm.le

/-- Position `0, ..., numDistinctEigenvalues G - 1` of eigenvalue index `i` in the nonincreasing
multiplicity ordering (breaking ties by larger `θ_i`, i.e., smaller index `i`). -/
@[nolint defsWithUnderscore]
noncomputable def eigenRank (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (numDistinctEigenvalues G)) : ℕ :=
  (Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦
    G.eigenvalueMultiplicity (distinctEigenvalues G i) <
        G.eigenvalueMultiplicity (distinctEigenvalues G j) ∨
      (G.eigenvalueMultiplicity (distinctEigenvalues G j) =
        G.eigenvalueMultiplicity (distinctEigenvalues G i) ∧ j < i)).card

/-- Definitional expansion of `eigenRank`. -/
theorem eigenRank_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (numDistinctEigenvalues G)) :
    eigenRank G i =
      (Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦
        G.eigenvalueMultiplicity (distinctEigenvalues G i) <
            G.eigenvalueMultiplicity (distinctEigenvalues G j) ∨
          (G.eigenvalueMultiplicity (distinctEigenvalues G j) =
            G.eigenvalueMultiplicity (distinctEigenvalues G i) ∧ j < i)).card := by
  rfl

private lemma eigenRank_lt_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : Fin (numDistinctEigenvalues G)} :
    eigenRank G a < eigenRank G b ↔ eigenLt G a b := by
  have hmono : ∀ {x y : Fin (numDistinctEigenvalues G)},
      eigenLt G x y → eigenRank G x < eigenRank G y := by
    intro x y hxy
    rw [eigenRank_def, eigenRank_def]
    refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact eigenLt_trans G hz hxy
    · have hx : x ∈ Finset.univ.filter (fun z : Fin (numDistinctEigenvalues G) ↦
          G.eigenvalueMultiplicity (distinctEigenvalues G y) <
              G.eigenvalueMultiplicity (distinctEigenvalues G z) ∨
            (G.eigenvalueMultiplicity (distinctEigenvalues G z) =
              G.eigenvalueMultiplicity (distinctEigenvalues G y) ∧ z < y)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have hx' := hsub hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact hx'.elim (lt_irrefl _) (lt_irrefl _)
  refine ⟨fun hlt ↦ ?_, hmono⟩
  rcases eigenLt_trichotomous G a b with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (hlt.trans (hmono h)) (lt_irrefl _)

/-- Injectivity of `eigenRank G`. -/
theorem eigenRank_injective (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (eigenRank G) := by
  intro a b heq
  rcases eigenLt_trichotomous G a b with h | rfl | h
  · exact absurd heq ((eigenRank_lt_iff G).mpr h).ne
  · rfl
  · exact absurd heq.symm ((eigenRank_lt_iff G).mpr h).ne

/-- Bound `eigenRank G i < numDistinctEigenvalues G`. -/
theorem eigenRank_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (numDistinctEigenvalues G)) : eigenRank G i < numDistinctEigenvalues G := by
  rw [eigenRank_def]
  have hlt : (Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦
        G.eigenvalueMultiplicity (distinctEigenvalues G i) <
            G.eigenvalueMultiplicity (distinctEigenvalues G j) ∨
          (G.eigenvalueMultiplicity (distinctEigenvalues G j) =
            G.eigenvalueMultiplicity (distinctEigenvalues G i) ∧ j < i)) ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
    have hi := hsub (Finset.mem_univ i)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.elim (lt_irrefl _) (lt_irrefl _)
  simpa using Finset.card_lt_card hlt

/-- The top-`k` eigenvalue indices sorted by decreasing `(m_i, θ_i)`. -/
@[nolint defsWithUnderscore]
noncomputable def topMultiplicityIndexSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Finset (Fin (numDistinctEigenvalues G)) :=
  Finset.univ.filter fun i : Fin (numDistinctEigenvalues G) ↦ eigenRank G i < k

/-- Definitional expansion of `topMultiplicityIndexSet`. -/
theorem topMultiplicityIndexSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    topMultiplicityIndexSet G k =
      Finset.univ.filter fun i : Fin (numDistinctEigenvalues G) ↦ eigenRank G i < k := by
  rfl

/-- Cardinality of `topMultiplicityIndexSet G k` when `k ≤ numDistinctEigenvalues G`. -/
theorem card_topMultiplicityIndexSet (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ numDistinctEigenvalues G) :
    (topMultiplicityIndexSet G k).card = k := by
  let f : Fin (numDistinctEigenvalues G) → Fin (numDistinctEigenvalues G) :=
    fun i ↦ ⟨eigenRank G i, eigenRank_lt G i⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    eigenRank_injective G (congrArg Fin.val h)
  have hf_bij : Function.Bijective f := (Finite.injective_iff_bijective).mp hf_inj
  have himg : (topMultiplicityIndexSet G k).map ⟨f, hf_inj⟩ =
      Finset.univ.filter fun p : Fin (numDistinctEigenvalues G) ↦ p.val < k := by
    ext p
    simp only [Finset.mem_map, topMultiplicityIndexSet_def, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi, hpi⟩ ↦ hpi ▸ hi,
      fun hp ↦ by obtain ⟨i, rfl⟩ := hf_bij.2 p; exact ⟨i, hp, rfl⟩⟩
  rw [← Finset.card_map ⟨f, hf_inj⟩, himg]
  have hico : (Finset.univ.filter fun p : Fin (numDistinctEigenvalues G) ↦ p.val < k) =
      (Finset.range k).attachFin (fun _ hx ↦ lt_of_lt_of_le (Finset.mem_range.mp hx) hk) := by
    ext p; simp
  rw [hico, Finset.card_attachFin, Finset.card_range]

/-- Tie-breaking score combining multiplicity sum with lexicographic decreasing `(m_i, θ_i)`
order. -/
@[nolint defsWithUnderscore]
noncomputable def shannonSubsetScore (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) : ℕ :=
  (∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i)) *
      2 ^ numDistinctEigenvalues G +
    ∑ i ∈ I, 2 ^ (numDistinctEigenvalues G - 1 - eigenRank G i)

/-- Definitional expansion of `shannonSubsetScore`. -/
theorem shannonSubsetScore_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) :
    shannonSubsetScore G I =
      (∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i)) *
          2 ^ numDistinctEigenvalues G +
        ∑ i ∈ I, 2 ^ (numDistinctEigenvalues G - 1 - eigenRank G i) := by
  rfl

private lemma sum_two_pow_range_lt (m : ℕ) : ∑ e ∈ Finset.range m, 2 ^ e < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma sum_two_pow_lt_of_lt {S : Finset ℕ} {m : ℕ} (hS : ∀ x ∈ S, x < m) :
    ∑ x ∈ S, 2 ^ x < 2 ^ m :=
  (Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_range.mpr (hS x hx)).trans_lt
    (sum_two_pow_range_lt m)

private lemma sum_finset_sdiff_add_inter {α : Type*} [DecidableEq α]
    (S T : Finset α) (f : α → ℕ) :
    ∑ x ∈ S, f x = ∑ x ∈ S \ T, f x + ∑ x ∈ S ∩ T, f x := by
  have h := (Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)) (f := f)).symm
  rwa [Finset.sdiff_inter_self_left] at h

private lemma sum_two_pow_injective {A B : Finset ℕ}
    (h : ∑ a ∈ A, 2 ^ a = ∑ b ∈ B, 2 ^ b) : A = B := by
  by_contra hne
  have hnon : ((A \ B) ∪ (B \ A)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq; apply hne
    have hAB : A \ B = ∅ := Finset.subset_empty.mp (heq ▸ Finset.subset_union_left)
    have hBA : B \ A = ∅ := Finset.subset_empty.mp (heq ▸ Finset.subset_union_right)
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hAB)
      (Finset.sdiff_eq_empty_iff_subset.mp hBA)
  let m := ((A \ B) ∪ (B \ A)).max' hnon
  have hdiff : ∑ a ∈ A \ B, 2 ^ a = ∑ b ∈ B \ A, 2 ^ b := by
    have h1 := sum_finset_sdiff_add_inter A B (fun x ↦ 2 ^ x)
    have h2 := sum_finset_sdiff_add_inter B A (fun x ↦ 2 ^ x)
    rw [Finset.inter_comm] at h2; omega
  have hlt_of_mem : ∀ {X Y : Finset ℕ}, m ∈ X \ Y →
      (∀ z ∈ Y \ X, z ∈ (A \ B) ∪ (B \ A)) → ∑ z ∈ Y \ X, 2 ^ z < ∑ z ∈ X \ Y, 2 ^ z := by
    intro X Y hm hsub
    have hlt : ∑ z ∈ Y \ X, 2 ^ z < 2 ^ m := sum_two_pow_lt_of_lt fun z hz ↦ by
      have hle : z ≤ m := Finset.le_max' _ _ (hsub z hz)
      have hne' : z ≠ m := fun heq ↦ (Finset.mem_sdiff.mp hm).2 (heq ▸ (Finset.mem_sdiff.mp hz).1)
      exact lt_of_le_of_ne hle hne'
    exact hlt.trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm)
  rcases Finset.mem_union.mp (Finset.max'_mem _ hnon) with hmA | hmB
  · exact absurd hdiff (hlt_of_mem hmA (fun _ hz ↦ Finset.mem_union_right _ hz)).ne'
  · exact absurd hdiff.symm (hlt_of_mem hmB (fun _ hz ↦ Finset.mem_union_left _ hz)).ne'

private noncomputable def tieExp (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (numDistinctEigenvalues G)) : ℕ :=
  numDistinctEigenvalues G - 1 - eigenRank G i

private lemma tieExp_injective (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (tieExp G) := by
  intro a b hab
  have ha := eigenRank_lt G a
  have hb := eigenRank_lt G b
  exact eigenRank_injective G (by dsimp [tieExp] at hab; omega)

private lemma sum_tieExp_lt_of_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Fin (numDistinctEigenvalues G))) {m : ℕ} (hS : ∀ i ∈ S, tieExp G i < m) :
    ∑ i ∈ S, 2 ^ tieExp G i < 2 ^ m := by
  rw [← Finset.sum_image (f := fun x ↦ 2 ^ x) fun a _ b _ h ↦ tieExp_injective G h]
  exact sum_two_pow_lt_of_lt fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hS i hi

private lemma tieScore_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Fin (numDistinctEigenvalues G))) :
    ∑ i ∈ I, 2 ^ (numDistinctEigenvalues G - 1 - eigenRank G i) <
      2 ^ numDistinctEigenvalues G :=
  sum_tieExp_lt_of_bound G I fun i _ ↦ by
    have hi := eigenRank_lt G i; dsimp [tieExp]; omega

private lemma sum_mult_le_of_shannonSubsetScore_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {I J : Finset (Fin (numDistinctEigenvalues G))}
    (hle : shannonSubsetScore G I ≤ shannonSubsetScore G J) :
    ∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i) ≤
      ∑ i ∈ J, G.eigenvalueMultiplicity (distinctEigenvalues G i) := by
  rw [shannonSubsetScore_def, shannonSubsetScore_def] at hle
  have htieJ := tieScore_lt G J
  by_contra hgt; rw [not_le] at hgt
  have h2 : ((∑ i ∈ J, G.eigenvalueMultiplicity (distinctEigenvalues G i)) + 1) *
      2 ^ numDistinctEigenvalues G ≤
      (∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i)) *
        2 ^ numDistinctEigenvalues G := Nat.mul_le_mul_right _ hgt
  rw [add_mul, one_mul] at h2
  omega

private lemma shannonSubsetScore_injective (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (shannonSubsetScore G) := by
  intro I J heq
  have hmult : ∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i) =
      ∑ i ∈ J, G.eigenvalueMultiplicity (distinctEigenvalues G i) :=
    le_antisymm (sum_mult_le_of_shannonSubsetScore_le heq.le)
      (sum_mult_le_of_shannonSubsetScore_le heq.symm.le)
  rw [shannonSubsetScore_def, shannonSubsetScore_def, hmult] at heq
  have htie : ∑ i ∈ I, 2 ^ tieExp G i = ∑ i ∈ J, 2 ^ tieExp G i := by dsimp [tieExp]; omega
  have hset : I.image (tieExp G) = J.image (tieExp G) := sum_two_pow_injective <| by
    rw [Finset.sum_image (fun a _ b _ h ↦ tieExp_injective G h),
      Finset.sum_image (fun a _ b _ h ↦ tieExp_injective G h)]
    exact htie
  ext i
  refine ⟨fun hi ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨j, hj, hij⟩ :=
      Finset.mem_image.mp (hset ▸ Finset.mem_image_of_mem (tieExp G) hi)
    exact tieExp_injective G hij ▸ hj
  · obtain ⟨j, hj', hij⟩ :=
      Finset.mem_image.mp (hset.symm ▸ Finset.mem_image_of_mem (tieExp G) hj)
    exact tieExp_injective G hij ▸ hj'

private lemma shannonSubsetScore_lt_topMultiplicityIndexSet (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ numDistinctEigenvalues G)
    {I : Finset (Fin (numDistinctEigenvalues G))} (hcard : I.card = k)
    (hne : I ≠ topMultiplicityIndexSet G k) :
    shannonSubsetScore G I < shannonSubsetScore G (topMultiplicityIndexSet G k) := by
  let T := topMultiplicityIndexSet G k
  have hTcard : T.card = k := card_topMultiplicityIndexSet G hk
  have hdiff_card : (I \ T).card = (T \ I).card := by
    have h1 : (I \ T).card + (I ∩ T).card = k := hcard ▸ Finset.card_sdiff_add_card_inter I T
    have h2 : (T \ I).card + (T ∩ I).card = k := hTcard ▸ Finset.card_sdiff_add_card_inter T I
    rw [Finset.inter_comm] at h2; omega
  have hTdiff_non : (T \ I).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro heq; apply hne
    exact (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp heq)
      (by omega)).symm
  have hmult_le : ∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i) ≤
      ∑ i ∈ T, G.eigenvalueMultiplicity (distinctEigenvalues G i) := by
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_min_image (T \ I)
      (fun x ↦ G.eigenvalueMultiplicity (distinctEigenvalues G x)) hTdiff_non
    have hupper : ∀ y ∈ I \ T, G.eigenvalueMultiplicity (distinctEigenvalues G y) ≤
        G.eigenvalueMultiplicity (distinctEigenvalues G x₀) := fun y hy ↦ by
      have hx₀_rk : eigenRank G x₀ < k := by
        simpa [T, topMultiplicityIndexSet_def] using (Finset.mem_sdiff.mp hx₀_mem).1
      have hy_rk : k ≤ eigenRank G y := by
        simpa [T, topMultiplicityIndexSet_def] using (Finset.mem_sdiff.mp hy).2
      exact multiplicity_le_of_eigenLt G ((eigenRank_lt_iff G).mp (lt_of_lt_of_le hx₀_rk hy_rk))
    have h1 : ∑ y ∈ I \ T, G.eigenvalueMultiplicity (distinctEigenvalues G y) ≤
        (I \ T).card * G.eigenvalueMultiplicity (distinctEigenvalues G x₀) :=
      (Finset.sum_le_sum hupper).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    have h2 : (I \ T).card * G.eigenvalueMultiplicity (distinctEigenvalues G x₀) ≤
        ∑ x ∈ T \ I, G.eigenvalueMultiplicity (distinctEigenvalues G x) := by
      rw [hdiff_card, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x hx ↦ hx₀_min x hx
    have hsplitI := sum_finset_sdiff_add_inter I T
      (fun i ↦ G.eigenvalueMultiplicity (distinctEigenvalues G i))
    have hsplitT := sum_finset_sdiff_add_inter T I
      (fun i ↦ G.eigenvalueMultiplicity (distinctEigenvalues G i))
    rw [Finset.inter_comm T I] at hsplitT; omega
  have htie_lt : ∑ i ∈ I, 2 ^ tieExp G i < ∑ i ∈ T, 2 ^ tieExp G i := by
    have hI_lt : ∑ i ∈ I \ T, 2 ^ tieExp G i < 2 ^ (numDistinctEigenvalues G - k) :=
      sum_tieExp_lt_of_bound G (I \ T) fun y hy ↦ by
        have hy_rk : k ≤ eigenRank G y := by
          simpa [T, topMultiplicityIndexSet_def] using (Finset.mem_sdiff.mp hy).2
        have hy_lt := eigenRank_lt G y; dsimp [tieExp]; omega
    obtain ⟨x₀, hx₀⟩ := hTdiff_non
    have hx₀_ge : 2 ^ (numDistinctEigenvalues G - k) ≤ ∑ i ∈ T \ I, 2 ^ tieExp G i := by
      have hx₀_rk : eigenRank G x₀ < k := by
        simpa [T, topMultiplicityIndexSet_def] using (Finset.mem_sdiff.mp hx₀).1
      have hx₀_lt := eigenRank_lt G x₀
      have hpow : 2 ^ (numDistinctEigenvalues G - k) ≤ 2 ^ tieExp G x₀ :=
        Nat.pow_le_pow_right (by decide) (by dsimp [tieExp]; omega)
      exact hpow.trans (Finset.single_le_sum (f := fun i ↦ 2 ^ tieExp G i)
        (fun _ _ ↦ Nat.zero_le _) hx₀)
    have hsplitI := sum_finset_sdiff_add_inter I T (fun i ↦ 2 ^ tieExp G i)
    have hsplitT := sum_finset_sdiff_add_inter T I (fun i ↦ 2 ^ tieExp G i)
    rw [hsplitI, hsplitT, Finset.inter_comm T I]
    exact Nat.add_lt_add_right (hI_lt.trans_le hx₀_ge) _
  rw [shannonSubsetScore_def, shannonSubsetScore_def]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hmult_le) htie_lt

/-- Finite search space of size-`k` eigenvalue index subsets `I` with nonzero
`monicSubsetTrace G I`. -/
@[nolint defsWithUnderscore]
noncomputable def shannonFeasibleIndexSets (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Finset (Finset (Fin (numDistinctEigenvalues G))) :=
  Finset.univ.filter fun I : Finset (Fin (numDistinctEigenvalues G)) ↦
    I.card = k ∧ monicSubsetTrace G I ≠ 0

/-- Definitional expansion of `shannonFeasibleIndexSets`. -/
theorem shannonFeasibleIndexSets_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    shannonFeasibleIndexSets G k =
      Finset.univ.filter fun I : Finset (Fin (numDistinctEigenvalues G)) ↦
        I.card = k ∧ monicSubsetTrace G I ≠ 0 := by
  rfl

/-- Membership characterization for `shannonFeasibleIndexSets`. -/
@[simp]
theorem mem_shannonFeasibleIndexSets_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {I : Finset (Fin (numDistinctEigenvalues G))} :
    I ∈ shannonFeasibleIndexSets G k ↔ I.card = k ∧ monicSubsetTrace G I ≠ 0 := by
  simp [shannonFeasibleIndexSets_def]

/-- Whenever `k ≤ numDistinctEigenvalues G - 1` on a nonempty graph, `shannonFeasibleIndexSets`
is nonempty. -/
theorem shannonFeasibleIndexSets_nonempty [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ numDistinctEigenvalues G - 1) :
    (shannonFeasibleIndexSets G k).Nonempty := by
  have hN := one_le_numDistinctEigenvalues G
  exact ⟨smallestEigenIndexSet G k, mem_shannonFeasibleIndexSets_iff.mpr
    ⟨card_smallestEigenIndexSet G (by omega),
      (monicSubsetTrace_smallestEigenIndexSet_pos G hk).ne'⟩⟩

/-- Greedy Shannon index set `I`: the feasible subset of size `k` with
`monicSubsetTrace G I ≠ 0` maximizing `∑ i ∈ I, m_i`, breaking ties by decreasing `(m_i, θ_i)`.
Defaults to `∅` when no feasible subset exists. -/
@[nolint defsWithUnderscore]
noncomputable def greedyShannonIndexSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Finset (Fin (numDistinctEigenvalues G)) :=
  if h : (shannonFeasibleIndexSets G k).Nonempty then
    Classical.choose (Finset.exists_max_image (shannonFeasibleIndexSets G k)
      (shannonSubsetScore G) h)
  else ∅

/-- Definitional expansion of `greedyShannonIndexSet`. -/
theorem greedyShannonIndexSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    greedyShannonIndexSet G k =
      if h : (shannonFeasibleIndexSets G k).Nonempty then
        Classical.choose (Finset.exists_max_image (shannonFeasibleIndexSets G k)
          (shannonSubsetScore G) h)
      else ∅ := by
  rfl

/-- Greedy Shannon polynomial `s_k(x) = (T_I)⁻¹ ∏_{i ∈ I} (x - θ_i)` where
`I = greedyShannonIndexSet G k`. Defaults to `0` when infeasible. -/
@[nolint defsWithUnderscore]
noncomputable def greedyShannonPoly (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℝ[X] :=
  if (shannonFeasibleIndexSets G k).Nonempty then
    let I := greedyShannonIndexSet G k
    Polynomial.C (monicSubsetTrace G I)⁻¹ * monicSubsetPoly G I
  else 0

/-- Definitional expansion of `greedyShannonPoly`. -/
theorem greedyShannonPoly_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    greedyShannonPoly G k =
      if (shannonFeasibleIndexSets G k).Nonempty then
        let I := greedyShannonIndexSet G k
        Polynomial.C (monicSubsetTrace G I)⁻¹ * monicSubsetPoly G I
      else 0 := by
  rfl

/-- Expansion of `greedyShannonPoly` when a feasible index set exists. -/
theorem greedyShannonPoly_eq_of_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : (shannonFeasibleIndexSets G k).Nonempty) :
    greedyShannonPoly G k =
      Polynomial.C (monicSubsetTrace G (greedyShannonIndexSet G k))⁻¹ *
        monicSubsetPoly G (greedyShannonIndexSet G k) := by
  rw [greedyShannonPoly_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Membership of `greedyShannonIndexSet G k` in `shannonFeasibleIndexSets G k`. -/
theorem greedyShannonIndexSet_mem {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : (shannonFeasibleIndexSets G k).Nonempty) :
    greedyShannonIndexSet G k ∈ shannonFeasibleIndexSets G k := by
  rw [greedyShannonIndexSet_def]; split_ifs
  exact (Classical.choose_spec (Finset.exists_max_image (shannonFeasibleIndexSets G k)
    (shannonSubsetScore G) h)).1

/-- Cardinality of `greedyShannonIndexSet G k` when `k ≤ numDistinctEigenvalues G - 1`. -/
theorem greedyShannonIndexSet_card [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ numDistinctEigenvalues G - 1) :
    (greedyShannonIndexSet G k).card = k :=
  (mem_shannonFeasibleIndexSets_iff.mp
    (greedyShannonIndexSet_mem (shannonFeasibleIndexSets_nonempty G hk))).1

/-- Trace nonvanishing `monicSubsetTrace G (greedyShannonIndexSet G k) ≠ 0`. -/
theorem monicSubsetTrace_greedyShannonIndexSet_ne_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ numDistinctEigenvalues G - 1) :
    monicSubsetTrace G (greedyShannonIndexSet G k) ≠ 0 :=
  (mem_shannonFeasibleIndexSets_iff.mp
    (greedyShannonIndexSet_mem (shannonFeasibleIndexSets_nonempty G hk))).2

/-- Characterization of `greedyShannonIndexSet G k` by maximizing `shannonSubsetScore`. -/
theorem greedyShannonIndexSet_eq_of_isMax {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {I₀ : Finset (Fin (numDistinctEigenvalues G))}
    (hI₀ : I₀.card = k ∧ monicSubsetTrace G I₀ ≠ 0)
    (hmax : ∀ I : Finset (Fin (numDistinctEigenvalues G)),
      I.card = k → monicSubsetTrace G I ≠ 0 →
      shannonSubsetScore G I ≤ shannonSubsetScore G I₀) :
    greedyShannonIndexSet G k = I₀ := by
  have hI₀_mem : I₀ ∈ shannonFeasibleIndexSets G k := mem_shannonFeasibleIndexSets_iff.mpr hI₀
  have hnon : (shannonFeasibleIndexSets G k).Nonempty := ⟨I₀, hI₀_mem⟩
  let I := greedyShannonIndexSet G k
  have hIm := mem_shannonFeasibleIndexSets_iff.mp (greedyShannonIndexSet_mem hnon)
  have h1 : shannonSubsetScore G I ≤ shannonSubsetScore G I₀ := hmax I hIm.1 hIm.2
  have h2 : shannonSubsetScore G I₀ ≤ shannonSubsetScore G I := by
    change shannonSubsetScore G I₀ ≤ shannonSubsetScore G (greedyShannonIndexSet G k)
    rw [greedyShannonIndexSet_def]; split_ifs
    exact (Classical.choose_spec (Finset.exists_max_image (shannonFeasibleIndexSets G k)
      (shannonSubsetScore G) hnon)).2 I₀ hI₀_mem
  exact shannonSubsetScore_injective G (le_antisymm h1 h2)

/-- When the top-`k` eigenvalues sorted by decreasing `(m_i, θ_i)` already have nonzero trace,
the greedy algorithm stops immediately and returns `topMultiplicityIndexSet G k`. -/
theorem greedyShannonIndexSet_eq_topMultiplicityIndexSet (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ numDistinctEigenvalues G)
    (hT : monicSubsetTrace G (topMultiplicityIndexSet G k) ≠ 0) :
    greedyShannonIndexSet G k = topMultiplicityIndexSet G k := by
  refine greedyShannonIndexSet_eq_of_isMax ⟨card_topMultiplicityIndexSet G hk, hT⟩ ?_
  intro I hcard _; by_cases hI : I = topMultiplicityIndexSet G k
  · rw [hI]
  · exact (shannonSubsetScore_lt_topMultiplicityIndexSet G hk hcard hI).le

/-- Formula for `greedyShannonPoly G k` when `topMultiplicityIndexSet G k` has nonzero trace. -/
theorem greedyShannonPoly_eq_topMultiplicityIndexSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ numDistinctEigenvalues G)
    (hT : monicSubsetTrace G (topMultiplicityIndexSet G k) ≠ 0) :
    greedyShannonPoly G k =
      Polynomial.C (monicSubsetTrace G (topMultiplicityIndexSet G k))⁻¹ *
        monicSubsetPoly G (topMultiplicityIndexSet G k) := by
  have hnon : (shannonFeasibleIndexSets G k).Nonempty :=
    ⟨topMultiplicityIndexSet G k, mem_shannonFeasibleIndexSets_iff.mpr
      ⟨card_topMultiplicityIndexSet G hk, hT⟩⟩
  rw [greedyShannonPoly_eq_of_nonempty hnon,
    greedyShannonIndexSet_eq_topMultiplicityIndexSet G hk hT]

/-- For `k ≤ numDistinctEigenvalues G - 1` on a nonempty graph, `greedyShannonPoly G k` solves
the MILP optimality problem `IsShannonPolynomial`. -/
theorem greedyShannonPoly_isShannonPolynomial [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ numDistinctEigenvalues G - 1) :
    IsShannonPolynomial G k (greedyShannonIndexSet G k) (greedyShannonPoly G k) := by
  have hnon := shannonFeasibleIndexSets_nonempty G hk
  let I := greedyShannonIndexSet G k
  obtain ⟨hI_card, hI_trace⟩ :=
    mem_shannonFeasibleIndexSets_iff.mp (greedyShannonIndexSet_mem hnon)
  have hs_eq := greedyShannonPoly_eq_of_nonempty hnon
  rw [isShannonPolynomial_def]
  refine ⟨?_, ?_⟩
  · rw [isShannonPolyFeasible_def]
    refine ⟨hI_card, ⟨(monicSubsetTrace G I)⁻¹, hs_eq⟩, ?_⟩
    rw [hs_eq, trace_C_mul_monicSubsetPoly, inv_mul_cancel₀ hI_trace]
  · intro I' s' hs'
    rw [isShannonPolyFeasible_def] at hs'
    obtain ⟨hI'_card, ⟨γ', rfl⟩, hI'_sum⟩ := hs'
    rw [trace_C_mul_monicSubsetPoly] at hI'_sum
    have hI'_ne : monicSubsetTrace G I' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hI'_sum; exact zero_ne_one hI'_sum
    have hmax : shannonSubsetScore G I' ≤ shannonSubsetScore G I := by
      change shannonSubsetScore G I' ≤ shannonSubsetScore G (greedyShannonIndexSet G k)
      rw [greedyShannonIndexSet_def]; split_ifs
      exact (Classical.choose_spec (Finset.exists_max_image (shannonFeasibleIndexSets G k)
        (shannonSubsetScore G) hnon)).2 I'
        (mem_shannonFeasibleIndexSets_iff.mpr ⟨hI'_card, hI'_ne⟩)
    exact sum_mult_le_of_shannonSubsetScore_le hmax

/-- Degree bound `s.natDegree ≤ k` for any `IsShannonPolyFeasible G k I s`. -/
theorem IsShannonPolyFeasible.natDegree_le {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {I : Finset (Fin (numDistinctEigenvalues G))} {s : ℝ[X]}
    (hs : IsShannonPolyFeasible G k I s) : s.natDegree ≤ k := by
  rw [isShannonPolyFeasible_def] at hs
  obtain ⟨hcard, ⟨γ, rfl⟩, _⟩ := hs
  exact ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_monicSubsetPoly_le G I)).trans_eq
    hcard

/-- Root characterization for any `IsShannonPolyFeasible G k I s`:
`s.eval (distinctEigenvalues G i) = 0 ↔ i ∈ I`. -/
theorem IsShannonPolyFeasible.eval_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {I : Finset (Fin (numDistinctEigenvalues G))} {s : ℝ[X]}
    (hs : IsShannonPolyFeasible G k I s) (i : Fin (numDistinctEigenvalues G)) :
    s.eval (distinctEigenvalues G i) = 0 ↔ i ∈ I := by
  rw [isShannonPolyFeasible_def] at hs
  obtain ⟨_, ⟨γ, rfl⟩, hsum⟩ := hs
  have hγ : γ ≠ 0 := fun h0 ↦ by subst h0; simp at hsum
  simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, hγ, false_or,
    eval_monicSubsetPoly, Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨j, hj, hij⟩ ↦ (distinctEigenvalues_injective G (sub_eq_zero.mp hij)) ▸ hj,
    fun hi ↦ ⟨i, hi, sub_self _⟩⟩

/-- Rank formula for any `IsShannonPolyFeasible G k I s`: both the filtered multiplicity sum and
`Fintype.card V - ∑ i ∈ I, m_i`. -/
theorem IsShannonPolyFeasible.rank_aeval_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {I : Finset (Fin (numDistinctEigenvalues G))} {s : ℝ[X]}
    (hs : IsShannonPolyFeasible G k I s) :
    (Polynomial.aeval (G.adjMatrix ℝ) s).rank =
        ∑ i ∈ Finset.univ.filter (fun i ↦ s.eval (distinctEigenvalues G i) ≠ 0),
          G.eigenvalueMultiplicity (distinctEigenvalues G i) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) s).rank =
        Fintype.card V - ∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i) := by
  have hfilt : (Finset.univ.filter fun i : Fin (numDistinctEigenvalues G) ↦
        s.eval (distinctEigenvalues G i) ≠ 0) = Finset.univ \ I := by
    ext i; simp [hs.eval_eq_zero_iff i]
  have hrank := rank_aeval_adjMatrix_eq_sum_filter G s
  refine ⟨hrank, ?_⟩
  rw [hrank, hfilt]
  have hsplit : ∑ i ∈ Finset.univ \ I, G.eigenvalueMultiplicity (distinctEigenvalues G i) +
      ∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i) =
      ∑ i : Fin (numDistinctEigenvalues G), G.eigenvalueMultiplicity (distinctEigenvalues G i) :=
    Finset.sum_sdiff (Finset.subset_univ I)
  rw [sum_eigenvalueMultiplicity_eq_card G] at hsplit; omega

/-- On a nonempty `k`-partially walk-regular graph `G`, any feasible Shannon polynomial `s` has
constant diagonal entry `1 / |V| ≠ 0`, so `s(A)` fits `G.graphPower k`. -/
theorem aeval_fitsGraph_of_isPartiallyWalkRegular_of_isShannonPolyFeasible [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsPartiallyWalkRegular k) {I : Finset (Fin (numDistinctEigenvalues G))} {s : ℝ[X]}
    (hs : IsShannonPolyFeasible G k I s) :
    (∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) s) u u = 1 / (Fintype.card V : ℝ)) ∧
      (∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) s) u u ≠ 0) ∧
      FitsGraph (G.graphPower k) (Polynomial.aeval (G.adjMatrix ℝ) s) := by
  have hdiag : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) s) u u = 1 / (Fintype.card V : ℝ) := by
    intro u
    rw [hG.aeval_apply_diag_eq_sum_eval_div hs.natDegree_le u,
      ← G.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues s,
      ← sum_eigenvalueMultiplicity_mul_eval_eq_trace G s,
      (isShannonPolyFeasible_def _ _ _ _).mp hs |>.2.2]
  have hne : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) s) u u ≠ 0 := fun u ↦ by
    rw [hdiag u]; exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact ⟨hdiag, hne, aeval_adjMatrix_fitsGraph_graphPower hs.natDegree_le hne⟩

/-- **Repaired Shannon polynomial bound**: for any nonempty `k`-partially walk-regular graph `G`
and any `k`-feasible Shannon polynomial `s` with root index set `I`,
`Θ(G^k) ≤ rank(s(A)) = ∑_{s(θ_i) ≠ 0} m_i = |V| - ∑_{i ∈ I} m_i`. -/
theorem shannonCapacity_graphPower_le_of_isShannonPolyFeasible [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k)
    {I : Finset (Fin (numDistinctEigenvalues G))} {s : ℝ[X]}
    (hs : IsShannonPolyFeasible G k I s) :
    (G.graphPower k).shannonCapacity ≤ ((Polynomial.aeval (G.adjMatrix ℝ) s).rank : ℝ) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) s).rank =
        ∑ i ∈ Finset.univ.filter (fun i ↦ s.eval (distinctEigenvalues G i) ≠ 0),
          G.eigenvalueMultiplicity (distinctEigenvalues G i) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) s).rank =
        Fintype.card V - ∑ i ∈ I, G.eigenvalueMultiplicity (distinctEigenvalues G i) := by
  have hfit := (aeval_fitsGraph_of_isPartiallyWalkRegular_of_isShannonPolyFeasible hG hs).2.2
  exact ⟨shannonCapacity_le_rank_of_fitsGraph hfit, hs.rank_aeval_adjMatrix.1,
    hs.rank_aeval_adjMatrix.2⟩

/-- Specialization of the repaired Shannon polynomial bound to `greedyShannonPoly G k`. -/
theorem shannonCapacity_graphPower_le_greedyShannonPoly [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsPartiallyWalkRegular k) (hk : k ≤ numDistinctEigenvalues G - 1) :
    (G.graphPower k).shannonCapacity ≤
        ((Polynomial.aeval (G.adjMatrix ℝ) (greedyShannonPoly G k)).rank : ℝ) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) (greedyShannonPoly G k)).rank =
        ∑ i ∈ Finset.univ.filter (fun i ↦
            (greedyShannonPoly G k).eval (distinctEigenvalues G i) ≠ 0),
          G.eigenvalueMultiplicity (distinctEigenvalues G i) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) (greedyShannonPoly G k)).rank =
        Fintype.card V -
          ∑ i ∈ greedyShannonIndexSet G k, G.eigenvalueMultiplicity (distinctEigenvalues G i) :=
  shannonCapacity_graphPower_le_of_isShannonPolyFeasible hG
    ((isShannonPolynomial_def G k _ _).mp (greedyShannonPoly_isShannonPolynomial G hk)).1

end ShannonPolynomials

/-! ### 4. Strongly Regular Graphs and Elliptic Quadric `PG(5, q)` Family -/

section StronglyRegularRank

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma fitsGraph_adjMatrix_sub_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℝ} (hr : r ≠ 0) :
    FitsGraph G (G.adjMatrix ℝ - r • (1 : Matrix V V ℝ)) := by
  rw [fitsGraph_def]
  refine ⟨fun u ↦ ?_, fun u v hne hnadj ↦ ?_⟩
  · simp [SimpleGraph.adjMatrix_apply, neg_ne_zero.mpr hr]
  · simp [SimpleGraph.adjMatrix_apply, hne, hnadj]

/-- For any strongly regular graph `G.IsSRGWith n k ℓ μ` with `0 < μ` and `k + 1 < n`,
`haemersMinRank ℝ G ≤ 1 + m(θ)`, unconditionally via `A - τ I`. -/
theorem isSRGWith_haemersMinRank_le_theta {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    haemersMinRank ℝ G ≤ 1 + G.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ) := by
  have htau_lt := (hG.hasThreeEigenvalues hμ hkn).θ₂_le_neg_sqrt_two
  have htau_ne : SimpleGraph.srgEigNeg k ℓ μ ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
    linarith
  have hrank : (G.adjMatrix ℝ - SimpleGraph.srgEigNeg k ℓ μ • (1 : Matrix V V ℝ)).rank =
      1 + G.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ) := by
    rw [rank_adjMatrix_sub_smul, hG.card]
    have hsum := hG.sum_eigenvalueMultiplicity hμ hkn; omega
  exact hrank ▸ haemersMinRank_le_rank (fitsGraph_adjMatrix_sub_smul G htau_ne)

/-- When additionally `μ < k` (`srgEigPos k ℓ μ ≠ 0`), `A - θ I` also fits `G`, giving
`haemersMinRank ℝ G ≤ 1 + m(τ)`. -/
theorem isSRGWith_haemersMinRank_le_tau {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) (hμk : μ < k) :
    haemersMinRank ℝ G ≤ 1 + G.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ) := by
  have hprod := SimpleGraph.srgEigPos_mul_srgEigNeg (hG.srgDiscriminant_pos hμ hkn).le
  have hμk_real : (μ : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hμk
  have htheta_ne : SimpleGraph.srgEigPos k ℓ μ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod; linarith
  have hrank : (G.adjMatrix ℝ - SimpleGraph.srgEigPos k ℓ μ • (1 : Matrix V V ℝ)).rank =
      1 + G.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ) := by
    rw [rank_adjMatrix_sub_smul, hG.card]
    have hsum := hG.sum_eigenvalueMultiplicity hμ hkn; omega
  exact hrank ▸ haemersMinRank_le_rank (fitsGraph_adjMatrix_sub_smul G htheta_ne)

/-- Haemers' bound `haemersMinRank ℝ G ≤ min (1 + m(θ)) (1 + m(τ))` for strongly regular graphs
with `0 < μ < k` and `k + 1 < n`. -/
theorem isSRGWith_haemersMinRank_le_min {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) (hμk : μ < k) :
    haemersMinRank ℝ G ≤
      min (1 + G.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ))
        (1 + G.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ)) :=
  le_min (isSRGWith_haemersMinRank_le_theta hG hμ hkn)
    (isSRGWith_haemersMinRank_le_tau hG hμ hkn hμk)

/-- Discriminant of the elliptic quadric `PG(5, q)` strongly regular parameters. -/
theorem srgDiscriminant_ellipticQuadric {q : ℕ} (hq : 1 ≤ q) :
    SimpleGraph.srgDiscriminant (q * (q ^ 2 + 1)) (q - 1) (q ^ 2 + 1) =
      ((q ^ 2 + q : ℕ) : ℝ) ^ 2 := by
  rw [SimpleGraph.srgDiscriminant_def]
  have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  push_cast; rw [hq_cast]; ring

/-- Larger non-principal eigenvalue `θ = q - 1` of the elliptic quadric `PG(5, q)` SRG family. -/
theorem srgEigPos_ellipticQuadric {q : ℕ} (hq : 1 ≤ q) :
    SimpleGraph.srgEigPos (q * (q ^ 2 + 1)) (q - 1) (q ^ 2 + 1) = (q : ℝ) - 1 := by
  rw [SimpleGraph.srgEigPos_def, srgDiscriminant_ellipticQuadric hq,
    Real.sqrt_sq (Nat.cast_nonneg _)]
  have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  push_cast; rw [hq_cast]; ring

/-- Smaller non-principal eigenvalue `τ = -(q^2 + 1)` of the elliptic quadric `PG(5, q)` SRG
family. -/
theorem srgEigNeg_ellipticQuadric {q : ℕ} (hq : 1 ≤ q) :
    SimpleGraph.srgEigNeg (q * (q ^ 2 + 1)) (q - 1) (q ^ 2 + 1) = -((q : ℝ) ^ 2 + 1) := by
  rw [SimpleGraph.srgEigNeg_def, srgDiscriminant_ellipticQuadric hq,
    Real.sqrt_sq (Nat.cast_nonneg _)]
  have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  push_cast; rw [hq_cast]; ring

private lemma ellipticQuadric_deg_lt {q : ℕ} (hq : 2 ≤ q) :
    q * (q ^ 2 + 1) + 1 < (q ^ 3 + 1) * (q + 1) := by
  have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
  linarith [show (q ^ 3 + 1) * (q + 1) = q * (q ^ 2 + 1) + 1 + q ^ 4 by ring]

/-- Multiplicity `m(-(q^2 + 1)) = q * (q^2 - q + 1)` for any SRG with the elliptic quadric
`PG(5, q)` parameters (`2 ≤ q`). -/
theorem eigenvalueMultiplicity_ellipticQuadric_neg {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hq : 2 ≤ q)
    (hG : G.IsSRGWith ((q ^ 3 + 1) * (q + 1)) (q * (q ^ 2 + 1)) (q - 1) (q ^ 2 + 1)) :
    G.eigenvalueMultiplicity (-((q : ℝ) ^ 2 + 1)) = q * (q ^ 2 - q + 1) := by
  have hm :=
    hG.eigenvalueMultiplicity_srgEigNeg_eq_div (Nat.succ_pos _) (ellipticQuadric_deg_lt hq)
  rw [srgEigPos_ellipticQuadric (by omega), srgEigNeg_ellipticQuadric (by omega)] at hm
  have hden : ((q : ℝ) - 1 - -((q : ℝ) ^ 2 + 1)) ≠ 0 := by
    have hpos : (0 : ℝ) < (q : ℝ) ^ 2 + (q : ℝ) := by positivity
    linarith
  have hmul_eq : (G.eigenvalueMultiplicity (-((q : ℝ) ^ 2 + 1)) : ℝ) =
      ((q * (q ^ 2 - q + 1) : ℕ) : ℝ) := by
    have hsub : ((q ^ 2 - q : ℕ) : ℝ) = (q : ℝ) ^ 2 - (q : ℝ) := by
      rw [Nat.cast_sub (by nlinarith : q ≤ q ^ 2), Nat.cast_pow]
    rw [hm, div_eq_iff hden]; push_cast; rw [hsub]; ring
  exact_mod_cast hmul_eq

/-- Hoffman ratio bound `q^3 + 1` for the elliptic quadric `PG(5, q)` SRG parameters. -/
theorem hoffmanRatioBound_ellipticQuadric (q : ℕ) :
    hoffmanRatioBound ((q ^ 3 + 1) * (q + 1)) (q * (q ^ 2 + 1)) (-((q : ℝ) ^ 2 + 1)) =
      (q : ℝ) ^ 3 + 1 := by
  rw [hoffmanRatioBound_def]; push_cast
  have hden : (q : ℝ) * ((q : ℝ) ^ 2 + 1) - -((q : ℝ) ^ 2 + 1) ≠ 0 := by
    have hpos : (0 : ℝ) < ((q : ℝ) + 1) * ((q : ℝ) ^ 2 + 1) := by positivity
    linarith
  rw [div_eq_iff hden]; ring

omit [DecidableEq V] in
/-- **Haemers elliptic quadric `PG(5, q)` SRG theorem**: for `q ≥ 2`, any strongly regular graph
with parameters `((q^3 + 1)(q + 1), q(q^2 + 1); q - 1, q^2 + 1)` satisfies
`haemersMinRank ℝ G ≤ 1 + q * (q^2 - q + 1) < q^3 + 1 = hoffmanRatioBound`. -/
theorem ellipticQuadric_haemersMinRank_lt_hoffman {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hq : 2 ≤ q)
    (hG : G.IsSRGWith ((q ^ 3 + 1) * (q + 1)) (q * (q ^ 2 + 1)) (q - 1) (q ^ 2 + 1)) :
    haemersMinRank ℝ G ≤ 1 + q * (q ^ 2 - q + 1) ∧
      1 + q * (q ^ 2 - q + 1) < q ^ 3 + 1 ∧
      ((1 + q * (q ^ 2 - q + 1) : ℕ) : ℝ) <
        hoffmanRatioBound ((q ^ 3 + 1) * (q + 1)) (q * (q ^ 2 + 1)) (-((q : ℝ) ^ 2 + 1)) := by
  have hrank : haemersMinRank ℝ G ≤ 1 + q * (q ^ 2 - q + 1) := by
    classical
    have hle := isSRGWith_haemersMinRank_le_tau hG (Nat.succ_pos _)
      (ellipticQuadric_deg_lt hq) (by nlinarith)
    rwa [srgEigNeg_ellipticQuadric (by omega),
      eigenvalueMultiplicity_ellipticQuadric_neg hq hG] at hle
  have hlt : 1 + q * (q ^ 2 - q + 1) < q ^ 3 + 1 := by
    zify [show q ≤ q ^ 2 by nlinarith]; nlinarith
  have hlt_real : ((1 + q * (q ^ 2 - q + 1) : ℕ) : ℝ) <
      hoffmanRatioBound ((q ^ 3 + 1) * (q + 1)) (q * (q ^ 2 + 1)) (-((q : ℝ) ^ 2 + 1)) := by
    rw [hoffmanRatioBound_ellipticQuadric]; exact_mod_cast hlt
  exact ⟨hrank, hlt, hlt_real⟩

end StronglyRegularRank

end Papers.arxiv_2510_16151
