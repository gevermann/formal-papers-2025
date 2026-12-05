module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas, Sadok
   Kallel, "Constrained polynomial roots and a modulated approach to Schur stability",
   arXiv:2503.11252, https://arxiv.org/abs/2503.11252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11252.Algorithm
public import Papers.arxiv_2503_11252.DegreeTwo
public import Papers.arxiv_2503_11252.Errata

/-!
# Semialgebraic Taylor Filtration of the Schur Coefficient Locus (`arXiv:2503.11252`, Section 7)

Formalization of Section 7 (`\label{stratification}`, Definition 7.1, `\eqref{filtration}`, lines
1128–1162) of Ziyad AlSharawi, Jose S. Cánovas, and Sadok Kallel, *"Constrained polynomial roots
and a modulated approach to Schur stability"* (`arXiv:2503.11252v1`, `RevisedV4.tex`), proved under
standard Lean axioms:

1. **Bounded-degree semialgebraic sets (`\label{stratification}`, line 1141 & Definition 7.1)**:
   closure API for `IsBoundedDegreeSemialgebraic` (degree monotonicity, implication to
   `TauCeti.IsSemialgebraic`, set-algebra closure, and the non-uniqueness identity
   `{α : Fin 1 → ℝ | α 0 ^ 2 < 1} = {α : Fin 1 → ℝ | -1 < α 0 ∧ α 0 < 1}` showing degree $2$
   and degree $1$ descriptions of the same semialgebraic set).
2. **Iterative $\ell_1$ strata and Taylor filtration**:
   `l1Stratum n k` ($S_k = \{a \in \mathbb{R}^n \mid \sum_r |\mathrm{iterCoeffs}\,a\,k\,r| < 1\}$),
   `taylorFiltration n k` ($F_k = \bigcup_{m \le k} S_m$), explicit multivariate polynomials
   `iterCoeffMvPoly n k r` with `eval a (iterCoeffMvPoly n k r) = iterCoeffs a k r` and
   `totalDegree ≤ k + 1`, bounded-degree semialgebraicity `isBoundedDegreeSemialgebraic_l1Stratum`
   and `isBoundedDegreeSemialgebraic_taylorFiltration` (of degree $\le k + 1$, resolving the
   degree-$0$ index offset at $k = 0$), and `TauCeti.IsSemialgebraic` for every stratum and
   filtration term.
3. **Filtration inclusion, quadratic specialization, and convergence (`line 1155`)**:
   monotonicity `taylorFiltration_mono`, inclusion `taylorFiltration_subset_coeffLocus`, exact
   equivalence `l1Stratum_two_eq_degTwoRegion` with explicit closed-form $n = 2$ strata
   $S_0, S_1, S_2$, and complete exhaustion of the Schur locus
   `iUnion_taylorFiltration_eq_coeffLocus` ($\bigcup_k F_k = \mathcal{C}_n(\mathbb{D})$), resolving
   the question posed on line 1155 of `RevisedV4.tex`.

## Main declarations

- `Papers.arxiv_2503_11252.IsBoundedDegreeSemialgebraic.mono`,
  `Papers.arxiv_2503_11252.IsBoundedDegreeSemialgebraic.isSemialgebraic`,
  `Papers.arxiv_2503_11252.square_lt_one_eq_Ioo_fin_one`
- `Papers.arxiv_2503_11252.l1Stratum`, `Papers.arxiv_2503_11252.taylorFiltration`
- `Papers.arxiv_2503_11252.iterCoeffMvPoly`,
  `Papers.arxiv_2503_11252.eval_iterCoeffMvPoly`,
  `Papers.arxiv_2503_11252.totalDegree_iterCoeffMvPoly_le`
- `Papers.arxiv_2503_11252.isBoundedDegreeSemialgebraic_l1Stratum`,
  `Papers.arxiv_2503_11252.isBoundedDegreeSemialgebraic_taylorFiltration`,
  `Papers.arxiv_2503_11252.isSemialgebraic_l1Stratum`,
  `Papers.arxiv_2503_11252.isSemialgebraic_taylorFiltration`
- `Papers.arxiv_2503_11252.taylorFiltration_mono`,
  `Papers.arxiv_2503_11252.taylorFiltration_subset_coeffLocus`,
  `Papers.arxiv_2503_11252.l1Stratum_two_eq_degTwoRegion`,
  `Papers.arxiv_2503_11252.l1Stratum_two_zero`,
  `Papers.arxiv_2503_11252.l1Stratum_two_one`,
  `Papers.arxiv_2503_11252.l1Stratum_two_two`,
  `Papers.arxiv_2503_11252.iUnion_taylorFiltration_eq_coeffLocus`

## Source correspondence

Corresponds to `RevisedV4.tex` (`arXiv:2503.11252v1`), Section 7
(`\label{stratification}`, lines 1128–1162).

## Formalization Notes

In `RevisedV4.tex` Section 7 (Definition 7.1 and lines 1143–1149), $F_0 = S_0$ is defined by the
degree-$1$ linear inequalities $\|p\|_1 < 2$, whereas polynomials of total degree $\le 0$ generate
only $\emptyset$ and $\mathbb{R}^n$ (`Papers.arxiv_2503_11252.Errata`). Here every $F_k$ is
proved bounded-degree semialgebraic of total degree $\le k + 1$, and the open question on line 1155
($F_\infty = \mathcal{C}_n(\mathbb{D})$) is proved in `iUnion_taylorFiltration_eq_coeffLocus`.
-/

public section

namespace Papers.arxiv_2503_11252

/-! ### 1. Bounded-Degree Semialgebraic Closure API -/

/-- Degree monotonicity of `IsBoundedDegreeSemialgebraic`: if `s` is defined by polynomials of
total degree $\le k$ and `k ≤ k'`, then `s` is defined by polynomials of total degree $\le k'$. -/
theorem IsBoundedDegreeSemialgebraic.mono {n k k' : ℕ} (hk : k ≤ k') {s : Set (Fin n → ℝ)}
    (hs : IsBoundedDegreeSemialgebraic n k s) :
    IsBoundedDegreeSemialgebraic n k' s := by
  rw [isBoundedDegreeSemialgebraic_iff] at hs ⊢
  refine MeasureTheory.generateSetAlgebra_mono ?_ hs
  rintro u (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact Or.inl ⟨p, hp.trans hk, rfl⟩
  · exact Or.inr ⟨p, hp.trans hk, rfl⟩

/-- Every bounded-degree semialgebraic set is semialgebraic (`TauCeti.IsSemialgebraic`). -/
theorem IsBoundedDegreeSemialgebraic.isSemialgebraic {n k : ℕ} {s : Set (Fin n → ℝ)}
    (hs : IsBoundedDegreeSemialgebraic n k s) : TauCeti.IsSemialgebraic s := by
  rw [isBoundedDegreeSemialgebraic_iff] at hs
  rw [TauCeti.isSemialgebraic_def]
  refine MeasureTheory.generateSetAlgebra_mono ?_ hs
  rintro u (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩)
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨p, rfl⟩

/-- The bounded-degree semialgebraic collection `IsBoundedDegreeSemialgebraic n k` forms a set
algebra (`MeasureTheory.IsSetAlgebra`). -/
theorem isSetAlgebra_isBoundedDegreeSemialgebraic (n k : ℕ) :
    MeasureTheory.IsSetAlgebra {s : Set (Fin n → ℝ) | IsBoundedDegreeSemialgebraic n k s} := by
  have heq : {s : Set (Fin n → ℝ) | IsBoundedDegreeSemialgebraic n k s} =
      MeasureTheory.generateSetAlgebra
        ({u : Set (Fin n → ℝ) | ∃ p : MvPolynomial (Fin n) ℝ,
            p.totalDegree ≤ k ∧ u = {x | MvPolynomial.eval x p = 0}} ∪
          {u : Set (Fin n → ℝ) | ∃ p : MvPolynomial (Fin n) ℝ,
            p.totalDegree ≤ k ∧ u = {x | 0 < MvPolynomial.eval x p}}) := by
    ext s
    rw [Set.mem_ofPred_eq, isBoundedDegreeSemialgebraic_iff]
  rw [heq]
  exact MeasureTheory.isSetAlgebra_generateSetAlgebra

/-- The empty set belongs to `IsBoundedDegreeSemialgebraic n k`. -/
theorem isBoundedDegreeSemialgebraic_empty (n k : ℕ) :
    IsBoundedDegreeSemialgebraic n k ∅ :=
  (isSetAlgebra_isBoundedDegreeSemialgebraic n k).empty_mem

/-- The full space `Set.univ` belongs to `IsBoundedDegreeSemialgebraic n k`. -/
theorem isBoundedDegreeSemialgebraic_univ (n k : ℕ) :
    IsBoundedDegreeSemialgebraic n k Set.univ :=
  (isSetAlgebra_isBoundedDegreeSemialgebraic n k).univ_mem

/-- Complements preserve `IsBoundedDegreeSemialgebraic n k`. -/
theorem IsBoundedDegreeSemialgebraic.compl {n k : ℕ} {s : Set (Fin n → ℝ)}
    (hs : IsBoundedDegreeSemialgebraic n k s) :
    IsBoundedDegreeSemialgebraic n k sᶜ :=
  (isSetAlgebra_isBoundedDegreeSemialgebraic n k).compl_mem hs

/-- Unions preserve `IsBoundedDegreeSemialgebraic n k`. -/
theorem IsBoundedDegreeSemialgebraic.union {n k : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : IsBoundedDegreeSemialgebraic n k s) (ht : IsBoundedDegreeSemialgebraic n k t) :
    IsBoundedDegreeSemialgebraic n k (s ∪ t) :=
  (isSetAlgebra_isBoundedDegreeSemialgebraic n k).union_mem hs ht

/-- Intersections preserve `IsBoundedDegreeSemialgebraic n k`. -/
theorem IsBoundedDegreeSemialgebraic.inter {n k : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : IsBoundedDegreeSemialgebraic n k s) (ht : IsBoundedDegreeSemialgebraic n k t) :
    IsBoundedDegreeSemialgebraic n k (s ∩ t) :=
  (isSetAlgebra_isBoundedDegreeSemialgebraic n k).inter_mem hs ht

/-- Finite unions preserve `IsBoundedDegreeSemialgebraic n k`. -/
theorem IsBoundedDegreeSemialgebraic.biUnion {n k : ℕ} {ι : Type*} (S : Finset ι)
    {s : ι → Set (Fin n → ℝ)} (hs : ∀ i ∈ S, IsBoundedDegreeSemialgebraic n k (s i)) :
    IsBoundedDegreeSemialgebraic n k (⋃ i ∈ S, s i) :=
  (isSetAlgebra_isBoundedDegreeSemialgebraic n k).biUnion_mem S hs

/-- Finite intersections preserve `IsBoundedDegreeSemialgebraic n k`. -/
theorem IsBoundedDegreeSemialgebraic.biInter {n k : ℕ} {ι : Type*} (S : Finset ι)
    {s : ι → Set (Fin n → ℝ)} (hs : ∀ i ∈ S, IsBoundedDegreeSemialgebraic n k (s i)) :
    IsBoundedDegreeSemialgebraic n k (⋂ i ∈ S, s i) :=
  (isSetAlgebra_isBoundedDegreeSemialgebraic n k).biInter_mem S hs

private theorem isBoundedDegreeSemialgebraic_eval_pos {n k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ k) :
    IsBoundedDegreeSemialgebraic n k {x : Fin n → ℝ | 0 < MvPolynomial.eval x p} := by
  rw [isBoundedDegreeSemialgebraic_iff]
  exact MeasureTheory.self_subset_generateSetAlgebra (Or.inr ⟨p, hp, rfl⟩)

private theorem isBoundedDegreeSemialgebraic_eval_lt {n k : ℕ}
    (p q : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k) (hq : q.totalDegree ≤ k) :
    IsBoundedDegreeSemialgebraic n k
      {x : Fin n → ℝ | MvPolynomial.eval x p < MvPolynomial.eval x q} := by
  have heq : {x : Fin n → ℝ | MvPolynomial.eval x p < MvPolynomial.eval x q} =
      {x : Fin n → ℝ | 0 < MvPolynomial.eval x (q - p)} := by
    ext x
    simp [sub_pos]
  rw [heq]
  have hdeg : (q - p).totalDegree ≤ k := by
    rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add q (-p)).trans
      (max_le hq ((MvPolynomial.totalDegree_neg p).le.trans hp))
  exact isBoundedDegreeSemialgebraic_eval_pos (q - p) hdeg

private theorem isBoundedDegreeSemialgebraic_eval_le {n k : ℕ}
    (p q : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k) (hq : q.totalDegree ≤ k) :
    IsBoundedDegreeSemialgebraic n k
      {x : Fin n → ℝ | MvPolynomial.eval x p ≤ MvPolynomial.eval x q} := by
  have heq : {x : Fin n → ℝ | MvPolynomial.eval x p ≤ MvPolynomial.eval x q} =
      ({x : Fin n → ℝ | MvPolynomial.eval x q < MvPolynomial.eval x p})ᶜ := by
    ext x
    simp
  rw [heq]
  exact (isBoundedDegreeSemialgebraic_eval_lt q p hq hp).compl

/-- Example illustrating degree non-uniqueness (`RevisedV4.tex`, line 1141): the quadratic set
`{α : Fin 1 → ℝ | α 0 ^ 2 < 1}` equals the linear interval `{α : Fin 1 → ℝ | -1 < α 0 ∧ α 0 < 1}`,
and is therefore bounded-degree semialgebraic of degree $1$ (and $2$). -/
theorem square_lt_one_eq_Ioo_fin_one :
    {α : Fin 1 → ℝ | α 0 ^ 2 < 1} = {α : Fin 1 → ℝ | -1 < α 0 ∧ α 0 < 1} ∧
      IsBoundedDegreeSemialgebraic 1 1 {α : Fin 1 → ℝ | α 0 ^ 2 < 1} := by
  have heq : {α : Fin 1 → ℝ | α 0 ^ 2 < 1} = {α : Fin 1 → ℝ | -1 < α 0 ∧ α 0 < 1} := by
    ext α
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have hsq : |α 0| ^ 2 < 1 := by simpa [sq_abs] using h
      have habs : |α 0| < 1 := by nlinarith [abs_nonneg (α 0)]
      exact abs_lt.mp habs
    · rintro ⟨h1, h2⟩
      have habs : |α 0| < 1 := abs_lt.mpr ⟨h1, h2⟩
      have hsq : |α 0| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg (α 0)]
      simpa [sq_abs] using hsq
  refine ⟨heq, ?_⟩
  rw [heq]
  have hinter : {α : Fin 1 → ℝ | -1 < α 0 ∧ α 0 < 1} =
      {α : Fin 1 → ℝ | MvPolynomial.eval α (-1 : MvPolynomial (Fin 1) ℝ) <
        MvPolynomial.eval α (MvPolynomial.X 0)} ∩
      {α : Fin 1 → ℝ | MvPolynomial.eval α (MvPolynomial.X 0) <
        MvPolynomial.eval α (1 : MvPolynomial (Fin 1) ℝ)} := by
    ext α
    simp
  rw [hinter]
  have hx : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_X]
  have hm1 : (-1 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_one]
    exact Nat.zero_le 1
  have h1 : (1 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_one]
    exact Nat.zero_le 1
  exact (isBoundedDegreeSemialgebraic_eval_lt _ _ hm1 hx).inter
    (isBoundedDegreeSemialgebraic_eval_lt _ _ hx h1)

/-! ### 2. Iterative $\ell_1$ Strata and Semialgebraic Taylor Filtration -/

/-- The step-`k` $\ell_1$-stratum $S_k \subseteq \mathbb{R}^n$ of monic real polynomials
whose `k`-step companion-iterated coefficients satisfy $\sum_r |\mathrm{iterCoeffs}\,a\,k\,r| < 1$.
-/
def l1Stratum (n k : ℕ) : Set (Fin n → ℝ) :=
  {a : Fin n → ℝ | ∑ r : Fin n, |iterCoeffs a k r| < 1}

theorem l1Stratum_def (n k : ℕ) :
    l1Stratum n k = {a : Fin n → ℝ | ∑ r : Fin n, |iterCoeffs a k r| < 1} := by rfl

@[simp, grind =] theorem mem_l1Stratum_iff {n k : ℕ} {a : Fin n → ℝ} :
    a ∈ l1Stratum n k ↔ ∑ r : Fin n, |iterCoeffs a k r| < 1 := by rfl

/-- The `k`-th term $F_k = \bigcup_{m \le k} S_m$ of the semialgebraic Taylor filtration
associated with `l1Stratum`. -/
def taylorFiltration (n k : ℕ) : Set (Fin n → ℝ) :=
  ⋃ m ≤ k, l1Stratum n m

theorem taylorFiltration_def (n k : ℕ) :
    taylorFiltration n k = ⋃ m ≤ k, l1Stratum n m := by rfl

@[simp, grind =] theorem mem_taylorFiltration_iff {n k : ℕ} {a : Fin n → ℝ} :
    a ∈ taylorFiltration n k ↔ ∃ m ≤ k, a ∈ l1Stratum n m := by
  simp [taylorFiltration_def]

/-- Symbolic multivariate polynomial `iterCoeffMvPoly n k r ∈ ℝ[a_0, ..., a_{n-1}]` whose
evaluation at `a : Fin n → ℝ` computes `iterCoeffs a k r`. -/
noncomputable def iterCoeffMvPoly : (n : ℕ) → ℕ → Fin n → MvPolynomial (Fin n) ℝ
  | _, 0, r => -MvPolynomial.X r
  | n, k + 1, r =>
      match n with
      | 0 => Fin.elim0 r
      | d + 1 =>
          (if h : 0 < r.1 then iterCoeffMvPoly (d + 1) k ⟨r.1 - 1, by omega⟩ else 0) -
            MvPolynomial.X r * iterCoeffMvPoly (d + 1) k (Fin.last d)

theorem iterCoeffMvPoly_zero (n : ℕ) (r : Fin n) :
    iterCoeffMvPoly n 0 r = -MvPolynomial.X r := by rfl

theorem iterCoeffMvPoly_succ (d k : ℕ) (r : Fin (d + 1)) :
    iterCoeffMvPoly (d + 1) (k + 1) r =
      (if h : 0 < r.1 then iterCoeffMvPoly (d + 1) k ⟨r.1 - 1, by omega⟩ else 0) -
        MvPolynomial.X r * iterCoeffMvPoly (d + 1) k (Fin.last d) := by rfl

/-- Evaluation of `iterCoeffMvPoly n k r` at `a : Fin n → ℝ` equals `iterCoeffs a k r`. -/
theorem eval_iterCoeffMvPoly {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (r : Fin n) :
    MvPolynomial.eval a (iterCoeffMvPoly n k r) = iterCoeffs a k r := by
  induction k generalizing r with
  | zero =>
    rw [iterCoeffMvPoly_zero, map_neg, MvPolynomial.eval_X, iterCoeffs_zero]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 r
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [iterCoeffMvPoly_succ, iterCoeffs_succ_apply, map_sub, map_mul, MvPolynomial.eval_X,
        ih (Fin.last d)]
      by_cases hr : 0 < r.1
      · simp [hr, ih]
      · simp [hr]

/-- Total degree of `iterCoeffMvPoly n k r` is at most `k + 1`. -/
theorem totalDegree_iterCoeffMvPoly_le {n : ℕ} (k : ℕ) (r : Fin n) :
    (iterCoeffMvPoly n k r).totalDegree ≤ k + 1 := by
  induction k generalizing r with
  | zero =>
    rw [iterCoeffMvPoly_zero, MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 r
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [iterCoeffMvPoly_succ, sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · by_cases hr : 0 < r.1
        · simp only [hr, ↓reduceDIte]
          exact (ih _).trans (Nat.le_succ _)
        · simp [hr]
      · rw [MvPolynomial.totalDegree_neg]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]
        have hlast : (iterCoeffMvPoly (d + 1) k (Fin.last d)).totalDegree ≤ k + 1 :=
          ih (Fin.last d)
        omega

/-- Each $\ell_1$ stratum `l1Stratum n k` is bounded-degree semialgebraic of total degree at most
`k + 1` (resolving absolute values into the $2^n$ sign orthants `Fin n → Bool`). -/
theorem isBoundedDegreeSemialgebraic_l1Stratum (n k : ℕ) :
    IsBoundedDegreeSemialgebraic n (k + 1) (l1Stratum n k) := by
  have heq : l1Stratum n k =
      ⋃ s ∈ (Finset.univ : Finset (Fin n → Bool)),
        ((⋂ r ∈ (Finset.univ : Finset (Fin n)),
          if s r then {a : Fin n → ℝ | 0 ≤ MvPolynomial.eval a (iterCoeffMvPoly n k r)}
          else {a : Fin n → ℝ | MvPolynomial.eval a (iterCoeffMvPoly n k r) ≤ 0}) ∩
        {a : Fin n → ℝ |
          MvPolynomial.eval a
            (∑ r : Fin n, if s r then iterCoeffMvPoly n k r else -iterCoeffMvPoly n k r) <
          MvPolynomial.eval a (1 : MvPolynomial (Fin n) ℝ)}) := by
    ext a
    simp only [mem_l1Stratum_iff, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, map_sum, map_one, exists_true_left, true_implies]
    constructor
    · intro ha
      refine ⟨fun r ↦ decide (0 ≤ iterCoeffs a k r), fun r ↦ ?_, ?_⟩
      · by_cases hr : 0 ≤ iterCoeffs a k r
        · simp [hr, eval_iterCoeffMvPoly]
        · simp [hr, eval_iterCoeffMvPoly, le_of_not_ge hr]
      · refine lt_of_eq_of_lt (Finset.sum_congr rfl fun r _ ↦ ?_) ha
        by_cases hr : 0 ≤ iterCoeffs a k r
        · simp only [hr, decide_true, ↓reduceIte, eval_iterCoeffMvPoly]
          exact (abs_of_nonneg hr).symm
        · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, map_neg,
            eval_iterCoeffMvPoly]
          exact (abs_of_neg (lt_of_not_ge hr)).symm
    · rintro ⟨s, hs, hsum⟩
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun r _ ↦ ?_) hsum
      have hsr := hs r
      by_cases hsb : s r = true
      · simp only [hsb, ↓reduceIte, Set.mem_ofPred_eq, eval_iterCoeffMvPoly] at hsr ⊢
        exact abs_of_nonneg hsr
      · have hsf : s r = false := Bool.eq_false_iff.mpr hsb
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
          eval_iterCoeffMvPoly, map_neg] at hsr ⊢
        exact abs_of_nonpos hsr
  rw [heq]
  refine IsBoundedDegreeSemialgebraic.biUnion Finset.univ fun s _ ↦ ?_
  refine IsBoundedDegreeSemialgebraic.inter ?_ ?_
  · refine IsBoundedDegreeSemialgebraic.biInter Finset.univ fun r _ ↦ ?_
    have hdeg := totalDegree_iterCoeffMvPoly_le (n := n) k r
    have h0 : (0 : MvPolynomial (Fin n) ℝ).totalDegree ≤ k + 1 := by
      rw [MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    by_cases hsb : s r = true
    · simp only [hsb, ↓reduceIte]
      exact isBoundedDegreeSemialgebraic_eval_le _ _ h0 hdeg
    · have hsf : s r = false := Bool.eq_false_iff.mpr hsb
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      exact isBoundedDegreeSemialgebraic_eval_le _ _ hdeg h0
  · refine isBoundedDegreeSemialgebraic_eval_lt _ _ ?_ ?_
    · refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
      have hdeg := totalDegree_iterCoeffMvPoly_le (n := n) k r
      split_ifs with h
      · exact hdeg
      · rwa [MvPolynomial.totalDegree_neg]
    · rw [MvPolynomial.totalDegree_one]
      exact Nat.zero_le _

/-- Each Taylor filtration term `taylorFiltration n k` is bounded-degree semialgebraic of total
degree at most `k + 1`. -/
theorem isBoundedDegreeSemialgebraic_taylorFiltration (n k : ℕ) :
    IsBoundedDegreeSemialgebraic n (k + 1) (taylorFiltration n k) := by
  have heq : taylorFiltration n k = ⋃ m ∈ Finset.range (k + 1), l1Stratum n m := by
    ext a
    simp only [mem_taylorFiltration_iff, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]
  rw [heq]
  refine IsBoundedDegreeSemialgebraic.biUnion (Finset.range (k + 1)) fun m hm ↦ ?_
  have hm_le : m + 1 ≤ k + 1 := by
    have := Finset.mem_range.mp hm
    omega
  exact (isBoundedDegreeSemialgebraic_l1Stratum n m).mono hm_le

/-- Every $\ell_1$ stratum `l1Stratum n k` is semialgebraic in $\mathbb{R}^n$. -/
theorem isSemialgebraic_l1Stratum (n k : ℕ) :
    TauCeti.IsSemialgebraic (l1Stratum n k) :=
  (isBoundedDegreeSemialgebraic_l1Stratum n k).isSemialgebraic

/-- Every Taylor filtration term `taylorFiltration n k` is semialgebraic in $\mathbb{R}^n$. -/
theorem isSemialgebraic_taylorFiltration (n k : ℕ) :
    TauCeti.IsSemialgebraic (taylorFiltration n k) :=
  (isBoundedDegreeSemialgebraic_taylorFiltration n k).isSemialgebraic

/-! ### 3. Nesting, Quadratic Specialization, and Convergence to $\mathcal{C}_n(\mathbb{D})$ -/

/-- Monotonicity of the Taylor filtration:
`k₁ ≤ k₂ → taylorFiltration n k₁ ⊆ taylorFiltration n k₂`. -/
theorem taylorFiltration_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    taylorFiltration n k₁ ⊆ taylorFiltration n k₂ := by
  intro a ha
  rcases mem_taylorFiltration_iff.mp ha with ⟨m, hm, ham⟩
  exact mem_taylorFiltration_iff.mpr ⟨m, hm.trans hk, ham⟩

/-- Every Taylor filtration term lies inside the Schur coefficient locus
`coeffLocus n openUnitDisk`. -/
theorem taylorFiltration_subset_coeffLocus (n k : ℕ) :
    taylorFiltration n k ⊆ coeffLocus n openUnitDisk := by
  intro a ha
  rcases mem_taylorFiltration_iff.mp ha with ⟨m, _, ham⟩
  rw [mem_coeffLocus_openUnitDisk_iff]
  exact isSchurStablePoly_of_iterCoeffs_sum_lt_one (mem_l1Stratum_iff.mp ham)

private theorem iterCoeffs_two_eq_degTwoSeq (α β : ℝ) (k : ℕ) :
    iterCoeffs ![β, -α] k 0 = degTwoSeqT α β k ∧
    iterCoeffs ![β, -α] k 1 = degTwoSeqS α β k := by
  induction k with
  | zero =>
    simp [iterCoeffs_zero]
  | succ k ih =>
    rw [iterCoeffs_succ_apply, iterCoeffs_succ_apply]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_sub, Fin.val_one, Nat.one_pos,
      Fin.last, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Matrix.cons_val_fin_one]
    have hlast : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [hlast, h0, ih.1, ih.2, degTwoSeqT_succ, degTwoSeqS_succ]
    constructor <;> ring

/-- Exact equivalence between the degree-two strata `l1Stratum 2 k` (in monic-polynomial coordinates
`(β, -α)` for $z^2 - \alpha z + \beta$) and `degTwoRegion k` (in $(\alpha, \beta)$ coordinates). -/
theorem l1Stratum_two_eq_degTwoRegion (k : ℕ) (α β : ℝ) :
    ![β, -α] ∈ l1Stratum 2 k ↔ (α, β) ∈ degTwoRegion k := by
  rw [mem_l1Stratum_iff, mem_degTwoRegion_iff, Fin.sum_univ_two,
    (iterCoeffs_two_eq_degTwoSeq α β k).1, (iterCoeffs_two_eq_degTwoSeq α β k).2, add_comm]

/-- Explicit closed forms for $S_0$, $S_1$, and $S_2$ at degree $n = 2$ (`RevisedV4.tex`, lines
1157–1161). -/
theorem l1Stratum_two_zero (α β : ℝ) :
    ![β, -α] ∈ l1Stratum 2 0 ↔ |α| + |β| < 1 := by
  rw [l1Stratum_two_eq_degTwoRegion, mem_degTwoRegion_iff, degTwoSeqS_zero, degTwoSeqT_zero,
    abs_neg]

theorem l1Stratum_two_one (α β : ℝ) :
    ![β, -α] ∈ l1Stratum 2 1 ↔ |α ^ 2 - β| + |α * β| < 1 := by
  rw [l1Stratum_two_eq_degTwoRegion, mem_degTwoRegion_iff, degTwoSeqS_one, degTwoSeqT_one,
    abs_neg]

theorem l1Stratum_two_two (α β : ℝ) :
    ![β, -α] ∈ l1Stratum 2 2 ↔ |α * (α ^ 2 - 2 * β)| + |β * (α ^ 2 - β)| < 1 := by
  rw [l1Stratum_two_eq_degTwoRegion, mem_degTwoRegion_iff, degTwoSeqS_two, degTwoSeqT_two,
    neg_mul, abs_neg]

/-- Exhaustion theorem resolving the open question on line 1155 of `RevisedV4.tex`: for every
degree $n \ge 0$, the union $\bigcup_{k \in \mathbb{N}} F_k$ of the semialgebraic Taylor filtration
coincides exactly with the Schur coefficient locus $\mathcal{C}_n(\mathbb{D})$ (for every Schur
stable monic polynomial, the companion matrix $C^k \to 0$, so column-`k` coefficients
`iterCoeffs a k` converge to `0` and eventually have $\ell_1$-norm `< 1`). -/
theorem iUnion_taylorFiltration_eq_coeffLocus (n : ℕ) :
    (⋃ k : ℕ, taylorFiltration n k) = coeffLocus n openUnitDisk := by
  refine Set.Subset.antisymm (Set.iUnion_subset (taylorFiltration_subset_coeffLocus n)) ?_
  intro a ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Set.mem_iUnion.mpr ⟨0, mem_taylorFiltration_iff.mpr ⟨0, le_rfl, ?_⟩⟩
    rw [mem_l1Stratum_iff]
    simp
  · rw [mem_coeffLocus_openUnitDisk_iff] at ha
    let C : Matrix (Fin n) (Fin n) ℝ :=
      PaperLib.Matrix.companion n (TauCeti.Polynomial.monicOfCoeff a)
    have hC : C.IsSchurStable :=
      (isSchurStable_companion_iff (TauCeti.Polynomial.monic_monicOfCoeff a)
        (TauCeti.Polynomial.natDegree_monicOfCoeff a)).mpr ha
    have htend :
        Filter.Tendsto (fun k : ℕ ↦ C ^ k) Filter.atTop (nhds (0 : Matrix (Fin n) (Fin n) ℝ)) :=
      Matrix.isSchurStable_iff.mp hC
    have hcol : Filter.Tendsto (fun k : ℕ ↦ ∑ r : Fin n, |iterCoeffs a k r|)
        Filter.atTop (nhds 0) := by
      have heach : ∀ r : Fin n,
          Filter.Tendsto (fun k : ℕ ↦ |iterCoeffs a k r|) Filter.atTop (nhds 0) := by
        intro r
        have hsum_vec :
            Filter.Tendsto (fun k : ℕ ↦ ∑ j : Fin n, (C ^ k) r j * (-a j))
              Filter.atTop (nhds (∑ _j : Fin n, (0 : ℝ) * (-a _j))) := by
          have hsub : ∀ s : Finset (Fin n),
              Filter.Tendsto (fun k : ℕ ↦ ∑ j ∈ s, (C ^ k) r j * (-a j))
                Filter.atTop (nhds (∑ _j ∈ s, (0 : ℝ) * (-a _j))) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
            | insert j s hj ih =>
              simp_rw [Finset.sum_insert hj]
              have hkrj : Filter.Tendsto (fun k : ℕ ↦ (C ^ k) r j) Filter.atTop (nhds 0) :=
                tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend r) j
              exact (hkrj.mul_const (-a j)).add ih
          exact hsub Finset.univ
        have hzero : (∑ j : Fin n, (0 : ℝ) * (-a j)) = 0 := by simp
        rw [hzero] at hsum_vec
        have hfun : (fun k : ℕ ↦ iterCoeffs a k r) =
            fun k : ℕ ↦ ∑ j : Fin n, (C ^ k) r j * (-a j) := by
          ext k
          rw [iterCoeffs_eq_companion_pow_mulVec a k]
          rfl
        rw [← hfun] at hsum_vec
        simpa [abs_zero] using hsum_vec.abs
      have htot : ∀ s : Finset (Fin n),
          Filter.Tendsto (fun k : ℕ ↦ ∑ r ∈ s, |iterCoeffs a k r|) Filter.atTop (nhds 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert r s hr ih =>
          simp_rw [Finset.sum_insert hr]
          simpa using (heach r).add ih
      exact htot Finset.univ
    obtain ⟨k, hk⟩ := (hcol.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
    exact Set.mem_iUnion.mpr ⟨k, mem_taylorFiltration_iff.mpr ⟨k, le_rfl, mem_l1Stratum_iff.mpr hk⟩⟩

end Papers.arxiv_2503_11252
