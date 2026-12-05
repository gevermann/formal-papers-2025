module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Takeshita, Masaaki Imaizumi,
   "Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction
   in Column-Size", arXiv:2502.11467 (v1), https://arxiv.org/abs/2502.11467. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11467.SymmetricPolynomials

/-!
# Degree-Bounded Tuple Counting and Monomial Column-Symmetric Basis Expansion

This module formalizes Section 7.1 (counting bounded-degree rank-$r$ multi-index tuples),
Appendix A Lemma 3 (`\label{lm3}`, spanning of column-symmetric polynomials by monomial
column-symmetric polynomials), and Section 8 (non-negative expansion of positive-coefficient
column-symmetric polynomials) from `arXiv:2502.11467v1` (*Approximation of Permutation Invariant
Polynomials by Transformers: Efficient Construction in Column-Size* by Naoki Takeshita and
Masaaki Imaizumi), in Lean with standard axioms.

## Main declarations

- Section 7.1 counting bound on bounded-degree rank-$r$ multi-index tuples:
  - `rankedMultiIndexTuples`, `mem_rankedMultiIndexTuples_iff`
  - `card_rankedMultiIndexTuples_le`, `card_rankedMultiIndexTuples_le_two_mul_pow`,
    `sum_card_rankedMultiIndexTuples_le`
- Appendix A Lemma 3 (`\label{lm3}`) and Section 8 non-negative expansion:
  - `exists_linearCombination_monomialColSymPoly`
  - `exists_nonneg_expansion_monomialColSym`

## Source correspondence

- Section 7.1 (`\label{sec5.1}`), degree-bounded rank-$r$ multi-index count, lines 724–735 of
  `main.tex`.
- Section 8 (`\label{sec6}`), non-negative expansion in monomial column-symmetric polynomials,
  lines 829–836 of `main.tex`.
- Appendix A, Lemma 3 (`\label{lm3}`), lines 896–915 of `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Section 7.1: Degree-Bounded Rank-$r$ Multi-Index Counting Bound -/

/-- The finite set of rank-$r$ multi-index tuples
$(\boldsymbol{p}_1, \dots, \boldsymbol{p}_r) \in (\mathbb{N}^d)^r$ with
$|\boldsymbol{p}_k| \ge 1$ for all $k$ and $\sum_{k=1}^r |\boldsymbol{p}_k| \le s$. -/
def rankedMultiIndexTuples (d s r : ℕ) : Finset (Fin r → Fin d → ℕ) :=
  (Fintype.piFinset
    (fun _ : Fin r ↦ (weakCompositionsLe d s).filter (fun q ↦ 1 ≤ multiIndexDeg q))).filter
    (fun p ↦ (∑ k : Fin r, multiIndexDeg (p k)) ≤ s)

@[simp]
theorem mem_rankedMultiIndexTuples_iff {d s r : ℕ} {p : Fin r → Fin d → ℕ} :
    p ∈ rankedMultiIndexTuples d s r ↔
      (∀ k : Fin r, 1 ≤ multiIndexDeg (p k)) ∧ (∑ k : Fin r, multiIndexDeg (p k)) ≤ s := by
  simp only [rankedMultiIndexTuples, Finset.mem_filter, Fintype.mem_piFinset,
    mem_weakCompositionsLe_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k ↦ (h1 k).2, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k ↦ ⟨?_, h1 k⟩, h2⟩
    rw [← multiIndexDeg_def]
    exact le_trans
      (Finset.single_le_sum (f := fun j : Fin r ↦ multiIndexDeg (p j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)) h2

/-- The number of rank-$r$ multi-index tuples
$(\boldsymbol{p}_1, \dots, \boldsymbol{p}_r) \in (\mathbb{N}^d)^r$ with
$|\boldsymbol{p}_k| \ge 1$ and $\sum_{k=1}^r |\boldsymbol{p}_k| \le s$ is at most
$d^s \binom{s}{r}$ for $d \ge 1$. -/
theorem card_rankedMultiIndexTuples_le {d s r : ℕ} (hd : 0 < d) :
    (rankedMultiIndexTuples d s r).card ≤ d ^ s * Nat.choose s r := by
  by_cases hrs : r ≤ s
  · let degProfile : (Fin r → Fin d → ℕ) → (Fin r → ℕ) :=
      fun p k ↦ multiIndexDeg (p k) - 1
    have hsub :
        rankedMultiIndexTuples d s r ⊆
          (weakCompositionsLe r (s - r)).biUnion
            (fun u ↦ Fintype.piFinset (fun k : Fin r ↦ weakCompositions d (u k + 1))) := by
      intro p hp
      rw [mem_rankedMultiIndexTuples_iff] at hp
      rw [Finset.mem_biUnion]
      refine ⟨degProfile p, ?_, ?_⟩
      · rw [mem_weakCompositionsLe_iff]
        have hadd : (∑ k : Fin r, degProfile p k) + r = ∑ k : Fin r, multiIndexDeg (p k) := by
          calc
            (∑ k : Fin r, degProfile p k) + r
                = ∑ k : Fin r, (multiIndexDeg (p k) - 1 + 1) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, smul_eq_mul, mul_one]
            _ = ∑ k : Fin r, multiIndexDeg (p k) :=
                Finset.sum_congr rfl (fun k _ ↦ Nat.sub_add_cancel (hp.1 k))
        omega
      · rw [Fintype.mem_piFinset]
        intro k
        rw [mem_weakCompositions_iff, ← multiIndexDeg_def]
        exact (Nat.sub_add_cancel (hp.1 k)).symm
    calc
      (rankedMultiIndexTuples d s r).card
          ≤ ((weakCompositionsLe r (s - r)).biUnion
              (fun u ↦ Fintype.piFinset (fun k : Fin r ↦ weakCompositions d (u k + 1)))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ u ∈ weakCompositionsLe r (s - r),
            (Fintype.piFinset (fun k : Fin r ↦ weakCompositions d (u k + 1))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ weakCompositionsLe r (s - r), d ^ s := by
          refine Finset.sum_le_sum (fun u hu ↦ ?_)
          rw [mem_weakCompositionsLe_iff] at hu
          rw [Fintype.card_piFinset]
          calc
            (∏ k : Fin r, (weakCompositions d (u k + 1)).card)
                = ∏ k : Fin r, Nat.choose (u k + 1 + d - 1) (d - 1) :=
                  Finset.prod_congr rfl (fun k _ ↦ card_weakCompositions_eq_choose hd (u k + 1))
            _ ≤ ∏ k : Fin r, d ^ (u k + 1) :=
                Finset.prod_le_prod (fun k _ ↦ choose_add_sub_one_le_pow hd (u k + 1))
            _ = d ^ (∑ k : Fin r, (u k + 1)) := by rw [← Finset.prod_pow_eq_pow_sum]
            _ ≤ d ^ s := by
                refine Nat.pow_le_pow_right hd ?_
                have hsum : (∑ k : Fin r, (u k + 1)) = (∑ k : Fin r, u k) + r := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul, mul_one]
                omega
      _ = d ^ s * Nat.choose s r := by
          rw [Finset.sum_const, smul_eq_mul, card_weakCompositionsLe_eq_choose,
            Nat.sub_add_cancel hrs, mul_comm]
  · have hlt : s < r := Nat.lt_of_not_ge hrs
    have hempty : rankedMultiIndexTuples d s r = ∅ := by
      ext p
      simp only [mem_rankedMultiIndexTuples_iff, Finset.notMem_empty, iff_false, not_and]
      intro hp
      have hge : r ≤ ∑ k : Fin r, multiIndexDeg (p k) := by
        calc
          r = ∑ _k : Fin r, 1 := by simp
          _ ≤ ∑ k : Fin r, multiIndexDeg (p k) := Finset.sum_le_sum (fun k _ ↦ hp k)
      omega
    simp [hempty]

/-- For each rank $r$, the number of bounded-degree rank-$r$ multi-index tuples is at most
$(2d)^s$. -/
theorem card_rankedMultiIndexTuples_le_two_mul_pow {d s r : ℕ} (hd : 0 < d) :
    (rankedMultiIndexTuples d s r).card ≤ (2 * d) ^ s := by
  calc
    (rankedMultiIndexTuples d s r).card
        ≤ d ^ s * Nat.choose s r := card_rankedMultiIndexTuples_le hd
    _ ≤ d ^ s * 2 ^ s := Nat.mul_le_mul_left (d ^ s) (choose_le_two_pow s r)
    _ = (2 * d) ^ s := by rw [mul_comm (d ^ s) (2 ^ s), ← mul_pow]

/-- The total number of bounded-degree multi-index tuples across all ranks $r \in \{1, \dots, s\}$
is at most $(2d)^s$. -/
theorem sum_card_rankedMultiIndexTuples_le {d s : ℕ} (hd : 0 < d) :
    (∑ r ∈ Finset.Icc 1 s, (rankedMultiIndexTuples d s r).card) ≤ (2 * d) ^ s := by
  calc
    (∑ r ∈ Finset.Icc 1 s, (rankedMultiIndexTuples d s r).card)
        ≤ ∑ r ∈ Finset.Icc 1 s, d ^ s * Nat.choose s r :=
          Finset.sum_le_sum (fun r _ ↦ card_rankedMultiIndexTuples_le hd)
    _ ≤ ∑ r ∈ Finset.range (s + 1), d ^ s * Nat.choose s r := by
        refine Finset.sum_le_sum_of_subset (fun r hr ↦ ?_)
        rw [Finset.mem_Icc] at hr
        rw [Finset.mem_range]
        omega
    _ = d ^ s * ∑ r ∈ Finset.range (s + 1), Nat.choose s r := by rw [← Finset.mul_sum]
    _ = d ^ s * 2 ^ s := by rw [sum_choose_eq_two_pow s]
    _ = (2 * d) ^ s := by rw [mul_comm (d ^ s) (2 ^ s), ← mul_pow]

/-! ## Appendix A Lemma 3 & Section 8: Generation by Monomial Column-Symmetric Polynomials -/

/-- The set of active column indices $j \in [n]$ in which a matrix monomial exponent
$e \in \mathbb{N}^{d \times n}$ has at least one nonzero entry. -/
private def activeCols {d n : ℕ} (e : (Fin d × Fin n) →₀ ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin d, e (i, j) ≠ 0)

/-- The number of active columns of a matrix monomial exponent $e \in \mathbb{N}^{d \times n}$. -/
private def activeRank {d n : ℕ} (e : (Fin d × Fin n) →₀ ℕ) : ℕ :=
  (activeCols e).card

private theorem activeRank_le {d n : ℕ} (e : (Fin d × Fin n) →₀ ℕ) : activeRank e ≤ n := by
  simpa [activeRank, Fintype.card_fin] using Finset.card_le_univ (activeCols e)

/-- A canonical permutation of `Fin n` mapping the first `S.card` indices onto `S` and the
remaining indices onto `Sᶜ`. -/
private def permOfFinset {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n) := by
  classical
  have hcard : S.card + Sᶜ.card = n := by
    simp [Fintype.card_fin]
  let f : Fin n → Fin n := fun m ↦
    if h : m.1 < S.card then
      ((Finset.equivFin S).symm ⟨m.1, h⟩).1
    else
      ((Finset.equivFin Sᶜ).symm ⟨m.1 - S.card, by omega⟩).1
  have hinj : Function.Injective f := by
    intro m₁ m₂ hEq
    by_cases h₁ : m₁.1 < S.card <;> by_cases h₂ : m₂.1 < S.card
    · simp only [f, h₁, h₂, ↓reduceDIte, Subtype.ext_iff.symm] at hEq
      have hmk := (Finset.equivFin S).symm.injective hEq
      ext; exact Fin.mk.inj_iff.mp hmk
    · exfalso
      simp only [f, h₁, h₂, ↓reduceDIte] at hEq
      have hm₁ : (((Finset.equivFin S).symm ⟨m₁.1, h₁⟩).1) ∈ S :=
        ((Finset.equivFin S).symm ⟨m₁.1, h₁⟩).2
      have hm₂ : (((Finset.equivFin Sᶜ).symm ⟨m₂.1 - S.card, by omega⟩).1) ∈ Sᶜ :=
        ((Finset.equivFin Sᶜ).symm ⟨m₂.1 - S.card, by omega⟩).2
      rw [← hEq, Finset.mem_compl] at hm₂
      exact hm₂ hm₁
    · exfalso
      simp only [f, h₁, h₂, ↓reduceDIte] at hEq
      have hm₁ : (((Finset.equivFin Sᶜ).symm ⟨m₁.1 - S.card, by omega⟩).1) ∈ Sᶜ :=
        ((Finset.equivFin Sᶜ).symm ⟨m₁.1 - S.card, by omega⟩).2
      have hm₂ : (((Finset.equivFin S).symm ⟨m₂.1, h₂⟩).1) ∈ S :=
        ((Finset.equivFin S).symm ⟨m₂.1, h₂⟩).2
      rw [hEq, Finset.mem_compl] at hm₁
      exact hm₁ hm₂
    · simp only [f, h₁, h₂, ↓reduceDIte, Subtype.ext_iff.symm] at hEq
      have hmk : (⟨m₁.1 - S.card, by omega⟩ : Fin Sᶜ.card) = ⟨m₂.1 - S.card, by omega⟩ :=
        (Finset.equivFin Sᶜ).symm.injective hEq
      have hsub : m₁.1 - S.card = m₂.1 - S.card := Fin.mk.inj_iff.mp hmk
      ext; omega
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private theorem permOfFinset_mem_of_lt {n : ℕ} (S : Finset (Fin n)) (m : Fin n)
    (hm : m.1 < S.card) : permOfFinset S m ∈ S := by
  classical
  change (if h : m.1 < S.card then ((Finset.equivFin S).symm ⟨m.1, h⟩).1 else _) ∈ S
  simp [hm]

private theorem permOfFinset_notMem_of_ge {n : ℕ} (S : Finset (Fin n)) (m : Fin n)
    (hm : ¬ (m.1 < S.card)) : permOfFinset S m ∉ S := by
  classical
  have hcard : S.card + Sᶜ.card = n := by
    simp [Fintype.card_fin]
  change (if h : m.1 < S.card then _ else ((Finset.equivFin Sᶜ).symm ⟨m.1 - S.card, _⟩).1) ∉ S
  simp only [hm, ↓reduceDIte, ← Finset.mem_compl]
  exact ((Finset.equivFin Sᶜ).symm ⟨m.1 - S.card, by omega⟩).2

/-- The active column exponent tuple $\boldsymbol{p}_e \in (\mathbb{N}^d)^{r_e}$ extracted from a
matrix monomial exponent $e \in \mathbb{N}^{d \times n}$. -/
private def activeTuple {d n : ℕ} (e : (Fin d × Fin n) →₀ ℕ) :
    Fin (activeRank e) → Fin d → ℕ :=
  fun k i ↦ e (i, permOfFinset (activeCols e) ⟨k.1, Nat.lt_of_lt_of_le k.2 (activeRank_le e)⟩)

private theorem prod_monomial_one_eq {σ : Type*} {α : Type*} (s : Finset α)
    (f : α → (σ →₀ ℕ)) :
    (∏ a ∈ s, MvPolynomial.monomial (f a) (1 : ℝ)) =
      MvPolynomial.monomial (∑ a ∈ s, f a) (1 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
      mul_one]

private theorem finsupp_sum_apply {σ : Type*} {α : Type*} (s : Finset α)
    (f : α → (σ →₀ ℕ)) (x : σ) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private theorem monomial_one_eq_prod_vecMonomialPoly {d n : ℕ}
    (e : (Fin d × Fin n) →₀ ℕ) :
    MvPolynomial.monomial e (1 : ℝ) =
      ∏ j : Fin n, vecMonomialPoly j (fun i : Fin d ↦ e (i, j)) := by
  have hX : ∀ (i : Fin d) (j : Fin n),
      (MvPolynomial.X (i, j) : MvPolynomial (Fin d × Fin n) ℝ) ^ (e (i, j)) =
        MvPolynomial.monomial (Finsupp.single (i, j) (e (i, j))) (1 : ℝ) := by
    intro i j
    rw [MvPolynomial.X_pow_eq_monomial]
  simp only [vecMonomialPoly_def, hX, prod_monomial_one_eq]
  have hsum : (∑ j : Fin n, ∑ i : Fin d, Finsupp.single (i, j) (e (i, j))) = e := by
    ext ⟨i₀, j₀⟩
    rw [finsupp_sum_apply]
    simp [finsupp_sum_apply, Finsupp.single_apply, Prod.ext_iff, ite_and]
  rw [hsum]

private theorem monomial_one_eq_prod_activeTuple {d n : ℕ}
    (e : (Fin d × Fin n) →₀ ℕ) :
    MvPolynomial.monomial e (1 : ℝ) =
      ∏ k : Fin (activeRank e),
        vecMonomialPoly
          (permOfFinset (activeCols e) ⟨k.1, Nat.lt_of_lt_of_le k.2 (activeRank_le e)⟩)
          (activeTuple e k) := by
  let τ := permOfFinset (activeCols e)
  rw [monomial_one_eq_prod_vecMonomialPoly e]
  rw [← Equiv.prod_comp τ (fun j : Fin n ↦ vecMonomialPoly j (fun i : Fin d ↦ e (i, j)))]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m : Fin n ↦ m.1 < activeRank e)
    (fun m : Fin n ↦ vecMonomialPoly (τ m) (fun i : Fin d ↦ e (i, τ m)))]
  have hge :
      (∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ (m.1 < activeRank e)),
        vecMonomialPoly (τ m) (fun i : Fin d ↦ e (i, τ m))) = 1 := by
    refine Finset.prod_eq_one (fun m hm ↦ ?_)
    have hnot : τ m ∉ activeCols e :=
      permOfFinset_notMem_of_ge (activeCols e) m (Finset.mem_filter.mp hm).2
    simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_not] at hnot
    simp [vecMonomialPoly_def, hnot]
  rw [hge, mul_one]
  symm
  refine Finset.prod_bij
    (fun (k : Fin (activeRank e)) _ ↦ (⟨k.1, Nat.lt_of_lt_of_le k.2 (activeRank_le e)⟩ : Fin n))
    ?_ ?_ ?_ ?_
  · intro k _; simp [k.is_lt]
  · intro k₁ _ k₂ _ hEq; ext; exact Fin.mk.inj_iff.mp hEq
  · intro m hm
    have hlt : m.1 < activeRank e := (Finset.mem_filter.mp hm).2
    exact ⟨⟨m.1, hlt⟩, Finset.mem_univ _, rfl⟩
  · intro k _; rfl

private theorem sum_renameColPerm_monomial_one {d n : ℕ}
    (e : (Fin d × Fin n) →₀ ℕ) :
    (∑ σ : Equiv.Perm (Fin n), renameColPerm σ (MvPolynomial.monomial e (1 : ℝ))) =
      MvPolynomial.C (((n - activeRank e).factorial : ℝ)) *
        monomialColSymPoly (n := n) (activeTuple e) := by
  have hle : activeRank e ≤ n := activeRank_le e
  let τ := permOfFinset (activeCols e)
  rw [monomial_one_eq_prod_activeTuple e]
  simp only [renameColPerm_prod, renameColPerm_vecMonomialPoly]
  have hreindex :
      (∑ σ : Equiv.Perm (Fin n),
        ∏ k : Fin (activeRank e),
          vecMonomialPoly (σ (τ ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩)) (activeTuple e k)) =
      ∑ σ : Equiv.Perm (Fin n),
        ∏ k : Fin (activeRank e),
          vecMonomialPoly (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩) (activeTuple e k) :=
    Equiv.sum_comp (Equiv.mulRight τ)
      (fun σ : Equiv.Perm (Fin n) ↦
        ∏ k : Fin (activeRank e),
          vecMonomialPoly (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩) (activeTuple e k))
  rw [hreindex, monomialColSymPoly_of_le (activeTuple e) hle, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
  rw [← mul_assoc, ← MvPolynomial.C_mul]
  have hne : (((n - activeRank e).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - activeRank e))
  rw [mul_one_div_cancel hne, MvPolynomial.C_1, one_mul]

private theorem poly_eq_sum_support_monomialColSymPoly {d n : ℕ}
    (P : MvPolynomial (Fin d × Fin n) ℝ) (hP : IsColSymmetricPoly P) :
    P = ∑ e ∈ P.support,
      MvPolynomial.C
        (P.coeff e * ((n - activeRank e).factorial : ℝ) / (n.factorial : ℝ)) *
        monomialColSymPoly (n := n) (activeTuple e) := by
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsumP : (∑ σ : Equiv.Perm (Fin n), renameColPerm σ P) =
      MvPolynomial.C (n.factorial : ℝ) * P := by
    calc
      (∑ σ : Equiv.Perm (Fin n), renameColPerm σ P)
          = ∑ _σ : Equiv.Perm (Fin n), P :=
            Finset.sum_congr rfl (fun σ _ ↦ (isColSymmetricPoly_def P).mp hP σ)
      _ = (n.factorial : MvPolynomial (Fin d × Fin n) ℝ) * P := by
          simp [Fintype.card_perm, Fintype.card_fin]
      _ = MvPolynomial.C (n.factorial : ℝ) * P := by
          rw [MvPolynomial.C_eq_natCast]
  have hexpand : P = ∑ e ∈ P.support,
      MvPolynomial.C (P.coeff e) * MvPolynomial.monomial e (1 : ℝ) := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl (fun e _ ↦ ?_)
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hsumExpand :
      (∑ σ : Equiv.Perm (Fin n), renameColPerm σ P) =
        ∑ e ∈ P.support,
          MvPolynomial.C (P.coeff e * ((n - activeRank e).factorial : ℝ)) *
            monomialColSymPoly (n := n) (activeTuple e) := by
    conv_lhs =>
      arg 2
      ext σ
      rw [hexpand, renameColPerm_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ ↦ ?_)
    simp_rw [renameColPerm_mul, renameColPerm_C, ← Finset.mul_sum,
      sum_renameColPerm_monomial_one e, ← mul_assoc, ← MvPolynomial.C_mul]
  calc
    P = MvPolynomial.C (1 / (n.factorial : ℝ)) * (MvPolynomial.C (n.factorial : ℝ) * P) := by
        rw [← mul_assoc, ← MvPolynomial.C_mul, one_div_mul_cancel hne, MvPolynomial.C_1, one_mul]
    _ = MvPolynomial.C (1 / (n.factorial : ℝ)) *
          ∑ e ∈ P.support,
            MvPolynomial.C (P.coeff e * ((n - activeRank e).factorial : ℝ)) *
              monomialColSymPoly (n := n) (activeTuple e) := by
        rw [← hsumP, hsumExpand]
    _ = ∑ e ∈ P.support,
          MvPolynomial.C
            (P.coeff e * ((n - activeRank e).factorial : ℝ) / (n.factorial : ℝ)) *
            monomialColSymPoly (n := n) (activeTuple e) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ ↦ ?_)
        rw [← mul_assoc, ← MvPolynomial.C_mul]
        congr 2
        ring

/-- Any column-symmetric polynomial $P \in \mathbb{R}[x_{i, j}]_{i \in [d], j \in [n]}$ can be
expressed as a finite linear combination of monomial column-symmetric polynomials. -/
theorem exists_linearCombination_monomialColSymPoly {d n : ℕ}
    (P : MvPolynomial (Fin d × Fin n) ℝ) (hP : IsColSymmetricPoly P) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℕ) (c : ι → ℝ)
      (p : ∀ i : ι, Fin (r i) → Fin d → ℕ),
      P = ∑ i : ι, MvPolynomial.C (c i) * monomialColSymPoly (n := n) (p i) := by
  refine ⟨P.support, inferInstance, fun e ↦ activeRank e.1,
    fun e ↦ P.coeff e.1 * ((n - activeRank e.1).factorial : ℝ) / (n.factorial : ℝ),
    fun e ↦ activeTuple e.1, ?_⟩
  rw [Finset.univ_eq_attach]
  dsimp only
  rw [Finset.sum_attach P.support
    (fun e ↦
      MvPolynomial.C
        (P.coeff e * ((n - activeRank e).factorial : ℝ) / (n.factorial : ℝ)) *
        monomialColSymPoly (n := n) (activeTuple e))]
  exact poly_eq_sum_support_monomialColSymPoly P hP

private theorem one_le_activeRank_of_ne_zero {d n : ℕ}
    {e : (Fin d × Fin n) →₀ ℕ} (he : e ≠ 0) : 1 ≤ activeRank e := by
  have hex : ∃ ij : Fin d × Fin n, e ij ≠ 0 := by
    by_contra h
    push Not at h
    apply he
    ext ij; exact h ij
  rcases hex with ⟨⟨i, j⟩, hij⟩
  have hj : j ∈ activeCols e := by
    simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hij⟩
  exact Finset.card_pos.mpr ⟨j, hj⟩

private theorem one_le_multiIndexDeg_activeTuple {d n : ℕ}
    (e : (Fin d × Fin n) →₀ ℕ) (k : Fin (activeRank e)) :
    1 ≤ multiIndexDeg (activeTuple e k) := by
  have hmem :
      permOfFinset (activeCols e) ⟨k.1, Nat.lt_of_lt_of_le k.2 (activeRank_le e)⟩ ∈ activeCols e :=
    permOfFinset_mem_of_lt (activeCols e) ⟨k.1, Nat.lt_of_lt_of_le k.2 (activeRank_le e)⟩ k.2
  simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨i, hi⟩
  have hpos : 0 < activeTuple e k i := Nat.pos_of_ne_zero hi
  have hle : activeTuple e k i ≤ multiIndexDeg (activeTuple e k) := by
    rw [multiIndexDeg_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem sum_multiIndexDeg_activeTuple_le_totalDegree {d n : ℕ}
    {P : MvPolynomial (Fin d × Fin n) ℝ} {e : (Fin d × Fin n) →₀ ℕ} (he : e ∈ P.support) :
    (∑ k : Fin (activeRank e), multiIndexDeg (activeTuple e k)) ≤ P.totalDegree := by
  let τ := permOfFinset (activeCols e)
  have hsum :
      (∑ k : Fin (activeRank e), multiIndexDeg (activeTuple e k)) =
        ∑ ij : Fin d × Fin n, e ij := by
    have h1 :
        (∑ ij : Fin d × Fin n, e ij) =
          ∑ m : Fin n, ∑ i : Fin d, e (i, τ m) := by
      rw [Fintype.sum_prod_type_right]
      exact (Equiv.sum_comp τ (fun j : Fin n ↦ ∑ i : Fin d, e (i, j))).symm
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin n ↦ m.1 < activeRank e)
      (fun m : Fin n ↦ ∑ i : Fin d, e (i, τ m))]
    have hge :
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ (m.1 < activeRank e)),
          ∑ i : Fin d, e (i, τ m)) = 0 := by
      refine Finset.sum_eq_zero (fun m hm ↦ ?_)
      have hnot : τ m ∉ activeCols e :=
        permOfFinset_notMem_of_ge (activeCols e) m (Finset.mem_filter.mp hm).2
      simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_not] at hnot
      simp [hnot]
    rw [hge, add_zero]
    refine Finset.sum_bij
      (fun (k : Fin (activeRank e)) _ ↦ (⟨k.1, Nat.lt_of_lt_of_le k.2 (activeRank_le e)⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro k _; simp [k.is_lt]
    · intro k₁ _ k₂ _ hEq; ext; exact Fin.mk.inj_iff.mp hEq
    · intro m hm
      have hlt : m.1 < activeRank e := (Finset.mem_filter.mp hm).2
      exact ⟨⟨m.1, hlt⟩, Finset.mem_univ _, rfl⟩
    · intro k _; rw [multiIndexDeg_def]; rfl
  rw [hsum]
  have hsupp : (∑ ij : Fin d × Fin n, e ij) = e.sum (fun _ m ↦ m) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rw [hsupp]
  exact MvPolynomial.le_totalDegree he

/-- Any column-symmetric polynomial $P$ of total degree at most $s$ with non-negative coefficients
admits a non-negative expansion
$P(\boldsymbol{X}) = c_0 + \sum_{i \in \iota} c_i m_{\boldsymbol{p}_i}(\boldsymbol{X})$ into
monomial column-symmetric polynomials of ranks $1 \le r_i \le \min(s, n)$ with
$|\boldsymbol{p}_{i, k}| \ge 1$ and $\sum_{k=1}^{r_i} |\boldsymbol{p}_{i, k}| \le s$. -/
theorem exists_nonneg_expansion_monomialColSym {d n s : ℕ}
    (P : MvPolynomial (Fin d × Fin n) ℝ)
    (hSym : IsColSymmetricPoly P) (hDeg : P.totalDegree ≤ s)
    (hCoeff : HasNonnegCoeffs P) :
    ∃ (c₀ : ℝ) (ι : Type) (_ : Fintype ι) (r : ι → ℕ) (c : ι → ℝ)
      (p : ∀ i : ι, Fin (r i) → Fin d → ℕ),
      0 ≤ c₀ ∧
      (∀ i : ι, 0 ≤ c i) ∧
      (∀ i : ι, 1 ≤ r i ∧ r i ≤ s ∧ r i ≤ n) ∧
      (∀ i : ι, ∀ k : Fin (r i), 1 ≤ multiIndexDeg (p i k)) ∧
      (∀ i : ι, (∑ k : Fin (r i), multiIndexDeg (p i k)) ≤ s) ∧
      (∀ X : Matrix (Fin d) (Fin n) ℝ,
        evalMatrixPoly P X = c₀ + ∑ i : ι, c i * monomialColSym (p i) X) := by
  classical
  let S := P.support.erase 0
  refine ⟨P.coeff 0, S, inferInstance, fun e ↦ activeRank e.1,
    fun e ↦ P.coeff e.1 * ((n - activeRank e.1).factorial : ℝ) / (n.factorial : ℝ),
    fun e ↦ activeTuple e.1, (hasNonnegCoeffs_def P).mp hCoeff 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have hc : 0 ≤ P.coeff e.1 := (hasNonnegCoeffs_def P).mp hCoeff e.1
    positivity
  · intro e
    have hne : e.1 ≠ 0 := (Finset.mem_erase.mp e.2).1
    have hmem : e.1 ∈ P.support := (Finset.mem_erase.mp e.2).2
    have hr1 : 1 ≤ activeRank e.1 := one_le_activeRank_of_ne_zero hne
    have hsumle : (∑ k : Fin (activeRank e.1), multiIndexDeg (activeTuple e.1 k)) ≤ s :=
      le_trans (sum_multiIndexDeg_activeTuple_le_totalDegree hmem) hDeg
    have hrs : activeRank e.1 ≤ s := by
      calc
        activeRank e.1 = ∑ _k : Fin (activeRank e.1), 1 := by simp
        _ ≤ ∑ k : Fin (activeRank e.1), multiIndexDeg (activeTuple e.1 k) :=
            Finset.sum_le_sum (fun k _ ↦ one_le_multiIndexDeg_activeTuple e.1 k)
        _ ≤ s := hsumle
    exact ⟨hr1, hrs, activeRank_le e.1⟩
  · intro e k
    exact one_le_multiIndexDeg_activeTuple e.1 k
  · intro e
    have hmem : e.1 ∈ P.support := (Finset.mem_erase.mp e.2).2
    exact le_trans (sum_multiIndexDeg_activeTuple_le_totalDegree hmem) hDeg
  · intro X
    have hP :=
      congr_arg (fun Q ↦ evalMatrixPoly Q X) (poly_eq_sum_support_monomialColSymPoly P hSym)
    simp only [evalMatrixPoly_sum, evalMatrixPoly_mul, evalMatrixPoly_C,
      evalMatrixPoly_monomialColSymPoly] at hP
    rw [hP, Finset.univ_eq_attach]
    dsimp only
    rw [Finset.sum_attach S
      (fun e ↦
        (P.coeff e * ((n - activeRank e).factorial : ℝ) / (n.factorial : ℝ)) *
          monomialColSym (activeTuple e) X)]
    have hzero :
        (P.coeff 0 * ((n - activeRank (0 : (Fin d × Fin n) →₀ ℕ)).factorial : ℝ) /
          (n.factorial : ℝ)) *
          monomialColSym (activeTuple (0 : (Fin d × Fin n) →₀ ℕ)) X =
        P.coeff 0 := by
      have hr0 : activeRank (0 : (Fin d × Fin n) →₀ ℕ) = 0 := by
        simp [activeRank, activeCols]
      have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hmon0 : monomialColSym (activeTuple (0 : (Fin d × Fin n) →₀ ℕ)) X = 1 := by
        rw [monomialColSym_of_le _ _ (by omega)]
        simp [hr0, Fintype.card_perm, Fintype.card_fin, hne]
      rw [hmon0, mul_one, hr0, Nat.sub_zero, mul_div_cancel_right₀ _ hne]
    by_cases h0 : (0 : (Fin d × Fin n) →₀ ℕ) ∈ P.support
    · rw [← Finset.add_sum_erase P.support _ h0, hzero]
    · have hc0 : P.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
      have herase : S = P.support := Finset.erase_eq_of_notMem h0
      rw [herase, hc0, zero_add]

end Papers.arxiv_2502_11467

end
