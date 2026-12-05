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

public import Papers.arxiv_2502_11467.BasisExpansion
public import Papers.arxiv_2502_11467.SawtoothApprox

/-!
# Monomial Approximation and Recursive Column-Symmetric Error Bounds

This module formalizes the iterated column-wise monomial approximation
$\tilde{\psi}_{N, L}(\boldsymbol{x}; \boldsymbol{p})$, the degree-bounded multi-index sets, the
rank-$1$ monomial column-symmetric approximation, and the recursive higher-rank monomial
column-symmetric approximation together with their uniform error bounds from `arXiv:2502.11467v1`
(*Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction in
Column-Size* by Naoki Takeshita and Masaaki Imaizumi), in Lean with standard Lean axioms.

## Main declarations

- Column-wise monomial factors and iterated product approximation (Sections 5.2–5.3):
  - `monomialFactors`, `monomialFactors_def`, `length_monomialFactors`, `prod_map_monomialFactors`
  - `mem_monomialFactors_iff`, `monomialFactors_of_multiIndexDeg_eq_one`
  - `approxListProd`, `approxListProd_nil`, `approxListProd_singleton`, `approxListProd_cons_cons`
  - `approxVecMonomial`, `approxVecMonomial_def`, `approxVecMonomial_zero`,
    `approxVecMonomial_mem_Icc`, `abs_approxVecMonomial_sub_le`
- Bounded-degree multi-indices (Section 5.2 & Section 7.1):
  - `boundedMultiIndices`, `boundedMultiIndices_def`, `mem_boundedMultiIndices_iff`
  - `card_boundedMultiIndices_le`, `card_boundedMultiIndices_le_two_mul_pow`
- Rank-$1$ monomial column-symmetric approximation (Section 4.2 & Section 6):
  - `approxMonomialColSymRankOne`, `approxMonomialColSymRankOne_def`,
    `approxMonomialColSymRankOne_mem_Icc`, `abs_approxMonomialColSymRankOne_sub_le`
- Recursive higher-rank monomial column-symmetric approximation (Section 4.2 & Section 7):
  - `approxMonomialColSym`, `approxMonomialColSym_zero`, `approxMonomialColSym_one`,
    `approxMonomialColSym_succ_succ`, `approxMonomialColSym_mem_Icc`
  - `abs_approxMonomialColSym_sub_le`, `abs_approxMonomialColSym_sub_le_half_eight_pow`

## Source correspondence

- Section 4.2, Proposition 2 (`\label{prop2}`) and Proposition 3 (`\label{prop3}`), lines 392–462
  of `main.tex`.
- Sections 5.2–5.3 (`\label{sec4.2}`, `\label{sec4.3}`), column-wise monomial approximation,
  lines 498–578 of `main.tex`.
- Section 6 (`\label{sec4.4}`), rank-$1$ approximation error bound, lines 579–653 of `main.tex`.
- Section 7 (`\label{sec5}`), inductive higher-rank approximation error bound, lines 704–800 of
  `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Sections 5.2–5.3: Column-Wise Monomial Approximation -/

/-- The list of variable indices occurring in a multi-index $p \in \mathbb{N}^d$, repeating each
coordinate index $i \in \{0, \dots, d - 1\}$ with multiplicity $p_i$. -/
def monomialFactors {d : ℕ} (p : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun i ↦ List.replicate (p i) i)

theorem monomialFactors_def {d : ℕ} (p : Fin d → ℕ) :
    monomialFactors p = (List.finRange d).flatMap (fun i ↦ List.replicate (p i) i) := by rfl

@[simp] theorem length_monomialFactors {d : ℕ} (p : Fin d → ℕ) :
    (monomialFactors p).length = multiIndexDeg p := by
  rw [monomialFactors, List.length_flatMap, multiIndexDeg_def, Fin.sum_univ_def]; simp

@[simp] theorem prod_map_monomialFactors {d : ℕ} (x : Fin d → ℝ) (p : Fin d → ℕ) :
    ((monomialFactors p).map x).prod = vecMonomial x p := by
  rw [monomialFactors, List.map_flatMap, vecMonomial_def, Fin.prod_univ_def]
  induction (List.finRange d) with
  | nil => simp
  | cons i rest ih =>
    rw [List.flatMap_cons, List.prod_append, List.map_replicate, List.prod_replicate,
      ih, List.map_cons, List.prod_cons]

@[simp] theorem mem_monomialFactors_iff {d : ℕ} {p : Fin d → ℕ} {j : Fin d} :
    j ∈ monomialFactors p ↔ 0 < p j := by
  simp [monomialFactors, Nat.pos_iff_ne_zero]

/-- A multi-index of total degree $1$ has a singleton factor list $[i]$ supported at a unique
coordinate $i$. -/
theorem monomialFactors_of_multiIndexDeg_eq_one {d : ℕ} {p : Fin d → ℕ}
    (hp : multiIndexDeg p = 1) :
    ∃ i : Fin d, monomialFactors p = [i] ∧ (∀ j : Fin d, p j = if j = i then 1 else 0) := by
  have hlen : (monomialFactors p).length = 1 := by simpa using hp
  cases hlist : monomialFactors p with
  | nil => rw [hlist] at hlen; simp at hlen
  | cons i rest =>
    cases rest with
    | cons b tail => rw [hlist] at hlen; simp at hlen
    | nil =>
      refine ⟨i, rfl, ?_⟩
      have hne : ∀ j : Fin d, j ≠ i → p j = 0 := by
        intro j hji; by_contra hpos
        have hmem : j ∈ monomialFactors p :=
          mem_monomialFactors_iff.mpr (Nat.pos_of_ne_zero hpos)
        rw [hlist, List.mem_singleton] at hmem; exact hji hmem
      have hpi : p i = 1 := by
        have hsum : (∑ j : Fin d, p j) = 1 := by simpa [multiIndexDeg_def] using hp
        rw [Finset.sum_eq_single i (fun j _ hji ↦ hne j hji)
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ i)))] at hsum
        exact hsum
      intro j; by_cases hji : j = i
      · subst hji; simp [hpi]
      · simp [hji, hne j hji]

/-- Iterated approximate product of a list of real numbers using `approxMul N L`. -/
def approxListProd (N L : ℕ) : List ℝ → ℝ
  | [] => 1
  | a :: rest => rest.foldl (approxMul N L) a

@[simp] theorem approxListProd_nil (N L : ℕ) : approxListProd N L [] = 1 := by rfl

@[simp] theorem approxListProd_singleton (N L : ℕ) (a : ℝ) : approxListProd N L [a] = a := by rfl

@[simp] theorem approxListProd_cons_cons (N L : ℕ) (a b : ℝ) (rest : List ℝ) :
    approxListProd N L (a :: b :: rest) =
      approxListProd N L (approxMul N L a b :: rest) := by rfl

/-- Iterated approximate monomial evaluation $\tilde{\psi}_{N, L}(\boldsymbol{x}; \boldsymbol{p})$
for $\boldsymbol{x} \in [0, 1]^d$ and $\boldsymbol{p} \in \mathbb{N}^d$. -/
def approxVecMonomial (N L : ℕ) {d : ℕ} (x : Fin d → ℝ) (p : Fin d → ℕ) : ℝ :=
  approxListProd N L ((monomialFactors p).map x)

theorem approxVecMonomial_def (N L : ℕ) {d : ℕ} (x : Fin d → ℝ) (p : Fin d → ℕ) :
    approxVecMonomial N L x p = approxListProd N L ((monomialFactors p).map x) := by rfl

private theorem foldl_approxMul_zero (N L : ℕ) (l : List ℝ) (hl : ∀ u ∈ l, u = 0) :
    l.foldl (approxMul N L) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    have hb : b = 0 := hl b List.mem_cons_self
    subst hb; simp only [List.foldl_cons, approxMul_zero]
    exact ih (fun u hu ↦ hl u (List.mem_cons_of_mem 0 hu))

private theorem foldl_approxMul_mem_Icc (N L : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u ∧ u ≤ 1) :
    0 ≤ l.foldl (approxMul N L) a ∧ l.foldl (approxMul N L) a ≤ 1 := by
  induction l generalizing a with
  | nil => exact ⟨ha0, ha1⟩
  | cons b rest ih =>
    have hb := hl b List.mem_cons_self
    have hab := approxMul_mem_Icc N L ha0 ha1 hb.1 hb.2
    exact ih hab.1 hab.2 (fun u hu ↦ hl u (List.mem_cons_of_mem b hu))

private theorem abs_foldl_approxMul_sub_mul_prod_le {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {a a₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ha₀0 : 0 ≤ a₀) (ha₀1 : a₀ ≤ 1)
    {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u ∧ u ≤ 1) :
    |l.foldl (approxMul N L) a - a₀ * l.prod| ≤
      |a - a₀| + (l.length : ℝ) * ((N : ℝ) ^ L)⁻¹ := by
  induction l generalizing a a₀ with
  | nil => simp
  | cons b rest ih =>
    have hb := hl b List.mem_cons_self
    have hrest : ∀ u ∈ rest, 0 ≤ u ∧ u ≤ 1 := fun u hu ↦ hl u (List.mem_cons_of_mem b hu)
    have hab := approxMul_mem_Icc N L ha0 ha1 hb.1 hb.2
    simp only [List.foldl_cons, List.prod_cons, ← mul_assoc, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    have hih := ih hab.1 hab.2 (mul_nonneg ha₀0 hb.1) (by nlinarith) hrest
    have htri : |approxMul N L a b - a₀ * b| ≤
        |approxMul N L a b - a * b| + |(a - a₀) * b| := by
      have : approxMul N L a b - a₀ * b = (approxMul N L a b - a * b) + (a - a₀) * b := by ring
      rw [this]; exact abs_add_le _ _
    have hmul_err := abs_approxMul_sub_mul_le hN hL ha0 ha1 hb.1 hb.2
    have hscale : |(a - a₀) * b| ≤ |a - a₀| := by
      rw [abs_mul, abs_of_nonneg hb.1]; exact mul_le_of_le_one_right (abs_nonneg _) hb.2
    linarith

/-- For any multi-index $p$ of degree $|p| \ge 1$, the approximate monomial vanishes at the zero
vector. -/
theorem approxVecMonomial_zero {d : ℕ} (N L : ℕ) {p : Fin d → ℕ}
    (hp : 1 ≤ multiIndexDeg p) :
    approxVecMonomial N L (0 : Fin d → ℝ) p = 0 := by
  unfold approxVecMonomial
  have hlen : 1 ≤ ((monomialFactors p).map (0 : Fin d → ℝ)).length := by simpa using hp
  cases hlist : (monomialFactors p).map (0 : Fin d → ℝ) with
  | nil => rw [hlist] at hlen; simp at hlen
  | cons a rest =>
    have hall : ∀ u ∈ a :: rest, u = 0 := by
      intro u hu; rw [← hlist, List.mem_map] at hu; rcases hu with ⟨i, _, rfl⟩; rfl
    have ha : a = 0 := hall a List.mem_cons_self
    subst ha; exact foldl_approxMul_zero N L rest (fun u hu ↦ hall u (List.mem_cons_of_mem 0 hu))

/-- For any $\boldsymbol{x} \in [0, 1]^d$ and any multi-index $p$ with $|p| \ge 1$, the approximate
monomial lies in $[0, 1]$. -/
theorem approxVecMonomial_mem_Icc {d : ℕ} (N L : ℕ) {x : Fin d → ℝ}
    (hx : VecInUnitCube x) {p : Fin d → ℕ} (hp : 1 ≤ multiIndexDeg p) :
    0 ≤ approxVecMonomial N L x p ∧ approxVecMonomial N L x p ≤ 1 := by
  unfold approxVecMonomial
  have hlen : 1 ≤ ((monomialFactors p).map x).length := by simpa using hp
  cases hlist : (monomialFactors p).map x with
  | nil => rw [hlist] at hlen; simp at hlen
  | cons a rest =>
    have hall : ∀ u ∈ a :: rest, 0 ≤ u ∧ u ≤ 1 := by
      intro u hu; rw [← hlist, List.mem_map] at hu; rcases hu with ⟨i, _, rfl⟩
      exact (vecInUnitCube_def x).mp hx i
    have ha := hall a List.mem_cons_self
    exact foldl_approxMul_mem_Icc N L ha.1 ha.2 (fun u hu ↦ hall u (List.mem_cons_of_mem a hu))

/-- Error bound
$|\tilde{\psi}_{N, L}(\boldsymbol{x}; \boldsymbol{p}) - \boldsymbol{x}^{\boldsymbol{p}}|
\le (|\boldsymbol{p}| - 1) N^{-L}$ for $\boldsymbol{x} \in [0, 1]^d$ and $|\boldsymbol{p}| \ge 1$.
-/
theorem abs_approxVecMonomial_sub_le {d N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {x : Fin d → ℝ} (hx : VecInUnitCube x) {p : Fin d → ℕ} (hp : 1 ≤ multiIndexDeg p) :
    |approxVecMonomial N L x p - vecMonomial x p| ≤
      ((multiIndexDeg p - 1 : ℕ) : ℝ) * ((N : ℝ) ^ L)⁻¹ := by
  unfold approxVecMonomial; rw [← prod_map_monomialFactors x p]
  have hlen : ((monomialFactors p).map x).length = multiIndexDeg p := by simp
  cases hlist : (monomialFactors p).map x with
  | nil =>
    have h0 : multiIndexDeg p = 0 := by simpa [hlist] using hlen.symm
    omega
  | cons a rest =>
    have hall : ∀ u ∈ a :: rest, 0 ≤ u ∧ u ≤ 1 := by
      intro u hu; rw [← hlist, List.mem_map] at hu; rcases hu with ⟨i, _, rfl⟩
      exact (vecInUnitCube_def x).mp hx i
    have ha := hall a List.mem_cons_self
    have hrest : ∀ u ∈ rest, 0 ≤ u ∧ u ≤ 1 := fun u hu ↦ hall u (List.mem_cons_of_mem a hu)
    simp only [approxListProd, List.prod_cons]
    have hbound := abs_foldl_approxMul_sub_mul_prod_le hN hL ha.1 ha.2 ha.1 ha.2 hrest
    rw [sub_self, abs_zero, zero_add] at hbound
    have hrest_len : rest.length = multiIndexDeg p - 1 := by
      have hlen' : rest.length + 1 = multiIndexDeg p := by simpa [hlist] using hlen
      omega
    simpa [hrest_len] using hbound

/-! ## Section 5.2 & Section 7.1: Bounded-Degree Multi-Indices -/

/-- The finite set of non-zero multi-indices $p \in \mathbb{N}^d$ of total degree
$1 \le |p| \le s$. -/
def boundedMultiIndices (d s : ℕ) : Finset (Fin d → ℕ) :=
  (weakCompositionsLe d s).filter (fun p ↦ 1 ≤ multiIndexDeg p)

theorem boundedMultiIndices_def (d s : ℕ) :
    boundedMultiIndices d s =
      (weakCompositionsLe d s).filter (fun p ↦ 1 ≤ multiIndexDeg p) := by rfl

@[simp] theorem mem_boundedMultiIndices_iff {d s : ℕ} {p : Fin d → ℕ} :
    p ∈ boundedMultiIndices d s ↔ 1 ≤ multiIndexDeg p ∧ multiIndexDeg p ≤ s := by
  simp only [boundedMultiIndices, Finset.mem_filter, mem_weakCompositionsLe_iff,
    multiIndexDeg_def, and_comm]

/-- The number of non-zero multi-indices $p \in \mathbb{N}^d$ ($d \ge 1$) of total degree
$1 \le |p| \le s$ is at most $s d^s$. -/
theorem card_boundedMultiIndices_le {d : ℕ} (hd : 0 < d) (s : ℕ) :
    (boundedMultiIndices d s).card ≤ s * d ^ s := by
  have hsub : boundedMultiIndices d s ⊆
      (Finset.Icc 1 s).biUnion (fun i ↦ weakCompositions d i) := by
    intro p hp; rw [mem_boundedMultiIndices_iff] at hp; rw [Finset.mem_biUnion]
    exact ⟨multiIndexDeg p, Finset.mem_Icc.mpr hp,
      mem_weakCompositions_iff.mpr (multiIndexDeg_def p).symm⟩
  calc
    (boundedMultiIndices d s).card
        ≤ ((Finset.Icc 1 s).biUnion (fun i ↦ weakCompositions d i)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.Icc 1 s, (weakCompositions d i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.Icc 1 s, d ^ s := by
          refine Finset.sum_le_sum (fun i hi ↦ ?_)
          rw [Finset.mem_Icc] at hi; rw [card_weakCompositions_eq_choose hd i]
          exact le_trans (choose_add_sub_one_le_pow hd i) (Nat.pow_le_pow_right hd hi.2)
    _ = s * d ^ s := by simp

/-- The number of non-zero multi-indices $p \in \mathbb{N}^d$ ($d \ge 1$) of total degree
$1 \le |p| \le s$ is at most $(2d)^s$. -/
theorem card_boundedMultiIndices_le_two_mul_pow {d s : ℕ} (hd : 0 < d) :
    (boundedMultiIndices d s).card ≤ (2 * d) ^ s := by
  have hcard : (boundedMultiIndices d s).card = (rankedMultiIndexTuples d s 1).card := by
    refine Finset.card_bij (fun (p : Fin d → ℕ) _ ↦ (fun _ : Fin 1 ↦ p)) ?_ ?_ ?_
    · intro p hp
      rw [mem_boundedMultiIndices_iff] at hp
      rw [mem_rankedMultiIndexTuples_iff]
      simpa using hp
    · intro p₁ _ p₂ _ hEq
      exact congr_fun hEq 0
    · intro q hq
      rw [mem_rankedMultiIndexTuples_iff] at hq
      refine ⟨q 0, ?_, ?_⟩
      · rw [mem_boundedMultiIndices_iff]
        simpa using hq
      · ext k; fin_cases k; rfl
  rw [hcard]
  exact card_rankedMultiIndexTuples_le_two_mul_pow hd

/-! ## Section 4.2 & Section 6: Rank-1 Monomial Column-Symmetric Approximation -/

/-- Approximate rank-$1$ monomial column-symmetric polynomial
$\sum_{j=1}^n \tilde{\psi}_{N, L}(\boldsymbol{x}_j; \boldsymbol{p})$ over
$\boldsymbol{X} = (\boldsymbol{x}_1, \dots, \boldsymbol{x}_n) \in \mathbb{R}^{d \times n}$. -/
def approxMonomialColSymRankOne (N L : ℕ) {d n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℕ) : ℝ :=
  ∑ j : Fin n, approxVecMonomial N L (matrixCol X j) p

theorem approxMonomialColSymRankOne_def (N L : ℕ) {d n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℕ) :
    approxMonomialColSymRankOne N L X p =
      ∑ j : Fin n, approxVecMonomial N L (matrixCol X j) p := by rfl

/-- For $\boldsymbol{X} \in [0, 1]^{d \times n}$ and $|\boldsymbol{p}| \ge 1$, the approximate
rank-$1$ monomial column-symmetric polynomial lies in $[0, n]$. -/
theorem approxMonomialColSymRankOne_mem_Icc (N L : ℕ) {d n : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X)
    {p : Fin d → ℕ} (hp : 1 ≤ multiIndexDeg p) :
    0 ≤ approxMonomialColSymRankOne N L X p ∧
      approxMonomialColSymRankOne N L X p ≤ (n : ℝ) := by
  refine ⟨Finset.sum_nonneg (fun j _ ↦
    (approxVecMonomial_mem_Icc N L (matrixCol_inUnitCube hX j) hp).1), ?_⟩
  calc
    approxMonomialColSymRankOne N L X p
        ≤ ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ ↦
            (approxVecMonomial_mem_Icc N L (matrixCol_inUnitCube hX j) hp).2)
    _ = (n : ℝ) := by simp

/-- The approximation error of the rank-$1$ monomial column-symmetric polynomial
$m_{\boldsymbol{p}}(\boldsymbol{X})$ on $[0, 1]^{d \times n}$ is at most
$n(|\boldsymbol{p}| - 1) N^{-L}$. -/
theorem abs_approxMonomialColSymRankOne_sub_le {d n N L : ℕ}
    (hN : 0 < N) (hL : 0 < L)
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X)
    {p : Fin d → ℕ} (hp : 1 ≤ multiIndexDeg p) :
    |approxMonomialColSymRankOne N L X p - monomialColSym (fun _ : Fin 1 ↦ p) X| ≤
      (n : ℝ) * ((multiIndexDeg p - 1 : ℕ) : ℝ) * ((N : ℝ) ^ L)⁻¹ := by
  rw [approxMonomialColSymRankOne_def, monomialColSym_rank_one, ← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin n, (approxVecMonomial N L (matrixCol X j) p - vecMonomial (matrixCol X j) p)|
        ≤ ∑ j : Fin n,
            |approxVecMonomial N L (matrixCol X j) p - vecMonomial (matrixCol X j) p| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ((multiIndexDeg p - 1 : ℕ) : ℝ) * ((N : ℝ) ^ L)⁻¹ :=
          Finset.sum_le_sum (fun j _ ↦
            abs_approxVecMonomial_sub_le hN hL (matrixCol_inUnitCube hX j) hp)
    _ = (n : ℝ) * ((multiIndexDeg p - 1 : ℕ) : ℝ) * ((N : ℝ) ^ L)⁻¹ := by
          simp [mul_assoc]

/-! ## Section 4.2 & Section 7: Recursive Higher-Rank Monomial Column-Symmetric Approximation -/

/-- Recursive approximation of the rank-$r$ monomial column-symmetric polynomial
$m_{\boldsymbol{p}_1, \dots, \boldsymbol{p}_r}(\boldsymbol{X})$ for
$\boldsymbol{X} \in [0, 1]^{d \times n}$, using the polarized product approximation
$\tilde{g}_{Lk}$ and clamping to $[0, P(n, r)]$. -/
def approxMonomialColSym (N L : ℕ) {d n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) : ∀ {r : ℕ}, (Fin r → Fin d → ℕ) → ℝ
  | 0, _ => 1
  | 1, p => approxMonomialColSymRankOne N L X (p 0)
  | r' + 2, p =>
      if r' + 1 ≤ n then
        let p_init : Fin (r' + 1) → Fin d → ℕ := Fin.init p
        let q : Fin d → ℕ := p (Fin.last (r' + 1))
        clamp (Nat.descFactorial n (r' + 2) : ℝ)
          (((n : ℝ) * (Nat.descFactorial n (r' + 1) : ℝ)) *
            approxMulRaw N L
              (approxMonomialColSym N L X p_init / (Nat.descFactorial n (r' + 1) : ℝ))
              (approxMonomialColSymRankOne N L X q / (n : ℝ)) -
            ∑ j : Fin (r' + 1),
              approxMonomialColSym N L X (Function.update p_init j (p_init j + q)))
      else 0

@[simp]
theorem approxMonomialColSym_zero (N L : ℕ) {d n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (p : Fin 0 → Fin d → ℕ) :
    approxMonomialColSym N L X p = 1 := by rfl

@[simp]
theorem approxMonomialColSym_one (N L : ℕ) {d n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (p : Fin 1 → Fin d → ℕ) :
    approxMonomialColSym N L X p = approxMonomialColSymRankOne N L X (p 0) := by rfl

theorem approxMonomialColSym_succ_succ (N L : ℕ) {d n r' : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (p : Fin (r' + 2) → Fin d → ℕ) :
    approxMonomialColSym N L X p =
      if r' + 1 ≤ n then
        let p_init : Fin (r' + 1) → Fin d → ℕ := Fin.init p
        let q : Fin d → ℕ := p (Fin.last (r' + 1))
        clamp (Nat.descFactorial n (r' + 2) : ℝ)
          (((n : ℝ) * (Nat.descFactorial n (r' + 1) : ℝ)) *
            approxMulRaw N L
              (approxMonomialColSym N L X p_init / (Nat.descFactorial n (r' + 1) : ℝ))
              (approxMonomialColSymRankOne N L X q / (n : ℝ)) -
            ∑ j : Fin (r' + 1),
              approxMonomialColSym N L X (Function.update p_init j (p_init j + q)))
      else 0 := by rfl

/-- For any $\boldsymbol{X} \in [0, 1]^{d \times n}$ and any tuple
$\boldsymbol{p} = (\boldsymbol{p}_1, \dots, \boldsymbol{p}_r)$ with $|\boldsymbol{p}_k| \ge 1$, the
approximate rank-$r$ monomial column-symmetric polynomial lies in $[0, P(n, r)]$. -/
theorem approxMonomialColSym_mem_Icc (N L : ℕ) {d n r : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X)
    (p : Fin r → Fin d → ℕ) (hp : ∀ k : Fin r, 1 ≤ multiIndexDeg (p k)) :
    0 ≤ approxMonomialColSym N L X p ∧
      approxMonomialColSym N L X p ≤ (Nat.descFactorial n r : ℝ) := by
  rcases r with _ | _ | r'
  · simp [Nat.descFactorial_zero]
  · simpa [Nat.descFactorial_one] using approxMonomialColSymRankOne_mem_Icc N L hX (hp 0)
  · rw [approxMonomialColSym_succ_succ]
    by_cases hle : r' + 1 ≤ n
    · simp only [hle, ↓reduceIte]
      have hnonneg : (0 : ℝ) ≤ (Nat.descFactorial n (r' + 2) : ℝ) := Nat.cast_nonneg _
      exact ⟨clamp_nonneg hnonneg _, clamp_le hnonneg _⟩
    · simp only [hle, ↓reduceIte]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩

private theorem succ_descFactorial_succ (a b : ℕ) :
    Nat.descFactorial (a + 1) (b + 1) = (a + 1) * Nat.descFactorial a b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ (a + 1) (b + 1), ih, Nat.descFactorial_succ a b,
      Nat.succ_sub_succ_eq_sub]
    ring

private theorem pow_le_descFactorial_add_sub_one (n r : ℕ) :
    n ^ r ≤ Nat.descFactorial (n + r - 1) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases r with _ | r'
    · simp
    · have h1 : n + (r' + 2) - 1 = (n + (r' + 1) - 1) + 1 := by omega
      rw [h1, succ_descFactorial_succ (n + (r' + 1) - 1) (r' + 1), pow_succ']
      have h2 : n ≤ (n + (r' + 1) - 1) + 1 := by omega
      exact Nat.mul_le_mul h2 ih

private theorem one_le_prod_multiIndexDeg_add_one {d r : ℕ} (p : Fin r → Fin d → ℕ) :
    (1 : ℝ) ≤ ∏ k : Fin r, ((multiIndexDeg (p k) : ℝ) + 1) := by
  have hnat : 1 ≤ ∏ k : Fin r, (multiIndexDeg (p k) + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun k _ ↦ Nat.succ_ne_zero _))
  exact_mod_cast hnat

private theorem prod_multiIndexDeg_update_le {d r : ℕ}
    (p : Fin r → Fin d → ℕ) (q : Fin d → ℕ) (j : Fin r) :
    (∏ k : Fin r, ((multiIndexDeg (Function.update p j (p j + q) k) : ℝ) + 1)) ≤
      (∏ k : Fin r, ((multiIndexDeg (p k) : ℝ) + 1)) * ((multiIndexDeg q : ℝ) + 1) := by
  classical
  have h1 :=
    Finset.mul_prod_erase Finset.univ
      (fun k : Fin r ↦ ((multiIndexDeg (Function.update p j (p j + q) k) : ℝ) + 1))
      (Finset.mem_univ j)
  have h2 :=
    Finset.mul_prod_erase Finset.univ
      (fun k : Fin r ↦ ((multiIndexDeg (p k) : ℝ) + 1))
      (Finset.mem_univ j)
  have herase :
      (∏ k ∈ Finset.univ.erase j,
        ((multiIndexDeg (Function.update p j (p j + q) k) : ℝ) + 1)) =
      ∏ k ∈ Finset.univ.erase j, ((multiIndexDeg (p k) : ℝ) + 1) := by
    refine Finset.prod_congr rfl (fun k hk ↦ ?_)
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [← h1, ← h2, herase, Function.update_self, multiIndexDeg_add, Nat.cast_add]
  have hrest_nonneg :
      (0 : ℝ) ≤ ∏ k ∈ Finset.univ.erase j, ((multiIndexDeg (p k) : ℝ) + 1) :=
    Finset.prod_nonneg (fun k _ ↦ by positivity)
  have hfactor :
      (multiIndexDeg (p j) : ℝ) + (multiIndexDeg q : ℝ) + 1 ≤
        ((multiIndexDeg (p j) : ℝ) + 1) * ((multiIndexDeg q : ℝ) + 1) := by
    exact_mod_cast add_add_one_le_mul (a := multiIndexDeg (p j)) (b := multiIndexDeg q)
  nlinarith

/-- Inductive error bound for higher-rank monomial column-symmetric polynomials: for $r \ge 1$,
$\boldsymbol{X} \in [0, 1]^{d \times n}$, and $|\boldsymbol{p}_k| \ge 1$,
$|\mathrm{approxMonomialColSym}\ N\ L\ \boldsymbol{X}\ \boldsymbol{p} -
m_{\boldsymbol{p}}(\boldsymbol{X})| \le (P(n + r - 1, r) \prod_{k=1}^r (|\boldsymbol{p}_k| + 1) -
n^r) N^{-L}$. -/
theorem abs_approxMonomialColSym_sub_le {d n r N L : ℕ}
    (hN : 0 < N) (hL : 0 < L) (hr : 1 ≤ r)
    (p : Fin r → Fin d → ℕ) (hp : ∀ k : Fin r, 1 ≤ multiIndexDeg (p k))
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X) :
    |approxMonomialColSym N L X p - monomialColSym p X| ≤
      ((Nat.descFactorial (n + r - 1) r : ℝ) *
        (∏ k : Fin r, ((multiIndexDeg (p k) : ℝ) + 1)) - (n : ℝ) ^ r) *
        ((N : ℝ) ^ L)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero =>
    have hp_eq : (fun _ : Fin 1 ↦ p 0) = p := by ext k; fin_cases k; rfl
    have hmon_eq : monomialColSym p X = monomialColSym (fun _ : Fin 1 ↦ p 0) X :=
      congr_arg (fun q ↦ monomialColSym q X) hp_eq.symm
    rw [approxMonomialColSym_one, hmon_eq]
    refine le_trans (abs_approxMonomialColSymRankOne_sub_le hN hL hX (hp 0)) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (Nat.descFactorial (n + (0 + 1) - 1) (0 + 1) : ℝ) = (n : ℝ) := by simp
    have h2 : (∏ k : Fin (0 + 1), ((multiIndexDeg (p k) : ℝ) + 1)) =
        (multiIndexDeg (p 0) : ℝ) + 1 := Fin.prod_univ_one _
    have h3 : (n : ℝ) ^ (0 + 1) = (n : ℝ) := pow_one _
    rw [h1, h2, h3]
    have hdeg1 : 1 ≤ multiIndexDeg (p 0) := hp 0
    have hsub : ((multiIndexDeg (p 0) - 1 : ℕ) : ℝ) = (multiIndexDeg (p 0) : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (R := ℝ) hdeg1
    rw [hsub]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  | succ r' ih =>
    let p_init : Fin (r' + 1) → Fin d → ℕ := Fin.init p
    let q : Fin d → ℕ := p (Fin.last (r' + 1))
    have hsnoc : Fin.snoc p_init q = p := Fin.snoc_init_self p
    have hp_init : ∀ k : Fin (r' + 1), 1 ≤ multiIndexDeg (p_init k) := fun k ↦ hp k.castSucc
    have hq : 1 ≤ multiIndexDeg q := hp (Fin.last (r' + 1))
    change |approxMonomialColSym N L X p - monomialColSym p X| ≤
      ((Nat.descFactorial (n + (r' + 2) - 1) (r' + 2) : ℝ) *
        (∏ k : Fin (r' + 2), ((multiIndexDeg (p k) : ℝ) + 1)) - (n : ℝ) ^ (r' + 2)) *
        ((N : ℝ) ^ L)⁻¹
    rw [approxMonomialColSym_succ_succ]
    by_cases hle : r' + 1 ≤ n
    · simp only [hle, ↓reduceIte]
      have hclamp :=
        abs_clamp_sub_le (M := (Nat.descFactorial n (r' + 2) : ℝ))
          (x := ((n : ℝ) * (Nat.descFactorial n (r' + 1) : ℝ)) *
            approxMulRaw N L
              (approxMonomialColSym N L X p_init / (Nat.descFactorial n (r' + 1) : ℝ))
              (approxMonomialColSymRankOne N L X q / (n : ℝ)) -
            ∑ j : Fin (r' + 1),
              approxMonomialColSym N L X (Function.update p_init j (p_init j + q)))
          (monomialColSym_nonneg p hX) (monomialColSym_le_descFactorial p hX)
      refine le_trans hclamp ?_
      have hexp :
          monomialColSym p X =
            monomialColSym p_init X * monomialColSym (fun _ : Fin 1 ↦ q) X -
              ∑ j : Fin (r' + 1),
                monomialColSym (Function.update p_init j (p_init j + q)) X := by
        rw [← hsnoc, monomialColSym_snoc]
      let Pnm : ℝ := (Nat.descFactorial n (r' + 1) : ℝ)
      let Qnm : ℝ := (Nat.descFactorial (n + (r' + 1) - 1) (r' + 1) : ℝ)
      let P_init : ℝ := ∏ k : Fin (r' + 1), ((multiIndexDeg (p_init k) : ℝ) + 1)
      let Dq : ℝ := (multiIndexDeg q : ℝ)
      let M_r : ℝ := monomialColSym p_init X
      let M_1 : ℝ := monomialColSym (fun _ : Fin 1 ↦ q) X
      let Mhat_r : ℝ := approxMonomialColSym N L X p_init
      let Mhat_1 : ℝ := approxMonomialColSymRankOne N L X q
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        exact_mod_cast this
      have hPnm_pos : 0 < Pnm := by
        dsimp [Pnm]
        have : 0 < Nat.descFactorial n (r' + 1) := Nat.descFactorial_pos.mpr hle
        exact_mod_cast this
      have hMhat_r_Icc := approxMonomialColSym_mem_Icc N L hX p_init hp_init
      have hMhat_1_Icc := approxMonomialColSymRankOne_mem_Icc N L hX hq
      have hdiv_r0 : 0 ≤ Mhat_r / Pnm := div_nonneg hMhat_r_Icc.1 (le_of_lt hPnm_pos)
      have hdiv_r1 : Mhat_r / Pnm ≤ 1 := (div_le_one hPnm_pos).mpr hMhat_r_Icc.2
      have hdiv_10 : 0 ≤ Mhat_1 / (n : ℝ) := div_nonneg hMhat_1_Icc.1 (le_of_lt hn_pos)
      have hdiv_11 : Mhat_1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hMhat_1_Icc.2
      have hmul_raw :
          |((n : ℝ) * Pnm) * approxMulRaw N L (Mhat_r / Pnm) (Mhat_1 / (n : ℝ)) -
              Mhat_r * Mhat_1| ≤
            (n : ℝ) * Pnm * ((N : ℝ) ^ L)⁻¹ := by
        have hprod_eq :
            ((n : ℝ) * Pnm) * ((Mhat_r / Pnm) * (Mhat_1 / (n : ℝ))) = Mhat_r * Mhat_1 := by
          have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          have hP_ne : Pnm ≠ 0 := ne_of_gt hPnm_pos
          field_simp [hn_ne, hP_ne]
        rw [← hprod_eq, ← mul_sub, abs_mul, abs_of_pos (mul_pos hn_pos hPnm_pos)]
        exact mul_le_mul_of_nonneg_left
          (le_of_lt (abs_approxMulRaw_sub_mul_lt hN hL hdiv_r0 hdiv_r1 hdiv_10 hdiv_11))
          (le_of_lt (mul_pos hn_pos hPnm_pos))
      have hM1_Icc : 0 ≤ M_1 ∧ M_1 ≤ (n : ℝ) :=
        ⟨monomialColSym_nonneg (fun _ : Fin 1 ↦ q) hX,
          by simpa using monomialColSym_le_descFactorial (fun _ : Fin 1 ↦ q) hX⟩
      have herr_r :
          |Mhat_r - M_r| ≤ (Qnm * P_init - (n : ℝ) ^ (r' + 1)) * ((N : ℝ) ^ L)⁻¹ :=
        ih (Nat.succ_pos r') p_init hp_init
      have herr_1 : |Mhat_1 - M_1| ≤ (n : ℝ) * (Dq - 1) * ((N : ℝ) ^ L)⁻¹ := by
        have hsub : ((multiIndexDeg q - 1 : ℕ) : ℝ) = Dq - 1 := by
          dsimp [Dq]
          exact_mod_cast Nat.cast_sub (R := ℝ) hq
        rw [← hsub]
        exact abs_approxMonomialColSymRankOne_sub_le hN hL hX hq
      have herr_term1 :
          |(Mhat_r - M_r) * M_1| ≤
            (n : ℝ) * (Qnm * P_init - (n : ℝ) ^ (r' + 1)) * ((N : ℝ) ^ L)⁻¹ := by
        rw [abs_mul, abs_of_nonneg hM1_Icc.1, mul_comm]
        calc
          M_1 * |Mhat_r - M_r|
              ≤ (n : ℝ) * ((Qnm * P_init - (n : ℝ) ^ (r' + 1)) * ((N : ℝ) ^ L)⁻¹) :=
                mul_le_mul hM1_Icc.2 herr_r (abs_nonneg _) (le_of_lt hn_pos)
          _ = (n : ℝ) * (Qnm * P_init - (n : ℝ) ^ (r' + 1)) * ((N : ℝ) ^ L)⁻¹ := by ring
      have herr_term2 :
          |Mhat_r * (Mhat_1 - M_1)| ≤ Pnm * ((n : ℝ) * (Dq - 1)) * ((N : ℝ) ^ L)⁻¹ := by
        rw [abs_mul, abs_of_nonneg hMhat_r_Icc.1]
        calc
          Mhat_r * |Mhat_1 - M_1|
              ≤ Pnm * ((n : ℝ) * (Dq - 1) * ((N : ℝ) ^ L)⁻¹) :=
                mul_le_mul hMhat_r_Icc.2 herr_1 (abs_nonneg _) (le_of_lt hPnm_pos)
          _ = Pnm * ((n : ℝ) * (Dq - 1)) * ((N : ℝ) ^ L)⁻¹ := by ring
      have herr_upd : ∀ j : Fin (r' + 1),
          |approxMonomialColSym N L X (Function.update p_init j (p_init j + q)) -
              monomialColSym (Function.update p_init j (p_init j + q)) X| ≤
            (Qnm * (P_init * (Dq + 1)) - (n : ℝ) ^ (r' + 1)) * ((N : ℝ) ^ L)⁻¹ := by
        intro j
        have hp_upd : ∀ k : Fin (r' + 1),
            1 ≤ multiIndexDeg (Function.update p_init j (p_init j + q) k) := by
          intro k
          by_cases hkj : k = j
          · subst hkj; rw [Function.update_self, multiIndexDeg_add]; linarith [hp_init k]
          · rw [Function.update_of_ne hkj]; exact hp_init k
        refine le_trans (ih (Nat.succ_pos r') _ hp_upd) ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hprod_le := prod_multiIndexDeg_update_le p_init q j
        have hQ_nonneg : 0 ≤ Qnm := Nat.cast_nonneg _
        nlinarith
      have herr_sum :
          |∑ j : Fin (r' + 1),
            (approxMonomialColSym N L X (Function.update p_init j (p_init j + q)) -
              monomialColSym (Function.update p_init j (p_init j + q)) X)| ≤
            ((r' + 1 : ℕ) : ℝ) * (Qnm * (P_init * (Dq + 1)) - (n : ℝ) ^ (r' + 1)) *
              ((N : ℝ) ^ L)⁻¹ := by
        calc
          |∑ j : Fin (r' + 1),
              (approxMonomialColSym N L X (Function.update p_init j (p_init j + q)) -
                monomialColSym (Function.update p_init j (p_init j + q)) X)|
              ≤ ∑ j : Fin (r' + 1),
                  |approxMonomialColSym N L X (Function.update p_init j (p_init j + q)) -
                    monomialColSym (Function.update p_init j (p_init j + q)) X| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (r' + 1),
                (Qnm * (P_init * (Dq + 1)) - (n : ℝ) ^ (r' + 1)) * ((N : ℝ) ^ L)⁻¹ :=
                Finset.sum_le_sum (fun j _ ↦ herr_upd j)
          _ = ((r' + 1 : ℕ) : ℝ) * (Qnm * (P_init * (Dq + 1)) - (n : ℝ) ^ (r' + 1)) *
                ((N : ℝ) ^ L)⁻¹ := by
                simp [mul_assoc]
      have hdecomp :
          (((n : ℝ) * Pnm) * approxMulRaw N L (Mhat_r / Pnm) (Mhat_1 / (n : ℝ)) -
            ∑ j : Fin (r' + 1),
              approxMonomialColSym N L X (Function.update p_init j (p_init j + q))) -
            monomialColSym p X =
          ((((n : ℝ) * Pnm) * approxMulRaw N L (Mhat_r / Pnm) (Mhat_1 / (n : ℝ)) -
              Mhat_r * Mhat_1) +
            ((Mhat_r - M_r) * M_1 + Mhat_r * (Mhat_1 - M_1))) -
            ∑ j : Fin (r' + 1),
              (approxMonomialColSym N L X (Function.update p_init j (p_init j + q)) -
                monomialColSym (Function.update p_init j (p_init j + q)) X) := by
        rw [hexp]
        dsimp [M_r, M_1, Mhat_r, Mhat_1]
        simp only [Finset.sum_sub_distrib]
        ring
      have htri :
          |(((n : ℝ) * Pnm) * approxMulRaw N L (Mhat_r / Pnm) (Mhat_1 / (n : ℝ)) -
            ∑ j : Fin (r' + 1),
              approxMonomialColSym N L X (Function.update p_init j (p_init j + q))) -
            monomialColSym p X| ≤
          ((n : ℝ) * Pnm + (n : ℝ) * (Qnm * P_init - (n : ℝ) ^ (r' + 1)) +
            Pnm * ((n : ℝ) * (Dq - 1)) +
            ((r' + 1 : ℕ) : ℝ) * (Qnm * (P_init * (Dq + 1)) - (n : ℝ) ^ (r' + 1))) *
              ((N : ℝ) ^ L)⁻¹ := by
        rw [hdecomp]
        have h1 := abs_sub_le
          ((((n : ℝ) * Pnm) * approxMulRaw N L (Mhat_r / Pnm) (Mhat_1 / (n : ℝ)) -
            Mhat_r * Mhat_1) + ((Mhat_r - M_r) * M_1 + Mhat_r * (Mhat_1 - M_1))) 0
          (∑ j : Fin (r' + 1),
            (approxMonomialColSym N L X (Function.update p_init j (p_init j + q)) -
              monomialColSym (Function.update p_init j (p_init j + q)) X))
        rw [sub_zero, zero_sub, abs_neg] at h1
        have h2 := abs_add_le
          (((n : ℝ) * Pnm) * approxMulRaw N L (Mhat_r / Pnm) (Mhat_1 / (n : ℝ)) -
            Mhat_r * Mhat_1)
          ((Mhat_r - M_r) * M_1 + Mhat_r * (Mhat_1 - M_1))
        have h3 := abs_add_le ((Mhat_r - M_r) * M_1) (Mhat_r * (Mhat_1 - M_1))
        linarith
      refine le_trans htri ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hprod_split :
          (∏ k : Fin (r' + 2), ((multiIndexDeg (p k) : ℝ) + 1)) = P_init * (Dq + 1) := by
        rw [Fin.prod_univ_castSucc]
        rfl
      have hdesc_succ :
          (Nat.descFactorial (n + (r' + 2) - 1) (r' + 2) : ℝ) =
            ((n : ℝ) + ((r' + 1 : ℕ) : ℝ)) * Qnm := by
        have hnat : n + (r' + 2) - 1 = (n + (r' + 1) - 1) + 1 := by omega
        have hnat2 : (n + (r' + 1) - 1) + 1 = n + (r' + 1) := by omega
        rw [hnat, succ_descFactorial_succ (n + (r' + 1) - 1) (r' + 1), hnat2, Nat.cast_mul,
          Nat.cast_add]
      rw [hprod_split, hdesc_succ]
      have hPQ : Pnm ≤ Qnm := by
        dsimp [Pnm, Qnm]
        have hmono : ∀ (k a b : ℕ), a ≤ b → Nat.descFactorial a k ≤ Nat.descFactorial b k := by
          intro k; induction k with
          | zero => intro _ _ _; simp
          | succ k ihk =>
            intro a b hab
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
            exact Nat.mul_le_mul (by omega) (ihk a b hab)
        exact_mod_cast hmono (r' + 1) n (n + (r' + 1) - 1) (by omega)
      have hP1 : 1 ≤ P_init := one_le_prod_multiIndexDeg_add_one p_init
      have hP_le_QP : Pnm ≤ Qnm * P_init := by nlinarith
      have hDq_pos : 0 ≤ Dq := Nat.cast_nonneg _
      have hm_pos : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := Nat.cast_nonneg (r' + 1)
      have hnm_pos : (0 : ℝ) ≤ (n : ℝ) ^ (r' + 1) := by positivity
      have h3 : 0 ≤ (n : ℝ) * (Qnm * P_init - Pnm) * Dq :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hP_le_QP)) hDq_pos
      have h4 : 0 ≤ ((r' + 1 : ℕ) : ℝ) * (n : ℝ) ^ (r' + 1) := mul_nonneg hm_pos hnm_pos
      have hpow_succ : (n : ℝ) ^ (r' + 2) = (n : ℝ) * (n : ℝ) ^ (r' + 1) := by
        rw [pow_succ']
      rw [hpow_succ]
      have h3_expand :
          ((n : ℝ) + ((r' + 1 : ℕ) : ℝ)) * Qnm * (P_init * (Dq + 1)) -
            (n : ℝ) * (n : ℝ) ^ (r' + 1) -
            ((n : ℝ) * Pnm + (n : ℝ) * (Qnm * P_init - (n : ℝ) ^ (r' + 1)) +
              Pnm * ((n : ℝ) * (Dq - 1)) +
              ((r' + 1 : ℕ) : ℝ) * (Qnm * (P_init * (Dq + 1)) - (n : ℝ) ^ (r' + 1))) =
          (n : ℝ) * (Qnm * P_init - Pnm) * Dq + ((r' + 1 : ℕ) : ℝ) * (n : ℝ) ^ (r' + 1) := by
        ring
      linarith
    · have hgt : n < r' + 2 := by omega
      simp only [hle, ↓reduceIte, monomialColSym_of_gt p X hgt, sub_zero, abs_zero]
      refine mul_nonneg ?_ (by positivity)
      have hpow_le : (n : ℝ) ^ (r' + 2) ≤
          (Nat.descFactorial (n + (r' + 2) - 1) (r' + 2) : ℝ) := by
        exact_mod_cast pow_le_descFactorial_add_sub_one n (r' + 2)
      have hP1 : (1 : ℝ) ≤ ∏ k : Fin (r' + 2), ((multiIndexDeg (p k) : ℝ) + 1) :=
        one_le_prod_multiIndexDeg_add_one p
      nlinarith

/-- Uniform relative error bound for higher-rank monomial column-symmetric polynomials: for
$1 \le r \le s$, $\sum_{k=1}^r |\boldsymbol{p}_k| \le s$, and
$\boldsymbol{X} \in [0, 1]^{d \times n}$,
$|\mathrm{approxMonomialColSym}\ N\ L\ \boldsymbol{X}\ \boldsymbol{p} -
m_{\boldsymbol{p}}(\boldsymbol{X})| \le \frac{1}{2} 8^s N^{-L}
m_{\boldsymbol{p}}(\boldsymbol{1}_{d \times n})$. -/
theorem abs_approxMonomialColSym_sub_le_half_eight_pow {d n s r N L : ℕ}
    (hN : 0 < N) (hL : 0 < L) (hr1 : 1 ≤ r) (hrs : r ≤ s)
    (p : Fin r → Fin d → ℕ) (hp_pos : ∀ k : Fin r, 1 ≤ multiIndexDeg (p k))
    (hp_sum : (∑ k : Fin r, multiIndexDeg (p k)) ≤ s)
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : InUnitCube X) :
    |approxMonomialColSym N L X p - monomialColSym p X| ≤
      ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * monomialColSym p (onesMatrix d n) := by
  rw [monomialColSym_onesMatrix]
  by_cases hrn : r ≤ n
  · refine le_trans (abs_approxMonomialColSym_sub_le hN hL hr1 p hp_pos hX) ?_
    have hdesc_le :
        Nat.descFactorial (n + r - 1) r ≤ 2 ^ (2 * s - 1) * Nat.descFactorial n r := by
      calc
        Nat.descFactorial (n + r - 1) r
            ≤ 2 ^ (2 * r - 1) * Nat.descFactorial n r :=
              descFactorial_add_sub_one_le_two_pow hr1 hrn
        _ ≤ 2 ^ (2 * s - 1) * Nat.descFactorial n r :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hprod_le : (∏ k : Fin r, (multiIndexDeg (p k) + 1)) ≤ 2 ^ s :=
      prod_add_one_le_two_pow (fun k ↦ multiIndexDeg (p k)) hp_sum
    have hmul_nat :
        Nat.descFactorial (n + r - 1) r * (∏ k : Fin r, (multiIndexDeg (p k) + 1)) ≤
          (2 ^ (2 * s - 1) * 2 ^ s) * Nat.descFactorial n r := by
      calc
        Nat.descFactorial (n + r - 1) r * (∏ k : Fin r, (multiIndexDeg (p k) + 1))
            ≤ (2 ^ (2 * s - 1) * Nat.descFactorial n r) * 2 ^ s :=
              Nat.mul_le_mul hdesc_le hprod_le
        _ = (2 ^ (2 * s - 1) * 2 ^ s) * Nat.descFactorial n r := by ring
    have hmul_real :
        (Nat.descFactorial (n + r - 1) r : ℝ) *
            (∏ k : Fin r, ((multiIndexDeg (p k) : ℝ) + 1)) ≤
          ((8 : ℝ) ^ s / 2) * (Nat.descFactorial n r : ℝ) := by
      have hcast :
          (Nat.descFactorial (n + r - 1) r : ℝ) *
              (∏ k : Fin r, ((multiIndexDeg (p k) : ℝ) + 1)) ≤
            ((2 : ℝ) ^ (2 * s - 1) * (2 : ℝ) ^ s) * (Nat.descFactorial n r : ℝ) := by
        exact_mod_cast hmul_nat
      have hpow8 : (2 : ℝ) ^ (2 * s - 1) * (2 : ℝ) ^ s = (8 : ℝ) ^ s / 2 := by
        have h3s : (2 * s - 1) + s + 1 = 3 * s := by omega
        have h8 : (8 : ℝ) ^ s = (2 : ℝ) ^ (3 * s) := by
          have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          rw [this, ← pow_mul]
        rw [h8, ← h3s, pow_succ, pow_add]
        ring
      rwa [hpow8] at hcast
    have hpow_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ r := by positivity
    have hinv_nonneg : (0 : ℝ) ≤ ((N : ℝ) ^ L)⁻¹ := by positivity
    calc
      ((Nat.descFactorial (n + r - 1) r : ℝ) *
          (∏ k : Fin r, ((multiIndexDeg (p k) : ℝ) + 1)) - (n : ℝ) ^ r) * ((N : ℝ) ^ L)⁻¹
          ≤ ((8 : ℝ) ^ s / 2) * (Nat.descFactorial n r : ℝ) * ((N : ℝ) ^ L)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) hinv_nonneg
      _ = ((8 : ℝ) ^ s / 2) * ((N : ℝ) ^ L)⁻¹ * (Nat.descFactorial n r : ℝ) := by ring
  · have hlt : n < r := Nat.lt_of_not_ge hrn
    have hdesc0 : Nat.descFactorial n r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    have hIcc := approxMonomialColSym_mem_Icc N L hX p hp_pos
    rw [hdesc0, Nat.cast_zero] at hIcc ⊢
    have happrox0 : approxMonomialColSym N L X p = 0 := le_antisymm hIcc.2 hIcc.1
    rw [happrox0, monomialColSym_of_gt p X hlt]
    simp

end Papers.arxiv_2502_11467

end

end
