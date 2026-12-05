module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Commuting degree for
   BCK-algebras", arXiv:2504.17283v1, https://arxiv.org/abs/2504.17283v1. Original paper copyright
   (c) 2025 C. Matthew Evans, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17283.UniqueMinimum

/-!
# Possible Commuting Degrees $\mathcal{CD}(n)$ and Main Theorems 3.7 and 3.8

This module formalizes the second half of Section 3 of C. Matthew Evans, *Commuting degrees for
BCK-algebras* (`arXiv:2504.17283v1`, `Commuting_degrees.tex:441-762`):

1. **Triangular numbers $T_m$ and possible commuting degrees $\mathcal{CD}(n)$**
   (`Commuting_degrees.tex:441-445`):
   - `triangularNumber` ($T_m = m(m + 1) / 2$),
   - `possibleCommutingNumerators` and `possibleCommutingDegrees` ($\mathcal{CD}(n)$),
   - Equivalence of the increasing presentation
     $\{(3n - 2)/n^2, 3n/n^2, \ldots, (n^2 - 2)/n^2\}$ and the decreasing presentation
     $\{(n^2 - 2)/n^2, (n^2 - 4)/n^2, \ldots, (n^2 - 2T_{n - 2})/n^2\}$,
   - Cardinality $|\mathcal{CD}(n)| = T_{n - 2}$ (`card_possibleCommutingDegrees`),
   - Membership `commutingDegree_mem_possibleCommutingDegrees`: the commuting degree of every
     finite non-commutative BCK-algebra of order $n$ belongs to $\mathcal{CD}(n)$.
2. **Example 3.6 (`Commuting_degrees.tex:448-568`, Tables 4 & 5, Figure 3)**:
   - Explicit BCK-algebras realizing all values in $\mathcal{CD}(3)$, $\mathcal{CD}(4)$, and
     $\mathcal{CD}(5)$, together with the
     numerator levels of Figure 3 for $n = 3, 4, 5, 6, 7$.
3. **Theorem 3.7 (`\label{main result 1}`, `Commuting_degrees.tex:572-612`)**:
   - `main_result_1`: For every $n \ge 3$, every rational $q \in \mathcal{CD}(n)$ is achieved as
     the commuting degree of a finite non-commutative BCK-algebra of order $n$, proved via the
     inductive family $\mathbf{B}_1, \ldots, \mathbf{B}_{T_{n - 1}}$ combining $-\oplus\top$ and
     $-\sqcup\mathbf{2}$.
4. **Theorem 3.8 (`\label{main result 2}`, `Commuting_degrees.tex:691-704`)**:
   - `iUnion_possibleCommutingDegrees`, `iUnion_possibleCommutingDegrees_even`, and
     `main_result_2`:
     $$\bigcup_{n = 3}^\infty \mathcal{CD}(n) = \bigcup_{\ell \ge 2} \mathcal{CD}(2\ell)
       = \mathbb{Q} \cap (0, 1),$$
     so every rational in $(0, 1)$ is the commuting degree of a finite non-commutative BCK-algebra
     (and every rational in $(0, 1]$ is the commuting degree of a finite BCK-algebra).
5. **Example 3.9 (`\label{fig:paths for 2/5}`, `Commuting_degrees.tex:706-762`)**:
   - The three explicit non-commutative BCK-algebras of order $10$ realizing commuting degree
     $2/5 = 40/100$.
-/

public section

namespace Papers.arxiv_2504_17283

open SubtractiveBCKAlgebra

/-! ## Triangular Numbers $T_m$ (`Commuting_degrees.tex:444`) -/

/-- The $m$-th triangular number $T_m = m(m + 1) / 2$ (`Commuting_degrees.tex:444`). -/
@[expose] def triangularNumber (m : ℕ) : ℕ :=
  m * (m + 1) / 2

@[simp]
theorem triangularNumber_zero : triangularNumber 0 = 0 :=
  rfl

@[simp]
theorem triangularNumber_one : triangularNumber 1 = 1 :=
  rfl

@[simp]
theorem triangularNumber_two : triangularNumber 2 = 3 :=
  rfl

@[simp]
theorem triangularNumber_three : triangularNumber 3 = 6 :=
  rfl

@[simp]
theorem triangularNumber_four : triangularNumber 4 = 10 :=
  rfl

@[simp]
theorem triangularNumber_five : triangularNumber 5 = 15 :=
  rfl

theorem two_mul_triangularNumber (m : ℕ) :
    2 * triangularNumber m = m * (m + 1) := by
  unfold triangularNumber
  have heven : 2 ∣ m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

theorem triangularNumber_succ (m : ℕ) :
    triangularNumber (m + 1) = triangularNumber m + (m + 1) := by
  have h : 2 * triangularNumber (m + 1) = 2 * (triangularNumber m + (m + 1)) := by
    rw [Nat.mul_add, two_mul_triangularNumber, two_mul_triangularNumber]
    ring
  omega

theorem triangularNumber_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < triangularNumber m := by
  have h := two_mul_triangularNumber m
  have hprod : 0 < m * (m + 1) := Nat.mul_pos hm (Nat.succ_pos m)
  omega

theorem le_triangularNumber_sub_two {n : ℕ} (hn : 4 ≤ n) :
    n - 1 ≤ triangularNumber (n - 2) := by
  have h := two_mul_triangularNumber (n - 2)
  have h1 : 2 ≤ n - 2 := by omega
  have h2 : 2 * (n - 2 + 1) ≤ (n - 2) * (n - 2 + 1) :=
    Nat.mul_le_mul_right (n - 2 + 1) h1
  omega

theorem three_mul_sub_two_add_two_mul_triangularNumber {n : ℕ} (hn : 2 ≤ n) :
    3 * n - 2 + 2 * triangularNumber (n - 2) = n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 2 = m := by omega
  rw [hsub, two_mul_triangularNumber]
  have h1 : 3 * (m + 2) - 2 = 3 * m + 4 := by omega
  rw [h1]
  ring

/-! ## Possible Commuting Degrees $\mathcal{CD}(n)$ (`Commuting_degrees.tex:441-445`) -/

/-- The finite set of possible commuting-pair counts (numerators in $\mathcal{CD}(n)$) for a
non-commutative BCK-algebra of order $n$:
$$\{3n - 2,\, 3n,\, 3n + 2,\, \ldots,\, n^2 - 2\}
  = \{3n - 2 + 2i \mid 0 \le i < T_{n - 2}\}$$
(`Commuting_degrees.tex:442`, Figure 3 `\label{fig:numerators}`). -/
@[expose] def possibleCommutingNumerators (n : ℕ) : Finset ℕ :=
  (Finset.range (triangularNumber (n - 2))).image (fun i => 3 * n - 2 + 2 * i)

/-- The set $\mathcal{CD}(n)$ of possible commuting degrees of a non-commutative BCK-algebra of
order $n$:
$$\mathcal{CD}(n) := \left\{\frac{3n - 2}{n^2},\, \frac{3n}{n^2},\, \frac{3n + 2}{n^2},\,
  \ldots,\, \frac{n^2 - 2}{n^2}\right\}$$
(`Commuting_degrees.tex:442`). -/
@[expose] def possibleCommutingDegrees (n : ℕ) : Finset ℚ :=
  (possibleCommutingNumerators n).image (fun m : ℕ => (m : ℚ) / ((n : ℚ) ^ 2))

theorem mem_possibleCommutingNumerators_iff {n m : ℕ} :
    m ∈ possibleCommutingNumerators n ↔
      ∃ i < triangularNumber (n - 2), m = 3 * n - 2 + 2 * i := by
  simp only [possibleCommutingNumerators, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

theorem mem_possibleCommutingDegrees_iff_exists_numerator {n : ℕ} {q : ℚ} :
    q ∈ possibleCommutingDegrees n ↔
      ∃ m ∈ possibleCommutingNumerators n, q = (m : ℚ) / ((n : ℚ) ^ 2) := by
  simp only [possibleCommutingDegrees, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩

theorem mem_possibleCommutingDegrees_iff_exists_index {n : ℕ} {q : ℚ} :
    q ∈ possibleCommutingDegrees n ↔
      ∃ i < triangularNumber (n - 2),
        q = ((3 * n - 2 + 2 * i : ℕ) : ℚ) / ((n : ℚ) ^ 2) := by
  rw [mem_possibleCommutingDegrees_iff_exists_numerator]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_possibleCommutingNumerators_iff.mp hm
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨3 * n - 2 + 2 * i, mem_possibleCommutingNumerators_iff.mpr ⟨i, hi, rfl⟩, rfl⟩

/-- Cardinality of `possibleCommutingNumerators n` is $T_{n - 2}$
(`Commuting_degrees.tex:444`). -/
@[simp]
theorem card_possibleCommutingNumerators (n : ℕ) :
    (possibleCommutingNumerators n).card = triangularNumber (n - 2) := by
  unfold possibleCommutingNumerators
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro i j hij
    dsimp at hij
    omega

/-- Formula $|\mathcal{CD}(n)| = T_{n - 2} = \frac{(n - 2)(n - 1)}{2}$
(`Commuting_degrees.tex:444`). -/
@[simp]
theorem card_possibleCommutingDegrees {n : ℕ} (hn : 1 ≤ n) :
    (possibleCommutingDegrees n).card = triangularNumber (n - 2) := by
  unfold possibleCommutingDegrees
  rw [Finset.card_image_of_injective]
  · exact card_possibleCommutingNumerators n
  · intro a b hab
    have hn0 : (n : ℚ) ^ 2 ≠ 0 := by
      have hq : (0 : ℚ) < (n : ℚ) := by positivity
      exact ne_of_gt (pow_pos hq 2)
    have hEq : (a : ℚ) = (b : ℚ) := (div_left_inj₀ hn0).mp hab
    exact Nat.cast_inj.mp hEq

/-- Equivalence between the increasing presentation
$\{3n - 2, 3n, \ldots, n^2 - 2\}$ and the decreasing presentation
$\{n^2 - 2, n^2 - 4, \ldots, n^2 - 2T_{n - 2}\}$ of the numerators in $\mathcal{CD}(n)$
(`Commuting_degrees.tex:442-444`). -/
theorem possibleCommutingNumerators_eq_image_sub {n : ℕ} (hn : 2 ≤ n) :
    possibleCommutingNumerators n =
      (Finset.Icc 1 (triangularNumber (n - 2))).image (fun k => n ^ 2 - 2 * k) := by
  have hsum := three_mul_sub_two_add_two_mul_triangularNumber hn
  ext m
  rw [mem_possibleCommutingNumerators_iff, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨triangularNumber (n - 2) - i, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    refine ⟨triangularNumber (n - 2) - k, by omega, by omega⟩

/-- Decreasing presentation of $\mathcal{CD}(n)$ (`Commuting_degrees.tex:444`):
$$\mathcal{CD}(n) = \left\{\frac{n^2 - 2}{n^2},\, \frac{n^2 - 4}{n^2},\, \ldots,\,
  \frac{n^2 - 2T_{n - 2}}{n^2}\right\}.$$ -/
theorem possibleCommutingDegrees_eq_image_sub {n : ℕ} (hn : 2 ≤ n) :
    possibleCommutingDegrees n =
      (Finset.Icc 1 (triangularNumber (n - 2))).image
        (fun k : ℕ => ((n ^ 2 - 2 * k : ℕ) : ℚ) / ((n : ℚ) ^ 2)) := by
  unfold possibleCommutingDegrees
  rw [possibleCommutingNumerators_eq_image_sub hn, Finset.image_image]
  rfl

theorem mem_possibleCommutingDegrees_of_sub {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ triangularNumber (n - 2)) :
    (((n : ℚ) ^ 2 - 2 * (k : ℚ)) / ((n : ℚ) ^ 2)) ∈ possibleCommutingDegrees n := by
  rw [possibleCommutingDegrees_eq_image_sub hn, Finset.mem_image]
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, ?_⟩
  have hsum := three_mul_sub_two_add_two_mul_triangularNumber hn
  have hle : 2 * k ≤ n ^ 2 := by omega
  push_cast [Nat.cast_sub hle]
  rfl

/-- Every rational in $\mathcal{CD}(n)$ ($n \ge 3$) lies strictly between $0$ and $1$. -/
theorem possibleCommutingDegrees_subset_Ioo {n : ℕ} (hn : 3 ≤ n) {q : ℚ}
    (hq : q ∈ possibleCommutingDegrees n) : 0 < q ∧ q < 1 := by
  obtain ⟨i, hi, rfl⟩ := mem_possibleCommutingDegrees_iff_exists_index.mp hq
  have hsum := three_mul_sub_two_add_two_mul_triangularNumber (by omega : 2 ≤ n)
  have hpos_num : 0 < 3 * n - 2 + 2 * i := by omega
  have hlt_num : 3 * n - 2 + 2 * i < n ^ 2 := by omega
  have hn_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  constructor
  · exact div_pos (Nat.cast_pos.mpr hpos_num) hn_pos
  · rw [div_lt_one hn_pos]
    exact_mod_cast hlt_num

/-- Every finite non-commutative BCK-algebra $\mathbf{A}$ of order $n$ has order $n \ge 3$,
commuting-pair count in `possibleCommutingNumerators n`, and commuting degree in
$\mathcal{CD}(n)$ (`Commuting_degrees.tex:441-442`). -/
theorem card_commutingPairs_mem_possibleCommutingNumerators
    (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {n : ℕ} (hcard : Fintype.card A = n) (hnot : ¬IsCommutative A) :
    (commutingPairs A).card ∈ possibleCommutingNumerators n := by
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hle2 : n ≤ 2 := by omega
    rcases eq_or_lt_of_le hle2 with rfl | hlt2
    · exact hnot (isCommutative_of_card_eq_two A hcard)
    · have hle1 : Fintype.card A ≤ 1 := by omega
      have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hle1
      exact hnot ((SubtractiveBCKAlgebra.isCommutative_iff A).mpr
        (fun _ _ => Subsingleton.elim _ _))
  have hmin : 3 * n - 2 ≤ (commutingPairs A).card := by
    have h := three_mul_card_sub_two_le_card_commutingPairs A
    rwa [hcard] at h
  have hmax : (commutingPairs A).card ≤ n ^ 2 - 2 := by
    have h := card_commutingPairs_le_sq_sub_two_of_not_isCommutative A hnot
    rwa [hcard] at h
  have heven : Even (n ^ 2 - (commutingPairs A).card) := by
    have h := even_sq_sub_card_commutingPairs A
    rwa [hcard] at h
  rcases heven with ⟨k, hk⟩
  have h2k : n ^ 2 - (commutingPairs A).card = 2 * k := by omega
  have hsum := three_mul_sub_two_add_two_mul_triangularNumber (by omega : 2 ≤ n)
  rw [possibleCommutingNumerators_eq_image_sub (by omega : 2 ≤ n), Finset.mem_image]
  refine ⟨k, ?_, by omega⟩
  rw [Finset.mem_Icc]
  omega

/-- For any finite non-commutative BCK-algebra $\mathbf{A}$ of order $n$, its commuting degree
belongs to $\mathcal{CD}(n)$ (`Commuting_degrees.tex:441-442`). -/
theorem commutingDegree_mem_possibleCommutingDegrees
    (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {n : ℕ} (hcard : Fintype.card A = n) (hnot : ¬IsCommutative A) :
    commutingDegree A ∈ possibleCommutingDegrees n := by
  rw [mem_possibleCommutingDegrees_iff_exists_numerator]
  refine ⟨(commutingPairs A).card,
    card_commutingPairs_mem_possibleCommutingNumerators A hcard hnot, ?_⟩
  rw [commutingDegree_def, hcard]

/-! ## Example 3.6 (`Commuting_degrees.tex:448-568`, Tables 4 & 5, Figure 3) -/

/-- In Example 3.6 (`Commuting_degrees.tex:449`), $\mathrm{cd}(\mathbf{2}) = 1 = 4/4$ and
$\mathrm{cd}(\mathbf{3}^{\text{p}}) = \mathrm{cd}(\mathbf{2} \oplus \top)
= (4 + 3)/3^2 = 7/9$. -/
@[simp]
theorem card_commutingPairs_bck2 :
    (commutingPairs BCK2).card = 4 := by
  rw [(card_commutingPairs_eq_sq_iff BCK2).mpr isCommutative_bck2, card_bck2]
  rfl

@[simp]
theorem commutingDegree_bck2 :
    commutingDegree BCK2 = 1 := by
  rw [commutingDegree_def, card_commutingPairs_bck2, card_bck2]
  norm_num

@[simp]
theorem card_commutingPairs_bck3p :
    (commutingPairs BCK3p).card = 7 := by
  rw [card_commutingPairs_congr bckEquiv_bck3p_isekiExt_bck2,
    card_commutingPairs_isekiExt, card_commutingPairs_bck2]

@[simp]
theorem commutingDegree_bck3p :
    commutingDegree BCK3p = 7 / 9 := by
  rw [commutingDegree_def, card_commutingPairs_bck3p, BCK3p.card]
  norm_num

@[simp]
theorem card_commutingPairs_bck3c :
    (commutingPairs BCK3c).card = 9 := by
  rw [(card_commutingPairs_eq_sq_iff BCK3c).mpr BCK3c.isCommutative, BCK3c.card]
  rfl

@[simp]
theorem commutingDegree_bck3c :
    commutingDegree BCK3c = 1 := by
  rw [commutingDegree_def, card_commutingPairs_bck3c, BCK3c.card]
  norm_num

/-- Figure 3 (`\label{fig:numerators}`, `Commuting_degrees.tex:475-565`): explicit numerator sets
appearing in $\mathcal{CD}(n)$ for $n = 3, 4, 5, 6, 7$. -/
theorem possibleCommutingNumerators_three :
    possibleCommutingNumerators 3 = {7} := by
  decide

theorem possibleCommutingNumerators_four :
    possibleCommutingNumerators 4 = {10, 12, 14} := by
  decide

theorem possibleCommutingNumerators_five :
    possibleCommutingNumerators 5 = {13, 15, 17, 19, 21, 23} := by
  decide

theorem possibleCommutingNumerators_six :
    possibleCommutingNumerators 6 = {16, 18, 20, 22, 24, 26, 28, 30, 32, 34} := by
  decide

theorem possibleCommutingNumerators_seven :
    possibleCommutingNumerators 7 =
      {19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47} := by
  decide

/-- Notice that $\mathcal{CD}(3) = \{\frac{7}{9}\}$ (`Commuting_degrees.tex:442`). -/
theorem possibleCommutingDegrees_three :
    possibleCommutingDegrees 3 = {7 / 9} := by
  simp only [possibleCommutingDegrees, possibleCommutingNumerators_three, Finset.image_singleton]
  norm_num

/-- Table 4 (`\label{CDs for n=4}`, `Commuting_degrees.tex:452-460`): the values of
$\mathcal{CD}(4) = \{10/16, 12/16, 14/16\}$ and the three order-4 BCK-algebras
$\mathbf{3}^{\text{p}} \oplus \top$, $\mathbf{3}^{\text{c}} \oplus \top$, and
$\mathbf{3}^{\text{p}} \sqcup \mathbf{2}$ realizing them. -/
theorem possibleCommutingDegrees_four :
    possibleCommutingDegrees 4 = {10 / 16, 12 / 16, 14 / 16} := by
  simp only [possibleCommutingDegrees, possibleCommutingNumerators_four,
    Finset.image_insert, Finset.image_singleton]
  norm_num

theorem commutingDegree_table4_alg1 :
    commutingDegree (IsekiExt BCK3p) = 10 / 16 := by
  rw [commutingDegree_def, card_commutingPairs_isekiExt, card_commutingPairs_bck3p,
    IsekiExt.card, BCK3p.card]
  norm_num

theorem commutingDegree_table4_alg2 :
    commutingDegree (IsekiExt BCK3c) = 12 / 16 := by
  rw [commutingDegree_def, card_commutingPairs_isekiExt, card_commutingPairs_bck3c,
    IsekiExt.card, BCK3c.card]
  norm_num

theorem commutingDegree_table4_alg3 :
    commutingDegree (BCKUnion2 BCK3p) = 14 / 16 := by
  rw [commutingDegree_def, card_commutingPairs_bckUnion2, card_commutingPairs_bck3p,
    BCKUnion2.card, BCK3p.card]
  norm_num

/-- Table 5 (`\label{CDs for n=5}`, `Commuting_degrees.tex:462-473`): the values of
$\mathcal{CD}(5) = \{13/25, 15/25, 17/25, 19/25, 21/25, 23/25\}$ and the six order-5 BCK-algebras
realizing them. -/
theorem possibleCommutingDegrees_five :
    possibleCommutingDegrees 5 = {13 / 25, 15 / 25, 17 / 25, 19 / 25, 21 / 25, 23 / 25} := by
  simp only [possibleCommutingDegrees, possibleCommutingNumerators_five,
    Finset.image_insert, Finset.image_singleton]
  norm_num

theorem commutingDegree_table5_alg1 :
    commutingDegree (IsekiExt (IsekiExt BCK3p)) = 13 / 25 := by
  rw [commutingDegree_def, card_commutingPairs_isekiExt, card_commutingPairs_isekiExt,
    card_commutingPairs_bck3p, IsekiExt.card, IsekiExt.card, BCK3p.card]
  norm_num

theorem commutingDegree_table5_alg2 :
    commutingDegree (IsekiExt (IsekiExt BCK3c)) = 15 / 25 := by
  rw [commutingDegree_def, card_commutingPairs_isekiExt, card_commutingPairs_isekiExt,
    card_commutingPairs_bck3c, IsekiExt.card, IsekiExt.card, BCK3c.card]
  norm_num

theorem commutingDegree_table5_alg3 :
    commutingDegree (IsekiExt (BCKUnion2 BCK3p)) = 17 / 25 := by
  rw [commutingDegree_def, card_commutingPairs_isekiExt, card_commutingPairs_bckUnion2,
    card_commutingPairs_bck3p, IsekiExt.card, BCKUnion2.card, BCK3p.card]
  norm_num

theorem commutingDegree_table5_alg4 :
    commutingDegree (BCKUnion2 (IsekiExt BCK3p)) = 19 / 25 := by
  rw [commutingDegree_def, card_commutingPairs_bckUnion2, card_commutingPairs_isekiExt,
    card_commutingPairs_bck3p, BCKUnion2.card, IsekiExt.card, BCK3p.card]
  norm_num

theorem commutingDegree_table5_alg5 :
    commutingDegree (BCKUnion2 (IsekiExt BCK3c)) = 21 / 25 := by
  rw [commutingDegree_def, card_commutingPairs_bckUnion2, card_commutingPairs_isekiExt,
    card_commutingPairs_bck3c, BCKUnion2.card, IsekiExt.card, BCK3c.card]
  norm_num

theorem commutingDegree_table5_alg6 :
    commutingDegree (BCKUnion2 (BCKUnion2 BCK3p)) = 23 / 25 := by
  rw [commutingDegree_def, card_commutingPairs_bckUnion2, card_commutingPairs_bckUnion2,
    card_commutingPairs_bck3p, BCKUnion2.card, BCKUnion2.card, BCK3p.card]
  norm_num

/-! ## Theorem 3.7 (`\label{main result 1}`, `Commuting_degrees.tex:572-612`) -/

/-- Green-arrow step ($\mathbf{B}_k = \mathbf{A}_k \oplus \top$ for $1 \le k \le t = T_{n - 2}$,
`Commuting_degrees.tex:582-585, 595-598`): applying `IsekiExt` to an algebra of order $n$ with
$|C(\mathbf{A})| = 3n - 2 + 2i$ produces a non-commutative BCK-algebra of order $n + 1$ with
$|C(\mathbf{A} \oplus \top)| = 3(n + 1) - 2 + 2i$. -/
theorem card_commutingPairs_isekiExt_step (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] {n i : ℕ} (hn : 1 ≤ n)
    (hcard : (commutingPairs A).card = 3 * n - 2 + 2 * i) :
    (commutingPairs (IsekiExt A)).card = 3 * (n + 1) - 2 + 2 * i := by
  rw [card_commutingPairs_isekiExt, hcard]
  omega

/-- Red-arrow step ($\mathbf{B}_{t + 1 + r} = \mathbf{A}_{t - (n - 2) + r} \sqcup \mathbf{2}$ for
$0 \le r < n - 1$, `Commuting_degrees.tex:586-590, 599-608`): applying `BCKUnion2` to an algebra
of order $n \ge 4$ with index $i = T_{n - 2} - (n - 1) + r$ produces an algebra of order $n + 1$
with index $T_{n - 2} + r$ at level $n + 1$. -/
theorem card_commutingPairs_bckUnion2_step (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] {n r : ℕ} (hn : 4 ≤ n) (hcardA : Fintype.card A = n)
    (hPairs : (commutingPairs A).card =
      3 * n - 2 + 2 * (triangularNumber (n - 2) - (n - 1) + r)) :
    (commutingPairs (BCKUnion2 A)).card =
      3 * (n + 1) - 2 + 2 * (triangularNumber (n - 2) + r) := by
  have hle : n - 1 ≤ triangularNumber (n - 2) := le_triangularNumber_sub_two hn
  rw [card_commutingPairs_bckUnion2, hcardA, hPairs]
  omega

/-- Base case $n = 4$ of Theorem 3.7 (`Commuting_degrees.tex:452-460, 577`): every numerator
$3 \cdot 4 - 2 + 2i \in \{10, 12, 14\}$ ($0 \le i < T_2 = 3$) is realized by a finite
non-commutative BCK-algebra of order $4$. -/
theorem exists_bckAlgebra_order_four_numerator (i : ℕ) (hi : i < triangularNumber 2) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = 4 ∧ ¬IsCommutative A ∧
      (commutingPairs A).card = 10 + 2 * i := by
  change i < 3 at hi
  have : Nontrivial BCK3p := Fintype.one_lt_card_iff_nontrivial.mp (by rw [BCK3p.card]; decide)
  have : Nontrivial BCK3c := Fintype.one_lt_card_iff_nontrivial.mp (by rw [BCK3c.card]; decide)
  rcases i with _ | _ | _ | i
  · refine ⟨IsekiExt BCK3p, inferInstance, inferInstance, inferInstance, ?_,
      IsekiExt.not_isCommutative, ?_⟩
    · rw [IsekiExt.card, BCK3p.card]
    · rw [card_commutingPairs_isekiExt, card_commutingPairs_bck3p]
  · refine ⟨IsekiExt BCK3c, inferInstance, inferInstance, inferInstance, ?_,
      IsekiExt.not_isCommutative, ?_⟩
    · rw [IsekiExt.card, BCK3c.card]
    · rw [card_commutingPairs_isekiExt, card_commutingPairs_bck3c]
  · refine ⟨BCKUnion2 BCK3p, inferInstance, inferInstance, inferInstance, ?_,
      BCKUnion2.not_isCommutative_of_not_isCommutative BCK3p.not_isCommutative, ?_⟩
    · rw [BCKUnion2.card, BCK3p.card]
    · rw [card_commutingPairs_bckUnion2, card_commutingPairs_bck3p, BCK3p.card]
  · omega

/-- Inductive step of Theorem 3.7 for orders $n = m + 4 \ge 4$ (`Commuting_degrees.tex:576-611`). -/
private theorem exists_bckAlgebra_with_card_commutingPairs_add_four (m : ℕ) :
    ∀ (i : ℕ) (_ : i < triangularNumber (m + 2)),
      ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
        Fintype.card A = m + 4 ∧ ¬IsCommutative A ∧
        (commutingPairs A).card = 3 * (m + 4) - 2 + 2 * i := by
  induction m with
  | zero =>
    intro i hi
    exact exists_bckAlgebra_order_four_numerator i hi
  | succ m ih =>
    intro i hi
    rw [triangularNumber_succ] at hi
    by_cases hlt : i < triangularNumber (m + 2)
    · -- Green arrow: `B_k = A_k ⊕ ⊤` for `i < T_{n - 2}` (`Commuting_degrees.tex:582-585`).
      obtain ⟨A, instBCK, instFin, instDec, hcardA, _, hPairsA⟩ := ih i hlt
      have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      refine ⟨IsekiExt A, inferInstance, inferInstance, inferInstance, ?_,
        IsekiExt.not_isCommutative, ?_⟩
      · rw [IsekiExt.card, hcardA]
      · exact card_commutingPairs_isekiExt_step A (by omega) hPairsA
    · -- Red arrow: `B_{t + 1 + r} = A_{t - (n - 2) + r} ⊔ 2` (`Commuting_degrees.tex:586-590`).
      let r : ℕ := i - triangularNumber (m + 2)
      have hr_eq : i = triangularNumber (m + 2) + r := by omega
      have hr_lt : r < (m + 4) - 1 := by omega
      have htle : (m + 4) - 1 ≤ triangularNumber (m + 2) :=
        le_triangularNumber_sub_two (n := m + 4) (by omega)
      let idx : ℕ := triangularNumber (m + 2) - ((m + 4) - 1) + r
      have hidx_lt : idx < triangularNumber (m + 2) := by omega
      obtain ⟨A, instBCK, instFin, instDec, hcardA, hnotA, hPairsA⟩ := ih idx hidx_lt
      refine ⟨BCKUnion2 A, inferInstance, inferInstance, inferInstance, ?_,
        BCKUnion2.not_isCommutative_of_not_isCommutative hnotA, ?_⟩
      · rw [BCKUnion2.card, hcardA]
      · rw [hr_eq]
        exact card_commutingPairs_bckUnion2_step A (n := m + 4) (r := r)
          (by omega) hcardA hPairsA

/-- Inductive construction of the family $\mathbf{B}_1, \ldots, \mathbf{B}_{T_{n - 1}}$ from the
proof of Theorem 3.7 (`Commuting_degrees.tex:576-611`): for every $n \ge 3$ and every
$i < T_{n - 2}$, there exists a finite non-commutative BCK-algebra $\mathbf{A}$ of order $n$ with
$|C(\mathbf{A})| = 3n - 2 + 2i$. -/
theorem exists_bckAlgebra_with_card_commutingPairs
    {n : ℕ} (hn : 3 ≤ n) (i : ℕ) (hi : i < triangularNumber (n - 2)) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ ¬IsCommutative A ∧
      (commutingPairs A).card = 3 * n - 2 + 2 * i := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · change i < 1 at hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨BCK3p, inferInstance, inferInstance, inferInstance,
      BCK3p.card, BCK3p.not_isCommutative, card_commutingPairs_bck3p⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
    exact exists_bckAlgebra_with_card_commutingPairs_add_four m i hi

/-- Theorem 3.7 (`\label{main result 1}`, `Commuting_degrees.tex:572-574`): For every $n \ge 3$,
every commuting degree in $\mathcal{CD}(n)$ is achieved by a non-commutative BCK-algebra of
order $n$. -/
theorem main_result_1 {n : ℕ} (hn : 3 ≤ n) {q : ℚ} (hq : q ∈ possibleCommutingDegrees n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ ¬IsCommutative A ∧ commutingDegree A = q := by
  obtain ⟨i, hi, rfl⟩ := mem_possibleCommutingDegrees_iff_exists_index.mp hq
  obtain ⟨A, instBCK, instFin, instDec, hcardA, hnotA, hPairsA⟩ :=
    exists_bckAlgebra_with_card_commutingPairs hn i hi
  refine ⟨A, instBCK, instFin, instDec, hcardA, hnotA, ?_⟩
  rw [commutingDegree_def, hPairsA, hcardA]

/-- Exact characterization of $\mathcal{CD}(n)$ for $n \ge 3$: a rational $q$ lies in
$\mathcal{CD}(n)$ if and only if $q = \mathrm{cd}(\mathbf{A})$ for some non-commutative
BCK-algebra $\mathbf{A}$ of order $n$. -/
theorem mem_possibleCommutingDegrees_iff {n : ℕ} (hn : 3 ≤ n) (q : ℚ) :
    q ∈ possibleCommutingDegrees n ↔
      ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
        Fintype.card A = n ∧ ¬IsCommutative A ∧ commutingDegree A = q := by
  constructor
  · exact main_result_1 hn
  · rintro ⟨A, _, _, _, hcard, hnot, rfl⟩
    exact commutingDegree_mem_possibleCommutingDegrees A hcard hnot

/-! ## Theorem 3.8 (`\label{main result 2}`, `Commuting_degrees.tex:691-704`) -/

/-- Exact construction from the proof of Theorem 3.8 (`Commuting_degrees.tex:696-702`):
for any fraction $p / d \in \mathbb{Q} \cap (0, 1)$ represented with numerator $2 \le p < d$
(e.g., $2/5$ in Example 3.9, or any reduced fraction after scaling numerator and denominator by $2$
when the numerator is $1$), setting $n = 2d$ and $k = 2d(d - p)$ gives
$1 \le k \le 2d(d - 2) < (d - 1)(2d - 1) = T_{2d - 2}$ and
$(n^2 - 2k)/n^2 = p/d \in \mathcal{CD}(2d)$. -/
theorem mem_possibleCommutingDegrees_two_mul_of_two_le_num {p d : ℕ}
    (hp : 2 ≤ p) (hpd : p < d) :
    ((p : ℚ) / (d : ℚ)) ∈ possibleCommutingDegrees (2 * d) := by
  have hd3 : 3 ≤ d := by omega
  let k : ℕ := 2 * d * (d - p)
  have hk1 : 1 ≤ k := by
    have hdp : 1 ≤ d - p := by omega
    have h2d : 1 ≤ 2 * d := by omega
    exact Nat.mul_le_mul h2d hdp
  have hk2 : k ≤ triangularNumber (2 * d - 2) := by
    have h2T := two_mul_triangularNumber (2 * d - 2)
    have h2k_le : 2 * k ≤ 4 * d * (d - 2) := by
      have h2k_eq : 2 * k = 4 * d * (d - p) := by
        dsimp [k]
        ring
      rw [h2k_eq]
      exact Nat.mul_le_mul_left (4 * d) (by omega)
    have h4d_le : 4 * d * (d - 2) ≤ (2 * d - 2) * (2 * d - 2 + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 3 := ⟨d - 3, by omega⟩
      have hsub1 : m + 3 - 2 = m + 1 := by omega
      have hsub2 : 2 * (m + 3) - 2 = 2 * m + 4 := by omega
      rw [hsub1, hsub2]
      linarith
    omega
  have hmem := mem_possibleCommutingDegrees_of_sub (n := 2 * d) (k := k) (by omega) hk1 hk2
  have hcalc :
      (((2 * d : ℕ) : ℚ) ^ 2 - 2 * (k : ℚ)) / (((2 * d : ℕ) : ℚ) ^ 2) =
        (p : ℚ) / (d : ℚ) := by
    have hd_ne : (d : ℚ) ≠ 0 := by positivity
    have h4d_ne : (2 * (d : ℚ)) ^ 2 ≠ 0 := by positivity
    have hk_q : (k : ℚ) = 2 * (d : ℚ) * ((d : ℚ) - (p : ℚ)) := by
      dsimp [k]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two, Nat.cast_sub (le_of_lt hpd)]
    rw [hk_q, Nat.cast_mul, Nat.cast_two]
    rw [div_eq_div_iff h4d_ne hd_ne]
    ring
  rw [hcalc] at hmem
  exact hmem

/-- Every rational $q \in (0, 1)$ belongs to $\mathcal{CD}(2\ell)$ for an explicit even order
$n = 2\ell$ with $\ell = 2 \cdot q.\text{den} \ge 4 \ge 2$ (`Commuting_degrees.tex:697-704`). -/
theorem exists_even_mem_possibleCommutingDegrees {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ l ≥ 2, q ∈ possibleCommutingDegrees (2 * l) := by
  let d : ℕ := q.den
  have hd_pos : 0 < d := q.den_pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
  let p : ℕ := q.num.natAbs
  have hp_cast : (p : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have hp_pos : 1 ≤ p := by omega
  have hq_eq : q = (p : ℚ) / (d : ℚ) := by
    rw [← Rat.num_div_den q, ← hp_cast, Int.cast_natCast]
  have hpd : p < d := by
    have hd_q : (0 : ℚ) < (d : ℚ) := by positivity
    rw [hq_eq, div_lt_one hd_q] at hq1
    exact_mod_cast hq1
  refine ⟨2 * d, by omega, ?_⟩
  have hmem := mem_possibleCommutingDegrees_two_mul_of_two_le_num
    (p := 2 * p) (d := 2 * d) (by omega) (by omega)
  have hq_eq2 : ((2 * p : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ) = q := by
    have hd_ne : (d : ℚ) ≠ 0 := by positivity
    have h2d_ne : (2 : ℚ) * (d : ℚ) ≠ 0 := by positivity
    rw [hq_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_two, div_eq_div_iff h2d_ne hd_ne]
    ring
  rwa [hq_eq2] at hmem

/-- Even-order refinement of Theorem 3.8 (`Commuting_degrees.tex:704`):
$$\bigcup_{\ell \ge 2} \mathcal{CD}(2\ell) = \mathbb{Q} \cap (0, 1).$$ -/
theorem iUnion_possibleCommutingDegrees_even :
    (⋃ l ∈ {l : ℕ | 2 ≤ l}, (possibleCommutingDegrees (2 * l) : Set ℚ)) =
      Set.Ioo (0 : ℚ) 1 := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_ofPred, Finset.mem_coe, Set.mem_Ioo]
  constructor
  · rintro ⟨l, hl, hq⟩
    exact possibleCommutingDegrees_subset_Ioo (by omega) hq
  · rintro ⟨hq0, hq1⟩
    obtain ⟨l, hl, hmem⟩ := exists_even_mem_possibleCommutingDegrees hq0 hq1
    exact ⟨l, hl, hmem⟩

/-- Theorem 3.8 (`\label{main result 2}`, `Commuting_degrees.tex:691-694`):
$$\bigcup_{n = 3}^\infty \mathcal{CD}(n) = \mathbb{Q} \cap (0, 1).$$ -/
theorem iUnion_possibleCommutingDegrees :
    (⋃ n ∈ {n : ℕ | 3 ≤ n}, (possibleCommutingDegrees n : Set ℚ)) =
      Set.Ioo (0 : ℚ) 1 := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_ofPred, Finset.mem_coe, Set.mem_Ioo]
  constructor
  · rintro ⟨n, hn, hq⟩
    exact possibleCommutingDegrees_subset_Ioo hn hq
  · rintro ⟨hq0, hq1⟩
    obtain ⟨l, hl, hmem⟩ := exists_even_mem_possibleCommutingDegrees hq0 hq1
    exact ⟨2 * l, by omega, hmem⟩

/-- Theorem 3.8 (`\label{main result 2}`, `Commuting_degrees.tex:691-694`): Every rational in
$(0, 1)$ is the commuting degree of some finite non-commutative BCK-algebra (and conversely every
finite non-commutative BCK-algebra has commuting degree in $(0, 1)$). -/
theorem main_result_2 (q : ℚ) :
    (0 < q ∧ q < 1) ↔
      ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
        ¬IsCommutative A ∧ commutingDegree A = q := by
  constructor
  · rintro ⟨hq0, hq1⟩
    obtain ⟨l, hl, hmem⟩ := exists_even_mem_possibleCommutingDegrees hq0 hq1
    obtain ⟨A, instBCK, instFin, instDec, _, hnotA, hcdA⟩ :=
      main_result_1 (n := 2 * l) (by omega) hmem
    exact ⟨A, instBCK, instFin, instDec, hnotA, hcdA⟩
  · rintro ⟨A, _, _, _, hnotA, rfl⟩
    have hmem := commutingDegree_mem_possibleCommutingDegrees A rfl hnotA
    have hn3 : 3 ≤ Fintype.card A := by
      by_contra hlt
      have hle2 : Fintype.card A ≤ 2 := by omega
      rcases eq_or_lt_of_le hle2 with h2 | hlt2
      · exact hnotA (isCommutative_of_card_eq_two A h2)
      · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact hnotA ((SubtractiveBCKAlgebra.isCommutative_iff A).mpr
          (fun _ _ => Subsingleton.elim _ _))
    exact possibleCommutingDegrees_subset_Ioo hn3 hmem

/-- Corollary (`Commuting_degrees.tex:104, 130`): Every rational in $(0, 1]$ is the commuting
degree of some finite BCK-algebra. -/
theorem exists_bckAlgebra_commutingDegree_iff (q : ℚ) :
    (0 < q ∧ q ≤ 1) ↔
      ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
        0 < Fintype.card A ∧ commutingDegree A = q := by
  constructor
  · rintro ⟨hq0, hq1⟩
    rcases lt_or_eq_of_le hq1 with hlt | rfl
    · obtain ⟨l, hl, hmem⟩ := exists_even_mem_possibleCommutingDegrees hq0 hlt
      obtain ⟨A, instBCK, instFin, instDec, hcardA, _, hcdA⟩ :=
        main_result_1 (n := 2 * l) (by omega) hmem
      exact ⟨A, instBCK, instFin, instDec, by omega, hcdA⟩
    · exact ⟨BCK2, inferInstance, inferInstance, inferInstance, by decide, commutingDegree_bck2⟩
  · rintro ⟨A, _, _, _, hpos, rfl⟩
    by_cases hcomm : IsCommutative A
    · have h1 : commutingDegree A = 1 := (commutingDegree_eq_one_iff A).mpr hcomm
      rw [h1]
      exact ⟨by norm_num, le_refl 1⟩
    · obtain ⟨h0, hlt1⟩ := (main_result_2 (commutingDegree A)).mpr
        ⟨A, inferInstance, inferInstance, inferInstance, hcomm, rfl⟩
      exact ⟨h0, le_of_lt hlt1⟩

/-! ## Example 3.9 (`\label{fig:paths for 2/5}`, `Commuting_degrees.tex:706-762`) -/

/-- First order-10 BCK-algebra from Example 3.9 (`Commuting_degrees.tex:709`, Figure 5
`\label{fig:paths for 2/5}`):
$$((((((\mathbf{3}^{\text{p}} \oplus \top) \oplus \top) \oplus \top) \oplus \top)
  \sqcup \mathbf{2}) \oplus \top) \oplus \top.$$ -/
abbrev Example39Alg1 : Type :=
  IsekiExt (IsekiExt (BCKUnion2 (IsekiExt (IsekiExt (IsekiExt (IsekiExt BCK3p))))))

/-- Second order-10 BCK-algebra from Example 3.9 (`Commuting_degrees.tex:710`, Figure 5
`\label{fig:paths for 2/5}`):
$$((((((\mathbf{3}^{\text{c}} \oplus \top) \oplus \top) \oplus \top) \sqcup \mathbf{2})
  \oplus \top) \oplus \top) \oplus \top.$$ -/
abbrev Example39Alg2 : Type :=
  IsekiExt (IsekiExt (IsekiExt (BCKUnion2 (IsekiExt (IsekiExt (IsekiExt BCK3c))))))

/-- Third order-10 BCK-algebra from Example 3.9 (`Commuting_degrees.tex:711`, Figure 5
`\label{fig:paths for 2/5}`):
$$((((((\mathbf{3}^{\text{p}} \sqcup \mathbf{2}) \oplus \top) \sqcup \mathbf{2})
  \oplus \top) \oplus \top) \oplus \top) \oplus \top.$$ -/
abbrev Example39Alg3 : Type :=
  IsekiExt (IsekiExt (IsekiExt (IsekiExt (BCKUnion2 (IsekiExt (BCKUnion2 BCK3p))))))

private instance instDecidableEqMid1a :
    DecidableEq (IsekiExt (IsekiExt (IsekiExt (IsekiExt BCK3p)))) :=
  instDecidableEqIsekiExt

private instance instDecidableEqMid1b :
    DecidableEq (BCKUnion2 (IsekiExt (IsekiExt (IsekiExt (IsekiExt BCK3p))))) :=
  instDecidableEqBCKUnion2

private instance instDecidableEqMid1c :
    DecidableEq (IsekiExt (BCKUnion2 (IsekiExt (IsekiExt (IsekiExt (IsekiExt BCK3p)))))) :=
  instDecidableEqIsekiExt

instance instDecidableEqExample39Alg1 : DecidableEq Example39Alg1 :=
  instDecidableEqIsekiExt

private instance instDecidableEqMid2a :
    DecidableEq (BCKUnion2 (IsekiExt (IsekiExt (IsekiExt BCK3c)))) :=
  instDecidableEqBCKUnion2

private instance instDecidableEqMid2b :
    DecidableEq (IsekiExt (BCKUnion2 (IsekiExt (IsekiExt (IsekiExt BCK3c))))) :=
  instDecidableEqIsekiExt

private instance instDecidableEqMid2c :
    DecidableEq (IsekiExt (IsekiExt (BCKUnion2 (IsekiExt (IsekiExt (IsekiExt BCK3c)))))) :=
  instDecidableEqIsekiExt

instance instDecidableEqExample39Alg2 : DecidableEq Example39Alg2 :=
  instDecidableEqIsekiExt

private instance instDecidableEqMid3a :
    DecidableEq (IsekiExt (BCKUnion2 (IsekiExt (BCKUnion2 BCK3p)))) :=
  instDecidableEqIsekiExt

private instance instDecidableEqMid3b :
    DecidableEq (IsekiExt (IsekiExt (BCKUnion2 (IsekiExt (BCKUnion2 BCK3p))))) :=
  instDecidableEqIsekiExt

private instance instDecidableEqMid3c :
    DecidableEq (IsekiExt (IsekiExt (IsekiExt (BCKUnion2 (IsekiExt (BCKUnion2 BCK3p)))))) :=
  instDecidableEqIsekiExt

instance instDecidableEqExample39Alg3 : DecidableEq Example39Alg3 :=
  instDecidableEqIsekiExt

theorem card_example39Alg1 : Fintype.card Example39Alg1 = 10 := by
  simp [Example39Alg1]

theorem card_example39Alg2 : Fintype.card Example39Alg2 = 10 := by
  simp [Example39Alg2]

theorem card_example39Alg3 : Fintype.card Example39Alg3 = 10 := by
  simp [Example39Alg3]

theorem not_isCommutative_example39Alg1 : ¬IsCommutative Example39Alg1 := by
  have : Nontrivial (IsekiExt (BCKUnion2 (IsekiExt (IsekiExt (IsekiExt (IsekiExt BCK3p)))))) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp)
  exact IsekiExt.not_isCommutative

theorem not_isCommutative_example39Alg2 : ¬IsCommutative Example39Alg2 := by
  have : Nontrivial (IsekiExt (IsekiExt (BCKUnion2 (IsekiExt (IsekiExt (IsekiExt BCK3c)))))) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp)
  exact IsekiExt.not_isCommutative

theorem not_isCommutative_example39Alg3 : ¬IsCommutative Example39Alg3 := by
  have : Nontrivial (IsekiExt (IsekiExt (IsekiExt (BCKUnion2 (IsekiExt (BCKUnion2 BCK3p)))))) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp)
  exact IsekiExt.not_isCommutative

theorem card_commutingPairs_example39Alg1 :
    (commutingPairs Example39Alg1).card = 40 := by
  simp [Example39Alg1, card_commutingPairs_isekiExt, card_commutingPairs_bckUnion2]

theorem card_commutingPairs_example39Alg2 :
    (commutingPairs Example39Alg2).card = 40 := by
  simp [Example39Alg2, card_commutingPairs_isekiExt, card_commutingPairs_bckUnion2]

theorem card_commutingPairs_example39Alg3 :
    (commutingPairs Example39Alg3).card = 40 := by
  simp [Example39Alg3, card_commutingPairs_isekiExt, card_commutingPairs_bckUnion2]

/-- All three order-10 BCK-algebras in Example 3.9 have commuting degree $2/5$
(`Commuting_degrees.tex:707-712`, Figure 5 `\label{fig:paths for 2/5}`). -/
theorem commutingDegree_example39Alg1 :
    commutingDegree Example39Alg1 = 2 / 5 := by
  rw [commutingDegree_def, card_commutingPairs_example39Alg1, card_example39Alg1]
  norm_num

theorem commutingDegree_example39Alg2 :
    commutingDegree Example39Alg2 = 2 / 5 := by
  rw [commutingDegree_def, card_commutingPairs_example39Alg2, card_example39Alg2]
  norm_num

theorem commutingDegree_example39Alg3 :
    commutingDegree Example39Alg3 = 2 / 5 := by
  rw [commutingDegree_def, card_commutingPairs_example39Alg3, card_example39Alg3]
  norm_num

end Papers.arxiv_2504_17283
