module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessie Pitsillides, "Segre Characteristic
   Equivalence", arXiv:2506.12065 (v1), https://arxiv.org/abs/2506.12065v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12065.Enumeration

/-!
# Worked Examples and Sequence Computations for Segre Characteristic Equivalence

Formalization of all concrete worked examples, tables, and numerical sequences in
*Segre Characteristic Equivalence* (Jessie Pitsillides, `arXiv:2506.12065v1`):

- **Section 1, $10 \times 10$ Jordan matrix example (`MAIN.tex`, lines 228–242)**:
  computation of the Segre characteristic $[(2, 1), 3, 1, (2, 1)]$ for the $10 \times 10$ block
  diagonal Jordan matrix with pairwise distinct eigenvalues $\alpha, \beta, \gamma, \delta$
  (and explicitly over $\mathbb{C}$).
- **Section 2, $10 \times 10$ rank-pattern / Ferrers diagram example (`MAIN.tex`, lines 260–269)**:
  verification that any $10 \times 10$ matrix with rank pattern
  $R_A(\lambda) = [10, 7, 5, 3, 2, 1, 0, \dots]$ has nullity growth $[3, 2, 2, 1, 1, 1, 0, \dots]$
  and conjugate Jordan block partition $(6, 3, 1)$, and explicit realization by a $10 \times 10$
  Jordan matrix.
- **Section 2, $4 \times 4$ enumeration and Figure 1 (`MAIN.tex`, lines 278–349)**:
  explicit enumeration of the $p(4) = 5$ partitions of $4$ and the $P(4) = 14$ Segre
  characteristics of dimension $4$ grouped both by Jordan block partition ($1 + 2 + 2 + 4 + 5 = 14$)
  and by eigenvalue multiplicity partition ($5 + 3 + 3 + 2 + 1 = 14$).
- **Section 2, Figures 2–3 and OEIS A001970 (`MAIN.tex`, lines 351–370)**:
  exact verification of $P(0), \dots, P(11) = [1, 1, 3, 6, 14, 27, 58, 111, 223, 424, 817, 1527]$.
- **Appendix A erratum witness (`MAIN.tex`, lines 381–382)**:
  proof that the naive product formula $\sum_{\lambda \vdash 4} \prod_{a \in \lambda} p(a) = 15$
  disagrees with $P(4) = 14$ due to omitted multiset combinations on repeated parts.

## Source correspondence
- `MAIN.tex`, lines 228–242: `tenExampleMatrix`, `tenExampleSegreCharacteristic`,
  `segreCharacteristic_tenExampleMatrix`, `segreCharacteristic_tenExampleMatrix_complex`.
- `MAIN.tex`, lines 260–269: `nullityGrowthList_of_tenRankPattern`,
  `jordanBlockPartitionFromRank_of_tenRankPattern`, `exists_matrix_tenRankPattern`.
- `MAIN.tex`, lines 278–349 (`FIGURES/2segre4.png`): `card_partition_four`,
  `partitionOfPartition_four`, `natCard_segreEquiv_quotient_four_complex`,
  `allFourteenSegre4`, `allFourteenSegre4_nodup`, `allFourteenSegre4_length`.
- `MAIN.tex`, lines 351–370 (`FIGURES/2segre5.png`, `FIGURES/2segre6.png`, OEIS A001970):
  `partitionOfPartition_five`, `partitionOfPartition_six`, `oeis_A001970_prefix`.
- `MAIN.tex`, Appendix A, lines 381–382: `appendixNaiveFormula`,
  `appendixNaiveFormula_four`, `appendixNaiveFormula_four_ne_partitionOfPartition_four`.
-/

public section

namespace Papers.arxiv_2506_12065

open scoped Finset

private lemma heq_partition_of_parts_heq {m₁ m₂ : ℕ} {p₁ : Nat.Partition m₁}
    {p₂ : Nat.Partition m₂} (hm : m₁ = m₂) (hp : HEq p₁.parts p₂.parts) : HEq p₁ p₂ := by
  subst hm
  exact heq_of_eq (Nat.Partition.ext (eq_of_heq hp))

/-! ### 1. Computable evaluator for $p(k)$ and $P(n)$ (OEIS A001970) -/

/-- Pure `Nat` dynamic-programming evaluator for the partition-of-partitions function $P(n)$,
iterating `Combinatorics.weightedPartitionCompute`. -/
def partitionOfPartitionCompute (n : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCompute
    (fun k ↦ Combinatorics.weightedPartitionCompute (fun _ ↦ 1) k) n

theorem partitionOfPartition_eq_compute (n : ℕ) :
    partitionOfPartition n = partitionOfPartitionCompute n := by
  rw [partitionOfPartition_def, partitionOfPartitionCompute]
  have hwt : (fun k : ℕ ↦ Fintype.card k.Partition) =
      fun k : ℕ ↦ Combinatorics.weightedPartitionCompute (fun _ ↦ 1) k := by
    funext k
    rw [← Combinatorics.weightedPartitionCount_const_one, Combinatorics.weightedPartitionCompute_eq]
  rw [hwt, Combinatorics.weightedPartitionCompute_eq]

/-- **OEIS Sequence A001970** (`MAIN.tex`, Section 2, lines 367–370):
the first 12 values $P(0), P(1), \dots, P(11)$ are
$1, 1, 3, 6, 14, 27, 58, 111, 223, 424, 817, 1527$. -/
theorem oeis_A001970_prefix :
    (List.range 12).map partitionOfPartition =
      [1, 1, 3, 6, 14, 27, 58, 111, 223, 424, 817, 1527] := by
  have h : (List.range 12).map partitionOfPartition =
      (List.range 12).map partitionOfPartitionCompute :=
    List.map_congr_left fun k _ ↦ partitionOfPartition_eq_compute k
  rw [h]
  decide

/-- At $n = 4$ (`MAIN.tex`, line 337 & Figure 1 `2segre4.png`), $P(4) = 14$. -/
theorem partitionOfPartition_four : partitionOfPartition 4 = 14 := by
  rw [partitionOfPartition_eq_compute]; decide

/-- At $n = 5$ (`MAIN.tex`, Figure 2 `2segre5.png`), $P(5) = 27$. -/
theorem partitionOfPartition_five : partitionOfPartition 5 = 27 := by
  rw [partitionOfPartition_eq_compute]; decide

/-- At $n = 6$ (`MAIN.tex`, Figure 3 `2segre6.png`), $P(6) = 58$. -/
theorem partitionOfPartition_six : partitionOfPartition 6 = 58 := by
  rw [partitionOfPartition_eq_compute]; decide

/-- Number of Segre equivalence classes of $4 \times 4$ complex matrices (`MAIN.tex`, line 337):
$\mathrm{card}(M_4(\mathbb{C}) / {\sim_{\mathrm{Segre}}}) = 14$. -/
theorem natCard_segreEquiv_quotient_four_complex :
    Nat.card (Quotient (segreSetoid 4 ℂ)) = 14 := by
  rw [natCard_segreEquiv_quotient_complex, partitionOfPartition_four]

/-! ### 2. Section 1 example: $10 \times 10$ matrix with Segre characteristic $[(2,1),3,1,(2,1)]$ -/

private def tenBlockSizes : Fin 6 → ℕ := ![2, 1, 3, 1, 2, 1]

private lemma sum_tenBlockSizes : ∑ i : Fin 6, tenBlockSizes i = 10 := by decide

private lemma pos_tenBlockSizes : ∀ i : Fin 6, 0 < tenBlockSizes i := by decide

private def tenEigenvalues {K : Type*} (α β γ δ : K) : Fin 6 → K :=
  ![α, α, β, γ, δ, δ]

/-- The $10 \times 10$ block-diagonal Jordan matrix
$\mathrm{diag}(J_2(\alpha), J_1(\alpha), J_3(\beta), J_1(\gamma), J_2(\delta), J_1(\delta))$
displayed in `MAIN.tex`, Section 1, lines 228–241. -/
noncomputable def tenExampleMatrix {K : Type*} [Field K] (α β γ δ : K) :
    Matrix (Fin 10) (Fin 10) K :=
  Matrix.jordanNormalMatrix tenBlockSizes (tenEigenvalues α β γ δ) sum_tenBlockSizes

private def part21 : Nat.Partition 3 :=
  Nat.Partition.ofList [2, 1] (by decide)

private def part3 : Nat.Partition 3 :=
  Nat.Partition.ofList [3] (by decide)

private def part1 : Nat.Partition 1 :=
  Nat.Partition.ofList [1] (by decide)

/-- The Segre characteristic $[(2, 1), 3, 1, (2, 1)]$ of dimension $10$ (`MAIN.tex`, line 242). -/
def tenExampleSegreCharacteristic : SegreCharacteristic 10 where
  parts := ({⟨3, part21⟩, ⟨3, part3⟩, ⟨1, part1⟩, ⟨3, part21⟩} :
    Multiset (Σ m : ℕ, Nat.Partition m))
  parts_pos hx := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  parts_sum := by decide

/-- **Worked Example 1 (`MAIN.tex`, lines 228–242)**: for any four pairwise distinct eigenvalues
$\alpha, \beta, \gamma, \delta$ in an algebraically closed field $K$, the $10 \times 10$ Jordan
matrix `tenExampleMatrix α β γ δ` has Segre characteristic $[(2, 1), 3, 1, (2, 1)]$. -/
theorem segreCharacteristic_tenExampleMatrix {K : Type*} [Field K] [IsAlgClosed K]
    {α β γ δ : K}
    (hab : α ≠ β) (hac : α ≠ γ) (had : α ≠ δ)
    (hbc : β ≠ γ) (hbd : β ≠ δ) (hcd : γ ≠ δ) :
    segreCharacteristic (tenExampleMatrix α β γ δ) = tenExampleSegreCharacteristic := by
  classical
  let μ := tenEigenvalues α β γ δ
  have hspec : spectrumFinset (tenExampleMatrix α β γ δ) = {α, β, γ, δ} := by
    ext lam
    rw [mem_spectrumFinset]
    dsimp only [tenExampleMatrix]
    rw [nullityPattern_jordanNormalMatrix_self (K := K)]
    have hmem_univ :
        lam ∈ Finset.univ.image μ ↔ lam ∈ ({α, β, γ, δ} : Finset K) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, μ, tenEigenvalues]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
    constructor
    · rintro ⟨_, hpos⟩
      rw [Finset.sum_pos_iff] at hpos
      rcases hpos with ⟨i, hi, _⟩
      exact hmem_univ.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)
    · intro hlam
      rcases Finset.mem_image.mp (hmem_univ.mpr hlam) with ⟨i, _, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
          Matrix.charpoly_of_isUpperTriangular _
            (Matrix.isUpperTriangular_jordanNormalMatrix tenBlockSizes μ sum_tenBlockSizes),
          Polynomial.eval_prod]
        refine Finset.prod_eq_zero
          (i := Fin.cast sum_tenBlockSizes (finSigmaFinEquiv ⟨i, ⟨0, pos_tenBlockSizes i⟩⟩))
          (Finset.mem_univ _) ?_
        have hdiag : Matrix.jordanNormalMatrix tenBlockSizes μ sum_tenBlockSizes
            (Fin.cast sum_tenBlockSizes (finSigmaFinEquiv ⟨i, ⟨0, pos_tenBlockSizes i⟩⟩))
            (Fin.cast sum_tenBlockSizes (finSigmaFinEquiv ⟨i, ⟨0, pos_tenBlockSizes i⟩⟩)) =
            μ i := by
          rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply]
          simp
        simp [hdiag]
      · exact Finset.sum_pos (fun j _ ↦ pos_tenBlockSizes j)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hnodup : ([α, β, γ, δ] : List K).Nodup := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have hval : (spectrumFinset (tenExampleMatrix α β γ δ)).val =
      ({α, β, γ, δ} : Multiset K) := by
    have hlist : ({α, β, γ, δ} : Finset K) = ([α, β, γ, δ] : List K).toFinset := by
      ext x; simp
    rw [hspec, hlist, List.toFinset_val, hnodup.dedup]
    rfl
  refine SegreCharacteristic.ext ?_
  rw [segreCharacteristic_def, hval]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  have hpart (lam : K) (s : Finset (Fin 6)) (m : ℕ) (P : Nat.Partition m)
      (hfilt : Finset.univ.filter (fun i : Fin 6 ↦ tenEigenvalues α β γ δ i = lam) = s)
      (hm : (s.val.map tenBlockSizes).sum = m)
      (hP : s.val.map tenBlockSizes = P.parts) :
      (⟨nullityPattern (tenExampleMatrix α β γ δ) lam 10,
        jordanBlockPartitionFromRank (tenExampleMatrix α β γ δ) lam⟩ :
        Σ r : ℕ, Nat.Partition r) = ⟨m, P⟩ := by
    have hnull : nullityPattern (tenExampleMatrix α β γ δ) lam 10 = m := by
      dsimp only [tenExampleMatrix]
      rw [nullityPattern_jordanNormalMatrix_self (K := K), hfilt]
      exact hm
    refine Sigma.ext hnull (heq_partition_of_parts_heq hnull ?_)
    have hp := jordanBlockPartitionFromRank_jordanNormalMatrix_parts tenBlockSizes
      (tenEigenvalues α β γ δ) sum_tenBlockSizes pos_tenBlockSizes lam
    rw [hfilt, hP] at hp
    exact heq_of_eq hp
  have hα := hpart α {0, 1} 3 part21
    (by
      ext i; rw [Finset.mem_filter]
      fin_cases i <;> simp [tenEigenvalues, hab.symm, hac.symm, had.symm])
    (by decide) (by decide)
  have hβ := hpart β {2} 3 part3
    (by
      ext i; rw [Finset.mem_filter]
      fin_cases i <;> simp [tenEigenvalues, hab, hbc.symm, hbd.symm])
    (by decide) (by decide)
  have hγ := hpart γ {3} 1 part1
    (by
      ext i; rw [Finset.mem_filter]
      fin_cases i <;> simp [tenEigenvalues, hac, hbc, hcd.symm])
    (by decide) (by decide)
  have hδ := hpart δ {4, 5} 3 part21
    (by
      ext i; rw [Finset.mem_filter]
      fin_cases i <;> simp [tenEigenvalues, had, hbd, hcd])
    (by decide) (by decide)
  rw [hα, hβ, hγ, hδ]
  rfl

/-- Concrete complex instantiation of Worked Example 1 (`MAIN.tex`, lines 228–242) with
$\alpha = 0, \beta = 1, \gamma = 2, \delta = 3 \in \mathbb{C}$. -/
theorem segreCharacteristic_tenExampleMatrix_complex :
    segreCharacteristic (tenExampleMatrix (0 : ℂ) 1 2 3) = tenExampleSegreCharacteristic :=
  segreCharacteristic_tenExampleMatrix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Section 2 Ferrers-diagram example: $R_A(\lambda) = [10, 7, 5, 3, 2, 1, 0, \dots]$ -/

/-- **Ferrers-diagram Rank-Pattern Example (`MAIN.tex`, Section 2, lines 260–269)**:
if $A \in M_{10}(K)$ has rank pattern $R_A(\lambda) = [10, 7, 5, 3, 2, 1, 0, 0, 0, 0, 0]$ at
$\lambda$, then its nullity growth sequence is $[3, 2, 2, 1, 1, 1, 0, 0, 0, 0]$. -/
theorem nullityGrowthList_of_tenRankPattern {K : Type*} [Field K]
    (A : Matrix (Fin 10) (Fin 10) K) (lam : K)
    (hrk : rankPatternList A lam = [10, 7, 5, 3, 2, 1, 0, 0, 0, 0, 0]) :
    nullityGrowthList A lam = [3, 2, 2, 1, 1, 1, 0, 0, 0, 0] := by
  have hget : ∀ i < 11, rankPattern A lam i = [10, 7, 5, 3, 2, 1, 0, 0, 0, 0, 0].getD i 0 := by
    intro i hi
    have := congrArg (fun l ↦ l.getD i 0) hrk
    simpa [rankPatternList_def, List.getD_eq_getElem?_getD, hi] using this
  have h0 := hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  have h4 := hget 4 (by decide)
  have h5 := hget 5 (by decide)
  have h6 := hget 6 (by decide)
  have h7 := hget 7 (by decide)
  have h8 := hget 8 (by decide)
  have h9 := hget 9 (by decide)
  have h10 := hget 10 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hrange : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [nullityGrowthList_def, hrange]
  simp only [List.map_cons, List.map_nil, nullityGrowth_eq_rank_sub,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- **Ferrers-diagram Conjugate Partition Example (`MAIN.tex`, Section 2, lines 260–269)**:
if $A \in M_{10}(K)$ has rank pattern $R_A(\lambda) = [10, 7, 5, 3, 2, 1, 0, 0, 0, 0, 0]$ at
$\lambda$, then its Jordan block partition `(jordanBlockPartitionFromRank A lam)` has parts
`[6, 3, 1]`. -/
theorem jordanBlockPartitionFromRank_of_tenRankPattern {K : Type*} [Field K]
    (A : Matrix (Fin 10) (Fin 10) K) (lam : K)
    (hrk : rankPatternList A lam = [10, 7, 5, 3, 2, 1, 0, 0, 0, 0, 0]) :
    (jordanBlockPartitionFromRank A lam).parts.sort (· ≥ ·) = [6, 3, 1] := by
  have hgrowth := nullityGrowthList_of_tenRankPattern A lam hrk
  have hsum : nullityPattern A lam 10 = 10 := by
    rw [← sum_nullityGrowthList, hgrowth]
    decide
  let P0 : Nat.Partition 10 := Nat.Partition.ofList [3, 2, 2, 1, 1, 1] (by decide)
  let Q0 : Nat.Partition 10 := Nat.Partition.ofList [6, 3, 1] (by decide)
  have hP0_sort : P0.parts.sort (· ≥ ·) = [3, 2, 2, 1, 1, 1] :=
    Nat.Partition.sort_ofList_of_sortedGE_pos
      [3, 2, 2, 1, 1, 1] (by decide) (by decide) (by decide)
  have hQ0_sort : Q0.parts.sort (· ≥ ·) = [6, 3, 1] :=
    Nat.Partition.sort_ofList_of_sortedGE_pos
      [6, 3, 1] (by decide) (by decide) (by decide)
  have hQ0_parts : Q0.parts = ([6, 3, 1] : Multiset ℕ) := by
    simp [Q0, Nat.Partition.ofList_parts]
  have hconj_eq : P0.conjugate.parts = Q0.parts := by
    refine Nat.Partition.parts_eq_of_count_succ fun m ↦ ?_
    rw [Nat.Partition.count_conjugate_succ, hP0_sort, hQ0_parts]
    rcases m with _ | _ | _ | _ | _ | _ | m
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · simp
  have hparts : (jordanBlockPartitionFromRank A lam).parts = Q0.parts := by
    rw [← hconj_eq, jordanBlockPartitionFromRank_def, nullityGrowthPartition_def]
    have hmk : ∀ (m : ℕ) (hm : m = 10) (l : List ℕ) (hs : l.sum = m)
        (hl : l = [3, 2, 2, 1, 1, 1, 0, 0, 0, 0]),
        (Nat.Partition.ofList l hs).conjugate.parts = P0.conjugate.parts := by
      rintro _ rfl _ _ rfl
      congr 1
    exact hmk _ hsum _ (sum_nullityGrowthList A lam) hgrowth
  rw [hparts, hQ0_sort]

/-- Realizability witness for the $10 \times 10$ Ferrers-diagram rank pattern
$R_A(\lambda) = [10, 7, 5, 3, 2, 1, 0, 0, 0, 0, 0]$ (`MAIN.tex`, lines 260–269). -/
theorem exists_matrix_tenRankPattern {K : Type*} [Field K] (lam : K) :
    ∃ A : Matrix (Fin 10) (Fin 10) K,
      rankPatternList A lam = [10, 7, 5, 3, 2, 1, 0, 0, 0, 0, 0] ∧
      (jordanBlockPartitionFromRank A lam).parts.sort (· ≥ ·) = [6, 3, 1] := by
  classical
  let r : Fin 3 → ℕ := ![6, 3, 1]
  let μ : Fin 3 → K := fun _ ↦ lam
  have hsum : ∑ i : Fin 3, r i = 10 := by decide
  have hr : ∀ i : Fin 3, 0 < r i := by decide
  let A := Matrix.jordanNormalMatrix r μ hsum
  have hentry : ∀ k < 11,
      10 - ∑ i : Fin 3, min k (![6, 3, 1] i) =
        [10, 7, 5, 3, 2, 1, 0, 0, 0, 0, 0].getD k 0 := by
    decide
  have hrk : rankPatternList A lam = [10, 7, 5, 3, 2, 1, 0, 0, 0, 0, 0] := by
    rw [rankPatternList_def]
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    dsimp only [A]
    rw [rankPattern_eq_sub_nullityPattern, nullityPattern_jordanNormalMatrix]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ μ i = lam) = Finset.univ := by
      ext i; simp [μ]
    rw [hfilt]
    have hk11 : k < 11 := by simpa using hk1
    simpa [r, List.getD_eq_getElem?_getD, hk11] using hentry k hk11
  exact ⟨A, hrk, jordanBlockPartitionFromRank_of_tenRankPattern A lam hrk⟩

/-! ### 4. Section 2 enumeration for $4 \times 4$ matrices ($p(4) = 5$, $P(4) = 14$) -/

/-- The number of integer partitions of $4$ is $p(4) = 5$ (`MAIN.tex`, line 278):
$[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]$. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  rw [← Combinatorics.weightedPartitionCount_const_one, ← Combinatorics.weightedPartitionCompute_eq]
  decide

private def p4 : Nat.Partition 4 := Nat.Partition.ofList [4] (by decide)
private def p31 : Nat.Partition 4 := Nat.Partition.ofList [3, 1] (by decide)
private def p22 : Nat.Partition 4 := Nat.Partition.ofList [2, 2] (by decide)
private def p211 : Nat.Partition 4 := Nat.Partition.ofList [2, 1, 1] (by decide)
private def p1111 : Nat.Partition 4 := Nat.Partition.ofList [1, 1, 1, 1] (by decide)
private def p3 : Nat.Partition 3 := Nat.Partition.ofList [3] (by decide)
private def p21 : Nat.Partition 3 := Nat.Partition.ofList [2, 1] (by decide)
private def p111 : Nat.Partition 3 := Nat.Partition.ofList [1, 1, 1] (by decide)
private def p2 : Nat.Partition 2 := Nat.Partition.ofList [2] (by decide)
private def p11 : Nat.Partition 2 := Nat.Partition.ofList [1, 1] (by decide)
private def p1 : Nat.Partition 1 := Nat.Partition.ofList [1] (by decide)

private def mkSegre4 (parts : Multiset (Σ m : ℕ, Nat.Partition m))
    (hpos : ∀ x ∈ parts, 0 < x.1) (hsum : (parts.map Sigma.fst).sum = 4) :
    SegreCharacteristic 4 :=
  { parts := parts, parts_pos := fun {_} hx ↦ hpos _ hx, parts_sum := hsum }

/-- Explicit list of all $14$ Segre characteristics of dimension $4$ (`MAIN.tex`, lines 336–337
and Figure 1 `FIGURES/2segre4.png`), ordered by Jordan block structure:
$[4]$ (1), $[3,1]$ (2), $[2,2]$ (2), $[2,1,1]$ (4), and $[1,1,1,1]$ (5), summing to
$1 + 2 + 2 + 4 + 5 = 14$. -/
def allFourteenSegre4 : List (SegreCharacteristic 4) :=
  [ -- [4]: 1 possibility
    mkSegre4 {⟨4, p4⟩} (by decide) (by decide),
    -- [3, 1]: 2 possibilities [(3,1)] and [(3),(1)]
    mkSegre4 {⟨4, p31⟩} (by decide) (by decide),
    mkSegre4 {⟨3, p3⟩, ⟨1, p1⟩} (by decide) (by decide),
    -- [2, 2]: 2 possibilities [(2,2)] and [(2),(2)]
    mkSegre4 {⟨4, p22⟩} (by decide) (by decide),
    mkSegre4 {⟨2, p2⟩, ⟨2, p2⟩} (by decide) (by decide),
    -- [2, 1, 1]: 4 possibilities [(2,1,1)], [(2,1),(1)], [(2),(1,1)], [(2),(1),(1)]
    mkSegre4 {⟨4, p211⟩} (by decide) (by decide),
    mkSegre4 {⟨3, p21⟩, ⟨1, p1⟩} (by decide) (by decide),
    mkSegre4 {⟨2, p2⟩, ⟨2, p11⟩} (by decide) (by decide),
    mkSegre4 {⟨2, p2⟩, ⟨1, p1⟩, ⟨1, p1⟩} (by decide) (by decide),
    -- [1, 1, 1, 1]: 5 possibilities [(1,1,1,1)], [(1,1,1),(1)], [(1,1),(1,1)],
    -- [(1),(1),(1,1)], [(1),(1),(1),(1)]
    mkSegre4 {⟨4, p1111⟩} (by decide) (by decide),
    mkSegre4 {⟨3, p111⟩, ⟨1, p1⟩} (by decide) (by decide),
    mkSegre4 {⟨2, p11⟩, ⟨2, p11⟩} (by decide) (by decide),
    mkSegre4 {⟨1, p1⟩, ⟨1, p1⟩, ⟨2, p11⟩} (by decide) (by decide),
    mkSegre4 {⟨1, p1⟩, ⟨1, p1⟩, ⟨1, p1⟩, ⟨1, p1⟩} (by decide) (by decide) ]

theorem allFourteenSegre4_length : allFourteenSegre4.length = 14 := by
  simp [allFourteenSegre4]

theorem allFourteenSegre4_nodup : allFourteenSegre4.Nodup := by
  decide

/-- Every `S : SegreCharacteristic 4` appears in `allFourteenSegre4` (`MAIN.tex`, lines 336–337). -/
theorem mem_allFourteenSegre4 (S : SegreCharacteristic 4) :
    S ∈ allFourteenSegre4 := by
  have hcard : allFourteenSegre4.toFinset.card = Fintype.card (SegreCharacteristic 4) := by
    rw [List.toFinset_card_of_nodup allFourteenSegre4_nodup, allFourteenSegre4_length,
      card_segreCharacteristic, partitionOfPartition_four]
  have huniv : allFourteenSegre4.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hmem : S ∈ allFourteenSegre4.toFinset := by
    rw [huniv]; exact Finset.mem_univ S
  exact List.mem_toFinset.mp hmem

/-! ### 5. Appendix A erratum witness (`MAIN.tex`, lines 381–382) -/

/-- The naive product formula from the Mathematica helper
`P[n_] := Total[Map[p, IntegerPartitions[n]]]` in `MAIN.tex`, Appendix A, lines 381–382,
which multiplies $p(a)$ over all parts $a \in \lambda$ without taking multiset combinations
$\binom{p(k) + m_k - 1}{m_k}$ for repeated parts. -/
noncomputable def appendixNaiveFormula (n : ℕ) : ℕ :=
  ∑ lam : Nat.Partition n, (lam.parts.map fun k ↦ Fintype.card k.Partition).prod

private def allFivePartitions4 : List (Nat.Partition 4) :=
  [p4, p31, p22, p211, p1111]

private lemma allFivePartitions4_nodup : allFivePartitions4.Nodup := by
  decide

private lemma allFivePartitions4_toFinset : allFivePartitions4.toFinset = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup allFivePartitions4_nodup, card_partition_four]
  rfl

/-- At $n = 4$, the naive Appendix A formula evaluates to $5 + 3 + 4 + 2 + 1 = 15$,
overcounting the $\lambda = (2, 2)$ fiber as $p(2)^2 = 4$ instead of $\binom{p(2) + 1}{2} = 3$. -/
theorem appendixNaiveFormula_four : appendixNaiveFormula 4 = 15 := by
  rw [appendixNaiveFormula, ← allFivePartitions4_toFinset,
    List.sum_toFinset _ allFivePartitions4_nodup]
  have hwt : (fun k : ℕ ↦ Fintype.card k.Partition) =
      fun k : ℕ ↦ Combinatorics.weightedPartitionCompute (fun _ ↦ 1) k := by
    funext k
    rw [← Combinatorics.weightedPartitionCount_const_one,
      ← Combinatorics.weightedPartitionCompute_eq]
  simp only [hwt]
  decide

/-- **Appendix A Erratum Witness (`MAIN.tex`, lines 381–382)**:
`appendixNaiveFormula 4 = 15 ≠ 14 = partitionOfPartition 4`. -/
theorem appendixNaiveFormula_four_ne_partitionOfPartition_four :
    appendixNaiveFormula 4 ≠ partitionOfPartition 4 := by
  rw [appendixNaiveFormula_four, partitionOfPartition_four]
  decide

end Papers.arxiv_2506_12065
