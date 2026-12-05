module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Castelli, "One-generator skew braces
   and indecomposable set-theoretic solutions to the Yang-Baxter equation", arXiv:2506.12503v1,
   https://arxiv.org/abs/2506.12503v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_12503/README.md.
-/

public import Papers.arxiv_2506_12503.LeftBraceEmbedding

/-!
# Closure Stabilization Algorithm and Size-8 Cycle Set Examples

This module formalizes Section 4.2 (`Some numerical data`) of Marco Castelli, *One-generator skew
braces and indecomposable set-theoretic solutions to the Yang--Baxter equation*, proving all
results under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_12503.iterQCycleClosure_eq_of_eq_succ`,
  `Papers.arxiv_2506_12503.subQCycleSet_closure_eq_of_iter_eq`,
  `Papers.arxiv_2506_12503.isGeneratorQCycleSet_iff_iter_eq_univ`: termination and single-element
  generation criteria when the inductive closure stages $\mathcal{C}_n(S)$ stabilize.
- `Papers.arxiv_2506_12503.cycleSetX1`,
  `Papers.arxiv_2506_12503.isNondegenerate_cycleSetX1`,
  `Papers.arxiv_2506_12503.isIndecomposable_cycleSetX1`,
  `Papers.arxiv_2506_12503.not_isOneGenerator_cycleSetX1`: the first indecomposable
  non-degenerate cycle set of size $8$ that is not one-generator.
- `Papers.arxiv_2506_12503.cycleSetX2`,
  `Papers.arxiv_2506_12503.isNondegenerate_cycleSetX2`,
  `Papers.arxiv_2506_12503.isIndecomposable_cycleSetX2`,
  `Papers.arxiv_2506_12503.not_isOneGenerator_cycleSetX2`: the second indecomposable
  non-degenerate cycle set of size $8$ that is not one-generator.
- `Papers.arxiv_2506_12503.cycleSetX3`,
  `Papers.arxiv_2506_12503.isNondegenerate_cycleSetX3`,
  `Papers.arxiv_2506_12503.isIndecomposable_cycleSetX3`,
  `Papers.arxiv_2506_12503.isGenerator_zero_cycleSetX3`,
  `Papers.arxiv_2506_12503.isOneGenerator_cycleSetX3`: the indecomposable non-degenerate
  one-generator cycle set of size $8$ arising from the permutation brace of $X_1$.
- `Papers.arxiv_2506_12503.card_permGroup_cycleSetX2`,
  `Papers.arxiv_2506_12503.transitiveCycleBases_permBrace_cycleSetX2`,
  `Papers.arxiv_2506_12503.not_isOneGenerator_permBrace_cycleSetX2`,
  `Papers.arxiv_2506_12503.not_isGenerator_permBrace_sigmaHom_cycleSetX1`,
  `Papers.arxiv_2506_12503.exists_transitiveCycleBase_iso_cycleSetX3_permBrace_cycleSetX1`,
  `Papers.arxiv_2506_12503.isOneGenerator_permBrace_cycleSetX1`: verification that the
  permutation brace of $X_2$ has size $32$, has $2$ transitive cycle bases (both isomorphic to
  $X_2$), and is not one-generator, whereas the permutation brace of $X_1$ is one-generator via
  a transitive cycle base of size $8$ isomorphic to $X_3$.
-/

@[expose] public section

namespace Papers.arxiv_2506_12503

open YangBaxter YangBaxter.QCycleSet

/-! ### 1. Stabilization of Inductive $q$-Cycle Set Closure -/

private theorem iterQCycleClosure_zero {X : Type*} [QCycleSet X] [IsRegular X] (S : Set X) :
    iterQCycleClosure S 0 = S := rfl

private theorem iterQCycleClosure_succ {X : Type*} [QCycleSet X] [IsRegular X] (S : Set X)
    (n : ℕ) :
    iterQCycleClosure S (n + 1) =
      let C := iterQCycleClosure S n
      C ∪ {z | ∃ a ∈ C, ∃ b ∈ C, sigma a b = z} ∪ {z | ∃ a ∈ C, ∃ b ∈ C, delta a b = z} :=
  rfl

private theorem iterQCycleClosure_succ_eq_of_eq {X : Type*} [QCycleSet X] [IsRegular X] (S : Set X)
    {m n : ℕ} (h : iterQCycleClosure S m = iterQCycleClosure S n) :
    iterQCycleClosure S (m + 1) = iterQCycleClosure S (n + 1) := by
  rw [iterQCycleClosure_succ, iterQCycleClosure_succ, h]

/-- If two consecutive inductive closure stages $\mathcal{C}_n(S)$ and $\mathcal{C}_{n+1}(S)$
coincide, then $\mathcal{C}_{n+k}(S) = \mathcal{C}_n(S)$ for every $k \in \mathbb{N}$. -/
theorem iterQCycleClosure_eq_of_eq_succ {X : Type*} [QCycleSet X] [IsRegular X] (S : Set X)
    {n : ℕ} (h : iterQCycleClosure S n = iterQCycleClosure S (n + 1)) :
    ∀ k : ℕ, iterQCycleClosure S (n + k) = iterQCycleClosure S n
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, iterQCycleClosure_succ_eq_of_eq S (iterQCycleClosure_eq_of_eq_succ S h k),
      ← h]

/-- In a finite regular $q$-cycle set $X$, if $\mathcal{C}_n(S) = \mathcal{C}_{n+1}(S)$, then the
generated sub-$q$-cycle set $\langle S \rangle$ coincides with $\mathcal{C}_n(S)$. -/
theorem subQCycleSet_closure_eq_of_iter_eq {X : Type*} [QCycleSet X] [IsRegular X] [Finite X]
    (S : Set X) {n : ℕ} (h : iterQCycleClosure S n = iterQCycleClosure S (n + 1)) :
    (SubQCycleSet.closure S : Set X) = iterQCycleClosure S n := by
  rw [subQCycleSet_closure_eq_iUnion]
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun m ↦ ?_
    rcases le_or_gt m n with hle | hgt
    · exact iterQCycleClosure_mono hle
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgt)
      rw [iterQCycleClosure_eq_of_eq_succ S h k]
  · exact Set.subset_iUnion (iterQCycleClosure S) n

/-- In a finite regular $q$-cycle set $X$, if $\mathcal{C}_n(\{x\}) = \mathcal{C}_{n+1}(\{x\})$,
then $x$ generates $X$ if and only if $\mathcal{C}_n(\{x\}) = X$. -/
theorem isGeneratorQCycleSet_iff_iter_eq_univ {X : Type*} [QCycleSet X] [IsRegular X] [Finite X]
    (x : X) {n : ℕ} (h : iterQCycleClosure {x} n = iterQCycleClosure {x} (n + 1)) :
    isGeneratorQCycleSet x ↔ iterQCycleClosure {x} n = Set.univ := by
  rw [isGeneratorQCycleSet_iff, ← SubQCycleSet.coe_top, SetLike.coe_set_eq.symm,
    subQCycleSet_closure_eq_of_iter_eq {x} h]

/-! ### 2. Computational Helpers on `Fin 8` Cycle Sets -/

/-- Auxiliary tail step evaluating a cycle on `Fin 8`. -/
def applyCycleGo (first prev x : Fin 8) : List (Fin 8) → Fin 8
  | [] => if x == prev then first else x
  | c :: cs => if x == prev then c else applyCycleGo first c x cs

/-- Evaluate a single cycle on `Fin 8`. -/
def applyCycle : List (Fin 8) → Fin 8 → Fin 8
  | [], x => x
  | [_], x => x
  | a :: b :: rest, x => if x == a then b else applyCycleGo a b x rest

/-- Evaluate a product of cycles on `Fin 8`. -/
def applyCycles : List (List (Fin 8)) → Fin 8 → Fin 8
  | [], x => x
  | c :: cs, x => applyCycle c (applyCycles cs x)

/-- Construct a permutation of `Fin 8` from a list of disjoint cycles. -/
def permOfCycles (cs : List (List (Fin 8)))
    (hl : ∀ x : Fin 8, applyCycles (cs.reverse.map List.reverse) (applyCycles cs x) = x)
    (hr : ∀ x : Fin 8, applyCycles cs (applyCycles (cs.reverse.map List.reverse) x) = x) :
    Equiv.Perm (Fin 8) where
  toFun := applyCycles cs
  invFun := applyCycles (cs.reverse.map List.reverse)
  left_inv := hl
  right_inv := hr

private lemma isNondegenerate_fin8 (c : CycleSet (Fin 8))
    (hinj : ∀ x y : Fin 8, @CycleSet.sigma (Fin 8) c x x = @CycleSet.sigma (Fin 8) c y y → x = y) :
    @CycleSet.IsNondegenerate (Fin 8) c := by
  let _ := c
  exact CycleSet.isNondegenerate_iff_injective.mpr fun x y h ↦ hinj x y h

private def wordPerm (c : CycleSet (Fin 8)) : List (Fin 8) → Equiv.Perm (Fin 8)
  | [] => 1
  | i :: is => @CycleSet.sigma (Fin 8) c i * wordPerm c is

private lemma wordPerm_mem (c : CycleSet (Fin 8)) :
    ∀ l : List (Fin 8), wordPerm c l ∈ @CycleSet.permGroup (Fin 8) c
  | [] => one_mem _
  | i :: is =>
    let _ := c
    mul_mem (CycleSet.sigma_mem_permGroup i) (wordPerm_mem c is)

private lemma isIndecomposable_fin8 (c : CycleSet (Fin 8)) (words : Fin 8 → List (Fin 8))
    (hreach : ∀ y : Fin 8, wordPerm c (words y) 0 = y) :
    @CycleSet.IsIndecomposable (Fin 8) c := by
  let _ := c
  have h0 : ∀ y : Fin 8, ∃ g : CycleSet.permGroup (Fin 8), g • (0 : Fin 8) = y := fun y ↦
    ⟨⟨wordPerm c (words y), wordPerm_mem c (words y)⟩, hreach y⟩
  refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨gx, hgx⟩ := h0 x
  obtain ⟨gy, hgy⟩ := h0 y
  refine ⟨gy * gx⁻¹, ?_⟩
  rw [mul_smul, ← hgx, inv_smul_smul, hgy]

private def boolIterClosure (f : Fin 8 → Fin 8 → Fin 8) (S : Fin 8 → Bool) : ℕ → Fin 8 → Bool
  | 0 => S
  | n + 1 =>
    let C := boolIterClosure f S n
    fun z ↦ C z || (List.finRange 8).any fun a ↦
      C a && (List.finRange 8).any fun b ↦ C b && (f a b == z)

private lemma boolIterClosure_iff_mem (c : CycleSet (Fin 8)) (x : Fin 8) (n : ℕ) (z : Fin 8) :
    boolIterClosure (fun a b ↦ @CycleSet.sigma (Fin 8) c a b) (fun y ↦ y == x) n z = true ↔
      z ∈ @iterQCycleClosure (Fin 8) c.toQCycleSet (@CycleSet.isRegular_toQCycleSet (Fin 8) c)
        ({x} : Set (Fin 8)) n := by
  let instQ := c.toQCycleSet
  let instR := @CycleSet.isRegular_toQCycleSet (Fin 8) c
  induction n generalizing z with
  | zero =>
    rw [iterQCycleClosure_zero]
    simp [boolIterClosure]
  | succ n ih =>
    simp only [boolIterClosure, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, beq_iff_eq, ih]
    change z ∈ iterQCycleClosure ({x} : Set (Fin 8)) n ∨
        (∃ a, a ∈ iterQCycleClosure ({x} : Set (Fin 8)) n ∧
          ∃ b, b ∈ iterQCycleClosure ({x} : Set (Fin 8)) n ∧ @CycleSet.sigma (Fin 8) c a b = z) ↔
      (z ∈ iterQCycleClosure ({x} : Set (Fin 8)) n ∨
          ∃ a ∈ iterQCycleClosure ({x} : Set (Fin 8)) n,
            ∃ b ∈ iterQCycleClosure ({x} : Set (Fin 8)) n, @CycleSet.sigma (Fin 8) c a b = z) ∨
        ∃ a ∈ iterQCycleClosure ({x} : Set (Fin 8)) n,
          ∃ b ∈ iterQCycleClosure ({x} : Set (Fin 8)) n, @CycleSet.sigma (Fin 8) c a b = z
    tauto

private lemma isGenerator_fin8_iff (c : CycleSet (Fin 8)) (x : Fin 8) (n : ℕ)
    (hstab : ∀ z : Fin 8,
      boolIterClosure (fun a b ↦ @CycleSet.sigma (Fin 8) c a b) (fun y ↦ y == x) n z =
        boolIterClosure (fun a b ↦ @CycleSet.sigma (Fin 8) c a b) (fun y ↦ y == x) (n + 1) z) :
    @isGeneratorQCycleSet (Fin 8) c.toQCycleSet (@CycleSet.isRegular_toQCycleSet (Fin 8) c) x ↔
      ∀ z : Fin 8,
        boolIterClosure (fun a b ↦ @CycleSet.sigma (Fin 8) c a b) (fun y ↦ y == x) n z = true := by
  let instQ := c.toQCycleSet
  let instR := @CycleSet.isRegular_toQCycleSet (Fin 8) c
  have hset : iterQCycleClosure ({x} : Set (Fin 8)) n =
      iterQCycleClosure ({x} : Set (Fin 8)) (n + 1) := by
    ext z
    rw [← boolIterClosure_iff_mem c x n z, ← boolIterClosure_iff_mem c x (n + 1) z, hstab z]
  rw [isGeneratorQCycleSet_iff_iter_eq_univ x hset, Set.eq_univ_iff_forall]
  exact forall_congr' fun z ↦ (boolIterClosure_iff_mem c x n z).symm

private lemma not_isOneGenerator_fin8 (c : CycleSet (Fin 8)) (n : ℕ)
    (hstab : ∀ x z : Fin 8,
      boolIterClosure (fun a b ↦ @CycleSet.sigma (Fin 8) c a b) (fun y ↦ y == x) n z =
        boolIterClosure (fun a b ↦ @CycleSet.sigma (Fin 8) c a b) (fun y ↦ y == x) (n + 1) z)
    (hne : ∀ x : Fin 8, ∃ z : Fin 8,
      boolIterClosure (fun a b ↦ @CycleSet.sigma (Fin 8) c a b) (fun y ↦ y == x) n z = false) :
    ¬ @isOneGeneratorQCycleSet (Fin 8) c.toQCycleSet
      (@CycleSet.isRegular_toQCycleSet (Fin 8) c) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hne x
  have htrue := (isGenerator_fin8_iff c x n (hstab x)).mp hx z
  rw [hz] at htrue
  cases htrue

/-! ### 3. First Non-One-Generator Indecomposable Cycle Set $X_1$ of Size $8$ -/

/-- Left multiplication permutations $\sigma_0, \dots, \sigma_7$ defining $X_1$. -/
def sigmaX1 : Fin 8 → Equiv.Perm (Fin 8)
  | 0 => permOfCycles [[1, 2], [3, 5], [4, 7]] (by decide) (by decide)
  | 1 => permOfCycles [[0, 3], [2, 4], [5, 6]] (by decide) (by decide)
  | 2 => permOfCycles [[0, 3], [1, 7], [5, 6]] (by decide) (by decide)
  | 3 => permOfCycles [[0, 6], [1, 2], [4, 7]] (by decide) (by decide)
  | 4 => permOfCycles [[0, 1, 6, 7], [2, 3], [4, 5]] (by decide) (by decide)
  | 5 => permOfCycles [[0, 7, 6, 1], [2, 3], [4, 5]] (by decide) (by decide)
  | 6 => permOfCycles [[0, 1], [2, 3, 4, 5], [6, 7]] (by decide) (by decide)
  | 7 => permOfCycles [[0, 1], [2, 5, 4, 3], [6, 7]] (by decide) (by decide)

/-- The first indecomposable non-degenerate cycle set $X_1$ of size $8$ that is not
one-generator, with left translations $\sigma_0, \dots, \sigma_7$ on `Fin 8`. -/
@[instance_reducible]
def cycleSetX1 : CycleSet (Fin 8) where
  sigma := sigmaX1
  cycle_eq := by decide

/-- The cycle set $X_1$ is non-degenerate. -/
theorem isNondegenerate_cycleSetX1 : @CycleSet.IsNondegenerate (Fin 8) cycleSetX1 :=
  isNondegenerate_fin8 cycleSetX1 (by decide)

private def wordsX1 : Fin 8 → List (Fin 8)
  | 0 => []
  | 1 => [4]
  | 2 => [0, 4]
  | 3 => [1]
  | 4 => [0, 5]
  | 5 => [0, 1]
  | 6 => [3]
  | 7 => [5]

/-- The cycle set $X_1$ is indecomposable. -/
theorem isIndecomposable_cycleSetX1 : @CycleSet.IsIndecomposable (Fin 8) cycleSetX1 :=
  isIndecomposable_fin8 cycleSetX1 wordsX1 (by decide)

/-- The cycle set $X_1$ is not one-generator. -/
theorem not_isOneGenerator_cycleSetX1 :
    ¬ @isOneGeneratorQCycleSet (Fin 8) cycleSetX1.toQCycleSet
      (@CycleSet.isRegular_toQCycleSet (Fin 8) cycleSetX1) :=
  not_isOneGenerator_fin8 cycleSetX1 4 (by decide) (by decide)

/-! ### 4. Second Non-One-Generator Indecomposable Cycle Set $X_2$ of Size $8$ -/

/-- Left multiplication permutations $\sigma_0, \dots, \sigma_7$ defining $X_2$. -/
def sigmaX2 : Fin 8 → Equiv.Perm (Fin 8)
  | 0 => permOfCycles [[0, 1], [2, 3, 7, 5], [4, 6]] (by decide) (by decide)
  | 1 => permOfCycles [[0, 1], [2, 5, 7, 3], [4, 6]] (by decide) (by decide)
  | 2 => permOfCycles [[0, 1, 6, 4], [2, 3], [5, 7]] (by decide) (by decide)
  | 3 => permOfCycles [[0, 4, 6, 1], [2, 3], [5, 7]] (by decide) (by decide)
  | 4 => permOfCycles [[0, 2, 6, 7], [1, 3], [4, 5]] (by decide) (by decide)
  | 5 => permOfCycles [[0, 7, 6, 2], [1, 3], [4, 5]] (by decide) (by decide)
  | 6 => permOfCycles [[0, 2], [1, 3, 4, 5], [6, 7]] (by decide) (by decide)
  | 7 => permOfCycles [[0, 2], [1, 5, 4, 3], [6, 7]] (by decide) (by decide)

/-- The second indecomposable non-degenerate cycle set $X_2$ of size $8$ that is not
one-generator, with left translations $\sigma_0, \dots, \sigma_7$ on `Fin 8`. -/
@[instance_reducible]
def cycleSetX2 : CycleSet (Fin 8) where
  sigma := sigmaX2
  cycle_eq := by decide

/-- The cycle set $X_2$ is non-degenerate. -/
theorem isNondegenerate_cycleSetX2 : @CycleSet.IsNondegenerate (Fin 8) cycleSetX2 :=
  isNondegenerate_fin8 cycleSetX2 (by decide)

private def wordsX2 : Fin 8 → List (Fin 8)
  | 0 => []
  | 1 => [0]
  | 2 => [4]
  | 3 => [6, 0]
  | 4 => [3]
  | 5 => [7, 0]
  | 6 => [2, 0]
  | 7 => [5]

/-- The cycle set $X_2$ is indecomposable. -/
theorem isIndecomposable_cycleSetX2 : @CycleSet.IsIndecomposable (Fin 8) cycleSetX2 :=
  isIndecomposable_fin8 cycleSetX2 wordsX2 (by decide)

/-- The cycle set $X_2$ is not one-generator. -/
theorem not_isOneGenerator_cycleSetX2 :
    ¬ @isOneGeneratorQCycleSet (Fin 8) cycleSetX2.toQCycleSet
      (@CycleSet.isRegular_toQCycleSet (Fin 8) cycleSetX2) :=
  not_isOneGenerator_fin8 cycleSetX2 4 (by decide) (by decide)

/-! ### 5. One-Generator Indecomposable Cycle Set $X_3$ of Size $8$ -/

/-- Left multiplication permutations $\sigma_0, \dots, \sigma_7$ defining $X_3$. -/
def sigmaX3 : Fin 8 → Equiv.Perm (Fin 8)
  | 0 => permOfCycles [[0, 4, 6, 7]] (by decide) (by decide)
  | 1 => permOfCycles [[0, 3, 6, 5], [1, 7], [2, 4]] (by decide) (by decide)
  | 2 => permOfCycles [[1, 5, 2, 3]] (by decide) (by decide)
  | 3 => permOfCycles [[1, 3, 2, 5]] (by decide) (by decide)
  | 4 => permOfCycles [[0, 7, 6, 4]] (by decide) (by decide)
  | 5 => permOfCycles [[0, 3], [1, 4, 2, 7], [5, 6]] (by decide) (by decide)
  | 6 => permOfCycles [[0, 3], [1, 7, 2, 4], [5, 6]] (by decide) (by decide)
  | 7 => permOfCycles [[0, 5, 6, 3], [1, 7], [2, 4]] (by decide) (by decide)

/-- The indecomposable non-degenerate one-generator cycle set $X_3$ of size $8$ arising from the
permutation brace of $X_1$, with left translations $\sigma_0, \dots, \sigma_7$ on `Fin 8`. -/
@[instance_reducible]
def cycleSetX3 : CycleSet (Fin 8) where
  sigma := sigmaX3
  cycle_eq := by decide

/-- The cycle set $X_3$ is non-degenerate. -/
theorem isNondegenerate_cycleSetX3 : @CycleSet.IsNondegenerate (Fin 8) cycleSetX3 :=
  isNondegenerate_fin8 cycleSetX3 (by decide)

private def wordsX3 : Fin 8 → List (Fin 8)
  | 0 => []
  | 1 => [1, 0, 0, 0]
  | 2 => [1, 0]
  | 3 => [1]
  | 4 => [0]
  | 5 => [7]
  | 6 => [0, 0]
  | 7 => [0, 0, 0]

/-- The cycle set $X_3$ is indecomposable. -/
theorem isIndecomposable_cycleSetX3 : @CycleSet.IsIndecomposable (Fin 8) cycleSetX3 :=
  isIndecomposable_fin8 cycleSetX3 wordsX3 (by decide)

/-- The element $0 \in X_3$ generates the cycle set $X_3$. -/
theorem isGenerator_zero_cycleSetX3 :
    @isGeneratorQCycleSet (Fin 8) cycleSetX3.toQCycleSet
      (@CycleSet.isRegular_toQCycleSet (Fin 8) cycleSetX3) 0 :=
  (isGenerator_fin8_iff cycleSetX3 0 4 (by decide)).mpr (by decide)

/-- The cycle set $X_3$ is a one-generator cycle set. -/
theorem isOneGenerator_cycleSetX3 :
    @isOneGeneratorQCycleSet (Fin 8) cycleSetX3.toQCycleSet
      (@CycleSet.isRegular_toQCycleSet (Fin 8) cycleSetX3) :=
  ⟨0, isGenerator_zero_cycleSetX3⟩

/-! ### 6. Permutation Braces of $X_2$ and $X_1$ (Examples 4.7 and 4.8) -/

private lemma leftBrace_lambdaFun_mul {B : Type*} [LeftBrace B] (a b₁ b₂ : B) :
    LeftBrace.lambdaFun a (b₁ * b₂) =
      LeftBrace.lambdaFun a b₁ *
        LeftBrace.lambdaFun ((LeftBrace.lambdaFun a b₁)⁻¹ * a * b₁) b₂ := by
  let u := LeftBrace.lambdaFun a b₁
  let c := u⁻¹ * a * b₁
  have hmul : ∀ x y : B, x + LeftBrace.lambdaFun x y = x * y := fun x y ↦ by
    rw [LeftBrace.lambdaFun_apply, add_neg_cancel_left]
  have huc : u * c = a * b₁ := by
    dsimp only [c]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hlam_uc : LeftBrace.lambdaFun u c = a := by
    apply add_right_cancel (b := u)
    have h1 : LeftBrace.lambdaFun u c + u = u + LeftBrace.lambdaFun u c := add_comm _ _
    rw [h1, hmul u c, huc, hmul a b₁]
  apply add_left_cancel (a := a)
  calc
    a + LeftBrace.lambdaFun a (b₁ * b₂) = a * (b₁ * b₂) := hmul a (b₁ * b₂)
    _ = (a * b₁) * b₂ := (mul_assoc a b₁ b₂).symm
    _ = (a * b₁) + LeftBrace.lambdaFun (a * b₁) b₂ := (hmul (a * b₁) b₂).symm
    _ = (a + u) + LeftBrace.lambdaFun (u * c) b₂ := by rw [hmul a b₁, huc]
    _ = a + (u + LeftBrace.lambdaFun u (LeftBrace.lambdaFun c b₂)) := by
        rw [add_assoc, LeftBrace.lambdaFun_mul]
    _ = a + (u * LeftBrace.lambdaFun c b₂) := by rw [hmul]

private def invWordPerm (c : CycleSet (Fin 8)) : List (Fin 8) → Equiv.Perm (Fin 8)
  | [] => 1
  | i :: is => (@CycleSet.sigma (Fin 8) c i)⁻¹ * invWordPerm c is

private lemma invWordPerm_mem (c : CycleSet (Fin 8)) :
    ∀ l : List (Fin 8), invWordPerm c l ∈ @CycleSet.permGroup (Fin 8) c
  | [] => one_mem _
  | i :: is =>
    let _ := c
    mul_mem (inv_mem (CycleSet.sigma_mem_permGroup i)) (invWordPerm_mem c is)

private def invWordElem (c : CycleSet (Fin 8)) (l : List (Fin 8)) : @CycleSet.permGroup (Fin 8) c :=
  ⟨invWordPerm c l, invWordPerm_mem c l⟩

private def permBraceLambdaPerm (c : CycleSet (Fin 8)) (a : Equiv.Perm (Fin 8)) :
    List (Fin 8) → Equiv.Perm (Fin 8)
  | [] => 1
  | y :: ys =>
    let u := (@CycleSet.sigma (Fin 8) c (a y))⁻¹
    u * permBraceLambdaPerm c (u⁻¹ * a * (@CycleSet.sigma (Fin 8) c y)⁻¹) ys

private lemma leftBrace_lambdaFun_invWordElem (c : CycleSet (Fin 8))
    [hinj : @CycleSet.IsNondegenerate (Fin 8) c]
    (a : @CycleSet.permGroup (Fin 8) c) (ys : List (Fin 8)) :
    (@LeftBrace.lambdaFun (@CycleSet.permGroup (Fin 8) c) (@permBrace (Fin 8) c hinj _ _)
      a (invWordElem c ys)).1 = permBraceLambdaPerm c a.1 ys := by
  let _ := c
  let _ := @permBrace (Fin 8) c hinj _ _
  induction ys generalizing a with
  | nil =>
    have h1 : invWordElem c [] = (1 : CycleSet.permGroup (Fin 8)) := Subtype.ext rfl
    have hlam1 : LeftBrace.lambdaFun a 1 = 1 := by
      rw [LeftBrace.lambdaFun_apply, mul_one, neg_add_cancel, LeftBrace.one_eq_zero]
    rw [h1, hlam1]
    rfl
  | cons y ys ih =>
    let iy : CycleSet.permGroup (Fin 8) :=
      ⟨(CycleSet.sigma y)⁻¹, inv_mem (CycleSet.sigma_mem_permGroup y)⟩
    have hcons : invWordElem c (y :: ys) = iy * invWordElem c ys := Subtype.ext rfl
    rw [hcons, leftBrace_lambdaFun_mul, permBrace_lambdaFun_sigmaInv, Subgroup.coe_mul, ih]
    rfl

private def wordsPermGroupX2 : List (List (Fin 8)) :=
  [[], [0], [1], [2], [3], [4], [5], [6], [7],
   [0, 0], [2, 0], [3, 0], [4, 0], [5, 0], [6, 0], [7, 0],
   [2, 1], [3, 1], [4, 1], [6, 1], [2, 2], [4, 2],
   [2, 0, 0], [3, 0, 0], [4, 0, 0], [6, 0, 0], [2, 2, 0], [4, 2, 0], [2, 2, 1], [4, 2, 1],
   [2, 2, 0, 0], [4, 2, 0, 0]]

private def elemsPermGroupX2 : List (Equiv.Perm (Fin 8)) :=
  wordsPermGroupX2.map (invWordPerm cycleSetX2)

private def permTable8 (p : Equiv.Perm (Fin 8)) : List (Fin 8) :=
  (List.finRange 8).map p

private lemma permTable8_injective : Function.Injective permTable8 := by
  intro p q h
  ext x
  have hx : x ∈ List.finRange 8 := List.mem_finRange x
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  have hlen : ∀ r : Equiv.Perm (Fin 8), i < (permTable8 r).length := fun r ↦ by
    simpa [permTable8] using hi
  have hget : (permTable8 p)[i]'(hlen p) = (permTable8 q)[i]'(hlen q) := by
    simp only [h]
  simp only [permTable8, List.getElem_map, hix] at hget
  exact congr_arg Fin.val hget

private lemma mem_elemsPermGroupX2_of_mem_permGroup {h : Equiv.Perm (Fin 8)}
    (hh : h ∈ @CycleSet.permGroup (Fin 8) cycleSetX2) :
    h ∈ elemsPermGroupX2 := by
  let _ := cycleSetX2
  rw [CycleSet.permGroup_def] at hh
  have htab_closed : ∀ (x : Fin 8), ∀ w ∈ wordsPermGroupX2,
      permTable8 ((@CycleSet.sigma (Fin 8) cycleSetX2 x) * invWordPerm cycleSetX2 w) ∈
        wordsPermGroupX2.map (fun u ↦ permTable8 (invWordPerm cycleSetX2 u)) := by
    decide +kernel
  have hact : ∀ k ∈ Subgroup.closure (Set.range (CycleSet.sigma : Fin 8 → Equiv.Perm (Fin 8))),
      ∀ g ∈ elemsPermGroupX2, k * g ∈ elemsPermGroupX2 := by
    intro k hk
    refine Subgroup.closure_induction ?_ (fun g hg ↦ by rwa [one_mul]) ?_ ?_ hk
    · rintro _ ⟨x, rfl⟩ g hg
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
      obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp (htab_closed x w hw)
      exact List.mem_map.mpr ⟨u, hu, permTable8_injective hu_eq⟩
    · intro k₁ k₂ _ _ ih₁ ih₂ g hg
      rw [mul_assoc]
      exact ih₁ _ (ih₂ g hg)
    · intro k₁ _ ih g hg
      have hfinj : Function.Injective (fun u : {u // u ∈ elemsPermGroupX2} ↦
          (⟨k₁ * u.1, ih u.1 u.2⟩ : {u // u ∈ elemsPermGroupX2})) := fun u v huv ↦
        Subtype.ext (mul_left_cancel (congr_arg Subtype.val huv))
      obtain ⟨⟨u, hu⟩, hku⟩ := (Finite.injective_iff_bijective.mp hfinj).2 ⟨g, hg⟩
      have heq : k₁⁻¹ * g = u := by
        apply mul_left_cancel (a := k₁)
        rw [mul_inv_cancel_left]
        exact (congr_arg Subtype.val hku).symm
      rwa [heq]
  exact hact h hh 1 (List.mem_map.mpr ⟨[], by decide, rfl⟩) |> fun h1 ↦ by
    rwa [mul_one] at h1

/-- The permutation group $\mathcal{G}(X_2)$ (and hence the permutation brace of $X_2$) has
cardinality $32$ (Example 4.7). -/
theorem card_permGroup_cycleSetX2 :
    Nat.card (@CycleSet.permGroup (Fin 8) cycleSetX2) = 32 := by
  classical
  have hset : (@CycleSet.permGroup (Fin 8) cycleSetX2 : Set (Equiv.Perm (Fin 8))) =
      ↑elemsPermGroupX2.toFinset := by
    ext h
    simp only [SetLike.mem_coe, List.mem_toFinset]
    refine ⟨mem_elemsPermGroupX2_of_mem_permGroup, fun hh ↦ ?_⟩
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hh
    exact invWordPerm_mem cycleSetX2 w
  have hnodup : elemsPermGroupX2.Nodup := by
    have htab_nodup :
        (wordsPermGroupX2.map (fun w ↦ permTable8 (invWordPerm cycleSetX2 w))).Nodup := by
      decide +kernel
    change (elemsPermGroupX2.map permTable8).Nodup at htab_nodup
    exact List.Nodup.of_map permTable8 htab_nodup
  change Nat.card ((@CycleSet.permGroup (Fin 8) cycleSetX2 : Set (Equiv.Perm (Fin 8)))) = 32
  rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]
  decide

private def orb1WordsX2 : Fin 8 → List (Fin 8)
  | 0 => [7]
  | 1 => [6]
  | 2 => [5]
  | 3 => [4]
  | 4 => [0]
  | 5 => [1]
  | 6 => [2]
  | 7 => [3]

private def orb6WordsX2 : Fin 8 → List (Fin 8)
  | 0 => [3, 0, 0]
  | 1 => [2, 0, 0]
  | 2 => [2, 2, 1]
  | 3 => [2, 2, 0]
  | 4 => [4, 2, 1]
  | 5 => [6, 0, 0]
  | 6 => [4, 2, 0]
  | 7 => [4, 0, 0]

private def smallWordsX2 : List (List (Fin 8)) :=
  [[], [0, 0], [5, 0], [2, 2], [4, 2], [2, 0], [4, 0], [6, 1], [3, 1],
   [3, 0], [6, 0], [4, 1], [2, 1], [7, 0], [2, 2, 0, 0], [4, 2, 0, 0]]

private lemma wordsPermGroupX2_mem_smallWordsX2 :
    ∀ w ∈ wordsPermGroupX2,
      (¬ ∃ i : Fin 8, invWordPerm cycleSetX2 (orb1WordsX2 i) = invWordPerm cycleSetX2 w) →
      (¬ ∃ i : Fin 8, invWordPerm cycleSetX2 (orb6WordsX2 i) = invWordPerm cycleSetX2 w) →
      ∃ u ∈ smallWordsX2, invWordPerm cycleSetX2 u = invWordPerm cycleSetX2 w := by
  decide +kernel

private lemma smallWordsX2_lambda_closed :
    ∀ v ∈ wordsPermGroupX2, ∀ u ∈ smallWordsX2,
      ∃ u' ∈ smallWordsX2,
        permBraceLambdaPerm cycleSetX2 (invWordPerm cycleSetX2 v) u =
          invWordPerm cycleSetX2 u' := by
  decide +kernel

private lemma smallWordsX2_inj :
    ∀ u ∈ smallWordsX2, ∀ v ∈ smallWordsX2,
      invWordPerm cycleSetX2 u = invWordPerm cycleSetX2 v → u = v := by
  decide +kernel

private lemma smallWordsX2_inQuad :
    ∀ u ∈ smallWordsX2, ∀ x : Fin 8,
      (x == 0 || x == 3 || x == 5 || x == 6) = true →
      let y := (invWordPerm cycleSetX2 u) x
      (y == 0 || y == 3 || y == 5 || y == 6) = true := by
  decide +kernel

private lemma isGeneratorQCycleSet_of_equiv {Y Z : Type*} [QCycleSet Y] [IsRegular Y]
    [QCycleSet Z] [IsRegular Z] (e : QCycleSetEquiv Y Z) {y : Y}
    (hy : isGeneratorQCycleSet y) : isGeneratorQCycleSet (e y) := by
  rw [isGeneratorQCycleSet_iff] at hy ⊢
  refine SubQCycleSet.ext fun z ↦ ⟨fun _ ↦ SubQCycleSet.mem_top z, fun _ ↦ ?_⟩
  have hmap_sig_symm : ∀ a b : Y,
      e ((QCycleSet.sigma a).symm b) = (QCycleSet.sigma (e a)).symm (e b) := by
    intro a b
    apply (QCycleSet.sigma (e a)).injective
    rw [← e.map_sigma, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hmap_del_symm : ∀ a b : Y,
      e ((QCycleSet.delta a).symm b) = (QCycleSet.delta (e a)).symm (e b) := by
    intro a b
    apply (QCycleSet.delta (e a)).injective
    have h1 : QCycleSet.delta (e a) (e ((QCycleSet.delta a).symm b)) =
        QCycleSet.colon (e a) (e ((QCycleSet.delta a).symm b)) := rfl
    rw [h1, ← e.map_colon, ← QCycleSet.delta_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hmem : e.symm z ∈ SubQCycleSet.closure ({y} : Set Y) := by
    rw [hy]
    exact SubQCycleSet.mem_top (e.symm z)
  have hcomap : SubQCycleSet.closure ({y} : Set Y) ≤
      { carrier := e ⁻¹' (SubQCycleSet.closure ({e y} : Set Z) : Set Z)
        sigma_mem' := fun {a b} ha hb ↦ by
          change e (QCycleSet.sigma a b) ∈ SubQCycleSet.closure ({e y} : Set Z)
          rw [e.map_sigma]
          exact (SubQCycleSet.closure ({e y} : Set Z)).sigma_mem ha hb
        colon_mem' := fun {a b} ha hb ↦ by
          change e (QCycleSet.colon a b) ∈ SubQCycleSet.closure ({e y} : Set Z)
          rw [e.map_colon]
          exact (SubQCycleSet.closure ({e y} : Set Z)).colon_mem ha hb
        sigma_symm_mem' := fun {a b} ha hb ↦ by
          change e ((QCycleSet.sigma a).symm b) ∈ SubQCycleSet.closure ({e y} : Set Z)
          rw [hmap_sig_symm]
          exact (SubQCycleSet.closure ({e y} : Set Z)).sigma_symm_mem ha hb
        delta_symm_mem' := fun {a b} ha hb ↦ by
          change e ((QCycleSet.delta a).symm b) ∈ SubQCycleSet.closure ({e y} : Set Z)
          rw [hmap_del_symm]
          exact (SubQCycleSet.closure ({e y} : Set Z)).delta_symm_mem ha hb } :=
    SubQCycleSet.closure_le.mpr
      (Set.singleton_subset_iff.mpr (SubQCycleSet.subset_closure (Set.mem_singleton (e y))))
  have hz : e (e.symm z) ∈ SubQCycleSet.closure ({e y} : Set Z) := hcomap hmem
  exact (e.toEquiv.apply_symm_apply z) ▸ hz

private lemma subQCycleSet_leftBrace_colon_eq_sigma {B : Type*} [instLB : LeftBrace B]
    (S : @SubQCycleSet B (@SkewLeftBrace.instQCycleSet B (@LeftBrace.toSkewLeftBrace B instLB))
      (@SkewLeftBrace.instIsRegular B (@LeftBrace.toSkewLeftBrace B instLB)))
    (x y : S) :
    @QCycleSet.colon S
      (@subQCycleSetInst B (@SkewLeftBrace.instQCycleSet B (@LeftBrace.toSkewLeftBrace B instLB))
        (@SkewLeftBrace.instIsRegular B (@LeftBrace.toSkewLeftBrace B instLB)) S) x y =
      @QCycleSet.sigma S
        (@subQCycleSetInst B (@SkewLeftBrace.instQCycleSet B (@LeftBrace.toSkewLeftBrace B instLB))
          (@SkewLeftBrace.instIsRegular B (@LeftBrace.toSkewLeftBrace B instLB)) S) x y := by
  apply Subtype.ext
  let a : B := x.1
  let b : B := y.1
  have hq : @CycleSet.toQCycleSet B (@LeftBrace.instCycleSet B instLB) =
      @SkewLeftBrace.instQCycleSet B (@LeftBrace.toSkewLeftBrace B instLB) :=
    @LeftBrace.toQCycleSet_eq_instQCycleSet B instLB
  calc @QCycleSet.colon B (@SkewLeftBrace.instQCycleSet B (@LeftBrace.toSkewLeftBrace B instLB)) a b
      = @QCycleSet.colon B (@CycleSet.toQCycleSet B (@LeftBrace.instCycleSet B instLB)) a b := by
        rw [← hq]
    _ = @QCycleSet.sigma B (@CycleSet.toQCycleSet B (@LeftBrace.instCycleSet B instLB)) a b := rfl
    _ = @QCycleSet.sigma B
          (@SkewLeftBrace.instQCycleSet B (@LeftBrace.toSkewLeftBrace B instLB)) a b := by
        rw [hq]

private def qCycleSetEquivOfCycleSet {X Y : Type*} [instC : CycleSet X] [instQ : QCycleSet Y]
    (e : X ≃ Y) (hcolon : ∀ x y : Y, @QCycleSet.colon Y instQ x y = @QCycleSet.sigma Y instQ x y)
    (hsig : ∀ i j : X, e (@CycleSet.sigma X instC i j) = @QCycleSet.sigma Y instQ (e i) (e j)) :
    @QCycleSetEquiv X Y (@CycleSet.toQCycleSet X instC) instQ :=
  @QCycleSetEquiv.mk X Y (@CycleSet.toQCycleSet X instC) instQ e hsig
    (fun i j ↦ (hsig i j).trans (hcolon (e i) (e j)).symm)

private lemma leftBrace_sigma_eq_lambdaFun {B : Type*} [instLB : LeftBrace B] (u v : B) :
    @QCycleSet.sigma B (@SkewLeftBrace.instQCycleSet B (@LeftBrace.toSkewLeftBrace B instLB))
      u v = @LeftBrace.lambdaFun B instLB u⁻¹ v := by
  have hq : @CycleSet.toQCycleSet B (@LeftBrace.instCycleSet B instLB) =
      @SkewLeftBrace.instQCycleSet B (@LeftBrace.toSkewLeftBrace B instLB) :=
    @LeftBrace.toQCycleSet_eq_instQCycleSet B instLB
  rw [← hq]
  rfl

private lemma surj_on_range_of_inj {ι B : Type*} [Finite ι] {ψ : ι → B}
    (hψ : Function.Injective ψ) {f : B → B} (hf : Function.Injective f)
    (hmap : ∀ u : ι, ∃ v : ι, f (ψ u) = ψ v) (i : ι) :
    ∃ z : ι, f (ψ z) = ψ i := by
  let φ : ι → ι := fun u ↦ Classical.choose (hmap u)
  have hφ : ∀ u : ι, f (ψ u) = ψ (φ u) := fun u ↦ Classical.choose_spec (hmap u)
  have hfinj : Function.Injective φ := fun u v huv ↦
    hψ (hf ((hφ u).trans ((congr_arg ψ huv).trans (hφ v).symm)))
  obtain ⟨z, hz⟩ := (Finite.injective_iff_bijective.mp hfinj).2 i
  exact ⟨z, (hφ z).trans (congr_arg ψ hz)⟩

private lemma tcb_and_iso_of_orbWords (c target : CycleSet (Fin 8))
    (hinj_c : @CycleSet.IsNondegenerate (Fin 8) c)
    (orbWords targetWords genProd : Fin 8 → List (Fin 8))
    (hinj : ∀ i j : Fin 8, invWordPerm c (orbWords i) = invWordPerm c (orbWords j) → i = j)
    (hgen_closed : ∀ x i : Fin 8, ∃ j : Fin 8,
      permBraceLambdaPerm c (@CycleSet.sigma (Fin 8) c x) (orbWords i) =
        invWordPerm c (orbWords j))
    (hiso : ∀ i j : Fin 8,
      permBraceLambdaPerm c (invWordPerm c (orbWords i))⁻¹ (orbWords j) =
        invWordPerm c (orbWords (@CycleSet.sigma (Fin 8) target i j)))
    (hreach : ∀ j : Fin 8, wordPerm target (targetWords j) 0 = j)
    (hgen_prod : ∀ x : Fin 8,
      ((genProd x).map (fun i ↦ invWordPerm c (orbWords i))).prod =
        (@CycleSet.sigma (Fin 8) c x)⁻¹) :
    let B := @CycleSet.permGroup (Fin 8) c
    let instLB : LeftBrace B := @permBrace (Fin 8) c hinj_c _ _
    let instSB : SkewLeftBrace B := @LeftBrace.toSkewLeftBrace B instLB
    let instQB : QCycleSet B := @SkewLeftBrace.instQCycleSet B instSB
    let instRB : IsRegular B := @SkewLeftBrace.instIsRegular B instSB
    let ψ : Fin 8 → B := fun i ↦ invWordElem c (orbWords i)
    @IsTransitiveCycleBase B instSB (Set.range ψ) ∧
      (∀ X : @SubQCycleSet B instQB instRB, @IsTransitiveCycleBase B instSB (X : Set B) →
        (∃ i₀ : Fin 8, ψ i₀ ∈ (X : Set B)) → (X : Set B) = Set.range ψ) ∧
      (∀ S : @SubQCycleSet B instQB instRB, (S : Set B) = Set.range ψ →
        Nonempty (@QCycleSetEquiv (Fin 8) S (@CycleSet.toQCycleSet (Fin 8) target)
          (@subQCycleSetInst B instQB instRB S))) := by
  intro B instLB instSB instQB instRB ψ
  let GB := @QCycleSet.permGroup B instQB instRB
  have hsig_lam : ∀ u v : B,
      (@QCycleSet.sigma B instQB u v).1 = (@LeftBrace.lambdaFun B instLB u⁻¹ v).1 :=
    fun u v ↦ congr_arg Subtype.val (@leftBrace_sigma_eq_lambdaFun B instLB u v)
  have hB_gen : ∀ a : B, a ∈ Subgroup.closure
      (Set.range fun x : Fin 8 ↦ (⟨@CycleSet.sigma (Fin 8) c x,
        @CycleSet.sigma_mem_permGroup (Fin 8) c x⟩ : B)) := by
    intro a
    have ha : a.1 ∈ Subgroup.closure (Set.range (@CycleSet.sigma (Fin 8) c)) := by
      rw [← @CycleSet.permGroup_def (Fin 8) c]
      exact a.2
    refine Subgroup.closure_induction
      (p := fun k _ ↦ ∀ hk : k ∈ @CycleSet.permGroup (Fin 8) c,
        (⟨k, hk⟩ : B) ∈ Subgroup.closure (Set.range fun x : Fin 8 ↦
          (⟨@CycleSet.sigma (Fin 8) c x, @CycleSet.sigma_mem_permGroup (Fin 8) c x⟩ : B)))
      ?_ (fun hk ↦ one_mem _)
      (fun _ _ hx₁ hx₂ ha hb _ ↦ mul_mem (ha hx₁) (hb hx₂))
      (fun _ hx₁ ha _ ↦ inv_mem (ha hx₁)) ha a.2
    rintro _ ⟨x, rfl⟩ hx
    exact Subgroup.subset_closure ⟨x, rfl⟩
  have hψ_inj : Function.Injective ψ := fun u v huv ↦
    hinj u v (congr_arg Subtype.val huv)
  have hlam_inj : ∀ (b u v : B),
      @LeftBrace.lambdaFun B instLB b u = @LeftBrace.lambdaFun B instLB b v → u = v := by
    intro b u v h
    have h1 := congr_arg (@LeftBrace.lambdaFun B instLB b⁻¹) h
    rwa [← @LeftBrace.lambdaFun_mul B instLB, inv_mul_cancel, @LeftBrace.lambdaFun_one B instLB,
      ← @LeftBrace.lambdaFun_mul B instLB, inv_mul_cancel,
      @LeftBrace.lambdaFun_one B instLB] at h1
  have hlam_closed : ∀ (a : B) (i : Fin 8), ∃ j : Fin 8,
      @LeftBrace.lambdaFun B instLB a (ψ i) = ψ j := by
    intro a i
    refine Subgroup.closure_induction
      (p := fun b _ ↦ ∀ i : Fin 8, ∃ j : Fin 8, @LeftBrace.lambdaFun B instLB b (ψ i) = ψ j)
      ?_ (fun i ↦ ⟨i, @LeftBrace.lambdaFun_one B instLB (ψ i)⟩) ?_ ?_ (hB_gen a) i
    · rintro _ ⟨x, rfl⟩ i
      obtain ⟨j, hj⟩ := hgen_closed x i
      refine ⟨j, Subtype.ext ?_⟩
      dsimp only [ψ]
      rw [@leftBrace_lambdaFun_invWordElem c hinj_c]
      exact hj
    · intro b₁ b₂ _ _ ih₁ ih₂ i
      obtain ⟨j, hj⟩ := ih₂ i
      obtain ⟨m, hm⟩ := ih₁ j
      refine ⟨m, ?_⟩
      rw [@LeftBrace.lambdaFun_mul B instLB, hj, hm]
    · intro b₁ _ ih i
      obtain ⟨z, hz⟩ := surj_on_range_of_inj hψ_inj (hlam_inj b₁) ih i
      refine ⟨z, hlam_inj b₁ _ _ ?_⟩
      rw [← @LeftBrace.lambdaFun_mul B instLB, mul_inv_cancel,
        @LeftBrace.lambdaFun_one B instLB, hz]
  have hGB_inv : ∀ g ∈ GB, ∀ b ∈ Set.range ψ, g b ∈ Set.range ψ := by
    rintro g hg _ ⟨i, rfl⟩
    suffices h : ∀ i : Fin 8, ∃ j : Fin 8, g (ψ i) = ψ j by
      obtain ⟨j, hj⟩ := h i; exact ⟨j, hj.symm⟩
    refine Subgroup.closure_induction ?_ (fun i ↦ ⟨i, rfl⟩) ?_ ?_ hg
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) i
      · obtain ⟨j, hj⟩ := hlam_closed a⁻¹ i
        exact ⟨j, Subtype.ext ((hsig_lam a (ψ i)).trans (congr_arg Subtype.val hj))⟩
      · have hdel : @QCycleSet.delta B instQB instRB a (ψ i) =
            @QCycleSet.sigma B instQB a (ψ i) :=
          (@sub_eq_add_neg B instLB.toAddCommGroup.toSubNegMonoid _ _).trans
            (@add_comm B instLB.toAddCommGroup.toAddCommMagma _ _)
        obtain ⟨j, hj⟩ := hlam_closed a⁻¹ i
        exact ⟨j, hdel.trans (Subtype.ext ((hsig_lam a (ψ i)).trans (congr_arg Subtype.val hj)))⟩
    · intro g₁ g₂ _ _ ih₁ ih₂ i
      obtain ⟨j, hj⟩ := ih₂ i; obtain ⟨m, hm⟩ := ih₁ j
      exact ⟨m, by simp only [Equiv.Perm.coe_mul, Function.comp_apply, hj, hm]⟩
    · intro g₁ _ ih i
      obtain ⟨z, hz⟩ := surj_on_range_of_inj hψ_inj g₁.injective ih i
      refine ⟨z, g₁.injective ?_⟩
      rw [Equiv.Perm.inv_def, g₁.apply_symm_apply, hz]
  have hsig_ψ : ∀ i j : Fin 8,
      @QCycleSet.sigma B instQB (ψ i) (ψ j) = ψ (@CycleSet.sigma (Fin 8) target i j) := by
    intro i j
    apply Subtype.ext
    dsimp only [ψ]
    rw [hsig_lam, @leftBrace_lambdaFun_invWordElem c hinj_c]
    exact hiso i j
  let wordGB : List (Fin 8) → GB := List.foldr
    (fun k acc ↦ ⟨@QCycleSet.sigma B instQB (ψ k),
      @QCycleSet.sigma_mem_permGroup B instQB instRB (ψ k)⟩ * acc) 1
  have hwordGB : ∀ (l : List (Fin 8)) (i : Fin 8),
      (wordGB l : Equiv.Perm B) (ψ i) = ψ (wordPerm target l i) := by
    intro l
    induction l with
    | nil => intro i; rfl
    | cons k ks ih =>
      intro i
      change (@QCycleSet.sigma B instQB (ψ k)) ((wordGB ks : Equiv.Perm B) (ψ i)) =
        ψ (@CycleSet.sigma (Fin 8) target k (wordPerm target ks i))
      rw [ih i, hsig_ψ]
  have horb_eq : MulAction.orbit GB (ψ 0) = Set.range ψ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨g, hg⟩, rfl⟩
      exact hGB_inv g hg (ψ 0) ⟨0, rfl⟩
    · rintro _ ⟨j, rfl⟩
      refine ⟨wordGB (targetWords j), ?_⟩
      change (wordGB (targetWords j) : Equiv.Perm B) (ψ 0) = ψ j
      rw [hwordGB, hreach j]
  have hmul_top : Subgroup.closure (Set.range ψ) = ⊤ := by
    refine Subgroup.ext fun g ↦ ?_
    simp only [Subgroup.mem_top, iff_true]
    have hgen_prod_B : ∀ x : Fin 8,
        ((genProd x).map ψ).prod =
          (⟨(@CycleSet.sigma (Fin 8) c x)⁻¹,
            inv_mem (@CycleSet.sigma_mem_permGroup (Fin 8) c x)⟩ : B) := by
      intro x
      apply Subtype.ext
      have hval : (((genProd x).map ψ).prod : Equiv.Perm (Fin 8)) =
          ((genProd x).map (fun i ↦ invWordPerm c (orbWords i))).prod := by
        induction genProd x with
        | nil => rfl
        | cons a as ih => simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]; rfl
      rw [hval, hgen_prod]
    have hgen_mem : ∀ x : Fin 8,
        (⟨@CycleSet.sigma (Fin 8) c x,
          @CycleSet.sigma_mem_permGroup (Fin 8) c x⟩ : B) ∈
          Subgroup.closure (Set.range ψ) := by
      intro x
      have hinv_mem : (⟨(@CycleSet.sigma (Fin 8) c x)⁻¹,
          inv_mem (@CycleSet.sigma_mem_permGroup (Fin 8) c x)⟩ : B) ∈
          Subgroup.closure (Set.range ψ) := by
        rw [← hgen_prod_B x]
        exact Subgroup.list_prod_mem _ fun b hb ↦ by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
          exact Subgroup.subset_closure ⟨i, rfl⟩
      have heq : (⟨@CycleSet.sigma (Fin 8) c x,
          @CycleSet.sigma_mem_permGroup (Fin 8) c x⟩ : B) =
          (⟨(@CycleSet.sigma (Fin 8) c x)⁻¹,
            inv_mem (@CycleSet.sigma_mem_permGroup (Fin 8) c x)⟩ : B)⁻¹ :=
        Subtype.ext (inv_inv _).symm
      rw [heq]
      exact inv_mem hinv_mem
    refine Subgroup.closure_induction ?_ (one_mem _) (fun _ _ _ _ ha hb ↦ mul_mem ha hb)
      (fun _ _ ha ↦ inv_mem ha) (hB_gen g)
    rintro _ ⟨x, rfl⟩
    exact hgen_mem x
  refine ⟨⟨⟨ψ 0, 0, rfl⟩, ⟨ψ 0, ⟨0, rfl⟩, horb_eq.symm⟩, ?_⟩, ?_, ?_⟩
  · exact ((@isCycleBase_iff_subgroup_closure B instSB inferInstance (X := Set.range ψ)
      hGB_inv).mpr hmul_top).2
  · rintro X htcb ⟨i₀, hi₀⟩
    have hi₀_orb : ψ i₀ ∈ MulAction.orbit GB (ψ 0) := horb_eq.symm ▸ ⟨i₀, rfl⟩
    have horb_i₀ : MulAction.orbit GB (ψ i₀) = Set.range ψ :=
      (MulAction.orbit_eq_iff.mpr hi₀_orb).trans horb_eq
    obtain ⟨⟨y₁, _, horb₁⟩⟩ := htcb.2
    have hi₀_orb1 : ψ i₀ ∈ MulAction.orbit GB y₁ := (Set.ext_iff.mp horb₁ (ψ i₀)).mp hi₀
    exact horb₁.trans ((MulAction.orbit_eq_iff.mpr hi₀_orb1).symm.trans horb_i₀)
  · intro S hS
    let e : Fin 8 ≃ S := Equiv.ofBijective
      (fun i ↦ ⟨ψ i, show ψ i ∈ (S : Set B) by rw [hS]; exact ⟨i, rfl⟩⟩)
      ⟨fun i j h ↦ hψ_inj (congr_arg Subtype.val h),
       fun ⟨_, hy⟩ ↦ by
         change _ ∈ (S : Set B) at hy
         rw [hS] at hy
         obtain ⟨i, rfl⟩ := hy
         exact ⟨i, rfl⟩⟩
    exact ⟨@qCycleSetEquivOfCycleSet (Fin 8) S target
      (@subQCycleSetInst B instQB instRB S) e
      (@subQCycleSet_leftBrace_colon_eq_sigma B instLB S)
      (fun i j ↦ Subtype.ext (hsig_ψ i j).symm)⟩

private def orb1GenProdX2 : Fin 8 → List (Fin 8)
  | 0 => [4]
  | 1 => [5]
  | 2 => [6]
  | 3 => [7]
  | 4 => [3]
  | 5 => [2]
  | 6 => [1]
  | 7 => [0]

private def orb6GenProdX2 : Fin 8 → List (Fin 8)
  | 0 => [0, 0, 3]
  | 1 => [0, 0, 2]
  | 2 => [1, 2, 2]
  | 3 => [0, 2, 2]
  | 4 => [0, 0, 7]
  | 5 => [0, 2, 7]
  | 6 => [0, 0, 5]
  | 7 => [1, 2, 7]

private lemma orb1_X2_spec :
    let B := @CycleSet.permGroup (Fin 8) cycleSetX2
    let instLB : LeftBrace B := @permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _
    let instSB : SkewLeftBrace B := @LeftBrace.toSkewLeftBrace B instLB
    let instQB : QCycleSet B := @SkewLeftBrace.instQCycleSet B instSB
    let instRB : IsRegular B := @SkewLeftBrace.instIsRegular B instSB
    let ψ : Fin 8 → B := fun i ↦ invWordElem cycleSetX2 (orb1WordsX2 i)
    @IsTransitiveCycleBase B instSB (Set.range ψ) ∧
      (∀ X : @SubQCycleSet B instQB instRB, @IsTransitiveCycleBase B instSB (X : Set B) →
        (∃ i₀ : Fin 8, ψ i₀ ∈ (X : Set B)) → (X : Set B) = Set.range ψ) ∧
      (∀ S : @SubQCycleSet B instQB instRB, (S : Set B) = Set.range ψ →
        Nonempty (@QCycleSetEquiv (Fin 8) S (@CycleSet.toQCycleSet (Fin 8) cycleSetX2)
          (@subQCycleSetInst B instQB instRB S))) :=
  tcb_and_iso_of_orbWords cycleSetX2 cycleSetX2 isNondegenerate_cycleSetX2 orb1WordsX2 wordsX2
    orb1GenProdX2 (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel)

private lemma orb6_X2_spec :
    let B := @CycleSet.permGroup (Fin 8) cycleSetX2
    let instLB : LeftBrace B := @permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _
    let instSB : SkewLeftBrace B := @LeftBrace.toSkewLeftBrace B instLB
    let instQB : QCycleSet B := @SkewLeftBrace.instQCycleSet B instSB
    let instRB : IsRegular B := @SkewLeftBrace.instIsRegular B instSB
    let ψ : Fin 8 → B := fun i ↦ invWordElem cycleSetX2 (orb6WordsX2 i)
    @IsTransitiveCycleBase B instSB (Set.range ψ) ∧
      (∀ X : @SubQCycleSet B instQB instRB, @IsTransitiveCycleBase B instSB (X : Set B) →
        (∃ i₀ : Fin 8, ψ i₀ ∈ (X : Set B)) → (X : Set B) = Set.range ψ) ∧
      (∀ S : @SubQCycleSet B instQB instRB, (S : Set B) = Set.range ψ →
        Nonempty (@QCycleSetEquiv (Fin 8) S (@CycleSet.toQCycleSet (Fin 8) cycleSetX2)
          (@subQCycleSetInst B instQB instRB S))) :=
  tcb_and_iso_of_orbWords cycleSetX2 cycleSetX2 isNondegenerate_cycleSetX2 orb6WordsX2 wordsX2
    orb6GenProdX2 (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel)

private lemma not_tcb_of_mem_smallWordsX2
    (X : @SubQCycleSet (@CycleSet.permGroup (Fin 8) cycleSetX2)
      (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _
        (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)))
      (@SkewLeftBrace.instIsRegular (@CycleSet.permGroup (Fin 8) cycleSetX2)
        (@LeftBrace.toSkewLeftBrace _
          (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _))))
    (htcb : @IsTransitiveCycleBase (@CycleSet.permGroup (Fin 8) cycleSetX2)
      (@LeftBrace.toSkewLeftBrace _
        (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)) (X : Set _))
    {u₀ : List (Fin 8)} (hu₀ : u₀ ∈ smallWordsX2)
    (hy₀ : invWordElem cycleSetX2 u₀ ∈ (X : Set _)) : False := by
  let B := @CycleSet.permGroup (Fin 8) cycleSetX2
  let instLB : LeftBrace B := @permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _
  let instSB : SkewLeftBrace B := @LeftBrace.toSkewLeftBrace B instLB
  let _ := instSB
  let GB := QCycleSet.permGroup B
  have hsig_lam : ∀ u v : B,
      (QCycleSet.sigma u v).1 = (@LeftBrace.lambdaFun B instLB u⁻¹ v).1 :=
    fun u v ↦ congr_arg Subtype.val (@leftBrace_sigma_eq_lambdaFun B instLB u v)
  let smallSet : Set B := {b : B | ∃ u ∈ smallWordsX2, invWordElem cycleSetX2 u = b}
  have hsmall_inv : ∀ g ∈ GB, ∀ b ∈ smallSet, g b ∈ smallSet := by
    intro g hg
    refine Subgroup.closure_induction ?_ (fun b hb ↦ hb) ?_ ?_ hg
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) _ ⟨u, hu, rfl⟩
      · obtain ⟨v, hv, hveq⟩ := List.mem_map.mp (mem_elemsPermGroupX2_of_mem_permGroup a⁻¹.2)
        obtain ⟨u', hu', hu'eq⟩ := smallWordsX2_lambda_closed v hv u hu
        refine ⟨u', hu', Subtype.ext ?_⟩
        rw [hsig_lam, leftBrace_lambdaFun_invWordElem, ← hveq]
        exact hu'eq.symm
      · have hdel : QCycleSet.delta a (invWordElem cycleSetX2 u) =
            QCycleSet.sigma a (invWordElem cycleSetX2 u) :=
          (@sub_eq_add_neg B instLB.toAddCommGroup.toSubNegMonoid _ _).trans
            (@add_comm B instLB.toAddCommGroup.toAddCommMagma _ _)
        rw [hdel]
        obtain ⟨v, hv, hveq⟩ := List.mem_map.mp (mem_elemsPermGroupX2_of_mem_permGroup a⁻¹.2)
        obtain ⟨u', hu', hu'eq⟩ := smallWordsX2_lambda_closed v hv u hu
        refine ⟨u', hu', Subtype.ext ?_⟩
        rw [hsig_lam, leftBrace_lambdaFun_invWordElem, ← hveq]
        exact hu'eq.symm
    · intro g₁ g₂ _ _ ih₁ ih₂ b hb
      exact ih₁ _ (ih₂ b hb)
    · intro g₁ _ ih b hb
      let ψs : {s : List (Fin 8) // s ∈ smallWordsX2} → B := fun s ↦ invWordElem cycleSetX2 s.1
      have hψs_inj : Function.Injective ψs := fun s₁ s₂ hs ↦
        Subtype.ext (smallWordsX2_inj s₁.1 s₁.2 s₂.1 s₂.2 (congr_arg Subtype.val hs))
      have hmap : ∀ u : {s : List (Fin 8) // s ∈ smallWordsX2},
          ∃ v : {s : List (Fin 8) // s ∈ smallWordsX2}, g₁ (ψs u) = ψs v := fun u ↦ by
        obtain ⟨v, hv, hveq⟩ := ih (ψs u) ⟨u.1, u.2, rfl⟩
        exact ⟨⟨v, hv⟩, hveq.symm⟩
      obtain ⟨u, hu, rfl⟩ := hb
      obtain ⟨z, hz⟩ := surj_on_range_of_inj hψs_inj g₁.injective hmap ⟨u, hu⟩
      refine ⟨z.1, z.2, g₁.injective ?_⟩
      rw [Equiv.Perm.inv_def, g₁.apply_symm_apply, hz]
  obtain ⟨⟨y₁, hy₁, horb₁⟩⟩ := htcb.2
  have hy₀_small : invWordElem cycleSetX2 u₀ ∈ smallSet := ⟨u₀, hu₀, rfl⟩
  have hy₁_small : y₁ ∈ smallSet := by
    obtain ⟨g, hg⟩ := (Set.ext_iff.mp horb₁ (invWordElem cycleSetX2 u₀)).mp hy₀
    change g.1 y₁ = invWordElem cycleSetX2 u₀ at hg
    have hy₁_eq : y₁ = g.1⁻¹ (invWordElem cycleSetX2 u₀) := by
      apply g.1.injective
      rw [Equiv.Perm.inv_def, g.1.apply_symm_apply, hg]
    rw [hy₁_eq]
    exact hsmall_inv g.1⁻¹ (inv_mem g.2) _ hy₀_small
  have hX_sub : (X : Set B) ⊆ smallSet := by
    rw [horb₁]
    rintro _ ⟨g, rfl⟩
    exact hsmall_inv g.1 g.2 y₁ hy₁_small
  let inQuad : Fin 8 → Bool := fun x ↦ x == 0 || x == 3 || x == 5 || x == 6
  let P : B → Prop := fun b ↦ ∀ x : Fin 8, inQuad x = true → inQuad (b.1 x) = true
  have hsmall_P : ∀ b ∈ smallSet, P b := by
    rintro _ ⟨u, hu, rfl⟩ x hx
    exact smallWordsX2_inQuad u hu x hx
  have hsub_P : ∀ b ∈ Subgroup.closure (X : Set B), P b := by
    intro b hb
    refine Subgroup.closure_induction (fun x hx ↦ hsmall_P x (hX_sub hx))
      (fun _ hx ↦ hx) (fun _ _ _ _ ha hb x hx ↦ ha _ (hb x hx)) ?_ hb
    intro a _ ha x hx
    let Q := {y : Fin 8 // inQuad y = true}
    let φ : Q → Q := fun y ↦ ⟨a.1 y.1, ha y.1 y.2⟩
    have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦
      Subtype.ext (a.1.injective (congr_arg Subtype.val h))
    obtain ⟨y, hy⟩ := (Finite.injective_iff_bijective.mp hφ_inj).2 ⟨x, hx⟩
    have hy_eq : a.1⁻¹ x = y.1 := by
      apply a.1.injective
      rw [Equiv.Perm.inv_def, a.1.apply_symm_apply]
      exact (congr_arg Subtype.val hy).symm
    change inQuad (a.1⁻¹ x) = true
    rw [hy_eq]
    exact y.2
  have htop : Subgroup.closure (X : Set B) = ⊤ := by
    ext z
    simp only [Subgroup.mem_top, iff_true]
    change z ∈ (Subgroup.closure (X : Set B) : Set B)
    rw [← @addSubgroup_closure_eq_subgroup_closure B instSB inferInstance X]
    change z ∈ AddSubgroup.closure (X : Set B)
    rw [htcb.2.2]
    exact AddSubgroup.mem_top z
  have h4 : P (invWordElem cycleSetX2 [4]) :=
    hsub_P _ (htop ▸ Subgroup.mem_top _)
  exact (by decide +kernel : ¬ P (invWordElem cycleSetX2 [4])) h4

private lemma tcb_X2_cases
    (X : @SubQCycleSet (@CycleSet.permGroup (Fin 8) cycleSetX2)
      (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _
        (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)))
      (@SkewLeftBrace.instIsRegular (@CycleSet.permGroup (Fin 8) cycleSetX2)
        (@LeftBrace.toSkewLeftBrace _
          (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _))))
    (htcb : @IsTransitiveCycleBase (@CycleSet.permGroup (Fin 8) cycleSetX2)
      (@LeftBrace.toSkewLeftBrace _
        (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)) (X : Set _)) :
    ((X : Set _) = Set.range (fun i : Fin 8 ↦ invWordElem cycleSetX2 (orb1WordsX2 i)) ∨
     (X : Set _) = Set.range (fun i : Fin 8 ↦ invWordElem cycleSetX2 (orb6WordsX2 i))) ∧
      Nonempty (@QCycleSetEquiv (Fin 8) X (@CycleSet.toQCycleSet (Fin 8) cycleSetX2)
        (@subQCycleSetInst _
          (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _
            (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)))
          (@SkewLeftBrace.instIsRegular _ (@LeftBrace.toSkewLeftBrace _
            (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _))) X)) := by
  obtain ⟨y₀, hy₀⟩ := htcb.1
  have hy₀_mem : y₀.1 ∈ elemsPermGroupX2 := mem_elemsPermGroupX2_of_mem_permGroup y₀.2
  obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hy₀_mem
  by_cases horb1 : ∃ i : Fin 8, invWordPerm cycleSetX2 (orb1WordsX2 i) = invWordPerm cycleSetX2 w
  · obtain ⟨i₀, hi₀⟩ := horb1
    have hi₀_mem : invWordElem cycleSetX2 (orb1WordsX2 i₀) ∈ (X : Set _) := by
      have : invWordElem cycleSetX2 (orb1WordsX2 i₀) = y₀ := Subtype.ext (hi₀.trans hweq)
      rwa [this]
    have hX_eq := orb1_X2_spec.2.1 X htcb ⟨i₀, hi₀_mem⟩
    exact ⟨Or.inl hX_eq, orb1_X2_spec.2.2 X hX_eq⟩
  · by_cases horb6 :
        ∃ i : Fin 8, invWordPerm cycleSetX2 (orb6WordsX2 i) = invWordPerm cycleSetX2 w
    · obtain ⟨i₀, hi₀⟩ := horb6
      have hi₀_mem : invWordElem cycleSetX2 (orb6WordsX2 i₀) ∈ (X : Set _) := by
        have : invWordElem cycleSetX2 (orb6WordsX2 i₀) = y₀ := Subtype.ext (hi₀.trans hweq)
        rwa [this]
      have hX_eq := orb6_X2_spec.2.1 X htcb ⟨i₀, hi₀_mem⟩
      exact ⟨Or.inr hX_eq, orb6_X2_spec.2.2 X hX_eq⟩
    · obtain ⟨u₀, hu₀, hu₀eq⟩ := wordsPermGroupX2_mem_smallWordsX2 w hw horb1 horb6
      have hu₀_mem : invWordElem cycleSetX2 u₀ ∈ (X : Set _) := by
        have : invWordElem cycleSetX2 u₀ = y₀ := Subtype.ext (hu₀eq.trans hweq)
        rwa [this]
      exact False.elim (not_tcb_of_mem_smallWordsX2 X htcb hu₀ hu₀_mem)

/-- The permutation brace of $X_2$ has exactly $2$ transitive cycle bases, and every transitive
cycle base of it is isomorphic to $X_2$ (Example 4.7). -/
theorem transitiveCycleBases_permBrace_cycleSetX2 :
    {S : Set (@CycleSet.permGroup (Fin 8) cycleSetX2) |
      @IsTransitiveCycleBase (@CycleSet.permGroup (Fin 8) cycleSetX2)
        (@LeftBrace.toSkewLeftBrace _
          (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)) S}.ncard = 2 ∧
    ∀ S : @SubQCycleSet (@CycleSet.permGroup (Fin 8) cycleSetX2)
        (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _
          (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)))
        (@SkewLeftBrace.instIsRegular _ (@LeftBrace.toSkewLeftBrace _
          (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _))),
      @IsTransitiveCycleBase (@CycleSet.permGroup (Fin 8) cycleSetX2)
        (@LeftBrace.toSkewLeftBrace _
          (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)) (S : Set _) →
      Nonempty (@QCycleSetEquiv (Fin 8) S (@CycleSet.toQCycleSet (Fin 8) cycleSetX2)
        (@subQCycleSetInst _
          (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _
            (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)))
          (@SkewLeftBrace.instIsRegular _ (@LeftBrace.toSkewLeftBrace _
            (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _))) S)) := by
  let B := @CycleSet.permGroup (Fin 8) cycleSetX2
  let instLB : LeftBrace B := @permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _
  let instSB : SkewLeftBrace B := @LeftBrace.toSkewLeftBrace B instLB
  let O1 : Set B := Set.range (fun i : Fin 8 ↦ invWordElem cycleSetX2 (orb1WordsX2 i))
  let O6 : Set B := Set.range (fun i : Fin 8 ↦ invWordElem cycleSetX2 (orb6WordsX2 i))
  refine ⟨?_, fun S hS ↦ (tcb_X2_cases S hS).2⟩
  have hset : {S : Set B | @IsTransitiveCycleBase B instSB S} = {O1, O6} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hS ↦ (tcb_X2_cases (@IsTransitiveCycleBase.toSubQCycleSet B instSB S hS) hS).1, ?_⟩
    rintro (rfl | rfl)
    · exact orb1_X2_spec.1
    · exact orb6_X2_spec.1
  have hne : O1 ≠ O6 := by
    intro heq
    obtain ⟨i, hi⟩ : invWordElem cycleSetX2 (orb1WordsX2 0) ∈ O6 := heq ▸ ⟨0, rfl⟩
    have hperm : ∃ i : Fin 8,
        invWordPerm cycleSetX2 (orb6WordsX2 i) = invWordPerm cycleSetX2 (orb1WordsX2 0) :=
      ⟨i, congr_arg Subtype.val hi⟩
    exact (by decide : ¬ ∃ i : Fin 8,
      invWordPerm cycleSetX2 (orb6WordsX2 i) = invWordPerm cycleSetX2 (orb1WordsX2 0)) hperm
  rw [hset, Set.ncard_pair hne]

/-- The permutation brace of $X_2$ is not a one-generator brace (Example 4.7). -/
theorem not_isOneGenerator_permBrace_cycleSetX2 :
    ¬ @isOneGeneratorSkewBrace (@CycleSet.permGroup (Fin 8) cycleSetX2)
      (@LeftBrace.toSkewLeftBrace _
        (@permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _)) := by
  let B := @CycleSet.permGroup (Fin 8) cycleSetX2
  let instLB : LeftBrace B := @permBrace (Fin 8) cycleSetX2 isNondegenerate_cycleSetX2 _ _
  let instSB : SkewLeftBrace B := @LeftBrace.toSkewLeftBrace B instLB
  let instQB : QCycleSet B := @SkewLeftBrace.instQCycleSet B instSB
  let instRB : IsRegular B := @SkewLeftBrace.instIsRegular B instSB
  intro h1
  obtain ⟨X, htcb, ⟨x₀, hx₀⟩⟩ :=
    (@isOneGeneratorLeftBrace_iff_exists_oneGen_cycleBase B instLB).mp h1
  obtain ⟨eqv⟩ := transitiveCycleBases_permBrace_cycleSetX2.2 X htcb
  let eqvSymm := @QCycleSetEquiv.symm (Fin 8) X (@CycleSet.toQCycleSet (Fin 8) cycleSetX2)
    (@subQCycleSetInst B instQB instRB X) eqv
  exact not_isOneGenerator_cycleSetX2 ⟨eqvSymm x₀,
    @isGeneratorQCycleSet_of_equiv X (Fin 8)
      (@subQCycleSetInst B instQB instRB X) (@subQCycleSetRegular B instQB instRB X)
      (@CycleSet.toQCycleSet (Fin 8) cycleSetX2)
      (@CycleSet.isRegular_toQCycleSet (Fin 8) cycleSetX2) eqvSymm x₀ hx₀⟩

/-- In the permutation brace $B$ of $X_1$, no element of the embedded copy of $X_1$ generates $B$
(Example 4.8, first assertion). -/
theorem not_isGenerator_permBrace_sigmaHom_cycleSetX1 (x : Fin 8) :
    ¬ @isGeneratorSkewBrace (@CycleSet.permGroup (Fin 8) cycleSetX1)
      (@LeftBrace.toSkewLeftBrace _
        (@permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _))
      (@permBrace_sigmaHom (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _ x) := by
  let _ := cycleSetX1
  let instLB := @permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _
  let instSB : SkewLeftBrace (@CycleSet.permGroup (Fin 8) cycleSetX1) :=
    @LeftBrace.toSkewLeftBrace _ instLB
  let B := @CycleSet.permGroup (Fin 8) cycleSetX1
  let ι := @permBrace_sigmaHom (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _
  have htcb := @isTransitiveCycleBase_range_permBrace_sigmaHom (Fin 8) cycleSetX1
    isNondegenerate_cycleSetX1 _ _ isIndecomposable_cycleSetX1
  let S : @SubQCycleSet B (@SkewLeftBrace.instQCycleSet B instSB)
      (@SkewLeftBrace.instIsRegular B instSB) := htcb.toSubQCycleSet
  have hinj : Function.Injective ι :=
    @injective_permBrace_sigmaHom (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _ (by decide)
  intro hgen
  obtain ⟨_, hcl⟩ := (@oneGenSkewBrace_element_iff B instSB inferInstance S
    htcb.isIndecomposable (x := ι x) ⟨x, rfl⟩).mp hgen
  have hx : @isGeneratorQCycleSet (Fin 8) (@CycleSet.toQCycleSet (Fin 8) cycleSetX1)
      (@CycleSet.isRegular_toQCycleSet (Fin 8) cycleSetX1) x :=
    (@isGenerator_iff_image_closure_eq (Fin 8) B cycleSetX1 instLB ι hinj S rfl x).mpr hcl
  exact not_isOneGenerator_cycleSetX1 ⟨x, hx⟩

private def tcbX1Words : Fin 8 → List (Fin 8)
  | 0 => [6, 6, 1]
  | 1 => [5, 0, 1]
  | 2 => [6, 6, 0]
  | 3 => [6, 5, 0]
  | 4 => [7, 4, 1]
  | 5 => [6, 1, 0]
  | 6 => [4, 1, 0]
  | 7 => [4, 2, 0]

private def tcbX1GenProd : Fin 8 → List (Fin 8)
  | 0 => [1, 5, 2]
  | 1 => [1, 5, 0]
  | 2 => [5, 5, 0]
  | 3 => [5, 0, 1]
  | 4 => [7, 2, 0]
  | 5 => [5, 2, 0]
  | 6 => [5, 3, 0]
  | 7 => [7, 4, 2]

/-- The permutation brace of $X_1$ admits a transitive cycle base of size $8$ isomorphic to $X_3$
(Example 4.8). -/
theorem exists_transitiveCycleBase_iso_cycleSetX3_permBrace_cycleSetX1 :
    ∃ S : @SubQCycleSet (@CycleSet.permGroup (Fin 8) cycleSetX1)
        (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _
          (@permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _)))
        (@SkewLeftBrace.instIsRegular _ (@LeftBrace.toSkewLeftBrace _
          (@permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _))),
      @IsTransitiveCycleBase (@CycleSet.permGroup (Fin 8) cycleSetX1)
        (@LeftBrace.toSkewLeftBrace _
          (@permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _)) (S : Set _) ∧
      Nat.card S = 8 ∧
      Nonempty (@QCycleSetEquiv (Fin 8) S (@CycleSet.toQCycleSet (Fin 8) cycleSetX3)
        (@subQCycleSetInst _
          (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _
            (@permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _)))
          (@SkewLeftBrace.instIsRegular _ (@LeftBrace.toSkewLeftBrace _
            (@permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _))) S)) := by
  let B := @CycleSet.permGroup (Fin 8) cycleSetX1
  let instLB : LeftBrace B := @permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _
  let instSB : SkewLeftBrace B := @LeftBrace.toSkewLeftBrace B instLB
  let instQB : QCycleSet B := @SkewLeftBrace.instQCycleSet B instSB
  let instRB : IsRegular B := @SkewLeftBrace.instIsRegular B instSB
  obtain ⟨htcb, _, hiso⟩ := tcb_and_iso_of_orbWords cycleSetX1 cycleSetX3 isNondegenerate_cycleSetX1
    tcbX1Words wordsX3 tcbX1GenProd (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)
  let S := @IsTransitiveCycleBase.toSubQCycleSet B instSB _ htcb
  obtain ⟨eqv⟩ := hiso S rfl
  let e := @QCycleSetEquiv.toEquiv (Fin 8) S (@CycleSet.toQCycleSet (Fin 8) cycleSetX3)
    (@subQCycleSetInst B instQB instRB S) eqv
  exact ⟨S, htcb, (Nat.card_congr e.symm).trans (Nat.card_fin 8), ⟨eqv⟩⟩

/-- The permutation brace of $X_1$ is a one-generator brace because it admits a transitive cycle
base of size $8$ isomorphic to the one-generator cycle set $X_3$ (Example 4.8). -/
theorem isOneGenerator_permBrace_cycleSetX1 :
    @isOneGeneratorSkewBrace (@CycleSet.permGroup (Fin 8) cycleSetX1)
      (@LeftBrace.toSkewLeftBrace _
        (@permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _)) := by
  let B := @CycleSet.permGroup (Fin 8) cycleSetX1
  let instLB : LeftBrace B := @permBrace (Fin 8) cycleSetX1 isNondegenerate_cycleSetX1 _ _
  let instSB : SkewLeftBrace B := @LeftBrace.toSkewLeftBrace B instLB
  let instQB : QCycleSet B := @SkewLeftBrace.instQCycleSet B instSB
  let instRB : IsRegular B := @SkewLeftBrace.instIsRegular B instSB
  obtain ⟨S, htcb, _, ⟨eqv⟩⟩ := exists_transitiveCycleBase_iso_cycleSetX3_permBrace_cycleSetX1
  let e := @QCycleSetEquiv.toEquiv (Fin 8) S (@CycleSet.toQCycleSet (Fin 8) cycleSetX3)
    (@subQCycleSetInst B instQB instRB S) eqv
  exact (@isOneGeneratorLeftBrace_iff_exists_oneGen_cycleBase B instLB).mpr
    ⟨S, htcb, ⟨e 0, @isGeneratorQCycleSet_of_equiv (Fin 8) S
      (@CycleSet.toQCycleSet (Fin 8) cycleSetX3)
      (@CycleSet.isRegular_toQCycleSet (Fin 8) cycleSetX3)
      (@subQCycleSetInst B instQB instRB S) (@subQCycleSetRegular B instQB instRB S)
      eqv 0 isGenerator_zero_cycleSetX3⟩⟩

end Papers.arxiv_2506_12503
