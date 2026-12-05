module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Andrzej P. Kisielewicz,
   Krzysztof Przesławski, "Neighborly boxes and strings with jokers; constructions and
   asymptotics", arXiv:2508.20648v1, https://arxiv.org/abs/2508.20648v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Polytope.NeighborlyBox.GrahamPollak
public import Mathlib.InformationTheory.Hamming

/-!
# Neighborly Boxes and Strings with Jokers: Core Definitions and Section 1–2 API

Core definitions, notation operators, and foundational Section 1–2 identities for the
combinatorial encoding of $k$-neighborly axis-aligned cuboids via ternary strings with jokers
and the block-code construction in Hamming cubes, proved under standard Lean axioms.

## Main declarations

- `conjecture_limit_iff`, `limit_conjecture_one_gamma`, `conjecture_pascal_iff`,
  `neighborlyBoxNumber_zero_boundary`, `neighborlyBoxNumber_gt_boundary`: introductory
  conjectures and boundary identities on canonical `NeighborlyBox` carriers.
- `BinaryWord`, `binToTernary`, `ternaryDist_binToTernary`, `exampleWordU`, `exampleWordV`:
  binary string embedding into ternary strings and concrete distinct zero-distance strings.
- `binAntipode`, `setAntipode`, `binWeight`, `binInner`, `suffixWord`: antipode, weight,
  inner product, and suffix projection on binary words, with Hamming and antipode identities.
- `pairDiam`, `codeDiam`, `binPairDiam`, `DefinesPartition`: set-pair diameters and indexed
  set partitions.
- `alphaWord`, `omegaWord`, `transitionIdx`, `cylA`, `sliceX`, `blockB`, `starPower`,
  `appendCodeWord`, `blockC`, `jokerCode`: building blocks of the $(d - s)$-neighborly code.

## Source correspondence

- Section 1 (`\label{Conjecture Limit}`, Subsection 1.1):
  `conjecture_limit_iff`, `limit_conjecture_one_gamma`, `conjecture_pascal_iff`,
  `neighborlyBoxNumber_zero_boundary`, `neighborlyBoxNumber_gt_boundary`, `BinaryWord`,
  `binToTernary`, `ternaryDist_binToTernary`, `exampleWordU`, `exampleWordV`,
  `exampleWordU_ne_exampleWordV_and_ternaryDist_eq_zero`.
- Section 2 notation and operators: `binAntipode`, `setAntipode`, `binWeight`, `binInner`,
  `hammingDist_eq_binWeight_add_sub_two_mul_binInner`, `binInner_binAntipode_add`,
  `suffixWord`, `pairDiam`, `codeDiam`, `binPairDiam`, `DefinesPartition`, `alphaWord`,
  `omegaWord`, `transitionIdx`, `cylA`, `sliceX`, `blockB`, `starPower`, `appendCodeWord`,
  `blockC`, `jokerCode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_20648

open PaperLib.NeighborlyBox Finset

/-! ### Section 1 Conjectures, Boundary Values, and Ternary-Binary Bridge -/

/-- Equivalence of the limit conjecture with the existence of asymptotic limits
$\lim_{d \to \infty} n(k, d) / d^k = \gamma_k$ for all $k \ge 1$. -/
theorem conjecture_limit_iff :
    NeighborlyLimitConjecture ↔
      ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ,
        Filter.Tendsto (fun d : ℕ ↦ (neighborlyBoxNumber k d : ℝ) / (d : ℝ) ^ k)
          Filter.atTop (nhds γ) := by
  simp [neighborlyLimitConjecture_iff, neighborlyLimitConjectureAt_def]

/-- For $k = 1$, the neighborly box ratio $n(1, d) / d^1$ converges to $\gamma_1 = 1$. -/
theorem limit_conjecture_one_gamma :
    Filter.Tendsto (fun d : ℕ ↦ (neighborlyBoxNumber 1 d : ℝ) / (d : ℝ) ^ 1)
      Filter.atTop (nhds 1) := by
  simpa using tendsto_neighborlyBoxNumber_one_div

/-- Equivalence of the Pascal-type recurrence conjecture with
$n(k, d) \le n(k - 1, d - 1) + n(k, d - 1)$ for all $1 \le k \le d$. -/
theorem conjecture_pascal_iff :
    NeighborlyPascalConjecture ↔
      ∀ k d : ℕ, 1 ≤ k → k ≤ d →
        neighborlyBoxNumber k d ≤
          neighborlyBoxNumber (k - 1) (d - 1) + neighborlyBoxNumber k (d - 1) :=
  neighborlyPascalConjecture_iff

/-- Boundary value $n(0, d) = 1$ used in the Pascal-type recurrence. -/
theorem neighborlyBoxNumber_zero_boundary (d : ℕ) : neighborlyBoxNumber 0 d = 1 :=
  neighborlyBoxNumber_zero d

/-- Boundary value $n(k, d) = 2^d$ for $k > d$ used in the Pascal-type recurrence. -/
theorem neighborlyBoxNumber_gt_boundary {k d : ℕ} (h : d < k) :
    neighborlyBoxNumber k d = 2 ^ d :=
  neighborlyBoxNumber_eq_two_pow_of_le h.le

/-- A binary word of length `n`, modeling $I^n = \{0, 1\}^n$. -/
abbrev BinaryWord (n : ℕ) := Fin n → Bool

/-- Embedding of binary words $I^n$ into ternary words $S^n = \{0, 1, \ast\}^n$. -/
def binToTernary {n : ℕ} (x : BinaryWord n) : TernaryWord n :=
  fun i ↦ TernarySymbol.ofBool (x i)

/-- Unapplied definitional equation for `binToTernary`. -/
theorem binToTernary_def {n : ℕ} (x : BinaryWord n) :
    binToTernary x = fun i ↦ TernarySymbol.ofBool (x i) := rfl

/-- Coordinatewise evaluation of `binToTernary`. -/
@[simp]
theorem binToTernary_apply {n : ℕ} (x : BinaryWord n) (i : Fin n) :
    binToTernary x i = TernarySymbol.ofBool (x i) := rfl

/-- Embedding binary words into ternary words is injective. -/
theorem binToTernary_injective {n : ℕ} : Function.Injective (binToTernary (n := n)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- An embedded binary word never takes the joker symbol. -/
theorem binToTernary_ne_joker {n : ℕ} (x : BinaryWord n) (i : Fin n) :
    binToTernary x i ≠ .joker := by
  cases hx : x i <;> simp [hx]

/-- On binary words, ternary passing distance coincides with Hamming distance. -/
@[simp]
theorem ternaryDist_binToTernary {n : ℕ} (x y : BinaryWord n) :
    ternaryDist (binToTernary x) (binToTernary y) = hammingDist x y := by
  rw [ternaryDist_eq_card_filter, hammingDist]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- First length-$4$ ternary word $0\ast 1\ast$ illustrating zero passing distance. -/
def exampleWordU : TernaryWord 4 := ![.zero, .joker, .one, .joker]

/-- Definitional equation for `exampleWordU`. -/
theorem exampleWordU_def : exampleWordU = ![.zero, .joker, .one, .joker] := rfl

/-- Coordinate evaluation of `exampleWordU`. -/
@[simp]
theorem exampleWordU_apply (i : Fin 4) :
    exampleWordU i = (![.zero, .joker, .one, .joker] : TernaryWord 4) i := rfl

/-- Second length-$4$ ternary word $\ast 1\ast 0$ illustrating zero passing distance. -/
def exampleWordV : TernaryWord 4 := ![.joker, .one, .joker, .zero]

/-- Definitional equation for `exampleWordV`. -/
theorem exampleWordV_def : exampleWordV = ![.joker, .one, .joker, .zero] := rfl

/-- Coordinate evaluation of `exampleWordV`. -/
@[simp]
theorem exampleWordV_apply (i : Fin 4) :
    exampleWordV i = (![.joker, .one, .joker, .zero] : TernaryWord 4) i := rfl

/-- The words $0\ast 1\ast$ and $\ast 1\ast 0$ are distinct yet have passing distance $0$. -/
theorem exampleWordU_ne_exampleWordV_and_ternaryDist_eq_zero :
    exampleWordU ≠ exampleWordV ∧ ternaryDist exampleWordU exampleWordV = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0
    simp at h0
  · rw [ternaryDist_eq_card_filter, card_eq_zero, eq_empty_iff_forall_notMem]
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      rcases i with ⟨v, hv⟩
      rcases v with _ | _ | _ | _ | v
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · omega
    rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hi (by decide)

/-! ### Binary Word Operations: Antipode, Weight, Inner Product, and Suffix -/

/-- The coordinatewise antipode $\bar{x}$ of a binary word $x \in I^n$. -/
def binAntipode {n : ℕ} (x : BinaryWord n) : BinaryWord n :=
  fun i ↦ !(x i)

/-- Unapplied definitional equation for `binAntipode`. -/
theorem binAntipode_def {n : ℕ} (x : BinaryWord n) : binAntipode x = fun i ↦ !(x i) := rfl

/-- Coordinatewise evaluation of `binAntipode`. -/
@[simp]
theorem binAntipode_apply {n : ℕ} (x : BinaryWord n) (i : Fin n) :
    binAntipode x i = !(x i) := rfl

/-- Applying `binAntipode` twice returns the original word. -/
@[simp]
theorem binAntipode_binAntipode {n : ℕ} (x : BinaryWord n) :
    binAntipode (binAntipode x) = x := by
  funext i; simp

/-- Coordinatewise antipode is an involution on `BinaryWord n`. -/
theorem binAntipode_involutive {n : ℕ} : Function.Involutive (binAntipode (n := n)) :=
  binAntipode_binAntipode

/-- Coordinatewise antipode is injective. -/
theorem binAntipode_injective {n : ℕ} : Function.Injective (binAntipode (n := n)) :=
  binAntipode_involutive.injective

/-- Injectivity iff for `binAntipode`. -/
@[simp]
theorem binAntipode_inj {n : ℕ} {x y : BinaryWord n} :
    binAntipode x = binAntipode y ↔ x = y :=
  binAntipode_injective.eq_iff

/-- Hamming distance is invariant under taking coordinatewise antipodes. -/
@[simp]
theorem hammingDist_binAntipode {n : ℕ} (x y : BinaryWord n) :
    hammingDist (binAntipode x) (binAntipode y) = hammingDist x y := by
  rw [hammingDist, hammingDist]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, binAntipode_apply, ne_eq]
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- Setwise antipode $\bar{A} = \{\bar{x} : x \in A\}$ of a binary code $A \subseteq I^n$. -/
def setAntipode {n : ℕ} (A : Finset (BinaryWord n)) : Finset (BinaryWord n) :=
  A.image binAntipode

/-- Definitional equation for `setAntipode`. -/
theorem setAntipode_def {n : ℕ} (A : Finset (BinaryWord n)) :
    setAntipode A = A.image binAntipode := rfl

/-- Membership in `setAntipode A` is equivalent to the antipode lying in `A`. -/
@[simp]
theorem mem_setAntipode {n : ℕ} {A : Finset (BinaryWord n)} {x : BinaryWord n} :
    x ∈ setAntipode A ↔ binAntipode x ∈ A := by
  rw [setAntipode_def, mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ by simpa [← hxy] using hy,
    fun hx ↦ ⟨binAntipode x, hx, binAntipode_binAntipode x⟩⟩

/-- An antipode word `binAntipode x` belongs to `setAntipode A` iff `x ∈ A`. -/
theorem binAntipode_mem_setAntipode {n : ℕ} {A : Finset (BinaryWord n)} {x : BinaryWord n} :
    binAntipode x ∈ setAntipode A ↔ x ∈ A := by
  simp

/-- Setwise antipode is involutive. -/
@[simp]
theorem setAntipode_setAntipode {n : ℕ} (A : Finset (BinaryWord n)) :
    setAntipode (setAntipode A) = A := by
  ext x; simp

/-- Setwise antipode preserves cardinality. -/
@[simp]
theorem card_setAntipode {n : ℕ} (A : Finset (BinaryWord n)) : #(setAntipode A) = #A :=
  card_image_of_injective A binAntipode_injective

/-- Setwise antipode distributes over finite-set intersection. -/
theorem setAntipode_inter {n : ℕ} (A B : Finset (BinaryWord n)) :
    setAntipode (A ∩ B) = setAntipode A ∩ setAntipode B := by
  ext x; simp

/-- Hamming weight $|x| = \sum_{i=1}^n x_i$ of a binary word $x \in I^n$. -/
def binWeight {n : ℕ} (x : BinaryWord n) : ℕ :=
  #{i : Fin n | x i = true}

/-- Definitional equation for `binWeight`. -/
theorem binWeight_def {n : ℕ} (x : BinaryWord n) :
    binWeight x = #{i : Fin n | x i = true} := rfl

/-- The Hamming weight of a length-`n` binary word is at most `n`. -/
theorem binWeight_le {n : ℕ} (x : BinaryWord n) : binWeight x ≤ n :=
  (card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- Weight of the antipode: $|\bar{x}| = n - |x|$. -/
@[simp]
theorem binWeight_binAntipode {n : ℕ} (x : BinaryWord n) :
    binWeight (binAntipode x) = n - binWeight x := by
  have hadd : binWeight (binAntipode x) + binWeight x = n := by
    rw [binWeight_def, binWeight_def, card_filter, card_filter, ← sum_add_distrib]
    trans ∑ _i : Fin n, 1
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [binAntipode_apply]
      cases x i <;> simp
    · simp
  omega

/-- The number of binary words in $I^n$ of Hamming weight `w` equals $\binom{n}{w}$. -/
theorem card_filter_binWeight_eq (n w : ℕ) :
    #{x : BinaryWord n | binWeight x = w} = n.choose w := by
  have hcard : #((univ : Finset (Fin n)).powersetCard w) = n.choose w := by simp
  rw [← hcard]
  refine card_bij (fun x _ ↦ univ.filter fun i : Fin n ↦ x i = true)
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun S hS ↦ ?_)
  · rw [mem_filter] at hx
    exact mem_powersetCard.mpr ⟨subset_univ _, hx.2⟩
  · funext i
    have hi := Finset.ext_iff.mp h i
    simp only [mem_filter, mem_univ, true_and] at hi
    exact Bool.eq_iff_iff.mpr hi
  · rw [mem_powersetCard] at hS
    have hfil : (univ.filter fun i : Fin n ↦ decide (i ∈ S) = true) = S := by
      ext i; simp
    refine ⟨fun i ↦ decide (i ∈ S), ?_, hfil⟩
    rw [mem_filter, binWeight_def, hfil]
    exact ⟨mem_univ _, hS.2⟩

/-- Coordinatewise inner product $\langle x, y \rangle = \sum_{i=1}^n x_i y_i$ on $I^n$. -/
def binInner {n : ℕ} (x y : BinaryWord n) : ℕ :=
  #{i : Fin n | x i = true ∧ y i = true}

/-- Definitional equation for `binInner`. -/
theorem binInner_def {n : ℕ} (x y : BinaryWord n) :
    binInner x y = #{i : Fin n | x i = true ∧ y i = true} := rfl

/-- Symmetry of the binary inner product. -/
theorem binInner_comm {n : ℕ} (x y : BinaryWord n) : binInner x y = binInner y x := by
  simp only [binInner_def, and_comm]

/-- Self inner product equals Hamming weight. -/
@[simp]
theorem binInner_self {n : ℕ} (x : BinaryWord n) : binInner x x = binWeight x := by
  simp [binInner_def, binWeight_def]

/-- Binary inner product is bounded above by the left argument's weight. -/
theorem binInner_le_binWeight_left {n : ℕ} (x y : BinaryWord n) :
    binInner x y ≤ binWeight x :=
  card_le_card fun _ hi ↦ by simp_all

/-- Binary inner product is bounded above by the right argument's weight. -/
theorem binInner_le_binWeight_right {n : ℕ} (x y : BinaryWord n) :
    binInner x y ≤ binWeight y :=
  card_le_card fun _ hi ↦ by simp_all

/-- Additive Hamming–inner-product identity $\mathrm{dist}(x,y) + 2\langle x,y \rangle =
|x| + |y|$. -/
theorem hammingDist_eq_binWeight_add_sub_two_mul_binInner {n : ℕ} (x y : BinaryWord n) :
    hammingDist x y + 2 * binInner x y = binWeight x + binWeight y := by
  rw [hammingDist, binInner_def, binWeight_def, binWeight_def,
    card_filter, card_filter, card_filter, card_filter, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> decide

/-- Subtraction form $\mathrm{dist}(x, y) = |x| + |y| - 2\langle x, y \rangle$. -/
theorem hammingDist_eq_sub_two_mul_binInner {n : ℕ} (x y : BinaryWord n) :
    hammingDist x y = binWeight x + binWeight y - 2 * binInner x y := by
  have h := hammingDist_eq_binWeight_add_sub_two_mul_binInner x y
  omega

/-- Antipode inner-product identity
$\langle \bar{x}, \bar{y} \rangle + |x| + |y| = n + \langle x, y \rangle$. -/
theorem binInner_binAntipode_add {n : ℕ} (x y : BinaryWord n) :
    binInner (binAntipode x) (binAntipode y) + binWeight x + binWeight y =
      n + binInner x y := by
  have hn : ∑ _i : Fin n, (1 : ℕ) = n := by simp
  rw [binInner_def, binInner_def, binWeight_def, binWeight_def]
  conv_rhs => arg 1; rw [← hn]
  rw [card_filter, card_filter, card_filter, card_filter,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp [hx, hy]

/-- Weight-sum bound $|x| + |y| \le n + \langle x, y \rangle$. -/
theorem binWeight_add_le_add_binInner {n : ℕ} (x y : BinaryWord n) :
    binWeight x + binWeight y ≤ n + binInner x y := by
  have h := binInner_binAntipode_add x y
  omega

/-- Subtraction form $\langle \bar{x}, \bar{y} \rangle = n + \langle x, y \rangle - |x| - |y|$. -/
theorem binInner_binAntipode {n : ℕ} (x y : BinaryWord n) :
    binInner (binAntipode x) (binAntipode y) =
      n + binInner x y - binWeight x - binWeight y := by
  have h := binInner_binAntipode_add x y
  omega

/-- The suffix $x'' \in I^{s-1}$ consisting of the last $s - 1$ coordinates of $x \in I^{d-s}$. -/
def suffixWord {d s : ℕ} (x : BinaryWord (d - s)) : BinaryWord (s - 1) :=
  fun r ↦
    if h : d - s - (s - 1) + r.val < d - s then x ⟨d - s - (s - 1) + r.val, h⟩ else false

/-- Unapplied definitional equation for `suffixWord`. -/
theorem suffixWord_def {d s : ℕ} (x : BinaryWord (d - s)) :
    suffixWord x = fun r ↦
      if h : d - s - (s - 1) + r.val < d - s then x ⟨d - s - (s - 1) + r.val, h⟩ else false := rfl

/-- Evaluation of `suffixWord` when $2s \le d + 1$. -/
theorem suffixWord_apply {d s : ℕ} (hds : 2 * s ≤ d + 1) (x : BinaryWord (d - s))
    (r : Fin (s - 1)) :
    suffixWord x r = x ⟨d - s - (s - 1) + r.val, by omega⟩ := by
  rw [suffixWord_def]
  dsimp only
  split_ifs
  · rfl
  · omega

/-- Suffix projection commutes with coordinatewise antipodes when $2s \le d + 1$. -/
theorem suffixWord_binAntipode {d s : ℕ} (hds : 2 * s ≤ d + 1) (x : BinaryWord (d - s)) :
    suffixWord (binAntipode x) = binAntipode (suffixWord x) := by
  funext r
  rw [suffixWord_apply hds, binAntipode_apply, binAntipode_apply, suffixWord_apply hds]

/-- Inner product of suffixes is bounded by the inner product of the full words. -/
theorem binInner_suffixWord_le {d s : ℕ} (hds : 2 * s ≤ d + 1)
    (x y : BinaryWord (d - s)) :
    binInner (suffixWord x) (suffixWord y) ≤ binInner x y := by
  rw [binInner_def, binInner_def]
  refine card_le_card_of_injOn
    (fun r : Fin (s - 1) ↦ (⟨d - s - (s - 1) + r.val, by omega⟩ : Fin (d - s)))
    (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_univ, true_and, suffixWord_apply hds] at hr ⊢
    exact hr
  · have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp at hv; omega)

/-! ### Pair Diameter, Code Diameter, and Indexed Partitions -/

/-- Diameter $\mathrm{diam}(A, B) = \max_{a \in A, b \in B} \mathrm{dist}(a, b)$ of a pair of
ternary codes. -/
def pairDiam {n : ℕ} (A B : Finset (TernaryWord n)) : ℕ :=
  (A ×ˢ B).sup fun p ↦ ternaryDist p.1 p.2

/-- Definitional equation for `pairDiam`. -/
theorem pairDiam_def {n : ℕ} (A B : Finset (TernaryWord n)) :
    pairDiam A B = (A ×ˢ B).sup fun p ↦ ternaryDist p.1 p.2 := rfl

/-- Upper-bound characterization of `pairDiam`. -/
@[simp]
theorem pairDiam_le_iff {n M : ℕ} {A B : Finset (TernaryWord n)} :
    pairDiam A B ≤ M ↔ ∀ a ∈ A, ∀ b ∈ B, ternaryDist a b ≤ M := by
  simp only [pairDiam_def, Finset.sup_le_iff, mem_product, Prod.forall, and_imp]
  exact ⟨fun h a ha b hb ↦ h a b ha hb, fun h a b ha hb ↦ h a ha b hb⟩

/-- Every pair $(a, b) \in A \times B$ has distance at most `pairDiam A B`. -/
theorem ternaryDist_le_pairDiam {n : ℕ} {A B : Finset (TernaryWord n)} {a b : TernaryWord n}
    (ha : a ∈ A) (hb : b ∈ B) : ternaryDist a b ≤ pairDiam A B :=
  pairDiam_le_iff.mp le_rfl a ha b hb

/-- Symmetry of `pairDiam`. -/
theorem pairDiam_comm {n : ℕ} (A B : Finset (TernaryWord n)) :
    pairDiam A B = pairDiam B A := by
  apply le_antisymm <;> rw [pairDiam_le_iff] <;> intro a ha b hb <;>
    rw [ternaryDist_comm] <;> exact ternaryDist_le_pairDiam hb ha

/-- Attainment of `pairDiam` on nonempty ternary codes. -/
theorem exists_eq_pairDiam_of_nonempty {n : ℕ} {A B : Finset (TernaryWord n)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, ternaryDist a b = pairDiam A B := by
  obtain ⟨⟨a, b⟩, hab, hsup⟩ := exists_mem_eq_sup (A ×ˢ B) (hA.product hB)
    (fun p ↦ ternaryDist p.1 p.2)
  rw [mem_product] at hab
  exact ⟨a, hab.1, b, hab.2, hsup.symm⟩

/-- Diameter $\mathrm{diam}(A) = \mathrm{diam}(A, A)$ of a ternary code. -/
def codeDiam {n : ℕ} (A : Finset (TernaryWord n)) : ℕ :=
  pairDiam A A

/-- Definitional equation for `codeDiam`. -/
theorem codeDiam_def {n : ℕ} (A : Finset (TernaryWord n)) : codeDiam A = pairDiam A A := rfl

/-- Upper-bound characterization of `codeDiam`. -/
@[simp]
theorem codeDiam_le_iff {n M : ℕ} {A : Finset (TernaryWord n)} :
    codeDiam A ≤ M ↔ ∀ a ∈ A, ∀ b ∈ A, ternaryDist a b ≤ M := by
  rw [codeDiam_def, pairDiam_le_iff]

/-- Pair diameter on binary codes with respect to Hamming distance. -/
def binPairDiam {n : ℕ} (A B : Finset (BinaryWord n)) : ℕ :=
  (A ×ˢ B).sup fun p ↦ hammingDist p.1 p.2

/-- Definitional equation for `binPairDiam`. -/
theorem binPairDiam_def {n : ℕ} (A B : Finset (BinaryWord n)) :
    binPairDiam A B = (A ×ˢ B).sup fun p ↦ hammingDist p.1 p.2 := rfl

/-- Upper-bound characterization of `binPairDiam`. -/
@[simp]
theorem binPairDiam_le_iff {n M : ℕ} {A B : Finset (BinaryWord n)} :
    binPairDiam A B ≤ M ↔ ∀ a ∈ A, ∀ b ∈ B, hammingDist a b ≤ M := by
  simp only [binPairDiam_def, Finset.sup_le_iff, mem_product, Prod.forall, and_imp]
  exact ⟨fun h a ha b hb ↦ h a b ha hb, fun h a b ha hb ↦ h a ha b hb⟩

/-- Every pair $(a, b) \in A \times B$ has Hamming distance at most `binPairDiam A B`. -/
theorem hammingDist_le_binPairDiam {n : ℕ} {A B : Finset (BinaryWord n)} {a b : BinaryWord n}
    (ha : a ∈ A) (hb : b ∈ B) : hammingDist a b ≤ binPairDiam A B :=
  binPairDiam_le_iff.mp le_rfl a ha b hb

/-- Binary pair diameter is bounded above by the ambient length `n`. -/
theorem binPairDiam_le {n : ℕ} (A B : Finset (BinaryWord n)) : binPairDiam A B ≤ n :=
  binPairDiam_le_iff.mpr fun a _ b _ ↦ (hammingDist_le_card_fintype (x := a) (y := b)).trans_eq
    (Fintype.card_fin n)

/-- Symmetry of `binPairDiam`. -/
theorem binPairDiam_comm {n : ℕ} (A B : Finset (BinaryWord n)) :
    binPairDiam A B = binPairDiam B A := by
  apply le_antisymm <;> rw [binPairDiam_le_iff] <;> intro a ha b hb <;>
    rw [hammingDist_comm] <;> exact hammingDist_le_binPairDiam hb ha

/-- Binary pair diameter is invariant under setwise antipodes. -/
@[simp]
theorem binPairDiam_setAntipode {n : ℕ} (A B : Finset (BinaryWord n)) :
    binPairDiam (setAntipode A) (setAntipode B) = binPairDiam A B := by
  apply le_antisymm <;> rw [binPairDiam_le_iff]
  · intro a ha b hb
    rw [mem_setAntipode] at ha hb
    simpa using hammingDist_le_binPairDiam ha hb
  · intro a ha b hb
    have ha' : binAntipode a ∈ setAntipode A := by simp [ha]
    have hb' : binAntipode b ∈ setAntipode B := by simp [hb]
    simpa using hammingDist_le_binPairDiam ha' hb'

/-- Embedding binary codes into ternary codes preserves pair diameter. -/
@[simp]
theorem pairDiam_image_binToTernary {n : ℕ} (A B : Finset (BinaryWord n)) :
    pairDiam (A.image binToTernary) (B.image binToTernary) = binPairDiam A B := by
  apply le_antisymm
  · rw [pairDiam_le_iff]
    intro u hu v hv
    rw [mem_image] at hu hv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    simpa using hammingDist_le_binPairDiam ha hb
  · rw [binPairDiam_le_iff]
    intro a ha b hb
    simpa using ternaryDist_le_pairDiam (mem_image_of_mem binToTernary ha)
      (mem_image_of_mem binToTernary hb)

/-- Attainment of `binPairDiam` on nonempty binary codes. -/
theorem exists_eq_binPairDiam_of_nonempty {n : ℕ} {A B : Finset (BinaryWord n)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, hammingDist a b = binPairDiam A B := by
  obtain ⟨⟨a, b⟩, hab, hsup⟩ := exists_mem_eq_sup (A ×ˢ B) (hA.product hB)
    (fun p ↦ hammingDist p.1 p.2)
  rw [mem_product] at hab
  exact ⟨a, hab.1, b, hab.2, hsup.symm⟩

/-- An indexed family $\{Z_u : u \in U\}$ defines a partition of $W$ (allowing empty parts) if
its union equals $W$ and distinct indices have disjoint parts. -/
def DefinesPartition {α ι : Type*} (U : Finset ι) (Z : ι → Finset α) (W : Finset α) : Prop :=
  (∀ u ∈ U, Z u ⊆ W) ∧ (∀ x ∈ W, ∃ u ∈ U, x ∈ Z u) ∧
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (Z u) (Z v)

/-- Definitional equation for `DefinesPartition`. -/
theorem definesPartition_def {α ι : Type*} (U : Finset ι) (Z : ι → Finset α) (W : Finset α) :
    DefinesPartition U Z W =
      ((∀ u ∈ U, Z u ⊆ W) ∧ (∀ x ∈ W, ∃ u ∈ U, x ∈ Z u) ∧
        ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (Z u) (Z v)) := rfl

/-- Unfolding equivalence for `DefinesPartition`. -/
@[simp]
theorem definesPartition_iff {α ι : Type*} {U : Finset ι} {Z : ι → Finset α} {W : Finset α} :
    DefinesPartition U Z W ↔
      (∀ u ∈ U, Z u ⊆ W) ∧ (∀ x ∈ W, ∃ u ∈ U, x ∈ Z u) ∧
        ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (Z u) (Z v) := Iff.rfl

/-- An indexed partition's `biUnion` equals the target set. -/
theorem DefinesPartition.biUnion_eq {α ι : Type*} [DecidableEq α] {U : Finset ι}
    {Z : ι → Finset α} {W : Finset α} (h : DefinesPartition U Z W) :
    U.biUnion Z = W := by
  ext x
  simp only [mem_biUnion]
  exact ⟨fun ⟨u, hu, hx⟩ ↦ h.1 u hu hx, h.2.1 x⟩

/-- Pairwise disjointness of parts in an indexed partition. -/
theorem DefinesPartition.pairwiseDisjoint {α ι : Type*} {U : Finset ι} {Z : ι → Finset α}
    {W : Finset α} (h : DefinesPartition U Z W) :
    (U : Set ι).PairwiseDisjoint Z :=
  fun u hu v hv huv ↦ h.2.2 u hu v hv huv

/-- Cardinality of a partitioned set equals the sum of part cardinalities. -/
theorem DefinesPartition.sum_card_eq {α ι : Type*} {U : Finset ι} {Z : ι → Finset α}
    {W : Finset α} (h : DefinesPartition U Z W) :
    ∑ u ∈ U, #(Z u) = #W := by
  classical
  rw [← card_biUnion h.pairwiseDisjoint, h.biUnion_eq]

/-! ### Extremal Words, Transition Index, Cylinders, Weight Slices, and Joker Code -/

/-- All-zero binary word $\alpha = (0, \ldots, 0) \in I^s$. -/
def alphaWord (s : ℕ) : BinaryWord s := fun _ ↦ false

/-- Unapplied definitional equation for `alphaWord`. -/
theorem alphaWord_def (s : ℕ) : alphaWord s = fun _ ↦ false := rfl

/-- Coordinatewise evaluation of `alphaWord`. -/
@[simp]
theorem alphaWord_apply (s : ℕ) (i : Fin s) : alphaWord s i = false := rfl

/-- All-one binary word $\omega = (1, \ldots, 1) \in I^s$. -/
def omegaWord (s : ℕ) : BinaryWord s := fun _ ↦ true

/-- Unapplied definitional equation for `omegaWord`. -/
theorem omegaWord_def (s : ℕ) : omegaWord s = fun _ ↦ true := rfl

/-- Coordinatewise evaluation of `omegaWord`. -/
@[simp]
theorem omegaWord_apply (s : ℕ) (i : Fin s) : omegaWord s i = true := rfl

/-- The all-zero word has Hamming weight `0`. -/
@[simp]
theorem binWeight_alphaWord (s : ℕ) : binWeight (alphaWord s) = 0 := by
  simp [binWeight_def]

/-- The all-one word has Hamming weight `s`. -/
@[simp]
theorem binWeight_omegaWord (s : ℕ) : binWeight (omegaWord s) = s := by
  simp [binWeight_def]

/-- The antipode of $\alpha$ is $\omega$. -/
@[simp]
theorem binAntipode_alphaWord (s : ℕ) : binAntipode (alphaWord s) = omegaWord s := by
  funext i; simp

/-- The antipode of $\omega$ is $\alpha$. -/
@[simp]
theorem binAntipode_omegaWord (s : ℕ) : binAntipode (omegaWord s) = alphaWord s := by
  funext i; simp

/-- For $s \ge 1$, the extremal words $\omega$ and $\alpha$ are distinct. -/
theorem omegaWord_ne_alphaWord {s : ℕ} (hs : 1 ≤ s) : omegaWord s ≠ alphaWord s := by
  intro h
  have h0 := congrFun h ⟨0, hs⟩
  simp at h0

/-- Weight characterization of non-extremal binary words
$\varepsilon \in I^s \setminus \{\alpha, \omega\}$. -/
theorem mem_sdiff_alpha_omega_iff {s : ℕ} (hs : 1 ≤ s) (ε : BinaryWord s) :
    ε ≠ alphaWord s ∧ ε ≠ omegaWord s ↔ 1 ≤ binWeight ε ∧ binWeight ε ≤ s - 1 := by
  have h0 : ε = alphaWord s ↔ binWeight ε = 0 := by
    simp only [binWeight_def, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left,
      Bool.not_eq_true]
    exact ⟨fun h i ↦ by rw [h]; simp, fun h ↦ funext h⟩
  have hs' : ε = omegaWord s ↔ binWeight ε = s := by
    have h0' : binAntipode ε = alphaWord s ↔ binWeight (binAntipode ε) = 0 := by
      simp only [binWeight_def, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left,
        Bool.not_eq_true]
      exact ⟨fun h i ↦ by rw [h]; simp, fun h ↦ funext h⟩
    rw [← binAntipode_inj, binAntipode_omegaWord, h0', binWeight_binAntipode]
    have hle := binWeight_le ε
    omega
  simp only [ne_eq, h0, hs']
  have hle := binWeight_le ε
  omega

/-- Last coordinate transition index $t(\varepsilon) \in \{1, \ldots, s - 1\}$ of a binary word
$\varepsilon \in I^s$ (totalized to $0$ on constant words). -/
def transitionIdx {s : ℕ} (ε : BinaryWord s) : ℕ :=
  (univ.filter fun r : Fin (s - 1) ↦
    ε ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩ ≠ ε ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩).sup
      fun r ↦ r.val + 1

/-- Definitional equation for `transitionIdx`. -/
theorem transitionIdx_def {s : ℕ} (ε : BinaryWord s) :
    transitionIdx ε =
      (univ.filter fun r : Fin (s - 1) ↦
        ε ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩ ≠ ε ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩).sup
          fun r ↦ r.val + 1 := rfl

/-- Transition index is invariant under coordinatewise antipode. -/
@[simp]
theorem transitionIdx_binAntipode {s : ℕ} (ε : BinaryWord s) :
    transitionIdx (binAntipode ε) = transitionIdx ε := by
  simp only [transitionIdx_def]
  congr 1
  ext r
  simp only [mem_filter, mem_univ, true_and, binAntipode_apply, ne_eq]
  by_cases h1 : ε ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩ = true <;>
    by_cases h2 : ε ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩ = true <;>
    simp [h1, h2]

/-- Transition index never exceeds $s - 1$. -/
theorem transitionIdx_le {s : ℕ} (ε : BinaryWord s) : transitionIdx ε ≤ s - 1 := by
  rw [transitionIdx_def, Finset.sup_le_iff]
  intro r _
  omega

/-- Any non-extremal word $\varepsilon \in I^s \setminus \{\alpha, \omega\}$ has length $s \ge 2$
and positive transition index $1 \le t(\varepsilon) \le s - 1$. -/
theorem transitionIdx_pos {s : ℕ} {ε : BinaryWord s} (hα : ε ≠ alphaWord s)
    (hω : ε ≠ omegaWord s) : 1 ≤ transitionIdx ε := by
  by_contra! hzero
  have hs1 : 1 ≤ s := by
    by_contra! hs0
    apply hα
    funext i
    exact Fin.elim0 (Fin.cast (by omega) i)
  have hconst : ∀ m : ℕ, (hm : m < s) → ε ⟨m, hm⟩ = ε ⟨0, hs1⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hstep : ε ⟨m, by omega⟩ = ε ⟨m + 1, hm⟩ := by
        by_contra hne
        have hmem : (⟨m, by omega⟩ : Fin (s - 1)) ∈ univ.filter fun r : Fin (s - 1) ↦
            ε ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩ ≠ ε ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩ := by
          simp [hne]
        have hle : m + 1 ≤ transitionIdx ε :=
          Finset.le_sup (f := fun r : Fin (s - 1) ↦ r.val + 1) hmem
        omega
      exact hstep.symm.trans (ih (by omega))
  cases h0 : ε ⟨0, hs1⟩
  · exact hα (funext fun i ↦ (hconst i.val i.isLt).trans h0)
  · exact hω (funext fun i ↦ (hconst i.val i.isLt).trans h0)

/-- Existence and uniqueness characterization of $i = t(\varepsilon)$ for non-extremal words:
$i \in \{1, \ldots, s - 1\}$ equals $t(\varepsilon)$ iff $\varepsilon_{i-1} \ne \varepsilon_i$ and
$\varepsilon_m = \varepsilon_{s-1}$ for all $m \ge i$ (in $0$-indexed coordinates). -/
theorem eq_transitionIdx_iff {s : ℕ} {ε : BinaryWord s} (hα : ε ≠ alphaWord s)
    (hω : ε ≠ omegaWord s) {i : ℕ} (hi1 : 1 ≤ i) (his : i ≤ s - 1) :
    i = transitionIdx ε ↔
      ε ⟨i - 1, by omega⟩ ≠ ε ⟨i, by omega⟩ ∧
        ∀ m : Fin s, i ≤ m.val → ε m = ε ⟨s - 1, by omega⟩ := by
  have hpos := transitionIdx_pos hα hω
  have htle := transitionIdx_le ε
  let F := univ.filter fun r : Fin (s - 1) ↦
    ε ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩ ≠ ε ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩
  constructor
  · rintro rfl
    have hFne : F.Nonempty := by
      by_contra! hemp
      have : transitionIdx ε = 0 := by simp [transitionIdx_def, F, hemp]
      omega
    obtain ⟨r₀, hr₀, hsup⟩ := exists_mem_eq_sup F hFne (fun r ↦ r.val + 1)
    have hr₀' : ε ⟨r₀.val, by omega⟩ ≠ ε ⟨r₀.val + 1, by omega⟩ := (mem_filter.mp hr₀).2
    have hval : r₀.val = transitionIdx ε - 1 := by change transitionIdx ε = _ at hsup; omega
    refine ⟨?_, ?_⟩
    · convert hr₀' using 2 <;> exact Fin.ext (by dsimp; omega)
    · have htail : ∀ k : ℕ, (hk : transitionIdx ε + k < s) →
          ε ⟨transitionIdx ε + k, hk⟩ = ε ⟨transitionIdx ε, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hstep : ε ⟨transitionIdx ε + k, by omega⟩ = ε ⟨transitionIdx ε + k + 1, hk⟩ := by
            by_contra hne
            have hmem : (⟨transitionIdx ε + k, by omega⟩ : Fin (s - 1)) ∈ F := by
              simp [F, hne]
            have hle : transitionIdx ε + k + 1 ≤ transitionIdx ε :=
              Finset.le_sup (f := fun r : Fin (s - 1) ↦ r.val + 1) hmem
            omega
          exact hstep.symm.trans (ih (by omega))
      intro m hm
      have hm1 := htail (m.val - transitionIdx ε) (by omega)
      have hs1 := htail (s - 1 - transitionIdx ε) (by omega)
      have eq1 : (⟨transitionIdx ε + (m.val - transitionIdx ε), by omega⟩ : Fin s) = m :=
        Fin.ext (by dsimp; omega)
      have eq2 : (⟨transitionIdx ε + (s - 1 - transitionIdx ε), by omega⟩ : Fin s) =
          ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [eq1] at hm1
      rw [eq2] at hs1
      exact hm1.trans hs1.symm
  · rintro ⟨hne, htail⟩
    apply le_antisymm
    · have hmem : (⟨i - 1, by omega⟩ : Fin (s - 1)) ∈ F := by
        simp only [F, mem_filter, mem_univ, true_and]
        convert hne using 2
        exact Fin.ext (by dsimp; omega)
      have hle := Finset.le_sup (f := fun r : Fin (s - 1) ↦ r.val + 1) hmem
      change _ ≤ transitionIdx ε at hle
      dsimp at hle
      omega
    · rw [transitionIdx_def, Finset.sup_le_iff]
      intro r hr
      have hr' : ε ⟨r.val, by omega⟩ ≠ ε ⟨r.val + 1, by omega⟩ := (mem_filter.mp hr).2
      by_contra! hlt
      exact hr' ((htail ⟨r.val, by omega⟩ (by dsimp; omega)).trans
        (htail ⟨r.val + 1, by omega⟩ (by dsimp; omega)).symm)

/-- Cylinder $A_\varepsilon = \{\varepsilon_1\} \times \cdots \times
\{\varepsilon_{t(\varepsilon)}\} \times I^{s - 1 - t(\varepsilon)} \subseteq I^{s-1}$. -/
def cylA {s : ℕ} (ε : BinaryWord s) : Finset (BinaryWord (s - 1)) :=
  univ.filter fun y ↦
    ∀ r : Fin (s - 1), r.val < transitionIdx ε → y r = ε ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩

/-- Definitional equation for `cylA`. -/
theorem cylA_def {s : ℕ} (ε : BinaryWord s) :
    cylA ε = univ.filter fun y ↦
      ∀ r : Fin (s - 1), r.val < transitionIdx ε → y r = ε ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩ := rfl

/-- Membership characterization for `cylA`. -/
@[simp]
theorem mem_cylA {s : ℕ} {ε : BinaryWord s} {y : BinaryWord (s - 1)} :
    y ∈ cylA ε ↔
      ∀ r : Fin (s - 1), r.val < transitionIdx ε → y r = ε ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩ := by
  simp [cylA_def]

/-- Setwise antipode of $A_\varepsilon$ equals $A_{\bar{\varepsilon}}$. -/
@[simp]
theorem setAntipode_cylA {s : ℕ} (ε : BinaryWord s) :
    setAntipode (cylA ε) = cylA (binAntipode ε) := by
  ext y
  simp

/-- Weight slice $X_k \subseteq I^{d-s}$ for $0 \le k \le s$. -/
def sliceX (d s k : ℕ) : Finset (BinaryWord (d - s)) :=
  if k = 0 then
    univ.filter fun x ↦ binWeight x ≤ d / 2 - s
  else if k < s then
    univ.filter fun x ↦ binWeight x = d / 2 - s + k
  else
    univ.filter fun x ↦ d / 2 ≤ binWeight x

/-- Definitional equation for `sliceX`. -/
theorem sliceX_def (d s k : ℕ) :
    sliceX d s k =
      if k = 0 then univ.filter fun x ↦ binWeight x ≤ d / 2 - s
      else if k < s then univ.filter fun x ↦ binWeight x = d / 2 - s + k
      else univ.filter fun x ↦ d / 2 ≤ binWeight x := rfl

/-- Evaluation of `sliceX` at $k = 0$. -/
theorem sliceX_zero (d s : ℕ) :
    sliceX d s 0 = univ.filter fun x ↦ binWeight x ≤ d / 2 - s := by
  simp [sliceX_def]

/-- Evaluation of `sliceX` at intermediate indices $0 < k < s$. -/
theorem sliceX_of_pos_of_lt (d s : ℕ) {k : ℕ} (hk0 : 0 < k) (hks : k < s) :
    sliceX d s k = univ.filter fun x ↦ binWeight x = d / 2 - s + k := by
  simp [sliceX_def, hk0.ne', hks]

/-- Evaluation of `sliceX` at $k = s$ for $s \ge 1$. -/
theorem sliceX_self (d : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    sliceX d s s = univ.filter fun x ↦ d / 2 ≤ binWeight x := by
  have hne : s ≠ 0 := by omega
  simp [sliceX_def, hne]

/-- Membership in $X_0$. -/
@[simp]
theorem mem_sliceX_zero {d s : ℕ} {x : BinaryWord (d - s)} :
    x ∈ sliceX d s 0 ↔ binWeight x ≤ d / 2 - s := by
  simp [sliceX_zero]

/-- Membership in $X_k$ for $0 < k < s$. -/
theorem mem_sliceX_mid {d s k : ℕ} (hk0 : 0 < k) (hks : k < s) {x : BinaryWord (d - s)} :
    x ∈ sliceX d s k ↔ binWeight x = d / 2 - s + k := by
  simp [sliceX_of_pos_of_lt d s hk0 hks]

/-- Membership in $X_s$ for $s \ge 1$. -/
theorem mem_sliceX_self {d s : ℕ} (hs : 1 ≤ s) {x : BinaryWord (d - s)} :
    x ∈ sliceX d s s ↔ d / 2 ≤ binWeight x := by
  simp [sliceX_self d hs]

/-- Binary block $B_\varepsilon \subseteq I^{d-s}$ associated to $\varepsilon \in I^s$. -/
def blockB (d s : ℕ) (ε : BinaryWord s) : Finset (BinaryWord (d - s)) :=
  if ε = alphaWord s then
    sliceX d s 0
  else if ε = omegaWord s then
    sliceX d s s
  else
    (sliceX d s (binWeight ε)).filter fun x ↦ suffixWord x ∈ cylA ε

/-- Definitional equation for `blockB`. -/
theorem blockB_def (d s : ℕ) (ε : BinaryWord s) :
    blockB d s ε =
      if ε = alphaWord s then sliceX d s 0
      else if ε = omegaWord s then sliceX d s s
      else (sliceX d s (binWeight ε)).filter fun x ↦ suffixWord x ∈ cylA ε := rfl

/-- Evaluation of $B_\alpha = X_0$. -/
@[simp]
theorem blockB_alpha (d s : ℕ) : blockB d s (alphaWord s) = sliceX d s 0 := by
  simp [blockB_def]

/-- Evaluation of $B_\omega = X_s$ for $s \ge 1$. -/
theorem blockB_omega (d : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    blockB d s (omegaWord s) = sliceX d s s := by
  have hne := omegaWord_ne_alphaWord hs
  simp [blockB_def, hne]

/-- Evaluation of $B_\varepsilon$ for non-extremal
$\varepsilon \in I^s \setminus \{\alpha, \omega\}$. -/
theorem blockB_of_ne (d : ℕ) {s : ℕ} {ε : BinaryWord s} (hα : ε ≠ alphaWord s)
    (hω : ε ≠ omegaWord s) :
    blockB d s ε = (sliceX d s (binWeight ε)).filter fun x ↦ suffixWord x ∈ cylA ε := by
  simp [blockB_def, hα, hω]

/-- Membership in $B_\varepsilon$ for non-extremal $\varepsilon$. -/
theorem mem_blockB_of_ne {d s : ℕ} {ε : BinaryWord s} (hα : ε ≠ alphaWord s)
    (hω : ε ≠ omegaWord s) {x : BinaryWord (d - s)} :
    x ∈ blockB d s ε ↔ x ∈ sliceX d s (binWeight ε) ∧ suffixWord x ∈ cylA ε := by
  simp [blockB_of_ne d hα hω]

/-- Every block $B_\varepsilon$ lies inside its corresponding weight slice $X_{|\varepsilon|}$. -/
theorem blockB_subset_sliceX (d s : ℕ) (ε : BinaryWord s) :
    blockB d s ε ⊆ sliceX d s (binWeight ε) := by
  rw [blockB_def]
  split_ifs with hα hω
  · subst hα; simp
  · subst hω; simp
  · exact filter_subset _ _

/-- Joker fiber $\ast^\varepsilon = \ast^{\varepsilon_1} \times \cdots \times \ast^{\varepsilon_s}
\subseteq S^s$. -/
def starPower {s : ℕ} (ε : BinaryWord s) : Finset (TernaryWord s) :=
  univ.filter fun w ↦ ∀ r : Fin s, if ε r then w r ≠ .joker else w r = .joker

/-- Definitional equation for `starPower`. -/
theorem starPower_def {s : ℕ} (ε : BinaryWord s) :
    starPower ε = univ.filter fun w ↦
      ∀ r : Fin s, if ε r then w r ≠ .joker else w r = .joker := rfl

/-- Membership characterization for `starPower`. -/
@[simp]
theorem mem_starPower {s : ℕ} {ε : BinaryWord s} {w : TernaryWord s} :
    w ∈ starPower ε ↔ ∀ r : Fin s, if ε r then w r ≠ .joker else w r = .joker := by
  simp [starPower_def]

/-- Every joker fiber $\ast^\varepsilon$ is nonempty. -/
theorem starPower_nonempty {s : ℕ} (ε : BinaryWord s) : (starPower ε).Nonempty :=
  ⟨fun r ↦ if ε r then .zero else .joker, by
    rw [mem_starPower]
    intro r
    cases ε r <;> simp⟩

/-- Cardinality of the joker fiber: $|\ast^\varepsilon| = 2^{|\varepsilon|}$. -/
@[simp]
theorem card_starPower {s : ℕ} (ε : BinaryWord s) : #(starPower ε) = 2 ^ binWeight ε := by
  let S := univ.filter fun r : Fin s ↦ ε r = true
  have hcard : #(univ : Finset (S → Bool)) = 2 ^ binWeight ε := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rfl
  rw [← hcard]
  symm
  refine card_bij
    (fun (g : S → Bool) _ ↦ (fun (r : Fin s) ↦
      if hr : r ∈ S then TernarySymbol.ofBool (g ⟨r, hr⟩) else .joker : TernaryWord s))
    (fun g _ ↦ ?_) (fun g₁ _ g₂ _ h ↦ ?_) (fun w hw ↦ ?_)
  · rw [mem_starPower]
    intro r
    by_cases hr : ε r = true
    · have hrs : r ∈ S := by simp [S, hr]
      cases hg : g ⟨r, hrs⟩ <;> simp [hr, hrs, hg]
    · have hrs : r ∉ S := by simp [S, hr]
      simp [hr, hrs]
  · funext ⟨r, hr⟩
    have hr' := congrFun h r
    simp only [hr, ↓reduceDIte] at hr'
    cases hg₁ : g₁ ⟨r, hr⟩ <;> cases hg₂ : g₂ ⟨r, hr⟩ <;> simp_all
  · rw [mem_starPower] at hw
    refine ⟨fun x ↦ decide (w x.1 = .one), mem_univ _, funext fun r ↦ ?_⟩
    have hwr := hw r
    by_cases hr : r ∈ S
    · have hε : ε r = true := (mem_filter.mp hr).2
      simp only [hε, ↓reduceIte] at hwr
      split_ifs
      cases hw' : w r
      · simp [hw']
      · simp [hw']
      · exact absurd hw' hwr
    · have hε : ε r = false := by simp only [S, mem_filter, mem_univ, true_and] at hr; grind
      simp only [hε, Bool.false_eq_true, ↓reduceIte] at hwr
      split_ifs
      exact hwr.symm

/-- Pair diameter of joker fibers: $\mathrm{diam}(\ast^\varepsilon, \ast^\gamma) =
\langle \varepsilon, \gamma \rangle$. -/
@[simp]
theorem pairDiam_starPower {s : ℕ} (ε γ : BinaryWord s) :
    pairDiam (starPower ε) (starPower γ) = binInner ε γ := by
  apply le_antisymm
  · rw [pairDiam_le_iff]
    intro w₁ hw₁ w₂ hw₂
    rw [mem_starPower] at hw₁ hw₂
    rw [ternaryDist_eq_card_filter, binInner_def]
    refine card_le_card fun r hr ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    have h₁ := hw₁ r
    have h₂ := hw₂ r
    cases hε : ε r <;> cases hγ : γ r <;> simp_all
  · let w₁ : TernaryWord s := fun r ↦ if ε r then .zero else .joker
    let w₂ : TernaryWord s := fun r ↦ if γ r then .one else .joker
    have hw₁ : w₁ ∈ starPower ε := by
      rw [mem_starPower]; intro r; cases hε : ε r <;> simp [w₁, hε]
    have hw₂ : w₂ ∈ starPower γ := by
      rw [mem_starPower]; intro r; cases hγ : γ r <;> simp [w₂, hγ]
    have hdist : ternaryDist w₁ w₂ = binInner ε γ := by
      rw [ternaryDist_eq_card_filter, binInner_def]
      congr 1; ext r; cases hε : ε r <;> cases hγ : γ r <;> simp [w₁, w₂, hε, hγ]
    exact hdist ▸ ternaryDist_le_pairDiam hw₁ hw₂

/-- Distinct words in the same joker fiber $\ast^\varepsilon$ have passing distance at least $1$. -/
theorem one_le_ternaryDist_of_mem_starPower {s : ℕ} {ε : BinaryWord s} {w₁ w₂ : TernaryWord s}
    (h₁ : w₁ ∈ starPower ε) (h₂ : w₂ ∈ starPower ε) (hne : w₁ ≠ w₂) :
    1 ≤ ternaryDist w₁ w₂ := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  rw [mem_starPower] at h₁ h₂
  have h₁r := h₁ r
  have h₂r := h₂ r
  rw [ternaryDist_eq_card_filter, Finset.one_le_card]
  refine ⟨r, mem_filter.mpr ⟨mem_univ r, hr, ?_⟩⟩
  cases hε : ε r <;> simp_all

/-- Concatenation $(x, w) \mapsto xw \in S^d$ of a binary prefix $x \in I^{d-s}$ and a ternary
suffix $w \in S^s$. -/
def appendCodeWord {d s : ℕ} (x : BinaryWord (d - s)) (w : TernaryWord s) : TernaryWord d :=
  fun i ↦
    if h : i.val < d - s then
      TernarySymbol.ofBool (x ⟨i.val, h⟩)
    else if h2 : i.val - (d - s) < s then
      w ⟨i.val - (d - s), h2⟩
    else
      .joker

/-- Unapplied definitional equation for `appendCodeWord`. -/
theorem appendCodeWord_def {d s : ℕ} (x : BinaryWord (d - s)) (w : TernaryWord s) :
    appendCodeWord x w = fun i ↦
      if h : i.val < d - s then TernarySymbol.ofBool (x ⟨i.val, h⟩)
      else if h2 : i.val - (d - s) < s then w ⟨i.val - (d - s), h2⟩
      else .joker := rfl

private theorem appendCodeWord_eq_append_cast {d s : ℕ} (hsd : s ≤ d) (x : BinaryWord (d - s))
    (w : TernaryWord s) :
    appendCodeWord x w =
      Fin.append (binToTernary x) w ∘ Fin.cast (Nat.sub_add_cancel hsd).symm := by
  funext i
  simp only [Function.comp_apply, appendCodeWord_def]
  by_cases h : i.val < d - s
  · have hi : Fin.cast (Nat.sub_add_cancel hsd).symm i = Fin.castAdd s ⟨i.val, h⟩ := Fin.ext rfl
    rw [hi, Fin.append_left, binToTernary_apply]
    split_ifs
    rfl
  · have hi : Fin.cast (Nat.sub_add_cancel hsd).symm i =
        Fin.natAdd (d - s) ⟨i.val - (d - s), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi, Fin.append_right]
    split_ifs
    · rfl
    · omega

/-- When $s \le d$, concatenating a binary prefix and ternary suffix is jointly injective. -/
theorem appendCodeWord_injective {d s : ℕ} (hsd : s ≤ d) :
    Function.Injective2 (appendCodeWord (d := d) (s := s)) := by
  intro x₁ x₂ w₁ w₂ h
  refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · have hi := congrFun h ⟨r.val, by omega⟩
    have hlt : (⟨r.val, by omega⟩ : Fin d).val < d - s := r.isLt
    simp only [appendCodeWord_def, hlt, ↓reduceDIte] at hi
    cases hx₁ : x₁ r <;> cases hx₂ : x₂ r <;> simp_all
  · have hi := congrFun h ⟨(d - s) + r.val, by omega⟩
    have hlt : ¬((⟨(d - s) + r.val, by omega⟩ : Fin d).val < d - s) := by dsimp; omega
    have hsub : (⟨(d - s) + r.val, by omega⟩ : Fin d).val - (d - s) < s := by dsimp; omega
    simp only [appendCodeWord_def, hlt, hsub, ↓reduceDIte] at hi
    convert hi using 2 <;> exact Fin.ext (by dsimp; omega)

/-- Additivity of passing distance under `appendCodeWord` for $s \le d$. -/
theorem ternaryDist_appendCodeWord {d s : ℕ} (hsd : s ≤ d) (x y : BinaryWord (d - s))
    (w₁ w₂ : TernaryWord s) :
    ternaryDist (appendCodeWord x w₁) (appendCodeWord y w₂) =
      hammingDist x y + ternaryDist w₁ w₂ := by
  rw [appendCodeWord_eq_append_cast hsd, appendCodeWord_eq_append_cast hsd,
    ternaryDist_cast (Nat.sub_add_cancel hsd), ternaryDist_append, ternaryDist_binToTernary]

/-- Ternary product block $C_\varepsilon = B_\varepsilon \times \ast^\varepsilon \subseteq S^d$. -/
def blockC (d s : ℕ) (ε : BinaryWord s) : Finset (TernaryWord d) :=
  (blockB d s ε ×ˢ starPower ε).image fun p ↦ appendCodeWord p.1 p.2

/-- Definitional equation for `blockC`. -/
theorem blockC_def (d s : ℕ) (ε : BinaryWord s) :
    blockC d s ε = (blockB d s ε ×ˢ starPower ε).image fun p ↦ appendCodeWord p.1 p.2 := rfl

/-- Membership characterization for $C_\varepsilon$. -/
@[simp]
theorem mem_blockC {d s : ℕ} {ε : BinaryWord s} {u : TernaryWord d} :
    u ∈ blockC d s ε ↔ ∃ x ∈ blockB d s ε, ∃ w ∈ starPower ε, appendCodeWord x w = u := by
  simp only [blockC_def, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨x, w, ⟨hx, hw⟩, h⟩ ↦ ⟨x, hx, w, hw, h⟩,
    fun ⟨x, hx, w, hw, h⟩ ↦ ⟨x, w, ⟨hx, hw⟩, h⟩⟩

/-- Cardinality of $C_\varepsilon$: $|C_\varepsilon| = |B_\varepsilon| \cdot 2^{|\varepsilon|}$. -/
theorem card_blockC {d s : ℕ} (hsd : s ≤ d) (ε : BinaryWord s) :
    #(blockC d s ε) = #(blockB d s ε) * 2 ^ binWeight ε := by
  rw [blockC_def, card_image_of_injOn, card_product, card_starPower]
  rintro ⟨x₁, w₁⟩ _ ⟨x₂, w₂⟩ _ h
  obtain ⟨rfl, rfl⟩ := appendCodeWord_injective hsd h
  rfl

/-- The union code $\mathcal{C} = \bigcup_{\varepsilon \in I^s} C_\varepsilon \subseteq S^d$. -/
def jokerCode (d s : ℕ) : Finset (TernaryWord d) :=
  univ.biUnion (blockC d s)

/-- Definitional equation for `jokerCode`. -/
theorem jokerCode_def (d s : ℕ) : jokerCode d s = univ.biUnion (blockC d s) := rfl

/-- Membership characterization for `jokerCode`. -/
@[simp]
theorem mem_jokerCode {d s : ℕ} {u : TernaryWord d} :
    u ∈ jokerCode d s ↔ ∃ ε : BinaryWord s, u ∈ blockC d s ε := by
  simp [jokerCode_def]

/-- Unconditional upper bound $\mathrm{diam}(C_\varepsilon, C_\gamma) \le
\mathrm{diam}(B_\varepsilon, B_\gamma) + \langle \varepsilon, \gamma \rangle$ for $s \le d$. -/
theorem pairDiam_blockC_le {d s : ℕ} (hsd : s ≤ d) (ε γ : BinaryWord s) :
    pairDiam (blockC d s ε) (blockC d s γ) ≤
      binPairDiam (blockB d s ε) (blockB d s γ) + binInner ε γ := by
  rw [pairDiam_le_iff]
  intro u hu v hv
  rw [mem_blockC] at hu hv
  rcases hu with ⟨x, hx, w₁, hw₁, rfl⟩
  rcases hv with ⟨y, hy, w₂, hw₂, rfl⟩
  rw [ternaryDist_appendCodeWord hsd]
  exact Nat.add_le_add (hammingDist_le_binPairDiam hx hy)
    ((ternaryDist_le_pairDiam hw₁ hw₂).trans_eq (pairDiam_starPower ε γ))

/-- Exact pair diameter identity $\mathrm{diam}(C_\varepsilon, C_\gamma) =
\mathrm{diam}(B_\varepsilon, B_\gamma) + \langle \varepsilon, \gamma \rangle$ when $B_\varepsilon$
and $B_\gamma$ are nonempty. -/
theorem pairDiam_blockC {d s : ℕ} (hsd : s ≤ d) {ε γ : BinaryWord s}
    (h₁ : (blockB d s ε).Nonempty) (h₂ : (blockB d s γ).Nonempty) :
    pairDiam (blockC d s ε) (blockC d s γ) =
      binPairDiam (blockB d s ε) (blockB d s γ) + binInner ε γ := by
  apply le_antisymm (pairDiam_blockC_le hsd ε γ)
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_eq_binPairDiam_of_nonempty h₁ h₂
  obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ :=
    exists_eq_pairDiam_of_nonempty (starPower_nonempty ε) (starPower_nonempty γ)
  have hmem₁ : appendCodeWord x w₁ ∈ blockC d s ε := mem_blockC.mpr ⟨x, hx, w₁, hw₁, rfl⟩
  have hmem₂ : appendCodeWord y w₂ ∈ blockC d s γ := mem_blockC.mpr ⟨y, hy, w₂, hw₂, rfl⟩
  calc
    binPairDiam (blockB d s ε) (blockB d s γ) + binInner ε γ
      = hammingDist x y + ternaryDist w₁ w₂ := by rw [hxy, hw, pairDiam_starPower]
    _ = ternaryDist (appendCodeWord x w₁) (appendCodeWord y w₂) :=
      (ternaryDist_appendCodeWord hsd x y w₁ w₂).symm
    _ ≤ pairDiam (blockC d s ε) (blockC d s γ) := ternaryDist_le_pairDiam hmem₁ hmem₂

end Papers.arxiv_2508_20648
