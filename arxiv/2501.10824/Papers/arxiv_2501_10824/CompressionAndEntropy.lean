module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zsolt Pocze, "The Information Content and Entropy of Finite Patterns from a Combinatorial
Perspective", arXiv:2501.10824 (v1), https://arxiv.org/abs/2501.10824. Original paper
copyright (c) 2025 Zsolt Pocze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_10824.MarkovInformation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Compression-Based Information, Multi-Method Aggregation, and Combinatorial Pattern Entropy

Compression-based pattern information $I_C(A)$, finite-alphabet pigeonhole analysis of lossless
compression, Markov approximations to compressed extrema, multi-method information aggregation
$I_m(A)$, Appendix IV's `GZipInfo` normalization, and combinatorial pattern entropy
$H_C(A) = I(A) / (|A| + 1)$, corresponding to Section 5.3, Section 6, and Appendix IV of
Zsolt Pocze, *"The Information Content and Entropy of Finite Patterns from a Combinatorial
Perspective"* (`arXiv:2501.10824v1`).

## Main declarations

- **Finite pattern enumerations $X^n$ and $X^{\le n}$**:
  `patternsOfLength`, `mem_patternsOfLength`, `card_patternsOfLength`,
  `patternsOfLength_nonempty`, `patternsLeLength`, `mem_patternsLeLength`,
  `card_patternsLeLength`, `randomInfo_eq_logb_card_patternsLeLength`,
  `maxInfo_eq_logb_card_patternsLeLength`.
- **Pattern compression, pigeonhole analysis, and lossless compressors**:
  `IsPatternCompression`, `length_eq_of_injective_of_length_le`, `not_isPatternCompression`,
  `IsLosslessCompression`, `IsPatternCompression.isLosslessCompression`, `swapCompressor`,
  `swapCompressor_involutive`, `swapCompressor_injective`,
  `isLosslessCompression_swapCompressor`, `exampleBoolCompressor`,
  `isLosslessCompression_exampleBoolCompressor`.
- **Compression upper bounds on information**:
  `constInfo_comp_le_of_length_le`, `minInfo_comp_le_of_length_le`,
  `randomInfo_comp_le_of_length_le`, `maxInfo_comp_le_of_length_le`,
  `prefixPatternComplexity_le_compressed_add`,
  `decisionInfo_univPatternInterpreter_le_compressed_add`,
  `prefixPatternComplexity_le_compressed_length_add_two_log`,
  `prefixPatternComplexity_le_compressed_add_of_fin`.
- **Normalized compression information & Markov approximations**:
  `minCompressionInfo`, `maxCompressionInfo`, `minCompressionInfo_le_maxInfo_comp`,
  `maxInfo_comp_le_maxCompressionInfo`, `minCompressionInfo_le_maxCompressionInfo`,
  `compressionInfo`, `compressionInfo_eq_minInfo_of_eq_minCompressionInfo`,
  `compressionInfo_eq_maxInfo_add_minInfo_of_eq_maxCompressionInfo`,
  `minInfo_le_compressionInfo`, `compressionInfo_le_maxInfo_add_minInfo`,
  `markovMinCompressionApprox`, `markovMaxCompressionApprox`,
  `markovMinCompressionApprox_le_maxInfo_comp`, `markovMaxCompressionApprox_le_maxInfo_comp`,
  `gzipNormalizedInfo`, `minInfo_le_gzipNormalizedInfo`, `gzipNormalizedInfo_le_maxInfo`,
  `compressionInfo_sub_gzipNormalizedInfo_at_max`, `exists_compressionInfo_gt_maxInfo`.
- **Multi-method information aggregation**:
  `multiMethodInfo`, `multiMethodInfo_le`, `le_multiMethodInfo_iff`,
  `multiMethodInfo_le_iff`, `exists_multiMethodInfo_eq`, `minInfo_le_multiMethodInfo`,
  `multiMethodInfo_le_maxInfo`, `multiMethodInfo_mono`.
- **Combinatorial pattern entropy**:
  `combinatorialEntropy`, `constEntropy`, `randomEntropy`, `markovEntropy`,
  `constEntropy_le_markovEntropy`, `markovEntropy_le_randomEntropy`,
  `constEntropy_nil`, `constEntropy_singleton`, `constEntropy_pair`, `constEntropy_triple`,
  `constEntropy_singleton_lt_pair`, `constEntropy_strictAnti_ge_two`,
  `constEntropy_anti_ge_two`, `constEntropy_le_constEntropy_pair`,
  `tendsto_constEntropy_zero`, `tendsto_markovEntropy_pmfEntropyBase`,
  `tendsto_randomEntropy_logb_card`.

## Source correspondence

- **Section 5.3 (Def. 5, Thm. 4, Def. 6, Markov approximations, Def. 7, Eq. 8)**:
  `IsPatternCompression`, `length_eq_of_injective_of_length_le`, `not_isPatternCompression`,
  `IsLosslessCompression`, `swapCompressor`, `constInfo_comp_le_of_length_le`,
  `maxInfo_comp_le_of_length_le`, `prefixPatternComplexity_le_compressed_add`,
  `decisionInfo_univPatternInterpreter_le_compressed_add`, `minCompressionInfo`,
  `maxCompressionInfo`, `compressionInfo`, `exists_compressionInfo_gt_maxInfo`,
  `markovMinCompressionApprox`, `markovMaxCompressionApprox`, `multiMethodInfo`,
  `multiMethodInfo_le_maxInfo`, `multiMethodInfo_mono`.
- **Section 6 (Table 3, Def. 8, Eq. 9, Fig. 2)**:
  `combinatorialEntropy`, `constEntropy`, `randomEntropy`, `markovEntropy`,
  `constEntropy_nil`, `constEntropy_singleton`, `constEntropy_pair`, `constEntropy_triple`,
  `constEntropy_singleton_lt_pair`, `constEntropy_strictAnti_ge_two`,
  `constEntropy_anti_ge_two`, `constEntropy_le_constEntropy_pair`,
  `tendsto_constEntropy_zero`, `tendsto_markovEntropy_pmfEntropyBase`,
  `tendsto_randomEntropy_logb_card`.
- **Appendix IV (`GZipInfo`)**:
  `gzipNormalizedInfo`, `gzipNormalizedInfo_eq_minInfo`, `gzipNormalizedInfo_eq_maxInfo`,
  `minInfo_le_gzipNormalizedInfo`, `gzipNormalizedInfo_le_maxInfo`,
  `compressionInfo_sub_gzipNormalizedInfo_at_max`.

## Formalization notes

- **Section 5.3 Definition 5 (`IsPatternCompression`) on finite alphabets**:
  In `arXiv:2501.10824v1` Section 5.3, Definition 5 defines a compression $C : X^* \to X^*$ by
  requiring simultaneously: (1) $C$ is injective, (2) $|C(A)| \le |A|$ for every $A \in X^*$, and
  (3) $|C(A)| < |A|$ for at least one $A \in X^*$. For any finite alphabet $X$ (`[Fintype α]`),
  conditions (1) and (2) force $C$ to map the finite set $X^{\le n}$ (`patternsLeLength α n`)
  bijectively onto itself for every $n \in \mathbb{N}$, which implies $|C(A)| = |A|$ for all
  $A \in X^*$ (`length_eq_of_injective_of_length_le`) and contradicts condition (3)
  (`not_isPatternCompression`). Dropping the global non-expansion requirement (2) yields standard
  lossless compression (`IsLosslessCompression`), inhabited by `swapCompressor` and
  `exampleBoolCompressor`.
- **Section 5.3 Definition 6 (`compressionInfo`) vs. Appendix IV (`GZipInfo`)**:
  In `arXiv:2501.10824v1` Section 5.3, Definition 6 writes the affine rescaling as
  $I_C(A) = \frac{I_{\max}(C(A)) - I_{\min}^C(A)}{I_{\max}^C(A) - I_{\min}^C(A)} \cdot I_{\max}(A)
  + I_{\min}(A)$, which maps the upper endpoint $I_{\max}(C(A)) = I_{\max}^C(A)$ to
  $I_{\max}(A) + I_{\min}(A)$ (`compressionInfo_eq_maxInfo_add_minInfo_of_eq_maxCompressionInfo`),
  whereas Appendix IV's `GZipInfo` uses `newMin + ((gzipInfo - minGzipInfo) /
  (maxGzipInfo - minGzipInfo)) * (max - min)` (`gzipNormalizedInfo`), which maps the upper
  endpoint to $I_{\max}(A)$ (`gzipNormalizedInfo_eq_maxInfo`). The two formulas differ at the
  upper endpoint by $I_{\min}(A) > 0$ for $|A| > 1$
  (`compressionInfo_sub_gzipNormalizedInfo_at_max`), witnessed concretely by
  `exists_compressionInfo_gt_maxInfo`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Filter Topology

namespace Papers.arxiv_2501_10824

open Computability InformationTheory

section FinitePatternEnumerations

/-- The finite set $X^n$ of all patterns of fixed length `n` over a finite alphabet `α`. -/
def patternsOfLength (α : Type*) [Fintype α] (n : ℕ) : Finset (List α) :=
  (Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset α)).map
    ⟨List.ofFn, List.ofFn_injective⟩

lemma patternsOfLength_def (α : Type*) [Fintype α] (n : ℕ) :
    patternsOfLength α n =
      (Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset α)).map
        ⟨List.ofFn, List.ofFn_injective⟩ := rfl

/-- A pattern `A : List α` belongs to `patternsOfLength α n` if and only if `A.length = n`. -/
@[simp, grind =] theorem mem_patternsOfLength {α : Type*} [Fintype α] {n : ℕ} {A : List α} :
    A ∈ patternsOfLength α n ↔ A.length = n := by
  rw [patternsOfLength_def, Finset.mem_map]
  refine ⟨?_, fun hlen ↦ ?_⟩
  · rintro ⟨f, _, rfl⟩
    exact List.length_ofFn
  · refine ⟨fun i : Fin n ↦ A[i.val]'(hlen ▸ i.isLt),
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, ?_⟩
    exact List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ by simp

/-- The number of patterns of length `n` over a finite alphabet `α` is `|α| ^ n`. -/
@[simp, grind =] theorem card_patternsOfLength (α : Type*) [Fintype α] (n : ℕ) :
    (patternsOfLength α n).card = (Fintype.card α) ^ n := by
  rw [patternsOfLength_def, Finset.card_map, Fintype.card_piFinset_const, Finset.card_univ]

/-- Over a nonempty finite alphabet `α`, `patternsOfLength α n` is nonempty for every `n : ℕ`. -/
theorem patternsOfLength_nonempty (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) :
    (patternsOfLength α n).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨List.replicate n a, mem_patternsOfLength.mpr List.length_replicate⟩

/-- The finite set $X^{\le n} = \bigcup_{i=0}^n X^i$ of all patterns of length at most `n` over a
finite alphabet `α`. -/
def patternsLeLength (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) : Finset (List α) :=
  (Finset.range (n + 1)).biUnion (patternsOfLength α)

lemma patternsLeLength_def (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    patternsLeLength α n = (Finset.range (n + 1)).biUnion (patternsOfLength α) := rfl

/-- A pattern `A : List α` belongs to `patternsLeLength α n` if and only if `A.length ≤ n`. -/
@[simp, grind =] theorem mem_patternsLeLength {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {A : List α} : A ∈ patternsLeLength α n ↔ A.length ≤ n := by
  rw [patternsLeLength_def, Finset.mem_biUnion]
  simp only [Finset.mem_range, Nat.lt_succ_iff, mem_patternsOfLength]
  exact ⟨fun ⟨k, hk, hlen⟩ ↦ hlen.le.trans hk, fun hle ↦ ⟨A.length, hle, rfl⟩⟩

/-- The number of patterns of length at most `n` over `α` is $\sum_{i=0}^n |\alpha|^i$. -/
theorem card_patternsLeLength (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    (patternsLeLength α n).card = ∑ i ∈ Finset.range (n + 1), (Fintype.card α) ^ i := by
  rw [patternsLeLength_def, Finset.card_biUnion]
  · simp_rw [card_patternsOfLength]
  · intro i _ j _ hij
    change Disjoint (patternsOfLength α i) (patternsOfLength α j)
    rw [Finset.disjoint_left]
    intro A hi hj
    rw [mem_patternsOfLength] at hi hj
    exact hij (hi.symm.trans hj)

/-- Combinatorial counting interpretation of `randomInfo α A`: `randomInfo α A` equals the base-2
logarithm of the number of patterns of length at most `A.length`. -/
theorem randomInfo_eq_logb_card_patternsLeLength (α : Type*) [Fintype α] [DecidableEq α]
    (A : List α) :
    randomInfo α A = Real.logb 2 ((patternsLeLength α A.length).card : ℝ) := by
  rw [randomInfo_def, card_patternsLeLength]
  push_cast
  rfl

/-- Combinatorial counting interpretation of `maxInfo α A`: `maxInfo α A` equals the base-2
logarithm of the number of patterns of length at most `A.length`. -/
theorem maxInfo_eq_logb_card_patternsLeLength (α : Type*) [Fintype α] [DecidableEq α]
    (A : List α) :
    maxInfo α A = Real.logb 2 ((patternsLeLength α A.length).card : ℝ) := by
  rw [maxInfo_def, randomInfo_eq_logb_card_patternsLeLength]

end FinitePatternEnumerations

section PatternCompressionAndPigeonhole

/-- Paper-faithful compression predicate on pattern maps `C : List α → List α`, requiring
injectivity, universal length non-expansion `∀ A, (C A).length ≤ A.length`, and strict shortening
on at least one pattern `∃ A, (C A).length < A.length`. -/
def IsPatternCompression {α : Type*} (C : List α → List α) : Prop :=
  Function.Injective C ∧ (∀ A : List α, (C A).length ≤ A.length) ∧
    (∃ A : List α, (C A).length < A.length)

lemma isPatternCompression_def {α : Type*} (C : List α → List α) :
    IsPatternCompression C =
      (Function.Injective C ∧ (∀ A : List α, (C A).length ≤ A.length) ∧
        (∃ A : List α, (C A).length < A.length)) := rfl

@[simp, grind =] lemma isPatternCompression_iff {α : Type*} {C : List α → List α} :
    IsPatternCompression C ↔
      Function.Injective C ∧ (∀ A : List α, (C A).length ≤ A.length) ∧
        (∃ A : List α, (C A).length < A.length) := Iff.rfl

/-- Finite-alphabet pigeonhole principle on `List α`: any injective map `C : List α → List α` over
a finite alphabet `α` that never increases pattern length preserves every pattern's length
identically. -/
theorem length_eq_of_injective_of_length_le {α : Type*} [Finite α] {C : List α → List α}
    (hinj : Function.Injective C) (hle : ∀ A : List α, (C A).length ≤ A.length)
    (A : List α) : (C A).length = A.length := by
  classical
  cases nonempty_fintype α
  refine le_antisymm (hle A) ?_
  set m := (C A).length
  let s := patternsLeLength α m
  have hmaps : s.image C ⊆ s := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨B, hB, rfl⟩
    rw [mem_patternsLeLength] at hB ⊢
    exact (hle B).trans hB
  have hcard : s.card ≤ (s.image C).card := by
    rw [Finset.card_image_of_injective s hinj]
  have heq : s.image C = s := Finset.eq_of_subset_of_card_le hmaps hcard
  have hCA_mem : C A ∈ s.image C := by
    rw [heq, mem_patternsLeLength]
  rcases Finset.mem_image.mp hCA_mem with ⟨B, hB, hCB⟩
  have hBA : B = A := hinj hCB
  rw [← hBA]
  exact mem_patternsLeLength.mp hB

/-- No-go theorem for `IsPatternCompression` over a finite alphabet `α`: no injective map
`C : List α → List α` can simultaneously satisfy `∀ A, (C A).length ≤ A.length` and strictly
shorten at least one pattern. -/
theorem not_isPatternCompression (α : Type*) [Finite α] (C : List α → List α) :
    ¬ IsPatternCompression C := by
  rintro ⟨hinj, hle, A, hlt⟩
  exact hlt.ne (length_eq_of_injective_of_length_le hinj hle A)

/-- Standard lossless compression predicate on pattern maps `C : List α → List α`, requiring
injectivity and strict shortening on at least one pattern `∃ A, (C A).length < A.length` without
the impossible global non-expansion constraint. -/
def IsLosslessCompression {α : Type*} (C : List α → List α) : Prop :=
  Function.Injective C ∧ ∃ A : List α, (C A).length < A.length

lemma isLosslessCompression_def {α : Type*} (C : List α → List α) :
    IsLosslessCompression C =
      (Function.Injective C ∧ ∃ A : List α, (C A).length < A.length) := rfl

@[simp, grind =] lemma isLosslessCompression_iff {α : Type*} {C : List α → List α} :
    IsLosslessCompression C ↔
      Function.Injective C ∧ ∃ A : List α, (C A).length < A.length := Iff.rfl

/-- Every map satisfying `IsPatternCompression` satisfies `IsLosslessCompression`. -/
theorem IsPatternCompression.isLosslessCompression {α : Type*} {C : List α → List α}
    (hC : IsPatternCompression C) : IsLosslessCompression C :=
  ⟨hC.1, hC.2.2⟩

/-- Explicit involutive lossless compressor that exchanges a target pattern `target` with a shorter
codeword `short` and leaves all other patterns fixed. -/
def swapCompressor (α : Type*) [DecidableEq α] (target short : List α) (A : List α) : List α :=
  if A = target then short else if A = short then target else A

lemma swapCompressor_def (α : Type*) [DecidableEq α] (target short A : List α) :
    swapCompressor α target short A =
      if A = target then short else if A = short then target else A := rfl

@[simp, grind =] theorem swapCompressor_target (α : Type*) [DecidableEq α]
    (target short : List α) :
    swapCompressor α target short target = short := by
  simp [swapCompressor_def]

@[simp, grind =] theorem swapCompressor_short (α : Type*) [DecidableEq α]
    (target short : List α) :
    swapCompressor α target short short = target := by
  rw [swapCompressor_def]
  by_cases h : short = target
  · subst h; simp
  · simp [h]

/-- `swapCompressor α target short` is an involution on `List α`. -/
theorem swapCompressor_involutive (α : Type*) [DecidableEq α] (target short : List α) :
    Function.Involutive (swapCompressor α target short) := by
  intro A
  by_cases h1 : A = target
  · subst h1
    simp
  · by_cases h2 : A = short
    · subst h2
      simp
    · simp [swapCompressor_def, h1, h2]

/-- `swapCompressor α target short` is injective on `List α`. -/
theorem swapCompressor_injective (α : Type*) [DecidableEq α] (target short : List α) :
    Function.Injective (swapCompressor α target short) :=
  (swapCompressor_involutive α target short).injective

/-- Whenever `short.length < target.length`, `swapCompressor α target short` is a valid lossless
compression map. -/
theorem isLosslessCompression_swapCompressor {α : Type*} [DecidableEq α]
    {target short : List α} (hlt : short.length < target.length) :
    IsLosslessCompression (swapCompressor α target short) :=
  ⟨swapCompressor_injective α target short, target, by simpa using hlt⟩

/-- Concrete lossless binary pattern compressor exchanging `[false, false]` and `[false]`. -/
def exampleBoolCompressor : List Bool → List Bool :=
  swapCompressor Bool [false, false] [false]

lemma exampleBoolCompressor_def :
    exampleBoolCompressor = swapCompressor Bool [false, false] [false] := rfl

/-- `exampleBoolCompressor` is an explicit lossless compression algorithm on `List Bool`. -/
theorem isLosslessCompression_exampleBoolCompressor :
    IsLosslessCompression exampleBoolCompressor := by
  rw [exampleBoolCompressor_def]
  exact isLosslessCompression_swapCompressor (by decide)

end PatternCompressionAndPigeonhole

section CompressionUpperBounds

/-- Whenever `C` does not increase the length of `A` (`(C A).length ≤ A.length`), the constant-
pattern information of `C A` is at most that of `A`. -/
theorem constInfo_comp_le_of_length_le {α : Type*} {C : List α → List α} {A : List α}
    (h : (C A).length ≤ A.length) : constInfo (C A) ≤ constInfo A :=
  constInfo_mono_length h

/-- Whenever `C` does not increase the length of `A`, the minimum information of `C A` is at most
that of `A`. -/
theorem minInfo_comp_le_of_length_le {α : Type*} {C : List α → List α} {A : List α}
    (h : (C A).length ≤ A.length) : minInfo (C A) ≤ minInfo A := by
  rw [minInfo_def, minInfo_def]
  exact constInfo_mono_length h

/-- Whenever `C` does not increase the length of `A`, the random-pattern information of `C A` is
at most that of `A`. -/
theorem randomInfo_comp_le_of_length_le (α : Type*) [Fintype α] {C : List α → List α}
    {A : List α} (h : (C A).length ≤ A.length) : randomInfo α (C A) ≤ randomInfo α A :=
  randomInfo_mono_length α h

/-- Whenever `C` does not increase the length of `A`, the maximum information of `C A` is at most
that of `A`. -/
theorem maxInfo_comp_le_of_length_le (α : Type*) [Fintype α] {C : List α → List α}
    {A : List α} (h : (C A).length ≤ A.length) : maxInfo α (C A) ≤ maxInfo α A := by
  rw [maxInfo_def, maxInfo_def]
  exact randomInfo_mono_length α h

/-- Compression upper bound on prefix-free Kolmogorov pattern complexity: if `C : List α → List α`
admits a computable decompressor `D_inv : List α → List α` (`∀ A, D_inv (C A) = A`), then the
prefix-free pattern complexity of `A` is bounded by that of `C A` up to a uniform additive
constant. -/
theorem prefixPatternComplexity_le_compressed_add {α : Type*} [Fintype α] [Primcodable α]
    {C D_inv : List α → List α} (hD : Computable D_inv)
    (hleft : ∀ A : List α, D_inv (C A) = A) :
    ∃ c : ℕ, ∀ A : List α,
      prefixPatternComplexity α A ≤ prefixPatternComplexity α (C A) + c := by
  obtain ⟨c, hc⟩ := prefixPatternComplexity_map_le hD
  refine ⟨c, fun A ↦ ?_⟩
  simpa [hleft A] using hc (C A)

/-- Compression upper bound on universal decision information: if `C : List α → List α` admits a
computable decompressor `D_inv` (`∀ A, D_inv (C A) = A`), then `decisionInfo` on
`univPatternInterpreter α` for `A` is bounded by that of `C A` up to a uniform additive
constant. -/
theorem decisionInfo_univPatternInterpreter_le_compressed_add {α : Type*} [Fintype α]
    [Primcodable α] {C D_inv : List α → List α} (hD : Computable D_inv)
    (hleft : ∀ A : List α, D_inv (C A) = A) :
    ∃ c : ℕ, ∀ A : List α,
      decisionInfo (univPatternInterpreter α) A ≤
        decisionInfo (univPatternInterpreter α) (C A) + c := by
  obtain ⟨c, hc⟩ := prefixPatternComplexity_le_compressed_add hD hleft
  refine ⟨c, fun A ↦ ?_⟩
  rw [decisionInfo_univPatternInterpreter, decisionInfo_univPatternInterpreter]
  exact hc A

/-- Compression length upper bound on prefix-free Kolmogorov pattern complexity: if `C` admits a
computable decompressor `D_inv`, then `prefixPatternComplexity α A` is bounded by the bit length of
`C A` plus its logarithmic prefix-coding overhead and a uniform constant. -/
theorem prefixPatternComplexity_le_compressed_length_add_two_log {α : Type*} [Fintype α]
    [Primcodable α] {C D_inv : List α → List α} (hD : Computable D_inv)
    (hleft : ∀ A : List α, D_inv (C A) = A) :
    ∃ c : ℕ, ∀ A : List α,
      prefixPatternComplexity α A ≤
        (C A).length * symbolBitWidth α +
          2 * Nat.log2 ((C A).length * symbolBitWidth α) + c := by
  obtain ⟨c₁, hc₁⟩ := prefixPatternComplexity_le_compressed_add hD hleft
  obtain ⟨c₂, hc₂⟩ := prefixPatternComplexity_le_length_add_two_log α
  refine ⟨c₂ + c₁, fun A ↦ ?_⟩
  have h1 := hc₁ A
  have h2 := hc₂ (C A)
  omega

/-- Index-transported compression upper bound on prefix-free pattern complexity without requiring
`[Primcodable α]`. -/
theorem prefixPatternComplexity_le_compressed_add_of_fin {α : Type*} [Fintype α]
    {C D_inv : List α → List α}
    (hD : Computable (fun xs : List (Fin (Fintype.card α)) ↦
      (D_inv (xs.map (Fintype.equivFin α).symm)).map (Fintype.equivFin α)))
    (hleft : ∀ A : List α, D_inv (C A) = A) :
    ∃ c : ℕ, ∀ A : List α,
      prefixPatternComplexity α A ≤ prefixPatternComplexity α (C A) + c := by
  obtain ⟨c, hc⟩ := prefixPatternComplexity_map_le_of_fin hD
  refine ⟨c, fun A ↦ ?_⟩
  simpa [hleft A] using hc (C A)

/-- Index-transported compression upper bound on universal decision information without requiring
`[Primcodable α]`. -/
theorem decisionInfo_univPatternInterpreter_le_compressed_add_of_fin {α : Type*} [Fintype α]
    {C D_inv : List α → List α}
    (hD : Computable (fun xs : List (Fin (Fintype.card α)) ↦
      (D_inv (xs.map (Fintype.equivFin α).symm)).map (Fintype.equivFin α)))
    (hleft : ∀ A : List α, D_inv (C A) = A) :
    ∃ c : ℕ, ∀ A : List α,
      decisionInfo (univPatternInterpreter α) A ≤
        decisionInfo (univPatternInterpreter α) (C A) + c := by
  obtain ⟨c, hc⟩ := prefixPatternComplexity_le_compressed_add_of_fin hD hleft
  refine ⟨c, fun A ↦ ?_⟩
  rw [decisionInfo_univPatternInterpreter, decisionInfo_univPatternInterpreter]
  exact hc A

end CompressionUpperBounds

section NormalizedCompressionInfo

/-- Minimum compressed maximum information $I_{\min}^C(A) = \min_{B \in X^{|A|}} I_{\max}(C(B))$
over all patterns `B` of the same length as `A`. -/
noncomputable def minCompressionInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) : ℝ :=
  ((patternsOfLength α A.length).image (fun B ↦ maxInfo α (C B))).min'
    ((patternsOfLength_nonempty α A.length).image _)

lemma minCompressionInfo_def (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    minCompressionInfo α C A =
      ((patternsOfLength α A.length).image (fun B ↦ maxInfo α (C B))).min'
        ((patternsOfLength_nonempty α A.length).image _) := rfl

/-- Maximum compressed maximum information $I_{\max}^C(A) = \max_{B \in X^{|A|}} I_{\max}(C(B))$
over all patterns `B` of the same length as `A`. -/
noncomputable def maxCompressionInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) : ℝ :=
  ((patternsOfLength α A.length).image (fun B ↦ maxInfo α (C B))).max'
    ((patternsOfLength_nonempty α A.length).image _)

lemma maxCompressionInfo_def (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    maxCompressionInfo α C A =
      ((patternsOfLength α A.length).image (fun B ↦ maxInfo α (C B))).max'
        ((patternsOfLength_nonempty α A.length).image _) := rfl

/-- For any pattern `B` with `B.length = A.length`, `minCompressionInfo α C A ≤ maxInfo α (C B)`. -/
theorem minCompressionInfo_le_of_length_eq (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) {A B : List α} (h : B.length = A.length) :
    minCompressionInfo α C A ≤ maxInfo α (C B) := by
  rw [minCompressionInfo_def]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨B, mem_patternsOfLength.mpr h, rfl⟩)

/-- For every pattern `A : List α`, `minCompressionInfo α C A ≤ maxInfo α (C A)`. -/
theorem minCompressionInfo_le_maxInfo_comp (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    minCompressionInfo α C A ≤ maxInfo α (C A) :=
  minCompressionInfo_le_of_length_eq α C rfl

/-- For any pattern `B` with `B.length = A.length`, `maxInfo α (C B) ≤ maxCompressionInfo α C A`. -/
theorem le_maxCompressionInfo_of_length_eq (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) {A B : List α} (h : B.length = A.length) :
    maxInfo α (C B) ≤ maxCompressionInfo α C A := by
  rw [maxCompressionInfo_def]
  refine Finset.le_max' _ _ ?_
  exact Finset.mem_image.mpr ⟨B, mem_patternsOfLength.mpr h, rfl⟩

/-- For every pattern `A : List α`, `maxInfo α (C A) ≤ maxCompressionInfo α C A`. -/
theorem maxInfo_comp_le_maxCompressionInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    maxInfo α (C A) ≤ maxCompressionInfo α C A :=
  le_maxCompressionInfo_of_length_eq α C rfl

/-- For every pattern `A : List α`, `minCompressionInfo α C A ≤ maxCompressionInfo α C A`. -/
theorem minCompressionInfo_le_maxCompressionInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    minCompressionInfo α C A ≤ maxCompressionInfo α C A :=
  (minCompressionInfo_le_maxInfo_comp α C A).trans (maxInfo_comp_le_maxCompressionInfo α C A)

/-- There exists a pattern `B` of the same length as `A` achieving `minCompressionInfo α C A`. -/
theorem exists_length_eq_maxInfo_comp_eq_minCompressionInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    ∃ B : List α, B.length = A.length ∧ maxInfo α (C B) = minCompressionInfo α C A := by
  have hmem := Finset.min'_mem
    ((patternsOfLength α A.length).image (fun B ↦ maxInfo α (C B)))
    ((patternsOfLength_nonempty α A.length).image _)
  rcases Finset.mem_image.mp hmem with ⟨B, hB, hEq⟩
  exact ⟨B, mem_patternsOfLength.mp hB, hEq⟩

/-- There exists a pattern `B` of the same length as `A` achieving `maxCompressionInfo α C A`. -/
theorem exists_length_eq_maxInfo_comp_eq_maxCompressionInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    ∃ B : List α, B.length = A.length ∧ maxInfo α (C B) = maxCompressionInfo α C A := by
  have hmem := Finset.max'_mem
    ((patternsOfLength α A.length).image (fun B ↦ maxInfo α (C B)))
    ((patternsOfLength_nonempty α A.length).image _)
  rcases Finset.mem_image.mp hmem with ⟨B, hB, hEq⟩
  exact ⟨B, mem_patternsOfLength.mp hB, hEq⟩

/-- `minCompressionInfo α C A` is always nonnegative. -/
theorem minCompressionInfo_nonneg (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) : 0 ≤ minCompressionInfo α C A := by
  obtain ⟨B, _, hEq⟩ := exists_length_eq_maxInfo_comp_eq_minCompressionInfo α C A
  rw [← hEq, maxInfo_def]
  exact randomInfo_nonneg α (C B)

/-- `maxCompressionInfo α C A` is always nonnegative. -/
theorem maxCompressionInfo_nonneg (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) : 0 ≤ maxCompressionInfo α C A :=
  (minCompressionInfo_nonneg α C A).trans (minCompressionInfo_le_maxCompressionInfo α C A)

/-- `minCompressionInfo α C A` depends on `A` only through `A.length`. -/
theorem minCompressionInfo_eq_of_length_eq (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) {A B : List α} (h : A.length = B.length) :
    minCompressionInfo α C A = minCompressionInfo α C B := by
  simp only [minCompressionInfo_def, h]

/-- `maxCompressionInfo α C A` depends on `A` only through `A.length`. -/
theorem maxCompressionInfo_eq_of_length_eq (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) {A B : List α} (h : A.length = B.length) :
    maxCompressionInfo α C A = maxCompressionInfo α C B := by
  simp only [maxCompressionInfo_def, h]

/-- Information content $I_C(A)$ of a pattern `A : List α` measured by a compression map
`C : List α → List α`:
$I_C(A) = \frac{I_{\max}(C(A)) - I_{\min}^C(A)}{I_{\max}^C(A) - I_{\min}^C(A)} \cdot I_{\max}(A)
+ I_{\min}(A)$. -/
noncomputable def compressionInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) : ℝ :=
  ((maxInfo α (C A) - minCompressionInfo α C A) /
    (maxCompressionInfo α C A - minCompressionInfo α C A)) * maxInfo α A + minInfo A

lemma compressionInfo_def (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    compressionInfo α C A =
      ((maxInfo α (C A) - minCompressionInfo α C A) /
        (maxCompressionInfo α C A - minCompressionInfo α C A)) * maxInfo α A + minInfo A := rfl

/-- When `A` achieves the minimum compressed maximum information `minCompressionInfo α C A`,
`compressionInfo α C A` equals `minInfo A`. -/
theorem compressionInfo_eq_minInfo_of_eq_minCompressionInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) {A : List α}
    (h : maxInfo α (C A) = minCompressionInfo α C A) :
    compressionInfo α C A = minInfo A := by
  rw [compressionInfo_def, h, sub_self, zero_div, zero_mul, zero_add]

/-- When `minCompressionInfo α C A < maxCompressionInfo α C A` and `A` achieves
`maxCompressionInfo α C A`, `compressionInfo α C A` equals `maxInfo α A + minInfo A`. -/
theorem compressionInfo_eq_maxInfo_add_minInfo_of_eq_maxCompressionInfo
    (α : Type*) [Fintype α] [Nonempty α] (C : List α → List α) {A : List α}
    (hlt : minCompressionInfo α C A < maxCompressionInfo α C A)
    (h : maxInfo α (C A) = maxCompressionInfo α C A) :
    compressionInfo α C A = maxInfo α A + minInfo A := by
  have hsub_ne : maxCompressionInfo α C A - minCompressionInfo α C A ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [compressionInfo_def, h, div_self hsub_ne, one_mul]

/-- For every pattern `A : List α`, `minInfo A ≤ compressionInfo α C A`. -/
theorem minInfo_le_compressionInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    minInfo A ≤ compressionInfo α C A := by
  rw [compressionInfo_def]
  have hnum : 0 ≤ maxInfo α (C A) - minCompressionInfo α C A :=
    sub_nonneg.mpr (minCompressionInfo_le_maxInfo_comp α C A)
  have hden : 0 ≤ maxCompressionInfo α C A - minCompressionInfo α C A :=
    sub_nonneg.mpr (minCompressionInfo_le_maxCompressionInfo α C A)
  have hmax : 0 ≤ maxInfo α A := by rw [maxInfo_def]; exact randomInfo_nonneg α A
  linarith [mul_nonneg (div_nonneg hnum hden) hmax]

/-- For every pattern `A : List α`, `compressionInfo α C A ≤ maxInfo α A + minInfo A`. -/
theorem compressionInfo_le_maxInfo_add_minInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) (A : List α) :
    compressionInfo α C A ≤ maxInfo α A + minInfo A := by
  rw [compressionInfo_def]
  have hmax : 0 ≤ maxInfo α A := by rw [maxInfo_def]; exact randomInfo_nonneg α A
  have hnum_le : maxInfo α (C A) - minCompressionInfo α C A ≤
      maxCompressionInfo α C A - minCompressionInfo α C A :=
    sub_le_sub_right (maxInfo_comp_le_maxCompressionInfo α C A) _
  have hden : 0 ≤ maxCompressionInfo α C A - minCompressionInfo α C A :=
    sub_nonneg.mpr (minCompressionInfo_le_maxCompressionInfo α C A)
  have hdiv_le : (maxInfo α (C A) - minCompressionInfo α C A) /
      (maxCompressionInfo α C A - minCompressionInfo α C A) ≤ 1 :=
    div_le_one_of_le₀ hnum_le hden
  nlinarith [mul_le_of_le_one_left hmax hdiv_le]

/-- Markov-based practical approximation $I_{\mathrm{mark}}(C(B))$ to the minimum compressed
information $I_{\min}^C(A)$, evaluated on a reference constant pattern `B`. -/
noncomputable def markovMinCompressionApprox (α : Type*) [Fintype α] [DecidableEq α]
    (C : List α → List α) (B : List α) : ℝ :=
  markovInfo α (C B)

lemma markovMinCompressionApprox_def (α : Type*) [Fintype α] [DecidableEq α]
    (C : List α → List α) (B : List α) :
    markovMinCompressionApprox α C B = markovInfo α (C B) := rfl

/-- Markov-based practical approximation $I_{\mathrm{mark}}(C(D))$ to the maximum compressed
information $I_{\max}^C(A)$, evaluated on a reference uniformly distributed random pattern `D`. -/
noncomputable def markovMaxCompressionApprox (α : Type*) [Fintype α] [DecidableEq α]
    (C : List α → List α) (D : List α) : ℝ :=
  markovInfo α (C D)

lemma markovMaxCompressionApprox_def (α : Type*) [Fintype α] [DecidableEq α]
    (C : List α → List α) (D : List α) :
    markovMaxCompressionApprox α C D = markovInfo α (C D) := rfl

/-- The Markov minimum compression approximation `markovMinCompressionApprox α C B` never exceeds
`maxInfo α (C B)`. -/
theorem markovMinCompressionApprox_le_maxInfo_comp (α : Type*) [Fintype α] [DecidableEq α]
    (C : List α → List α) (B : List α) :
    markovMinCompressionApprox α C B ≤ maxInfo α (C B) := by
  rw [markovMinCompressionApprox_def, maxInfo_def]
  exact markovInfo_le_randomInfo α (C B)

/-- The Markov maximum compression approximation `markovMaxCompressionApprox α C D` never exceeds
`maxInfo α (C D)`. -/
theorem markovMaxCompressionApprox_le_maxInfo_comp (α : Type*) [Fintype α] [DecidableEq α]
    (C : List α → List α) (D : List α) :
    markovMaxCompressionApprox α C D ≤ maxInfo α (C D) := by
  rw [markovMaxCompressionApprox_def, maxInfo_def]
  exact markovInfo_le_randomInfo α (C D)

/-- For any reference pattern `D` of the same length as `A`,
`markovMaxCompressionApprox α C D ≤ maxCompressionInfo α C A`. -/
theorem markovMaxCompressionApprox_le_maxCompressionInfo (α : Type*) [Fintype α] [Nonempty α]
    [DecidableEq α] (C : List α → List α) {A D : List α} (h : D.length = A.length) :
    markovMaxCompressionApprox α C D ≤ maxCompressionInfo α C A :=
  (markovMaxCompressionApprox_le_maxInfo_comp α C D).trans
    (le_maxCompressionInfo_of_length_eq α C h)

/-- Lower bound `constInfo (C B) ≤ markovMinCompressionApprox α C B` for every reference pattern
`B : List α`. -/
theorem constInfo_comp_le_markovMinCompressionApprox (α : Type*) [Fintype α] [DecidableEq α]
    (C : List α → List α) (B : List α) :
    constInfo (C B) ≤ markovMinCompressionApprox α C B := by
  rw [markovMinCompressionApprox_def]
  exact constInfo_le_markovInfo α (C B)

/-- When the compressed reference pattern `C B` has uniform symbol frequencies,
`markovMinCompressionApprox α C B` coincides with `maxInfo α (C B)`. -/
theorem markovMinCompressionApprox_eq_maxInfo_comp_of_uniform (α : Type*) [Fintype α]
    [DecidableEq α] (C : List α → List α) {B : List α}
    (hunif : ∀ x : α, relFreq (C B) x = (Fintype.card α : ℝ)⁻¹) :
    markovMinCompressionApprox α C B = maxInfo α (C B) := by
  rw [markovMinCompressionApprox_def, maxInfo_def]
  exact markovInfo_eq_randomInfo_of_uniform α hunif

/-- When the compressed reference pattern `C D` has uniform symbol frequencies,
`markovMaxCompressionApprox α C D` coincides with `maxInfo α (C D)`. -/
theorem markovMaxCompressionApprox_eq_maxInfo_comp_of_uniform (α : Type*) [Fintype α]
    [DecidableEq α] (C : List α → List α) {D : List α}
    (hunif : ∀ x : α, relFreq (C D) x = (Fintype.card α : ℝ)⁻¹) :
    markovMaxCompressionApprox α C D = maxInfo α (C D) := by
  rw [markovMaxCompressionApprox_def, maxInfo_def]
  exact markovInfo_eq_randomInfo_of_uniform α hunif

/-- Algorithmic GZip-normalized pattern information `gzipNormalizedInfo` from `GZipInfo.gZipInfo`,
returning `0` for `A.length ≤ 1`, `(minInfo A + maxInfo α A) / 2` when `maxGzipLen = minGzipLen`,
and `minInfo A + ((gzipLen - minGzipLen) / (maxGzipLen - minGzipLen)) * (maxInfo α A - minInfo A)`
otherwise. -/
noncomputable def gzipNormalizedInfo (α : Type*) [Fintype α]
    (gzipLen minGzipLen maxGzipLen : ℝ) (A : List α) : ℝ :=
  if A.length ≤ 1 then 0
  else if maxGzipLen = minGzipLen then (minInfo A + maxInfo α A) / 2
  else minInfo A + ((gzipLen - minGzipLen) / (maxGzipLen - minGzipLen)) *
    (maxInfo α A - minInfo A)

lemma gzipNormalizedInfo_def (α : Type*) [Fintype α]
    (gzipLen minGzipLen maxGzipLen : ℝ) (A : List α) :
    gzipNormalizedInfo α gzipLen minGzipLen maxGzipLen A =
      if A.length ≤ 1 then 0
      else if maxGzipLen = minGzipLen then (minInfo A + maxInfo α A) / 2
      else minInfo A + ((gzipLen - minGzipLen) / (maxGzipLen - minGzipLen)) *
        (maxInfo α A - minInfo A) := rfl

/-- For patterns of length at most `1`, `gzipNormalizedInfo` returns `0`. -/
theorem gzipNormalizedInfo_of_length_le_one (α : Type*) [Fintype α]
    (gzipLen minGzipLen maxGzipLen : ℝ) {A : List α} (h : A.length ≤ 1) :
    gzipNormalizedInfo α gzipLen minGzipLen maxGzipLen A = 0 := by
  rw [gzipNormalizedInfo_def, ite_eq_left h]

/-- When `1 < A.length` and `maxGzipLen = minGzipLen`, `gzipNormalizedInfo` returns the midpoint
`(minInfo A + maxInfo α A) / 2`. -/
theorem gzipNormalizedInfo_of_max_eq_min (α : Type*) [Fintype α]
    (gzipLen minGzipLen maxGzipLen : ℝ) {A : List α} (hlen : 1 < A.length)
    (heq : maxGzipLen = minGzipLen) :
    gzipNormalizedInfo α gzipLen minGzipLen maxGzipLen A =
      (minInfo A + maxInfo α A) / 2 := by
  rw [gzipNormalizedInfo_def, ite_eq_right (not_le.mpr hlen), ite_eq_left heq]

/-- At the lower endpoint `gzipLen = minGzipLen` (with `1 < A.length` and
`maxGzipLen ≠ minGzipLen`), `gzipNormalizedInfo` equals `minInfo A`. -/
theorem gzipNormalizedInfo_eq_minInfo (α : Type*) [Fintype α]
    (minGzipLen maxGzipLen : ℝ) {A : List α} (hlen : 1 < A.length)
    (hne : maxGzipLen ≠ minGzipLen) :
    gzipNormalizedInfo α minGzipLen minGzipLen maxGzipLen A = minInfo A := by
  rw [gzipNormalizedInfo_def, ite_eq_right (not_le.mpr hlen), ite_eq_right hne]
  simp

/-- At the upper endpoint `gzipLen = maxGzipLen` (with `1 < A.length` and
`maxGzipLen ≠ minGzipLen`), `gzipNormalizedInfo` equals `maxInfo α A`. -/
theorem gzipNormalizedInfo_eq_maxInfo (α : Type*) [Fintype α]
    (minGzipLen maxGzipLen : ℝ) {A : List α} (hlen : 1 < A.length)
    (hne : maxGzipLen ≠ minGzipLen) :
    gzipNormalizedInfo α maxGzipLen minGzipLen maxGzipLen A = maxInfo α A := by
  have hsub : maxGzipLen - minGzipLen ≠ 0 := sub_ne_zero.mpr hne
  rw [gzipNormalizedInfo_def, ite_eq_right (not_le.mpr hlen), ite_eq_right hne, div_self hsub]
  ring

private lemma minInfo_le_gzipNormalizedInfo_of_bounds (α : Type*) [Fintype α] [Nonempty α]
    {gzipLen minGzipLen maxGzipLen : ℝ} {A : List α} (hlen : 1 < A.length)
    (hmin : minGzipLen ≤ gzipLen) (hmax : gzipLen ≤ maxGzipLen) :
    minInfo A ≤ gzipNormalizedInfo α gzipLen minGzipLen maxGzipLen A := by
  have hminmax : minInfo A ≤ maxInfo α A := minInfo_le_maxInfo A
  rw [gzipNormalizedInfo_def, ite_eq_right (not_le.mpr hlen)]
  split_ifs with heq
  · linarith
  · have hnum : 0 ≤ gzipLen - minGzipLen := sub_nonneg.mpr hmin
    have hden : 0 ≤ maxGzipLen - minGzipLen := sub_nonneg.mpr (hmin.trans hmax)
    have hdiff : 0 ≤ maxInfo α A - minInfo A := sub_nonneg.mpr hminmax
    linarith [mul_nonneg (div_nonneg hnum hden) hdiff]

private lemma gzipNormalizedInfo_le_maxInfo_of_bounds (α : Type*) [Fintype α] [Nonempty α]
    {gzipLen minGzipLen maxGzipLen : ℝ} {A : List α} (hlen : 1 < A.length)
    (hmin : minGzipLen ≤ gzipLen) (hmax : gzipLen ≤ maxGzipLen) :
    gzipNormalizedInfo α gzipLen minGzipLen maxGzipLen A ≤ maxInfo α A := by
  have hminmax : minInfo A ≤ maxInfo α A := minInfo_le_maxInfo A
  rw [gzipNormalizedInfo_def, ite_eq_right (not_le.mpr hlen)]
  split_ifs with heq
  · linarith
  · have hnum_le : gzipLen - minGzipLen ≤ maxGzipLen - minGzipLen := sub_le_sub_right hmax _
    have hden : 0 ≤ maxGzipLen - minGzipLen := sub_nonneg.mpr (hmin.trans hmax)
    have hdiff : 0 ≤ maxInfo α A - minInfo A := sub_nonneg.mpr hminmax
    have hdiv_le : (gzipLen - minGzipLen) / (maxGzipLen - minGzipLen) ≤ 1 :=
      div_le_one_of_le₀ hnum_le hden
    nlinarith [mul_le_of_le_one_left hdiff hdiv_le]

/-- For any pattern `A` with `1 < A.length` and compressor `C : List α → List α`,
`minInfo A ≤ gzipNormalizedInfo α (maxInfo α (C A)) (minCompressionInfo α C A)
  (maxCompressionInfo α C A) A`. -/
theorem minInfo_le_gzipNormalizedInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) {A : List α} (hlen : 1 < A.length) :
    minInfo A ≤
      gzipNormalizedInfo α (maxInfo α (C A)) (minCompressionInfo α C A)
        (maxCompressionInfo α C A) A :=
  minInfo_le_gzipNormalizedInfo_of_bounds α hlen (minCompressionInfo_le_maxInfo_comp α C A)
    (maxInfo_comp_le_maxCompressionInfo α C A)

/-- For any pattern `A` with `1 < A.length` and compressor `C : List α → List α`,
`gzipNormalizedInfo α (maxInfo α (C A)) (minCompressionInfo α C A)
  (maxCompressionInfo α C A) A ≤ maxInfo α A`. -/
theorem gzipNormalizedInfo_le_maxInfo (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) {A : List α} (hlen : 1 < A.length) :
    gzipNormalizedInfo α (maxInfo α (C A)) (minCompressionInfo α C A)
        (maxCompressionInfo α C A) A ≤ maxInfo α A :=
  gzipNormalizedInfo_le_maxInfo_of_bounds α hlen (minCompressionInfo_le_maxInfo_comp α C A)
    (maxInfo_comp_le_maxCompressionInfo α C A)

/-- Endpoint discrepancy between `compressionInfo` and `gzipNormalizedInfo`: when `1 < A.length`,
`minCompressionInfo α C A < maxCompressionInfo α C A`, and
`maxInfo α (C A) = maxCompressionInfo α C A`, `compressionInfo α C A` exceeds `gzipNormalizedInfo`
by `minInfo A > 0`. -/
theorem compressionInfo_sub_gzipNormalizedInfo_at_max (α : Type*) [Fintype α] [Nonempty α]
    (C : List α → List α) {A : List α} (hlen : 1 < A.length)
    (hlt : minCompressionInfo α C A < maxCompressionInfo α C A)
    (hmax : maxInfo α (C A) = maxCompressionInfo α C A) :
    compressionInfo α C A -
      gzipNormalizedInfo α (maxInfo α (C A)) (minCompressionInfo α C A)
        (maxCompressionInfo α C A) A = minInfo A ∧
      0 < minInfo A := by
  refine ⟨?_, ?_⟩
  · rw [compressionInfo_eq_maxInfo_add_minInfo_of_eq_maxCompressionInfo α C hlt hmax, hmax,
      gzipNormalizedInfo_eq_maxInfo α _ _ hlen hlt.ne']
    ring
  · rw [minInfo_def]
    have hnil_lt : ([] : List α).length < A.length := by simp; omega
    simpa using constInfo_strictMono_length hnil_lt

/-- Concrete non-vacuity and upper-endpoint discrepancy witness for `compressionInfo`: for
`C = exampleBoolCompressor` and `A = [true, true]`, `C` is lossless, `1 < A.length`,
`minCompressionInfo Bool C A < maxCompressionInfo Bool C A`,
`maxInfo Bool (C A) = maxCompressionInfo Bool C A`, and
`maxInfo Bool A < compressionInfo Bool C A`. -/
theorem exists_compressionInfo_gt_maxInfo :
    ∃ (C : List Bool → List Bool) (A : List Bool),
      IsLosslessCompression C ∧ 1 < A.length ∧
      minCompressionInfo Bool C A < maxCompressionInfo Bool C A ∧
      maxInfo Bool (C A) = maxCompressionInfo Bool C A ∧
      maxInfo Bool A < compressionInfo Bool C A := by
  refine ⟨exampleBoolCompressor, [true, true], isLosslessCompression_exampleBoolCompressor,
    by decide, ?_⟩
  have hCA : exampleBoolCompressor [true, true] = [true, true] := by
    simp [exampleBoolCompressor_def, swapCompressor_def]
  have hCff : exampleBoolCompressor [false, false] = [false] := by
    simp [exampleBoolCompressor_def]
  have hlen_le : ∀ B : List Bool, B.length = 2 →
      (exampleBoolCompressor B).length ≤ ([true, true] : List Bool).length := by
    intro B hB
    rw [exampleBoolCompressor_def, swapCompressor_def]
    split_ifs with h1 h2
    · decide
    · subst h2; simp at hB
    · simp [hB]
  have hmax_eq : maxInfo Bool (exampleBoolCompressor [true, true]) =
      maxCompressionInfo Bool exampleBoolCompressor [true, true] := by
    refine le_antisymm (maxInfo_comp_le_maxCompressionInfo Bool exampleBoolCompressor _) ?_
    obtain ⟨B, hB, hBeq⟩ :=
      exists_length_eq_maxInfo_comp_eq_maxCompressionInfo Bool exampleBoolCompressor [true, true]
    rw [← hBeq, hCA, maxInfo_def, maxInfo_def]
    exact randomInfo_mono_length Bool (hlen_le B hB)
  have hmin_lt : minCompressionInfo Bool exampleBoolCompressor [true, true] <
      maxCompressionInfo Bool exampleBoolCompressor [true, true] := by
    have hle : minCompressionInfo Bool exampleBoolCompressor [true, true] ≤
        maxInfo Bool (exampleBoolCompressor [false, false]) :=
      minCompressionInfo_le_of_length_eq Bool exampleBoolCompressor rfl
    have hlt : maxInfo Bool (exampleBoolCompressor [false, false]) <
        maxInfo Bool (exampleBoolCompressor [true, true]) := by
      rw [hCff, hCA, maxInfo_def, maxInfo_def]
      exact randomInfo_strictMono_length Bool (by decide)
    exact lt_of_le_of_lt hle (hmax_eq ▸ hlt)
  have hgt : maxInfo Bool [true, true] <
      compressionInfo Bool exampleBoolCompressor [true, true] := by
    rw [compressionInfo_eq_maxInfo_add_minInfo_of_eq_maxCompressionInfo
      Bool exampleBoolCompressor hmin_lt hmax_eq]
    have hmin_pos : 0 < minInfo ([true, true] : List Bool) := by
      rw [minInfo_def]
      have hnil_lt : ([] : List Bool).length < ([true, true] : List Bool).length := by decide
      simpa using constInfo_strictMono_length hnil_lt
    linarith
  exact ⟨hmin_lt, hmax_eq, hgt⟩

end NormalizedCompressionInfo

section MultiMethodInformation

/-- Multi-method aggregated information content $I_m(A) = \min_{i=1,\dots,m} I_i(A)$ across a
nonempty finite family `I : Fin (m + 1) → List α → ℝ` of information measurement methods. -/
noncomputable def multiMethodInfo {α : Type*} {m : ℕ}
    (I : Fin (m + 1) → List α → ℝ) (A : List α) : ℝ :=
  (Finset.univ.image (fun i : Fin (m + 1) ↦ I i A)).min' (Finset.univ_nonempty.image _)

lemma multiMethodInfo_def {α : Type*} {m : ℕ}
    (I : Fin (m + 1) → List α → ℝ) (A : List α) :
    multiMethodInfo I A =
      (Finset.univ.image (fun i : Fin (m + 1) ↦ I i A)).min' (Finset.univ_nonempty.image _) := rfl

/-- The multi-method information `multiMethodInfo I A` is bounded above by every individual method
`I i A`. -/
theorem multiMethodInfo_le {α : Type*} {m : ℕ}
    (I : Fin (m + 1) → List α → ℝ) (i : Fin (m + 1)) (A : List α) :
    multiMethodInfo I A ≤ I i A := by
  rw [multiMethodInfo_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- A lower bound `c ≤ multiMethodInfo I A` holds if and only if `c ≤ I i A` for every method
`i : Fin (m + 1)`. -/
@[simp, grind =] theorem le_multiMethodInfo_iff {α : Type*} {m : ℕ}
    {I : Fin (m + 1) → List α → ℝ} {A : List α} {c : ℝ} :
    c ≤ multiMethodInfo I A ↔ ∀ i : Fin (m + 1), c ≤ I i A := by
  rw [multiMethodInfo_def, Finset.le_min'_iff]
  simp

/-- An upper bound `multiMethodInfo I A ≤ c` holds if and only if `I i A ≤ c` for at least one
method `i : Fin (m + 1)`. -/
@[simp, grind =] theorem multiMethodInfo_le_iff {α : Type*} {m : ℕ}
    {I : Fin (m + 1) → List α → ℝ} {A : List α} {c : ℝ} :
    multiMethodInfo I A ≤ c ↔ ∃ i : Fin (m + 1), I i A ≤ c := by
  rw [multiMethodInfo_def]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦
    (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans hi⟩
  have hmem := Finset.min'_mem
    (Finset.univ.image (fun i : Fin (m + 1) ↦ I i A)) (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
  exact ⟨i, hEq ▸ h⟩

/-- For every pattern `A : List α`, there exists an index `i : Fin (m + 1)` such that
`multiMethodInfo I A = I i A`. -/
theorem exists_multiMethodInfo_eq {α : Type*} {m : ℕ}
    (I : Fin (m + 1) → List α → ℝ) (A : List α) :
    ∃ i : Fin (m + 1), multiMethodInfo I A = I i A := by
  have hmem := Finset.min'_mem
    (Finset.univ.image (fun i : Fin (m + 1) ↦ I i A)) (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
  exact ⟨i, hEq.symm⟩

/-- If every constituent method `I i` is bounded below by `minInfo A`, then so is
`multiMethodInfo I A`. -/
theorem minInfo_le_multiMethodInfo {α : Type*} {m : ℕ}
    {I : Fin (m + 1) → List α → ℝ} {A : List α}
    (h : ∀ i : Fin (m + 1), minInfo A ≤ I i A) :
    minInfo A ≤ multiMethodInfo I A :=
  le_multiMethodInfo_iff.mpr h

/-- If every constituent method `I i` is nonnegative on `A`, then so is `multiMethodInfo I A`. -/
theorem multiMethodInfo_nonneg {α : Type*} {m : ℕ}
    {I : Fin (m + 1) → List α → ℝ} {A : List α}
    (h : ∀ i : Fin (m + 1), 0 ≤ I i A) :
    0 ≤ multiMethodInfo I A :=
  le_multiMethodInfo_iff.mpr h

/-- If at least one constituent method `I i` is bounded above by `maxInfo α A`, then so is
`multiMethodInfo I A`. -/
theorem multiMethodInfo_le_maxInfo {α : Type*} [Fintype α] {m : ℕ}
    {I : Fin (m + 1) → List α → ℝ} {A : List α}
    (h : ∃ i : Fin (m + 1), I i A ≤ maxInfo α A) :
    multiMethodInfo I A ≤ maxInfo α A :=
  multiMethodInfo_le_iff.mpr h

/-- Pointwise monotonicity of `multiMethodInfo`: if `I i A ≤ I i B` for every method
`i : Fin (m + 1)`, then `multiMethodInfo I A ≤ multiMethodInfo I B`. -/
theorem multiMethodInfo_mono {α : Type*} {m : ℕ}
    {I : Fin (m + 1) → List α → ℝ} {A B : List α}
    (h : ∀ i : Fin (m + 1), I i A ≤ I i B) :
    multiMethodInfo I A ≤ multiMethodInfo I B := by
  rw [le_multiMethodInfo_iff]
  intro i
  exact (multiMethodInfo_le I i A).trans (h i)

end MultiMethodInformation

section CombinatorialEntropy

/-- Combinatorial pattern entropy $H_C(A) = I(A) / (|A| + 1)$ associated with an information
measurement method `I : List α → ℝ`. -/
noncomputable def combinatorialEntropy {α : Type*} (I : List α → ℝ) (A : List α) : ℝ :=
  I A / (A.length + 1 : ℝ)

lemma combinatorialEntropy_def {α : Type*} (I : List α → ℝ) (A : List α) :
    combinatorialEntropy I A = I A / (A.length + 1 : ℝ) := rfl

@[simp, grind =] theorem combinatorialEntropy_nil {α : Type*} {I : List α → ℝ} :
    combinatorialEntropy I [] = I [] := by
  simp [combinatorialEntropy_def]

/-- Combinatorial pattern entropy is nonnegative whenever `0 ≤ I A`. -/
theorem combinatorialEntropy_nonneg {α : Type*} {I : List α → ℝ} {A : List α}
    (hI : 0 ≤ I A) : 0 ≤ combinatorialEntropy I A := by
  rw [combinatorialEntropy_def]
  exact div_nonneg hI (by positivity)

/-- Combinatorial pattern entropy is monotone with respect to the underlying information method. -/
theorem combinatorialEntropy_mono {α : Type*} {I₁ I₂ : List α → ℝ} {A : List α}
    (h : I₁ A ≤ I₂ A) : combinatorialEntropy I₁ A ≤ combinatorialEntropy I₂ A := by
  rw [combinatorialEntropy_def, combinatorialEntropy_def]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Combinatorial pattern entropy is strictly monotone with respect to the underlying information
method. -/
theorem combinatorialEntropy_strictMono {α : Type*} {I₁ I₂ : List α → ℝ} {A : List α}
    (h : I₁ A < I₂ A) : combinatorialEntropy I₁ A < combinatorialEntropy I₂ A := by
  rw [combinatorialEntropy_def, combinatorialEntropy_def]
  exact div_lt_div_of_pos_right h (by positivity)

/-- Combinatorial entropy of a constant pattern:
$H_{\mathrm{const}}(A) = I_{\mathrm{const}}(A) / (|A| + 1) = \log_2(|A| + 1) / (|A| + 1)$. -/
noncomputable def constEntropy {α : Type*} (A : List α) : ℝ :=
  combinatorialEntropy constInfo A

lemma constEntropy_def {α : Type*} (A : List α) :
    constEntropy A = combinatorialEntropy constInfo A := rfl

/-- Explicit closed-form formula for `constEntropy A`:
`constEntropy A = Real.logb 2 (A.length + 1 : ℝ) / (A.length + 1 : ℝ)`. -/
theorem constEntropy_eq {α : Type*} (A : List α) :
    constEntropy A = Real.logb 2 (A.length + 1 : ℝ) / (A.length + 1 : ℝ) := by
  rw [constEntropy_def, combinatorialEntropy_def, constInfo_def]

/-- Combinatorial entropy of a uniformly distributed random pattern:
$H_{\mathrm{rand}}(A) = I_{\mathrm{rand}}(A) / (|A| + 1)$. -/
noncomputable def randomEntropy (α : Type*) [Fintype α] (A : List α) : ℝ :=
  combinatorialEntropy (randomInfo α) A

lemma randomEntropy_def (α : Type*) [Fintype α] (A : List α) :
    randomEntropy α A = combinatorialEntropy (randomInfo α) A := rfl

/-- Combinatorial entropy of a Markov pattern:
$H_{\mathrm{mark}}(A) = I_{\mathrm{mark}}(A) / (|A| + 1)$. -/
noncomputable def markovEntropy (α : Type*) [Fintype α] [DecidableEq α] (A : List α) : ℝ :=
  combinatorialEntropy (markovInfo α) A

lemma markovEntropy_def (α : Type*) [Fintype α] [DecidableEq α] (A : List α) :
    markovEntropy α A = combinatorialEntropy (markovInfo α) A := rfl

/-- Constant-pattern combinatorial entropy is always nonnegative. -/
theorem constEntropy_nonneg {α : Type*} (A : List α) : 0 ≤ constEntropy A :=
  combinatorialEntropy_nonneg (constInfo_nonneg A)

/-- Random-pattern combinatorial entropy is always nonnegative. -/
theorem randomEntropy_nonneg (α : Type*) [Fintype α] (A : List α) : 0 ≤ randomEntropy α A :=
  combinatorialEntropy_nonneg (randomInfo_nonneg α A)

/-- Markov-pattern combinatorial entropy is always nonnegative. -/
theorem markovEntropy_nonneg (α : Type*) [Fintype α] [DecidableEq α] (A : List α) :
    0 ≤ markovEntropy α A :=
  combinatorialEntropy_nonneg (markovInfo_nonneg α A)

/-- Lower bound on Markov combinatorial entropy: `constEntropy A ≤ markovEntropy α A`. -/
theorem constEntropy_le_markovEntropy (α : Type*) [Fintype α] [DecidableEq α] (A : List α) :
    constEntropy A ≤ markovEntropy α A :=
  combinatorialEntropy_mono (constInfo_le_markovInfo α A)

/-- Upper bound on Markov combinatorial entropy: `markovEntropy α A ≤ randomEntropy α A`. -/
theorem markovEntropy_le_randomEntropy (α : Type*) [Fintype α] [DecidableEq α] (A : List α) :
    markovEntropy α A ≤ randomEntropy α A :=
  combinatorialEntropy_mono (markovInfo_le_randomInfo α A)

/-- For any finite alphabet `α` and pattern `A : List α`, `constEntropy A ≤ randomEntropy α A`. -/
theorem constEntropy_le_randomEntropy (α : Type*) [Fintype α] (A : List α) :
    constEntropy A ≤ randomEntropy α A := by
  classical
  exact (constEntropy_le_markovEntropy α A).trans (markovEntropy_le_randomEntropy α A)

/-- On any constant pattern `A`, `markovEntropy α A` simplifies to `constEntropy A`. -/
theorem markovEntropy_eq_constEntropy_of_isConstantPattern (α : Type*) [Fintype α] [DecidableEq α]
    {A : List α} (hA : IsConstantPattern A) :
    markovEntropy α A = constEntropy A := by
  rw [markovEntropy_def, constEntropy_def, combinatorialEntropy_def, combinatorialEntropy_def,
    markovInfo_eq_constInfo_of_isConstantPattern α hA]

/-- Over a nonempty finite alphabet `α`, `markovEntropy α A = constEntropy A` if and only if `A`
is a constant pattern. -/
theorem markovEntropy_eq_constEntropy_iff (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (A : List α) : markovEntropy α A = constEntropy A ↔ IsConstantPattern A := by
  have hpos : (0 : ℝ) < A.length + 1 := by positivity
  rw [markovEntropy_def, constEntropy_def, combinatorialEntropy_def, combinatorialEntropy_def,
    div_left_inj₀ hpos.ne', markovInfo_eq_constInfo_iff α A]

/-- When every symbol `x : α` has uniform relative frequency `(Fintype.card α : ℝ)⁻¹` in `A`,
`markovEntropy α A` simplifies to `randomEntropy α A`. -/
theorem markovEntropy_eq_randomEntropy_of_uniform (α : Type*) [Fintype α] [DecidableEq α]
    {A : List α} (hunif : ∀ x : α, relFreq A x = (Fintype.card α : ℝ)⁻¹) :
    markovEntropy α A = randomEntropy α A := by
  rw [markovEntropy_def, randomEntropy_def, combinatorialEntropy_def, combinatorialEntropy_def,
    markovInfo_eq_randomInfo_of_uniform α hunif]

/-- For any nonempty pattern `A ≠ []`, `markovEntropy α A = randomEntropy α A` if and only if
every symbol `x : α` appears with uniform relative frequency `(Fintype.card α : ℝ)⁻¹`. -/
theorem markovEntropy_eq_randomEntropy_iff (α : Type*) [Fintype α] [DecidableEq α]
    {A : List α} (hA : A ≠ []) :
    markovEntropy α A = randomEntropy α A ↔
      ∀ x : α, relFreq A x = (Fintype.card α : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < A.length + 1 := by positivity
  rw [markovEntropy_def, randomEntropy_def, combinatorialEntropy_def, combinatorialEntropy_def,
    div_left_inj₀ hpos.ne', markovInfo_eq_randomInfo_iff α hA]

/-- The constant-pattern combinatorial entropy of the empty pattern `[]` is `0` (`n = 0`). -/
@[simp, grind =] theorem constEntropy_nil {α : Type*} : constEntropy ([] : List α) = 0 := by
  simp [constEntropy_def]

/-- The constant-pattern combinatorial entropy of a singleton pattern `[a]` is `1 / 2` (`n = 1`). -/
@[simp, grind =] theorem constEntropy_singleton {α : Type*} (a : α) :
    constEntropy [a] = 1 / 2 := by
  rw [constEntropy_def, combinatorialEntropy_def, constInfo_singleton]
  norm_num

/-- The constant-pattern combinatorial entropy of a two-element pattern `[a, b]` is
`Real.logb 2 3 / 3` (`n = 2`). -/
theorem constEntropy_pair {α : Type*} (a b : α) :
    constEntropy [a, b] = Real.logb 2 3 / 3 := by
  rw [constEntropy_eq]
  norm_num

/-- The constant-pattern combinatorial entropy of a three-element pattern `[a, b, c]` is `1 / 2`
(`n = 3`, where $\log_2(4) / 4 = 2 / 4 = 1 / 2$). -/
theorem constEntropy_triple {α : Type*} (a b c : α) :
    constEntropy [a, b, c] = 1 / 2 := by
  have hlog2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [constEntropy_eq]
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, hlog2]
    norm_num
  norm_num [hlog4]

/-- The constant-pattern combinatorial entropy at length `n = 2` (`log₂ 3 / 3 ≈ 0.528`) strictly
exceeds the value `1 / 2` at `n = 1`. -/
theorem constEntropy_singleton_lt_pair {α : Type*} (a : α) :
    constEntropy [a] < constEntropy [a, a] := by
  have hlog2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [constEntropy_singleton, constEntropy_pair]
  have h89 : Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) < Real.logb 2 ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow, Real.logb_pow, hlog2] at h89
  norm_num at h89
  linarith

/-- The constant-pattern combinatorial entropy at length `n = 2` strictly exceeds the value `1 / 2`
at `n = 3`. -/
theorem constEntropy_triple_lt_pair {α : Type*} (a : α) :
    constEntropy [a, a, a] < constEntropy [a, a] := by
  rw [constEntropy_triple, ← constEntropy_singleton a]
  exact constEntropy_singleton_lt_pair a

private lemma strictAntiOn_log_div_id :
    StrictAntiOn (fun x : ℝ ↦ Real.log x / x) (Set.Ici (Real.exp 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (Real.exp 1)) ?_ ?_
  · have hne : ∀ x ∈ Set.Ici (Real.exp 1), x ≠ 0 := fun x hx ↦
      (lt_of_lt_of_le (Real.exp_pos 1) hx).ne'
    exact (Real.continuousOn_log.mono fun x hx ↦ hne x hx).div continuousOn_id hne
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log t / t)
        ((1 - Real.log x) / x ^ 2) x := by
      have h := (Real.hasDerivAt_log hx_pos.ne').div (hasDerivAt_id' x) hx_pos.ne'
      convert h using 1
      field_simp [hx_pos.ne']
    rw [hderiv.deriv]
    have hlog : 1 < Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hx
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlog) (sq_pos_of_pos hx_pos)

/-- For patterns of length at least `2`, `constEntropy` is strictly decreasing in pattern length. -/
theorem constEntropy_strictAnti_ge_two {α β : Type*} {A : List α} {B : List β}
    (hA : 2 ≤ A.length) (hAB : A.length < B.length) :
    constEntropy B < constEntropy A := by
  rw [constEntropy_eq, constEntropy_eq, Real.logb, Real.logb]
  simp_rw [div_right_comm _ (Real.log 2)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hA_mem : (A.length + 1 : ℝ) ∈ Set.Ici (Real.exp 1) := by
    have hA_cast : (2 : ℝ) ≤ (A.length : ℝ) := by exact_mod_cast hA
    exact Set.mem_Ici.mpr (by linarith)
  have hB_mem : (B.length + 1 : ℝ) ∈ Set.Ici (Real.exp 1) := by
    have hB_cast : (2 : ℝ) ≤ (B.length : ℝ) := by exact_mod_cast (hA.trans hAB.le)
    exact Set.mem_Ici.mpr (by linarith)
  have hlt_cast : (A.length + 1 : ℝ) < (B.length + 1 : ℝ) := by
    have hAB_cast : (A.length : ℝ) < (B.length : ℝ) := by exact_mod_cast hAB
    linarith
  exact div_lt_div_of_pos_right (strictAntiOn_log_div_id hA_mem hB_mem hlt_cast) hlog2

/-- For patterns of length at least `2`, `constEntropy` is antitone in pattern length. -/
theorem constEntropy_anti_ge_two {α β : Type*} {A : List α} {B : List β}
    (hA : 2 ≤ A.length) (hAB : A.length ≤ B.length) :
    constEntropy B ≤ constEntropy A := by
  rcases hAB.eq_or_lt with hEq | hLt
  · rw [constEntropy_eq, constEntropy_eq, hEq]
  · exact (constEntropy_strictAnti_ge_two hA hLt).le

/-- Global maximum of constant-pattern combinatorial entropy: for every pattern `A : List α`,
`constEntropy A ≤ Real.logb 2 3 / 3`, with the maximum attained at length `n = 2`. -/
theorem constEntropy_le_constEntropy_pair {α : Type*} (A : List α) :
    constEntropy A ≤ Real.logb 2 3 / 3 := by
  have hpair : constEntropy ([(), ()] : List Unit) = Real.logb 2 3 / 3 := constEntropy_pair () ()
  rw [← hpair]
  by_cases h0 : A.length = 0
  · rw [List.length_eq_zero_iff.mp h0, constEntropy_nil]
    exact constEntropy_nonneg _
  · by_cases h1 : A.length = 1
    · have hA : constEntropy A = constEntropy ([()] : List Unit) := by
        rw [constEntropy_eq, constEntropy_eq, h1]; rfl
      rw [hA]
      exact (constEntropy_singleton_lt_pair ()).le
    · have h2 : 2 ≤ A.length := by omega
      exact constEntropy_anti_ge_two (by decide : 2 ≤ ([(), ()] : List Unit).length) h2

/-- Asymptotic vanishing of constant-pattern combinatorial entropy: for any sequence of patterns
`A : ℕ → List α` with `(A m).length → ∞`, `constEntropy (A m) → 0`. -/
theorem tendsto_constEntropy_zero {α : Type*} {A : ℕ → List α}
    (hlen : Tendsto (fun m ↦ (A m).length) atTop atTop) :
    Tendsto (fun m ↦ constEntropy (A m)) atTop (𝓝 0) :=
  tendsto_constInfo_div_length_add_one hlen

/-- Asymptotic convergence of Markov combinatorial entropy to Shannon entropy: when
`(A m).length → ∞` and the empirical relative frequencies `relFreq (A m) x` converge pointwise to
`(p x).toReal` for `p : PMF α`, `markovEntropy α (A m) → pmfEntropyBase 2 p`. -/
theorem tendsto_markovEntropy_pmfEntropyBase (α : Type*) [Fintype α] [DecidableEq α]
    (p : PMF α) {A : ℕ → List α} (hne : ∀ m, A m ≠ [])
    (hlen : Tendsto (fun m ↦ (A m).length) atTop atTop)
    (hfreq : ∀ x : α, Tendsto (fun m ↦ relFreq (A m) x) atTop (𝓝 (p x).toReal)) :
    Tendsto (fun m ↦ markovEntropy α (A m)) atTop (𝓝 (pmfEntropyBase 2 p)) :=
  tendsto_markovInfo_div_length_add_one α p hne hlen hfreq

/-- Asymptotic convergence of random-pattern combinatorial entropy to the uniform Hartley/Shannon
entropy `log₂ |α|`: for any sequence `A : ℕ → List α` with `(A m).length → ∞`,
`randomEntropy α (A m) → Real.logb 2 (Fintype.card α)`. -/
theorem tendsto_randomEntropy_logb_card (α : Type*) [Fintype α] {A : ℕ → List α}
    (hlen : Tendsto (fun m ↦ (A m).length) atTop atTop) :
    Tendsto (fun m ↦ randomEntropy α (A m)) atTop
      (𝓝 (Real.logb 2 (Fintype.card α))) := by
  have hrate := tendsto_randomInfo_div_length α hlen
  have hreal : Tendsto (fun m ↦ ((A m).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlen
  have hratio : Tendsto (fun m ↦ ((A m).length : ℝ) / ((A m).length + 1 : ℝ)) atTop (𝓝 1) := by
    have heq : (fun m ↦ ((A m).length : ℝ) / ((A m).length + 1 : ℝ)) =
        fun m ↦ 1 - (((A m).length : ℝ) + 1)⁻¹ := by
      ext m
      have hm1 : ((A m).length : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [heq]
    simpa using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 hreal))
  have hmul : Tendsto (fun m ↦
      (randomInfo α (A m) / ((A m).length : ℝ)) *
        (((A m).length : ℝ) / ((A m).length + 1 : ℝ)))
      atTop (𝓝 (Real.logb 2 (Fintype.card α))) := by
    simpa using hrate.mul hratio
  refine Tendsto.congr' ?_ hmul
  filter_upwards [hreal (Filter.mem_atTop (1 : ℝ))] with m hm
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hm
  have hm_ne : ((A m).length : ℝ) ≠ 0 := by linarith
  have hm1_ne : ((A m).length : ℝ) + 1 ≠ 0 := by linarith
  rw [randomEntropy_def, combinatorialEntropy_def]
  field_simp

end CombinatorialEntropy

end Papers.arxiv_2501_10824

end
