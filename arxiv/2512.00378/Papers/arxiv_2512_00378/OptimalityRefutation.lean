module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikit Phadke, "The Information Theory of
   Similarity", arXiv:2512.00378 (v1), https://arxiv.org/abs/2512.00378. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2512_00378.WitnessSpace

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Case-2 Refutation of Universal Encoding-Independent Optimality Limits

Rigorous counterexamples under standard Lean axioms refuting the universal encoding-independent
optimality lower bounds claimed in Section 8 of Nikit Phadke, *"The Information Theory of
Similarity: Witness Overlap as Mutual Information and the Capacity Limits of Semantic Search"*,
`arXiv:2512.00378v1`.

All counterexamples satisfy all standing witness-space, REWA-encoding, and overlap-gap definitions
from Sections 2.2–3 (`Papers.arxiv_2512_00378.WitnessSpace`), and are paired with an explicit
standing-hypothesis non-vacuity witness.

## Mathematical summary of the refutations

1. **Deterministic indicator REWA encodings violate normalized-gap $\Omega(L^2 \log(N/\delta))$
   and $\Omega(L^2 \log N)$ lower bounds**: on the family of all $L$-element subsets of
   $\{0, \dots, 2L - 1\}$, we have $N = \binom{2L}{L} \ge 2^L$ pairwise distinct witness sets of
   uniform size $L$, overlap gap $\Delta = 1$ (normalized gap $\rho = \Delta / L = 1 / L$) for
   every singleton top-$1$ query $N_1(q) = \{q\}$, and a deterministic $(2L)$-bit REWA encoding
   ($\alpha = 1, \beta = 0$) preserving every query's exact binary-inner-product ranking with
   error probability $0$. Yet for every constant $c > 0$, $2L < c L^2 \log N \le c L^2
   \log(N/\delta)$ once $L$ is large.
2. **General-$k$ randomized REWA encodings violate $\Omega(L^2 \log(N/\delta))$ for every
   $k \ge 1$**: for every $k \ge 1$, $c > 0$, and $\delta \in (0, 1)$, there exist $L \ge 2$, a
   concept space $V$ of size $N \ge 2^L$, an injective uniform-size-$L$ witness assignment into
   `Fin (3 * L + k + 1)`, a query $q \in N_k$ with $|N_k| = k$ and exact overlap gap $\Delta = 1$
   (attained with equality by a neighbor/non-neighbor pair), and a $(3L + k + 1)$-bit REWA
   encoder distribution `B : PMF (V → Fin (3 * L + k + 1) → Bool)` achieving
   `B.toMeasure.real {f | PreservesTopKInnerProduct q Nk f} = 1 ≥ 1 - δ`, while strictly beating
   $c (L^2 / 1^2) \log(N / \delta)$.
3. **Deterministic REWA encodings violate raw-gap $\Omega(\Delta^{-2} \log(N/\delta))$ as
   $\delta \to 0^+$**: on the fixed $6$-element witness family $\binom{\{0,1,2,3\}}{2}$, the
   deterministic $4$-bit REWA encoding has error probability $0 < \delta$ for arbitrarily small
   $\delta > 0$, contradicting any $c \log(N/\delta)$ bit lower bound.
4. **Single-query $1$-bit encodings and uniform $2$-bit REWA encodings violate raw-gap
   $\Omega(\Delta^{-2} \log(N/\delta))$ and $\Omega(\Delta^{-2} \log N)$ as $N \to \infty$**:
   a single fixed query with overlap gap $\Delta = 1$ admits a $1$-bit deterministic encoding
   (with pairwise distinct witness sets) and a $2$-bit deterministic REWA encoding (with
   uniform-size-$1$ witness sets) for arbitrarily large $N$.
5. **General encoding-independent $\lceil \log_2 N \rceil$-bit exact reconstruction and
   $\lceil \log_2 \binom{N}{k} \rceil$-bit arbitrary-decoder recovery**: any finite concept set
   $V$ admits an injective binary encoding into $\lceil \log_2 |V| \rceil$ bits with a decoder
   recovering every pairwise witness overlap $\Delta(u, v)$ exactly; likewise, for any $k \ge 1$
   and $N \ge k$, any top-$k$ neighborhood map on `Fin N` can be encoded in
   $\lceil \log_2 \binom{N}{k} \rceil$ bits and decoded with zero error probability ($1 \ge 1 -
   \delta$)
   by a general decoder, completely independent of $\Delta$ and $\delta$.

## Main declarations

- `PreservesTopKInnerProduct`, `IsREWAEncoding.preservesTopKInnerProduct_of_pure`,
  `indicatorREWAEncoder_preservesTopKInnerProduct`,
  `toMeasure_real_preservesTopKInnerProduct_pure`: exact binary-inner-product top-$k$ ranking
  preservation, its automatic satisfaction by deterministic REWA encodings, and unit probability
  under `PMF.pure`.
- `exists_rewa_overlap_gap_nonvacuity`: standing-hypothesis non-vacuity witness on a
  $6$-concept uniform witness space with a $4$-bit deterministic REWA encoding.
- `refute_thm8_1_normalized_gap_rewa`, `refute_thm8_1_randomized_topK_rewa`,
  `refute_thm8_1_raw_gap_delta_small`, `refute_thm8_1_single_query_one_bit`,
  `refute_thm8_1_arbitrary_decoder`: refutations of Theorem 8.1 under normalized gap (for $k = 1$
  and arbitrary $k \ge 1$ with randomized encoder distributions), small failure probability
  $\delta \to 0^+$, single-query raw gap with $N \to \infty$, and arbitrary decoders using
  $\lceil \log_2 \binom{N}{k} \rceil$ bits.
- `refute_cor8_2_no_free_lunch_normalized`, `refute_cor8_2_no_free_lunch_raw_gap`: refutations
  of Corollary 8.2 under normalized gap and raw gap.
- `exists_clog_injective_encoding_all_queries`: exact all-pairs witness-overlap reconstruction
  from $\lceil \log_2 |V| \rceil$ bits for arbitrary finite witness spaces.

## Source correspondence

- Section 8, Theorem 8.1: refuted by
  `refute_thm8_1_normalized_gap_rewa`, `refute_thm8_1_randomized_topK_rewa`,
  `refute_thm8_1_raw_gap_delta_small`, `refute_thm8_1_single_query_one_bit`, and
  `refute_thm8_1_arbitrary_decoder`.
- Section 8, Corollary 8.2 (No Free Lunch for Similarity Search): refuted by
  `refute_cor8_2_no_free_lunch_normalized`, `refute_cor8_2_no_free_lunch_raw_gap`, and
  `exists_clog_injective_encoding_all_queries`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_00378

/-! ### Exact Binary-Inner-Product Ranking Preservation and REWA Bridge -/

section RankingPreservation

variable {V Ω : Type*}

/-- Deterministic binary encoding `B : V → Fin m → Bool` preserves top-$k$ ranking for query
`q : V` and true neighborhood `Nk : Finset V` via binary inner product when every true neighbor
`u ∈ Nk` achieves a strictly larger inner product with `B q` than every non-neighbor `w ∉ Nk`. -/
def PreservesTopKInnerProduct (q : V) (Nk : Finset V) {m : ℕ} (B : V → Fin m → Bool) : Prop :=
  ∀ u ∈ Nk, ∀ w ∉ Nk, binaryCodeInner (B q) (B w) < binaryCodeInner (B q) (B u)

/-- Definitional unfolding of `PreservesTopKInnerProduct`. -/
lemma preservesTopKInnerProduct_def (q : V) (Nk : Finset V) {m : ℕ} (B : V → Fin m → Bool) :
    PreservesTopKInnerProduct q Nk B =
      (∀ u ∈ Nk, ∀ w ∉ Nk, binaryCodeInner (B q) (B w) < binaryCodeInner (B q) (B u)) := by rfl

/-- Logical equivalence unfolding `PreservesTopKInnerProduct`. -/
theorem preservesTopKInnerProduct_iff (q : V) (Nk : Finset V) {m : ℕ} (B : V → Fin m → Bool) :
    PreservesTopKInnerProduct q Nk B ↔
      ∀ u ∈ Nk, ∀ w ∉ Nk, binaryCodeInner (B q) (B w) < binaryCodeInner (B q) (B u) :=
  Iff.rfl

/-- Every deterministic REWA encoding `PMF.pure B` automatically preserves exact
binary-inner-product top-$k$ rankings for every query satisfying the overlap gap condition. -/
theorem IsREWAEncoding.preservesTopKInnerProduct_of_pure [DecidableEq Ω] {W : V → Finset Ω}
    {m : ℕ} {B : V → Fin m → Bool} {α β : ℝ} (hB : IsREWAEncoding W (PMF.pure B) α β) {q : V}
    {Nk : Finset V} {Δ : ℝ} (hgap : HasOverlapGap W q Nk Δ) :
    PreservesTopKInnerProduct q Nk B := by
  rw [preservesTopKInnerProduct_iff]
  intro u hu w hw
  have hsub := hB.mul_gap_le_expectedBinarySimilarity_sub hgap hu hw
  rw [expectedBinarySimilarity_pure, expectedBinarySimilarity_pure] at hsub
  have hpos : 0 < α * Δ := mul_pos hB.pos hgap.pos
  linarith

/-- The direct witness-indicator encoder preserves exact binary-inner-product top-$k$ rankings
for every query satisfying the overlap gap condition. -/
theorem indicatorREWAEncoder_preservesTopKInnerProduct {m : ℕ} (W : V → Finset (Fin m)) {q : V}
    {Nk : Finset V} {Δ : ℝ} (hgap : HasOverlapGap W q Nk Δ) :
    PreservesTopKInnerProduct q Nk (fun v i ↦ decide (i ∈ W v)) := by
  have hB : IsREWAEncoding W (PMF.pure (fun v i ↦ decide (i ∈ W v))) 1 0 := by
    rw [← indicatorREWAEncoder_def]
    exact isREWAEncoding_indicatorREWAEncoder W
  exact hB.preservesTopKInnerProduct_of_pure hgap

/-- Under a deterministic encoder `PMF.pure B`, the probability of preserving the exact
binary-inner-product top-$k$ ranking for `(q, Nk)` equals `1` whenever
`PreservesTopKInnerProduct q Nk B` holds. -/
theorem toMeasure_real_preservesTopKInnerProduct_pure {m : ℕ} {q : V} {Nk : Finset V}
    {B : V → Fin m → Bool} (hB : PreservesTopKInnerProduct q Nk B) :
    (PMF.pure B).toMeasure.real {f | PreservesTopKInnerProduct q Nk f} = 1 := by
  rw [PMF.toMeasure_pure, MeasureTheory.Measure.dirac_real_apply_of_mem hB]

end RankingPreservation

/-! ### Private Combinatorial and Analytic Helpers -/

section Helpers

/-- The type of all `L`-element witness subsets of `Fin (2 * L)` has cardinality `(2 * L).choose L`.
-/
private lemma card_uniform_witness_type (n L : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = L} = n.choose L := by
  have heq : {S : Finset (Fin n) // S.card = L} ≃
      {S : Finset (Fin n) // S ∈ Finset.powersetCard L (Finset.univ : Finset (Fin n))} :=
    Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Elementary exponential lower bound $2^L \le \binom{2L}{L}$ on the central binomial coefficient,
proved via the explicit injection $S \mapsto \{i : i \in S\} \cup \{L + i : i \notin S\}$. -/
private lemma two_pow_le_central_choose (L : ℕ) : 2 ^ L ≤ (2 * L).choose L := by
  let lo : Fin L → Fin (2 * L) := fun i ↦ ⟨i.val, by omega⟩
  let hi : Fin L → Fin (2 * L) := fun i ↦ ⟨L + i.val, by omega⟩
  have hlo : Function.Injective lo := fun i j h ↦ Fin.ext (by simpa [lo] using congrArg Fin.val h)
  have hhi : Function.Injective hi := fun i j h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [hi] at this; omega)
  let f : Finset (Fin L) → {S : Finset (Fin (2 * L)) // S.card = L} := fun S ↦
    ⟨S.image lo ∪ Sᶜ.image hi, by
      have hdisj : Disjoint (S.image lo) (Sᶜ.image hi) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨j, _, hj⟩
        have hval := congrArg Fin.val hj
        dsimp [lo, hi] at hval
        omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S hlo,
        Finset.card_image_of_injective Sᶜ hhi, Finset.card_add_card_compl, Fintype.card_fin]⟩
  have hfinj : Function.Injective f := by
    intro S₁ S₂ hEq
    have hval : (f S₁).1 = (f S₂).1 := congrArg Subtype.val hEq
    ext i
    have hmem : ∀ S : Finset (Fin L), lo i ∈ (f S).1 ↔ i ∈ S := by
      intro S
      change lo i ∈ S.image lo ∪ Sᶜ.image hi ↔ i ∈ S
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro (⟨j, hj, hij⟩ | ⟨j, _, hij⟩)
        · exact (hlo hij) ▸ hj
        · exfalso
          have hv := congrArg Fin.val hij
          dsimp [lo, hi] at hv
          omega
      · intro hi'
        exact Or.inl ⟨i, hi', rfl⟩
    rw [← hmem S₁, hval, hmem S₂]
  have hle := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_finset, Fintype.card_fin, card_uniform_witness_type] at hle
  exact hle

/-- On the uniform-size-`L` witness family `{S : Finset (Fin n) // S.card = L}`, every query `q`
has strict overlap gap `Δ = 1` separating its singleton top-$1$ neighborhood `{q}` from all
distinct concepts `w ≠ q`. -/
private lemma hasOverlapGap_uniform_singleton {n L : ℕ}
    (W : {S : Finset (Fin n) // S.card = L} → Finset (Fin n)) (hW : W = Subtype.val)
    (q : {S : Finset (Fin n) // S.card = L}) :
    HasOverlapGap W q {q} 1 := by
  subst hW
  rw [hasOverlapGap_iff]
  refine ⟨zero_lt_one, fun u hu w hw ↦ ?_⟩
  rw [Finset.mem_singleton] at hu hw
  rw [hu, witnessOverlapReal_self, witnessOverlapReal_def]
  have hlt : (q.1 ∩ w.1).card < L := by
    by_contra hge
    push Not at hge
    have hq_eq : q.1 ∩ w.1 = q.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsub : q.1 ⊆ w.1 := by
      rw [← hq_eq]
      exact Finset.inter_subset_right
    have hqw : q.1 = w.1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [q.2, w.2])
    exact hw (Subtype.ext hqw.symm)
  have hle : ((q.1 ∩ w.1).card : ℝ) + 1 ≤ (L : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  rw [q.2]
  linarith

/-- Pairwise distinct witness assignment on `Fin N` (`N ≥ 2`) inside `Fin (N + 1)` with overlap
`2` at `0`, overlap `1` at `1`, and overlap `0` at every `j ≥ 2` relative to query `0`. -/
private def singleQueryWitness {N : ℕ} (hN : 2 ≤ N) (v : Fin N) : Finset (Fin (N + 1)) :=
  if v.val = 0 then
    {⟨0, by omega⟩, ⟨1, by omega⟩}
  else if v.val = 1 then
    {⟨0, by omega⟩, ⟨2, by omega⟩}
  else
    {⟨v.val + 1, by omega⟩}

/-- The witness assignment `singleQueryWitness` is injective on `Fin N`. -/
private lemma singleQueryWitness_injective {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (singleQueryWitness hN) := by
  intro u v huv
  by_cases hu0 : u.val = 0
  · by_cases hv0 : v.val = 0
    · exact Fin.ext (by omega)
    · by_cases hv1 : v.val = 1
      · have hmem : (⟨1, by omega⟩ : Fin (N + 1)) ∈ singleQueryWitness hN u := by
          simp [singleQueryWitness, hu0]
        rw [huv] at hmem
        simp [singleQueryWitness, hv1, Fin.ext_iff] at hmem
      · have hmem : (⟨0, by omega⟩ : Fin (N + 1)) ∈ singleQueryWitness hN u := by
          simp [singleQueryWitness, hu0]
        rw [huv] at hmem
        simp [singleQueryWitness, hv0, hv1, Fin.ext_iff] at hmem
  · by_cases hu1 : u.val = 1
    · by_cases hv0 : v.val = 0
      · have hmem : (⟨2, by omega⟩ : Fin (N + 1)) ∈ singleQueryWitness hN u := by
          simp [singleQueryWitness, hu1]
        rw [huv] at hmem
        simp [singleQueryWitness, hv0, Fin.ext_iff] at hmem
      · by_cases hv1 : v.val = 1
        · exact Fin.ext (by omega)
        · have hmem : (⟨0, by omega⟩ : Fin (N + 1)) ∈ singleQueryWitness hN u := by
            simp [singleQueryWitness, hu1]
          rw [huv] at hmem
          simp [singleQueryWitness, hv0, hv1, Fin.ext_iff] at hmem
    · by_cases hv0 : v.val = 0
      · have hmem : (⟨0, by omega⟩ : Fin (N + 1)) ∈ singleQueryWitness hN v := by
          simp [singleQueryWitness, hv0]
        rw [← huv] at hmem
        simp [singleQueryWitness, hu0, hu1, Fin.ext_iff] at hmem
      · by_cases hv1 : v.val = 1
        · have hmem : (⟨0, by omega⟩ : Fin (N + 1)) ∈ singleQueryWitness hN v := by
            simp [singleQueryWitness, hv1]
          rw [← huv] at hmem
          simp [singleQueryWitness, hu0, hu1, Fin.ext_iff] at hmem
        · have hmem : (⟨u.val + 1, by omega⟩ : Fin (N + 1)) ∈ singleQueryWitness hN u := by
            simp [singleQueryWitness, hu0, hu1]
          rw [huv] at hmem
          simp only [singleQueryWitness, hv0, hv1, ↓reduceIte, Finset.mem_singleton,
            Fin.ext_iff] at hmem
          exact Fin.ext (by omega)

/-- Under `singleQueryWitness`, query `0` satisfies `HasOverlapGap` with gap `1` for `{0, 1}`. -/
private lemma hasOverlapGap_singleQueryWitness {N : ℕ} (hN : 2 ≤ N) :
    HasOverlapGap (singleQueryWitness hN) ⟨0, by omega⟩
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) 1 := by
  rw [hasOverlapGap_iff]
  refine ⟨zero_lt_one, fun u hu w hw ↦ ?_⟩
  have hw0 : w.val ≠ 0 := fun h0 ↦ hw (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
  have hw1 : w.val ≠ 1 := fun h1 ↦
    hw (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h1)))
  have hinter_w : singleQueryWitness hN ⟨0, by omega⟩ ∩ singleQueryWitness hN w = ∅ := by
    ext x
    simp only [singleQueryWitness, ↓reduceIte, hw0, hw1, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) hxw
    · simp [Fin.ext_iff] at hxw
    · simp [Fin.ext_iff] at hxw; omega
  have hw_zero : witnessOverlapReal (singleQueryWitness hN) ⟨0, by omega⟩ w = 0 := by
    rw [witnessOverlapReal_def, hinter_w, Finset.card_empty, Nat.cast_zero]
  have hu_ge : (1 : ℝ) ≤ witnessOverlapReal (singleQueryWitness hN) ⟨0, by omega⟩ u := by
    rw [witnessOverlapReal_def]
    have h0_mem : (⟨0, by omega⟩ : Fin (N + 1)) ∈
        singleQueryWitness hN ⟨0, by omega⟩ ∩ singleQueryWitness hN u := by
      rw [Finset.mem_inter]
      refine ⟨by simp [singleQueryWitness], ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [singleQueryWitness]
    have hpos : 1 ≤ (singleQueryWitness hN ⟨0, by omega⟩ ∩ singleQueryWitness hN u).card :=
      Finset.card_pos.mpr ⟨_, h0_mem⟩
    exact_mod_cast hpos
  linarith

/-- The $1$-bit indicator encoding of `{0, 1}` preserves the exact binary-inner-product ranking
of query `0` with respect to `{0, 1}`. -/
private lemma preservesTopKInnerProduct_oneBit {N : ℕ} (hN : 2 ≤ N) :
    PreservesTopKInnerProduct (⟨0, by omega⟩ : Fin N)
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N))
      (fun v (_ : Fin 1) ↦ decide (v.val = 0 ∨ v.val = 1)) := by
  rw [preservesTopKInnerProduct_iff]
  intro u hu w hw
  have hw_not : ¬ (w.val = 0 ∨ w.val = 1) := by
    rintro (h0 | h1)
    · exact hw (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
    · exact hw (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h1)))
  have hu_or : u.val = 0 ∨ u.val = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [binaryCodeInner_def, binaryCodeInner_def]
  simp [hw_not, hu_or]

/-- Prefix embedding `{0, ..., L - 2} ↪ Fin (3 * L + k + 1)`. -/
private def generalKPrefixEmb (k L : ℕ) (hL : 2 ≤ L) :
    Fin (L - 1) ↪ Fin (3 * L + k + 1) :=
  ⟨fun x ↦ ⟨x.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Tight-gap prefix embedding `{0, ..., L - 3} ↪ Fin (3 * L + k + 1)`. -/
private def generalKTightPrefixEmb (k L : ℕ) (hL : 2 ≤ L) :
    Fin (L - 2) ↪ Fin (3 * L + k + 1) :=
  ⟨fun x ↦ ⟨x.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Shifted embedding `{0, ..., 2 * L - 1} ↪ Fin (3 * L + k + 1)` starting at `L + k + 1`. -/
private def generalKShiftEmb (k L : ℕ) :
    Fin (2 * L) ↪ Fin (3 * L + k + 1) :=
  ⟨fun x ↦ ⟨L + k + 1 + x.val, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega)⟩

/-- Uniform-size-`L` injective witness assignment on
`Fin k ⊕ Unit ⊕ {S : Finset (Fin (2 * L)) // S.card = L}` into `Fin (3 * L + k + 1)` with exact
overlap gap `Δ = 1` for query `Sum.inl 0` and top-`k` neighborhood `Sum.inl '' univ`. -/
private def generalKWitness (k L : ℕ) (hL : 2 ≤ L) :
    Fin k ⊕ Unit ⊕ {S : Finset (Fin (2 * L)) // S.card = L} → Finset (Fin (3 * L + k + 1))
  | Sum.inl i =>
      insert ⟨(L - 1) + i.val, by omega⟩ (Finset.univ.map (generalKPrefixEmb k L hL))
  | Sum.inr (Sum.inl ()) =>
      if k = 1 then
        insert ⟨L + k, by omega⟩ (Finset.univ.map (generalKPrefixEmb k L hL))
      else
        insert ⟨L + k - 1, by omega⟩
          (insert ⟨L + k, by omega⟩ (Finset.univ.map (generalKTightPrefixEmb k L hL)))
  | Sum.inr (Sum.inr S) =>
      S.1.map (generalKShiftEmb k L)

private lemma mem_generalKPrefixEmb_map {k L : ℕ} (hL : 2 ≤ L) (x : Fin (3 * L + k + 1)) :
    x ∈ Finset.univ.map (generalKPrefixEmb k L hL) ↔ x.val < L - 1 := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, generalKPrefixEmb, Fin.ext_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩

private lemma mem_generalKTightPrefixEmb_map {k L : ℕ} (hL : 2 ≤ L) (x : Fin (3 * L + k + 1)) :
    x ∈ Finset.univ.map (generalKTightPrefixEmb k L hL) ↔ x.val < L - 2 := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, generalKTightPrefixEmb, Fin.ext_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩

private lemma generalKWitness_card {k L : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L)
    (v : Fin k ⊕ Unit ⊕ {S : Finset (Fin (2 * L)) // S.card = L}) :
    (generalKWitness k L hL v).card = L := by
  rcases v with i | ⟨⟨⟩ | S⟩
  · simp only [generalKWitness]
    have hnot : (⟨(L - 1) + i.val, by omega⟩ : Fin (3 * L + k + 1)) ∉
        Finset.univ.map (generalKPrefixEmb k L hL) := by
      rw [mem_generalKPrefixEmb_map hL]
      dsimp only
      omega
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  · simp only [generalKWitness]
    split_ifs with hk1
    · have hnot : (⟨L + k, by omega⟩ : Fin (3 * L + k + 1)) ∉
          Finset.univ.map (generalKPrefixEmb k L hL) := by
        rw [mem_generalKPrefixEmb_map hL]
        dsimp only
        omega
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    · have hnot2 : (⟨L + k, by omega⟩ : Fin (3 * L + k + 1)) ∉
          Finset.univ.map (generalKTightPrefixEmb k L hL) := by
        rw [mem_generalKTightPrefixEmb_map hL]
        dsimp only
        omega
      have hnot1 : (⟨L + k - 1, by omega⟩ : Fin (3 * L + k + 1)) ∉
          insert ⟨L + k, by omega⟩ (Finset.univ.map (generalKTightPrefixEmb k L hL)) := by
        rw [Finset.mem_insert, mem_generalKTightPrefixEmb_map hL, Fin.ext_iff]
        dsimp only
        omega
      rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
  · simp only [generalKWitness, Finset.card_map, S.2]

private lemma generalKWitness_injective {k L : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L) :
    Function.Injective (generalKWitness k L hL) := by
  have hmem_tight : (⟨L + k, by omega⟩ : Fin (3 * L + k + 1)) ∈
      generalKWitness k L hL (Sum.inr (Sum.inl ())) := by
    simp only [generalKWitness]
    split_ifs <;> simp
  have hnot_inl : ∀ i : Fin k, (⟨L + k, by omega⟩ : Fin (3 * L + k + 1)) ∉
      generalKWitness k L hL (Sum.inl i) := by
    intro i hmem
    simp only [generalKWitness, Finset.mem_insert, mem_generalKPrefixEmb_map hL,
      Fin.ext_iff] at hmem
    omega
  have hge_inr : ∀ (S : {S : Finset (Fin (2 * L)) // S.card = L}) (x : Fin (3 * L + k + 1)),
      x ∈ generalKWitness k L hL (Sum.inr (Sum.inr S)) → L + k + 1 ≤ x.val := by
    intro S x hx
    simp only [generalKWitness, Finset.mem_map, generalKShiftEmb] at hx
    rcases hx with ⟨y, _, rfl⟩
    change L + k + 1 ≤ L + k + 1 + y.val
    omega
  intro u v huv
  rcases u with i | ⟨⟨⟩ | S₁⟩ <;> rcases v with j | ⟨⟨⟩ | S₂⟩
  · have hmem : (⟨(L - 1) + i.val, by omega⟩ : Fin (3 * L + k + 1)) ∈
        generalKWitness k L hL (Sum.inl j) := by
      rw [← huv]
      simp [generalKWitness]
    simp only [generalKWitness, Finset.mem_insert, mem_generalKPrefixEmb_map hL,
      Fin.ext_iff] at hmem
    exact congrArg Sum.inl (Fin.ext (by omega))
  · exfalso
    exact hnot_inl i (huv ▸ hmem_tight)
  · exfalso
    have h0 : (⟨0, by omega⟩ : Fin (3 * L + k + 1)) ∈ generalKWitness k L hL (Sum.inl i) := by
      simp only [generalKWitness, Finset.mem_insert, mem_generalKPrefixEmb_map hL]
      exact Or.inr (by omega)
    have hge := hge_inr S₂ _ (huv ▸ h0)
    dsimp only at hge
    omega
  · exfalso
    exact hnot_inl j (huv.symm ▸ hmem_tight)
  · rfl
  · exfalso
    have hge := hge_inr S₂ _ (huv ▸ hmem_tight)
    dsimp only at hge
    omega
  · exfalso
    have h0 : (⟨0, by omega⟩ : Fin (3 * L + k + 1)) ∈ generalKWitness k L hL (Sum.inl j) := by
      simp only [generalKWitness, Finset.mem_insert, mem_generalKPrefixEmb_map hL]
      exact Or.inr (by omega)
    have hge := hge_inr S₁ _ (huv.symm ▸ h0)
    dsimp only at hge
    omega
  · exfalso
    have hge := hge_inr S₁ _ (huv.symm ▸ hmem_tight)
    dsimp only at hge
    omega
  · simp only [generalKWitness] at huv
    exact congrArg (fun S ↦ Sum.inr (Sum.inr S))
      (Subtype.ext (Finset.map_injective (generalKShiftEmb k L) huv))

private lemma mem_generalKWitness_query {k L : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L)
    (x : Fin (3 * L + k + 1)) :
    x ∈ generalKWitness k L hL (Sum.inl ⟨0, hk⟩) ↔ x.val < L := by
  simp only [generalKWitness, Finset.mem_insert, mem_generalKPrefixEmb_map hL, Fin.ext_iff]
  omega

private lemma witnessOverlapReal_generalK_inl {k L : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L) (i : Fin k) :
    witnessOverlapReal (generalKWitness k L hL) (Sum.inl ⟨0, hk⟩) (Sum.inl i) =
      if i.val = 0 then (L : ℝ) else ((L - 1 : ℕ) : ℝ) := by
  split_ifs with hi0
  · have hi : i = ⟨0, hk⟩ := Fin.ext hi0
    rw [hi, witnessOverlapReal_self, generalKWitness_card hk hL]
  · rw [witnessOverlapReal_def]
    have hinter : generalKWitness k L hL (Sum.inl ⟨0, hk⟩) ∩ generalKWitness k L hL (Sum.inl i) =
        Finset.univ.map (generalKPrefixEmb k L hL) := by
      ext x
      rw [Finset.mem_inter, mem_generalKWitness_query hk hL, mem_generalKPrefixEmb_map hL]
      simp only [generalKWitness, Finset.mem_insert, mem_generalKPrefixEmb_map hL, Fin.ext_iff]
      omega
    rw [hinter, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma witnessOverlapReal_generalK_tight {k L : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L) :
    witnessOverlapReal (generalKWitness k L hL) (Sum.inl ⟨0, hk⟩) (Sum.inr (Sum.inl ())) =
      if k = 1 then ((L - 1 : ℕ) : ℝ) else ((L - 2 : ℕ) : ℝ) := by
  rw [witnessOverlapReal_def]
  split_ifs with hk1
  · have hinter : generalKWitness k L hL (Sum.inl ⟨0, hk⟩) ∩
        generalKWitness k L hL (Sum.inr (Sum.inl ())) =
        Finset.univ.map (generalKPrefixEmb k L hL) := by
      ext x
      rw [Finset.mem_inter, mem_generalKWitness_query hk hL, mem_generalKPrefixEmb_map hL]
      simp only [generalKWitness, hk1, ↓reduceIte, Finset.mem_insert,
        mem_generalKPrefixEmb_map hL, Fin.ext_iff]
      omega
    rw [hinter, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hinter : generalKWitness k L hL (Sum.inl ⟨0, hk⟩) ∩
        generalKWitness k L hL (Sum.inr (Sum.inl ())) =
        Finset.univ.map (generalKTightPrefixEmb k L hL) := by
      ext x
      rw [Finset.mem_inter, mem_generalKWitness_query hk hL, mem_generalKTightPrefixEmb_map hL]
      simp only [generalKWitness, hk1, ↓reduceIte, Finset.mem_insert,
        mem_generalKTightPrefixEmb_map hL, Fin.ext_iff]
      omega
    rw [hinter, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma witnessOverlapReal_generalK_inr {k L : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L)
    (S : {S : Finset (Fin (2 * L)) // S.card = L}) :
    witnessOverlapReal (generalKWitness k L hL) (Sum.inl ⟨0, hk⟩) (Sum.inr (Sum.inr S)) = 0 := by
  rw [witnessOverlapReal_def]
  have hinter : generalKWitness k L hL (Sum.inl ⟨0, hk⟩) ∩
      generalKWitness k L hL (Sum.inr (Sum.inr S)) = ∅ := by
    ext x
    rw [Finset.mem_inter, mem_generalKWitness_query hk hL]
    simp only [generalKWitness, Finset.mem_map, generalKShiftEmb, Finset.notMem_empty,
      iff_false, not_and, not_exists]
    intro hx y _ hy
    have hv : L + k + 1 + y.val = x.val := congrArg Fin.val hy
    omega
  rw [hinter, Finset.card_empty, Nat.cast_zero]

private lemma hasOverlapGap_generalKWitness {k L : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L) :
    HasOverlapGap (generalKWitness k L hL) (Sum.inl ⟨0, hk⟩)
      (Finset.univ.image Sum.inl) 1 ∧
      ∃ u ∈ (Finset.univ.image Sum.inl :
        Finset (Fin k ⊕ Unit ⊕ {S : Finset (Fin (2 * L)) // S.card = L})),
        ∃ w ∉ (Finset.univ.image Sum.inl :
          Finset (Fin k ⊕ Unit ⊕ {S : Finset (Fin (2 * L)) // S.card = L})),
          witnessOverlapReal (generalKWitness k L hL) (Sum.inl ⟨0, hk⟩) u -
            witnessOverlapReal (generalKWitness k L hL) (Sum.inl ⟨0, hk⟩) w = 1 := by
  have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hL2 : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by
    rw [Nat.cast_sub hL, Nat.cast_ofNat]
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have htight_not_mem : (Sum.inr (Sum.inl ()) :
      Fin k ⊕ Unit ⊕ {S : Finset (Fin (2 * L)) // S.card = L}) ∉ Finset.univ.image Sum.inl := by
    simp
  constructor
  · rw [hasOverlapGap_iff]
    refine ⟨zero_lt_one, fun u hu w hw ↦ ?_⟩
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    have hw_not_inl : ∀ j : Fin k, w ≠ Sum.inl j := fun j hj ↦
      hw (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
    rcases w with j | ⟨⟨⟩ | S⟩
    · exact (hw_not_inl j rfl).elim
    · rw [witnessOverlapReal_generalK_inl hk hL i, witnessOverlapReal_generalK_tight hk hL]
      by_cases hk1 : k = 1
      · have hi0 : i.val = 0 := by omega
        simp only [hi0, hk1, ↓reduceIte, hL1]
        linarith
      · simp only [hk1, ↓reduceIte, hL1, hL2]
        split_ifs <;> linarith
    · rw [witnessOverlapReal_generalK_inl hk hL i, witnessOverlapReal_generalK_inr hk hL S]
      split_ifs
      · linarith
      · rw [hL1]
        linarith
  · by_cases hk1 : k = 1
    · refine ⟨Sum.inl ⟨0, hk⟩, Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩,
        Sum.inr (Sum.inl ()), htight_not_mem, ?_⟩
      rw [witnessOverlapReal_generalK_inl hk hL ⟨0, hk⟩, witnessOverlapReal_generalK_tight hk hL]
      simp only [hk1, ↓reduceIte, hL1]
      linarith
    · have hk2 : 1 < k := by omega
      refine ⟨Sum.inl ⟨1, hk2⟩, Finset.mem_image.mpr ⟨⟨1, hk2⟩, Finset.mem_univ _, rfl⟩,
        Sum.inr (Sum.inl ()), htight_not_mem, ?_⟩
      rw [witnessOverlapReal_generalK_inl hk hL ⟨1, hk2⟩, witnessOverlapReal_generalK_tight hk hL]
      simp only [hk1, ↓reduceIte, one_ne_zero, hL1, hL2]
      linarith

end Helpers

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- **Standing-hypothesis non-vacuity**: there exists a concrete non-degenerate finite witness
space of $6$ concepts with pairwise distinct size-$2$ witness sets in `Fin 4` and a deterministic
$4$-bit REWA encoding (`α = 1, β = 0`) such that every query satisfies the overlap gap condition
with gap `Δ = 1` and exact binary-inner-product top-$1$ ranking preservation. -/
theorem exists_rewa_overlap_gap_nonvacuity :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (W : V → Finset (Fin 4)) (B : V → Fin 4 → Bool),
      Fintype.card V = 6 ∧
      Function.Injective W ∧
      (∀ v : V, (W v).card = 2) ∧
      IsREWAEncoding W (PMF.pure B) 1 0 ∧
      (∀ q : V, HasOverlapGap W q {q} 1 ∧ PreservesTopKInnerProduct q {q} B) := by
  let V : Type := {S : Finset (Fin 4) // S.card = 2}
  let W : V → Finset (Fin 4) := Subtype.val
  let B : V → Fin 4 → Bool := fun v i ↦ decide (i ∈ W v)
  refine ⟨V, inferInstance, inferInstance, W, B, ?_, Subtype.val_injective, fun v ↦ v.2, ?_, ?_⟩
  · have hcard : Fintype.card V = (4 : ℕ).choose 2 := card_uniform_witness_type 4 2
    rw [hcard]
    decide
  · rw [← indicatorREWAEncoder_def]
    exact isREWAEncoding_indicatorREWAEncoder W
  · intro q
    have hgap : HasOverlapGap W q {q} 1 := hasOverlapGap_uniform_singleton W rfl q
    exact ⟨hgap, indicatorREWAEncoder_preservesTopKInnerProduct W hgap⟩

end NonVacuity

/-! ### Refutations of Universal Optimality and No Free Lunch Lower Bounds -/

section Refutations

/-- **Refutation of the no-free-lunch lower bound under normalized gap**: for every constant
`c > 0`, there exist `L ≥ 2`, a finite concept space `V` with `2^L ≤ |V|`, an injective
uniform-size-`L` witness assignment `W : V → Finset (Fin (2 * L))`, and a deterministic
`(2 * L)`-bit REWA encoding (`α = 1, β = 0`) preserving every query's exact top-$1$ inner-product
ranking under overlap gap `Δ = 1` (normalized gap `ρ = 1 / L`), yet strictly beating the claimed
lower bound `c * (log |V| / ρ^2)`. -/
theorem refute_cor8_2_no_free_lunch_normalized {c : ℝ} (hc : 0 < c) :
    ∃ (L : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (W : V → Finset (Fin (2 * L))) (B : V → Fin (2 * L) → Bool),
      2 ≤ L ∧
      2 ^ L ≤ Fintype.card V ∧
      Function.Injective W ∧
      (∀ v : V, (W v).card = L) ∧
      IsREWAEncoding W (PMF.pure B) 1 0 ∧
      (∀ q : V, HasOverlapGap W q {q} 1 ∧ PreservesTopKInnerProduct q {q} B) ∧
      ((2 * L : ℕ) : ℝ) < c * (Real.log (Fintype.card V : ℝ) / ((1 : ℝ) / (L : ℝ)) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hclog2 : 0 < c * Real.log 2 := mul_pos hc hlog2
  let L : ℕ := max 2 (Nat.ceil (2 / (c * Real.log 2)) + 1)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_gt : 2 / (c * Real.log 2) < (L : ℝ) := by
    have h1 : (Nat.ceil (2 / (c * Real.log 2)) + 1 : ℕ) ≤ L := le_max_right _ _
    have h2 : 2 / (c * Real.log 2) ≤ (Nat.ceil (2 / (c * Real.log 2)) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (2 / (c * Real.log 2)) : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast h1
    linarith
  let V : Type := {S : Finset (Fin (2 * L)) // S.card = L}
  let W : V → Finset (Fin (2 * L)) := Subtype.val
  let B : V → Fin (2 * L) → Bool := fun v i ↦ decide (i ∈ W v)
  have hcard : 2 ^ L ≤ Fintype.card V := by
    rw [card_uniform_witness_type]
    exact two_pow_le_central_choose L
  refine ⟨L, V, inferInstance, inferInstance, W, B, hL2, hcard, Subtype.val_injective,
    fun v ↦ v.2, ?_, ?_, ?_⟩
  · rw [← indicatorREWAEncoder_def]
    exact isREWAEncoding_indicatorREWAEncoder W
  · intro q
    have hgap : HasOverlapGap W q {q} 1 := hasOverlapGap_uniform_singleton W rfl q
    exact ⟨hgap, indicatorREWAEncoder_preservesTopKInnerProduct W hgap⟩
  · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hcard_real : (2 : ℝ) ^ L ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    have hlog_le : (L : ℝ) * Real.log 2 ≤ Real.log (Fintype.card V : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hpow_pos hcard_real
    have hdiv : Real.log (Fintype.card V : ℝ) / ((1 : ℝ) / (L : ℝ)) ^ 2 =
        (L : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) := by
      field_simp
    rw [hdiv]
    have hL_ge_one : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hstep1 : 2 < (L : ℝ) * (c * Real.log 2) := (div_lt_iff₀ hclog2).mp hL_gt
    have hstep2 : 2 < c * Real.log 2 * (L : ℝ) ^ 2 := by nlinarith
    have hstep3 : ((2 * L : ℕ) : ℝ) < c * ((L : ℝ) ^ 2 * ((L : ℝ) * Real.log 2)) := by
      push_cast
      nlinarith
    have hstep4 : c * ((L : ℝ) ^ 2 * ((L : ℝ) * Real.log 2)) ≤
        c * ((L : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)) hc.le
    linarith

/-- **Refutation of the optimality lower bound under normalized gap**: for every constant `c > 0`
and failure tolerance `δ ∈ (0, 1)`, there exist `L ≥ 2`, a finite concept space `V` with
`2^L ≤ |V|`, an injective uniform-size-`L` witness assignment `W : V → Finset (Fin (2 * L))`, and
a deterministic `(2 * L)`-bit REWA encoding (`α = 1, β = 0`) preserving every query's exact
top-$1$ inner-product ranking (error probability `0 ≤ δ`), yet using strictly fewer than
`c * (L^2 / 1^2) * log (|V| / δ)` bits. -/
theorem refute_thm8_1_normalized_gap_rewa {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (L : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (W : V → Finset (Fin (2 * L))) (B : V → Fin (2 * L) → Bool),
      2 ≤ L ∧
      2 ^ L ≤ Fintype.card V ∧
      Function.Injective W ∧
      (∀ v : V, (W v).card = L) ∧
      IsREWAEncoding W (PMF.pure B) 1 0 ∧
      (∀ q : V, HasOverlapGap W q {q} 1 ∧ PreservesTopKInnerProduct q {q} B) ∧
      ((2 * L : ℕ) : ℝ) <
        c * ((L : ℝ) ^ 2 / (1 : ℝ) ^ 2) * Real.log ((Fintype.card V : ℝ) / δ) := by
  obtain ⟨L, V, hFin, hDec, W, B, hL2, hcard, hinj, hsz, hREWA, hpres, hlt⟩ :=
    refute_cor8_2_no_free_lunch_normalized hc
  refine ⟨L, V, hFin, hDec, W, B, hL2, hcard, hinj, hsz, hREWA, hpres, ?_⟩
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have hpow : 0 < 2 ^ L := by positivity
    exact_mod_cast lt_of_lt_of_le hpow hcard
  have hdiv_ge : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog_le : Real.log (Fintype.card V : ℝ) ≤ Real.log ((Fintype.card V : ℝ) / δ) :=
    Real.log_le_log hcard_pos hdiv_ge
  have hrewrite : c * (Real.log (Fintype.card V : ℝ) / ((1 : ℝ) / (L : ℝ)) ^ 2) =
      c * ((L : ℝ) ^ 2 / (1 : ℝ) ^ 2) * Real.log (Fintype.card V : ℝ) := by
    field_simp
  rw [hrewrite] at hlt
  have hcoef_nonneg : 0 ≤ c * ((L : ℝ) ^ 2 / (1 : ℝ) ^ 2) := by positivity
  exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hlog_le hcoef_nonneg)

/-- **Refutation of the optimality lower bound under raw gap as `δ → 0+`**: for every constant
`c > 0`, on the fixed $6$-concept uniform-size-$2$ witness space with a deterministic $4$-bit
REWA encoding (`α = 1, β = 0`) achieving error probability `0`, there exists `δ ∈ (0, 1/2)` such
that `4 < c * (1 / 1^2) * log (|V| / δ)`. -/
theorem refute_thm8_1_raw_gap_delta_small {c : ℝ} (hc : 0 < c) :
    ∃ (δ : ℝ) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (W : V → Finset (Fin 4)) (B : V → Fin 4 → Bool),
      0 < δ ∧ δ < 1 / 2 ∧
      Fintype.card V = 6 ∧
      Function.Injective W ∧
      (∀ v : V, (W v).card = 2) ∧
      IsREWAEncoding W (PMF.pure B) 1 0 ∧
      (∀ q : V, HasOverlapGap W q {q} 1 ∧ PreservesTopKInnerProduct q {q} B) ∧
      (4 : ℝ) < c * (1 / (1 : ℝ) ^ 2) * Real.log ((Fintype.card V : ℝ) / δ) := by
  obtain ⟨V, hFin, hDec, W, B, hcard, hinj, hsz, hREWA, hpres⟩ :=
    exists_rewa_overlap_gap_nonvacuity
  let δ : ℝ := min (1 / 4) (Real.exp (-(5 / c)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδhalf : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, V, hFin, hDec, W, B, hδ0, hδhalf, hcard, hinj, hsz, hREWA, hpres, ?_⟩
  have hδ_le : δ ≤ Real.exp (-(5 / c)) := min_le_right _ _
  have hexp_le : Real.exp (5 / c) ≤ (6 : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    calc
      Real.exp (5 / c) * δ ≤ Real.exp (5 / c) * Real.exp (-(5 / c)) :=
        mul_le_mul_of_nonneg_left hδ_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ 6 := by norm_num
  have hlog_ge : 5 / c ≤ Real.log ((6 : ℝ) / δ) := by
    rw [← Real.log_exp (5 / c)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  rw [hcard]
  have hmul : 5 ≤ c * Real.log ((6 : ℝ) / δ) := by
    have h := mul_le_mul_of_nonneg_left hlog_ge hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at h
  norm_num
  linarith

/-- **Refutation of the optimality lower bound for a single query with a $1$-bit encoding**: for
every constant `c > 0`, failure tolerance `δ ∈ (0, 1)`, and threshold `N₀ : ℕ`, there exist
`N ≥ max N₀ 2`, an injective witness assignment `W : Fin N → Finset (Fin (N + 1))`, and a
deterministic $1$-bit encoding `B : Fin N → Fin 1 → Bool` satisfying `HasOverlapGap` with raw gap
`Δ = 1` and exact binary-inner-product preservation for query `0`'s neighborhood `{0, 1}`, yet
`1 < c * (1 / 1^2) * log (N / δ)`. -/
theorem refute_thm8_1_single_query_one_bit {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N₀ : ℕ) :
    ∃ (N : ℕ) (hN : 2 ≤ N) (W : Fin N → Finset (Fin (N + 1))) (B : Fin N → Fin 1 → Bool),
      N₀ ≤ N ∧
      Function.Injective W ∧
      HasOverlapGap W ⟨0, by omega⟩ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) 1 ∧
      PreservesTopKInnerProduct ⟨0, by omega⟩
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) B ∧
      (1 : ℝ) < c * (1 / (1 : ℝ) ^ 2) * Real.log ((N : ℝ) / δ) := by
  let N : ℕ := max N₀ (max 2 (Nat.ceil (Real.exp (2 / c)) + 1))
  have hN0 : N₀ ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_gt : Real.exp (2 / c) < (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp (2 / c)) + 1 : ℕ) ≤ N :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : Real.exp (2 / c) ≤ (Nat.ceil (Real.exp (2 / c)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (2 / c)) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  refine ⟨N, hN2, singleQueryWitness hN2, fun v _ ↦ decide (v.val = 0 ∨ v.val = 1), hN0,
    singleQueryWitness_injective hN2, hasOverlapGap_singleQueryWitness hN2,
    preservesTopKInnerProduct_oneBit hN2, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hN_gt
  have hdiv_ge : (N : ℝ) ≤ (N : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hexp_lt : Real.exp (2 / c) < (N : ℝ) / δ := lt_of_lt_of_le hN_gt hdiv_ge
  have hlog_gt : 2 / c < Real.log ((N : ℝ) / δ) := by
    rw [← Real.log_exp (2 / c)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hmul : 2 < c * Real.log ((N : ℝ) / δ) := by
    have h := mul_lt_mul_of_pos_left hlog_gt hc
    rwa [mul_div_cancel₀ _ hc.ne'] at h
  norm_num
  linarith

/-- **Refutation of the no-free-lunch lower bound under raw gap**: for every constant `c > 0`,
both (a) an injective witness family with a $1$-bit exact-inner-product encoding and (b) a
uniform-size-$1$ witness family with a $2$-bit deterministic REWA encoding satisfy
`HasOverlapGap` with gap `Δ = 1` and exact binary-inner-product ranking preservation while
strictly beating `c * (log N / 1^2)`. -/
theorem refute_cor8_2_no_free_lunch_raw_gap {c : ℝ} (hc : 0 < c) :
    (∃ (N : ℕ) (hN : 2 ≤ N) (W : Fin N → Finset (Fin (N + 1))) (B : Fin N → Fin 1 → Bool),
      Function.Injective W ∧
      HasOverlapGap W ⟨0, by omega⟩ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) 1 ∧
      PreservesTopKInnerProduct ⟨0, by omega⟩
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) B ∧
      (1 : ℝ) < c * (Real.log (N : ℝ) / (1 : ℝ) ^ 2)) ∧
    (∃ (N : ℕ) (hN : 2 ≤ N) (W : Fin N → Finset (Fin 2)) (B : Fin N → Fin 2 → Bool),
      (∀ v : Fin N, (W v).card = 1) ∧
      IsREWAEncoding W (PMF.pure B) 1 0 ∧
      HasOverlapGap W ⟨0, by omega⟩ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) 1 ∧
      PreservesTopKInnerProduct ⟨0, by omega⟩
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) B ∧
      (2 : ℝ) < c * (Real.log (N : ℝ) / (1 : ℝ) ^ 2)) := by
  let N : ℕ := max 2 (Nat.ceil (Real.exp (3 / c)) + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN_gt : Real.exp (3 / c) < (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp (3 / c)) + 1 : ℕ) ≤ N := le_max_right _ _
    have h2 : Real.exp (3 / c) ≤ (Nat.ceil (Real.exp (3 / c)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (3 / c)) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hlog_gt : 3 / c < Real.log (N : ℝ) := by
    rw [← Real.log_exp (3 / c)]
    exact Real.log_lt_log (Real.exp_pos _) hN_gt
  have hmul : 3 < c * (Real.log (N : ℝ) / (1 : ℝ) ^ 2) := by
    have h := mul_lt_mul_of_pos_left hlog_gt hc
    rw [mul_div_cancel₀ _ hc.ne'] at h
    simpa using h
  refine ⟨⟨N, hN2, singleQueryWitness hN2, fun v _ ↦ decide (v.val = 0 ∨ v.val = 1),
    singleQueryWitness_injective hN2, hasOverlapGap_singleQueryWitness hN2,
    preservesTopKInnerProduct_oneBit hN2, by linarith⟩, ?_⟩
  let W : Fin N → Finset (Fin 2) := fun v ↦
    if v.val = 0 ∨ v.val = 1 then {(0 : Fin 2)} else {(1 : Fin 2)}
  let B : Fin N → Fin 2 → Bool := fun v i ↦ decide (i ∈ W v)
  have hgap :
      HasOverlapGap W ⟨0, by omega⟩ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) 1 := by
    rw [hasOverlapGap_iff]
    refine ⟨zero_lt_one, fun u hu w hw ↦ ?_⟩
    have hw_not : ¬ (w.val = 0 ∨ w.val = 1) := by
      rintro (h0 | h1)
      · exact hw (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
      · exact hw (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h1)))
    have hu_or : u.val = 0 ∨ u.val = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hW0 : W ⟨0, by omega⟩ = {(0 : Fin 2)} := by simp [W]
    have hWu : W u = {(0 : Fin 2)} := by simp [W, hu_or]
    have hWw : W w = {(1 : Fin 2)} := by simp [W, hw_not]
    rw [witnessOverlapReal_def, witnessOverlapReal_def, hW0, hWu, hWw, Finset.inter_self,
      Finset.card_singleton]
    have hdisj : ({(0 : Fin 2)} : Finset (Fin 2)) ∩ {(1 : Fin 2)} = ∅ := by decide
    rw [hdisj, Finset.card_empty]
    norm_num
  refine ⟨N, hN2, W, B, fun v ↦ ?_, ?_, hgap,
    indicatorREWAEncoder_preservesTopKInnerProduct W hgap, by linarith⟩
  · dsimp only [W]
    split_ifs <;> simp
  · rw [← indicatorREWAEncoder_def]
    exact isREWAEncoding_indicatorREWAEncoder W

/-- **All-queries `⌈log₂ |V|⌉`-bit exact reconstruction**: for any finite concept space `V` and
any witness assignment `W : V → Finset Ω`, there exist an injective binary encoding
`B : V → Fin (Nat.clog 2 (Fintype.card V)) → Bool` and a binary decoder `dec` recovering every
pairwise witness overlap `witnessOverlapReal W u v` exactly—using only `⌈log₂ |V|⌉` bits,
completely independent of any overlap gap `Δ`, witness size `L`, or failure tolerance `δ`. -/
theorem exists_clog_injective_encoding_all_queries {V Ω : Type*} [Fintype V] [DecidableEq Ω]
    (W : V → Finset Ω) :
    ∃ (B : V → Fin (Nat.clog 2 (Fintype.card V)) → Bool)
      (dec : (Fin (Nat.clog 2 (Fintype.card V)) → Bool) →
        (Fin (Nat.clog 2 (Fintype.card V)) → Bool) → ℝ),
      Function.Injective B ∧
      ∀ u v : V, dec (B u) (B v) = witnessOverlapReal W u v := by
  classical
  have hcard_le : Fintype.card V ≤ Fintype.card (Fin (Nat.clog 2 (Fintype.card V)) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) (Fintype.card V)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  by_cases hV : Nonempty V
  · refine ⟨e, fun b₁ b₂ ↦ witnessOverlapReal W (Function.invFun e b₁) (Function.invFun e b₂),
      e.injective, fun u v ↦ ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun e.injective u, Function.leftInverse_invFun e.injective v]
  · refine ⟨e, fun _ _ ↦ 0, e.injective, fun u _ ↦ (hV ⟨u⟩).elim⟩

/-- **General-$k$ randomized REWA refutation of Theorem 8.1**: for every neighborhood size `k ≥ 1`,
constant `c > 0`, and failure tolerance `δ ∈ (0, 1)`, there exist `L ≥ 2`, a finite concept space
`V` with `2^L ≤ |V|`, an injective uniform-size-`L` witness assignment
`W : V → Finset (Fin (3 * L + k + 1))`, a query `q ∈ Nk` with `Nk.card = k` and exact overlap gap
`Δ = 1` (attained with equality by a neighbor/non-neighbor pair), and a randomized REWA encoder
distribution `B : PMF (V → Fin (3 * L + k + 1) → Bool)` (`α = 1, β = 0`) achieving top-$k$
inner-product ranking preservation with probability `1 ≥ 1 - δ`, yet strictly beating the claimed
lower bound `c * (L^2 / 1^2) * log (|V| / δ)`. -/
theorem refute_thm8_1_randomized_topK_rewa {k : ℕ} (hk : 1 ≤ k) {c δ : ℝ} (hc : 0 < c)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (L : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (W : V → Finset (Fin (3 * L + k + 1))) (q : V) (Nk : Finset V)
      (B : PMF (V → Fin (3 * L + k + 1) → Bool)),
      2 ≤ L ∧
      2 ^ L ≤ Fintype.card V ∧
      Nk.card = k ∧
      q ∈ Nk ∧
      Function.Injective W ∧
      (∀ v : V, (W v).card = L) ∧
      IsREWAEncoding W B 1 0 ∧
      HasOverlapGap W q Nk 1 ∧
      (∃ u ∈ Nk, ∃ w ∉ Nk, witnessOverlapReal W q u - witnessOverlapReal W q w = 1) ∧
      B.toMeasure.real {f | PreservesTopKInnerProduct q Nk f} = 1 ∧
      1 - δ ≤ B.toMeasure.real {f | PreservesTopKInnerProduct q Nk f} ∧
      ((3 * L + k + 1 : ℕ) : ℝ) <
        c * ((L : ℝ) ^ 2 / (1 : ℝ) ^ 2) * Real.log ((Fintype.card V : ℝ) / δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hclog2 : 0 < c * Real.log 2 := mul_pos hc hlog2
  let L : ℕ := max (max 2 k) (Nat.ceil (5 / (c * Real.log 2)) + 1)
  have hL2 : 2 ≤ L := (le_max_left 2 k).trans (le_max_left _ _)
  have hLk : k ≤ L := (le_max_right 2 k).trans (le_max_left _ _)
  have hL_gt : 5 / (c * Real.log 2) < (L : ℝ) := by
    have h1 : (Nat.ceil (5 / (c * Real.log 2)) + 1 : ℕ) ≤ L := le_max_right _ _
    have h2 : 5 / (c * Real.log 2) ≤ (Nat.ceil (5 / (c * Real.log 2)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (5 / (c * Real.log 2)) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
    linarith
  let V : Type := Fin k ⊕ Unit ⊕ {S : Finset (Fin (2 * L)) // S.card = L}
  let W : V → Finset (Fin (3 * L + k + 1)) := generalKWitness k L hL2
  let q : V := Sum.inl ⟨0, hk⟩
  let Nk : Finset V := Finset.univ.image Sum.inl
  let B : PMF (V → Fin (3 * L + k + 1) → Bool) := indicatorREWAEncoder W
  have hcard : 2 ^ L ≤ Fintype.card V := by
    have hVcard : Fintype.card V = k + (1 + (2 * L).choose L) := by
      simp only [V, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
        card_uniform_witness_type]
    have hpow := two_pow_le_central_choose L
    omega
  have hNk_card : Nk.card = k := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hq_mem : q ∈ Nk := Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩
  have ⟨hgap, htight⟩ := hasOverlapGap_generalKWitness hk hL2
  have hprob : B.toMeasure.real {f | PreservesTopKInnerProduct q Nk f} = 1 := by
    dsimp only [B]
    rw [indicatorREWAEncoder_def]
    exact toMeasure_real_preservesTopKInnerProduct_pure
      (indicatorREWAEncoder_preservesTopKInnerProduct W hgap)
  refine ⟨L, V, inferInstance, inferInstance, W, q, Nk, B, hL2, hcard, hNk_card, hq_mem,
    generalKWitness_injective hk hL2, generalKWitness_card hk hL2,
    isREWAEncoding_indicatorREWAEncoder W, hgap, htight, hprob, by linarith, ?_⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hcard_real : (2 : ℝ) ^ L ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := lt_of_lt_of_le hpow_pos hcard_real
  have hdiv_ge : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog_le : (L : ℝ) * Real.log 2 ≤ Real.log ((Fintype.card V : ℝ) / δ) := by
    calc
      (L : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ L) := (Real.log_pow 2 L).symm
      _ ≤ Real.log (Fintype.card V : ℝ) := Real.log_le_log hpow_pos hcard_real
      _ ≤ Real.log ((Fintype.card V : ℝ) / δ) := Real.log_le_log hcard_pos hdiv_ge
  have hbits_le : ((3 * L + k + 1 : ℕ) : ℝ) ≤ 5 * (L : ℝ) := by
    have hnat : 3 * L + k + 1 ≤ 5 * L := by omega
    exact_mod_cast hnat
  have hL_ge_one : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hstep1 : 5 < (L : ℝ) * (c * Real.log 2) := (div_lt_iff₀ hclog2).mp hL_gt
  have hstep2 : 5 < c * Real.log 2 * (L : ℝ) ^ 2 := by nlinarith
  have hstep3 : 5 * (L : ℝ) < c * ((L : ℝ) ^ 2 / (1 : ℝ) ^ 2) * ((L : ℝ) * Real.log 2) := by
    have hcoef : c * ((L : ℝ) ^ 2 / (1 : ℝ) ^ 2) * ((L : ℝ) * Real.log 2) =
        (c * Real.log 2 * (L : ℝ) ^ 2) * (L : ℝ) := by ring
    rw [hcoef]
    nlinarith
  have hcoef_nonneg : 0 ≤ c * ((L : ℝ) ^ 2 / (1 : ℝ) ^ 2) := by positivity
  have hstep4 : c * ((L : ℝ) ^ 2 / (1 : ℝ) ^ 2) * ((L : ℝ) * Real.log 2) ≤
      c * ((L : ℝ) ^ 2 / (1 : ℝ) ^ 2) * Real.log ((Fintype.card V : ℝ) / δ) :=
    mul_le_mul_of_nonneg_left hlog_le hcoef_nonneg
  linarith

/-- **Arbitrary-decoder refutation of Theorem 8.1**: for every `k ≥ 1`, `N ≥ k`, `c > 0`,
`δ ∈ (0, 1)`, and any top-$k$ neighborhood map
`topK : Fin N → {S : Finset (Fin N) // S.card = k}`, one can encode the top-$k$ subset index
directly in `m = Nat.clog 2 (N.choose k)` bits with a general decoder
`dec : (Fin m → Bool) → {S : Finset (Fin N) // S.card = k}` achieving exact all-query recovery
with probability `1 ≥ 1 - δ`, completely independent of any gap `Δ > 0` or tolerance `δ`: the
bit count `m` strictly beats `c * (1 / Δ^2) * log (N / δ)` for all sufficiently small `Δ > 0`,
and for every fixed `Δ > 0` strictly beats `c * (1 / Δ^2) * log (N / δ')` for sufficiently small
`δ' ∈ (0, δ)`. -/
theorem refute_thm8_1_arbitrary_decoder {k N : ℕ} (hk : 1 ≤ k) (hNk : k ≤ N) {c δ : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (topK : Fin N → {S : Finset (Fin N) // S.card = k}) :
    ∃ (B : PMF (Fin N → Fin (Nat.clog 2 (N.choose k)) → Bool))
      (dec : (Fin (Nat.clog 2 (N.choose k)) → Bool) → {S : Finset (Fin N) // S.card = k}),
      B.toMeasure.real {f | ∀ q : Fin N, dec (f q) = topK q} = 1 ∧
      1 - δ ≤ B.toMeasure.real {f | ∀ q : Fin N, dec (f q) = topK q} ∧
      (∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δ₀ →
        (Nat.clog 2 (N.choose k) : ℝ) < c * (1 / Δ ^ 2) * Real.log ((N : ℝ) / δ)) ∧
      (∀ Δ : ℝ, 0 < Δ → ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧
        (Nat.clog 2 (N.choose k) : ℝ) < c * (1 / Δ ^ 2) * Real.log ((N : ℝ) / δ')) := by
  classical
  let m : ℕ := Nat.clog 2 (N.choose k)
  have hcard_le : Fintype.card {S : Finset (Fin N) // S.card = k} ≤
      Fintype.card (Fin m → Bool) := by
    rw [card_uniform_witness_type, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) (N.choose k)
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  have hne : Nonempty {S : Finset (Fin N) // S.card = k} :=
    Fintype.card_pos_iff.mp (by rw [card_uniform_witness_type]; exact Nat.choose_pos hNk)
  let dec : (Fin m → Bool) → {S : Finset (Fin N) // S.card = k} := Function.invFun code
  let b : Fin N → Fin m → Bool := fun q ↦ code (topK q)
  have hdec : ∀ q : Fin N, dec (b q) = topK q :=
    fun q ↦ Function.leftInverse_invFun code.injective (topK q)
  have hprob : (PMF.pure b).toMeasure.real {f | ∀ q : Fin N, dec (f q) = topK q} = 1 := by
    rw [PMF.toMeasure_pure, MeasureTheory.Measure.dirac_real_apply_of_mem hdec]
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge_one
  refine ⟨PMF.pure b, dec, hprob, by linarith, ?_, ?_⟩
  · have hratio_gt : (1 : ℝ) < (N : ℝ) / δ := by
      rw [one_lt_div hδ0]
      linarith
    have hlog_pos : 0 < Real.log ((N : ℝ) / δ) := Real.log_pos hratio_gt
    have hA_pos : 0 < c * Real.log ((N : ℝ) / δ) := mul_pos hc hlog_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let Δ₀ : ℝ := min 1 ((c * Real.log ((N : ℝ) / δ)) / ((m : ℝ) + 1))
    have hΔ₀_pos : 0 < Δ₀ := lt_min zero_lt_one (div_pos hA_pos hm_pos)
    refine ⟨Δ₀, hΔ₀_pos, fun Δ hΔ0 hΔle ↦ ?_⟩
    have hΔ_le_one : Δ ≤ 1 := hΔle.trans (min_le_left _ _)
    have hΔ_le_rhs : Δ ≤ (c * Real.log ((N : ℝ) / δ)) / ((m : ℝ) + 1) :=
      hΔle.trans (min_le_right _ _)
    have hsq_le : Δ ^ 2 ≤ Δ := by nlinarith
    have hsq_le_rhs : Δ ^ 2 ≤ (c * Real.log ((N : ℝ) / δ)) / ((m : ℝ) + 1) :=
      hsq_le.trans hΔ_le_rhs
    have hmul : ((m : ℝ) + 1) * Δ ^ 2 ≤ c * Real.log ((N : ℝ) / δ) := by
      rwa [le_div_iff₀ hm_pos, mul_comm] at hsq_le_rhs
    have hdiv_ge : (m : ℝ) + 1 ≤ (c * Real.log ((N : ℝ) / δ)) / Δ ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hΔ0)).mpr hmul
    have hrw : c * (1 / Δ ^ 2) * Real.log ((N : ℝ) / δ) =
        (c * Real.log ((N : ℝ) / δ)) / Δ ^ 2 := by ring
    rw [hrw]
    linarith
  · intro Δ hΔ0
    let K : ℝ := c * (1 / Δ ^ 2)
    have hK_pos : 0 < K := by positivity
    let δ' : ℝ := min (δ / 2) ((N : ℝ) * Real.exp (-(((m : ℝ) + 1) / K)))
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (mul_pos hN_pos (Real.exp_pos _))
    have hδ'_lt : δ' < δ := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨δ', hδ'_pos, hδ'_lt, ?_⟩
    have hδ'_le : δ' ≤ (N : ℝ) * Real.exp (-(((m : ℝ) + 1) / K)) := min_le_right _ _
    have hexp_le : Real.exp (((m : ℝ) + 1) / K) ≤ (N : ℝ) / δ' := by
      rw [le_div_iff₀ hδ'_pos]
      calc
        Real.exp (((m : ℝ) + 1) / K) * δ'
          ≤ Real.exp (((m : ℝ) + 1) / K) * ((N : ℝ) * Real.exp (-(((m : ℝ) + 1) / K))) :=
            mul_le_mul_of_nonneg_left hδ'_le (Real.exp_pos _).le
        _ = (N : ℝ) * (Real.exp (((m : ℝ) + 1) / K) * Real.exp (-(((m : ℝ) + 1) / K))) := by ring
        _ = (N : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hlog_ge : ((m : ℝ) + 1) / K ≤ Real.log ((N : ℝ) / δ') := by
      rw [← Real.log_exp (((m : ℝ) + 1) / K)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hmul : (m : ℝ) + 1 ≤ K * Real.log ((N : ℝ) / δ') := by
      have h := mul_le_mul_of_nonneg_left hlog_ge hK_pos.le
      rwa [mul_div_cancel₀ _ hK_pos.ne'] at h
    dsimp only [K] at hmul
    linarith

end Refutations

end Papers.arxiv_2512_00378
