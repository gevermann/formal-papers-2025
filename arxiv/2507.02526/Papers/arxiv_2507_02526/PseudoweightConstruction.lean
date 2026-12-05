module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.SubgraphPredicates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Pseudoweight and Antinegasymmetric Subgraphs

Rational symbol and tuple pseudoweight in $\mathbb{Q}$, complementarity under negated reversal, and
the resulting antinegasymmetric degree-balanced spanning subdigraphs of $B_k(n - 1)$
(`arXiv:2507.02526v1`, Chris J. Mitchell and Peter R. Wild, *New orientable sequences*, Lean with
standard axioms):

1. **Rational pseudoweight (`symbolPseudoweight`, `pseudoweight`, `doublePseudoweight`)**:
   maps $0 \in \mathbb{Z}_k$ to $k / 2$ and nonzero residues to their canonical integer value,
   satisfying $w^*(-\mathbf{u}^R) = nk - w^*(\mathbf{u})$ (`pseudoweight_neg_reverseWord`),
   `consWord`/`snocWord` additivity, and bounds $n \le w^*(\mathbf{u}) \le n(k - 1)$.
2. **Pseudoweight subgraphs (`pseudoweightSubgraph`)**:
   the spanning subdigraph $E$ of $B_k(n - 1)$ consisting of $n$-tuples with $w^*(\mathbf{u}) <
   nk / 2$ is antinegasymmetric (`isAntinegasymmetricSubgraph_pseudoweightSubgraph`) and
   degree-balanced (`isBalanced_pseudoweightSubgraph`).
3. **Level-set enumeration (`pseudoweightCount`)**:
   $r_{k, n, s}$ vanishes outside $[n, n(k - 1)]$ and yields $|E| = (k^n - r_{k, n, nk/2}) / 2$
   (`arcCount_pseudoweightSubgraph`, `pseudoweightSubgraph_corollary`).

## Main declarations

- `symbolPseudoweight`, `symbolPseudoweight_neg`, `pseudoweight`, `doublePseudoweight`,
  `pseudoweight_eq_doublePseudoweight_div_two`, `pseudoweight_neg_reverseWord`,
  `pseudoweight_consWord`, `pseudoweight_snocWord`, `natCast_le_pseudoweight`,
  `pseudoweight_le_mul_sub_one`, `pseudoweight_const_one`, `pseudoweight_example_zmod3`
- `pseudoweightSubgraph`, `isAntinegasymmetricSubgraph_pseudoweightSubgraph`,
  `isBalanced_pseudoweightSubgraph`, `pseudoweightSubgraph_antinegasymmetric_and_balanced`
- `pseudoweightCount`, `pseudoweightCount_eq_card_filter`, `pseudoweightCount_eq_zero_of_lt`,
  `pseudoweightCount_eq_zero_of_gt`, `two_mul_arcCount_pseudoweightSubgraph`,
  `arcCount_pseudoweightSubgraph`, `pseudoweightSubgraph_corollary`

## Source correspondence

Formalizes Section 5.3 (`\label{definition:pseudoweight}`, Definition 5.6, Theorem 5.7,
Definition 5.8,
Corollary 5.9, lines 1216–1282) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Rational Pseudoweight and Antinegasymmetric Subgraphs (`Section 5.3`) -/

section Pseudoweight

/-- Rational symbol pseudoweight `f : ZMod k → ℚ`, mapping `0` to `k / 2` and any nonzero residue
`u` to its canonical representative `u.val ∈ {1, ..., k - 1}`. -/
def symbolPseudoweight (k : ℕ) (u : ZMod k) : ℚ :=
  if u = 0 then (k : ℚ) / 2 else (u.val : ℚ)

lemma symbolPseudoweight_def (k : ℕ) (u : ZMod k) :
    symbolPseudoweight k u = if u = 0 then (k : ℚ) / 2 else (u.val : ℚ) := rfl

@[simp, grind =] theorem symbolPseudoweight_zero (k : ℕ) :
    symbolPseudoweight k 0 = (k : ℚ) / 2 := by
  simp [symbolPseudoweight_def]

/-- Evaluation of `symbolPseudoweight` at a nonzero residue `u : ZMod k`. -/
theorem symbolPseudoweight_of_ne_zero {k : ℕ} {u : ZMod k} (hu : u ≠ 0) :
    symbolPseudoweight k u = (u.val : ℚ) := by
  simp [symbolPseudoweight_def, hu]

/-- For `2 ≤ k`, `symbolPseudoweight k 1 = 1`. -/
theorem symbolPseudoweight_one {k : ℕ} (hk : 2 ≤ k) :
    symbolPseudoweight k 1 = 1 := by
  have : Fact (1 < k) := ⟨by omega⟩
  rw [symbolPseudoweight_of_ne_zero one_ne_zero, ZMod.val_one, Nat.cast_one]

/-- For `2 ≤ k`, every symbol `u : ZMod k` has pseudoweight at least `1`. -/
theorem one_le_symbolPseudoweight {k : ℕ} (hk : 2 ≤ k) (u : ZMod k) :
    1 ≤ symbolPseudoweight k u := by
  have : NeZero k := ⟨by omega⟩
  have hk_rat : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  by_cases hu : u = 0
  · subst hu; rw [symbolPseudoweight_zero]; linarith
  · rw [symbolPseudoweight_of_ne_zero hu]
    have hpos : 1 ≤ u.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero u).mp hu)
    exact_mod_cast hpos

/-- For `2 ≤ k`, every symbol `u : ZMod k` has pseudoweight at most `k - 1`. -/
theorem symbolPseudoweight_le_sub_one {k : ℕ} (hk : 2 ≤ k) (u : ZMod k) :
    symbolPseudoweight k u ≤ (k : ℚ) - 1 := by
  have : NeZero k := ⟨by omega⟩
  have hk_rat : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  by_cases hu : u = 0
  · subst hu; rw [symbolPseudoweight_zero]; linarith
  · rw [symbolPseudoweight_of_ne_zero hu]
    have hlt : u.val + 1 ≤ k := ZMod.val_lt u
    have hlt_rat : (u.val : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hlt
    linarith

/-- Negation complementarity of `symbolPseudoweight`: for `2 ≤ k`, `f(-u) = k - f(u)`. -/
theorem symbolPseudoweight_neg {k : ℕ} (hk : 2 ≤ k) (u : ZMod k) :
    symbolPseudoweight k (-u) = (k : ℚ) - symbolPseudoweight k u := by
  have : NeZero k := ⟨by omega⟩
  by_cases hu : u = 0
  · subst hu; simp only [neg_zero, symbolPseudoweight_zero]; ring
  · have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
    have hle : u.val ≤ k := (ZMod.val_lt u).le
    rw [symbolPseudoweight_of_ne_zero hnu, symbolPseudoweight_of_ne_zero hu, ZMod.neg_val]
    simp only [hu, ↓reduceIte, Nat.cast_sub hle]

/-- The rational pseudoweight `w*(u) = ∑_{i = 0}^{n - 1} f(u_i)` of a word `u : Fin n → ZMod k`. -/
def pseudoweight (k : ℕ) {n : ℕ} (u : Fin n → ZMod k) : ℚ :=
  ∑ i : Fin n, symbolPseudoweight k (u i)

lemma pseudoweight_def (k : ℕ) {n : ℕ} (u : Fin n → ZMod k) :
    pseudoweight k u = ∑ i : Fin n, symbolPseudoweight k (u i) := rfl

/-- Integer-valued doubled pseudoweight `2 * w*(u)` for kernel-decidable computations. -/
def doublePseudoweight (k : ℕ) {n : ℕ} (u : Fin n → ZMod k) : ℕ :=
  ((List.finRange n).map (fun i ↦ if u i = 0 then k else 2 * (u i).val)).sum

/-- Relation `pseudoweight k u = doublePseudoweight k u / 2` in `ℚ`. -/
theorem pseudoweight_eq_doublePseudoweight_div_two (k : ℕ) {n : ℕ} (u : Fin n → ZMod k) :
    pseudoweight k u = (doublePseudoweight k u : ℚ) / 2 := by
  have hsym : ∀ x : ZMod k, symbolPseudoweight k x =
      ((if x = 0 then k else 2 * x.val : ℕ) : ℚ) / 2 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · simp only [symbolPseudoweight_of_ne_zero hx, hx, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      ring
  rw [pseudoweight_def, doublePseudoweight, Fin.sum_univ_def]
  induction (List.finRange n) with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih, hsym (u a)]; ring

@[simp] theorem pseudoweight_zero_len (k : ℕ) (u : Fin 0 → ZMod k) :
    pseudoweight k u = 0 := by
  simp [pseudoweight_def]

@[simp, grind =] theorem pseudoweight_reverseWord (k : ℕ) {n : ℕ} (u : Fin n → ZMod k) :
    pseudoweight k (reverseWord u) = pseudoweight k u := by
  rw [pseudoweight_def, pseudoweight_def]
  exact Equiv.sum_comp Fin.revPerm (fun i ↦ symbolPseudoweight k (u i))

/-- Pointwise negation complements `pseudoweight` with respect to `n * k` (`2 ≤ k`). -/
theorem pseudoweight_neg {k n : ℕ} (hk : 2 ≤ k) (u : Fin n → ZMod k) :
    pseudoweight k (-u) = (n : ℚ) * k - pseudoweight k u := by
  simp only [pseudoweight_def, Pi.neg_apply, symbolPseudoweight_neg hk, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Negated reversal complementarity: for `2 ≤ k`, `w*(-u^R) = n * k - w*(u)`. -/
theorem pseudoweight_neg_reverseWord {k n : ℕ} (hk : 2 ≤ k) (u : Fin n → ZMod k) :
    pseudoweight k (-reverseWord u) = (n : ℚ) * k - pseudoweight k u := by
  rw [pseudoweight_neg hk, pseudoweight_reverseWord]

/-- Additivity of `pseudoweight` under `consWord` (`1 ≤ n`). -/
theorem pseudoweight_consWord {k n : ℕ} (hn : 1 ≤ n) (s : ZMod k) (y : Fin (n - 1) → ZMod k) :
    pseudoweight k (consWord s y) = symbolPseudoweight k s + pseudoweight k y := by
  rcases n with _ | d
  · omega
  · rw [pseudoweight_def, Fin.sum_univ_succ, consWord_zero]
    congr 1

/-- Additivity of `pseudoweight` under `snocWord` (`1 ≤ n`). -/
theorem pseudoweight_snocWord {k n : ℕ} (hn : 1 ≤ n) (x : Fin (n - 1) → ZMod k) (t : ZMod k) :
    pseudoweight k (snocWord x t) = pseudoweight k x + symbolPseudoweight k t := by
  rcases n with _ | d
  · omega
  · rw [pseudoweight_def, Fin.sum_univ_castSucc]
    congr 1
    · rw [pseudoweight_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change symbolPseudoweight k (snocWord x t ⟨i.1, by omega⟩) = symbolPseudoweight k (x i)
      rw [snocWord_mk_of_lt x t i.1 i.2]; rfl
    · change symbolPseudoweight k (snocWord x t ⟨(d + 1) - 1, by omega⟩) = symbolPseudoweight k t
      rw [snocWord_last (by omega)]

/-- Lower bound `n ≤ pseudoweight k u` for `2 ≤ k`. -/
theorem natCast_le_pseudoweight {k n : ℕ} (hk : 2 ≤ k) (u : Fin n → ZMod k) :
    (n : ℚ) ≤ pseudoweight k u := by
  rw [pseudoweight_def]
  calc (n : ℚ) = ∑ _ : Fin n, (1 : ℚ) := by simp
    _ ≤ ∑ i : Fin n, symbolPseudoweight k (u i) :=
      Finset.sum_le_sum fun i _ ↦ one_le_symbolPseudoweight hk (u i)

/-- Upper bound `pseudoweight k u ≤ n * (k - 1)` for `2 ≤ k`. -/
theorem pseudoweight_le_mul_sub_one {k n : ℕ} (hk : 2 ≤ k) (u : Fin n → ZMod k) :
    pseudoweight k u ≤ (n : ℚ) * ((k : ℚ) - 1) := by
  rw [pseudoweight_def]
  calc ∑ i : Fin n, symbolPseudoweight k (u i)
      ≤ ∑ _ : Fin n, ((k : ℚ) - 1) :=
        Finset.sum_le_sum fun i _ ↦ symbolPseudoweight_le_sub_one hk (u i)
    _ = (n : ℚ) * ((k : ℚ) - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The all-ones tuple `(1, ..., 1) : Fin n → ZMod k` has pseudoweight `n` (`2 ≤ k`). -/
theorem pseudoweight_const_one {k n : ℕ} (hk : 2 ≤ k) :
    pseudoweight k (fun _ : Fin n ↦ (1 : ZMod k)) = (n : ℚ) := by
  simp [pseudoweight_def, symbolPseudoweight_one hk]

/-- Sanity check on `ZMod 3`: the `4`-tuple `(0, 1, 1, 2)` has rational pseudoweight `11 / 2`. -/
theorem pseudoweight_example_zmod3 :
    pseudoweight 3 (![0, 1, 1, 2] : Fin 4 → ZMod 3) = 11 / 2 := by
  rw [pseudoweight_eq_doublePseudoweight_div_two]
  have hd : doublePseudoweight 3 (![0, 1, 1, 2] : Fin 4 → ZMod 3) = 11 := by decide
  rw [hd]; norm_num

/-- Spanning subdigraph of `B_k(n - 1)` whose directed arcs correspond to `n`-tuples
`u : Fin n → ZMod k` with rational pseudoweight strictly less than `n * k / 2`. -/
def pseudoweightSubgraph (k n : ℕ) : Digraph (Fin (n - 1) → ZMod k) :=
  wordSubdigraph k n (fun u ↦ pseudoweight k u < (n : ℚ) * k / 2)

lemma pseudoweightSubgraph_def (k n : ℕ) :
    pseudoweightSubgraph k n =
      wordSubdigraph k n (fun u ↦ pseudoweight k u < (n : ℚ) * k / 2) := rfl

@[simp, grind =] theorem pseudoweightSubgraph_adj (k n : ℕ) (x y : Fin (n - 1) → ZMod k) :
    (pseudoweightSubgraph k n).Adj x y ↔
      ∃ u : Fin n → ZMod k,
        pseudoweight k u < (n : ℚ) * k / 2 ∧ wordPrefix u = x ∧ wordSuffix u = y := .rfl

/-- Decidability of adjacency in `pseudoweightSubgraph k n` for `[NeZero k]`. -/
instance instDecidableRelPseudoweightSubgraphAdj {k n : ℕ} [NeZero k] :
    DecidableRel (pseudoweightSubgraph k n).Adj :=
  instDecidableRelWordSubdigraphAdj _

/-- `pseudoweightSubgraph k n` is a spanning subdigraph of `zmodDeBruijnDigraph k (n - 1)`. -/
theorem pseudoweightSubgraph_le_zmodDeBruijnDigraph (k n : ℕ) :
    pseudoweightSubgraph k n ≤ zmodDeBruijnDigraph k (n - 1) :=
  wordSubdigraph_le_zmodDeBruijnDigraph k n _

/-- For `2 ≤ k` and `2 ≤ n`, `pseudoweightSubgraph k n` is an antinegasymmetric subgraph of
`B_k(n - 1)`. -/
theorem isAntinegasymmetricSubgraph_pseudoweightSubgraph {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    IsAntinegasymmetricSubgraph k (n - 1) (pseudoweightSubgraph k n) := by
  rw [pseudoweightSubgraph_def, isAntinegasymmetricSubgraph_wordSubdigraph_iff hk hn]
  intro u hu hneg
  rw [pseudoweight_neg_reverseWord hk] at hneg
  linarith

/-- For `[NeZero k]` and `2 ≤ n`, every vertex of `pseudoweightSubgraph k n` has in-degree equal to
its out-degree. -/
theorem isBalanced_pseudoweightSubgraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (pseudoweightSubgraph k n).IsBalanced := by
  have hn1 : 1 ≤ n := by omega
  rw [Digraph.isBalanced_iff]; intro v
  rw [pseudoweightSubgraph_def, inDegree_wordSubdigraph hn, outDegree_wordSubdigraph hn]
  congr 1; ext s
  simp only [mem_filter, mem_univ, true_and, pseudoweight_consWord hn1, pseudoweight_snocWord hn1]
  rw [add_comm (pseudoweight k v)]

/-- For `3 ≤ k` and `2 ≤ n`, `pseudoweightSubgraph k n` is both antinegasymmetric in `B_k(n - 1)`
and degree-balanced. -/
theorem pseudoweightSubgraph_antinegasymmetric_and_balanced {k n : ℕ} [NeZero k]
    (hk : 3 ≤ k) (hn : 2 ≤ n) :
    IsAntinegasymmetricSubgraph k (n - 1) (pseudoweightSubgraph k n) ∧
      (pseudoweightSubgraph k n).IsBalanced :=
  ⟨isAntinegasymmetricSubgraph_pseudoweightSubgraph (by omega) hn,
    isBalanced_pseudoweightSubgraph hn⟩

/-- The level-set count `r_{k, n, s}`: the number of `n`-tuples `u : Fin n → ZMod k` of rational
pseudoweight exactly `s`. -/
noncomputable def pseudoweightCount (k n : ℕ) (s : ℚ) : ℕ :=
  Nat.card {u : Fin n → ZMod k // pseudoweight k u = s}

lemma pseudoweightCount_def (k n : ℕ) (s : ℚ) :
    pseudoweightCount k n s = Nat.card {u : Fin n → ZMod k // pseudoweight k u = s} := rfl

/-- Filter-cardinality expression for `pseudoweightCount k n s` when `[NeZero k]`. -/
theorem pseudoweightCount_eq_card_filter {k n : ℕ} [NeZero k] (s : ℚ) :
    pseudoweightCount k n s = #{u : Fin n → ZMod k | pseudoweight k u = s} := by
  rw [pseudoweightCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For `2 ≤ k` and `s < n`, no `k`-ary `n`-tuple has pseudoweight `s`, so
`pseudoweightCount k n s = 0`. -/
theorem pseudoweightCount_eq_zero_of_lt {k n : ℕ} (hk : 2 ≤ k) {s : ℚ} (hs : s < n) :
    pseudoweightCount k n s = 0 := by
  rw [pseudoweightCount_def, Nat.card_eq_zero]
  exact .inl ⟨fun ⟨u, hu⟩ ↦ by linarith [natCast_le_pseudoweight hk u]⟩

/-- For `2 ≤ k` and `n * (k - 1) < s`, no `k`-ary `n`-tuple has pseudoweight `s`, so
`pseudoweightCount k n s = 0`. -/
theorem pseudoweightCount_eq_zero_of_gt {k n : ℕ} (hk : 2 ≤ k) {s : ℚ}
    (hs : (n : ℚ) * ((k : ℚ) - 1) < s) :
    pseudoweightCount k n s = 0 := by
  rw [pseudoweightCount_def, Nat.card_eq_zero]
  exact .inl ⟨fun ⟨u, hu⟩ ↦ by linarith [pseudoweight_le_mul_sub_one hk u]⟩

/-- Complementarity identity `2 * |E| + r_{k, n, nk/2} = k ^ n` for the arc count of
`pseudoweightSubgraph k n` (`2 ≤ k`, `2 ≤ n`). -/
theorem two_mul_arcCount_pseudoweightSubgraph {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n) :
    2 * (pseudoweightSubgraph k n).arcCount + pseudoweightCount k n ((n : ℚ) * k / 2) = k ^ n := by
  let half : ℚ := (n : ℚ) * k / 2
  rw [pseudoweightSubgraph_def, arcCount_wordSubdigraph hn, pseudoweightCount_eq_card_filter]
  let A := univ.filter (fun u : Fin n → ZMod k ↦ pseudoweight k u < half)
  let B := univ.filter (fun u : Fin n → ZMod k ↦ pseudoweight k u = half)
  let C := univ.filter (fun u : Fin n → ZMod k ↦ half < pseudoweight k u)
  have hAC : #A = #C := by
    refine Finset.card_bij (fun u _ ↦ -reverseWord u) ?_ ?_ ?_
    · intro u hu; simp only [A, C, mem_filter, mem_univ, true_and] at hu ⊢
      rw [pseudoweight_neg_reverseWord hk]; dsimp [half] at hu ⊢; linarith
    · intro u₁ _ u₂ _ h
      have h' := congrArg (fun w ↦ reverseWord (-w)) h
      simpa using h'
    · intro v hv; simp only [C, mem_filter, mem_univ, true_and] at hv
      refine ⟨-reverseWord v, ?_, by simp⟩
      simp only [A, mem_filter, mem_univ, true_and, pseudoweight_neg_reverseWord hk]
      dsimp [half] at hv ⊢; linarith
  have hdisj_AB : Disjoint A B := Finset.disjoint_filter.mpr fun u _ hlt heq ↦ by linarith
  have hdisj_ABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun u hab hc ↦ by
    simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and] at hab hc
    rcases hab with h | h <;> linarith
  have huniv : (A ∪ B) ∪ C = univ := by
    ext u; simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy (pseudoweight k u) half with h | h | h
    exacts [.inl (.inl h), .inl (.inr h), .inr h]
  have htot : #A + #B + #C = k ^ n := by
    calc #A + #B + #C = #(A ∪ B) + #C := by rw [Finset.card_union_of_disjoint hdisj_AB]
      _ = #((A ∪ B) ∪ C) := (Finset.card_union_of_disjoint hdisj_ABC).symm
      _ = #(univ : Finset (Fin n → ZMod k)) := by rw [huniv]
      _ = k ^ n := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  change 2 * #A + #B = k ^ n
  omega

/-- Exact arc-count formula `|E| = (k ^ n - r_{k, n, nk/2}) / 2` for `pseudoweightSubgraph k n`
(`2 ≤ k`, `2 ≤ n`). -/
theorem arcCount_pseudoweightSubgraph {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (pseudoweightSubgraph k n).arcCount =
      (k ^ n - pseudoweightCount k n ((n : ℚ) * k / 2)) / 2 := by
  have h := two_mul_arcCount_pseudoweightSubgraph hk hn
  omega

/-- Combined properties of `pseudoweightSubgraph k n` for `3 ≤ k` and `2 ≤ n`: antinegasymmetry in
`B_k(n - 1)`, exact arc count `(k ^ n - r_{k, n, nk/2}) / 2`, and degree balance. -/
theorem pseudoweightSubgraph_corollary {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n) :
    IsAntinegasymmetricSubgraph k (n - 1) (pseudoweightSubgraph k n) ∧
      (pseudoweightSubgraph k n).arcCount =
        (k ^ n - pseudoweightCount k n ((n : ℚ) * k / 2)) / 2 ∧
      (pseudoweightSubgraph k n).IsBalanced :=
  ⟨isAntinegasymmetricSubgraph_pseudoweightSubgraph (by omega) hn,
    arcCount_pseudoweightSubgraph (by omega) hn,
    isBalanced_pseudoweightSubgraph hn⟩

end Pseudoweight

end Papers.arxiv_2507_02526
