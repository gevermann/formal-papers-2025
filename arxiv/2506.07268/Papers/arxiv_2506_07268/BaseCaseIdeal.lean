module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   Kuldeep S. Meel, "CNFs and DNFs with Exactly $k$ Solutions", arXiv:2506.07268,
   https://arxiv.org/abs/2506.07268, DOI: https://doi.org/10.4230/LIPIcs.SAT.2025.9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07268.LowerBound

/-!
# Base Case Ideal Construction

This module formalizes the ground set, bit-controlled set families, binary-representation
identities, and exact ideal-cardinality calculation from Section 4.4 and Appendix A.2 of
Chandran, Gajjala, and Meel (`arXiv:2506.07268`).

## Main declarations

- `Papers.arxiv_2506_07268.BaseGround`: The finite ground universe
  $[q^2] \sqcup \bigsqcup_{i,j \in [0,q-1]} [i]_{jq+i}$.
- `Papers.arxiv_2506_07268.baseBlockSet`, `Papers.arxiv_2506_07268.baseS`,
  `Papers.arxiv_2506_07268.baseT`, `Papers.arxiv_2506_07268.baseS'`,
  `Papers.arxiv_2506_07268.baseT'`: The bit-controlled families $F_{ij}$, $S_i$, $T_j$,
  $S'_i$, and $T'_j$.
- `Papers.arxiv_2506_07268.baseBlockSet_disjoint_baseAll`,
  `Papers.arxiv_2506_07268.baseBlockSet_disjoint_of_ne`,
  `Papers.arxiv_2506_07268.not_baseBlockSet_inter_nonempty_at_zero`,
  `Papers.arxiv_2506_07268.baseBlockSet_inter_nonempty_iff`,
  `Papers.arxiv_2506_07268.beta_add_sum_F1`, `Papers.arxiv_2506_07268.sum_F0_eq`,
  `Papers.arxiv_2506_07268.fij_beta_identity`: Disjointness and binary-expansion identities
  for $\beta < 2^{q^2}$ (Remarks 4.9–4.12 and Corollary 4.13).
- `Papers.arxiv_2506_07268.baseS_inter_baseT`, `Papers.arxiv_2506_07268.baseS_inter_baseS`,
  `Papers.arxiv_2506_07268.baseT_inter_baseT`,
  `Papers.arxiv_2506_07268.baseS_powerset_inter`,
  `Papers.arxiv_2506_07268.baseT_powerset_inter`,
  `Papers.arxiv_2506_07268.baseGenST_inf_eq_of_three_le`: Intersection identities
  (Observations 4.14–4.16).
- `Papers.arxiv_2506_07268.card_idealGen_baseST_sub`: Cardinality difference
  $|\mathbf{ID}(\mathcal{S} \cup \mathcal{T})| - |\mathbf{ID}(\mathcal{S}' \cup \mathcal{T}')|$
  (Observation 4.17).
- `Papers.arxiv_2506_07268.card_idealGen_baseST`: Exact cardinality of
  $\mathbf{ID}(\mathcal{S} \cup \mathcal{T})$ (Lemma 4.18).
- `Papers.arxiv_2506_07268.alpha_card_idealGen_baseST_le`: Upper bound
  $\alpha(|\mathbf{ID}(\mathcal{S} \cup \mathcal{T})|) \le 2q$ (Corollary 4.19).

## Source correspondence

- Section 4.4 (Remarks 4.9–4.12: , , ,
  ): `baseBlockSet_disjoint_baseAll`, `baseBlockSet_disjoint_of_ne`,
  `not_baseBlockSet_inter_nonempty_at_zero`, `baseBlockSet_inter_nonempty_iff`,
  `beta_add_sum_F1`, `sum_F0_eq`.
- Section 4.4 (Corollary 4.13: ): `fij_beta_identity`.
- Section 4.4 (Observation 4.14: ): `baseS_inter_baseT`.
- Section 4.4 (Observation 4.15: ): `baseS_inter_baseS`,
  `baseT_inter_baseT`, `baseS_powerset_inter`, `baseT_powerset_inter`.
- Section 4.4 (Observations 4.16–4.17: , ):
  `baseGenST_inf_eq_of_three_le`, `card_idealGen_baseST_sub`.
- Section 4.4 & Appendix A.2 (Lemma 4.18: ): `card_idealGen_baseST`.
- Section 4.4 (Corollary 4.19: ): `alpha_card_idealGen_baseST_le`.

## Formalization notes

- **Remark 4.10**: The converse direction fails at $i = 0$
  (`not_baseBlockSet_inter_nonempty_at_zero`) because $F_{0j} = [0]_{jq} = \emptyset$, holds
  sharply for $i \ge 1$ (`baseBlockSet_inter_nonempty_iff`), and the forward disjointness
  (`baseBlockSet_disjoint_of_ne`) holds unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2506_07268

section BaseCaseConstruction

/-! ### Ground Set and Bit-Encoded Families $F_{ij}$, $S_i$, $T_j$ -/

/-- Ground universe $[q^2] \sqcup \bigsqcup_{i,j \in \mathrm{Fin}\,q} [i]_{jq+i}$ for the
base-case ideal construction. -/
abbrev BaseGround (q : ℕ) : Type :=
  Fin (q ^ 2) ⊕ Σ p : Fin q × Fin q, Fin p.1.1

/-- The $[q^2]$ block inside `BaseGround q`. -/
def baseAll (q : ℕ) : Finset (BaseGround q) :=
  Finset.univ.image Sum.inl

/-- The $[jq]$ prefix block inside `BaseGround q` for $j \in \mathrm{Fin}\,q$. -/
def basePrefix (q : ℕ) (j : Fin q) : Finset (BaseGround q) :=
  (Finset.univ.filter fun x : Fin (q ^ 2) ↦ x.1 < j.1 * q).image Sum.inl

/-- The bit-controlled block $F_{ij}$: empty when the $(jq+i)$-th bit (0-indexed) of $\beta$
is $1$, and $[i]_{jq+i}$ when that bit is $0$. -/
def baseBlockSet (q β : ℕ) (i j : Fin q) : Finset (BaseGround q) :=
  if β.testBit (j.1 * q + i.1) then ∅
  else Finset.univ.image fun r : Fin i.1 ↦ Sum.inr ⟨(i, j), r⟩

/-- The generator $S'_i = [q^2]$. -/
def baseS' (q : ℕ) (_i : Fin q) : Finset (BaseGround q) :=
  baseAll q

/-- The generator $T'_j = [jq]$. -/
def baseT' (q : ℕ) (j : Fin q) : Finset (BaseGround q) :=
  basePrefix q j

/-- The generator $S_i = (\bigsqcup_{j=0}^{q-1} F_{ij}) \sqcup S'_i$. -/
def baseS (q β : ℕ) (i : Fin q) : Finset (BaseGround q) :=
  (Finset.univ.biUnion fun j : Fin q ↦ baseBlockSet q β i j) ∪ baseS' q i

/-- The generator $T_j = (\bigsqcup_{i=0}^{q-1} F_{ij}) \sqcup T'_j$. -/
def baseT (q β : ℕ) (j : Fin q) : Finset (BaseGround q) :=
  (Finset.univ.biUnion fun i : Fin q ↦ baseBlockSet q β i j) ∪ baseT' q j

@[simp]
lemma card_baseAll (q : ℕ) : (baseAll q).card = q ^ 2 := by
  rw [baseAll, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_fin]

lemma card_basePrefix (q : ℕ) (j : Fin q) : (basePrefix q j).card = j.1 * q := by
  rw [basePrefix, Finset.card_image_of_injective _ Sum.inl_injective]
  have hle : j.1 * q ≤ q ^ 2 := by
    have hj : j.1 + 1 ≤ q := j.2
    calc j.1 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
      _ = q ^ 2 := (sq q).symm
  have hbij : (Finset.univ.filter fun x : Fin (q ^ 2) ↦ x.1 < j.1 * q).card =
      (Finset.univ : Finset (Fin (j.1 * q))).card := by
    refine Finset.card_bij (fun (x : Fin (q ^ 2)) hx ↦
      ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      ext
      have hv := congrArg Fin.val h
      dsimp at hv
      exact hv
    · intro y _
      refine ⟨⟨y.1, Nat.lt_of_lt_of_le y.2 hle⟩, ?_, by ext; rfl⟩
      simp [y.2]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

lemma basePrefix_subset_baseAll (q : ℕ) (j : Fin q) : basePrefix q j ⊆ baseAll q := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

@[simp]
lemma card_baseBlockSet (q β : ℕ) (i j : Fin q) :
    (baseBlockSet q β i j).card = if β.testBit (j.1 * q + i.1) then 0 else i.1 := by
  unfold baseBlockSet
  split_ifs with hb
  · simp
  · have hinj : Function.Injective (fun r : Fin i.1 ↦ (Sum.inr ⟨(i, j), r⟩ : BaseGround q)) := by
      intro r₁ r₂ h
      cases h
      rfl
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **Remark 4.9**: Every $F_{ij}$ is disjoint from $[q^2]$. -/
lemma baseBlockSet_disjoint_baseAll (q β : ℕ) (i j : Fin q) :
    Disjoint (baseBlockSet q β i j) (baseAll q) := by
  rw [Finset.disjoint_left]
  intro x hx hall
  rcases Finset.mem_image.mp hall with ⟨a, _, rfl⟩
  unfold baseBlockSet at hx
  split_ifs at hx with hb
  · simp at hx
  · rcases Finset.mem_image.mp hx with ⟨r, _, h⟩
    cases h

/-- **Remark 4.10**: Distinct pairs $(i, j) \neq (i', j')$ yield disjoint
sets $F_{ij}$ and $F_{i'j'}$. -/
lemma baseBlockSet_disjoint_of_ne {q β : ℕ} {i j i' j' : Fin q} (hne : (i, j) ≠ (i', j')) :
    Disjoint (baseBlockSet q β i j) (baseBlockSet q β i' j') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  unfold baseBlockSet at hx hx'
  split_ifs at hx with hb1
  · simp at hx
  · split_ifs at hx' with hb2
    · simp at hx'
    · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      rcases Finset.mem_image.mp hx' with ⟨r', _, h⟩
      cases h
      exact hne rfl

/-- Counterexample to the converse direction of **Remark 4.10** at $i = 0$:
for $q = 1, \beta = 0, i = j = 0$, $F_{00} \in \mathcal{F}_1$ (bit $0$ of $0$ is `false`), yet
$F_{00} \cap F_{00} = \emptyset$. -/
theorem not_baseBlockSet_inter_nonempty_at_zero :
    ∃ (q β : ℕ) (i j : Fin q), ¬ β.testBit (j.1 * q + i.1) ∧
      ¬ (baseBlockSet q β i j ∩ baseBlockSet q β i j).Nonempty := by
  refine ⟨1, 0, 0, 0, by decide, ?_⟩
  simp [baseBlockSet]

/-- Sharp **Remark 4.10**: for $F_{ij}, F_{i'j'} \in \mathcal{F}_1$ with
$i \ge 1$, $F_{ij} \cap F_{i'j'} \neq \emptyset$ iff $i = i'$ and $j = j'$. -/
lemma baseBlockSet_inter_nonempty_iff {q β : ℕ} {i j i' j' : Fin q}
    (h1 : ¬ β.testBit (j.1 * q + i.1)) (h2 : ¬ β.testBit (j'.1 * q + i'.1)) (hi : 1 ≤ i.1) :
    (baseBlockSet q β i j ∩ baseBlockSet q β i' j').Nonempty ↔ i = i' ∧ j = j' := by
  constructor
  · intro hne
    by_contra hne_pair
    have hdisj : Disjoint (baseBlockSet q β i j) (baseBlockSet q β i' j') :=
      baseBlockSet_disjoint_of_ne (fun h ↦ hne_pair (Prod.ext_iff.mp h))
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hne hdisj
  · rintro ⟨rfl, rfl⟩
    refine ⟨Sum.inr ⟨(i, j), ⟨0, hi⟩⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · simp [baseBlockSet, h1]
    · simp [baseBlockSet, h2]

lemma card_baseS (q β : ℕ) (i : Fin q) :
    (baseS q β i).card = q ^ 2 + ∑ j : Fin q, (baseBlockSet q β i j).card := by
  unfold baseS baseS'
  have hdisj : Disjoint (Finset.univ.biUnion fun j : Fin q ↦ baseBlockSet q β i j) (baseAll q) := by
    rw [Finset.disjoint_biUnion_left]
    intro j _
    exact baseBlockSet_disjoint_baseAll q β i j
  rw [Finset.card_union_of_disjoint hdisj, card_baseAll, add_comm]
  congr 1
  refine Finset.card_biUnion ?_
  intro j₁ _ j₂ _ hj
  exact baseBlockSet_disjoint_of_ne (fun h ↦ hj (congrArg Prod.snd h))

lemma card_baseT (q β : ℕ) (j : Fin q) :
    (baseT q β j).card = j.1 * q + ∑ i : Fin q, (baseBlockSet q β i j).card := by
  unfold baseT baseT'
  have hdisj : Disjoint (Finset.univ.biUnion fun i : Fin q ↦ baseBlockSet q β i j)
      (basePrefix q j) := by
    rw [Finset.disjoint_biUnion_left]
    intro i _
    exact Disjoint.mono_right (basePrefix_subset_baseAll q j)
      (baseBlockSet_disjoint_baseAll q β i j)
  rw [Finset.card_union_of_disjoint hdisj, card_basePrefix, add_comm]
  congr 1
  refine Finset.card_biUnion ?_
  intro i₁ _ i₂ _ hi
  exact baseBlockSet_disjoint_of_ne (fun h ↦ hi (congrArg Prod.fst h))

/-- **Observation 4.14**: $S_i \cap T_j = [jq] \sqcup F_{ij}$. -/
lemma baseS_inter_baseT (q β : ℕ) (i j : Fin q) :
    baseS q β i ∩ baseT q β j = basePrefix q j ∪ baseBlockSet q β i j := by
  ext x
  simp only [baseS, baseT, baseS', baseT', Finset.mem_inter, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨(⟨j', hxj'⟩ | hxall), (⟨i', hxi'⟩ | hxpref)⟩
    · have heq : (i, j') = (i', j) := by
        by_contra hne
        exact Finset.disjoint_left.mp (baseBlockSet_disjoint_of_ne hne) hxj' hxi'
      have hj' : j' = j := congrArg Prod.snd heq
      subst hj'
      exact Or.inr hxj'
    · exact Or.inl hxpref
    · exact absurd hxall (Finset.disjoint_left.mp (baseBlockSet_disjoint_baseAll q β i' j) hxi')
    · exact Or.inl hxpref
  · rintro (hxpref | hxf)
    · exact ⟨Or.inr (basePrefix_subset_baseAll q j hxpref), Or.inr hxpref⟩
    · exact ⟨Or.inl ⟨j, hxf⟩, Or.inl ⟨i, hxf⟩⟩

lemma card_baseS_inter_baseT (q β : ℕ) (i j : Fin q) :
    (baseS q β i ∩ baseT q β j).card = j.1 * q + (baseBlockSet q β i j).card := by
  rw [baseS_inter_baseT, Finset.card_union_of_disjoint
    (Disjoint.mono_left (basePrefix_subset_baseAll q j)
      (baseBlockSet_disjoint_baseAll q β i j).symm),
    card_basePrefix]

/-! ### Binary Representation Identities for $\beta < 2^{q^2}$ -/

/-- Reconstructing any $n < 2^N$ from its $N$ lowest bits:
$\sum_{r=0}^{N-1} (\text{if } n.\mathrm{testBit}\,r \text{ then } 2^r \text{ else } 0) = n$. -/
lemma sum_testBit_two_pow : ∀ (N n : ℕ), n < 2 ^ N →
    ∑ r ∈ Finset.range N, (if n.testBit r then 2 ^ r else 0) = n
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  | N + 1, n, hn => by
    rw [Finset.sum_range_succ']
    simp only [Nat.testBit_zero, pow_zero]
    have hbit : ∀ r : ℕ, n.testBit (r + 1) = (n / 2).testBit r := by
      intro r
      simp [Nat.testBit_succ]
    have hpow : ∀ r : ℕ, 2 ^ (r + 1) = 2 * 2 ^ r := fun r ↦ by rw [pow_succ']
    have hsum_div :
        (∑ r ∈ Finset.range N, if n.testBit (r + 1) then 2 ^ (r + 1) else 0) =
          2 * ∑ r ∈ Finset.range N, if (n / 2).testBit r then 2 ^ r else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hbit, hpow]
      split_ifs <;> ring
    have hdiv_lt : n / 2 < 2 ^ N := by
      rw [pow_succ'] at hn
      omega
    rw [hsum_div, sum_testBit_two_pow N (n / 2) hdiv_lt]
    by_cases hodd : n % 2 = 1 <;> simp [hodd] <;> omega

/-- Sum of powers of two from $0$ to $N - 1$ equals $2^N - 1$. -/
lemma sum_range_two_pow (N : ℕ) : ∑ r ∈ Finset.range N, 2 ^ r = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have h1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    omega

/-- **Remark 4.11**:
$\beta + \sum_{F_{ij} \in \mathcal{F}_1} 2^{jq + |F_{ij}|} = 2^{q^2} - 1$. -/
lemma beta_add_sum_F1 {q β : ℕ} (hβ : β < 2 ^ (q ^ 2)) :
    β + ∑ p : Fin q × Fin q,
      (if β.testBit (p.2.1 * q + p.1.1) then 0 else 2 ^ (p.2.1 * q + p.1.1)) = 2 ^ (q ^ 2) - 1 := by
  have hbij :
      (∑ p : Fin q × Fin q,
        if β.testBit (p.2.1 * q + p.1.1) then 0 else 2 ^ (p.2.1 * q + p.1.1)) =
      ∑ r ∈ Finset.range (q ^ 2), if β.testBit r then 0 else 2 ^ r := by
    refine Finset.sum_bij (fun (p : Fin q × Fin q) _ ↦ p.2.1 * q + p.1.1) ?_ ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_range]
      have hp1 : p.1.1 < q := p.1.2
      have hp2 : p.2.1 + 1 ≤ q := p.2.2
      calc p.2.1 * q + p.1.1 < p.2.1 * q + q := by omega
        _ = (p.2.1 + 1) * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q hp2
        _ = q ^ 2 := (sq q).symm
    · intro p₁ _ p₂ _ heq
      have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 p₁.1)
      have h1 : p₁.1.1 = p₂.1.1 := by
        have hmod := congrArg (· % q) heq
        simp only [Nat.mul_add_mod_of_lt p₁.1.2, Nat.mul_add_mod_of_lt p₂.1.2] at hmod
        exact hmod
      have h2 : p₁.2.1 = p₂.2.1 := by
        rw [h1] at heq
        exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel heq)
      ext <;> assumption
    · intro r hr
      rw [Finset.mem_range] at hr
      have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
      have hdiv_lt : r / q < q := by
        rw [sq] at hr
        exact Nat.div_lt_of_lt_mul hr
      refine ⟨(⟨r % q, Nat.mod_lt r hq⟩, ⟨r / q, hdiv_lt⟩), Finset.mem_univ _, ?_⟩
      exact Nat.div_add_mod' r q
    · intro _ _
      rfl
  rw [hbij]
  have hβ_eq := sum_testBit_two_pow (q ^ 2) β hβ
  have htotal := sum_range_two_pow (q ^ 2)
  calc β + ∑ r ∈ Finset.range (q ^ 2), (if β.testBit r then 0 else 2 ^ r)
      = (∑ r ∈ Finset.range (q ^ 2), if β.testBit r then 2 ^ r else 0) +
          ∑ r ∈ Finset.range (q ^ 2), (if β.testBit r then 0 else 2 ^ r) := by rw [hβ_eq]
    _ = ∑ r ∈ Finset.range (q ^ 2),
          ((if β.testBit r then 2 ^ r else 0) + (if β.testBit r then 0 else 2 ^ r)) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ r ∈ Finset.range (q ^ 2), 2 ^ r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs <;> ring
    _ = 2 ^ (q ^ 2) - 1 := htotal

/-- **Remark 4.12**:
$\sum_{F_{ij} \in \mathcal{F}_0} 2^{jq + |F_{ij}|} = \sum_{F_{ij} \in \mathcal{F}_0} 2^{jq}$. -/
lemma sum_F0_eq (q β : ℕ) :
    ∑ p : Fin q × Fin q,
      (if β.testBit (p.2.1 * q + p.1.1) then 2 ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)
       else 0) =
    ∑ p : Fin q × Fin q,
      (if β.testBit (p.2.1 * q + p.1.1) then 2 ^ (p.2.1 * q) else 0) := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [card_baseBlockSet]
  split_ifs <;> simp

/-- **Corollary 4.13**:
$2^{q^2} - \sum_{i,j \in [0,q-1]} 2^{jq + |F_{ij}|} =
\beta + 1 - \sum_{F_{ij} \in \mathcal{F}_0} 2^{jq}$. -/
lemma fij_beta_identity {q β : ℕ} (hβ : β < 2 ^ (q ^ 2)) :
    (2 : ℤ) ^ (q ^ 2) -
      ∑ p : Fin q × Fin q, (2 : ℤ) ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card) =
    (β : ℤ) + 1 -
      ∑ p : Fin q × Fin q, if β.testBit (p.2.1 * q + p.1.1) then (2 : ℤ) ^ (p.2.1 * q) else 0 := by
  have hsplit :
      (∑ p : Fin q × Fin q, (2 : ℤ) ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)) =
      (∑ p : Fin q × Fin q,
        if β.testBit (p.2.1 * q + p.1.1) then (2 : ℤ) ^ (p.2.1 * q) else 0) +
      (∑ p : Fin q × Fin q,
        if β.testBit (p.2.1 * q + p.1.1) then 0 else (2 : ℤ) ^ (p.2.1 * q + p.1.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [card_baseBlockSet]
    split_ifs <;> simp
  have h1 : (β : ℤ) + ∑ p : Fin q × Fin q,
      (if β.testBit (p.2.1 * q + p.1.1) then (0 : ℤ) else (2 : ℤ) ^ (p.2.1 * q + p.1.1)) =
      (2 : ℤ) ^ (q ^ 2) - 1 := by
    have hnat := beta_add_sum_F1 hβ
    have hpos : 1 ≤ 2 ^ (q ^ 2) := Nat.one_le_two_pow
    have hz : ((β + ∑ p : Fin q × Fin q,
        if β.testBit (p.2.1 * q + p.1.1) then 0 else 2 ^ (p.2.1 * q + p.1.1) : ℕ) : ℤ) =
        ((2 ^ (q ^ 2) - 1 : ℕ) : ℤ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hpos] at hz
    exact hz
  linarith

/-! ### Exact Cardinality of $\mathbf{ID}(\mathcal{S} \cup \mathcal{T})$ -/

/-- Indexed generator family $\mathcal{S} \cup \mathcal{T}$ of size $2q$. -/
def baseGenST (q β : ℕ) : Fin (q + q) → Finset (BaseGround q) :=
  Fin.append (baseS q β) (baseT q β)

/-- Indexed reference family $\mathcal{S}' \cup \mathcal{T}'$ of size $2q$. -/
def baseGenST' (q : ℕ) : Fin (q + q) → Finset (BaseGround q) :=
  Fin.append (baseS' q) (baseT' q)

@[simp]
lemma baseGenST_castAdd (q β : ℕ) (i : Fin q) :
    baseGenST q β (Fin.castAdd q i) = baseS q β i := by
  simp only [baseGenST, Fin.append_left]

@[simp]
lemma baseGenST_addNat (q β : ℕ) (j : Fin q) :
    baseGenST q β (j.addNat q) = baseT q β j := by
  have h : j.addNat q = Fin.natAdd q j := Fin.ext (Nat.add_comm _ _)
  rw [h]
  simp only [baseGenST, Fin.append_right]

@[simp]
lemma baseGenST'_castAdd (q : ℕ) (i : Fin q) :
    baseGenST' q (Fin.castAdd q i) = baseS' q i := by
  simp only [baseGenST', Fin.append_left]

@[simp]
lemma baseGenST'_addNat (q : ℕ) (j : Fin q) :
    baseGenST' q (j.addNat q) = baseT' q j := by
  have h : j.addNat q = Fin.natAdd q j := Fin.ext (Nat.add_comm _ _)
  rw [h]
  simp only [baseGenST', Fin.append_right]

lemma baseGenST_inter_baseAll (q β : ℕ) (r : Fin (q + q)) :
    baseGenST q β r ∩ baseAll q = baseGenST' q r := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
  · simp only [baseGenST, baseGenST', Fin.append_left, baseS, baseS']
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hxj⟩ | hxall, hxall'⟩
      · exact hxall'
      · exact hxall
    · intro hxall
      exact ⟨Or.inr hxall, hxall⟩
  · simp only [baseGenST, baseGenST', Fin.append_right, baseT, baseT']
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hxi⟩ | hxpref, hxall⟩
      · exact False.elim (Finset.disjoint_left.mp (baseBlockSet_disjoint_baseAll q β i j) hxi hxall)
      · exact hxpref
    · intro hxpref
      exact ⟨Or.inr hxpref, basePrefix_subset_baseAll q j hxpref⟩

/-- **Observation 4.15**: Pairwise intersections within $\mathcal{S}$
or within $\mathcal{T}$ coincide with those of $\mathcal{S}'$ and $\mathcal{T}'$ and lie inside
$[q^2]$. -/
lemma baseS_inter_baseS {q β : ℕ} {i₁ i₂ : Fin q} (hne : i₁ ≠ i₂) :
    baseS q β i₁ ∩ baseS q β i₂ = baseAll q := by
  ext x
  simp only [baseS, baseS', Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j₁, h1⟩ | ha1, ⟨j₂, h2⟩ | ha2⟩
    · exact False.elim (Finset.disjoint_left.mp
        (baseBlockSet_disjoint_of_ne fun h ↦ hne (congrArg Prod.fst h)) h1 h2)
    · exact ha2
    · exact ha1
    · exact ha1
  · intro ha
    exact ⟨Or.inr ha, Or.inr ha⟩

lemma baseT_inter_baseT {q β : ℕ} {j₁ j₂ : Fin q} (hne : j₁ ≠ j₂) :
    baseT q β j₁ ∩ baseT q β j₂ = basePrefix q j₁ ∩ basePrefix q j₂ := by
  ext x
  simp only [baseT, baseT', Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i₁, h1⟩ | hp1, ⟨i₂, h2⟩ | hp2⟩
    · exact False.elim (Finset.disjoint_left.mp
        (baseBlockSet_disjoint_of_ne fun h ↦ hne (congrArg Prod.snd h)) h1 h2)
    · exact False.elim (Finset.disjoint_left.mp
        (Disjoint.mono_right (basePrefix_subset_baseAll q j₂)
          (baseBlockSet_disjoint_baseAll q β i₁ j₁)) h1 hp2)
    · exact False.elim (Finset.disjoint_left.mp
        (Disjoint.mono_right (basePrefix_subset_baseAll q j₁)
          (baseBlockSet_disjoint_baseAll q β i₂ j₂)) h2 hp1)
    · exact ⟨hp1, hp2⟩
  · rintro ⟨hp1, hp2⟩
    exact ⟨Or.inr hp1, Or.inr hp2⟩

/-- **Observation 4.15** (, first part): For $p < i$,
$\mathcal{P}(S_i) \cap \mathcal{P}(S_p) = \mathcal{P}([q^2]) =
\mathcal{P}(S'_i) \cap \mathcal{P}(S'_p)$. -/
lemma baseS_powerset_inter {q β : ℕ} {i p : Fin q} (hp : p < i) :
    (baseS q β i).powerset ∩ (baseS q β p).powerset = (baseAll q).powerset ∧
      (baseAll q).powerset = (baseS' q i).powerset ∩ (baseS' q p).powerset := by
  constructor
  · ext T
    simp only [Finset.mem_inter, Finset.mem_powerset, ← Finset.subset_inter_iff]
    rw [baseS_inter_baseS (ne_of_gt hp)]
  · ext T
    simp [baseS']

/-- **Observation 4.15** (, second part): For $p < i$,
$\mathcal{P}(T_i) \cap \mathcal{P}(T_p) = \mathcal{P}([pq]) =
\mathcal{P}(T'_i) \cap \mathcal{P}(T'_p)$. -/
lemma baseT_powerset_inter {q β : ℕ} {i p : Fin q} (hp : p < i) :
    (baseT q β i).powerset ∩ (baseT q β p).powerset = (basePrefix q p).powerset ∧
      (basePrefix q p).powerset = (baseT' q i).powerset ∩ (baseT' q p).powerset := by
  have hsub : basePrefix q p ⊆ basePrefix q i := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rw [Finset.mem_filter] at ha
    have hlt : a.1 < i.1 * q := lt_of_lt_of_le ha.2 (Nat.mul_le_mul_right q (le_of_lt hp))
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)
  constructor
  · ext T
    simp only [Finset.mem_inter, Finset.mem_powerset, ← Finset.subset_inter_iff]
    rw [baseT_inter_baseT (ne_of_gt hp), Finset.inter_eq_right.mpr hsub]
  · ext T
    simp only [Finset.mem_inter, Finset.mem_powerset, ← Finset.subset_inter_iff, baseT']
    rw [Finset.inter_eq_right.mpr hsub]

/-- **Observation 4.16**: For every subset $J \subseteq \mathrm{Fin}(2q)$
with $|J| \ge 3$, $\bigcap_{r \in J} A_r = \bigcap_{r \in J} A'_r$. -/
lemma baseGenST_inf_eq_of_three_le {q β : ℕ} {J : Finset (Fin (q + q))} (hJ : J.Nonempty)
    (hcard : 3 ≤ J.card) :
    J.inf' hJ (baseGenST q β) = J.inf' hJ (baseGenST' q) := by
  have hsub_all : J.inf' hJ (baseGenST q β) ⊆ baseAll q := by
    let leftJ := J.filter fun r : Fin (q + q) ↦ r.1 < q
    let rightJ := J.filter fun r : Fin (q + q) ↦ q ≤ r.1
    have hunion : leftJ ∪ rightJ = J := by
      ext r
      simp only [leftJ, rightJ, Finset.mem_union, Finset.mem_filter]
      by_cases hr : r ∈ J <;> simp [hr]
      omega
    have hsum : leftJ.card + rightJ.card = J.card := by
      have hdisj : Disjoint leftJ rightJ := by
        rw [Finset.disjoint_filter]
        intro r _ h1 h2
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have htwo : 2 ≤ leftJ.card ∨ 2 ≤ rightJ.card := by omega
    rcases htwo with hl2 | hr2
    · obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp (by omega : 1 < leftJ.card)
      rw [Finset.mem_filter] at hr₁ hr₂
      let i₁ : Fin q := ⟨r₁.1, hr₁.2⟩
      let i₂ : Fin q := ⟨r₂.1, hr₂.2⟩
      have hine : i₁ ≠ i₂ := fun h ↦ hrne (Fin.ext (by
        have hv := congrArg Fin.val h
        dsimp [i₁, i₂] at hv
        exact hv))
      have hr₁_eq : r₁ = Fin.castAdd q i₁ := Fin.ext rfl
      have hr₂_eq : r₂ = Fin.castAdd q i₂ := Fin.ext rfl
      intro x hx
      have hx1 : x ∈ baseS q β i₁ := by
        have hmem := (Finset.mem_inf' hJ).mp hx r₁ hr₁.1
        rw [hr₁_eq] at hmem
        simpa [baseGenST] using hmem
      have hx2 : x ∈ baseS q β i₂ := by
        have hmem := (Finset.mem_inf' hJ).mp hx r₂ hr₂.1
        rw [hr₂_eq] at hmem
        simpa [baseGenST] using hmem
      have hinter : x ∈ baseS q β i₁ ∩ baseS q β i₂ := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rwa [baseS_inter_baseS hine] at hinter
    · obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp (by omega : 1 < rightJ.card)
      rw [Finset.mem_filter] at hr₁ hr₂
      let j₁ : Fin q := ⟨r₁.1 - q, by omega⟩
      let j₂ : Fin q := ⟨r₂.1 - q, by omega⟩
      have hjne : j₁ ≠ j₂ := fun h ↦ hrne (Fin.ext (by
        have hv := congrArg Fin.val h
        dsimp [j₁, j₂] at hv
        omega))
      have hr₁_eq : r₁ = Fin.natAdd q j₁ := Fin.ext (by dsimp [j₁]; omega)
      have hr₂_eq : r₂ = Fin.natAdd q j₂ := Fin.ext (by dsimp [j₂]; omega)
      intro x hx
      have hx1 : x ∈ baseT q β j₁ := by
        have hmem := (Finset.mem_inf' hJ).mp hx r₁ hr₁.1
        rw [hr₁_eq] at hmem
        simpa using hmem
      have hx2 : x ∈ baseT q β j₂ := by
        have hmem := (Finset.mem_inf' hJ).mp hx r₂ hr₂.1
        rw [hr₂_eq] at hmem
        simpa using hmem
      have hinter : x ∈ baseT q β j₁ ∩ baseT q β j₂ := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [baseT_inter_baseT hjne] at hinter
      exact basePrefix_subset_baseAll q j₁ (Finset.mem_inter.mp hinter).1
  ext x
  rw [Finset.mem_inf' hJ, Finset.mem_inf' hJ]
  constructor
  · intro hx r hr
    have hxr := hx r hr
    have hxall := hsub_all ((Finset.mem_inf' hJ).mpr hx)
    rw [← baseGenST_inter_baseAll q β r]
    exact Finset.mem_inter.mpr ⟨hxr, hxall⟩
  · intro hx r hr
    have hxr := hx r hr
    rw [← baseGenST_inter_baseAll q β r] at hxr
    exact (Finset.mem_inter.mp hxr).1

lemma card_idealGen_baseGenST' {q : ℕ} (hq : 1 ≤ q) :
    (idealGen (Finset.univ.image (baseGenST' q))).card = 2 ^ (q ^ 2) := by
  have heq : idealGen (Finset.univ.image (baseGenST' q)) = (baseAll q).powerset := by
    ext T
    simp only [mem_idealGen_iff, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_powerset]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, hTr⟩
      refine Finset.Subset.trans hTr ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simp [baseS']
      · simpa [baseT'] using basePrefix_subset_baseAll q j
    · intro hTall
      refine ⟨baseS' q ⟨0, hq⟩, ⟨Fin.castAdd q ⟨0, hq⟩, baseGenST'_castAdd q ⟨0, hq⟩⟩, hTall⟩
  rw [heq, Finset.card_powerset, card_baseAll]

/-- **Observation 4.17**:
Difference between the ideal cardinalities $|\mathbf{ID}(\mathcal{S} \cup \mathcal{T})|$ and
$|\mathbf{ID}(\mathcal{S}' \cup \mathcal{T}')|$:
$$|\mathbf{ID}(\mathcal{S} \cup \mathcal{T})| - |\mathbf{ID}(\mathcal{S}' \cup \mathcal{T}')| =
\Bigl(\sum_{i=0}^{q-1} 2^{|S_i|} - \sum_{i=0}^{q-1} 2^{|S'_i|}\Bigr) +
\Bigl(\sum_{j=0}^{q-1} 2^{|T_j|} - \sum_{j=0}^{q-1} 2^{|T'_j|}\Bigr) -
\Bigl(\sum_{i,j \in [0,q-1]} 2^{|S_i \cap T_j|} -
\sum_{i,j \in [0,q-1]} 2^{|S'_i \cap T'_j|}\Bigr).$$ -/
theorem card_idealGen_baseST_sub {q : ℕ} (β : ℕ) :
    ((idealGen (Finset.univ.image (baseGenST q β))).card : ℤ) -
      ((idealGen (Finset.univ.image (baseGenST' q))).card : ℤ) =
    ((∑ i : Fin q, (2 : ℤ) ^ (baseS q β i).card) -
      (∑ i : Fin q, (2 : ℤ) ^ (baseS' q i).card)) +
    ((∑ j : Fin q, (2 : ℤ) ^ (baseT q β j).card) -
      (∑ j : Fin q, (2 : ℤ) ^ (baseT' q j).card)) -
    ((∑ p : Fin q × Fin q, (2 : ℤ) ^ (baseS q β p.1 ∩ baseT q β p.2).card) -
      (∑ p : Fin q × Fin q, (2 : ℤ) ^ (baseS' q p.1 ∩ baseT' q p.2).card)) := by
  let ι := (Finset.univ : Finset (Fin (q + q))).powerset.filter (·.Nonempty)
  let termDiff : ι → ℤ := fun J ↦
    (-1 : ℤ) ^ (J.1.card + 1) *
      ((2 : ℤ) ^ (J.1.inf' (Finset.mem_filter.mp J.2).2 (baseGenST q β)).card -
       (2 : ℤ) ^ (J.1.inf' (Finset.mem_filter.mp J.2).2 (baseGenST' q)).card)
  have hdiff_ie :
      ((idealGen (Finset.univ.image (baseGenST q β))).card : ℤ) -
        ((idealGen (Finset.univ.image (baseGenST' q))).card : ℤ) =
      ∑ J : ι, termDiff J := by
    rw [card_idealGen_eq_inclusion_exclusion (baseGenST q β),
      card_idealGen_eq_inclusion_exclusion (baseGenST' q), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    dsimp [termDiff]
    ring
  have hsum_split :
      (∑ J : ι, termDiff J) =
      (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 1), termDiff J) +
      (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 2), termDiff J) := by
    have hge3 :
        (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ 3 ≤ J.1.card), termDiff J) = 0 := by
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      dsimp [termDiff]
      rw [baseGenST_inf_eq_of_three_le (Finset.mem_filter.mp J.2).2 hJ, sub_self, mul_zero]
    have h12 :
        (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 1 ∨ J.1.card = 2), termDiff J) =
        (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 1), termDiff J) +
        (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 2), termDiff J) := by
      rw [Finset.filter_or, Finset.sum_union]
      rw [Finset.disjoint_filter]
      intro J _ h1 h2
      omega
    have hall := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun J : ι ↦ J.1.card = 1 ∨ J.1.card = 2) (f := termDiff)
    have hnot12 : ((Finset.univ : Finset ι).filter fun J ↦ ¬(J.1.card = 1 ∨ J.1.card = 2)) =
        (Finset.univ : Finset ι).filter fun J ↦ 3 ≤ J.1.card := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne := Finset.card_pos.mpr (Finset.mem_filter.mp J.2).2
      omega
    rw [← hall, hnot12, hge3, add_zero, h12]
  have hcard1 :
      (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 1), termDiff J) =
      ((∑ i : Fin q, (2 : ℤ) ^ (baseS q β i).card) -
        (∑ i : Fin q, (2 : ℤ) ^ (baseS' q i).card)) +
      ((∑ j : Fin q, (2 : ℤ) ^ (baseT q β j).card) -
        (∑ j : Fin q, (2 : ℤ) ^ (baseT' q j).card)) := by
    have hbij1 :
        (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 1), termDiff J) =
        ∑ r : Fin (q + q),
          ((2 : ℤ) ^ (baseGenST q β r).card - (2 : ℤ) ^ (baseGenST' q r).card) := by
      refine Finset.sum_bij (fun (r : Fin (q + q)) _ ↦
        (⟨{r}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.singleton_nonempty r⟩⟩ : ι)) ?_ ?_ ?_ ?_ |>.symm
      · intro r _
        simp
      · intro r₁ _ r₂ _ h
        exact Finset.singleton_inj.mp (congrArg Subtype.val h)
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hJ
        refine ⟨r, Finset.mem_univ _, Subtype.ext hr.symm⟩
      · intro r _
        dsimp [termDiff]
        simp
    rw [hbij1, Fin.sum_univ_add, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hleft_S : (∑ x : Fin q, (2 : ℤ) ^ (baseGenST q β (Fin.castAdd q x)).card) =
        ∑ i : Fin q, (2 : ℤ) ^ (baseS q β i).card := by simp
    have hleft_S' : (∑ x : Fin q, (2 : ℤ) ^ (baseGenST' q (Fin.castAdd q x)).card) =
        ∑ i : Fin q, (2 : ℤ) ^ (baseS' q i).card := by simp
    have hright_T : (∑ x : Fin q, (2 : ℤ) ^ (baseGenST q β (Fin.natAdd q x)).card) =
        ∑ j : Fin q, (2 : ℤ) ^ (baseT q β j).card := by simp
    have hright_T' : (∑ x : Fin q, (2 : ℤ) ^ (baseGenST' q (Fin.natAdd q x)).card) =
        ∑ j : Fin q, (2 : ℤ) ^ (baseT' q j).card := by simp
    rw [hleft_S, hleft_S', hright_T, hright_T']
  have hcard2 :
      (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 2), termDiff J) =
      -((∑ p : Fin q × Fin q, (2 : ℤ) ^ (baseS q β p.1 ∩ baseT q β p.2).card) -
        (∑ p : Fin q × Fin q, (2 : ℤ) ^ (baseS' q p.1 ∩ baseT' q p.2).card)) := by
    let cross : Finset ι := (Finset.univ : Finset ι).filter fun J ↦
      ∃ p : Fin q × Fin q, J.1 = {Fin.castAdd q p.1, Fin.natAdd q p.2}
    have hother :
        (∑ J ∈ ((Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 2)) \ cross,
          termDiff J) = 0 := by
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter] at hJ
      obtain ⟨⟨_, h2⟩, hnot_cross⟩ := hJ
      obtain ⟨r₁, r₂, hrne, hr_eq⟩ := Finset.card_eq_two.mp h2
      have hsame : (r₁.1 < q ∧ r₂.1 < q) ∨ (q ≤ r₁.1 ∧ q ≤ r₂.1) := by
        by_contra hsplit
        have hcases : (r₁.1 < q ∧ q ≤ r₂.1) ∨ (q ≤ r₁.1 ∧ r₂.1 < q) := by omega
        rcases hcases with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · apply hnot_cross
          simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(⟨r₁.1, h1⟩, ⟨r₂.1 - q, by omega⟩), ?_⟩
          rw [hr_eq]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castAdd,
            Fin.val_natAdd]
          omega
        · apply hnot_cross
          simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(⟨r₂.1, h2'⟩, ⟨r₁.1 - q, by omega⟩), ?_⟩
          rw [hr_eq, Finset.pair_comm]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castAdd,
            Fin.val_natAdd]
          omega
      dsimp [termDiff]
      have hpair_inf : ∀ (s : Finset (Fin (q + q))) (hs : s.Nonempty) (a b : Fin (q + q))
          (heq : s = {a, b}) (f : Fin (q + q) → Finset (BaseGround q)),
          s.inf' hs f = f a ∩ f b := by
        intro s hs a b heq f
        subst heq
        simp
      rcases hsame with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · let i₁ : Fin q := ⟨r₁.1, h1⟩
        let i₂ : Fin q := ⟨r₂.1, h2'⟩
        have hine : i₁ ≠ i₂ := fun h ↦ hrne (Fin.ext (by
          have hv := congrArg Fin.val h
          dsimp [i₁, i₂] at hv
          exact hv))
        have hr1 : r₁ = Fin.castAdd q i₁ := Fin.ext rfl
        have hr2 : r₂ = Fin.castAdd q i₂ := Fin.ext rfl
        have hinf1 : J.1.inf' (Finset.mem_filter.mp J.2).2 (baseGenST q β) =
            baseS q β i₁ ∩ baseS q β i₂ := by
          rw [hpair_inf _ _ r₁ r₂ hr_eq, hr1, hr2]
          simp
        have hinf2 : J.1.inf' (Finset.mem_filter.mp J.2).2 (baseGenST' q) =
            baseS' q i₁ ∩ baseS' q i₂ := by
          rw [hpair_inf _ _ r₁ r₂ hr_eq, hr1, hr2]
          simp
        have hS'eq : baseS' q i₁ ∩ baseS' q i₂ = baseAll q := by simp [baseS']
        rw [hinf1, hinf2, baseS_inter_baseS hine, hS'eq, sub_self, mul_zero]
      · let j₁ : Fin q := ⟨r₁.1 - q, by omega⟩
        let j₂ : Fin q := ⟨r₂.1 - q, by omega⟩
        have hjne : j₁ ≠ j₂ := fun h ↦ hrne (Fin.ext (by
          have hv := congrArg Fin.val h
          dsimp [j₁, j₂] at hv
          omega))
        have hr1 : r₁ = Fin.natAdd q j₁ := Fin.ext (by dsimp [j₁]; omega)
        have hr2 : r₂ = Fin.natAdd q j₂ := Fin.ext (by dsimp [j₂]; omega)
        have hinf1 : J.1.inf' (Finset.mem_filter.mp J.2).2 (baseGenST q β) =
            baseT q β j₁ ∩ baseT q β j₂ := by
          rw [hpair_inf _ _ r₁ r₂ hr_eq, hr1, hr2]
          simp
        have hinf2 : J.1.inf' (Finset.mem_filter.mp J.2).2 (baseGenST' q) =
            baseT' q j₁ ∩ baseT' q j₂ := by
          rw [hpair_inf _ _ r₁ r₂ hr_eq, hr1, hr2]
          simp
        rw [hinf1, hinf2, baseT_inter_baseT hjne]
        simp [baseT', sub_self]
    have hcross_sub : cross ⊆ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card = 2) := by
      intro J hJ
      simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
      rcases hJ with ⟨p, hp⟩
      rw [hp, Finset.card_pair]
      intro heq
      have hlt := congrArg Fin.val heq
      simp at hlt
      omega
    rw [← Finset.sum_sdiff hcross_sub, hother, zero_add]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun (p : Fin q × Fin q) _ ↦
      (⟨{Fin.castAdd q p.1, Fin.natAdd q p.2},
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.insert_nonempty _ _⟩⟩ : ι)) ?_ ?_ ?_ ?_
    · intro p _
      simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p, rfl⟩
    · intro p₁ _ p₂ _ heq
      have hset : ({Fin.castAdd q p₁.1, Fin.natAdd q p₁.2} : Finset (Fin (q + q))) =
          {Fin.castAdd q p₂.1, Fin.natAdd q p₂.2} := congrArg Subtype.val heq
      have hmem1 : Fin.castAdd q p₁.1 ∈ ({Fin.castAdd q p₂.1, Fin.natAdd q p₂.2} :
          Finset (Fin (q + q))) := hset ▸ Finset.mem_insert_self _ _
      have hmem2 : Fin.natAdd q p₁.2 ∈ ({Fin.castAdd q p₂.1, Fin.natAdd q p₂.2} :
          Finset (Fin (q + q))) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd] at hmem1 hmem2
      ext
      · rcases hmem1 with h | h
        · exact h
        · omega
      · rcases hmem2 with h | h
        · omega
        · omega
    · intro J hJ
      simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      rcases hJ with ⟨p, hp⟩
      exact ⟨p, Finset.mem_univ _, Subtype.ext hp.symm⟩
    · intro p _
      dsimp [termDiff]
      have hne : Fin.castAdd q p.1 ≠ Fin.natAdd q p.2 := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have hc2 : ({Fin.castAdd q p.1, Fin.natAdd q p.2} : Finset (Fin (q + q))).card = 2 :=
        Finset.card_pair hne
      have hneg1 : (-1 : ℤ) ^ (({Fin.castAdd q p.1, Fin.natAdd q p.2} :
          Finset (Fin (q + q))).card + 1) = -1 := by
        rw [hc2]
        norm_num
      have hinf1 : ({Fin.castAdd q p.1, Fin.natAdd q p.2} : Finset (Fin (q + q))).inf'
          (Finset.insert_nonempty _ _) (baseGenST q β) = baseS q β p.1 ∩ baseT q β p.2 := by simp
      have hinf2 : ({Fin.castAdd q p.1, Fin.natAdd q p.2} : Finset (Fin (q + q))).inf'
          (Finset.insert_nonempty _ _) (baseGenST' q) = baseS' q p.1 ∩ baseT' q p.2 := by simp
      rw [hneg1, hinf1, hinf2]
      ring
  rw [hdiff_ie, hsum_split, hcard1, hcard2]
  ring

/-- **Lemma 4.18**:
Exact cardinality of $\mathbf{ID}(\mathcal{S} \cup \mathcal{T})$ for $q \ge 1$:
$$|\mathbf{ID}(\mathcal{S} \cup \mathcal{T})| = \sum_{i=0}^{q-1} 2^{|S_i|} +
\sum_{j=0}^{q-1} 2^{|T_j|} - \sum_{i,j \in [0,q-1]} 2^{jq + |F_{ij}|} +
(q - 1)\Bigl(\sum_{j=0}^{q-1} 2^{jq} - 2^{q^2}\Bigr).$$ -/
theorem card_idealGen_baseST {q : ℕ} (hq : 1 ≤ q) (β : ℕ) :
    ((idealGen (Finset.univ.image (baseGenST q β))).card : ℤ) =
      (∑ i : Fin q, (2 : ℤ) ^ (baseS q β i).card) +
      (∑ j : Fin q, (2 : ℤ) ^ (baseT q β j).card) -
      (∑ p : Fin q × Fin q, (2 : ℤ) ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card)) +
      ((q : ℤ) - 1) * ((∑ j : Fin q, (2 : ℤ) ^ (j.1 * q)) - (2 : ℤ) ^ (q ^ 2)) := by
  have hsub := card_idealGen_baseST_sub (q := q) β
  have hS'_sum : (∑ i : Fin q, (2 : ℤ) ^ (baseS' q i).card) = (q : ℤ) * (2 : ℤ) ^ (q ^ 2) := by
    simp [baseS']
  have hT'_sum : (∑ j : Fin q, (2 : ℤ) ^ (baseT' q j).card) =
      ∑ j : Fin q, (2 : ℤ) ^ (j.1 * q) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [baseT', card_basePrefix]
  have hST'_sum : (∑ p : Fin q × Fin q, (2 : ℤ) ^ (baseS' q p.1 ∩ baseT' q p.2).card) =
      (q : ℤ) * ∑ j : Fin q, (2 : ℤ) ^ (j.1 * q) := by
    have hinter : ∀ p : Fin q × Fin q,
        (baseS' q p.1 ∩ baseT' q p.2).card = p.2.1 * q := by
      intro p
      have heq : baseS' q p.1 ∩ baseT' q p.2 = basePrefix q p.2 :=
        Finset.inter_eq_right.mpr (basePrefix_subset_baseAll q p.2)
      rw [heq, card_basePrefix]
    simp_rw [hinter]
    rw [Fintype.sum_prod_type]
    simp
  have hST_sum : (∑ p : Fin q × Fin q, (2 : ℤ) ^ (baseS q β p.1 ∩ baseT q β p.2).card) =
      ∑ p : Fin q × Fin q, (2 : ℤ) ^ (p.2.1 * q + (baseBlockSet q β p.1 p.2).card) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [card_baseS_inter_baseT]
  have hID'_cast : ((idealGen (Finset.univ.image (baseGenST' q))).card : ℤ) =
      (2 : ℤ) ^ (q ^ 2) := by
    rw [card_idealGen_baseGenST' hq]
    norm_cast
  linarith

/-- **Corollary 4.19**:
$\alpha(|\mathbf{ID}(\mathcal{S} \cup \mathcal{T})|) \le 2q$. -/
lemma alpha_card_idealGen_baseST_le (q β : ℕ) :
    alpha (idealGen (Finset.univ.image (baseGenST q β))).card ≤ 2 * q := by
  refine le_trans (alpha_le_of_family _) ?_
  calc (Finset.univ.image (baseGenST q β)).card
      ≤ (Finset.univ : Finset (Fin (q + q))).card := Finset.card_image_le
    _ = q + q := by simp
    _ = 2 * q := by omega

end BaseCaseConstruction

end Papers.arxiv_2506_07268
