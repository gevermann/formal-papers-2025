module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Semisimple algebras
   related to immaculate tableaux", arXiv:2507.02539, https://arxiv.org/abs/2507.02539v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2507_02539.Defs

/-!
# Bijective Enumeration of Standard Immaculate Tableau Pairs

This module constructs the bijective decomposition of pairs of standard immaculate tableaux of the
same shape and derives the recurrence and dimension identities for the immaculate algebra
$\mathbb{C}\mathcal{I}_n$:

1. **Single-tableau row-$0$ insertion and truncation** (`consFirstRow`, `sitInsert`,
   `firstRowRightSubset`, `tailComposition`, `truncateFirstRow`, `sitSuccEquiv`): decomposing a
   standard immaculate tableau of shape $\alpha \vDash n + 1$ into its first-row entries
   $\{0\} \cup \{s + 1 : s \in S\}$ and the order-relabelled subtableau of shape
   $\mathrm{tail}(\alpha) \vDash k$.
2. **Pair bijection** (`DomainA`, `varphiEquiv`, `card_domainA`, `card_sitPair_succ`): the
   explicit bijection between $\mathcal{A}_n$ and $\mathcal{B}_{n+1} = \mathrm{SITPair}(n + 1)$
   yielding $\lvert \mathrm{SITPair}(n + 1) \rvert = \sum_{k=0}^n \binom{n}{k}^2
   \lvert \mathrm{SITPair}(k) \rvert$.
3. **Sum-of-squares and dimension identity** (`sum_sq_immaculateCount`,
   `sum_sq_immaculateCount_pos`, `finrank_immaculateAlgebra_eq_aSeq`):
   $\sum_{\alpha \vDash n} (g^\alpha)^2 = a(n) = \dim_{\mathbb{C}} \mathbb{C}\mathcal{I}_n$.
4. **Worked examples**: complete enumeration of $\mathrm{SIT}(2, 1, 2)$ showing
   $g^{(2,1,2)} = 4$ and non-monotonicity in column $1$, together with explicit evaluations of
   $\varphi_3$ illustrating the $n = 4$ binomial recurrence.

## Main declarations

- `Papers.arxiv_2507_02539.consFirstRow`, `Papers.arxiv_2507_02539.SingleStepDom`,
  `Papers.arxiv_2507_02539.sitInsert`, `Papers.arxiv_2507_02539.firstRowRightSubset`,
  `Papers.arxiv_2507_02539.tailComposition`, `Papers.arxiv_2507_02539.truncateFirstRow`,
  `Papers.arxiv_2507_02539.sitSuccEquiv`.
- `Papers.arxiv_2507_02539.DomainA`, `Papers.arxiv_2507_02539.card_domainA`,
  `Papers.arxiv_2507_02539.varphiEquiv`, `Papers.arxiv_2507_02539.card_sitPair_succ`.
- `Papers.arxiv_2507_02539.sum_sq_immaculateCount`,
  `Papers.arxiv_2507_02539.sum_sq_immaculateCount_pos`,
  `Papers.arxiv_2507_02539.finrank_immaculateAlgebra_eq_aSeq`.
- `Papers.arxiv_2507_02539.compTwoOneTwo`, `Papers.arxiv_2507_02539.sitTwoOneTwo₀`,
  `Papers.arxiv_2507_02539.sitTwoOneTwo₁`, `Papers.arxiv_2507_02539.sitTwoOneTwo₂`,
  `Papers.arxiv_2507_02539.sitTwoOneTwo₃`,
  `Papers.arxiv_2507_02539.immaculateCount_compTwoOneTwo`,
  `Papers.arxiv_2507_02539.sitTwoOneTwo₁_secondCol_not_increasing`,
  `Papers.arxiv_2507_02539.aSeq_four_binomial_sum`,
  `Papers.arxiv_2507_02539.varphiEquiv_three_zero_univ`,
  `Papers.arxiv_2507_02539.varphiEquiv_three_one`,
  `Papers.arxiv_2507_02539.varphiEquiv_three_two_two`,
  `Papers.arxiv_2507_02539.varphiEquiv_three_two_ones`,
  `Papers.arxiv_2507_02539.varphiEquiv_three_three_single`,
  `Papers.arxiv_2507_02539.varphiEquiv_three_three_oneTwo`.

## Source correspondence

- Source file: `ImmaculateV617.tex`.
- Recurrence bijection and $\dim_{\mathbb{C}} \mathbb{C}\mathcal{I}_n = a(n)$: `varphiEquiv`,
  `card_sitPair_succ`, `card_sitPair_eq_aSeq`, `sum_sq_immaculateCount`,
  `sum_sq_immaculateCount_pos`, `finrank_immaculateAlgebra_eq_aSeq`.
- Examples (`\label{a4binomialsum}` and $(2, 1, 2)$ tableaux): `immaculateCount_compTwoOneTwo`,
  `sitTwoOneTwo₁_secondCol_not_increasing`, `aSeq_four_binomial_sum`, `varphiEquiv_three_*`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_02539

open Finset

/-! ### Single-tableau row-0 insertion and truncation -/

section SingleStep

/-- Prepend a first row of size $m + 1$ to a composition $\beta \vDash k$ to form a composition
of $n + 1$ when $m + 1 + k = n + 1$. -/
def consFirstRow {n : ℕ} (m : ℕ) {k : ℕ} (_hk : k ≤ n) (β : Composition k)
    (hm : m + 1 + k = n + 1) : Composition (n + 1) where
  blocks := (m + 1) :: β.blocks
  blocks_pos {i} hi := by
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact Nat.succ_pos m
    · exact β.blocks_pos hi'
  blocks_sum := by
    rw [List.sum_cons, β.blocks_sum]
    omega

/-- The block list of `consFirstRow` prepends `m + 1` to `β.blocks`. -/
@[simp, grind =]
theorem consFirstRow_blocks {n : ℕ} (m : ℕ) {k : ℕ} (hk : k ≤ n) (β : Composition k)
    (hm : m + 1 + k = n + 1) :
    (consFirstRow m hk β hm).blocks = (m + 1) :: β.blocks :=
  rfl

/-- The length of `consFirstRow` is `β.length + 1`. -/
@[simp, grind =]
theorem consFirstRow_length {n : ℕ} (m : ℕ) {k : ℕ} (hk : k ≤ n) (β : Composition k)
    (hm : m + 1 + k = n + 1) :
    (consFirstRow m hk β hm).length = β.length + 1 :=
  rfl

/-- The size of row $0$ of `consFirstRow` is `m + 1`. -/
@[grind =]
theorem consFirstRow_blocks_zero {n : ℕ} (m : ℕ) {k : ℕ} (hk : k ≤ n) (β : Composition k)
    (hm : m + 1 + k = n + 1) :
    (consFirstRow m hk β hm).blocks.getD 0 0 = m + 1 :=
  rfl

/-- Row `i + 1` of `consFirstRow` has the same size as row `i` of `β`. -/
@[grind =]
theorem consFirstRow_blocks_succ {n : ℕ} (m : ℕ) {k : ℕ} (hk : k ≤ n) (β : Composition k)
    (hm : m + 1 + k = n + 1) (i : ℕ) :
    (consFirstRow m hk β hm).blocks.getD (i + 1) 0 = β.blocks.getD i 0 :=
  rfl

/-- Membership in row $0$ of the diagram of `consFirstRow`. -/
@[grind =]
theorem mem_compDiagram_consFirstRow_zero_iff {n : ℕ} (m : ℕ) {k : ℕ} (hk : k ≤ n)
    (β : Composition k) (hm : m + 1 + k = n + 1) (j : ℕ) :
    (0, j) ∈ (consFirstRow m hk β hm).compDiagram ↔ j < m + 1 := by
  rw [Composition.mem_compDiagram_iff, consFirstRow_length, consFirstRow_blocks_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.succ_pos _, h⟩⟩

/-- Membership in row `i + 1` of the diagram of `consFirstRow`. -/
@[grind =]
theorem mem_compDiagram_consFirstRow_succ_iff {n : ℕ} (m : ℕ) {k : ℕ} (hk : k ≤ n)
    (β : Composition k) (hm : m + 1 + k = n + 1) (i j : ℕ) :
    (i + 1, j) ∈ (consFirstRow m hk β hm).compDiagram ↔ (i, j) ∈ β.compDiagram := by
  rw [Composition.mem_compDiagram_iff, Composition.mem_compDiagram_iff,
    consFirstRow_length, consFirstRow_blocks_succ, Nat.succ_lt_succ_iff]

/-- Domain of single-tableau row-$0$ insertion: a size parameter $k \le n$, an $(n - k)$-element
subset $S \subseteq \mathrm{Fin}\, n$, a composition $\beta \vDash k$, and a standard immaculate
tableau of shape $\beta$. -/
abbrev SingleStepDom (n : ℕ) : Type :=
  (k : Fin (n + 1)) ×
    {S : Finset (Fin n) // S.card = n - k.1} ×
    (β : Composition k.1) ×
    StandardImmaculateTableau β

/-- Cardinality of `Finset.univ \ S.1` for `S` of cardinality `n - k.1`. -/
theorem card_univ_sdiff_eq {n : ℕ} (k : Fin (n + 1))
    (S : {S : Finset (Fin n) // S.card = n - k.1}) :
    (Finset.univ \ S.1).card = k.1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S.1),
    Finset.card_univ, Fintype.card_fin, S.2]
  omega

private lemma orderEmbOfFin_congr_eq {α : Type*} [LinearOrder α] {k l : ℕ}
    {s₁ s₂ : Finset α} (hs : s₁ = s₂) {h₁ : s₁.card = k} {h₂ : s₂.card = l}
    {i : Fin k} {j : Fin l} (heq : s₁.orderEmbOfFin h₁ i = s₂.orderEmbOfFin h₂ j) :
    (i : ℕ) = (j : ℕ) := by
  subst hs
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mp heq

/-- Insert a new bottom/first row labeled by $0$ followed by $\{s + 1 : s \in S\}$, and shift
and order-preservingly relabel a standard immaculate tableau $T \in \mathrm{SIT}(\beta)$ using
$\{s + 1 : s \notin S\}$. -/
def sitInsert {n : ℕ} (k : Fin (n + 1))
    (S : {S : Finset (Fin n) // S.card = n - k.1})
    {β : Composition k.1} (T : StandardImmaculateTableau β) :
    StandardImmaculateTableau
      (consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β (by omega)) where
  toFun p :=
    match p with
    | ⟨(0, 0), _⟩ => 0
    | ⟨(0, j + 1), hp⟩ =>
      (S.1.orderEmbOfFin S.2 ⟨j, by
        have hp' := (mem_compDiagram_consFirstRow_zero_iff (n - k.1)
          (Nat.lt_succ_iff.mp k.2) β (by omega) (j + 1)).mp hp
        omega⟩).succ
    | ⟨(i + 1, j), hp⟩ =>
      ((Finset.univ \ S.1).orderEmbOfFin (card_univ_sdiff_eq k S)
        (T ⟨(i, j), by
          exact (mem_compDiagram_consFirstRow_succ_iff (n - k.1)
            (Nat.lt_succ_iff.mp k.2) β (by omega) i j).mp hp⟩)).succ
  bijective' := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨⟨r₁, c₁⟩, hp₁⟩ ⟨⟨r₂, c₂⟩, hp₂⟩ heq
      rcases r₁ with _ | i₁ <;> rcases r₂ with _ | i₂
      · rcases c₁ with _ | j₁ <;> rcases c₂ with _ | j₂
        · rfl
        · exact False.elim (Fin.succ_ne_zero _ heq.symm)
        · exact False.elim (Fin.succ_ne_zero _ heq)
        · dsimp only at heq
          have hinj := (S.1.orderEmbOfFin S.2).injective (Fin.succ_inj.mp heq)
          have hj : j₁ = j₂ := congrArg Fin.val hinj
          subst hj
          rfl
      · rcases c₁ with _ | j₁
        · exact False.elim (Fin.succ_ne_zero _ heq.symm)
        · dsimp only at heq
          have hval := Fin.succ_inj.mp heq
          have hj₁ : j₁ < n - k.1 := by
            have hp' := (mem_compDiagram_consFirstRow_zero_iff (n - k.1)
              (Nat.lt_succ_iff.mp k.2) β (by omega) (j₁ + 1)).mp hp₁
            omega
          have hic₂ : (i₂, c₂) ∈ β.compDiagram :=
            (mem_compDiagram_consFirstRow_succ_iff (n - k.1)
              (Nat.lt_succ_iff.mp k.2) β (by omega) i₂ c₂).mp hp₂
          have hmemS := Finset.orderEmbOfFin_mem S.1 S.2 ⟨j₁, hj₁⟩
          have hmemC := Finset.orderEmbOfFin_mem (Finset.univ \ S.1)
            (card_univ_sdiff_eq k S) (T ⟨(i₂, c₂), hic₂⟩)
          rw [hval] at hmemS
          exact False.elim ((Finset.mem_sdiff.mp hmemC).2 hmemS)
      · rcases c₂ with _ | j₂
        · exact False.elim (Fin.succ_ne_zero _ heq)
        · dsimp only at heq
          have hval := Fin.succ_inj.mp heq
          have hj₂ : j₂ < n - k.1 := by
            have hp' := (mem_compDiagram_consFirstRow_zero_iff (n - k.1)
              (Nat.lt_succ_iff.mp k.2) β (by omega) (j₂ + 1)).mp hp₂
            omega
          have hic₁ : (i₁, c₁) ∈ β.compDiagram :=
            (mem_compDiagram_consFirstRow_succ_iff (n - k.1)
              (Nat.lt_succ_iff.mp k.2) β (by omega) i₁ c₁).mp hp₁
          have hmemS := Finset.orderEmbOfFin_mem S.1 S.2 ⟨j₂, hj₂⟩
          have hmemC := Finset.orderEmbOfFin_mem (Finset.univ \ S.1)
            (card_univ_sdiff_eq k S) (T ⟨(i₁, c₁), hic₁⟩)
          rw [← hval] at hmemS
          exact False.elim ((Finset.mem_sdiff.mp hmemC).2 hmemS)
      · dsimp only at heq
        have hval := Fin.succ_inj.mp heq
        have hinjT := ((Finset.univ \ S.1).orderEmbOfFin (card_univ_sdiff_eq k S)).injective hval
        have hbox := T.injective hinjT
        have hpi : i₁ = i₂ := congrArg (fun p ↦ p.1.1) hbox
        have hpc : c₁ = c₂ := congrArg (fun p ↦ p.1.2) hbox
        cases hpi
        cases hpc
        rfl
    · rw [Fintype.card_coe, Composition.card_compDiagram, Fintype.card_fin]
  row_strictMono' := by
    intro i j₁ j₂ h₁ h₂ hj
    rcases i with _ | i
    · rcases j₁ with _ | j₁
      · rcases j₂ with _ | j₂
        · exact False.elim (Nat.not_lt_zero 0 hj)
        · exact Fin.succ_pos _
      · rcases j₂ with _ | j₂
        · exact False.elim (Nat.not_lt_zero _ hj)
        · dsimp only
          rw [Fin.succ_lt_succ_iff]
          exact (S.1.orderEmbOfFin S.2).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_of_succ_lt_succ hj))
    · dsimp only
      rw [Fin.succ_lt_succ_iff]
      exact ((Finset.univ \ S.1).orderEmbOfFin (card_univ_sdiff_eq k S)).strictMono
        (T.row_strictMono _ _ hj)
  firstCol_strictMono' := by
    intro i₁ i₂ h₁ h₂ hi
    rcases i₁ with _ | i₁
    · rcases i₂ with _ | i₂
      · exact False.elim (Nat.not_lt_zero 0 hi)
      · exact Fin.succ_pos _
    · rcases i₂ with _ | i₂
      · exact False.elim (Nat.not_lt_zero _ hi)
      · dsimp only
        rw [Fin.succ_lt_succ_iff]
        exact ((Finset.univ \ S.1).orderEmbOfFin (card_univ_sdiff_eq k S)).strictMono
          (T.firstCol_strictMono _ _ (Nat.lt_of_succ_lt_succ hi))

/-- Entry $(0, 0)$ of `sitInsert k S T` is $0$. -/
@[simp, grind =]
theorem sitInsert_zero_zero {n : ℕ} (k : Fin (n + 1))
    (S : {S : Finset (Fin n) // S.card = n - k.1})
    {β : Composition k.1} (T : StandardImmaculateTableau β)
    (h : (0, 0) ∈ (consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β (by omega)).compDiagram) :
    sitInsert k S T ⟨(0, 0), h⟩ = 0 :=
  rfl

/-- Entry $(0, j + 1)$ of `sitInsert k S T` is `(S.1.orderEmbOfFin S.2 ⟨j, hj⟩).succ`. -/
@[simp, grind =]
theorem sitInsert_zero_succ {n : ℕ} (k : Fin (n + 1))
    (S : {S : Finset (Fin n) // S.card = n - k.1})
    {β : Composition k.1} (T : StandardImmaculateTableau β) {j : ℕ}
    (h : (0, j + 1) ∈
      (consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β (by omega)).compDiagram)
    (hj : j < n - k.1) :
    sitInsert k S T ⟨(0, j + 1), h⟩ = (S.1.orderEmbOfFin S.2 ⟨j, hj⟩).succ :=
  rfl

/-- Entry $(i + 1, j)$ of `sitInsert k S T` is the shifted order-preserving relabeling of
`T ⟨(i, j), hij⟩` into the complement of `S.1`. -/
@[simp, grind =]
theorem sitInsert_succ {n : ℕ} (k : Fin (n + 1))
    (S : {S : Finset (Fin n) // S.card = n - k.1})
    {β : Composition k.1} (T : StandardImmaculateTableau β) {i j : ℕ}
    (h : (i + 1, j) ∈
      (consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β (by omega)).compDiagram)
    (hij : (i, j) ∈ β.compDiagram) :
    sitInsert k S T ⟨(i + 1, j), h⟩ =
      ((Finset.univ \ S.1).orderEmbOfFin (card_univ_sdiff_eq k S) (T ⟨(i, j), hij⟩)).succ :=
  rfl

private lemma mem_row0_succ {n : ℕ} (α : Composition (n + 1))
    {j : ℕ} (hj : j < α.blocks.getD 0 0 - 1) :
    (0, j + 1) ∈ α.compDiagram := by
  rw [α.mem_compDiagram_iff]
  dsimp only
  exact ⟨α.length_pos_of_pos (Nat.succ_pos n), by omega⟩

private lemma row0_succ_ne_zero {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) {j : ℕ} (hj : (0, j + 1) ∈ α.compDiagram) :
    T ⟨(0, j + 1), hj⟩ ≠ 0 := by
  have h0 : (0, 0) ∈ α.compDiagram :=
    α.firstCol_mem_compDiagram (α.length_pos_of_pos (Nat.succ_pos n))
  have hlt : T ⟨(0, 0), h0⟩ < T ⟨(0, j + 1), hj⟩ :=
    T.row_strictMono h0 hj (Nat.succ_pos j)
  have hzero : (T ⟨(0, 0), h0⟩ : ℕ) = 0 := T.apply_zero_zero h0
  intro hz
  rw [Fin.lt_def, hzero, hz] at hlt
  exact Nat.not_lt_zero 0 hlt

/-- The subset of $\mathrm{Fin}\, n$ obtained by taking the entries of row $0$ of $T$ strictly
to the right of box $(0, 0)$ and shifting them down by $1$. -/
def firstRowRightSubset {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin (α.blocks.getD 0 0 - 1) ↦
    (T ⟨(0, j.1 + 1), by exact mem_row0_succ α j.2⟩).pred (by exact row0_succ_ne_zero T _)

private lemma strictMono_firstRowRightFn {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) :
    StrictMono (fun j : Fin (α.blocks.getD 0 0 - 1) ↦
      (T ⟨(0, j.1 + 1), by exact mem_row0_succ α j.2⟩).pred (by exact row0_succ_ne_zero T _)) := by
  intro j₁ j₂ hj
  dsimp only
  rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
  exact T.row_strictMono _ _ (Nat.succ_lt_succ hj)

/-- The cardinality of `firstRowRightSubset T` equals `α.blocks.getD 0 0 - 1`. -/
theorem card_firstRowRightSubset {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) :
    (firstRowRightSubset T).card = α.blocks.getD 0 0 - 1 := by
  rw [firstRowRightSubset,
    Finset.card_image_of_injective _ (strictMono_firstRowRightFn T).injective,
    Finset.card_fin]

/-- Membership characterization for `firstRowRightSubset T`. -/
theorem mem_firstRowRightSubset_iff {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) (x : Fin n) :
    x ∈ firstRowRightSubset T ↔
      ∃ (j : ℕ) (hj : (0, j + 1) ∈ α.compDiagram), T ⟨(0, j + 1), hj⟩ = x.succ := by
  rw [firstRowRightSubset, Finset.mem_image]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨j.1, mem_row0_succ α j.2, (Fin.succ_pred _ _).symm⟩
  · rintro ⟨j, hj, hT⟩
    have hj' : j < α.blocks.getD 0 0 - 1 := by
      have hmem := ((α.mem_compDiagram_iff (0, j + 1)).mp hj).2
      dsimp only at hmem
      omega
    refine ⟨⟨j, hj'⟩, Finset.mem_univ _, ?_⟩
    apply Fin.succ_inj.mp
    rw [Fin.succ_pred]
    exact hT

/-- The order embedding of `firstRowRightSubset T` evaluates directly to the shifted row-$0$
entries of `T`. -/
theorem orderEmbOfFin_firstRowRightSubset_succ {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) (j : Fin (α.blocks.getD 0 0 - 1))
    (hj : (0, j.1 + 1) ∈ α.compDiagram) :
    ((firstRowRightSubset T).orderEmbOfFin (card_firstRowRightSubset T) j).succ =
      T ⟨(0, j.1 + 1), hj⟩ := by
  let f : Fin (α.blocks.getD 0 0 - 1) → Fin n := fun r ↦
    (T ⟨(0, r.1 + 1), mem_row0_succ α r.2⟩).pred (row0_succ_ne_zero T _)
  have heq : (firstRowRightSubset T).orderEmbOfFin (card_firstRowRightSubset T) j = f j :=
    (congrFun (Finset.orderEmbOfFin_unique (card_firstRowRightSubset T)
      (fun r ↦ Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
      (strictMono_firstRowRightFn T)) j).symm
  rw [heq]
  exact Fin.succ_pred _ _

/-- Remove the first row from a composition $\alpha \vDash n + 1$. -/
def tailComposition {n : ℕ} (α : Composition (n + 1)) :
    Composition (n + 1 - α.blocks.getD 0 0) where
  blocks := α.blocks.tail
  blocks_pos {i} hi := α.blocks_pos (List.mem_of_mem_tail hi)
  blocks_sum := by
    have hne : α.blocks ≠ [] := mt α.blocks_eq_nil.mp (Nat.succ_ne_zero n)
    obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hne
    have hsum : a + as.sum = n + 1 := by
      simpa [has] using α.blocks_sum
    have hget : α.blocks.getD 0 0 = a := by rw [has]; rfl
    rw [hget, has, List.tail_cons]
    omega

/-- The blocks of `tailComposition α` are `α.blocks.tail`. -/
@[simp, grind =]
theorem tailComposition_blocks {n : ℕ} (α : Composition (n + 1)) :
    (tailComposition α).blocks = α.blocks.tail :=
  rfl

/-- The length of `tailComposition α` is `α.length - 1`. -/
@[simp, grind =]
theorem tailComposition_length {n : ℕ} (α : Composition (n + 1)) :
    (tailComposition α).length = α.length - 1 := by
  change α.blocks.tail.length = α.blocks.length - 1
  simp

/-- A box `(i, j)` lies in the diagram of `tailComposition α` iff `(i + 1, j)` lies in `α`. -/
@[grind =]
theorem mem_compDiagram_tailComposition_iff {n : ℕ} (α : Composition (n + 1)) (i j : ℕ) :
    (i, j) ∈ (tailComposition α).compDiagram ↔ (i + 1, j) ∈ α.compDiagram := by
  have hne : α.blocks ≠ [] := mt α.blocks_eq_nil.mp (Nat.succ_ne_zero n)
  obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hne
  rw [Composition.mem_compDiagram_iff, Composition.mem_compDiagram_iff]
  change i < (tailComposition α).blocks.length ∧ j < (tailComposition α).blocks.getD i 0 ↔
    i + 1 < α.blocks.length ∧ j < α.blocks.getD (i + 1) 0
  simp [tailComposition, has]

/-- The size of row $0$ of a composition of `n + 1` is at least `1`. -/
theorem getD_zero_pos {n : ℕ} (α : Composition (n + 1)) :
    1 ≤ α.blocks.getD 0 0 := by
  have hne : α.blocks ≠ [] := mt α.blocks_eq_nil.mp (Nat.succ_ne_zero n)
  obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hne
  have ha : 0 < a := α.blocks_pos (by simp [has])
  have hget : α.blocks.getD 0 0 = a := by rw [has]; rfl
  rw [hget]
  exact ha

/-- The size of row $0$ of a composition of `n + 1` is at most `n + 1`. -/
theorem getD_zero_le {n : ℕ} (α : Composition (n + 1)) :
    α.blocks.getD 0 0 ≤ n + 1 := by
  have hne : α.blocks ≠ [] := mt α.blocks_eq_nil.mp (Nat.succ_ne_zero n)
  obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hne
  have ha : a ≤ n + 1 := α.blocks_le (by simp [has])
  have hget : α.blocks.getD 0 0 = a := by rw [has]; rfl
  rw [hget]
  exact ha

/-- The complement of `firstRowRightSubset T` in `Fin n` has cardinality
`n + 1 - α.blocks.getD 0 0`. -/
theorem card_univ_sdiff_firstRowRightSubset {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) :
    (Finset.univ \ firstRowRightSubset T).card = n + 1 - α.blocks.getD 0 0 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_firstRowRightSubset]
  have h1 := getD_zero_pos α
  have h2 := getD_zero_le α
  omega

private lemma entry_succ_ne_zero {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) {i j : ℕ} (hij : (i + 1, j) ∈ α.compDiagram) :
    T ⟨(i + 1, j), hij⟩ ≠ 0 := by
  have h0 : (0, 0) ∈ α.compDiagram :=
    α.firstCol_mem_compDiagram (α.length_pos_of_pos (Nat.succ_pos n))
  have hcol0 : (i + 1, 0) ∈ α.compDiagram := α.firstCol_mem_of_mem_compDiagram hij
  have hlt : T ⟨(0, 0), h0⟩ < T ⟨(i + 1, 0), hcol0⟩ :=
    T.firstCol_strictMono h0 hcol0 (Nat.succ_pos i)
  have hle : T ⟨(i + 1, 0), hcol0⟩ ≤ T ⟨(i + 1, j), hij⟩ := T.firstCol_le_entry hij
  have hzero : (T ⟨(0, 0), h0⟩ : ℕ) = 0 := T.apply_zero_zero h0
  intro hz
  have hlt' : T ⟨(0, 0), h0⟩ < T ⟨(i + 1, j), hij⟩ := lt_of_lt_of_le hlt hle
  rw [Fin.lt_def, hzero, hz] at hlt'
  exact Nat.not_lt_zero 0 hlt'

private lemma pred_succ_mem_sdiff {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) {i j : ℕ} (hij : (i + 1, j) ∈ α.compDiagram) :
    (T ⟨(i + 1, j), hij⟩).pred (entry_succ_ne_zero T hij) ∈
      Finset.univ \ firstRowRightSubset T := by
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
  rw [mem_firstRowRightSubset_iff] at hmem
  rcases hmem with ⟨j', hj', heq⟩
  rw [Fin.succ_pred] at heq
  have hbox := T.injective heq
  have hpi : 0 = i + 1 := congrArg (fun p ↦ p.1.1) hbox
  exact Nat.zero_ne_add_one i hpi

/-- Remove row $0$ from a standard immaculate tableau $T \in \mathrm{SIT}(\alpha)$ ($\alpha \vDash
n + 1$) and order-preservingly relabel its remaining entries to $\mathrm{Fin}\,(n + 1 - \alpha_0)$,
yielding a standard immaculate tableau of shape `tailComposition α`. -/
noncomputable def truncateFirstRow {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) :
    StandardImmaculateTableau (tailComposition α) where
  toFun p :=
    ((Finset.univ \ firstRowRightSubset T).orderIsoOfFin
      (card_univ_sdiff_firstRowRightSubset T)).symm
      ⟨(T ⟨(p.1.1 + 1, p.1.2), by
        exact (mem_compDiagram_tailComposition_iff α p.1.1 p.1.2).mp p.2⟩).pred
          (by exact entry_succ_ne_zero T _),
        by exact pred_succ_mem_sdiff T _⟩
  bijective' := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩ heq
      dsimp only at heq
      have hp₁' := (mem_compDiagram_tailComposition_iff α i₁ j₁).mp hp₁
      have hp₂' := (mem_compDiagram_tailComposition_iff α i₂ j₂).mp hp₂
      have hsub := ((Finset.univ \ firstRowRightSubset T).orderIsoOfFin
        (card_univ_sdiff_firstRowRightSubset T)).symm.injective heq
      have hpred : (T ⟨(i₁ + 1, j₁), hp₁'⟩).pred (entry_succ_ne_zero T hp₁') =
          (T ⟨(i₂ + 1, j₂), hp₂'⟩).pred (entry_succ_ne_zero T hp₂') :=
        congrArg Subtype.val hsub
      have hsucc : T ⟨(i₁ + 1, j₁), hp₁'⟩ = T ⟨(i₂ + 1, j₂), hp₂'⟩ := by
        rw [← Fin.succ_pred (T ⟨(i₁ + 1, j₁), hp₁'⟩) (entry_succ_ne_zero T hp₁'),
          ← Fin.succ_pred (T ⟨(i₂ + 1, j₂), hp₂'⟩) (entry_succ_ne_zero T hp₂'), hpred]
      have hbox := T.injective hsucc
      have hpi : i₁ = i₂ := Nat.succ.inj (congrArg (fun p ↦ p.1.1) hbox)
      have hpj : j₁ = j₂ := congrArg (fun p ↦ p.1.2) hbox
      cases hpi
      cases hpj
      rfl
    · rw [Fintype.card_coe, Composition.card_compDiagram, Fintype.card_fin]
  row_strictMono' := by
    intro i j₁ j₂ h₁ h₂ hj
    have h₁' := (mem_compDiagram_tailComposition_iff α i j₁).mp h₁
    have h₂' := (mem_compDiagram_tailComposition_iff α i j₂).mp h₂
    dsimp only
    rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk, ← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
    exact T.row_strictMono h₁' h₂' hj
  firstCol_strictMono' := by
    intro i₁ i₂ h₁ h₂ hi
    have h₁' := (mem_compDiagram_tailComposition_iff α i₁ 0).mp h₁
    have h₂' := (mem_compDiagram_tailComposition_iff α i₂ 0).mp h₂
    dsimp only
    rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk, ← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
    exact T.firstCol_strictMono h₁' h₂' (Nat.succ_lt_succ hi)

/-- Reconstructing the shifted entry in row `i + 1` of `T` from `truncateFirstRow T`. -/
@[simp, grind =]
theorem orderEmbOfFin_truncateFirstRow_succ {n : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) {i j : ℕ}
    (hp : (i, j) ∈ (tailComposition α).compDiagram)
    (hp' : (i + 1, j) ∈ α.compDiagram) :
    ((Finset.univ \ firstRowRightSubset T).orderEmbOfFin
      (card_univ_sdiff_firstRowRightSubset T) (truncateFirstRow T ⟨(i, j), hp⟩)).succ =
      T ⟨(i + 1, j), hp'⟩ := by
  rw [← StandardImmaculateTableau.toFun_eq_coe]
  dsimp only [truncateFirstRow]
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  dsimp only
  exact Fin.succ_pred _ _

/-- Roundtrip on the right subset of row $0$: `firstRowRightSubset (sitInsert k S T) = S.1`. -/
@[simp, grind =]
theorem firstRowRightSubset_sitInsert {n : ℕ} (k : Fin (n + 1))
    (S : {S : Finset (Fin n) // S.card = n - k.1})
    {β : Composition k.1} (T : StandardImmaculateTableau β) :
    firstRowRightSubset (sitInsert k S T) = S.1 := by
  ext x
  rw [mem_firstRowRightSubset_iff]
  constructor
  · rintro ⟨j, hj, hT⟩
    have hj' : j < n - k.1 := by
      have hp' := (mem_compDiagram_consFirstRow_zero_iff (n - k.1)
        (Nat.lt_succ_iff.mp k.2) β (by omega) (j + 1)).mp hj
      omega
    rw [sitInsert_zero_succ k S T hj hj', Fin.succ_inj] at hT
    rw [← hT]
    exact Finset.orderEmbOfFin_mem S.1 S.2 ⟨j, hj'⟩
  · intro hx
    have hx_range : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨⟨j, hj'⟩, hj_eq⟩ := Set.mem_range.mp hx_range
    have hj : (0, j + 1) ∈
        (consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β (by omega)).compDiagram :=
      (mem_compDiagram_consFirstRow_zero_iff _ _ _ _ _).mpr (Nat.succ_lt_succ hj')
    refine ⟨j, hj, ?_⟩
    rw [sitInsert_zero_succ k S T hj hj', hj_eq]

/-- Roundtrip on the truncated subtableau after `sitInsert`. -/
theorem truncateFirstRow_sitInsert_val {n : ℕ} (k : Fin (n + 1))
    (S : {S : Finset (Fin n) // S.card = n - k.1})
    {β : Composition k.1} (T : StandardImmaculateTableau β) {i j : ℕ}
    (h₁ : (i, j) ∈
      (tailComposition (consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β (by omega))).compDiagram)
    (h₂ : (i, j) ∈ β.compDiagram) :
    (truncateFirstRow (sitInsert k S T) ⟨(i, j), h₁⟩ : ℕ) = (T ⟨(i, j), h₂⟩ : ℕ) := by
  have hp' : (i + 1, j) ∈
      (consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β (by omega)).compDiagram :=
    (mem_compDiagram_tailComposition_iff _ i j).mp h₁
  have heq := orderEmbOfFin_truncateFirstRow_succ (sitInsert k S T) h₁ hp'
  rw [sitInsert_succ k S T hp' h₂, Fin.succ_inj] at heq
  exact orderEmbOfFin_congr_eq (by rw [firstRowRightSubset_sitInsert]) heq

/-- Roundtrip on `sitInsert` after `firstRowRightSubset` and `truncateFirstRow`. -/
theorem sitInsert_firstRowRightSubset_truncateFirstRow_val {n : ℕ}
    {α : Composition (n + 1)} (T : StandardImmaculateTableau α) {r c : ℕ}
    (h₁ : (r, c) ∈
      (consFirstRow (n - (n + 1 - α.blocks.getD 0 0))
        (Nat.lt_succ_iff.mp (show n + 1 - α.blocks.getD 0 0 < n + 1 by
          have := getD_zero_pos α; omega))
        (tailComposition α) (by
          have h1 := getD_zero_pos α
          have h2 := getD_zero_le α
          omega)).compDiagram)
    (h₂ : (r, c) ∈ α.compDiagram) :
    (sitInsert ⟨n + 1 - α.blocks.getD 0 0, by have := getD_zero_pos α; omega⟩
      ⟨firstRowRightSubset T, by
        rw [card_firstRowRightSubset]
        dsimp only
        have h1 := getD_zero_pos α
        have h2 := getD_zero_le α
        omega⟩
      (truncateFirstRow T) ⟨(r, c), h₁⟩ : ℕ) = (T ⟨(r, c), h₂⟩ : ℕ) := by
  rcases r with _ | i
  · rcases c with _ | j
    · exact congrArg Fin.val (by
        rw [sitInsert_zero_zero]; exact (Fin.ext (T.apply_zero_zero h₂)).symm)
    · have h1 := getD_zero_pos α
      have h2 := getD_zero_le α
      have hj' : j < α.blocks.getD 0 0 - 1 := by
        rw [Composition.mem_compDiagram_iff] at h₂
        have hc := h₂.2
        dsimp only at hc
        omega
      have hj : j < n - (n + 1 - α.blocks.getD 0 0) := by omega
      have hstep : (sitInsert ⟨n + 1 - α.blocks.getD 0 0, by omega⟩
          ⟨firstRowRightSubset T, by rw [card_firstRowRightSubset]; dsimp only; omega⟩
          (truncateFirstRow T) ⟨(0, j + 1), h₁⟩) =
          ((firstRowRightSubset T).orderEmbOfFin
            (by rw [card_firstRowRightSubset]; omega) ⟨j, hj⟩).succ := rfl
      rw [hstep, ← orderEmbOfFin_firstRowRightSubset_succ T ⟨j, hj'⟩ h₂]
      simp only [Fin.val_succ, Nat.add_right_cancel_iff, Fin.val_inj,
        Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
  · have hij : (i, c) ∈ (tailComposition α).compDiagram :=
      (mem_compDiagram_tailComposition_iff α i c).mpr h₂
    have h1 := getD_zero_pos α
    have h2 := getD_zero_le α
    have hstep : (sitInsert ⟨n + 1 - α.blocks.getD 0 0, by omega⟩
        ⟨firstRowRightSubset T, by rw [card_firstRowRightSubset]; dsimp only; omega⟩
        (truncateFirstRow T) ⟨(i + 1, c), h₁⟩) =
        ((Finset.univ \ firstRowRightSubset T).orderEmbOfFin
          (card_univ_sdiff_eq ⟨n + 1 - α.blocks.getD 0 0, by omega⟩
            ⟨firstRowRightSubset T, by rw [card_firstRowRightSubset]; dsimp only; omega⟩)
          (truncateFirstRow T ⟨(i, c), hij⟩)).succ := rfl
    rw [hstep, ← orderEmbOfFin_truncateFirstRow_succ T hij h₂]

private theorem singleStepDom_eq {n : ℕ} {x y : SingleStepDom n}
    (hk : x.1 = y.1) (hS : x.2.1.1 = y.2.1.1)
    (hβ : x.2.2.1.blocks = y.2.2.1.blocks)
    (hT : ∀ (i j : ℕ) (hx : (i, j) ∈ x.2.2.1.compDiagram)
      (hy : (i, j) ∈ y.2.2.1.compDiagram),
      (x.2.2.2 ⟨(i, j), hx⟩ : ℕ) = (y.2.2.2 ⟨(i, j), hy⟩ : ℕ)) :
    x = y := by
  rcases x with ⟨kx, Sx, βx, Tx⟩
  rcases y with ⟨ky, Sy, βy, Ty⟩
  dsimp only at hk hS hβ hT
  subst hk
  have hS' : Sx = Sy := Subtype.ext hS
  subst hS'
  have hβ' : βx = βy := Composition.ext hβ
  subst hβ'
  have hT' : Tx = Ty := by
    ext ⟨⟨i, j⟩, hp⟩
    exact hT i j hp hp
  subst hT'
  rfl

private theorem sigmaTableau_eq {n : ℕ}
    {x y : (α : Composition n) × StandardImmaculateTableau α}
    (hα : x.1.blocks = y.1.blocks)
    (hT : ∀ (i j : ℕ) (hx : (i, j) ∈ x.1.compDiagram)
      (hy : (i, j) ∈ y.1.compDiagram),
      (x.2 ⟨(i, j), hx⟩ : ℕ) = (y.2 ⟨(i, j), hy⟩ : ℕ)) :
    x = y := by
  rcases x with ⟨αx, Tx⟩
  rcases y with ⟨αy, Ty⟩
  dsimp only at hα hT
  have hα' : αx = αy := Composition.ext hα
  subst hα'
  have hT' : Tx = Ty := by
    ext ⟨⟨i, j⟩, hp⟩
    exact hT i j hp hp
  subst hT'
  rfl

private lemma consFirstRow_tailComposition_blocks {n : ℕ} (α : Composition (n + 1)) :
    (consFirstRow (n - (n + 1 - α.blocks.getD 0 0))
      (show n + 1 - α.blocks.getD 0 0 ≤ n by have := getD_zero_pos α; omega)
      (tailComposition α) (by
        have h1 := getD_zero_pos α; have h2 := getD_zero_le α; omega)).blocks = α.blocks := by
  have hne : α.blocks ≠ [] := mt α.blocks_eq_nil.mp (Nat.succ_ne_zero n)
  obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hne
  have hget : α.blocks.getD 0 0 = a := by rw [has]; rfl
  have h1 : 1 ≤ a := by rw [← hget]; exact getD_zero_pos α
  have h2 : a ≤ n + 1 := by rw [← hget]; exact getD_zero_le α
  rw [consFirstRow_blocks, tailComposition_blocks, hget, has, List.tail_cons]
  congr 1
  omega

/-- Explicit single-tableau equivalence between `SingleStepDom n` and pairs `(α, T)` of a
composition $\alpha \vDash n + 1$ and a standard immaculate tableau $T \in \mathrm{SIT}(\alpha)$. -/
noncomputable def sitSuccEquiv (n : ℕ) :
    SingleStepDom n ≃ (α : Composition (n + 1)) × StandardImmaculateTableau α where
  toFun x :=
    ⟨consFirstRow (n - x.1.1) (Nat.lt_succ_iff.mp x.1.2) x.2.2.1 (by omega),
     sitInsert x.1 x.2.1 x.2.2.2⟩
  invFun x :=
    ⟨⟨n + 1 - x.1.blocks.getD 0 0, by have := getD_zero_pos x.1; omega⟩,
     ⟨firstRowRightSubset x.2, by
       rw [card_firstRowRightSubset]
       dsimp only
       have h1 := getD_zero_pos x.1
       have h2 := getD_zero_le x.1
       omega⟩,
     tailComposition x.1,
     truncateFirstRow x.2⟩
  left_inv x := by
    rcases x with ⟨k, S, β, T⟩
    refine singleStepDom_eq ?_ ?_ ?_ ?_
    · ext
      change n + 1 - (consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β
        (by omega)).blocks.getD 0 0 = k.1
      rw [consFirstRow_blocks_zero]
      omega
    · exact firstRowRightSubset_sitInsert k S T
    · rfl
    · intro i j hx hy
      exact truncateFirstRow_sitInsert_val k S T hx hy
  right_inv x := by
    rcases x with ⟨α, T⟩
    refine sigmaTableau_eq (consFirstRow_tailComposition_blocks α) ?_
    intro r c hx hy
    exact sitInsert_firstRowRightSubset_truncateFirstRow_val T hx hy

/-- Forward evaluation of `sitSuccEquiv`. -/
@[simp, grind =]
theorem sitSuccEquiv_apply (n : ℕ) (k : Fin (n + 1))
    (S : {S : Finset (Fin n) // S.card = n - k.1})
    (β : Composition k.1) (T : StandardImmaculateTableau β) :
    sitSuccEquiv n ⟨k, S, β, T⟩ =
      ⟨consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β (by omega), sitInsert k S T⟩ :=
  rfl

/-- Inverse evaluation of `sitSuccEquiv` in terms of `firstRowRightSubset`, `tailComposition`,
and `truncateFirstRow`. -/
@[simp, grind =]
theorem sitSuccEquiv_symm_apply (n : ℕ) (α : Composition (n + 1))
    (T : StandardImmaculateTableau α) :
    (sitSuccEquiv n).symm ⟨α, T⟩ =
      ⟨⟨n + 1 - α.blocks.getD 0 0, by have := getD_zero_pos α; omega⟩,
       ⟨firstRowRightSubset T, by
         rw [card_firstRowRightSubset]
         dsimp only
         have h1 := getD_zero_pos α
         have h2 := getD_zero_le α
         omega⟩,
       tailComposition α,
       truncateFirstRow T⟩ :=
  rfl

end SingleStep

/-! ### Pair domain and the bijection $\varphi_n$ -/

section PairBijection

/-- The domain $\mathcal{A}_n$ of quadruples $(k, S_1, S_2, \beta, T_1, T_2)$ where
$0 \le k \le n$, $S_1, S_2 \subseteq \mathrm{Fin}\, n$ have size $n - k$, and $(T_1, T_2)$ is a
pair of standard immaculate tableaux of the same shape $\beta \vDash k$. -/
abbrev DomainA (n : ℕ) : Type :=
  (k : Fin (n + 1)) ×
    {S₁ : Finset (Fin n) // S₁.card = n - k.1} ×
    {S₂ : Finset (Fin n) // S₂.card = n - k.1} ×
    SITPair k.1

/-- Cardinality of $\mathcal{A}_n$:
$\lvert \mathcal{A}_n \rvert = \sum_{k=0}^n \binom{n}{k}^2 \lvert \mathcal{B}_k \rvert$. -/
theorem card_domainA (n : ℕ) :
    Fintype.card (DomainA n) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * Fintype.card (SITPair k) := by
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range
    (fun k ↦ Fintype.card ({S₁ : Finset (Fin n) // S₁.card = n - k} ×
      {S₂ : Finset (Fin n) // S₂.card = n - k} × SITPair k))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin,
    ← mul_assoc, ← sq, Nat.choose_symm hk']

private theorem sitPair_eq {n : ℕ} {x y : SITPair n}
    (hα : x.1.blocks = y.1.blocks)
    (hT₁ : ∀ (i j : ℕ) (hx : (i, j) ∈ x.1.compDiagram)
      (hy : (i, j) ∈ y.1.compDiagram),
      (x.2.1 ⟨(i, j), hx⟩ : ℕ) = (y.2.1 ⟨(i, j), hy⟩ : ℕ))
    (hT₂ : ∀ (i j : ℕ) (hx : (i, j) ∈ x.1.compDiagram)
      (hy : (i, j) ∈ y.1.compDiagram),
      (x.2.2 ⟨(i, j), hx⟩ : ℕ) = (y.2.2 ⟨(i, j), hy⟩ : ℕ)) :
    x = y := by
  rcases x with ⟨αx, Tx₁, Tx₂⟩
  rcases y with ⟨αy, Ty₁, Ty₂⟩
  dsimp only at hα hT₁ hT₂
  have hα' : αx = αy := Composition.ext hα
  subst hα'
  have hT₁' : Tx₁ = Ty₁ := by
    ext ⟨⟨i, j⟩, hp⟩
    exact hT₁ i j hp hp
  have hT₂' : Tx₂ = Ty₂ := by
    ext ⟨⟨i, j⟩, hp⟩
    exact hT₂ i j hp hp
  subst hT₁'
  subst hT₂'
  rfl

private theorem domainA_eq {n : ℕ} {x y : DomainA n}
    (hk : x.1 = y.1)
    (hS₁ : x.2.1.1 = y.2.1.1)
    (hS₂ : x.2.2.1.1 = y.2.2.1.1)
    (hβ : x.2.2.2.1.blocks = y.2.2.2.1.blocks)
    (hT₁ : ∀ (i j : ℕ) (hx : (i, j) ∈ x.2.2.2.1.compDiagram)
      (hy : (i, j) ∈ y.2.2.2.1.compDiagram),
      (x.2.2.2.2.1 ⟨(i, j), hx⟩ : ℕ) = (y.2.2.2.2.1 ⟨(i, j), hy⟩ : ℕ))
    (hT₂ : ∀ (i j : ℕ) (hx : (i, j) ∈ x.2.2.2.1.compDiagram)
      (hy : (i, j) ∈ y.2.2.2.1.compDiagram),
      (x.2.2.2.2.2 ⟨(i, j), hx⟩ : ℕ) = (y.2.2.2.2.2 ⟨(i, j), hy⟩ : ℕ)) :
    x = y := by
  rcases x with ⟨kx, Sx₁, Sx₂, βx, Tx₁, Tx₂⟩
  rcases y with ⟨ky, Sy₁, Sy₂, βy, Ty₁, Ty₂⟩
  dsimp only at hk hS₁ hS₂ hβ hT₁ hT₂
  subst hk
  have hS₁' : Sx₁ = Sy₁ := Subtype.ext hS₁
  have hS₂' : Sx₂ = Sy₂ := Subtype.ext hS₂
  subst hS₁'
  subst hS₂'
  have hβ' : βx = βy := Composition.ext hβ
  subst hβ'
  have hT₁' : Tx₁ = Ty₁ := by
    ext ⟨⟨i, j⟩, hp⟩
    exact hT₁ i j hp hp
  have hT₂' : Tx₂ = Ty₂ := by
    ext ⟨⟨i, j⟩, hp⟩
    exact hT₂ i j hp hp
  subst hT₁'
  subst hT₂'
  rfl

/-- The explicit bijection $\varphi_n : \mathcal{A}_n \xrightarrow{\sim} \mathcal{B}_{n+1}$
built from row-$0$ insertion (`sitInsert`) and inverse row-$0$ truncation (`firstRowRightSubset`,
`truncateFirstRow`). -/
noncomputable def varphiEquiv (n : ℕ) : DomainA n ≃ SITPair (n + 1) where
  toFun x :=
    ⟨consFirstRow (n - x.1.1) (Nat.lt_succ_iff.mp x.1.2) x.2.2.2.1 (by omega),
     sitInsert x.1 x.2.1 x.2.2.2.2.1,
     sitInsert x.1 x.2.2.1 x.2.2.2.2.2⟩
  invFun y :=
    ⟨⟨n + 1 - y.1.blocks.getD 0 0, by have := getD_zero_pos y.1; omega⟩,
     ⟨firstRowRightSubset y.2.1, by
       rw [card_firstRowRightSubset]
       dsimp only
       have h1 := getD_zero_pos y.1
       have h2 := getD_zero_le y.1
       omega⟩,
     ⟨firstRowRightSubset y.2.2, by
       rw [card_firstRowRightSubset]
       dsimp only
       have h1 := getD_zero_pos y.1
       have h2 := getD_zero_le y.1
       omega⟩,
     tailComposition y.1,
     truncateFirstRow y.2.1,
     truncateFirstRow y.2.2⟩
  left_inv x := by
    rcases x with ⟨k, S₁, S₂, β, T₁, T₂⟩
    refine domainA_eq ?_ ?_ ?_ ?_ ?_ ?_
    · ext
      change n + 1 - (consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β
        (by omega)).blocks.getD 0 0 = k.1
      rw [consFirstRow_blocks_zero]
      omega
    · exact firstRowRightSubset_sitInsert k S₁ T₁
    · exact firstRowRightSubset_sitInsert k S₂ T₂
    · rfl
    · intro i j hx hy
      exact truncateFirstRow_sitInsert_val k S₁ T₁ hx hy
    · intro i j hx hy
      exact truncateFirstRow_sitInsert_val k S₂ T₂ hx hy
  right_inv y := by
    rcases y with ⟨α, T₃, T₄⟩
    refine sitPair_eq (consFirstRow_tailComposition_blocks α) ?_ ?_
    · intro r c hx hy
      exact sitInsert_firstRowRightSubset_truncateFirstRow_val T₃ hx hy
    · intro r c hx hy
      exact sitInsert_firstRowRightSubset_truncateFirstRow_val T₄ hx hy

/-- Explicit forward action of `varphiEquiv`. -/
@[simp, grind =]
theorem varphiEquiv_apply (n : ℕ) (k : Fin (n + 1))
    (S₁ : {S : Finset (Fin n) // S.card = n - k.1})
    (S₂ : {S : Finset (Fin n) // S.card = n - k.1})
    (β : Composition k.1) (T₁ T₂ : StandardImmaculateTableau β) :
    varphiEquiv n ⟨k, S₁, S₂, β, T₁, T₂⟩ =
      ⟨consFirstRow (n - k.1) (Nat.lt_succ_iff.mp k.2) β (by omega),
       sitInsert k S₁ T₁,
       sitInsert k S₂ T₂⟩ :=
  rfl

/-- Explicit inverse action of `varphiEquiv`. -/
@[simp, grind =]
theorem varphiEquiv_symm_apply (n : ℕ) (α : Composition (n + 1))
    (T₃ T₄ : StandardImmaculateTableau α) :
    (varphiEquiv n).symm ⟨α, T₃, T₄⟩ =
      ⟨⟨n + 1 - α.blocks.getD 0 0, by have := getD_zero_pos α; omega⟩,
       ⟨firstRowRightSubset T₃, by
         rw [card_firstRowRightSubset]
         dsimp only
         have h1 := getD_zero_pos α
         have h2 := getD_zero_le α
         omega⟩,
       ⟨firstRowRightSubset T₄, by
         rw [card_firstRowRightSubset]
         dsimp only
         have h1 := getD_zero_pos α
         have h2 := getD_zero_le α
         omega⟩,
       tailComposition α,
       truncateFirstRow T₃,
       truncateFirstRow T₄⟩ :=
  rfl

/-- Recurrence for $\lvert \mathcal{B}_{n+1} \rvert$:
$\lvert \mathrm{SITPair}(n + 1) \rvert = \sum_{k=0}^n \binom{n}{k}^2
\lvert \mathrm{SITPair}(k) \rvert$. -/
theorem card_sitPair_succ (n : ℕ) :
    Fintype.card (SITPair (n + 1)) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * Fintype.card (SITPair k) := by
  rw [← Fintype.card_congr (varphiEquiv n), card_domainA]

end PairBijection

/-! ### Sum-of-squares and dimension identity -/

section MainTheorem

/-- The cardinality of $\mathrm{SITPair}(n)$ equals $a(n)$ for every $n \in \mathbb{N}$. -/
theorem card_sitPair_eq_aSeq (n : ℕ) : Fintype.card (SITPair n) = aSeq n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [card_sitPair, aSeq_zero]
      rw [Finset.sum_eq_single (Composition.ones 0)]
      · simp
      · intro α _ hα
        exact False.elim (hα (Composition.ext (by simp)))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    | succ m =>
      rw [card_sitPair_succ, aSeq_succ]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ih k (Finset.mem_range.mp hk)]

/-- The sum of squared immaculate tableau counts equals $a(n)$:
$\sum_{\alpha \vDash n} (g^\alpha)^2 = a(n)$ for all $n \in \mathbb{N}$. -/
theorem sum_sq_immaculateCount (n : ℕ) :
    ∑ α : Composition n, immaculateCount α ^ 2 = aSeq n := by
  rw [← card_sitPair, card_sitPair_eq_aSeq]

/-- Positivity-guarded statement of the sum-of-squares identity:
$\sum_{\alpha \vDash n} (g^\alpha)^2 = a(n)$ for all positive integers $n$. -/
theorem sum_sq_immaculateCount_pos {n : ℕ} (hn : 0 < n) :
    ∑ α : Composition n, immaculateCount α ^ 2 = aSeq n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact sum_sq_immaculateCount (m + 1)

/-- Dimension of the immaculate algebra $\mathbb{C}\mathcal{I}_n$:
$\dim_{\mathbb{C}} \mathbb{C}\mathcal{I}_n = a(n)$ for all $n \in \mathbb{N}$. -/
theorem finrank_immaculateAlgebra_eq_aSeq (n : ℕ) :
    Module.finrank ℂ (ImmaculateAlgebra n) = aSeq n := by
  rw [finrank_immaculateAlgebra, sum_sq_immaculateCount]

/-- Initial dimensions $(\dim_{\mathbb{C}} \mathbb{C}\mathcal{I}_n)_{n=1}^{10} =
(1, 2, 7, 35, 236, 2037, 21695, 277966, 4198635, 73558135)$. -/
theorem finrank_immaculateAlgebra_values :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map fun n ↦ Module.finrank ℂ (ImmaculateAlgebra n)) =
      [1, 2, 7, 35, 236, 2037, 21695, 277966, 4198635, 73558135] := by
  simp_rw [finrank_immaculateAlgebra_eq_aSeq]
  exact congrArg List.tail aSeq_values

end MainTheorem

/-! ### Worked examples from the paper -/

section Examples

/-- The composition $(2, 1, 2) \vDash 5$. -/
def compTwoOneTwo : Composition 5 :=
  ⟨[2, 1, 2], by decide, rfl⟩

/-- The standard immaculate tableau `(14 | 2 | 35)` (0-indexed `(03 | 1 | 24)`) of shape
$(2, 1, 2)$. -/
def sitTwoOneTwo₀ : StandardImmaculateTableau compTwoOneTwo where
  toFun p :=
    match p.1 with
    | (0, 0) => 0
    | (0, 1) => 3
    | (1, 0) => 1
    | (2, 0) => 2
    | _ => 4
  bijective' := by decide
  row_strictMono' := by decide
  firstCol_strictMono' := by decide

/-- The standard immaculate tableau `(15 | 2 | 34)` (0-indexed `(04 | 1 | 23)`) of shape
$(2, 1, 2)$. -/
def sitTwoOneTwo₁ : StandardImmaculateTableau compTwoOneTwo where
  toFun p :=
    match p.1 with
    | (0, 0) => 0
    | (0, 1) => 4
    | (1, 0) => 1
    | (2, 0) => 2
    | _ => 3
  bijective' := by decide
  row_strictMono' := by decide
  firstCol_strictMono' := by decide

/-- The standard immaculate tableau `(13 | 2 | 45)` (0-indexed `(02 | 1 | 34)`) of shape
$(2, 1, 2)$. -/
def sitTwoOneTwo₂ : StandardImmaculateTableau compTwoOneTwo where
  toFun p :=
    match p.1 with
    | (0, 0) => 0
    | (0, 1) => 2
    | (1, 0) => 1
    | (2, 0) => 3
    | _ => 4
  bijective' := by decide
  row_strictMono' := by decide
  firstCol_strictMono' := by decide

/-- The standard immaculate tableau `(12 | 3 | 45)` (0-indexed `(01 | 2 | 34)`) of shape
$(2, 1, 2)$. -/
def sitTwoOneTwo₃ : StandardImmaculateTableau compTwoOneTwo where
  toFun p :=
    match p.1 with
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 0) => 2
    | (2, 0) => 3
    | _ => 4
  bijective' := by decide
  row_strictMono' := by decide
  firstCol_strictMono' := by decide

private lemma mem_compTwoOneTwo_cases {i j : ℕ} (hp : (i, j) ∈ compTwoOneTwo.compDiagram) :
    (i, j) = (0, 0) ∨ (i, j) = (0, 1) ∨ (i, j) = (1, 0) ∨
      (i, j) = (2, 0) ∨ (i, j) = (2, 1) := by
  rw [Composition.mem_compDiagram_iff] at hp
  rcases hp with ⟨hi, hj⟩
  change i < 3 at hi
  rcases i with _ | _ | _ | i
  · change j < 2 at hj
    rcases j with _ | _ | j
    · left; rfl
    · right; left; rfl
    · omega
  · change j < 1 at hj
    rcases j with _ | j
    · right; right; left; rfl
    · omega
  · change j < 2 at hj
    rcases j with _ | _ | j
    · right; right; right; left; rfl
    · right; right; right; right; rfl
    · omega
  · omega

private lemma eq_of_twoOneTwo_vals (T : StandardImmaculateTableau compTwoOneTwo)
    (a b c d e : Fin 5)
    (h00 : T ⟨(0, 0), by decide⟩ = a)
    (h01 : T ⟨(0, 1), by decide⟩ = b)
    (h10 : T ⟨(1, 0), by decide⟩ = c)
    (h20 : T ⟨(2, 0), by decide⟩ = d)
    (h21 : T ⟨(2, 1), by decide⟩ = e)
    (T' : StandardImmaculateTableau compTwoOneTwo)
    (h00' : T' ⟨(0, 0), by decide⟩ = a)
    (h01' : T' ⟨(0, 1), by decide⟩ = b)
    (h10' : T' ⟨(1, 0), by decide⟩ = c)
    (h20' : T' ⟨(2, 0), by decide⟩ = d)
    (h21' : T' ⟨(2, 1), by decide⟩ = e) :
    T = T' := by
  ext ⟨⟨i, j⟩, hp⟩
  rcases mem_compTwoOneTwo_cases hp with h | h | h | h | h <;> cases h
  · exact congrArg Fin.val (h00.trans h00'.symm)
  · exact congrArg Fin.val (h01.trans h01'.symm)
  · exact congrArg Fin.val (h10.trans h10'.symm)
  · exact congrArg Fin.val (h20.trans h20'.symm)
  · exact congrArg Fin.val (h21.trans h21'.symm)

private lemma twoOneTwo_classification (T : StandardImmaculateTableau compTwoOneTwo) :
    (T ⟨(0, 1), by decide⟩ = 3 ∧ T = sitTwoOneTwo₀) ∨
    (T ⟨(0, 1), by decide⟩ = 4 ∧ T = sitTwoOneTwo₁) ∨
    (T ⟨(0, 1), by decide⟩ = 2 ∧ T = sitTwoOneTwo₂) ∨
    (T ⟨(0, 1), by decide⟩ = 1 ∧ T = sitTwoOneTwo₃) := by
  have h00 : T ⟨(0, 0), by decide⟩ = 0 := Fin.ext (T.apply_zero_zero (by decide))
  have h01_gt : (0 : ℕ) < (T ⟨(0, 1), by decide⟩ : ℕ) := by
    have hlt : T ⟨(0, 0), by decide⟩ < T ⟨(0, 1), by decide⟩ :=
      T.row_strictMono (by decide) (by decide) (by decide)
    rw [h00] at hlt
    exact hlt
  have h10_gt : (0 : ℕ) < (T ⟨(1, 0), by decide⟩ : ℕ) := by
    have hlt : T ⟨(0, 0), by decide⟩ < T ⟨(1, 0), by decide⟩ :=
      T.firstCol_strictMono (by decide) (by decide) (by decide)
    rw [h00] at hlt
    exact hlt
  have h20_gt : (T ⟨(1, 0), by decide⟩ : ℕ) < (T ⟨(2, 0), by decide⟩ : ℕ) :=
    T.firstCol_strictMono (by decide) (by decide) (by decide)
  have h21_gt : (T ⟨(2, 0), by decide⟩ : ℕ) < (T ⟨(2, 1), by decide⟩ : ℕ) :=
    T.row_strictMono (by decide) (by decide) (by decide)
  have hne01_10 : (T ⟨(0, 1), by decide⟩ : ℕ) ≠ (T ⟨(1, 0), by decide⟩ : ℕ) :=
    fun h ↦ by have hbox := T.injective (Fin.ext h); simp at hbox
  have hne01_20 : (T ⟨(0, 1), by decide⟩ : ℕ) ≠ (T ⟨(2, 0), by decide⟩ : ℕ) :=
    fun h ↦ by have hbox := T.injective (Fin.ext h); simp at hbox
  have hne01_21 : (T ⟨(0, 1), by decide⟩ : ℕ) ≠ (T ⟨(2, 1), by decide⟩ : ℕ) :=
    fun h ↦ by have hbox := T.injective (Fin.ext h); simp at hbox
  generalize hb : T ⟨(0, 1), by decide⟩ = b at *
  rcases b with ⟨bv, hbv⟩
  dsimp only at h01_gt hne01_10 hne01_20 hne01_21
  rcases bv with _ | _ | _ | _ | _ | bv
  · omega
  · have hc : T ⟨(1, 0), by decide⟩ = 2 := by ext; omega
    have hd : T ⟨(2, 0), by decide⟩ = 3 := by ext; omega
    have he : T ⟨(2, 1), by decide⟩ = 4 := by ext; omega
    right; right; right
    exact ⟨rfl, eq_of_twoOneTwo_vals T 0 1 2 3 4 h00 hb hc hd he
      sitTwoOneTwo₃ rfl rfl rfl rfl rfl⟩
  · have hc : T ⟨(1, 0), by decide⟩ = 1 := by ext; omega
    have hd : T ⟨(2, 0), by decide⟩ = 3 := by ext; omega
    have he : T ⟨(2, 1), by decide⟩ = 4 := by ext; omega
    right; right; left
    exact ⟨rfl, eq_of_twoOneTwo_vals T 0 2 1 3 4 h00 hb hc hd he
      sitTwoOneTwo₂ rfl rfl rfl rfl rfl⟩
  · have hc : T ⟨(1, 0), by decide⟩ = 1 := by ext; omega
    have hd : T ⟨(2, 0), by decide⟩ = 2 := by ext; omega
    have he : T ⟨(2, 1), by decide⟩ = 4 := by ext; omega
    left
    exact ⟨rfl, eq_of_twoOneTwo_vals T 0 3 1 2 4 h00 hb hc hd he
      sitTwoOneTwo₀ rfl rfl rfl rfl rfl⟩
  · have hc : T ⟨(1, 0), by decide⟩ = 1 := by ext; omega
    have hd : T ⟨(2, 0), by decide⟩ = 2 := by ext; omega
    have he : T ⟨(2, 1), by decide⟩ = 3 := by ext; omega
    right; left
    exact ⟨rfl, eq_of_twoOneTwo_vals T 0 4 1 2 3 h00 hb hc hd he
      sitTwoOneTwo₁ rfl rfl rfl rfl rfl⟩
  · omega

/-- Explicit bijection between `StandardImmaculateTableau compTwoOneTwo` and `Fin 4`. -/
def sitTwoOneTwoEquivFin4 : StandardImmaculateTableau compTwoOneTwo ≃ Fin 4 where
  toFun T :=
    match T ⟨(0, 1), by decide⟩ with
    | 3 => 0
    | 4 => 1
    | 2 => 2
    | _ => 3
  invFun
    | 0 => sitTwoOneTwo₀
    | 1 => sitTwoOneTwo₁
    | 2 => sitTwoOneTwo₂
    | 3 => sitTwoOneTwo₃
  left_inv T := by
    rcases twoOneTwo_classification T with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      simp [hb]
  right_inv i := by
    rcases i with ⟨iv, hiv⟩
    rcases iv with _ | _ | _ | _ | iv <;> first | rfl | omega

/-- There are exactly $4$ standard immaculate tableaux of shape $(2, 1, 2)$:
$g^{(2, 1, 2)} = 4$. -/
theorem immaculateCount_compTwoOneTwo : immaculateCount compTwoOneTwo = 4 := by
  rw [immaculateCount_def, Fintype.card_congr sitTwoOneTwoEquivFin4, Fintype.card_fin]

/-- In the second standard immaculate tableau `sitTwoOneTwo₁` of shape $(2, 1, 2)$, column $1$
strictly decreases from row $0$ to row $2$. -/
theorem sitTwoOneTwo₁_secondCol_not_increasing :
    sitTwoOneTwo₁ ⟨(2, 1), by decide⟩ < sitTwoOneTwo₁ ⟨(0, 1), by decide⟩ := by
  decide

/-- Binomial expansion of $a(4)$:
$a(4) = a(0)\binom{3}{3}^2 + a(1)\binom{3}{2}^2 + a(2)\binom{3}{1}^2 + a(3)\binom{3}{0}^2$. -/
theorem aSeq_four_binomial_sum :
    aSeq 4 = aSeq 0 * (Nat.choose 3 3) ^ 2 + aSeq 1 * (Nat.choose 3 2) ^ 2 +
      aSeq 2 * (Nat.choose 3 1) ^ 2 + aSeq 3 * (Nat.choose 3 0) ^ 2 := by
  rw [aSeq_succ 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h30 : Nat.choose 3 0 = Nat.choose 3 3 := by decide
  have h31 : Nat.choose 3 1 = Nat.choose 3 2 := by decide
  rw [h30, h31]
  ring

private lemma orderEmbOfFin_eq_fun {n k : ℕ} {s : Finset (Fin n)} (h : s.card = k)
    (f : Fin k → Fin n) (hfs : ∀ x, f x ∈ s) (hmono : StrictMono f) (x : Fin k) :
    s.orderEmbOfFin h x = f x :=
  (congrFun (Finset.orderEmbOfFin_unique h hfs hmono) x).symm

private lemma source_eq_of_val {n : ℕ} (α : Composition n) {i j : ℕ}
    (h : (i, j) ∈ α.compDiagram) {v : Fin n} (hv : α.sizeUpTo i + j = v.1) :
    StandardImmaculateTableau.source α ⟨(i, j), h⟩ = v :=
  Fin.ext (by simp [StandardImmaculateTableau.source_apply, hv])

private lemma sitPair_eq_four {x y : SITPair 4}
    (hα : x.1.blocks = y.1.blocks)
    (hT₁ : ∀ p : ℕ × ℕ, (hx : p ∈ x.1.compDiagram) → (hy : p ∈ y.1.compDiagram) →
      (x.2.1 ⟨p, hx⟩ : ℕ) = (y.2.1 ⟨p, hy⟩ : ℕ))
    (hT₂ : ∀ p : ℕ × ℕ, (hx : p ∈ x.1.compDiagram) → (hy : p ∈ y.1.compDiagram) →
      (x.2.2 ⟨p, hx⟩ : ℕ) = (y.2.2 ⟨p, hy⟩ : ℕ)) :
    x = y :=
  sitPair_eq hα (fun i j hx hy ↦ hT₁ (i, j) hx hy) (fun i j hx hy ↦ hT₂ (i, j) hx hy)

private lemma mem_comp31_cases {r c : ℕ}
    (hy : (r, c) ∈ (⟨[3, 1], by decide, rfl⟩ : Composition 4).compDiagram) :
    (r, c) = (0, 0) ∨ (r, c) = (0, 1) ∨ (r, c) = (0, 2) ∨ (r, c) = (1, 0) := by
  rw [Composition.mem_compDiagram_iff] at hy
  rcases hy with ⟨hr, hc⟩; change r < 2 at hr
  rcases r with _ | _ | r
  · change c < 3 at hc; rcases c with _ | _ | _ | c <;>
      (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | omega)
  · change c < 1 at hc; rcases c with _ | c <;>
      (first | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
  · omega

private lemma mem_comp22_cases {r c : ℕ}
    (hy : (r, c) ∈ (⟨[2, 2], by decide, rfl⟩ : Composition 4).compDiagram) :
    (r, c) = (0, 0) ∨ (r, c) = (0, 1) ∨ (r, c) = (1, 0) ∨ (r, c) = (1, 1) := by
  rw [Composition.mem_compDiagram_iff] at hy
  rcases hy with ⟨hr, hc⟩; change r < 2 at hr
  rcases r with _ | _ | r
  · change c < 2 at hc; rcases c with _ | _ | c <;>
      (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | omega)
  · change c < 2 at hc; rcases c with _ | _ | c <;>
      (first | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
  · omega

private lemma mem_comp211_cases {r c : ℕ}
    (hy : (r, c) ∈ (⟨[2, 1, 1], by decide, rfl⟩ : Composition 4).compDiagram) :
    (r, c) = (0, 0) ∨ (r, c) = (0, 1) ∨ (r, c) = (1, 0) ∨ (r, c) = (2, 0) := by
  rw [Composition.mem_compDiagram_iff] at hy
  rcases hy with ⟨hr, hc⟩; change r < 3 at hr
  rcases r with _ | _ | _ | r
  · change c < 2 at hc; rcases c with _ | _ | c <;>
      (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | omega)
  · change c < 1 at hc; rcases c with _ | c <;>
      (first | exact Or.inr (Or.inr (Or.inl rfl)) | omega)
  · change c < 1 at hc; rcases c with _ | c <;>
      (first | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
  · omega

private lemma mem_comp13_cases {r c : ℕ}
    (hy : (r, c) ∈ (⟨[1, 3], by decide, rfl⟩ : Composition 4).compDiagram) :
    (r, c) = (0, 0) ∨ (r, c) = (1, 0) ∨ (r, c) = (1, 1) ∨ (r, c) = (1, 2) := by
  rw [Composition.mem_compDiagram_iff] at hy
  rcases hy with ⟨hr, hc⟩; change r < 2 at hr
  rcases r with _ | _ | r
  · change c < 1 at hc; rcases c with _ | c <;> (first | exact Or.inl rfl | omega)
  · change c < 3 at hc; rcases c with _ | _ | _ | c <;>
      (first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
        exact Or.inr (Or.inr (Or.inr rfl)) | omega)
  · omega

private lemma mem_comp112_cases {r c : ℕ}
    (hy : (r, c) ∈ (⟨[1, 1, 2], by decide, rfl⟩ : Composition 4).compDiagram) :
    (r, c) = (0, 0) ∨ (r, c) = (1, 0) ∨ (r, c) = (2, 0) ∨ (r, c) = (2, 1) := by
  rw [Composition.mem_compDiagram_iff] at hy
  rcases hy with ⟨hr, hc⟩; change r < 3 at hr
  rcases r with _ | _ | _ | r
  · change c < 1 at hc; rcases c with _ | c <;> (first | exact Or.inl rfl | omega)
  · change c < 1 at hc; rcases c with _ | c <;> (first | exact Or.inr (Or.inl rfl) | omega)
  · change c < 2 at hc; rcases c with _ | _ | c <;>
      (first | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
  · omega

/-- Explicit evaluation of $\varphi_3$ at $k = 0$, $S_1 = S_2 = \{0, 1, 2\}$, sending the empty
tableau pair to `(source [4], source [4])`. -/
theorem varphiEquiv_three_zero_univ :
    varphiEquiv 3
      ⟨0, ⟨Finset.univ, by decide⟩, ⟨Finset.univ, by decide⟩,
       Composition.ones 0,
       StandardImmaculateTableau.source (Composition.ones 0),
       StandardImmaculateTableau.source (Composition.ones 0)⟩ =
      ⟨Composition.single 4 (by decide),
       StandardImmaculateTableau.source (Composition.single 4 (by decide)),
       StandardImmaculateTableau.source (Composition.single 4 (by decide))⟩ := by
  rw [varphiEquiv_apply]
  refine sitPair_eq_four rfl ?_ ?_ <;>
  · intro ⟨r, c⟩ hx hy
    have hy' := hy
    rw [Composition.mem_compDiagram_iff] at hy'
    have hr : r = 0 := by simpa using hy'.1
    subst hr
    rcases c with _ | j
    · simp [StandardImmaculateTableau.source_apply]
    · have hj : j < 3 - 0 := by
        have hc := hy'.2
        dsimp only at hc
        simp only [Composition.single_blocks, List.getD_cons_zero] at hc
        omega
      rw [sitInsert_zero_succ _ _ _ hx hj,
        orderEmbOfFin_eq_fun _ (fun x : Fin 3 ↦ x) (fun _ ↦ Finset.mem_univ _) strictMono_id]
      simp [StandardImmaculateTableau.source_apply]

/-- Explicit evaluation of $\varphi_3$ at $k = 1$, $S_1 = \{1, 2\}$, $S_2 = \{0, 1\}$, yielding a
pair of shape $[3, 1]$. -/
theorem varphiEquiv_three_one :
    let α : Composition 4 := ⟨[3, 1], by decide, rfl⟩
    let T₃ : StandardImmaculateTableau α :=
      ⟨fun p ↦ match p.1 with | (0, 0) => 0 | (0, 1) => 2 | (0, 2) => 3 | _ => 1,
       by decide, by decide, by decide⟩
    let T₄ : StandardImmaculateTableau α :=
      ⟨fun p ↦ match p.1 with | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 2 | _ => 3,
       by decide, by decide, by decide⟩
    varphiEquiv 3
      ⟨1, ⟨{1, 2}, by decide⟩, ⟨{0, 1}, by decide⟩,
       Composition.single 1 (by decide),
       StandardImmaculateTableau.source (Composition.single 1 (by decide)),
       StandardImmaculateTableau.source (Composition.single 1 (by decide))⟩ =
      ⟨α, T₃, T₄⟩ := by
  rw [varphiEquiv_apply]
  refine sitPair_eq_four rfl ?_ ?_
  · intro ⟨r, c⟩ hx hy
    have hS := orderEmbOfFin_eq_fun (by decide : ({1, 2} : Finset (Fin 3)).card = 2)
      (fun x : Fin 2 ↦ if x = 0 then 1 else 2) (by decide) (by decide)
    have hC := orderEmbOfFin_eq_fun (card_univ_sdiff_eq (1 : Fin 4) ⟨{1, 2}, by decide⟩)
      (fun _ : Fin 1 ↦ (0 : Fin 3)) (by decide) (by decide)
    rcases mem_comp31_cases hy with h | h | h | h <;> cases h
    · simp
    · rw [sitInsert_zero_succ _ _ _ hx (by decide), hS]; rfl
    · rw [sitInsert_zero_succ _ _ _ hx (by decide), hS]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide), hC]; rfl
  · intro ⟨r, c⟩ hx hy
    have hS := orderEmbOfFin_eq_fun (by decide : ({0, 1} : Finset (Fin 3)).card = 2)
      (fun x : Fin 2 ↦ if x = 0 then 0 else 1) (by decide) (by decide)
    have hC := orderEmbOfFin_eq_fun (card_univ_sdiff_eq (1 : Fin 4) ⟨{0, 1}, by decide⟩)
      (fun _ : Fin 1 ↦ (2 : Fin 3)) (by decide) (by decide)
    rcases mem_comp31_cases hy with h | h | h | h <;> cases h
    · simp
    · rw [sitInsert_zero_succ _ _ _ hx (by decide), hS]; rfl
    · rw [sitInsert_zero_succ _ _ _ hx (by decide), hS]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide), hC]; rfl

/-- Explicit evaluation of $\varphi_3$ at $k = 2$, $S_1 = \{2\}$, $S_2 = \{0\}$,
$\beta = (2)$, yielding a pair of shape $[2, 2]$. -/
theorem varphiEquiv_three_two_two :
    let α : Composition 4 := ⟨[2, 2], by decide, rfl⟩
    let T₃ : StandardImmaculateTableau α :=
      ⟨fun p ↦ match p.1 with | (0, 0) => 0 | (0, 1) => 3 | (1, 0) => 1 | _ => 2,
       by decide, by decide, by decide⟩
    let T₄ : StandardImmaculateTableau α :=
      ⟨fun p ↦ match p.1 with | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | _ => 3,
       by decide, by decide, by decide⟩
    varphiEquiv 3
      ⟨2, ⟨{2}, by decide⟩, ⟨{0}, by decide⟩,
       Composition.single 2 (by decide),
       StandardImmaculateTableau.source (Composition.single 2 (by decide)),
       StandardImmaculateTableau.source (Composition.single 2 (by decide))⟩ =
      ⟨α, T₃, T₄⟩ := by
  rw [varphiEquiv_apply]
  refine sitPair_eq_four rfl ?_ ?_
  · intro ⟨r, c⟩ hx hy
    have hS := orderEmbOfFin_eq_fun (by decide : ({2} : Finset (Fin 3)).card = 1)
      (fun _ : Fin 1 ↦ (2 : Fin 3)) (by decide) (by decide)
    have hC := orderEmbOfFin_eq_fun (card_univ_sdiff_eq (2 : Fin 4) ⟨{2}, by decide⟩)
      (fun x : Fin 2 ↦ if x = 0 then 0 else 1) (by decide) (by decide)
    rcases mem_comp22_cases hy with h | h | h | h <;> cases h
    · simp
    · rw [sitInsert_zero_succ _ _ _ hx (by decide), hS]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (0 : Fin 2).1), hC]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (1 : Fin 2).1), hC]; rfl
  · intro ⟨r, c⟩ hx hy
    have hS := orderEmbOfFin_eq_fun (by decide : ({0} : Finset (Fin 3)).card = 1)
      (fun _ : Fin 1 ↦ (0 : Fin 3)) (by decide) (by decide)
    have hC := orderEmbOfFin_eq_fun (card_univ_sdiff_eq (2 : Fin 4) ⟨{0}, by decide⟩)
      (fun x : Fin 2 ↦ if x = 0 then 1 else 2) (by decide) (by decide)
    rcases mem_comp22_cases hy with h | h | h | h <;> cases h
    · simp
    · rw [sitInsert_zero_succ _ _ _ hx (by decide), hS]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (0 : Fin 2).1), hC]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (1 : Fin 2).1), hC]; rfl

/-- Explicit evaluation of $\varphi_3$ at $k = 2$, $S_1 = \{0\}$, $S_2 = \{1\}$,
$\beta = (1, 1)$, yielding a pair of shape $[2, 1, 1]$. -/
theorem varphiEquiv_three_two_ones :
    let α : Composition 4 := ⟨[2, 1, 1], by decide, rfl⟩
    let T₃ : StandardImmaculateTableau α :=
      ⟨fun p ↦ match p.1 with | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | _ => 3,
       by decide, by decide, by decide⟩
    let T₄ : StandardImmaculateTableau α :=
      ⟨fun p ↦ match p.1 with | (0, 0) => 0 | (0, 1) => 2 | (1, 0) => 1 | _ => 3,
       by decide, by decide, by decide⟩
    varphiEquiv 3
      ⟨2, ⟨{0}, by decide⟩, ⟨{1}, by decide⟩,
       Composition.ones 2,
       StandardImmaculateTableau.source (Composition.ones 2),
       StandardImmaculateTableau.source (Composition.ones 2)⟩ =
      ⟨α, T₃, T₄⟩ := by
  rw [varphiEquiv_apply]
  refine sitPair_eq_four rfl ?_ ?_
  · intro ⟨r, c⟩ hx hy
    have hS := orderEmbOfFin_eq_fun (by decide : ({0} : Finset (Fin 3)).card = 1)
      (fun _ : Fin 1 ↦ (0 : Fin 3)) (by decide) (by decide)
    have hC := orderEmbOfFin_eq_fun (card_univ_sdiff_eq (2 : Fin 4) ⟨{0}, by decide⟩)
      (fun x : Fin 2 ↦ if x = 0 then 1 else 2) (by decide) (by decide)
    rcases mem_comp211_cases hy with h | h | h | h <;> cases h
    · simp
    · rw [sitInsert_zero_succ _ _ _ hx (by decide), hS]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (0 : Fin 2).1), hC]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (1 : Fin 2).1), hC]; rfl
  · intro ⟨r, c⟩ hx hy
    have hS := orderEmbOfFin_eq_fun (by decide : ({1} : Finset (Fin 3)).card = 1)
      (fun _ : Fin 1 ↦ (1 : Fin 3)) (by decide) (by decide)
    have hC := orderEmbOfFin_eq_fun (card_univ_sdiff_eq (2 : Fin 4) ⟨{1}, by decide⟩)
      (fun x : Fin 2 ↦ if x = 0 then 0 else 2) (by decide) (by decide)
    rcases mem_comp211_cases hy with h | h | h | h <;> cases h
    · simp
    · rw [sitInsert_zero_succ _ _ _ hx (by decide), hS]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (0 : Fin 2).1), hC]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (1 : Fin 2).1), hC]; rfl

/-- Explicit evaluation of $\varphi_3$ at $k = 3$, $S_1 = S_2 = \varnothing$,
$\beta = (3)$, yielding a pair of shape $[1, 3]$. -/
theorem varphiEquiv_three_three_single :
    let α : Composition 4 := ⟨[1, 3], by decide, rfl⟩
    let T : StandardImmaculateTableau α :=
      ⟨fun p ↦ match p.1 with | (0, 0) => 0 | (1, 0) => 1 | (1, 1) => 2 | _ => 3,
       by decide, by decide, by decide⟩
    varphiEquiv 3
      ⟨3, ⟨∅, by decide⟩, ⟨∅, by decide⟩,
       Composition.single 3 (by decide),
       StandardImmaculateTableau.source (Composition.single 3 (by decide)),
       StandardImmaculateTableau.source (Composition.single 3 (by decide))⟩ =
      ⟨α, T, T⟩ := by
  rw [varphiEquiv_apply]
  refine sitPair_eq_four rfl ?_ ?_ <;>
  · intro ⟨r, c⟩ hx hy
    have hC := orderEmbOfFin_eq_fun (card_univ_sdiff_eq (3 : Fin 4) ⟨∅, by decide⟩)
      (fun x : Fin 3 ↦ x) (by decide) strictMono_id
    rcases mem_comp13_cases hy with h | h | h | h <;> cases h
    · simp
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (0 : Fin 3).1), hC]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (1 : Fin 3).1), hC]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [Composition.sizeUpTo] : _ = (2 : Fin 3).1), hC]; rfl

/-- Explicit evaluation of $\varphi_3$ at $k = 3$, $S_1 = S_2 = \varnothing$,
$\beta = (1, 2)$, yielding a pair of shape $[1, 1, 2]$. -/
theorem varphiEquiv_three_three_oneTwo :
    let α : Composition 4 := ⟨[1, 1, 2], by decide, rfl⟩
    let β : Composition 3 := ⟨[1, 2], by decide, rfl⟩
    let T : StandardImmaculateTableau α :=
      ⟨fun p ↦ match p.1 with | (0, 0) => 0 | (1, 0) => 1 | (2, 0) => 2 | _ => 3,
       by decide, by decide, by decide⟩
    varphiEquiv 3
      ⟨3, ⟨∅, by decide⟩, ⟨∅, by decide⟩,
       β,
       StandardImmaculateTableau.source β,
       StandardImmaculateTableau.source β⟩ =
      ⟨α, T, T⟩ := by
  intro α β T
  rw [varphiEquiv_apply]
  refine sitPair_eq_four rfl ?_ ?_ <;>
  · intro ⟨r, c⟩ hx hy
    have hC := orderEmbOfFin_eq_fun (card_univ_sdiff_eq (3 : Fin 4) ⟨∅, by decide⟩)
      (fun x : Fin 3 ↦ x) (by decide) strictMono_id
    rcases mem_comp112_cases hy with h | h | h | h <;> cases h
    · simp
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [β, Composition.sizeUpTo] : _ = (0 : Fin 3).1), hC]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [β, Composition.sizeUpTo] : _ = (1 : Fin 3).1), hC]; rfl
    · rw [sitInsert_succ _ _ _ hx (by decide),
        source_eq_of_val _ _ (by simp [β, Composition.sizeUpTo] : _ = (2 : Fin 3).1), hC]; rfl

end Examples

end Papers.arxiv_2507_02539
