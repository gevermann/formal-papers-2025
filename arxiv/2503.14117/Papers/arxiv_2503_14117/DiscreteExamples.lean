module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno P. Cavalar, Igor C. Oliveira,
   "Boolean Circuit Complexity and Two-Dimensional Cover Problems", arXiv:2503.14117,
   https://arxiv.org/abs/2503.14117, DOI: https://doi.org/10.1145/3718746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Monotone.Set
public import Papers.arxiv_2503_14117.DiscreteComplexity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Canonical Discrete Spaces and Bridge to `Cslib.Circuits`

This module formalizes Section 2.2 (`ss:circuit_complexity`, `ss:graph_complexity`,
`ss:d_dim_graph_complexity`, `ss:comb_rect`) of Bruno P. Cavalar and Igor C. Oliveira,
*"Boolean Circuit Complexity and Two-Dimensional Cover Problems"* (`arXiv:2503.14117`),
together with an exact correspondence between discrete intersection complexity
`D_∩(A | B)` and `Cslib.Circuits.ecomplexityFrom` over `Monotone.setInterpretation`.

## Main definitions

* `Papers.arxiv_2503_14117.Assignment`, `boolTrueSet`, `litSet`, `deMorganGens` (`B_n`),
  `monotoneGens` (`B_n^mon`), `boolSize`, `boolSizeAnd`, `boolSizeOr`.
* `Papers.arxiv_2503_14117.rowStar`, `colStar`, `bipartiteStarGens` (`G_{N,M}`),
  `cliqueGens` (`K_{N,M}`).
* `Papers.arxiv_2503_14117.highDimSlice`, `highDimStarGens` (`G_N^(d)`).
* `Papers.arxiv_2503_14117.combRectGens` (`R_{N,N}`).

## Main results

* `boolSizeAnd_eq_boolSizeOr_not`: Boolean duality `size_∧(f) = size_∨(¬f)`.
* `interComp_bipartiteStarGens_le_min`: `D_∩(G | G_{N,M}) ≤ min(N, M)`.
* `interComp_cliqueGens_eq_bipartiteStarGens`: `D_∩(G | K_{N,M}) = D_∩(G | G_{N,M})`.
* `card_highDimStarGens`: `|G_N^(d)| = d * N` for `2 ≤ N`.
* `discComp_combRectGens_le`, `interComp_combRectGens_eq_zero`: rectangle bounds.
* `interComp_eq_cslib_ecomplexityFrom`: exact equivalence with `Cslib.Circuits.ecomplexityFrom`.
-/

public section

namespace Papers.arxiv_2503_14117

/-! ## 1. Boolean Circuit Complexity (`ss:circuit_complexity`) -/

/-- Boolean assignment on `m` variables. -/
abbrev Assignment (m : ℕ) := Fin m → Bool

/-- True set `f⁻¹(1) ⊆ Assignment m` of a Boolean function `f : Assignment m → Bool`. -/
def boolTrueSet {m : ℕ} (f : Assignment m → Bool) : Finset (Assignment m) :=
  Finset.univ.filter fun x ↦ f x = true

/-- Membership characterization of `boolTrueSet`. -/
@[simp] theorem mem_boolTrueSet {m : ℕ} (f : Assignment m → Bool) (x : Assignment m) :
    x ∈ boolTrueSet f ↔ f x = true := by
  simp [boolTrueSet]

/-- Complement of `boolTrueSet f` is `boolTrueSet (fun x ↦ !f x)`. -/
@[simp] theorem complSet_boolTrueSet {m : ℕ} (f : Assignment m → Bool) :
    complSet (boolTrueSet f) = boolTrueSet (fun x ↦ !f x) := by
  ext x; simp

/-- Literal subcube `{x : Assignment m | x k = b}`. -/
def litSet {m : ℕ} (k : Fin m) (b : Bool) : Finset (Assignment m) :=
  Finset.univ.filter fun x : Assignment m ↦ x k = b

/-- Membership characterization of `litSet`. -/
@[simp] theorem mem_litSet {m : ℕ} (k : Fin m) (b : Bool) (x : Assignment m) :
    x ∈ litSet k b ↔ x k = b := by
  simp [litSet]

/-- De Morgan literal generators `B_m = {{x | x_k = 1}, {x | x_k = 0} : k ∈ Fin m}`. -/
def deMorganGens (m : ℕ) : Finset (Finset (Assignment m)) :=
  (Finset.univ.image fun k : Fin m ↦ litSet k true) ∪
  (Finset.univ.image fun k : Fin m ↦ litSet k false)

/-- Monotone circuit generators `B_m^mon = {x_1, ..., x_m, ∅, univ}`. -/
def monotoneGens (m : ℕ) : Finset (Finset (Assignment m)) :=
  insert ∅ (insert Finset.univ (Finset.univ.image fun k : Fin m ↦ litSet k true))

/-- Every positive literal belongs to `monotoneGens m`. -/
theorem litSet_mem_monotoneGens {m : ℕ} (k : Fin m) :
    litSet k true ∈ monotoneGens m :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ k)))

/-- Membership characterization of `monotoneGens m`. -/
theorem mem_monotoneGens_iff {m : ℕ} {L : Finset (Assignment m)} :
    L ∈ monotoneGens m ↔ L = ∅ ∨ L = Finset.univ ∨ ∃ k : Fin m, L = litSet k true := by
  simp only [monotoneGens, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Every literal belongs to `deMorganGens m`. -/
theorem litSet_mem_deMorganGens {m : ℕ} (k : Fin m) (b : Bool) :
    litSet k b ∈ deMorganGens m := by
  cases b
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- Membership characterization of `deMorganGens m`. -/
theorem mem_deMorganGens_iff {m : ℕ} {L : Finset (Assignment m)} :
    L ∈ deMorganGens m ↔ ∃ (k : Fin m) (b : Bool), L = litSet k b := by
  constructor
  · intro hL
    rcases Finset.mem_union.mp hL with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩; exact ⟨k, true, rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩; exact ⟨k, false, rfl⟩
  · rintro ⟨k, b, rfl⟩
    exact litSet_mem_deMorganGens k b

/-- Cardinality upper bound `|B_m| ≤ 2 * m`. -/
theorem card_deMorganGens_le (m : ℕ) : (deMorganGens m).card ≤ 2 * m := by
  calc (deMorganGens m).card
      ≤ (Finset.univ.image fun k : Fin m ↦ litSet k true).card +
        (Finset.univ.image fun k : Fin m ↦ litSet k false).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * m := by simp; omega

/-- `deMorganGens m` is invariant under set complementation. -/
theorem deMorganGens_self_dual (m : ℕ) :
    (deMorganGens m).image complSet = deMorganGens m := by
  have hlit_c : ∀ (k : Fin m) (b : Bool), complSet (litSet k b) = litSet k (!b) := by
    intro k b; ext x; cases b <;> simp
  ext L
  simp only [deMorganGens, Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨M, (⟨k, rfl⟩ | ⟨k, rfl⟩), rfl⟩
    · exact Or.inr ⟨k, (hlit_c k true).symm⟩
    · exact Or.inl ⟨k, (hlit_c k false).symm⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨litSet k false, Or.inr ⟨k, rfl⟩, hlit_c k false⟩
    · exact ⟨litSet k true, Or.inl ⟨k, rfl⟩, hlit_c k true⟩

/-- For `1 ≤ m`, every subset `A ⊆ Assignment m` is reachable from `deMorganGens m`. -/
theorem reachableFrom_deMorganGens {m : ℕ} (hm : 1 ≤ m) (A : Finset (Assignment m)) :
    ReachableFrom A (deMorganGens m) := by
  by_cases hA : A.Nonempty
  · rw [reachableFrom_iff_of_nonempty hA]
    refine ⟨?_, ?_⟩
    · intro x _
      let k₀ : Fin m := ⟨0, hm⟩
      exact ⟨litSet k₀ (x k₀), litSet_mem_deMorganGens k₀ (x k₀), by simp⟩
    · intro a ha b hb hle
      have hne : a ≠ b := fun hab ↦ (Finset.mem_sdiff.mp hb).2 (hab ▸ ha)
      have hex : ∃ k : Fin m, a k ≠ b k := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex
      have hbk := (charVec_le_iff _ a b).mp hle (litSet k (a k))
        (litSet_mem_deMorganGens k (a k)) (by simp)
      simp only [mem_litSet] at hbk
      exact hk hbk.symm
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    let k₀ : Fin m := ⟨0, hm⟩
    rw [reachableFrom_iff]
    refine ⟨[⟨.inter, litSet k₀ true, litSet k₀ false⟩], (generatesFrom_iff _ _ _).mpr
      ⟨List.cons_ne_nil _ _, (validSteps_singleton _ _).mpr
        ⟨litSet_mem_deMorganGens k₀ true, litSet_mem_deMorganGens k₀ false⟩, ?_⟩⟩
    ext x; simp

/-- De Morgan Boolean circuit size `size(f) = D(f⁻¹(1) | B_n)`. -/
noncomputable def boolSize {n : ℕ} (f : Assignment n → Bool) : ℕ∞ :=
  discComp (boolTrueSet f) (deMorganGens n)

/-- De Morgan AND-gate complexity `size_∧(f) = D_∩(f⁻¹(1) | B_n)`. -/
noncomputable def boolSizeAnd {n : ℕ} (f : Assignment n → Bool) : ℕ∞ :=
  interComp (boolTrueSet f) (deMorganGens n)

/-- De Morgan OR-gate complexity `size_∨(f) = D_∪(f⁻¹(1) | B_n)`. -/
noncomputable def boolSizeOr {n : ℕ} (f : Assignment n → Bool) : ℕ∞ :=
  unionComp (boolTrueSet f) (deMorganGens n)

/-- Unfolding equality for `boolSize`. -/
theorem boolSize_eq_discComp {n : ℕ} (f : Assignment n → Bool) :
    boolSize f = discComp (boolTrueSet f) (deMorganGens n) := by rfl

/-- Unfolding equality for `boolSizeAnd`. -/
theorem boolSizeAnd_eq_interComp {n : ℕ} (f : Assignment n → Bool) :
    boolSizeAnd f = interComp (boolTrueSet f) (deMorganGens n) := by rfl

/-- Unfolding equality for `boolSizeOr`. -/
theorem boolSizeOr_eq_unionComp {n : ℕ} (f : Assignment n → Bool) :
    boolSizeOr f = unionComp (boolTrueSet f) (deMorganGens n) := by rfl

/-- Additivity for Boolean circuits: `size_∧(f) + size_∨(f) ≤ size(f)`. -/
theorem boolSizeAnd_add_boolSizeOr_le_boolSize {n : ℕ} (f : Assignment n → Bool) :
    boolSizeAnd f + boolSizeOr f ≤ boolSize f :=
  interComp_add_unionComp_le_discComp (boolTrueSet f) (deMorganGens n)

/-- Boolean duality: `size_∧(f) = size_∨(¬f)` (`rk:transf`, `ss:nondet_graph_complexity`). -/
theorem boolSizeAnd_eq_boolSizeOr_not {n : ℕ} (f : Assignment n → Bool) :
    boolSizeAnd f = boolSizeOr (fun x ↦ !f x) := by
  unfold boolSizeAnd boolSizeOr
  rw [← interComp_compl_eq_unionComp, complSet_boolTrueSet, deMorganGens_self_dual]
  have hnot : (fun x ↦ !(!f x)) = f := funext fun x ↦ Bool.not_not (f x)
  rw [hnot]

/-! ## 2. Bipartite Graph Complexity and Clique Complexity (`ss:graph_complexity`) -/

/-- Row star `R_i = {(i, j) | j ∈ Fin M}` in `Fin N × Fin M`. -/
def rowStar (N M : ℕ) (i : Fin N) : Finset (Fin N × Fin M) :=
  Finset.univ.filter fun p : Fin N × Fin M ↦ p.1 = i

/-- Column star `C_j = {(i, j) | i ∈ Fin N}` in `Fin N × Fin M`. -/
def colStar (N M : ℕ) (j : Fin M) : Finset (Fin N × Fin M) :=
  Finset.univ.filter fun p : Fin N × Fin M ↦ p.2 = j

/-- Membership characterization of `rowStar`. -/
@[simp] theorem mem_rowStar {N M : ℕ} (i : Fin N) (p : Fin N × Fin M) :
    p ∈ rowStar N M i ↔ p.1 = i := by
  simp [rowStar]

/-- Membership characterization of `colStar`. -/
@[simp] theorem mem_colStar {N M : ℕ} (j : Fin M) (p : Fin N × Fin M) :
    p ∈ colStar N M j ↔ p.2 = j := by
  simp [colStar]

/-- Bipartite star generators `G_{N,M} = {R_i} ∪ {C_j}`. -/
def bipartiteStarGens (N M : ℕ) : Finset (Finset (Fin N × Fin M)) :=
  (Finset.univ.image (rowStar N M)) ∪ (Finset.univ.image (colStar N M))

/-- Every row star belongs to `bipartiteStarGens N M`. -/
theorem rowStar_mem_bipartiteStarGens (N M : ℕ) (i : Fin N) :
    rowStar N M i ∈ bipartiteStarGens N M :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Every column star belongs to `bipartiteStarGens N M`. -/
theorem colStar_mem_bipartiteStarGens (N M : ℕ) (j : Fin M) :
    colStar N M j ∈ bipartiteStarGens N M :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Membership characterization of `bipartiteStarGens N M`. -/
theorem mem_bipartiteStarGens_iff {N M : ℕ} {X : Finset (Fin N × Fin M)} :
    X ∈ bipartiteStarGens N M ↔
      (∃ i : Fin N, X = rowStar N M i) ∨ (∃ j : Fin M, X = colStar N M j) := by
  constructor
  · intro hX
    rcases Finset.mem_union.mp hX with hr | hc
    · rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩; exact Or.inl ⟨i, rfl⟩
    · rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact rowStar_mem_bipartiteStarGens N M i
    · exact colStar_mem_bipartiteStarGens N M j

/-- Cardinality upper bound `|G_{N,M}| ≤ N + M`. -/
theorem card_bipartiteStarGens_le (N M : ℕ) :
    (bipartiteStarGens N M).card ≤ N + M := by
  calc
    (bipartiteStarGens N M).card
      ≤ (Finset.univ.image (rowStar N M)).card + (Finset.univ.image (colStar N M)).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin N)).card + (Finset.univ : Finset (Fin M)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = N + M := by simp

/-- Every non-empty bipartite graph `G ⊆ Fin N × Fin M` is reachable from `G_{N,M}`. -/
theorem reachableFrom_bipartiteStarGens {N M : ℕ} {G : Finset (Fin N × Fin M)}
    (hG : G.Nonempty) : ReachableFrom G (bipartiteStarGens N M) := by
  rw [reachableFrom_iff_of_nonempty hG]
  refine ⟨fun p _ ↦ ⟨rowStar N M p.1, rowStar_mem_bipartiteStarGens N M p.1, by simp⟩, ?_⟩
  intro a ha b hb hle
  have hne : a ≠ b := fun hab ↦ (Finset.mem_sdiff.mp hb).2 (hab ▸ ha)
  have hrow := (charVec_le_iff _ a b).mp hle (rowStar N M a.1)
    (rowStar_mem_bipartiteStarGens N M a.1) (by simp)
  have hcol := (charVec_le_iff _ a b).mp hle (colStar N M a.2)
    (colStar_mem_bipartiteStarGens N M a.2) (by simp)
  simp only [mem_rowStar, mem_colStar] at hrow hcol
  exact hne (Prod.ext hrow.symm hcol.symm)

/-- Row-wise upper bound: for every non-empty `G ⊆ Fin N × Fin M`, `D_∩(G | G_{N,M}) ≤ N`. -/
theorem interComp_bipartiteStarGens_le_left {N M : ℕ} {G : Finset (Fin N × Fin M)}
    (hG : G.Nonempty) : interComp G (bipartiteStarGens N M) ≤ N := by
  let activeRows : Finset (Fin N) := G.image Prod.fst
  have hAR : activeRows.Nonempty := hG.image Prod.fst
  have build_rows : ∀ L : List (Fin N), (∀ i ∈ L, i ∈ activeRows) →
      ∃ P : List (GenStep (Fin N × Fin M)),
        ValidSteps (bipartiteStarGens N M) P ∧
        interCount P ≤ L.length ∧
        ∀ i ∈ L, (G.filter fun p ↦ p.1 = i) ∈ endPool (bipartiteStarGens N M) P := by
    intro L hL
    induction L with
    | nil => exact ⟨[], by simp, by simp, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons i tl ih =>
      obtain ⟨P₁, hv₁, hcnt₁, hmem₁⟩ := ih (fun r hr ↦ hL r (List.mem_cons_of_mem i hr))
      have hi : i ∈ activeRows := hL i List.mem_cons_self
      let cols : Finset (Fin M) := (G.filter fun p ↦ p.1 = i).image Prod.snd
      have hcols : cols.Nonempty := by
        rcases Finset.mem_image.mp hi with ⟨p, hpG, hp1⟩
        exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpG, hp1⟩, rfl⟩⟩
      obtain ⟨P₂, hv₂, hmem₂, hcnt₂, _⟩ := mem_endPool_biUnion_zero_inter
        (endPool (bipartiteStarGens N M) P₁) cols (colStar N M) hcols
        (fun j _ ↦ subset_endPool _ P₁ (colStar_mem_bipartiteStarGens N M j))
      let sI : GenStep (Fin N × Fin M) := ⟨.inter, rowStar N M i, cols.biUnion (colStar N M)⟩
      have hsI_eval : sI.eval = G.filter fun p ↦ p.1 = i := by
        ext ⟨u, v⟩
        simp only [sI, GenStep.eval_inter, Finset.mem_inter, mem_rowStar, Finset.mem_filter,
          Finset.mem_biUnion, mem_colStar, cols, Finset.mem_image]
        constructor
        · rintro ⟨rfl, ⟨j, ⟨⟨u', v'⟩, ⟨hG', rfl⟩, rfl⟩, rfl⟩⟩
          exact ⟨hG', rfl⟩
        · rintro ⟨hG', rfl⟩
          exact ⟨rfl, ⟨v, ⟨(u, v), ⟨hG', rfl⟩, rfl⟩, rfl⟩⟩
      refine ⟨P₁ ++ P₂ ++ [sI], ?_, ?_, ?_⟩
      · rw [validSteps_append, validSteps_append]
        refine ⟨⟨hv₁, hv₂⟩, ?_⟩
        rw [endPool_append, validSteps_singleton]
        exact ⟨subset_endPool _ P₂ (subset_endPool _ P₁ (rowStar_mem_bipartiteStarGens N M i)),
          hmem₂⟩
      · simp only [interCount_append, hcnt₂, List.length_cons, interCount_cons,
          interCount_nil, sI]
        dsimp
        omega
      · intro r hr
        rw [endPool_append, endPool_append]
        rcases List.mem_cons.mp hr with rfl | hrtl
        · rw [← hsI_eval]; simp
        · exact subset_endPool _ [sI] (subset_endPool _ P₂ (hmem₁ r hrtl))
  obtain ⟨P₁, hv₁, hcnt₁, hmem₁⟩ := build_rows activeRows.toList
    (fun i hi ↦ Finset.mem_toList.mp hi)
  obtain ⟨P₂, hv₂, hmem₂, hcnt₂, _⟩ := mem_endPool_biUnion_zero_inter
    (endPool (bipartiteStarGens N M) P₁) activeRows (fun i ↦ G.filter fun p ↦ p.1 = i) hAR
    (fun i hi ↦ hmem₁ i (Finset.mem_toList.mpr hi))
  have hbiEq : activeRows.biUnion (fun i ↦ G.filter fun p ↦ p.1 = i) = G := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, activeRows, Finset.mem_image]
    exact ⟨fun ⟨_, _, hG', _⟩ ↦ hG', fun hG' ↦ ⟨u, ⟨(u, v), hG', rfl⟩, hG', rfl⟩⟩
  rw [hbiEq] at hmem₂
  have hle := interComp_le_of_mem_endPool ((validSteps_append _ P₁ P₂).mpr ⟨hv₁, hv₂⟩)
    (by simpa [endPool_append] using hmem₂)
  calc
    interComp G (bipartiteStarGens N M) ≤ (interCount (P₁ ++ P₂) : ℕ∞) := hle
    _ ≤ (activeRows.card : ℕ∞) := by
      rw [interCount_append, hcnt₂, Nat.add_zero]
      exact_mod_cast (by simpa [Finset.length_toList] using hcnt₁)
    _ ≤ (N : ℕ∞) := by
      have : activeRows.card ≤ Fintype.card (Fin N) := Finset.card_le_univ activeRows
      simpa using (Nat.cast_le (α := ℕ∞)).mpr this

/-- Column-wise upper bound: for every non-empty `G ⊆ Fin N × Fin M`, `D_∩(G | G_{N,M}) ≤ M`. -/
theorem interComp_bipartiteStarGens_le_right {N M : ℕ} {G : Finset (Fin N × Fin M)}
    (hG : G.Nonempty) : interComp G (bipartiteStarGens N M) ≤ M := by
  let G' : Finset (Fin M × Fin N) := G.image Prod.swap
  have hG' : G'.Nonempty := hG.image Prod.swap
  have hle' := interComp_bipartiteStarGens_le_left hG'
  have hswap_gen : ∀ X ∈ bipartiteStarGens M N,
      X.image Prod.swap ∈ bipartiteStarGens N M := by
    intro X hX
    rcases Finset.mem_union.mp hX with hr | hc
    · rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      have heq : (rowStar M N j).image Prod.swap = colStar N M j := by
        ext ⟨u, v⟩; simp [eq_comm]
      rw [heq]; exact colStar_mem_bipartiteStarGens N M j
    · rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      have heq : (colStar M N i).image Prod.swap = rowStar N M i := by
        ext ⟨u, v⟩; simp [eq_comm]
      rw [heq]; exact rowStar_mem_bipartiteStarGens N M i
  have hmap_valid : ∀ (avail : Finset (Finset (Fin M × Fin N)))
      (P : List (GenStep (Fin M × Fin N))), ValidSteps avail P →
      ValidSteps (avail.image (Finset.image Prod.swap))
        (P.map fun s ↦ (⟨s.op, s.lhs.image Prod.swap, s.rhs.image Prod.swap⟩ :
          GenStep (Fin N × Fin M))) := by
    intro avail P hv
    induction P generalizing avail with
    | nil => simp
    | cons s rest ih =>
      rw [validSteps_cons] at hv
      rcases hv with ⟨hl, hr, hrest⟩
      rw [List.map_cons, validSteps_cons]
      refine ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hr, ?_⟩
      have heval : (GenStep.mk s.op (s.lhs.image Prod.swap) (s.rhs.image Prod.swap)).eval =
          s.eval.image Prod.swap := by
        rcases s with ⟨op, l, r⟩
        cases op
        · simp [Finset.image_union]
        · simp [Finset.image_inter _ _ Prod.swap_injective]
      rw [heval, ← Finset.image_insert]
      exact ih (insert s.eval avail) hrest
  have hle_trans : interComp G (bipartiteStarGens N M) ≤ interComp G' (bipartiteStarGens M N) := by
    rw [le_interComp_iff]
    intro P hP
    rw [generatesFrom_iff] at hP
    rcases hP with ⟨hne, hv, hlast⟩
    let Q : List (GenStep (Fin N × Fin M)) :=
      P.map fun s ↦ ⟨s.op, s.lhs.image Prod.swap, s.rhs.image Prod.swap⟩
    have hneQ : Q ≠ [] := fun hnil ↦ hne (List.map_eq_nil_iff.mp hnil)
    have hsub : (bipartiteStarGens M N).image (Finset.image Prod.swap) ⊆ bipartiteStarGens N M := by
      intro Y hY
      rcases Finset.mem_image.mp hY with ⟨X, hX, rfl⟩
      exact hswap_gen X hX
    have hgenQ : GeneratesFrom (bipartiteStarGens N M) G Q := by
      rw [generatesFrom_iff]
      refine ⟨hneQ, validSteps_mono hsub (hmap_valid _ P hv), ?_⟩
      rw [List.getLast_map hneQ]
      have heval : (GenStep.mk (P.getLast hne).op ((P.getLast hne).lhs.image Prod.swap)
          ((P.getLast hne).rhs.image Prod.swap)).eval = (P.getLast hne).eval.image Prod.swap := by
        rcases hgl : P.getLast hne with ⟨op, l, r⟩
        cases op
        · simp [Finset.image_union]
        · simp [Finset.image_inter _ _ Prod.swap_injective]
      rw [heval, hlast]
      ext ⟨u, v⟩
      simp [G']
    have hcntQ : interCount Q = interCount P := by
      have haux : ∀ L : List (GenStep (Fin M × Fin N)),
          interCount (L.map fun s ↦ (⟨s.op, s.lhs.image Prod.swap, s.rhs.image Prod.swap⟩ :
            GenStep (Fin N × Fin M))) = interCount L := by
        intro L
        induction L with
        | nil => simp
        | cons s rest ih => simp [ih]
      exact haux P
    simpa [hcntQ] using interComp_le hgenQ
  exact hle_trans.trans hle'

/-- **Section 2.2.2 observation (`ss:graph_complexity`)**: for every non-empty bipartite
graph `G ⊆ Fin N × Fin M`, `D_∩(G | G_{N,M}) ≤ min(N, M)`. -/
theorem interComp_bipartiteStarGens_le_min {N M : ℕ} {G : Finset (Fin N × Fin M)}
    (hG : G.Nonempty) : interComp G (bipartiteStarGens N M) ≤ (min N M : ℕ) := by
  rcases le_total N M with h | h
  · rw [min_eq_left h]; exact interComp_bipartiteStarGens_le_left hG
  · rw [min_eq_right h]; exact interComp_bipartiteStarGens_le_right hG

/-- Clique-complexity generators `K_{N,M} = {⋃_{i ∈ S} R_i} ∪ {⋃_{j ∈ T} C_j}`
(`ss:graph_complexity`, `main.tex:463`). -/
def cliqueGens (N M : ℕ) : Finset (Finset (Fin N × Fin M)) :=
  (Finset.univ.powerset.image fun S : Finset (Fin N) ↦ S.biUnion (rowStar N M)) ∪
  (Finset.univ.powerset.image fun T : Finset (Fin M) ↦ T.biUnion (colStar N M))

/-- `G_{N,M} ⊆ K_{N,M}`. -/
theorem bipartiteStarGens_subset_cliqueGens (N M : ℕ) :
    bipartiteStarGens N M ⊆ cliqueGens N M := by
  intro X hX
  rcases Finset.mem_union.mp hX with hr | hc
  · rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨{i}, Finset.mem_powerset.mpr
      (Finset.subset_univ _), by simp⟩)
  · rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨{j}, Finset.mem_powerset.mpr
      (Finset.subset_univ _), by simp⟩)

/-- **Section 2.2.2 observation (`main.tex:470`)**: for every non-empty graph `G`,
intersection clique complexity equals intersection graph complexity:
`D_∩(G | K_{N,M}) = D_∩(G | G_{N,M})`. -/
theorem interComp_cliqueGens_eq_bipartiteStarGens {N M : ℕ} {G : Finset (Fin N × Fin M)}
    (hG : G.Nonempty) :
    interComp G (cliqueGens N M) = interComp G (bipartiteStarGens N M) := by
  apply le_antisymm
  · exact interComp_mono_gens G (bipartiteStarGens_subset_cliqueGens N M)
  · rw [← interComp_insert_empty (bipartiteStarGens N M) hG]
    have hbuild : ∀ L : List (Finset (Fin N × Fin M)), (∀ X ∈ L, X ∈ cliqueGens N M) →
        ∃ Q : List (GenStep (Fin N × Fin M)),
          ValidSteps (insert ∅ (bipartiteStarGens N M)) Q ∧
          interCount Q = 0 ∧
          ∀ X ∈ L, X ∈ endPool (insert ∅ (bipartiteStarGens N M)) Q := by
      intro L hL
      induction L with
      | nil => exact ⟨[], by simp, by simp, fun _ h ↦ absurd h List.not_mem_nil⟩
      | cons X tl ih =>
        obtain ⟨Q₁, hv₁, hcnt₁, hmem₁⟩ := ih (fun Y hY ↦ hL Y (List.mem_cons_of_mem X hY))
        have hX : X ∈ cliqueGens N M := hL X List.mem_cons_self
        have hstep : ∃ Q₂ : List (GenStep (Fin N × Fin M)),
            ValidSteps (endPool (insert ∅ (bipartiteStarGens N M)) Q₁) Q₂ ∧
            X ∈ endPool (endPool (insert ∅ (bipartiteStarGens N M)) Q₁) Q₂ ∧
            interCount Q₂ = 0 := by
          rcases Finset.mem_union.mp hX with hr | hc
          · rcases Finset.mem_image.mp hr with ⟨S, _, rfl⟩
            obtain ⟨Q₂, hv₂, hm₂, hc₂, _⟩ := mem_endPool_biUnion_zero_inter_of_empty
              (endPool (insert ∅ (bipartiteStarGens N M)) Q₁)
              (subset_endPool _ Q₁ (Finset.mem_insert_self _ _)) S (rowStar N M)
              (fun i _ ↦ subset_endPool _ Q₁
                (Finset.mem_insert_of_mem (rowStar_mem_bipartiteStarGens N M i)))
            exact ⟨Q₂, hv₂, hm₂, hc₂⟩
          · rcases Finset.mem_image.mp hc with ⟨T, _, rfl⟩
            obtain ⟨Q₂, hv₂, hm₂, hc₂, _⟩ := mem_endPool_biUnion_zero_inter_of_empty
              (endPool (insert ∅ (bipartiteStarGens N M)) Q₁)
              (subset_endPool _ Q₁ (Finset.mem_insert_self _ _)) T (colStar N M)
              (fun j _ ↦ subset_endPool _ Q₁
                (Finset.mem_insert_of_mem (colStar_mem_bipartiteStarGens N M j)))
            exact ⟨Q₂, hv₂, hm₂, hc₂⟩
        obtain ⟨Q₂, hv₂, hm₂, hc₂⟩ := hstep
        refine ⟨Q₁ ++ Q₂, (validSteps_append _ Q₁ Q₂).mpr ⟨hv₁, hv₂⟩, by simp [hcnt₁, hc₂], ?_⟩
        intro Y hY
        rw [endPool_append]
        rcases List.mem_cons.mp hY with rfl | hYtl
        · exact hm₂
        · exact subset_endPool _ Q₂ (hmem₁ Y hYtl)
    obtain ⟨Q, hvQ, hcntQ, hmemQ⟩ := hbuild (cliqueGens N M).toList
      (fun X hX ↦ Finset.mem_toList.mp hX)
    have hsubQ : cliqueGens N M ⊆ endPool (insert ∅ (bipartiteStarGens N M)) Q :=
      fun X hX ↦ hmemQ X (Finset.mem_toList.mpr hX)
    rw [le_interComp_iff]
    intro P hP
    rw [generatesFrom_iff] at hP
    rcases hP with ⟨hne, hvP, hlast⟩
    have hgen : GeneratesFrom (insert ∅ (bipartiteStarGens N M)) G (Q ++ P) := by
      have hne' : Q ++ P ≠ [] := List.append_ne_nil_of_right_ne_nil Q hne
      rw [generatesFrom_iff]
      refine ⟨hne', (validSteps_append _ Q P).mpr ⟨hvQ, validSteps_mono hsubQ hvP⟩, ?_⟩
      rw [getLast_append_right Q hne' hne, hlast]
    simpa [interCount_append, hcntQ] using interComp_le hgen

/-! ## 3. Higher-Dimensional Graph Complexity and Combinatorial Rectangles -/

/-- Higher-dimensional coordinate slice `{x : Fin d → Fin N | x k = a}`
(`ss:d_dim_graph_complexity`). -/
def highDimSlice (d N : ℕ) (k : Fin d) (a : Fin N) : Finset (Fin d → Fin N) :=
  Finset.univ.filter fun x : Fin d → Fin N ↦ x k = a

/-- Higher-dimensional graph complexity generator family `G_N^(d)`. -/
def highDimStarGens (d N : ℕ) : Finset (Finset (Fin d → Fin N)) :=
  (Finset.univ : Finset (Fin d × Fin N)).image fun p ↦ highDimSlice d N p.1 p.2

/-- Cardinality bound `|G_N^(d)| ≤ d * N`. -/
theorem card_highDimStarGens_le (d N : ℕ) : (highDimStarGens d N).card ≤ d * N := by
  calc
    (highDimStarGens d N).card ≤ (Finset.univ : Finset (Fin d × Fin N)).card :=
      Finset.card_image_le
    _ = d * N := by simp

/-- Exact cardinality `|G_N^(d)| = d * N` for `2 ≤ N` (`ss:d_dim_graph_complexity`). -/
theorem card_highDimStarGens {d N : ℕ} (hN : 2 ≤ N) :
    (highDimStarGens d N).card = d * N := by
  unfold highDimStarGens
  rw [Finset.card_image_of_injective]
  · simp
  · rintro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ heq
    dsimp only at heq
    have h1 : k₁ = k₂ := by
      by_contra hne
      let b : Fin N := if a₂ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hb : b ≠ a₂ := by
        dsimp only [b]; split_ifs with h0
        · rw [h0]; intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
        · exact Ne.symm h0
      let x : Fin d → Fin N := fun j ↦ if j = k₁ then a₁ else b
      have hx1 : x ∈ highDimSlice d N k₁ a₁ := by simp [highDimSlice, x]
      have hx2 : x ∈ highDimSlice d N k₂ a₂ := heq ▸ hx1
      simp only [highDimSlice, Finset.mem_filter, Finset.mem_univ, true_and, x,
        ite_eq_right (Ne.symm hne)] at hx2
      exact hb hx2
    subst h1
    have hx : (fun _ : Fin d ↦ a₁) ∈ highDimSlice d N k₁ a₁ := by simp [highDimSlice]
    have hx2 : (fun _ : Fin d ↦ a₁) ∈ highDimSlice d N k₁ a₂ := heq ▸ hx
    simp only [highDimSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    exact Prod.ext rfl hx2

/-- Combinatorial rectangle generator family `R_{N,N} = {U ×ˢ V | U, V ⊆ Fin N}`
(`ss:comb_rect`). -/
def combRectGens (N : ℕ) : Finset (Finset (Fin N × Fin N)) :=
  ((Finset.univ : Finset (Fin N)).powerset ×ˢ (Finset.univ : Finset (Fin N)).powerset).image
    fun p ↦ p.1 ×ˢ p.2

/-- Every combinatorial rectangle `U ×ˢ V` belongs to `combRectGens N`. -/
theorem prod_mem_combRectGens {N : ℕ} (U V : Finset (Fin N)) :
    U ×ˢ V ∈ combRectGens N :=
  Finset.mem_image.mpr ⟨(U, V), Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
     Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, rfl⟩

/-- `G_{N,N} ⊆ R_{N,N}` (`ss:comb_rect`). -/
theorem bipartiteStarGens_subset_combRectGens (N : ℕ) :
    bipartiteStarGens N N ⊆ combRectGens N := by
  intro X hX
  rcases Finset.mem_union.mp hX with hr | hc
  · rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    refine Finset.mem_image.mpr ⟨({i}, Finset.univ),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
    ext ⟨u, v⟩; simp [eq_comm]
  · rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    refine Finset.mem_image.mpr ⟨(Finset.univ, {j}),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
    ext ⟨u, v⟩; simp [eq_comm]

/-- **Section 2.2.4 observation 1 (`ss:comb_rect`)**: `D(G | R_{N,N}) ≤ D(G | G_{N,N})`. -/
theorem discComp_combRectGens_le (N : ℕ) (G : Finset (Fin N × Fin N)) :
    discComp G (combRectGens N) ≤ discComp G (bipartiteStarGens N N) :=
  discComp_mono_gens G (bipartiteStarGens_subset_combRectGens N)

/-- **Section 2.2.4 observation 2 (`ss:comb_rect`)**: `D_∩(G | R_{N,N}) = 0` for every graph `G`. -/
theorem interComp_combRectGens_eq_zero (N : ℕ) (G : Finset (Fin N × Fin N)) :
    interComp G (combRectGens N) = 0 := by
  have hrect : ∀ (U V : Finset (Fin N)), U ×ˢ V ∈ combRectGens N := fun U V ↦
    Finset.mem_image.mpr ⟨(U, V), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, rfl⟩
  by_cases hG : G.Nonempty
  · obtain ⟨P, hv, hmem, hcnt, _⟩ := mem_endPool_biUnion_zero_inter (combRectGens N) G
      (fun e ↦ ({e.1} : Finset (Fin N)) ×ˢ ({e.2} : Finset (Fin N))) hG
      (fun e _ ↦ hrect {e.1} {e.2})
    have hbi : G.biUnion (fun e ↦ ({e.1} : Finset (Fin N)) ×ˢ ({e.2} : Finset (Fin N))) = G := by
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton]
      exact ⟨fun ⟨⟨u', v'⟩, he, h1, h2⟩ ↦ by subst h1; subst h2; exact he,
        fun h ↦ ⟨(u, v), h, rfl, rfl⟩⟩
    rw [hbi] at hmem
    exact nonpos_iff_eq_zero.mp (by simpa [hcnt] using interComp_le_of_mem_endPool hv hmem)
  · rw [Finset.not_nonempty_iff_eq_empty] at hG
    subst hG
    have hemp : (∅ : Finset (Fin N × Fin N)) ∈ combRectGens N := by
      simpa using hrect ∅ ∅
    exact interComp_of_mem hemp

/-! ## 4. Exact Bridge to `Cslib.Circuits.Monotone.setInterpretation` -/

/-- Compile a valid `GenStep` list `P` into a `Cslib.Circuits.Program` over `Monotone.signature`
with the exact same AND-gate count. -/
private theorem exists_cslib_program_of_validSteps {Γ : Type*} [DecidableEq Γ] {m : ℕ}
    (input : Fin m → Set Γ) {B : Finset (Finset Γ)}
    (hB : ∀ G ∈ B, ∃ i : Fin m, input i = (G : Set Γ))
    (P : List (GenStep Γ)) (hv : ValidSteps B P) :
    ∃ (g : ℕ) (prog : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature m g),
      prog.cost Cslib.Circuits.Monotone.andCost = interCount P ∧
      ∀ X ∈ endPool B P, ∃ w : Cslib.Circuits.Wire m g,
        prog.trace (Cslib.Circuits.Monotone.setInterpretation Γ) input w = (X : Set Γ) := by
  induction P using List.reverseRecOn with
  | nil =>
    refine ⟨0, Cslib.Circuits.Program.empty, by simp, fun X hX ↦ ?_⟩
    rw [endPool_nil] at hX
    obtain ⟨i, hi⟩ := hB X hX
    exact ⟨.input i, by simpa using hi⟩
  | append_singleton P s ih =>
    rw [validSteps_append, validSteps_singleton] at hv
    rcases hv with ⟨hvP, hl, hr⟩
    obtain ⟨g, prog, hcost, htrace⟩ := ih hvP
    obtain ⟨wl, hwl⟩ := htrace s.lhs hl
    obtain ⟨wr, hwr⟩ := htrace s.rhs hr
    rcases s with ⟨op, sl, sr⟩
    dsimp only at hl hr hwl hwr ⊢
    cases op with
    | union =>
      let line : Cslib.Circuits.Line Cslib.Circuits.Monotone.signature m g :=
        ⟨.or, fun i ↦ if i.1 = 0 then wl else wr⟩
      refine ⟨g + 1, prog.gate line, ?_, ?_⟩
      · rw [Cslib.Circuits.Program.cost_gate, hcost, interCount_append, interCount_cons,
          interCount_nil]
        simp [line]
      · intro X hX
        rw [endPool_append, endPool_cons, endPool_nil] at hX
        rcases Finset.mem_insert.mp hX with rfl | hXP
        · refine ⟨.gate (Fin.last g), ?_⟩
          rw [Cslib.Circuits.Program.trace_gate_last]
          change prog.trace _ input wl ∪ prog.trace _ input wr =
            ((GenStep.mk .union sl sr).eval : Set Γ)
          rw [hwl, hwr, GenStep.eval_union]
          simp
        · obtain ⟨w, hw⟩ := htrace X hXP
          exact ⟨w.castSucc, by rw [Cslib.Circuits.Program.trace_gate_castSucc, hw]⟩
    | inter =>
      let line : Cslib.Circuits.Line Cslib.Circuits.Monotone.signature m g :=
        ⟨.and, fun i ↦ if i.1 = 0 then wl else wr⟩
      refine ⟨g + 1, prog.gate line, ?_, ?_⟩
      · rw [Cslib.Circuits.Program.cost_gate, hcost, interCount_append, interCount_cons,
          interCount_nil]
        simp [line]
      · intro X hX
        rw [endPool_append, endPool_cons, endPool_nil] at hX
        rcases Finset.mem_insert.mp hX with rfl | hXP
        · refine ⟨.gate (Fin.last g), ?_⟩
          rw [Cslib.Circuits.Program.trace_gate_last]
          change prog.trace _ input wl ∩ prog.trace _ input wr =
            ((GenStep.mk .inter sl sr).eval : Set Γ)
          rw [hwl, hwr, GenStep.eval_inter]
          simp
        · obtain ⟨w, hw⟩ := htrace X hXP
          exact ⟨w.castSucc, by rw [Cslib.Circuits.Program.trace_gate_castSucc, hw]⟩

/-- Extract a `GenStep` list from a `Cslib.Circuits.Program` over `Monotone.signature`
allowing `∅` and `Finset.univ` as extra generators without increasing AND count. -/
private theorem exists_validSteps_of_cslib_program {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {m : ℕ}
    (input : Fin m → Set Γ) (B : Finset (Finset Γ))
    (hin : ∀ i : Fin m, ∃ G ∈ B, (G : Set Γ) = input i)
    {g : ℕ} (prog : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature m g) :
    ∃ P : List (GenStep Γ),
      ValidSteps (insert ∅ (insert Finset.univ B)) P ∧
      interCount P ≤ prog.cost Cslib.Circuits.Monotone.andCost ∧
      ∀ w : Cslib.Circuits.Wire m g,
        ∃ X ∈ endPool (insert ∅ (insert Finset.univ B)) P,
          (X : Set Γ) = prog.trace (Cslib.Circuits.Monotone.setInterpretation Γ) input w := by
  induction prog with
  | empty =>
    refine ⟨[], by simp, by simp, fun w ↦ ?_⟩
    cases w with
    | input i =>
      obtain ⟨G, hGB, hG⟩ := hin i
      exact ⟨G, by rw [endPool_nil]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hGB),
        hG⟩
    | gate j => exact j.elim0
  | gate prog' line ih =>
    obtain ⟨P, hv, hcnt, htrace⟩ := ih
    rcases line with ⟨op, wires⟩
    cases op with
    | const b =>
      refine ⟨P, hv, ?_, fun w ↦ ?_⟩
      · rw [Cslib.Circuits.Program.cost_gate]
        simpa using hcnt
      · cases w with
        | input i =>
          obtain ⟨G, hGB, hG⟩ := hin i
          exact ⟨G, subset_endPool _ P (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hGB)),
            hG⟩
        | gate j =>
          induction j using Fin.lastCases with
          | last =>
            rw [Cslib.Circuits.Program.trace_gate_last]
            cases b
            · exact ⟨∅, subset_endPool _ P (Finset.mem_insert_self _ _), by simp⟩
            · exact ⟨Finset.univ, subset_endPool _ P
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), by simp⟩
          | cast k =>
            simpa [Cslib.Circuits.Program.trace_gate_castSucc] using htrace (.gate k)
    | and =>
      obtain ⟨X₀, hX₀, hX₀eq⟩ := htrace (wires 0)
      obtain ⟨X₁, hX₁, hX₁eq⟩ := htrace (wires 1)
      let s : GenStep Γ := ⟨.inter, X₀, X₁⟩
      refine ⟨P ++ [s], (validSteps_append _ P [s]).mpr
        ⟨hv, (validSteps_singleton _ s).mpr ⟨hX₀, hX₁⟩⟩, ?_, fun w ↦ ?_⟩
      · rw [Cslib.Circuits.Program.cost_gate, interCount_append, interCount_cons, interCount_nil]
        dsimp [s]; omega
      · cases w with
        | input i =>
          obtain ⟨G, hGB, hG⟩ := hin i
          exact ⟨G, subset_endPool _ (P ++ [s])
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hGB)), hG⟩
        | gate j =>
          induction j using Fin.lastCases with
          | last =>
            refine ⟨s.eval, ?_, ?_⟩
            · rw [endPool_append, endPool_cons, endPool_nil]; exact Finset.mem_insert_self _ _
            · rw [Cslib.Circuits.Program.trace_gate_last]
              dsimp only [s]
              rw [GenStep.eval_inter]
              change ((X₀ ∩ X₁ : Finset Γ) : Set Γ) =
                prog'.trace _ input (wires 0) ∩ prog'.trace _ input (wires 1)
              rw [← hX₀eq, ← hX₁eq]
              simp
          | cast k =>
            obtain ⟨Y, hY, hYeq⟩ := htrace (.gate k)
            refine ⟨Y, by rw [endPool_append]; exact subset_endPool _ [s] hY,
              by simpa [Cslib.Circuits.Program.trace_gate_castSucc] using hYeq⟩
    | or =>
      obtain ⟨X₀, hX₀, hX₀eq⟩ := htrace (wires 0)
      obtain ⟨X₁, hX₁, hX₁eq⟩ := htrace (wires 1)
      let s : GenStep Γ := ⟨.union, X₀, X₁⟩
      refine ⟨P ++ [s], (validSteps_append _ P [s]).mpr
        ⟨hv, (validSteps_singleton _ s).mpr ⟨hX₀, hX₁⟩⟩, ?_, fun w ↦ ?_⟩
      · rw [Cslib.Circuits.Program.cost_gate, interCount_append, interCount_cons, interCount_nil]
        dsimp [s]; omega
      · cases w with
        | input i =>
          obtain ⟨G, hGB, hG⟩ := hin i
          exact ⟨G, subset_endPool _ (P ++ [s])
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hGB)), hG⟩
        | gate j =>
          induction j using Fin.lastCases with
          | last =>
            refine ⟨s.eval, ?_, ?_⟩
            · rw [endPool_append, endPool_cons, endPool_nil]; exact Finset.mem_insert_self _ _
            · rw [Cslib.Circuits.Program.trace_gate_last]
              dsimp only [s]
              rw [GenStep.eval_union]
              change ((X₀ ∪ X₁ : Finset Γ) : Set Γ) =
                prog'.trace _ input (wires 0) ∪ prog'.trace _ input (wires 1)
              rw [← hX₀eq, ← hX₁eq]
              simp
          | cast k =>
            obtain ⟨Y, hY, hYeq⟩ := htrace (.gate k)
            refine ⟨Y, by rw [endPool_append]; exact subset_endPool _ [s] hY,
              by simpa [Cslib.Circuits.Program.trace_gate_castSucc] using hYeq⟩

/-- Exact correspondence between discrete intersection complexity `D_∩(A | B)` and
`Cslib.Circuits.ecomplexityFrom` over `Monotone.setInterpretation` with `Monotone.andCost`
for every non-trivial `A ⊆ Γ`. -/
theorem interComp_eq_cslib_ecomplexityFrom {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {m : ℕ}
    {A : Finset Γ} (hA : IsNontrivial A) (B : Finset (Finset Γ)) (input : Fin m → Set Γ)
    (hB : ∀ G ∈ B, ∃ i : Fin m, input i = (G : Set Γ))
    (hin : ∀ i : Fin m, ∃ G ∈ B, (G : Set Γ) = input i) :
    interComp A B =
      Cslib.Circuits.ecomplexityFrom (Cslib.Circuits.Monotone.setInterpretation Γ)
        Cslib.Circuits.Monotone.andCost
        (fun _ : Unit ↦ fun _ : Fin 1 ↦ (A : Set Γ)) (fun _ : Unit ↦ input) := by
  apply le_antisymm
  · rw [Cslib.Circuits.le_ecomplexityFrom_iff]
    intro c hc
    obtain ⟨P, hv, hcnt, htrace⟩ := exists_validSteps_of_cslib_program input B hin c.program
    obtain ⟨X, hX, hXeq⟩ := htrace (c.outputs 0)
    have hXA : X = A := by
      apply Finset.coe_injective
      rw [hXeq]
      exact congrFun (hc ()) 0
    rw [hXA] at hX
    have hle := interComp_le_of_mem_endPool hv hX
    rw [interComp_insert_empty (insert Finset.univ B) hA.nonempty,
      interComp_insert_univ B hA.ne_univ] at hle
    exact hle.trans (by exact_mod_cast hcnt)
  · rw [le_interComp_iff]
    intro P hP
    obtain ⟨g, prog, hcost, htrace⟩ :=
      exists_cslib_program_of_validSteps input hB P hP.validSteps
    obtain ⟨w, hw⟩ := htrace A (mem_endPool_of_generatesFrom hP)
    let c : Cslib.Circuits.Circuit Cslib.Circuits.Monotone.signature m 1 :=
      ⟨prog, fun _ ↦ w⟩
    have hc : c.ComputesFrom (Cslib.Circuits.Monotone.setInterpretation Γ)
        (fun _ : Unit ↦ fun _ : Fin 1 ↦ (A : Set Γ)) (fun _ : Unit ↦ input) := by
      intro _; funext _; exact hw
    simpa [c, hcost] using Cslib.Circuits.ecomplexityFrom_le_of_computesFrom
      (cost := Cslib.Circuits.Monotone.andCost) c hc

end Papers.arxiv_2503_14117
