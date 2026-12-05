module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Nikhil S. Mande,
   "Hardness of Finding Kings and Strong Kings", arXiv:2504.19386 (v1),
   https://arxiv.org/abs/2504.19386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.StrongKing
public import PaperLib.Combinatorics.Digraph.MajorityTournament.Domination
public import PaperLib.Computability.QueryComplexity.RelationalYao
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

/-!
# Preliminaries: Cyclic Shifts, Tournaments, Strong Kings, and Query Complexity

Formalization of Section 2 of Ismaili Alaoui and Mande (`arXiv:2504.19386v1`), establishing the
graph-theoretic and query-complexity preliminaries used throughout the paper:

1. **Vertex set `[n]_0`, cyclic shifts $\sigma_i \in S_n$, and relabelled digraphs $\sigma(G, i)$**:
   cyclic shifts `cyclicShiftFun` and `cyclicShiftPerm` on `Fin n` via `Int.natMod`, group-action
   identities (`cyclicShiftPerm_zero`, `cyclicShiftPerm_add`, `cyclicShiftPerm_symm`,
   `cyclicShiftPerm_natCast`), and the relabelled digraph `relabelShift G i` with adjacency,
   isomorphism, tournament, king, and strong-king invariance lemmas.
2. **Tournaments, kings, strong kings, balanced tournaments, and dominating pairs**:
   balanced tournaments `IsBalancedTournament`, dominating vertex pairs `IsDominatingPair`,
   Maurer's characterization of unique kings as sources (`lemma_source_unique_king`,
   `lemma_source_unique_king_iff`), and the Ho–Chang maximum-outdegree strong-king theorem
   (`lemma_strong_king_max_degree`, `exists_strong_king`).
3. **Binary-string encodings and king relations**:
   adjacency-matrix encoding `digraphOfBits` / `bitsOfDigraph` on `Fin n × Fin n → Bool` (of
   cardinality `card_digraph_vars : Fintype.card (Fin n × Fin n) = n ^ 2`), upper-triangular
   tournament encoding `tournamentOfBits` / `bitsOfTournament` on `EdgeSlot n → Bool` (of
   cardinality `card_edgeSlot : Fintype.card (EdgeSlot n) = Nat.choose n 2`), the relations
   `kingRel` ($\mathrm{KING}_n$), language `kingLang` ($K_n$), decision relation `existKingRel`
   ($\mathrm{EXIST\text{-}KING}_n$), and strong-king search relation `strongKingRel`
   ($\mathrm{STRONG\text{-}KING}_n$), together with their totality theorems and `Fin`-indexed
   equivalents `existKingRelFin` and `strongKingRelFin`.
4. **Deterministic, randomized, and distributional query complexity and Yao's Minimax Principle**:
   `detQueryComplexity` ($\mathrm{D}$), `randQueryComplexityWithError` ($\mathrm{R}_\varepsilon$),
   `randQueryComplexity` ($\mathrm{R} = \mathrm{R}_{1/3}$),
   `distQueryComplexity` ($\mathrm{D}_\mu$), task complexities `detExistKingComplexity`,
   `randExistKingComplexity`, `detStrongKingComplexity`, `randStrongKingComplexity` with
   `Fin`-reindexing congruences and trivial upper bounds, and Yao's Minimax Principle
   (`lemma_yao_minimax`, `lemma_yao_lower_bound`).

## Main declarations

- `Papers.arxiv_2504_19386.cyclicShiftFun`,
  `Papers.arxiv_2504_19386.cyclicShiftPerm`,
  `Papers.arxiv_2504_19386.relabelShift`: cyclic vertex shifts $\sigma_i$ and relabelled
  digraphs $\sigma(G, i)$.
- `Papers.arxiv_2504_19386.IsBalancedTournament`,
  `Papers.arxiv_2504_19386.IsDominatingPair`,
  `Papers.arxiv_2504_19386.lemma_source_unique_king`,
  `Papers.arxiv_2504_19386.lemma_source_unique_king_iff`,
  `Papers.arxiv_2504_19386.lemma_strong_king_max_degree`,
  `Papers.arxiv_2504_19386.exists_strong_king`: balanced tournaments, dominating pairs, unique
  kings as sources, and maximum-outdegree strong kings.
- `Papers.arxiv_2504_19386.digraphOfBits`,
  `Papers.arxiv_2504_19386.bitsOfDigraph`,
  `Papers.arxiv_2504_19386.card_digraph_vars`,
  `Papers.arxiv_2504_19386.EdgeSlot`,
  `Papers.arxiv_2504_19386.card_edgeSlot`,
  `Papers.arxiv_2504_19386.tournamentOfBits`,
  `Papers.arxiv_2504_19386.bitsOfTournament`,
  `Papers.arxiv_2504_19386.kingRel`,
  `Papers.arxiv_2504_19386.kingLang`,
  `Papers.arxiv_2504_19386.existKingRel`,
  `Papers.arxiv_2504_19386.strongKingRel`,
  `Papers.arxiv_2504_19386.existKingRelFin`,
  `Papers.arxiv_2504_19386.strongKingRelFin`: binary-string graph encodings and king relations.
- `Papers.arxiv_2504_19386.detQueryComplexity`,
  `Papers.arxiv_2504_19386.randQueryComplexityWithError`,
  `Papers.arxiv_2504_19386.randQueryComplexity`,
  `Papers.arxiv_2504_19386.distQueryComplexity`,
  `Papers.arxiv_2504_19386.detExistKingComplexity`,
  `Papers.arxiv_2504_19386.randExistKingComplexity`,
  `Papers.arxiv_2504_19386.detStrongKingComplexity`,
  `Papers.arxiv_2504_19386.randStrongKingComplexity`,
  `Papers.arxiv_2504_19386.lemma_yao_minimax`,
  `Papers.arxiv_2504_19386.lemma_yao_lower_bound`: query complexity measures and Yao's minimax
  principle.

## Source correspondence

From `Sections/preliminaries.tex`:

- Section 2.1 (cyclic shifts $\sigma_i$, $\sigma(G, i)$, tournaments, balanced tournaments, and
  dominating pairs): `cyclicShiftFun`, `cyclicShiftPerm`, `relabelShift`, `IsBalancedTournament`,
  `IsDominatingPair`.
- `\label{def:king}`:
  `Digraph.IsKing` (imported from `PaperLib.Combinatorics.Digraph.Tournament`).
- `\label{lemma:source}`: `lemma_source_unique_king`, `lemma_source_unique_king_iff`.
- `\label{lemma:strongkingmaxdegree}`: `lemma_strong_king_max_degree`, `exists_strong_king`.
- Section 2.2 (binary-string representations and $\mathrm{KING}_n$, $K_n$,
  $\mathrm{EXIST\text{-}KING}_n$, $\mathrm{STRONG\text{-}KING}_n$): `digraphOfBits`,
  `bitsOfDigraph`, `EdgeSlot`, `tournamentOfBits`, `bitsOfTournament`, `kingRel`, `kingLang`,
  `existKingRel`, `strongKingRel`, `existKingRelFin`, `strongKingRelFin`.
- Sections 2.3–2.4 and `\label{lem:yao}`: `detQueryComplexity`, `randQueryComplexityWithError`,
  `randQueryComplexity`, `distQueryComplexity`, `detExistKingComplexity`,
  `randExistKingComplexity`, `detStrongKingComplexity`, `randStrongKingComplexity`,
  `lemma_yao_minimax`, `lemma_yao_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_19386

/-! ### 1. Cyclic Shifts and Relabelled Digraphs -/

section CyclicShift

private lemma coe_natMod {m : ℤ} {n : ℕ} (hn : 0 < n) :
    ((Int.natMod m n : ℕ) : ℤ) = m % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg m (Nat.cast_ne_zero.mpr hn.ne'))

/-- Cyclic shift map on `Fin n` sending `j` to `(j + i) mod n` for an integer offset `i`. -/
def cyclicShiftFun (n : ℕ) (i : ℤ) (j : Fin n) : Fin n :=
  ⟨Int.natMod ((j.1 : ℤ) + i) n, Int.natMod_lt j.pos.ne'⟩

/-- Definitional unfolding of `cyclicShiftFun`. -/
lemma cyclicShiftFun_def (n : ℕ) (i : ℤ) (j : Fin n) :
    cyclicShiftFun n i j = ⟨Int.natMod ((j.1 : ℤ) + i) n, Int.natMod_lt j.pos.ne'⟩ := rfl

/-- Underlying `ℕ` value of `cyclicShiftFun n i j`. -/
@[simp]
theorem cyclicShiftFun_val (n : ℕ) (i : ℤ) (j : Fin n) :
    (cyclicShiftFun n i j).1 = Int.natMod ((j.1 : ℤ) + i) n := rfl

/-- Cyclic shift permutation $\sigma_i \in S_n$ on `Fin n` with inverse $\sigma_{-i}$. -/
def cyclicShiftPerm (n : ℕ) (i : ℤ) : Equiv.Perm (Fin n) where
  toFun := cyclicShiftFun n i
  invFun := cyclicShiftFun n (-i)
  left_inv j := by
    apply Fin.ext
    apply Nat.cast_injective (R := ℤ)
    simp only [cyclicShiftFun_val]
    rw [coe_natMod j.pos, coe_natMod j.pos, Int.add_emod, Int.emod_emod, ← Int.add_emod,
      add_neg_cancel_right]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2)
  right_inv j := by
    apply Fin.ext
    apply Nat.cast_injective (R := ℤ)
    simp only [cyclicShiftFun_val]
    rw [coe_natMod j.pos, coe_natMod j.pos, Int.add_emod, Int.emod_emod, ← Int.add_emod,
      neg_add_cancel_right]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2)

/-- Forward evaluation of `cyclicShiftPerm n i` agrees with `cyclicShiftFun n i`. -/
theorem cyclicShiftPerm_apply (n : ℕ) (i : ℤ) (j : Fin n) :
    cyclicShiftPerm n i j = cyclicShiftFun n i j := rfl

/-- Shifting by `0` gives the identity permutation on `Fin n`. -/
@[simp]
theorem cyclicShiftPerm_zero (n : ℕ) : cyclicShiftPerm n 0 = Equiv.refl (Fin n) := by
  ext j
  apply Nat.cast_injective (R := ℤ)
  simp only [cyclicShiftPerm_apply, cyclicShiftFun_val, Equiv.refl_apply, add_zero]
  rw [coe_natMod j.pos]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2)

/-- Composition of cyclic shifts adds their integer offsets. -/
theorem cyclicShiftPerm_add (n : ℕ) (i k : ℤ) :
    cyclicShiftPerm n (i + k) = (cyclicShiftPerm n i).trans (cyclicShiftPerm n k) := by
  ext j
  apply Nat.cast_injective (R := ℤ)
  simp only [Equiv.trans_apply, cyclicShiftPerm_apply, cyclicShiftFun_val]
  rw [coe_natMod j.pos, coe_natMod j.pos, coe_natMod j.pos]
  symm
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc]

/-- Pointwise evaluation of a composite cyclic shift `cyclicShiftPerm n (i + k)`. -/
theorem cyclicShiftPerm_add_apply (n : ℕ) (i k : ℤ) (j : Fin n) :
    cyclicShiftPerm n (i + k) j = cyclicShiftPerm n k (cyclicShiftPerm n i j) := by
  rw [cyclicShiftPerm_add, Equiv.trans_apply]

/-- The inverse of `cyclicShiftPerm n i` is `cyclicShiftPerm n (-i)`. -/
@[simp]
theorem cyclicShiftPerm_symm (n : ℕ) (i : ℤ) :
    (cyclicShiftPerm n i).symm = cyclicShiftPerm n (-i) :=
  Equiv.ext fun _ ↦ rfl

/-- For a non-negative integer shift `k : ℕ`, `(cyclicShiftPerm n k j).1 = (j.1 + k) % n`. -/
theorem cyclicShiftPerm_natCast (n k : ℕ) (j : Fin n) :
    (cyclicShiftPerm n (k : ℤ) j).1 = (j.1 + k) % n := by
  simp only [cyclicShiftPerm_apply, cyclicShiftFun_val]
  rw [← Nat.cast_add, Int.natMod, ← Int.natCast_emod, Int.toNat_natCast]

/-- The digraph $\sigma(G, i)$ obtained by relabelling each vertex `v` of `G` by
`cyclicShiftPerm n i v`. -/
def relabelShift {n : ℕ} (G : Digraph (Fin n)) (i : ℤ) : Digraph (Fin n) :=
  G.mapEquiv (cyclicShiftPerm n i)

/-- Definitional unfolding of `relabelShift`. -/
lemma relabelShift_def {n : ℕ} (G : Digraph (Fin n)) (i : ℤ) :
    relabelShift G i = G.mapEquiv (cyclicShiftPerm n i) := rfl

/-- Adjacency characterization of `relabelShift G i`. -/
theorem relabelShift_adj {n : ℕ} (G : Digraph (Fin n)) (i : ℤ) (u v : Fin n) :
    (relabelShift G i).Adj u v ↔
      G.Adj (cyclicShiftPerm n (-i) u) (cyclicShiftPerm n (-i) v) := Iff.rfl

/-- Relabelling vertices by `cyclicShiftPerm n i` preserves and reflects adjacency. -/
@[simp]
theorem relabelShift_adj_shift {n : ℕ} (G : Digraph (Fin n)) (i : ℤ) (u v : Fin n) :
    (relabelShift G i).Adj (cyclicShiftPerm n i u) (cyclicShiftPerm n i v) ↔ G.Adj u v := by
  simp only [relabelShift, Digraph.mapEquiv_adj, Equiv.symm_apply_apply]

/-- Relabelling by shift `0` leaves `G` unchanged. -/
@[simp]
theorem relabelShift_zero {n : ℕ} (G : Digraph (Fin n)) : relabelShift G 0 = G := by
  rw [relabelShift, cyclicShiftPerm_zero, Digraph.mapEquiv_refl]

/-- Successive cyclic relabellings compose additively. -/
theorem relabelShift_add {n : ℕ} (G : Digraph (Fin n)) (i k : ℤ) :
    relabelShift G (i + k) = relabelShift (relabelShift G i) k := by
  rw [relabelShift, cyclicShiftPerm_add, Digraph.mapEquiv_trans]; rfl

/-- Canonical digraph isomorphism between `G` and `relabelShift G i`. -/
def relabelShiftIso {n : ℕ} (G : Digraph (Fin n)) (i : ℤ) :
    G.Iso (relabelShift G i) :=
  G.isoMapEquiv (cyclicShiftPerm n i)

/-- Cyclic relabelling preserves and reflects the tournament property. -/
@[simp]
theorem relabelShift_isTournament_iff {n : ℕ} (G : Digraph (Fin n)) (i : ℤ) :
    (relabelShift G i).IsTournament ↔ G.IsTournament :=
  (relabelShiftIso G i).isTournament_iff.symm

/-- Cyclic relabelling preserves and reflects kings. -/
@[simp]
theorem relabelShift_isKing_iff {n : ℕ} (G : Digraph (Fin n)) (i : ℤ) (v : Fin n) :
    (relabelShift G i).IsKing (cyclicShiftPerm n i v) ↔ G.IsKing v :=
  (relabelShiftIso G i).isKing_iff

/-- Cyclic relabelling preserves two-step directed path counts. -/
@[simp]
theorem relabelShift_twoStepCount {n : ℕ} (G : Digraph (Fin n)) (i : ℤ) (u v : Fin n) :
    (relabelShift G i).twoStepCount (cyclicShiftPerm n i u) (cyclicShiftPerm n i v) =
      G.twoStepCount u v :=
  (relabelShiftIso G i).twoStepCount_eq u v

/-- Cyclic relabelling preserves and reflects strong kings. -/
@[simp]
theorem relabelShift_isStrongKing_iff {n : ℕ} (G : Digraph (Fin n)) (i : ℤ) (v : Fin n) :
    (relabelShift G i).IsStrongKing (cyclicShiftPerm n i v) ↔ G.IsStrongKing v :=
  (relabelShiftIso G i).isStrongKing_iff

end CyclicShift

/-! ### 2. Balanced Tournaments, Dominating Pairs, and King Lemmas -/

section TournamentStructure

/-- A digraph `T` is a **balanced tournament** if `T` is a tournament in which every
vertex is a king. -/
def IsBalancedTournament {V : Type*} (T : Digraph V) : Prop :=
  T.IsTournament ∧ ∀ v : V, T.IsKing v

/-- Definitional unfolding of `IsBalancedTournament`. -/
lemma isBalancedTournament_def {V : Type*} (T : Digraph V) :
    IsBalancedTournament T = (T.IsTournament ∧ ∀ v : V, T.IsKing v) := rfl

/-- Characterization of `IsBalancedTournament`. -/
@[simp, grind =]
theorem isBalancedTournament_iff {V : Type*} {T : Digraph V} :
    IsBalancedTournament T ↔ T.IsTournament ∧ ∀ v : V, T.IsKing v := Iff.rfl

/-- Every balanced tournament is a tournament. -/
theorem IsBalancedTournament.isTournament {V : Type*} {T : Digraph V}
    (h : IsBalancedTournament T) : T.IsTournament := h.1

/-- Every vertex in a balanced tournament is a king. -/
theorem IsBalancedTournament.isKing {V : Type*} {T : Digraph V}
    (h : IsBalancedTournament T) (v : V) : T.IsKing v := h.2 v

/-- Digraph isomorphisms preserve and reflect balanced tournaments. -/
theorem isBalancedTournament_congr {V W : Type*}
    {T : Digraph V} {T' : Digraph W} (φ : T.Iso T') :
    IsBalancedTournament T ↔ IsBalancedTournament T' := by
  refine ⟨fun h ↦ ⟨φ.isTournament_iff.mp h.isTournament, fun w ↦ ?_⟩,
    fun h ↦ ⟨φ.isTournament_iff.mpr h.isTournament, fun v ↦ φ.isKing_iff.mp (h.isKing (φ v))⟩⟩
  obtain ⟨v, rfl⟩ := φ.surjective w
  exact φ.isKing_iff.mpr (h.isKing v)

/-- Transporting a balanced tournament along a digraph isomorphism yields a balanced tournament.
-/
theorem IsBalancedTournament.of_iso {V W : Type*}
    {T : Digraph V} {T' : Digraph W} (h : IsBalancedTournament T) (φ : T.Iso T') :
    IsBalancedTournament T' :=
  (isBalancedTournament_congr φ).mp h

/-- Two distinct vertices `u` and `v` form a **dominating pair** in a digraph `D` if `{u, v}` is a
dominating set of `D`. -/
def IsDominatingPair {V : Type*} (D : Digraph V) (u v : V) : Prop :=
  u ≠ v ∧ PaperLib.Digraph.IsDominatingSet D {u, v}

/-- Definitional unfolding of `IsDominatingPair`. -/
lemma isDominatingPair_def {V : Type*} (D : Digraph V) (u v : V) :
    IsDominatingPair D u v = (u ≠ v ∧ PaperLib.Digraph.IsDominatingSet D {u, v}) := rfl

/-- Elementwise characterization of `IsDominatingPair`. -/
@[simp, grind =]
theorem isDominatingPair_iff {V : Type*} {D : Digraph V} {u v : V} :
    IsDominatingPair D u v ↔ u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → D.Adj u w ∨ D.Adj v w := by
  rw [isDominatingPair_def, PaperLib.Digraph.isDominatingSet_iff]
  refine and_congr_right' ⟨fun h w hwu hwv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hnot : w ∉ ({u, v} : Set V) := by simp [hwu, hwv]
    obtain ⟨x, hx, hxw⟩ := h w hnot
    rcases hx with rfl | rfl
    exacts [.inl hxw, .inr hxw]
  · have hne : w ≠ u ∧ w ≠ v := by simpa [not_or] using hw
    rcases h w hne.1 hne.2 with huw | hvw
    exacts [⟨u, by simp, huw⟩, ⟨v, by simp, hvw⟩]

/-- Dominating pairs are symmetric in their two vertices. -/
theorem IsDominatingPair.symm {V : Type*} {D : Digraph V} {u v : V}
    (h : IsDominatingPair D u v) : IsDominatingPair D v u :=
  ⟨h.1.symm, by simpa only [Set.pair_comm] using h.2⟩

/-- Symmetry equivalence for `IsDominatingPair`. -/
theorem isDominatingPair_comm {V : Type*} (D : Digraph V) (u v : V) :
    IsDominatingPair D u v ↔ IsDominatingPair D v u :=
  ⟨IsDominatingPair.symm, IsDominatingPair.symm⟩

/-- Digraph isomorphisms map dominating pairs to dominating pairs. -/
theorem IsDominatingPair.of_iso {V W : Type*} {D : Digraph V} {E : Digraph W} {u v : V}
    (h : IsDominatingPair D u v) (φ : D.Iso E) :
    IsDominatingPair E (φ u) (φ v) := by
  refine ⟨φ.injective.ne h.1, ?_⟩
  simpa only [Set.image_pair] using
    (PaperLib.Digraph.Iso.isDominatingSet_image_iff φ {u, v}).mpr h.2

/-- **Maurer's unique-king characterization**: a finite tournament `T` has a unique king if and
only if that king is a source dominating every other vertex. -/
theorem lemma_source_unique_king {V : Type*} [Finite V] {T : Digraph V}
    (hT : T.IsTournament) :
    (∃! k : V, T.IsKing k) ↔
      ∃ k : V, T.IsKing k ∧ (∀ u : V, u ≠ k → T.Adj k u) ∧
        (∀ u : V, T.IsKing u → u = k) := by
  refine ⟨fun ⟨k, hk, huniq⟩ ↦ ⟨k, hk, ?_, huniq⟩, fun ⟨k, hk, _, huniq⟩ ↦ ⟨k, hk, huniq⟩⟩
  exact hT.forall_ne_adj_of_unique_isKing fun u ↦ ⟨huniq u, fun heq ↦ heq ▸ hk⟩

/-- **Maurer's unique-king-is-source equivalence**: a finite tournament `T` has a unique king if and
only if there exists a source vertex beating all other vertices. -/
theorem lemma_source_unique_king_iff {V : Type*} [Finite V] {T : Digraph V}
    (hT : T.IsTournament) :
    (∃! k : V, T.IsKing k) ↔ ∃ k : V, ∀ u : V, u ≠ k → T.Adj k u :=
  hT.unique_isKing_iff_forall_ne_adj

/-- **Ho–Chang maximum-outdegree strong-king criterion**: any vertex of maximum outdegree in a
finite tournament `T` is a strong king. -/
theorem lemma_strong_king_max_degree {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {u : V} (hu : ∀ w : V, T.outDegree w ≤ T.outDegree u) :
    T.IsStrongKing u :=
  hT.isStrongKing_of_forall_outDegree_le hu

/-- Every finite nonempty tournament possesses at least one strong king. -/
theorem exists_strong_king {V : Type*} [Fintype V] [Nonempty V] {T : Digraph V}
    (hT : T.IsTournament) : ∃ u : V, T.IsStrongKing u :=
  hT.exists_isStrongKing

end TournamentStructure

/-! ### 3. Binary-String Graph Encodings and King Relations -/

section BinaryEncodings

/-- Directed graph on `Fin n` encoded by a Boolean adjacency matrix `x : Fin n × Fin n → Bool`. -/
def digraphOfBits (n : ℕ) (x : Fin n × Fin n → Bool) : Digraph (Fin n) where
  Adj u v := x (u, v) = true

/-- Definitional unfolding of `digraphOfBits`. -/
lemma digraphOfBits_def (n : ℕ) (x : Fin n × Fin n → Bool) :
    digraphOfBits n x = ⟨fun u v ↦ x (u, v) = true⟩ := rfl

/-- Adjacency characterization of `digraphOfBits`. -/
@[simp, grind =]
theorem digraphOfBits_adj (n : ℕ) (x : Fin n × Fin n → Bool) (u v : Fin n) :
    (digraphOfBits n x).Adj u v ↔ x (u, v) = true := Iff.rfl

/-- Decidable adjacency instance for `digraphOfBits n x`. -/
instance instDecidableRelDigraphOfBitsAdj (n : ℕ) (x : Fin n × Fin n → Bool) :
    DecidableRel (digraphOfBits n x).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (x (u, v) = true))

/-- Binary adjacency-matrix encoding of a digraph `G` on `Fin n`. -/
noncomputable def bitsOfDigraph {n : ℕ} (G : Digraph (Fin n)) : Fin n × Fin n → Bool :=
  fun p ↦ by classical exact decide (G.Adj p.1 p.2)

/-- Definitional unfolding of `bitsOfDigraph`. -/
lemma bitsOfDigraph_def {n : ℕ} (G : Digraph (Fin n)) :
    bitsOfDigraph G = fun p ↦ by classical exact decide (G.Adj p.1 p.2) := rfl

/-- Entrywise characterization of `bitsOfDigraph`. -/
@[simp]
theorem bitsOfDigraph_eq_true_iff {n : ℕ} (G : Digraph (Fin n)) (u v : Fin n) :
    bitsOfDigraph G (u, v) = true ↔ G.Adj u v := by
  classical simp [bitsOfDigraph]

/-- Decoding `bitsOfDigraph G` recovers `G`. -/
@[simp]
theorem digraphOfBits_bitsOfDigraph {n : ℕ} (G : Digraph (Fin n)) :
    digraphOfBits n (bitsOfDigraph G) = G := by
  ext u v
  simp

/-- Encoding `digraphOfBits n x` recovers `x`. -/
@[simp]
theorem bitsOfDigraph_digraphOfBits (n : ℕ) (x : Fin n × Fin n → Bool) :
    bitsOfDigraph (digraphOfBits n x) = x := by
  funext ⟨u, v⟩
  classical
  simp only [bitsOfDigraph, digraphOfBits]
  by_cases h : x (u, v) = true <;> simp [h]

/-- Canonical bijection between `Digraph (Fin n)` and binary strings `Fin n × Fin n → Bool`. -/
noncomputable def digraphEquivBits (n : ℕ) : Digraph (Fin n) ≃ (Fin n × Fin n → Bool) where
  toFun := bitsOfDigraph
  invFun := digraphOfBits n
  left_inv := digraphOfBits_bitsOfDigraph
  right_inv := bitsOfDigraph_digraphOfBits n

/-- The number of Boolean variables encoding an `n`-vertex digraph is `n ^ 2`. -/
theorem card_digraph_vars (n : ℕ) : Fintype.card (Fin n × Fin n) = n ^ 2 := by
  simp [Fintype.card_prod, sq]

/-- Strictly ordered vertex pairs `{p : Fin n × Fin n // p.1 < p.2}` indexing undirected edges in
an `n`-vertex tournament. -/
abbrev EdgeSlot (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The number of edge variables encoding an `n`-vertex tournament is `Nat.choose n 2`. -/
theorem card_edgeSlot (n : ℕ) : Fintype.card (EdgeSlot n) = Nat.choose n 2 := by
  rw [Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) =
        Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
          ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ) := by
    ext p
    simp
  rw [hfilter, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]

/-- Tournament on `Fin n` decoded from an orientation bitstring `x : EdgeSlot n → Bool`,
directing `u → v` when `u < v` and `x ⟨(u, v), h⟩ = true`, and `u → v` when `v < u` and
`x ⟨(v, u), h⟩ = false`. -/
def tournamentOfBits (n : ℕ) (x : EdgeSlot n → Bool) : Digraph (Fin n) where
  Adj u v :=
    if hlt : u < v then x ⟨(u, v), hlt⟩ = true
    else if hgt : v < u then x ⟨(v, u), hgt⟩ = false
    else False

/-- Definitional unfolding of `tournamentOfBits`. -/
lemma tournamentOfBits_def (n : ℕ) (x : EdgeSlot n → Bool) :
    tournamentOfBits n x =
      ⟨fun u v ↦
        if hlt : u < v then x ⟨(u, v), hlt⟩ = true
        else if hgt : v < u then x ⟨(v, u), hgt⟩ = false
        else False⟩ := rfl

/-- Decidable adjacency instance for `tournamentOfBits n x`. -/
instance instDecidableRelTournamentOfBitsAdj (n : ℕ) (x : EdgeSlot n → Bool) :
    DecidableRel (tournamentOfBits n x).Adj :=
  fun u v ↦ by
    dsimp only [tournamentOfBits]
    infer_instance

/-- Forward-pair adjacency in `tournamentOfBits n x` for `u < v`. -/
theorem tournamentOfBits_adj_of_lt {n : ℕ} (x : EdgeSlot n → Bool) {u v : Fin n} (h : u < v) :
    (tournamentOfBits n x).Adj u v ↔ x ⟨(u, v), h⟩ = true := by
  simp [tournamentOfBits, h]

/-- Reverse-pair adjacency in `tournamentOfBits n x` for `v < u`. -/
theorem tournamentOfBits_adj_of_gt {n : ℕ} (x : EdgeSlot n → Bool) {u v : Fin n} (h : v < u) :
    (tournamentOfBits n x).Adj u v ↔ x ⟨(v, u), h⟩ = false := by
  have hnot : ¬ u < v := not_lt_of_gt h
  simp [tournamentOfBits, hnot, h]

/-- Every digraph `tournamentOfBits n x` is a tournament on `Fin n`. -/
theorem tournamentOfBits_isTournament (n : ℕ) (x : EdgeSlot n → Bool) :
    (tournamentOfBits n x).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v hv ↦ by simp [tournamentOfBits] at hv, fun u v hne ↦ ?_⟩
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [tournamentOfBits_adj_of_lt x hlt, tournamentOfBits_adj_of_gt x hlt]
    cases x ⟨(u, v), hlt⟩ <;> simp
  · exact (hne rfl).elim
  · rw [tournamentOfBits_adj_of_gt x hgt, tournamentOfBits_adj_of_lt x hgt]
    cases x ⟨(v, u), hgt⟩ <;> simp

/-- Upper-triangular bitstring encoding of a digraph `T` on `Fin n`. -/
noncomputable def bitsOfTournament {n : ℕ} (T : Digraph (Fin n)) : EdgeSlot n → Bool :=
  fun e ↦ by classical exact decide (T.Adj e.1.1 e.1.2)

/-- Definitional unfolding of `bitsOfTournament`. -/
lemma bitsOfTournament_def {n : ℕ} (T : Digraph (Fin n)) :
    bitsOfTournament T = fun e ↦ by classical exact decide (T.Adj e.1.1 e.1.2) := rfl

/-- Slotwise characterization of `bitsOfTournament`. -/
@[simp]
theorem bitsOfTournament_eq_true_iff {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n) :
    bitsOfTournament T e = true ↔ T.Adj e.1.1 e.1.2 := by
  classical simp [bitsOfTournament]

/-- Encoding `tournamentOfBits n x` recovers `x`. -/
@[simp]
theorem bitsOfTournament_tournamentOfBits (n : ℕ) (x : EdgeSlot n → Bool) :
    bitsOfTournament (tournamentOfBits n x) = x := by
  funext ⟨⟨u, v⟩, hlt⟩
  classical
  simp only [bitsOfTournament, tournamentOfBits, hlt, ↓reduceDIte]
  cases x ⟨(u, v), hlt⟩ <;> simp

/-- Decoding `bitsOfTournament T` recovers any tournament `T` on `Fin n`. -/
theorem tournamentOfBits_bitsOfTournament {n : ℕ} {T : Digraph (Fin n)} (hT : T.IsTournament) :
    tournamentOfBits n (bitsOfTournament T) = T := by
  ext u v
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [tournamentOfBits_adj_of_lt _ hlt, bitsOfTournament_eq_true_iff]
  · simp [tournamentOfBits, hT.isLoopless.not_adj_self u]
  · rw [tournamentOfBits_adj_of_gt _ hgt, ← Bool.not_eq_true, bitsOfTournament_eq_true_iff]
    exact (hT.adj_iff_not_adj (ne_of_gt hgt)).symm

/-- Canonical bijection between tournaments on `Fin n` and binary strings `EdgeSlot n → Bool`. -/
noncomputable def tournamentEquivBits (n : ℕ) :
    {T : Digraph (Fin n) // T.IsTournament} ≃ (EdgeSlot n → Bool) where
  toFun T := bitsOfTournament T.1
  invFun x := ⟨tournamentOfBits n x, tournamentOfBits_isTournament n x⟩
  left_inv T := Subtype.ext (tournamentOfBits_bitsOfTournament T.2)
  right_inv x := bitsOfTournament_tournamentOfBits n x

/-- The king search relation $\mathrm{KING}_n \subseteq \{0, 1\}^{n^2} \times [n]_0$ on general
`n`-vertex digraphs. -/
def kingRel (n : ℕ) (x : Fin n × Fin n → Bool) (v : Fin n) : Prop :=
  (digraphOfBits n x).IsKing v

/-- Definitional unfolding of `kingRel`. -/
lemma kingRel_def (n : ℕ) (x : Fin n × Fin n → Bool) (v : Fin n) :
    kingRel n x v = (digraphOfBits n x).IsKing v := rfl

/-- Reachability characterization of `kingRel`. -/
theorem kingRel_iff (n : ℕ) (x : Fin n × Fin n → Bool) (v : Fin n) :
    kingRel n x v ↔
      ∀ u : Fin n, u ≠ v →
        (digraphOfBits n x).Adj v u ∨
          ∃ w : Fin n, (digraphOfBits n x).Adj v w ∧ (digraphOfBits n x).Adj w u := by
  rw [kingRel_def, Digraph.isKing_iff]
  refine ⟨fun h u huv ↦ (h u).resolve_left huv, fun h u ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  exacts [.inl rfl, .inr (h u huv)]

/-- The language $K_n \subseteq \{0, 1\}^{n^2}$ of `n`-vertex digraphs containing at least one
king. -/
def kingLang (n : ℕ) : Set (Fin n × Fin n → Bool) :=
  {x | ∃ v : Fin n, kingRel n x v}

/-- Definitional unfolding of `kingLang`. -/
lemma kingLang_def (n : ℕ) :
    kingLang n = {x | ∃ v : Fin n, kingRel n x v} := rfl

/-- Membership characterization of `kingLang`. -/
@[simp, grind =]
theorem mem_kingLang_iff (n : ℕ) (x : Fin n × Fin n → Bool) :
    x ∈ kingLang n ↔ ∃ v : Fin n, kingRel n x v := Iff.rfl

/-- Membership in `kingLang n` in terms of `Digraph.IsKing`. -/
theorem mem_kingLang_iff_exists_isKing (n : ℕ) (x : Fin n × Fin n → Bool) :
    x ∈ kingLang n ↔ ∃ v : Fin n, (digraphOfBits n x).IsKing v := Iff.rfl

/-- The king-existence decision relation
$\mathrm{EXIST\text{-}KING}_n \subseteq \{0, 1\}^{n^2} \times \{0, 1\}$, relating `x` and `b`
whenever `b = true` if and only if `x ∈ kingLang n`. -/
def existKingRel (n : ℕ) (x : Fin n × Fin n → Bool) (b : Bool) : Prop :=
  (b = true) ↔ x ∈ kingLang n

/-- Definitional unfolding of `existKingRel`. -/
lemma existKingRel_def (n : ℕ) (x : Fin n × Fin n → Bool) (b : Bool) :
    existKingRel n x b = ((b = true) ↔ x ∈ kingLang n) := rfl

/-- Logical characterization of `existKingRel`. -/
@[simp, grind =]
theorem existKingRel_iff (n : ℕ) (x : Fin n × Fin n → Bool) (b : Bool) :
    existKingRel n x b ↔ ((b = true) ↔ x ∈ kingLang n) := Iff.rfl

/-- Positive output characterization of `existKingRel`. -/
theorem existKingRel_true_iff (n : ℕ) (x : Fin n × Fin n → Bool) :
    existKingRel n x true ↔ x ∈ kingLang n := by
  simp [existKingRel]

/-- Negative output characterization of `existKingRel`. -/
theorem existKingRel_false_iff (n : ℕ) (x : Fin n × Fin n → Bool) :
    existKingRel n x false ↔ x ∉ kingLang n := by
  simp [existKingRel]

/-- The decision relation `existKingRel n` is total for every `n : ℕ`. -/
theorem existKingRel_total (n : ℕ) (x : Fin n × Fin n → Bool) :
    ∃ b : Bool, existKingRel n x b := by
  classical
  exact ⟨decide (x ∈ kingLang n), decide_eq_true_iff⟩

/-- The strong-king search relation
$\mathrm{STRONG\text{-}KING}_n \subseteq \{0, 1\}^{\binom{n}{2}} \times [n]_0$ on `n`-vertex
tournaments. -/
def strongKingRel (n : ℕ) (x : EdgeSlot n → Bool) (v : Fin n) : Prop :=
  (tournamentOfBits n x).IsStrongKing v

/-- Definitional unfolding of `strongKingRel`. -/
lemma strongKingRel_def (n : ℕ) (x : EdgeSlot n → Bool) (v : Fin n) :
    strongKingRel n x v = (tournamentOfBits n x).IsStrongKing v := rfl

/-- Two-step path count characterization of `strongKingRel` on in-neighbors. -/
theorem strongKingRel_iff (n : ℕ) (x : EdgeSlot n → Bool) (v : Fin n) :
    strongKingRel n x v ↔
      ∀ u : Fin n, (tournamentOfBits n x).Adj u v →
        (tournamentOfBits n x).twoStepCount u v < (tournamentOfBits n x).twoStepCount v u :=
  (tournamentOfBits_isTournament n x).isStrongKing_iff_forall_adj_twoStepCount_lt

/-- The search relation `strongKingRel n` is total whenever `1 ≤ n`. -/
theorem strongKingRel_total {n : ℕ} (hn : 1 ≤ n) (x : EdgeSlot n → Bool) :
    ∃ v : Fin n, strongKingRel n x v :=
  @Digraph.IsTournament.exists_isStrongKing (Fin n) _ ⟨⟨0, hn⟩⟩ _
    (tournamentOfBits_isTournament n x)

/-- Canonical equivalence indexing `Fin n × Fin n` by `Fin (n ^ 2)`. -/
noncomputable def digraphVarEquiv (n : ℕ) : (Fin n × Fin n) ≃ Fin (n ^ 2) :=
  Fintype.equivFinOfCardEq (card_digraph_vars n)

/-- Canonical equivalence indexing `EdgeSlot n` by `Fin (Nat.choose n 2)`. -/
noncomputable def edgeSlotEquiv (n : ℕ) : EdgeSlot n ≃ Fin (Nat.choose n 2) :=
  Fintype.equivFinOfCardEq (card_edgeSlot n)

/-- Reindexed king-existence relation on `Fin (n ^ 2) → Bool`. -/
noncomputable def existKingRelFin (n : ℕ) (x : Fin (n ^ 2) → Bool) (b : Bool) : Prop :=
  existKingRel n (x ∘ digraphVarEquiv n) b

/-- Definitional unfolding of `existKingRelFin`. -/
lemma existKingRelFin_def (n : ℕ) (x : Fin (n ^ 2) → Bool) (b : Bool) :
    existKingRelFin n x b = existKingRel n (x ∘ digraphVarEquiv n) b := rfl

/-- Characterization of `existKingRelFin` in terms of `existKingRel`. -/
theorem existKingRelFin_iff (n : ℕ) (x : Fin (n ^ 2) → Bool) (b : Bool) :
    existKingRelFin n x b ↔ existKingRel n (x ∘ digraphVarEquiv n) b := Iff.rfl

/-- Totality of `existKingRelFin n` for every `n : ℕ`. -/
theorem existKingRelFin_total (n : ℕ) (x : Fin (n ^ 2) → Bool) :
    ∃ b : Bool, existKingRelFin n x b :=
  existKingRel_total n (x ∘ digraphVarEquiv n)

/-- Reindexed strong-king search relation on `Fin (Nat.choose n 2) → Bool`. -/
noncomputable def strongKingRelFin (n : ℕ) (x : Fin (Nat.choose n 2) → Bool) (v : Fin n) : Prop :=
  strongKingRel n (x ∘ edgeSlotEquiv n) v

/-- Definitional unfolding of `strongKingRelFin`. -/
lemma strongKingRelFin_def (n : ℕ) (x : Fin (Nat.choose n 2) → Bool) (v : Fin n) :
    strongKingRelFin n x v = strongKingRel n (x ∘ edgeSlotEquiv n) v := rfl

/-- Characterization of `strongKingRelFin` in terms of `strongKingRel`. -/
theorem strongKingRelFin_iff (n : ℕ) (x : Fin (Nat.choose n 2) → Bool) (v : Fin n) :
    strongKingRelFin n x v ↔ strongKingRel n (x ∘ edgeSlotEquiv n) v := Iff.rfl

/-- Totality of `strongKingRelFin n` whenever `1 ≤ n`. -/
theorem strongKingRelFin_total {n : ℕ} (hn : 1 ≤ n) (x : Fin (Nat.choose n 2) → Bool) :
    ∃ v : Fin n, strongKingRelFin n x v :=
  strongKingRel_total hn (x ∘ edgeSlotEquiv n)

end BinaryEncodings

/-! ### 4. Query Complexity and Yao's Minimax Principle -/

section QueryComplexityDefs

/-- Deterministic decision-tree query complexity $\mathrm{D}(R)$ of a relation
$R \subseteq (I \to A) \times O$. -/
noncomputable def detQueryComplexity {I A O : Type*} [Fintype A]
    (R : (I → A) → O → Prop) : ℕ :=
  QueryComplexity.DTree.relQueryComplexity R

/-- Definitional unfolding of `detQueryComplexity`. -/
lemma detQueryComplexity_def {I A O : Type*} [Fintype A] (R : (I → A) → O → Prop) :
    detQueryComplexity R = QueryComplexity.DTree.relQueryComplexity R := rfl

/-- $\varepsilon$-error randomized decision-tree query complexity $\mathrm{R}_\varepsilon(R)$ of
a relation $R \subseteq (I \to A) \times O$. -/
noncomputable def randQueryComplexityWithError {I A O : Type*} [Fintype A]
    (ε : ℝ) (R : (I → A) → O → Prop) : ℕ :=
  QueryComplexity.RandDTree.relQueryComplexity ε R

/-- Definitional unfolding of `randQueryComplexityWithError`. -/
lemma randQueryComplexityWithError_def {I A O : Type*} [Fintype A]
    (ε : ℝ) (R : (I → A) → O → Prop) :
    randQueryComplexityWithError ε R = QueryComplexity.RandDTree.relQueryComplexity ε R := rfl

/-- Bounded-error randomized decision-tree query complexity $\mathrm{R}(R) = \mathrm{R}_{1/3}(R)$
of a relation $R \subseteq (I \to A) \times O$. -/
noncomputable def randQueryComplexity {I A O : Type*} [Fintype A]
    (R : (I → A) → O → Prop) : ℕ :=
  randQueryComplexityWithError (1 / 3) R

/-- Definitional unfolding of `randQueryComplexity`. -/
lemma randQueryComplexity_def {I A O : Type*} [Fintype A] (R : (I → A) → O → Prop) :
    randQueryComplexity R = randQueryComplexityWithError (1 / 3) R := rfl

/-- $\varepsilon$-error distributional decision-tree query complexity $\mathrm{D}_\mu(R)$ of a
relation $R \subseteq (I \to A) \times O$ under input weight function $\mu$. -/
noncomputable def distQueryComplexity {I A O : Type*} [Fintype I] [Fintype A]
    (ε : ℝ) (μ : (I → A) → ℝ) (R : (I → A) → O → Prop) : ℕ :=
  QueryComplexity.DTree.distRelQueryComplexity ε μ R

/-- Definitional unfolding of `distQueryComplexity`. -/
lemma distQueryComplexity_def {I A O : Type*} [Fintype I] [Fintype A]
    (ε : ℝ) (μ : (I → A) → ℝ) (R : (I → A) → O → Prop) :
    distQueryComplexity ε μ R = QueryComplexity.DTree.distRelQueryComplexity ε μ R := rfl

/-- Every total relation on a finite variable set `I` has deterministic query complexity at most
`Fintype.card I`. -/
theorem detQueryComplexity_le_card {I A O : Type*} [Fintype I] [Fintype A]
    {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) :
    detQueryComplexity R ≤ Fintype.card I :=
  QueryComplexity.DTree.relQueryComplexity_le_card hR

/-- For $\varepsilon \ge 0$ and any total relation on a finite variable set `I`, randomized query
complexity is bounded above by deterministic query complexity. -/
theorem randQueryComplexityWithError_le_det {I A O : Type*} [Finite I] [Fintype A]
    {ε : ℝ} (hε : 0 ≤ ε) {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) :
    randQueryComplexityWithError ε R ≤ detQueryComplexity R :=
  QueryComplexity.RandDTree.relQueryComplexity_le_det hε hR

/-- Bounded-error randomized query complexity is at most deterministic query complexity for any
total relation on a finite variable set `I`. -/
theorem randQueryComplexity_le_det {I A O : Type*} [Finite I] [Fintype A]
    {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) :
    randQueryComplexity R ≤ detQueryComplexity R :=
  randQueryComplexityWithError_le_det (by norm_num) hR

/-- Deterministic query complexity $\mathrm{D}(\mathrm{EXIST\text{-}KING}_n)$ of deciding king
existence in an `n`-vertex digraph. -/
noncomputable def detExistKingComplexity (n : ℕ) : ℕ :=
  detQueryComplexity (existKingRel n)

/-- Definitional unfolding of `detExistKingComplexity`. -/
lemma detExistKingComplexity_def (n : ℕ) :
    detExistKingComplexity n = detQueryComplexity (existKingRel n) := rfl

/-- Bounded-error randomized query complexity $\mathrm{R}(\mathrm{EXIST\text{-}KING}_n)$ of
deciding king existence in an `n`-vertex digraph. -/
noncomputable def randExistKingComplexity (n : ℕ) : ℕ :=
  randQueryComplexity (existKingRel n)

/-- Definitional unfolding of `randExistKingComplexity`. -/
lemma randExistKingComplexity_def (n : ℕ) :
    randExistKingComplexity n = randQueryComplexity (existKingRel n) := rfl

/-- Deterministic query complexity $\mathrm{D}(\mathrm{STRONG\text{-}KING}_n)$ of finding a
strong king in an `n`-vertex tournament. -/
noncomputable def detStrongKingComplexity (n : ℕ) : ℕ :=
  detQueryComplexity (strongKingRel n)

/-- Definitional unfolding of `detStrongKingComplexity`. -/
lemma detStrongKingComplexity_def (n : ℕ) :
    detStrongKingComplexity n = detQueryComplexity (strongKingRel n) := rfl

/-- Bounded-error randomized query complexity $\mathrm{R}(\mathrm{STRONG\text{-}KING}_n)$ of
finding a strong king in an `n`-vertex tournament. -/
noncomputable def randStrongKingComplexity (n : ℕ) : ℕ :=
  randQueryComplexity (strongKingRel n)

/-- Definitional unfolding of `randStrongKingComplexity`. -/
lemma randStrongKingComplexity_def (n : ℕ) :
    randStrongKingComplexity n = randQueryComplexity (strongKingRel n) := rfl

/-- Deterministic query complexity of `existKingRel n` agrees with its `Fin (n ^ 2)`-indexed
reindexing `existKingRelFin n`. -/
theorem detExistKingComplexity_eq_fin (n : ℕ) :
    detExistKingComplexity n = detQueryComplexity (existKingRelFin n) :=
  QueryComplexity.DTree.relQueryComplexity_congr
    (digraphVarEquiv n) (Equiv.refl Bool) fun _ _ ↦ Iff.rfl

/-- Randomized query complexity of `existKingRel n` agrees with its `Fin (n ^ 2)`-indexed
reindexing `existKingRelFin n`. -/
theorem randExistKingComplexity_eq_fin (n : ℕ) :
    randExistKingComplexity n = randQueryComplexity (existKingRelFin n) :=
  QueryComplexity.RandDTree.relQueryComplexity_congr
    (digraphVarEquiv n) (Equiv.refl Bool) (1 / 3) fun _ _ ↦ Iff.rfl

/-- Deterministic query complexity of `strongKingRel n` agrees with its
`Fin (Nat.choose n 2)`-indexed reindexing `strongKingRelFin n`. -/
theorem detStrongKingComplexity_eq_fin (n : ℕ) :
    detStrongKingComplexity n = detQueryComplexity (strongKingRelFin n) :=
  QueryComplexity.DTree.relQueryComplexity_congr
    (edgeSlotEquiv n) (Equiv.refl (Fin n)) fun _ _ ↦ Iff.rfl

/-- Randomized query complexity of `strongKingRel n` agrees with its
`Fin (Nat.choose n 2)`-indexed reindexing `strongKingRelFin n`. -/
theorem randStrongKingComplexity_eq_fin (n : ℕ) :
    randStrongKingComplexity n = randQueryComplexity (strongKingRelFin n) :=
  QueryComplexity.RandDTree.relQueryComplexity_congr
    (edgeSlotEquiv n) (Equiv.refl (Fin n)) (1 / 3) fun _ _ ↦ Iff.rfl

/-- Trivial query upper bound $\mathrm{D}(\mathrm{EXIST\text{-}KING}_n) \le n^2$. -/
theorem detExistKingComplexity_le (n : ℕ) : detExistKingComplexity n ≤ n ^ 2 :=
  (detQueryComplexity_le_card (existKingRel_total n)).trans_eq (card_digraph_vars n)

/-- Trivial query upper bound $\mathrm{R}(\mathrm{EXIST\text{-}KING}_n) \le n^2$. -/
theorem randExistKingComplexity_le (n : ℕ) : randExistKingComplexity n ≤ n ^ 2 :=
  (randQueryComplexity_le_det (existKingRel_total n)).trans (detExistKingComplexity_le n)

/-- Trivial query upper bound $\mathrm{D}(\mathrm{STRONG\text{-}KING}_n) \le \binom{n}{2}$ for
$n \ge 1$. -/
theorem detStrongKingComplexity_le {n : ℕ} (hn : 1 ≤ n) :
    detStrongKingComplexity n ≤ Nat.choose n 2 :=
  (detQueryComplexity_le_card (strongKingRel_total hn)).trans_eq (card_edgeSlot n)

/-- Trivial query upper bound $\mathrm{R}(\mathrm{STRONG\text{-}KING}_n) \le \binom{n}{2}$ for
$n \ge 1$. -/
theorem randStrongKingComplexity_le {n : ℕ} (hn : 1 ≤ n) :
    randStrongKingComplexity n ≤ Nat.choose n 2 :=
  (randQueryComplexity_le_det (strongKingRel_total hn)).trans (detStrongKingComplexity_le hn)

/-- **Yao's Minimax Principle**: for a total relation $R \subseteq (I \to A) \times O$ on finite
nonempty types and error parameter $\varepsilon \ge 0$, $\mathrm{R}_\varepsilon(R) \ge k$ if and
only if there exists a probability distribution $\mu$ on $I \to A$ with
$\mathrm{D}_\mu(R) \ge k$. -/
theorem lemma_yao_minimax {I A O : Type*} [Fintype I] [Fintype A] [Finite O]
    [Fintype (I → A)] [Nonempty O] [Nonempty (I → A)] {ε : ℝ} (hε : 0 ≤ ε)
    {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) (k : ℕ) :
    k ≤ randQueryComplexityWithError ε R ↔
      ∃ μ, QueryComplexity.IsProbVec μ ∧ k ≤ distQueryComplexity ε μ R :=
  QueryComplexity.yao_minimax_iff hε hR k

/-- **Yao's distributional lower-bound lemma**: any probability distribution $\mu$ on $I \to A$
witnessing $\mathrm{D}_\mu(R) \ge k$ certifies $\mathrm{R}_\varepsilon(R) \ge k$. -/
theorem lemma_yao_lower_bound {I A O : Type*} [Fintype I] [Fintype A] [Fintype (I → A)]
    {ε : ℝ} (hε : 0 ≤ ε) {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o)
    {μ : (I → A) → ℝ} (hμ : QueryComplexity.IsProbVec μ) {k : ℕ}
    (hk : k ≤ distQueryComplexity ε μ R) :
    k ≤ randQueryComplexityWithError ε R := by
  obtain ⟨T₀, hT₀, _⟩ := QueryComplexity.DTree.exists_computesRel_of_total hR
  refine QueryComplexity.yao_minimax_lower_bound hμ (fun T hTd ↦ ?_)
    ⟨QueryComplexity.RandDTree.ofDTree T₀,
      QueryComplexity.RandDTree.computesRelWithError_ofDTree hε hT₀⟩
  by_contra! hle
  exact not_le_of_gt
    ((QueryComplexity.DTree.distRelQueryComplexity_le_of_distError hle).trans_lt hTd) hk

/-- Distributional query complexity lower bound from strict error exceeding $\varepsilon$ on all
deterministic decision trees of depth $< k$. -/
theorem le_distQueryComplexity_of_lt_distError {I A O : Type*} [Fintype I] [Fintype A]
    {ε : ℝ} (hε : 0 ≤ ε) {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o)
    (μ : (I → A) → ℝ) {k : ℕ}
    (hk : ∀ T : QueryComplexity.DTree I A O, T.depth < k → ε < T.distError μ R) :
    k ≤ distQueryComplexity ε μ R := by
  obtain ⟨T₀, hT₀, _⟩ := QueryComplexity.DTree.exists_computesRel_of_total hR
  have hT₀_dist : T₀.distError μ R ≤ ε := by
    rw [QueryComplexity.DTree.distError_of_computesRel hT₀]
    exact hε
  rw [distQueryComplexity_def, QueryComplexity.DTree.distRelQueryComplexity_def]
  refine le_csInf ⟨T₀.depth, T₀, hT₀_dist, le_rfl⟩ ?_
  rintro d ⟨T, hT_dist, hT_depth⟩
  by_contra! hdk
  exact not_lt_of_ge hT_dist (hk T (hT_depth.trans_lt hdk))

/-- Direct Yao lower bound from strict distributional error $> \varepsilon$ on all deterministic
decision trees of depth $< k$. -/
theorem lemma_yao_lower_bound_of_distError {I A O : Type*} [Fintype I] [Fintype A]
    [Fintype (I → A)] {ε : ℝ} (hε : 0 ≤ ε) {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o)
    {μ : (I → A) → ℝ} (hμ : QueryComplexity.IsProbVec μ) {k : ℕ}
    (hk : ∀ T : QueryComplexity.DTree I A O, T.depth < k → ε < T.distError μ R) :
    k ≤ randQueryComplexityWithError ε R :=
  lemma_yao_lower_bound hε hR hμ (le_distQueryComplexity_of_lt_distError hε hR μ hk)

end QueryComplexityDefs

end Papers.arxiv_2504_19386

end
