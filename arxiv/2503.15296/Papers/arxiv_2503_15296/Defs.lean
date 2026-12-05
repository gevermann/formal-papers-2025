module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Tian Li, Po-Wen Yang, "Constructing the
   antimagic labelings for double stars union paths on three vertices", arXiv:2503.15296 (v1),
   https://arxiv.org/abs/2503.15296v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.WithBot
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Graph Invariants for $G + c P_3$ and Double Stars

Foundational definitions and structural theorems under standard Lean axioms for the disjoint
union $G + c P_3$, the Chaves et al. invariants ($\ell$, $t$, $\beta(G)$, $\tau(G)$), the
double-star bounds and exact target formula, and the $P_3$-union antimagic monotonicity
conjecture, formalizing Wei-Tian Li and Po-Wen Yang, *Constructing the antimagic labelings for
double stars union paths on three vertices* (`arXiv:2503.15296v1`).

## Main declarations

- **Disjoint copies and $G + c P_3$**: `disjointCopies`, `disjointCopies_def`,
  `disjointCopies_adj`, `disjointCopies_adj_mk_mk`, `instDecidableRelDisjointCopiesAdj`,
  `unionThreePaths`, `unionThreePaths_def`, `instFiniteEdgeSetUnionThreePaths`,
  `unionThreePathsZeroIso`, `unionThreePathsZeroIso_apply`, `unionThreePathsZeroIso_symm_apply`,
  `unionThreePathsCongr`, `unionThreePathsCongr_apply_inl`, `unionThreePathsCongr_apply_inr`,
  `threePathCopyEdge`, `disjointCopiesThreePathsEdgeEquiv`,
  `disjointCopiesThreePathsEdgeEquiv_apply`, `ncard_edgeSet_disjointCopies_threePaths`,
  `ncard_edgeSet_unionThreePaths`, `natCard_unionThreePaths_verts`.
- **Graph invariants $\ell$, $t$, $\beta(G)$, and $\tau(G)$**: `internalEdgeSet`,
  `internalEdgeSet_def`, `mem_internalEdgeSet_iff`, `internalEdgeCount`, `internalEdgeCount_def`,
  `internalEdgeCount_eq_of_iso`, `threePathComponentCount`, `threePathComponentCount_def`,
  `threePathComponentCount_eq_of_iso`, `beta`, `beta_def`, `beta_eq_of_iso`,
  `isLeaf_unionThreePaths_inr_zero`, `isLeaf_unionThreePaths_inr_two`,
  `not_isLeaf_unionThreePaths_inr_one`, `unionThreePathsEdgeEquiv`,
  `coe_unionThreePathsEdgeEquiv_symm_inl`, `coe_unionThreePathsEdgeEquiv_symm_inr`,
  `unionThreePathsRightEdge`, `unionThreePathsRightEdge_def`,
  `bddAbove_antimagic_unionThreePaths`, `tau`, `tau_def`, `tau_eq_bot_iff`, `le_tau_iff`,
  `tau_eq_coe_iff`, `tau_eq_of_iso`.
- **Double-star bounds and $P_3$-monotonicity conjecture**: `tauZero`, `tauZero_def`,
  `tauLinear`, `tauLinear_def`, `doubleStarTauFormula`, `doubleStarTauFormula_def`,
  `doubleStarTauFormula_of_le_two`, `doubleStarTauFormula_of_two_le_le_six`,
  `doubleStarTauFormula_of_eq_seven_le`, `doubleStarTauFormula_of_eq_seven_ge`,
  `doubleStarTauFormula_of_eight_le`, `IsThreePathAntimagicMonotone`, `ChavezThreePathConjecture`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 124–197`): Definition 1 of $\tau(G)$, the upper-bound quantity $\beta(G)$
  (`lines 129–135`), Conjecture 3, and the target formula of Theorem 2
  (`\label{main}`, `lines 175–197`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15296

/-! ### 1. Disjoint Copies and $G + c P_3$ -/

/-- The disjoint union $c H$ of `c` copies of a simple graph `H` on `Σ _ : Fin c, W`. -/
def disjointCopies (c : ℕ) {W : Type*} (H : SimpleGraph W) : SimpleGraph (Σ _ : Fin c, W) :=
  SimpleGraph.disjointUnion fun _ : Fin c ↦ H

/-- Definitional unfolding of `disjointCopies`. -/
theorem disjointCopies_def (c : ℕ) {W : Type*} (H : SimpleGraph W) :
    disjointCopies c H = SimpleGraph.disjointUnion fun _ : Fin c ↦ H := by rfl

/-- Adjacency in `disjointCopies c H` holds iff both vertices lie in the same copy and are
adjacent in `H`. -/
@[simp, grind =]
theorem disjointCopies_adj {c : ℕ} {W : Type*} {H : SimpleGraph W} (x y : Σ _ : Fin c, W) :
    (disjointCopies c H).Adj x y ↔ x.1 = y.1 ∧ H.Adj x.2 y.2 := by
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩; dsimp [disjointCopies]
  exact ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact ⟨rfl, hadj⟩,
    fun ⟨h, hadj⟩ ↦ by cases h; exact ⟨rfl, hadj⟩⟩

/-- Two vertices in the same copy `i : Fin c` of `disjointCopies c H` are adjacent iff they are
adjacent in `H`. -/
@[grind =]
theorem disjointCopies_adj_mk_mk {c : ℕ} {W : Type*} (H : SimpleGraph W) (i : Fin c) (u v : W) :
    (disjointCopies c H).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ H.Adj u v := by simp

/-- Decidable adjacency on `disjointCopies c H` when `H` has decidable adjacency. -/
instance instDecidableRelDisjointCopiesAdj (c : ℕ) {W : Type*} (H : SimpleGraph W)
    [DecidableRel H.Adj] : DecidableRel (disjointCopies c H).Adj :=
  fun x y ↦ decidable_of_iff (x.1 = y.1 ∧ H.Adj x.2 y.2) (disjointCopies_adj x y).symm

/-- The disjoint union $G + c P_3$ of `G` with `c` copies of `SimpleGraph.pathGraph 3`. -/
def unionThreePaths {V : Type*} (G : SimpleGraph V) (c : ℕ) :
    SimpleGraph (V ⊕ (Σ _ : Fin c, Fin 3)) :=
  G ⊕g disjointCopies c (SimpleGraph.pathGraph 3)

/-- Definitional unfolding of `unionThreePaths`. -/
theorem unionThreePaths_def {V : Type*} (G : SimpleGraph V) (c : ℕ) :
    unionThreePaths G c = (G ⊕g disjointCopies c (SimpleGraph.pathGraph 3)) := by rfl

/-- The edge set of `unionThreePaths G c` is finite whenever `G.edgeSet` is finite. -/
instance instFiniteEdgeSetUnionThreePaths {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet]
    (c : ℕ) : Finite (unionThreePaths G c).edgeSet :=
  Finite.of_equiv _ SimpleGraph.edgeSetSumEquiv.symm

/-- Canonical graph isomorphism `unionThreePaths G 0 ≃g G` eliminating the empty `Fin 0` summand. -/
def unionThreePathsZeroIso {V : Type*} (G : SimpleGraph V) : unionThreePaths G 0 ≃g G where
  toFun | .inl v => v | .inr ⟨i, _⟩ => i.elim0
  invFun v := .inl v
  left_inv
    | .inl _ => rfl
    | .inr ⟨i, _⟩ => i.elim0
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨i, _⟩
    · rcases y with v | ⟨j, _⟩
      · simp [unionThreePaths]
      · exact j.elim0
    · exact i.elim0

/-- Applying `unionThreePathsZeroIso G` to a left vertex `.inl v` returns `v`. -/
@[simp]
theorem unionThreePathsZeroIso_apply {V : Type*} (G : SimpleGraph V) (v : V) :
    unionThreePathsZeroIso G (.inl v) = v := by rfl

/-- Applying `(unionThreePathsZeroIso G).symm` to `v` returns `.inl v`. -/
@[simp]
theorem unionThreePathsZeroIso_symm_apply {V : Type*} (G : SimpleGraph V) (v : V) :
    (unionThreePathsZeroIso G).symm v = .inl v := by rfl

/-- Graph isomorphism `unionThreePaths G c ≃g unionThreePaths H c` induced by `φ : G ≃g H`. -/
def unionThreePathsCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (c : ℕ) : unionThreePaths G c ≃g unionThreePaths H c :=
  SimpleGraph.Iso.sumCongr φ SimpleGraph.Iso.refl

/-- Applying `unionThreePathsCongr φ c` to `.inl v` maps `v` by `φ`. -/
@[simp]
theorem unionThreePathsCongr_apply_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (c : ℕ) (v : V) : unionThreePathsCongr φ c (.inl v) = .inl (φ v) := by rfl

/-- Applying `unionThreePathsCongr φ c` to `.inr p` leaves the $P_3$ vertex `p` fixed. -/
@[simp]
theorem unionThreePathsCongr_apply_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (c : ℕ) (p : Σ _ : Fin c, Fin 3) :
    unionThreePathsCongr φ c (.inr p) = .inr p := by rfl

private lemma pathGraph_three_adj_zero_one : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
private lemma pathGraph_three_adj_one_two : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide

/-- The `j`-th edge (`0` or `1`) of the `i`-th copy of `P_3` inside
`disjointCopies c (SimpleGraph.pathGraph 3)`. -/
def threePathCopyEdge (c : ℕ) (i : Fin c) (j : Fin 2) :
    (disjointCopies c (SimpleGraph.pathGraph 3)).edgeSet :=
  if j.val = 0 then
    ⟨s(⟨i, 0⟩, ⟨i, 1⟩), (SimpleGraph.mem_edgeSet _).mpr ((disjointCopies_adj _ _).mpr
      ⟨rfl, pathGraph_three_adj_zero_one⟩)⟩
  else
    ⟨s(⟨i, 1⟩, ⟨i, 2⟩), (SimpleGraph.mem_edgeSet _).mpr ((disjointCopies_adj _ _).mpr
      ⟨rfl, pathGraph_three_adj_one_two⟩)⟩

private def copyIdxOfThreePathEdge {c : ℕ}
    (e : (disjointCopies c (SimpleGraph.pathGraph 3)).edgeSet) : Fin c :=
  Sym2.fromRelNdrec (sym := (disjointCopies c (SimpleGraph.pathGraph 3)).symm)
    e.1 e.2 (fun x _ _ ↦ x.1) (fun x y h ↦ ((disjointCopies_adj x y).mp h).1)

/-- Explicit bijection `Fin c × Fin 2 ≃ (disjointCopies c (SimpleGraph.pathGraph 3)).edgeSet`. -/
def disjointCopiesThreePathsEdgeEquiv (c : ℕ) :
    (Fin c × Fin 2) ≃ (disjointCopies c (SimpleGraph.pathGraph 3)).edgeSet where
  toFun p := threePathCopyEdge c p.1 p.2
  invFun e :=
    ⟨copyIdxOfThreePathEdge e,
      if (0 : Fin 3) ∈ Sym2.map (fun p : Σ _ : Fin c, Fin 3 ↦ p.2) e.1 then 0 else 1⟩
  left_inv := by rintro ⟨i, j⟩; fin_cases j <;> rfl
  right_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with ⟨i, u⟩; rcases y with ⟨i', v⟩
      obtain ⟨hii, huv⟩ :=
        (disjointCopies_adj ⟨i, u⟩ ⟨i', v⟩).mp ((SimpleGraph.mem_edgeSet _).mp he)
      dsimp at hii huv; subst hii; apply Subtype.ext
      change (threePathCopyEdge c i (if (0 : Fin 3) ∈
        Sym2.map (fun p : Σ _ : Fin c, Fin 3 ↦ p.2) s(⟨i, u⟩, ⟨i, v⟩) then 0 else 1) :
          Sym2 (Σ _ : Fin c, Fin 3)) = _
      dsimp [threePathCopyEdge]
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj, Sym2.eq_swap]

/-- Applying `disjointCopiesThreePathsEdgeEquiv c` to `p` returns `threePathCopyEdge c p.1 p.2`. -/
@[simp]
theorem disjointCopiesThreePathsEdgeEquiv_apply (c : ℕ) (p : Fin c × Fin 2) :
    disjointCopiesThreePathsEdgeEquiv c p = threePathCopyEdge c p.1 p.2 := by rfl

/-- The disjoint union of `c` copies of `pathGraph 3` has `2 * c` edges. -/
theorem ncard_edgeSet_disjointCopies_threePaths (c : ℕ) :
    (disjointCopies c (SimpleGraph.pathGraph 3)).edgeSet.ncard = 2 * c := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (disjointCopiesThreePathsEdgeEquiv c).symm,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-- For a finite-edge graph `G`, `unionThreePaths G c` has `G.edgeSet.ncard + 2 * c` edges. -/
theorem ncard_edgeSet_unionThreePaths {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] (c : ℕ) :
    (unionThreePaths G c).edgeSet.ncard = G.edgeSet.ncard + 2 * c := by
  rw [← Nat.card_coe_set_eq, unionThreePaths_def, Nat.card_congr SimpleGraph.edgeSetSumEquiv,
    Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ncard_edgeSet_disjointCopies_threePaths]

/-- On a finite vertex type `V`, the vertex type of `unionThreePaths G c` has cardinality
`Nat.card V + 3 * c`. -/
theorem natCard_unionThreePaths_verts {V : Type*} [Finite V] (c : ℕ) :
    Nat.card (V ⊕ (Σ _ : Fin c, Fin 3)) = Nat.card V + 3 * c := by
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Σ _ : Fin c, Fin 3), Fintype.card_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
    Nat.mul_comm]

/-! ### 2. Invariants $\ell$, $t$, $\beta(G)$, and $\tau(G)$ -/

/-- The set of internal edges of `G`: edges neither of whose endpoints is a leaf of `G`. -/
def internalEdgeSet {V : Type*} (G : SimpleGraph V) : Set G.edgeSet :=
  {e | ∀ v ∈ e.1, ¬ G.IsLeaf v}

/-- Definitional unfolding of `internalEdgeSet`. -/
theorem internalEdgeSet_def {V : Type*} (G : SimpleGraph V) :
    internalEdgeSet G = {e | ∀ v ∈ e.1, ¬ G.IsLeaf v} := by rfl

/-- An edge `e : G.edgeSet` belongs to `internalEdgeSet G` iff neither endpoint is a leaf. -/
@[simp, grind =]
theorem mem_internalEdgeSet_iff {V : Type*} {G : SimpleGraph V} {e : G.edgeSet} :
    e ∈ internalEdgeSet G ↔ ∀ v ∈ e.1, ¬ G.IsLeaf v := by rfl

/-- The number $\ell(G)$ of internal edges of `G`. -/
noncomputable def internalEdgeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  (internalEdgeSet G).ncard

/-- Definitional unfolding of `internalEdgeCount`. -/
theorem internalEdgeCount_def {V : Type*} (G : SimpleGraph V) :
    internalEdgeCount G = (internalEdgeSet G).ncard := by rfl

/-- Graph isomorphisms preserve `internalEdgeCount`. -/
theorem internalEdgeCount_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : internalEdgeCount G = internalEdgeCount H := by
  have himg : φ.mapEdgeSet '' internalEdgeSet G = internalEdgeSet H := by
    ext e'; simp only [Set.mem_image, mem_internalEdgeSet_iff]
    refine ⟨?_, fun hmem ↦ ⟨φ.mapEdgeSet.symm e', ?_, φ.mapEdgeSet.apply_symm_apply e'⟩⟩
    · rintro ⟨⟨e, he⟩, hmem, rfl⟩ w hw
      induction e using Sym2.ind with
      | _ u v =>
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact fun hl ↦ hmem u (Sym2.mem_mk_left u v) ((φ.isLeaf_iff u).mpr hl)
        · exact fun hl ↦ hmem v (Sym2.mem_mk_right u v) ((φ.isLeaf_iff v).mpr hl)
    · rcases e' with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ u' v' =>
        intro w hw hl
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hmem u' (Sym2.mem_mk_left u' v') (by simpa using (φ.isLeaf_iff (φ.symm u')).mp hl)
        · exact hmem v' (Sym2.mem_mk_right u' v') (by simpa using (φ.isLeaf_iff (φ.symm v')).mp hl)
  rw [internalEdgeCount_def, internalEdgeCount_def, ← himg,
    Set.ncard_image_of_injective _ φ.mapEdgeSet.injective]

/-- The number $t(G)$ of connected components of `G` whose induced subgraph is isomorphic to
`SimpleGraph.pathGraph 3`. -/
noncomputable def threePathComponentCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {K : G.ConnectedComponent | Nonempty (G.induce K.supp ≃g SimpleGraph.pathGraph 3)}.ncard

/-- Definitional unfolding of `threePathComponentCount`. -/
theorem threePathComponentCount_def {V : Type*} (G : SimpleGraph V) :
    threePathComponentCount G =
      {K : G.ConnectedComponent | Nonempty (G.induce K.supp ≃g SimpleGraph.pathGraph 3)}.ncard :=
  by rfl

/-- Graph isomorphisms preserve `threePathComponentCount`. -/
theorem threePathComponentCount_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : threePathComponentCount G = threePathComponentCount H := by
  have hsuppIso : ∀ K : G.ConnectedComponent,
      G.induce K.supp ≃g H.induce (φ.connectedComponentEquiv K).supp := fun K ↦
    { toEquiv := K.isoEquivSupp φ, map_rel_iff' := fun {a b} ↦ φ.map_rel_iff' }
  have himg : φ.connectedComponentEquiv ''
      {K : G.ConnectedComponent | Nonempty (G.induce K.supp ≃g SimpleGraph.pathGraph 3)} =
      {L : H.ConnectedComponent | Nonempty (H.induce L.supp ≃g SimpleGraph.pathGraph 3)} := by
    ext L; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨K, ⟨ψ⟩, hKL⟩ ↦ ?_, fun ⟨ψ⟩ ↦ ?_⟩
    · subst hKL; exact ⟨(hsuppIso K).symm.trans ψ⟩
    · let K := φ.connectedComponentEquiv.symm L
      have heq : φ.connectedComponentEquiv K = L := φ.connectedComponentEquiv.apply_symm_apply L
      refine ⟨K, ⟨(hsuppIso K).trans (by rw [heq]; exact ψ)⟩, heq⟩
  rw [threePathComponentCount_def, threePathComponentCount_def, ← himg,
    Set.ncard_image_of_injective _ φ.connectedComponentEquiv.injective]

/-- The Chaves–Le–Lin–Liu–Shurman upper-bound parameter $\beta(G)$ for a finite graph `G`:
$\min\{\lfloor (3 + 2\sqrt{2})(m - n) + (1 + \sqrt{2})(m + \tfrac{1}{2}) \rfloor,
2m + 5(\ell - t) + 1\}$. -/
noncomputable def beta {V : Type*} (G : SimpleGraph V) : ℤ :=
  min ⌊(3 + 2 * Real.sqrt 2) * ((G.edgeSet.ncard : ℝ) - (Nat.card V : ℝ)) +
      (1 + Real.sqrt 2) * ((G.edgeSet.ncard : ℝ) + 1 / 2)⌋
    (2 * (G.edgeSet.ncard : ℤ) +
      5 * ((internalEdgeCount G : ℤ) - (threePathComponentCount G : ℤ)) + 1)

/-- Definitional unfolding of `beta`. -/
theorem beta_def {V : Type*} (G : SimpleGraph V) :
    beta G = min ⌊(3 + 2 * Real.sqrt 2) * ((G.edgeSet.ncard : ℝ) - (Nat.card V : ℝ)) +
        (1 + Real.sqrt 2) * ((G.edgeSet.ncard : ℝ) + 1 / 2)⌋
      (2 * (G.edgeSet.ncard : ℤ) +
        5 * ((internalEdgeCount G : ℤ) - (threePathComponentCount G : ℤ)) + 1) := by rfl

/-- Graph isomorphisms preserve `beta`. -/
theorem beta_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : beta G = beta H := by
  have hedge : G.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr φ.mapEdgeSet
  rw [beta_def, beta_def, hedge, Nat.card_congr φ.toEquiv, internalEdgeCount_eq_of_iso φ,
    threePathComponentCount_eq_of_iso φ]

/-- The edge `(inr ⟨i, 0⟩, inr ⟨i, 1⟩)` of `unionThreePaths G c` is adjacent. -/
lemma adj_unionThreePaths_inr_zero_one {V : Type*} (G : SimpleGraph V) (c : ℕ) (i : Fin c) :
    (unionThreePaths G c).Adj (.inr ⟨i, 0⟩) (.inr ⟨i, 1⟩) :=
  SimpleGraph.sum_adj_inr.mpr ((disjointCopies_adj _ _).mpr ⟨rfl, pathGraph_three_adj_zero_one⟩)

/-- The edge `(inr ⟨i, 2⟩, inr ⟨i, 1⟩)` of `unionThreePaths G c` is adjacent. -/
lemma adj_unionThreePaths_inr_two_one {V : Type*} (G : SimpleGraph V) (c : ℕ) (i : Fin c) :
    (unionThreePaths G c).Adj (.inr ⟨i, 2⟩) (.inr ⟨i, 1⟩) :=
  SimpleGraph.sum_adj_inr.mpr
    ((disjointCopies_adj _ _).mpr ⟨rfl, pathGraph_three_adj_one_two.symm⟩)

/-- Endpoint `.inr ⟨i, 0⟩` of the `i`-th $P_3$ copy is a leaf in `unionThreePaths G c`. -/
lemma isLeaf_unionThreePaths_inr_zero {V : Type*} (G : SimpleGraph V) (c : ℕ) (i : Fin c) :
    (unionThreePaths G c).IsLeaf (.inr ⟨i, 0⟩) := by
  refine ⟨.inr ⟨i, 1⟩, adj_unionThreePaths_inr_zero_one G c i, ?_⟩
  rintro (v | ⟨j, u⟩) hw
  · simp [unionThreePaths] at hw
  · obtain ⟨rfl, hadj⟩ := (disjointCopies_adj _ _).mp (SimpleGraph.sum_adj_inr.mp hw)
    have hu : u = 1 := by fin_cases u <;> simp_all [SimpleGraph.pathGraph_adj]
    subst hu; rfl

/-- Endpoint `.inr ⟨i, 2⟩` of the `i`-th $P_3$ copy is a leaf in `unionThreePaths G c`. -/
lemma isLeaf_unionThreePaths_inr_two {V : Type*} (G : SimpleGraph V) (c : ℕ) (i : Fin c) :
    (unionThreePaths G c).IsLeaf (.inr ⟨i, 2⟩) := by
  refine ⟨.inr ⟨i, 1⟩, adj_unionThreePaths_inr_two_one G c i, ?_⟩
  rintro (v | ⟨j, u⟩) hw
  · simp [unionThreePaths] at hw
  · obtain ⟨rfl, hadj⟩ := (disjointCopies_adj _ _).mp (SimpleGraph.sum_adj_inr.mp hw)
    have hu : u = 1 := by fin_cases u <;> simp_all [SimpleGraph.pathGraph_adj]
    subst hu; rfl

/-- Center `.inr ⟨i, 1⟩` of the `i`-th $P_3$ copy is not a leaf in `unionThreePaths G c`. -/
lemma not_isLeaf_unionThreePaths_inr_one {V : Type*} (G : SimpleGraph V) (c : ℕ)
    (i : Fin c) : ¬ (unionThreePaths G c).IsLeaf (.inr ⟨i, 1⟩) := by
  intro hl
  have heq := hl.eq_of_adj (adj_unionThreePaths_inr_zero_one G c i).symm
    (adj_unionThreePaths_inr_two_one G c i).symm
  simp at heq

/-- The edge set of `unionThreePaths G c` decomposes into `G.edgeSet` and the $c P_3$ edges. -/
def unionThreePathsEdgeEquiv {V : Type*} (G : SimpleGraph V) (c : ℕ) :
    (unionThreePaths G c).edgeSet ≃
      G.edgeSet ⊕ (disjointCopies c (SimpleGraph.pathGraph 3)).edgeSet :=
  SimpleGraph.edgeSetSumEquiv

/-- Underlying `Sym2` pair for `(unionThreePathsEdgeEquiv G c).symm (.inl e)`. -/
@[simp]
theorem coe_unionThreePathsEdgeEquiv_symm_inl {V : Type*} (G : SimpleGraph V) (c : ℕ)
    (e : G.edgeSet) :
    (((unionThreePathsEdgeEquiv G c).symm (.inl e) : (unionThreePaths G c).edgeSet) :
      Sym2 (V ⊕ (Σ _ : Fin c, Fin 3))) = Sym2.map Sum.inl e.1 := by
  exact SimpleGraph.coe_edgeSetSumEquiv_symm_inl e

/-- Underlying `Sym2` pair for `(unionThreePathsEdgeEquiv G c).symm (.inr e)`. -/
@[simp]
theorem coe_unionThreePathsEdgeEquiv_symm_inr {V : Type*} (G : SimpleGraph V) (c : ℕ)
    (e : (disjointCopies c (SimpleGraph.pathGraph 3)).edgeSet) :
    (((unionThreePathsEdgeEquiv G c).symm (.inr e) : (unionThreePaths G c).edgeSet) :
      Sym2 (V ⊕ (Σ _ : Fin c, Fin 3))) = Sym2.map Sum.inr e.1 := by
  exact SimpleGraph.coe_edgeSetSumEquiv_symm_inr e

/-- The `j`-th edge of the `i`-th $P_3$ copy inside `unionThreePaths G c`. -/
def unionThreePathsRightEdge {V : Type*} (G : SimpleGraph V) (c : ℕ)
    (i : Fin c) (j : Fin 2) : (unionThreePaths G c).edgeSet :=
  (unionThreePathsEdgeEquiv G c).symm (.inr (threePathCopyEdge c i j))

/-- Definitional unfolding of `unionThreePathsRightEdge`. -/
theorem unionThreePathsRightEdge_def {V : Type*} (G : SimpleGraph V) (c : ℕ)
    (i : Fin c) (j : Fin 2) :
    unionThreePathsRightEdge G c i j =
      (unionThreePathsEdgeEquiv G c).symm (.inr (threePathCopyEdge c i j)) := by rfl

/-- Underlying `Sym2` pair for `unionThreePathsRightEdge G c i 0`. -/
lemma coe_unionThreePathsRightEdge_zero {V : Type*} (G : SimpleGraph V) (c : ℕ) (i : Fin c) :
    (unionThreePathsRightEdge G c i 0 : Sym2 (V ⊕ (Σ _ : Fin c, Fin 3))) =
      s(Sum.inr ⟨i, 0⟩, Sum.inr ⟨i, 1⟩) :=
  SimpleGraph.coe_edgeSetSumEquiv_symm_inr (G := G) (threePathCopyEdge c i 0)

/-- Underlying `Sym2` pair for `unionThreePathsRightEdge G c i 1`. -/
lemma coe_unionThreePathsRightEdge_one {V : Type*} (G : SimpleGraph V) (c : ℕ) (i : Fin c) :
    (unionThreePathsRightEdge G c i 1 : Sym2 (V ⊕ (Σ _ : Fin c, Fin 3))) =
      s(Sum.inr ⟨i, 1⟩, Sum.inr ⟨i, 2⟩) :=
  SimpleGraph.coe_edgeSetSumEquiv_symm_inr (G := G) (threePathCopyEdge c i 1)

private lemma unionThreePathsRightEdge_inj {V : Type*} (G : SimpleGraph V) (c : ℕ) :
    Function.Injective (fun p : Fin c × Fin 2 ↦ unionThreePathsRightEdge G c p.1 p.2) := by
  intro p₁ p₂ h
  dsimp only [unionThreePathsRightEdge] at h
  exact (disjointCopiesThreePathsEdgeEquiv c).injective
    (Sum.inr.inj ((unionThreePathsEdgeEquiv G c).symm.injective h))

/-- Induced weight of the center vertex `.inr ⟨i, 1⟩` in `unionThreePaths G c`. -/
lemma inducedWeight_unionThreePaths_inr_one {V : Type*} (G : SimpleGraph V)
    [Finite G.edgeSet] (c : ℕ) (f : (unionThreePaths G c).EdgeLabeling ℕ) (i : Fin c) :
    (unionThreePaths G c).inducedWeight f (.inr ⟨i, 1⟩) =
      f (unionThreePathsRightEdge G c i 0) + f (unionThreePathsRightEdge G c i 1) := by
  classical
  rw [SimpleGraph.inducedWeight_def]
  let e0 := unionThreePathsRightEdge G c i 0
  let e1 := unionThreePathsRightEdge G c i 1
  have he01 : e0 ≠ e1 := fun h ↦ by
    have hp := @unionThreePathsRightEdge_inj _ G c (i, 0) (i, 1) h; simp at hp
  have hset : (Set.toFinite {e : (unionThreePaths G c).edgeSet |
      e.1 ∈ (unionThreePaths G c).incidenceSet (.inr ⟨i, 1⟩)}).toFinset = {e0, e1} := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun he ↦ ?_, ?_⟩
    · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
      have hadj : (unionThreePaths G c).Adj (.inr ⟨i, 1⟩) w :=
        (unionThreePaths G c).mem_edgeSet.mp (hw ▸ e.2)
      rcases w with v | ⟨j, u⟩
      · simp [unionThreePaths] at hadj
      · obtain ⟨rfl, hu⟩ := (disjointCopies_adj _ _).mp (SimpleGraph.sum_adj_inr.mp hadj)
        have hu02 : u = 0 ∨ u = 2 := by fin_cases u <;> simp_all [SimpleGraph.pathGraph_adj]
        rcases hu02 with rfl | rfl
        · exact Or.inl (Subtype.ext (hw.trans
            (Sym2.eq_swap.trans (coe_unionThreePathsRightEdge_zero G c i).symm)))
        · exact Or.inr (Subtype.ext (hw.trans (coe_unionThreePathsRightEdge_one G c i).symm))
    · rintro (rfl | rfl)
      · exact ⟨e0.2, (coe_unionThreePathsRightEdge_zero G c i).symm ▸ Sym2.mem_mk_right _ _⟩
      · exact ⟨e1.2, (coe_unionThreePathsRightEdge_one G c i).symm ▸ Sym2.mem_mk_left _ _⟩
  rw [hset, Finset.sum_pair (f := (f : (unionThreePaths G c).edgeSet → ℕ)) he01]

/-- Closed form for `2 * ∑ x ∈ Finset.Icc 1 N, x`. -/
lemma sum_Icc_one_eq (N : ℕ) : ∑ x ∈ Finset.Icc 1 N, x = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih]
    obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self N).two_dvd
    have hnext : (N + 1) * (N + 2) = 2 * (q + (N + 1)) := by nlinarith
    rw [hq, hnext]; omega

/-- Closed form for `2 * ∑ x ∈ Finset.Icc (K + 1) (K + c), x`. -/
lemma sum_Icc_succ_add_eq (K c : ℕ) :
    2 * ∑ x ∈ Finset.Icc (K + 1) (K + c), x = c * (2 * K + c + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hins : Finset.Icc (K + 1) (K + (c + 1)) =
        insert (K + c + 1) (Finset.Icc (K + 1) (K + c)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), Nat.mul_add, ih]; ring

private lemma sum_finset_ge_of_gt {S : Finset ℕ} (M : ℕ) (hgt : ∀ x ∈ S, M < x) :
    S.card * M + S.card * (S.card + 1) / 2 ≤ ∑ x ∈ S, x := by
  let e := S.orderEmbOfFin rfl
  have hsum : ∑ x ∈ S, x = ∑ idx : Fin S.card, e idx := by
    refine (Finset.sum_bij (fun idx _ ↦ e idx)
      (fun idx _ ↦ Finset.orderEmbOfFin_mem S rfl idx) (fun _ _ _ _ h ↦ e.injective h)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)).symm
    obtain ⟨idx, rfl⟩ : x ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
    exact ⟨idx, Finset.mem_univ idx, rfl⟩
  have hstep : ∀ idx : Fin S.card, M + 1 + idx.val ≤ e idx := by
    intro ⟨k, hk⟩; change M + 1 + k ≤ e ⟨k, hk⟩
    induction k with
    | zero => have := hgt (e ⟨0, hk⟩) (Finset.orderEmbOfFin_mem S rfl ⟨0, hk⟩); omega
    | succ k ih =>
      have hk' : k < S.card := by omega
      have := ih hk'
      have : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ := e.strictMono (Fin.lt_def.mpr (by simp))
      omega
  have harith : ∀ n : ℕ, 2 * ∑ idx : Fin n, (M + 1 + idx.val) = 2 * (n * M) + n * (n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      rw [Fin.sum_univ_castSucc, Nat.mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, ihn]; ring
  have hle : ∑ idx : Fin S.card, (M + 1 + idx.val) ≤ ∑ idx : Fin S.card, e idx :=
    Finset.sum_le_sum fun idx _ ↦ hstep idx
  obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self S.card).two_dvd
  have hdiv : S.card * (S.card + 1) / 2 = q := by rw [hq]; omega
  have h2 := harith S.card
  rw [hsum, hdiv]; omega

/-- For every graph `G` with finitely many edges, the set
`{c : ℕ | (unionThreePaths G c).IsAntimagic}` is bounded above. -/
theorem bddAbove_antimagic_unionThreePaths {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] :
    BddAbove {c : ℕ | (unionThreePaths G c).IsAntimagic} := by
  classical
  let m := G.edgeSet.ncard
  refine ⟨7 * m + 1, fun c hc ↦ ?_⟩
  obtain ⟨f, hf_bij, hf_inj⟩ := hc
  let H := unionThreePaths G c
  let M := m + 2 * c
  have hM : H.edgeSet.ncard = M := ncard_edgeSet_unionThreePaths G c
  let w : Fin c → ℕ := fun i ↦ H.inducedWeight f (.inr ⟨i, 1⟩)
  have hw_inj : Function.Injective w := fun i j hij ↦
    Sigma.mk.inj_iff.mp (Sum.inr.inj (hf_inj hij)) |>.1
  let S_low : Finset (Fin c) := Finset.univ.filter fun i : Fin c ↦ w i ≤ M
  let S_high : Finset (Fin c) := Finset.univ.filter fun i : Fin c ↦ M < w i
  have hpart : S_low.card + S_high.card = c := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c)))
      (p := fun i : Fin c ↦ w i ≤ M)
    simpa [S_low, S_high, not_le] using this
  have hlow_le : S_low.card ≤ m := by
    have hmap : ∀ i ∈ S_low, ∃ eG : G.edgeSet,
        f ((unionThreePathsEdgeEquiv G c).symm (.inl eG)) = w i := by
      intro i hi
      have hwi_le : w i ≤ H.edgeSet.ncard := hM ▸ (Finset.mem_filter.mp hi).2
      have hwi_pos : 1 ≤ w i := by
        dsimp [w]; rw [inducedWeight_unionThreePaths_inr_one]
        have := hf_bij.one_le (unionThreePathsRightEdge G c i 0); omega
      obtain ⟨e, he⟩ := hf_bij.exists_edge_eq hwi_pos hwi_le
      rcases e_eq : unionThreePathsEdgeEquiv G c e with eG | eP
      · refine ⟨eG, ?_⟩
        have he' : (unionThreePathsEdgeEquiv G c).symm (.inl eG) = e := by
          rw [← e_eq, Equiv.symm_apply_apply]
        rw [he', he]
      · exfalso
        obtain ⟨⟨j, k⟩, rfl⟩ := (disjointCopiesThreePathsEdgeEquiv c).surjective eP
        have he_eq : e = unionThreePathsRightEdge G c j k := by
          have := congrArg (unionThreePathsEdgeEquiv G c).symm e_eq
          rw [Equiv.symm_apply_apply] at this
          exact this
        fin_cases k
        · have hl := isLeaf_unionThreePaths_inr_zero G c j
          have hadj := adj_unionThreePaths_inr_zero_one G c j
          have hleaf_w : H.inducedWeight f (.inr ⟨j, 0⟩) = w i := by
            rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
            have hsub : (⟨s(Sum.inr ⟨j, 0⟩, Sum.inr ⟨j, 1⟩), H.mem_edgeSet.mpr hadj⟩ :
                H.edgeSet) = e :=
              Subtype.ext ((coe_unionThreePathsRightEdge_zero G c j).symm.trans
                (congrArg Subtype.val he_eq.symm))
            rw [hsub, he]
          exact not_isLeaf_unionThreePaths_inr_one G c i (hf_inj hleaf_w ▸ hl)
        · have hl := isLeaf_unionThreePaths_inr_two G c j
          have hadj := adj_unionThreePaths_inr_two_one G c j
          have hleaf_w : H.inducedWeight f (.inr ⟨j, 2⟩) = w i := by
            rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
            have hsub : (⟨s(Sum.inr ⟨j, 2⟩, Sum.inr ⟨j, 1⟩), H.mem_edgeSet.mpr hadj⟩ :
                H.edgeSet) = e :=
              Subtype.ext (Sym2.eq_swap.trans
                ((coe_unionThreePathsRightEdge_one G c j).symm.trans
                  (congrArg Subtype.val he_eq.symm)))
            rw [hsub, he]
          exact not_isLeaf_unionThreePaths_inr_one G c i (hf_inj hleaf_w ▸ hl)
    have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    choose g hg using hmap
    by_cases hlow_ne : S_low.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hlow_ne
      have hcard_le : S_low.card ≤ (Finset.univ : Finset G.edgeSet).card :=
        Finset.card_le_card_of_injOn (fun i ↦ if hi : i ∈ S_low then g i hi else g i₀ hi₀)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ by
            have hi₁' : i₁ ∈ S_low := Finset.mem_coe.mp hi₁
            have hi₂' : i₂ ∈ S_low := Finset.mem_coe.mp hi₂
            dsimp only at heq
            rw [dite_eq_left hi₁', dite_eq_left hi₂'] at heq
            exact hw_inj ((hg i₁ hi₁').symm.trans ((congrArg (fun x ↦
              f ((unionThreePathsEdgeEquiv G c).symm (.inl x))) heq).trans (hg i₂ hi₂'))))
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hlow_ne, Finset.card_empty]; exact Nat.zero_le _
  by_cases hs0 : S_high.card = 0
  · omega
  · let s := S_high.card
    have hs_pos : 1 ≤ s := by omega
    have hlb : s * M + s * (s + 1) / 2 ≤ ∑ i ∈ S_high, w i := by
      have hsum_eq : ∑ x ∈ S_high.image w, x = ∑ i ∈ S_high, w i :=
        Finset.sum_image fun _ _ _ _ h ↦ hw_inj h
      have hcard_eq : (S_high.image w).card = s := Finset.card_image_of_injective S_high hw_inj
      rw [← hsum_eq, ← hcard_eq]
      exact sum_finset_ge_of_gt M fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hi).2
    let L_high : Finset ℕ :=
      (S_high ×ˢ Finset.univ).image (fun p ↦ f (unionThreePathsRightEdge G c p.1 p.2))
    have hE_inj : Function.Injective (fun p : Fin c × Fin 2 ↦
        f (unionThreePathsRightEdge G c p.1 p.2)) :=
      hf_bij.injective.comp (unionThreePathsRightEdge_inj G c)
    have hL_card : L_high.card = 2 * s := by
      rw [Finset.card_image_of_injective _ hE_inj, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, Nat.mul_comm]
    have hL_sum : ∑ x ∈ L_high, x = ∑ i ∈ S_high, w i := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hE_inj h), Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_two]; exact (inducedWeight_unionThreePaths_inr_one G c f i).symm
    have h2s_le_M : 2 * s ≤ M := by omega
    have hL_sub : L_high ⊆ Finset.Icc 1 M := fun x hx ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr ⟨hf_bij.one_le _, hM ▸ hf_bij.le_ncard_edgeSet _⟩
    let R_rem := Finset.Icc 1 M \ L_high
    have hR_card : R_rem.card = M - 2 * s := by
      rw [Finset.card_sdiff_of_subset hL_sub, Nat.card_Icc, Nat.add_sub_cancel, hL_card]
    have hR_lb : R_rem.card * 0 + R_rem.card * (R_rem.card + 1) / 2 ≤ ∑ x ∈ R_rem, x :=
      sum_finset_ge_of_gt 0 fun x hx ↦ (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1
    have htot_sum : ∑ x ∈ L_high, x + ∑ x ∈ R_rem, x = M * (M + 1) / 2 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hL_sub]
      exact sum_Icc_one_eq M
    have hub_comb : 2 * s * M + s * (s + 1) + (M - 2 * s) * (M - 2 * s + 1) ≤ M * (M + 1) := by
      obtain ⟨q1, hq1⟩ := (Nat.even_mul_succ_self s).two_dvd
      obtain ⟨q2, hq2⟩ := (Nat.even_mul_succ_self (M - 2 * s)).two_dvd
      obtain ⟨q3, hq3⟩ := (Nat.even_mul_succ_self M).two_dvd
      have h1 : s * (s + 1) / 2 = q1 := by rw [hq1]; omega
      have h2 : (M - 2 * s) * (M - 2 * s + 1) / 2 = q2 := by rw [hq2]; omega
      have h3 : M * (M + 1) / 2 = q3 := by rw [hq3]; omega
      rw [hL_sum] at htot_sum; rw [hR_card, Nat.mul_zero, zero_add, h2] at hR_lb
      rw [h1] at hlb; rw [h3] at htot_sum; nlinarith
    have hsub_z : ((M - 2 * s : ℕ) : ℤ) = (M : ℤ) - 2 * (s : ℤ) := Int.ofNat_sub h2s_le_M
    have hub_int : 2 * (s : ℤ) * (M : ℤ) + (s : ℤ) * ((s : ℤ) + 1) +
        ((M : ℤ) - 2 * (s : ℤ)) * ((M : ℤ) - 2 * (s : ℤ) + 1) ≤ (M : ℤ) * ((M : ℤ) + 1) := by
      have hz : ((2 * s * M + s * (s + 1) + (M - 2 * s) * (M - 2 * s + 1) : ℕ) : ℤ) ≤
          ((M * (M + 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hub_comb
      push_cast at hz; rwa [hsub_z] at hz
    have h5s : 5 * (s : ℤ) - 1 ≤ 2 * (M : ℤ) := by nlinarith
    have hM_eq : (M : ℤ) = (m : ℤ) + 2 * (c : ℤ) := by push_cast [M]; ring
    omega

/-- The parameter $\tau(G) \in \mathbb{Z} \cup \{-\infty\}$ of Chaves et al.: the maximum integer
`c` such that `unionThreePaths G c'` is antimagic for every `0 ≤ c' ≤ c`, or `⊥` if `G` itself is
not antimagic. -/
noncomputable def tau {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] : WithBot ℤ := by
  classical
  exact if G.IsAntimagic then
    ((sSup {c : ℕ | ∀ c' ≤ c, (unionThreePaths G c').IsAntimagic} : ℕ) : WithBot ℤ)
  else ⊥

/-- Definitional unfolding of `tau`. -/
theorem tau_def {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] :
    tau G = by
      classical
      exact if G.IsAntimagic then
        ((sSup {c : ℕ | ∀ c' ≤ c, (unionThreePaths G c').IsAntimagic} : ℕ) : WithBot ℤ)
      else ⊥ := by rfl

private lemma bddAbove_prefix_antimagic {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] :
    BddAbove {c : ℕ | ∀ c' ≤ c, (unionThreePaths G c').IsAntimagic} :=
  (bddAbove_antimagic_unionThreePaths G).mono fun _ hc ↦ hc _ le_rfl

private lemma zero_mem_prefix_antimagic_iff {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] :
    (0 : ℕ) ∈ {c : ℕ | ∀ c' ≤ c, (unionThreePaths G c').IsAntimagic} ↔ G.IsAntimagic := by
  simp only [Set.mem_ofPred_eq, Nat.le_zero, forall_eq]
  exact (unionThreePathsZeroIso G).isAntimagic_iff

/-- `tau G = ⊥` if and only if `G` is not antimagic. -/
@[simp, grind =]
theorem tau_eq_bot_iff {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet] :
    tau G = ⊥ ↔ ¬ G.IsAntimagic := by
  classical
  rw [tau_def]
  split_ifs with hG
  · exact ⟨fun h ↦ absurd h WithBot.coe_ne_bot, fun h ↦ absurd hG h⟩
  · exact ⟨fun _ ↦ hG, fun _ ↦ rfl⟩

/-- For any `c : ℕ`, `(c : WithBot ℤ) ≤ tau G` holds iff `unionThreePaths G c'` is antimagic for
all `c' ≤ c`. -/
theorem le_tau_iff {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet] {c : ℕ} :
    ((c : ℤ) : WithBot ℤ) ≤ tau G ↔ ∀ c' ≤ c, (unionThreePaths G c').IsAntimagic := by
  classical
  rw [tau_def]
  let S : Set ℕ := {k : ℕ | ∀ c' ≤ k, (unionThreePaths G c').IsAntimagic}
  have hbdd : BddAbove S := bddAbove_prefix_antimagic G
  split_ifs with hG
  · change ((c : ℤ) : WithBot ℤ) ≤ (((sSup S : ℕ) : ℤ) : WithBot ℤ) ↔ _
    rw [WithBot.coe_le_coe, Int.ofNat_le]
    have hsSup_mem : sSup S ∈ S := Nat.sSup_mem ⟨0, (zero_mem_prefix_antimagic_iff G).mpr hG⟩ hbdd
    exact ⟨fun hle c' hc' ↦ hsSup_mem c' (hc'.trans hle), fun hc ↦ le_csSup hbdd hc⟩
  · simp only [le_bot_iff, WithBot.coe_ne_bot, false_iff]
    exact fun hall ↦ hG ((unionThreePathsZeroIso G).isAntimagic_iff.mp (hall 0 (Nat.zero_le c)))

/-- For any `k : ℕ`, `tau G = (k : WithBot ℤ)` holds iff `unionThreePaths G c` is antimagic for
every `c ≤ k` and `unionThreePaths G (k + 1)` is not antimagic. -/
theorem tau_eq_coe_iff {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet] {k : ℕ} :
    tau G = ((k : ℤ) : WithBot ℤ) ↔
      (∀ c ≤ k, (unionThreePaths G c).IsAntimagic) ∧ ¬ (unionThreePaths G (k + 1)).IsAntimagic := by
  refine ⟨fun hk ↦ ?_, fun ⟨hall, hnot⟩ ↦ ?_⟩
  · have hle : ((k : ℤ) : WithBot ℤ) ≤ tau G := by rw [hk]
    have hall := le_tau_iff.mp hle
    refine ⟨hall, fun hk1 ↦ ?_⟩
    have hle1 : (((k + 1 : ℕ) : ℤ) : WithBot ℤ) ≤ tau G :=
      le_tau_iff.mpr fun c' hc' ↦ (Nat.of_le_succ hc').elim (hall c') (fun h ↦ h ▸ hk1)
    rw [hk, WithBot.coe_le_coe, Int.ofNat_le] at hle1; omega
  · have hG : G.IsAntimagic :=
      (unionThreePathsZeroIso G).isAntimagic_iff.mp (hall 0 (Nat.zero_le k))
    classical
    rw [tau_def, ite_eq_left hG]
    let S : Set ℕ := {m : ℕ | ∀ c' ≤ m, (unionThreePaths G c').IsAntimagic}
    have hbdd : BddAbove S := bddAbove_prefix_antimagic G
    have hsSup_mem : sSup S ∈ S := Nat.sSup_mem ⟨k, hall⟩ hbdd
    have heq : sSup S = k := le_antisymm
      (by by_contra hgt; exact hnot (hsSup_mem (k + 1) (by omega))) (le_csSup hbdd hall)
    exact congrArg (fun n : ℕ ↦ ((n : ℤ) : WithBot ℤ)) heq

/-- Graph isomorphisms preserve `tau`. -/
theorem tau_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite G.edgeSet] [Finite H.edgeSet] (φ : G ≃g H) : tau G = tau H := by
  by_cases hG : G.IsAntimagic
  · have hbot : tau G ≠ ⊥ := mt tau_eq_bot_iff.mp (not_not.mpr hG)
    cases htau : tau G with
    | bot => exact absurd htau hbot
    | coe z =>
      have h0 : (((0 : ℕ) : ℤ) : WithBot ℤ) ≤ tau G := le_tau_iff.mpr fun c' hc' ↦ by
        obtain rfl : c' = 0 := by omega
        exact (unionThreePathsZeroIso G).isAntimagic_iff.mpr hG
      rw [htau, WithBot.coe_le_coe] at h0
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      obtain ⟨hall, hnot⟩ := tau_eq_coe_iff.mp htau
      exact (tau_eq_coe_iff.mpr
        ⟨fun c hc ↦ (unionThreePathsCongr φ c).isAntimagic_iff.mp (hall c hc),
          fun hk1 ↦ hnot ((unionThreePathsCongr φ (k + 1)).isAntimagic_iff.mpr hk1)⟩).symm
  · rw [tau_eq_bot_iff.mpr hG, tau_eq_bot_iff.mpr fun hh ↦ hG (φ.isAntimagic_iff.mpr hh)]

/-! ### 3. Double-Star Bounds and $P_3$-Monotonicity Conjecture -/

/-- The quadratic upper-bound quantity $\tau_0(m) = \lfloor (1 + \sqrt{2})(m - 3/2) \rfloor - 1$
for a double star on `m = a + b + 1` edges. -/
noncomputable def tauZero (m : ℕ) : ℤ :=
  ⌊(1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2)⌋ - 1

/-- Definitional unfolding of `tauZero`. -/
theorem tauZero_def (m : ℕ) : tauZero m = ⌊(1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2)⌋ - 1 := by rfl

/-- The linear upper-bound quantity $\tau_i(m) = 2m + i$ for a double star on `m` edges. -/
def tauLinear (m i : ℕ) : ℤ := 2 * (m : ℤ) + (i : ℤ)

/-- Definitional unfolding of `tauLinear`. -/
theorem tauLinear_def (m i : ℕ) : tauLinear m i = 2 * (m : ℤ) + (i : ℤ) := by rfl

/-- The exact formula for $\tau(S_{a,b})$ (with $1 \le a \le b$ and $m = a + b + 1$). -/
noncomputable def doubleStarTauFormula (a b : ℕ) : ℤ :=
  let m := a + b + 1
  if a ≤ 2 then min (tauZero m) (tauLinear m 1)
  else if a ≤ 6 then min (tauZero m) (tauLinear m (a - 1))
  else if a = 7 ∧ b ≤ 21 then min (tauZero m) (tauLinear m 5)
  else min (tauZero m) (tauLinear m 6)

/-- Definitional unfolding of `doubleStarTauFormula`. -/
theorem doubleStarTauFormula_def (a b : ℕ) :
    doubleStarTauFormula a b =
      let m := a + b + 1
      if a ≤ 2 then min (tauZero m) (tauLinear m 1)
      else if a ≤ 6 then min (tauZero m) (tauLinear m (a - 1))
      else if a = 7 ∧ b ≤ 21 then min (tauZero m) (tauLinear m 5)
      else min (tauZero m) (tauLinear m 6) := by rfl

/-- Evaluation of `doubleStarTauFormula a b` in the first branch `a ≤ 2`. -/
theorem doubleStarTauFormula_of_le_two {a b : ℕ} (ha : a ≤ 2) :
    doubleStarTauFormula a b = min (tauZero (a + b + 1)) (tauLinear (a + b + 1) 1) := by
  simp [doubleStarTauFormula, ha]

/-- Evaluation of `doubleStarTauFormula a b` in the second branch `2 ≤ a ≤ 6` (agreeing with the
first branch at `a = 2`, since `2 - 1 = 1`). -/
theorem doubleStarTauFormula_of_two_le_le_six {a b : ℕ} (ha2 : 2 ≤ a) (ha6 : a ≤ 6) :
    doubleStarTauFormula a b = min (tauZero (a + b + 1)) (tauLinear (a + b + 1) (a - 1)) := by
  rw [doubleStarTauFormula_def]; dsimp only
  split_ifs with h2
  · obtain rfl : a = 2 := by omega
    rfl
  · rfl

/-- Evaluation of `doubleStarTauFormula 7 b` when `b ≤ 21`. -/
@[simp]
theorem doubleStarTauFormula_of_eq_seven_le {b : ℕ} (hb : b ≤ 21) :
    doubleStarTauFormula 7 b = min (tauZero (7 + b + 1)) (tauLinear (7 + b + 1) 5) := by
  simp [doubleStarTauFormula, hb]

/-- Evaluation of `doubleStarTauFormula 7 b` when `22 ≤ b`. -/
theorem doubleStarTauFormula_of_eq_seven_ge {b : ℕ} (hb : 22 ≤ b) :
    doubleStarTauFormula 7 b = min (tauZero (7 + b + 1)) (tauLinear (7 + b + 1) 6) := by
  have hnot : ¬ b ≤ 21 := by omega
  simp [doubleStarTauFormula, hnot]

/-- Evaluation of `doubleStarTauFormula a b` when `8 ≤ a`. -/
theorem doubleStarTauFormula_of_eight_le {a b : ℕ} (ha : 8 ≤ a) :
    doubleStarTauFormula a b = min (tauZero (a + b + 1)) (tauLinear (a + b + 1) 6) := by
  have h2 : ¬ a ≤ 2 := by omega
  have h6 : ¬ a ≤ 6 := by omega
  have h7 : a ≠ 7 := by omega
  simp [doubleStarTauFormula, h2, h6, h7]

/-- A finite-edge graph `G` satisfies the **$P_3$-antimagic monotonicity property** if for every
`c : ℕ`, `unionThreePaths G c` is antimagic if and only if `(c : WithBot ℤ) ≤ tau G`. -/
def IsThreePathAntimagicMonotone {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] : Prop :=
  ∀ c : ℕ, (unionThreePaths G c).IsAntimagic ↔ ((c : ℤ) : WithBot ℤ) ≤ tau G

/-- Definitional unfolding of `IsThreePathAntimagicMonotone`. -/
theorem isThreePathAntimagicMonotone_def {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] :
    IsThreePathAntimagicMonotone G =
      (∀ c : ℕ, (unionThreePaths G c).IsAntimagic ↔ ((c : ℤ) : WithBot ℤ) ≤ tau G) := by rfl

/-- Characterization of `IsThreePathAntimagicMonotone`. -/
@[simp, grind =]
theorem isThreePathAntimagicMonotone_iff {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet] :
    IsThreePathAntimagicMonotone G ↔
      ∀ c : ℕ, (unionThreePaths G c).IsAntimagic ↔ ((c : ℤ) : WithBot ℤ) ≤ tau G := by rfl

/-- **Chaves–Le–Lin–Liu–Shurman (2023) $P_3$-union antimagic conjecture**: every finite graph `G`
satisfies `IsThreePathAntimagicMonotone G`. -/
def ChavezThreePathConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), IsThreePathAntimagicMonotone G

/-- Definitional unfolding of `ChavezThreePathConjecture`. -/
theorem chavezThreePathConjecture_def :
    ChavezThreePathConjecture =
      (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), IsThreePathAntimagicMonotone G) := by rfl

/-- Characterization of `ChavezThreePathConjecture`. -/
@[simp, grind =]
theorem chavezThreePathConjecture_iff :
    ChavezThreePathConjecture ↔
      ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), IsThreePathAntimagicMonotone G := by rfl

end Papers.arxiv_2503_15296

end
