module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baskov, "Isomorphic Loday functors of
   non-homeomorphic spaces", arXiv:2512.17618 (v1), https://arxiv.org/abs/2512.17618. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17618.Foldability
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso

import Mathlib.Data.Fintype.Card

/-!
# Projections, Twists, and Isomorphic Loday Functors

This module formalizes Baskov's notion of spaces connected by projections and twists together with
the ensembles $Z_n, \bar{Z}_n, T_n, \bar{T}_n$ and the proof that connected spaces have
isomorphic Loday functors (Baskov, *Isomorphic Loday functors of non-homeomorphic spaces*,
Section 2, `lem:ZIdentity` through `thm:main`).

## Main definitions

- `Papers.«arxiv-2512.17618».movingSet`: the moving set $\{x \mid f(x) \ne x\}$ of a self-map.
- `Papers.«arxiv-2512.17618».ProjectionsAndTwists`: a system of projections $p_n, q_n$ and twists
  $h_n, \bar{h}_n$ connecting two topological spaces `X` and `Y`.
- `Papers.«arxiv-2512.17618».projOneSubP`, `Papers.«arxiv-2512.17618».projZ`,
  `Papers.«arxiv-2512.17618».projZbar`: the idempotent ensembles $1 - p_n$, $Z_n$, and
  $\bar{Z}_n$.
- `Papers.«arxiv-2512.17618».projT`, `Papers.«arxiv-2512.17618».projTbar`: the intertwining
  ensembles $T_n$ and $\bar{T}_n$.
- `Papers.«arxiv-2512.17618».lodayFunctorPhi`, `Papers.«arxiv-2512.17618».lodayFunctorPsi`,
  `Papers.«arxiv-2512.17618».lodayFunctorIso`: the natural isomorphism
  $\mathcal{L}_{C(X)} \cong \mathcal{L}_{C(Y)}$.

## Main statements

- `Papers.«arxiv-2512.17618».projZ_identity`, `Papers.«arxiv-2512.17618».projZbar_identity`:
  the telescope identity `lem:ZIdentity`.
- `Papers.«arxiv-2512.17618».projT_comp_projTbar`,
  `Papers.«arxiv-2512.17618».projTbar_comp_projT`: `lem:TCalculation`.
- `Papers.«arxiv-2512.17618».isCoherent_projZ_succ`,
  `Papers.«arxiv-2512.17618».isCoherent_projZbar_succ`: `lem:ZAreFoldable`.
- `Papers.«arxiv-2512.17618».inducedMap_projTbar_comp_projT`,
  `Papers.«arxiv-2512.17618».inducedMap_projT_comp_projTbar`: `cor:TInduceIdentity`.
- `Papers.«arxiv-2512.17618».inducedMap_projT_succ`,
  `Papers.«arxiv-2512.17618».inducedMap_projTbar_succ`: `lem:TAreCompatible`.
- `Papers.«arxiv-2512.17618».inducedMap_projT_comp_nonUnitalLodayMap`,
  `Papers.«arxiv-2512.17618».inducedMap_projTbar_comp_nonUnitalLodayMap`: `lem:TCommute`.
- `Papers.«arxiv-2512.17618».lodayFunctorIso`,
  `Papers.«arxiv-2512.17618».nonempty_iso_lodayFunctor_of_projectionsAndTwists`: `thm:main`.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17618

open CategoryTheory
open scoped TensorProduct

section ProjectionsAndTwistsDef

/-- The moving set $\mathrm{Mov}(f) = \{x \in X \mid f(x) \ne x\}$ of a self-map `f : X → X`. -/
def movingSet {X : Type*} (f : X → X) : Set X := {x | f x ≠ x}

/-- Definitional characterization of `movingSet`. -/
lemma movingSet_def {X : Type*} (f : X → X) : movingSet f = {x | f x ≠ x} := by rfl

/-- Membership in `movingSet f` means `f x ≠ x`. -/
@[simp]
lemma mem_movingSet_iff {X : Type*} (f : X → X) (x : X) :
    x ∈ movingSet f ↔ f x ≠ x := by rfl

/-- A system of projections and twists connecting two topological spaces `X` and `Y`. -/
@[ext]
structure ProjectionsAndTwists (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Type _ where
  /-- Projections $p_n : X \to X$ indexed by $n \in \mathbb{N}_+$. -/
  p : ℕ+ → C(X, X)
  /-- Projections $q_n : Y \to Y$ indexed by $n \in \mathbb{N}_+$. -/
  q : ℕ+ → C(Y, Y)
  /-- Twists $h_n : X \to Y$ indexed by $n \in \mathbb{N}_+$. -/
  h : ℕ+ → C(X, Y)
  /-- Twists $\bar{h}_n : Y \to X$ indexed by $n \in \mathbb{N}_+$. -/
  hbar : ℕ+ → C(Y, X)
  /-- Each $p_n$ is idempotent: $p_n \circ p_n = p_n$. -/
  p_idem : ∀ n, (p n).comp (p n) = p n
  /-- The projections $p_i$ pairwise commute. -/
  p_comm : ∀ i j, (p i).comp (p j) = (p j).comp (p i)
  /-- Each $q_n$ is idempotent: $q_n \circ q_n = q_n$. -/
  q_idem : ∀ n, (q n).comp (q n) = q n
  /-- The projections $q_i$ pairwise commute. -/
  q_comm : ∀ i j, (q i).comp (q j) = (q j).comp (q i)
  /-- Moving sets $\mathrm{Mov}(p_i)$ are pairwise disjoint. -/
  p_mov_disjoint : Pairwise fun i j ↦ Disjoint (movingSet (p i)) (movingSet (p j))
  /-- Moving sets $\mathrm{Mov}(q_i)$ are pairwise disjoint. -/
  q_mov_disjoint : Pairwise fun i j ↦ Disjoint (movingSet (q i)) (movingSet (q j))
  /-- Intertwining relation $q_j \circ h_i = h_i \circ p_j$. -/
  q_comp_h : ∀ i j, (q j).comp (h i) = (h i).comp (p j)
  /-- Intertwining relation $p_j \circ \bar{h}_i = \bar{h}_i \circ q_j$. -/
  p_comp_hbar : ∀ i j, (p j).comp (hbar i) = (hbar i).comp (q j)
  /-- Factorization relation $\bar{h}_j \circ h_i = p_j \circ p_i$. -/
  hbar_comp_h : ∀ i j, (hbar j).comp (h i) = (p j).comp (p i)
  /-- Factorization relation $h_i \circ \bar{h}_j = q_i \circ q_j$. -/
  h_comp_hbar : ∀ i j, (h i).comp (hbar j) = (q i).comp (q j)

/-- Swap the roles of `X` and `Y` in a system of projections and twists. -/
def ProjectionsAndTwists.symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : ProjectionsAndTwists Y X where
  p := pt.q
  q := pt.p
  h := pt.hbar
  hbar := pt.h
  p_idem := pt.q_idem
  p_comm := pt.q_comm
  q_idem := pt.p_idem
  q_comm := pt.p_comm
  p_mov_disjoint := pt.q_mov_disjoint
  q_mov_disjoint := pt.p_mov_disjoint
  q_comp_h := pt.p_comp_hbar
  p_comp_hbar := pt.q_comp_h
  hbar_comp_h i j := pt.h_comp_hbar j i
  h_comp_hbar i j := pt.hbar_comp_h j i

/-- The `p` family of `pt.symm` is `pt.q`. -/
@[simp]
lemma ProjectionsAndTwists.symm_p {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : pt.symm.p = pt.q := by rfl

/-- The `q` family of `pt.symm` is `pt.p`. -/
@[simp]
lemma ProjectionsAndTwists.symm_q {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : pt.symm.q = pt.p := by rfl

/-- The `h` family of `pt.symm` is `pt.hbar`. -/
@[simp]
lemma ProjectionsAndTwists.symm_h {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : pt.symm.h = pt.hbar := by rfl

/-- The `hbar` family of `pt.symm` is `pt.h`. -/
@[simp]
lemma ProjectionsAndTwists.symm_hbar {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : pt.symm.hbar = pt.h := by rfl

/-- Applying `ProjectionsAndTwists.symm` twice returns the original system. -/
@[simp]
lemma ProjectionsAndTwists.symm_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : pt.symm.symm = pt := by rfl

/-- Pointwise idempotence of `pt.p n`. -/
@[simp]
lemma ProjectionsAndTwists.p_idem_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ+) (x : X) :
    pt.p n (pt.p n x) = pt.p n x :=
  ContinuousMap.congr_fun (pt.p_idem n) x

/-- Pointwise commutativity of `pt.p i` and `pt.p j`. -/
lemma ProjectionsAndTwists.p_comm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (i j : ℕ+) (x : X) :
    pt.p i (pt.p j x) = pt.p j (pt.p i x) :=
  ContinuousMap.congr_fun (pt.p_comm i j) x

/-- Pointwise idempotence of `pt.q n`. -/
@[simp]
lemma ProjectionsAndTwists.q_idem_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ+) (y : Y) :
    pt.q n (pt.q n y) = pt.q n y :=
  ContinuousMap.congr_fun (pt.q_idem n) y

/-- Pointwise commutativity of `pt.q i` and `pt.q j`. -/
lemma ProjectionsAndTwists.q_comm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (i j : ℕ+) (y : Y) :
    pt.q i (pt.q j y) = pt.q j (pt.q i y) :=
  ContinuousMap.congr_fun (pt.q_comm i j) y

/-- Pointwise intertwining relation `pt.q j (pt.h i x) = pt.h i (pt.p j x)`. -/
lemma ProjectionsAndTwists.q_comp_h_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (i j : ℕ+) (x : X) :
    pt.q j (pt.h i x) = pt.h i (pt.p j x) :=
  ContinuousMap.congr_fun (pt.q_comp_h i j) x

/-- Pointwise intertwining relation `pt.p j (pt.hbar i y) = pt.hbar i (pt.q j y)`. -/
lemma ProjectionsAndTwists.p_comp_hbar_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) (i j : ℕ+) (y : Y) :
    pt.p j (pt.hbar i y) = pt.hbar i (pt.q j y) :=
  ContinuousMap.congr_fun (pt.p_comp_hbar i j) y

/-- Pointwise factorization relation `pt.hbar j (pt.h i x) = pt.p j (pt.p i x)`. -/
lemma ProjectionsAndTwists.hbar_comp_h_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) (i j : ℕ+) (x : X) :
    pt.hbar j (pt.h i x) = pt.p j (pt.p i x) :=
  ContinuousMap.congr_fun (pt.hbar_comp_h i j) x

/-- Pointwise factorization relation `pt.h i (pt.hbar j y) = pt.q i (pt.q j y)`. -/
lemma ProjectionsAndTwists.h_comp_hbar_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) (i j : ℕ+) (y : Y) :
    pt.h i (pt.hbar j y) = pt.q i (pt.q j y) :=
  ContinuousMap.congr_fun (pt.h_comp_hbar i j) y

/-- Trivial system of projections and twists connecting any topological space `X` to itself via
identity maps. -/
def ProjectionsAndTwists.refl (X : Type*) [TopologicalSpace X] : ProjectionsAndTwists X X where
  p _ := ContinuousMap.id X
  q _ := ContinuousMap.id X
  h _ := ContinuousMap.id X
  hbar _ := ContinuousMap.id X
  p_idem _ := ContinuousMap.id_comp _
  p_comm _ _ := rfl
  q_idem _ := ContinuousMap.id_comp _
  q_comm _ _ := rfl
  p_mov_disjoint _ _ _ := Set.disjoint_left.2 fun _ hx ↦ by simp [movingSet_def] at hx
  q_mov_disjoint _ _ _ := Set.disjoint_left.2 fun _ hx ↦ by simp [movingSet_def] at hx
  q_comp_h _ _ := rfl
  p_comp_hbar _ _ := rfl
  hbar_comp_h _ _ := rfl
  h_comp_hbar _ _ := rfl

/-- The `p` family of `ProjectionsAndTwists.refl X` is `ContinuousMap.id X`. -/
@[simp]
lemma ProjectionsAndTwists.refl_p (X : Type*) [TopologicalSpace X] (n : ℕ+) :
    (ProjectionsAndTwists.refl X).p n = ContinuousMap.id X := by rfl

/-- The `q` family of `ProjectionsAndTwists.refl X` is `ContinuousMap.id X`. -/
@[simp]
lemma ProjectionsAndTwists.refl_q (X : Type*) [TopologicalSpace X] (n : ℕ+) :
    (ProjectionsAndTwists.refl X).q n = ContinuousMap.id X := by rfl

/-- The `h` family of `ProjectionsAndTwists.refl X` is `ContinuousMap.id X`. -/
@[simp]
lemma ProjectionsAndTwists.refl_h (X : Type*) [TopologicalSpace X] (n : ℕ+) :
    (ProjectionsAndTwists.refl X).h n = ContinuousMap.id X := by rfl

/-- The `hbar` family of `ProjectionsAndTwists.refl X` is `ContinuousMap.id X`. -/
@[simp]
lemma ProjectionsAndTwists.refl_hbar (X : Type*) [TopologicalSpace X] (n : ℕ+) :
    (ProjectionsAndTwists.refl X).hbar n = ContinuousMap.id X := by rfl

/-- Every topological space `X` admits a system of projections and twists to itself. -/
theorem nonempty_projectionsAndTwists_self (X : Type*) [TopologicalSpace X] :
    Nonempty (ProjectionsAndTwists X X) :=
  ⟨ProjectionsAndTwists.refl X⟩

end ProjectionsAndTwistsDef

section EnsemblesZAndT

/-- Convert a natural number `i : ℕ` into the positive index `Nat.succPNat i : ℕ+`. -/
def posIndex (i : ℕ) : ℕ+ := Nat.succPNat i

/-- Definitional characterization of `posIndex`. -/
lemma posIndex_def (i : ℕ) : posIndex i = Nat.succPNat i := by rfl

/-- The underlying natural number of `posIndex i` is `i + 1`. -/
@[simp]
lemma posIndex_val (i : ℕ) : (posIndex i : ℕ) = i + 1 := by rfl

/-- The ensemble $1 - p_n = \mathrm{id}_X - p_n \in \langle X^X \rangle$. -/
noncomputable def projOneSubP {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ+) : Ensemble X X :=
  Ensemble.id X - Ensemble.ofMap (pt.p n)

/-- Definitional characterization of `projOneSubP`. -/
lemma projOneSubP_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ+) :
    projOneSubP pt n = Ensemble.id X - Ensemble.ofMap (pt.p n) := by rfl

/-- The ensemble $Z_n = \prod_{i=1}^n (1 - p_i) \in \langle X^X \rangle$, with $Z_0 = 1$. -/
noncomputable def projZ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : ℕ → Ensemble X X
  | 0 => Ensemble.id X
  | n + 1 => (projZ pt n).comp (projOneSubP pt (Nat.succPNat n))

/-- At `n = 0`, `projZ pt 0` is `Ensemble.id X`. -/
@[simp]
lemma projZ_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : projZ pt 0 = Ensemble.id X := by rfl

/-- Recursive step for `projZ`. -/
@[simp]
lemma projZ_succ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    projZ pt (n + 1) = (projZ pt n).comp (projOneSubP pt (Nat.succPNat n)) := by rfl

/-- The ensemble $\bar{Z}_n = \prod_{i=1}^n (1 - q_i) \in \langle Y^Y \rangle$, realized as
`projZ pt.symm n`. -/
noncomputable def projZbar {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) : Ensemble Y Y :=
  projZ pt.symm n

/-- Definitional characterization of `projZbar` via `pt.symm`. -/
lemma projZbar_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    projZbar pt n = projZ pt.symm n := by rfl

/-- At `n = 0`, `projZbar pt 0` is `Ensemble.id Y`. -/
@[simp]
lemma projZbar_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : projZbar pt 0 = Ensemble.id Y := by rfl

/-- Recursive step for `projZbar`. -/
@[simp]
lemma projZbar_succ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    projZbar pt (n + 1) =
      (projZbar pt n).comp (projOneSubP pt.symm (Nat.succPNat n)) := by rfl

/-- Each ensemble $1 - p_n$ is idempotent. -/
@[simp]
lemma projOneSubP_idem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ+) :
    (projOneSubP pt n).comp (projOneSubP pt n) = projOneSubP pt n := by
  rw [projOneSubP_def]
  simp only [Ensemble.sub_comp, Ensemble.comp_sub, Ensemble.id_comp, Ensemble.comp_id,
    Ensemble.comp_ofMap, pt.p_idem]
  abel

/-- The ensembles $1 - p_i$ and $1 - p_j$ pairwise commute under composition. -/
lemma projOneSubP_comm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (i j : ℕ+) :
    (projOneSubP pt i).comp (projOneSubP pt j) =
      (projOneSubP pt j).comp (projOneSubP pt i) := by
  rw [projOneSubP_def, projOneSubP_def]
  simp only [Ensemble.sub_comp, Ensemble.comp_sub, Ensemble.id_comp, Ensemble.comp_id,
    Ensemble.comp_ofMap]
  rw [pt.p_comm i j]
  abel

/-- `projOneSubP pt i` commutes with `Ensemble.ofMap (pt.p j)`. -/
lemma projOneSubP_comp_ofMap_p_comm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (i j : ℕ+) :
    (projOneSubP pt i).comp (Ensemble.ofMap (pt.p j)) =
      (Ensemble.ofMap (pt.p j)).comp (projOneSubP pt i) := by
  rw [projOneSubP_def]
  simp only [Ensemble.sub_comp, Ensemble.comp_sub, Ensemble.id_comp, Ensemble.comp_id,
    Ensemble.comp_ofMap]
  rw [pt.p_comm i j]

/-- `(1 - p_n) p_n = 0`. -/
@[simp]
lemma projOneSubP_comp_ofMap_p_self {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ+) :
    (projOneSubP pt n).comp (Ensemble.ofMap (pt.p n)) = 0 := by
  rw [projOneSubP_def]
  simp [pt.p_idem]

/-- `p_n (1 - p_n) = 0`. -/
@[simp]
lemma ofMap_p_comp_projOneSubP_self {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ+) :
    (Ensemble.ofMap (pt.p n)).comp (projOneSubP pt n) = 0 := by
  rw [← projOneSubP_comp_ofMap_p_comm, projOneSubP_comp_ofMap_p_self]

/-- `projZ pt n` commutes with `projOneSubP pt j`. -/
lemma projZ_comp_projOneSubP_comm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) (j : ℕ+) :
    (projZ pt n).comp (projOneSubP pt j) = (projOneSubP pt j).comp (projZ pt n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [projZ_succ, Ensemble.comp_assoc, projOneSubP_comm, ← Ensemble.comp_assoc, ih,
        Ensemble.comp_assoc]

/-- `projZ pt n` commutes with `Ensemble.ofMap (pt.p j)`. -/
lemma projZ_comp_ofMap_p_comm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) (j : ℕ+) :
    (projZ pt n).comp (Ensemble.ofMap (pt.p j)) =
      (Ensemble.ofMap (pt.p j)).comp (projZ pt n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [projZ_succ, Ensemble.comp_assoc, projOneSubP_comp_ofMap_p_comm,
        ← Ensemble.comp_assoc, ih, Ensemble.comp_assoc]

/-- The ensembles `projZ pt m` and `projZ pt n` pairwise commute under composition. -/
lemma projZ_comp_comm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (m n : ℕ) :
    (projZ pt m).comp (projZ pt n) = (projZ pt n).comp (projZ pt m) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [projZ_succ, ← Ensemble.comp_assoc, ih, Ensemble.comp_assoc,
        projZ_comp_projOneSubP_comm, ← Ensemble.comp_assoc]

/-- Each ensemble $Z_n$ is idempotent. -/
@[simp]
lemma projZ_idem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    (projZ pt n).comp (projZ pt n) = projZ pt n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [projZ_succ, Ensemble.comp_assoc, ← Ensemble.comp_assoc (projOneSubP pt _),
        ← projZ_comp_projOneSubP_comm, Ensemble.comp_assoc, projOneSubP_idem,
        ← Ensemble.comp_assoc, ih]

/-- Each ensemble $\bar{Z}_n$ is idempotent. -/
@[simp]
lemma projZbar_idem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    (projZbar pt n).comp (projZbar pt n) = projZbar pt n :=
  projZ_idem pt.symm n

/-- For `(i : ℕ) ≤ n`, $Z_n p_i = 0$. -/
lemma projZ_comp_ofMap_p_eq_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) {n : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ n) :
    (projZ pt n).comp (Ensemble.ofMap (pt.p i)) = 0 := by
  induction n with
  | zero => exact absurd hi (Nat.not_le_of_gt i.pos)
  | succ n ih =>
      rcases eq_or_lt_of_le hi with h_eq | h_lt
      · have hi_eq : i = Nat.succPNat n := Subtype.ext h_eq
        subst hi_eq
        rw [projZ_succ, Ensemble.comp_assoc, projOneSubP_comp_ofMap_p_self, Ensemble.comp_zero]
      · rw [projZ_succ, Ensemble.comp_assoc, projOneSubP_comp_ofMap_p_comm,
          ← Ensemble.comp_assoc, ih (Nat.lt_succ_iff.1 h_lt), Ensemble.zero_comp]

/-- `projZbar pt n` commutes with `Ensemble.ofMap (pt.q j)`. -/
lemma projZbar_comp_ofMap_q_comm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) (j : ℕ+) :
    (projZbar pt n).comp (Ensemble.ofMap (pt.q j)) =
      (Ensemble.ofMap (pt.q j)).comp (projZbar pt n) :=
  projZ_comp_ofMap_p_comm pt.symm n j

/-- The ensembles `projZbar pt m` and `projZbar pt n` pairwise commute under composition. -/
lemma projZbar_comp_comm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (m n : ℕ) :
    (projZbar pt m).comp (projZbar pt n) = (projZbar pt n).comp (projZbar pt m) :=
  projZ_comp_comm pt.symm m n

/-- For `(i : ℕ) ≤ n`, $\bar{Z}_n q_i = 0$. -/
lemma projZbar_comp_ofMap_q_eq_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) {n : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ n) :
    (projZbar pt n).comp (Ensemble.ofMap (pt.q i)) = 0 :=
  projZ_comp_ofMap_p_eq_zero pt.symm hi

/-- For `(i : ℕ) ≤ n`, $Z_n (1 - p_i) = Z_n$. -/
lemma projZ_comp_projOneSubP_of_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) {n : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ n) :
    (projZ pt n).comp (projOneSubP pt i) = projZ pt n := by
  rw [projOneSubP_def, Ensemble.comp_sub, Ensemble.comp_id, projZ_comp_ofMap_p_eq_zero pt hi,
    sub_zero]

/-- Telescope identity (`lem:ZIdentity`) for $Z_n$:
$\sum_{i=0}^{n-1} Z_i p_{i+1} = 1 - Z_n$. -/
theorem projZ_identity {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (projZ pt i).comp (Ensemble.ofMap (pt.p (Nat.succPNat i))) =
      Ensemble.id X - projZ pt n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, projZ_succ, projOneSubP_def, Ensemble.comp_sub,
        Ensemble.comp_id]
      abel

/-- Telescope identity (`lem:ZIdentity`) for $\bar{Z}_n$:
$\sum_{i=0}^{n-1} \bar{Z}_i q_{i+1} = 1 - \bar{Z}_n$. -/
theorem projZbar_identity {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (projZbar pt i).comp (Ensemble.ofMap (pt.q (Nat.succPNat i))) =
      Ensemble.id Y - projZbar pt n :=
  projZ_identity pt.symm n

/-- The ensemble $T_n = \sum_{i=1}^n \bar{Z}_{i-1} h_i \in \langle Y^X \rangle$. -/
noncomputable def projT {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) : Ensemble X Y :=
  ∑ i ∈ Finset.range n, (projZbar pt i).comp (Ensemble.ofMap (pt.h (Nat.succPNat i)))

/-- Definitional characterization of `projT`. -/
lemma projT_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    projT pt n =
      ∑ i ∈ Finset.range n,
        (projZbar pt i).comp (Ensemble.ofMap (pt.h (Nat.succPNat i))) := by rfl

/-- At `n = 0`, `projT pt 0` is `0`. -/
@[simp]
lemma projT_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : projT pt 0 = 0 := by
  simp [projT_def]

/-- Recursive step for `projT`. -/
@[simp]
lemma projT_succ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    projT pt (n + 1) =
      projT pt n + (projZbar pt n).comp (Ensemble.ofMap (pt.h (Nat.succPNat n))) := by
  simp [projT_def, Finset.sum_range_succ]

/-- The ensemble $\bar{T}_n = \sum_{i=1}^n Z_{i-1} \bar{h}_i \in \langle X^Y \rangle$, realized
as `projT pt.symm n`. -/
noncomputable def projTbar {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) : Ensemble Y X :=
  projT pt.symm n

/-- Definitional characterization of `projTbar` via `pt.symm`. -/
lemma projTbar_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    projTbar pt n = projT pt.symm n := by rfl

/-- At `n = 0`, `projTbar pt 0` is `0`. -/
@[simp]
lemma projTbar_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : projTbar pt 0 = 0 := by
  simp [projTbar_def]

/-- Recursive step for `projTbar`. -/
@[simp]
lemma projTbar_succ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    projTbar pt (n + 1) =
      projTbar pt n + (projZ pt n).comp (Ensemble.ofMap (pt.hbar (Nat.succPNat n))) := by
  simp only [projTbar_def, projT_succ]
  rfl

private lemma ofMap_h_comp_projOneSubP {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (i j : ℕ+) :
    (Ensemble.ofMap (pt.h i)).comp (projOneSubP pt j) =
      (projOneSubP pt.symm j).comp (Ensemble.ofMap (pt.h i)) := by
  rw [projOneSubP_def, projOneSubP_def]
  simp only [Ensemble.comp_sub, Ensemble.sub_comp, Ensemble.comp_id, Ensemble.id_comp,
    Ensemble.comp_ofMap, ProjectionsAndTwists.symm_p]
  rw [pt.q_comp_h i j]

private lemma ofMap_h_comp_projZ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (i : ℕ+) (n : ℕ) :
    (Ensemble.ofMap (pt.h i)).comp (projZ pt n) =
      (projZbar pt n).comp (Ensemble.ofMap (pt.h i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [projZ_succ, projZbar_succ, ← Ensemble.comp_assoc, ih, Ensemble.comp_assoc,
        ofMap_h_comp_projOneSubP, ← Ensemble.comp_assoc]

/-- Calculation of $T_n \bar{T}_n$ (`lem:TCalculation`): $T_n \bar{T}_n = 1 - \bar{Z}_n$. -/
theorem projT_comp_projTbar {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    (projT pt n).comp (projTbar pt n) = Ensemble.id Y - projZbar pt n := by
  rw [projT_def, projTbar_def, projT_def, Ensemble.sum_comp]
  have hterm :
      ∀ i ∈ Finset.range n,
        ((projZbar pt i).comp (Ensemble.ofMap (pt.h (Nat.succPNat i)))).comp
            (∑ j ∈ Finset.range n,
              (projZbar pt.symm j).comp (Ensemble.ofMap (pt.symm.h (Nat.succPNat j)))) =
          (projZbar pt i).comp (Ensemble.ofMap (pt.q (Nat.succPNat i))) := by
    intro i hi
    rw [Ensemble.comp_sum, Finset.sum_eq_single i]
    · simp only [ProjectionsAndTwists.symm_h]
      have hZ : projZbar pt.symm i = projZ pt i := by
        rw [projZbar_def, ProjectionsAndTwists.symm_symm]
      rw [hZ, Ensemble.comp_assoc, ← Ensemble.comp_assoc (Ensemble.ofMap (pt.h _)),
        ofMap_h_comp_projZ, Ensemble.comp_assoc, Ensemble.comp_ofMap, pt.h_comp_hbar,
        pt.q_idem, ← Ensemble.comp_assoc, projZbar_idem]
    · intro j hj hne
      simp only [ProjectionsAndTwists.symm_h]
      have hZ : projZbar pt.symm j = projZ pt j := by
        rw [projZbar_def, ProjectionsAndTwists.symm_symm]
      rw [hZ, Ensemble.comp_assoc, ← Ensemble.comp_assoc (Ensemble.ofMap (pt.h _)),
        ofMap_h_comp_projZ, Ensemble.comp_assoc, Ensemble.comp_ofMap, pt.h_comp_hbar,
        ← Ensemble.comp_ofMap, ← Ensemble.comp_assoc]
      rcases lt_or_gt_of_ne hne with h_lt | h_gt
      · have hle : (Nat.succPNat j : ℕ) ≤ i := h_lt
        rw [projZbar_comp_comm, Ensemble.comp_assoc (projZbar pt j),
          Ensemble.comp_ofMap, pt.q_comm, ← Ensemble.comp_ofMap,
          ← Ensemble.comp_assoc (projZbar pt i), projZbar_comp_ofMap_q_eq_zero pt hle,
          Ensemble.zero_comp, Ensemble.comp_zero]
      · have hle : (Nat.succPNat i : ℕ) ≤ j := h_gt
        rw [Ensemble.comp_assoc (projZbar pt i), ← Ensemble.comp_assoc (projZbar pt j),
          projZbar_comp_ofMap_q_eq_zero pt hle, Ensemble.zero_comp, Ensemble.comp_zero]
    · intro hnot
      exact False.elim (hnot hi)
  rw [Finset.sum_congr rfl hterm, projZbar_identity]

/-- Calculation of $\bar{T}_n T_n$ (`lem:TCalculation`): $\bar{T}_n T_n = 1 - Z_n$. -/
theorem projTbar_comp_projT {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    (projTbar pt n).comp (projT pt n) = Ensemble.id X - projZ pt n :=
  projT_comp_projTbar pt.symm n

end EnsemblesZAndT

section FoldabilityAndLodayIso

private lemma exists_forall_p_eq_self {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) {T : Finset X} (hT : T.card ≤ n) :
    ∃ j : Fin (n + 1), ∀ x ∈ T, pt.p (Nat.succPNat j.1) x = x := by
  by_contra h
  push Not at h
  choose f hf_mem hf_ne using h
  let f' : Fin (n + 1) → ↥T := fun j ↦ ⟨f j, hf_mem j⟩
  have hinj : Function.Injective f' := by
    intro j₁ j₂ heq
    by_contra hne
    have hpne : Nat.succPNat j₁.1 ≠ Nat.succPNat j₂.1 := by
      intro hsub
      apply hne
      exact Fin.ext (by simpa using congrArg PNat.val hsub)
    have hdisj := pt.p_mov_disjoint hpne
    have h1 : (f' j₁).1 ∈ movingSet (pt.p (Nat.succPNat j₁.1)) := by
      simpa [movingSet_def] using hf_ne j₁
    have h2 : (f' j₁).1 ∈ movingSet (pt.p (Nat.succPNat j₂.1)) := by
      have hval : (f' j₁).1 = (f' j₂).1 := congrArg Subtype.val heq
      rw [hval]
      simpa [movingSet_def] using hf_ne j₂
    exact Set.disjoint_left.1 hdisj h1 h2
  have hcard : Fintype.card (Fin (n + 1)) ≤ Fintype.card ↥T :=
    Fintype.card_le_of_injective f' hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- For any `k ≤ n`, $Z_{n+1}$ is `k`-coherent (`lem:ZAreFoldable`). -/
theorem isCoherent_projZ_of_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) {n k : ℕ} (hk : k ≤ n) :
    (projZ pt (n + 1)).IsCoherent k := by
  refine foldabilityCriteria_forward fun T hT ↦ ?_
  obtain ⟨j, hj⟩ := exists_forall_p_eq_self pt n (hT.trans hk)
  have hres0 : (projOneSubP pt (Nat.succPNat j.1)).restrict T = 0 := by
    rw [projOneSubP_def]
    exact restrict_id_sub_ofMap_eq_zero_of_disjoint hj
  have hle : (Nat.succPNat j.1 : ℕ) ≤ n + 1 := j.isLt
  rw [← projZ_comp_projOneSubP_of_le pt hle]
  exact restrict_comp_eq_zero_of_restrict_eq_zero (projZ pt (n + 1)) hres0

/-- For any `k ≤ n`, $\bar{Z}_{n+1}$ is `k`-coherent (`lem:ZAreFoldable`). -/
theorem isCoherent_projZbar_of_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) {n k : ℕ} (hk : k ≤ n) :
    (projZbar pt (n + 1)).IsCoherent k :=
  isCoherent_projZ_of_lt pt.symm hk

/-- The ensemble $Z_{n+1}$ is `n`-coherent (`lem:ZAreFoldable`). -/
theorem isCoherent_projZ_succ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) : (projZ pt (n + 1)).IsCoherent n :=
  isCoherent_projZ_of_lt pt le_rfl

/-- The ensemble $\bar{Z}_{n+1}$ is `n`-coherent (`lem:ZAreFoldable`). -/
theorem isCoherent_projZbar_succ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) : (projZbar pt (n + 1)).IsCoherent n :=
  isCoherent_projZbar_of_lt pt le_rfl

/-- The ensemble $\bar{T}_{n+1} T_{n+1}$ induces the identity on $C(X)^{\otimes n}$
(`cor:TInduceIdentity`). -/
theorem inducedMap_projTbar_comp_projT {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    ((projT pt (n + 1)).inducedMap n).comp ((projTbar pt (n + 1)).inducedMap n) =
      LinearMap.id := by
  rw [← Ensemble.inducedMap_comp, projTbar_comp_projT, Ensemble.inducedMap_sub,
    Ensemble.inducedMap_id,
    (Ensemble.isCoherent_iff n (projZ pt (n + 1))).1 (isCoherent_projZ_succ pt n),
    smul_zero, add_zero]

/-- The ensemble $T_{n+1} \bar{T}_{n+1}$ induces the identity on $C(Y)^{\otimes n}$
(`cor:TInduceIdentity`). -/
theorem inducedMap_projT_comp_projTbar {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : ℕ) :
    ((projTbar pt (n + 1)).inducedMap n).comp ((projT pt (n + 1)).inducedMap n) =
      LinearMap.id :=
  inducedMap_projTbar_comp_projT pt.symm n

/-- Compatibility of `projT`: for `k ≤ n`, `T_{n+1}^{(k)} = T_{k+1}^{(k)}`. -/
theorem inducedMap_projT_eq_of_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) {k n : ℕ} (hk : k ≤ n) :
    (projT pt (n + 1)).inducedMap k = (projT pt (k + 1)).inducedMap k := by
  induction n with
  | zero =>
      have hk0 : k = 0 := Nat.le_zero.1 hk
      subst hk0
      rfl
  | succ n ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rfl
      · have hkn : k ≤ n := Nat.lt_succ_iff.1 hlt
        rw [projT_succ, Ensemble.inducedMap_add, Ensemble.inducedMap_comp,
          (Ensemble.isCoherent_iff k (projZbar pt (n + 1))).1 (isCoherent_projZbar_of_lt pt hkn),
          LinearMap.comp_zero, add_zero, ih hkn]

/-- Compatibility of `projTbar`: for `k ≤ n`, `\bar{T}_{n+1}^{(k)} = \bar{T}_{k+1}^{(k)}`. -/
theorem inducedMap_projTbar_eq_of_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) {k n : ℕ} (hk : k ≤ n) :
    (projTbar pt (n + 1)).inducedMap k = (projTbar pt (k + 1)).inducedMap k :=
  inducedMap_projT_eq_of_le pt.symm hk

/-- Compatibility of `projT` at adjacent indices (`lem:TAreCompatible`):
for `r : ℕ+`, $T_{r+1}^{(r-1)} = T_r^{(r-1)}$. -/
theorem inducedMap_projT_succ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (r : ℕ+) :
    (projT pt ((r : ℕ) + 1)).inducedMap ((r : ℕ) - 1) =
      (projT pt (r : ℕ)).inducedMap ((r : ℕ) - 1) := by
  have hr : ((r : ℕ) - 1) + 1 = (r : ℕ) := Nat.sub_add_cancel r.pos
  calc
    (projT pt ((r : ℕ) + 1)).inducedMap ((r : ℕ) - 1)
      = (projT pt (((r : ℕ) - 1) + 1)).inducedMap ((r : ℕ) - 1) :=
          inducedMap_projT_eq_of_le pt (Nat.sub_le (r : ℕ) 1)
    _ = (projT pt (r : ℕ)).inducedMap ((r : ℕ) - 1) := by rw [hr]

/-- Compatibility of `projTbar` at adjacent indices (`lem:TAreCompatible`):
for `r : ℕ+`, $\bar{T}_{r+1}^{(r-1)} = \bar{T}_r^{(r-1)}$. -/
theorem inducedMap_projTbar_succ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (r : ℕ+) :
    (projTbar pt ((r : ℕ) + 1)).inducedMap ((r : ℕ) - 1) =
      (projTbar pt (r : ℕ)).inducedMap ((r : ℕ) - 1) :=
  inducedMap_projT_succ pt.symm r

/-- Naturality of `projT` (`lem:TCommute`): for any surjection `σ : A ⟶ B` in `SurjectionCat`,
$T_{(B.\mathrm{down} + 1) + 1}^{(B.\mathrm{down} + 1)} \circ \sigma^* =
  \sigma^* \circ T_{(A.\mathrm{down} + 1) + 1}^{(A.\mathrm{down} + 1)}$. -/
theorem inducedMap_projT_comp_nonUnitalLodayMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) {A B : SurjectionCat} (σ : A ⟶ B) :
    ((projT pt ((B.down + 1) + 1)).inducedMap (B.down + 1)).comp
        (nonUnitalLodayMap ℂ C(Y, ℂ) σ) =
      (nonUnitalLodayMap ℂ C(X, ℂ) σ).comp
        ((projT pt ((A.down + 1) + 1)).inducedMap (A.down + 1)) := by
  have hm : B.down + 1 ≤ A.down + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ σ.down.2
  rw [← inducedMap_projT_eq_of_le pt hm]
  exact inducedMap_comp_nonUnitalLodayMap (projT pt ((A.down + 1) + 1)) σ

/-- Naturality of `projTbar` (`lem:TCommute`): for any surjection `σ : A ⟶ B` in
`SurjectionCat`,
$\bar{T}_{(B.\mathrm{down} + 1) + 1}^{(B.\mathrm{down} + 1)} \circ \sigma^* =
  \sigma^* \circ \bar{T}_{(A.\mathrm{down} + 1) + 1}^{(A.\mathrm{down} + 1)}$. -/
theorem inducedMap_projTbar_comp_nonUnitalLodayMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) {A B : SurjectionCat} (σ : A ⟶ B) :
    ((projTbar pt ((B.down + 1) + 1)).inducedMap (B.down + 1)).comp
        (nonUnitalLodayMap ℂ C(X, ℂ) σ) =
      (nonUnitalLodayMap ℂ C(Y, ℂ) σ).comp
        ((projTbar pt ((A.down + 1) + 1)).inducedMap (A.down + 1)) :=
  inducedMap_projT_comp_nonUnitalLodayMap pt.symm σ

universe u

private noncomputable def lodayFunctorPhiApp {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) (n : SurjectionCat) :
    (lodayFunctor ℂ C(X, ℂ)).obj n ⟶ (lodayFunctor ℂ C(Y, ℂ)).obj n :=
  ModuleCat.ofHom ((projTbar pt ((n.down + 1) + 1)).inducedMap (n.down + 1))

private lemma lodayFunctorPhiApp_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : SurjectionCat) :
    (lodayFunctorPhiApp pt n).hom =
      (projTbar pt ((n.down + 1) + 1)).inducedMap (n.down + 1) := by
  rfl

/-- Natural transformation $\Phi : \mathcal{L}_{C(X)} \to \mathcal{L}_{C(Y)}$ with `r`-th
component $\bar{T}_{r+1}^{(r)}$. -/
noncomputable def lodayFunctorPhi {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : lodayFunctor ℂ C(X, ℂ) ⟶ lodayFunctor ℂ C(Y, ℂ) where
  app := lodayFunctorPhiApp pt
  naturality {n m} σ := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, lodayFunctor_map_hom, lodayFunctor_map_hom,
      lodayFunctorPhiApp_hom, lodayFunctorPhiApp_hom]
    exact inducedMap_projTbar_comp_nonUnitalLodayMap pt σ

/-- Componentwise underlying linear map of `lodayFunctorPhi pt` at `n : SurjectionCat`. -/
@[simp]
lemma lodayFunctorPhi_app_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : SurjectionCat) :
    ((lodayFunctorPhi pt).app n).hom =
      (projTbar pt ((n.down + 1) + 1)).inducedMap (n.down + 1) := by
  rfl

/-- Natural transformation $\Psi : \mathcal{L}_{C(Y)} \to \mathcal{L}_{C(X)}$ with `r`-th
component $T_{r+1}^{(r)}$. -/
noncomputable def lodayFunctorPsi {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) : lodayFunctor ℂ C(Y, ℂ) ⟶ lodayFunctor ℂ C(X, ℂ) :=
  lodayFunctorPhi pt.symm

/-- Definitional characterization of `lodayFunctorPsi`. -/
lemma lodayFunctorPsi_def {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) :
    lodayFunctorPsi pt = lodayFunctorPhi pt.symm := by rfl

/-- Componentwise underlying linear map of `lodayFunctorPsi pt` at `n : SurjectionCat`. -/
@[simp]
lemma lodayFunctorPsi_app_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) (n : SurjectionCat) :
    ((lodayFunctorPsi pt).app n).hom =
      (projT pt ((n.down + 1) + 1)).inducedMap (n.down + 1) := by
  rfl

/-- `lodayFunctorPhi pt ≫ lodayFunctorPsi pt = 𝟙 (lodayFunctor ℂ C(X, ℂ))`. -/
@[simp]
lemma lodayFunctorPhi_comp_lodayFunctorPsi {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) :
    lodayFunctorPhi pt ≫ lodayFunctorPsi pt = 𝟙 (lodayFunctor ℂ C(X, ℂ)) := by
  ext n : 2
  apply ModuleCat.hom_ext
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, lodayFunctorPsi_app_hom,
    lodayFunctorPhi_app_hom, NatTrans.id_app, ModuleCat.hom_id]
  exact inducedMap_projTbar_comp_projT pt (n.down + 1)

/-- `lodayFunctorPsi pt ≫ lodayFunctorPhi pt = 𝟙 (lodayFunctor ℂ C(Y, ℂ))`. -/
@[simp]
lemma lodayFunctorPsi_comp_lodayFunctorPhi {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) :
    lodayFunctorPsi pt ≫ lodayFunctorPhi pt = 𝟙 (lodayFunctor ℂ C(Y, ℂ)) :=
  lodayFunctorPhi_comp_lodayFunctorPsi pt.symm

/-- Main theorem (`thm:main`): if `X` and `Y` are connected by projections and twists, then their
Loday functors $\mathcal{L}_{C(X)}$ and $\mathcal{L}_{C(Y)}$ are isomorphic. -/
noncomputable def lodayFunctorIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) :
    lodayFunctor ℂ C(X, ℂ) ≅ lodayFunctor ℂ C(Y, ℂ) where
  hom := lodayFunctorPhi pt
  inv := lodayFunctorPsi pt
  hom_inv_id := lodayFunctorPhi_comp_lodayFunctorPsi pt
  inv_hom_id := lodayFunctorPsi_comp_lodayFunctorPhi pt

/-- Forward morphism of `lodayFunctorIso pt` is `lodayFunctorPhi pt`. -/
@[simp]
lemma lodayFunctorIso_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) :
    (lodayFunctorIso pt).hom = lodayFunctorPhi pt := by rfl

/-- Inverse morphism of `lodayFunctorIso pt` is `lodayFunctorPsi pt`. -/
@[simp]
lemma lodayFunctorIso_inv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (pt : ProjectionsAndTwists X Y) :
    (lodayFunctorIso pt).inv = lodayFunctorPsi pt := by rfl

/-- Prop-level existence of an isomorphism $\mathcal{L}_{C(X)} \cong \mathcal{L}_{C(Y)}$ from
a system of projections and twists (`thm:main`). -/
theorem nonempty_iso_lodayFunctor_of_projectionsAndTwists {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (pt : ProjectionsAndTwists X Y) :
    Nonempty (lodayFunctor ℂ C(X, ℂ) ≅ lodayFunctor ℂ C(Y, ℂ)) :=
  ⟨lodayFunctorIso pt⟩

end FoldabilityAndLodayIso

end Papers.arxiv_2512_17618
