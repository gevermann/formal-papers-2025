module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Daly, Thomas Krauss, Julia Shapiro,
   "Quantum Approaches to the Quadratic Assignment Problem", arXiv:2505.00182,
   https://arxiv.org/abs/2505.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Approaches to the Quadratic Assignment Problem

This module formalizes the foundational definitions from Sections 2 and 3.1 of
*Quantum Approaches to the Quadratic Assignment Problem* (`arXiv:2505.00182`):

- **Section 2.1 (Quadratic Assignment Problem)**: `QAPInstance`, `permIndicator`, `qapCost`,
  and `IsOptimalQAP`.
- **Section 2.2 (MIS, MWIS, and Unit Disk Graphs)**: `subsetWeight`, `IsMWIS`,
  `IsUnitDiskGraph`, `kingGraph`, and `isUnitDiskGraph_kingGraph_induce` (proving every induced
  subgraph of the 2D king's graph is a genuine Euclidean unit disk graph in `ℝ²`), reusing
  Mathlib's `SimpleGraph`, `SimpleGraph.IsIndepSet`, and `SimpleGraph.IsMaximumIndepSet`.
- **Section 3.1 (Constrained Binary Optimization)**: `CBOP`, `IsOptimalCBOP`, `EncodesWith`,
  `Encodes`, and the canonical QAP CBOP formulation `canonicalQAPCBOP` together with its exact
  correspondence with `Equiv.Perm (Fin n)`.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Section 2.2: Independent Sets, MWIS, Unit Disk Graphs, and the King's Graph -/

/-- The weight of a finite subset `S` of vertices in a vertex-weighted graph
(Section 2.2, Definition at `main.tex:202-204`). -/
def subsetWeight {V : Type*} (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, w v

theorem subsetWeight_eq_sum {V : Type*} (w : V → ℝ) (S : Finset V) :
    subsetWeight w S = ∑ v ∈ S, w v := by
  rfl

@[simp]
theorem subsetWeight_empty {V : Type*} (w : V → ℝ) :
    subsetWeight w ∅ = 0 := by
  simp [subsetWeight]

theorem subsetWeight_union_of_disjoint {V : Type*} [DecidableEq V] (w : V → ℝ)
    {S T : Finset V} (h : Disjoint S T) :
    subsetWeight w (S ∪ T) = subsetWeight w S + subsetWeight w T := by
  simp only [subsetWeight, Finset.sum_union h]

theorem subsetWeight_map {V W : Type*} (w : W → ℝ) (f : V ↪ W) (S : Finset V) :
    subsetWeight w (S.map f) = subsetWeight (fun v ↦ w (f v)) S := by
  simp only [subsetWeight, Finset.sum_map]

theorem subsetWeight_congr {V : Type*} {w₁ w₂ : V → ℝ} {S : Finset V}
    (h : ∀ v ∈ S, w₁ v = w₂ v) :
    subsetWeight w₁ S = subsetWeight w₂ S :=
  Finset.sum_congr rfl h

/-- A maximum weighted independent set (MWIS) of a graph `G` with vertex weights `w`
(Section 2.2, Definition at `main.tex:202-204`). -/
def IsMWIS {V : Type*} (G : SimpleGraph V) (w : V → ℝ) (S : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧
    ∀ T : Finset V, G.IsIndepSet (T : Set V) → subsetWeight w T ≤ subsetWeight w S

theorem isMWIS_iff {V : Type*} {G : SimpleGraph V} {w : V → ℝ} {S : Finset V} :
    IsMWIS G w S ↔
      G.IsIndepSet (S : Set V) ∧
        ∀ T : Finset V, G.IsIndepSet (T : Set V) → subsetWeight w T ≤ subsetWeight w S := by
  rfl

/-- Every finite vertex-weighted graph admits at least one maximum weighted independent set. -/
theorem exists_isMWIS {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → ℝ) :
    ∃ S : Finset V, IsMWIS G w S := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let indepFinsets : Finset (Finset V) := Finset.univ.filter fun S ↦ G.IsIndepSet (S : Set V)
  have hne : indepFinsets.Nonempty := ⟨∅, by simp [indepFinsets]⟩
  obtain ⟨S, hS, hmax⟩ := indepFinsets.exists_max_image (subsetWeight w) hne
  refine ⟨S, (Finset.mem_filter.mp hS).2, fun T hT ↦ ?_⟩
  exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)

/-- A unit disk graph (UDG): a simple graph admitting a planar embedding into `ℝ²` such that
two distinct vertices are adjacent if and only if their Euclidean distance is at most `1`
(Section 2.2, Definition at `main.tex:208-210`). -/
def IsUnitDiskGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V → EuclideanSpace ℝ (Fin 2),
    ∀ u v : V, u ≠ v → (G.Adj u v ↔ dist (p u) (p v) ≤ 1)

/-- The infinite 2D king's graph on `ℤ × ℤ`, in which two distinct grid points are adjacent if
and only if their Chebyshev (`L∞`) distance is at most `1`. -/
@[expose]
def kingGraph : SimpleGraph (ℤ × ℤ) where
  Adj u v := u ≠ v ∧ max (u.1 - v.1).natAbs (u.2 - v.2).natAbs ≤ 1
  symm := ⟨fun u v ⟨hne, hle⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    have h1 : (v.1 - u.1).natAbs = (u.1 - v.1).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    have h2 : (v.2 - u.2).natAbs = (u.2 - v.2).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    rw [h1, h2]
    exact hle⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `kingGraph`. -/
instance instDecidableRelKingGraphAdj : DecidableRel kingGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ max (u.1 - v.1).natAbs (u.2 - v.2).natAbs ≤ 1))

theorem kingGraph_adj_iff (u v : ℤ × ℤ) :
    kingGraph.Adj u v ↔ u ≠ v ∧ max (u.1 - v.1).natAbs (u.2 - v.2).natAbs ≤ 1 := by
  rfl

/-- Every induced subgraph of the 2D king's graph is a genuine Euclidean unit disk graph in `ℝ²`,
realized by placing integer grid points at spacing `2 / 3` (since `2√2 / 3 < 1 < 4 / 3`). -/
theorem isUnitDiskGraph_kingGraph_induce (S : Set (ℤ × ℤ)) :
    IsUnitDiskGraph (kingGraph.induce S) := by
  let scale : ℝ := (2 : ℝ) / 3
  let p : S → EuclideanSpace ℝ (Fin 2) := fun u ↦
    WithLp.toLp 2 ![((u.1.1 : ℝ) * scale), ((u.1.2 : ℝ) * scale)]
  refine ⟨p, fun u v huv ↦ ?_⟩
  have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have hdist_sq :
      dist (p u) (p v) ^ 2 =
        scale ^ 2 * (((u.1.1 - v.1.1 : ℤ) : ℝ) ^ 2 + ((u.1.2 - v.1.2 : ℤ) : ℝ) ^ 2) := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, p, Real.dist_eq, sq_abs]
    push_cast
    ring
  have hle_iff : dist (p u) (p v) ≤ 1 ↔ dist (p u) (p v) ^ 2 ≤ 1 := by
    constructor
    · intro h
      nlinarith [dist_nonneg (x := p u) (y := p v)]
    · intro h
      nlinarith [dist_nonneg (x := p u) (y := p v)]
  rw [SimpleGraph.induce_adj, kingGraph_adj_iff, hle_iff, hdist_sq]
  have hsq1 : (((u.1.1 - v.1.1 : ℤ) : ℝ) ^ 2) = (((u.1.1 - v.1.1).natAbs : ℝ) ^ 2) := by
    simp
  have hsq2 : (((u.1.2 - v.1.2 : ℤ) : ℝ) ^ 2) = (((u.1.2 - v.1.2).natAbs : ℝ) ^ 2) := by
    simp
  rw [hsq1, hsq2]
  set a : ℕ := (u.1.1 - v.1.1).natAbs
  set b : ℕ := (u.1.2 - v.1.2).natAbs
  constructor
  · rintro ⟨_, hmax⟩
    have ha : (a : ℝ) ≤ 1 := by exact_mod_cast le_trans (le_max_left a b) hmax
    have hb : (b : ℝ) ≤ 1 := by exact_mod_cast le_trans (le_max_right a b) hmax
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hsq : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 2 := by nlinarith
    dsimp only [scale]
    nlinarith
  · intro hbound
    refine ⟨hne, ?_⟩
    by_contra hgt
    have hge2 : 2 ≤ max a b := by omega
    have hsq : (4 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab] at hge2
        have hb : (2 : ℝ) ≤ b := by exact_mod_cast hge2
        have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        nlinarith
      · rw [max_eq_left hba] at hge2
        have ha : (2 : ℝ) ≤ a := by exact_mod_cast hge2
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        nlinarith
    dsimp only [scale] at hbound
    linarith

/-! ### Section 2.1: The Quadratic Assignment Problem (QAP) -/

/-- An `n × n` instance `I = (F, D)` of the Quadratic Assignment Problem, consisting of a
facility flow matrix `F` and a location distance matrix `D` (Section 2.1, `main.tex:162`). -/
@[ext]
structure QAPInstance (n : ℕ) where
  /-- Flow matrix whose `(x, y)` entry is the flow from facility `x` to facility `y`. -/
  flow : Matrix (Fin n) (Fin n) ℝ
  /-- Distance matrix whose `(i, j)` entry is the distance from location `i` to location `j`. -/
  dist : Matrix (Fin n) (Fin n) ℝ

/-- The `(x, i)` entry of the permutation matrix `Π` associated to a permutation `π`, equal to
`1` if `π x = i` and `0` otherwise (Section 2.1, `main.tex:162`). -/
def permIndicator {n : ℕ} (π : Equiv.Perm (Fin n)) (x i : Fin n) : ℝ :=
  if π x = i then 1 else 0

theorem permIndicator_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x i : Fin n) :
    permIndicator π x i = if π x = i then 1 else 0 := by
  rfl

/-- The QAP cost function `C(Π) = ∑_{x,y,i,j} f_{xy} d_{ij} π_{xi} π_{yj}`
(Section 2.1, `main.tex:164`). -/
def qapCost {n : ℕ} (I : QAPInstance n) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n,
    I.flow x y * I.dist i j * permIndicator π x i * permIndicator π y j

theorem qapCost_eq_four_sum {n : ℕ} (I : QAPInstance n) (π : Equiv.Perm (Fin n)) :
    qapCost I π =
      ∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        I.flow x y * I.dist i j * permIndicator π x i * permIndicator π y j := by
  rfl

/-- The 4-fold sum defining `qapCost` simplifies to `∑ x, ∑ y, F x y * D (π x) (π y)`. -/
theorem qapCost_eq_sum {n : ℕ} (I : QAPInstance n) (π : Equiv.Perm (Fin n)) :
    qapCost I π = ∑ x : Fin n, ∑ y : Fin n, I.flow x y * I.dist (π x) (π y) := by
  unfold qapCost permIndicator
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  calc
    ∑ i : Fin n, ∑ j : Fin n,
        I.flow x y * I.dist i j * (if π x = i then (1 : ℝ) else 0) *
          (if π y = j then (1 : ℝ) else 0)
      = ∑ i : Fin n,
          I.flow x y * I.dist i (π y) * (if π x = i then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
    _ = I.flow x y * I.dist (π x) (π y) := by
        simp

/-- A permutation `π` is an optimal solution to a QAP instance `I` if it minimizes `qapCost I`
over all permutations of `Fin n` (Section 2.1, `main.tex:166`). -/
def IsOptimalQAP {n : ℕ} (I : QAPInstance n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), qapCost I π ≤ qapCost I σ

theorem isOptimalQAP_iff {n : ℕ} {I : QAPInstance n} {π : Equiv.Perm (Fin n)} :
    IsOptimalQAP I π ↔ ∀ σ : Equiv.Perm (Fin n), qapCost I π ≤ qapCost I σ := by
  rfl

/-- Every `n × n` QAP instance admits at least one optimal permutation. -/
theorem exists_isOptimalQAP {n : ℕ} (I : QAPInstance n) :
    ∃ π : Equiv.Perm (Fin n), IsOptimalQAP I π := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨π, _, hmin⟩ := Finset.exists_min_image Finset.univ (qapCost I) hne
  exact ⟨π, fun σ ↦ hmin σ (Finset.mem_univ σ)⟩

/-! ### Section 3.1: Constrained Binary Optimization Problems (CBOP) -/

/-- A constrained binary optimization problem over binary variables indexed by `ι`, specified by
a set `valid` of feasible assignments and an objective weight function `weight` to be maximized
(Section 3.1, `main.tex:251`). -/
@[ext]
structure CBOP (ι : Type*) where
  /-- Set of valid binary assignments `X ⊆ {0, 1}^ι`. -/
  valid : Set (ι → Bool)
  /-- Weight function `w : {0, 1}^ι → ℝ` to be maximized over `valid`. -/
  weight : (ι → Bool) → ℝ

/-- A binary assignment `x` is optimal for a CBOP `P` if it is valid and maximizes `P.weight`
among all valid assignments (Section 3.1, `main.tex:251`). -/
def IsOptimalCBOP {ι : Type*} (P : CBOP ι) (x : ι → Bool) : Prop :=
  x ∈ P.valid ∧ ∀ y ∈ P.valid, P.weight y ≤ P.weight x

theorem isOptimalCBOP_iff {ι : Type*} {P : CBOP ι} {x : ι → Bool} :
    IsOptimalCBOP P x ↔ x ∈ P.valid ∧ ∀ y ∈ P.valid, P.weight y ≤ P.weight x := by
  rfl

/-- Explicit encoding witness: `A` encodes `B` via `f : (ι → Bool) → (κ → Bool)` and constant
offset `w₀` if `f '' A.valid = B.valid` and `B.weight (f x) = A.weight x + w₀` for all
`x ∈ A.valid` (Section 3.1, `main.tex:254`, correcting the domain/codomain swap typo in the
informal statement). -/
def EncodesWith {ι κ : Type*} (A : CBOP ι) (B : CBOP κ)
    (f : (ι → Bool) → (κ → Bool)) (w₀ : ℝ) : Prop :=
  f '' A.valid = B.valid ∧ ∀ x ∈ A.valid, B.weight (f x) = A.weight x + w₀

theorem encodesWith_iff {ι κ : Type*} {A : CBOP ι} {B : CBOP κ}
    {f : (ι → Bool) → (κ → Bool)} {w₀ : ℝ} :
    EncodesWith A B f w₀ ↔
      f '' A.valid = B.valid ∧ ∀ x ∈ A.valid, B.weight (f x) = A.weight x + w₀ := by
  rfl

/-- A CBOP `A` encodes a CBOP `B` if there exist `f` and `w₀` satisfying `EncodesWith A B f w₀`
(Section 3.1, `main.tex:254`). -/
def Encodes {ι κ : Type*} (A : CBOP ι) (B : CBOP κ) : Prop :=
  ∃ (f : (ι → Bool) → (κ → Bool)) (w₀ : ℝ), EncodesWith A B f w₀

theorem encodes_iff {ι κ : Type*} {A : CBOP ι} {B : CBOP κ} :
    Encodes A B ↔ ∃ (f : (ι → Bool) → (κ → Bool)) (w₀ : ℝ), EncodesWith A B f w₀ := by
  rfl

theorem EncodesWith.mem_valid {ι κ : Type*} {A : CBOP ι} {B : CBOP κ}
    {f : (ι → Bool) → (κ → Bool)} {w₀ : ℝ}
    (h : EncodesWith A B f w₀) {x : ι → Bool} (hx : x ∈ A.valid) :
    f x ∈ B.valid := by
  rw [← h.1]
  exact ⟨x, hx, rfl⟩

/-- If `A` encodes `B` via `(f, w₀)`, then for any valid assignment `x` of `A`, `x` is optimal
for `A` if and only if `f x` is optimal for `B` (Section 3.1, `main.tex:254`). -/
theorem EncodesWith.isOptimalCBOP_iff {ι κ : Type*} {A : CBOP ι} {B : CBOP κ}
    {f : (ι → Bool) → (κ → Bool)} {w₀ : ℝ}
    (h : EncodesWith A B f w₀) {x : ι → Bool} (hx : x ∈ A.valid) :
    IsOptimalCBOP A x ↔ IsOptimalCBOP B (f x) := by
  constructor
  · rintro ⟨_, hmax⟩
    refine ⟨h.mem_valid hx, fun y hy ↦ ?_⟩
    rw [← h.1] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [h.2 z hz, h.2 x hx]
    linarith [hmax z hz]
  · rintro ⟨_, hmax⟩
    refine ⟨hx, fun z hz ↦ ?_⟩
    have hle := hmax (f z) (h.mem_valid hz)
    rw [h.2 z hz, h.2 x hx] at hle
    linarith

/-- If `A` encodes `B` via `(f, w₀)`, then `f` maps the set of optimal solutions of `A`
surjectively onto the set of optimal solutions of `B`. -/
theorem EncodesWith.surjOn_optimal {ι κ : Type*} {A : CBOP ι} {B : CBOP κ}
    {f : (ι → Bool) → (κ → Bool)} {w₀ : ℝ}
    (h : EncodesWith A B f w₀) :
    Set.SurjOn f {x | IsOptimalCBOP A x} {y | IsOptimalCBOP B y} := by
  intro y hy
  have hy_val : y ∈ B.valid := hy.1
  rw [← h.1] at hy_val
  obtain ⟨x, hx, rfl⟩ := hy_val
  exact ⟨x, (h.isOptimalCBOP_iff hx).mpr hy, rfl⟩

theorem EncodesWith.comp {ι κ μ : Type*} {A : CBOP ι} {B : CBOP κ} {C : CBOP μ}
    {f : (ι → Bool) → (κ → Bool)} {g : (κ → Bool) → (μ → Bool)} {w₁ w₂ : ℝ}
    (hf : EncodesWith A B f w₁) (hg : EncodesWith B C g w₂) :
    EncodesWith A C (g ∘ f) (w₁ + w₂) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Set.image_comp, hf.1, hg.1]
  · simp only [Function.comp_apply]
    rw [hg.2 (f x) (hf.mem_valid hx), hf.2 x hx]
    ring

theorem Encodes.trans {ι κ μ : Type*} {A : CBOP ι} {B : CBOP κ} {C : CBOP μ}
    (hAB : Encodes A B) (hBC : Encodes B C) : Encodes A C := by
  obtain ⟨f, w₁, hf⟩ := hAB
  obtain ⟨g, w₂, hg⟩ := hBC
  exact ⟨g ∘ f, w₁ + w₂, hf.comp hg⟩

/-- Helper converting a boolean to `0` or `1` in `ℝ`. -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Helper converting a boolean to `0` or `1` in `ℕ`. -/
def boolToNat (b : Bool) : ℕ :=
  if b then 1 else 0

@[simp]
theorem boolToReal_false : boolToReal false = 0 := by rfl

@[simp]
theorem boolToReal_true : boolToReal true = 1 := by rfl

@[simp]
theorem boolToNat_false : boolToNat false = 0 := by rfl

@[simp]
theorem boolToNat_true : boolToNat true = 1 := by rfl

theorem boolToReal_eq_ite (b : Bool) : boolToReal b = if b then 1 else 0 := by rfl

theorem boolToNat_eq_ite (b : Bool) : boolToNat b = if b then 1 else 0 := by rfl

theorem boolToNat_cast_real (b : Bool) : (boolToNat b : ℝ) = boolToReal b := by
  cases b <;> simp

/-- The canonical CBOP formulation of an `n × n` QAP instance with `n²` binary variables
`π_{xi}`, row/column sum-equal-1 constraints, and weight `-C(Π)`
(Section 3.1, `main.tex:256-262`). -/
def canonicalQAPCBOP {n : ℕ} (I : QAPInstance n) : CBOP (Fin n × Fin n) where
  valid := {a |
    (∀ x : Fin n, ∑ i : Fin n, boolToNat (a (x, i)) = 1) ∧
    (∀ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i)) = 1)}
  weight a :=
    - ∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        I.flow x y * I.dist i j * boolToReal (a (x, i)) * boolToReal (a (y, j))

theorem mem_canonicalQAPCBOP_valid_iff {n : ℕ} {I : QAPInstance n} {a : Fin n × Fin n → Bool} :
    a ∈ (canonicalQAPCBOP I).valid ↔
      (∀ x : Fin n, ∑ i : Fin n, boolToNat (a (x, i)) = 1) ∧
      (∀ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i)) = 1) := by
  rfl

/-- The binary assignment `Fin n × Fin n → Bool` representing a permutation `π`. -/
def permToAssignment {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun p ↦ decide (π p.1 = p.2)

theorem permToAssignment_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x i : Fin n) :
    permToAssignment π (x, i) = decide (π x = i) := by
  rfl

theorem boolToReal_permToAssignment {n : ℕ} (π : Equiv.Perm (Fin n)) (x i : Fin n) :
    boolToReal (permToAssignment π (x, i)) = permIndicator π x i := by
  by_cases h : π x = i <;> simp [permToAssignment_apply, permIndicator_apply, h]

theorem permToAssignment_mem_canonicalQAPCBOP {n : ℕ} (I : QAPInstance n)
    (π : Equiv.Perm (Fin n)) :
    permToAssignment π ∈ (canonicalQAPCBOP I).valid := by
  refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
  · simp [permToAssignment, boolToNat]
  · have hbij :
        ∑ x : Fin n, boolToNat (permToAssignment π (x, i)) =
          ∑ x : Fin n, if x = π.symm i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [permToAssignment, boolToNat, decide_eq_true_eq, ← Equiv.eq_symm_apply]
    rw [hbij]
    simp

/-- Recovering a permutation from any valid assignment of `canonicalQAPCBOP I`. -/
theorem exists_perm_of_mem_canonicalQAPCBOP {n : ℕ} {I : QAPInstance n}
    {a : Fin n × Fin n → Bool} (ha : a ∈ (canonicalQAPCBOP I).valid) :
    ∃! π : Equiv.Perm (Fin n), permToAssignment π = a := by
  have hrow : ∀ x : Fin n, ∃! i : Fin n, a (x, i) = true := by
    intro x
    have hsum := ha.1 x
    have hcard : (Finset.univ.filter fun i : Fin n ↦ a (x, i) = true).card = 1 := by
      rw [← hsum, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases a (x, i) <;> rfl
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · have : i ∈ Finset.univ.filter fun i : Fin n ↦ a (x, i) = true := by
        rw [hi]; exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp this).2
    · have : j ∈ Finset.univ.filter fun i : Fin n ↦ a (x, i) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hi, Finset.mem_singleton] at this
      exact this
  have hcol : ∀ i : Fin n, ∃! x : Fin n, a (x, i) = true := by
    intro i
    have hsum := ha.2 i
    have hcard : (Finset.univ.filter fun x : Fin n ↦ a (x, i) = true).card = 1 := by
      rw [← hsum, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases a (x, i) <;> rfl
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    refine ⟨x, ?_, fun y hy ↦ ?_⟩
    · have : x ∈ Finset.univ.filter fun x : Fin n ↦ a (x, i) = true := by
        rw [hx]; exact Finset.mem_singleton_self x
      exact (Finset.mem_filter.mp this).2
    · have : y ∈ Finset.univ.filter fun x : Fin n ↦ a (x, i) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      rw [hx, Finset.mem_singleton] at this
      exact this
  let f : Fin n → Fin n := fun x ↦ (hrow x).choose
  let g : Fin n → Fin n := fun i ↦ (hcol i).choose
  have hf : ∀ x, a (x, f x) = true := fun x ↦ (hrow x).choose_spec.1
  have hg : ∀ i, a (g i, i) = true := fun i ↦ (hcol i).choose_spec.1
  let π : Equiv.Perm (Fin n) :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ ((hcol (f x)).choose_spec.2 x (hf x)).symm
      right_inv := fun i ↦ ((hrow (g i)).choose_spec.2 i (hg i)).symm }
  have hπ : ∀ x, π x = f x := fun _ ↦ rfl
  refine ⟨π, ?_, fun σ hσ ↦ ?_⟩
  · ext ⟨x, i⟩
    simp only [permToAssignment, hπ]
    by_cases h : f x = i
    · subst h; simp [hf x]
    · have hfalse : a (x, i) = false := by
        cases hval : a (x, i) with
        | false => rfl
        | true => exact absurd ((hrow x).choose_spec.2 i hval).symm h
      simp [hfalse, h]
  · refine Equiv.ext fun x ↦ ?_
    have h1 : permToAssignment σ (x, σ x) = true := by simp [permToAssignment]
    rw [hσ] at h1
    rw [hπ]
    exact (hrow x).choose_spec.2 (σ x) h1

/-- The canonical CBOP weight of `permToAssignment π` equals `-qapCost I π`. -/
theorem canonicalQAPCBOP_weight_perm {n : ℕ} (I : QAPInstance n) (π : Equiv.Perm (Fin n)) :
    (canonicalQAPCBOP I).weight (permToAssignment π) = -qapCost I π := by
  unfold canonicalQAPCBOP qapCost permToAssignment permIndicator boolToReal
  simp

/-- A permutation `π` is optimal for `I` if and only if `permToAssignment π` is optimal for
`canonicalQAPCBOP I`. -/
theorem isOptimalCBOP_canonicalQAPCBOP_iff {n : ℕ} (I : QAPInstance n)
    (π : Equiv.Perm (Fin n)) :
    IsOptimalCBOP (canonicalQAPCBOP I) (permToAssignment π) ↔ IsOptimalQAP I π := by
  constructor
  · rintro ⟨_, hmax⟩ σ
    have hle := hmax (permToAssignment σ) (permToAssignment_mem_canonicalQAPCBOP I σ)
    rw [canonicalQAPCBOP_weight_perm, canonicalQAPCBOP_weight_perm] at hle
    linarith
  · intro hopt
    refine ⟨permToAssignment_mem_canonicalQAPCBOP I π, fun y hy ↦ ?_⟩
    obtain ⟨σ, rfl, _⟩ := exists_perm_of_mem_canonicalQAPCBOP hy
    rw [canonicalQAPCBOP_weight_perm, canonicalQAPCBOP_weight_perm]
    linarith [hopt σ]

end Papers.arxiv_2505_00182

end
