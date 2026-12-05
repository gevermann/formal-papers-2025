module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angikar Ghosal, Andreas Karrenbauer,
   "Engineering Insights into Biclique Partitions and Fractional Binary Ranks of Matrices",
   arXiv:2502.06730, https://arxiv.org/abs/2502.06730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06730.DominoBase

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry Group, Orbit Counting, and Symmetrization for `D^{\otimes k}`

Develops the full automorphism group `DomSym k = Perm (Fin k) × (Fin k → Bool) × Bool` of the
`k`-th Kronecker power `D^{\otimes k}` of the Domino matrix `D` (coordinate permutations,
per-coordinate `0 ↔ 2` reflections, and optional matrix transposition), classifies its edge orbits
via the 4-tuple `(c0, c1, min c2 c3, max c2 c3)`, proves the closed-form orbit cardinality formula,
and proves the symmetrization double-counting theorem reducing fractional biclique partitions of
`D^{\otimes k}` to orbit-representative certificates (`arXiv:2502.06730`, Section 6).

## Main definitions

- `Papers.arxiv_2502_06730.DomSym`: symmetry group of `D^{\otimes k}`.
- `Papers.arxiv_2502_06730.dominoEdgeOrbit`: canonical orbit invariant `(c0, c1, a, b)`.
- `Papers.arxiv_2502_06730.dominoOrbitSize`: closed-form cardinality of each edge orbit.

## Main results

- `Papers.arxiv_2502_06730.card_dominoOrbitFiber`: exact cardinality of every edge orbit fiber
  equals `dominoOrbitSize`.
- `Papers.arxiv_2502_06730.fracBicliquePartitionNum_kroneckerPow_domino_le_of_orbit_cert`:
  symmetrization upper bound for `bp_f(D^{\otimes k})` from orbit-representative bicliques.
- `Papers.arxiv_2502_06730.nat_sum_pow_div_mod`: base-`B` digit extraction helper for fast
  kernel verification of biclique orbit histograms.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_06730

/-! ### 1. Domino Coordinate Symmetry Group `DomSym k` -/

section DominoSymmetryGroup

/-- Involution on `Fin 3` swapping `0 ↔ 2` and fixing `1` when `b = true`. -/
def flip3 (b : Bool) (x : Fin 3) : Fin 3 :=
  if b then ⟨2 - x.1, by omega⟩ else x

/-- `flip3` is an involution for every `b : Bool`. -/
theorem flip3_flip3 (b₁ b₂ : Bool) (x : Fin 3) :
    flip3 b₁ (flip3 b₂ x) = flip3 (xor b₁ b₂) x := by
  cases b₁ <;> cases b₂ <;> fin_cases x <;> decide

/-- `flip3 false` is the identity. -/
theorem flip3_false (x : Fin 3) : flip3 false x = x := by rfl

/-- `flip3` preserves entries of `dominoMatrix`. -/
theorem dominoMatrix_flip3 (b : Bool) (i j : Fin 3) :
    dominoMatrix (flip3 b i) (flip3 b j) = dominoMatrix i j := by
  cases b <;> fin_cases i <;> fin_cases j <;> simp [flip3, dominoMatrix_apply]

/-- Symmetry group `S_k ⋉ (ℤ/2)^k × (ℤ/2)` of `D^{\otimes k}`: coordinate permutation `σ`,
per-coordinate `0 ↔ 2` reflections `f`, and optional transposition `τ`. -/
abbrev DomSym (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool) × Bool

/-- Action of `(σ, f)` on vertex vectors `Fin k → Fin 3`. -/
def domVertAct {k : ℕ} (σ : Equiv.Perm (Fin k)) (f : Fin k → Bool)
    (u : Fin k → Fin 3) : Fin k → Fin 3 :=
  fun t ↦ flip3 (f t) (u (σ t))

/-- Composition in `DomSym k` matching left action on edges and bicliques. -/
def DomSym.comp {k : ℕ} (g₁ g₂ : DomSym k) : DomSym k :=
  (g₁.1.trans g₂.1, fun t ↦ xor (g₁.2.1 t) (g₂.2.1 (g₁.1 t)), xor g₁.2.2 g₂.2.2)

/-- Inverse in `DomSym k`. -/
def DomSym.inv {k : ℕ} (g : DomSym k) : DomSym k :=
  (g.1.symm, fun t ↦ g.2.1 (g.1.symm t), g.2.2)

/-- Identity element of `DomSym k`. -/
def DomSym.idSym (k : ℕ) : DomSym k :=
  (Equiv.refl (Fin k), fun _ ↦ false, false)

/-- Action of `g : DomSym k` on a pair of vertex vectors `(u, v)`. -/
def DomSym.actPair {k : ℕ} (g : DomSym k) (p : (Fin k → Fin 3) × (Fin k → Fin 3)) :
    (Fin k → Fin 3) × (Fin k → Fin 3) :=
  let u' := domVertAct g.1 g.2.1 p.1
  let v' := domVertAct g.1 g.2.1 p.2
  if g.2.2 then (v', u') else (u', v')

private theorem domVertAct_comp {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin k)) (f₁ f₂ : Fin k → Bool)
    (u : Fin k → Fin 3) :
    domVertAct σ₁ f₁ (domVertAct σ₂ f₂ u) =
      domVertAct (σ₁.trans σ₂) (fun t ↦ xor (f₁ t) (f₂ (σ₁ t))) u := by
  funext t
  simp only [domVertAct, Equiv.trans_apply, flip3_flip3]

private theorem domVertAct_id {k : ℕ} (u : Fin k → Fin 3) :
    domVertAct (Equiv.refl (Fin k)) (fun _ ↦ false) u = u := by
  funext t
  rfl

private theorem domVertAct_inv_left {k : ℕ} (σ : Equiv.Perm (Fin k)) (f : Fin k → Bool)
    (u : Fin k → Fin 3) :
    domVertAct σ.symm (fun t ↦ f (σ.symm t)) (domVertAct σ f u) = u := by
  funext t
  simp only [domVertAct, Equiv.apply_symm_apply, flip3_flip3, Bool.xor_self, flip3_false]

private theorem domVertAct_inv_right {k : ℕ} (σ : Equiv.Perm (Fin k)) (f : Fin k → Bool)
    (u : Fin k → Fin 3) :
    domVertAct σ f (domVertAct σ.symm (fun t ↦ f (σ.symm t)) u) = u := by
  funext t
  simp only [domVertAct, Equiv.symm_apply_apply, flip3_flip3, Bool.xor_self, flip3_false]

/-- `DomSym.actPair` is a left action under `DomSym.comp`. -/
theorem DomSym.actPair_comp {k : ℕ} (g₁ g₂ : DomSym k)
    (p : (Fin k → Fin 3) × (Fin k → Fin 3)) :
    DomSym.actPair (DomSym.comp g₁ g₂) p = DomSym.actPair g₁ (DomSym.actPair g₂ p) := by
  rcases g₁ with ⟨σ₁, f₁, τ₁⟩
  rcases g₂ with ⟨σ₂, f₂, τ₂⟩
  cases τ₁ <;> cases τ₂ <;> simp [DomSym.actPair, DomSym.comp, domVertAct_comp]

/-- `DomSym.actPair` for `inv g` is a left inverse to `actPair g`. -/
theorem DomSym.actPair_inv_left {k : ℕ} (g : DomSym k)
    (p : (Fin k → Fin 3) × (Fin k → Fin 3)) :
    DomSym.actPair (DomSym.inv g) (DomSym.actPair g p) = p := by
  rcases g with ⟨σ, f, τ⟩
  rcases p with ⟨u, v⟩
  cases τ <;> simp [DomSym.actPair, DomSym.inv, domVertAct_inv_left]

/-- `DomSym.actPair` for `inv g` is a right inverse to `actPair g`. -/
theorem DomSym.actPair_inv_right {k : ℕ} (g : DomSym k)
    (p : (Fin k → Fin 3) × (Fin k → Fin 3)) :
    DomSym.actPair g (DomSym.actPair (DomSym.inv g) p) = p := by
  rcases g with ⟨σ, f, τ⟩
  rcases p with ⟨u, v⟩
  cases τ <;> simp [DomSym.actPair, DomSym.inv, domVertAct_inv_right]

/-- Left multiplication by `h` in `DomSym k` is a bijection. -/
def DomSym.mulLeftEquiv {k : ℕ} (h : DomSym k) : DomSym k ≃ DomSym k where
  toFun g := DomSym.comp h g
  invFun g := DomSym.comp (DomSym.inv h) g
  left_inv g := by
    rcases h with ⟨σ, f, τ⟩
    rcases g with ⟨σ', f', τ'⟩
    ext t
    · simp [DomSym.comp, DomSym.inv]
    · simp only [DomSym.comp, DomSym.inv, Equiv.apply_symm_apply]
      cases f (σ.symm t) <;> cases f' t <;> rfl
    · simp only [DomSym.comp, DomSym.inv]
      cases τ <;> cases τ' <;> rfl
  right_inv g := by
    rcases h with ⟨σ, f, τ⟩
    rcases g with ⟨σ', f', τ'⟩
    ext t
    · simp [DomSym.comp, DomSym.inv]
    · simp only [DomSym.comp, DomSym.inv, Equiv.symm_apply_apply]
      cases f t <;> cases f' t <;> rfl
    · simp only [DomSym.comp, DomSym.inv]
      cases τ <;> cases τ' <;> rfl

/-- `DomSym.actPair` preserves entries of `kroneckerPow dominoMatrix k`. -/
theorem kroneckerPow_domino_actPair {k : ℕ} (g : DomSym k)
    (p : (Fin k → Fin 3) × (Fin k → Fin 3)) :
    kroneckerPow dominoMatrix k (DomSym.actPair g p).1 (DomSym.actPair g p).2 =
      kroneckerPow dominoMatrix k p.1 p.2 := by
  rcases g with ⟨σ, f, τ⟩
  rcases p with ⟨u, v⟩
  have hbase : kroneckerPow dominoMatrix k (domVertAct σ f u) (domVertAct σ f v) =
      kroneckerPow dominoMatrix k u v := by
    simp only [kroneckerPow_apply, domVertAct, dominoMatrix_flip3]
    exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)
  cases τ
  · simpa [DomSym.actPair] using hbase
  · simp only [DomSym.actPair, ↓reduceIte]
    rw [← hbase]
    simp only [kroneckerPow_apply]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hT := congr_fun (congr_fun dominoMatrix_transpose (domVertAct σ f v t))
      (domVertAct σ f u t)
    simpa [Matrix.transpose_apply] using hT.symm

/-- Action of `g : DomSym k` on `MatrixEdge (kroneckerPow dominoMatrix k)`. -/
def DomSym.actEdge {k : ℕ} (g : DomSym k)
    (e : MatrixEdge (kroneckerPow dominoMatrix k)) :
    MatrixEdge (kroneckerPow dominoMatrix k) where
  row := (DomSym.actPair g (e.row, e.col)).1
  col := (DomSym.actPair g (e.row, e.col)).2
  eq_one := by
    rw [kroneckerPow_domino_actPair]
    exact e.eq_one

/-- `DomSym.actEdge g` as a bijection on `MatrixEdge (kroneckerPow dominoMatrix k)`. -/
def DomSym.actEdgeEquiv {k : ℕ} (g : DomSym k) :
    MatrixEdge (kroneckerPow dominoMatrix k) ≃ MatrixEdge (kroneckerPow dominoMatrix k) where
  toFun := DomSym.actEdge g
  invFun := DomSym.actEdge (DomSym.inv g)
  left_inv e := by
    ext t <;> simp [DomSym.actEdge, DomSym.actPair_inv_left]
  right_inv e := by
    ext t <;> simp [DomSym.actEdge, DomSym.actPair_inv_right]

/-- Action of `g : DomSym k` on a biclique `B` of `kroneckerPow dominoMatrix k`. -/
def DomSym.actBiclique {k : ℕ} (g : DomSym k)
    (B : Biclique (kroneckerPow dominoMatrix k)) :
    Biclique (kroneckerPow dominoMatrix k) :=
  let R' := B.rows.image (domVertAct g.1 g.2.1)
  let C' := B.cols.image (domVertAct g.1 g.2.1)
  if hτ : g.2.2 then
    { rows := C'
      cols := R'
      rows_nonempty := B.cols_nonempty.image _
      cols_nonempty := B.rows_nonempty.image _
      all_ones := by
        intro u hu v hv
        obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hv
        have h := kroneckerPow_domino_actPair g (u₀, v₀)
        simp only [DomSym.actPair, hτ, ↓reduceIte] at h
        rw [h]
        exact B.all_ones hu₀ hv₀ }
  else
    { rows := R'
      cols := C'
      rows_nonempty := B.rows_nonempty.image _
      cols_nonempty := B.cols_nonempty.image _
      all_ones := by
        intro u hu v hv
        obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
        have h := kroneckerPow_domino_actPair g (u₀, v₀)
        simp only [DomSym.actPair, hτ, Bool.false_eq_true, ↓reduceIte] at h
        rw [h]
        exact B.all_ones hu₀ hv₀ }

/-- Equivariance of biclique containment under `DomSym.actBiclique`. -/
theorem DomSym.contains_actBiclique_iff {k : ℕ} (g : DomSym k)
    (B : Biclique (kroneckerPow dominoMatrix k)) (u v : Fin k → Fin 3) :
    (DomSym.actBiclique g B).Contains u v ↔
      B.Contains (DomSym.actPair (DomSym.inv g) (u, v)).1
        (DomSym.actPair (DomSym.inv g) (u, v)).2 := by
  rcases g with ⟨σ, f, τ⟩
  have hinv_u : ∀ x, domVertAct σ f x = u ↔ x = domVertAct σ.symm (fun t ↦ f (σ.symm t)) u :=
    fun x ↦ ⟨fun hx ↦ by rw [← hx, domVertAct_inv_left],
      fun hx ↦ by rw [hx, domVertAct_inv_right]⟩
  have hinv_v : ∀ y, domVertAct σ f y = v ↔ y = domVertAct σ.symm (fun t ↦ f (σ.symm t)) v :=
    fun y ↦ ⟨fun hy ↦ by rw [← hy, domVertAct_inv_left],
      fun hy ↦ by rw [hy, domVertAct_inv_right]⟩
  cases τ
  · simp only [DomSym.actBiclique, Bool.false_eq_true, ↓reduceDIte, Biclique.contains_iff,
      Finset.mem_image, DomSym.actPair, DomSym.inv, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩
      rw [(hinv_u x).mp hxu] at hx
      rw [(hinv_v y).mp hyv] at hy
      exact ⟨hx, hy⟩
    · rintro ⟨hu, hv⟩
      exact ⟨⟨_, hu, (hinv_u _).mpr rfl⟩, ⟨_, hv, (hinv_v _).mpr rfl⟩⟩
  · simp only [DomSym.actBiclique, ↓reduceDIte, Biclique.contains_iff,
      Finset.mem_image, DomSym.actPair, DomSym.inv, ↓reduceIte]
    constructor
    · rintro ⟨⟨y, hy, hyu⟩, ⟨x, hx, hxv⟩⟩
      rw [(hinv_u y).mp hyu] at hy
      rw [(hinv_v x).mp hxv] at hx
      exact ⟨hx, hy⟩
    · rintro ⟨hv, hu⟩
      exact ⟨⟨_, hu, (hinv_u _).mpr rfl⟩, ⟨_, hv, (hinv_v _).mpr rfl⟩⟩

end DominoSymmetryGroup

/-! ### 2. Edge Orbit Invariant, Transitivity, and Closed-Form Orbit Sizes -/

section DominoOrbits

/-- Classifies each single-coordinate pair `(a, b) : Fin 3 × Fin 3` into one of `4` edge types:
`0` for `(1, 1)`, `1` for `(0, 0)` or `(2, 2)`, `2` for `(0, 1)` or `(2, 1)`, and
`3` for `(1, 0)` or `(1, 2)` (with non-edges mapped to `3`). -/
def dominoCoordType (a b : Fin 3) : Fin 4 :=
  if a = 1 ∧ b = 1 then 0
  else if (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 2) then 1
  else if b = 1 then 2
  else 3

/-- Ordered 4-tuple of coordinate type counts `(c0, c1, c2, c3)` for `(u, v)`. -/
def dominoOrderedCounts (k : ℕ) (u v : Fin k → Fin 3) : ℕ × ℕ × ℕ × ℕ :=
  ( (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 0).card,
    (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 1).card,
    (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 2).card,
    (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 3).card )

/-- Canonical `DomSym k`-invariant orbit signature `(c0, c1, min c2 c3, max c2 c3)` of an edge
`(u, v)` of `D^{\otimes k}`. -/
def dominoEdgeOrbit (k : ℕ) (u v : Fin k → Fin 3) : ℕ × ℕ × ℕ × ℕ :=
  let c := dominoOrderedCounts k u v
  (c.1, c.2.1, min c.2.2.1 c.2.2.2, max c.2.2.1 c.2.2.2)

/-- Closed-form cardinality of the edge orbit with signature `(c0, c1, a, b)` in `D^{\otimes k}`. -/
def dominoOrbitSize (k c0 c1 a b : ℕ) : ℕ :=
  Nat.choose k c0 * Nat.choose (k - c0) c1 * Nat.choose (k - c0 - c1) a *
    2 ^ (c1 + a + b) * (if a < b then 2 else 1)

private theorem dominoCoordType_flip3 (b : Bool) (i j : Fin 3) :
    dominoCoordType (flip3 b i) (flip3 b j) = dominoCoordType i j := by
  cases b <;> fin_cases i <;> fin_cases j <;> decide

private theorem dominoCoordType_swap {i j : Fin 3} (hij : dominoMatrix i j = 1) :
    dominoCoordType j i =
      match dominoCoordType i j with
      | 0 => 0
      | 1 => 1
      | 2 => 3
      | 3 => 2 := by
  fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply, dominoCoordType] at hij ⊢

/-- `DomSym.actEdge` preserves `dominoEdgeOrbit`. -/
theorem dominoEdgeOrbit_actEdge {k : ℕ} (g : DomSym k)
    (e : MatrixEdge (kroneckerPow dominoMatrix k)) :
    dominoEdgeOrbit k (DomSym.actEdge g e).row (DomSym.actEdge g e).col =
      dominoEdgeOrbit k e.row e.col := by
  rcases g with ⟨σ, f, τ⟩
  have hperm : ∀ j : Fin 4,
      (Finset.univ.filter fun t : Fin k ↦
          dominoCoordType (domVertAct σ f e.row t) (domVertAct σ f e.col t) = j).card =
        (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (e.row t) (e.col t) = j).card := by
    intro j
    refine Finset.card_bij (fun t _ ↦ σ t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [domVertAct, dominoCoordType_flip3] using ht.2
    · intro a _ b _ h; exact σ.injective h
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨σ.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply t⟩
      simpa [domVertAct, dominoCoordType_flip3] using ht.2
  have hswap_cnt : ∀ (u v : Fin k → Fin 3),
      (∀ t, dominoMatrix (u t) (v t) = 1) →
      dominoOrderedCounts k v u =
        let c := dominoOrderedCounts k u v
        (c.1, c.2.1, c.2.2.2, c.2.2.1) := by
    intro u v huv
    simp only [dominoOrderedCounts, Prod.mk.injEq]
    refine ⟨congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_),
      congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_),
      congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_),
      congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_)⟩ <;>
    · rw [dominoCoordType_swap (huv t)]
      generalize dominoCoordType (u t) (v t) = x
      fin_cases x <;> decide
  have huv : ∀ t : Fin k, dominoMatrix (domVertAct σ f e.row t) (domVertAct σ f e.col t) = 1 := by
    intro t
    have h1 := (kroneckerPow_eq_one_iff dominoMatrix_isZeroOne k e.row e.col).mp e.eq_one (σ t)
    simpa [domVertAct, dominoMatrix_flip3] using h1
  cases τ
  · simp only [dominoEdgeOrbit, dominoOrderedCounts, DomSym.actEdge, DomSym.actPair,
      Bool.false_eq_true, ↓reduceIte, hperm]
  · simp only [dominoEdgeOrbit, DomSym.actEdge, DomSym.actPair, ↓reduceIte]
    rw [hswap_cnt _ _ huv]
    simp only [dominoOrderedCounts, hperm, min_comm, max_comm]

private theorem dominoEdge_canonical_flip (a b : Fin 3) (hab : dominoMatrix a b = 1) :
    ∃ fl : Bool,
      (flip3 fl a, flip3 fl b) =
        match dominoCoordType a b with
        | 0 => (1, 1)
        | 1 => (0, 0)
        | 2 => (0, 1)
        | 3 => (1, 0) := by
  fin_cases a <;> fin_cases b
  · exact ⟨false, by decide⟩
  · exact ⟨false, by decide⟩
  · simp [dominoMatrix_apply] at hab
  · exact ⟨false, by decide⟩
  · exact ⟨false, by decide⟩
  · exact ⟨true, by decide⟩
  · simp [dominoMatrix_apply] at hab
  · exact ⟨true, by decide⟩
  · exact ⟨true, by decide⟩

/-- **Orbit transitivity**: any two edges of `D^{\otimes k}` with the same `dominoEdgeOrbit`
are related by an element of `DomSym k`. -/
theorem DomSym.exists_actEdge_eq {k : ℕ}
    (e₁ e₂ : MatrixEdge (kroneckerPow dominoMatrix k))
    (horb : dominoEdgeOrbit k e₁.row e₁.col = dominoEdgeOrbit k e₂.row e₂.col) :
    ∃ g : DomSym k, DomSym.actEdge g e₁ = e₂ := by
  classical
  -- Step 1: Normalize each edge so `c2 ≤ c3` via optional transpose, then flip each coordinate
  -- into its unique canonical representative `(1,1), (0,0), (0,1), (1,0)`.
  have hnorm : ∀ e : MatrixEdge (kroneckerPow dominoMatrix k),
      ∃ g : DomSym k,
        (∀ t : Fin k,
          ((DomSym.actEdge g e).row t, (DomSym.actEdge g e).col t) =
            match dominoCoordType ((DomSym.actEdge g e).row t) ((DomSym.actEdge g e).col t) with
            | 0 => (1, 1)
            | 1 => (0, 0)
            | 2 => (0, 1)
            | 3 => (1, 0)) ∧
        dominoOrderedCounts k (DomSym.actEdge g e).row (DomSym.actEdge g e).col =
          dominoEdgeOrbit k e.row e.col := by
    intro e
    let c := dominoOrderedCounts k e.row e.col
    let τ : Bool := decide (c.2.2.2 < c.2.2.1)
    let g₁ : DomSym k := (Equiv.refl (Fin k), fun _ ↦ false, τ)
    let e' := DomSym.actEdge g₁ e
    have he'_ord : dominoOrderedCounts k e'.row e'.col = dominoEdgeOrbit k e.row e.col := by
      have huv : ∀ t : Fin k, dominoMatrix (e.row t) (e.col t) = 1 :=
        (kroneckerPow_eq_one_iff dominoMatrix_isZeroOne k e.row e.col).mp e.eq_one
      have hswap_cnt : dominoOrderedCounts k e.col e.row = (c.1, c.2.1, c.2.2.2, c.2.2.1) := by
        simp only [dominoOrderedCounts, c, Prod.mk.injEq]
        refine ⟨congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_),
          congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_),
          congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_),
          congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_)⟩ <;>
        · rw [dominoCoordType_swap (huv t)]
          generalize dominoCoordType (e.row t) (e.col t) = x
          fin_cases x <;> decide
      by_cases hlt : c.2.2.2 < c.2.2.1
      · have hτ : τ = true := decide_eq_true hlt
        have he'row : e'.row = e.col := by
          funext t; simp [e', g₁, hτ, DomSym.actEdge, DomSym.actPair, domVertAct_id]
        have he'col : e'.col = e.row := by
          funext t; simp [e', g₁, hτ, DomSym.actEdge, DomSym.actPair, domVertAct_id]
        rw [he'row, he'col, hswap_cnt]
        simp only [dominoEdgeOrbit, c, min_eq_right hlt.le, max_eq_left hlt.le]
      · have hτ : τ = false := decide_eq_false hlt
        have hle : c.2.2.1 ≤ c.2.2.2 := Nat.le_of_not_lt hlt
        have he'row : e'.row = e.row := by
          funext t; simp [e', g₁, hτ, DomSym.actEdge, DomSym.actPair, domVertAct_id]
        have he'col : e'.col = e.col := by
          funext t; simp [e', g₁, hτ, DomSym.actEdge, DomSym.actPair, domVertAct_id]
        rw [he'row, he'col]
        simp only [dominoEdgeOrbit, c, min_eq_left hle, max_eq_right hle]
    have he'_1 : ∀ t, dominoMatrix (e'.row t) (e'.col t) = 1 :=
      (kroneckerPow_eq_one_iff dominoMatrix_isZeroOne k e'.row e'.col).mp e'.eq_one
    choose f hf using fun t ↦ dominoEdge_canonical_flip (e'.row t) (e'.col t) (he'_1 t)
    let g₂ : DomSym k := (Equiv.refl (Fin k), f, false)
    refine ⟨DomSym.comp g₂ g₁, fun t ↦ ?_, ?_⟩
    · have hact : DomSym.actEdge (DomSym.comp g₂ g₁) e = DomSym.actEdge g₂ e' := by
        ext s <;> simp [DomSym.actEdge, DomSym.actPair_comp, e']
      rw [hact]
      simpa [g₂, DomSym.actEdge, DomSym.actPair, domVertAct, dominoCoordType_flip3] using hf t
    · have hact : DomSym.actEdge (DomSym.comp g₂ g₁) e = DomSym.actEdge g₂ e' := by
        ext s <;> simp [DomSym.actEdge, DomSym.actPair_comp, e']
      rw [hact, ← he'_ord]
      simp only [dominoOrderedCounts, g₂, DomSym.actEdge, DomSym.actPair, Bool.false_eq_true,
        ↓reduceIte, domVertAct, Equiv.refl_apply, dominoCoordType_flip3]
  obtain ⟨g₁, hcan₁, hord₁⟩ := hnorm e₁
  obtain ⟨g₂, hcan₂, hord₂⟩ := hnorm e₂
  set a₁ := DomSym.actEdge g₁ e₁
  set a₂ := DomSym.actEdge g₂ e₂
  have hord_eq : dominoOrderedCounts k a₁.row a₁.col = dominoOrderedCounts k a₂.row a₂.col :=
    hord₁.trans (horb.trans hord₂.symm)
  -- Step 2: Build a permutation `σ` matching the 4 coordinate-type fibers of `a₂` to `a₁`.
  have hcard_eq : ∀ j : Fin 4,
      Fintype.card {t : Fin k // dominoCoordType (a₂.row t) (a₂.col t) = j} =
        Fintype.card {t : Fin k // dominoCoordType (a₁.row t) (a₁.col t) = j} := by
    intro j
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [dominoOrderedCounts, Prod.mk.injEq] at hord_eq
    fin_cases j
    · exact hord_eq.1.symm
    · exact hord_eq.2.1.symm
    · exact hord_eq.2.2.1.symm
    · exact hord_eq.2.2.2.symm
  let fibEquiv : ∀ j : Fin 4,
      {t : Fin k // dominoCoordType (a₂.row t) (a₂.col t) = j} ≃
        {t : Fin k // dominoCoordType (a₁.row t) (a₁.col t) = j} :=
    fun j ↦ Fintype.equivOfCardEq (hcard_eq j)
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sigmaFiberEquiv (fun t ↦ dominoCoordType (a₂.row t) (a₂.col t))).symm.trans
      ((Equiv.sigmaCongrRight fibEquiv).trans
        (Equiv.sigmaFiberEquiv (fun t ↦ dominoCoordType (a₁.row t) (a₁.col t))))
  have hσ_type : ∀ t : Fin k,
      dominoCoordType (a₁.row (σ t)) (a₁.col (σ t)) =
        dominoCoordType (a₂.row t) (a₂.col t) := by
    intro t
    exact (fibEquiv (dominoCoordType (a₂.row t) (a₂.col t)) ⟨t, rfl⟩).2
  let gσ : DomSym k := (σ, fun _ ↦ false, false)
  have hσ_eq : DomSym.actEdge gσ a₁ = a₂ := by
    have hpair : ∀ t : Fin k, (a₁.row (σ t), a₁.col (σ t)) = (a₂.row t, a₂.col t) := fun t ↦ by
      rw [hcan₁ (σ t), hcan₂ t, hσ_type t]
    apply MatrixEdge.ext
    · funext t
      simpa [gσ, DomSym.actEdge, DomSym.actPair, domVertAct, flip3_false] using
        congrArg Prod.fst (hpair t)
    · funext t
      simpa [gσ, DomSym.actEdge, DomSym.actPair, domVertAct, flip3_false] using
        congrArg Prod.snd (hpair t)
  refine ⟨DomSym.comp (DomSym.inv g₂) (DomSym.comp gσ g₁), ?_⟩
  ext t <;>
  · simp only [DomSym.actEdge, DomSym.actPair_comp]
    have h1 : DomSym.actPair gσ (DomSym.actPair g₁ (e₁.row, e₁.col)) =
        DomSym.actPair g₂ (e₂.row, e₂.col) := by
      have hr := congrArg MatrixEdge.row hσ_eq
      have hc := congrArg MatrixEdge.col hσ_eq
      exact Prod.ext hr hc
    rw [h1, DomSym.actPair_inv_left]

private def domEdgeEquivSigma :
    MatrixEdge dominoMatrix ≃ (t : Fin 4) × Fin (if t = 0 then 1 else 2) where
  toFun e :=
    if e.row = 1 ∧ e.col = 1 then ⟨0, 0⟩
    else if e.row = 0 ∧ e.col = 0 then ⟨1, 0⟩
    else if e.row = 2 ∧ e.col = 2 then ⟨1, 1⟩
    else if e.row = 0 ∧ e.col = 1 then ⟨2, 0⟩
    else if e.row = 2 ∧ e.col = 1 then ⟨2, 1⟩
    else if e.row = 1 ∧ e.col = 0 then ⟨3, 0⟩
    else ⟨3, 1⟩
  invFun x :=
    match x with
    | ⟨0, _⟩ => ⟨1, 1, by simp [dominoMatrix_apply]⟩
    | ⟨1, ⟨0, _⟩⟩ => ⟨0, 0, by simp [dominoMatrix_apply]⟩
    | ⟨1, ⟨1, _⟩⟩ => ⟨2, 2, by simp [dominoMatrix_apply]⟩
    | ⟨2, ⟨0, _⟩⟩ => ⟨0, 1, by simp [dominoMatrix_apply]⟩
    | ⟨2, ⟨1, _⟩⟩ => ⟨2, 1, by simp [dominoMatrix_apply]⟩
    | ⟨3, ⟨0, _⟩⟩ => ⟨1, 0, by simp [dominoMatrix_apply]⟩
    | ⟨3, ⟨1, _⟩⟩ => ⟨1, 2, by simp [dominoMatrix_apply]⟩
  left_inv e := by
    rcases e with ⟨i, j, hij⟩
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; simp [dominoMatrix_apply] at hij)
  right_inv x := by
    rcases x with ⟨t, b⟩
    fin_cases t <;> fin_cases b <;> rfl

private theorem domEdgeEquivSigma_fst (e : MatrixEdge dominoMatrix) :
    (domEdgeEquivSigma e).1 = dominoCoordType e.row e.col := by
  rcases e with ⟨i, j, hij⟩
  fin_cases i <;> fin_cases j <;>
    simp [dominoMatrix_apply, domEdgeEquivSigma, dominoCoordType] at hij ⊢

private theorem card_typeVec_ordered (k c0 c1 c2 c3 : ℕ) (hsum : c0 + c1 + c2 + c3 = k) :
    (Finset.univ.filter fun f : Fin k → Fin 4 ↦
      (Finset.univ.filter (f · = 0)).card = c0 ∧
      (Finset.univ.filter (f · = 1)).card = c1 ∧
      (Finset.univ.filter (f · = 2)).card = c2 ∧
      (Finset.univ.filter (f · = 3)).card = c3).card =
    Nat.choose k c0 * Nat.choose (k - c0) c1 * Nat.choose (k - c0 - c1) c2 := by
  classical
  let T : Finset ((A0 : Finset (Fin k)) × (A1 : Finset (Fin k)) × Finset (Fin k)) :=
    (Finset.univ.powersetCard c0).sigma fun A0 ↦
      (A0ᶜ.powersetCard c1).sigma fun A1 ↦
        (A0 ∪ A1)ᶜ.powersetCard c2
  have hT_card : T.card =
      Nat.choose k c0 * Nat.choose (k - c0) c1 * Nat.choose (k - c0 - c1) c2 := by
    simp only [T, Finset.card_sigma]
    have hinner : ∀ A0 ∈ (Finset.univ : Finset (Fin k)).powersetCard c0,
        ∑ A1 ∈ A0ᶜ.powersetCard c1, ((A0 ∪ A1)ᶜ.powersetCard c2).card =
          Nat.choose (k - c0) c1 * Nat.choose (k - c0 - c1) c2 := by
      intro A0 hA0
      have hA0c : A0.card = c0 := (Finset.mem_powersetCard.mp hA0).2
      have hinner2 : ∀ A1 ∈ A0ᶜ.powersetCard c1,
          ((A0 ∪ A1)ᶜ.powersetCard c2).card = Nat.choose (k - c0 - c1) c2 := by
        intro A1 hA1
        rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
        have hsub : A1 ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hA1).1
        have hdisj : Disjoint A0 A1 := Finset.disjoint_right.mpr fun x hx ↦
          Finset.mem_compl.mp (hsub hx)
        rw [Finset.card_union_of_disjoint hdisj, hA0c, (Finset.mem_powersetCard.mp hA1).2,
          Nat.sub_add_eq]
      rw [Finset.sum_congr rfl hinner2, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_compl, Fintype.card_fin, hA0c, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  rw [← hT_card]
  refine Finset.card_bij
    (fun f _ ↦ ⟨Finset.univ.filter (f · = 0), Finset.univ.filter (f · = 1),
      Finset.univ.filter (f · = 2)⟩) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf
    simp only [T, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨hf.2.1, ⟨fun x hx ↦ ?_, hf.2.2.1⟩, ⟨fun x hx ↦ ?_, hf.2.2.2.1⟩⟩
    · rw [Finset.mem_filter] at hx
      rw [Finset.mem_compl, Finset.mem_filter]
      intro h0
      exact absurd (hx.2.symm.trans h0.2) (by decide)
    · rw [Finset.mem_filter] at hx
      rw [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rintro (h0 | h1)
      · exact absurd (hx.2.symm.trans h0.2) (by decide)
      · exact absurd (hx.2.symm.trans h1.2) (by decide)
  · intro f₁ _ f₂ _ heq
    have h0 : Finset.univ.filter (f₁ · = 0) = Finset.univ.filter (f₂ · = 0) :=
      congrArg Sigma.fst heq
    have h1 : Finset.univ.filter (f₁ · = 1) = Finset.univ.filter (f₂ · = 1) :=
      congrArg (fun x ↦ x.2.1) heq
    have h2 : Finset.univ.filter (f₁ · = 2) = Finset.univ.filter (f₂ · = 2) :=
      congrArg (fun x ↦ x.2.2) heq
    funext t
    have m0 : f₁ t = 0 ↔ f₂ t = 0 := by
      simpa using Finset.ext_iff.mp h0 t
    have m1 : f₁ t = 1 ↔ f₂ t = 1 := by
      simpa using Finset.ext_iff.mp h1 t
    have m2 : f₁ t = 2 ↔ f₂ t = 2 := by
      simpa using Finset.ext_iff.mp h2 t
    generalize hf1 : f₁ t = a at m0 m1 m2 ⊢
    generalize hf2 : f₂ t = b at m0 m1 m2 ⊢
    fin_cases a <;> fin_cases b <;> simp at m0 m1 m2 ⊢
  · intro x hx
    rcases x with ⟨A0, A1, A2⟩
    simp only [T, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hx
    rcases hx with ⟨hA0c, ⟨hA1sub, hA1c⟩, ⟨hA2sub, hA2c⟩⟩
    let f : Fin k → Fin 4 := fun t ↦
      if t ∈ A0 then 0 else if t ∈ A1 then 1 else if t ∈ A2 then 2 else 3
    have hf0 : Finset.univ.filter (f · = 0) = A0 := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      by_cases h0 : t ∈ A0
      · simp [h0]
      · by_cases h1 : t ∈ A1
        · simp [h0, h1]
        · by_cases h2 : t ∈ A2 <;> simp [h0, h1, h2]
    have hf1 : Finset.univ.filter (f · = 1) = A1 := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      by_cases h1 : t ∈ A1
      · have h0 : t ∉ A0 := Finset.mem_compl.mp (hA1sub h1)
        simp [h0, h1]
      · by_cases h0 : t ∈ A0
        · simp [h0, h1]
        · by_cases h2 : t ∈ A2 <;> simp [h0, h1, h2]
    have hf2 : Finset.univ.filter (f · = 2) = A2 := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      by_cases h2 : t ∈ A2
      · have h01 : t ∉ A0 ∪ A1 := Finset.mem_compl.mp (hA2sub h2)
        rw [Finset.mem_union, not_or] at h01
        simp [h01.1, h01.2, h2]
      · by_cases h0 : t ∈ A0
        · simp [h0, h2]
        · by_cases h1 : t ∈ A1 <;> simp [h0, h1, h2]
    have hf3 : Finset.univ.filter (f · = 3) = (A0 ∪ A1 ∪ A2)ᶜ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_union,
        not_or, f]
      by_cases h0 : t ∈ A0
      · simp [h0]
      · by_cases h1 : t ∈ A1
        · simp [h0, h1]
        · by_cases h2 : t ∈ A2 <;> simp [h0, h1, h2]
    have hdisj01 : Disjoint A0 A1 :=
      Finset.disjoint_right.mpr fun t ht ↦ Finset.mem_compl.mp (hA1sub ht)
    have hdisj012 : Disjoint (A0 ∪ A1) A2 :=
      Finset.disjoint_right.mpr fun t ht ↦ Finset.mem_compl.mp (hA2sub ht)
    have hf3c : (Finset.univ.filter (f · = 3)).card = c3 := by
      rw [hf3, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj012,
        Finset.card_union_of_disjoint hdisj01, hA0c, hA1c, hA2c]
      omega
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, hf3c⟩, ?_⟩
    · rw [hf0, hA0c]
    · rw [hf1, hA1c]
    · rw [hf2, hA2c]
    · simp only [hf0, hf1, hf2]

private theorem card_edges_ordered (k c0 c1 c2 c3 : ℕ) (hsum : c0 + c1 + c2 + c3 = k)
    [Fintype (MatrixEdge (kroneckerPow dominoMatrix k))] :
    (Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
      dominoOrderedCounts k e.row e.col = (c0, c1, c2, c3)).card =
    Nat.choose k c0 * Nat.choose (k - c0) c1 * Nat.choose (k - c0 - c1) c2 *
      2 ^ (c1 + c2 + c3) := by
  classical
  let eAll : MatrixEdge (kroneckerPow dominoMatrix k) ≃
      (f : Fin k → Fin 4) × (∀ t : Fin k, Fin (if f t = 0 then 1 else 2)) :=
    { toFun := fun e ↦
        ⟨fun t ↦ (domEdgeEquivSigma ⟨e.row t, e.col t,
            (kroneckerPow_eq_one_iff dominoMatrix_isZeroOne k e.row e.col).mp e.eq_one t⟩).1,
         fun t ↦ (domEdgeEquivSigma ⟨e.row t, e.col t,
            (kroneckerPow_eq_one_iff dominoMatrix_isZeroOne k e.row e.col).mp e.eq_one t⟩).2⟩
      invFun := fun ⟨f, b⟩ ↦
        ⟨fun t ↦ (domEdgeEquivSigma.symm ⟨f t, b t⟩).row,
         fun t ↦ (domEdgeEquivSigma.symm ⟨f t, b t⟩).col,
         (kroneckerPow_eq_one_iff dominoMatrix_isZeroOne k _ _).mpr
           fun t ↦ (domEdgeEquivSigma.symm ⟨f t, b t⟩).eq_one⟩
      left_inv := fun e ↦ by
        apply MatrixEdge.ext
        · funext t
          exact congrArg MatrixEdge.row (domEdgeEquivSigma.symm_apply_apply _)
        · funext t
          exact congrArg MatrixEdge.col (domEdgeEquivSigma.symm_apply_apply _)
      right_inv := fun ⟨f, b⟩ ↦ by
        have hstep : ∀ t, domEdgeEquivSigma (domEdgeEquivSigma.symm ⟨f t, b t⟩) = ⟨f t, b t⟩ :=
          fun t ↦ domEdgeEquivSigma.apply_symm_apply _
        have hfst_eq : (fun t ↦ (domEdgeEquivSigma (domEdgeEquivSigma.symm ⟨f t, b t⟩)).1) = f :=
          funext fun t ↦ congrArg Sigma.fst (hstep t)
        refine Sigma.ext hfst_eq ?_
        refine Function.hfunext rfl fun t₁ t₂ ht ↦ ?_
        subst ht
        exact (Sigma.ext_iff.mp (hstep t₁)).2 }
  have hfst : ∀ e t, (eAll e).1 t = dominoCoordType (e.row t) (e.col t) := fun e t ↦
    domEdgeEquivSigma_fst _
  let F : Finset (Fin k → Fin 4) := Finset.univ.filter fun f ↦
    (Finset.univ.filter (f · = 0)).card = c0 ∧
    (Finset.univ.filter (f · = 1)).card = c1 ∧
    (Finset.univ.filter (f · = 2)).card = c2 ∧
    (Finset.univ.filter (f · = 3)).card = c3
  let S : Finset ((f : Fin k → Fin 4) × (∀ t : Fin k, Fin (if f t = 0 then 1 else 2))) :=
    F.sigma fun _ ↦ Finset.univ
  have hcard_S : S.card =
      Nat.choose k c0 * Nat.choose (k - c0) c1 * Nat.choose (k - c0 - c1) c2 *
        2 ^ (c1 + c2 + c3) := by
    rw [Finset.card_sigma]
    have hfib : ∀ f ∈ F,
        (Finset.univ : Finset (∀ t : Fin k, Fin (if f t = 0 then 1 else 2))).card =
          2 ^ (c1 + c2 + c3) := by
      intro f hf
      rw [Finset.card_univ, Fintype.card_pi]
      simp only [Fintype.card_fin]
      have hprod : ∏ t : Fin k, (if f t = 0 then 1 else 2) =
          ∏ _t ∈ Finset.univ.filter (fun t : Fin k ↦ f t ≠ 0), 2 := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        by_cases h0 : f t = 0 <;> simp [h0]
      rw [hprod, Finset.prod_const]
      congr 1
      have hfc0 : (Finset.univ.filter (f · = 0)).card = c0 := (Finset.mem_filter.mp hf).2.1
      have hcompl : Finset.univ.filter (fun t : Fin k ↦ f t ≠ 0) =
          (Finset.univ.filter (fun t : Fin k ↦ f t = 0))ᶜ := by
        ext t; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin, hfc0]
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      card_typeVec_ordered k c0 c1 c2 c3 hsum]
  rw [← hcard_S]
  refine Finset.card_bij (fun e _ ↦ eAll e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    simp only [S, F, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcnt := he.2
    simp only [dominoOrderedCounts, Prod.mk.injEq] at hcnt
    simpa [hfst] using hcnt
  · intro e₁ _ e₂ _ h; exact eAll.injective h
  · intro x hx
    refine ⟨eAll.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eAll.apply_symm_apply x⟩
    simp only [S, F, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hEq : (eAll (eAll.symm x)).1 = x.1 := congrArg Sigma.fst (eAll.apply_symm_apply x)
    simp only [dominoOrderedCounts, Prod.mk.injEq]
    have hfn : ∀ t, dominoCoordType ((eAll.symm x).row t) ((eAll.symm x).col t) = x.1 t := fun t ↦
      (hfst (eAll.symm x) t).symm.trans (congr_fun hEq t)
    simpa [hfn] using hx

/-- **Closed-form cardinality of every edge orbit fiber** in `D^{\otimes k}` (`main.tex:727`):
for `c0 + c1 + a + b = k` and `a ≤ b`, the number of edges of `D^{\otimes k}` with orbit
signature `(c0, c1, a, b)` equals `dominoOrbitSize k c0 c1 a b`. -/
theorem card_dominoOrbitFiber (k c0 c1 a b : ℕ) (hsum : c0 + c1 + a + b = k) (hab : a ≤ b)
    [Fintype (MatrixEdge (kroneckerPow dominoMatrix k))] :
    (Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
      dominoEdgeOrbit k e.row e.col = (c0, c1, a, b)).card =
    dominoOrbitSize k c0 c1 a b := by
  classical
  by_cases hlt : a < b
  · have hEq :
        (Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
          dominoEdgeOrbit k e.row e.col = (c0, c1, a, b)) =
        (Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
          dominoOrderedCounts k e.row e.col = (c0, c1, a, b)) ∪
        (Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
          dominoOrderedCounts k e.row e.col = (c0, c1, b, a)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, dominoEdgeOrbit,
        Prod.mk.injEq]
      rcases dominoOrderedCounts k e.row e.col with ⟨x0, x1, x2, x3⟩
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, hmin, hmax⟩
        rcases le_total x2 x3 with hle | hle
        · left; rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax
          exact ⟨rfl, rfl, hmin, hmax⟩
        · right; rw [min_eq_right hle] at hmin; rw [max_eq_left hle] at hmax
          exact ⟨rfl, rfl, hmax, hmin⟩
      · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
        · exact ⟨rfl, rfl, min_eq_left hab, max_eq_right hab⟩
        · exact ⟨rfl, rfl, min_eq_right hab, max_eq_left hab⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
          dominoOrderedCounts k e.row e.col = (c0, c1, a, b))
        (Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
          dominoOrderedCounts k e.row e.col = (c0, c1, b, a)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      have hEq2 := h1.2.symm.trans h2.2
      simp only [Prod.mk.injEq] at hEq2
      omega
    rw [hEq, Finset.card_union_of_disjoint hdisj,
      card_edges_ordered k c0 c1 a b hsum,
      card_edges_ordered k c0 c1 b a (by omega)]
    have hch : Nat.choose (k - c0 - c1) b = Nat.choose (k - c0 - c1) a := by
      have hsub : k - c0 - c1 - a = b := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
    rw [hch, show c1 + b + a = c1 + a + b by omega]
    simp only [dominoOrbitSize, hlt, ↓reduceIte]
    ring
  · have heq : b = a := by omega
    subst b
    have hEq :
        (Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
          dominoEdgeOrbit k e.row e.col = (c0, c1, a, a)) =
        (Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
          dominoOrderedCounts k e.row e.col = (c0, c1, a, a)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dominoEdgeOrbit, Prod.mk.injEq]
      rcases dominoOrderedCounts k e.row e.col with ⟨x0, x1, x2, x3⟩
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, hmin, hmax⟩
        exact ⟨rfl, rfl, by omega, by omega⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, min_self _, max_self _⟩
    rw [hEq, card_edges_ordered k c0 c1 a a hsum]
    simp [dominoOrbitSize]

/-- Every edge of `D^{\otimes k}` has orbit counts summing to `k` with `a ≤ b`. -/
theorem dominoEdgeOrbit_valid {k : ℕ} (u v : Fin k → Fin 3) :
    let r := dominoEdgeOrbit k u v
    r.1 + r.2.1 + r.2.2.1 + r.2.2.2 = k ∧ r.2.2.1 ≤ r.2.2.2 := by
  classical
  simp only [dominoEdgeOrbit, dominoOrderedCounts]
  have hsum :
      (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 0).card +
      (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 1).card +
      (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 2).card +
      (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 3).card = k := by
    have hparts : (∑ j : Fin 4,
        (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = j).card) = k := by
      rw [← Finset.card_biUnion (fun a _ b _ hab ↦ by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_filter] at ht1 ht2
        exact hab (ht1.2.symm.trans ht2.2))]
      have huniv : Finset.univ.biUnion
          (fun j : Fin 4 ↦ Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = j) =
          Finset.univ := by
        ext t
        simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    simpa [Fin.sum_univ_four, add_assoc] using hparts
  refine ⟨?_, min_le_max⟩
  have hminmax :
      min (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 2).card
          (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 3).card +
      max (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 2).card
          (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 3).card =
      (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 2).card +
      (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 3).card :=
    min_add_max _ _
  omega

end DominoOrbits

/-! ### 3. Orbit Double-Counting and Symmetrized Upper Bound Theorem -/

section Symmetrization

/-- Double-counting lemma: for any edge `e₀` in orbit `r` and any biclique `B` of `D^{\otimes k}`,
`|E_r| · |{g ∈ DomSym k | e₀ ∈ g · B}| = |DomSym k| · |B ∩ E_r|`. -/
theorem domino_orbit_double_count (k : ℕ)
    [Fintype (MatrixEdge (kroneckerPow dominoMatrix k))]
    (e₀ : MatrixEdge (kroneckerPow dominoMatrix k))
    (B : Biclique (kroneckerPow dominoMatrix k)) :
    let r := dominoEdgeOrbit k e₀.row e₀.col
    let Er := Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
      dominoEdgeOrbit k e.row e.col = r
    Er.card * (Finset.univ.filter fun g : DomSym k ↦
        e₀.row ∈ (DomSym.actBiclique g B).rows ∧ e₀.col ∈ (DomSym.actBiclique g B).cols).card =
      Fintype.card (DomSym k) *
        (B.rows.sum fun u ↦ (B.cols.filter fun v ↦ dominoEdgeOrbit k u v = r).card) := by
  classical
  dsimp only
  set r := dominoEdgeOrbit k e₀.row e₀.col
  set Er := Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
    dominoEdgeOrbit k e.row e.col = r
  have hmem_iff : ∀ (g : DomSym k) (u v : Fin k → Fin 3),
      (u ∈ (DomSym.actBiclique g B).rows ∧ v ∈ (DomSym.actBiclique g B).cols) ↔
        (DomSym.actBiclique g B).Contains u v :=
    fun g u v ↦ (Biclique.contains_iff (DomSym.actBiclique g B) u v).symm
  -- Step 1: Coverage count `N(e, B)` is constant on `Er`.
  have hconst : ∀ e ∈ Er,
      (Finset.univ.filter fun g : DomSym k ↦
          e.row ∈ (DomSym.actBiclique g B).rows ∧
            e.col ∈ (DomSym.actBiclique g B).cols).card =
        (Finset.univ.filter fun g : DomSym k ↦
          e₀.row ∈ (DomSym.actBiclique g B).rows ∧
            e₀.col ∈ (DomSym.actBiclique g B).cols).card := by
    intro e he
    have horb : dominoEdgeOrbit k e₀.row e₀.col = dominoEdgeOrbit k e.row e.col :=
      (Finset.mem_filter.mp he).2.symm
    obtain ⟨h, hh⟩ := DomSym.exists_actEdge_eq e₀ e horb
    have hpair : DomSym.actPair (DomSym.inv h) (e.row, e.col) = (e₀.row, e₀.col) := by
      have h1 : DomSym.actPair h (e₀.row, e₀.col) = (e.row, e.col) :=
        Prod.ext (congrArg MatrixEdge.row hh) (congrArg MatrixEdge.col hh)
      rw [← h1, DomSym.actPair_inv_left]
    refine Finset.card_bij (fun g _ ↦ DomSym.comp (DomSym.inv h) g) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hmem_iff, DomSym.contains_actBiclique_iff] at hg ⊢
      have hinv : DomSym.actPair (DomSym.inv (DomSym.comp (DomSym.inv h) g)) (e₀.row, e₀.col) =
          DomSym.actPair (DomSym.inv g) (e.row, e.col) := by
        have hcomp : DomSym.actPair (DomSym.comp (DomSym.inv h) g)
            (DomSym.actPair (DomSym.inv g) (e.row, e.col)) = (e₀.row, e₀.col) := by
          rw [DomSym.actPair_comp, DomSym.actPair_inv_right, hpair]
        rw [← hcomp, DomSym.actPair_inv_left]
      simpa [hinv] using hg.2
    · intro g₁ _ g₂ _ heq
      exact (DomSym.mulLeftEquiv (DomSym.inv h)).injective heq
    · intro g' hg'
      rw [Finset.mem_filter] at hg'
      let g := DomSym.comp h g'
      have hmul : DomSym.comp (DomSym.inv h) g = g' :=
        (DomSym.mulLeftEquiv h).left_inv g'
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmul⟩
      rw [hmem_iff, DomSym.contains_actBiclique_iff] at hg' ⊢
      have hinv : DomSym.actPair (DomSym.inv g) (e.row, e.col) =
          DomSym.actPair (DomSym.inv g') (e₀.row, e₀.col) := by
        have hcomp : DomSym.actPair g (DomSym.actPair (DomSym.inv g') (e₀.row, e₀.col)) =
            (e.row, e.col) := by
          rw [DomSym.actPair_comp, DomSym.actPair_inv_right]
          exact Prod.ext (congrArg MatrixEdge.row hh) (congrArg MatrixEdge.col hh)
        rw [← hcomp, DomSym.actPair_inv_left]
      simpa [hinv] using hg'.2
  -- Step 2: Count `{e ∈ Er | e ∈ g · B}` for a fixed `g` via bijection with `B ∩ Er`.
  have hfixed : ∀ g : DomSym k,
      (Er.filter fun e ↦
          e.row ∈ (DomSym.actBiclique g B).rows ∧ e.col ∈ (DomSym.actBiclique g B).cols).card =
        B.rows.sum fun u ↦ (B.cols.filter fun v ↦ dominoEdgeOrbit k u v = r).card := by
    intro g
    have hprod :
        B.rows.sum (fun u ↦ (B.cols.filter fun v ↦ dominoEdgeOrbit k u v = r).card) =
          ((B.rows ×ˢ B.cols).filter fun p ↦ dominoEdgeOrbit k p.1 p.2 = r).card := by
      have h1 : ∀ u ∈ B.rows,
          (B.cols.filter fun v ↦ dominoEdgeOrbit k u v = r).card =
            ∑ v ∈ B.cols, if dominoEdgeOrbit k u v = r then 1 else 0 := fun u _ ↦ by
        rw [Finset.card_filter]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_product', Finset.card_filter]
    rw [hprod]
    refine Finset.card_bij
      (fun e _ ↦ ((DomSym.actEdge (DomSym.inv g) e).row, (DomSym.actEdge (DomSym.inv g) e).col))
      ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      have he_orb : dominoEdgeOrbit k e.row e.col = r := (Finset.mem_filter.mp he.1).2
      have hcont := (DomSym.contains_actBiclique_iff g B e.row e.col).mp
        ((hmem_iff g e.row e.col).mp he.2)
      refine ⟨Finset.mem_product.mpr ⟨hcont.mem_rows, hcont.mem_cols⟩, ?_⟩
      simpa [dominoEdgeOrbit_actEdge] using he_orb
    · intro e₁ _ e₂ _ heq
      have hact : DomSym.actEdge (DomSym.inv g) e₁ = DomSym.actEdge (DomSym.inv g) e₂ :=
        MatrixEdge.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
      exact (DomSym.actEdgeEquiv (DomSym.inv g)).injective hact
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      let e0 : MatrixEdge (kroneckerPow dominoMatrix k) :=
        ⟨p.1, p.2, B.all_ones hp.1.1 hp.1.2⟩
      let e := DomSym.actEdge g e0
      have hinv : DomSym.actEdge (DomSym.inv g) e = e0 :=
        (DomSym.actEdgeEquiv g).left_inv e0
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · simpa [e, dominoEdgeOrbit_actEdge] using hp.2
      · rw [hmem_iff, DomSym.contains_actBiclique_iff]
        have hp' : DomSym.actPair (DomSym.inv g) (e.row, e.col) = (p.1, p.2) :=
          Prod.ext (congrArg MatrixEdge.row hinv) (congrArg MatrixEdge.col hinv)
        rw [hp']
        exact Biclique.contains_of_mem hp.1.1 hp.1.2
      · exact Prod.ext (congrArg MatrixEdge.row hinv) (congrArg MatrixEdge.col hinv)
  -- Step 3: Double-sum swap.
  calc Er.card * (Finset.univ.filter fun g : DomSym k ↦
          e₀.row ∈ (DomSym.actBiclique g B).rows ∧ e₀.col ∈ (DomSym.actBiclique g B).cols).card
      = ∑ e ∈ Er, (Finset.univ.filter fun g : DomSym k ↦
          e.row ∈ (DomSym.actBiclique g B).rows ∧ e.col ∈ (DomSym.actBiclique g B).cols).card := by
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    _ = ∑ e ∈ Er, ∑ g : DomSym k,
          if e.row ∈ (DomSym.actBiclique g B).rows ∧ e.col ∈ (DomSym.actBiclique g B).cols
          then 1 else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ by rw [Finset.card_filter]
    _ = ∑ g : DomSym k, ∑ e ∈ Er,
          if e.row ∈ (DomSym.actBiclique g B).rows ∧ e.col ∈ (DomSym.actBiclique g B).cols
          then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ g : DomSym k, (Er.filter fun e ↦
          e.row ∈ (DomSym.actBiclique g B).rows ∧ e.col ∈ (DomSym.actBiclique g B).cols).card := by
        refine Finset.sum_congr rfl fun g _ ↦ by rw [Finset.card_filter]
    _ = Fintype.card (DomSym k) *
          (B.rows.sum fun u ↦ (B.cols.filter fun v ↦ dominoEdgeOrbit k u v = r).card) := by
        rw [Finset.sum_congr rfl (fun g _ ↦ hfixed g), Finset.sum_const, Finset.card_univ,
          smul_eq_mul]

/-- **Symmetrization upper bound theorem for `D^{\otimes k}`** (`main.tex:727, 786-790`):
given a list `L` of pairs `(B, n)` of bicliques of `D^{\otimes k}` with integer weights `n : ℕ`
and a positive common denominator `D`, if for every valid orbit `(c0, c1, a, b)` the weighted
orbit count equals `D * dominoOrbitSize k c0 c1 a b`, then
`bp_f(D^{\otimes k}) ≤ (∑ n_t) / D`. -/
theorem fracBicliquePartitionNum_kroneckerPow_domino_le_of_orbit_cert (k D : ℕ) (hD : 0 < D)
    (L : List (Biclique (kroneckerPow dominoMatrix k) × ℕ))
    (hcert : ∀ c0 c1 a b : ℕ, c0 + c1 + a + b = k → a ≤ b →
      (L.map fun p ↦ p.2 *
        (p.1.rows.sum fun u ↦ (p.1.cols.filter fun v ↦
          dominoEdgeOrbit k u v = (c0, c1, a, b)).card)).sum =
      D * dominoOrbitSize k c0 c1 a b) :
    fracBicliquePartitionNum (kroneckerPow dominoMatrix k) ≤
      ((L.map Prod.snd).sum : ℝ) / (D : ℝ) := by
  classical
  let _ := Fintype.ofFinite (MatrixEdge (kroneckerPow dominoMatrix k))
  let Gcard : ℕ := Fintype.card (DomSym k)
  have hGpos : (0 : ℝ) < (Gcard : ℝ) := by
    have hne : Nonempty (DomSym k) := ⟨DomSym.idSym k⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let scale : ℝ := ((D : ℝ) * (Gcard : ℝ))⁻¹
  have hscale0 : 0 ≤ scale := inv_nonneg.mpr (mul_nonneg hDpos.le hGpos.le)
  let mkTerm : Biclique (kroneckerPow dominoMatrix k) × ℕ →
      Biclique (kroneckerPow dominoMatrix k) →₀ ℝ :=
    fun p ↦ ∑ g : DomSym k, Finsupp.single (DomSym.actBiclique g p.1) ((p.2 : ℝ) * scale)
  let w : Biclique (kroneckerPow dominoMatrix k) →₀ ℝ := (L.map mkTerm).sum
  have hlist_nonneg : ∀ (l : List (Biclique (kroneckerPow dominoMatrix k) →₀ ℝ)),
      (∀ f ∈ l, ∀ B, 0 ≤ f B) → ∀ B, 0 ≤ l.sum B := by
    intro l
    induction l with
    | nil => intro _ B; simp
    | cons f t ih =>
      intro hf B
      rw [List.sum_cons, Finsupp.add_apply]
      exact add_nonneg (hf f List.mem_cons_self B)
        (ih (fun g hg ↦ hf g (List.mem_cons_of_mem f hg)) B)
  have hlist_total : ∀ (l : List (Biclique (kroneckerPow dominoMatrix k) →₀ ℝ)),
      totalWeight l.sum = (l.map totalWeight).sum := by
    intro l
    induction l with
    | nil => simp
    | cons f t ih => rw [List.sum_cons, List.map_cons, List.sum_cons, totalWeight_add, ih]
  have hlist_edge : ∀ (l : List (Biclique (kroneckerPow dominoMatrix k) →₀ ℝ)) u v,
      edgeWeight l.sum u v = (l.map fun f ↦ edgeWeight f u v).sum := by
    intro l u v
    induction l with
    | nil => simp
    | cons f t ih => rw [List.sum_cons, List.map_cons, List.sum_cons, edgeWeight_add, ih]
  have hlist_sum_mul : ∀ (l : List (Biclique (kroneckerPow dominoMatrix k) × ℕ))
      (f : Biclique (kroneckerPow dominoMatrix k) × ℕ → ℝ) (c : ℝ),
      (l.map fun p ↦ c * f p).sum = c * (l.map f).sum := by
    intro l f c
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add]
  have hlist_sum_cast : ∀ (l : List (Biclique (kroneckerPow dominoMatrix k) × ℕ))
      (f : Biclique (kroneckerPow dominoMatrix k) × ℕ → ℕ),
      (l.map fun p ↦ (f p : ℝ)).sum = ((l.map f).sum : ℝ) := by
    intro l f
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
  have hw : IsFracBicliquePartition (kroneckerPow dominoMatrix k) w := by
    rw [isFracBicliquePartition_iff]
    refine ⟨?_, ?_⟩
    · refine hlist_nonneg _ fun f hf B ↦ ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
      dsimp only [mkTerm]
      induction (Finset.univ : Finset (DomSym k)) using Finset.induction_on with
      | empty => simp
      | insert g s hg ih =>
        rw [Finset.sum_insert hg, Finsupp.add_apply]
        refine add_nonneg ?_ ih
        rw [Finsupp.single_apply]
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) hscale0
        · exact le_rfl
    · intro u v huv
      let e₀ : MatrixEdge (kroneckerPow dominoMatrix k) := ⟨u, v, huv⟩
      set r := dominoEdgeOrbit k u v
      set Er := Finset.univ.filter fun e : MatrixEdge (kroneckerPow dominoMatrix k) ↦
        dominoEdgeOrbit k e.row e.col = r
      have hvalid := dominoEdgeOrbit_valid u v
      have hEr_card : Er.card = dominoOrbitSize k r.1 r.2.1 r.2.2.1 r.2.2.2 :=
        card_dominoOrbitFiber k r.1 r.2.1 r.2.2.1 r.2.2.2 hvalid.1 hvalid.2
      have hEr_pos : (0 : ℝ) < (Er.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      have hedge_term : ∀ p : Biclique (kroneckerPow dominoMatrix k) × ℕ,
          (Er.card : ℝ) * edgeWeight (mkTerm p) u v =
            (D : ℝ)⁻¹ * ((p.2 * (p.1.rows.sum fun x ↦
              (p.1.cols.filter fun y ↦ dominoEdgeOrbit k x y = r).card) : ℕ) : ℝ) := by
        intro p
        have hsum_g : edgeWeight (mkTerm p) u v =
            ((p.2 : ℝ) * scale) *
              ((Finset.univ.filter fun g : DomSym k ↦
                u ∈ (DomSym.actBiclique g p.1).rows ∧
                  v ∈ (DomSym.actBiclique g p.1).cols).card : ℝ) := by
          dsimp only [mkTerm]
          rw [edgeWeight_finset_sum]
          calc ∑ g : DomSym k,
                edgeWeight (Finsupp.single (DomSym.actBiclique g p.1) ((p.2 : ℝ) * scale)) u v
              = ∑ g : DomSym k,
                  if u ∈ (DomSym.actBiclique g p.1).rows ∧ v ∈ (DomSym.actBiclique g p.1).cols
                  then (p.2 : ℝ) * scale else 0 := by
                refine Finset.sum_congr rfl fun g _ ↦ ?_
                rw [edgeWeight_single]
                by_cases hc : u ∈ (DomSym.actBiclique g p.1).rows ∧
                    v ∈ (DomSym.actBiclique g p.1).cols
                · rw [(DomSym.actBiclique g p.1).toMatrix_apply_of_contains
                    (Biclique.contains_of_mem hc.1 hc.2), mul_one]
                  simp [hc]
                · rw [(DomSym.actBiclique g p.1).toMatrix_apply_of_not_contains
                    (fun h ↦ hc ⟨h.mem_rows, h.mem_cols⟩), mul_zero]
                  simp [hc]
            _ = ((Finset.univ.filter fun g : DomSym k ↦
                  u ∈ (DomSym.actBiclique g p.1).rows ∧
                    v ∈ (DomSym.actBiclique g p.1).cols).card : ℝ) * ((p.2 : ℝ) * scale) := by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
            _ = ((p.2 : ℝ) * scale) *
                  ((Finset.univ.filter fun g : DomSym k ↦
                    u ∈ (DomSym.actBiclique g p.1).rows ∧
                      v ∈ (DomSym.actBiclique g p.1).cols).card : ℝ) := mul_comm _ _
        have hdc : (Er.card : ℝ) *
            ((Finset.univ.filter fun g : DomSym k ↦
              u ∈ (DomSym.actBiclique g p.1).rows ∧
                v ∈ (DomSym.actBiclique g p.1).cols).card : ℝ) =
            (Gcard : ℝ) *
              ((p.1.rows.sum fun x ↦
                (p.1.cols.filter fun y ↦ dominoEdgeOrbit k x y = r).card : ℕ) : ℝ) := by
          exact_mod_cast domino_orbit_double_count k e₀ p.1
        rw [hsum_g]
        calc (Er.card : ℝ) * (((p.2 : ℝ) * scale) *
                ((Finset.univ.filter fun g : DomSym k ↦
                  u ∈ (DomSym.actBiclique g p.1).rows ∧
                    v ∈ (DomSym.actBiclique g p.1).cols).card : ℝ))
            = (p.2 : ℝ) * scale * ((Er.card : ℝ) *
                ((Finset.univ.filter fun g : DomSym k ↦
                  u ∈ (DomSym.actBiclique g p.1).rows ∧
                    v ∈ (DomSym.actBiclique g p.1).cols).card : ℝ)) := by ring
          _ = (p.2 : ℝ) * scale * ((Gcard : ℝ) *
                ((p.1.rows.sum fun x ↦
                  (p.1.cols.filter fun y ↦ dominoEdgeOrbit k x y = r).card : ℕ) : ℝ)) := by
                rw [hdc]
          _ = (D : ℝ)⁻¹ * ((p.2 * (p.1.rows.sum fun x ↦
                (p.1.cols.filter fun y ↦ dominoEdgeOrbit k x y = r).card) : ℕ) : ℝ) := by
                rw [Nat.cast_mul]
                dsimp only [scale]
                rw [mul_inv, mul_assoc (p.2 : ℝ), mul_assoc ((D : ℝ)⁻¹),
                  ← mul_assoc ((Gcard : ℝ)⁻¹), inv_mul_cancel₀ hGpos.ne', one_mul]
                ring
      have hmul_eq : (Er.card : ℝ) * edgeWeight w u v = (Er.card : ℝ) := by
        rw [hlist_edge, List.map_map]
        simp only [Function.comp_def]
        rw [← hlist_sum_mul L (fun p ↦ edgeWeight (mkTerm p) u v) (Er.card : ℝ)]
        have hmap_eq :
            (L.map fun p ↦ (Er.card : ℝ) * edgeWeight (mkTerm p) u v) =
            L.map fun p ↦ (D : ℝ)⁻¹ * ((p.2 * (p.1.rows.sum fun x ↦
              (p.1.cols.filter fun y ↦ dominoEdgeOrbit k x y = r).card) : ℕ) : ℝ) :=
          List.map_congr_left fun p _ ↦ hedge_term p
        rw [hmap_eq, hlist_sum_mul, hlist_sum_cast,
          hcert r.1 r.2.1 r.2.2.1 r.2.2.2 hvalid.1 hvalid.2, ← hEr_card, Nat.cast_mul,
          ← mul_assoc, inv_mul_cancel₀ hDpos.ne', one_mul]
      exact mul_left_cancel₀ hEr_pos.ne' (hmul_eq.trans (mul_one _).symm)
  have htot : totalWeight w = ((L.map Prod.snd).sum : ℝ) / (D : ℝ) := by
    rw [hlist_total, List.map_map]
    simp only [Function.comp_def]
    have hterm_tot : ∀ p : Biclique (kroneckerPow dominoMatrix k) × ℕ,
        totalWeight (mkTerm p) = (D : ℝ)⁻¹ * (p.2 : ℝ) := fun p ↦ by
      dsimp only [mkTerm]
      rw [totalWeight_finset_sum]
      simp only [totalWeight_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [Gcard, scale]
      rw [mul_inv, mul_comm (Gcard : ℝ), mul_assoc (p.2 : ℝ), mul_comm ((D : ℝ)⁻¹),
        mul_assoc ((Gcard : ℝ)⁻¹), mul_comm ((D : ℝ)⁻¹), ← mul_assoc ((Gcard : ℝ)⁻¹),
        inv_mul_cancel₀ hGpos.ne', one_mul]
      ring
    have hmap_eq : (L.map fun p ↦ totalWeight (mkTerm p)) =
        L.map fun p ↦ (D : ℝ)⁻¹ * (p.2 : ℝ) :=
      List.map_congr_left fun p _ ↦ hterm_tot p
    rw [hmap_eq, hlist_sum_mul, hlist_sum_cast, div_eq_inv_mul]
  exact htot ▸ hw.fracBicliquePartitionNum_le

end Symmetrization

/-! ### 4. Base-3 Vertex Encoding and Base-`B` Packed Histogram Extraction -/

section CertificateHelpers

/-- Base-3 decoding of a natural number `x` into a `Fin k → Fin 3` vertex vector. -/
def vecOfNat (k : ℕ) (x : ℕ) : Fin k → Fin 3 :=
  fun t ↦ ⟨(x / 3 ^ t.1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Base-3 encoding of `u : Fin k → Fin 3` as a natural number `< 3 ^ k`. -/
def natOfVec (k : ℕ) (u : Fin k → Fin 3) : ℕ :=
  ∑ t : Fin k, (u t).1 * 3 ^ t.1

private theorem div_pow_mod_of_lt {B : ℕ} (hB : 0 < B) :
    ∀ (N : ℕ) (c : ℕ → ℕ), (∀ r < N, c r < B) →
      ∀ j < N, (∑ r ∈ Finset.range N, c r * B ^ r) / B ^ j % B = c j := by
  intro N
  induction N with
  | zero => intro _ _ j hj; omega
  | succ N ih =>
    intro c hc j hj
    have hsplit : ∑ r ∈ Finset.range (N + 1), c r * B ^ r =
        c 0 + B * ∑ r ∈ Finset.range N, c (r + 1) * B ^ r := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_succ']
      ring
    cases j with
    | zero =>
      rw [hsplit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hc 0 (Nat.zero_lt_succ N))]
    | succ j =>
      rw [hsplit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hc 0 (Nat.zero_lt_succ N)), zero_add]
      exact ih (fun r ↦ c (r + 1)) (fun r hr ↦ hc (r + 1) (by omega)) j (by omega)

/-- `vecOfNat k` is injective on natural numbers `< 3 ^ k`. -/
theorem vecOfNat_injective_of_lt {k x y : ℕ} (hx : x < 3 ^ k) (hy : y < 3 ^ k)
    (heq : vecOfNat k x = vecOfNat k y) : x = y := by
  induction k generalizing x y with
  | zero => simp at hx hy; omega
  | succ k ih =>
    have h0 : x % 3 = y % 3 := by
      have h := congrArg Fin.val (congr_fun heq 0)
      simpa [vecOfNat] using h
    have hdiv : vecOfNat k (x / 3) = vecOfNat k (y / 3) := by
      funext t
      have h := congrArg Fin.val (congr_fun heq t.succ)
      simp only [vecOfNat, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at h
      exact Fin.ext h
    have hx' : x / 3 < 3 ^ k := by
      rw [pow_succ'] at hx; omega
    have hy' : y / 3 < 3 ^ k := by
      rw [pow_succ'] at hy; omega
    have hq := ih hx' hy' hdiv
    omega

/-- **Base-`B` packed histogram extraction**: if `idx : α → ℕ` takes values `< N` on a list `l`
of length `< B`, then extracting the `j`-th base-`B` digit from `(l.map (B ^ idx ·)).sum` recovers
the exact count of elements in `l` with `idx x = j`. -/
theorem nat_sum_pow_div_mod {α : Type*} (B N : ℕ) (hB : 0 < B) (l : List α)
    (idx : α → ℕ) (hlt : ∀ x ∈ l, idx x < N) (hlen : l.length < B) (j : ℕ) (hj : j < N) :
    (l.map fun x ↦ B ^ idx x).sum / B ^ j % B = l.countP (fun x ↦ idx x == j) := by
  have hsum_eq : (l.map fun x ↦ B ^ idx x).sum =
      ∑ r ∈ Finset.range N, l.countP (fun x ↦ idx x == r) * B ^ r := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : idx a < N := hlt a List.mem_cons_self
      have ht : ∀ x ∈ t, idx x < N := fun x hx ↦ hlt x (List.mem_cons_of_mem a hx)
      rw [List.map_cons, List.sum_cons, ih ht (Nat.lt_of_succ_lt hlen)]
      have hstep : ∀ r ∈ Finset.range N,
          (a :: t).countP (fun x ↦ idx x == r) * B ^ r =
            (if r = idx a then B ^ r else 0) + t.countP (fun x ↦ idx x == r) * B ^ r := by
        intro r _
        rw [List.countP_cons]
        by_cases har : r = idx a
        · simp [har, add_mul, add_comm]
        · have har' : idx a ≠ r := Ne.symm har
          simp [har, har']
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr ha]
  rw [hsum_eq]
  exact div_pow_mod_of_lt hB N (fun r ↦ l.countP (fun x ↦ idx x == r))
    (fun r _ ↦ lt_of_le_of_lt (List.countP_le_length) hlen) j hj

/-- Evaluates `dominoCoordType` by its definition. -/
theorem dominoCoordType_eq (a b : Fin 3) :
    dominoCoordType a b =
      if a = 1 ∧ b = 1 then 0
      else if (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 2) then 1
      else if b = 1 then 2
      else 3 := by rfl

/-- Evaluates `dominoEdgeOrbit` by its definition. -/
theorem dominoEdgeOrbit_eq (k : ℕ) (u v : Fin k → Fin 3) :
    dominoEdgeOrbit k u v =
      let c0 := (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 0).card
      let c1 := (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 1).card
      let c2 := (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 2).card
      let c3 := (Finset.univ.filter fun t : Fin k ↦ dominoCoordType (u t) (v t) = 3).card
      (c0, c1, min c2 c3, max c2 c3) := by rfl

/-- Evaluates `dominoOrbitSize` by its definition. -/
theorem dominoOrbitSize_eq (k c0 c1 a b : ℕ) :
    dominoOrbitSize k c0 c1 a b =
      Nat.choose k c0 * Nat.choose (k - c0) c1 * Nat.choose (k - c0 - c1) a *
        2 ^ (c1 + a + b) * (if a < b then 2 else 1) := by rfl

/-- Evaluates `vecOfNat` at coordinate `t`. -/
theorem vecOfNat_apply (k x : ℕ) (t : Fin k) :
    vecOfNat k x t = ⟨(x / 3 ^ t.1) % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Packed base-`B` histogram sum over all pairs `(x, y) ∈ rs × cs`. -/
def pairPackSum (B : ℕ) (idx : ℕ → ℕ → ℕ) (rs cs : List ℕ) : ℕ :=
  (rs.map fun x ↦ (cs.map fun y ↦ B ^ idx x y).sum).sum

/-- Evaluates `pairPackSum` by its definition. -/
theorem pairPackSum_eq (B : ℕ) (idx : ℕ → ℕ → ℕ) (rs cs : List ℕ) :
    pairPackSum B idx rs cs = (rs.map fun x ↦ (cs.map fun y ↦ B ^ idx x y).sum).sum := by rfl

/-- Extracts the exact orbit-intersection count of a biclique defined by duplicate-free base-3
code lists `(rs, cs)` directly from `pairPackSum B idx rs cs`. -/
theorem biclique_orbit_card_eq_pairPackSum_div_mod (k B N : ℕ) (hB : 0 < B)
    (rs cs : List ℕ) (hrs_nodup : rs.Nodup) (hcs_nodup : cs.Nodup)
    (hrs_lt : ∀ x ∈ rs, x < 3 ^ k) (hcs_lt : ∀ y ∈ cs, y < 3 ^ k)
    (hlen : rs.length * cs.length < B)
    (B_bic : Biclique (kroneckerPow dominoMatrix k))
    (hrows : B_bic.rows = (rs.map (vecOfNat k)).toFinset)
    (hcols : B_bic.cols = (cs.map (vecOfNat k)).toFinset)
    (idx : ℕ → ℕ → ℕ) (hlt : ∀ x ∈ rs, ∀ y ∈ cs, idx x y < N)
    (r : ℕ × ℕ × ℕ × ℕ) (j : ℕ) (hj : j < N)
    (hmatch : ∀ x ∈ rs, ∀ y ∈ cs,
      idx x y = j ↔ dominoEdgeOrbit k (vecOfNat k x) (vecOfNat k y) = r) :
    (B_bic.rows.sum fun u ↦ (B_bic.cols.filter fun v ↦ dominoEdgeOrbit k u v = r).card) =
      pairPackSum B idx rs cs / B ^ j % B := by
  classical
  have hrs_map_nodup : (rs.map (vecOfNat k)).Nodup :=
    List.Nodup.map_on (fun x hx y hy h ↦ vecOfNat_injective_of_lt (hrs_lt x hx) (hrs_lt y hy) h)
      hrs_nodup
  have hcs_map_nodup : (cs.map (vecOfNat k)).Nodup :=
    List.Nodup.map_on (fun x hx y hy h ↦ vecOfNat_injective_of_lt (hcs_lt x hx) (hcs_lt y hy) h)
      hcs_nodup
  let pairs : List (ℕ × ℕ) := rs.flatMap fun x ↦ cs.map fun y ↦ (x, y)
  have hpairs_len : pairs.length = rs.length * cs.length := by
    suffices ∀ l : List ℕ, (l.flatMap fun x ↦ cs.map fun y ↦ (x, y)).length = l.length * cs.length
      from this rs
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
      ring
  have hpairs_pack : pairPackSum B idx rs cs = (pairs.map fun p ↦ B ^ idx p.1 p.2).sum := by
    suffices ∀ l : List ℕ,
        pairPackSum B idx l cs =
          ((l.flatMap fun x ↦ cs.map fun y ↦ (x, y)).map fun p ↦ B ^ idx p.1 p.2).sum
      from this rs
    intro l
    induction l with
    | nil => simp [pairPackSum]
    | cons a t ih =>
      simp only [pairPackSum, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
        List.sum_append, List.map_map, Function.comp_def] at ih ⊢
      rw [ih]
  rw [hpairs_pack, nat_sum_pow_div_mod B N hB pairs (fun p ↦ idx p.1 p.2)
    (by
      intro p hp
      obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp'
      exact hlt x hx y hy)
    (hpairs_len ▸ hlen) j hj]
  have hpairs_cnt : pairs.countP (fun p ↦ idx p.1 p.2 == j) =
      (rs.map fun x ↦ cs.countP fun y ↦ idx x y == j).sum := by
    suffices ∀ l : List ℕ,
        (l.flatMap fun x ↦ cs.map fun y ↦ (x, y)).countP (fun p ↦ idx p.1 p.2 == j) =
          (l.map fun x ↦ cs.countP fun y ↦ idx x y == j).sum
      from this rs
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_map, Function.comp_def,
        List.map_cons, List.sum_cons, ih]
  rw [hpairs_cnt, hrows, List.sum_toFinset _ hrs_map_nodup, List.map_map]
  simp only [Function.comp_def]
  congr 1
  refine List.map_congr_left fun x hx ↦ ?_
  rw [hcols]
  have hfilter : ((cs.map (vecOfNat k)).toFinset.filter
      fun v ↦ dominoEdgeOrbit k (vecOfNat k x) v = r).card =
      (cs.map (vecOfNat k)).countP (fun v ↦ decide (dominoEdgeOrbit k (vecOfNat k x) v = r)) := by
    rw [Finset.card_filter, List.sum_toFinset _ hcs_map_nodup]
    have hcnt : ∀ (l : List (Fin k → Fin 3)) (P : (Fin k → Fin 3) → Prop) [DecidablePred P],
        (l.map fun v ↦ if P v then 1 else 0).sum = l.countP (fun v ↦ decide (P v)) := by
      intro l P _
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
        by_cases ha : P a <;> simp [ha, add_comm]
    exact hcnt _ _
  rw [hfilter, List.countP_map]
  refine List.countP_congr fun y hy ↦ ?_
  simp only [Function.comp_def, decide_eq_true_eq, beq_iff_eq]
  exact (hmatch x hx y hy).symm

end CertificateHelpers

end Papers.arxiv_2502_06730
