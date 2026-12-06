module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Semi-Simplicial Sets, Chains, Cochains, and the Alexander–Whitney Cup Product

Foundational combinatorial algebraic topology infrastructure for proving Theorem `thm:Jojic`
(`main.tex:368-376`) under standard Lean axioms:

- `SemiSimplicialSet`, `SemiSimplicialMap`, `FreeGAction`, `EquivSemiSimplicialMap`
- `SChain`, `SCochain`, `sBdry`, `sAug`, `sCobdry`, `evalSCochain`
- `sCup` and `sCupPow`: Alexander–Whitney cup product, Leibniz rule (`sCobdry_sCup_apply`),
  cohomological invariance under coboundary shifts (`exists_sCobdry_sCupPow_sub`), and
  vanishing on subcomplex covers (`sCupPow_eq_zero_of_cover`).
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 1. Order Embeddings and Semi-Simplicial Sets -/

/-- Order embedding of the front `a + 1` vertices into `Fin (c + 1)` when `a ≤ c`. -/
@[expose]
def frontEmb (a : ℕ) {c : ℕ} (ha : a ≤ c) : Fin (a + 1) ↪o Fin (c + 1) :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by omega⟩) (fun _ _ h ↦ h)

/-- Value of `frontEmb`. -/
@[simp]
theorem frontEmb_apply (a : ℕ) {c : ℕ} (ha : a ≤ c) (i : Fin (a + 1)) :
    (frontEmb a ha i).val = i.val := rfl

/-- Order embedding of the back `b + 1` vertices (starting at `a`) into `Fin (c + 1)` when
`a + b = c`. -/
@[expose]
def backEmb (a b : ℕ) {c : ℕ} (hc : a + b = c) : Fin (b + 1) ↪o Fin (c + 1) :=
  OrderEmbedding.ofStrictMono (fun j ↦ ⟨a + j.val, by omega⟩)
    (fun _ _ h ↦ Nat.add_lt_add_left h a)

/-- Value of `backEmb`. -/
@[simp]
theorem backEmb_apply (a b : ℕ) {c : ℕ} (hc : a + b = c) (j : Fin (b + 1)) :
    (backEmb a b hc j).val = a + j.val := rfl

/-- Order embedding picking vertex `i : Fin (q + 1)`. -/
@[expose]
def vertexEmb {q : ℕ} (i : Fin (q + 1)) : Fin 1 ↪o Fin (q + 1) :=
  OrderEmbedding.ofStrictMono (fun _ ↦ i) (fun a b h ↦ absurd h (by omega))

/-- Commutation of `Fin.succAbove` for `i ≤ j`. -/
theorem succAbove_succAbove_of_le {q : ℕ} {i j : Fin (q + 2)} (hij : i ≤ j)
    (k : Fin (q + 1)) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  apply Fin.ext
  have hij' : i.val ≤ j.val := hij
  simp only [Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- A semi-simplicial set ($\Delta$-set) modeled as a contravariant functor from finite nonempty
ordinals `Fin (q + 1)` with strictly increasing maps (`↪o`). -/
structure SemiSimplicialSet where
  /-- Type of `q`-simplices. -/
  Simplex : ℕ → Type
  /-- Pullback along a strictly increasing map `Fin (p + 1) ↪o Fin (q + 1)`. -/
  map : ∀ {p q : ℕ}, (Fin (p + 1) ↪o Fin (q + 1)) → Simplex q → Simplex p
  /-- Identity order embedding acts trivially. -/
  map_id : ∀ {q : ℕ} (σ : Simplex q), map (RelEmbedding.refl _) σ = σ
  /-- Contravariant functoriality on composed order embeddings. -/
  map_comp : ∀ {p q r : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1))
    (β : Fin (q + 1) ↪o Fin (r + 1)) (σ : Simplex r),
    map (α.trans β) σ = map α (map β σ)

namespace SemiSimplicialSet

/-- The `i`-th codimension-1 face `d_i σ` of a `(q + 1)`-simplex `σ`. -/
@[expose]
def face (X : SemiSimplicialSet) {q : ℕ} (i : Fin (q + 2)) (σ : X.Simplex (q + 1)) :
    X.Simplex q :=
  X.map (Fin.succAboveOrderEmb i) σ

/-- The `i`-th vertex of a `q`-simplex `σ`. -/
@[expose]
def vertex (X : SemiSimplicialSet) {q : ℕ} (i : Fin (q + 1)) (σ : X.Simplex q) :
    X.Simplex 0 :=
  X.map (vertexEmb i) σ

/-- Characterization of `face` as pullback along `Fin.succAboveOrderEmb`. -/
theorem face_eq_map (X : SemiSimplicialSet) {q : ℕ} (i : Fin (q + 2)) (σ : X.Simplex (q + 1)) :
    X.face i σ = X.map (Fin.succAboveOrderEmb i) σ :=
  rfl

/-- Pullback of a mapped simplex by a codimension-1 face map. -/
theorem face_map (X : SemiSimplicialSet) {q r : ℕ} (i : Fin (q + 2))
    (β : Fin (q + 2) ↪o Fin (r + 1)) (σ : X.Simplex r) :
    X.face i (X.map β σ) = X.map ((Fin.succAboveOrderEmb i).trans β) σ := by
  rw [face_eq_map, ← X.map_comp]

/-- Mapping a codimension-1 face along an order embedding. -/
theorem map_face (X : SemiSimplicialSet) {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1))
    (i : Fin (q + 2)) (σ : X.Simplex (q + 1)) :
    X.map α (X.face i σ) = X.map (α.trans (Fin.succAboveOrderEmb i)) σ := by
  rw [face_eq_map, ← X.map_comp]

/-- The semi-simplicial face identity `d_i (d_{j+1} σ) = d_j (d_i σ)` for `i ≤ j`. -/
theorem face_face (X : SemiSimplicialSet) {q : ℕ} {i j : Fin (q + 2)} (hij : i ≤ j)
    (σ : X.Simplex (q + 2)) :
    X.face i (X.face j.succ σ) = X.face j (X.face i.castSucc σ) := by
  unfold face
  rw [← X.map_comp, ← X.map_comp]
  congr 1
  apply RelEmbedding.ext
  intro k
  exact succAbove_succAbove_of_le hij k

/-- Vertices of a mapped simplex are vertices of the original simplex at the embedded indices. -/
theorem vertex_map (X : SemiSimplicialSet) {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1))
    (σ : X.Simplex q) (i : Fin (p + 1)) :
    X.vertex i (X.map α σ) = X.vertex (α i) σ := by
  unfold vertex
  rw [← X.map_comp]
  congr 1

end SemiSimplicialSet

/-- A morphism of semi-simplicial sets commuting with all order-embedding pullbacks. -/
structure SemiSimplicialMap (X Y : SemiSimplicialSet) where
  /-- Action on `q`-simplices. -/
  toFun : ∀ {q : ℕ}, X.Simplex q → Y.Simplex q
  /-- Commutation with order-embedding pullbacks. -/
  map_eq : ∀ {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1)) (σ : X.Simplex q),
    toFun (X.map α σ) = Y.map α (toFun σ)

/-- A free action of an additive commutative group `G` on a semi-simplicial set `X`. -/
structure FreeGAction (G : Type*) [AddCommGroup G] (X : SemiSimplicialSet) where
  /-- Action of `g : G` on `q`-simplices. -/
  act : ∀ {q : ℕ}, G → X.Simplex q → X.Simplex q
  /-- Zero acts trivially. -/
  act_zero : ∀ {q : ℕ} (σ : X.Simplex q), act 0 σ = σ
  /-- Associativity of the group action. -/
  act_add : ∀ {q : ℕ} (g h : G) (σ : X.Simplex q), act (g + h) σ = act g (act h σ)
  /-- The action commutes with face pullbacks. -/
  act_map : ∀ {p q : ℕ} (g : G) (α : Fin (p + 1) ↪o Fin (q + 1)) (σ : X.Simplex q),
    act g (X.map α σ) = X.map α (act g σ)
  /-- Freeness of the action on simplices of every dimension. -/
  act_free : ∀ {q : ℕ} {g : G} {σ : X.Simplex q}, act g σ = σ → g = 0

/-- A free `G`-action commutes with codimension-1 face maps. -/
theorem FreeGAction.act_face {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    (aX : FreeGAction G X) {q : ℕ} (g : G) (i : Fin (q + 2)) (σ : X.Simplex (q + 1)) :
    aX.act g (X.face i σ) = X.face i (aX.act g σ) :=
  aX.act_map g (Fin.succAboveOrderEmb i) σ

/-- A `G`-equivariant semi-simplicial map between two free `G`-semi-simplicial sets. -/
structure EquivSemiSimplicialMap {G : Type*} [AddCommGroup G]
    {X Y : SemiSimplicialSet} (aX : FreeGAction G X) (aY : FreeGAction G Y)
    extends SemiSimplicialMap X Y where
  /-- Equivariance with respect to `G`. -/
  equivariant : ∀ {q : ℕ} (g : G) (σ : X.Simplex q), toFun (aX.act g σ) = aY.act g (toFun σ)

/-! ### 2. Chains, Cochains, and Alexander–Whitney Cup Product -/

/-- `q`-chains on a semi-simplicial set `X` with coefficients in a commutative ring `R`. -/
abbrev SChain (X : SemiSimplicialSet) (R : Type*) [Semiring R] (q : ℕ) : Type _ :=
  X.Simplex q →₀ R

/-- `q`-cochains on a semi-simplicial set `X` with coefficients in `R`. -/
abbrev SCochain (X : SemiSimplicialSet) (R : Type*) (q : ℕ) : Type _ :=
  X.Simplex q → R

/-- Boundary of a single `(q + 1)`-simplex `σ` as a `q`-chain. -/
noncomputable def sBdryCell (X : SemiSimplicialSet) (R : Type*) [CommRing R] {q : ℕ}
    (σ : X.Simplex (q + 1)) : SChain X R q :=
  ∑ i : Fin (q + 2), Finsupp.single (X.face i σ) ((-1 : R) ^ i.val)

/-- Boundary operator `∂ : C_{q+1}(X; R) → C_q(X; R)`. -/
noncomputable def sBdry (X : SemiSimplicialSet) (R : Type*) [CommRing R] {q : ℕ}
    (c : SChain X R (q + 1)) : SChain X R q :=
  c.sum fun σ r ↦ r • sBdryCell X R σ

/-- Augmentation map `ε : C_0(X; R) → R` summing all coefficients. -/
noncomputable def sAug (X : SemiSimplicialSet) (R : Type*) [CommRing R]
    (c : SChain X R 0) : R :=
  c.sum fun _ r ↦ r

/-- Pairing of a `q`-cochain `φ` with a `q`-chain `c`. -/
noncomputable def evalSCochain {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) (c : SChain X R q) : R :=
  c.sum fun σ r ↦ r * φ σ

/-- Coboundary operator `δ : C^q(X; R) → C^{q+1}(X; R)`. -/
@[expose]
def sCobdry {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) : SCochain X R (q + 1) :=
  fun σ ↦ ∑ i : Fin (q + 2), (-1 : R) ^ i.val * φ (X.face i σ)

/-- Explicit formula for the coboundary of a `0`-cochain on a `1`-simplex. -/
theorem sCobdry_zero_apply {X : SemiSimplicialSet} {R : Type*} [CommRing R]
    (φ : SCochain X R 0) (σ : X.Simplex 1) :
    sCobdry φ σ = φ (X.face 0 σ) - φ (X.face 1 σ) := by
  unfold sCobdry
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
  ring

/-- Explicit formula for the coboundary of a `1`-cochain on a `2`-simplex. -/
theorem sCobdry_one_apply {X : SemiSimplicialSet} {R : Type*} [CommRing R]
    (φ : SCochain X R 1) (σ : X.Simplex 2) :
    sCobdry φ σ = φ (X.face 0 σ) - φ (X.face 1 σ) + φ (X.face 2 σ) := by
  unfold sCobdry
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Explicit formula for the coboundary of a `2`-cochain on a `3`-simplex. -/
theorem sCobdry_two_apply {X : SemiSimplicialSet} {R : Type*} [CommRing R]
    (φ : SCochain X R 2) (σ : X.Simplex 3) :
    sCobdry φ σ = φ (X.face 0 σ) - φ (X.face 1 σ) + φ (X.face 2 σ) - φ (X.face 3 σ) := by
  unfold sCobdry
  rw [Fin.sum_univ_four]
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [h0, h1, h2, h3]
  ring

/-- Pullback of a cochain along a semi-simplicial map. -/
@[expose]
def pullbackSCochain {X Y : SemiSimplicialSet} {R : Type*} {q : ℕ}
    (f : SemiSimplicialMap X Y) (φ : SCochain Y R q) : SCochain X R q :=
  fun σ ↦ φ (f.toFun σ)

/-- Pushforward of a chain along a semi-simplicial map. -/
noncomputable def pushforwardSChain {X Y : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (f : SemiSimplicialMap X Y) (c : SChain X R q) : SChain Y R q :=
  c.sum fun σ r ↦ Finsupp.single (f.toFun σ) r

/-- Action of `g : G` on `q`-chains via `aX.act g`. -/
noncomputable def actSChain {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {q : ℕ} (g : G)
    (c : SChain X R q) : SChain X R q :=
  c.sum fun σ r ↦ Finsupp.single (aX.act g σ) r

/-- A `q`-cochain `φ` is `G`-invariant if `φ(g · σ) = φ(σ)` for all `g, σ`. -/
@[expose]
def IsGInvariantSCochain {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet} {R : Type*}
    {q : ℕ} (aX : FreeGAction G X) (φ : SCochain X R q) : Prop :=
  ∀ (g : G) (σ : X.Simplex q), φ (aX.act g σ) = φ σ

/-- Alexander–Whitney cup product of an `a`-cochain and a `b`-cochain into degree `c = a + b`. -/
@[expose]
def sCup {X : SemiSimplicialSet} {R : Type*} [CommRing R] {a b c : ℕ} (hc : a + b = c)
    (φ : SCochain X R a) (ψ : SCochain X R b) : SCochain X R c :=
  fun σ ↦ φ (X.map (frontEmb a (by omega)) σ) * ψ (X.map (backEmb a b hc) σ)

/-- Uniform-degree iterated Alexander–Whitney cup product of `m` cochains of degree `d`,
producing a `(d * m)`-cochain (using Lean's definitional `d * (m + 1) = d * m + d`). -/
@[expose]
def sCupPow {X : SemiSimplicialSet} {R : Type*} [CommRing R] (d : ℕ) :
    ∀ {m : ℕ}, (Fin m → SCochain X R d) → SCochain X R (d * m)
  | 0, _ => fun _ ↦ 1
  | _ + 1, φs => sCup rfl (sCupPow d (fun i ↦ φs i.castSucc)) (φs (Fin.last _))

/-- Sign cancellation helper for alternating double sums over `Fin (q + 2) × Fin (q + 3)`. -/
theorem sum_fin_succ_alternating_cancel {R : Type*} [CommRing R] {q : ℕ}
    (F : Fin (q + 2) → Fin (q + 3) → R)
    (hcomm : ∀ (i j : Fin (q + 2)), i ≤ j → F i j.succ = F j i.castSucc) :
    ∑ i : Fin (q + 2), ∑ j : Fin (q + 3), (-1 : R) ^ i.val * (-1 : R) ^ j.val * F i j = 0 := by
  classical
  have hsplit : ∀ i : Fin (q + 2),
      ∑ j : Fin (q + 3), (-1 : R) ^ i.val * (-1 : R) ^ j.val * F i j =
      (∑ j : Fin (q + 2) with i ≤ j,
        (-1 : R) ^ i.val * (-1 : R) ^ (j.val + 1) * F i j.succ) +
      (∑ j : Fin (q + 2) with j ≤ i,
        (-1 : R) ^ i.val * (-1 : R) ^ j.val * F i j.castSucc) := by
    intro i
    let P : Fin (q + 3) → Prop := fun j ↦ i.val < j.val
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    congr 1
    · refine Finset.sum_bij (fun j hj ↦ j.pred (by
        have h : i.val < j.val := (Finset.mem_filter.mp hj).2
        intro h0; subst h0; simp only [Fin.val_zero] at h; omega)) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_pred]
        omega
      · intro j₁ _ j₂ _ heq
        exact Fin.pred_inj.mp heq
      · intro b hb
        have hle : i ≤ b := (Finset.mem_filter.mp hb).2
        refine ⟨b.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.pred_succ b⟩
        change i.val < b.val + 1
        exact Nat.lt_succ_of_le hle
      · intro j hj
        have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
        have hne : j ≠ 0 := by
          intro h0; subst h0; simp only [Fin.val_zero] at hlt; omega
        have hsp : (j.pred hne).succ = j := Fin.succ_pred j hne
        have hval : (j.pred hne).val + 1 = j.val := by
          rw [Fin.val_pred]; omega
        rw [hsp, hval]
    · refine Finset.sum_bij (fun j hj ↦ (⟨j.val, by
        have hnot : ¬ i.val < j.val := (Finset.mem_filter.mp hj).2
        omega⟩ : Fin (q + 2))) ?_ ?_ ?_ ?_
      · intro j hj
        have hnot : ¬ i.val < j.val := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro b hb
        have hle : b ≤ i := (Finset.mem_filter.mp hb).2
        refine ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        change ¬ i.val < b.val
        exact Nat.not_lt.mpr hle
      · intro j _
        rfl
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin (q + 2), ∑ j : Fin (q + 2) with i ≤ j,
      (-1 : R) ^ i.val * (-1 : R) ^ (j.val + 1) * F i j.succ) =
      ∑ p ∈ (Finset.univ : Finset (Fin (q + 2) × Fin (q + 2))).filter (fun p ↦ p.1 ≤ p.2),
        (-1 : R) ^ p.1.val * (-1 : R) ^ (p.2.val + 1) * F p.1 p.2.succ := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter]
  have h2 : (∑ i : Fin (q + 2), ∑ j : Fin (q + 2) with j ≤ i,
      (-1 : R) ^ i.val * (-1 : R) ^ j.val * F i j.castSucc) =
      ∑ p ∈ (Finset.univ : Finset (Fin (q + 2) × Fin (q + 2))).filter (fun p ↦ p.2 ≤ p.1),
        (-1 : R) ^ p.1.val * (-1 : R) ^ p.2.val * F p.1 p.2.castSucc := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter]
  rw [h1, h2]
  have hswap : (∑ p ∈ (Finset.univ : Finset (Fin (q + 2) × Fin (q + 2))).filter (fun p ↦ p.2 ≤ p.1),
      (-1 : R) ^ p.1.val * (-1 : R) ^ p.2.val * F p.1 p.2.castSucc) =
      -(∑ p ∈ (Finset.univ : Finset (Fin (q + 2) × Fin (q + 2))).filter (fun p ↦ p.1 ≤ p.2),
        (-1 : R) ^ p.1.val * (-1 : R) ^ (p.2.val + 1) * F p.1 p.2.succ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      exact ⟨(p.2, p.1), by simpa using hp, rfl⟩
    · intro p hp
      have hle : p.2 ≤ p.1 := (Finset.mem_filter.mp hp).2
      rw [hcomm p.2 p.1 hle, pow_succ]
      ring
  rw [hswap, add_neg_cancel]

/-- Additivity of `sBdry`. -/
theorem sBdry_add {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (c₁ c₂ : SChain X R (q + 1)) :
    sBdry X R (c₁ + c₂) = sBdry X R c₁ + sBdry X R c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Zero preservation of `sBdry`. -/
@[simp]
theorem sBdry_zero {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ} :
    sBdry X R (0 : SChain X R (q + 1)) = 0 :=
  Finsupp.sum_zero_index

/-- Formula for `sBdryCell` as an alternating sum of faces. -/
theorem sBdryCell_eq {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (σ : X.Simplex (q + 1)) :
    sBdryCell X R σ = ∑ i : Fin (q + 2), Finsupp.single (X.face i σ) ((-1 : R) ^ i.val) := by
  rfl

/-- Evaluation of `sBdry` on a single basis chain. -/
theorem sBdry_single {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (σ : X.Simplex (q + 1)) (r : R) :
    sBdry X R (Finsupp.single σ r) = r • sBdryCell X R σ :=
  Finsupp.sum_single_index (zero_smul R _)

/-- Scalar linearity of `sBdry`. -/
theorem sBdry_smul {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (a : R) (c : SChain X R (q + 1)) :
    sBdry X R (a • c) = a • sBdry X R c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [smul_add, sBdry_add, sBdry_add, smul_add, h₁, h₂]
  · intro σ r
    rw [Finsupp.smul_single, smul_eq_mul, sBdry_single, sBdry_single, mul_smul]

/-- Negation linearity of `sBdry`. -/
theorem sBdry_neg {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (c : SChain X R (q + 1)) :
    sBdry X R (-c) = -sBdry X R c := by
  simpa using sBdry_smul (-1 : R) c

/-- Subtraction linearity of `sBdry`. -/
theorem sBdry_sub {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (c₁ c₂ : SChain X R (q + 1)) :
    sBdry X R (c₁ - c₂) = sBdry X R c₁ - sBdry X R c₂ := by
  rw [sub_eq_add_neg, sBdry_add, sBdry_neg, ← sub_eq_add_neg]

/-- Additivity of `sAug`. -/
theorem sAug_add {X : SemiSimplicialSet} {R : Type*} [CommRing R]
    (c₁ c₂ : SChain X R 0) :
    sAug X R (c₁ + c₂) = sAug X R c₁ + sAug X R c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Zero preservation of `sAug`. -/
@[simp]
theorem sAug_zero {X : SemiSimplicialSet} {R : Type*} [CommRing R] :
    sAug X R (0 : SChain X R 0) = 0 :=
  Finsupp.sum_zero_index

/-- Evaluation of `sAug` on a single basis chain. -/
theorem sAug_single {X : SemiSimplicialSet} {R : Type*} [CommRing R]
    (v : X.Simplex 0) (r : R) :
    sAug X R (Finsupp.single v r) = r :=
  Finsupp.sum_single_index rfl

/-- Scalar linearity of `sAug`. -/
theorem sAug_smul {X : SemiSimplicialSet} {R : Type*} [CommRing R]
    (a : R) (c : SChain X R 0) :
    sAug X R (a • c) = a * sAug X R c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [smul_add, sAug_add, sAug_add, h₁, h₂, mul_add]
  · intro v r
    rw [Finsupp.smul_single, smul_eq_mul, sAug_single, sAug_single]

/-- Subtraction linearity of `sAug`. -/
theorem sAug_sub {X : SemiSimplicialSet} {R : Type*} [CommRing R]
    (c₁ c₂ : SChain X R 0) :
    sAug X R (c₁ - c₂) = sAug X R c₁ - sAug X R c₂ := by
  have hneg : sAug X R (-c₂) = -sAug X R c₂ := by
    simpa using sAug_smul (-1 : R) c₂
  rw [sub_eq_add_neg, sAug_add, hneg, ← sub_eq_add_neg]

/-- Additivity of `evalSCochain` in the chain argument. -/
theorem evalSCochain_add {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) (c₁ c₂ : SChain X R q) :
    evalSCochain φ (c₁ + c₂) = evalSCochain φ c₁ + evalSCochain φ c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Zero preservation of `evalSCochain`. -/
@[simp]
theorem evalSCochain_zero {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) :
    evalSCochain φ (0 : SChain X R q) = 0 :=
  Finsupp.sum_zero_index

/-- Evaluation of a cochain on a single basis chain. -/
theorem evalSCochain_single {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) (σ : X.Simplex q) (r : R) :
    evalSCochain φ (Finsupp.single σ r) = r * φ σ :=
  Finsupp.sum_single_index (zero_mul _)

/-- Scalar linearity of `evalSCochain` in the chain argument. -/
theorem evalSCochain_smul {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) (a : R) (c : SChain X R q) :
    evalSCochain φ (a • c) = a * evalSCochain φ c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [smul_add, evalSCochain_add, evalSCochain_add, h₁, h₂, mul_add]
  · intro σ r
    rw [Finsupp.smul_single, smul_eq_mul, evalSCochain_single, evalSCochain_single, mul_assoc]

/-- Subtraction linearity of `evalSCochain` in the chain argument. -/
theorem evalSCochain_sub {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) (c₁ c₂ : SChain X R q) :
    evalSCochain φ (c₁ - c₂) = evalSCochain φ c₁ - evalSCochain φ c₂ := by
  have hneg : evalSCochain φ (-c₂) = -evalSCochain φ c₂ := by
    simpa using evalSCochain_smul φ (-1 : R) c₂
  rw [sub_eq_add_neg, evalSCochain_add, hneg, ← sub_eq_add_neg]

/-- Zero preservation of `actSChain`. -/
@[simp]
theorem actSChain_zero {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {q : ℕ} (g : G) :
    actSChain aX g (0 : SChain X R q) = 0 := by
  change (0 : SChain X R q).sum (fun σ r ↦ Finsupp.single (aX.act g σ) r) = 0
  exact Finsupp.sum_zero_index

/-- Additivity of `actSChain`. -/
theorem actSChain_add {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {q : ℕ} (g : G)
    (c₁ c₂ : SChain X R q) :
    actSChain aX g (c₁ + c₂) = actSChain aX g c₁ + actSChain aX g c₂ := by
  change (c₁ + c₂).sum (fun σ r ↦ Finsupp.single (aX.act g σ) r) = _
  exact Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _)
    (fun _ _ _ ↦ Finsupp.single_add _ _ _)

/-- Action on a single basis chain. -/
theorem actSChain_single {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {q : ℕ} (g : G)
    (σ : X.Simplex q) (r : R) :
    actSChain aX g (Finsupp.single σ r) = Finsupp.single (aX.act g σ) r := by
  change (Finsupp.single σ r).sum (fun τ s ↦ Finsupp.single (aX.act g τ) s) = _
  exact Finsupp.sum_single_index (Finsupp.single_zero _)

/-- Scalar linearity of `actSChain`. -/
theorem actSChain_smul {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {q : ℕ} (g : G)
    (a : R) (c : SChain X R q) :
    actSChain aX g (a • c) = a • actSChain aX g c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [smul_add, actSChain_add, actSChain_add, smul_add, h₁, h₂]
  · intro σ r
    rw [Finsupp.smul_single, smul_eq_mul, actSChain_single, actSChain_single,
      Finsupp.smul_single, smul_eq_mul]

/-- Zero group element acts trivially on chains. -/
theorem actSChain_zero_group {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {q : ℕ} (c : SChain X R q) :
    actSChain aX 0 c = c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [actSChain_add, h₁, h₂]
  · intro σ r; rw [actSChain_single, aX.act_zero]

/-- Associativity of `actSChain`. -/
theorem actSChain_actSChain {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {q : ℕ} (g h : G) (c : SChain X R q) :
    actSChain aX g (actSChain aX h c) = actSChain aX (g + h) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [actSChain_add, actSChain_add, actSChain_add, h₁, h₂]
  · intro σ r; rw [actSChain_single, actSChain_single, actSChain_single, aX.act_add]

/-- `actSChain` commutes with `sBdry`. -/
theorem actSChain_sBdry {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) {q : ℕ} (g : G) (c : SChain X R (q + 1)) :
    actSChain aX g (sBdry X R c) = sBdry X R (actSChain aX g c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [sBdry_add, actSChain_add, actSChain_add, sBdry_add, h₁, h₂]
  · intro σ r
    rw [sBdry_single, actSChain_smul, actSChain_single, sBdry_single]
    congr 1
    rw [sBdryCell_eq, sBdryCell_eq]
    have hsum : ∀ (s : Finset (Fin (q + 2))) (f : Fin (q + 2) → SChain X R q),
        actSChain aX g (∑ i ∈ s, f i) = ∑ i ∈ s, actSChain aX g (f i) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, actSChain_add, ih, Finset.sum_insert ha]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [actSChain_single, SemiSimplicialSet.face, SemiSimplicialSet.face, aX.act_map]

/-- `actSChain` preserves `sAug`. -/
theorem sAug_actSChain {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) (g : G) (c : SChain X R 0) :
    sAug X R (actSChain aX g c) = sAug X R c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [actSChain_add, sAug_add, sAug_add, h₁, h₂]
  · intro v r; rw [actSChain_single, sAug_single, sAug_single]

/-- Evaluation of a `G`-invariant cochain is invariant under `actSChain`. -/
theorem evalSCochain_actSChain {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] {q : ℕ} {aX : FreeGAction G X} {φ : SCochain X R q}
    (hφ : IsGInvariantSCochain aX φ) (g : G) (c : SChain X R q) :
    evalSCochain φ (actSChain aX g c) = evalSCochain φ c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [actSChain_add, evalSCochain_add, evalSCochain_add, h₁, h₂]
  · intro σ r; rw [actSChain_single, evalSCochain_single, evalSCochain_single, hφ]

/-- Zero preservation of `pushforwardSChain`. -/
@[simp]
theorem pushforwardSChain_zero {X Y : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (f : SemiSimplicialMap X Y) :
    pushforwardSChain f (0 : SChain X R q) = 0 :=
  Finsupp.sum_zero_index

/-- Additivity of `pushforwardSChain`. -/
theorem pushforwardSChain_add {X Y : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (f : SemiSimplicialMap X Y) (c₁ c₂ : SChain X R q) :
    pushforwardSChain f (c₁ + c₂) = pushforwardSChain f c₁ + pushforwardSChain f c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _) (fun _ _ _ ↦ Finsupp.single_add _ _ _)

/-- Pushforward of a single basis chain. -/
theorem pushforwardSChain_single {X Y : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (f : SemiSimplicialMap X Y) (σ : X.Simplex q) (r : R) :
    pushforwardSChain f (Finsupp.single σ r) = Finsupp.single (f.toFun σ) r :=
  Finsupp.sum_single_index (Finsupp.single_zero _)

/-- Scalar linearity of `pushforwardSChain`. -/
theorem pushforwardSChain_smul {X Y : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (f : SemiSimplicialMap X Y) (a : R) (c : SChain X R q) :
    pushforwardSChain f (a • c) = a • pushforwardSChain f c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [smul_add, pushforwardSChain_add, pushforwardSChain_add, smul_add, h₁, h₂]
  · intro σ r
    rw [Finsupp.smul_single, smul_eq_mul, pushforwardSChain_single, pushforwardSChain_single,
      Finsupp.smul_single, smul_eq_mul]

/-- `pushforwardSChain` commutes with `sBdry`. -/
theorem pushforwardSChain_sBdry {X Y : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (f : SemiSimplicialMap X Y) (c : SChain X R (q + 1)) :
    pushforwardSChain f (sBdry X R c) = sBdry Y R (pushforwardSChain f c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [sBdry_add, pushforwardSChain_add, pushforwardSChain_add, sBdry_add, h₁, h₂]
  · intro σ r
    rw [sBdry_single, pushforwardSChain_smul, pushforwardSChain_single, sBdry_single]
    congr 1
    rw [sBdryCell_eq, sBdryCell_eq]
    have hsum : ∀ (s : Finset (Fin (q + 2))) (g : Fin (q + 2) → SChain X R q),
        pushforwardSChain f (∑ i ∈ s, g i) = ∑ i ∈ s, pushforwardSChain f (g i) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, pushforwardSChain_add, ih, Finset.sum_insert ha]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pushforwardSChain_single, SemiSimplicialSet.face, SemiSimplicialSet.face, f.map_eq]

/-- `pushforwardSChain` preserves `sAug`. -/
theorem sAug_pushforwardSChain {X Y : SemiSimplicialSet} {R : Type*} [CommRing R]
    (f : SemiSimplicialMap X Y) (c : SChain X R 0) :
    sAug Y R (pushforwardSChain f c) = sAug X R c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [pushforwardSChain_add, sAug_add, sAug_add, h₁, h₂]
  · intro v r; rw [pushforwardSChain_single, sAug_single, sAug_single]

/-- `pushforwardSChain` along an equivariant map commutes with `actSChain`. -/
theorem pushforwardSChain_actSChain {G : Type*} [AddCommGroup G] {X Y : SemiSimplicialSet}
    {R : Type*} [CommRing R] {aX : FreeGAction G X} {aY : FreeGAction G Y}
    (f : EquivSemiSimplicialMap aX aY) {q : ℕ} (g : G) (c : SChain X R q) :
    pushforwardSChain f.toSemiSimplicialMap (actSChain aX g c) =
      actSChain aY g (pushforwardSChain f.toSemiSimplicialMap c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [actSChain_add, pushforwardSChain_add, pushforwardSChain_add, actSChain_add, h₁, h₂]
  · intro σ r
    rw [actSChain_single, pushforwardSChain_single, pushforwardSChain_single, actSChain_single,
      f.equivariant]

/-- Boundary of a boundary vanishes: `∂ ∘ ∂ = 0`. -/
theorem sBdry_sBdry {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (c : SChain X R (q + 2)) :
    sBdry X R (sBdry X R c) = 0 := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [sBdry_add, sBdry_add, h₁, h₂, add_zero]
  · intro σ r
    rw [sBdry_single, sBdry_smul]
    suffices h : sBdry X R (sBdryCell X R σ) = 0 by rw [h, smul_zero]
    unfold sBdryCell
    have hsum : ∀ (s : Finset (Fin (q + 3))) (f : Fin (q + 3) → SChain X R (q + 1)),
        sBdry X R (∑ j ∈ s, f j) = ∑ j ∈ s, sBdry X R (f j) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, sBdry_add, ih, Finset.sum_insert ha]
    rw [hsum]
    ext τ
    classical
    have hfinapp : ∀ {ι α : Type} (s : Finset ι) (f : ι → α →₀ R) (x : α),
        (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
      intro ι α s f x
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
    simp only [sBdry_single, sBdryCell, hfinapp,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Finset.mul_sum, Finsupp.zero_apply]
    rw [Finset.sum_comm]
    have hcomm : ∀ (i j : Fin (q + 2)), i ≤ j →
        (if X.face i (X.face j.succ σ) = τ then (1 : R) else 0) =
        (if X.face j (X.face i.castSucc σ) = τ then (1 : R) else 0) := by
      intro i j hij
      rw [X.face_face hij]
    have h0 := sum_fin_succ_alternating_cancel
      (fun (i : Fin (q + 2)) (j : Fin (q + 3)) ↦ if X.face i (X.face j σ) = τ then (1 : R) else 0)
      hcomm
    trans (∑ i : Fin (q + 2), ∑ j : Fin (q + 3),
      (-1 : R) ^ i.val * (-1 : R) ^ j.val * (if X.face i (X.face j σ) = τ then (1 : R) else 0))
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases heq : X.face i (X.face j σ) = τ
      · simp [heq, mul_comm]
      · simp [heq]
    · exact h0

/-- Augmentation kills boundaries: `ε ∘ ∂ = 0`. -/
theorem sAug_sBdry {X : SemiSimplicialSet} {R : Type*} [CommRing R]
    (c : SChain X R 1) :
    sAug X R (sBdry X R c) = 0 := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [sBdry_add, sAug_add, h₁, h₂, add_zero]
  · intro σ r
    rw [sBdry_single]
    unfold sBdryCell sAug
    have hsmul : r • (∑ i : Fin 2, Finsupp.single (X.face i σ) ((-1 : R) ^ i.val)) =
        Finsupp.single (X.face 0 σ) r + Finsupp.single (X.face 1 σ) (-r) := by
      rw [Fin.sum_univ_two]
      simp [Finsupp.smul_single]
    rw [hsmul, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, add_neg_cancel]

/-- Coboundary of a coboundary vanishes: `δ ∘ δ = 0`. -/
theorem sCobdry_sCobdry {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) :
    sCobdry (sCobdry φ) = 0 := by
  funext σ
  simp only [sCobdry, Pi.zero_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h := sum_fin_succ_alternating_cancel
    (fun (i : Fin (q + 2)) (j : Fin (q + 3)) ↦ φ (X.face i (X.face j σ)))
    (fun i j hij ↦ congrArg φ (X.face_face hij σ))
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Linearity of `sCobdry` under addition. -/
theorem sCobdry_add {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ ψ : SCochain X R q) :
    sCobdry (φ + ψ) = sCobdry φ + sCobdry ψ := by
  funext σ
  simp only [sCobdry, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `sCobdry` under subtraction. -/
theorem sCobdry_sub {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ ψ : SCochain X R q) :
    sCobdry (φ - ψ) = sCobdry φ - sCobdry ψ := by
  funext σ
  simp only [sCobdry, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `sCobdry` under scalar multiplication. -/
theorem sCobdry_smul {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (a : R) (φ : SCochain X R q) :
    sCobdry (a • φ) = a • sCobdry φ := by
  funext σ
  simp only [sCobdry, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Adjointness of `sCobdry` and `sBdry` under `evalSCochain`. -/
theorem evalSCochain_sCobdry {X : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (φ : SCochain X R q) (c : SChain X R (q + 1)) :
    evalSCochain (sCobdry φ) c = evalSCochain φ (sBdry X R c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [evalSCochain_add, sBdry_add, evalSCochain_add, h₁, h₂]
  · intro σ r
    rw [sBdry_single, evalSCochain_single]
    unfold evalSCochain sCobdry sBdryCell
    have hsum : ∀ (s : Finset (Fin (q + 2))) (f : Fin (q + 2) → SChain X R q),
        (r • ∑ i ∈ s, f i).sum (fun τ a ↦ a * φ τ) =
        ∑ i ∈ s, (r • f i).sum (fun τ a ↦ a * φ τ) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, smul_add,
          Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
          ih, Finset.sum_insert ha]
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.smul_single, Finsupp.sum_single_index (zero_mul _)]
    ring

/-- Pullback commutes with `sCobdry`. -/
theorem pullbackSCochain_sCobdry {X Y : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (f : SemiSimplicialMap X Y) (φ : SCochain Y R q) :
    pullbackSCochain f (sCobdry φ) = sCobdry (pullbackSCochain f φ) := by
  funext σ
  simp only [pullbackSCochain, sCobdry, SemiSimplicialSet.face, f.map_eq]

/-- Pullback commutes with `sCup`. -/
theorem pullbackSCochain_sCup {X Y : SemiSimplicialSet} {R : Type*} [CommRing R] {a b c : ℕ}
    (hc : a + b = c) (f : SemiSimplicialMap X Y) (φ : SCochain Y R a) (ψ : SCochain Y R b) :
    pullbackSCochain f (sCup hc φ ψ) = sCup hc (pullbackSCochain f φ) (pullbackSCochain f ψ) := by
  funext σ
  simp only [pullbackSCochain, sCup, f.map_eq]

/-- Pullback commutes with `sCupPow`. -/
theorem pullbackSCochain_sCupPow {X Y : SemiSimplicialSet} {R : Type*} [CommRing R]
    (f : SemiSimplicialMap X Y) (d : ℕ) :
    ∀ {m : ℕ} (φs : Fin m → SCochain Y R d),
      pullbackSCochain f (sCupPow d φs) = sCupPow d (fun i ↦ pullbackSCochain f (φs i))
  | 0, _ => rfl
  | _ + 1, φs => by
    simp only [sCupPow, pullbackSCochain_sCup, pullbackSCochain_sCupPow]

/-- `G`-invariance is preserved by `sCobdry`. -/
theorem isGInvariant_sCobdry {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] {q : ℕ} {aX : FreeGAction G X} {φ : SCochain X R q}
    (hφ : IsGInvariantSCochain aX φ) :
    IsGInvariantSCochain aX (sCobdry φ) := by
  intro g σ
  simp only [sCobdry, SemiSimplicialSet.face]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← aX.act_map, hφ]

/-- `G`-invariance is preserved by `sCup`. -/
theorem isGInvariant_sCup {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] {a b c : ℕ} (hc : a + b = c) {aX : FreeGAction G X}
    {φ : SCochain X R a} {ψ : SCochain X R b}
    (hφ : IsGInvariantSCochain aX φ) (hψ : IsGInvariantSCochain aX ψ) :
    IsGInvariantSCochain aX (sCup hc φ ψ) := by
  intro g σ
  simp only [sCup]
  rw [← aX.act_map, ← aX.act_map, hφ, hψ]

/-- `G`-invariance is preserved by `sCupPow`. -/
theorem isGInvariant_sCupPow {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] {aX : FreeGAction G X} (d : ℕ) :
    ∀ {m : ℕ} {φs : Fin m → SCochain X R d},
      (∀ i, IsGInvariantSCochain aX (φs i)) → IsGInvariantSCochain aX (sCupPow d φs)
  | 0, _, _ => fun _ _ ↦ rfl
  | _ + 1, _, h =>
    isGInvariant_sCup rfl (isGInvariant_sCupPow d fun i ↦ h i.castSucc) (h (Fin.last _))

/-- `G`-invariance is preserved by equivariant pullback. -/
theorem isGInvariant_pullback {G : Type*} [AddCommGroup G] {X Y : SemiSimplicialSet}
    {R : Type*} {q : ℕ} {aX : FreeGAction G X} {aY : FreeGAction G Y}
    (f : EquivSemiSimplicialMap aX aY) {φ : SCochain Y R q}
    (hφ : IsGInvariantSCochain aY φ) :
    IsGInvariantSCochain aX (pullbackSCochain f.toSemiSimplicialMap φ) := by
  intro g σ
  simp only [pullbackSCochain, f.equivariant]
  exact hφ g _

/-- Evaluation of a pulled-back cochain equals evaluation on the pushed-forward chain. -/
theorem evalSCochain_pullback {X Y : SemiSimplicialSet} {R : Type*} [CommRing R] {q : ℕ}
    (f : SemiSimplicialMap X Y) (φ : SCochain Y R q) (c : SChain X R q) :
    evalSCochain (pullbackSCochain f φ) c = evalSCochain φ (pushforwardSChain f c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp [pushforwardSChain]
  · intro c₁ c₂ h₁ h₂
    have hpf : pushforwardSChain f (c₁ + c₂) = pushforwardSChain f c₁ + pushforwardSChain f c₂ :=
      Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _) (fun _ _ _ ↦ Finsupp.single_add _ _ _)
    rw [evalSCochain_add, hpf, evalSCochain_add, h₁, h₂]
  · intro σ r
    simp [evalSCochain, pullbackSCochain, pushforwardSChain]

/-- **Alexander–Whitney Leibniz rule** on any `(c + 1)`-simplex `σ` with `a + b = c`. -/
theorem sCobdry_sCup_apply {X : SemiSimplicialSet} {R : Type*} [CommRing R] {a b c : ℕ}
    (hc : a + b = c) (φ : SCochain X R a) (ψ : SCochain X R b) (σ : X.Simplex (c + 1)) :
    sCobdry (sCup hc φ ψ) σ =
      sCup (by omega : (a + 1) + b = c + 1) (sCobdry φ) ψ σ +
      (-1 : R) ^ a * sCup (by omega : a + (b + 1) = c + 1) φ (sCobdry ψ) σ := by
  subst hc
  classical
  have hfront_le : ∀ (i : Fin (a + b + 2)) (hi : i.val ≤ a),
      (frontEmb a (by omega : a ≤ a + b)).trans (Fin.succAboveOrderEmb i) =
      (Fin.succAboveOrderEmb ⟨i.val, by omega⟩).trans
        (frontEmb (a + 1) (by omega : a + 1 ≤ a + b + 1)) := by
    intro i hi
    apply RelEmbedding.ext; intro k; apply Fin.ext
    simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
      frontEmb_apply, Fin.succAbove]
    split_ifs <;>
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, frontEmb_apply] at * <;> omega
  have hback_le : ∀ (i : Fin (a + b + 2)) (hi : i.val ≤ a),
      (backEmb a b rfl).trans (Fin.succAboveOrderEmb i) =
      backEmb (a + 1) b (by omega) := by
    intro i hi
    apply RelEmbedding.ext; intro k; apply Fin.ext
    simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
      backEmb_apply, Fin.succAbove]
    split_ifs <;>
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, backEmb_apply] at * <;> omega
  have hfront_ge : ∀ (i : Fin (a + b + 2)) (hi : a + 1 ≤ i.val),
      (frontEmb a (by omega : a ≤ a + b)).trans (Fin.succAboveOrderEmb i) =
      frontEmb a (by omega : a ≤ a + b + 1) := by
    intro i hi
    apply RelEmbedding.ext; intro k; apply Fin.ext
    simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
      frontEmb_apply, Fin.succAbove]
    split_ifs <;>
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, frontEmb_apply] at *
    omega
  have hback_ge : ∀ (i : Fin (a + b + 2)) (hi : a + 1 ≤ i.val),
      (backEmb a b rfl).trans (Fin.succAboveOrderEmb i) =
      (Fin.succAboveOrderEmb ⟨i.val - a, by omega⟩).trans (backEmb a (b + 1) (by omega)) := by
    intro i hi
    apply RelEmbedding.ext; intro k; apply Fin.ext
    simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
      backEmb_apply, Fin.succAbove]
    split_ifs <;>
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, backEmb_apply] at * <;> omega
  have hmid_front : (Fin.succAboveOrderEmb (Fin.last (a + 1))).trans
      (frontEmb (a + 1) (by omega : a + 1 ≤ a + b + 1)) =
      frontEmb a (by omega : a ≤ a + b + 1) := by
    apply RelEmbedding.ext; intro k; apply Fin.ext
    simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
      frontEmb_apply, Fin.succAbove_last, Fin.val_castSucc]
  have hmid_back : (Fin.succAboveOrderEmb (0 : Fin (b + 2))).trans
      (backEmb a (b + 1) (by omega : a + (b + 1) = a + b + 1)) =
      backEmb (a + 1) b (by omega) := by
    apply RelEmbedding.ext; intro k; apply Fin.ext
    simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
      backEmb_apply, Fin.succAbove_zero, Fin.val_succ]
    omega
  unfold sCobdry sCup
  have hsplit_lhs :
      (∑ i : Fin (a + b + 2), (-1 : R) ^ i.val *
        (φ (X.map (frontEmb a (by omega)) (X.face i σ)) *
          ψ (X.map (backEmb a b rfl) (X.face i σ)))) =
      (∑ j : Fin (a + 1), (-1 : R) ^ j.val *
        φ (X.face j.castSucc (X.map (frontEmb (a + 1) (by omega)) σ)) *
        ψ (X.map (backEmb (a + 1) b (by omega)) σ)) +
      (∑ j : Fin (b + 1), (-1 : R) ^ (a + 1 + j.val) *
        φ (X.map (frontEmb a (by omega)) σ) *
        ψ (X.face j.succ (X.map (backEmb a (b + 1) (by omega)) σ))) := by
    let P : Fin (a + b + 2) → Prop := fun i ↦ i.val ≤ a
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    congr 1
    · refine Finset.sum_bij (fun i hi ↦ (⟨i.val, by
        have h : i.val ≤ a := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (a + 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        refine ⟨⟨j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        change j.val ≤ a; have := j.isLt; omega
      · intro i hi
        have hle : i.val ≤ a := (Finset.mem_filter.mp hi).2
        simp only [SemiSimplicialSet.face, ← X.map_comp,
          hfront_le i hle, hback_le i hle, mul_assoc]
        rfl
    · refine Finset.sum_bij (fun i hi ↦ (⟨i.val - (a + 1), by
        have h : ¬ i.val ≤ a := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (b + 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : ¬ i₁.val ≤ a := (Finset.mem_filter.mp hi₁).2
        have h2 : ¬ i₂.val ≤ a := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.val - (a + 1) = i₂.val - (a + 1) := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨a + 1 + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp)⟩
        change ¬ a + 1 + j.val ≤ a; omega
      · intro i hi
        have hge : a + 1 ≤ i.val := by
          have h : ¬ i.val ≤ a := (Finset.mem_filter.mp hi).2; omega
        have hi_eq : a + 1 + (i.val - (a + 1)) = i.val := by omega
        have hsub : (⟨i.val - (a + 1), by omega⟩ : Fin (b + 1)).succ =
            (⟨i.val - a, by omega⟩ : Fin (b + 2)) := Fin.ext (by simp; omega)
        simp only [SemiSimplicialSet.face, ← X.map_comp,
          hfront_ge i hge, hback_ge i hge, hi_eq, hsub, mul_assoc]
  rw [hsplit_lhs]
  conv_rhs =>
    dsimp only
    arg 1; arg 1; rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    arg 2; arg 2; arg 2; rw [Fin.sum_univ_succ]
  simp only [Fin.val_last, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    SemiSimplicialSet.face, ← X.map_comp, hmid_front, hmid_back]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  have hcancel :
      (-1 : R) ^ (a + 1) * φ (X.map (frontEmb a (by omega)) σ) *
        ψ (X.map (backEmb (a + 1) b (by omega)) σ) +
      (-1 : R) ^ a * (φ (X.map (frontEmb a (by omega)) σ) *
        ψ (X.map (backEmb (a + 1) b (by omega)) σ)) = 0 := by
    rw [pow_succ]; ring
  have hsum2 :
      (∑ j : Fin (b + 1), (-1 : R) ^ (a + 1 + j.val) *
        φ (X.map (frontEmb a (by omega)) σ) *
        ψ (X.map ((Fin.succAboveOrderEmb j.succ).trans (backEmb a (b + 1) (by omega))) σ)) =
      ∑ j : Fin (b + 1), (-1 : R) ^ a * (φ (X.map (frontEmb a (by omega)) σ) *
        ((-1 : R) ^ (j.val + 1) *
          ψ (X.map ((Fin.succAboveOrderEmb j.succ).trans (backEmb a (b + 1) (by omega))) σ))) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show a + 1 + j.val = a + (j.val + 1) by omega, pow_add]
    ring
  rw [hsum2]
  have hsum1 :
      (∑ j : Fin (a + 1), (-1 : R) ^ j.val *
        φ (X.map ((Fin.succAboveOrderEmb j.castSucc).trans (frontEmb (a + 1) (by omega))) σ) *
        ψ (X.map (backEmb (a + 1) b (by omega)) σ)) =
      ∑ j : Fin (a + 1), (-1 : R) ^ j.castSucc.val *
        φ (X.map ((Fin.succAboveOrderEmb j.castSucc).trans (frontEmb (a + 1) (by omega))) σ) *
        ψ (X.map (backEmb (a + 1) b (by omega)) σ) := rfl
  rw [hsum1]
  have heq : ∀ (x y z w : R), z + w = 0 → x + y = (x + z) + (w + y) := fun x y z w h ↦ by
    calc x + y = x + 0 + y := by ring
      _ = x + (z + w) + y := by rw [← h]
      _ = (x + z) + (w + y) := by ring
  exact heq _ _ _ _ hcancel

/-- Cup product of two cocycles is a cocycle. -/
theorem sCobdry_sCup_of_cocycles {X : SemiSimplicialSet} {R : Type*} [CommRing R] {a b c : ℕ}
    (hc : a + b = c) {φ : SCochain X R a} {ψ : SCochain X R b}
    (hφ : sCobdry φ = 0) (hψ : sCobdry ψ = 0) :
    sCobdry (sCup hc φ ψ) = 0 := by
  funext σ
  rw [sCobdry_sCup_apply hc, hφ, hψ]
  simp [sCup]

/-- Iterated cup product of cocycles is a cocycle. -/
theorem sCobdry_sCupPow_of_cocycles {X : SemiSimplicialSet} {R : Type*} [CommRing R] (d : ℕ) :
    ∀ {m : ℕ} {φs : Fin m → SCochain X R d},
      (∀ i, sCobdry (φs i) = 0) → sCobdry (sCupPow d φs) = 0
  | 0, _, _ => by
    funext σ
    simp only [sCupPow, sCobdry, Pi.zero_apply]
    have h0 : d * 0 + 2 = 2 := by simp
    have hsum : (∑ i : Fin (d * 0 + 2), (-1 : R) ^ i.val * 1) =
        ∑ i : Fin 2, (-1 : R) ^ i.val * 1 := by
      refine Finset.sum_bij (fun i _ ↦ Fin.cast h0 i)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.cast_injective h0 h)
        (fun j _ ↦ ⟨Fin.cast h0.symm j, Finset.mem_univ _, by ext; simp⟩) (fun _ _ ↦ rfl)
    rw [hsum, Fin.sum_univ_two]
    simp
  | _ + 1, _, h =>
    sCobdry_sCup_of_cocycles rfl
      (sCobdry_sCupPow_of_cocycles d fun i ↦ h i.castSucc) (h (Fin.last _))

/-- Cup product of a cocycle on the left and a coboundary on the right is a coboundary. -/
theorem sCup_sCobdry_right {X : SemiSimplicialSet} {R : Type*} [CommRing R] {a b c : ℕ}
    (hc : a + (b + 1) = c + 1) {φ : SCochain X R a} (hφ : sCobdry φ = 0)
    (η : SCochain X R b) :
    sCup hc φ (sCobdry η) = sCobdry (((-1 : R) ^ a) • sCup (by omega : a + b = c) φ η) := by
  funext σ
  rw [sCobdry_smul, Pi.smul_apply, smul_eq_mul, sCobdry_sCup_apply (by omega : a + b = c), hφ]
  simp only [sCup, Pi.zero_apply, zero_mul, zero_add]
  have hsq : (-1 : R) ^ a * (-1 : R) ^ a = 1 := by
    rw [← mul_pow]; simp
  calc φ (X.map (frontEmb a (by omega)) σ) * sCobdry η (X.map (backEmb a (b + 1) hc) σ)
      = 1 * (φ (X.map (frontEmb a (by omega)) σ) *
          sCobdry η (X.map (backEmb a (b + 1) hc) σ)) := by ring
    _ = ((-1 : R) ^ a * (-1 : R) ^ a) *
        (φ (X.map (frontEmb a (by omega)) σ) *
          sCobdry η (X.map (backEmb a (b + 1) hc) σ)) := by rw [hsq]
    _ = (-1 : R) ^ a * ((-1 : R) ^ a *
        (φ (X.map (frontEmb a (by omega)) σ) *
          sCobdry η (X.map (backEmb a (b + 1) hc) σ))) := by ring

/-- Cup product of a coboundary on the left and a cocycle on the right is a coboundary. -/
theorem sCup_sCobdry_left {X : SemiSimplicialSet} {R : Type*} [CommRing R] {a b c : ℕ}
    (hc : (a + 1) + b = c + 1) (η : SCochain X R a) {ψ : SCochain X R b}
    (hψ : sCobdry ψ = 0) :
    sCup hc (sCobdry η) ψ = sCobdry (sCup (by omega : a + b = c) η ψ) := by
  funext σ
  rw [sCobdry_sCup_apply (by omega : a + b = c), hψ]
  simp [sCup]

/-- Order embedding witnessing `p = q` on `Fin (p + 1) ↪o Fin (q + 1)`. -/
@[expose]
def eqEmb {p q : ℕ} (h : p = q) : Fin (p + 1) ↪o Fin (q + 1) :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by omega⟩) (fun _ _ hlt ↦ hlt)

@[simp]
theorem eqEmb_apply {p q : ℕ} (h : p = q) (i : Fin (p + 1)) : (eqEmb h i).val = i.val := rfl

/-- Reindex a cochain across an equality of degrees using `X.map (eqEmb h)`. -/
@[expose]
def sReindex {X : SemiSimplicialSet} {R : Type*} {p q : ℕ} (h : p = q)
    (φ : SCochain X R p) : SCochain X R q :=
  fun σ ↦ φ (X.map (eqEmb h) σ)

/-- `sReindex` preserves `G`-invariance. -/
theorem isGInvariant_sReindex {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet} {R : Type*}
    {p q : ℕ} (h : p = q) {aX : FreeGAction G X} {φ : SCochain X R p}
    (hφ : IsGInvariantSCochain aX φ) :
    IsGInvariantSCochain aX (sReindex h φ) := by
  intro g σ
  simp only [sReindex]
  rw [← aX.act_map, hφ]

/-- `sReindex` commutes with `sCobdry`. -/
theorem sCobdry_sReindex {X : SemiSimplicialSet} {R : Type*} [CommRing R] {p q : ℕ} (h : p = q)
    (φ : SCochain X R p) :
    sCobdry (sReindex h φ) = sReindex (congrArg (· + 1) h) (sCobdry φ) := by
  subst h
  have hrefl : ∀ m : ℕ, eqEmb (rfl : m = m) = RelEmbedding.refl (· ≤ ·) := fun m ↦ by
    apply RelEmbedding.ext; intro i; apply Fin.ext; rfl
  have h1 : sReindex rfl φ = φ := by funext σ; simp [sReindex, hrefl, X.map_id]
  have h2 : sReindex (rfl : p + 1 = p + 1) (sCobdry φ) = sCobdry φ := by
    funext σ; simp [sReindex, hrefl, X.map_id]
  rw [h1, h2]

/-- Replacing every factor in `sCupPow (d + 1)` by a cohomologous `G`-invariant cocycle shifts the
iterated cup product by the coboundary of a `G`-invariant cochain. -/
theorem exists_sCobdry_sCupPow_sub {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type*} [CommRing R] (aX : FreeGAction G X) (d : ℕ) :
    ∀ (m : ℕ) (φs ψs : Fin (m + 1) → SCochain X R (d + 1)),
      (∀ i, sCobdry (φs i) = 0) →
      (∀ i, IsGInvariantSCochain aX (φs i)) →
      (∀ i, ∃ h : SCochain X R d, IsGInvariantSCochain aX h ∧ ψs i = φs i - sCobdry h) →
      ∃ H : SCochain X R ((d + 1) * m + d),
        IsGInvariantSCochain aX H ∧
        sCupPow (d + 1) ψs = sCupPow (d + 1) φs - sCobdry H := by
  intro m
  induction m with
  | zero =>
    intro φs ψs _ _ hshift
    obtain ⟨h0, h0inv, h0eq⟩ := hshift 0
    have hdeg : d = (d + 1) * 0 + d := by simp
    refine ⟨sReindex hdeg h0, isGInvariant_sReindex hdeg h0inv, ?_⟩
    funext σ
    rw [Pi.sub_apply, sCobdry_sReindex]
    have hback : backEmb ((d + 1) * 0) (d + 1) rfl = eqEmb (congrArg (· + 1) hdeg) := by
      apply RelEmbedding.ext; intro j; apply Fin.ext; simp [backEmb_apply, eqEmb_apply]
    change 1 * ψs 0 (X.map (backEmb ((d + 1) * 0) (d + 1) rfl) σ) =
      1 * φs 0 (X.map (backEmb ((d + 1) * 0) (d + 1) rfl) σ) -
        sCobdry h0 (X.map (eqEmb (congrArg (· + 1) hdeg)) σ)
    rw [one_mul, one_mul, hback, h0eq, Pi.sub_apply]
  | succ m ih =>
    intro φs ψs hcoc hinv hshift
    let φs' : Fin (m + 1) → SCochain X R (d + 1) := fun i ↦ φs i.castSucc
    let ψs' : Fin (m + 1) → SCochain X R (d + 1) := fun i ↦ ψs i.castSucc
    obtain ⟨H₁, H₁inv, H₁eq⟩ := ih φs' ψs'
      (fun i ↦ hcoc i.castSucc) (fun i ↦ hinv i.castSucc) (fun i ↦ hshift i.castSucc)
    obtain ⟨hL, hLinv, hLeq⟩ := hshift (Fin.last (m + 1))
    let Φ₁ : SCochain X R ((d + 1) * (m + 1)) := sCupPow (d + 1) φs'
    let Ψ₁ : SCochain X R ((d + 1) * (m + 1)) := sCupPow (d + 1) ψs'
    have hΦ₁_coc : sCobdry Φ₁ = 0 := sCobdry_sCupPow_of_cocycles (d + 1) fun i ↦ hcoc i.castSucc
    have hΦ₁_inv : IsGInvariantSCochain aX Φ₁ :=
      isGInvariant_sCupPow (d + 1) fun i ↦ hinv i.castSucc
    have hΨ₁_coc : sCobdry Ψ₁ = 0 := by
      dsimp only [Ψ₁]
      rw [H₁eq, sCobdry_sub, hΦ₁_coc, sCobdry_sCobdry, sub_zero]
    have hΨ₁_inv : IsGInvariantSCochain aX Ψ₁ := by
      intro g σ
      dsimp only [Ψ₁]
      rw [H₁eq, Pi.sub_apply, Pi.sub_apply]
      have h1 : sCupPow (d + 1) φs' (aX.act g σ) = sCupPow (d + 1) φs' σ := hΦ₁_inv g σ
      rw [h1, isGInvariant_sCobdry H₁inv g σ]
    have hL_coc : sCobdry (φs (Fin.last (m + 1))) = 0 := hcoc (Fin.last (m + 1))
    have hc1 : (d + 1) * (m + 1) + d = (d + 1) * (m + 1) + d := rfl
    have hc2 : ((d + 1) * m + d) + (d + 1) = (d + 1) * (m + 1) + d := by ring
    let H : SCochain X R ((d + 1) * (m + 1) + d) :=
      ((-1 : R) ^ ((d + 1) * (m + 1))) • sCup hc1 Ψ₁ hL +
      sCup hc2 H₁ (φs (Fin.last (m + 1)))
    refine ⟨H, ?_, ?_⟩
    · intro g σ
      simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        isGInvariant_sCup hc1 hΨ₁_inv hLinv g σ,
        isGInvariant_sCup hc2 H₁inv (hinv (Fin.last (m + 1))) g σ]
    · funext σ
      rw [Pi.sub_apply]
      have hstep : sCupPow (d + 1) ψs σ = sCup rfl Ψ₁ (ψs (Fin.last (m + 1))) σ := rfl
      have hstep2 : sCupPow (d + 1) φs σ = sCup rfl Φ₁ (φs (Fin.last (m + 1))) σ := rfl
      rw [hstep, hstep2]
      have hsub1 : sCup rfl Ψ₁ (ψs (Fin.last (m + 1))) σ =
          sCup rfl Ψ₁ (φs (Fin.last (m + 1))) σ - sCup rfl Ψ₁ (sCobdry hL) σ := by
        simp only [sCup, hLeq, Pi.sub_apply, mul_sub]
      have hsub2 : sCup rfl Ψ₁ (φs (Fin.last (m + 1))) σ =
          sCup rfl Φ₁ (φs (Fin.last (m + 1))) σ -
            sCup (by ring : ((d + 1) * m + d + 1) + (d + 1) = (d + 1) * (m + 1 + 1))
              (sCobdry H₁) (φs (Fin.last (m + 1))) σ := by
        dsimp only [sCup, Ψ₁, Φ₁]
        rw [H₁eq, Pi.sub_apply, sub_mul]
        rfl
      have hR := congrFun (sCup_sCobdry_right (a := (d + 1) * (m + 1)) (b := d)
        (c := (d + 1) * (m + 1) + d) rfl hΨ₁_coc hL) σ
      have hL' := congrFun (sCup_sCobdry_left (a := (d + 1) * m + d) (b := d + 1)
        (c := (d + 1) * (m + 1) + d) (by ring) H₁ hL_coc) σ
      have hadd := congrFun (sCobdry_add
        (((-1 : R) ^ ((d + 1) * (m + 1))) • sCup hc1 Ψ₁ hL)
        (sCup hc2 H₁ (φs (Fin.last (m + 1))))) σ
      rw [hsub1, hsub2, hR, hL']
      change _ = _ - sCobdry (((-1 : R) ^ ((d + 1) * (m + 1))) • sCup hc1 Ψ₁ hL +
        sCup hc2 H₁ (φs (Fin.last (m + 1)))) σ
      rw [hadd, Pi.add_apply]
      ring

/-- **Subcomplex-cover vanishing**: if subcomplexes `U_0, ..., U_{m-1}` cover `X` and each
`d`-cochain `φ_i` vanishes on `U_i`, then `sCupPow d φs` vanishes identically on `X`. -/
theorem sCupPow_eq_zero_of_cover {X : SemiSimplicialSet} {R : Type*} [CommRing R] (d : ℕ)
    {m : ℕ} (U : Fin m → ∀ q : ℕ, Set (X.Simplex q))
    (hsub : ∀ (i : Fin m) {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1)) (σ : X.Simplex q),
      σ ∈ U i q → X.map α σ ∈ U i p)
    (φs : Fin m → SCochain X R d)
    (hvan : ∀ (i : Fin m) (σ : X.Simplex d), σ ∈ U i d → φs i σ = 0)
    (hcov : ∀ (q : ℕ) (σ : X.Simplex q), ∃ i : Fin m, σ ∈ U i q) :
    sCupPow d φs = 0 := by
  suffices h : ∀ (k : ℕ) (Uk : Fin k → ∀ q : ℕ, Set (X.Simplex q)),
      (∀ (i : Fin k) {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1)) (σ : X.Simplex q),
        σ ∈ Uk i q → X.map α σ ∈ Uk i p) →
      ∀ (ψs : Fin k → SCochain X R d),
      (∀ (i : Fin k) (σ : X.Simplex d), σ ∈ Uk i d → ψs i σ = 0) →
      ∀ (σ : X.Simplex (d * k)), (∃ i : Fin k, σ ∈ Uk i (d * k)) →
        sCupPow d ψs σ = 0 by
    funext σ
    exact h m U hsub φs hvan σ (hcov (d * m) σ)
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    intro Uk hsubk ψs hvank σ ⟨i, hi⟩
    change sCupPow d (fun r ↦ ψs r.castSucc) (X.map (frontEmb (d * k) (Nat.le_add_right _ _)) σ) *
      ψs (Fin.last k) (X.map (backEmb (d * k) d rfl) σ) = 0
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      have hback : X.map (backEmb (d * k) d rfl) σ ∈ Uk (Fin.last k) d :=
        hsubk (Fin.last k) (backEmb (d * k) d rfl) σ hlast
      rw [hvank (Fin.last k) _ hback, mul_zero]
    · intro j hj
      have hfront : X.map (frontEmb (d * k) (Nat.le_add_right _ _)) σ ∈
          Uk j.castSucc (d * k) :=
        hsubk j.castSucc (frontEmb (d * k) (Nat.le_add_right _ _)) σ hj
      have hz := ih (fun r ↦ Uk r.castSucc) (fun r ↦ hsubk r.castSucc)
        (fun r ↦ ψs r.castSucc) (fun r ↦ hvank r.castSucc)
        (X.map (frontEmb (d * k) (Nat.le_add_right _ _)) σ) ⟨j, hfront⟩
      rw [hz, zero_mul]

end Papers.arxiv_2509_16802
