module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyong Yan, "Hamiltonian Cycles in Signed
   and Multisigned Complete Graphs", arXiv:2502.10612 (v1), https://arxiv.org/abs/2502.10612v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ParitySigned
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Multisigned Graphs, the Hourglass Lemma, and Fan Triangulation of Cycles

This module formalizes the foundational definitions and cycle-decomposition lemmas from Xiyong Yan,
"Hamiltonian Cycles in Signed and Multisigned Complete Graphs" (`arXiv:2502.10612v1`), in Lean with
standard axioms:

1. **Multisign group and signed specialization**: The `m`-component multisign group
   `MultisignGroup m := Fin m → ℤˣ` ($G = \{-1, +1\}^m$ under componentwise multiplication), its
   exponent-two algebraic identities, non-triviality characterization `1 ≤ m`, and the embedding
   `toSingletonMultisign` of ordinary edge sign labelings into `m = 1` multisign labelings.
2. **Walk multisigns and balance**: Monoid-valued walk edge-label products `walkMultisign`,
   structural and cyclic-rotation invariance, agreement with `SimpleGraph.Walk.sign` on `ℤˣ`, and
   balanced multisigned graphs `IsMultisignBalanced` bridged to `SimpleGraph.IsBalanced`.
3. **Triangle multisigns and signs**: Finset-based triangle multisigns `triangleMultisign` and
   signs `triangleSign` on `3`-cliques `Γ.IsNClique 3 t` without `DecidableEq` on vertices,
   unordered-triple formulas, and the bidirectional correspondence with cycles of length `3`.
4. **Indexed cycles, 2-opt reversal, and the Hourglass Lemma**: Cyclic successor `cycSucc`, indexed
   cycles `vertexCycle` on `completeGraph V`, Hamiltonian cycle characterization, canonical cycle
   representation, the involutive 2-opt reversal `twoOptPerm` / `twoOptEquiv`, and the Hourglass
   Lemma characterizing when two 2-opt-related Hamiltonian cycles share the same multisign.
5. **Fan triangulation of cycles**: Decomposition of any cycle $v_0 v_1 \dots v_{k-1}$ in
   `completeGraph V` into the $k - 2$ fan triangles $\{v_0, v_{r+1}, v_{r+2}\}$, proving that the
   cycle's multisign equals the product of the multisigns of its fan triangles.

## Main declarations

* **Multisign group (`Section 2`)**: `MultisignGroup`, `multisign_mul_self`, `multisign_sq`,
  `multisign_inv`, `multisign_mul_eq_one_iff`, `multisign_pow_even`, `multisign_pow_odd`,
  `exists_ne_one_multisignGroup_iff`, `toSingletonMultisign`.
* **Walk multisigns and balance (`Section 2`)**: `walkMultisign`, `walkMultisign_rotate`,
  `walkMultisign_eq_sign`, `walkMultisign_toSingletonMultisign`, `IsMultisignBalanced`,
  `isMultisignBalanced_toSingletonMultisign_iff`.
* **Triangle multisigns and signs (`Section 2` & `Section 4`)**: `triangleLabelProd`,
  `triangleMultisign`, `triangleSign`, `triangleMultisign_triple`, `triangleSign_triple`,
  `exists_isCycle_length_three_walkMultisign_eq`, `exists_isCycle_length_three_sign_eq`,
  `is3Clique_toFinset_support_of_isCycle_length_three`, `triangleMultisign_of_isCycle_length_three`,
  `triangleSign_of_isCycle_length_three`.
* **Hourglass Lemma (`Section 3`)**: `cycSucc`, `prefixWalk`, `vertexCycle`, `isCycle_vertexCycle`,
  `isHamiltonianCycle_vertexCycle`, `eq_vertexCycle_of_isCycle`,
  `walkMultisign_vertexCycle_eq_prod`, `twoOptPerm`, `twoOptEquiv`,
  `isHamiltonianCycle_twoOptEquiv`, `hourglass_walkMultisign_mul_eq`,
  `hourglass_walkMultisign_eq_iff`.
* **Fan triangulation (`Section 4`)**: `fanTriangle`, `fanTriangle_is3Clique`,
  `walkMultisign_vertexCycle_eq_prod_fanTriangle`, `walkMultisign_eq_prod_fanTriangle_of_isCycle`,
  `sign_eq_prod_fanTriangle_of_isCycle`.

## Source correspondence

Corresponds to `article..tex` (`arXiv:2502.10612v1`):

* **Section 2 (Preliminaries)**: `MultisignGroup`, `toSingletonMultisign`, `walkMultisign`,
  `IsMultisignBalanced`, `triangleMultisign`, `triangleSign`, and their structural/algebraic APIs.
* **Section 3, Lemma 3.1 (`\label{hour}`, Hourglass Lemma)**: `twoOptPerm`, `twoOptEquiv`,
  `four_le_of_hourglass_nodup`, `hourglass_walkMultisign_mul_eq`, `hourglass_walkMultisign_eq_iff`.
* **Section 4, Lemma 4.1 (`\label{thm2}`, Fan Triangulation)**: `fanTriangle`,
  `fanTriangle_is3Clique`, `walkMultisign_vertexCycle_eq_prod_fanTriangle`,
  `walkMultisign_eq_prod_fanTriangle_of_isCycle`, `sign_eq_prod_fanTriangle_of_isCycle`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2502_10612

/-! ### 1. Multisign Group and Singleton Sign Embedding -/

section MultisignGroup

/-- The `m`-component multisign group $\{-1, +1\}^m$, modeled as `Fin m → ℤˣ` with componentwise
multiplication and identity `1`. -/
abbrev MultisignGroup (m : ℕ) : Type := Fin m → ℤˣ

/-- Every element of `MultisignGroup m` squares to the identity under multiplication. -/
theorem multisign_mul_self {m : ℕ} (g : MultisignGroup m) : g * g = 1 := by
  funext i; rcases Int.units_eq_one_or (g i) with h | h <;> simp [h]
/-- Every element of `MultisignGroup m` has square equal to `1`. -/
theorem multisign_sq {m : ℕ} (g : MultisignGroup m) : g ^ 2 = 1 := by rw [sq, multisign_mul_self]
/-- Every element of `MultisignGroup m` is its own multiplicative inverse. -/
theorem multisign_inv {m : ℕ} (g : MultisignGroup m) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (multisign_mul_self g)
/-- Two multisigns multiply to `1` if and only if they are equal. -/
theorem multisign_mul_eq_one_iff {m : ℕ} {g h : MultisignGroup m} : g * h = 1 ↔ g = h := by
  rw [mul_eq_one_iff_eq_inv, multisign_inv]
/-- Raising any multisign `g` to an even natural power yields `1`. -/
theorem multisign_pow_even {m : ℕ} (g : MultisignGroup m) {k : ℕ} (hk : Even k) : g ^ k = 1 := by
  obtain ⟨r, rfl⟩ := hk; rw [show r + r = 2 * r by lia, pow_mul, multisign_sq, one_pow]
/-- Raising any multisign `g` to an odd natural power yields `g`. -/
theorem multisign_pow_odd {m : ℕ} (g : MultisignGroup m) {k : ℕ} (hk : Odd k) : g ^ k = g := by
  obtain ⟨r, rfl⟩ := hk; rw [pow_add, pow_one, pow_mul, multisign_sq, one_pow, one_mul]

/-- The multisign group `MultisignGroup m` contains a non-identity element iff `1 ≤ m`. -/
theorem exists_ne_one_multisignGroup_iff {m : ℕ} : (∃ g : MultisignGroup m, g ≠ 1) ↔ 1 ≤ m := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hm ↦ ⟨fun _ ↦ -1, fun h ↦ ?_⟩⟩
  · by_contra hm; have hm0 : m = 0 := by lia
    subst hm0; exact hg (Subsingleton.elim g 1)
  · have h0 := congrFun h ⟨0, by lia⟩; simp at h0

/-- Embeds a signed graph edge labeling `σ : Γ.EdgeLabeling ℤˣ` as a `1`-component multisign edge
labeling `Γ.EdgeLabeling (MultisignGroup 1)`. -/
def toSingletonMultisign {V : Type*} {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling ℤˣ) :
    Γ.EdgeLabeling (MultisignGroup 1) :=
  σ.compRight (fun s _ ↦ s)
/-- Definitional expansion of `toSingletonMultisign`. -/
theorem toSingletonMultisign_def {V : Type*} {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling ℤˣ) :
    toSingletonMultisign σ = σ.compRight (fun s _ ↦ s) := rfl
/-- Evaluation of `toSingletonMultisign` on an edge in `Γ.edgeSet`. -/
@[simp, grind =]
theorem toSingletonMultisign_apply {V : Type*} {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling ℤˣ)
    (e : Γ.edgeSet) : toSingletonMultisign σ e = fun _ ↦ σ e := rfl
/-- Evaluation of `toSingletonMultisign` on an adjacent pair `u ~ v`. -/
@[simp, grind =]
theorem toSingletonMultisign_get {V : Type*} {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling ℤˣ)
    {u v : V} (h : Γ.Adj u v) : (toSingletonMultisign σ).get u v h = fun _ ↦ σ.get u v h := rfl

end MultisignGroup

/-! ### 2. Walk Multisigns and Balanced Multisigned Graphs -/

section WalkMultisign

/-- The product of edge labels along a walk `p` in `(Γ, σ)` with values in a commutative monoid
`M`. -/
def walkMultisign {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling M) :
    ∀ {u v : V}, Γ.Walk u v → M
  | _, _, .nil => 1
  | u, _, .cons h w => σ.get u _ h * walkMultisign σ w

/-- Characterization of `walkMultisign` as the product of edge labels over the darts of the walk. -/
theorem walkMultisign_def {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {u v : V} (p : Γ.Walk u v) :
    walkMultisign σ p = (p.darts.map fun d ↦ σ.get d.fst d.snd d.adj).prod := by
  induction p with
  | nil => rfl
  | cons h w ih => simp only [walkMultisign, Walk.darts_cons, List.map_cons, List.prod_cons, ih]
/-- The empty walk has `walkMultisign` equal to `1`. -/
@[simp, grind =]
theorem walkMultisign_nil {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) (u : V) : walkMultisign σ (.nil : Γ.Walk u u) = 1 := rfl
/-- Prepending an edge `u ~ v` multiplies `walkMultisign` on the left by `σ.get u v h`. -/
@[simp, grind =]
theorem walkMultisign_cons {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {u v w : V} (h : Γ.Adj u v) (p : Γ.Walk v w) :
    walkMultisign σ (.cons h p) = σ.get u v h * walkMultisign σ p := rfl
/-- Concatenating two walks multiplies their `walkMultisign` values. -/
@[simp, grind =]
theorem walkMultisign_append {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {u v w : V} (p : Γ.Walk u v) (q : Γ.Walk v w) :
    walkMultisign σ (p.append q) = walkMultisign σ p * walkMultisign σ q := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, mul_assoc]
/-- Appending a single edge `v ~ w` multiplies `walkMultisign` on the right by `σ.get v w h`. -/
@[simp, grind =]
theorem walkMultisign_concat {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {u v w : V} (p : Γ.Walk u v) (h : Γ.Adj v w) :
    walkMultisign σ (p.concat h) = walkMultisign σ p * σ.get v w h := by
  rw [Walk.concat_eq_append, walkMultisign_append, walkMultisign_cons, walkMultisign_nil, mul_one]
/-- Reversing a walk preserves `walkMultisign`. -/
@[simp, grind =]
theorem walkMultisign_reverse {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {u v : V} (p : Γ.Walk u v) :
    walkMultisign σ p.reverse = walkMultisign σ p := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [Walk.reverse_cons, walkMultisign_append, ih, walkMultisign_cons, walkMultisign_cons,
      walkMultisign_nil, mul_one, EdgeLabeling.get_comm, mul_comm]
/-- Endpoint transport via `Walk.copy` preserves `walkMultisign`. -/
@[simp, grind =]
theorem walkMultisign_copy {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {u v u' v' : V} (p : Γ.Walk u v) (hu : u = u') (hv : v = v') :
    walkMultisign σ (p.copy hu hv) = walkMultisign σ p := by subst hu hv; rfl
/-- Rotating a closed walk `p` to any vertex `v` in its support preserves `walkMultisign`. -/
@[simp, grind =]
theorem walkMultisign_rotate {V M : Type*} [DecidableEq V] [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {u v : V} (p : Γ.Walk u u) (hv : v ∈ p.support) :
    walkMultisign σ (p.rotate v hv) = walkMultisign σ p := by
  rw [walkMultisign_def, walkMultisign_def]; exact ((p.rotate_darts v hv).perm.map _).prod_eq

/-- On `ℤˣ`-valued edge labelings, `walkMultisign` agrees with `SimpleGraph.Walk.sign`. -/
@[simp, grind =]
theorem walkMultisign_eq_sign {V : Type*} {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling ℤˣ)
    {u v : V} (p : Γ.Walk u v) : walkMultisign σ p = p.sign σ := by
  induction p with
  | nil => rw [walkMultisign_nil, Walk.sign_nil]
  | cons h w ih => rw [walkMultisign_cons, Walk.sign_cons, ih]

/-- Walk multisign under `toSingletonMultisign σ` evaluates constantly to `p.sign σ`. -/
theorem walkMultisign_toSingletonMultisign {V : Type*} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling ℤˣ) {u v : V} (p : Γ.Walk u v) :
    walkMultisign (toSingletonMultisign σ) p = fun _ ↦ p.sign σ := by
  induction p with
  | nil => funext _; simp only [walkMultisign_nil, Pi.one_apply, Walk.sign_nil]
  | cons h w ih =>
    funext _; simp only [walkMultisign_cons, Pi.mul_apply, toSingletonMultisign_get, ih,
      Walk.sign_cons]

/-- A multisigned graph `(Γ, σ)` is *balanced* if every cycle of `Γ` has multisign `1`. -/
def IsMultisignBalanced {V : Type*} {m : ℕ} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling (MultisignGroup m)) : Prop :=
  ∀ ⦃u : V⦄ (c : Γ.Walk u u), c.IsCycle → walkMultisign σ c = 1
/-- Definitional expansion of `IsMultisignBalanced`. -/
theorem isMultisignBalanced_def {V : Type*} {m : ℕ} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling (MultisignGroup m)) :
    IsMultisignBalanced σ ↔ ∀ ⦃u : V⦄ (c : Γ.Walk u u), c.IsCycle → walkMultisign σ c = 1 :=
  Iff.rfl

/-- Embedding a signed graph `(Γ, σ)` into `MultisignGroup 1` preserves and reflects balance. -/
theorem isMultisignBalanced_toSingletonMultisign_iff {V : Type*} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling ℤˣ) :
    IsMultisignBalanced (toSingletonMultisign σ) ↔ SimpleGraph.IsBalanced σ := by
  rw [isMultisignBalanced_def, SimpleGraph.isBalanced_def]
  refine forall_congr' fun u ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  rw [walkMultisign_toSingletonMultisign]
  exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩

end WalkMultisign

/-! ### 3. Triangle Multisigns, Triangle Signs, and 3-Cycle Correspondence -/

section Triangles

/-- Every non-diagonal unordered pair of vertices in a clique `t` of `Γ` belongs to `Γ.edgeSet`. -/
theorem mem_edgeSet_of_isClique_of_mem_sym2 {V : Type*} {Γ : SimpleGraph V} {t : Finset V}
    (hc : Γ.IsClique (t : Set V)) {e : Sym2 V} (he : e ∈ t.sym2) (hdiag : ¬ e.IsDiag) :
    e ∈ Γ.edgeSet := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Finset.mk_mem_sym2_iff] at he; rw [Sym2.mk_isDiag_iff] at hdiag
    exact hc he.1 he.2 hdiag

/-- Product of edge labels over the three edges of a `3`-clique `t` in `(Γ, σ)` with values in a
commutative monoid `M`. -/
noncomputable def triangleLabelProd {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {t : Finset V} (ht : Γ.IsNClique 3 t) : M := by
  classical
  exact ∏ e ∈ (t.sym2.filter fun e ↦ ¬ e.IsDiag).attach,
    σ ⟨e.1, mem_edgeSet_of_isClique_of_mem_sym2 ht.isClique
      (Finset.mem_of_mem_filter e.1 e.2) (Finset.mem_filter.mp e.2).2⟩
/-- Definitional expansion of `triangleLabelProd`. -/
theorem triangleLabelProd_def {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {t : Finset V} (ht : Γ.IsNClique 3 t) :
    triangleLabelProd σ ht = by
      classical
      exact ∏ e ∈ (t.sym2.filter fun e ↦ ¬ e.IsDiag).attach,
        σ ⟨e.1, mem_edgeSet_of_isClique_of_mem_sym2 ht.isClique
          (Finset.mem_of_mem_filter e.1 e.2) (Finset.mem_filter.mp e.2).2⟩ := rfl

/-- The multisign of a triangle (`3`-clique) `t` in a multisigned graph `(Γ, σ)`, defined as the
product of the multisigns of its three edges. -/
noncomputable def triangleMultisign {V : Type*} {m : ℕ} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling (MultisignGroup m)) {t : Finset V} (ht : Γ.IsNClique 3 t) :
    MultisignGroup m := triangleLabelProd σ ht
/-- Definitional expansion of `triangleMultisign`. -/
theorem triangleMultisign_def {V : Type*} {m : ℕ} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling (MultisignGroup m)) {t : Finset V} (ht : Γ.IsNClique 3 t) :
    triangleMultisign σ ht = triangleLabelProd σ ht := rfl

/-- The sign of a triangle (`3`-clique) `t` in a signed graph `(Γ, σ)`, defined as the product of
the signs of its three edges. -/
noncomputable def triangleSign {V : Type*} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling ℤˣ) {t : Finset V} (ht : Γ.IsNClique 3 t) : ℤˣ := triangleLabelProd σ ht
/-- Definitional expansion of `triangleSign`. -/
theorem triangleSign_def {V : Type*} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling ℤˣ) {t : Finset V} (ht : Γ.IsNClique 3 t) :
    triangleSign σ ht = triangleLabelProd σ ht := rfl

/-- Congruence of `triangleLabelProd` under equality of the underlying `3`-clique vertex finsets. -/
theorem triangleLabelProd_congr {V M : Type*} [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {t₁ t₂ : Finset V} {ht₁ : Γ.IsNClique 3 t₁} {ht₂ : Γ.IsNClique 3 t₂}
    (h : t₁ = t₂) : triangleLabelProd σ ht₁ = triangleLabelProd σ ht₂ := by subst h; rfl
/-- Congruence of `triangleMultisign` under equality of the underlying `3`-clique vertex finsets. -/
theorem triangleMultisign_congr {V : Type*} {m : ℕ} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling (MultisignGroup m)) {t₁ t₂ : Finset V}
    {ht₁ : Γ.IsNClique 3 t₁} {ht₂ : Γ.IsNClique 3 t₂} (h : t₁ = t₂) :
    triangleMultisign σ ht₁ = triangleMultisign σ ht₂ := triangleLabelProd_congr σ h
/-- Congruence of `triangleSign` under equality of the underlying `3`-clique vertex finsets. -/
theorem triangleSign_congr {V : Type*} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling ℤˣ) {t₁ t₂ : Finset V}
    {ht₁ : Γ.IsNClique 3 t₁} {ht₂ : Γ.IsNClique 3 t₂} (h : t₁ = t₂) :
    triangleSign σ ht₁ = triangleSign σ ht₂ := triangleLabelProd_congr σ h

private lemma prod_sym2_triple {V M : Type*} [DecidableEq V] [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {a b c : V} (hab : Γ.Adj a b) (hbc : Γ.Adj b c) (hac : Γ.Adj a c)
    (ht : Γ.IsNClique 3 {a, b, c}) (dPred : DecidablePred (fun e : Sym2 V ↦ ¬ e.IsDiag)) :
    (∏ e ∈ (@Finset.filter (Sym2 V) (fun e ↦ ¬ e.IsDiag) dPred
        ({a, b, c} : Finset V).sym2).attach,
      σ ⟨e.1, mem_edgeSet_of_isClique_of_mem_sym2 ht.isClique
        ((@Finset.mem_filter _ _ dPred _ _).mp e.2).1
        ((@Finset.mem_filter _ _ dPred _ _).mp e.2).2⟩) =
      σ.get a b hab * σ.get b c hbc * σ.get a c hac := by
  let S : Finset (Sym2 V) := @Finset.filter (Sym2 V) (fun e ↦ ¬ e.IsDiag) dPred
    ({a, b, c} : Finset V).sym2
  have hmemS : ∀ {x y : V}, s(x, y) ∈ S ↔
      (x ∈ ({a, b, c} : Finset V) ∧ y ∈ ({a, b, c} : Finset V)) ∧ x ≠ y := fun {x y} ↦ by
    rw [@Finset.mem_filter _ _ dPred, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
  let idx : Fin 3 → {e // e ∈ S}
    | ⟨0, _⟩ => ⟨s(a, b), hmemS.mpr ⟨⟨by simp, by simp⟩, Γ.ne_of_adj hab⟩⟩
    | ⟨1, _⟩ => ⟨s(b, c), hmemS.mpr ⟨⟨by simp, by simp⟩, Γ.ne_of_adj hbc⟩⟩
    | ⟨2, _⟩ => ⟨s(a, c), hmemS.mpr ⟨⟨by simp, by simp⟩, Γ.ne_of_adj hac⟩⟩
  rw [← Finset.prod_bij (s := (Finset.univ : Finset (Fin 3)))
    (i := fun k _ ↦ idx k) (hi := fun k _ ↦ Finset.mem_attach S (idx k))
    (i_inj := ?_) (i_surj := ?_) (h := fun _ _ ↦ rfl)]
  · rw [Fin.prod_univ_three]; rfl
  · intro i _ j _ hij
    have hval : (idx i).1 = (idx j).1 := congrArg Subtype.val hij
    have := Γ.ne_of_adj hab; have := Γ.ne_of_adj hbc; have := Γ.ne_of_adj hac
    fin_cases i <;> fin_cases j <;> simp only [idx, Sym2.eq_iff] at hval ⊢ <;> tauto
  · rintro ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨⟨hx, hy⟩, hxy⟩ := hmemS.mp he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨0, Finset.mem_univ _, Subtype.ext rfl⟩
      · exact ⟨2, Finset.mem_univ _, Subtype.ext rfl⟩
      · exact ⟨0, Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩
      · exact (hxy rfl).elim
      · exact ⟨1, Finset.mem_univ _, Subtype.ext rfl⟩
      · exact ⟨2, Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨1, Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩
      · exact (hxy rfl).elim

/-- Explicit unordered-triple product formula for `triangleLabelProd` on `{a, b, c}`. -/
theorem triangleLabelProd_triple {V M : Type*} [DecidableEq V] [CommMonoid M] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling M) {a b c : V} (hab : Γ.Adj a b) (hbc : Γ.Adj b c) (hac : Γ.Adj a c)
    (ht : Γ.IsNClique 3 {a, b, c}) :
    triangleLabelProd σ ht = σ.get a b hab * σ.get b c hbc * σ.get a c hac := by
  rw [triangleLabelProd_def]; exact prod_sym2_triple σ hab hbc hac ht _
/-- Explicit unordered-triple formula for `triangleMultisign` on `{a, b, c}`. -/
theorem triangleMultisign_triple {V : Type*} [DecidableEq V] {m : ℕ} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling (MultisignGroup m)) {a b c : V}
    (hab : Γ.Adj a b) (hbc : Γ.Adj b c) (hac : Γ.Adj a c) (ht : Γ.IsNClique 3 {a, b, c}) :
    triangleMultisign σ ht = σ.get a b hab * σ.get b c hbc * σ.get a c hac :=
  triangleLabelProd_triple σ hab hbc hac ht
/-- Explicit unordered-triple formula for `triangleSign` on `{a, b, c}`. -/
theorem triangleSign_triple {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling ℤˣ) {a b c : V}
    (hab : Γ.Adj a b) (hbc : Γ.Adj b c) (hac : Γ.Adj a c) (ht : Γ.IsNClique 3 {a, b, c}) :
    triangleSign σ ht = σ.get a b hab * σ.get b c hbc * σ.get a c hac :=
  triangleLabelProd_triple σ hab hbc hac ht

/-- Triangle multisign under `toSingletonMultisign σ` evaluates constantly to `triangleSign σ`. -/
theorem triangleMultisign_toSingletonMultisign {V : Type*} {Γ : SimpleGraph V}
    (σ : Γ.EdgeLabeling ℤˣ) {t : Finset V} (ht : Γ.IsNClique 3 t) :
    triangleMultisign (toSingletonMultisign σ) ht = fun _ ↦ triangleSign σ ht := by
  classical
  funext _
  simp only [triangleMultisign_def, triangleSign_def, triangleLabelProd_def, Finset.prod_apply,
    toSingletonMultisign_apply]

/-- Every `3`-clique `t` in `Γ` is traced by a cycle of length `3` whose `walkMultisign` equals
`triangleLabelProd σ ht`. -/
theorem exists_isCycle_length_three_walkMultisign_eq_labelProd {V M : Type*} [CommMonoid M]
    {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling M) {t : Finset V} (ht : Γ.IsNClique 3 t) :
    ∃ (u : V) (c : Γ.Walk u u),
      c.IsCycle ∧ c.length = 3 ∧ walkMultisign σ c = triangleLabelProd σ ht := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  let w : Γ.Walk a a := .cons hab (.cons hbc (.cons hac.symm .nil))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨Walk.IsPath.mk' ?_, by simp [w]⟩
    simp [w, (Γ.ne_of_adj hab).symm, Γ.ne_of_adj hbc, (Γ.ne_of_adj hac).symm]
  refine ⟨a, w, hw_cyc, rfl, ?_⟩
  rw [triangleLabelProd_triple σ hab hbc hac ht]
  simp only [w, walkMultisign_cons, walkMultisign_nil, mul_one, EdgeLabeling.get_comm c a,
    mul_assoc]

/-- Every `3`-clique `t` in `Γ` is traced by a `3`-cycle whose `walkMultisign` equals
`triangleMultisign σ ht`. -/
theorem exists_isCycle_length_three_walkMultisign_eq {V : Type*} {m : ℕ}
    {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling (MultisignGroup m)) {t : Finset V}
    (ht : Γ.IsNClique 3 t) :
    ∃ (u : V) (c : Γ.Walk u u),
      c.IsCycle ∧ c.length = 3 ∧ walkMultisign σ c = triangleMultisign σ ht :=
  exists_isCycle_length_three_walkMultisign_eq_labelProd σ ht

/-- Every `3`-clique `t` in `Γ` is traced by a `3`-cycle whose `Walk.sign` equals
`triangleSign σ ht`. -/
theorem exists_isCycle_length_three_sign_eq {V : Type*}
    {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling ℤˣ) {t : Finset V} (ht : Γ.IsNClique 3 t) :
    ∃ (u : V) (c : Γ.Walk u u),
      c.IsCycle ∧ c.length = 3 ∧ c.sign σ = triangleSign σ ht := by
  obtain ⟨u, c, hc, hlen, hmul⟩ := exists_isCycle_length_three_walkMultisign_eq_labelProd σ ht
  rw [walkMultisign_eq_sign] at hmul; exact ⟨u, c, hc, hlen, hmul⟩

private lemma toFinset_support_cons_three {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    {u b w : V} (hab : Γ.Adj u b) (hbc : Γ.Adj b w) (hca : Γ.Adj w u) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).support.toFinset =
      ({u, b, w} : Finset V) := by
  ext x
  simp only [Walk.support_cons, Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
  tauto

/-- The support finset of any cycle of length `3` in `Γ` forms a `3`-clique of `Γ`. -/
theorem is3Clique_toFinset_support_of_isCycle_length_three {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} {u : V} {c : Γ.Walk u u} (hc : c.IsCycle) (hlen : c.length = 3) :
    Γ.IsNClique 3 c.support.toFinset := by
  have htail_eq : c.support.toFinset = c.support.tail.toFinset := by
    conv_lhs => rw [← c.cons_tail_support]
    rw [List.toFinset_cons, Finset.insert_eq_of_mem
      (List.mem_toFinset.mpr (c.end_mem_tail_support hc.not_nil))]
  have hcard : c.support.toFinset.card = 3 := by
    rw [htail_eq, List.toFinset_card_of_nodup hc.support_nodup]
    have hsup := c.length_support
    rcases h : c.support with _ | ⟨_, tl⟩
    · exact (c.support_ne_nil h).elim
    · simp only [h, List.length_cons, List.tail_cons] at hsup ⊢; lia
  refine ⟨?_, hcard⟩
  rcases c with _ | ⟨hab, _ | ⟨hbc, _ | ⟨hca, _ | ⟨_, _⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rw [toFinset_support_cons_three hab hbc hca]
    exact (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hca.symm, hbc⟩).isClique
  · simp [Walk.length_cons] at hlen

/-- For any cycle `c` of length `3` in `(Γ, σ)`, `triangleLabelProd` on `c.support.toFinset`
equals `walkMultisign σ c`. -/
theorem triangleLabelProd_of_isCycle_length_three {V M : Type*} [DecidableEq V] [CommMonoid M]
    {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling M) {u : V} {c : Γ.Walk u u}
    (hc : c.IsCycle) (hlen : c.length = 3) :
    triangleLabelProd σ (is3Clique_toFinset_support_of_isCycle_length_three hc hlen) =
      walkMultisign σ c := by
  rcases c with _ | ⟨hab, _ | ⟨hbc, _ | ⟨hca, _ | ⟨_, _⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have ht3 := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hca.symm, hbc⟩
    rw [triangleLabelProd_congr σ (toFinset_support_cons_three hab hbc hca) (ht₂ := ht3),
      triangleLabelProd_triple σ hab hbc hca.symm ht3]
    simp only [walkMultisign_cons, walkMultisign_nil, mul_one, EdgeLabeling.get_comm _ u, mul_assoc]
  · simp [Walk.length_cons] at hlen

/-- For any cycle `c` of length `3` in a multisigned graph `(Γ, σ)`, the triangle multisign of
`c.support.toFinset` equals `walkMultisign σ c`. -/
theorem triangleMultisign_of_isCycle_length_three {V : Type*} [DecidableEq V] {m : ℕ}
    {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling (MultisignGroup m)) {u : V} {c : Γ.Walk u u}
    (hc : c.IsCycle) (hlen : c.length = 3) :
    triangleMultisign σ (is3Clique_toFinset_support_of_isCycle_length_three hc hlen) =
      walkMultisign σ c :=
  triangleLabelProd_of_isCycle_length_three σ hc hlen

/-- For any cycle `c` of length `3` in a signed graph `(Γ, σ)`, the triangle sign of
`c.support.toFinset` equals `c.sign σ`. -/
theorem triangleSign_of_isCycle_length_three {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} (σ : Γ.EdgeLabeling ℤˣ) {u : V} {c : Γ.Walk u u}
    (hc : c.IsCycle) (hlen : c.length = 3) :
    triangleSign σ (is3Clique_toFinset_support_of_isCycle_length_three hc hlen) = c.sign σ := by
  rw [← walkMultisign_eq_sign]; exact triangleLabelProd_of_isCycle_length_three σ hc hlen

end Triangles

/-! ### 4. Indexed Cycles on Complete Graphs, 2-Opt Reversal, and the Hourglass Lemma -/

section Hourglass

/-- Cyclic successor `(i + 1) mod n` on `Fin n`. -/
def cycSucc {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩
/-- Definitional expansion of `cycSucc`. -/
theorem cycSucc_def {n : ℕ} (i : Fin n) : cycSucc i = ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ := rfl
/-- When `i + 1 < n`, `(cycSucc i).val = i.val + 1`. -/
theorem cycSucc_val_of_lt {n : ℕ} {i : Fin n} (hi : i.1 + 1 < n) : (cycSucc i).1 = i.1 + 1 := by
  simp only [cycSucc_def, Nat.mod_eq_of_lt hi]
/-- At the last index `i + 1 = n`, `cycSucc i` wraps around to `0`. -/
theorem cycSucc_last {n : ℕ} {i : Fin n} (hi : i.1 + 1 = n) : (cycSucc i).1 = 0 := by
  simp only [cycSucc_def, hi, Nat.mod_self]
/-- For `2 ≤ n`, `cycSucc i` has no fixed points. -/
theorem cycSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycSucc i ≠ i := by
  intro h
  have hval : (i.1 + 1) % n = i.1 := congrArg Fin.val h
  by_cases hi : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hval; lia
  · rw [show i.1 + 1 = n by lia, Nat.mod_self] at hval; lia
/-- Cyclic successor `cycSucc` is injective on `Fin n` for every `n`. -/
theorem cycSucc_injective {n : ℕ} : Function.Injective (cycSucc (n := n)) := by
  intro i j hij
  have hval : (cycSucc i).1 = (cycSucc j).1 := congrArg Fin.val hij
  by_cases hi : i.1 + 1 < n <;> by_cases hj : j.1 + 1 < n
  · rw [cycSucc_val_of_lt hi, cycSucc_val_of_lt hj] at hval; exact Fin.ext (by lia)
  · rw [cycSucc_val_of_lt hi, cycSucc_last (by lia)] at hval; lia
  · rw [cycSucc_last (by lia), cycSucc_val_of_lt hj] at hval; lia
  · exact Fin.ext (by lia)

/-- The prefix path $v_0 \to v_1 \to \dots \to v_m$ in `completeGraph V` along an injective vertex
family `v : Fin k → V` for `m < k`. -/
def prefixWalk {V : Type*} {k : ℕ} {v : Fin k → V} (hv : Function.Injective v) :
    ∀ (m : ℕ) (hm : m < k), (completeGraph V).Walk (v ⟨0, by lia⟩) (v ⟨m, hm⟩)
  | 0, _ => .nil
  | m + 1, hm => (prefixWalk hv m (Nat.lt_of_succ_lt hm)).concat (hv.ne (by simp))
/-- The length of `prefixWalk hv m hm` is `m`. -/
@[simp, grind =]
theorem length_prefixWalk {V : Type*} {k : ℕ} {v : Fin k → V} (hv : Function.Injective v)
    (m : ℕ) (hm : m < k) : (prefixWalk hv m hm).length = m := by
  induction m with | zero => rfl | succ m ih => simp [prefixWalk, ih]

/-- Vertex lookup along `prefixWalk hv m hm` for `r ≤ m`. -/
theorem getVert_prefixWalk {V : Type*} {k : ℕ} {v : Fin k → V} (hv : Function.Injective v)
    (m : ℕ) (hm : m < k) {r : ℕ} (hr : r ≤ m) :
    (prefixWalk hv m hm).getVert r = v ⟨r, Nat.lt_of_le_of_lt hr hm⟩ := by
  induction m with
  | zero => have hr0 : r = 0 := by lia
            subst hr0; rfl
  | succ m ih =>
    simp only [prefixWalk]
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · exact Walk.getVert_of_length_le _ (by simp)
    · rw [Walk.concat_eq_append, Walk.getVert_append']
      have hle : r ≤ (prefixWalk hv m (Nat.lt_of_succ_lt hm)).length := by simp; lia
      rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
      exact ih (Nat.lt_of_succ_lt hm) (by lia)

/-- Every `prefixWalk` along an injective vertex tuple is a simple path. -/
theorem isPath_prefixWalk {V : Type*} {k : ℕ} {v : Fin k → V} (hv : Function.Injective v)
    (m : ℕ) (hm : m < k) : (prefixWalk hv m hm).IsPath := by
  induction m with
  | zero => exact Walk.IsPath.nil
  | succ m ih =>
    simp only [prefixWalk]
    refine (ih (Nat.lt_of_succ_lt hm)).concat ?_ _
    intro hmem
    rw [Walk.mem_support_iff_exists_getVert, length_prefixWalk] at hmem
    obtain ⟨r, hr_eq, hr_le⟩ := hmem
    rw [getVert_prefixWalk hv m (Nat.lt_of_succ_lt hm) hr_le] at hr_eq
    have := congrArg Fin.val (hv hr_eq); lia

/-- Product formula for `walkMultisign` along `prefixWalk hv m hm`. -/
theorem walkMultisign_prefixWalk_eq_prod {V M : Type*} [CommMonoid M]
    (σ : (completeGraph V).EdgeLabeling M) {k : ℕ} {v : Fin k → V} (hv : Function.Injective v)
    (m : ℕ) (hm : m < k) :
    walkMultisign σ (prefixWalk hv m hm) =
      ∏ r : Fin m, σ.get (v ⟨r.1, by lia⟩) (v ⟨r.1 + 1, by lia⟩) (hv.ne (by simp)) := by
  induction m with
  | zero => simp [prefixWalk]
  | succ m ih =>
    rw [prefixWalk, walkMultisign_concat, ih (Nat.lt_of_succ_lt hm), Fin.prod_univ_castSucc]; rfl

/-- The closed walk $v_0 \to v_1 \to \dots \to v_{k-1} \to v_0$ in `completeGraph V` determined by
an injective vertex family `v : Fin k → V` with `3 ≤ k`. -/
def vertexCycle {V : Type*} {k : ℕ} (hk : 3 ≤ k) {v : Fin k → V} (hv : Function.Injective v) :
    (completeGraph V).Walk (v ⟨0, by lia⟩) (v ⟨0, by lia⟩) :=
  (prefixWalk hv (k - 1) (by lia)).concat (hv.ne (by simp; lia))
/-- Definitional expansion of `vertexCycle`. -/
theorem vertexCycle_def {V : Type*} {k : ℕ} (hk : 3 ≤ k) {v : Fin k → V}
    (hv : Function.Injective v) :
    vertexCycle hk hv = (prefixWalk hv (k - 1) (by lia)).concat (hv.ne (by simp; lia)) := rfl
/-- The length of `vertexCycle hk hv` is `k`. -/
@[simp, grind =]
theorem length_vertexCycle {V : Type*} {k : ℕ} (hk : 3 ≤ k) {v : Fin k → V}
    (hv : Function.Injective v) : (vertexCycle hk hv).length = k := by
  rw [vertexCycle_def, Walk.length_concat, length_prefixWalk]; lia
/-- Vertex lookup along `vertexCycle hk hv` for `r < k`. -/
theorem getVert_vertexCycle {V : Type*} {k : ℕ} (hk : 3 ≤ k) {v : Fin k → V}
    (hv : Function.Injective v) {r : ℕ} (hr : r < k) :
    (vertexCycle hk hv).getVert r = v ⟨r, hr⟩ := by
  rw [vertexCycle_def, Walk.concat_eq_append, Walk.getVert_append']
  have hle : r ≤ (prefixWalk hv (k - 1) (by lia)).length := by rw [length_prefixWalk]; lia
  rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
  exact getVert_prefixWalk hv (k - 1) (by lia) (by lia)

/-- For `3 ≤ k` and injective `v : Fin k → V`, `vertexCycle hk hv` is a cycle in `completeGraph V`.
-/
theorem isCycle_vertexCycle {V : Type*} {k : ℕ} (hk : 3 ≤ k) {v : Fin k → V}
    (hv : Function.Injective v) : (vertexCycle hk hv).IsCycle := by
  rw [Walk.isCycle_iff_isPath_dropLast_and_le_length, length_vertexCycle]
  refine ⟨?_, hk⟩
  rw [vertexCycle_def, Walk.dropLast_concat, Walk.isPath_copy]
  exact isPath_prefixWalk hv (k - 1) (by lia)
/-- For a bijection `v : Fin n ≃ V` with `3 ≤ n`, `vertexCycle hn v.injective` is a Hamiltonian
cycle of `completeGraph V`. -/
theorem isHamiltonianCycle_vertexCycle {V : Type*} [DecidableEq V] {n : ℕ}
    (hn : 3 ≤ n) (v : Fin n ≃ V) : (vertexCycle hn v.injective).IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq_natCard]
  exact ⟨isCycle_vertexCycle hn v.injective,
    (length_vertexCycle hn v.injective).trans (by rw [← Nat.card_congr v, Nat.card_fin])⟩

/-- Along any cycle `P` in `Γ`, the first `P.length` vertices `i ↦ P.getVert i` are pairwise
distinct. -/
theorem getVert_injective_of_isCycle {V : Type*} {Γ : SimpleGraph V} {u : V}
    {P : Γ.Walk u u} (hP : P.IsCycle) :
    Function.Injective (fun i : Fin P.length ↦ P.getVert i.1) := by
  intro i j hij
  have hlen := hP.three_le_length
  exact Fin.ext (hP.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; lia)
    (by simp only [Set.mem_ofPred_eq]; lia) hij)

/-- Every cycle `P` in `completeGraph V` coincides with `vertexCycle` applied to its own vertex
enumeration `i ↦ P.getVert i`. -/
theorem eq_vertexCycle_of_isCycle {V : Type*} {u : V} {P : (completeGraph V).Walk u u}
    (hP : P.IsCycle) :
    P = (vertexCycle hP.three_le_length (getVert_injective_of_isCycle hP)).copy
      P.getVert_zero P.getVert_zero := by
  refine Walk.ext_getVert_le_length (by rw [Walk.length_copy, length_vertexCycle]) fun r hr ↦ ?_
  rw [Walk.getVert_copy]
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [P.getVert_length, Walk.getVert_of_length_le _ (by rw [length_vertexCycle]), P.getVert_zero]
  · exact (getVert_vertexCycle hP.three_le_length (getVert_injective_of_isCycle hP) hlt).symm

/-- Product formula for `walkMultisign` of `vertexCycle hk hv` over all `r : Fin k`. -/
theorem walkMultisign_vertexCycle_eq_prod {V M : Type*} [CommMonoid M]
    (σ : (completeGraph V).EdgeLabeling M) {k : ℕ} (hk : 3 ≤ k) {v : Fin k → V}
    (hv : Function.Injective v) :
    walkMultisign σ (vertexCycle hk hv) =
      ∏ r : Fin k,
        σ.get (v r) (v (cycSucc r)) (hv.ne (cycSucc_ne_self (Nat.le_of_succ_le hk) r).symm) := by
  rw [vertexCycle_def, walkMultisign_concat, walkMultisign_prefixWalk_eq_prod]
  let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by lia)
  rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hsucc : cycSucc (e r.castSucc) = ⟨r.1 + 1, by lia⟩ :=
      Fin.ext (cycSucc_val_of_lt (by simp [e]; lia))
    simp only [e, finCongr_apply]; congr 1; exact congrArg v hsucc.symm
  · have hlast : cycSucc (e (Fin.last (k - 1))) = ⟨0, by lia⟩ :=
      Fin.ext (cycSucc_last (by simp [e]; lia))
    simp only [e, Fin.last, finCongr_apply, Fin.cast_mk]; congr 1; exact congrArg v hlast.symm

/-- The 2-opt involutive permutation on `Fin n` reversing the half-open index segment
`i.val < k.val ≤ j.val` via `k ↦ i + 1 + j - k` when `i < j` (and acting as the identity
otherwise). -/
def twoOptPerm {n : ℕ} (i j : Fin n) : Equiv.Perm (Fin n) where
  toFun k := if h : i.1 < k.1 ∧ k.1 ≤ j.1 then ⟨i.1 + 1 + j.1 - k.1, by lia⟩ else k
  invFun k := if h : i.1 < k.1 ∧ k.1 ≤ j.1 then ⟨i.1 + 1 + j.1 - k.1, by lia⟩ else k
  left_inv := by intro k; dsimp only; split_ifs with h₁ h₂ <;> [exact Fin.ext (by lia); lia; rfl]
  right_inv := by intro k; dsimp only; split_ifs with h₁ h₂ <;> [exact Fin.ext (by lia); lia; rfl]
/-- Evaluation of `twoOptPerm i j` on `k : Fin n`. -/
theorem twoOptPerm_apply {n : ℕ} (i j k : Fin n) :
    twoOptPerm i j k =
      if h : i.1 < k.1 ∧ k.1 ≤ j.1 then ⟨i.1 + 1 + j.1 - k.1, by lia⟩ else k := rfl
/-- `twoOptPerm i j` is symmetric (`(twoOptPerm i j).symm = twoOptPerm i j`). -/
@[simp, grind =]
theorem twoOptPerm_symm {n : ℕ} (i j : Fin n) : (twoOptPerm i j).symm = twoOptPerm i j :=
  Equiv.ext fun _ ↦ rfl
/-- `twoOptPerm i j` is an involution. -/
@[simp, grind =]
theorem twoOptPerm_self {n : ℕ} (i j k : Fin n) : twoOptPerm i j (twoOptPerm i j k) = k := by
  conv_lhs => rw [← twoOptPerm_symm i j]
  exact Equiv.symm_apply_apply (twoOptPerm i j) k
/-- The 2-opt permutation fixes index `0`. -/
@[simp, grind =]
theorem twoOptPerm_zero {n : ℕ} (i j : Fin n) (hn0 : 0 < n) :
    twoOptPerm i j ⟨0, hn0⟩ = ⟨0, hn0⟩ := by
  rw [twoOptPerm_apply]; split_ifs with h <;> [lia; rfl]

/-- Reindexed vertex bijection obtained by precomposing `v : Fin n ≃ V` with `twoOptPerm i j`. -/
def twoOptEquiv {V : Type*} {n : ℕ} (v : Fin n ≃ V) (i j : Fin n) : Fin n ≃ V :=
  (twoOptPerm i j).trans v
/-- Definitional expansion of `twoOptEquiv`. -/
theorem twoOptEquiv_def {V : Type*} {n : ℕ} (v : Fin n ≃ V) (i j : Fin n) :
    twoOptEquiv v i j = (twoOptPerm i j).trans v := rfl
/-- Evaluation of `twoOptEquiv v i j` at index `k`. -/
@[simp, grind =]
theorem twoOptEquiv_apply {V : Type*} {n : ℕ} (v : Fin n ≃ V) (i j k : Fin n) :
    twoOptEquiv v i j k = v (twoOptPerm i j k) := rfl
/-- The cycle indexed by `twoOptEquiv v i j` is a Hamiltonian cycle of `completeGraph V`. -/
theorem isHamiltonianCycle_twoOptEquiv {V : Type*} [DecidableEq V] {n : ℕ}
    (hn : 3 ≤ n) (v : Fin n ≃ V) (i j : Fin n) :
    (vertexCycle hn (twoOptEquiv v i j).injective).IsHamiltonianCycle :=
  isHamiltonianCycle_vertexCycle hn (twoOptEquiv v i j)

/-- Distinctness of the four hourglass vertices `[v i, v (cycSucc i), v j, v (cycSucc j)]` implies
`4 ≤ n`. -/
theorem four_le_of_hourglass_nodup {V : Type*} {n : ℕ} (v : Fin n → V) {i j : Fin n}
    (hdist : [v i, v (cycSucc i), v j, v (cycSucc j)].Nodup) : 4 ≤ n := by
  have hidx : [i, cycSucc i, j, cycSucc j].Nodup :=
    List.Nodup.of_map v (by simpa only [List.map_cons, List.map_nil] using hdist)
  have hcard : [i, cycSucc i, j, cycSucc j].toFinset.card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [List.toFinset_card_of_nodup hidx, List.length_cons, List.length_cons, List.length_cons,
    List.length_singleton, Finset.card_fin] at hcard
  exact hcard

/-- Product of the multisigns of a Hamiltonian cycle and its 2-opt reversal: all shared edges
cancel in pairs, leaving the four hourglass edges
$\sigma(v_i, v_{i+1}) \sigma(v_j, v_{j+1}) \sigma(v_i, v_j) \sigma(v_{i+1}, v_{j+1})$. -/
theorem hourglass_walkMultisign_mul_eq {V : Type*} {n m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) (v : Fin n ≃ V) {i j : Fin n}
    (hij : i < j) (hdist : [v i, v (cycSucc i), v j, v (cycSucc j)].Nodup) :
    walkMultisign σ
        (vertexCycle (Nat.le_trans (by decide) (four_le_of_hourglass_nodup v hdist)) v.injective) *
      walkMultisign σ
        (vertexCycle (Nat.le_trans (by decide) (four_le_of_hourglass_nodup v hdist))
          (twoOptEquiv v i j).injective) =
      σ.get (v i) (v (cycSucc i)) (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) *
        σ.get (v j) (v (cycSucc j))
          (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) *
        σ.get (v i) (v j) (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) *
        σ.get (v (cycSucc i)) (v (cycSucc j))
          (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) := by
  have hn4 : 4 ≤ n := four_le_of_hourglass_nodup v hdist
  have hn3 : 3 ≤ n := Nat.le_trans (by decide) hn4
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn3
  have hidx : [i, cycSucc i, j, cycSucc j].Nodup :=
    List.Nodup.of_map v (by simpa only [List.map_cons, List.map_nil] using hdist)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hidx
  obtain ⟨hi_not, hci_not, -, -⟩ := hidx
  have hci_val : (cycSucc i).1 = i.1 + 1 := cycSucc_val_of_lt (by lia)
  have hci_ne_j : cycSucc i ≠ j := fun h ↦ hci_not (Or.inl h)
  have hi_ne_cj : i ≠ cycSucc j := fun h ↦ hi_not (Or.inr (Or.inr h))
  let w : Fin n ≃ V := twoOptEquiv v i j
  let ev : Fin n → MultisignGroup m := fun r ↦
    σ.get (v r) (v (cycSucc r)) (v.injective.ne (cycSucc_ne_self hn2 r).symm)
  let ew : Fin n → MultisignGroup m := fun r ↦
    σ.get (w r) (w (cycSucc r)) (w.injective.ne (cycSucc_ne_self hn2 r).symm)
  rw [walkMultisign_vertexCycle_eq_prod σ hn3 v.injective,
    walkMultisign_vertexCycle_eq_prod σ hn3 w.injective]
  change (∏ r : Fin n, ev r) * (∏ r : Fin n, ew r) = _
  have hp_i : twoOptPerm i j i = i := by rw [twoOptPerm_apply]; split_ifs with h <;> [lia; rfl]
  have hp_ci : twoOptPerm i j (cycSucc i) = j := by
    rw [twoOptPerm_apply]; split_ifs with h <;> [exact Fin.ext (by lia); lia]
  have hp_j : twoOptPerm i j j = cycSucc i := by
    rw [twoOptPerm_apply]; split_ifs with h <;> [exact Fin.ext (by lia); lia]
  have hp_cj : twoOptPerm i j (cycSucc j) = cycSucc j := by
    by_cases hj_lt : j.1 + 1 < n
    · have hcj_val : (cycSucc j).1 = j.1 + 1 := cycSucc_val_of_lt hj_lt
      rw [twoOptPerm_apply]; split_ifs with h <;> [lia; rfl]
    · rw [show cycSucc j = ⟨0, by lia⟩ from Fin.ext (cycSucc_last (by lia))]
      exact twoOptPerm_zero i j (by lia)
  let φ : Equiv.Perm (Fin n) :=
    { toFun := fun r ↦ if h : i.1 < r.1 ∧ r.1 < j.1 then ⟨i.1 + j.1 - r.1, by lia⟩ else r
      invFun := fun r ↦ if h : i.1 < r.1 ∧ r.1 < j.1 then ⟨i.1 + j.1 - r.1, by lia⟩ else r
      left_inv := fun r ↦ by
        dsimp only; split_ifs with h₁ h₂ <;> [exact Fin.ext (by lia); lia; rfl]
      right_inv := fun r ↦ by
        dsimp only; split_ifs with h₁ h₂ <;> [exact Fin.ext (by lia); lia; rfl] }
  let U : Finset (Fin n) := (Finset.univ.erase j).erase i
  have hφ_mem : ∀ {r : Fin n}, r ∈ U → φ r ∈ U := by
    intro r hr
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
    simp only [φ, Equiv.coe_fn_mk]
    split_ifs with h
    · exact ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp only at this; lia,
        fun heq ↦ by have := congrArg Fin.val heq; dsimp only at this; lia⟩
    · exact hr
  have hprod_split : ∀ f : Fin n → MultisignGroup m,
      (∏ r : Fin n, f r) = f i * (f j * ∏ r ∈ U, f r) := fun f ↦ by
    have hi_mem : i ∈ (Finset.univ : Finset (Fin n)).erase j :=
      Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ i⟩
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) f hi_mem]
    ac_rfl
  have hU_eq : ∏ r ∈ U, ew r = ∏ r ∈ U, ev r := by
    refine Finset.prod_bij (fun r _ ↦ φ r) (fun _ hr ↦ hφ_mem hr)
      (fun _ _ _ _ hφ ↦ φ.injective hφ)
      (fun s hs ↦ ⟨φ s, hφ_mem hs, φ.left_inv s⟩) fun r hr ↦ ?_
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hr
    have hri_val : r.1 ≠ i.1 := fun h ↦ hr.1 (Fin.ext h)
    have hrj_val : r.1 ≠ j.1 := fun h ↦ hr.2 (Fin.ext h)
    by_cases hmid : i.1 < r.1 ∧ r.1 < j.1
    · have hφr : φ r = ⟨i.1 + j.1 - r.1, by lia⟩ := by
        simp only [φ, Equiv.coe_fn_mk, hmid, and_self, ↓reduceDIte]
      have hcr_val : (cycSucc r).1 = r.1 + 1 := cycSucc_val_of_lt (by lia)
      have hpr : twoOptPerm i j r = cycSucc (φ r) := by
        rw [twoOptPerm_apply]; split_ifs with hc
        · ext; rw [cycSucc_val_of_lt (by rw [hφr]; dsimp only; lia), hφr]; dsimp only; lia
        · lia
      have hpcr : twoOptPerm i j (cycSucc r) = φ r := by
        rw [twoOptPerm_apply]; split_ifs with hc <;> [rw [hφr]; lia]
        exact Fin.ext (by dsimp only; lia)
      simp only [ew, ev, w, twoOptEquiv_apply, hpr, hpcr]; rw [EdgeLabeling.get_comm]
    · have hφr : φ r = r := by simp only [φ, Equiv.coe_fn_mk, hmid, ↓reduceDIte]
      have hpr : twoOptPerm i j r = r := by
        rw [twoOptPerm_apply]; split_ifs with hc
        · exact (hmid ⟨hc.1, lt_of_le_of_ne hc.2 hrj_val⟩).elim
        · rfl
      have hpcr : twoOptPerm i j (cycSucc r) = cycSucc r := by
        by_cases hr_lt_i : r.1 < i.1
        · have hcr_val : (cycSucc r).1 = r.1 + 1 := cycSucc_val_of_lt (by lia)
          rw [twoOptPerm_apply]; split_ifs with hc <;> [lia; rfl]
        · have hj_lt_r : j.1 < r.1 := by lia
          by_cases hr_lt_n : r.1 + 1 < n
          · have hcr_val : (cycSucc r).1 = r.1 + 1 := cycSucc_val_of_lt hr_lt_n
            rw [twoOptPerm_apply]; split_ifs with hc <;> [lia; rfl]
          · rw [show cycSucc r = ⟨0, by lia⟩ from Fin.ext (cycSucc_last (by lia))]
            exact twoOptPerm_zero i j (by lia)
      simp only [ew, ev, w, twoOptEquiv_apply, hpr, hpcr, hφr]
  rw [hprod_split ev, hprod_split ew, hU_eq]
  have hcancel : (∏ r ∈ U, ev r) * (∏ r ∈ U, ev r) = 1 := multisign_mul_self _
  have hew_i : ew i = σ.get (v i) (v j)
      (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) := by
    simp only [ew, w, twoOptEquiv_apply, hp_i, hp_ci]
  have hew_j : ew j = σ.get (v (cycSucc i)) (v (cycSucc j))
      (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) := by
    simp only [ew, w, twoOptEquiv_apply, hp_j, hp_cj]
  have hev_i : ev i = σ.get (v i) (v (cycSucc i))
      (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) := rfl
  have hev_j : ev j = σ.get (v j) (v (cycSucc j))
      (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) := rfl
  calc
    (ev i * (ev j * ∏ r ∈ U, ev r)) * (ew i * (ew j * ∏ r ∈ U, ev r))
      = ev i * ev j * ew i * ew j * ((∏ r ∈ U, ev r) * (∏ r ∈ U, ev r)) := by ac_rfl
    _ = ev i * ev j * ew i * ew j := by rw [hcancel, mul_one]
    _ = _ := by rw [hev_i, hev_j, hew_i, hew_j]

/-- **Hourglass Lemma**: in a multisigned complete graph on `V` with vertex bijection
`v : Fin n ≃ V` and indices `i < j` such that $v_i, v_{i+1}, v_j, v_{j+1}$ are pairwise distinct,
the Hamiltonian cycle $v_0 v_1 \dots v_{n-1}$ and its 2-opt segment reversal have the same
multisign if and only if
$\sigma(v_i, v_{i+1}) \sigma(v_j, v_{j+1}) = \sigma(v_i, v_j) \sigma(v_{i+1}, v_{j+1})$. -/
theorem hourglass_walkMultisign_eq_iff {V : Type*} {n m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) (v : Fin n ≃ V) {i j : Fin n}
    (hij : i < j) (hdist : [v i, v (cycSucc i), v j, v (cycSucc j)].Nodup) :
    walkMultisign σ
        (vertexCycle (Nat.le_trans (by decide) (four_le_of_hourglass_nodup v hdist)) v.injective) =
      walkMultisign σ
        (vertexCycle (Nat.le_trans (by decide) (four_le_of_hourglass_nodup v hdist))
          (twoOptEquiv v i j).injective) ↔
      σ.get (v i) (v (cycSucc i)) (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) *
        σ.get (v j) (v (cycSucc j))
          (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) =
      σ.get (v i) (v j) (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) *
        σ.get (v (cycSucc i)) (v (cycSucc j))
          (by simp only [List.nodup_cons, List.mem_cons] at hdist; tauto) := by
  rw [← multisign_mul_eq_one_iff, hourglass_walkMultisign_mul_eq σ v hij hdist, mul_assoc,
    multisign_mul_eq_one_iff]

end Hourglass

/-! ### 5. Fan Triangulation of Cycles -/

section FanTriangulation

/-- The `r`-th fan triangle $\{v_0, v_{r+1}, v_{r+2}\}$ in a cycle with vertices `v : Fin k → V`
(`3 ≤ k`, `r : Fin (k - 2)`). -/
noncomputable def fanTriangle {V : Type*} {k : ℕ} (v : Fin k → V) (hk : 3 ≤ k)
    (r : Fin (k - 2)) : Finset V := by
  classical
  exact {v ⟨0, by lia⟩, v ⟨r.1 + 1, by lia⟩, v ⟨r.1 + 2, by lia⟩}

/-- Definitional expansion of `fanTriangle`. -/
theorem fanTriangle_def {V : Type*} {k : ℕ} (v : Fin k → V) (hk : 3 ≤ k) (r : Fin (k - 2)) :
    fanTriangle v hk r = by
      classical
      exact {v ⟨0, by lia⟩, v ⟨r.1 + 1, by lia⟩, v ⟨r.1 + 2, by lia⟩} := rfl

/-- Membership characterization for `fanTriangle v hk r`. -/
@[simp, grind =]
theorem mem_fanTriangle_iff {V : Type*} {k : ℕ} (v : Fin k → V) (hk : 3 ≤ k)
    (r : Fin (k - 2)) (x : V) :
    x ∈ fanTriangle v hk r ↔
      x = v ⟨0, by lia⟩ ∨ x = v ⟨r.1 + 1, by lia⟩ ∨ x = v ⟨r.1 + 2, by lia⟩ := by
  classical
  simp only [fanTriangle_def, Finset.mem_insert, Finset.mem_singleton]

/-- When `v : Fin k → V` is injective (`3 ≤ k`), each `fanTriangle v hk r` is a `3`-clique of
`completeGraph V`. -/
theorem fanTriangle_is3Clique {V : Type*} {k : ℕ} {v : Fin k → V} (hv : Function.Injective v)
    (hk : 3 ≤ k) (r : Fin (k - 2)) :
    (completeGraph V).IsNClique 3 (fanTriangle v hk r) := by
  classical
  rw [fanTriangle_def, SimpleGraph.is3Clique_triple_iff]
  exact ⟨hv.ne (by simp), hv.ne (by simp), hv.ne (by simp)⟩

/-- Explicit product of the three edge multisigns of `fanTriangle v hk r`. -/
theorem triangleMultisign_fanTriangle {V : Type*} {k m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) {v : Fin k → V}
    (hv : Function.Injective v) (hk : 3 ≤ k) (r : Fin (k - 2)) :
    triangleMultisign σ (fanTriangle_is3Clique hv hk r) =
      σ.get (v ⟨0, by lia⟩) (v ⟨r.1 + 1, by lia⟩) (hv.ne (by simp)) *
        σ.get (v ⟨r.1 + 1, by lia⟩) (v ⟨r.1 + 2, by lia⟩) (hv.ne (by simp)) *
        σ.get (v ⟨0, by lia⟩) (v ⟨r.1 + 2, by lia⟩) (hv.ne (by simp)) := by
  classical
  have ht3 : (completeGraph V).IsNClique 3
      {v ⟨0, by lia⟩, v ⟨r.1 + 1, by lia⟩, v ⟨r.1 + 2, by lia⟩} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hv.ne (by simp), hv.ne (by simp), hv.ne (by simp)⟩
  rw [triangleMultisign_congr σ (fanTriangle_def v hk r) (ht₂ := ht3)]
  exact triangleMultisign_triple σ (hv.ne (by simp)) (hv.ne (by simp)) (hv.ne (by simp)) ht3

private lemma prod_fanTriangle_aux {V : Type*} {k m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) {v : Fin k → V}
    (hv : Function.Injective v) :
    ∀ (d : ℕ) (hd : d + 2 ≤ k),
      (∏ r : Fin d,
        (σ.get (v ⟨0, by lia⟩) (v ⟨r.1 + 1, by lia⟩) (hv.ne (by simp)) *
          σ.get (v ⟨r.1 + 1, by lia⟩) (v ⟨r.1 + 2, by lia⟩) (hv.ne (by simp)) *
          σ.get (v ⟨0, by lia⟩) (v ⟨r.1 + 2, by lia⟩) (hv.ne (by simp)))) =
      (∏ i : Fin (d + 1), σ.get (v ⟨i.1, by lia⟩) (v ⟨i.1 + 1, by lia⟩) (hv.ne (by simp))) *
        σ.get (v ⟨d + 1, by lia⟩) (v ⟨0, by lia⟩) (hv.ne (by simp))
  | 0, hd => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, zero_add]
    rw [Fin.prod_univ_one]
    simp only [Fin.val_zero, zero_add]
    rw [EdgeLabeling.get_comm (v ⟨0, by lia⟩) (v ⟨1, by lia⟩), multisign_mul_self]
  | d + 1, hd => by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_fanTriangle_aux σ hv d (by lia)]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [EdgeLabeling.get_comm (v ⟨0, by lia⟩) (v ⟨d + 1, by lia⟩),
      show σ.get (v ⟨d + 1 + 1, by lia⟩) (v ⟨0, by lia⟩) (hv.ne (by simp)) =
        σ.get (v ⟨0, by lia⟩) (v ⟨d + 2, by lia⟩) (hv.ne (by simp)) from
          EdgeLabeling.get_comm _ _ _]
    let P := ∏ i : Fin (d + 1), σ.get (v ⟨i.1, by lia⟩) (v ⟨i.1 + 1, by lia⟩) (hv.ne (by simp))
    let a₁ := σ.get (v ⟨0, by lia⟩) (v ⟨d + 1, by lia⟩) (hv.ne (by simp))
    let b := σ.get (v ⟨d + 1, by lia⟩) (v ⟨d + 2, by lia⟩) (hv.ne (by simp))
    let c := σ.get (v ⟨0, by lia⟩) (v ⟨d + 2, by lia⟩) (hv.ne (by simp))
    change (P * a₁) * (a₁ * b * c) = (P * b) * c
    calc
      (P * a₁) * (a₁ * b * c) = (P * b) * c * (a₁ * a₁) := by ac_rfl
      _ = (P * b) * c := by rw [multisign_mul_self, mul_one]

/-- **Fan triangulation of an indexed cycle**: the multisign of `vertexCycle hk hv` in a multisigned
complete graph equals the product of the multisigns of its `k - 2` fan triangles
$\triangle v_0 v_{r+1} v_{r+2}$. -/
theorem walkMultisign_vertexCycle_eq_prod_fanTriangle {V : Type*} {k m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) (hk : 3 ≤ k) {v : Fin k → V}
    (hv : Function.Injective v) :
    walkMultisign σ (vertexCycle hk hv) =
      ∏ r : Fin (k - 2), triangleMultisign σ (fanTriangle_is3Clique hv hk r) := by
  rw [Finset.prod_congr rfl fun r _ ↦ triangleMultisign_fanTriangle σ hv hk r,
    prod_fanTriangle_aux σ hv (k - 2) (by lia), vertexCycle_def, walkMultisign_concat,
    walkMultisign_prefixWalk_eq_prod]
  let e : Fin ((k - 2) + 1) ≃ Fin (k - 1) := finCongr (by lia)
  congr 1
  · rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [e, finCongr_apply, Fin.val_cast]
  · have hidx : (⟨(k - 2) + 1, by lia⟩ : Fin k) = ⟨k - 1, by lia⟩ := Fin.ext (by lia)
    congr 1; exact congrArg v hidx.symm

/-- **Fan triangulation of an arbitrary cycle**: for any cycle `P` in a multisigned complete graph
on `V`, `walkMultisign σ P` equals the product of the multisigns of the `P.length - 2` fan triangles
formed from `P.getVert`. -/
theorem walkMultisign_eq_prod_fanTriangle_of_isCycle {V : Type*} {m : ℕ}
    (σ : (completeGraph V).EdgeLabeling (MultisignGroup m)) {u : V}
    {P : (completeGraph V).Walk u u} (hP : P.IsCycle) :
    walkMultisign σ P =
      ∏ r : Fin (P.length - 2),
        triangleMultisign σ
          (fanTriangle_is3Clique (getVert_injective_of_isCycle hP) hP.three_le_length r) := by
  conv_lhs => rw [eq_vertexCycle_of_isCycle hP]
  rw [walkMultisign_copy, walkMultisign_vertexCycle_eq_prod_fanTriangle]

/-- Signed specialization of fan triangulation: for any cycle `P` in a signed complete graph on
`V`, `P.sign σ` equals the product of `triangleSign` over the `P.length - 2` fan triangles of `P`.
-/
theorem sign_eq_prod_fanTriangle_of_isCycle {V : Type*}
    (σ : (completeGraph V).EdgeLabeling ℤˣ) {u : V}
    {P : (completeGraph V).Walk u u} (hP : P.IsCycle) :
    P.sign σ =
      ∏ r : Fin (P.length - 2),
        triangleSign σ
          (fanTriangle_is3Clique (getVert_injective_of_isCycle hP) hP.three_le_length r) := by
  have h := congrFun (walkMultisign_eq_prod_fanTriangle_of_isCycle (toSingletonMultisign σ) hP) 0
  simpa only [walkMultisign_toSingletonMultisign, Finset.prod_apply,
    triangleMultisign_toSingletonMultisign] using h

end FanTriangulation

end Papers.arxiv_2502_10612
