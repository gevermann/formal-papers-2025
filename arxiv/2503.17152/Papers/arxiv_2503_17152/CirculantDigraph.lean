module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Lydia Mirabel
   Mendoza-Cadena, "A Note on Mixed Cages of Girth 5", arXiv:2503.17152,
   https://arxiv.org/abs/2503.17152v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Circulant
public import PaperLib.Combinatorics.MixedGraph.MixedCage
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Primitive Elements of Finite Fields and Circulant Digraphs

This module formalizes the algebraic and directed-graph preliminaries in Section 2
(`\label{sec:preliminaries}`, `arxiv.tex:123-127`) of Araujo-Pardo and Mendoza-Cadena
(`arXiv:2503.17152`):

1. **Primitive elements of $\mathbb{F}_q^\times$** (`arxiv.tex:123`):
   multiplicative generators `IsPrimitiveElement` of `Fˣ`, unconditional existence on every finite
   field via cyclicity of `Fˣ`, characterization by `orderOf ξ = q - 1` and by unique powers
   `{ξ^0, ξ^1, ..., ξ^{q-2}}`, modular-exponent bijection `zmodEquivUnits` between `ZMod (q - 1)`
   and `Fˣ`, and explicit verification that `3` is a primitive element of `(ZMod 7)ˣ` while `2`
   is not (`2 ^ 3 = 1`).
2. **Circulant digraphs $\vec{C}_n(i_1, \dots, i_k)$** (`arxiv.tex:125-127`):
   `circulantDigraph` (abbreviating `Digraph.circulantZMod`) and `stdCirculantDigraph` on `ZMod n`,
   orientation (asymmetry) when `2 * z < n`, and proof that when `n = z * (g - 1) + 1` with
   `1 ≤ z` and `3 ≤ g`, $\vec{C}_n(1, 2, \dots, z)$ embeds via `MixedGraph.ofOrientedDigraph` as a
   `[z, 0; g]`-mixed graph.

## Main declarations

- `Papers.arxiv_2503_17152.IsPrimitiveElement`,
  `Papers.arxiv_2503_17152.exists_isPrimitiveElement`,
  `Papers.arxiv_2503_17152.isPrimitiveElement_iff_orderOf`,
  `Papers.arxiv_2503_17152.isPrimitiveElement_iff_powers_range`,
  `Papers.arxiv_2503_17152.zmodEquivUnits`,
  `Papers.arxiv_2503_17152.zmodEquivUnits_add`,
  `Papers.arxiv_2503_17152.isPrimitiveElement_three_zmod_seven`,
  `Papers.arxiv_2503_17152.not_isPrimitiveElement_two_zmod_seven`
- `Papers.arxiv_2503_17152.circulantDigraph`,
  `Papers.arxiv_2503_17152.stdCirculantDigraph`,
  `Papers.arxiv_2503_17152.isOriented_stdCirculantDigraph`,
  `Papers.arxiv_2503_17152.isMixedRegularOfGirth_stdCirculantDigraph`

## Source correspondence

- `\label{sec:preliminaries}` (`arxiv.tex:123-127`):
  - `arxiv.tex:123` (primitive elements): `IsPrimitiveElement`, `exists_isPrimitiveElement`,
    `isPrimitiveElement_iff_orderOf`, `isPrimitiveElement_iff_powers_range`, `zmodEquivUnits`,
    `zmodEquivUnits_add`, `isPrimitiveElement_three_zmod_seven`,
    `not_isPrimitiveElement_two_zmod_seven`.
  - `arxiv.tex:125-127` (circulant digraphs): `circulantDigraph`, `stdCirculantDigraph`,
    `isOriented_stdCirculantDigraph`, `isMixedRegularOfGirth_stdCirculantDigraph`.

## Formalization notes

In `arxiv.tex:123` (`arXiv:2503.17152`), the passing example mentions `2` as a primitive element
of $\mathbb{F}_7$; however, in `ZMod 7` one has `2 ^ 3 = 1` (multiplicative order `3 < 6`), so
`2` is not primitive (`not_isPrimitiveElement_two_zmod_seven`), whereas `3` is a primitive element
of `(ZMod 7)ˣ` (`isPrimitiveElement_three_zmod_seven`).
-/

public section

namespace Papers.arxiv_2503_17152

open Finset Function TauCeti

/-- An element `ξ : Fˣ` of a field `F` is a *primitive element* if its powers generate the entire
multiplicative group `Fˣ`. -/
def IsPrimitiveElement {F : Type*} [Field F] (ξ : Fˣ) : Prop :=
  ∀ u : Fˣ, u ∈ Subgroup.zpowers ξ

lemma isPrimitiveElement_def {F : Type*} [Field F] (ξ : Fˣ) :
    IsPrimitiveElement ξ = ∀ u : Fˣ, u ∈ Subgroup.zpowers ξ := by rfl

/-- Characterization of `IsPrimitiveElement ξ`. -/
@[simp, grind =]
theorem isPrimitiveElement_iff {F : Type*} [Field F] {ξ : Fˣ} :
    IsPrimitiveElement ξ ↔ ∀ u : Fˣ, u ∈ Subgroup.zpowers ξ := by rfl

/-- Every finite field `F` possesses a primitive element `ξ : Fˣ`. -/
theorem exists_isPrimitiveElement (F : Type*) [Field F] [Finite F] :
    ∃ ξ : Fˣ, IsPrimitiveElement ξ := by
  exact IsCyclic.exists_generator

/-- On a finite field `F` of cardinality `q`, `ξ : Fˣ` is primitive if and only if
`orderOf ξ = q - 1`. -/
theorem isPrimitiveElement_iff_orderOf {F : Type*} [Field F] [Fintype F] {ξ : Fˣ} :
    IsPrimitiveElement ξ ↔ orderOf ξ = Fintype.card F - 1 := by
  classical
  have hcard : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [← hcard]
  refine ⟨fun h ↦ orderOf_eq_card_of_forall_mem_zpowers h, fun h u ↦ ?_⟩
  have htop : Subgroup.zpowers ξ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h])
  rw [htop]
  trivial

/-- On a finite field `F` of cardinality `q`, every nonzero element is `ξ ^ i` for some
`i < q - 1` if and only if `ξ` is primitive. -/
theorem isPrimitiveElement_iff_powers_range {F : Type*} [Field F] [Fintype F] {ξ : Fˣ} :
    IsPrimitiveElement ξ ↔ ∀ u : Fˣ, ∃ i < Fintype.card F - 1, ξ ^ i = u := by
  classical
  refine ⟨fun h u ↦ ?_, fun h ↦ ?_⟩
  · have hord : orderOf ξ = Fintype.card F - 1 := isPrimitiveElement_iff_orderOf.mp h
    have hmem : u ∈ Submonoid.powers ξ := mem_powers_iff_mem_zpowers.mpr (h u)
    obtain ⟨m, rfl⟩ := hmem
    have hpos : 0 < Fintype.card F - 1 :=
      Nat.sub_pos_of_lt Fintype.one_lt_card
    refine ⟨m % (Fintype.card F - 1), Nat.mod_lt m hpos, ?_⟩
    rw [← hord, pow_mod_orderOf]
  · intro u
    obtain ⟨i, _, rfl⟩ := h u
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, zpow_natCast ξ i⟩

/-- Exponent bijection `ZMod (q - 1) ≃ Fˣ` induced by a primitive element `ξ : Fˣ`, respecting
modular addition of exponents (`ξ ^ ((a + b).val) = ξ ^ a.val * ξ ^ b.val`). -/
noncomputable def zmodEquivUnits {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) : ZMod (Fintype.card F - 1) ≃ Fˣ :=
  let _ : NeZero (Fintype.card F - 1) := ⟨(Nat.sub_pos_of_lt Fintype.one_lt_card).ne'⟩
  have hord : orderOf ξ = Fintype.card F - 1 := isPrimitiveElement_iff_orderOf.mp hξ
  { toFun := fun a ↦ ξ ^ a.val
    invFun := fun u ↦ ((Classical.choose ((isPrimitiveElement_iff_powers_range.mp hξ) u) : ℕ) :
      ZMod (Fintype.card F - 1))
    left_inv := fun a ↦ by
      dsimp only
      set m := Classical.choose ((isPrimitiveElement_iff_powers_range.mp hξ) (ξ ^ a.val))
      have hm := Classical.choose_spec ((isPrimitiveElement_iff_powers_range.mp hξ) (ξ ^ a.val))
      have heq : m = a.val :=
        pow_injOn_Iio_orderOf (hord.symm ▸ hm.1) (hord.symm ▸ a.val_lt) hm.2
      change (m : ZMod (Fintype.card F - 1)) = a
      rw [heq, ZMod.natCast_zmod_val]
    right_inv := fun u ↦ by
      dsimp only
      set m := Classical.choose ((isPrimitiveElement_iff_powers_range.mp hξ) u)
      have hm := Classical.choose_spec ((isPrimitiveElement_iff_powers_range.mp hξ) u)
      change ξ ^ (m : ZMod (Fintype.card F - 1)).val = u
      rw [ZMod.val_natCast_of_lt hm.1, hm.2] }

/-- Evaluation of `zmodEquivUnits hξ` on `(i : ZMod (q - 1))` when `i < q - 1`. -/
@[simp]
theorem zmodEquivUnits_natCast {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {i : ℕ} (hi : i < Fintype.card F - 1) :
    zmodEquivUnits hξ (i : ZMod (Fintype.card F - 1)) = ξ ^ i := by
  have : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  unfold zmodEquivUnits
  rw [Equiv.coe_fn_mk, ZMod.val_natCast_of_lt hi]

/-- Modular addition of exponents in `ZMod (q - 1)` corresponds to multiplication in `Fˣ`. -/
theorem zmodEquivUnits_add {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) (a b : ZMod (Fintype.card F - 1)) :
    zmodEquivUnits hξ (a + b) = zmodEquivUnits hξ a * zmodEquivUnits hξ b := by
  have : NeZero (Fintype.card F - 1) := ⟨(Nat.sub_pos_of_lt Fintype.one_lt_card).ne'⟩
  have hord : orderOf ξ = Fintype.card F - 1 := isPrimitiveElement_iff_orderOf.mp hξ
  unfold zmodEquivUnits
  rw [Equiv.coe_fn_mk, ZMod.val_add]
  set s := a.val + b.val
  have hmod : ξ ^ (s % (Fintype.card F - 1)) = ξ ^ s := by
    rw [← hord, pow_mod_orderOf]
  rw [hmod, pow_add]

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete check on `ZMod 7`: the residue class `3` is a primitive element of `(ZMod 7)ˣ`. -/
theorem isPrimitiveElement_three_zmod_seven :
    IsPrimitiveElement (Units.mk0 (3 : ZMod 7) (by decide)) := by
  rw [isPrimitiveElement_iff_powers_range]
  decide

/-- Concrete check on `ZMod 7`: `2` is NOT a primitive element of `(ZMod 7)ˣ` (since `2 ^ 3 = 1`),
contrary to the passing example in `arxiv.tex:123`. -/
theorem not_isPrimitiveElement_two_zmod_seven :
    ¬ IsPrimitiveElement (Units.mk0 (2 : ZMod 7) (by decide)) := by
  rw [isPrimitiveElement_iff_powers_range]
  decide

/-- The circulant digraph $\vec{C}_n(S)$ on `ZMod n` with jump set `jumps : Set (ZMod n)`, having
an arc `(a, b)` iff `b = a + i` for some `i ∈ jumps`. -/
public abbrev circulantDigraph (n : ℕ) (jumps : Set (ZMod n)) : Digraph (ZMod n) :=
  Digraph.circulantZMod n jumps

/-- Adjacency characterization of `circulantDigraph n jumps`. -/
theorem circulantDigraph_adj {n : ℕ} {jumps : Set (ZMod n)} {a b : ZMod n} :
    (circulantDigraph n jumps).Adj a b ↔ ∃ i ∈ jumps, b = a + i := by
  rw [Digraph.circulantZMod_adj]
  exact ⟨fun h ↦ ⟨b - a, h, (add_sub_cancel a b).symm⟩,
    fun ⟨i, hi, hb⟩ ↦ by rw [hb, add_sub_cancel_left]; exact hi⟩

/-- The consecutive-jump circulant digraph $\vec{C}_n(1, 2, \dots, z)$ on `ZMod n`. -/
def stdCirculantDigraph (n z : ℕ) : Digraph (ZMod n) :=
  Digraph.circulantZMod n ((Nat.cast : ℕ → ZMod n) '' Set.Icc 1 z)

/-- Adjacency characterization of `stdCirculantDigraph n z`. -/
@[simp]
theorem stdCirculantDigraph_adj {n z : ℕ} {a b : ZMod n} :
    (stdCirculantDigraph n z).Adj a b ↔ ∃ i ∈ Finset.Icc 1 z, b = a + (i : ZMod n) := by
  unfold stdCirculantDigraph
  rw [circulantDigraph_adj]
  simp only [Set.mem_image, Set.mem_Icc, Finset.mem_Icc]
  exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, hb⟩ ↦ ⟨i, hi, hb⟩,
    fun ⟨i, hi, hb⟩ ↦ ⟨(i : ZMod n), ⟨i, hi, rfl⟩, hb⟩⟩

/-- Decidable adjacency on `stdCirculantDigraph n z`. -/
instance instDecidableRelStdCirculantDigraphAdj (n z : ℕ) :
    DecidableRel (stdCirculantDigraph n z).Adj :=
  fun _ _ ↦ decidable_of_iff' _ stdCirculantDigraph_adj

/-- When `2 * z < n`, the consecutive-jump circulant digraph $\vec{C}_n(1, \dots, z)$ is oriented
(asymmetric). -/
theorem isOriented_stdCirculantDigraph {n z : ℕ} (hn : 2 * z < n) :
    (stdCirculantDigraph n z).IsOriented := by
  have : NeZero n := ⟨by omega⟩
  rintro a b hab hba
  obtain ⟨i, hi, rfl⟩ := stdCirculantDigraph_adj.mp hab
  obtain ⟨j, hj, hba'⟩ := stdCirculantDigraph_adj.mp hba
  rw [Finset.mem_Icc] at hi hj
  have hsum : ((i + j : ℕ) : ZMod n) = 0 := by
    have hEq : ((i + j : ℕ) : ZMod n) = (a + (i : ZMod n) + (j : ZMod n)) - a := by
      push_cast; ring
    rw [hEq, ← hba', sub_self]
  have hdvd : n ∣ i + j := (ZMod.natCast_eq_zero_iff (i + j) n).mp hsum
  have hpos : 0 < i + j := by omega
  have hle : n ≤ i + j := Nat.le_of_dvd hpos hdvd
  omega

private lemma walk_jump_bound {n z : ℕ} [NeZero n] :
    ∀ {u v : ZMod n} (p : ArrowWalk (stdCirculantDigraph n z).AdjHom u v),
      ∃ S : ℕ, p.length ≤ S ∧ S ≤ p.length * z ∧ v = u + (S : ZMod n)
  | u, _, @Quiver.Path.nil _ .(_) _ => ⟨0, le_rfl, Nat.zero_le _, by simp⟩
  | u, w, @Quiver.Path.cons _ .(_) _ x _ q e => by
    let _ : Quiver (ZMod n) := ⟨(stdCirculantDigraph n z).AdjHom⟩
    obtain ⟨S, hS1, hS2, hux⟩ := walk_jump_bound q
    change q.length ≤ S at hS1
    change S ≤ q.length * z at hS2
    obtain ⟨i, hi, hxw⟩ := stdCirculantDigraph_adj.mp e.down
    rw [Finset.mem_Icc] at hi
    have hlen : ArrowWalk.length (Quiver.Path.cons q e) = q.length + 1 := rfl
    refine ⟨S + i, ?_, ?_, ?_⟩
    · rw [hlen]; omega
    · rw [hlen]
      calc S + i ≤ q.length * z + z := add_le_add hS2 hi.2
        _ = (q.length + 1) * z := by ring
    · rw [hxw, hux]; push_cast; ring

private def buildCirculantPath {n z : ℕ} (hz : 1 ≤ z) :
    (m : ℕ) → ArrowWalk (stdCirculantDigraph n z).AdjHom
      ((z * 0 : ℕ) : ZMod n) ((z * m : ℕ) : ZMod n)
  | 0 => ArrowWalk.nil _
  | m + 1 =>
    let p := buildCirculantPath (n := n) hz m
    have hadj : (stdCirculantDigraph n z).Adj ((z * m : ℕ) : ZMod n)
        ((z * (m + 1) : ℕ) : ZMod n) := by
      rw [stdCirculantDigraph_adj]
      refine ⟨z, Finset.mem_Icc.mpr ⟨hz, le_rfl⟩, ?_⟩
      push_cast; ring
    p.cons ⟨hadj⟩

private lemma length_buildCirculantPath {n z : ℕ} (hz : 1 ≤ z) :
    ∀ m : ℕ, (buildCirculantPath (n := n) hz m).length = m
  | 0 => rfl
  | m + 1 => by
    unfold buildCirculantPath
    exact congrArg (· + 1) (length_buildCirculantPath hz m)

private lemma vertices_buildCirculantPath {n z : ℕ} (hz : 1 ≤ z) :
    ∀ m : ℕ, (buildCirculantPath (n := n) hz m).vertices =
      (List.range (m + 1)).map (fun k : ℕ ↦ ((z * k : ℕ) : ZMod n))
  | 0 => rfl
  | m + 1 => by
    unfold buildCirculantPath
    rw [ArrowWalk.vertices_cons, vertices_buildCirculantPath hz m, List.concat_eq_append]
    conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]

/-- When `n = z * (g - 1) + 1` with `3 ≤ g`, `2 * z < n`. -/
theorem two_mul_lt_of_eq_mul_sub_one_add_one {n z g : ℕ} (hg : 3 ≤ g)
    (hn : n = z * (g - 1) + 1) : 2 * z < n := by
  have : 2 * z ≤ z * (g - 1) := by
    calc 2 * z = z * 2 := mul_comm 2 z
      _ ≤ z * (g - 1) := Nat.mul_le_mul_left z (by omega)
  omega

/-- When `n = z * (g - 1) + 1` with `1 ≤ z` and `3 ≤ g`, the circulant digraph
$\vec{C}_n(1, 2, \dots, z)$ embeds as a `[z, 0; g]`-mixed graph. -/
theorem isMixedRegularOfGirth_stdCirculantDigraph {n z g : ℕ} [NeZero n] (hz : 1 ≤ z)
    (hg : 3 ≤ g) (hn : n = z * (g - 1) + 1) :
    (MixedGraph.ofOrientedDigraph (stdCirculantDigraph n z)
      (isOriented_stdCirculantDigraph
        (two_mul_lt_of_eq_mul_sub_one_add_one hg hn))).IsMixedRegularOfGirth z 0 g := by
  have h2z : 2 * z < n := two_mul_lt_of_eq_mul_sub_one_add_one hg hn
  let D := stdCirculantDigraph n z
  have hOri := isOriented_stdCirculantDigraph h2z
  let X := MixedGraph.ofOrientedDigraph D hOri
  have hinj_jump : ∀ i ∈ Finset.Icc 1 z, ∀ j ∈ Finset.Icc 1 z,
      (i : ZMod n) = (j : ZMod n) → i = j := by
    intro i hi j hj hij
    rw [Finset.mem_Icc] at hi hj
    rw [← ZMod.val_natCast_of_lt (by omega : i < n),
      ← ZMod.val_natCast_of_lt (by omega : j < n), hij]
  rw [MixedGraph.isMixedRegularOfGirth_iff, MixedGraph.isMixedRegular_iff]
  refine ⟨?_, ?_⟩
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · rw [MixedGraph.inArcDegree_def]
      have hset : Finset.univ.filter (fun u : ZMod n ↦ X.arc u a) =
          (Finset.Icc 1 z).image (fun i : ℕ ↦ a - (i : ZMod n)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, MixedGraph.ofOrientedDigraph_arc,
          stdCirculantDigraph_adj, Finset.mem_image, X, D]
        refine ⟨fun ⟨i, hi, ha⟩ ↦ ⟨i, hi, (eq_sub_iff_add_eq.mpr ha.symm).symm⟩,
          fun ⟨i, hi, hu⟩ ↦ ⟨i, hi, eq_add_of_sub_eq hu⟩⟩
      rw [hset, Finset.card_image_of_injOn]
      · simp
      · intro i hi j hj hEq
        exact hinj_jump i hi j hj (sub_right_inj.mp hEq)
    · rw [MixedGraph.outArcDegree_def]
      have hset : Finset.univ.filter (X.arc a) =
          (Finset.Icc 1 z).image (fun i : ℕ ↦ a + (i : ZMod n)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, MixedGraph.ofOrientedDigraph_arc,
          stdCirculantDigraph_adj, Finset.mem_image, X, D]
        exact ⟨fun ⟨i, hi, hu⟩ ↦ ⟨i, hi, hu.symm⟩, fun ⟨i, hi, hu⟩ ↦ ⟨i, hi, hu.symm⟩⟩
      rw [hset, Finset.card_image_of_injOn]
      · simp
      · intro i hi j hj hEq
        exact hinj_jump i hi j hj (add_left_cancel hEq)
    · rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_)
      rw [SimpleGraph.mem_neighborFinset, MixedGraph.ofOrientedDigraph_digon] at hu
      exact hu
  · rw [MixedGraph.mixedGirth_ofOrientedDigraph]
    have heg : D.egirth = g := by
      refine le_antisymm ?_ ?_
      · let p := buildCirculantPath (n := n) hz (g - 1)
        have hstep : D.Adj ((z * (g - 1) : ℕ) : ZMod n) ((z * 0 : ℕ) : ZMod n) := by
          rw [stdCirculantDigraph_adj]
          refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, ?_⟩
          rw [← Nat.cast_add, hn.symm, ZMod.natCast_self]
          simp
        let c : ArrowWalk D.AdjHom ((z * 0 : ℕ) : ZMod n) ((z * 0 : ℕ) : ZMod n) := p.cons ⟨hstep⟩
        have hlen : c.length = g := by
          change p.length + 1 = g
          rw [length_buildCirculantPath]
          omega
        have hc : c.IsCycle := by
          rw [ArrowWalk.isCycle_def, hlen]
          refine ⟨by omega, ?_⟩
          have hv : c.vertices =
              ((List.range g).map (fun k : ℕ ↦ ((z * k : ℕ) : ZMod n))) ++
                [((z * 0 : ℕ) : ZMod n)] := by
            change (ArrowWalk.cons p ⟨hstep⟩).vertices = _
            rw [ArrowWalk.vertices_cons, vertices_buildCirculantPath hz (g - 1),
              List.concat_eq_append]
            have hg1 : g - 1 + 1 = g := by omega
            rw [hg1]
          rw [hv]
          have hrange : List.range g = 0 :: (List.range (g - 1)).map (· + 1) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0) with ⟨m, rfl⟩
            simpa using List.range_succ_eq_map
          rw [hrange, List.map_cons, List.cons_append, List.tail_cons, List.nodup_append]
          refine ⟨?_, List.nodup_singleton _, ?_⟩
          · rw [List.map_map, List.nodup_map_iff_inj_on (List.nodup_range)]
            intro a ha b hb hab
            simp only [List.mem_range] at ha hb
            simp only [Function.comp_apply] at hab
            have hal : z * (a + 1) < n := by
              calc z * (a + 1) ≤ z * (g - 1) := Nat.mul_le_mul_left z (by omega)
                _ < n := by omega
            have hbl : z * (b + 1) < n := by
              calc z * (b + 1) ≤ z * (g - 1) := Nat.mul_le_mul_left z (by omega)
                _ < n := by omega
            have hmul_eq : z * (a + 1) = z * (b + 1) := by
              rw [← ZMod.val_natCast_of_lt hal, ← ZMod.val_natCast_of_lt hbl, hab]
            have hab1 : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < z) hmul_eq
            omega
          · intro x hx y hy
            rw [List.mem_singleton] at hy; subst hy
            rw [List.mem_map] at hx
            obtain ⟨k, hk, rfl⟩ := hx
            rw [List.mem_map] at hk
            obtain ⟨j, hj, rfl⟩ := hk
            rw [List.mem_range] at hj
            intro h0
            have hlt : z * (j + 1) < n := by
              calc z * (j + 1) ≤ z * (g - 1) := Nat.mul_le_mul_left z (by omega)
                _ < n := by omega
            have hpos : 0 < z * (j + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j)
            have hv0 := congrArg ZMod.val h0
            simp only [Nat.mul_zero, Nat.cast_zero, ZMod.val_zero] at hv0
            rw [ZMod.val_natCast_of_lt hlt] at hv0
            omega
        exact (Digraph.egirth_le_length_of_isCycle hc).trans (by rw [hlen])
      · rw [Digraph.le_egirth_iff]
        intro v c hc
        have hpos : 0 < c.length := ((ArrowWalk.isCycle_def c).mp hc).1
        obtain ⟨S, hS1, hS2, hvv⟩ := walk_jump_bound c
        have hS0 : (S : ZMod n) = 0 := by
          have hEq : (S : ZMod n) = (v + (S : ZMod n)) - v := by ring
          rw [hEq, ← hvv, sub_self]
        have hdvd : n ∣ S := (ZMod.natCast_eq_zero_iff S n).mp hS0
        have hn_le_S : n ≤ S := Nat.le_of_dvd (by omega) hdvd
        have hlt : z * (g - 1) < c.length * z := by omega
        rw [mul_comm z (g - 1)] at hlt
        have hg_lt : g - 1 < c.length := lt_of_mul_lt_mul_right hlt (Nat.zero_le z)
        exact Nat.cast_le.mpr (by omega)
    rw [heg, ENat.toNat_natCast]

end Papers.arxiv_2503_17152
