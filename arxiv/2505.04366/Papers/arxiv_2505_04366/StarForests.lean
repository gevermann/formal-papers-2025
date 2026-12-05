module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.AcyclicExpansion
public import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.BrokenCircuit
public import Papers.arxiv_2505_04366.RootedForest

/-!
# Acyclic Peeling, Stable Spanning Trees, and Star-Forests

Formalization of Section 2.1–2.2 of
Ferenc Bencs and Guus Regts, *Improved bounds on the zeros of the chromatic polynomial of graphs
and claw-free graphs* (`arXiv:2505.04366v2`,
`SubmissionCTrervision.tex`).

All proofs hold under standard Lean axioms.

## Main declarations

- **Classical expansions**: `whitney_chromaticPolynomial_eq`,
  `greene_zaslavsky_chromaticPolynomial_eq`.
- **Source peeling & stable spanning trees (Lemma 2.3)**: `aoPeelPrefix`, `aoPeelLayer`,
  `mem_aoPeelLayer_iff_posetHeight`, `aoToStableTree`, `aoToStableTree_isStableRootedTreeAt`,
  `aoToStableTree_injective`, `aoToStableTree_subtype_injective`, `mem_range_aoToStableTree_iff`.
- **Star-forests & generating polynomial (Lemma 2.4)**: `IsStarForest`, `starForestPolynomial`,
  `starForestPolynomial_eq_acyclicExpansionPoly`, `starForestPolynomial_eq_forestPolynomial`,
  `starForestPolynomial_eq_bcfPolynomial`,
  `aeval_starForestPolynomial_eq_neg_pow_mul_chromaticPolynomial`.

## Source correspondence

- `\label{thm:whitney}` (`SubmissionCTrervision.tex:260-265`): `whitney_chromaticPolynomial_eq`.
- `\label{lem:acyclic to chromatic}` (`SubmissionCTrervision.tex:288-291`):
  `greene_zaslavsky_chromaticPolynomial_eq`.
- `\label{lem:AO --> stable}` (`SubmissionCTrervision.tex:310-323`): `aoPeelPrefix`, `aoPeelLayer`,
  `aoToStableTree`, `aoToStableTree_isStableRootedTreeAt`, `aoToStableTree_injective`,
  `aoToStableTree_subtype_injective`, `mem_range_aoToStableTree_iff`.
- `\label{lem:star forests}` (`SubmissionCTrervision.tex:330-335`): `IsStarForest`,
  `starForestPolynomial`, `starForestPolynomial_eq_acyclicExpansionPoly`,
  `starForestPolynomial_eq_forestPolynomial`, `starForestPolynomial_eq_bcfPolynomial`,
  `aeval_starForestPolynomial_eq_neg_pow_mul_chromaticPolynomial`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph

/-! ### 1. Classical Broken-Circuit and Acyclic-Orientation Expansions -/

section ClassicalExpansions

/-- Whitney's broken-circuit-free expansion of the chromatic polynomial
($\chi_G(x) = x^{|V|} F_G(-1/x)$). -/
theorem whitney_chromaticPolynomial_eq {V K : Type*} [Finite V] [Field K]
    (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) {x : K} (hx : x ≠ 0) :
    Polynomial.aeval x G.chromaticPolynomial =
      x ^ Nat.card V * Polynomial.aeval (-1 / x) (G.bcfPolynomial ord) :=
  G.aeval_chromaticPolynomial_eq_pow_mul_bcfPolynomial ord hx

/-- Greene–Zaslavsky's unique-source acyclic-orientation expansion of the chromatic polynomial
($\chi_G(x) = x^{|V|} A_G(-1/x)$). -/
theorem greene_zaslavsky_chromaticPolynomial_eq {V K : Type*} [Finite V] [Field K]
    (G : SimpleGraph V) (linV : LinearOrder V) {x : K} (hx : x ≠ 0) :
    Polynomial.aeval x G.chromaticPolynomial =
      x ^ Nat.card V * Polynomial.aeval (-1 / x) (G.acyclicExpansionPoly linV) :=
  G.aeval_chromaticPolynomial_eq_pow_mul_acyclicExpansionPoly linV hx

end ClassicalExpansions

/-! ### 2. Peeling Layers, the Map $\phi(\omega)$, and Stable Spanning Trees -/

section PeelingAndStableTrees

variable {W : Type*} {H : SimpleGraph W}

/-- Cumulative union $V_0 \cup \cdots \cup V_k$ of the source-peeling layers of `ρ` rooted at
`v`, starting from $V_0 = \{v\}$ and peeling sources of the remaining induced subdigraph. -/
def aoPeelPrefix (ρ : H.AcyclicOrientation) (v : W) : ℕ → Set W
  | 0 => {v}
  | k + 1 =>
      aoPeelPrefix ρ v k ∪
        {y : W | ∃ hy : y ∈ (aoPeelPrefix ρ v k)ᶜ,
          (ρ.toDigraph.induce (aoPeelPrefix ρ v k)ᶜ).IsSource ⟨y, hy⟩}

@[simp] lemma aoPeelPrefix_zero (ρ : H.AcyclicOrientation) (v : W) :
    aoPeelPrefix ρ v 0 = {v} := by rfl

@[simp] lemma aoPeelPrefix_succ (ρ : H.AcyclicOrientation) (v : W) (k : ℕ) :
    aoPeelPrefix ρ v (k + 1) = aoPeelPrefix ρ v k ∪
      {y : W | ∃ hy : y ∈ (aoPeelPrefix ρ v k)ᶜ,
        (ρ.toDigraph.induce (aoPeelPrefix ρ v k)ᶜ).IsSource ⟨y, hy⟩} := by rfl

/-- Iterative source-peeling layers $V_k(\omega)$ of an acyclic orientation `ρ` rooted at `v`:
$V_0 = \{v\}$, and $V_{k+1}$ is the set of sources of `ρ.toDigraph` induced on
$(V_0 \cup \cdots \cup V_k)^c$. -/
def aoPeelLayer (ρ : H.AcyclicOrientation) (v : W) : ℕ → Set W
  | 0 => {v}
  | k + 1 =>
      {y : W | ∃ hy : y ∈ (aoPeelPrefix ρ v k)ᶜ,
        (ρ.toDigraph.induce (aoPeelPrefix ρ v k)ᶜ).IsSource ⟨y, hy⟩}

@[simp] lemma aoPeelLayer_zero (ρ : H.AcyclicOrientation) (v : W) :
    aoPeelLayer ρ v 0 = {v} := by rfl

@[simp] lemma aoPeelLayer_succ (ρ : H.AcyclicOrientation) (v : W) (k : ℕ) :
    aoPeelLayer ρ v (k + 1) =
      {y : W | ∃ hy : y ∈ (aoPeelPrefix ρ v k)ᶜ,
        (ρ.toDigraph.induce (aoPeelPrefix ρ v k)ᶜ).IsSource ⟨y, hy⟩} := by rfl

/-- `aoPeelPrefix ρ v k` is the union $\bigcup_{i \le k} V_i$ of the first `k + 1` peeling
layers. -/
theorem aoPeelPrefix_eq_biUnion (ρ : H.AcyclicOrientation) (v : W) (k : ℕ) :
    aoPeelPrefix ρ v k = ⋃ i ≤ k, aoPeelLayer ρ v i := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    ext x
    rw [aoPeelPrefix_succ, ← aoPeelLayer_succ, ih]
    simp only [Set.mem_union, Set.mem_iUnion, Nat.le_add_one_iff]
    aesop

/-- When `ρ` has unique source `v` on a finite vertex type, the cumulative prefix
`aoPeelPrefix ρ v k` consists of the vertices of poset height at most `k + 1` in
`ρ.InducedPoset`. -/
theorem mem_aoPeelPrefix_iff_posetHeight [Finite W] {ρ : H.AcyclicOrientation} {v : W}
    (hρ : ρ.HasUniqueSource v) (k : ℕ) (x : W) :
    x ∈ aoPeelPrefix ρ v k ↔ Order.posetHeight ρ.InducedPoset ⟨x⟩ ≤ k + 1 := by
  induction k generalizing x with
  | zero =>
    simp only [aoPeelPrefix_zero, Set.mem_singleton_iff, zero_add]
    have hpos : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨x⟩ :=
      Order.posetHeight_pos (⟨x⟩ : ρ.InducedPoset)
    have h1 : Order.posetHeight ρ.InducedPoset ⟨x⟩ ≤ 1 ↔
        Order.posetHeight ρ.InducedPoset ⟨x⟩ = 1 := by omega
    rw [h1]
    have hiff := hρ.posetHeight_eq_one_iff (w := x)
    rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply] at hiff
    exact hiff.symm
  | succ k ih =>
    simp only [aoPeelPrefix_succ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, ih,
      not_le, Digraph.isSource_iff, Subtype.forall, Digraph.induce_adj]
    refine ⟨?_, fun hle ↦ ?_⟩
    · rintro (hle | ⟨hlt, hsrc⟩)
      · omega
      · by_contra hgt
        push Not at hgt
        have h1lt : 1 < Order.posetHeight ρ.InducedPoset
            ((AcyclicOrientation.InducedPoset.equivVertex ρ).symm x) := by
          rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply]; omega
        obtain ⟨u, hux, huh⟩ := ρ.exists_adj_posetHeight_add_one h1lt
        rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply,
          AcyclicOrientation.InducedPoset.equivVertex_symm_apply] at huh
        exact hsrc u (by omega) hux
    · rcases le_or_gt (Order.posetHeight ρ.InducedPoset ⟨x⟩) (k + 1) with hle' | hlt
      · exact Or.inl hle'
      · refine Or.inr ⟨hlt, fun u hu hux ↦ ?_⟩
        have hlt_ux : Order.posetHeight ρ.InducedPoset ⟨u⟩ <
            Order.posetHeight ρ.InducedPoset ⟨x⟩ :=
          Order.posetHeight_lt_of_lt (AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj hux)
        omega

/-- When `ρ` has unique source `v` on a finite vertex type, `aoPeelLayer ρ v k` consists of the
vertices of poset height `k + 1` in `ρ.InducedPoset`. -/
theorem mem_aoPeelLayer_iff_posetHeight [Finite W] {ρ : H.AcyclicOrientation} {v : W}
    (hρ : ρ.HasUniqueSource v) (k : ℕ) (x : W) :
    x ∈ aoPeelLayer ρ v k ↔ Order.posetHeight ρ.InducedPoset ⟨x⟩ = k + 1 := by
  cases k with
  | zero =>
    have hiff := hρ.posetHeight_eq_one_iff (w := x)
    rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply] at hiff
    simpa only [aoPeelLayer_zero, Set.mem_singleton_iff, zero_add] using hiff.symm
  | succ k =>
    have hpre := mem_aoPeelPrefix_iff_posetHeight hρ (k + 1) x
    have hprev := mem_aoPeelPrefix_iff_posetHeight hρ k x
    rw [aoPeelPrefix_succ, ← aoPeelLayer_succ, Set.mem_union] at hpre
    refine ⟨fun hx ↦ ?_, fun hht ↦ ?_⟩
    · have hle : Order.posetHeight ρ.InducedPoset ⟨x⟩ ≤ k + 2 := hpre.mp (Or.inr hx)
      have hnle : ¬ Order.posetHeight ρ.InducedPoset ⟨x⟩ ≤ k + 1 := by
        rw [← hprev]; exact hx.1
      omega
    · rcases hpre.mpr (by omega) with hk | hk1
      · exfalso; have := hprev.mp hk; omega
      · exact hk1

/-- The stable spanning tree map $\phi(\omega)$ associated to an acyclic orientation `ρ` rooted
at `v` and an edge linear order `ord`: for each $k \ge 0$ and $y \in V_{k+1}$, select the
`ord`-minimum edge $s(x, y)$ among incoming arcs $x \to y$ with $x \in V_k$. -/
def aoToStableTree (ord : LinearOrder (Sym2 W)) (ρ : H.AcyclicOrientation) (v : W) :
    Set (Sym2 W) :=
  {e : Sym2 W | ∃ (k : ℕ) (x y : W),
    x ∈ aoPeelLayer ρ v k ∧ y ∈ aoPeelLayer ρ v (k + 1) ∧
    ρ.toDigraph.Adj x y ∧ e = s(x, y) ∧
    ∀ x' ∈ aoPeelLayer ρ v k, ρ.toDigraph.Adj x' y → ord.le s(x, y) s(x', y)}

lemma aoToStableTree_def (ord : LinearOrder (Sym2 W)) (ρ : H.AcyclicOrientation) (v : W) :
    aoToStableTree ord ρ v = {e : Sym2 W | ∃ (k : ℕ) (x y : W),
      x ∈ aoPeelLayer ρ v k ∧ y ∈ aoPeelLayer ρ v (k + 1) ∧
      ρ.toDigraph.Adj x y ∧ e = s(x, y) ∧
      ∀ x' ∈ aoPeelLayer ρ v k, ρ.toDigraph.Adj x' y → ord.le s(x, y) s(x', y)} := by rfl

@[simp, grind =] lemma mem_aoToStableTree_iff {ord : LinearOrder (Sym2 W)}
    {ρ : H.AcyclicOrientation} {v : W} {e : Sym2 W} :
    e ∈ aoToStableTree ord ρ v ↔ ∃ (k : ℕ) (x y : W),
      x ∈ aoPeelLayer ρ v k ∧ y ∈ aoPeelLayer ρ v (k + 1) ∧
      ρ.toDigraph.Adj x y ∧ e = s(x, y) ∧
      ∀ x' ∈ aoPeelLayer ρ v k, ρ.toDigraph.Adj x' y → ord.le s(x, y) s(x', y) := by rfl

@[simp] lemma aoToStableTree_of_subsingleton [Subsingleton W] (ord : LinearOrder (Sym2 W))
    (ρ : H.AcyclicOrientation) (v : W) : aoToStableTree ord ρ v = ∅ := by
  ext e; simp only [mem_aoToStableTree_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  rintro k x y ⟨-, -, hadj, -⟩
  exact ρ.ne_of_adj hadj (Subsingleton.elim x y)

private lemma walk_exists_cons_of_ne {V₀ : Type*} {G₀ : SimpleGraph V₀} {u w : V₀} (hne : u ≠ w)
    (q : G₀.Walk u w) : ∃ (x : V₀) (h : G₀.Adj u x) (q' : G₀.Walk x w), q = Walk.cons h q' := by
  cases q with
  | nil => exact (hne rfl).elim
  | cons h q' => exact ⟨_, h, q', rfl⟩

private lemma isAcyclic_of_unique_pred {V₀ : Type*} {G₀ : SimpleGraph V₀} (f : V₀ → ℕ)
    (hne : ∀ ⦃a b : V₀⦄, G₀.Adj a b → f a ≠ f b)
    (huniq : ∀ ⦃y x₁ x₂ : V₀⦄, G₀.Adj y x₁ → G₀.Adj y x₂ →
      f x₁ < f y → f x₂ < f y → x₁ = x₂) :
    G₀.IsAcyclic := by
  classical
  intro a c hc
  let S : Finset V₀ := c.support.toFinset
  have hSne : S.Nonempty := ⟨a, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨y, hyS, hfy⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image f) (hSne.image f))
  have hmax : ∀ z ∈ c.support, f z ≤ f y := fun z hz ↦ by
    rw [hfy]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (List.mem_toFinset.mpr hz))
  have hy : y ∈ c.support := List.mem_toFinset.mp hyS
  let c' := c.rotate y hy
  have hc' : c'.IsCycle := hc.rotate hy
  have hmax' : ∀ z ∈ c'.support, f z ≤ f y := fun z hz ↦
    hmax z ((Walk.mem_support_rotate_iff c y hy).mp hz)
  cases hc'_eq : c' with
  | nil => exact hc'.ne_nil hc'_eq
  | @cons _ x₁ _ h₁ p₁ =>
    rw [hc'_eq] at hc' hmax'
    obtain ⟨_, hnot⟩ := (Walk.cons_isCycle_iff p₁ h₁).mp hc'
    obtain ⟨x₂, h₂, q', hrev⟩ := walk_exists_cons_of_ne h₁.ne p₁.reverse
    have hx₁_le : f x₁ ≤ f y := hmax' x₁ (by simp)
    have hx₂_mem : x₂ ∈ p₁.support := by
      have hm : x₂ ∈ p₁.reverse.support := by rw [hrev]; simp
      rwa [Walk.support_reverse, List.mem_reverse] at hm
    have hx₂_le : f x₂ ≤ f y := hmax' x₂ (List.mem_cons_of_mem y hx₂_mem)
    have hx₁_lt : f x₁ < f y := lt_of_le_of_ne hx₁_le (hne h₁).symm
    have hx₂_lt : f x₂ < f y := lt_of_le_of_ne hx₂_le (hne h₂).symm
    have heq := huniq h₁ h₂ hx₁_lt hx₂_lt
    have hedge : s(y, x₂) ∈ p₁.edges := by
      have hm : s(y, x₂) ∈ p₁.reverse.edges := by rw [hrev]; simp
      rwa [Walk.edges_reverse, List.mem_reverse] at hm
    exact hnot (heq ▸ hedge)

private lemma aoToStableTree_subset_edgeSet (ord : LinearOrder (Sym2 W))
    (ρ : H.AcyclicOrientation) (v : W) : aoToStableTree ord ρ v ⊆ H.edgeSet := by
  rintro _ ⟨_, x, y, -, -, hadj, rfl, -⟩
  exact H.mem_edgeSet.mpr (ρ.adj_of_toDigraph_adj hadj)

private lemma aoToStableTree_adj_cases [Finite W] {ord : LinearOrder (Sym2 W)}
    {ρ : H.AcyclicOrientation} {v : W} (hρ : ρ.HasUniqueSource v) {a b : W}
    (hadj : (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).Adj a b) :
    (Order.posetHeight ρ.InducedPoset ⟨a⟩ + 1 = Order.posetHeight ρ.InducedPoset ⟨b⟩ ∧
      ρ.toDigraph.Adj a b ∧
      ∀ x' : W, Order.posetHeight ρ.InducedPoset ⟨x'⟩ = Order.posetHeight ρ.InducedPoset ⟨a⟩ →
        ρ.toDigraph.Adj x' b → ord.le s(a, b) s(x', b)) ∨
    (Order.posetHeight ρ.InducedPoset ⟨b⟩ + 1 = Order.posetHeight ρ.InducedPoset ⟨a⟩ ∧
      ρ.toDigraph.Adj b a ∧
      ∀ x' : W, Order.posetHeight ρ.InducedPoset ⟨x'⟩ = Order.posetHeight ρ.InducedPoset ⟨b⟩ →
        ρ.toDigraph.Adj x' a → ord.le s(b, a) s(x', a)) := by
  obtain ⟨⟨k, x, y, hx, hy, hxy, hs, hmin⟩, -⟩ := hadj
  have hxh := (mem_aoPeelLayer_iff_posetHeight hρ k x).mp hx
  have hyh := (mem_aoPeelLayer_iff_posetHeight hρ (k + 1) y).mp hy
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨by omega, hxy, fun x' hx' hx'y ↦ hmin x' ?_ hx'y⟩
    exact (mem_aoPeelLayer_iff_posetHeight hρ k x').mpr (hx'.trans hxh)
  · refine Or.inr ⟨by omega, hxy, fun x' hx' hx'x ↦ hmin x' ?_ hx'x⟩
    exact (mem_aoPeelLayer_iff_posetHeight hρ k x').mpr (hx'.trans hxh)

private lemma aoToStableTree_exists_parent [Finite W] (ord : LinearOrder (Sym2 W))
    {ρ : H.AcyclicOrientation} {v : W} (hρ : ρ.HasUniqueSource v) {y : W} {k : ℕ}
    (hy : Order.posetHeight ρ.InducedPoset ⟨y⟩ = k + 2) :
    ∃ x : W, Order.posetHeight ρ.InducedPoset ⟨x⟩ = k + 1 ∧
      (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).Adj x y := by
  classical
  have h1lt : 1 < Order.posetHeight ρ.InducedPoset
      ((AcyclicOrientation.InducedPoset.equivVertex ρ).symm y) := by
    rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply]; omega
  obtain ⟨x₀, hx₀y, hx₀h⟩ := ρ.exists_adj_posetHeight_add_one h1lt
  rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply,
    AcyclicOrientation.InducedPoset.equivVertex_symm_apply] at hx₀h
  let P : Set W := {x' ∈ aoPeelLayer ρ v k | ρ.toDigraph.Adj x' y}
  have hx₀P : x₀ ∈ P := ⟨(mem_aoPeelLayer_iff_posetHeight hρ k x₀).mpr (by omega), hx₀y⟩
  let Pfin : Finset W := (Set.toFinite P).toFinset
  let Efin : Finset (Sym2 W) := Pfin.image fun x' ↦ s(x', y)
  have hEne : Efin.Nonempty :=
    ⟨s(x₀, y), Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hx₀P)⟩
  obtain ⟨x, hxPfin, hxe⟩ := Finset.mem_image.mp (@Finset.min'_mem (Sym2 W) ord Efin hEne)
  obtain ⟨hxLayer, hxy⟩ := (Set.Finite.mem_toFinset _).mp hxPfin
  have hyLayer : y ∈ aoPeelLayer ρ v (k + 1) :=
    (mem_aoPeelLayer_iff_posetHeight hρ (k + 1) y).mpr hy
  have hmemT : s(x, y) ∈ aoToStableTree ord ρ v := by
    refine ⟨k, x, y, hxLayer, hyLayer, hxy, rfl, fun x' hx' hx'y ↦ ?_⟩
    rw [hxe]
    exact @Finset.min'_le (Sym2 W) ord Efin s(x', y)
      (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr ⟨hx', hx'y⟩))
  exact ⟨x, (mem_aoPeelLayer_iff_posetHeight hρ k x).mp hxLayer, hmemT, ρ.ne_of_adj hxy⟩

private lemma aoToStableTree_reachable_and_dist_le [Finite W] (ord : LinearOrder (Sym2 W))
    {ρ : H.AcyclicOrientation} {v : W} (hρ : ρ.HasUniqueSource v) :
    ∀ (k : ℕ) (w : W), Order.posetHeight ρ.InducedPoset ⟨w⟩ = k + 1 →
      (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).Reachable v w ∧
        (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).dist v w ≤ k
  | 0, w, hw => by
      have hiff := hρ.posetHeight_eq_one_iff (w := w)
      rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply] at hiff
      rw [hiff.mp hw]
      exact ⟨Reachable.refl v, by simp⟩
  | k + 1, w, hw => by
      obtain ⟨x, hxh, hadj⟩ := aoToStableTree_exists_parent ord hρ hw
      obtain ⟨hr, hd⟩ := aoToStableTree_reachable_and_dist_le ord hρ k x hxh
      refine ⟨hr.trans hadj.reachable, ?_⟩
      obtain ⟨p, _, hp⟩ := hr.exists_path_of_dist
      exact (dist_le (p.concat hadj)).trans (by rw [Walk.length_concat, hp]; omega)

private lemma posetHeight_le_add_walk_length [Finite W] {ord : LinearOrder (Sym2 W)}
    {ρ : H.AcyclicOrientation} {v : W} (hρ : ρ.HasUniqueSource v) {a b : W}
    (p : (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).Walk a b) :
    Order.posetHeight ρ.InducedPoset ⟨b⟩ ≤ Order.posetHeight ρ.InducedPoset ⟨a⟩ + p.length := by
  induction p with
  | nil => simp
  | @cons u₁ u₂ u₃ hadj q ih =>
    have hstep : Order.posetHeight ρ.InducedPoset ⟨u₂⟩ ≤
        Order.posetHeight ρ.InducedPoset ⟨u₁⟩ + 1 := by
      rcases aoToStableTree_adj_cases hρ hadj with ⟨h1, -⟩ | ⟨h2, -⟩ <;> omega
    simp only [Walk.length_cons]
    omega

/-- Spanning stable rooted tree properties of $\phi(\omega)$: when `ρ` has unique source `v` on a
finite vertex type, `T := aoToStableTree ord ρ v` is a spanning stable rooted tree of `(H, v)` of
size `Nat.card W - 1` whose distance from `v` equals `posetHeight - 1`. -/
theorem aoToStableTree_isStableRootedTreeAt [Finite W] (ord : LinearOrder (Sym2 W))
    {ρ : H.AcyclicOrientation} {v : W} (hρ : ρ.HasUniqueSource v) :
    IsStableRootedTreeAt H v (aoToStableTree ord ρ v) ∧
      rootedTreeVerts v (aoToStableTree ord ρ v) = Set.univ ∧
      (aoToStableTree ord ρ v).ncard + 1 = Nat.card W ∧
      ∀ x : W, (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).dist v x =
        Order.posetHeight ρ.InducedPoset ⟨x⟩ - 1 := by
  have hacyc : (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).IsAcyclic := by
    refine isAcyclic_of_unique_pred (fun w ↦ Order.posetHeight ρ.InducedPoset ⟨w⟩)
      (fun a b hadj ↦ ?_) (fun y x₁ x₂ h₁ h₂ hlt₁ hlt₂ ↦ ?_)
    · rcases aoToStableTree_adj_cases hρ hadj with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    · have hc₁ := (aoToStableTree_adj_cases hρ h₁.symm).resolve_right (by omega)
      have hc₂ := (aoToStableTree_adj_cases hρ h₂.symm).resolve_right (by omega)
      have hxh : Order.posetHeight ρ.InducedPoset ⟨x₁⟩ =
          Order.posetHeight ρ.InducedPoset ⟨x₂⟩ := by omega
      have hs : s(x₁, y) = s(x₂, y) := @le_antisymm (Sym2 W) ord.toPartialOrder _ _
        (hc₁.2.2 x₂ hxh.symm hc₂.2.1) (hc₂.2.2 x₁ hxh hc₁.2.1)
      rcases Sym2.eq_iff.mp hs with ⟨h12, -⟩ | ⟨rfl, -⟩
      · exact h12
      · omega
  have hreach_dist : ∀ x : W,
      (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).Reachable v x ∧
        (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).dist v x =
          Order.posetHeight ρ.InducedPoset ⟨x⟩ - 1 := by
    intro x
    have hpos : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨x⟩ :=
      Order.posetHeight_pos (⟨x⟩ : ρ.InducedPoset)
    obtain ⟨hr, hd_le⟩ := aoToStableTree_reachable_and_dist_le ord hρ
      (Order.posetHeight ρ.InducedPoset ⟨x⟩ - 1) x (by omega)
    obtain ⟨p, _, hp⟩ := hr.exists_path_of_dist
    have hd_ge := posetHeight_le_add_walk_length hρ p
    have hv1 : Order.posetHeight ρ.InducedPoset ⟨v⟩ = 1 := by
      have hiff := hρ.posetHeight_eq_one_iff (w := v)
      rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply] at hiff
      exact hiff.mpr rfl
    rw [hv1, hp] at hd_ge
    exact ⟨hr, by omega⟩
  have hspan : rootedTreeVerts v (aoToStableTree ord ρ v) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (hreach_dist x).1
  have hrt : IsRootedTreeAt H v (aoToStableTree ord ρ v) := by
    rw [isRootedTreeAt_iff]
    refine ⟨aoToStableTree_subset_edgeSet ord ρ v, hacyc, fun e he ↦ ?_⟩
    obtain ⟨_, x, y, -, -, -, rfl, -⟩ := he
    exact ⟨x, Sym2.mem_mk_left x y, (hreach_dist x).1⟩
  have hst : IsStableRootedTreeAt H v (aoToStableTree ord ρ v) := by
    rw [isStableRootedTreeAt_iff]
    refine ⟨hrt, fun k x hx y hy hxy hadj ↦ ?_⟩
    have hdx := (hreach_dist x).2.symm.trans hx.2
    have hdy := (hreach_dist y).2.symm.trans hy.2
    have hpx : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨x⟩ :=
      Order.posetHeight_pos (⟨x⟩ : ρ.InducedPoset)
    have hpy : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨y⟩ :=
      Order.posetHeight_pos (⟨y⟩ : ρ.InducedPoset)
    have hne := ρ.posetHeight_ne_of_adj hadj
    rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply,
      AcyclicOrientation.InducedPoset.equivVertex_symm_apply] at hne
    omega
  have hncard : (aoToStableTree ord ρ v).ncard + 1 = Nat.card W := by
    have h := hrt.ncard_rootedTreeVerts
    rwa [hspan, Set.ncard_univ, eq_comm] at h
  exact ⟨hst, hspan, hncard, fun x ↦ (hreach_dist x).2⟩

/-- Distance in `aoToStableTree ord ρ v` from `v` agrees with `aoPeelLayer` membership. -/
theorem mem_aoPeelLayer_iff_dist_aoToStableTree [Finite W] (ord : LinearOrder (Sym2 W))
    {ρ : H.AcyclicOrientation} {v : W} (hρ : ρ.HasUniqueSource v) (k : ℕ) (x : W) :
    x ∈ aoPeelLayer ρ v k ↔
      (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).dist v x = k := by
  rw [mem_aoPeelLayer_iff_posetHeight hρ,
    (aoToStableTree_isStableRootedTreeAt ord hρ).2.2.2 x]
  have hpos : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨x⟩ :=
    Order.posetHeight_pos (⟨x⟩ : ρ.InducedPoset)
  omega

/-- Injectivity of $\phi(\omega)$: on any finite graph `H`, a unique-source acyclic
orientation `ρ ∈ AO(H, v)` is uniquely determined by its stable spanning tree
`aoToStableTree ord ρ v`. -/
theorem aoToStableTree_injective [Finite W] (H : SimpleGraph W) (ord : LinearOrder (Sym2 W))
    (v : W) : Function.Injective
      (fun ρ : {ρ : H.AcyclicOrientation // ρ.HasUniqueSource v} ↦
        aoToStableTree ord ρ.1 v) := by
  rintro ⟨ρ₁, h₁⟩ ⟨ρ₂, h₂⟩ heq
  change aoToStableTree ord ρ₁ v = aoToStableTree ord ρ₂ v at heq
  apply Subtype.ext; apply AcyclicOrientation.toDigraph_injective; ext a b
  have hd₁ := (aoToStableTree_isStableRootedTreeAt ord h₁).2.2.2
  have hd₂ := (aoToStableTree_isStableRootedTreeAt ord h₂).2.2.2
  have hadj_iff : ∀ (ρ : H.AcyclicOrientation), ρ.HasUniqueSource v →
      (∀ x, (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).dist v x =
        Order.posetHeight ρ.InducedPoset ⟨x⟩ - 1) →
      (ρ.toDigraph.Adj a b ↔ H.Adj a b ∧
        (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).dist v a <
          (SimpleGraph.fromEdgeSet (aoToStableTree ord ρ v)).dist v b) := by
    intro ρ _ hd
    have hpa : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨a⟩ :=
      Order.posetHeight_pos (⟨a⟩ : ρ.InducedPoset)
    have hpb : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨b⟩ :=
      Order.posetHeight_pos (⟨b⟩ : ρ.InducedPoset)
    refine ⟨fun hab ↦ ⟨ρ.adj_of_toDigraph_adj hab, ?_⟩, fun ⟨hab, hlt⟩ ↦ ?_⟩
    · have := Order.posetHeight_lt_of_lt (AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj hab)
      rw [hd a, hd b]; omega
    · rcases ρ.adj_iff_or_rev.mp hab with h | h
      · exact h
      · have := Order.posetHeight_lt_of_lt (AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj h)
        rw [hd a, hd b] at hlt; omega
  change ρ₁.toDigraph.Adj a b ↔ ρ₂.toDigraph.Adj a b
  rw [hadj_iff ρ₁ h₁ hd₁, hadj_iff ρ₂ h₂ hd₂, heq]

/-- Codomain-typed injectivity of $\phi : \mathrm{AO}(H, v) \to \mathcal{S}^{\mathrm{span}}_{H, v}$
into spanning stable rooted trees of `(H, v)`. -/
theorem aoToStableTree_subtype_injective [Finite W] (H : SimpleGraph W)
    (ord : LinearOrder (Sym2 W)) (v : W) : Function.Injective
      (fun ρ : {ρ : H.AcyclicOrientation // ρ.HasUniqueSource v} ↦
        (⟨aoToStableTree ord ρ.1 v,
          (aoToStableTree_isStableRootedTreeAt ord ρ.2).1,
          (aoToStableTree_isStableRootedTreeAt ord ρ.2).2.1⟩ :
          {T : Set (Sym2 W) // IsStableRootedTreeAt H v T ∧ rootedTreeVerts v T = Set.univ})) :=
  fun _ _ h ↦ aoToStableTree_injective H ord v (congrArg Subtype.val h)

/-- **Exact image characterization of $\phi(\omega)$**: on a finite graph `H`, an edge set `T`
belongs to the image of `{ρ : H.AcyclicOrientation // ρ.HasUniqueSource v}` under
`aoToStableTree ord · v` if and only if `T` is a spanning stable rooted tree at `v` and every
`T`-edge from distance `k` to distance `k + 1` is `ord`-minimal among all `H`-edges from distance
`k` into the same child vertex. -/
theorem mem_range_aoToStableTree_iff [Finite W] (H : SimpleGraph W) (ord : LinearOrder (Sym2 W))
    (v : W) (T : Set (Sym2 W)) :
    (∃ ρ : H.AcyclicOrientation, ρ.HasUniqueSource v ∧ aoToStableTree ord ρ v = T) ↔
      IsStableRootedTreeAt H v T ∧ rootedTreeVerts v T = Set.univ ∧
        ∀ ⦃x x' y : W⦄, (SimpleGraph.fromEdgeSet T).Adj x y →
          (SimpleGraph.fromEdgeSet T).dist v x + 1 = (SimpleGraph.fromEdgeSet T).dist v y →
          H.Adj x' y →
          (SimpleGraph.fromEdgeSet T).dist v x' = (SimpleGraph.fromEdgeSet T).dist v x →
          ord.le s(x, y) s(x', y) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hst, hspan, -, hdist⟩ := aoToStableTree_isStableRootedTreeAt ord hρ
    refine ⟨hst, hspan, fun x x' y hadjT hdxy hadjH hdx' ↦ ?_⟩
    have hpx : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨x⟩ :=
      Order.posetHeight_pos (⟨x⟩ : ρ.InducedPoset)
    have hpx' : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨x'⟩ :=
      Order.posetHeight_pos (⟨x'⟩ : ρ.InducedPoset)
    have hpy : 1 ≤ Order.posetHeight ρ.InducedPoset ⟨y⟩ :=
      Order.posetHeight_pos (⟨y⟩ : ρ.InducedPoset)
    rw [hdist x, hdist y] at hdxy
    rw [hdist x', hdist x] at hdx'
    have hc := (aoToStableTree_adj_cases hρ hadjT).resolve_right (by omega)
    have hadj_x'y : ρ.toDigraph.Adj x' y :=
      (ρ.adj_iff_or_rev.mp hadjH).resolve_right fun hyx' ↦ by
        have := Order.posetHeight_lt_of_lt (AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj hyx')
        omega
    exact hc.2.2 x' (by omega) hadj_x'y
  · rintro ⟨hst, hspan, hmin⟩
    have hreach : ∀ w : W, (SimpleGraph.fromEdgeSet T).Reachable v w := fun w ↦ by
      have hw : w ∈ rootedTreeVerts v T := hspan ▸ Set.mem_univ w
      exact hw
    have hadj_lt : ∀ ⦃a b : W⦄, H.Adj a b →
        (SimpleGraph.fromEdgeSet T).dist v a < (SimpleGraph.fromEdgeSet T).dist v b ∨
          (SimpleGraph.fromEdgeSet T).dist v b < (SimpleGraph.fromEdgeSet T).dist v a := by
      intro a b hab
      apply lt_or_gt_of_ne; intro heq
      exact hst.2 v (Set.mem_singleton v) ((SimpleGraph.fromEdgeSet T).dist v a)
        ⟨hreach a, rfl⟩ ⟨hreach b, heq.symm⟩ hab.ne hab
    let ρ : H.AcyclicOrientation :=
      AcyclicOrientation.ofHeight H ((SimpleGraph.fromEdgeSet T).dist v) hadj_lt
    have hpred_T : ∀ {y : W}, y ≠ v → ∃ x : W,
        (SimpleGraph.fromEdgeSet T).Adj x y ∧
          (SimpleGraph.fromEdgeSet T).dist v x + 1 = (SimpleGraph.fromEdgeSet T).dist v y := by
      intro y hyv
      obtain ⟨p, _, hp⟩ := (hreach y).exists_path_of_dist
      obtain ⟨x, hyx, q', hrev⟩ := walk_exists_cons_of_ne hyv p.reverse
      have hlen_q' : q'.reverse.length + 1 = p.length := by
        have h := congrArg Walk.length hrev
        simpa [Walk.length_reverse] using h.symm
      have hdx_le : (SimpleGraph.fromEdgeSet T).dist v x ≤ q'.reverse.length :=
        dist_le q'.reverse
      obtain ⟨r, _, hr⟩ := (hreach x).exists_path_of_dist
      have hdy_le : (SimpleGraph.fromEdgeSet T).dist v y ≤
          (SimpleGraph.fromEdgeSet T).dist v x + 1 :=
        (dist_le (r.concat hyx.symm)).trans_eq (by rw [Walk.length_concat, hr])
      exact ⟨x, hyx.symm, by omega⟩
    have hρ : ρ.HasUniqueSource v := by
      rw [AcyclicOrientation.hasUniqueSource_iff_forall_ne_exists_adj]
      intro y hyv
      obtain ⟨x, hxyT, hd⟩ := hpred_T hyv
      exact ⟨x, (AcyclicOrientation.ofHeight_adj_iff H _ hadj_lt x y).mpr
        ⟨hst.isRootedTreeAt.fromEdgeSet_le hxyT, by omega⟩⟩
    have hht_le : ∀ (k : ℕ) (w : W), (SimpleGraph.fromEdgeSet T).dist v w = k →
        Order.posetHeight ρ.InducedPoset ⟨w⟩ ≤ k + 1 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro w hdw
        rcases le_or_gt (Order.posetHeight ρ.InducedPoset ⟨w⟩) 1 with h1 | hgt1
        · omega
        · have h1lt : 1 < Order.posetHeight ρ.InducedPoset
              ((AcyclicOrientation.InducedPoset.equivVertex ρ).symm w) := by
            rwa [AcyclicOrientation.InducedPoset.equivVertex_symm_apply]
          obtain ⟨u, huw, huh⟩ := ρ.exists_adj_posetHeight_add_one h1lt
          rw [AcyclicOrientation.InducedPoset.equivVertex_symm_apply,
            AcyclicOrientation.InducedPoset.equivVertex_symm_apply] at huh
          have hdu : (SimpleGraph.fromEdgeSet T).dist v u < k :=
            hdw ▸ ((AcyclicOrientation.ofHeight_adj_iff H _ hadj_lt u w).mp huw).2
          have := ih ((SimpleGraph.fromEdgeSet T).dist v u) hdu u rfl
          omega
    have hht_ge : ∀ (k : ℕ) (w : W), (SimpleGraph.fromEdgeSet T).dist v w = k →
        k + 1 ≤ Order.posetHeight ρ.InducedPoset ⟨w⟩ := by
      intro k
      induction k with
      | zero => intro w _; exact Order.posetHeight_pos (⟨w⟩ : ρ.InducedPoset)
      | succ k ih =>
        intro w hdw
        have hwv : w ≠ v := by rintro rfl; simp at hdw
        obtain ⟨x, hxwT, hdx⟩ := hpred_T hwv
        have hxwρ : ρ.toDigraph.Adj x w :=
          (AcyclicOrientation.ofHeight_adj_iff H _ hadj_lt x w).mpr
            ⟨hst.isRootedTreeAt.fromEdgeSet_le hxwT, by omega⟩
        have hlt :=
          Order.posetHeight_lt_of_lt (AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj hxwρ)
        have := ih x (by omega)
        omega
    have hlayer : ∀ (k : ℕ) (w : W),
        w ∈ aoPeelLayer ρ v k ↔ (SimpleGraph.fromEdgeSet T).dist v w = k := by
      intro k w
      rw [mem_aoPeelLayer_iff_posetHeight hρ]
      exact ⟨fun h ↦ le_antisymm
          (by have := hht_ge ((SimpleGraph.fromEdgeSet T).dist v w) w rfl; omega)
          (by have := hht_le ((SimpleGraph.fromEdgeSet T).dist v w) w rfl; omega),
        fun h ↦ le_antisymm (hht_le k w h) (hht_ge k w h)⟩
    have hsub : T ⊆ aoToStableTree ord ρ v := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      have habH : H.Adj a b := H.mem_edgeSet.mp (hst.isRootedTreeAt.subset_edgeSet he)
      have habT : (SimpleGraph.fromEdgeSet T).Adj a b := ⟨he, habH.ne⟩
      have hd_ab : (SimpleGraph.fromEdgeSet T).dist v b ≤
          (SimpleGraph.fromEdgeSet T).dist v a + 1 := by
        obtain ⟨p, _, hp⟩ := (hreach a).exists_path_of_dist
        exact (dist_le (p.concat habT)).trans_eq (by rw [Walk.length_concat, hp])
      have hd_ba : (SimpleGraph.fromEdgeSet T).dist v a ≤
          (SimpleGraph.fromEdgeSet T).dist v b + 1 := by
        obtain ⟨p, _, hp⟩ := (hreach b).exists_path_of_dist
        exact (dist_le (p.concat habT.symm)).trans_eq (by rw [Walk.length_concat, hp])
      rcases hadj_lt habH with hlt | hlt
      · refine ⟨(SimpleGraph.fromEdgeSet T).dist v a, a, b, (hlayer _ a).mpr rfl,
          (hlayer _ b).mpr (by omega),
          (AcyclicOrientation.ofHeight_adj_iff H _ hadj_lt a b).mpr ⟨habH, hlt⟩, rfl,
          fun x' hx' hx'b ↦ hmin habT (by omega) (ρ.adj_of_toDigraph_adj hx'b)
            ((hlayer _ x').mp hx')⟩
      · refine ⟨(SimpleGraph.fromEdgeSet T).dist v b, b, a, (hlayer _ b).mpr rfl,
          (hlayer _ a).mpr (by omega),
          (AcyclicOrientation.ofHeight_adj_iff H _ hadj_lt b a).mpr ⟨habH.symm, hlt⟩,
          Sym2.eq_swap,
          fun x' hx' hx'a ↦ hmin habT.symm (by omega) (ρ.adj_of_toDigraph_adj hx'a)
            ((hlayer _ x').mp hx')⟩
    have hcard_T : T.ncard + 1 = Nat.card W := by
      have h := hst.isRootedTreeAt.ncard_rootedTreeVerts
      rwa [hspan, Set.ncard_univ, eq_comm] at h
    have hcard_ao := (aoToStableTree_isStableRootedTreeAt ord hρ).2.2.1
    exact ⟨ρ, hρ, (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm⟩

end PeelingAndStableTrees

/-! ### 3. Star-Forests $\mathcal{F}^\star_G$ and Lemma 2.4 -/

section StarForestsAndLemma24

variable {V : Type*}

/-- An edge set `F` is a **$\star$-forest** of `G` with respect to vertex linear order `linV` and
edge linear order `ord` ($F \in \mathcal{F}^\star_G$) if `F` is a forest in `G` whose restriction
to each connected component `C` of `SimpleGraph.fromEdgeSet F` equals $\phi(\rho)$ for an acyclic
orientation `ρ` of `G.induce C.supp` with unique source $\min_{linV}(C)$. -/
def IsStarForest (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
    ∀ C : (SimpleGraph.fromEdgeSet F).ConnectedComponent,
      ∃ (s₀ : C.supp) (ρ : (G.induce C.supp).AcyclicOrientation),
        (∀ x ∈ C.supp, linV.le s₀.1 x) ∧ ρ.HasUniqueSource s₀ ∧
        aoToStableTree
            (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ C.supp))) ρ s₀ =
          {e : Sym2 C.supp | Sym2.map Subtype.val e ∈ F}

lemma isStarForest_def (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (F : Set (Sym2 V)) :
    IsStarForest G linV ord F = (F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
      ∀ C : (SimpleGraph.fromEdgeSet F).ConnectedComponent,
        ∃ (s₀ : C.supp) (ρ : (G.induce C.supp).AcyclicOrientation),
          (∀ x ∈ C.supp, linV.le s₀.1 x) ∧ ρ.HasUniqueSource s₀ ∧
          aoToStableTree
              (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ C.supp))) ρ s₀ =
            {e : Sym2 C.supp | Sym2.map Subtype.val e ∈ F}) := by rfl

@[grind =] lemma isStarForest_iff {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {F : Set (Sym2 V)} :
    IsStarForest G linV ord F ↔ F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
      ∀ C : (SimpleGraph.fromEdgeSet F).ConnectedComponent,
        ∃ (s₀ : C.supp) (ρ : (G.induce C.supp).AcyclicOrientation),
          (∀ x ∈ C.supp, linV.le s₀.1 x) ∧ ρ.HasUniqueSource s₀ ∧
          aoToStableTree
              (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ C.supp))) ρ s₀ =
            {e : Sym2 C.supp | Sym2.map Subtype.val e ∈ F} := by rfl

lemma IsStarForest.subset_edgeSet {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {F : Set (Sym2 V)} (h : IsStarForest G linV ord F) :
    F ⊆ G.edgeSet := h.1

lemma IsStarForest.isAcyclic {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {F : Set (Sym2 V)} (h : IsStarForest G linV ord F) :
    (SimpleGraph.fromEdgeSet F).IsAcyclic := h.2.1

lemma IsStarForest.edgeSet_fromEdgeSet {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {F : Set (Sym2 V)} (h : IsStarForest G linV ord F) :
    (SimpleGraph.fromEdgeSet F).edgeSet = F := by
  rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, ← Set.subset_compl_iff_disjoint_right]
  exact h.subset_edgeSet.trans G.edgeSet_subset_compl_diagSet

lemma IsStarForest.fromEdgeSet_le {G : SimpleGraph V} {linV : LinearOrder V}
    {ord : LinearOrder (Sym2 V)} {F : Set (Sym2 V)} (h : IsStarForest G linV ord F) :
    SimpleGraph.fromEdgeSet F ≤ G :=
  fun _ _ hab ↦ G.mem_edgeSet.mp (h.subset_edgeSet hab.1)

private lemma exists_uniqueSourceAO_of_subsingleton {U : Type*} [Subsingleton U]
    (H : SimpleGraph U) (u : U) : ∃ ρ : H.AcyclicOrientation, ρ.HasUniqueSource u := by
  have hH : H = ⊥ := Subsingleton.elim _ _
  exact ⟨⟨⊥, hH ▸ Digraph.isOrientationOf_bot_iff.mpr rfl, Digraph.isAcyclic_bot⟩,
    AcyclicOrientation.hasUniqueSource_iff.mpr fun w ↦
      ⟨fun _ ↦ Subsingleton.elim w u, fun _ ↦ Digraph.isSource_bot w⟩⟩

@[simp] lemma isStarForest_empty (G : SimpleGraph V) (linV : LinearOrder V)
    (ord : LinearOrder (Sym2 V)) : IsStarForest G linV ord ∅ := by
  rw [isStarForest_iff]
  refine ⟨Set.empty_subset _, by simp, fun C ↦ ?_⟩
  obtain ⟨w, hw⟩ := C.nonempty_supp
  let _ : Subsingleton C.supp := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
    have hab : (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 V))).connectedComponentMk a =
        (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 V))).connectedComponentMk b := ha.trans hb.symm
    have hr := ConnectedComponent.exact hab
    simpa using hr⟩
  let s₀ : C.supp := ⟨w, hw⟩
  obtain ⟨ρ, hρ⟩ := exists_uniqueSourceAO_of_subsingleton _ s₀
  refine ⟨s₀, ρ, fun x hx ↦ ?_, hρ, ?_⟩
  · have hxw : (⟨x, hx⟩ : C.supp) = s₀ := Subsingleton.elim _ _
    have hval : s₀.1 = x := (congrArg Subtype.val hxw).symm
    exact hval ▸ @le_refl V linV.toPreorder x
  · rw [aoToStableTree_of_subsingleton]; ext e; simp

/-- The **$\star$-forest generating polynomial**
$\sum_{F \in \mathcal{F}^\star_G} X^{|F|} \in \mathbb{Z}[X]$. -/
noncomputable def starForestPolynomial (G : SimpleGraph V) (linV : LinearOrder V)
    (ord : LinearOrder (Sym2 V)) : Polynomial ℤ :=
  ∑ᶠ F : {F : Set (Sym2 V) // IsStarForest G linV ord F}, Polynomial.X ^ F.1.ncard

lemma starForestPolynomial_def (G : SimpleGraph V) (linV : LinearOrder V)
    (ord : LinearOrder (Sym2 V)) :
    starForestPolynomial G linV ord =
      ∑ᶠ F : {F : Set (Sym2 V) // IsStarForest G linV ord F}, Polynomial.X ^ F.1.ncard := by rfl

/-- Transport an acyclic orientation along a graph isomorphism `f : H₁ ≃g H₂`. -/
def mapAO {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : H₁ ≃g H₂) (ρ : H₁.AcyclicOrientation) : H₂.AcyclicOrientation where
  toDigraph := ⟨fun x y ↦ ρ.toDigraph.Adj (f.symm x) (f.symm y)⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨by ext; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
      iff_false, not_and]; exact ρ.not_adj_symm, ?_⟩
    ext; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
    rw [← ρ.adj_iff_or_rev, ← f.symm.map_rel_iff]
  isAcyclic := (Digraph.Iso.isAcyclic_iff
    { toEquiv := f.toEquiv, map_rel_iff' := fun {a b} ↦ by
        change ρ.toDigraph.Adj (f.symm (f a)) (f.symm (f b)) ↔ _; simp }).mp ρ.isAcyclic

/-- `mapAO` preserves `HasUniqueSource`. -/
lemma mapAO_hasUniqueSource {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : H₁ ≃g H₂) {ρ : H₁.AcyclicOrientation} {v : W₁} (h : ρ.HasUniqueSource v) :
    (mapAO f ρ).HasUniqueSource (f v) := by
  rw [AcyclicOrientation.hasUniqueSource_iff]; intro y; obtain ⟨w, rfl⟩ := f.surjective y
  have hsrc : (mapAO f ρ).toDigraph.IsSource (f w) ↔ ρ.toDigraph.IsSource w := by
    rw [Digraph.isSource_iff, Digraph.isSource_iff]
    refine ⟨fun hw u huw ↦ hw (f u) (by
      change ρ.toDigraph.Adj (f.symm (f u)) (f.symm (f w)); simpa using huw), fun hw z hzw ↦ ?_⟩
    obtain ⟨u, rfl⟩ := f.surjective z
    exact hw u (by simpa using (show ρ.toDigraph.Adj (f.symm (f u)) (f.symm (f w)) from hzw))
  rw [hsrc, AcyclicOrientation.hasUniqueSource_iff.mp h w, f.injective.eq_iff]

private lemma aoPeelPrefix_and_layer_mapAO {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (f : H₁ ≃g H₂) (ρ : H₁.AcyclicOrientation) (v : W₁) (k : ℕ) :
    (∀ y : W₂, y ∈ aoPeelPrefix (mapAO f ρ) (f v) k ↔ f.symm y ∈ aoPeelPrefix ρ v k) ∧
      (∀ y : W₂, y ∈ aoPeelLayer (mapAO f ρ) (f v) k ↔ f.symm y ∈ aoPeelLayer ρ v k) := by
  induction k with
  | zero =>
    have h0 : ∀ y : W₂, y = f v ↔ f.symm y = v := fun y ↦
      ⟨fun h ↦ by subst h; simp, fun h ↦ by rw [← h]; simp⟩
    exact ⟨fun y ↦ by simpa using h0 y, fun y ↦ by simpa using h0 y⟩
  | succ k ih =>
    have hlayer : ∀ y : W₂, y ∈ aoPeelLayer (mapAO f ρ) (f v) (k + 1) ↔
        f.symm y ∈ aoPeelLayer ρ v (k + 1) := by
      intro y
      rw [aoPeelLayer_succ, aoPeelLayer_succ]
      refine ⟨fun ⟨hy, hsrc⟩ ↦ ⟨(ih.1 y).not.mp hy, Digraph.isSource_iff.mpr fun ⟨u, hu⟩ huw ↦ ?_⟩,
        fun ⟨hy, hsrc⟩ ↦ ⟨(ih.1 y).not.mpr hy, Digraph.isSource_iff.mpr fun ⟨z, hz⟩ hzy ↦ ?_⟩⟩
      · have hfu : f u ∈ (aoPeelPrefix (mapAO f ρ) (f v) k)ᶜ :=
          (ih.1 (f u)).not.mpr (by simpa using hu)
        refine hsrc.not_adj ⟨f u, hfu⟩ ?_
        rw [Digraph.induce_adj]
        rw [Digraph.induce_adj] at huw
        change ρ.toDigraph.Adj (f.symm (f u)) (f.symm y)
        simpa using huw
      · have hz' : f.symm z ∈ (aoPeelPrefix ρ v k)ᶜ := (ih.1 z).not.mp hz
        refine hsrc.not_adj ⟨f.symm z, hz'⟩ ?_
        rw [Digraph.induce_adj]
        rw [Digraph.induce_adj] at hzy
        exact hzy
    exact ⟨fun y ↦ by
        rw [aoPeelPrefix_succ, aoPeelPrefix_succ, ← aoPeelLayer_succ, ← aoPeelLayer_succ]
        simp only [Set.mem_union, ih.1, hlayer],
      hlayer⟩

/-- `aoToStableTree` commutes with order-compatible graph isomorphisms via `mapAO`. -/
lemma aoToStableTree_mapAO {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : H₁ ≃g H₂) (ord₁ : LinearOrder (Sym2 W₁)) (ord₂ : LinearOrder (Sym2 W₂))
    (hord : ∀ e₁ e₂ : Sym2 W₁, ord₁.le e₁ e₂ ↔
      ord₂.le (Sym2.map f.toEquiv e₁) (Sym2.map f.toEquiv e₂))
    (ρ : H₁.AcyclicOrientation) (v : W₁) :
    aoToStableTree ord₂ (mapAO f ρ) (f v) =
      Sym2.map f.toEquiv '' aoToStableTree ord₁ ρ v := by
  ext e₂; constructor
  · rintro ⟨k, x, y, hx, hy, hxy, rfl, hmin⟩
    refine ⟨s(f.symm x, f.symm y), ⟨k, f.symm x, f.symm y,
      (aoPeelPrefix_and_layer_mapAO f ρ v k).2 x |>.mp hx,
      (aoPeelPrefix_and_layer_mapAO f ρ v (k + 1)).2 y |>.mp hy, hxy, rfl, fun x' hx' hx'y ↦ ?_⟩,
      by simp⟩
    rw [hord]; simpa using hmin (f x')
      ((aoPeelPrefix_and_layer_mapAO f ρ v k).2 (f x') |>.mpr (by simpa using hx'))
      (by change ρ.toDigraph.Adj (f.symm (f x')) (f.symm y); simpa using hx'y)
  · rintro ⟨_, ⟨k, x, y, hx, hy, hxy, rfl, hmin⟩, rfl⟩
    refine ⟨k, f x, f y,
      (aoPeelPrefix_and_layer_mapAO f ρ v k).2 (f x) |>.mpr (by simpa using hx),
      (aoPeelPrefix_and_layer_mapAO f ρ v (k + 1)).2 (f y) |>.mpr (by simpa using hy),
      by change ρ.toDigraph.Adj (f.symm (f x)) (f.symm (f y)); simpa using hxy, rfl,
      fun z hz hzy ↦ ?_⟩
    have hz' := (aoPeelPrefix_and_layer_mapAO f ρ v k).2 z |>.mp hz
    have hzy' : ρ.toDigraph.Adj (f.symm z) y := by
      simpa using (show ρ.toDigraph.Adj (f.symm z) (f.symm (f y)) from hzy)
    simpa using (hord s(x, y) s(f.symm z, y)).mp (hmin (f.symm z) hz' hzy')

private lemma walk_reachable_of_mem_support {H : SimpleGraph V} {a b z : V} (p : H.Walk a b)
    (hz : z ∈ p.support) : H.Reachable a z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; rfl
  | cons hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ Reachable.refl _) fun h ↦ hadj.reachable.trans (ih h)

private lemma walk_lift_subtype {G₁ : SimpleGraph V} {S : Set V} {G₂ : SimpleGraph S}
    (hadj_to : ∀ ⦃x y : S⦄, G₂.Adj x y → G₁.Adj x.1 y.1)
    (hadj_of : ∀ ⦃x y : S⦄, G₁.Adj x.1 y.1 → G₂.Adj x y) :
    ∀ {u w : V} (p : G₁.Walk u w) (hu : u ∈ S) (hw : w ∈ S),
      (∀ z ∈ p.support, z ∈ S) →
        ∃ q : G₂.Walk ⟨u, hu⟩ ⟨w, hw⟩, q.map ⟨Subtype.val, @hadj_to⟩ = p
  | _, _, Walk.nil, _, _, _ => ⟨Walk.nil, rfl⟩
  | _, _, @Walk.cons _ _ _ b _ hab p', hu, hw, hmem => by
      have hb : b ∈ S := hmem b (by simp)
      obtain ⟨q', hq'⟩ := walk_lift_subtype hadj_to hadj_of p' hb hw
        (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
      exact ⟨Walk.cons (hadj_of hab) q', by rw [Walk.map_cons, hq']⟩

private lemma finpartition_univ_eq_iff_part_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Finpartition (Finset.univ : Finset α)} : P = Q ↔ ∀ x : α, P.part x = Q.part x := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Finpartition.ext_iff.mpr ?_⟩
  ext S; refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hS
    exact P.part_eq_of_mem hS hx ▸ h x ▸ Q.part_mem.mpr (Finset.mem_univ x)
  · obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hS
    exact Q.part_eq_of_mem hS hx ▸ (h x).symm ▸ P.part_mem.mpr (Finset.mem_univ x)

/-- Graph isomorphism `G.induce A ≃g G.induce B` induced by set equality `A = B`. -/
def setEqIso (G : SimpleGraph V) {A B : Set V} (h : A = B) :
    G.induce A ≃g G.induce B where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, h.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

/-- Type of acyclic orientations on an induced partition block `G.induce S` with unique source at
the `linV`-minimum element of `S`. -/
abbrev starForestBlockAO [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (linV : LinearOrder V) (π : Finpartition (Finset.univ : Finset V)) (S : π.parts) :=
  {ρ : (G.induce (S.1 : Set V)).AcyclicOrientation //
    ρ.HasUniqueSource ⟨@Finset.min' V linV S.1 (π.nonempty_of_mem_parts S.2),
      @Finset.min'_mem V linV S.1 (π.nonempty_of_mem_parts S.2)⟩}

/-- Edge set of the $\star$-forest assembled from a vertex partition `π` and a family `fam` of
minimum-source acyclic orientations on the blocks of `π`. -/
noncomputable def starForestOfFam [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (π : Finpartition (Finset.univ : Finset V))
    (fam : ∀ S : π.parts, starForestBlockAO G linV π S) : Set (Sym2 V) :=
  ⋃ S : π.parts, Sym2.map Subtype.val ''
    aoToStableTree (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (S.1 : Set V))))
      (fam S).1 ⟨@Finset.min' V linV S.1 (π.nonempty_of_mem_parts S.2),
        @Finset.min'_mem V linV S.1 (π.nonempty_of_mem_parts S.2)⟩

private lemma preimage_starForestOfFam [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {linV : LinearOrder V} {ord : LinearOrder (Sym2 V)}
    (π : Finpartition (Finset.univ : Finset V))
    (fam : ∀ S : π.parts, starForestBlockAO G linV π S) (S : π.parts) :
    {e : Sym2 (S.1 : Set V) | Sym2.map Subtype.val e ∈ starForestOfFam G linV ord π fam} =
      aoToStableTree (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (S.1 : Set V))))
        (fam S).1 ⟨@Finset.min' V linV S.1 (π.nonempty_of_mem_parts S.2),
          @Finset.min'_mem V linV S.1 (π.nonempty_of_mem_parts S.2)⟩ := by
  ext e; simp only [Set.mem_ofPred_eq, starForestOfFam, Set.mem_iUnion, Set.mem_image]
  refine ⟨fun ⟨S', e', he', hmap⟩ ↦ ?_, fun he ↦ ⟨S, e, he, rfl⟩⟩
  induction e using Sym2.ind with | _ a b =>
  induction e' using Sym2.ind with | _ a' b' =>
  have ha' : a.1 ∈ S'.1 := by
    rcases Sym2.eq_iff.mp hmap with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h1 ▸ a'.2
    · exact h2 ▸ b'.2
  have hSS' : S' = S := Subtype.ext (π.eq_of_mem_parts S'.2 S.2 ha' a.2)
  subst hSS'
  exact (Sym2.map.injective Subtype.val_injective hmap) ▸ he'

/-- Two vertices are mutually reachable in `starForestOfFam G linV ord π fam` iff they belong to
the same block of `π`. -/
lemma reachable_starForestOfFam_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {linV : LinearOrder V} {ord : LinearOrder (Sym2 V)}
    (π : Finpartition (Finset.univ : Finset V))
    (fam : ∀ S : π.parts, starForestBlockAO G linV π S) (x y : V) :
    (SimpleGraph.fromEdgeSet (starForestOfFam G linV ord π fam)).Reachable x y ↔
      π.part x = π.part y := by
  have hwalk : ∀ {a b : V},
      (SimpleGraph.fromEdgeSet (starForestOfFam G linV ord π fam)).Walk a b →
        π.part a = π.part b := by
    intro a b p; induction p with
    | nil => rfl
    | @cons u w z hadj _ ih =>
      obtain ⟨S, e', -, hmap⟩ := Set.mem_iUnion.mp hadj.1
      induction e' using Sym2.ind with | _ a b =>
      have huw : u ∈ S.1 ∧ w ∈ S.1 := by
        rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a.2, b.2⟩
        · exact ⟨b.2, a.2⟩
      exact (π.part_eq_of_mem S.2 huw.1).trans ((π.part_eq_of_mem S.2 huw.2).symm.trans ih)
  refine ⟨fun ⟨p⟩ ↦ hwalk p, fun hpart ↦ ?_⟩
  let S : π.parts := ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x)⟩
  have hx : x ∈ S.1 := π.mem_part (Finset.mem_univ x)
  have hy : y ∈ S.1 := by change y ∈ π.part x; rw [hpart]; exact π.mem_part (Finset.mem_univ y)
  let ordS := comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (S.1 : Set V)))
  let T_S := aoToStableTree ordS (fam S).1 ⟨@Finset.min' V linV S.1 (π.nonempty_of_mem_parts S.2),
    @Finset.min'_mem V linV S.1 (π.nonempty_of_mem_parts S.2)⟩
  have hspan := (aoToStableTree_isStableRootedTreeAt ordS (fam S).2).2.1
  have hrx : (SimpleGraph.fromEdgeSet T_S).Reachable _ ⟨x, hx⟩ := hspan ▸ Set.mem_univ _
  have hry : (SimpleGraph.fromEdgeSet T_S).Reachable _ ⟨y, hy⟩ := hspan ▸ Set.mem_univ _
  obtain ⟨p⟩ := hrx.symm.trans hry
  let hom : SimpleGraph.fromEdgeSet T_S →g
      SimpleGraph.fromEdgeSet (starForestOfFam G linV ord π fam) :=
    ⟨Subtype.val, fun {a b} hab ↦ ⟨Set.mem_iUnion.mpr ⟨S, s(a, b), hab.1, rfl⟩,
      Subtype.coe_ne_coe.mpr hab.2⟩⟩
  exact ⟨p.map hom⟩

private lemma isStarForest_starForestOfFam [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {linV : LinearOrder V} {ord : LinearOrder (Sym2 V)}
    (π : Finpartition (Finset.univ : Finset V))
    (fam : ∀ S : π.parts, starForestBlockAO G linV π S) :
    IsStarForest G linV ord (starForestOfFam G linV ord π fam) := by
  let F := starForestOfFam G linV ord π fam
  have hsub : F ⊆ G.edgeSet := by
    rintro _ ⟨_, ⟨S, rfl⟩, e, he, rfl⟩
    have he' := aoToStableTree_subset_edgeSet _ (fam S).1 _ he
    induction e using Sym2.ind with | _ a b =>
    exact G.mem_edgeSet.mpr ((G.induce _).mem_edgeSet.mp he')
  have hacyc : (SimpleGraph.fromEdgeSet F).IsAcyclic := by
    intro a c hc
    let S : π.parts := ⟨π.part a, π.part_mem.mpr (Finset.mem_univ a)⟩
    have ha : a ∈ (S.1 : Set V) := π.mem_part (Finset.mem_univ a)
    have hmem : ∀ z ∈ c.support, z ∈ (S.1 : Set V) := fun z hz ↦ by
      have hpart := (reachable_starForestOfFam_iff π fam a z).mp
        (walk_reachable_of_mem_support c hz)
      change z ∈ π.part a; rw [hpart]; exact π.mem_part (Finset.mem_univ z)
    let ordS := comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (S.1 : Set V)))
    let T_S := aoToStableTree ordS (fam S).1 ⟨@Finset.min' V linV S.1 (π.nonempty_of_mem_parts S.2),
      @Finset.min'_mem V linV S.1 (π.nonempty_of_mem_parts S.2)⟩
    obtain ⟨q, hq⟩ := walk_lift_subtype (G₁ := SimpleGraph.fromEdgeSet F)
      (G₂ := SimpleGraph.fromEdgeSet T_S)
      (fun {x y} hxy ↦ ⟨Set.mem_iUnion.mpr ⟨S, s(x, y), hxy.1, rfl⟩,
        Subtype.coe_ne_coe.mpr hxy.2⟩)
      (fun {x y} hxy ↦ ⟨by
          change s(x, y) ∈ T_S; dsimp only [T_S]
          rw [← preimage_starForestOfFam π fam S]; exact hxy.1,
        Subtype.coe_ne_coe.mp hxy.2⟩) c ha ha hmem
    have hqc : q.IsCycle :=
      (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp (hq.symm ▸ hc)
    exact (aoToStableTree_isStableRootedTreeAt ordS (fam S).2).1.isRootedTreeAt.isAcyclic _ hqc
  refine ⟨hsub, hacyc, fun C ↦ ?_⟩
  obtain ⟨x, hxC⟩ := C.nonempty_supp
  let S : π.parts := ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x)⟩
  have hsupp : (S.1 : Set V) = C.supp := by
    ext z; have hxC' : (SimpleGraph.fromEdgeSet F).connectedComponentMk x = C := hxC
    rw [← hxC']
    change z ∈ π.part x ↔ (SimpleGraph.fromEdgeSet F).connectedComponentMk z =
      (SimpleGraph.fromEdgeSet F).connectedComponentMk x
    rw [ConnectedComponent.eq, reachable_starForestOfFam_iff π fam z x]
    exact π.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ x)
  let φ := setEqIso G hsupp
  let mS : (S.1 : Set V) := ⟨@Finset.min' V linV S.1 (π.nonempty_of_mem_parts S.2),
    @Finset.min'_mem V linV S.1 (π.nonempty_of_mem_parts S.2)⟩
  refine ⟨φ mS, mapAO φ (fam S).1, fun z hz ↦ ?_, mapAO_hasUniqueSource φ (fam S).2, ?_⟩
  · have hzS : z ∈ S.1 := Finset.mem_coe.mp (hsupp.symm ▸ hz)
    exact @Finset.min'_le V linV S.1 z hzS
  · rw [aoToStableTree_mapAO φ
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (S.1 : Set V))))
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ C.supp)))
      (fun e₁ e₂ ↦ by
        rw [comapEdgeLinearOrder_le_iff, comapEdgeLinearOrder_le_iff]
        induction e₁ using Sym2.ind with | _ a b =>
        induction e₂ using Sym2.ind with | _ c d => rfl) (fam S).1 mS,
      ← preimage_starForestOfFam π fam S]
    ext e; constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
    · intro he; induction e using Sym2.ind with | _ a b =>
      exact ⟨s(φ.symm a, φ.symm b), he, by simp [φ, setEqIso]⟩

/-- Cardinality of `starForestOfFam G linV ord π fam` as `∑ S ∈ π.parts, (S.card - 1)`. -/
lemma ncard_starForestOfFam [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {linV : LinearOrder V} {ord : LinearOrder (Sym2 V)}
    (π : Finpartition (Finset.univ : Finset V))
    (fam : ∀ S : π.parts, starForestBlockAO G linV π S) :
    (starForestOfFam G linV ord π fam).ncard = ∑ S ∈ π.parts, (S.card - 1) := by
  let blockSet (S : π.parts) : Set (Sym2 V) :=
    Sym2.map Subtype.val '' aoToStableTree
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (S.1 : Set V))))
      (fam S).1 ⟨@Finset.min' V linV S.1 (π.nonempty_of_mem_parts S.2),
        @Finset.min'_mem V linV S.1 (π.nonempty_of_mem_parts S.2)⟩
  let blockEdges (S : π.parts) : Finset (Sym2 V) := (Set.toFinite (blockSet S)).toFinset
  let finF := Set.toFinite (starForestOfFam G linV ord π fam)
  have hunion : (Finset.univ : Finset π.parts).biUnion blockEdges = finF.toFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blockEdges,
      Set.Finite.mem_toFinset, starForestOfFam, Set.mem_iUnion, blockSet]
  have hdisj : ((Finset.univ : Finset π.parts) : Set π.parts).PairwiseDisjoint blockEdges := by
    intro S₁ _ S₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨e₁, -, rfl⟩ := (Set.Finite.mem_toFinset _).mp he₁
    obtain ⟨e₂, -, hmap⟩ := (Set.Finite.mem_toFinset _).mp he₂
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have ha₁ : a₁.1 ∈ S₂.1 := by
      rcases Sym2.eq_iff.mp hmap with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1.symm ▸ a₂.2
      · exact h2 ▸ b₂.2
    exact hne (Subtype.ext (π.eq_of_mem_parts S₁.2 S₂.2 a₁.2 ha₁))
  rw [Set.ncard_eq_toFinset_card _ finF, ← hunion, Finset.card_biUnion hdisj,
    ← Finset.attach_eq_univ, ← Finset.sum_attach π.parts fun S ↦ S.card - 1]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Set.ncard_eq_toFinset_card (blockSet S)]
  dsimp only [blockSet]
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  let ordS := comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (S.1 : Set V)))
  have hcard := (aoToStableTree_isStableRootedTreeAt ordS (fam S).2).2.2.1
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard
  dsimp only [ordS] at hcard; omega

/-- Bijection between pairs `(π, fam)` of a vertex partition and block minimum-source acyclic
orientations and $\star$-forests `{F // IsStarForest G linV ord F}` via `starForestOfFam`. -/
noncomputable def starForestSigmaEquiv [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) :
    (Σ π : Finpartition (Finset.univ : Finset V), ∀ S : π.parts, starForestBlockAO G linV π S) ≃
      {F : Set (Sym2 V) // IsStarForest G linV ord F} := by
  classical
  exact Equiv.ofBijective
    (fun p ↦ ⟨starForestOfFam G linV ord p.1 p.2, isStarForest_starForestOfFam p.1 p.2⟩)
    ⟨fun ⟨π₁, fam₁⟩ ⟨π₂, fam₂⟩ heq ↦ by
      have hF : starForestOfFam G linV ord π₁ fam₁ = starForestOfFam G linV ord π₂ fam₂ :=
        congrArg Subtype.val heq
      have hπ : π₁ = π₂ := finpartition_univ_eq_iff_part_eq.mpr fun x ↦ by
        ext y
        rw [π₁.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
          π₂.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
          ← reachable_starForestOfFam_iff π₁ fam₁ y x,
          ← reachable_starForestOfFam_iff π₂ fam₂ y x, hF]
      subst hπ
      refine congrArg (Sigma.mk π₁) (funext fun S ↦ aoToStableTree_injective _
        (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (S.1 : Set V)))) _ ?_)
      change aoToStableTree _ (fam₁ S).1 _ = aoToStableTree _ (fam₂ S).1 _
      rw [← preimage_starForestOfFam π₁ fam₁ S, ← preimage_starForestOfFam π₁ fam₂ S, hF],
    fun ⟨F, hF⟩ ↦ by
      let _ : DecidableRel (SimpleGraph.fromEdgeSet F).reachableSetoid.r := Classical.decRel _
      let π : Finpartition (Finset.univ : Finset V) :=
        @Finpartition.ofSetoid V _ ‹_› (SimpleGraph.fromEdgeSet F).reachableSetoid _
      have hex : ∀ S : π.parts, ∃ ρ : starForestBlockAO G linV π S,
          aoToStableTree (comapEdgeLinearOrder ord
            (Function.Embedding.subtype (· ∈ (S.1 : Set V)))) ρ.1
            ⟨@Finset.min' V linV S.1 (π.nonempty_of_mem_parts S.2),
              @Finset.min'_mem V linV S.1 (π.nonempty_of_mem_parts S.2)⟩ =
            {e : Sym2 (S.1 : Set V) | Sym2.map Subtype.val e ∈ F} := by
        intro S
        obtain ⟨x, hxS⟩ := π.nonempty_of_mem_parts S.2
        have hpart_x : π.part x = S.1 := π.part_eq_of_mem S.2 hxS
        let C := (SimpleGraph.fromEdgeSet F).connectedComponentMk x
        have hsupp : C.supp = (S.1 : Set V) := by
          ext z; rw [← hpart_x]
          change (SimpleGraph.fromEdgeSet F).connectedComponentMk z =
            (SimpleGraph.fromEdgeSet F).connectedComponentMk x ↔ z ∈ π.part x
          rw [ConnectedComponent.eq, Finpartition.mem_part_ofSetoid_iff_rel]
          exact reachable_comm
        obtain ⟨s₀, ρ₀, hs₀_le, hρ₀, hao₀⟩ := hF.2.2 C
        let φ := setEqIso G hsupp
        let mS : (S.1 : Set V) := ⟨@Finset.min' V linV S.1 (π.nonempty_of_mem_parts S.2),
          @Finset.min'_mem V linV S.1 (π.nonempty_of_mem_parts S.2)⟩
        have hmS_C : mS.1 ∈ C.supp := hsupp.symm ▸ mS.2
        have hs₀_S : s₀.1 ∈ S.1 := Finset.mem_coe.mp (hsupp ▸ s₀.2)
        have hφs₀ : φ s₀ = mS := Subtype.ext <| @le_antisymm V linV.toPartialOrder _ _
          (hs₀_le mS.1 hmS_C) (@Finset.min'_le V linV S.1 s₀.1 hs₀_S)
        have hρ_src : (mapAO φ ρ₀).HasUniqueSource mS := hφs₀ ▸ mapAO_hasUniqueSource φ hρ₀
        refine ⟨⟨mapAO φ ρ₀, hρ_src⟩, ?_⟩
        change aoToStableTree _ (mapAO φ ρ₀) mS = _
        rw [← hφs₀, aoToStableTree_mapAO φ
          (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ C.supp)))
          (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (S.1 : Set V))))
          (fun e₁ e₂ ↦ by
            rw [comapEdgeLinearOrder_le_iff, comapEdgeLinearOrder_le_iff]
            induction e₁ using Sym2.ind with | _ a b =>
            induction e₂ using Sym2.ind with | _ c d => rfl) ρ₀ s₀, hao₀]
        ext e; constructor
        · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
        · intro he; induction e using Sym2.ind with | _ a b =>
          exact ⟨s(φ.symm a, φ.symm b), he, by simp [φ, setEqIso]⟩
      choose fam hfam using hex
      refine ⟨⟨π, fam⟩, Subtype.ext (Set.Subset.antisymm ?_ ?_)⟩
      · rintro _ ⟨_, ⟨S, rfl⟩, e, he, rfl⟩
        rw [hfam S] at he; exact he
      · intro e he; induction e using Sym2.ind with | _ a b =>
        have hadj : (SimpleGraph.fromEdgeSet F).Adj a b :=
          ⟨he, (G.mem_edgeSet.mp (hF.subset_edgeSet he)).ne⟩
        let S : π.parts := ⟨π.part a, π.part_mem.mpr (Finset.mem_univ a)⟩
        have ha : a ∈ S.1 := π.mem_part (Finset.mem_univ a)
        have hb : b ∈ S.1 := Finpartition.mem_part_ofSetoid_iff_rel.mpr hadj.reachable
        exact Set.mem_iUnion.mpr ⟨S, s(⟨a, ha⟩, ⟨b, hb⟩), by rw [hfam S]; exact he, rfl⟩⟩

@[simp]
lemma coe_starForestSigmaEquiv [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (p : Σ π : Finpartition (Finset.univ : Finset V), ∀ S : π.parts, starForestBlockAO G linV π S) :
    (starForestSigmaEquiv G linV ord p).1 = starForestOfFam G linV ord p.1 p.2 := by
  rfl

/-- On any finite vertex type `V`, the $\star$-forest generating polynomial equals the
Greene–Zaslavsky polynomial `G.acyclicExpansionPoly linV`. -/
theorem starForestPolynomial_eq_acyclicExpansionPoly [Finite V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) :
    starForestPolynomial G linV ord = G.acyclicExpansionPoly linV := by
  cases nonempty_fintype V; classical
  let _ : Fintype {F : Set (Sym2 V) // IsStarForest G linV ord F} := Fintype.ofFinite _
  let _ (π : Finpartition (Finset.univ : Finset V)) (S : π.parts) :
      Fintype (starForestBlockAO G linV π S) := Fintype.ofFinite _
  rw [starForestPolynomial_def, finsum_eq_sum_of_fintype,
    ← (starForestSigmaEquiv G linV ord).sum_comp, Fintype.sum_sigma,
    acyclicExpansionPoly_eq_sum_finpartition]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hconst : ∀ fam : ∀ S : π.parts, starForestBlockAO G linV π S,
      Polynomial.X ^ ((starForestSigmaEquiv G linV ord ⟨π, fam⟩).1).ncard =
        (Polynomial.X : Polynomial ℤ) ^ (∑ S ∈ π.parts, (S.card - 1)) :=
    fun fam ↦ congrArg (Polynomial.X ^ ·) (ncard_starForestOfFam π fam)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.sum_attach π.parts fun S ↦ S.card - 1]
  congr 1
  rw [Nat.cast_prod, Finset.attach_eq_univ]
  refine Finset.prod_congr rfl fun S _ ↦ ?_
  rw [uniqueSourceAOCount_def, Nat.card_eq_fintype_card]

/-- On any finite vertex type `V`, `starForestPolynomial G linV ord = G.forestPolynomial`. -/
theorem starForestPolynomial_eq_forestPolynomial [Finite V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) :
    starForestPolynomial G linV ord = G.forestPolynomial :=
  (starForestPolynomial_eq_acyclicExpansionPoly G linV ord).trans
    (G.acyclicExpansionPoly_eq_forestPolynomial linV)

/-- On any finite vertex type `V`, `starForestPolynomial G linV ord = G.bcfPolynomial ord`. -/
theorem starForestPolynomial_eq_bcfPolynomial [Finite V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) :
    starForestPolynomial G linV ord = G.bcfPolynomial ord :=
  (starForestPolynomial_eq_forestPolynomial G linV ord).trans
    (G.bcfPolynomial_eq_forestPolynomial ord).symm

/-- Over any field `K` and `x ≠ 0`,
$\sum_{F \in \mathcal{F}^\star_G} x^{|F|} = F_G(x) = (-x)^n \chi_G(-1/x)$. -/
theorem aeval_starForestPolynomial_eq_neg_pow_mul_chromaticPolynomial {K : Type*} [Fintype V]
    [Field K] (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    {x : K} (hx : x ≠ 0) :
    Polynomial.aeval x (starForestPolynomial G linV ord) = Polynomial.aeval x G.forestPolynomial ∧
      Polynomial.aeval x G.forestPolynomial =
        (-x) ^ Fintype.card V * Polynomial.aeval (-1 / x) G.chromaticPolynomial := by
  refine ⟨congrArg (Polynomial.aeval x) (starForestPolynomial_eq_forestPolynomial G linV ord), ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact G.aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial hx

end StarForestsAndLemma24

end Papers.arxiv_2505_04366
