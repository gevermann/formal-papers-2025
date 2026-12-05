module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.PathTreeConjectures
public import PaperLib.Combinatorics.Digraph.Subgraph
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Pseudo-Semidegree API and Six-Copy Cyclic Double Cover

This module develops the paper-level API for the canonical `Digraph.HasPseudoSemidegreeAtLeast`
and `Digraph.minPseudoSemidegree` invariants from
`PaperLib.Combinatorics.Digraph.PathTreeConjectures` and constructs the six-copy cyclic
double cover `doubleCover G` reducing minimum pseudo-semidegree conditions to minimum semidegree:

1. **Minimum pseudo-semidegree API**: monotonicity `hasPseudoSemidegreeAtLeast_mono`,
   arc-reversal and isomorphism invariance (`hasPseudoSemidegreeAtLeast_reverse_iff`,
   `hasPseudoSemidegreeAtLeast_iso`, `minPseudoSemidegree_reverse`, `minPseudoSemidegree_iso`),
   real/natural threshold characterizations (`pos_le_minPseudoSemidegree_iff`,
   `nat_le_minPseudoSemidegree_of_real_lt`, `real_lt_minPseudoSemidegree_iff`), and positive-degree
   lower bounds (`minPseudoSemidegree_le_outDegree_of_pos`,
   `minPseudoSemidegree_le_inDegree_of_pos`).
2. **Six-copy cyclic double cover (`doubleCover`)**: gluing `6` alternating copies of `G` and
   `G.reverse` along pure sources and pure sinks so that `(doubleCover G).IsOriented` when
   `G.IsOriented` and `(doubleCover G).minSemidegree = Digraph.minPseudoSemidegree G`.

## Main declarations

- `Papers.arxiv_2506_11866.hasPseudoSemidegreeAtLeast_minPseudoSemidegree`
- `Papers.arxiv_2506_11866.real_lt_minPseudoSemidegree_iff`
- `Papers.arxiv_2506_11866.minPseudoSemidegree_reverse`
- `Papers.arxiv_2506_11866.minPseudoSemidegree_iso`
- `Papers.arxiv_2506_11866.doubleCover`
- `Papers.arxiv_2506_11866.isOriented_doubleCover`
- `Papers.arxiv_2506_11866.minSemidegree_doubleCover`

## Source correspondence

- `new_main.tex`:
  - Section 1 (lines 60–62): degree bounds and invariance for `Digraph.minPseudoSemidegree`.
  - Section 1 (lines 76–77): `doubleCover`, `isOriented_doubleCover`, `minSemidegree_doubleCover`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

/-! ### Section 1: Minimum Pseudo-Semidegree API -/

section MinPseudoSemidegree

/-- Every finite digraph has pseudo-semidegree at least `0`. -/
theorem hasPseudoSemidegreeAtLeast_zero {V : Type*} [Fintype V] (G : Digraph V) :
    HasPseudoSemidegreeAtLeast G 0 := fun _ ↦ ⟨.inr (Nat.zero_le _), .inr (Nat.zero_le _)⟩

/-- The empty digraph `⊥` has pseudo-semidegree at least every `d`. -/
theorem hasPseudoSemidegreeAtLeast_bot {V : Type*} [Fintype V] (d : ℕ) :
    HasPseudoSemidegreeAtLeast (⊥ : Digraph V) d := fun _ ↦ ⟨.inl (by simp), .inl (by simp)⟩

/-- Monotonicity of `Digraph.HasPseudoSemidegreeAtLeast` downwards in the threshold `d`. -/
theorem hasPseudoSemidegreeAtLeast_mono {V : Type*} [Fintype V] {G : Digraph V} {d₁ d₂ : ℕ}
    (h : HasPseudoSemidegreeAtLeast G d₂) (hle : d₁ ≤ d₂) :
    HasPseudoSemidegreeAtLeast G d₁ := fun v ↦
  ⟨(h v).1.imp_right (hle.trans ·), (h v).2.imp_right (hle.trans ·)⟩

/-- Arc reversal preserves and reflects `Digraph.HasPseudoSemidegreeAtLeast`. -/
theorem hasPseudoSemidegreeAtLeast_reverse_iff {V : Type*} [Fintype V] {G : Digraph V}
    {d : ℕ} : HasPseudoSemidegreeAtLeast G.reverse d ↔ HasPseudoSemidegreeAtLeast G d := by
  simp only [hasPseudoSemidegreeAtLeast_iff, Digraph.outDegree_reverse, Digraph.inDegree_reverse]
  exact ⟨fun h v ↦ ⟨(h v).2, (h v).1⟩, fun h v ↦ ⟨(h v).2, (h v).1⟩⟩

/-- Digraph isomorphisms preserve `Digraph.HasPseudoSemidegreeAtLeast`. -/
theorem hasPseudoSemidegreeAtLeast_iso {U V : Type*} [Fintype U] [Fintype V]
    {G₁ : Digraph U} {G₂ : Digraph V} (φ : G₁.Iso G₂) {d : ℕ} :
    HasPseudoSemidegreeAtLeast G₁ d ↔ HasPseudoSemidegreeAtLeast G₂ d := by
  refine ⟨fun h w ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective w
    simpa [φ.outDegree_eq u, φ.inDegree_eq u] using h u
  · simpa [φ.outDegree_eq u, φ.inDegree_eq u] using h (φ u)

/-- Every finite digraph `G` satisfies `HasPseudoSemidegreeAtLeast G (minPseudoSemidegree G)`. -/
theorem hasPseudoSemidegreeAtLeast_minPseudoSemidegree {V : Type*} [Fintype V] (G : Digraph V) :
    HasPseudoSemidegreeAtLeast G (minPseudoSemidegree G) := by
  by_cases hG : G = ⊥
  · subst hG
    simp
  · exact (le_minPseudoSemidegree_iff hG).mp le_rfl

/-- Positive-threshold characterization of `d ≤ minPseudoSemidegree G` without assuming `G ≠ ⊥`. -/
theorem pos_le_minPseudoSemidegree_iff {V : Type*} [Fintype V] {G : Digraph V} {d : ℕ}
    (hd : 1 ≤ d) :
    d ≤ minPseudoSemidegree G ↔ G ≠ ⊥ ∧ HasPseudoSemidegreeAtLeast G d := by
  refine ⟨fun hle ↦ ?_, fun ⟨hG, hps⟩ ↦ (le_minPseudoSemidegree_iff hG).mpr hps⟩
  have hG : G ≠ ⊥ := by
    rintro rfl
    simp at hle
    omega
  exact ⟨hG, (le_minPseudoSemidegree_iff hG).mp hle⟩

/-- If a real number `x ≥ 0` satisfies `x < (minPseudoSemidegree G : ℝ)`, then `G ≠ ⊥` and
`⌊x⌋₊ + 1 ≤ minPseudoSemidegree G`. -/
theorem nat_le_minPseudoSemidegree_of_real_lt {V : Type*} [Fintype V] {G : Digraph V} {x : ℝ}
    (hx : 0 ≤ x) (hlt : x < (minPseudoSemidegree G : ℝ)) :
    G ≠ ⊥ ∧ ⌊x⌋₊ + 1 ≤ minPseudoSemidegree G := by
  have hpos : 0 < minPseudoSemidegree G := by
    exact_mod_cast hx.trans_lt hlt
  have hG : G ≠ ⊥ := by
    rintro rfl
    simp at hpos
  have hnat : ⌊x⌋₊ + 1 ≤ minPseudoSemidegree G := (Nat.floor_lt hx).mpr hlt
  exact ⟨hG, hnat⟩

/-- Characterization of `x < (minPseudoSemidegree G : ℝ)` for `x ≥ 0`. -/
theorem real_lt_minPseudoSemidegree_iff {V : Type*} [Fintype V] {G : Digraph V} {x : ℝ}
    (hx : 0 ≤ x) :
    x < (minPseudoSemidegree G : ℝ) ↔
      G ≠ ⊥ ∧ HasPseudoSemidegreeAtLeast G (⌊x⌋₊ + 1) := by
  constructor
  · intro hlt
    obtain ⟨hG, hnat⟩ := nat_le_minPseudoSemidegree_of_real_lt hx hlt
    exact ⟨hG, (le_minPseudoSemidegree_iff hG).mp hnat⟩
  · rintro ⟨hG, hps⟩
    have hnat : ⌊x⌋₊ + 1 ≤ minPseudoSemidegree G := (le_minPseudoSemidegree_iff hG).mpr hps
    exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hnat)

/-- Any vertex of positive out-degree has out-degree at least `minPseudoSemidegree G`. -/
theorem minPseudoSemidegree_le_outDegree_of_pos {V : Type*} [Fintype V] {G : Digraph V} {v : V}
    (hv : 0 < G.outDegree v) : minPseudoSemidegree G ≤ G.outDegree v :=
  ((hasPseudoSemidegreeAtLeast_minPseudoSemidegree G v).1).resolve_left (Nat.ne_of_gt hv)

/-- Any vertex of positive in-degree has in-degree at least `minPseudoSemidegree G`. -/
theorem minPseudoSemidegree_le_inDegree_of_pos {V : Type*} [Fintype V] {G : Digraph V} {v : V}
    (hv : 0 < G.inDegree v) : minPseudoSemidegree G ≤ G.inDegree v :=
  ((hasPseudoSemidegreeAtLeast_minPseudoSemidegree G v).2).resolve_left (Nat.ne_of_gt hv)

/-- The tail of an arc `G.Adj u v` has out-degree at least `minPseudoSemidegree G`. -/
theorem minPseudoSemidegree_le_outDegree_of_adj {V : Type*} [Fintype V] {G : Digraph V} {u v : V}
    (huv : G.Adj u v) : minPseudoSemidegree G ≤ G.outDegree u :=
  minPseudoSemidegree_le_outDegree_of_pos (Digraph.outDegree_pos_iff.mpr ⟨v, huv⟩)

/-- The head of an arc `G.Adj u v` has in-degree at least `minPseudoSemidegree G`. -/
theorem minPseudoSemidegree_le_inDegree_of_adj {V : Type*} [Fintype V] {G : Digraph V} {u v : V}
    (huv : G.Adj u v) : minPseudoSemidegree G ≤ G.inDegree v :=
  minPseudoSemidegree_le_inDegree_of_pos (Digraph.inDegree_pos_iff.mpr ⟨u, huv⟩)

/-- Arc reversal preserves `Digraph.minPseudoSemidegree`. -/
@[simp] theorem minPseudoSemidegree_reverse {V : Type*} [Fintype V] (G : Digraph V) :
    minPseudoSemidegree G.reverse = minPseudoSemidegree G := by
  by_cases hG : G = ⊥
  · subst hG
    simp
  · have hGrev : G.reverse ≠ ⊥ := fun h ↦ hG (by simpa using congrArg Digraph.reverse h)
    apply le_antisymm
    · rw [le_minPseudoSemidegree_iff hG, ← hasPseudoSemidegreeAtLeast_reverse_iff]
      exact hasPseudoSemidegreeAtLeast_minPseudoSemidegree G.reverse
    · rw [le_minPseudoSemidegree_iff hGrev, hasPseudoSemidegreeAtLeast_reverse_iff]
      exact hasPseudoSemidegreeAtLeast_minPseudoSemidegree G

/-- Digraph isomorphisms preserve `Digraph.minPseudoSemidegree`. -/
theorem minPseudoSemidegree_iso {U V : Type*} [Fintype U] [Fintype V]
    {G₁ : Digraph U} {G₂ : Digraph V} (φ : G₁.Iso G₂) :
    minPseudoSemidegree G₁ = minPseudoSemidegree G₂ := by
  by_cases h₁ : G₁ = ⊥
  · have h₂ : G₂ = ⊥ := by
      rw [← Digraph.arcCount_eq_zero_iff, φ.arcCount_eq, Digraph.arcCount_eq_zero_iff]
      exact h₁
    rw [h₁, h₂, minPseudoSemidegree_bot, minPseudoSemidegree_bot]
  · have h₂ : G₂ ≠ ⊥ := by
      intro h₂
      apply h₁
      rw [← Digraph.arcCount_eq_zero_iff, ← φ.arcCount_eq, h₂, Digraph.arcCount_bot]
    apply le_antisymm
    · rw [le_minPseudoSemidegree_iff h₂, ← hasPseudoSemidegreeAtLeast_iso φ]
      exact hasPseudoSemidegreeAtLeast_minPseudoSemidegree G₁
    · rw [le_minPseudoSemidegree_iff h₁, hasPseudoSemidegreeAtLeast_iso φ]
      exact hasPseudoSemidegreeAtLeast_minPseudoSemidegree G₂

end MinPseudoSemidegree

/-! ### Section 2: Six-Copy Cyclic Double Cover -/

section DoubleCover

private lemma totalDegree_pos_of_out {V : Type*} [Fintype V] {G : Digraph V} {u v : V}
    (h : G.Adj u v) : 0 < G.totalDegree u := by
  rw [Digraph.totalDegree_def]
  exact Nat.lt_of_lt_of_le (Digraph.outDegree_pos_iff.mpr ⟨v, h⟩) (Nat.le_add_right _ _)

private lemma totalDegree_pos_of_in {V : Type*} [Fintype V] {G : Digraph V} {u v : V}
    (h : G.Adj u v) : 0 < G.totalDegree v := by
  rw [Digraph.totalDegree_def]
  exact Nat.lt_of_lt_of_le (Digraph.inDegree_pos_iff.mpr ⟨u, h⟩) (Nat.le_add_left _ _)

/-- A vertex `v` is **non-isolated** in `G` if `0 < G.totalDegree v`. -/
abbrev NonIsolatedVert {V : Type*} [Fintype V] (G : Digraph V) :=
  {v : V // 0 < G.totalDegree v}

/-- Equivalence relation on `6` alternating copies `ZMod 6 × NonIsolatedVert G` identifying each
pure sink of a `G`-copy with its twin pure source in the next `G.reverse`-copy, and each pure sink
of a `G.reverse`-copy with its twin pure source in the next `G`-copy. -/
@[expose] def doubleCoverRel {V : Type*} [Fintype V] (G : Digraph V) :
    ZMod 6 × NonIsolatedVert G → ZMod 6 × NonIsolatedVert G → Prop :=
  fun p q ↦ p = q ∨
    (p.2 = q.2 ∧
      ((G.outDegree p.2.1 = 0 ∧
          ((p.1.val % 2 = 0 ∧ q.1 = p.1 + 1) ∨ (q.1.val % 2 = 0 ∧ p.1 = q.1 + 1))) ∨
       (G.inDegree p.2.1 = 0 ∧
          ((p.1.val % 2 = 1 ∧ q.1 = p.1 + 1) ∨ (q.1.val % 2 = 1 ∧ p.1 = q.1 + 1)))))

private theorem zmod6_add1_mod2 (i : ZMod 6) : (i + 1).val % 2 = 1 - i.val % 2 := by
  fin_cases i <;> decide

/-- `doubleCoverRel G` is an equivalence relation on `ZMod 6 × NonIsolatedVert G`. -/
theorem doubleCoverRel_equiv {V : Type*} [Fintype V] (G : Digraph V) :
    Equivalence (doubleCoverRel G) := by
  refine ⟨fun _ ↦ .inl rfl, fun h ↦ ?_, fun {p q r} h₁ h₂ ↦ ?_⟩
  · rcases h with rfl | ⟨h2, (⟨ho, h⟩ | ⟨hi, h⟩)⟩
    · exact .inl rfl
    · exact .inr ⟨h2.symm, .inl ⟨h2 ▸ ho, h.symm⟩⟩
    · exact .inr ⟨h2.symm, .inr ⟨h2 ▸ hi, h.symm⟩⟩
  · rcases h₁ with rfl | ⟨h12, h₁⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨h23, h₂⟩
      · exact .inr ⟨h12, h₁⟩
      · have h13 : p.2 = r.2 := h12.trans h23
        have htot := p.2.2
        rw [Digraph.totalDegree_def] at htot
        rcases h₁ with ⟨ho₁, h₁⟩ | ⟨hi₁, h₁⟩ <;> rcases h₂ with ⟨ho₂, h₂⟩ | ⟨hi₂, h₂⟩
        · rcases h₁ with ⟨he₁, hq1⟩ | ⟨he₁, hp1⟩ <;> rcases h₂ with ⟨he₂, hr2⟩ | ⟨he₂, hq2⟩
          · have := zmod6_add1_mod2 p.1; rw [← hq1] at this; omega
          · left; exact Prod.ext (add_right_cancel (hq1.symm.trans hq2)) h13
          · left; exact Prod.ext (by rw [hp1, ← hr2]) h13
          · have := zmod6_add1_mod2 r.1; rw [← hq2] at this; omega
        · rw [ho₁, h12, hi₂] at htot; omega
        · rw [hi₁, h12, ho₂] at htot; omega
        · rcases h₁ with ⟨he₁, hq1⟩ | ⟨he₁, hp1⟩ <;> rcases h₂ with ⟨he₂, hr2⟩ | ⟨he₂, hq2⟩
          · have := zmod6_add1_mod2 p.1; rw [← hq1] at this; omega
          · left; exact Prod.ext (add_right_cancel (hq1.symm.trans hq2)) h13
          · left; exact Prod.ext (by rw [hp1, ← hr2]) h13
          · have := zmod6_add1_mod2 r.1; rw [← hq2] at this; omega

/-- Setoid defining the vertex quotient of `doubleCover G`. -/
@[expose] def doubleCoverSetoid {V : Type*} [Fintype V] (G : Digraph V) :
    Setoid (ZMod 6 × NonIsolatedVert G) :=
  ⟨doubleCoverRel G, doubleCoverRel_equiv G⟩

/-- Vertex type of the six-copy cyclic double-cover construction `doubleCover G`. -/
abbrev DoubleCoverVertex {V : Type*} [Fintype V] (G : Digraph V) : Type _ :=
  Quotient (doubleCoverSetoid G)

/-- Fintype instance on `DoubleCoverVertex G`. -/
noncomputable instance instFintypeDoubleCoverVertex {V : Type*} [Fintype V]
    (G : Digraph V) : Fintype (DoubleCoverVertex G) := by
  classical
  exact Quotient.fintype (doubleCoverSetoid G)

/-- Six-copy cyclic gluing of `G` and `G.reverse` realizing minimum semidegree equal to
`Digraph.minPseudoSemidegree G`. -/
def doubleCover {V : Type*} [Fintype V] (G : Digraph V) : Digraph (DoubleCoverVertex G) where
  Adj x y := ∃ i : ZMod 6, ∃ u v : NonIsolatedVert G,
    x = Quotient.mk (doubleCoverSetoid G) (i, u) ∧
    y = Quotient.mk (doubleCoverSetoid G) (i, v) ∧
    (if i.val % 2 = 0 then G.Adj u.1 v.1 else G.Adj v.1 u.1)

/-- Adjacency characterization for `doubleCover G`. -/
@[simp] theorem doubleCover_adj {V : Type*} [Fintype V] (G : Digraph V)
    (x y : DoubleCoverVertex G) :
    (doubleCover G).Adj x y ↔ ∃ i : ZMod 6, ∃ u v : NonIsolatedVert G,
      x = Quotient.mk (doubleCoverSetoid G) (i, u) ∧
      y = Quotient.mk (doubleCoverSetoid G) (i, v) ∧
      (if i.val % 2 = 0 then G.Adj u.1 v.1 else G.Adj v.1 u.1) := .rfl

private theorem doubleCover_quot_eq_iff {V : Type*} [Fintype V] (G : Digraph V)
    (p q : ZMod 6 × NonIsolatedVert G) :
    Quotient.mk (doubleCoverSetoid G) p = Quotient.mk (doubleCoverSetoid G) q ↔
      doubleCoverRel G p q :=
  Quotient.eq (r := doubleCoverSetoid G)

private theorem copyLayer_injective {V : Type*} [Fintype V] (G : Digraph V) (i : ZMod 6) :
    Injective (fun u : NonIsolatedVert G ↦ Quotient.mk (doubleCoverSetoid G) (i, u)) := by
  intro u v h
  have hr := (doubleCover_quot_eq_iff G (i, u) (i, v)).mp h
  rcases hr with heq | ⟨huv, _⟩
  · exact congrArg Prod.snd heq
  · exact huv

private theorem doubleCover_unique_out_layer {V : Type*} [Fintype V] {G : Digraph V}
    {i j : ZMod 6} {u v w z : NonIsolatedVert G}
    (hx : Quotient.mk (doubleCoverSetoid G) (i, u) = Quotient.mk (doubleCoverSetoid G) (j, w))
    (hi : if i.val % 2 = 0 then G.Adj u.1 v.1 else G.Adj v.1 u.1)
    (hj : if j.val % 2 = 0 then G.Adj w.1 z.1 else G.Adj z.1 w.1) :
    i = j ∧ u = w := by
  have hr := (doubleCover_quot_eq_iff G (i, u) (j, w)).mp hx
  rcases hr with heq | ⟨h2, (⟨ho, hpair⟩ | ⟨hi0, hpair⟩)⟩
  · exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · exfalso
    dsimp only at h2 ho hpair
    rcases hpair with ⟨hi_even, _⟩ | ⟨hj_even, _⟩
    · simp only [hi_even, ↓reduceIte] at hi
      have hpos := Digraph.outDegree_pos_iff.mpr ⟨v.1, hi⟩
      omega
    · simp only [hj_even, ↓reduceIte] at hj
      have hpos := Digraph.outDegree_pos_iff.mpr ⟨z.1, hj⟩
      rw [h2] at ho
      omega
  · exfalso
    dsimp only at h2 hi0 hpair
    rcases hpair with ⟨hi_odd, _⟩ | ⟨hj_odd, _⟩
    · have hi_od : ¬ i.val % 2 = 0 := by omega
      simp only [hi_od, ↓reduceIte] at hi
      have hpos := Digraph.inDegree_pos_iff.mpr ⟨v.1, hi⟩
      omega
    · have hj_od : ¬ j.val % 2 = 0 := by omega
      simp only [hj_od, ↓reduceIte] at hj
      have hpos := Digraph.inDegree_pos_iff.mpr ⟨z.1, hj⟩
      rw [h2] at hi0
      omega

private theorem doubleCover_unique_in_layer {V : Type*} [Fintype V] {G : Digraph V}
    {i j : ZMod 6} {u v w z : NonIsolatedVert G}
    (hy : Quotient.mk (doubleCoverSetoid G) (i, v) = Quotient.mk (doubleCoverSetoid G) (j, z))
    (hi : if i.val % 2 = 0 then G.Adj u.1 v.1 else G.Adj v.1 u.1)
    (hj : if j.val % 2 = 0 then G.Adj w.1 z.1 else G.Adj z.1 w.1) :
    i = j ∧ v = z := by
  have hr := (doubleCover_quot_eq_iff G (i, v) (j, z)).mp hy
  rcases hr with heq | ⟨h2, (⟨ho, hpair⟩ | ⟨hi0, hpair⟩)⟩
  · exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · exfalso
    dsimp only at h2 ho hpair
    rcases hpair with ⟨hi_even, hq⟩ | ⟨hj_even, hp⟩
    · have hj1 : ¬ j.val % 2 = 0 := by rw [hq, zmod6_add1_mod2, hi_even]; decide
      simp only [hj1, ↓reduceIte] at hj
      have hpos := Digraph.outDegree_pos_iff.mpr ⟨w.1, hj⟩
      rw [h2] at ho
      omega
    · have hi1 : ¬ i.val % 2 = 0 := by rw [hp, zmod6_add1_mod2, hj_even]; decide
      simp only [hi1, ↓reduceIte] at hi
      have hpos := Digraph.outDegree_pos_iff.mpr ⟨u.1, hi⟩
      omega
  · exfalso
    dsimp only at h2 hi0 hpair
    rcases hpair with ⟨hi_odd, hq⟩ | ⟨hj_odd, hp⟩
    · have hj1 : j.val % 2 = 0 := by rw [hq, zmod6_add1_mod2, hi_odd]
      simp only [hj1, ↓reduceIte] at hj
      have hpos := Digraph.inDegree_pos_iff.mpr ⟨w.1, hj⟩
      rw [h2] at hi0
      omega
    · have hi1 : i.val % 2 = 0 := by rw [hp, zmod6_add1_mod2, hj_odd]
      simp only [hi1, ↓reduceIte] at hi
      have hpos := Digraph.inDegree_pos_iff.mpr ⟨u.1, hi⟩
      omega

/-- `doubleCover G` is oriented whenever `G` is oriented. -/
theorem isOriented_doubleCover {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsOriented) :
    (doubleCover G).IsOriented := by
  rintro x y hij' hji'
  rw [doubleCover_adj] at hij' hji'
  rcases hij' with ⟨i, u, v, rfl, rfl, hij⟩
  rcases hji' with ⟨j, w, z, hx, hy, hji⟩
  have hr_x := (doubleCover_quot_eq_iff G (i, v) (j, w)).mp hx
  have hr_y := (doubleCover_quot_eq_iff G (i, u) (j, z)).mp hy
  have hlayer_eq : i = j → False := by
    rintro rfl
    have hvw := copyLayer_injective G i hx
    have huz := copyLayer_injective G i hy
    subst hvw; subst huz
    split_ifs at hij hji with hmod
    · exact hG hij hji
    · exact hG hji hij
  have hne : i ≠ j := fun h ↦ hlayer_eq h
  have hij_step : j = i + 1 := by
    rcases hr_x with heq | ⟨h2, (⟨ho, hpair⟩ | ⟨hi0, hpair⟩)⟩
    · exact (hne (congrArg Prod.fst heq)).elim
    · dsimp only at h2 ho hpair
      rcases hpair with ⟨hi_even, hqj⟩ | ⟨hj_even, hpi⟩
      · exact hqj
      · exfalso
        have hi1 : ¬ i.val % 2 = 0 := by rw [hpi, zmod6_add1_mod2, hj_even]; decide
        simp only [hi1, ↓reduceIte] at hij
        have hpos := Digraph.outDegree_pos_iff.mpr ⟨u.1, hij⟩
        omega
    · dsimp only at h2 hi0 hpair
      rcases hpair with ⟨hi_odd, hqj⟩ | ⟨hj_odd, hpi⟩
      · exact hqj
      · exfalso
        have hi1 : i.val % 2 = 0 := by rw [hpi, zmod6_add1_mod2, hj_odd]
        simp only [hi1, ↓reduceIte] at hij
        have hpos := Digraph.inDegree_pos_iff.mpr ⟨u.1, hij⟩
        omega
  have hji_step : i = j + 1 := by
    rcases hr_y with heq | ⟨h2, (⟨ho, hpair⟩ | ⟨hi0, hpair⟩)⟩
    · exact (hne (congrArg Prod.fst heq)).elim
    · dsimp only at h2 ho hpair
      rcases hpair with ⟨hi_even, hqj⟩ | ⟨hj_even, hpi⟩
      · exfalso
        have hj1 : ¬ j.val % 2 = 0 := by rw [hqj, zmod6_add1_mod2, hi_even]; decide
        simp only [hj1, ↓reduceIte] at hji
        have hpos := Digraph.outDegree_pos_iff.mpr ⟨w.1, hji⟩
        rw [h2] at ho
        omega
      · exact hpi
    · dsimp only at h2 hi0 hpair
      rcases hpair with ⟨hi_odd, hqj⟩ | ⟨hj_odd, hpi⟩
      · exfalso
        have hj1 : j.val % 2 = 0 := by rw [hqj, zmod6_add1_mod2, hi_odd]
        simp only [hj1, ↓reduceIte] at hji
        have hpos := Digraph.inDegree_pos_iff.mpr ⟨w.1, hji⟩
        rw [h2] at hi0
        omega
      · exact hpi
  have h2 : (2 : ZMod 6) = 0 := by
    have hadd : i = i + 2 := by
      calc i = j + 1 := hji_step
        _ = (i + 1) + 1 := by rw [hij_step]
        _ = i + 2 := by ring
    have h0 : i + 2 - i = 0 := by rw [← hadd, sub_self]
    simpa [add_sub_cancel_left] using h0
  revert h2; decide

private lemma doubleCover_outDegree_of_pos {V : Type*} [Fintype V] (G : Digraph V)
    (i : ZMod 6) (u : NonIsolatedVert G)
    (hpos : 0 < if i.val % 2 = 0 then G.outDegree u.1 else G.inDegree u.1) :
    (doubleCover G).outDegree (Quotient.mk (doubleCoverSetoid G) (i, u)) =
      if i.val % 2 = 0 then G.outDegree u.1 else G.inDegree u.1 := by
  classical
  have hedge : ∃ v : NonIsolatedVert G,
      if i.val % 2 = 0 then G.Adj u.1 v.1 else G.Adj v.1 u.1 := by
    by_cases hmod : i.val % 2 = 0
    · simp only [hmod, ↓reduceIte] at hpos ⊢
      obtain ⟨v, hv⟩ := Digraph.outDegree_pos_iff.mp hpos
      exact ⟨⟨v, totalDegree_pos_of_in hv⟩, hv⟩
    · simp only [hmod, ↓reduceIte] at hpos ⊢
      obtain ⟨v, hv⟩ := Digraph.inDegree_pos_iff.mp hpos
      exact ⟨⟨v, totalDegree_pos_of_out hv⟩, hv⟩
  obtain ⟨v₀, hv₀⟩ := hedge
  rw [Digraph.outDegree_def]
  let layerMap : NonIsolatedVert G → DoubleCoverVertex G :=
    fun v ↦ Quotient.mk (doubleCoverSetoid G) (i, v)
  have hinj : Injective layerMap := copyLayer_injective G i
  let S : Set (NonIsolatedVert G) :=
    {v : NonIsolatedVert G | if i.val % 2 = 0 then G.Adj u.1 v.1 else G.Adj v.1 u.1}
  have him : (doubleCover G).outNeighborSet (Quotient.mk (doubleCoverSetoid G) (i, u)) =
      layerMap '' S := by
    ext y
    simp only [Digraph.mem_outNeighborSet_iff, doubleCover_adj, Set.mem_image,
      Set.mem_ofPred_eq, S, layerMap]
    constructor
    · rintro ⟨j, w, z, hx, rfl, hj⟩
      obtain ⟨rfl, rfl⟩ := doubleCover_unique_out_layer hx hv₀ hj
      exact ⟨z, hj, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨i, u, v, rfl, rfl, hv⟩
  rw [him, Set.ncard_image_of_injective _ hinj]
  have hinj_val : Injective (fun v : NonIsolatedVert G ↦ v.1) := Subtype.val_injective
  rw [← Set.ncard_image_of_injective S hinj_val]
  split_ifs with hmod
  · rw [Digraph.outDegree_def]
    congr 1; ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Digraph.mem_outNeighborSet_iff, S, hmod,
      ↓reduceIte]
    refine ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw ↦ ⟨⟨w, totalDegree_pos_of_in hw⟩, hw, rfl⟩⟩
  · rw [Digraph.inDegree_def]
    congr 1; ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Digraph.mem_inNeighborSet_iff, S, hmod,
      ↓reduceIte]
    refine ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw ↦ ⟨⟨w, totalDegree_pos_of_out hw⟩, hw, rfl⟩⟩

private lemma doubleCover_outDegree_eq {V : Type*} [Fintype V] (G : Digraph V)
    (i : ZMod 6) (u : NonIsolatedVert G) :
    0 < (doubleCover G).outDegree (Quotient.mk (doubleCoverSetoid G) (i, u)) ∧
      ((doubleCover G).outDegree (Quotient.mk (doubleCoverSetoid G) (i, u)) = G.outDegree u.1 ∨
       (doubleCover G).outDegree (Quotient.mk (doubleCoverSetoid G) (i, u)) = G.inDegree u.1) := by
  by_cases hmod : i.val % 2 = 0
  · by_cases hout : 0 < G.outDegree u.1
    · have h := doubleCover_outDegree_of_pos G i u (by simpa [hmod] using hout)
      simp only [hmod, ↓reduceIte] at h
      exact ⟨h ▸ hout, .inl h⟩
    · have hout0 : G.outDegree u.1 = 0 := Nat.eq_zero_of_not_pos hout
      have hin : 0 < G.inDegree u.1 := by
        have htot := u.2; rw [Digraph.totalDegree_def] at htot; omega
      have hrel : doubleCoverRel G (i, u) (i + 1, u) := .inr ⟨rfl, .inl ⟨hout0, .inl ⟨hmod, rfl⟩⟩⟩
      have heq_q : Quotient.mk (doubleCoverSetoid G) (i, u) =
          Quotient.mk (doubleCoverSetoid G) (i + 1, u) := Quotient.sound hrel
      have hodd : (i + 1).val % 2 ≠ 0 := by rw [zmod6_add1_mod2, hmod]; decide
      have h := doubleCover_outDegree_of_pos G (i + 1) u (by simpa [hodd] using hin)
      simp only [hodd, ↓reduceIte] at h
      rw [heq_q]
      exact ⟨h ▸ hin, .inr h⟩
  · by_cases hin : 0 < G.inDegree u.1
    · have h := doubleCover_outDegree_of_pos G i u (by simpa [hmod] using hin)
      simp only [hmod, ↓reduceIte] at h
      exact ⟨h ▸ hin, .inr h⟩
    · have hin0 : G.inDegree u.1 = 0 := Nat.eq_zero_of_not_pos hin
      have hout : 0 < G.outDegree u.1 := by
        have htot := u.2; rw [Digraph.totalDegree_def] at htot; omega
      have hodd : i.val % 2 = 1 := by omega
      have hrel : doubleCoverRel G (i, u) (i + 1, u) := .inr ⟨rfl, .inr ⟨hin0, .inl ⟨hodd, rfl⟩⟩⟩
      have heq_q : Quotient.mk (doubleCoverSetoid G) (i, u) =
          Quotient.mk (doubleCoverSetoid G) (i + 1, u) := Quotient.sound hrel
      have hev : (i + 1).val % 2 = 0 := by rw [zmod6_add1_mod2, hodd]
      have h := doubleCover_outDegree_of_pos G (i + 1) u (by simpa [hev] using hout)
      simp only [hev, ↓reduceIte] at h
      rw [heq_q]
      exact ⟨h ▸ hout, .inl h⟩

private lemma doubleCover_inDegree_of_pos {V : Type*} [Fintype V] (G : Digraph V)
    (i : ZMod 6) (u : NonIsolatedVert G)
    (hpos : 0 < if i.val % 2 = 0 then G.inDegree u.1 else G.outDegree u.1) :
    (doubleCover G).inDegree (Quotient.mk (doubleCoverSetoid G) (i, u)) =
      if i.val % 2 = 0 then G.inDegree u.1 else G.outDegree u.1 := by
  classical
  have hedge : ∃ v : NonIsolatedVert G,
      if i.val % 2 = 0 then G.Adj v.1 u.1 else G.Adj u.1 v.1 := by
    by_cases hmod : i.val % 2 = 0
    · simp only [hmod, ↓reduceIte] at hpos ⊢
      obtain ⟨v, hv⟩ := Digraph.inDegree_pos_iff.mp hpos
      exact ⟨⟨v, totalDegree_pos_of_out hv⟩, hv⟩
    · simp only [hmod, ↓reduceIte] at hpos ⊢
      obtain ⟨v, hv⟩ := Digraph.outDegree_pos_iff.mp hpos
      exact ⟨⟨v, totalDegree_pos_of_in hv⟩, hv⟩
  obtain ⟨v₀, hv₀⟩ := hedge
  rw [Digraph.inDegree_def]
  let layerMap : NonIsolatedVert G → DoubleCoverVertex G :=
    fun v ↦ Quotient.mk (doubleCoverSetoid G) (i, v)
  have hinj : Injective layerMap := copyLayer_injective G i
  let S : Set (NonIsolatedVert G) :=
    {v : NonIsolatedVert G | if i.val % 2 = 0 then G.Adj v.1 u.1 else G.Adj u.1 v.1}
  have him : (doubleCover G).inNeighborSet (Quotient.mk (doubleCoverSetoid G) (i, u)) =
      layerMap '' S := by
    ext x
    simp only [Digraph.mem_inNeighborSet_iff, doubleCover_adj, Set.mem_image,
      Set.mem_ofPred_eq, S, layerMap]
    constructor
    · rintro ⟨j, w, z, rfl, hy, hj⟩
      obtain ⟨rfl, rfl⟩ := doubleCover_unique_in_layer hy hv₀ hj
      exact ⟨w, hj, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨i, v, u, rfl, rfl, hv⟩
  rw [him, Set.ncard_image_of_injective _ hinj]
  have hinj_val : Injective (fun v : NonIsolatedVert G ↦ v.1) := Subtype.val_injective
  rw [← Set.ncard_image_of_injective S hinj_val]
  split_ifs with hmod
  · rw [Digraph.inDegree_def]
    congr 1; ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Digraph.mem_inNeighborSet_iff, S, hmod,
      ↓reduceIte]
    refine ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw ↦ ⟨⟨w, totalDegree_pos_of_out hw⟩, hw, rfl⟩⟩
  · rw [Digraph.outDegree_def]
    congr 1; ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Digraph.mem_outNeighborSet_iff, S, hmod,
      ↓reduceIte]
    refine ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw ↦ ⟨⟨w, totalDegree_pos_of_in hw⟩, hw, rfl⟩⟩

private lemma doubleCover_inDegree_eq {V : Type*} [Fintype V] (G : Digraph V)
    (i : ZMod 6) (u : NonIsolatedVert G) :
    0 < (doubleCover G).inDegree (Quotient.mk (doubleCoverSetoid G) (i, u)) ∧
      ((doubleCover G).inDegree (Quotient.mk (doubleCoverSetoid G) (i, u)) = G.outDegree u.1 ∨
       (doubleCover G).inDegree (Quotient.mk (doubleCoverSetoid G) (i, u)) = G.inDegree u.1) := by
  by_cases hmod : i.val % 2 = 0
  · by_cases hin : 0 < G.inDegree u.1
    · have h := doubleCover_inDegree_of_pos G i u (by simpa [hmod] using hin)
      simp only [hmod, ↓reduceIte] at h
      exact ⟨h ▸ hin, .inr h⟩
    · have hin0 : G.inDegree u.1 = 0 := Nat.eq_zero_of_not_pos hin
      have hout : 0 < G.outDegree u.1 := by
        have htot := u.2; rw [Digraph.totalDegree_def] at htot; omega
      let i_prev : ZMod 6 := i - 1
      have hodd : i_prev.val % 2 = 1 := by
        have := zmod6_add1_mod2 i_prev
        have heq : i_prev + 1 = i := by simp [i_prev]
        rw [heq, hmod] at this
        have := i_prev.val.mod_lt (by decide : 0 < 2)
        omega
      have hi_eq : i = i_prev + 1 := by simp [i_prev]
      have hrel : doubleCoverRel G (i_prev, u) (i, u) :=
        .inr ⟨rfl, .inr ⟨hin0, .inl ⟨hodd, hi_eq⟩⟩⟩
      have heq_q : Quotient.mk (doubleCoverSetoid G) (i, u) =
          Quotient.mk (doubleCoverSetoid G) (i_prev, u) := (Quotient.sound hrel).symm
      have h := doubleCover_inDegree_of_pos G i_prev u (by simpa [hodd] using hout)
      simp only [hodd] at h
      rw [heq_q]
      exact ⟨h ▸ hout, .inl h⟩
  · by_cases hout : 0 < G.outDegree u.1
    · have h := doubleCover_inDegree_of_pos G i u (by simpa [hmod] using hout)
      simp only [hmod, ↓reduceIte] at h
      exact ⟨h ▸ hout, .inl h⟩
    · have hout0 : G.outDegree u.1 = 0 := Nat.eq_zero_of_not_pos hout
      have hin : 0 < G.inDegree u.1 := by
        have htot := u.2; rw [Digraph.totalDegree_def] at htot; omega
      let i_prev : ZMod 6 := i - 1
      have hev : i_prev.val % 2 = 0 := by
        have := zmod6_add1_mod2 i_prev
        have heq : i_prev + 1 = i := by simp [i_prev]
        rw [heq] at this
        have h1 : i.val % 2 = 1 := by omega
        rw [h1] at this
        have := i_prev.val.mod_lt (by decide : 0 < 2)
        omega
      have hi_eq : i = i_prev + 1 := by simp [i_prev]
      have hrel : doubleCoverRel G (i_prev, u) (i, u) :=
        .inr ⟨rfl, .inl ⟨hout0, .inl ⟨hev, hi_eq⟩⟩⟩
      have heq_q : Quotient.mk (doubleCoverSetoid G) (i, u) =
          Quotient.mk (doubleCoverSetoid G) (i_prev, u) := (Quotient.sound hrel).symm
      have h := doubleCover_inDegree_of_pos G i_prev u (by simpa [hev] using hin)
      simp only [hev, ↓reduceIte] at h
      rw [heq_q]
      exact ⟨h ▸ hin, .inr h⟩

/-- The minimum semidegree of `doubleCover G` equals `Digraph.minPseudoSemidegree G`. -/
theorem minSemidegree_doubleCover {V : Type*} [Fintype V] (G : Digraph V) :
    (doubleCover G).minSemidegree = minPseudoSemidegree G := by
  by_cases hG : G = ⊥
  · subst hG
    have hE : IsEmpty (DoubleCoverVertex (⊥ : Digraph V)) := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨⟨i, u⟩, rfl⟩ := Quotient.exists_rep (s := doubleCoverSetoid (⊥ : Digraph V)) x
      have h := u.2
      simp at h
    rw [minPseudoSemidegree_bot, Digraph.minSemidegree_def, Digraph.minOutDegree_def,
      Set.range_eq_empty_iff.mpr hE, Nat.sInf_empty]
    simp
  · have hpos : 0 < G.arcCount := Nat.pos_of_ne_zero (mt Digraph.arcCount_eq_zero_iff.mp hG)
    obtain ⟨u₀, v₀, huv₀⟩ := Digraph.arcCount_pos_iff.mp hpos
    have hu₀ : 0 < G.totalDegree u₀ := totalDegree_pos_of_out huv₀
    have : Nonempty (DoubleCoverVertex G) := ⟨Quotient.mk (doubleCoverSetoid G) (0, ⟨u₀, hu₀⟩)⟩
    apply le_antisymm
    · rw [le_minPseudoSemidegree_iff hG]
      intro u
      by_cases hu : 0 < G.totalDegree u
      · let x := Quotient.mk (doubleCoverSetoid G) (0, ⟨u, hu⟩)
        refine ⟨?_, ?_⟩
        · by_cases hout : G.outDegree u = 0
          · exact .inl hout
          · have h0 : (doubleCover G).outDegree x = G.outDegree u := by
              have h := doubleCover_outDegree_of_pos G 0 ⟨u, hu⟩
                (by simpa using Nat.pos_of_ne_zero hout)
              simpa using h
            exact .inr (h0 ▸ (doubleCover G).minSemidegree_le_outDegree x)
        · by_cases hin : G.inDegree u = 0
          · exact .inl hin
          · have h0 : (doubleCover G).inDegree x = G.inDegree u := by
              have h := doubleCover_inDegree_of_pos G 0 ⟨u, hu⟩
                (by simpa using Nat.pos_of_ne_zero hin)
              simpa using h
            exact .inr (h0 ▸ (doubleCover G).minSemidegree_le_inDegree x)
      · have h0 : G.totalDegree u = 0 := Nat.eq_zero_of_not_pos hu
        rw [Digraph.totalDegree_def, Nat.add_eq_zero_iff] at h0
        exact ⟨.inl h0.1, .inl h0.2⟩
    · rw [Digraph.le_minSemidegree_iff]
      intro x
      obtain ⟨⟨i, u⟩, rfl⟩ := Quotient.exists_rep (s := doubleCoverSetoid G) x
      obtain ⟨hout_pos, hout_or⟩ := doubleCover_outDegree_eq G i u
      obtain ⟨hin_pos, hin_or⟩ := doubleCover_inDegree_eq G i u
      refine ⟨?_, ?_⟩
      · rcases hout_or with h | h <;> rw [h]
        · exact minPseudoSemidegree_le_outDegree_of_pos (h ▸ hout_pos)
        · exact minPseudoSemidegree_le_inDegree_of_pos (h ▸ hout_pos)
      · rcases hin_or with h | h <;> rw [h]
        · exact minPseudoSemidegree_le_outDegree_of_pos (h ▸ hin_pos)
        · exact minPseudoSemidegree_le_inDegree_of_pos (h ▸ hin_pos)

end DoubleCover

end Papers.arxiv_2506_11866
