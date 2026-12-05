/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tài Huy Hà, Takayuki Hibi, "Vertex
   connectivity of chordal graphs", arXiv:2502.07320, https://arxiv.org/abs/2502.07320, DOI:
   https://doi.org/10.1016/j.disc.2025.114777. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Papers.arxiv_2502_07320.Defs
public import Papers.arxiv_2502_07320.MinVertexCover
public import Papers.arxiv_2502_07320.Syzygy
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Fragment
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_07320.Examples
import Papers.arxiv_2502_07320.TeraiHibi

/-!
# Vertex Connectivity and Algebraic Connectivity of Chordal* Graphs

This module establishes the main connectivity theorem (Theorem 1.1), comparison bounds, Fiedler's
inequality (`[F73, 4.1]`), and the algebraic connectivity corollary (Corollary 1.3) of Hà–Hibi,
"Vertex connectivity of chordal graphs" (`arXiv:2502.07320`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-chordal comparison families**: `extEvenGraph_vertexConnectivity_gt_bound` (`G_{2m}`) and
   `extOddGraph_vertexConnectivity_gt_bound` (`H_{2m+1}`) for `m ≥ 2`, showing vertex connectivity
   strictly exceeds `(n - 1) - ⌈2√n - 2⌉` without chordality.
2. **Main theorem (Theorem 1.1, `\ref{main}`, `\ref{kappatau}`, `\ref{kappa}`)**:
   `chordalStar_vertexConnectivity_add_tauMax_compl_le`, `chordalStar_vertexConnectivity_le`,
   `chordalStar_vertexConnectivity_int_bounds`, `gammaGraph_polyPd_eq`,
   `exists_chordalStar_vertexConnectivity_eq`, and `exists_chordalStar_vertexConnectivity_int_eq`,
   proving `κ(G) + τ_max(Gᶜ) ≤ n - 1`, `0 ≤ κ(G) ≤ (n - 1) - ⌈2√n - 2⌉`,
   `projdim(S / I(Γ_j)) = j` (`[MAXMIN, Thm 5.5]`), and full spectrum realization on `n ≥ 2`
   vertices via `(gammaGraph n (n - 1 - κ))ᶜ`.
3. **Fiedler's inequality and Corollary 1.3 (`\ref{cor.alg}`)**:
   `algebraicConnectivity_le_vertexConnectivity_of_ne_top` (`a(G) ≤ κ(G)` for `G ≠ ⊤`) and
   `chordalStar_algebraicConnectivity_bounds` (`0 ≤ a(G) ≤ (n - 1) - ⌈2√n - 2⌉`).

## Main declarations

* `Papers.arxiv_2502_07320.extEvenGraph_vertexConnectivity_gt_bound`
* `Papers.arxiv_2502_07320.extOddGraph_vertexConnectivity_gt_bound`
* `Papers.arxiv_2502_07320.chordalStar_vertexConnectivity_add_tauMax_compl_le`
* `Papers.arxiv_2502_07320.chordalStar_vertexConnectivity_le`
* `Papers.arxiv_2502_07320.gammaGraph_polyPd_eq`
* `Papers.arxiv_2502_07320.exists_chordalStar_vertexConnectivity_eq`
* `Papers.arxiv_2502_07320.algebraicConnectivity_le_vertexConnectivity_of_ne_top`
* `Papers.arxiv_2502_07320.chordalStar_algebraicConnectivity_bounds`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.07320`):
* Introduction (`main.tex:264-272`): comparison graphs `G_{2m}`, `H_{2m+1}` exceeding the bound.
* Section 1 (`main.tex:281-326`): Theorem 1.1
  and Corollary 1.3 via Fiedler's theorem (`[F73, 4.1]`).
-/

public section

namespace Papers.arxiv_2502_07320

open scoped BigOperators

universe u

/-! ### 1. Non-chordal comparison bounds (`extEvenGraph` and `extOddGraph`) -/

section ComparisonBounds

/-- For `2 ≤ m`, the non-chordal comparison graph `extEvenGraph m` on `2m` vertices has vertex
connectivity `2m - 2`, strictly exceeding `(2m - 1) - ⌈2√(2m) - 2⌉₊`. -/
theorem extEvenGraph_vertexConnectivity_gt_bound {m : ℕ} (hm : 2 ≤ m) :
    ((2 * m - 1 - ⌈2 * Real.sqrt ((2 * m : ℕ) : ℝ) - 2⌉₊ : ℕ) : ℕ∞) <
      (extEvenGraph m).vertexConnectivity := by
  rw [extEvenGraph_vertexConnectivity (by omega), ENat.natCast_lt_natCast]
  have hceil : 2 ≤ ⌈2 * Real.sqrt ((2 * m : ℕ) : ℝ) - 2⌉₊ := by
    by_contra hlt
    have h4 := nat_ceil_two_mul_sqrt_sub_two_le_iff.mp
      (show ⌈2 * Real.sqrt ((2 * m : ℕ) : ℝ) - 2⌉₊ ≤ 1 by omega)
    omega
  omega

/-- Integer-ceiling form of `extEvenGraph_vertexConnectivity_gt_bound` for `2 ≤ m`. -/
theorem extEvenGraph_vertexConnectivity_toNat_gt_bound {m : ℕ} (hm : 2 ≤ m) :
    (2 * (m : ℤ) - 1 - ⌈2 * Real.sqrt ((2 * m : ℕ) : ℝ) - 2⌉ : ℤ) <
      ((extEvenGraph m).vertexConnectivity.toNat : ℤ) := by
  have h := extEvenGraph_vertexConnectivity_gt_bound hm
  rw [extEvenGraph_vertexConnectivity (by omega), ENat.natCast_lt_natCast] at h
  rw [extEvenGraph_vertexConnectivity (by omega), ENat.toNat_natCast,
    int_ceil_two_mul_sqrt_sub_two_eq_nat_ceil (by omega)]
  have hle : ⌈2 * Real.sqrt ((2 * m : ℕ) : ℝ) - 2⌉₊ ≤ 2 * m - 1 :=
    nat_ceil_two_mul_sqrt_sub_two_le_pred (by omega)
  omega

/-- For `2 ≤ m`, the non-chordal comparison graph `extOddGraph m` on `2m + 1` vertices has vertex
connectivity `2m - 2`, strictly exceeding `(2m) - ⌈2√(2m + 1) - 2⌉₊`. -/
theorem extOddGraph_vertexConnectivity_gt_bound {m : ℕ} (hm : 2 ≤ m) :
    ((2 * m - ⌈2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 2⌉₊ : ℕ) : ℕ∞) <
      (extOddGraph m).vertexConnectivity := by
  rw [extOddGraph_vertexConnectivity (by omega), ENat.natCast_lt_natCast]
  have hceil : 3 ≤ ⌈2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 2⌉₊ := by
    by_contra hlt
    have h4 := nat_ceil_two_mul_sqrt_sub_two_le_iff.mp
      (show ⌈2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 2⌉₊ ≤ 2 by omega)
    omega
  omega

/-- Integer-ceiling form of `extOddGraph_vertexConnectivity_gt_bound` for `2 ≤ m`. -/
theorem extOddGraph_vertexConnectivity_toNat_gt_bound {m : ℕ} (hm : 2 ≤ m) :
    ((2 * m + 1 : ℤ) - 1 - ⌈2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 2⌉ : ℤ) <
      ((extOddGraph m).vertexConnectivity.toNat : ℤ) := by
  have h := extOddGraph_vertexConnectivity_gt_bound hm
  rw [extOddGraph_vertexConnectivity (by omega), ENat.natCast_lt_natCast] at h
  rw [extOddGraph_vertexConnectivity (by omega), ENat.toNat_natCast,
    int_ceil_two_mul_sqrt_sub_two_eq_nat_ceil (by omega)]
  have hle : ⌈2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 2⌉₊ ≤ 2 * m :=
    nat_ceil_two_mul_sqrt_sub_two_le_pred (by omega)
  omega

end ComparisonBounds

/-! ### 2. Main chordal* vertex-connectivity theorem (Theorem 1.1) -/

section MainTheorem

/-- **Theorem 1.1, syzygy–cover inequality (`\ref{kappatau}`)**: every nonempty finite
chordal$^*$ graph `G` satisfies `κ(G) + τ_max(Gᶜ) ≤ |V| - 1`. -/
theorem chordalStar_vertexConnectivity_add_tauMax_compl_le {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsChordalStar G) :
    G.vertexConnectivity + (tauMax Gᶜ : ℕ∞) ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  have hno : HasNoUniversalVertex G := (isChordalStar_iff.mp hG).2
  have hne : G ≠ ⊤ := ne_top_of_hasNoUniversalVertex hno
  have hn2 : 2 ≤ Fintype.card V := two_le_card_of_hasNoUniversalVertex hno
  have hκ_eq : G.vertexConnectivity = (G.vertexConnectivity.toNat : ℕ∞) :=
    (ENat.natCast_toNat G.vertexConnectivity_ne_top).symm
  have hκ_le : G.vertexConnectivity.toNat ≤ Fintype.card V - 2 := by
    have h1 := vertexConnectivity_le_card_sub_two_of_ne_top hne
    rw [hκ_eq] at h1
    exact ENat.natCast_le_natCast.mp h1
  have htau_pd := tauMax_le_polyPd (ULift.{u} ℚ) Gᶜ
  have hproj := card_sub_vertexConnectivity_eq_polyPd_add_one (ULift.{u} ℚ)
    (isChordalStar_iff.mp hG).1 hne
  have htau_add : ((tauMax Gᶜ + 1 : ℕ) : WithBot ℕ) ≤
      ((Fintype.card V - G.vertexConnectivity.toNat : ℕ) : WithBot ℕ) := by
    rw [hproj]
    exact add_le_add_left htau_pd 1
  have hnat : tauMax Gᶜ + 1 ≤ Fintype.card V - G.vertexConnectivity.toNat := by
    exact_mod_cast htau_add
  rw [hκ_eq, ← Nat.cast_add, ENat.natCast_le_natCast]
  omega

/-- **Theorem 1.1, upper bound (`\ref{kappa}`, `ℕ∞` form)**: every nonempty finite chordal$^*$
graph `G` satisfies `κ(G) ≤ |V| - 1 - ⌈2√|V| - 2⌉₊`. -/
theorem chordalStar_vertexConnectivity_le {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsChordalStar G) :
    G.vertexConnectivity ≤
      ((Fintype.card V - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ : ℕ) : ℕ∞) := by
  have hsum := chordalStar_vertexConnectivity_add_tauMax_compl_le hG
  have hκ_eq : G.vertexConnectivity = (G.vertexConnectivity.toNat : ℕ∞) :=
    (ENat.natCast_toNat G.vertexConnectivity_ne_top).symm
  rw [hκ_eq, ← Nat.cast_add, ENat.natCast_le_natCast] at hsum
  have hchln := ceil_two_mul_sqrt_sub_two_le_tauMax (fun v ↦
    SimpleGraph.exists_adj_iff_not_isIsolated.mpr
      (hasNoUniversalVertex_iff_compl_no_isolated.mp (isChordalStar_iff.mp hG).2 v))
  rw [hκ_eq, ENat.natCast_le_natCast]
  omega

/-- **Theorem 1.1, double inequality (`\ref{kappa}`, integer form)**: every nonempty finite
chordal$^*$ graph `G` satisfies `0 ≤ κ(G) ≤ (|V| - 1) - ⌈2√|V| - 2⌉`. -/
theorem chordalStar_vertexConnectivity_int_bounds {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsChordalStar G) :
    (0 : ℤ) ≤ (G.vertexConnectivity.toNat : ℤ) ∧
      (G.vertexConnectivity.toNat : ℤ) ≤
        (Fintype.card V : ℤ) - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉ := by
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnat := chordalStar_vertexConnectivity_le hG
  have hκ_eq : G.vertexConnectivity = (G.vertexConnectivity.toNat : ℕ∞) :=
    (ENat.natCast_toNat G.vertexConnectivity_ne_top).symm
  rw [hκ_eq, ENat.natCast_le_natCast] at hnat
  have hceil_le := nat_ceil_two_mul_sqrt_sub_two_le_pred hn1
  rw [int_ceil_two_mul_sqrt_sub_two_eq_nat_ceil hn1]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  omega

/-- **`[MAXMIN, Thm 5.5]`**: for `2 ≤ n`, `⌈2√n - 2⌉₊ ≤ j ≤ n - 1`, and any field `k`, the
edge ring `k[V] / I(Γ_j)` has graded projective dimension `j`. -/
theorem gammaGraph_polyPd_eq {n j : ℕ} (k : Type) [Field k] (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1) :
    TauCeti.polyPd (edgeRingQuotientObj k (gammaGraph n j)) = (j : WithBot ℕ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcs := gammaGraph_compl_isChordalStar hn hj_lo hj_hi
  have hne : (gammaGraph n j)ᶜ ≠ ⊤ := ne_top_of_hasNoUniversalVertex (isChordalStar_iff.mp hcs).2
  have hpd := polyPd_edgeRingCompl_eq_of_isChordal k (isChordalStar_iff.mp hcs).1 hne
  rw [compl_compl, gammaGraph_compl_vertexConnectivity hn hj_lo hj_hi, ENat.toNat_natCast,
    Fintype.card_fin] at hpd
  rwa [show n - (n - 1 - j) - 1 = j by omega] at hpd

/-- **Theorem 1.1, spectrum realization (`\ref{main}`, `ℕ` form)**: for `n ≥ 2` and any integer
`0 ≤ κ ≤ (n - 1) - ⌈2√n - 2⌉₊`, there exists a chordal$^*$ graph `G` on `n` vertices with
`κ(G) = κ`. -/
theorem exists_chordalStar_vertexConnectivity_eq {n κ : ℕ} (hn : 2 ≤ n)
    (hκ : κ ≤ n - 1 - ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊) :
    ∃ G : SimpleGraph (Fin n), IsChordalStar G ∧ G.vertexConnectivity = (κ : ℕ∞) := by
  have hceil_le : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ n - 1 :=
    nat_ceil_two_mul_sqrt_sub_two_le_pred (by omega)
  let j : ℕ := n - 1 - κ
  have hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j := by dsimp [j]; omega
  have hj_hi : j ≤ n - 1 := Nat.sub_le _ _
  refine ⟨(gammaGraph n j)ᶜ, gammaGraph_compl_isChordalStar hn hj_lo hj_hi, ?_⟩
  rw [gammaGraph_compl_vertexConnectivity hn hj_lo hj_hi, show n - 1 - j = κ by dsimp [j]; omega]

/-- **Theorem 1.1, spectrum realization (`\ref{main}`, integer form)**: for `n ≥ 2` and any integer
`0 ≤ κ ≤ (n - 1) - ⌈2√n - 2⌉`, there exists a chordal$^*$ graph `G` on `n` vertices with
`κ(G) = κ`. -/
theorem exists_chordalStar_vertexConnectivity_int_eq {n : ℕ} (hn : 2 ≤ n) {κ : ℤ}
    (hκ0 : 0 ≤ κ) (hκ_hi : κ ≤ (n : ℤ) - 1 - ⌈2 * Real.sqrt (n : ℝ) - 2⌉) :
    ∃ G : SimpleGraph (Fin n), IsChordalStar G ∧ G.vertexConnectivity = (κ.toNat : ℕ∞) := by
  rw [int_ceil_two_mul_sqrt_sub_two_eq_nat_ceil (by omega)] at hκ_hi
  have hceil_le := nat_ceil_two_mul_sqrt_sub_two_le_pred (show 1 ≤ n by omega)
  exact exists_chordalStar_vertexConnectivity_eq hn (by omega)

end MainTheorem

/-! ### 3. Fiedler's inequality and Corollary 1.3 (`\ref{cor.alg}`) -/

section AlgebraicConnectivity

/-- **Fiedler's inequality (`[F73, 4.1]`)**: for any non-complete finite simple graph `G`,
its algebraic connectivity is at most its vertex connectivity: `a(G) ≤ κ(G)`. -/
theorem algebraicConnectivity_le_vertexConnectivity_of_ne_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hne : G ≠ ⊤) :
    G.algebraicConnectivity ≤ (G.vertexConnectivity.toNat : ℝ) := by
  classical
  obtain ⟨S, hS_encard, hS_np⟩ := G.exists_isVertexCut_encard_eq_vertexConnectivity hne
  obtain ⟨A, hA⟩ := G.exists_isSemifragment_of_not_preconnected hS_np
  let B : Set V := (S ∪ A)ᶜ
  let Sf : Finset V := S.toFinset
  let Af : Finset V := A.toFinset
  let Bf : Finset V := B.toFinset
  have hS_eq : G.vertexConnectivity = (G.vertexConnectivity.toNat : ℕ∞) :=
    (ENat.natCast_toNat G.vertexConnectivity_ne_top).symm
  have hSf_card : Sf.card = G.vertexConnectivity.toNat := by
    have h1 : (Sf.card : ℕ∞) = (G.vertexConnectivity.toNat : ℕ∞) := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hS_encard]
    exact ENat.natCast_inj.mp h1
  have hAf_pos : 0 < Af.card := Finset.card_pos.mpr <| by
    obtain ⟨x, hx⟩ := hA.2.1
    exact ⟨x, Set.mem_toFinset.mpr hx⟩
  have hBf_pos : 0 < Bf.card := Finset.card_pos.mpr <| by
    obtain ⟨x, hx⟩ := hA.2.2.1
    exact ⟨x, Set.mem_toFinset.mpr hx⟩
  have hdisj_AS : Disjoint Af Sf := Finset.disjoint_left.mpr fun x hxA hxS ↦
    Set.disjoint_left.mp hA.1 (Set.mem_toFinset.mp hxA) (Set.mem_toFinset.mp hxS)
  have hdisj_AB : Disjoint Af Bf := Finset.disjoint_left.mpr fun x hxA hxB ↦
    (Set.mem_toFinset.mp hxB) (Or.inr (Set.mem_toFinset.mp hxA))
  have hdisj_BS : Disjoint Bf Sf := Finset.disjoint_left.mpr fun x hxB hxS ↦
    (Set.mem_toFinset.mp hxB) (Or.inl (Set.mem_toFinset.mp hxS))
  have hdisj_ABS : Disjoint (Af ∪ Bf) Sf := Finset.disjoint_union_left.mpr ⟨hdisj_AS, hdisj_BS⟩
  have huniv : Af ∪ Bf ∪ Sf = Finset.univ := by
    ext x
    simp only [Af, Bf, Sf, B, Finset.mem_union, Set.mem_toFinset, Set.mem_compl_iff,
      Set.mem_union, Finset.mem_univ, iff_true]
    tauto
  let a : ℝ := Af.card
  let b : ℝ := Bf.card
  have ha_pos : 0 < a := Nat.cast_pos.mpr hAf_pos
  have hb_pos : 0 < b := Nat.cast_pos.mpr hBf_pos
  let u : V → ℝ := fun x ↦ if x ∈ Af then b else if x ∈ Bf then -a else 0
  have hu_B : ∀ x ∈ Bf, u x = -a := fun x hxB ↦ by
    have hxA : x ∉ Af := Finset.disjoint_right.mp hdisj_AB hxB
    simp [u, hxA, hxB]
  have hu_S : ∀ x ∈ Sf, u x = 0 := fun x hxS ↦ by
    have hxA : x ∉ Af := Finset.disjoint_right.mp hdisj_AS hxS
    have hxB : x ∉ Bf := Finset.disjoint_right.mp hdisj_BS hxS
    simp [u, hxA, hxB]
  have hu_sum : ∑ x : V, u x = 0 := by
    rw [← huniv, Finset.sum_union hdisj_ABS, Finset.sum_union hdisj_AB]
    have h1 : ∑ x ∈ Af, u x = a * b := by
      have hc : ∀ x ∈ Af, u x = b := fun x hx ↦ by dsimp only [u]; rw [ite_eq_left hx]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ Bf, u x = b * (-a) := by
      rw [Finset.sum_congr rfl hu_B, Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ x ∈ Sf, u x = 0 := by
      rw [Finset.sum_congr rfl hu_S, Finset.sum_const, smul_zero]
    rw [h1, h2, h3]
    ring
  have hu_sq : ∑ x : V, u x ^ 2 = a * b * (a + b) := by
    rw [← huniv, Finset.sum_union hdisj_ABS, Finset.sum_union hdisj_AB]
    have h1 : ∑ x ∈ Af, u x ^ 2 = a * b ^ 2 := by
      have hc : ∀ x ∈ Af, u x ^ 2 = b ^ 2 := fun x hx ↦ by dsimp only [u]; rw [ite_eq_left hx]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ Bf, u x ^ 2 = b * (-a) ^ 2 := by
      have hc : ∀ x ∈ Bf, u x ^ 2 = (-a) ^ 2 := fun x hx ↦ by rw [hu_B x hx]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ x ∈ Sf, u x ^ 2 = 0 := by
      have hc : ∀ x ∈ Sf, u x ^ 2 = 0 := fun x hx ↦ by rw [hu_S x hx, zero_pow two_ne_zero]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_zero]
    rw [h1, h2, h3]
    ring
  let bound : V → V → ℝ := fun x y ↦
    (if x ∈ Af ∧ y ∈ Sf then b ^ 2 else 0) + (if x ∈ Sf ∧ y ∈ Af then b ^ 2 else 0) +
      (if x ∈ Bf ∧ y ∈ Sf then a ^ 2 else 0) + (if x ∈ Sf ∧ y ∈ Bf then a ^ 2 else 0)
  have hpt : ∀ x y : V,
      (if G.Adj x y then (u x - u y) ^ 2 else 0) ≤ bound x y := by
    intro x y
    have hmem : ∀ z : V, (z ∈ Af ∧ z ∉ Bf ∧ z ∉ Sf) ∨ (z ∉ Af ∧ z ∈ Bf ∧ z ∉ Sf) ∨
        (z ∉ Af ∧ z ∉ Bf ∧ z ∈ Sf) := fun z ↦ by
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ z) with hzAB | hzS
      · rcases Finset.mem_union.mp hzAB with hzA | hzB
        · exact Or.inl ⟨hzA, Finset.disjoint_left.mp hdisj_AB hzA,
            Finset.disjoint_left.mp hdisj_AS hzA⟩
        · exact Or.inr (Or.inl ⟨Finset.disjoint_right.mp hdisj_AB hzB, hzB,
            Finset.disjoint_left.mp hdisj_BS hzB⟩)
      · exact Or.inr (Or.inr ⟨Finset.disjoint_right.mp hdisj_AS hzS,
          Finset.disjoint_right.mp hdisj_BS hzS, hzS⟩)
    rcases hmem x with ⟨hxA, hxB, hxS⟩ | ⟨hxA, hxB, hxS⟩ | ⟨hxA, hxB, hxS⟩ <;>
      rcases hmem y with ⟨hyA, hyB, hyS⟩ | ⟨hyA, hyB, hyS⟩ | ⟨hyA, hyB, hyS⟩
    · simp [u, bound, hxA, hyA, hxS, hyS]
    · have hn : ¬ G.Adj x y := hA.not_adj (Set.mem_toFinset.mp hxA) (Set.mem_toFinset.mp hyB)
      simp [bound, hn, hxA, hxB, hxS, hyA, hyB, hyS]
    · have hux : u x = b := by dsimp only [u]; rw [ite_eq_left hxA]
      have huy : u y = 0 := hu_S y hyS
      have hbd : bound x y = b ^ 2 := by simp [bound, hxA, hxB, hxS, hyA, hyB, hyS]
      rw [hux, huy, sub_zero, hbd]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg b
    · have hn : ¬ G.Adj x y :=
        fun h ↦ hA.not_adj (Set.mem_toFinset.mp hyA) (Set.mem_toFinset.mp hxB) h.symm
      simp [bound, hn, hxA, hxB, hxS, hyA, hyB, hyS]
    · simp [u, bound, hxA, hxB, hyA, hyB, hxS, hyS]
    · have hux : u x = -a := hu_B x hxB
      have huy : u y = 0 := hu_S y hyS
      have hbd : bound x y = a ^ 2 := by simp [bound, hxA, hxB, hxS, hyA, hyB, hyS]
      rw [hux, huy, sub_zero, neg_sq, hbd]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg a
    · have hux : u x = 0 := hu_S x hxS
      have huy : u y = b := by dsimp only [u]; rw [ite_eq_left hyA]
      have hbd : bound x y = b ^ 2 := by simp [bound, hxA, hxB, hxS, hyA, hyB, hyS]
      rw [hux, huy, zero_sub, neg_sq, hbd]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg b
    · have hux : u x = 0 := hu_S x hxS
      have huy : u y = -a := hu_B y hyB
      have hbd : bound x y = a ^ 2 := by simp [bound, hxA, hxB, hxS, hyA, hyB, hyS]
      rw [hux, huy, zero_sub, neg_neg, hbd]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg a
    · simp [u, bound, hxA, hxB, hxS, hyA, hyB, hyS]
  have hsum_bound : ∑ x : V, ∑ y : V, bound x y =
      2 * (Sf.card : ℝ) * (a * b * (a + b)) := by
    have hind : ∀ (P Q : Finset V) (c : ℝ),
        ∑ x : V, ∑ y : V, (if x ∈ P ∧ y ∈ Q then c else 0) = (P.card : ℝ) * (Q.card : ℝ) * c := by
      intro P Q c
      have hx : ∀ x : V, ∑ y : V, (if x ∈ P ∧ y ∈ Q then c else 0) =
          if x ∈ P then (Q.card : ℝ) * c else 0 := fun x ↦ by
        by_cases hxP : x ∈ P
        · simp [hxP, Finset.sum_ite_mem, nsmul_eq_mul]
        · simp [hxP]
      rw [Finset.sum_congr rfl fun x _ ↦ hx x]
      simp [Finset.sum_ite_mem, nsmul_eq_mul, mul_assoc]
    simp only [bound, Finset.sum_add_distrib, hind Af Sf (b ^ 2), hind Sf Af (b ^ 2),
      hind Bf Sf (a ^ 2), hind Sf Bf (a ^ 2)]
    dsimp only [a, b]
    ring
  have hray := G.algebraicConnectivity_mul_sum_sq_le hu_sum
  have hle_sum : ∑ x : V, ∑ y : V, (if G.Adj x y then (u x - u y) ^ 2 else 0) ≤
      ∑ x : V, ∑ y : V, bound x y :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y
  have hle_prod : G.algebraicConnectivity * (a * b * (a + b)) ≤
      (Sf.card : ℝ) * (a * b * (a + b)) := by
    calc G.algebraicConnectivity * (a * b * (a + b))
      _ = G.algebraicConnectivity * ∑ x : V, u x ^ 2 := by rw [hu_sq]
      _ ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := hray
      _ ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, bound x y := by gcongr
      _ = (Sf.card : ℝ) * (a * b * (a + b)) := by rw [hsum_bound]; ring
  rw [hSf_card] at hle_prod
  exact le_of_mul_le_mul_right hle_prod (mul_pos (mul_pos ha_pos hb_pos) (add_pos ha_pos hb_pos))

/-- **Corollary 1.3 (`\label{cor.alg}`, `ℕ`-ceiling form)**: every nonempty finite chordal$^*$
graph `G` satisfies `0 ≤ a(G) ≤ |V| - 1 - ⌈2√|V| - 2⌉₊`. -/
theorem chordalStar_algebraicConnectivity_bounds {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsChordalStar G) :
    0 ≤ G.algebraicConnectivity ∧
      G.algebraicConnectivity ≤
        ((Fintype.card V - 1 - ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ : ℕ) : ℝ) := by
  refine ⟨G.algebraicConnectivity_nonneg, ?_⟩
  have hne : G ≠ ⊤ := ne_top_of_hasNoUniversalVertex (isChordalStar_iff.mp hG).2
  have h1 := algebraicConnectivity_le_vertexConnectivity_of_ne_top hne
  have h2 := chordalStar_vertexConnectivity_le hG
  rw [(ENat.natCast_toNat G.vertexConnectivity_ne_top).symm, ENat.natCast_le_natCast] at h2
  exact h1.trans (Nat.cast_le.mpr h2)

/-- **Corollary 1.3 (`\label{cor.alg}`, integer-ceiling form)**: every nonempty finite chordal$^*$
graph `G` satisfies `0 ≤ a(G) ≤ (|V| : ℝ) - 1 - ⌈2√|V| - 2⌉`. -/
theorem chordalStar_algebraicConnectivity_int_bounds {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsChordalStar G) :
    0 ≤ G.algebraicConnectivity ∧
      G.algebraicConnectivity ≤
        (Fintype.card V : ℝ) - 1 - (⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉ : ℤ) := by
  obtain ⟨h0, hle⟩ := chordalStar_algebraicConnectivity_bounds hG
  refine ⟨h0, hle.trans_eq ?_⟩
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hceil_le := nat_ceil_two_mul_sqrt_sub_two_le_pred hn1
  rw [int_ceil_two_mul_sqrt_sub_two_eq_nat_ceil hn1]
  push_cast [Nat.cast_sub hn1, Nat.cast_sub hceil_le]
  rfl

end AlgebraicConnectivity

end Papers.arxiv_2502_07320
