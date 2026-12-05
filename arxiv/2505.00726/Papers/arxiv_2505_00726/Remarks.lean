module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpon Sriwongsa, "Non-commuting graphs of
   projective spaces over central quotients of Lie algebras", arXiv:2505.00726,
   https://arxiv.org/abs/2505.00726. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Weights.Killing
public import Papers.arxiv_2505_00726.Defs
public import Papers.arxiv_2505_00726.Domination
public import TauCeti.Algebra.Lie.Sl2.Basic

import PaperLib.Algebra.Lie.Sl2Abelian
import Papers.arxiv_2505_00726.Basic

/-!
# Remarks on Domination and Isomorphisms of Non-Commuting Graphs

Formalization of the four mathematical remarks in `main.tex`:

1. **Remark after Theorem 2.12** (`main.tex:344-346`): for any $2$-dimensional non-abelian Lie
   algebra $L$ over $\mathbb{Z}_2$, the center is trivial, $\Gamma_L = K_3$ is a triangle, every
   singleton $\{u\}$ is a dominating set (with $C_L(x) = \mathrm{span}_{\mathbb{Z}_2}\{x\}$ for
   all $x \notin Z(L)$), and $\gamma(\Gamma_L) = 1$.
2. **Remark after Corollary 2.16** (`main.tex:393-399`): for $\mathfrak{sl}_2(\mathbb{C})$ with
   the standard basis $X = \{x, y, h\}$, $|X \setminus Z(L)| = 3$, $\{[x + y], [h]\}$ is a
   dominating set of cardinality $2$, and in fact every singleton $\{u\}$ dominates $\Gamma_L$; more
   generally, for any finite-dimensional rank-$1$ complex semisimple Lie algebra, $\Gamma_L$ has a
   singleton dominating set.
3. **Remark in Subsection 3.2** (`main.tex:570-572`): every non-abelian AC Lie algebra $L$
   admits a $2$-element dominating set $\{[x], [y]\}$ formed from any two adjacent vertices, so
   $\gamma(\Gamma_L) \le 2$ whenever $\Gamma_L$ is finite.
4. **Remark in Subsection 3.3** (`main.tex:636-638`): if $L$ is finite-dimensional and non-abelian
   over $K$ and $\Gamma_L \cong \Gamma_{\mathfrak{g}}$ for a finite-dimensional Lie algebra
   $\mathfrak{g}$ over a finite field $K_2$, then $K$ is finite (and any non-abelian Lie algebra
   automatically has nontrivial vertex set $V(\Gamma_{\mathfrak{g}})$).

## Main declarations

- `Papers.arxiv_2505_00726.center_eq_bot_of_finrank_eq_two_zmod_two`,
  `Papers.arxiv_2505_00726.nonCommutingGraph_eq_top_of_finrank_eq_two_zmod_two`,
  `Papers.arxiv_2505_00726.natCard_projectivization_eq_three_of_finrank_eq_two_zmod_two`,
  `Papers.arxiv_2505_00726.isDominatingSet_singleton_of_finrank_eq_two_zmod_two`,
  `Papers.arxiv_2505_00726.centralizerElem_eq_span_singleton_sup_center_of_finrank_two_zmod_two`,
  `Papers.arxiv_2505_00726.dominationNumber_eq_one_of_finrank_eq_two_zmod_two`:
  Remark after Theorem 2.12 (`main.tex:344-346`).
- `Papers.arxiv_2505_00726.center_sl_fin_two_complex_eq_bot`,
  `Papers.arxiv_2505_00726.slFinTwoBasis_notMem_center`,
  `Papers.arxiv_2505_00726.slFinTwoBasis_zero_add_one_notMem_center`,
  `Papers.arxiv_2505_00726.ncard_slFinTwoBasis_notMem_center`,
  `Papers.arxiv_2505_00726.centralizerSubalgebra_sl_fin_two_pair_eq_bot`,
  `Papers.arxiv_2505_00726.isDominatingSet_pair_sl_fin_two`,
  `Papers.arxiv_2505_00726.finrank_centralizerElem_sl_fin_two`,
  `Papers.arxiv_2505_00726.isDominatingSet_singleton_sl_fin_two`,
  `Papers.arxiv_2505_00726.exists_isDominatingSet_singleton_of_rank_one_semisimple_complex`:
  Remark after Corollary 2.16 (`main.tex:393-399`).
- `Papers.arxiv_2505_00726.exists_finset_card_eq_two_isDominatingSet_of_isAC`,
  `Papers.arxiv_2505_00726.dominationNumber_le_two_of_isAC`:
  Remark in Subsection 3.2 (`main.tex:570-572`).
- `Papers.arxiv_2505_00726.nontrivial_projectivization_of_not_isLieAbelian`,
  `Papers.arxiv_2505_00726.finite_field_of_iso_nonCommutingGraph`:
  Remark in Subsection 3.3 (`main.tex:636-638`).

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Section 2 remarks
  (lines 344–346, 393–399), Subsection 3.2 remark (lines 570–572), and Subsection 3.3 remark
  (lines 636–638).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00726

open Projectivization

section RemarkAfterTheorem2_11

variable (L : Type*) [LieRing L] [LieAlgebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]

/-- Any $2$-dimensional non-abelian Lie algebra over $\mathbb{Z}_2$ has trivial center. -/
theorem center_eq_bot_of_finrank_eq_two_zmod_two
    (hdim : Module.finrank (ZMod 2) L = 2) (hna : ¬ IsLieAbelian L) :
    LieAlgebra.center (ZMod 2) L = ⊥ := by
  have h2 := two_le_finrank_quotient_center (ZMod 2) L hna
  have hsum :=
    Submodule.finrank_quotient_add_finrank (LieAlgebra.center (ZMod 2) L).toSubmodule
  change Module.finrank (ZMod 2) (L ⧸ LieAlgebra.center (ZMod 2) L) +
    Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) L).toSubmodule =
    Module.finrank (ZMod 2) L at hsum
  have hZ0 : Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) L).toSubmodule = 0 := by omega
  rw [Submodule.finrank_eq_zero] at hZ0
  ext x
  exact SetLike.ext_iff.mp hZ0 x

/-- For any $2$-dimensional non-abelian Lie algebra $L$ over $\mathbb{Z}_2$, the non-commuting
graph $\Gamma_L$ is complete. -/
theorem nonCommutingGraph_eq_top_of_finrank_eq_two_zmod_two
    (hdim : Module.finrank (ZMod 2) L = 2) (hna : ¬ IsLieAbelian L) :
    nonCommutingGraph (ZMod 2) L = ⊤ := by
  have hZ_bot := center_eq_bot_of_finrank_eq_two_zmod_two L hdim hna
  have hmemZ : ∀ w : L, w ∈ LieAlgebra.center (ZMod 2) L ↔ w = 0 := by
    intro w
    rw [hZ_bot, LieSubmodule.mem_bot]
  have hZMod2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · intro huv heq
    subst heq
    exact (nonCommutingGraph (ZMod 2) L).loopless.irrefl u huv
  · intro huv
    rw [← nonCommutingVertex_liftQuotVertex (ZMod 2) L u,
      ← nonCommutingVertex_liftQuotVertex (ZMod 2) L v, nonCommutingGraph_adj_vertex]
    set x := liftQuotVertex (ZMod 2) L u
    set y := liftQuotVertex (ZMod 2) L v
    have hx0 : x ≠ 0 := fun h0 ↦ liftQuotVertex_notMem_center (ZMod 2) L u ((hmemZ x).mpr h0)
    have hy0 : y ≠ 0 := fun h0 ↦ liftQuotVertex_notMem_center (ZMod 2) L v ((hmemZ y).mpr h0)
    intro hxy
    have hxy_ne : x ≠ y := by
      intro heq
      apply huv
      rw [← nonCommutingVertex_liftQuotVertex (ZMod 2) L u,
        ← nonCommutingVertex_liftQuotVertex (ZMod 2) L v, nonCommutingVertex_eq_iff']
      refine ⟨1, one_ne_zero, ?_⟩
      change liftQuotVertex (ZMod 2) L u - (1 : ZMod 2) • liftQuotVertex (ZMod 2) L v ∈
        LieAlgebra.center (ZMod 2) L
      have heq' : liftQuotVertex (ZMod 2) L u = liftQuotVertex (ZMod 2) L v := heq
      rw [one_smul, heq', sub_self]
      exact (LieAlgebra.center (ZMod 2) L).zero_mem
    have hli : LinearIndependent (ZMod 2) ![x, y] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 • x + c 1 • y = 0 := by simpa [Fin.sum_univ_two] using hc
      rcases hZMod2 (c 0) with hc0 | hc0 <;> rcases hZMod2 (c 1) with hc1 | hc1
      · intro i; fin_cases i <;> assumption
      · simp only [hc0, zero_smul, zero_add, hc1, one_smul] at h0
        exact absurd h0 hy0
      · simp only [hc0, one_smul, hc1, zero_smul, add_zero] at h0
        exact absurd h0 hx0
      · simp only [hc0, hc1, one_smul] at h0
        have heq : x = y := by
          have h1 : x = -y := eq_neg_of_add_eq_zero_left h0
          have hneg : (-1 : ZMod 2) = 1 := by decide
          rwa [← neg_one_smul (ZMod 2) y, hneg, one_smul] at h1
        exact absurd heq hxy_ne
    let b : Module.Basis (Fin 2) (ZMod 2) L :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
    have hb0 : b 0 = x := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb1 : b 1 = y := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    apply hna
    rw [isLieAbelian_iff_forall_lie_eq_zero L]
    intro w₁ w₂
    have hw₁ : w₁ = b.repr w₁ 0 • x + b.repr w₁ 1 • y := by
      have hsum := (b.sum_repr w₁).symm
      rwa [Fin.sum_univ_two, hb0, hb1] at hsum
    have hw₂ : w₂ = b.repr w₂ 0 • x + b.repr w₂ 1 • y := by
      have hsum := (b.sum_repr w₂).symm
      rwa [Fin.sum_univ_two, hb0, hb1] at hsum
    have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
    rw [hw₁, hw₂]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hxy, hyx, smul_zero, add_zero]

/-- For any $2$-dimensional non-abelian Lie algebra $L$ over $\mathbb{Z}_2$, the vertex set of
$\Gamma_L$ has cardinality $3$ (so $\Gamma_L$ is a triangle $K_3$). -/
theorem natCard_projectivization_eq_three_of_finrank_eq_two_zmod_two
    (hdim : Module.finrank (ZMod 2) L = 2) (hna : ¬ IsLieAbelian L) :
    Nat.card (Projectivization (ZMod 2) (L ⧸ LieAlgebra.center (ZMod 2) L)) = 3 := by
  have hZ_bot := center_eq_bot_of_finrank_eq_two_zmod_two L hdim hna
  have hsum :=
    Submodule.finrank_quotient_add_finrank (LieAlgebra.center (ZMod 2) L).toSubmodule
  have hZ0 : Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) L).toSubmodule = 0 := by
    change Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) L) = 0
    rw [hZ_bot]
    change Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) L) = 0
    exact finrank_bot _ _
  have hd2 : Module.finrank (ZMod 2) (L ⧸ LieAlgebra.center (ZMod 2) L) = 2 := by
    change Module.finrank (ZMod 2) (L ⧸ LieAlgebra.center (ZMod 2) L) +
      Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) L).toSubmodule =
      Module.finrank (ZMod 2) L at hsum
    omega
  rw [Projectivization.card_of_finrank (k := ZMod 2)
    (V := L ⧸ LieAlgebra.center (ZMod 2) L) hd2, Nat.card_zmod]
  decide

/-- Every singleton vertex set $\{u\}$ is a dominating set of $\Gamma_L$ for any $2$-dimensional
non-abelian Lie algebra $L$ over $\mathbb{Z}_2$. -/
theorem isDominatingSet_singleton_of_finrank_eq_two_zmod_two
    (hdim : Module.finrank (ZMod 2) L = 2) (hna : ¬ IsLieAbelian L)
    (u : Projectivization (ZMod 2) (L ⧸ LieAlgebra.center (ZMod 2) L)) :
    (nonCommutingGraph (ZMod 2) L).IsDominatingSet {u} := by
  have htop := nonCommutingGraph_eq_top_of_finrank_eq_two_zmod_two L hdim hna
  intro v hv
  refine ⟨u, Set.mem_singleton u, ?_⟩
  rw [htop, SimpleGraph.top_adj]
  exact fun hvu ↦ hv (hvu ▸ Set.mem_singleton u)

/-- Consequently, for any $2$-dimensional non-abelian Lie algebra $L$ over $\mathbb{Z}_2$, every
$x \notin Z(L)$ satisfies $C_L(x) = \mathrm{span}_{\mathbb{Z}_2}\{x\} \sqcup Z(L)$. -/
theorem centralizerElem_eq_span_singleton_sup_center_of_finrank_two_zmod_two
    (hdim : Module.finrank (ZMod 2) L = 2) (hna : ¬ IsLieAbelian L)
    {x : L} (hx : x ∉ LieAlgebra.center (ZMod 2) L) :
    (centralizerElem (ZMod 2) L x).toSubmodule =
      Submodule.span (ZMod 2) ({x} : Set L) ⊔ (LieAlgebra.center (ZMod 2) L).toSubmodule := by
  rw [← isDominatingSet_singleton_iff (ZMod 2) L hx]
  exact isDominatingSet_singleton_of_finrank_eq_two_zmod_two L hdim hna _

/-- Any $2$-dimensional non-abelian Lie algebra $L$ over $\mathbb{Z}_2$ has domination number
$\gamma(\Gamma_L) = 1$. -/
theorem dominationNumber_eq_one_of_finrank_eq_two_zmod_two
    (hdim : Module.finrank (ZMod 2) L = 2) (hna : ¬ IsLieAbelian L)
    [Fintype (Projectivization (ZMod 2) (L ⧸ LieAlgebra.center (ZMod 2) L))] :
    (nonCommutingGraph (ZMod 2) L).dominationNumber = 1 := by
  classical
  obtain ⟨u₀, _, _⟩ := (not_isLieAbelian_iff_exists_adj (ZMod 2) L).mp hna
  have : Nonempty (Projectivization (ZMod 2) (L ⧸ LieAlgebra.center (ZMod 2) L)) := ⟨u₀⟩
  apply le_antisymm
  · have hdom := isDominatingSet_singleton_of_finrank_eq_two_zmod_two L hdim hna u₀
    have hle := (nonCommutingGraph (ZMod 2) L).dominationNumber_le_of_isDominatingSet
      (S := {u₀}) (by simpa using hdom)
    simpa using hle
  · exact (nonCommutingGraph (ZMod 2) L).one_le_dominationNumber_of_nonempty

end RemarkAfterTheorem2_11

section RemarkAfterCorollary2_15

/-- The center of $\mathfrak{sl}_2(\mathbb{C})$ is trivial. -/
theorem center_sl_fin_two_complex_eq_bot :
    LieAlgebra.center ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) = ⊥ := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  let b := TauCeti.slFinTwoBasis ℂ
  rw [eq_bot_iff]
  intro z hz
  rw [LieSubmodule.mem_bot]
  have hz0 : ⁅b 0, z⁆ = 0 := (mem_center_iff ℂ L).mp hz (b 0) |> fun h ↦ by
    rwa [← lie_skew, neg_eq_zero] at h
  have hz2 : ⁅b 2, z⁆ = 0 := (mem_center_iff ℂ L).mp hz (b 2) |> fun h ↦ by
    rwa [← lie_skew, neg_eq_zero] at h
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero h2 (b.ne_zero 0) hz0)
  have hbr : ⁅b 2, c • b 0⁆ = 0 := hc.symm ▸ hz2
  rw [lie_smul, TauCeti.lie_slFinTwoBasis_two_zero, smul_smul, mul_comm] at hbr
  have hc0 : (2 * c) • b 0 = 0 := hbr
  rcases smul_eq_zero.mp hc0 with h2c | hb0
  · have hc_zero : c = 0 := (mul_eq_zero.mp h2c).resolve_left h2
    rw [← hc, hc_zero, zero_smul]
  · exact absurd hb0 (b.ne_zero 0)

/-- Each standard basis element of $\mathfrak{sl}_2(\mathbb{C})$ lies outside the center. -/
theorem slFinTwoBasis_notMem_center (i : Fin 3) :
    TauCeti.slFinTwoBasis ℂ i ∉ LieAlgebra.center ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  intro hi
  rw [center_sl_fin_two_complex_eq_bot, LieSubmodule.mem_bot] at hi
  exact (TauCeti.slFinTwoBasis ℂ).ne_zero i hi

/-- The element $e + f$ of the standard basis of $\mathfrak{sl}_2(\mathbb{C})$ lies outside the
center. -/
theorem slFinTwoBasis_zero_add_one_notMem_center :
    TauCeti.slFinTwoBasis ℂ 0 + TauCeti.slFinTwoBasis ℂ 1 ∉
      LieAlgebra.center ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  intro hmem
  rw [center_sl_fin_two_complex_eq_bot, LieSubmodule.mem_bot] at hmem
  have h0 := congrArg (fun v ↦ (TauCeti.slFinTwoBasis ℂ).repr v 0) hmem
  simp only [map_add, Module.Basis.repr_self, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
    Finsupp.single_eq_of_ne, add_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- For the standard basis $X = \{x, y, h\}$ of $\mathfrak{sl}_2(\mathbb{C})$, all $3$ basis
vectors lie outside $Z(\mathfrak{sl}_2(\mathbb{C}))$, so $|X \setminus Z(L)| = 3$. -/
theorem ncard_slFinTwoBasis_notMem_center :
    {i : Fin 3 | TauCeti.slFinTwoBasis ℂ i ∉
      LieAlgebra.center ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)}.ncard = 3 := by
  have huniv : {i : Fin 3 | TauCeti.slFinTwoBasis ℂ i ∉
      LieAlgebra.center ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact slFinTwoBasis_notMem_center i
  rw [huniv, Set.ncard_univ, Nat.card_fin]

/-- In $\mathfrak{sl}_2(\mathbb{C})$ with standard basis $\{x, y, h\}$, the centralizer of
$\{x + y, h\}$ is trivial. -/
theorem centralizerSubalgebra_sl_fin_two_pair_eq_bot :
    centralizerSubalgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      {TauCeti.slFinTwoBasis ℂ 0 + TauCeti.slFinTwoBasis ℂ 1, TauCeti.slFinTwoBasis ℂ 2} = ⊥ := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  let b := TauCeti.slFinTwoBasis ℂ
  rw [eq_bot_iff]
  intro a ha
  rw [LieSubalgebra.mem_bot]
  have ha2 : ⁅b 2, a⁆ = 0 := by
    rw [← lie_skew, (mem_centralizerSubalgebra ℂ L).mp ha (b 2)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)), neg_zero]
  have ha01 : ⁅b 0 + b 1, a⁆ = 0 := by
    rw [← lie_skew, (mem_centralizerSubalgebra ℂ L).mp ha (b 0 + b 1) (Set.mem_insert _ _),
      neg_zero]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero h2 (b.ne_zero 2) ha2)
  have hbr : ⁅b 0 + b 1, c • b 2⁆ = 0 := hc.symm ▸ ha01
  have h20 : ⁅b 0, b 2⁆ = -((2 : ℂ) • b 0) := by
    rw [← lie_skew, TauCeti.lie_slFinTwoBasis_two_zero]
  have h21 : ⁅b 1, b 2⁆ = (2 : ℂ) • b 1 := by
    rw [← lie_skew, TauCeti.lie_slFinTwoBasis_two_one, neg_neg]
  rw [lie_smul, add_lie, h20, h21] at hbr
  have h0 := congrArg (fun v ↦ b.repr v 0) hbr
  simp only [map_smul, map_add, map_neg, Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_neg,
    Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_eq_same, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
    Finsupp.single_eq_of_ne, mul_zero, add_zero, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at h0
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · norm_num at h
  rw [← hc, hc0, zero_smul]

/-- In $\mathfrak{sl}_2(\mathbb{C})$ with standard basis $\{x, y, h\}$, the pair
$S = \{[x + y], [h]\}$ is a dominating set of cardinality $2$ in
$\Gamma_{\mathfrak{sl}_2(\mathbb{C})}$. -/
theorem isDominatingSet_pair_sl_fin_two :
    let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
    let b := TauCeti.slFinTwoBasis ℂ
    let u₁ := nonCommutingVertex ℂ L (b 0 + b 1) slFinTwoBasis_zero_add_one_notMem_center
    let u₂ := nonCommutingVertex ℂ L (b 2) (slFinTwoBasis_notMem_center 2)
    ({u₁, u₂} : Set (Projectivization ℂ (L ⧸ LieAlgebra.center ℂ L))).ncard = 2 ∧
      (nonCommutingGraph ℂ L).IsDominatingSet {u₁, u₂} := by
  intro L b u₁ u₂
  have hu12 : u₁ ≠ u₂ := by
    intro heq
    have hadj : (nonCommutingGraph ℂ L).Adj u₁ u₂ := by
      rw [nonCommutingGraph_adj_vertex]
      intro h0
      have h20 : ⁅b 0, b 2⁆ = -((2 : ℂ) • b 0) := by
        rw [← lie_skew, TauCeti.lie_slFinTwoBasis_two_zero]
      have h21 : ⁅b 1, b 2⁆ = (2 : ℂ) • b 1 := by
        rw [← lie_skew, TauCeti.lie_slFinTwoBasis_two_one, neg_neg]
      have hbr : ⁅b 0 + b 1, b 2⁆ = -((2 : ℂ) • b 0) + (2 : ℂ) • b 1 := by
        rw [add_lie, h20, h21]
      rw [hbr] at h0
      have hcomp := congrArg (fun v ↦ b.repr v 0) h0
      simp only [map_add, map_neg, map_smul, Module.Basis.repr_self, Finsupp.coe_add,
        Finsupp.coe_neg, Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        Finsupp.single_eq_same, Fin.isValue, smul_eq_mul, mul_one, ne_eq, zero_ne_one,
        not_false_eq_true, Finsupp.single_eq_of_ne, mul_zero, add_zero, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at hcomp
      norm_num at hcomp
    rw [heq] at hadj
    exact (nonCommutingGraph ℂ L).loopless.irrefl u₂ hadj
  refine ⟨Set.ncard_pair hu12, fun u hu ↦ ?_⟩
  by_contra hno
  push Not at hno
  set z := liftQuotVertex ℂ L u
  have hzZ : z ∉ LieAlgebra.center ℂ L := liftQuotVertex_notMem_center ℂ L u
  have hz_mem : z ∈ centralizerSubalgebra ℂ L {b 0 + b 1, b 2} := by
    rw [mem_centralizerSubalgebra]
    rintro s (rfl | rfl)
    · by_contra hne
      apply hno u₁ (Set.mem_insert u₁ {u₂})
      rw [← nonCommutingVertex_liftQuotVertex ℂ L u]
      exact (nonCommutingGraph_adj_vertex ℂ L hzZ
        slFinTwoBasis_zero_add_one_notMem_center).mpr hne
    · by_contra hne
      apply hno u₂ (Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂))
      rw [← nonCommutingVertex_liftQuotVertex ℂ L u]
      exact (nonCommutingGraph_adj_vertex ℂ L hzZ
        (slFinTwoBasis_notMem_center 2)).mpr hne
  rw [centralizerSubalgebra_sl_fin_two_pair_eq_bot, LieSubalgebra.mem_bot] at hz_mem
  exact hzZ (by rw [hz_mem]; exact (LieAlgebra.center ℂ L).zero_mem)

/-- Every nonzero element of $\mathfrak{sl}_2(\mathbb{C})$ has a $1$-dimensional centralizer. -/
theorem finrank_centralizerElem_sl_fin_two {x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ}
    (hx : x ≠ 0) :
    Module.finrank ℂ (centralizerElem ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) x) = 1 := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  have hker_eq : (centralizerElem ℂ L x).toSubmodule =
      LinearMap.ker (LieAlgebra.ad ℂ L x) := by
    ext y
    rw [LieSubalgebra.mem_toSubmodule, mem_centralizerElem, LinearMap.mem_ker,
      LieAlgebra.ad_apply, ← lie_skew, neg_eq_zero]
  change Module.finrank ℂ (centralizerElem ℂ L x).toSubmodule = 1
  rw [hker_eq, LieAlgebra.SpecialLinear.ker_ad_eq_span_singleton (by norm_num) hx,
    finrank_span_singleton hx]

/-- Every singleton vertex $\{u\}$ is a dominating set of $\Gamma_{\mathfrak{sl}_2(\mathbb{C})}$. -/
theorem isDominatingSet_singleton_sl_fin_two
    (u : Projectivization ℂ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ⧸
        LieAlgebra.center ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))) :
    (nonCommutingGraph ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)).IsDominatingSet {u} := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  rw [← nonCommutingVertex_liftQuotVertex ℂ L u, isDominatingSet_singleton_iff]
  set x := liftQuotVertex ℂ L u
  have hxZ := liftQuotVertex_notMem_center ℂ L u
  have hx0 : x ≠ 0 := fun h0 ↦
    hxZ (by dsimp [x] at h0; rw [h0]; exact (LieAlgebra.center ℂ L).zero_mem)
  have hker_eq : (centralizerElem ℂ L x).toSubmodule =
      LinearMap.ker (LieAlgebra.ad ℂ L x) := by
    ext y
    rw [LieSubalgebra.mem_toSubmodule, mem_centralizerElem, LinearMap.mem_ker,
      LieAlgebra.ad_apply, ← lie_skew, neg_eq_zero]
  rw [hker_eq, LieAlgebra.SpecialLinear.ker_ad_eq_span_singleton (by norm_num) hx0,
    center_sl_fin_two_complex_eq_bot]
  change Submodule.span ℂ ({x} : Set L) =
    Submodule.span ℂ ({x} : Set L) ⊔ (⊥ : Submodule ℂ L)
  rw [sup_bot_eq]

/-- More generally, for any finite-dimensional semisimple Lie algebra $L$ over $\mathbb{C}$ of
rank $1$, $\Gamma_L$ admits a singleton dominating set (given by $P(H)$ for a Cartan subalgebra
$H$). -/
theorem exists_isDominatingSet_singleton_of_rank_one_semisimple_complex
    (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (hrank : Module.finrank ℂ H = 1) :
    ∃ u₀ : Projectivization ℂ (L ⧸ LieAlgebra.center ℂ L),
      (nonCommutingGraph ℂ L).IsDominatingSet {u₀} := by
  have hZ_bot : LieAlgebra.center ℂ L = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have had0 : LieModule.toEnd ℂ L L z = 0 := by
      ext y
      exact (mem_center_iff ℂ L).mp hz y
    have hker : z ∈ LinearMap.ker (LieModule.traceForm ℂ L L) := by
      ext y
      simp [LieModule.traceForm_apply_apply, had0]
    rwa [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hker
  have hnt : Nontrivial H := Module.nontrivial_of_finrank_eq_succ hrank
  obtain ⟨h₀, hh₀⟩ := exists_ne (0 : H)
  have hh₀Z : (h₀ : L) ∉ LieAlgebra.center ℂ L := by
    intro hz
    rw [hZ_bot, LieSubmodule.mem_bot] at hz
    exact hh₀ (Subtype.ext hz)
  let u₀ := nonCommutingVertex ℂ L (h₀ : L) hh₀Z
  have hS_eq :
      {u : Projectivization ℂ (L ⧸ LieAlgebra.center ℂ L) |
        ∃ h ∈ H, ∃ (hh : h ∉ LieAlgebra.center ℂ L), nonCommutingVertex ℂ L h hh = u} = {u₀} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hhH, hhZ, rfl⟩
      have hspan : Submodule.span ℂ ({h₀} : Set H) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_singleton hh₀, hrank]
      have hmem : (⟨h, hhH⟩ : H) ∈ Submodule.span ℂ ({h₀} : Set H) := hspan ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hcL : c • (h₀ : L) = h := congrArg Subtype.val hc
      have hc0 : c ≠ 0 := by
        intro hc0
        apply hhZ
        rw [← hcL, hc0, zero_smul]
        exact (LieAlgebra.center ℂ L).zero_mem
      rw [nonCommutingVertex_eq_iff']
      refine ⟨c, hc0, ?_⟩
      rw [hcL, sub_self]
      exact (LieAlgebra.center ℂ L).zero_mem
    · rintro rfl
      exact ⟨(h₀ : L), h₀.2, hh₀Z, rfl⟩
  refine ⟨u₀, ?_⟩
  have hcart := isDominatingSet_projectivization_cartan ℂ L H
  rwa [hS_eq] at hcart

end RemarkAfterCorollary2_15

section RemarkSubsection3_2

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- Any non-abelian AC Lie algebra $L$ admits a $2$-element dominating set in $\Gamma_L$,
constructed from any pair of adjacent vertices. -/
theorem exists_finset_card_eq_two_isDominatingSet_of_isAC
    (hna : ¬ IsLieAbelian L) (hAC : IsACLieAlgebra K L) :
    ∃ S : Finset (Projectivization K (L ⧸ LieAlgebra.center K L)),
      S.card = 2 ∧ (nonCommutingGraph K L).IsDominatingSet (S : Set _) := by
  classical
  obtain ⟨u, v, huv⟩ := (not_isLieAbelian_iff_exists_adj K L).mp hna
  refine ⟨{u, v}, Finset.card_pair huv.ne, fun w hw ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hwu : ⁅liftQuotVertex K L w, liftQuotVertex K L u⁆ = 0 := by
    by_contra hne
    exact hno u (by simp) hne
  have hwv : ⁅liftQuotVertex K L w, liftQuotVertex K L v⁆ = 0 := by
    by_contra hne
    exact hno v (by simp) hne
  have huw : ⁅liftQuotVertex K L u, liftQuotVertex K L w⁆ = 0 := by
    rw [← lie_skew, hwu, neg_zero]
  have huv0 : ⁅liftQuotVertex K L u, liftQuotVertex K L v⁆ = 0 :=
    (isACLieAlgebra_iff K L).mp hAC _ _ _
      (liftQuotVertex_notMem_center K L u)
      (liftQuotVertex_notMem_center K L w)
      (liftQuotVertex_notMem_center K L v)
      huw hwv
  exact huv huv0

/-- Consequently, $\gamma(\Gamma_L) \le 2$ for every non-abelian AC Lie algebra $L$ with finite
non-commuting graph $\Gamma_L$. -/
theorem dominationNumber_le_two_of_isAC
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    (hna : ¬ IsLieAbelian L) (hAC : IsACLieAlgebra K L) :
    (nonCommutingGraph K L).dominationNumber ≤ 2 := by
  obtain ⟨S, hcard, hdom⟩ := exists_finset_card_eq_two_isDominatingSet_of_isAC K L hna hAC
  exact ((nonCommutingGraph K L).dominationNumber_le_of_isDominatingSet hdom).trans_eq hcard

end RemarkSubsection3_2

section RemarkSubsection3_3

/-- Whenever $\mathfrak{g}$ is non-abelian, $V(\Gamma_{\mathfrak{g}})$ is nontrivial (has at least
two vertices). -/
theorem nontrivial_projectivization_of_not_isLieAbelian
    (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (hna : ¬ IsLieAbelian L) :
    Nontrivial (Projectivization K (L ⧸ LieAlgebra.center K L)) := by
  obtain ⟨u, v, huv⟩ := (not_isLieAbelian_iff_exists_adj K L).mp hna
  exact ⟨⟨u, v, huv.ne⟩⟩

/-- If $L$ is a finite-dimensional non-abelian Lie algebra over $K$ and
$\Gamma_L \cong \Gamma_{\mathfrak{g}}$ for a finite-dimensional Lie algebra $\mathfrak{g}$ over a
finite field $K_2$, then $K$ must be a finite field. -/
theorem finite_field_of_iso_nonCommutingGraph
    (K L K₂ 𝔤 : Type*) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (hna : ¬ IsLieAbelian L) [Field K₂] [LieRing 𝔤] [LieAlgebra K₂ 𝔤] [Finite K₂]
    [FiniteDimensional K₂ 𝔤]
    (e : nonCommutingGraph K L ≃g nonCommutingGraph K₂ 𝔤) :
    Finite K := by
  have : Finite (𝔤 ⧸ LieAlgebra.center K₂ 𝔤) := Module.finite_of_finite K₂
  have hfin_G : Finite (Projectivization K₂ (𝔤 ⧸ LieAlgebra.center K₂ 𝔤)) := inferInstance
  have hfin_L : Finite (Projectivization K (L ⧸ LieAlgebra.center K L)) :=
    Finite.of_equiv _ e.toEquiv.symm
  have htwo := two_le_finrank_quotient_center K L hna
  rcases (finite_nonCommutingGraph_iff K L hna).mp hfin_L with h1 | hfinK
  · omega
  · exact hfinK

end RemarkSubsection3_3

end Papers.arxiv_2505_00726
