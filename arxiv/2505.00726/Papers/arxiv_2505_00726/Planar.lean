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

public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_00726.Defs
public import Papers.arxiv_2505_00726.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Analysis.Complex.Basic

/-!
# Planarity of Non-Commuting Graphs and Isomorphism Dichotomies

Topological planarity of $K_3$ and $K_4$ via explicit straight-line planar drawings in $\mathbb{C}$,
the classification of planar non-commuting graphs $\Gamma_L$ over finite fields (Theorem 2.6),
the non-isomorphic nilpotent/non-nilpotent pair over $\mathbb{F}_2$ with
isomorphic non-commuting graphs (Example 3.2), and the graph-isomorphism dichotomy for planar
non-commuting graphs (Theorem 3.3).

## Main declarations

- `Papers.arxiv_2505_00726.isTopologicallyPlanar_completeGraph_fin4` and
  `Papers.arxiv_2505_00726.isTopologicallyPlanar_completeGraph_fin3`: topological planarity of
  $K_4$ and $K_3$.
- `Papers.arxiv_2505_00726.isTopologicallyPlanar_nonCommutingGraph_iff` and
  `Papers.arxiv_2505_00726.isTopologicallyPlanar_nonCommutingGraph_iff_finrank_and_card`:
  Theorem 2.6.
- `Papers.arxiv_2505_00726.Example32Lie1`, `Papers.arxiv_2505_00726.Example32Lie2`,
  `Papers.arxiv_2505_00726.example32_nonCommutingGraph_iso`,
  `Papers.arxiv_2505_00726.example32_isRegularOfDegree_two`,
  `Papers.arxiv_2505_00726.example32_card_eq_three_and_not_isRegularOfDegree_four`,
  `Papers.arxiv_2505_00726.example32_isNilpotent_lie1`,
  `Papers.arxiv_2505_00726.example32_not_isNilpotent_lie2`, and
  `Papers.arxiv_2505_00726.example32_isEmpty_lieEquiv`: Example 3.2.
- `Papers.arxiv_2505_00726.iso_nonCommutingGraph_planar_dichotomy` and
  `Papers.arxiv_2505_00726.iso_nonCommutingGraph_planar_dichotomy'`: Theorem 3.3.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Section 2 Theorem `\label{planar}`
  (lines 238–271) and Section `\ref{ISO}` Example 3.2 and Theorem 3.3 (lines 461–483).
-/

public section

namespace Papers.arxiv_2505_00726

open Projectivization SimpleGraph

section CompletePlanar

private noncomputable def segPath (z w : ℂ) : Path z w where
  toFun t := ((1 - (t : ℝ)) : ℂ) * z + ((t : ℝ) : ℂ) * w
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma segPath_apply (z w : ℂ) (t : unitInterval) :
    segPath z w t = ((1 - (t : ℝ)) : ℂ) * z + ((t : ℝ) : ℂ) * w := rfl

private lemma injective_segPath {z w : ℂ} (hzw : z ≠ w) : Function.Injective (segPath z w) := by
  intro s t hst
  dsimp [segPath] at hst
  have hmul : (((s : ℝ) - (t : ℝ)) : ℂ) * (w - z) = 0 := by
    linear_combination hst
  rcases mul_eq_zero.mp hmul with hst' | hwz
  · rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero] at hst'
    exact Subtype.ext (sub_eq_zero.mp hst')
  · exact (hzw (sub_eq_zero.mp hwz).symm).elim

private noncomputable def k4Vert : Fin 4 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => Complex.I
  | 3 => (1 + Complex.I) / 4

private lemma injective_k4Vert : Function.Injective k4Vert := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [k4Vert, Complex.ext_iff]

private def k4EdgeCond (u v : Fin 4) (x y : ℝ) : Prop :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then y = 0 ∧ 0 < x ∧ x < 1
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then x = 0 ∧ 0 < y ∧ y < 1
  else if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then x = y ∧ 0 < x ∧ x < 1 / 4
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then x + y = 1 ∧ 0 < x ∧ x < 1
  else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then x + 3 * y = 1 ∧ 0 < y ∧ y < 1 / 4
  else 3 * x + y = 1 ∧ 0 < x ∧ x < 1 / 4

private lemma mem_Ioo_segPath_k4EdgeCond {u v : Fin 4} (huv : u ≠ v) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    k4EdgeCond u v (segPath (k4Vert u) (k4Vert v) t).re
      (segPath (k4Vert u) (k4Vert v) t).im := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [segPath_apply]
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl huv
    | (simp only [k4EdgeCond, k4Vert, Complex.add_re, Complex.add_im, Complex.mul_re,
         Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
         Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im,
         Complex.div_ofNat_re, Complex.div_ofNat_im];
       norm_num;
       repeat' constructor
       all_goals first | exact ht.1 | exact ht.2 | linarith [ht0, ht1])

private lemma not_k4EdgeCond_vert {u v w : Fin 4} (huv : u ≠ v) :
    ¬ k4EdgeCond u v (k4Vert w).re (k4Vert w).im := by
  fin_cases u <;> fin_cases v <;> fin_cases w
  all_goals first
    | exact absurd rfl huv
    | (simp only [k4EdgeCond, k4Vert, Complex.add_re, Complex.add_im,
         Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
         Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im];
       norm_num)

private lemma not_both_k4EdgeCond {u v u' v' : Fin 4} (huv : u ≠ v) (hu'v' : u' ≠ v')
    (hne : s(u, v) ≠ s(u', v')) {x y : ℝ}
    (h1 : k4EdgeCond u v x y) (h2 : k4EdgeCond u' v' x y) : False := by
  fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v'
  all_goals first
    | exact absurd rfl huv
    | exact absurd rfl hu'v'
    | exact absurd rfl hne
    | exact absurd Sym2.eq_swap hne
    | (simp only [k4EdgeCond] at h1 h2; norm_num at h1 h2;
       rcases h1 with ⟨_, _, _⟩; rcases h2 with ⟨_, _, _⟩; linarith)

/-- The complete graph $K_4$ (`completeGraph (Fin 4)`) is topologically planar via the
straight-line planar drawing placing vertices at $0, 1, i, (1 + i)/4 \in \mathbb{C}$. -/
theorem isTopologicallyPlanar_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsTopologicallyPlanar := by
  refine IsPlanarDrawing.of_unsymmetrized injective_k4Vert
    (fun _ _ h ↦ segPath (k4Vert _) (k4Vert _))
    (fun _ _ h ↦ injective_segPath (injective_k4Vert.ne h)) ?_ ?_
  · intro u v h w hw
    rcases hw with ⟨t, ht, htw⟩
    have hc := mem_Ioo_segPath_k4EdgeCond h ht
    rw [htw] at hc
    exact not_k4EdgeCond_vert h hc
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rcases hz1 with ⟨t₁, ht₁, rfl⟩
    rcases hz2 with ⟨t₂, ht₂, htz⟩
    have hc₁ := mem_Ioo_segPath_k4EdgeCond h ht₁
    have hc₂ := mem_Ioo_segPath_k4EdgeCond h' ht₂
    rw [htz] at hc₂
    exact not_both_k4EdgeCond h h' hne hc₁ hc₂

/-- The complete graph $K_3$ (`completeGraph (Fin 3)`) is topologically planar as a subgraph
copy of $K_4$. -/
theorem isTopologicallyPlanar_completeGraph_fin3 :
    (completeGraph (Fin 3)).IsTopologicallyPlanar := by
  let emb : Fin 3 ↪ Fin 4 := ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
  let f : Copy (completeGraph (Fin 3)) (completeGraph (Fin 4)) :=
    ⟨⟨emb, fun h ↦ emb.injective.ne h⟩, emb.injective⟩
  exact f.isTopologicallyPlanar isTopologicallyPlanar_completeGraph_fin4

end CompletePlanar

section PlanarStructuralLemmas

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

private lemma isTwoStepNilpotent_of_isLieAbelian_quotient_center (hna : ¬ IsLieAbelian L)
    (habQ : IsLieAbelian (L ⧸ LieAlgebra.center K L)) :
    IsTwoStepNilpotent K L := by
  rw [isTwoStepNilpotent_iff]
  refine ⟨hna, ?_⟩
  have h1 : LieModule.lowerCentralSeries K L L 1 ≤ LieAlgebra.center K L := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro x _ y _
    rw [← centerQuotMk_eq_zero_iff]
    exact habQ.trivial (centerQuotMk K L x) (centerQuotMk K L y)
  rw [LieModule.lowerCentralSeries_succ, eq_bot_iff, LieSubmodule.lie_le_iff]
  intro x _ y hy
  rw [LieSubmodule.mem_bot, ← lie_skew, neg_eq_zero]
  exact (mem_center_iff K L).mp (h1 hy) x

private lemma nonCommutingGraph_eq_top_of_finrank_eq_two
    (hna : ¬ IsLieAbelian L) (hd2 : Module.finrank K (L ⧸ LieAlgebra.center K L) = 2) :
    nonCommutingGraph K L = ⊤ := by
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · intro huv h_eq
    subst h_eq
    exact (nonCommutingGraph K L).loopless.irrefl u huv
  · intro huv
    rw [← nonCommutingVertex_liftQuotVertex K L u, ← nonCommutingVertex_liftQuotVertex K L v,
      nonCommutingGraph_adj_vertex]
    set x := liftQuotVertex K L u
    set y := liftQuotVertex K L v
    have hx := liftQuotVertex_notMem_center K L u
    have hy := liftQuotVertex_notMem_center K L v
    intro hxy
    have hli : LinearIndependent K ![centerQuotMk K L x, centerQuotMk K L y] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • centerQuotMk K L x + g 1 • centerQuotMk K L y = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra hg1_ne
        let c : K := -(g 1)⁻¹ * g 0
        have hc_ne : c ≠ 0 := by
          intro hc0
          dsimp [c] at hc0
          have hg0 : g 0 = 0 := by
            rw [neg_mul, neg_eq_zero] at hc0
            exact (mul_eq_zero.mp hc0).resolve_left (inv_ne_zero hg1_ne)
          have h1y : g 1 • centerQuotMk K L y = 0 := by simpa [hg0] using h0
          have hy0 : centerQuotMk K L y = 0 := (smul_eq_zero.mp h1y).resolve_left hg1_ne
          exact hy ((centerQuotMk_eq_zero_iff K L y).mp hy0)
        have hmk_eq : centerQuotMk K L y = c • centerQuotMk K L x := by
          have h1y : g 1 • centerQuotMk K L y = -(g 0 • centerQuotMk K L x) :=
            eq_neg_of_add_eq_zero_right h0
          calc centerQuotMk K L y
              = (g 1)⁻¹ • (g 1 • centerQuotMk K L y) := by
                rw [smul_smul, inv_mul_cancel₀ hg1_ne, one_smul]
            _ = (g 1)⁻¹ • -(g 0 • centerQuotMk K L x) := by rw [h1y]
            _ = c • centerQuotMk K L x := by
                rw [smul_neg, ← neg_smul, smul_smul]
        have hycx : y - c • x ∈ LieAlgebra.center K L := by
          rw [← centerQuotMk_eq_zero_iff, map_sub, map_smul, hmk_eq, sub_self]
        have hv_eq_u : v = u := by
          rw [← nonCommutingVertex_liftQuotVertex K L v, ← nonCommutingVertex_liftQuotVertex K L u,
            nonCommutingVertex_eq_iff']
          exact ⟨c, hc_ne, hycx⟩
        exact huv hv_eq_u.symm
      have hg0 : g 0 = 0 := by
        have h0x : g 0 • centerQuotMk K L x = 0 := by simpa [hg1] using h0
        exact (smul_eq_zero.mp h0x).resolve_right ((centerQuotMk_ne_zero_iff K L x).mpr hx)
      intro i
      fin_cases i <;> assumption
    let b : Module.Basis (Fin 2) K (L ⧸ LieAlgebra.center K L) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hd2])
    apply hna
    rw [isLieAbelian_iff_forall_lie_eq_zero L]
    intro w₁ w₂
    let c₁ := b.repr (centerQuotMk K L w₁)
    let c₂ := b.repr (centerQuotMk K L w₂)
    have hb0 : b 0 = centerQuotMk K L x := by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb1 : b 1 = centerQuotMk K L y := by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hz₁ : w₁ - (c₁ 0 • x + c₁ 1 • y) ∈ LieAlgebra.center K L := by
      rw [← centerQuotMk_eq_zero_iff, map_sub, map_add, map_smul, map_smul, ← hb0, ← hb1]
      have hsum := b.sum_repr (centerQuotMk K L w₁)
      rw [Fin.sum_univ_two] at hsum
      simpa [c₁, sub_eq_zero] using hsum.symm
    have hz₂ : w₂ - (c₂ 0 • x + c₂ 1 • y) ∈ LieAlgebra.center K L := by
      rw [← centerQuotMk_eq_zero_iff, map_sub, map_add, map_smul, map_smul, ← hb0, ← hb1]
      have hsum := b.sum_repr (centerQuotMk K L w₂)
      rw [Fin.sum_univ_two] at hsum
      simpa [c₂, sub_eq_zero] using hsum.symm
    set r₁ := c₁ 0 • x + c₁ 1 • y
    set r₂ := c₂ 0 • x + c₂ 1 • y
    set z₁ := w₁ - r₁
    set z₂ := w₂ - r₂
    have hw₁ : w₁ = r₁ + z₁ := (add_sub_cancel r₁ w₁).symm
    have hw₂ : w₂ = r₂ + z₂ := (add_sub_cancel r₂ w₂).symm
    have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
    have hr₁₂ : ⁅r₁, r₂⁆ = 0 := by
      simp [r₁, r₂, add_lie, lie_add, smul_lie, lie_smul, lie_self, hxy, hyx]
    have hz₁r₂ : ⁅z₁, r₂⁆ = 0 := (mem_center_iff K L).mp hz₁ r₂
    have hz₁z₂ : ⁅z₁, z₂⁆ = 0 := (mem_center_iff K L).mp hz₁ z₂
    have hr₁z₂ : ⁅r₁, z₂⁆ = 0 := by
      rw [← lie_skew, (mem_center_iff K L).mp hz₂ r₁, neg_zero]
    rw [hw₁, hw₂, add_lie, lie_add, hr₁₂, hr₁z₂, add_zero, zero_add, lie_add, hz₁r₂, hz₁z₂,
      add_zero]

private lemma pow_finrank_sub_one_le_degree_nonCommutingVertex [Finite K] [FiniteDimensional K L]
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    [DecidableRel (nonCommutingGraph K L).Adj]
    (u : Projectivization K (L ⧸ LieAlgebra.center K L)) :
    Nat.card K ^ (Module.finrank K (L ⧸ LieAlgebra.center K L) - 1) ≤
      (nonCommutingGraph K L).degree u := by
  rw [← nonCommutingVertex_liftQuotVertex K L u,
    degree_nonCommutingVertex (K := K) (L := L) (liftQuotVertex_notMem_center K L u)]
  set x := liftQuotVertex K L u
  have hx := liftQuotVertex_notMem_center K L u
  have hlt_sub : (centralizerElem K L x).toSubmodule < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hx
    rw [mem_center_iff]
    intro y
    have hy : y ∈ (centralizerElem K L x).toSubmodule := htop ▸ Submodule.mem_top
    rw [← lie_skew, neg_eq_zero]
    exact (mem_centralizerElem K L).mp hy
  have hfin_lt : Module.finrank K (centralizerElem K L x) < Module.finrank K L := by
    have := Submodule.finrank_strictMono hlt_sub
    dsimp only at this
    rwa [finrank_top] at this
  have hZle : Module.finrank K (LieAlgebra.center K L) ≤
      Module.finrank K (centralizerElem K L x) :=
    Submodule.finrank_mono (center_le_centralizerElem K L x)
  have hd_eq : Module.finrank K L - Module.finrank K (LieAlgebra.center K L) =
      Module.finrank K (L ⧸ LieAlgebra.center K L) := by
    have h := Submodule.finrank_quotient_add_finrank (LieAlgebra.center K L).toSubmodule
    change Module.finrank K (L ⧸ LieAlgebra.center K L) +
      Module.finrank K (LieAlgebra.center K L) = Module.finrank K L at h
    omega
  rw [hd_eq]
  have hd_pos : 1 ≤ Module.finrank K (L ⧸ LieAlgebra.center K L) := by omega
  have hmem : Module.finrank K (L ⧸ LieAlgebra.center K L) - 1 ∈
      Finset.Ico
        (Module.finrank K (centralizerElem K L x) - Module.finrank K (LieAlgebra.center K L))
        (Module.finrank K (L ⧸ LieAlgebra.center K L)) := by
    rw [Finset.mem_Ico]
    omega
  exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) hmem

private def zeroVec3 : Fin 3 → Bool := fun _ ↦ false

private abbrev NonzeroBool3 : Type := {c : Fin 3 → Bool // c ≠ zeroVec3}

private def pairMask3 (c₁ c₂ : Fin 3 → Bool) : Fin 3 → Bool :=
  ![xor (c₁ 0 && c₂ 1) (c₁ 1 && c₂ 0),
    xor (c₁ 0 && c₂ 2) (c₁ 2 && c₂ 0),
    xor (c₁ 1 && c₂ 2) (c₁ 2 && c₂ 1)]

private def xorVec3 (u v : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i ↦ xor (u i) (v i)

private lemma pairMask3_ne_zero_of_ne :
    ∀ c₁ c₂ : NonzeroBool3, c₁ ≠ c₂ → pairMask3 c₁.1 c₂.1 ≠ zeroVec3 := by
  decide

private lemma exists_subspace_contains_basis_masks :
    ∀ d₁ d₂ : NonzeroBool3, d₁ ≠ d₂ →
      ∃ c₀ : NonzeroBool3, ∀ i : Fin 3,
        let m := pairMask3 c₀.1 (fun j ↦ decide (j = i))
        m = zeroVec3 ∨ m = d₁.1 ∨ m = d₂.1 ∨ m = xorVec3 d₁.1 d₂.1 := by
  decide

private lemma card_pairMask3_eq :
    ∀ d₀ : NonzeroBool3,
      (Finset.univ.filter fun p : NonzeroBool3 × NonzeroBool3 ↦
        p.1 ≠ p.2 ∧ pairMask3 p.1.1 p.2.1 = d₀.1).card = 6 := by
  decide

private lemma card_distinct_boolVec3 :
    (Finset.univ.filter fun p : NonzeroBool3 × NonzeroBool3 ↦ p.1 ≠ p.2).card = 42 := by
  decide

private lemma eighteen_le_ncard_edgeSet_of_finrank_three_card_two [Finite K]
    [FiniteDimensional K L]
    (hq2 : Nat.card K = 2) (hd3 : Module.finrank K (L ⧸ LieAlgebra.center K L) = 3) :
    18 ≤ (nonCommutingGraph K L).edgeSet.ncard := by
  classical
  let : Fintype K := Fintype.ofFinite K
  have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
  have : Fintype (Projectivization K (L ⧸ LieAlgebra.center K L)) := Fintype.ofFinite _
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have hK_cases : ∀ α : K, α = 0 ∨ α = 1 := by
    intro α
    have hcard_pair : ({(0 : K), 1} : Finset K).card = 2 := Finset.card_pair h01
    have hcard_univ : (Finset.univ : Finset K).card = 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hq2]
    have heq : ({(0 : K), 1} : Finset K) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
    have hmem : α ∈ ({(0 : K), 1} : Finset K) := heq ▸ Finset.mem_univ α
    simpa using hmem
  have hK_two : (1 : K) + 1 = 0 := by
    rcases hK_cases (1 + 1) with h | h
    · exact h
    · exact absurd (add_right_cancel (h.trans (zero_add 1).symm)) h01.symm
  have hL_two : ∀ w : L, w + w = 0 := fun w ↦ by
    rw [← one_smul K w, ← add_smul, hK_two, zero_smul]
  let b : Module.Basis (Fin 3) K (L ⧸ LieAlgebra.center K L) :=
    Module.finBasisOfFinrankEq K (L ⧸ LieAlgebra.center K L) hd3
  obtain ⟨x, hx_mk⟩ := LieSubmodule.Quotient.surjective_mk' (LieAlgebra.center K L) (b 0)
  obtain ⟨y, hy_mk⟩ := LieSubmodule.Quotient.surjective_mk' (LieAlgebra.center K L) (b 1)
  obtain ⟨z, hz_mk⟩ := LieSubmodule.Quotient.surjective_mk' (LieAlgebra.center K L) (b 2)
  have hx_eq : centerQuotMk K L x = b 0 := hx_mk
  have hy_eq : centerQuotMk K L y = b 1 := hy_mk
  have hz_eq : centerQuotMk K L z = b 2 := hz_mk
  let liftB : (Fin 3 → Bool) → L := fun c ↦
    (if c 0 then x else 0) + (if c 1 then y else 0) + (if c 2 then z else 0)
  have hmk_liftB : ∀ c : Fin 3 → Bool,
      centerQuotMk K L (liftB c) =
        ∑ i : Fin 3, (if c i then (1 : K) else 0) • b i := by
    intro c
    rw [Fin.sum_univ_three]
    dsimp [liftB]
    rw [map_add, map_add, ← hx_eq, ← hy_eq, ← hz_eq]
    cases c 0 <;> cases c 1 <;> cases c 2 <;> simp
  have hlift_notZ : ∀ {c : Fin 3 → Bool}, c ≠ zeroVec3 → liftB c ∉ LieAlgebra.center K L := by
    intro c hc0 hcZ
    rw [← centerQuotMk_eq_zero_iff, hmk_liftB] at hcZ
    have hli := Fintype.linearIndependent_iff.mp b.linearIndependent _ hcZ
    apply hc0
    ext i
    have hi := hli i
    cases hci : c i
    · rfl
    · simp [hci] at hi
  let pt : NonzeroBool3 → Projectivization K (L ⧸ LieAlgebra.center K L) :=
    fun c ↦ nonCommutingVertex K L (liftB c.1) (hlift_notZ c.2)
  have hpt_inj : Function.Injective pt := by
    intro c₁ c₂ heq
    rw [nonCommutingVertex_eq_iff] at heq
    obtain ⟨u, hu⟩ := heq
    have hu1 : (u : K) = 1 := (hK_cases (u : K)).resolve_left u.ne_zero
    have hmk_eq : centerQuotMk K L (liftB c₁.1) = centerQuotMk K L (liftB c₂.1) := by
      rw [← centerQuotMk_eq_zero_iff, map_sub, map_smul, hu1, one_smul, sub_eq_zero] at hu
      exact hu
    rw [hmk_liftB, hmk_liftB] at hmk_eq
    apply Subtype.ext
    ext i
    have hi := congrArg (fun v ↦ b.repr v i) hmk_eq
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hi
    cases h1 : c₁.1 i <;> cases h2 : c₂.1 i <;> simp_all
  let a₁ : L := ⁅x, y⁆
  let a₂ : L := ⁅x, z⁆
  let a₃ : L := ⁅y, z⁆
  let comb : (Fin 3 → Bool) → L := fun d ↦
    (if d 0 then a₁ else 0) + (if d 1 then a₂ else 0) + (if d 2 then a₃ else 0)
  have hskew_eq : ∀ u v : L, ⁅u, v⁆ = ⁅v, u⁆ := by
    intro u v
    have h1 := hL_two ⁅v, u⁆
    have h2 : ⁅u, v⁆ + ⁅v, u⁆ = 0 := by rw [← lie_skew v u, add_neg_cancel]
    exact add_right_cancel (h2.trans h1.symm)
  have hbracket : ∀ c₁ c₂ : Fin 3 → Bool, ⁅liftB c₁, liftB c₂⁆ = comb (pairMask3 c₁ c₂) := by
    intro c₁ c₂
    have hyx : ⁅y, x⁆ = a₁ := hskew_eq y x
    have hzx : ⁅z, x⁆ = a₂ := hskew_eq z x
    have hzy : ⁅z, y⁆ = a₃ := hskew_eq z y
    have ht01 : ⁅if c₁ 0 then x else 0, if c₂ 1 then y else 0⁆ +
        ⁅if c₁ 1 then y else 0, if c₂ 0 then x else 0⁆ =
        if xor (c₁ 0 && c₂ 1) (c₁ 1 && c₂ 0) then a₁ else 0 := by
      cases c₁ 0 <;> cases c₂ 1 <;> cases c₁ 1 <;> cases c₂ 0 <;> simp [a₁, hyx, hL_two]
    have ht02 : ⁅if c₁ 0 then x else 0, if c₂ 2 then z else 0⁆ +
        ⁅if c₁ 2 then z else 0, if c₂ 0 then x else 0⁆ =
        if xor (c₁ 0 && c₂ 2) (c₁ 2 && c₂ 0) then a₂ else 0 := by
      cases c₁ 0 <;> cases c₂ 2 <;> cases c₁ 2 <;> cases c₂ 0 <;> simp [a₂, hzx, hL_two]
    have ht12 : ⁅if c₁ 1 then y else 0, if c₂ 2 then z else 0⁆ +
        ⁅if c₁ 2 then z else 0, if c₂ 1 then y else 0⁆ =
        if xor (c₁ 1 && c₂ 2) (c₁ 2 && c₂ 1) then a₃ else 0 := by
      cases c₁ 1 <;> cases c₂ 2 <;> cases c₁ 2 <;> cases c₂ 1 <;> simp [a₃, hzy, hL_two]
    have hd0 : ⁅if c₁ 0 then x else 0, if c₂ 0 then x else 0⁆ = 0 := by
      cases c₁ 0 <;> cases c₂ 0 <;> simp
    have hd1 : ⁅if c₁ 1 then y else 0, if c₂ 1 then y else 0⁆ = 0 := by
      cases c₁ 1 <;> cases c₂ 1 <;> simp
    have hd2 : ⁅if c₁ 2 then z else 0, if c₂ 2 then z else 0⁆ = 0 := by
      cases c₁ 2 <;> cases c₂ 2 <;> simp
    dsimp [liftB, comb, pairMask3]
    simp only [add_lie, lie_add, hd0, hd1, hd2]
    calc (0 + ⁅if c₁ 1 then y else 0, if c₂ 0 then x else 0⁆ +
            ⁅if c₁ 2 then z else 0, if c₂ 0 then x else 0⁆) +
          (⁅if c₁ 0 then x else 0, if c₂ 1 then y else 0⁆ + 0 +
            ⁅if c₁ 2 then z else 0, if c₂ 1 then y else 0⁆) +
          (⁅if c₁ 0 then x else 0, if c₂ 2 then z else 0⁆ +
            ⁅if c₁ 1 then y else 0, if c₂ 2 then z else 0⁆ + 0)
        = (⁅if c₁ 0 then x else 0, if c₂ 1 then y else 0⁆ +
            ⁅if c₁ 1 then y else 0, if c₂ 0 then x else 0⁆) +
          (⁅if c₁ 0 then x else 0, if c₂ 2 then z else 0⁆ +
            ⁅if c₁ 2 then z else 0, if c₂ 0 then x else 0⁆) +
          (⁅if c₁ 1 then y else 0, if c₂ 2 then z else 0⁆ +
            ⁅if c₁ 2 then z else 0, if c₂ 1 then y else 0⁆) := by abel
      _ = (if xor (c₁ 0 && c₂ 1) (c₁ 1 && c₂ 0) then a₁ else 0) +
          (if xor (c₁ 0 && c₂ 2) (c₁ 2 && c₂ 0) then a₂ else 0) +
          (if xor (c₁ 1 && c₂ 2) (c₁ 2 && c₂ 1) then a₃ else 0) := by
          rw [ht01, ht02, ht12]
  have hcomb_zero : comb zeroVec3 = 0 := by simp [comb, zeroVec3]
  have hcomb_xor : ∀ u v : Fin 3 → Bool, comb (xorVec3 u v) = comb u + comb v := by
    intro u v
    cases h0u : u 0 <;> cases h1u : u 1 <;> cases h2u : u 2 <;>
      cases h0v : v 0 <;> cases h1v : v 1 <;> cases h2v : v 2 <;>
      simp [comb, xorVec3, h0u, h1u, h2u, h0v, h1v, h2v, hL_two] <;>
      abel_nf <;>
      simp only [two_zsmul, hL_two, add_zero, zero_add]
  have hunique_zero : ∀ d₁ d₂ : NonzeroBool3, comb d₁.1 = 0 → comb d₂.1 = 0 → d₁ = d₂ := by
    intro d₁ d₂ hd₁ hd₂
    by_contra hne
    obtain ⟨c₀, hc₀⟩ := exists_subspace_contains_basis_masks d₁ d₂ hne
    have hcomb_basis : ∀ i : Fin 3, ⁅liftB c₀.1, liftB (fun j ↦ decide (j = i))⁆ = 0 := by
      intro i
      simp only [hbracket]
      rcases hc₀ i with hm | hm | hm | hm
      · rw [hm, hcomb_zero]
      · rw [hm, hd₁]
      · rw [hm, hd₂]
      · rw [hm, hcomb_xor, hd₁, hd₂, add_zero]
    have hx_id : liftB (fun j ↦ decide (j = 0)) = x := by simp [liftB]
    have hy_id : liftB (fun j ↦ decide (j = 1)) = y := by simp [liftB]
    have hz_id : liftB (fun j ↦ decide (j = 2)) = z := by simp [liftB]
    have hcx : ⁅liftB c₀.1, x⁆ = 0 := hx_id ▸ hcomb_basis 0
    have hcy : ⁅liftB c₀.1, y⁆ = 0 := hy_id ▸ hcomb_basis 1
    have hcz : ⁅liftB c₀.1, z⁆ = 0 := hz_id ▸ hcomb_basis 2
    apply hlift_notZ c₀.2
    rw [mem_center_iff]
    intro w
    let r := b.repr (centerQuotMk K L w)
    have hw_sub : w - (r 0 • x + r 1 • y + r 2 • z) ∈ LieAlgebra.center K L := by
      rw [← centerQuotMk_eq_zero_iff, map_sub, map_add, map_add, map_smul, map_smul, map_smul,
        hx_eq, hy_eq, hz_eq]
      have hsum := b.sum_repr (centerQuotMk K L w)
      rw [Fin.sum_univ_three] at hsum
      simpa [r] using sub_eq_zero.mpr hsum.symm
    set rw_el := r 0 • x + r 1 • y + r 2 • z
    set zw_el := w - rw_el
    have hw_eq : w = rw_el + zw_el := (add_sub_cancel rw_el w).symm
    have hczw : ⁅liftB c₀.1, zw_el⁆ = 0 := by
      rw [← lie_skew, (mem_center_iff K L).mp hw_sub (liftB c₀.1), neg_zero]
    rw [hw_eq, lie_add, hczw, add_zero]
    simp [rw_el, lie_add, lie_smul, hcx, hcy, hcz]
  let allPairs := Finset.univ.filter fun p : NonzeroBool3 × NonzeroBool3 ↦ p.1 ≠ p.2
  let badPairs := allPairs.filter fun p ↦ comb (pairMask3 p.1.1 p.2.1) = 0
  let goodPairs := allPairs.filter fun p ↦ comb (pairMask3 p.1.1 p.2.1) ≠ 0
  have hbad_le : badPairs.card ≤ 6 := by
    by_cases hex : ∃ d₀ : NonzeroBool3, comb d₀.1 = 0
    · obtain ⟨d₀, hd₀⟩ := hex
      have hsub : badPairs ⊆
          Finset.univ.filter fun p : NonzeroBool3 × NonzeroBool3 ↦
            p.1 ≠ p.2 ∧ pairMask3 p.1.1 p.2.1 = d₀.1 := by
        intro p hp
        simp only [badPairs, allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨hp.1, ?_⟩
        have hm_ne := pairMask3_ne_zero_of_ne p.1 p.2 hp.1
        exact congrArg Subtype.val (hunique_zero ⟨pairMask3 p.1.1 p.2.1, hm_ne⟩ d₀ hp.2 hd₀)
      exact (Finset.card_le_card hsub).trans (le_of_eq (card_pairMask3_eq d₀))
    · push Not at hex
      have hempty : badPairs = ∅ := by
        ext p
        simp only [badPairs, allPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hne hc0
        exact hex ⟨pairMask3 p.1.1 p.2.1, pairMask3_ne_zero_of_ne p.1 p.2 hne⟩ hc0
      simp [hempty]
  have hgood_ge : 36 ≤ goodPairs.card := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := allPairs) (p := fun p ↦ comb (pairMask3 p.1.1 p.2.1) = 0)
    have hall : allPairs.card = 42 := card_distinct_boolVec3
    change badPairs.card + goodPairs.card = allPairs.card at hsum
    omega
  let adjPairs := Finset.univ.filter
    fun q : Projectivization K (L ⧸ LieAlgebra.center K L) ×
      Projectivization K (L ⧸ LieAlgebra.center K L) ↦ (nonCommutingGraph K L).Adj q.1 q.2
  have hgood_le_adj : goodPairs.card ≤ adjPairs.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (pt p.1, pt p.2)) ?_ ?_
    · intro p hp
      simp only [goodPairs, allPairs, adjPairs, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      dsimp [pt]
      rw [nonCommutingGraph_adj_vertex, hbracket]
      exact hp.2
    · intro p₁ _ p₂ _ heq
      rw [Prod.mk.injEq] at heq
      exact Prod.ext (hpt_inj heq.1) (hpt_inj heq.2)
  have hadj_eq : adjPairs.card = 2 * (nonCommutingGraph K L).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp only [adjPairs, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset,
      Set.toFinset_card, Fintype.card_subtype, Finset.card_filter]
    simp only [SimpleGraph.mem_neighborSet]
  rw [← Set.ncard_coe_finset (s := (nonCommutingGraph K L).edgeFinset),
    SimpleGraph.coe_edgeFinset] at hadj_eq
  omega

end PlanarStructuralLemmas

section Theorem26

variable (K : Type*) (L : Type*) [Field K] [Finite K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

/-- **Theorem 2.6 (`\label{planar}`, dimension-field criterion)**: for a finite-dimensional
non-abelian Lie algebra $L$ over a finite field $K$, the non-commuting graph $\Gamma_L$ is
topologically planar if and only if $\dim_K(L / Z(L)) = 2$ and $|K| \in \{2, 3\}$. -/
theorem isTopologicallyPlanar_nonCommutingGraph_iff_finrank_and_card (hna : ¬ IsLieAbelian L) :
    (nonCommutingGraph K L).IsTopologicallyPlanar ↔
      Module.finrank K (L ⧸ LieAlgebra.center K L) = 2 ∧
        (Nat.card K = 2 ∨ Nat.card K = 3) := by
  classical
  have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
  have : Fintype (Projectivization K (L ⧸ LieAlgebra.center K L)) := Fintype.ofFinite _
  set d := Module.finrank K (L ⧸ LieAlgebra.center K L)
  set q := Nat.card K
  have hd_ge2 : 2 ≤ d := two_le_finrank_quotient_center K L hna
  have hq_ge2 : 2 ≤ q := Finite.one_lt_card
  have hcardV : Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) =
      ∑ i ∈ Finset.range d, q ^ i :=
    Projectivization.card_of_finrank (k := K) (V := L ⧸ LieAlgebra.center K L) rfl
  constructor
  · intro hplanar
    have hV_ge3 : 3 ≤ Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) := by
      rw [hcardV]
      calc 3 ≤ 1 + q := by omega
        _ = ∑ i ∈ Finset.range 2, q ^ i := by simp [Finset.sum_range_succ]
        _ ≤ ∑ i ∈ Finset.range d, q ^ i := Finset.sum_le_sum_of_subset (Finset.range_mono hd_ge2)
    have heuler : (nonCommutingGraph K L).edgeSet.ncard + 6 ≤
        3 * Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) :=
      (hplanar.euler_edge_bounds).1 hV_ge3
    have hdeg_sum :
        Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) * q ^ (d - 1) ≤
          2 * (nonCommutingGraph K L).edgeSet.ncard := by
      have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges (G := nonCommutingGraph K L)
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hhs
      have hle_sum :
          ∑ _u : Projectivization K (L ⧸ LieAlgebra.center K L), q ^ (d - 1) ≤
            ∑ u : Projectivization K (L ⧸ LieAlgebra.center K L),
              (nonCommutingGraph K L).degree u :=
        Finset.sum_le_sum fun u _ ↦ pow_finrank_sub_one_le_degree_nonCommutingVertex K L u
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, hhs]
        at hle_sum
      exact hle_sum
    by_cases hd2 : d = 2
    · refine ⟨hd2, ?_⟩
      by_contra hq_not
      have hq_ge4 : 4 ≤ q := by omega
      have hV_eq : Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) = 1 + q := by
        rw [hcardV, hd2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      have hV_ge5 : 5 ≤ Fintype.card (Projectivization K (L ⧸ LieAlgebra.center K L)) := by
        rw [← Nat.card_eq_fintype_card]; omega
      let emb : Fin 5 ↪ Projectivization K (L ⧸ LieAlgebra.center K L) :=
        ⟨fun i ↦ (Fintype.equivFin _).symm ⟨i.1, by omega⟩, fun i j hij ↦ by
          have := (Fintype.equivFin _).symm.injective hij
          exact Fin.ext (Fin.mk.inj this)⟩
      have htop : nonCommutingGraph K L = ⊤ :=
        nonCommutingGraph_eq_top_of_finrank_eq_two K L hna hd2
      let f : Copy (completeGraph (Fin 5)) (nonCommutingGraph K L) :=
        ⟨⟨emb, fun h ↦ by rw [htop]; exact emb.injective.ne h⟩, emb.injective⟩
      exact SimpleGraph.not_isTopologicallyPlanar_completeGraph_fin5
        (f.isTopologicallyPlanar hplanar)
    · exfalso
      have hd_ge3 : 3 ≤ d := by omega
      by_cases hq2 : q = 2
      · by_cases hd3 : d = 3
        · have hV_eq : Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) = 7 := by
            rw [hcardV, hd3, hq2]
            decide
          have hE18 := eighteen_le_ncard_edgeSet_of_finrank_three_card_two K L hq2 hd3
          omega
        · have hd_ge4 : 4 ≤ d := by omega
          have hV_ge15 : 15 ≤ Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) := by
            rw [hcardV, hq2]
            calc 15 = ∑ i ∈ Finset.range 4, 2 ^ i := by decide
              _ ≤ ∑ i ∈ Finset.range d, 2 ^ i :=
                Finset.sum_le_sum_of_subset (Finset.range_mono hd_ge4)
          have hpow8 : 8 ≤ q ^ (d - 1) := by
            rw [hq2]
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hmul :
              Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) * 8 ≤
                Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) * q ^ (d - 1) :=
            Nat.mul_le_mul_left _ hpow8
          omega
      · have hq_ge3 : 3 ≤ q := by omega
        have hV_ge13 : 13 ≤ Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) := by
          rw [hcardV]
          have hsub : ∑ i ∈ Finset.range 3, q ^ i ≤ ∑ i ∈ Finset.range d, q ^ i :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hd_ge3)
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
            pow_zero, pow_one] at hsub
          have hq2_ge9 : 9 ≤ q ^ 2 := by nlinarith
          omega
        have hpow9 : 9 ≤ q ^ (d - 1) := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge3 2
            _ ≤ q ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul :
            Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) * 9 ≤
              Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) * q ^ (d - 1) :=
          Nat.mul_le_mul_left _ hpow9
        omega
  · rintro ⟨hd2, hq23⟩
    have hV_le4 : Fintype.card (Projectivization K (L ⧸ LieAlgebra.center K L)) ≤ 4 := by
      rw [← Nat.card_eq_fintype_card, hcardV, hd2, Finset.sum_range_succ, Finset.sum_range_one]
      rcases hq23 with hq | hq <;> simp [hq]
    let emb : Projectivization K (L ⧸ LieAlgebra.center K L) ↪ Fin 4 :=
      ⟨fun u ↦ ⟨(Fintype.equivFin _ u).1, by omega⟩, fun u v huv ↦
        (Fintype.equivFin _).injective (Fin.ext (Fin.mk.inj huv))⟩
    let f : Copy (nonCommutingGraph K L) (completeGraph (Fin 4)) :=
      ⟨⟨emb, fun hab ↦ emb.injective.ne hab.ne⟩, emb.injective⟩
    exact f.isTopologicallyPlanar isTopologicallyPlanar_completeGraph_fin4

/-- **Theorem 2.6**: for a finite-dimensional non-abelian Lie algebra $L$ over
a finite field $K$, $\Gamma_L$ is topologically planar if and only if either:
1. $L$ is $2$-step nilpotent with abelian $2$-dimensional $L / Z(L)$ and $|K| \in \{2, 3\}$, or
2. $L / Z(L)$ is non-abelian $2$-dimensional and $|K| \in \{2, 3\}$. -/
theorem isTopologicallyPlanar_nonCommutingGraph_iff (hna : ¬ IsLieAbelian L) :
    (nonCommutingGraph K L).IsTopologicallyPlanar ↔
      (IsTwoStepNilpotent K L ∧ IsLieAbelian (L ⧸ LieAlgebra.center K L) ∧
        Module.finrank K (L ⧸ LieAlgebra.center K L) = 2 ∧
        (Nat.card K = 2 ∨ Nat.card K = 3)) ∨
      (¬ IsLieAbelian (L ⧸ LieAlgebra.center K L) ∧
        Module.finrank K (L ⧸ LieAlgebra.center K L) = 2 ∧
        (Nat.card K = 2 ∨ Nat.card K = 3)) := by
  rw [isTopologicallyPlanar_nonCommutingGraph_iff_finrank_and_card K L hna]
  constructor
  · rintro ⟨hd2, hq⟩
    by_cases habQ : IsLieAbelian (L ⧸ LieAlgebra.center K L)
    · exact Or.inl ⟨isTwoStepNilpotent_of_isLieAbelian_quotient_center K L hna habQ, habQ, hd2, hq⟩
    · exact Or.inr ⟨habQ, hd2, hq⟩
  · rintro (⟨_, _, hd2, hq⟩ | ⟨_, hd2, hq⟩) <;> exact ⟨hd2, hq⟩

end Theorem26

section Example32AndTheorem33

/-- The $3$-dimensional Heisenberg Lie algebra $L_1$ over $\mathbb{F}_2$ from Example 3.2,
with basis $\{x, y, z\}$ and nonzero bracket $[x, y] = z$. -/
abbrev Example32Lie1 : Type := TauCeti.heisenberg (ZMod 2)

/-- The $3$-dimensional non-nilpotent Lie algebra $L_2 = \mathfrak{b}_2(\mathbb{F}_2)$
(`TauCeti.upperTriangular (ZMod 2) (Fin 2)`) from Example 3.2, with basis
$\{a = E_{01}, b = E_{00}, c = I_2\}$ and nonzero bracket $[b, a] = [a, b] = a$. -/
abbrev Example32Lie2 : Type := TauCeti.upperTriangular (ZMod 2) (Fin 2)

/-- Basis vector $a = E_{01}$ of `Example32Lie2`. -/
def example32Lie2A : Example32Lie2 :=
  ⟨Matrix.single 0 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩

/-- Basis vector $b = E_{00}$ of `Example32Lie2`. -/
def example32Lie2B : Example32Lie2 :=
  ⟨Matrix.single 0 0 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩

/-- Central basis vector $c = I_2$ of `Example32Lie2`. -/
def example32Lie2C : Example32Lie2 :=
  ⟨1, TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
    have hne : i ≠ j := ne_of_gt hij
    simp [hne]⟩

private noncomputable def example32Lie2EquivFun : Example32Lie2 ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun u := ![u.1 0 1, u.1 0 0, u.1 1 1]
  invFun v :=
    ⟨v 0 • Matrix.single 0 1 1 + v 1 • Matrix.single 0 0 1 + v 2 • Matrix.single 1 1 1, by
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (TauCeti.single_mem_upperTriangular (by decide) 1)
      · exact Submodule.smul_mem _ _ (TauCeti.single_mem_upperTriangular (by decide) 1)
      · exact Submodule.smul_mem _ _ (TauCeti.single_mem_upperTriangular (by decide) 1)⟩
  left_inv u := by
    ext i j
    have hu := TauCeti.mem_upperTriangular_iff.mp u.2 i j
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.single]
  right_inv v := by
    ext i
    fin_cases i <;> simp [Matrix.single]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' r u := by
    ext i
    fin_cases i <;> simp

private lemma lie_example32Lie2B_example32Lie2A :
    ⁅example32Lie2B, example32Lie2A⁆ = example32Lie2A := by
  ext i j
  change (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) *
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2) -
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2) *
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2)) i j =
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2) i j
  fin_cases i <;> fin_cases j <;> decide

private lemma example32Lie2C_mem_center :
    example32Lie2C ∈ LieAlgebra.center (ZMod 2) Example32Lie2 := by
  rw [mem_center_iff]
  intro u
  ext i j
  change ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) * u.1 -
    u.1 * (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) i j =
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j
  simp

private lemma finrank_example32Lie2 : Module.finrank (ZMod 2) Example32Lie2 = 3 := by
  rw [example32Lie2EquivFun.finrank_eq, Module.finrank_fin_fun]

private lemma not_isLieAbelian_example32Lie2 : ¬ IsLieAbelian Example32Lie2 := by
  intro hab
  have h0 : ⁅example32Lie2B, example32Lie2A⁆ = 0 := hab.trivial _ _
  rw [lie_example32Lie2B_example32Lie2A] at h0
  have hc0 := congrArg (fun u : Example32Lie2 ↦ u.1 0 1) h0
  change (1 : ZMod 2) = 0 at hc0
  exact absurd hc0 (by decide)

private lemma finrank_quotient_center_example32Lie2 :
    Module.finrank (ZMod 2) (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2) = 2 := by
  have h2 := two_le_finrank_quotient_center (ZMod 2) Example32Lie2 not_isLieAbelian_example32Lie2
  have hZ_pos : 1 ≤ Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) Example32Lie2) := by
    change 1 ≤ Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) Example32Lie2).toSubmodule
    rw [Submodule.one_le_finrank_iff]
    intro hbot
    have hmem : example32Lie2C ∈ (⊥ : Submodule (ZMod 2) Example32Lie2) :=
      hbot ▸ example32Lie2C_mem_center
    rw [Submodule.mem_bot] at hmem
    have hc0 := congrArg (fun u : Example32Lie2 ↦ u.1 0 0) hmem
    change (1 : ZMod 2) = 0 at hc0
    exact absurd hc0 (by decide)
  have hsum :=
    Submodule.finrank_quotient_add_finrank (LieAlgebra.center (ZMod 2) Example32Lie2).toSubmodule
  change Module.finrank (ZMod 2) (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2) +
    Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) Example32Lie2) =
    Module.finrank (ZMod 2) Example32Lie2 at hsum
  have hfin3 := finrank_example32Lie2
  omega

private lemma finrank_quotient_center_example32Lie1 :
    Module.finrank (ZMod 2) (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1) = 2 := by
  have hna : ¬ IsLieAbelian Example32Lie1 := TauCeti.not_isLieAbelian_heisenberg (ZMod 2)
  have h2 := two_le_finrank_quotient_center (ZMod 2) Example32Lie1 hna
  have hZ_pos : 1 ≤ Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) Example32Lie1) := by
    change 1 ≤ Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) Example32Lie1).toSubmodule
    rw [Submodule.one_le_finrank_iff]
    intro hbot
    have hz_mem : TauCeti.heisenbergZ (ZMod 2) ∈ LieAlgebra.center (ZMod 2) Example32Lie1 := by
      rw [mem_center_iff]
      exact TauCeti.heisenbergZ_lie
    have hmem : TauCeti.heisenbergZ (ZMod 2) ∈ (⊥ : Submodule (ZMod 2) Example32Lie1) :=
      hbot ▸ hz_mem
    rw [Submodule.mem_bot] at hmem
    exact TauCeti.heisenbergZ_ne_zero hmem
  have hsum :=
    Submodule.finrank_quotient_add_finrank (LieAlgebra.center (ZMod 2) Example32Lie1).toSubmodule
  change Module.finrank (ZMod 2) (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1) +
    Module.finrank (ZMod 2) (LieAlgebra.center (ZMod 2) Example32Lie1) =
    Module.finrank (ZMod 2) Example32Lie1 at hsum
  have hfin3 : Module.finrank (ZMod 2) Example32Lie1 = 3 := TauCeti.finrank_heisenberg (ZMod 2)
  omega

/-- **Example 3.2 (Graph Isomorphism)**: $\Gamma_{L_1} \cong \Gamma_{L_2}$ (both are isomorphic
to $K_3$). -/
theorem example32_nonCommutingGraph_iso :
    Nonempty (nonCommutingGraph (ZMod 2) Example32Lie1 ≃g
      nonCommutingGraph (ZMod 2) Example32Lie2) := by
  classical
  have hfin1 : Finite (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1) :=
    Module.finite_of_finite (ZMod 2)
  have hfin2 : Finite (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2) :=
    Module.finite_of_finite (ZMod 2)
  let : Fintype (Projectivization (ZMod 2)
      (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1)) := Fintype.ofFinite _
  let : Fintype (Projectivization (ZMod 2)
      (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2)) := Fintype.ofFinite _
  have hc1 : Fintype.card (Projectivization (ZMod 2)
      (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1)) = 3 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank (k := ZMod 2)
        (V := Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1) rfl,
      finrank_quotient_center_example32Lie1, Nat.card_zmod]
    decide
  have hc2 : Fintype.card (Projectivization (ZMod 2)
      (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2)) = 3 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank (k := ZMod 2)
        (V := Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2) rfl,
      finrank_quotient_center_example32Lie2, Nat.card_zmod]
    decide
  have htop1 : nonCommutingGraph (ZMod 2) Example32Lie1 = ⊤ :=
    nonCommutingGraph_eq_top_of_finrank_eq_two (ZMod 2) Example32Lie1
      (TauCeti.not_isLieAbelian_heisenberg (ZMod 2)) finrank_quotient_center_example32Lie1
  have htop2 : nonCommutingGraph (ZMod 2) Example32Lie2 = ⊤ :=
    nonCommutingGraph_eq_top_of_finrank_eq_two (ZMod 2) Example32Lie2
      not_isLieAbelian_example32Lie2 finrank_quotient_center_example32Lie2
  let eqv : Projectivization (ZMod 2)
      (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1) ≃
      Projectivization (ZMod 2)
      (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2) :=
    (Fintype.equivFinOfCardEq hc1).trans (Fintype.equivFinOfCardEq hc2).symm
  refine ⟨⟨eqv, ?_⟩⟩
  intro u v
  rw [htop1, htop2, SimpleGraph.top_adj, SimpleGraph.top_adj]
  exact eqv.injective.ne_iff

/-- **Example 3.2 ($2$-regularity on $3$ vertices)**: both $\Gamma_{L_1}$ and $\Gamma_{L_2}$ are
$2$-regular graphs on $3$ vertices (correcting the paper's parenthetical slip "$4$-regular graphs
on $6$ vertices"). -/
theorem example32_isRegularOfDegree_two :
    ∃ (instL1 : (nonCommutingGraph (ZMod 2) Example32Lie1).LocallyFinite)
      (instL2 : (nonCommutingGraph (ZMod 2) Example32Lie2).LocallyFinite),
      (@SimpleGraph.IsRegularOfDegree _ (nonCommutingGraph (ZMod 2) Example32Lie1) instL1 2) ∧
      (@SimpleGraph.IsRegularOfDegree _ (nonCommutingGraph (ZMod 2) Example32Lie2) instL2 2) := by
  classical
  have hfin1 : Finite (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1) :=
    Module.finite_of_finite (ZMod 2)
  have hfin2 : Finite (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2) :=
    Module.finite_of_finite (ZMod 2)
  let instF1 : Fintype (Projectivization (ZMod 2)
      (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1)) := Fintype.ofFinite _
  let instF2 : Fintype (Projectivization (ZMod 2)
      (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2)) := Fintype.ofFinite _
  let instL1 : (nonCommutingGraph (ZMod 2) Example32Lie1).LocallyFinite :=
    fun u ↦ inferInstance
  let instL2 : (nonCommutingGraph (ZMod 2) Example32Lie2).LocallyFinite :=
    fun u ↦ inferInstance
  have hc1 : @Fintype.card _ instF1 = 3 := by
    rw [← @Nat.card_eq_fintype_card _ instF1,
      Projectivization.card_of_finrank (k := ZMod 2)
        (V := Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1) rfl,
      finrank_quotient_center_example32Lie1, Nat.card_zmod]
    decide
  have hc2 : @Fintype.card _ instF2 = 3 := by
    rw [← @Nat.card_eq_fintype_card _ instF2,
      Projectivization.card_of_finrank (k := ZMod 2)
        (V := Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2) rfl,
      finrank_quotient_center_example32Lie2, Nat.card_zmod]
    decide
  have htop1 : nonCommutingGraph (ZMod 2) Example32Lie1 = ⊤ :=
    nonCommutingGraph_eq_top_of_finrank_eq_two (ZMod 2) Example32Lie1
      (TauCeti.not_isLieAbelian_heisenberg (ZMod 2)) finrank_quotient_center_example32Lie1
  have htop2 : nonCommutingGraph (ZMod 2) Example32Lie2 = ⊤ :=
    nonCommutingGraph_eq_top_of_finrank_eq_two (ZMod 2) Example32Lie2
      not_isLieAbelian_example32Lie2 finrank_quotient_center_example32Lie2
  refine ⟨instL1, instL2, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hset : @SimpleGraph.neighborFinset _ (nonCommutingGraph (ZMod 2) Example32Lie1) u
        (instL1 u) = (@Finset.univ _ instF1).erase u := by
      ext v
      simp [htop1, eq_comm]
    rw [← @SimpleGraph.card_neighborFinset_eq_degree _ _ u (instL1 u), hset,
      Finset.card_erase_of_mem (Finset.mem_univ _), @Finset.card_univ _ instF1, hc1]
  · have hset : @SimpleGraph.neighborFinset _ (nonCommutingGraph (ZMod 2) Example32Lie2) u
        (instL2 u) = (@Finset.univ _ instF2).erase u := by
      ext v
      simp [htop2, eq_comm]
    rw [← @SimpleGraph.card_neighborFinset_eq_degree _ _ u (instL2 u), hset,
      Finset.card_erase_of_mem (Finset.mem_univ _), @Finset.card_univ _ instF2, hc2]

/-- **Example 3.2 (Counterexample to "4-regular graphs on 6 vertices")**: both $\Gamma_{L_1}$
and $\Gamma_{L_2}$ have vertex set of cardinality $3$ (not $6$) and neither is $4$-regular. -/
theorem example32_card_eq_three_and_not_isRegularOfDegree_four :
    Nat.card (Projectivization (ZMod 2)
        (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1)) = 3 ∧
      Nat.card (Projectivization (ZMod 2)
        (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2)) = 3 ∧
      (∀ instL1 : (nonCommutingGraph (ZMod 2) Example32Lie1).LocallyFinite,
        ¬ @SimpleGraph.IsRegularOfDegree _ (nonCommutingGraph (ZMod 2) Example32Lie1)
          instL1 4) ∧
      (∀ instL2 : (nonCommutingGraph (ZMod 2) Example32Lie2).LocallyFinite,
        ¬ @SimpleGraph.IsRegularOfDegree _ (nonCommutingGraph (ZMod 2) Example32Lie2)
          instL2 4) := by
  have hc1 : Nat.card (Projectivization (ZMod 2)
      (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1)) = 3 := by
    rw [Projectivization.card_of_finrank (k := ZMod 2)
      (V := Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1) rfl,
      finrank_quotient_center_example32Lie1, Nat.card_zmod]
    decide
  have hc2 : Nat.card (Projectivization (ZMod 2)
      (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2)) = 3 := by
    rw [Projectivization.card_of_finrank (k := ZMod 2)
      (V := Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2) rfl,
      finrank_quotient_center_example32Lie2, Nat.card_zmod]
    decide
  obtain ⟨inst1, inst2, hreg1, hreg2⟩ := example32_isRegularOfDegree_two
  refine ⟨hc1, hc2, fun instL1 h4 ↦ ?_, fun instL2 h4 ↦ ?_⟩
  · have hne : Nonempty (Projectivization (ZMod 2)
        (Example32Lie1 ⧸ LieAlgebra.center (ZMod 2) Example32Lie1)) :=
      (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨u⟩ := hne
    have d2 := hreg1 u
    have d4 := h4 u
    have hcard : @SimpleGraph.degree _ (nonCommutingGraph (ZMod 2) Example32Lie1) u (inst1 u) =
        @SimpleGraph.degree _ (nonCommutingGraph (ZMod 2) Example32Lie1) u (instL1 u) := by
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
        Fintype.card_eq_nat_card]
    omega
  · have hne : Nonempty (Projectivization (ZMod 2)
        (Example32Lie2 ⧸ LieAlgebra.center (ZMod 2) Example32Lie2)) :=
      (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨u⟩ := hne
    have d2 := hreg2 u
    have d4 := h4 u
    have hcard : @SimpleGraph.degree _ (nonCommutingGraph (ZMod 2) Example32Lie2) u (inst2 u) =
        @SimpleGraph.degree _ (nonCommutingGraph (ZMod 2) Example32Lie2) u (instL2 u) := by
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
        Fintype.card_eq_nat_card]
    omega

/-- **Example 3.2 (Nilpotency of $L_1$)**: the Heisenberg Lie algebra $L_1$ over $\mathbb{F}_2$
is nilpotent. -/
theorem example32_isNilpotent_lie1 :
    LieModule.IsNilpotent Example32Lie1 Example32Lie1 :=
  TauCeti.instIsNilpotentHeisenberg (ZMod 2)

/-- **Example 3.2 (Non-nilpotency of $L_2$)**: $L_2$ is not nilpotent because $[b, a] = a$
keeps $a$ in every term of the lower central series. -/
theorem example32_not_isNilpotent_lie2 :
    ¬ LieModule.IsNilpotent Example32Lie2 Example32Lie2 := by
  rw [LieModule.isNilpotent_iff (R := ZMod 2)]
  rintro ⟨k, hk⟩
  have hmem : ∀ m : ℕ, example32Lie2A ∈
      LieModule.lowerCentralSeries (ZMod 2) Example32Lie2 Example32Lie2 m := by
    intro m
    induction m with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero]
      trivial
    | succ m ih =>
      rw [LieModule.lowerCentralSeries_succ, ← lie_example32Lie2B_example32Lie2A]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ih
  have ha0 : example32Lie2A = 0 := by
    have := hmem k
    rw [hk, LieSubmodule.mem_bot] at this
    exact this
  have hc0 := congrArg (fun u : Example32Lie2 ↦ u.1 0 1) ha0
  change (1 : ZMod 2) = 0 at hc0
  exact absurd hc0 (by decide)

/-- **Example 3.2 (Non-isomorphism of Lie algebras)**: $L_1$ and $L_2$ are not isomorphic as Lie
algebras over $\mathbb{F}_2$. -/
theorem example32_isEmpty_lieEquiv :
    IsEmpty (Example32Lie1 ≃ₗ⁅ZMod 2⁆ Example32Lie2) := by
  refine ⟨fun e ↦ example32_not_isNilpotent_lie2 ?_⟩
  exact (Equiv.lieModule_isNilpotent_iff e e.toLinearEquiv
    fun x m ↦ (e.map_lie x m).symm).mp example32_isNilpotent_lie1

/-- **Theorem 3.3**: if $L$ is a finite-dimensional non-abelian Lie algebra over a finite field
$K_1$ with $|K_1| \in \{2, 3\}$ satisfying either (A) $L$ is $2$-step nilpotent with abelian
$2$-dimensional $L / Z(L)$ or (B) $L / Z(L)$ is non-abelian $2$-dimensional, and $\mathfrak{g}$ is a
finite-dimensional non-abelian Lie algebra over an arbitrary field $K_2$ with
$\Gamma_L \cong \Gamma_{\mathfrak{g}}$, then $K_2$ is finite with $|K_2| \in \{2, 3\}$ and
$\mathfrak{g}$ also satisfies (A) or (B). -/
theorem iso_nonCommutingGraph_planar_dichotomy
    {K₁ K₂ : Type*} {L 𝔤 : Type*}
    [Field K₁] [Finite K₁] [LieRing L] [LieAlgebra K₁ L] [FiniteDimensional K₁ L]
    [Field K₂] [LieRing 𝔤] [LieAlgebra K₂ 𝔤] [FiniteDimensional K₂ 𝔤]
    (hnaL : ¬ IsLieAbelian L) (hnaG : ¬ IsLieAbelian 𝔤)
    (hL : (IsTwoStepNilpotent K₁ L ∧ IsLieAbelian (L ⧸ LieAlgebra.center K₁ L) ∧
            Module.finrank K₁ (L ⧸ LieAlgebra.center K₁ L) = 2 ∧
            (Nat.card K₁ = 2 ∨ Nat.card K₁ = 3)) ∨
          (¬ IsLieAbelian (L ⧸ LieAlgebra.center K₁ L) ∧
            Module.finrank K₁ (L ⧸ LieAlgebra.center K₁ L) = 2 ∧
            (Nat.card K₁ = 2 ∨ Nat.card K₁ = 3)))
    (e : nonCommutingGraph K₁ L ≃g nonCommutingGraph K₂ 𝔤) :
    (IsTwoStepNilpotent K₂ 𝔤 ∧ IsLieAbelian (𝔤 ⧸ LieAlgebra.center K₂ 𝔤) ∧
      Module.finrank K₂ (𝔤 ⧸ LieAlgebra.center K₂ 𝔤) = 2 ∧
      (Nat.card K₂ = 2 ∨ Nat.card K₂ = 3)) ∨
    (¬ IsLieAbelian (𝔤 ⧸ LieAlgebra.center K₂ 𝔤) ∧
      Module.finrank K₂ (𝔤 ⧸ LieAlgebra.center K₂ 𝔤) = 2 ∧
      (Nat.card K₂ = 2 ∨ Nat.card K₂ = 3)) := by
  have : Finite (L ⧸ LieAlgebra.center K₁ L) := Module.finite_of_finite K₁
  have hfin_L : Finite (Projectivization K₁ (L ⧸ LieAlgebra.center K₁ L)) := inferInstance
  have hfin_G : Finite (Projectivization K₂ (𝔤 ⧸ LieAlgebra.center K₂ 𝔤)) :=
    Finite.of_equiv _ e.toEquiv
  have htwo := two_le_finrank_quotient_center K₂ 𝔤 hnaG
  have hfinK₂ : Finite K₂ := by
    rcases (finite_nonCommutingGraph_iff K₂ 𝔤 hnaG).mp hfin_G with h1 | hfinK
    · omega
    · exact hfinK
  have hplanarL : (nonCommutingGraph K₁ L).IsTopologicallyPlanar :=
    (isTopologicallyPlanar_nonCommutingGraph_iff K₁ L hnaL).mpr hL
  have hplanarG : (nonCommutingGraph K₂ 𝔤).IsTopologicallyPlanar :=
    (e.isTopologicallyPlanar_iff).mp hplanarL
  exact (@isTopologicallyPlanar_nonCommutingGraph_iff K₂ 𝔤 _ hfinK₂ _ _ _ hnaG).mp hplanarG

/-- **Theorem 3.3 (Structural dichotomy form)**: under the hypotheses of Theorem 3.3,
$\mathfrak{g}$ satisfies either (A) $2$-step nilpotent with abelian $2$-dimensional
$\mathfrak{g} / Z(\mathfrak{g})$ or (B) non-abelian $2$-dimensional
$\mathfrak{g} / Z(\mathfrak{g})$. -/
theorem iso_nonCommutingGraph_planar_dichotomy'
    {K₁ K₂ : Type*} {L 𝔤 : Type*}
    [Field K₁] [Finite K₁] [LieRing L] [LieAlgebra K₁ L] [FiniteDimensional K₁ L]
    [Field K₂] [LieRing 𝔤] [LieAlgebra K₂ 𝔤] [FiniteDimensional K₂ 𝔤]
    (hnaL : ¬ IsLieAbelian L) (hnaG : ¬ IsLieAbelian 𝔤)
    (hL : (IsTwoStepNilpotent K₁ L ∧ IsLieAbelian (L ⧸ LieAlgebra.center K₁ L) ∧
            Module.finrank K₁ (L ⧸ LieAlgebra.center K₁ L) = 2 ∧
            (Nat.card K₁ = 2 ∨ Nat.card K₁ = 3)) ∨
          (¬ IsLieAbelian (L ⧸ LieAlgebra.center K₁ L) ∧
            Module.finrank K₁ (L ⧸ LieAlgebra.center K₁ L) = 2 ∧
            (Nat.card K₁ = 2 ∨ Nat.card K₁ = 3)))
    (e : nonCommutingGraph K₁ L ≃g nonCommutingGraph K₂ 𝔤) :
    (IsTwoStepNilpotent K₂ 𝔤 ∧ IsLieAbelian (𝔤 ⧸ LieAlgebra.center K₂ 𝔤) ∧
      Module.finrank K₂ (𝔤 ⧸ LieAlgebra.center K₂ 𝔤) = 2) ∨
    (¬ IsLieAbelian (𝔤 ⧸ LieAlgebra.center K₂ 𝔤) ∧
      Module.finrank K₂ (𝔤 ⧸ LieAlgebra.center K₂ 𝔤) = 2) := by
  rcases iso_nonCommutingGraph_planar_dichotomy hnaL hnaG hL e with
    ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2⟩

end Example32AndTheorem33

end Papers.arxiv_2505_00726

end
