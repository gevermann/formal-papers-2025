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

public import PaperLib.Data.Finset.KoszulSign
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Fragment
import PaperLib.RingTheory.GradedResolution.MinimalResolution
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Graded Edge-Ring Betti Numbers and Koszul Linear-Strand Exactness

This module establishes the graded edge-ring object, lower-strand vanishing, and Koszul-exactness
characterization of Betti numbers used in Hà–Hibi, "Vertex connectivity of chordal graphs"
(`arXiv:2502.07320`), proved from first principles under standard Lean axioms:

1. **Graded edge-ring quotient object**: `isHomogeneous_edgeIdeal` and `edgeRingQuotientObj`,
   realizing $S / I(G)$ as an internally $\mathbb{Z}$-graded module over $S = k[x_v : v \in V]$.
2. **Lower-strand vanishing**: `polyBetti_edgeRingQuotientObj_zero` and
   `polyBetti_edgeRingQuotientObj_eq_zero_of_le`, proving $\beta_{0, j}(S / I(H)) = \delta_{j, 0}$
   and $\beta_{i, j}(S / I(H)) = 0$ for $i \ge 1$ and $j \le i$ via minimal graded free
   resolutions.
3. **Koszul exactness criterion**: `koszulIdx`, `koszulTerm`, `koszulDiff`, `koszulExact`, and
   `polyBetti_eq_zero_iff_koszulExact`, identifying $\beta_{i, j}(M) = 0$ with homological
   exactness of the graded Koszul complex of $M$ at $(i, j)$.

## Main declarations

* `Papers.arxiv_2502_07320.isHomogeneous_edgeIdeal`
* `Papers.arxiv_2502_07320.edgeRingQuotientObj`
* `Papers.arxiv_2502_07320.polyBetti_edgeRingQuotientObj_zero`
* `Papers.arxiv_2502_07320.polyBetti_edgeRingQuotientObj_eq_zero_of_le`
* `Papers.arxiv_2502_07320.polyBetti_eq_zero_iff_koszulExact`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.07320`), Section 1
(`main.tex:294-298`), providing the graded-Betti and Koszul-homology foundations for the
Terai–Hibi connectivity criterion (`Papers.arxiv_2502_07320.TeraiHibi`).
-/

public section

namespace Papers.arxiv_2502_07320

open CategoryTheory
open scoped BigOperators DirectSum

universe u

/-! ### 1. Graded edge-ring quotient object -/

section EdgeRingQuotient

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- The edge ideal `G.edgeIdeal k` is homogeneous with respect to the standard `ℤ`-grading
`TauCeti.mvPolynomialGrade V k`. -/
theorem isHomogeneous_edgeIdeal {V : Type u} (k : Type u) [Field k] (G : SimpleGraph V) :
    (G.edgeIdeal k).IsHomogeneous (TauCeti.mvPolynomialGrade V k) := by
  rw [SimpleGraph.edgeIdeal_def]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨u, v, _, rfl⟩
  exact ⟨1 + 1, SetLike.mul_mem_graded (TauCeti.X_mem_mvPolynomialGrade_one V k u)
    (TauCeti.X_mem_mvPolynomialGrade_one V k v)⟩

/-- The edge ring `MvPolynomial V k ⧸ G.edgeIdeal k` equipped with its canonical internal
`ℤ`-grading as an object of `TauCeti.GradedModuleCat`. -/
noncomputable def edgeRingQuotientObj {V : Type u} (k : Type u) [Field k] (G : SimpleGraph V) :
    TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.quotientIdealObj V k (G.edgeIdeal k) (isHomogeneous_edgeIdeal k G)

/-- Definitional expansion of `edgeRingQuotientObj`. -/
theorem edgeRingQuotientObj_def {V : Type u} (k : Type u) [Field k] (G : SimpleGraph V) :
    edgeRingQuotientObj k G =
      TauCeti.quotientIdealObj V k (G.edgeIdeal k) (isHomogeneous_edgeIdeal k G) := by
  rfl

/-- `edgeRingQuotientObj k G` is finitely generated over `MvPolynomial V k`. -/
instance instModuleFiniteEdgeRingQuotientObj {V : Type u} (k : Type u) [Field k]
    (G : SimpleGraph V) : Module.Finite (MvPolynomial V k) (edgeRingQuotientObj k G) := by
  rw [edgeRingQuotientObj_def]
  infer_instance

end EdgeRingQuotient

/-! ### 2. Lower-strand vanishing for edge ideals -/

section LowerStrand

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem edgeIdeal_le_idealOfVars {V : Type u} (k : Type u) [Field k]
    (H : SimpleGraph V) : H.edgeIdeal k ≤ TauCeti.idealOfVars V k := by
  rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
  rintro _ ⟨u, v, _, rfl⟩
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self u))

private theorem edgeIdeal_mem_grade_eq_zero_of_le_one {V : Type u} {k : Type u} [Field k]
    (H : SimpleGraph V) {j : ℤ} (hj : j ≤ 1) {f : MvPolynomial V k}
    (hfI : f ∈ H.edgeIdeal k) (hfdeg : f ∈ TauCeti.mvPolynomialGrade V k j) : f = 0 := by
  by_cases hjneg : j < 0
  · rwa [TauCeti.mvPolynomialGrade_of_neg V k hjneg, Submodule.mem_bot] at hfdeg
  · lift j to ℕ using Int.not_lt.mp hjneg
    have hj1 : j ≤ 1 := by omega
    rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hfdeg
    refine MvPolynomial.support_eq_empty.mp
      (Finset.eq_empty_iff_forall_notMem.mpr fun μ hμsupp ↦ ?_)
    have hμ := MvPolynomial.mem_support_iff.mp hμsupp
    have hdeg : μ.degree = j := by
      have hw := hfdeg hμ
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simp only [smul_eq_mul, Pi.one_apply, mul_one] at hw
      exact hw
    have hindep : H.IsIndepSet (μ.support : Set V) := by
      intro u hu v hv huv
      have hu1 : 1 ≤ μ u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
      have hv1 : 1 ≤ μ v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      have hle : μ u + μ v ≤ μ.degree := by
        classical
        have hsub : ({u, v} : Finset V) ⊆ μ.support := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · exact Finset.mem_singleton.mp hx' ▸ hv
        calc
          μ u + μ v = ∑ x ∈ ({u, v} : Finset V), μ x := (Finset.sum_pair huv).symm
          _ ≤ ∑ x ∈ μ.support, μ x := Finset.sum_le_sum_of_subset hsub
          _ = μ.degree := rfl
      omega
    exact SimpleGraph.mem_edgeIdeal_iff.mp hfI μ hμsupp hindep

private theorem polyBetti_zero_eq_zero_of_piece_eq_bot {V : Type u} [Finite V] {k : Type u}
    [Field k] (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] {j : ℤ} (hpiece : M.grading.piece j = ⊥) :
    TauCeti.polyBetti M 0 j = 0 := by
  classical
  rw [TauCeti.polyBetti_eq_zero_iff]
  have : Subsingleton (M ⟶ (TauCeti.mvPolynomialResidueObj V k).shiftObj j) :=
    subsingleton_of_forall_eq 0 fun f ↦ TauCeti.GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      rw [TauCeti.GradedModuleCat.hom_zero, LinearMap.zero_apply,
        ← DirectSum.sum_support_decompose M.grading.piece x, map_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hpj : p = j
      · subst hpj
        rw [(Submodule.eq_bot_iff _).mp hpiece _
          (DirectSum.decompose M.grading.piece x p).2, map_zero]
      · exact (Submodule.eq_bot_iff _).mp
          (TauCeti.mvPolynomialResidueObj_piece_eq_bot V k (sub_ne_zero.mpr hpj)) _
          ((TauCeti.GradedModuleCat.mem_shiftObj_piece_iff _ _ _ _).mp
            (TauCeti.GradedModuleCat.map_mem f (DirectSum.decompose _ x p).2))
  exact ((Abelian.Ext.linearEquiv₀ (R := k)).trans
    (TauCeti.GradedModuleCat.homShiftPowEquiv _ _ _ j)).toEquiv.subsingleton

/-- Zeroth graded Betti numbers of an edge ring: $\beta_{0, j}(S / I(H)) = 1$ for $j = 0$ and $0$
otherwise. -/
theorem polyBetti_edgeRingQuotientObj_zero {V : Type u} [Finite V] (k : Type u) [Field k]
    (H : SimpleGraph V) (j : ℤ) :
    TauCeti.polyBetti (edgeRingQuotientObj k H) 0 j = if j = 0 then 1 else 0 := by
  rw [edgeRingQuotientObj_def]
  have hI := isHomogeneous_edgeIdeal k H
  have hS := TauCeti.idealShortComplex_shortExact (H.edgeIdeal k) hI
  have hreg := TauCeti.polyBetti_regular (V := V) (k := k) 0 j
  simp only [true_and] at hreg
  let Y := ((TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k)) ^ j).functor.obj
    (TauCeti.mvPolynomialResidueObj V k)
  have hfinReg : Module.Finite k
      (Abelian.Ext.{u} (TauCeti.GradedModuleCat.regular (𝒜 := TauCeti.mvPolynomialGrade V k))
        Y 0) :=
    ((TauCeti.GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
      (TauCeti.GradedModuleCat.regular (𝒜 := TauCeti.mvPolynomialGrade V k))
      (TauCeti.mvPolynomialResidueObj V k)).finiteLaurentSupport 0).finiteDimensional j
  have hinj : Function.Injective
      (Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (TauCeti.idealShortComplex (H.edgeIdeal k) hI).g) k Y (zero_add 0)) := by
    have := hS.epi_g
    exact Abelian.Ext.precomp_mk₀_injective_of_epi Y
      (TauCeti.idealShortComplex (H.edgeIdeal k) hI).g
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte] at hreg ⊢
    have hle : TauCeti.polyBetti (TauCeti.quotientIdealObj V k (H.edgeIdeal k) hI) 0 0 ≤ 1 :=
      (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq hreg
    have hpos : 0 < TauCeti.polyBetti (TauCeti.quotientIdealObj V k (H.edgeIdeal k) hI) 0 0 := by
      have hleI : H.edgeIdeal k ≤ TauCeti.idealOfVars V k := edgeIdeal_le_idealOfVars k H
      let φ : TauCeti.quotientIdealObj V k (H.edgeIdeal k) hI ⟶
          TauCeti.mvPolynomialResidueObj V k :=
        TauCeti.GradedModuleCat.ofHom (Submodule.factor hleI)
          (TauCeti.LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
            rw [add_zero]
            obtain ⟨a, ha, rfl⟩ := (TauCeti.mem_quotientIdealGrading_piece_iff V k hI).mp hy
            exact (TauCeti.mem_quotientIdealGrading_piece_iff V k
              (TauCeti.isHomogeneous_idealOfVars V k)).mpr ⟨a, ha, rfl⟩)
      have hnt : Nontrivial (TauCeti.quotientIdealObj V k (H.edgeIdeal k) hI ⟶
          TauCeti.mvPolynomialResidueObj V k) := by
        refine ⟨⟨φ, 0, fun h0 ↦ ?_⟩⟩
        have h1 : φ.hom (Ideal.Quotient.mk (H.edgeIdeal k) 1) =
            (0 : MvPolynomial V k ⧸ TauCeti.idealOfVars V k) := by
          rw [h0]; rfl
        have h1' : Ideal.Quotient.mk (TauCeti.idealOfVars V k) (1 : MvPolynomial V k) = 0 := h1
        exact (TauCeti.idealOfVars_isMaximal V k).ne_top
          (Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp h1') isUnit_one)
      let eIso : Y ≅ TauCeti.mvPolynomialResidueObj V k :=
        (TauCeti.GradedModuleCat.shiftPowIso (TauCeti.mvPolynomialGrade V k) 0).app
            (TauCeti.mvPolynomialResidueObj V k) ≪≫
          (TauCeti.GradedModuleCat.shiftFunctorZeroIso (TauCeti.mvPolynomialGrade V k)).app
            (TauCeti.mvPolynomialResidueObj V k)
      have : Nontrivial
          (Abelian.Ext.{u} (TauCeti.quotientIdealObj V k (H.edgeIdeal k) hI) Y 0) := by
        obtain ⟨f₁, f₂, hne⟩ := hnt
        refine ⟨(Abelian.Ext.linearEquiv₀ (R := k)).symm (f₁ ≫ eIso.inv),
          (Abelian.Ext.linearEquiv₀ (R := k)).symm (f₂ ≫ eIso.inv), fun h ↦ hne ?_⟩
        have h' := congrArg (fun f ↦ f ≫ eIso.hom)
          ((Abelian.Ext.linearEquiv₀ (R := k)).symm.injective h)
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h'
      exact Nat.pos_of_ne_zero fun h0 ↦ not_subsingleton _
        ((TauCeti.polyBetti_eq_zero_iff (TauCeti.quotientIdealObj V k (H.edgeIdeal k) hI) 0 0).mp
          h0)
    omega
  · simp only [hj, ↓reduceIte] at hreg ⊢
    exact Nat.eq_zero_of_le_zero ((LinearMap.finrank_le_finrank_of_injective hinj).trans_eq hreg)

private theorem constantCoeff_eq_zero_of_mem_pos_smul_free {V : Type u} {k : Type u} [Field k]
    {J : Type u} {deg : J → ℤ}
    {w : TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg}
    (hw : w ∈ (⨆ (q : ℤ) (_ : 0 < q), TauCeti.mvPolynomialGrade V k q) •
      (⊤ : Submodule k (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg)))
    (idx : J) : MvPolynomial.constantCoeff (w idx) = 0 := by
  refine Submodule.smul_induction_on hw (fun a ha y _ ↦ ?_) (fun u v hu hv ↦ ?_)
  · change MvPolynomial.constantCoeff (a * y idx) = 0
    rw [map_mul]
    have ha0 : MvPolynomial.constantCoeff a = 0 := by
      refine Submodule.iSup_induction _ (motive := fun x ↦ MvPolynomial.constantCoeff x = 0) ha
        (fun q x hx ↦ ?_) (map_zero _) (fun x₁ x₂ h₁ h₂ ↦ by simp [h₁, h₂])
      refine Submodule.iSup_induction _ (motive := fun x ↦ MvPolynomial.constantCoeff x = 0) hx
        (fun hq x hx' ↦ ?_) (map_zero _) (fun x₁ x₂ h₁ h₂ ↦ by simp [h₁, h₂])
      lift q to ℕ using hq.le
      rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hx'
      rw [MvPolynomial.constantCoeff_eq]
      exact hx'.coeff_eq_zero (by simp; omega)
    rw [ha0, zero_mul]
  · change MvPolynomial.constantCoeff (u idx + v idx) = 0
    rw [map_add, hu, hv, add_zero]

private theorem map_mem_pos_smul {V : Type u} {k : Type u} [Field k]
    {N₁ N₂ : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} (f : N₁ ⟶ N₂) {x : N₁}
    (hx : x ∈ (⨆ (q : ℤ) (_ : 0 < q), TauCeti.mvPolynomialGrade V k q) • (⊤ : Submodule k N₁)) :
    f.hom x ∈ (⨆ (q : ℤ) (_ : 0 < q), TauCeti.mvPolynomialGrade V k q) • (⊤ : Submodule k N₂) :=
  Submodule.smul_induction_on hx
    (fun a ha y _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top)
    (fun _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)

/-- **Lower-strand vanishing for edge ideals**: for any simple graph `H`, homological degree
`i ≥ 1`, and internal degree `j ≤ i`, $\beta_{i, j}(S / I(H)) = 0$. -/
theorem polyBetti_edgeRingQuotientObj_eq_zero_of_le {V : Type u} [Finite V] (k : Type u) [Field k]
    (H : SimpleGraph V) {i : ℕ} (hi : 1 ≤ i) {j : ℤ} (hj : j ≤ (i : ℤ)) :
    TauCeti.polyBetti (edgeRingQuotientObj k H) i j = 0 := by
  classical
  obtain ⟨I, hIfin, d, r, hr, hiso⟩ :=
    TauCeti.exists_minimal_free_resolution (edgeRingQuotientObj k H)
  let e : ∀ n, r.termObj n ≅ TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (d n) :=
    fun n ↦ Classical.choice (hiso n)
  have hd_ge : ∀ m : ℕ, 1 ≤ m → ∀ idx : I m, (m : ℤ) + 1 ≤ d m idx := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        intro idx
        by_contra hlt
        have hjle : d 1 idx ≤ 1 := by omega
        have hpos : 0 < TauCeti.polyBetti (edgeRingQuotientObj k H) 1 (d 1 idx) := by
          rw [TauCeti.polyBetti_eq_card_of_minimal_free hr (e 1) (d 1 idx)]
          exact Finset.card_pos.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, rfl⟩⟩
        have hI := isHomogeneous_edgeIdeal k H
        have hshift := TauCeti.polyBetti_ofIdealObj_eq_succ_quotient hI (H.edgeIdeal_ne_top k) 0
          (d 1 idx)
        have hbot : (TauCeti.ofIdealObj V k (H.edgeIdeal k) hI).grading.piece (d 1 idx) = ⊥ :=
          (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext <|
            edgeIdeal_mem_grade_eq_zero_of_le_one H hjle x.2
              ((TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff hI).mp hx)
        have hzero : TauCeti.polyBetti (TauCeti.ofIdealObj V k (H.edgeIdeal k) hI) 0 (d 1 idx) =
            0 := polyBetti_zero_eq_zero_of_piece_eq_bot _ hbot
        rw [edgeRingQuotientObj_def, ← hshift, hzero] at hpos
        exact lt_irrefl 0 hpos
    | succ m hm ih =>
        intro idx
        let Apos : Submodule k (MvPolynomial V k) :=
          ⨆ (q : ℤ) (_ : 0 < q), TauCeti.mvPolynomialGrade V k q
        let gen : r.termObj (m + 1) :=
          (e (m + 1)).inv.hom (TauCeti.GradedModuleCat.freeGenerator idx)
        have hdg_ne : r.d m gen ≠ 0 := by
          intro h0
          obtain ⟨y, hy⟩ := (r.exact_d_d m gen).mp h0
          have hypos : r.d (m + 1) y ∈ Apos • (⊤ : Submodule k (r.termObj (m + 1))) :=
            TauCeti.GradedProjectiveResolution.isMinimal_iff.mp hr (m + 1) y
          rw [hy] at hypos
          have hfg : (e (m + 1)).hom.hom gen = TauCeti.GradedModuleCat.freeGenerator idx := by
            have h1 := LinearMap.congr_fun
              (congrArg TauCeti.GradedModuleCat.Hom.hom (e (m + 1)).inv_hom_id)
              (TauCeti.GradedModuleCat.freeGenerator idx)
            rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_id,
              LinearMap.comp_apply, LinearMap.id_apply] at h1
            exact h1
          have hpos_fg := hfg ▸ map_mem_pos_smul (e (m + 1)).hom hypos
          have hcc := constantCoeff_eq_zero_of_mem_pos_smul_free hpos_fg idx
          simp only [TauCeti.GradedModuleCat.freeGenerator_apply, ↓reduceIte, map_one] at hcc
          exact one_ne_zero hcc
        let w := (e m).hom.hom (r.d m gen)
        have hw_ne : w ≠ 0 := fun hw0 ↦ hdg_ne <| by
          have := congrArg (e m).inv.hom hw0
          have hinv : (e m).inv.hom w = r.d m gen := by
            have h1 := LinearMap.congr_fun
              (congrArg TauCeti.GradedModuleCat.Hom.hom (e m).hom_inv_id) (r.d m gen)
            rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_id,
              LinearMap.comp_apply, LinearMap.id_apply] at h1
            exact h1
          rw [map_zero] at this
          exact hinv ▸ this
        obtain ⟨idx', hidx'⟩ : ∃ idx' : I m, w idx' ≠ 0 := by
          by_contra hall; push Not at hall
          exact hw_ne (DFinsupp.ext hall)
        have hgen_mem : gen ∈ (r.termObj (m + 1)).grading.piece (d (m + 1) idx) :=
          TauCeti.GradedModuleCat.map_mem (e (m + 1)).inv
            (TauCeti.GradedModuleCat.freeGenerator_mem_free_piece idx)
        have hdg_mem : r.d m gen ∈ (r.termObj m).grading.piece (d (m + 1) idx) :=
          TauCeti.GradedModuleCat.map_mem (r.differential m) hgen_mem
        have hw_mem : w ∈ (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
            (d m)).grading.piece (d (m + 1) idx) :=
          TauCeti.GradedModuleCat.map_mem (e m).hom hdg_mem
        have hw_coord : w idx' ∈ TauCeti.mvPolynomialGrade V k (d (m + 1) idx - d m idx') :=
          (TauCeti.GradedModuleCat.mem_free_piece_iff _ _ _ w).mp hw_mem idx'
        have hw_pos : w ∈ Apos • (⊤ : Submodule k _) :=
          map_mem_pos_smul (e m).hom (TauCeti.GradedProjectiveResolution.isMinimal_iff.mp hr m gen)
        have hcc0 : MvPolynomial.constantCoeff (w idx') = 0 :=
          constantCoeff_eq_zero_of_mem_pos_smul_free hw_pos idx'
        have hdiff_pos : 1 ≤ d (m + 1) idx - d m idx' := by
          by_contra hle0
          rcases lt_or_eq_of_le (show d (m + 1) idx - d m idx' ≤ 0 by omega) with hneg | heq0
          · rw [TauCeti.mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at hw_coord
            exact hidx' hw_coord
          · rw [heq0] at hw_coord
            have hC : w idx' = MvPolynomial.C (MvPolynomial.constantCoeff (w idx')) :=
              (congrArg Subtype.val ((TauCeti.mvPolynomialGradeZeroRingEquiv V k).left_inv
                ⟨w idx', hw_coord⟩)).symm
            rw [hcc0, map_zero] at hC
            exact hidx' hC
        have := ih idx'
        omega
  rw [TauCeti.polyBetti_eq_card_of_minimal_free hr (e i) j, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro idx _ h_eq
  have := hd_ge i hi idx
  omega

end LowerStrand

/-! ### 3. Koszul complex exactness -/

section KoszulIdx

variable {V : Type*}

/-- `p`-element subsets of `V` indexing the `p`-th term of the Koszul complex. -/
abbrev koszulIdx (V : Type*) (p : ℕ) :=
  {S : Finset V // S.card = p}

/-- Insert `v ∉ S` into a `p`-element index set `S`. -/
@[expose] def koszulInsert [DecidableEq V] {p : ℕ} (S : koszulIdx V p) {v : V} (hv : v ∉ S.1) :
    koszulIdx V (p + 1) :=
  ⟨insert v S.1, by rw [Finset.card_insert_of_notMem hv, S.2]⟩

/-- Definitional expansion of `koszulInsert`. -/
lemma koszulInsert_def [DecidableEq V] {p : ℕ} (S : koszulIdx V p) {v : V} (hv : v ∉ S.1) :
    koszulInsert S hv = ⟨insert v S.1, by rw [Finset.card_insert_of_notMem hv, S.2]⟩ := by rfl

end KoszulIdx

section KoszulExactness

variable {V : Type u} [Fintype V] [LinearOrder V] {k : Type u} [Field k]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private instance instFintypeKoszulIdx (p : ℕ) : Fintype (koszulIdx V p) :=
  Subtype.fintype _

private instance instDecidableEqKoszulIdx (p : ℕ) : DecidableEq (koszulIdx V p) :=
  inferInstanceAs (DecidableEq {S : Finset V // S.card = p})

/-- The degree-`j`, homological-degree-`p` graded Koszul chain term `⋀^p V → M_{j - p}`. -/
abbrev koszulTerm
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (j : ℤ) (p : ℕ) : Type u :=
  koszulIdx V p → M.grading.piece (j - (p : ℤ))

/-- Scalar multiplication by `X v` mapping `M_{j - (p + 1)}` into `M_{j - p}`. -/
noncomputable def koszulVarSmul
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) {j : ℤ} {p : ℕ} (v : V)
    (m : M.grading.piece (j - ((p + 1 : ℕ) : ℤ))) : M.grading.piece (j - (p : ℤ)) :=
  ⟨(MvPolynomial.X v : MvPolynomial V k) • (m : M), by
    have hm := SetLike.GradedSMul.smul_mem (TauCeti.X_mem_mvPolynomialGrade_one V k v) m.2
    rwa [vadd_eq_add, show 1 + (j - ((p + 1 : ℕ) : ℤ)) = j - (p : ℤ) by push_cast; omega] at hm⟩

omit [Fintype V] [LinearOrder V] in
/-- Definitional expansion of `koszulVarSmul`. -/
lemma koszulVarSmul_def
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) {j : ℤ} {p : ℕ} (v : V)
    (m : M.grading.piece (j - ((p + 1 : ℕ) : ℤ))) :
    (koszulVarSmul M v m : M) = (MvPolynomial.X v : MvPolynomial V k) • (m : M) := by rfl

/-- The graded Koszul differential `koszulTerm M j (p + 1) →ₗ[k] koszulTerm M j p`. -/
noncomputable def koszulDiff
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (j : ℤ) (p : ℕ) :
    koszulTerm M j (p + 1) →ₗ[k] koszulTerm M j p where
  toFun c S := ∑ x ∈ S.1ᶜ.attach,
    (S.1.koszulSign x.1 : k) • koszulVarSmul M x.1 (c (koszulInsert S (Finset.mem_compl.mp x.2)))
  map_add' c₁ c₂ := funext fun S ↦ Subtype.ext <| by
    simp only [Pi.add_apply, Submodule.coe_sum, Submodule.coe_add, SetLike.val_smul,
      koszulVarSmul, smul_add, ← Finset.sum_add_distrib]
  map_smul' r c := funext fun S ↦ Subtype.ext <| by
    simp only [Pi.smul_apply, RingHom.id_apply, Submodule.coe_sum, SetLike.val_smul,
      koszulVarSmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_comm (MvPolynomial.X x.1 : MvPolynomial V k) r,
      smul_comm (S.1.koszulSign x.1 : k) r]

/-- Coercion-valued evaluation formula for `koszulDiff`. -/
theorem coe_koszulDiff_apply
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (j : ℤ) (p : ℕ)
    (c : koszulTerm M j (p + 1)) (S : koszulIdx V p) :
    (koszulDiff M j p c S : M) = ∑ x ∈ S.1ᶜ.attach,
      (S.1.koszulSign x.1 : k) • ((MvPolynomial.X x.1 : MvPolynomial V k) •
        (c (koszulInsert S (Finset.mem_compl.mp x.2)) : M)) := by
  simp [koszulDiff, koszulVarSmul]

private theorem koszulDiff_comp_koszulDiff
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (j : ℤ) (p : ℕ)
    (c : koszulTerm M j (p + 2)) : koszulDiff M j p (koszulDiff M j (p + 1) c) = 0 := by
  ext S : 2
  rw [Pi.zero_apply, Submodule.coe_zero, coe_koszulDiff_apply]
  let P : Finset (V × V) := (S.1ᶜ ×ˢ S.1ᶜ).filter fun xy ↦ xy.1 ≠ xy.2
  have hexpand : ∀ x : {u // u ∈ S.1ᶜ},
      (S.1.koszulSign x.1 : k) • ((MvPolynomial.X x.1 : MvPolynomial V k) •
        (koszulDiff M j (p + 1) c (koszulInsert S (Finset.mem_compl.mp x.2)) : M)) =
      ∑ y ∈ ((insert x.1 S.1)ᶜ).attach,
        ((S.1.koszulSign x.1 : k) * (insert x.1 S.1).koszulSign y.1) •
          (((MvPolynomial.X x.1 * MvPolynomial.X y.1 : MvPolynomial V k)) •
            (c ⟨insert y.1 (insert x.1 S.1), by
              rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2),
                Finset.card_insert_of_notMem (Finset.mem_compl.mp x.2), S.2]⟩ : M)) := fun x ↦ by
    rw [coe_koszulDiff_apply]
    rw [Finset.smul_sum (r := (MvPolynomial.X x.1 : MvPolynomial V k))]
    rw [Finset.smul_sum (r := (S.1.koszulSign x.1 : k))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_comm (MvPolynomial.X x.1 : MvPolynomial V k), ← mul_smul, ← mul_smul]; rfl
  simp_rw [hexpand]
  let term : ∀ z ∈ P, M := fun z hz ↦
    ((S.1.koszulSign z.1 : k) * (insert z.1 S.1).koszulSign z.2) •
      (((MvPolynomial.X z.1 * MvPolynomial.X z.2 : MvPolynomial V k)) •
        (c ⟨insert z.2 (insert z.1 S.1), by
          obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hz
          obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hprod
          have hnot2 : z.2 ∉ insert z.1 S.1 := by simp [Finset.mem_compl.mp hz2, hne.symm]
          rw [Finset.card_insert_of_notMem hnot2,
            Finset.card_insert_of_notMem (Finset.mem_compl.mp hz1), S.2]⟩ : M))
  have hsum_eq : (∑ x ∈ S.1ᶜ.attach, ∑ y ∈ ((insert x.1 S.1)ᶜ).attach,
      ((S.1.koszulSign x.1 : k) * (insert x.1 S.1).koszulSign y.1) •
        (((MvPolynomial.X x.1 * MvPolynomial.X y.1 : MvPolynomial V k)) •
          (c ⟨insert y.1 (insert x.1 S.1), by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2),
              Finset.card_insert_of_notMem (Finset.mem_compl.mp x.2), S.2]⟩ : M))) =
      ∑ z ∈ P.attach, term z.1 z.2 := by
    refine Eq.trans (Finset.sum_sigma' S.1ᶜ.attach (fun x ↦ ((insert x.1 S.1)ᶜ).attach)
      fun x y ↦ ((S.1.koszulSign x.1 : k) * (insert x.1 S.1).koszulSign y.1) •
        ((MvPolynomial.X x.1 * MvPolynomial.X y.1 : MvPolynomial V k) •
          (c ⟨insert y.1 (insert x.1 S.1), by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2),
              Finset.card_insert_of_notMem (Finset.mem_compl.mp x.2), S.2]⟩ : M))) ?_
    refine Finset.sum_bij (fun xy _ ↦ ⟨(xy.1.1, xy.2.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨xy.1.2, Finset.mem_compl.mpr fun h ↦
          (Finset.mem_compl.mp xy.2.2) (Finset.mem_insert_of_mem h)⟩,
        fun h ↦ by
          dsimp only at h
          exact (Finset.mem_compl.mp xy.2.2) (h ▸ Finset.mem_insert_self _ _)⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun a _ b _ hab ↦ by
        rcases a with ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
        rcases b with ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩
        have h1 : a₁ = b₁ := congrArg Prod.fst (congrArg Subtype.val hab)
        have h2 : a₂ = b₂ := congrArg Prod.snd (congrArg Subtype.val hab)
        subst h1; subst h2; rfl)
      (fun z _ ↦ by
        obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp z.2
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hprod
        exact ⟨⟨⟨z.1.1, hz1⟩, ⟨z.1.2, Finset.mem_compl.mpr (by simp [Finset.mem_compl.mp hz2,
          hne.symm])⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  refine Finset.sum_involution (fun z _ ↦ ⟨z.1.swap, by
      obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp z.2
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz2, hz1⟩, hne.symm⟩⟩)
    (fun z _ ↦ ?_) (fun z _ _ hswap ↦ ?_) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun z _ ↦ Subtype.ext (Prod.swap_swap z.1))
  · obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp z.2
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hprod
    dsimp only [term, Prod.fst_swap, Prod.snd_swap]
    have hins : ∀ pf₁ pf₂, (⟨insert z.1.1 (insert z.1.2 S.1), pf₁⟩ : koszulIdx V (p + 2)) =
        ⟨insert z.1.2 (insert z.1.1 S.1), pf₂⟩ :=
      fun _ _ ↦ Subtype.ext (Finset.insert_comm _ _ _)
    have hpf₁ : (insert z.1.1 (insert z.1.2 S.1)).card = p + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [Finset.mem_compl.mp hz1, hne]),
        Finset.card_insert_of_notMem (Finset.mem_compl.mp hz2), S.2]
    have hpf₂ : (insert z.1.2 (insert z.1.1 S.1)).card = p + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [Finset.mem_compl.mp hz2, hne.symm]),
        Finset.card_insert_of_notMem (Finset.mem_compl.mp hz1), S.2]
    rw [congrArg c (hins hpf₁ hpf₂), mul_comm (MvPolynomial.X z.1.2 : MvPolynomial V k),
      ← add_smul]
    have hsign : (S.1.koszulSign z.1.1 : k) * (insert z.1.1 S.1).koszulSign z.1.2 +
        (S.1.koszulSign z.1.2 : k) * (insert z.1.2 S.1).koszulSign z.1.1 = 0 :=
      Finset.koszulSign_insert_insert_anticomm (Finset.mem_compl.mp hz1)
        (Finset.mem_compl.mp hz2) hne
    rw [hsign, zero_smul]
  · obtain ⟨_, hne⟩ := Finset.mem_filter.mp z.2
    exact hne (congrArg Prod.fst (congrArg Subtype.val hswap)).symm

/-- Exactness of the graded Koszul complex of `M` in internal degree `j` at homological degree
`p`. -/
def koszulExact
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (j : ℤ) : ℕ → Prop
  | 0 => Function.Surjective (koszulDiff M j 0)
  | r + 1 => LinearMap.ker (koszulDiff M j r) ≤ LinearMap.range (koszulDiff M j (r + 1))

/-- Exactness characterization at positive homological degree `r + 1`. -/
lemma koszulExact_succ_iff
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (j : ℤ) (r : ℕ) :
    koszulExact M j (r + 1) ↔
      LinearMap.ker (koszulDiff M j r) ≤ LinearMap.range (koszulDiff M j (r + 1)) := Iff.rfl

private noncomputable def koszulMap
    {A B : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} (f : A ⟶ B) (j : ℤ)
    (p : ℕ) : koszulTerm A j p →ₗ[k] koszulTerm B j p where
  toFun c S := ⟨f.hom (c S : A), TauCeti.GradedModuleCat.map_mem f (c S).2⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (map_add _ _ _)
  map_smul' _ _ := funext fun _ ↦ Subtype.ext (LinearMap.map_smul_of_tower f.hom _ _)

private theorem koszulDiff_koszulMap
    {A B : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} (f : A ⟶ B) (j : ℤ)
    (p : ℕ) (c : koszulTerm A j (p + 1)) :
    koszulDiff B j p (koszulMap f j (p + 1) c) = koszulMap f j p (koszulDiff A j p c) := by
  ext S : 2
  change _ = f.hom (koszulDiff A j p c S : A)
  rw [coe_koszulDiff_apply, coe_koszulDiff_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LinearMap.map_smul_of_tower, map_smul]; rfl

omit [Fintype V] [LinearOrder V] in
private theorem koszulMap_comp
    {A B C : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} (f : A ⟶ B) (g : B ⟶ C)
    (j : ℤ) (p : ℕ) (c : koszulTerm A j p) :
    koszulMap g j p (koszulMap f j p c) = koszulMap (f ≫ g) j p c :=
  rfl

omit [Fintype V] [LinearOrder V] in
private theorem koszulMap_id
    (A : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)) (j : ℤ) (p : ℕ)
    (c : koszulTerm A j p) : koszulMap (𝟙 A) j p c = c :=
  rfl

private theorem koszulExact_of_iso
    {A B : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} (e : A ≅ B) (j : ℤ)
    (p : ℕ) : koszulExact A j p ↔ koszulExact B j p := by
  have hinv_hom : ∀ (q : ℕ) (x : koszulTerm B j q),
      koszulMap e.hom j q (koszulMap e.inv j q x) = x :=
    fun q x ↦ by rw [koszulMap_comp, e.inv_hom_id, koszulMap_id]
  have hhom_inv : ∀ (q : ℕ) (x : koszulTerm A j q),
      koszulMap e.inv j q (koszulMap e.hom j q x) = x :=
    fun q x ↦ by rw [koszulMap_comp, e.hom_inv_id, koszulMap_id]
  cases p with
  | zero =>
      refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
      · obtain ⟨a₁, ha₁⟩ := h (koszulMap e.inv j 0 b)
        exact ⟨koszulMap e.hom j 1 a₁, by rw [koszulDiff_koszulMap, ha₁, hinv_hom]⟩
      · obtain ⟨b₁, hb₁⟩ := h (koszulMap e.hom j 0 a)
        exact ⟨koszulMap e.inv j 1 b₁, by rw [koszulDiff_koszulMap, hb₁, hhom_inv]⟩
  | succ r =>
      refine ⟨fun h b hb ↦ ?_, fun h a ha ↦ ?_⟩
      · have ha : koszulMap e.inv j (r + 1) b ∈ LinearMap.ker (koszulDiff A j r) := by
          rw [LinearMap.mem_ker, koszulDiff_koszulMap, LinearMap.mem_ker.mp hb, map_zero]
        obtain ⟨a', ha'⟩ := h ha
        exact ⟨koszulMap e.hom j (r + 2) a', by rw [koszulDiff_koszulMap, ha', hinv_hom]⟩
      · have hb : koszulMap e.hom j (r + 1) a ∈ LinearMap.ker (koszulDiff B j r) := by
          rw [LinearMap.mem_ker, koszulDiff_koszulMap, LinearMap.mem_ker.mp ha, map_zero]
        obtain ⟨b', hb'⟩ := h hb
        exact ⟨koszulMap e.inv j (r + 2) b', by rw [koszulDiff_koszulMap, hb', hhom_inv]⟩

omit [Fintype V] [LinearOrder V] in
private theorem koszulMap_injective
    {A B : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} {f : A ⟶ B}
    (hf : Function.Injective f.hom) (j : ℤ) (p : ℕ) : Function.Injective (koszulMap f j p) :=
  fun _ _ h ↦ funext fun S ↦ Subtype.ext (hf (congrArg Subtype.val (congrFun h S)))

omit [Fintype V] [LinearOrder V] in
private theorem decompose_hom_eq_of_mem
    {B C : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} (g : B ⟶ C) {q : ℤ}
    {b₀ : B} {c₀ : C} (hc₀ : c₀ ∈ C.grading.piece q) (hg : g.hom b₀ = c₀) :
    g.hom (DirectSum.decompose B.grading.piece b₀ q : B) = c₀ := by
  classical
  let projC : C →ₗ[k] C.grading.piece q :=
    (DirectSum.component k ℤ (fun i ↦ C.grading.piece i) q).comp
      (DirectSum.decomposeLinearEquiv C.grading.piece).toLinearMap
  have hprojC : ∀ u : C, (projC u : C) = DirectSum.decompose C.grading.piece u q := fun _ ↦ rfl
  have hb₀_sum : ∑ r ∈ (DirectSum.decompose B.grading.piece b₀).support,
      (DirectSum.decompose B.grading.piece b₀ r : B) = b₀ :=
    DirectSum.sum_support_decompose B.grading.piece b₀
  have hsum := congrArg (fun u : C ↦ (projC u : C)) (by rw [hb₀_sum, hg] :
    g.hom (∑ r ∈ (DirectSum.decompose B.grading.piece b₀).support,
      (DirectSum.decompose B.grading.piece b₀ r : B)) = c₀)
  rw [map_sum, map_sum, Submodule.coe_sum, hprojC c₀,
    DirectSum.decompose_of_mem_same C.grading.piece hc₀] at hsum
  simp_rw [hprojC] at hsum
  rw [← hsum]
  by_cases hmem : q ∈ (DirectSum.decompose B.grading.piece b₀).support
  · symm; rw [Finset.sum_eq_single q]
    · exact DirectSum.decompose_of_mem_same C.grading.piece
        (TauCeti.GradedModuleCat.map_mem g (DirectSum.decompose B.grading.piece b₀ q).2)
    · exact fun r _ hne ↦ DirectSum.decompose_of_mem_ne C.grading.piece
        (TauCeti.GradedModuleCat.map_mem g (DirectSum.decompose B.grading.piece b₀ r).2) hne
    · exact fun h ↦ absurd hmem h
  · have hz : DirectSum.decompose B.grading.piece b₀ q = 0 :=
      DFinsupp.notMem_support_iff.mp hmem
    rw [hz, Submodule.coe_zero, map_zero]; symm
    exact Finset.sum_eq_zero fun r hr ↦ DirectSum.decompose_of_mem_ne C.grading.piece
      (TauCeti.GradedModuleCat.map_mem g (DirectSum.decompose B.grading.piece b₀ r).2)
      fun heq ↦ hmem (heq ▸ hr)

omit [Fintype V] [LinearOrder V] in
private theorem koszulMap_surjective
    {B C : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} {g : B ⟶ C}
    (hg : Function.Surjective g.hom) (j : ℤ) (p : ℕ) : Function.Surjective (koszulMap g j p) := by
  classical
  intro c
  choose b₀ hb₀ using fun S : koszulIdx V p ↦ hg (c S).1
  exact ⟨fun S ↦ DirectSum.decompose B.grading.piece (b₀ S) (j - p),
    funext fun S ↦ Subtype.ext (decompose_hom_eq_of_mem g (c S).2 (hb₀ S))⟩

omit [Fintype V] [LinearOrder V] in
private theorem koszulMap_exact
    {A B C : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} {f : A ⟶ B} {g : B ⟶ C}
    (hcomp : f ≫ g = 0) (hexact : Function.Exact f.hom g.hom) (j : ℤ) (p : ℕ) :
    Function.Exact (koszulMap f j p) (koszulMap g j p) := by
  classical
  intro b
  refine ⟨fun hb0 ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · choose a₀ ha₀ using fun S : koszulIdx V p ↦
      (hexact (b S).1).mp (show g.hom (b S).1 = 0 from congrArg Subtype.val (congrFun hb0 S))
    exact ⟨fun S ↦ DirectSum.decompose A.grading.piece (a₀ S) (j - p),
      funext fun S ↦ Subtype.ext (decompose_hom_eq_of_mem f (b S).2 (ha₀ S))⟩
  · subst ha
    refine funext fun S ↦ Subtype.ext ?_
    exact LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom hcomp) (a S).1

private theorem koszulExact_zero_iff
    {A B C : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} {f : A ⟶ B} {g : B ⟶ C}
    (hcomp : f ≫ g = 0) (hexact : Function.Exact f.hom g.hom) (hg : Function.Surjective g.hom)
    {j : ℤ} (hf_kill : ∀ a : koszulTerm A j 0,
      koszulMap f j 0 a ∈ LinearMap.range (koszulDiff B j 0)) :
    koszulExact C j 0 ↔ koszulExact B j 0 := by
  refine ⟨fun hC b ↦ ?_, fun hB c ↦ ?_⟩
  · obtain ⟨c₁, hc₁⟩ := hC (koszulMap g j 0 b)
    obtain ⟨b₁, rfl⟩ := koszulMap_surjective hg j 1 c₁
    have hker : koszulMap g j 0 (b - koszulDiff B j 0 b₁) = 0 := by
      rw [map_sub, ← koszulDiff_koszulMap, hc₁, sub_self]
    obtain ⟨a, ha⟩ := (koszulMap_exact hcomp hexact j 0 _).mp hker
    obtain ⟨b₂, hb₂⟩ := hf_kill a
    exact ⟨b₁ + b₂, by rw [map_add, hb₂, ha, add_sub_cancel]⟩
  · obtain ⟨b, rfl⟩ := koszulMap_surjective hg j 0 c
    obtain ⟨b₁, hb₁⟩ := hB b
    exact ⟨koszulMap g j 1 b₁, by rw [koszulDiff_koszulMap, hb₁]⟩

private theorem koszulExact_one_iff
    {A B C : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} {f : A ⟶ B} {g : B ⟶ C}
    (hcomp : f ≫ g = 0) (hf : Function.Injective f.hom) (hexact : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom) {j : ℤ} (hB : koszulExact B j 1)
    (hf_kill : ∀ a : koszulTerm A j 0,
      koszulMap f j 0 a ∈ LinearMap.range (koszulDiff B j 0)) :
    koszulExact C j 1 ↔ koszulExact A j 0 := by
  have hgf : ∀ (q : ℕ) (x : koszulTerm A j q), koszulMap g j q (koszulMap f j q x) = 0 :=
    fun q x ↦ (koszulMap_exact hcomp hexact j q _).mpr ⟨x, rfl⟩
  refine ⟨fun hC a ↦ ?_, fun hA c hc ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hf_kill a
    have hgb : koszulMap g j 1 b ∈ LinearMap.ker (koszulDiff C j 0) := by
      rw [LinearMap.mem_ker, koszulDiff_koszulMap, hb, hgf]
    obtain ⟨c₂, hc₂⟩ := hC hgb
    obtain ⟨b₂, rfl⟩ := koszulMap_surjective hg j 2 c₂
    have hker : koszulMap g j 1 (b - koszulDiff B j 1 b₂) = 0 := by
      rw [map_sub, ← koszulDiff_koszulMap, hc₂, sub_self]
    obtain ⟨a₁, ha₁⟩ := (koszulMap_exact hcomp hexact j 1 _).mp hker
    refine ⟨a₁, koszulMap_injective hf j 0 ?_⟩
    rw [← koszulDiff_koszulMap, ha₁, map_sub, koszulDiff_comp_koszulDiff, sub_zero, hb]
  · obtain ⟨b, rfl⟩ := koszulMap_surjective hg j 1 c
    have hdb : koszulMap g j 0 (koszulDiff B j 0 b) = 0 := by
      rw [← koszulDiff_koszulMap, LinearMap.mem_ker.mp hc]
    obtain ⟨a, ha⟩ := (koszulMap_exact hcomp hexact j 0 _).mp hdb
    obtain ⟨a₁, rfl⟩ := hA a
    have hker_B : b - koszulMap f j 1 a₁ ∈ LinearMap.ker (koszulDiff B j 0) := by
      rw [LinearMap.mem_ker, map_sub, koszulDiff_koszulMap, ← ha, sub_self]
    obtain ⟨b₂, hb₂⟩ := hB hker_B
    refine ⟨koszulMap g j 2 b₂, ?_⟩
    rw [koszulDiff_koszulMap, hb₂, map_sub, hgf, sub_zero]

private theorem koszulExact_succ_succ_iff
    {A B C : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)} {f : A ⟶ B} {g : B ⟶ C}
    (hcomp : f ≫ g = 0) (hf : Function.Injective f.hom) (hexact : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom) {j : ℤ} {r : ℕ}
    (hB₁ : koszulExact B j (r + 1)) (hB₂ : koszulExact B j (r + 2)) :
    koszulExact C j (r + 2) ↔ koszulExact A j (r + 1) := by
  have hgf : ∀ (q : ℕ) (x : koszulTerm A j q), koszulMap g j q (koszulMap f j q x) = 0 :=
    fun q x ↦ (koszulMap_exact hcomp hexact j q _).mpr ⟨x, rfl⟩
  refine ⟨fun hC a ha ↦ ?_, fun hA c hc ↦ ?_⟩
  · have hfa : koszulMap f j (r + 1) a ∈ LinearMap.ker (koszulDiff B j r) := by
      rw [LinearMap.mem_ker, koszulDiff_koszulMap, LinearMap.mem_ker.mp ha, map_zero]
    obtain ⟨b, hb⟩ := hB₁ hfa
    have hgb : koszulMap g j (r + 2) b ∈ LinearMap.ker (koszulDiff C j (r + 1)) := by
      rw [LinearMap.mem_ker, koszulDiff_koszulMap, hb, hgf]
    obtain ⟨c', hc'⟩ := hC hgb
    obtain ⟨b', rfl⟩ := koszulMap_surjective hg j (r + 3) c'
    have hker : koszulMap g j (r + 2) (b - koszulDiff B j (r + 2) b') = 0 := by
      rw [map_sub, ← koszulDiff_koszulMap, hc', sub_self]
    obtain ⟨a', ha'⟩ := (koszulMap_exact hcomp hexact j (r + 2) _).mp hker
    refine ⟨a', koszulMap_injective hf j (r + 1) ?_⟩
    rw [← koszulDiff_koszulMap, ha', map_sub, koszulDiff_comp_koszulDiff, sub_zero, hb]
  · obtain ⟨b, rfl⟩ := koszulMap_surjective hg j (r + 2) c
    have hdb : koszulMap g j (r + 1) (koszulDiff B j (r + 1) b) = 0 := by
      rw [← koszulDiff_koszulMap, LinearMap.mem_ker.mp hc]
    obtain ⟨a, ha⟩ := (koszulMap_exact hcomp hexact j (r + 1) _).mp hdb
    have ha_ker : a ∈ LinearMap.ker (koszulDiff A j r) := by
      rw [LinearMap.mem_ker]
      refine koszulMap_injective hf j r ?_
      rw [map_zero, ← koszulDiff_koszulMap, ha, koszulDiff_comp_koszulDiff]
    obtain ⟨a', ha'⟩ := hA ha_ker
    have hker_B : b - koszulMap f j (r + 2) a' ∈ LinearMap.ker (koszulDiff B j (r + 1)) := by
      rw [LinearMap.mem_ker, map_sub, koszulDiff_koszulMap, ha', ← ha, sub_self]
    obtain ⟨b', hb'⟩ := hB₂ hker_B
    refine ⟨koszulMap g j (r + 3) b', ?_⟩
    rw [koszulDiff_koszulMap, hb', map_sub, hgf, sub_zero]

end KoszulExactness

section DivMinVar

variable {V : Type u} [LinearOrder V] {k : Type u} [Field k]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private noncomputable def divMinVarFun (v₀ : V) (f : MvPolynomial V k) : MvPolynomial V k :=
  ∑ ν ∈ f.support.image (· - Finsupp.single v₀ 1),
    if ∀ u ∈ ν.support, v₀ ≤ u then
      MvPolynomial.monomial ν (f.coeff (ν + Finsupp.single v₀ 1))
    else 0

private theorem coeff_divMinVarFun (v₀ : V) (f : MvPolynomial V k) (ν : V →₀ ℕ) :
    (divMinVarFun v₀ f).coeff ν =
      if ∀ u ∈ ν.support, v₀ ≤ u then f.coeff (ν + Finsupp.single v₀ 1) else 0 := by
  dsimp only [divMinVarFun]
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : ν ∈ f.support.image (· - Finsupp.single v₀ 1)
  · rw [Finset.sum_eq_single ν]
    · split_ifs <;> simp [MvPolynomial.coeff_monomial]
    · intro μ _ hne
      split_ifs
      · simp [MvPolynomial.coeff_monomial, hne]
      · simp
    · exact fun h ↦ absurd hmem h
  · rw [Finset.sum_eq_zero]
    · symm; split_ifs with hle
      · by_contra hne
        exact hmem (Finset.mem_image.mpr ⟨ν + Finsupp.single v₀ 1,
          MvPolynomial.mem_support_iff.mpr hne, add_tsub_cancel_right _ _⟩)
      · rfl
    · intro μ hμ
      have hne : μ ≠ ν := fun heq ↦ hmem (heq ▸ hμ)
      split_ifs
      · simp [MvPolynomial.coeff_monomial, hne]
      · simp

private noncomputable def divMinVar (v₀ : V) : MvPolynomial V k →ₗ[k] MvPolynomial V k where
  toFun := divMinVarFun v₀
  map_add' f g := MvPolynomial.ext _ _ fun ν ↦ by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_divMinVarFun]
    split_ifs <;> simp
  map_smul' r f := MvPolynomial.ext _ _ fun ν ↦ by
    simp only [RingHom.id_apply, MvPolynomial.coeff_smul, coeff_divMinVarFun, smul_eq_mul]
    split_ifs <;> simp [mul_zero]

private theorem coeff_divMinVar (v₀ : V) (f : MvPolynomial V k) (ν : V →₀ ℕ) :
    (divMinVar v₀ f).coeff ν =
      if ∀ u ∈ ν.support, v₀ ≤ u then f.coeff (ν + Finsupp.single v₀ 1) else 0 :=
  coeff_divMinVarFun v₀ f ν

private theorem divMinVar_mem_grade {m : ℤ} (v₀ : V) {f : MvPolynomial V k}
    (hf : f ∈ TauCeti.mvPolynomialGrade V k m) :
    divMinVar v₀ f ∈ TauCeti.mvPolynomialGrade V k (m - 1) := by
  by_cases hm : m - 1 < 0
  · rw [TauCeti.mvPolynomialGrade_of_neg V k hm, Submodule.mem_bot, MvPolynomial.eq_zero_iff]
    intro ν; rw [coeff_divMinVar]
    split_ifs with hle
    · by_cases hm0 : m < 0
      · have hf0 : f = 0 :=
          (Submodule.mem_bot k).mp (TauCeti.mvPolynomialGrade_of_neg V k hm0 ▸ hf)
        simp [hf0]
      · have hm_eq : m = 0 := by omega
        subst hm_eq
        rw [← Nat.cast_zero, TauCeti.mvPolynomialGrade_natCast,
          MvPolynomial.mem_homogeneousSubmodule] at hf
        exact hf.coeff_eq_zero fun hd0 ↦ by
          rw [map_add, Finsupp.degree_single] at hd0
          omega
    · rfl
  · have hm1 : 1 ≤ m := by omega
    lift m to ℕ using (by omega)
    rcases m with _ | d
    · omega
    · rw [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by push_cast; ring,
        TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
      rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hf
      intro ν hν
      rw [coeff_divMinVar] at hν
      split_ifs at hν with hle
      · have hw := hf hν
        change (Finsupp.weight 1) (ν + Finsupp.single v₀ 1) = d + 1 at hw
        rw [map_add, Finsupp.weight_apply (f := Finsupp.single v₀ 1)] at hw
        simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum_single_index] at hw
        omega
      · exact absurd rfl hν

end DivMinVar

section KoszulExactness

variable {V : Type u} [Fintype V] [LinearOrder V] {k : Type u} [Field k]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem eq_sum_X_mul_divMinVar_of_coeff_zero {f : MvPolynomial V k} (hf0 : f.coeff 0 = 0) :
    f = ∑ v : V, MvPolynomial.X v * divMinVar v f := by
  ext μ
  rw [MvPolynomial.coeff_sum]
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [hf0]; symm
    exact Finset.sum_eq_zero fun v _ ↦ by rw [MvPolynomial.coeff_X_mul']; simp
  · have hsupp : μ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hμ0
    let v₀ := μ.support.min' hsupp
    symm; rw [Finset.sum_eq_single v₀]
    · rw [MvPolynomial.coeff_X_mul', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.min'_mem _ _) h,
        coeff_divMinVar]
      split_ifs with hle
      · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))))]
      · exact False.elim (hle fun u hu ↦ Finset.min'_le _ u
          (Finsupp.mem_support_iff.mpr fun hu0 ↦ Finsupp.mem_support_iff.mp hu
            (by simp [hu0])))
    · intro v _ hne
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hv
      · rw [coeff_divMinVar]
        split_ifs with hle
        · refine False.elim (hne (le_antisymm ?_ (Finset.min'_le _ v hv)))
          by_cases hv0 : v = v₀
          · exact hv0.le
          · have hv0_mem : v₀ ∈ (μ - Finsupp.single v 1).support := by
              rw [Finsupp.mem_support_iff, Finsupp.tsub_apply,
                Finsupp.single_eq_of_ne (Ne.symm hv0), tsub_zero]
              exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
            exact hle v₀ hv0_mem
        · rfl
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ v₀) h

omit [Fintype V] [LinearOrder V] in
private theorem sum_of_apply {J : Type u} [Fintype J] [DecidableEq J]
    (g : J → MvPolynomial V k) (idx : J) :
    (∑ idx' : J, DirectSum.of (fun _ : J ↦ MvPolynomial V k) idx' (g idx')) idx = g idx := by
  rw [DirectSum.sum_apply, Finset.sum_eq_single idx]
  · exact DirectSum.of_eq_same (β := fun _ : J ↦ MvPolynomial V k) idx (g idx)
  · exact fun idx' _ hne ↦
      DirectSum.of_eq_of_ne (β := fun _ : J ↦ MvPolynomial V k) idx' idx (g idx') hne.symm
  · exact fun h ↦ absurd (Finset.mem_univ idx) h

omit [Fintype V] in
private noncomputable def koszulHomotopyFree {J : Type u} [Fintype J] [DecidableEq J]
    (deg : J → ℤ) (j : ℤ) (q : ℕ) :
    koszulTerm (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) j q →ₗ[k]
      koszulTerm (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) j (q + 1)
    where
  toFun x U := by
    have hU : U.1.Nonempty := Finset.card_pos.mp (by rw [U.2]; omega)
    let u₀ := U.1.min' hU
    let S₀ : koszulIdx V q := ⟨U.1.erase u₀, by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), U.2]; rfl⟩
    refine ⟨∑ idx' : J, DirectSum.of (fun _ : J ↦ MvPolynomial V k) idx'
        (divMinVar u₀ ((x S₀).1 idx')),
      (TauCeti.GradedModuleCat.mem_free_piece_iff _ _ _ _).mpr fun idx ↦ ?_⟩
    rw [sum_of_apply]
    have hmem := (TauCeti.GradedModuleCat.mem_free_piece_iff _ _ _ _).mp (x S₀).2 idx
    have h1 := divMinVar_mem_grade u₀ hmem
    rwa [show j - (q : ℤ) - deg idx - 1 = j - ((q + 1 : ℕ) : ℤ) - deg idx by
      push_cast; ring] at h1
  map_add' x₁ x₂ := by
    refine funext fun U ↦ Subtype.ext <| DFinsupp.ext fun idx ↦ ?_
    dsimp only [Pi.add_apply]
    rw [sum_of_apply, Submodule.coe_add, DirectSum.add_apply, map_add,
      Submodule.coe_add, DirectSum.add_apply, sum_of_apply, sum_of_apply]
  map_smul' r x := by
    refine funext fun U ↦ Subtype.ext <| DFinsupp.ext fun idx ↦ ?_
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    simp only [SetLike.val_smul, DirectSum.smul_apply, sum_of_apply, map_smul]

omit [Fintype V] in
private theorem koszulHomotopyFree_apply {J : Type u} [Fintype J] [DecidableEq J]
    (deg : J → ℤ) (j : ℤ) (q : ℕ)
    (x : koszulTerm (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) j q)
    (U : koszulIdx V (q + 1)) (hU : U.1.Nonempty) (idx : J) :
    ((koszulHomotopyFree deg j q x U).1 idx) =
      divMinVar (U.1.min' hU) ((x ⟨U.1.erase (U.1.min' hU), by
        rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), U.2]; rfl⟩).1 idx) :=
  sum_of_apply _ idx

omit [Fintype V] in
private lemma koszulSign_eq_one_of_forall_le {S : Finset V} {v : V} (h : ∀ u ∈ S, v ≤ u) :
    (S.koszulSign v : k) = 1 := by
  have hemp : {u ∈ S | u < v} = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
      not_lt_of_ge (h u (Finset.mem_filter.mp hu).1) (Finset.mem_filter.mp hu).2
  simp [Finset.koszulSign_apply, hemp]

private theorem koszulFree_homotopy_id {J : Type u} [Fintype J] [DecidableEq J]
    (deg : J → ℤ) (j : ℤ) (p : ℕ)
    (c : koszulTerm (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) j (p + 1)) :
    koszulDiff _ j (p + 1) (koszulHomotopyFree deg j (p + 1) c) +
      koszulHomotopyFree deg j p (koszulDiff _ j p c) = c := by
  ext W : 2
  refine DFinsupp.ext fun idx ↦ MvPolynomial.ext _ _ fun ν ↦ ?_
  have hW : W.1.Nonempty := Finset.card_pos.mp (by rw [W.2]; omega)
  set w₀ := W.1.min' hW
  let S₀ : koszulIdx V p := ⟨W.1.erase w₀, by
    rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), W.2]; rfl⟩
  change ((koszulDiff _ j (p + 1) (koszulHomotopyFree deg j (p + 1) c) W :
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) idx +
    (koszulHomotopyFree deg j p (koszulDiff _ j p c) W :
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) idx).coeff ν =
    ((c W : TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) idx).coeff ν
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hlhs1 : ((koszulDiff _ j (p + 1) (koszulHomotopyFree deg j (p + 1) c) W :
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) idx).coeff ν =
      ∑ x ∈ W.1ᶜ.attach, (W.1.koszulSign x.1 : k) *
        (MvPolynomial.X x.1 * divMinVar ((insert x.1 W.1).min' (Finset.insert_nonempty _ _))
          ((c ⟨(insert x.1 W.1).erase ((insert x.1 W.1).min' (Finset.insert_nonempty _ _)), by
            rw [Finset.card_erase_of_mem (Finset.min'_mem _ _),
              Finset.card_insert_of_notMem (Finset.mem_compl.mp x.2), W.2]; omega⟩).1 idx)).coeff
              ν := by
    rw [coe_koszulDiff_apply, DFinsupp.finsetSum_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [DFinsupp.coe_smul, Pi.smul_apply, DFinsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      MvPolynomial.coeff_smul, smul_eq_mul,
      koszulHomotopyFree_apply deg j (p + 1) c _ (Finset.insert_nonempty _ _) idx]
    dsimp only [koszulInsert]
  have hlhs2 : ((koszulHomotopyFree deg j p (koszulDiff _ j p c) W :
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) idx).coeff ν =
      if ∀ z ∈ ν.support, w₀ ≤ z then
        ∑ x ∈ (S₀.1ᶜ).attach, (S₀.1.koszulSign x.1 : k) *
          (MvPolynomial.X x.1 * ((c (koszulInsert S₀ (Finset.mem_compl.mp x.2))).1 idx)).coeff
            (ν + Finsupp.single w₀ 1)
      else 0 := by
    rw [koszulHomotopyFree_apply deg j p (koszulDiff _ j p c) W hW idx, coeff_divMinVar]
    split_ifs with hle
    · rw [coe_koszulDiff_apply, DFinsupp.finsetSum_apply, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [DFinsupp.coe_smul, Pi.smul_apply, DFinsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        MvPolynomial.coeff_smul, smul_eq_mul]
    · rfl
  rw [hlhs1, hlhs2]
  have hw₀_mem : w₀ ∈ W.1 := Finset.min'_mem W.1 hW
  by_cases hle : ∀ z ∈ ν.support, w₀ ≤ z
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hS₀_compl : S₀.1ᶜ = insert w₀ W.1ᶜ := by
      ext z; simp only [S₀, Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      by_cases hzw : z = w₀
      · subst hzw; simp [hw₀_mem]
      · simp [hzw]
    have hw₀_not_compl : w₀ ∉ W.1ᶜ := by simp [hw₀_mem]
    have hsplit : ∑ x ∈ (S₀.1ᶜ).attach, (S₀.1.koszulSign x.1 : k) *
        (MvPolynomial.X x.1 * ((c (koszulInsert S₀ (Finset.mem_compl.mp x.2))).1 idx)).coeff
          (ν + Finsupp.single w₀ 1) =
        ((c W).1 idx).coeff ν + ∑ x ∈ W.1ᶜ.attach, (S₀.1.koszulSign x.1 : k) *
          (MvPolynomial.X x.1 * ((c ⟨insert x.1 S₀.1, by
            have hx : x.1 ∉ S₀.1 := fun hm ↦ (Finset.mem_compl.mp x.2) (Finset.erase_subset _ _ hm)
            rw [Finset.card_insert_of_notMem hx, S₀.2]⟩).1 idx)).coeff
            (ν + Finsupp.single w₀ 1) := by
      let fS : V → k := fun v ↦ if hv : v ∉ S₀.1 then
        (S₀.1.koszulSign v : k) * (MvPolynomial.X v * ((c ⟨insert v S₀.1, by
          rw [Finset.card_insert_of_notMem hv, S₀.2]⟩).1 idx)).coeff (ν + Finsupp.single w₀ 1)
        else 0
      have h1 : ∑ x ∈ (S₀.1ᶜ).attach, (S₀.1.koszulSign x.1 : k) *
          (MvPolynomial.X x.1 * ((c (koszulInsert S₀ (Finset.mem_compl.mp x.2))).1 idx)).coeff
            (ν + Finsupp.single w₀ 1) = ∑ v ∈ S₀.1ᶜ, fS v := by
        rw [← Finset.sum_attach (S₀.1ᶜ) fS]
        exact Finset.sum_congr rfl fun x _ ↦ by
          have hxS : x.1 ∉ S₀.1 := Finset.mem_compl.mp x.2
          dsimp only [fS]
          split_ifs; rfl
      rw [h1, hS₀_compl, Finset.sum_insert hw₀_not_compl]
      congr 1
      · have hw0_not : w₀ ∉ S₀.1 := Finset.notMem_erase w₀ W.1
        dsimp only [fS]
        split_ifs
        have hsign0 : (S₀.1.koszulSign w₀ : k) = 1 :=
          koszulSign_eq_one_of_forall_le fun u hu ↦
            Finset.min'_le W.1 u (Finset.erase_subset _ _ hu)
        have hcW : c ⟨insert w₀ S₀.1, by rw [Finset.card_insert_of_notMem hw0_not, S₀.2]⟩ =
            c W := congrArg c (Subtype.ext (Finset.insert_erase hw₀_mem))
        rw [hsign0, one_mul, hcW, add_comm ν, MvPolynomial.coeff_X_mul]
      · rw [← Finset.sum_attach (W.1ᶜ) fS]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : x.1 ∉ S₀.1 := fun hm ↦ (Finset.mem_compl.mp x.2) (Finset.erase_subset _ _ hm)
        dsimp only [fS]
        split_ifs; rfl
    rw [hsplit, ← add_assoc, add_comm _ (((c W).1 idx).coeff ν), add_assoc]
    refine add_eq_left.mpr ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hxW : x.1 ∉ W.1 := Finset.mem_compl.mp x.2
    have hxw₀ : x.1 ≠ w₀ := fun heq ↦ hxW (heq ▸ hw₀_mem)
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul']
    have hmem_iff : x.1 ∈ (ν + Finsupp.single w₀ 1).support ↔ x.1 ∈ ν.support := by
      simp [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hxw₀]
    by_cases hxν : x.1 ∈ ν.support
    · have hxν' : x.1 ∈ (ν + Finsupp.single w₀ 1).support := hmem_iff.mpr hxν
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hxν h, ite_eq_left_iff.mpr fun h ↦ absurd hxν' h]
      have hw₀_lt_x : w₀ < x.1 := lt_of_le_of_ne (hle x.1 hxν) hxw₀.symm
      have hmin_eq : (insert x.1 W.1).min' (Finset.insert_nonempty _ _) = w₀ := by
        refine le_antisymm (Finset.min'_le _ w₀ (Finset.mem_insert_of_mem hw₀_mem))
          (Finset.le_min' _ _ _ fun z hz ↦ ?_)
        rcases Finset.mem_insert.mp hz with rfl | hzW
        · exact hw₀_lt_x.le
        · exact Finset.min'_le W.1 z hzW
      have herase_eq : (insert x.1 W.1).erase
          ((insert x.1 W.1).min' (Finset.insert_nonempty _ _)) = insert x.1 S₀.1 := by
        rw [hmin_eq, Finset.erase_insert_of_ne hxw₀]
      have hxS : x.1 ∉ S₀.1 := fun hm ↦ hxW (Finset.erase_subset _ _ hm)
      have hdiv_eq : ∀ pf₁,
          divMinVar ((insert x.1 W.1).min' (Finset.insert_nonempty _ _))
            ((c ⟨(insert x.1 W.1).erase ((insert x.1 W.1).min' (Finset.insert_nonempty _ _)),
              pf₁⟩).1 idx) =
          divMinVar w₀ ((c ⟨insert x.1 S₀.1, by
            rw [Finset.card_insert_of_notMem hxS, S₀.2]⟩).1 idx) := fun pf₁ ↦
        congrArg₂ (fun u f ↦ divMinVar u f) hmin_eq
          (congrArg (fun u ↦ (c u).1 idx) (Subtype.ext herase_eq))
      rw [hdiv_eq _]
      generalize ((c ⟨insert x.1 S₀.1, _⟩).1 idx) = g
      rw [coeff_divMinVar]
      have hle' : ∀ z ∈ (ν - Finsupp.single x.1 1).support, w₀ ≤ z := fun z hz ↦
        hle z (Finsupp.mem_support_iff.mpr fun hz0 ↦
          Finsupp.mem_support_iff.mp hz (by simp [hz0]))
      split_ifs
      have htsub : ν - Finsupp.single x.1 1 + Finsupp.single w₀ 1 =
          ν + Finsupp.single w₀ 1 - Finsupp.single x.1 1 := by
        ext z
        by_cases hzx : z = x.1
        · subst hzx
          have hx1 : 1 ≤ ν x.1 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hxν)
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hxw₀]; omega
        · simp [Finsupp.single_eq_of_ne hzx]
      rw [htsub, show S₀.1 = W.1.erase w₀ from rfl,
        Finset.koszulSign_erase_of_gt W.1 hw₀_mem hw₀_lt_x]
      ring
    · have hxν' : x.1 ∉ (ν + Finsupp.single w₀ 1).support := mt hmem_iff.mp hxν
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxν,
        ite_eq_right_iff.mpr fun h ↦ absurd h hxν']
      ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, add_zero]
    push Not at hle
    obtain ⟨z₀, hz₀, hz₀_lt⟩ := hle
    have hν_ne : ν.support.Nonempty := ⟨z₀, hz₀⟩
    let vmin := ν.support.min' hν_ne
    have hvmin_mem : vmin ∈ ν.support := Finset.min'_mem _ hν_ne
    have hvmin_lt_w₀ : vmin < w₀ := lt_of_le_of_lt (Finset.min'_le _ z₀ hz₀) hz₀_lt
    have hvmin_not_W : vmin ∉ W.1 := fun hm ↦ not_lt_of_ge (Finset.min'_le W.1 vmin hm) hvmin_lt_w₀
    let xmin : {u // u ∈ W.1ᶜ} := ⟨vmin, Finset.mem_compl.mpr hvmin_not_W⟩
    rw [Finset.sum_eq_single xmin]
    · dsimp only [xmin]
      rw [MvPolynomial.coeff_X_mul', ite_eq_left_iff.mpr fun h ↦ absurd hvmin_mem h]
      have hmin_eq : (insert vmin W.1).min' (Finset.insert_nonempty _ _) = vmin := by
        refine le_antisymm (Finset.min'_le _ vmin (Finset.mem_insert_self _ _))
          (Finset.le_min' _ _ _ fun z hz ↦ ?_)
        rcases Finset.mem_insert.mp hz with rfl | hzW
        · exact le_rfl
        · exact (hvmin_lt_w₀.trans_le (Finset.min'_le W.1 z hzW)).le
      have hdiv_eq : ∀ pf₁,
          divMinVar ((insert vmin W.1).min' (Finset.insert_nonempty _ _))
            ((c ⟨(insert vmin W.1).erase
              ((insert vmin W.1).min' (Finset.insert_nonempty _ _)), pf₁⟩).1 idx) =
          divMinVar vmin ((c W).1 idx) := fun _ ↦
        congrArg₂ (fun u f ↦ divMinVar u f) hmin_eq (congrArg (fun u ↦ (c u).1 idx)
          (Subtype.ext (by dsimp only; rw [hmin_eq, Finset.erase_insert hvmin_not_W])))
      have hsign1 : (W.1.koszulSign vmin : k) = 1 :=
        koszulSign_eq_one_of_forall_le fun u hu ↦
          (hvmin_lt_w₀.trans_le (Finset.min'_le W.1 u hu)).le
      have hle_vmin : ∀ z ∈ (ν - Finsupp.single vmin 1).support, vmin ≤ z := fun z hz ↦
        Finset.min'_le _ z (Finsupp.mem_support_iff.mpr fun hz0 ↦
          Finsupp.mem_support_iff.mp hz (by simp [hz0]))
      have htsub : ν - Finsupp.single vmin 1 + Finsupp.single vmin 1 = ν :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvmin_mem)))
      rw [hdiv_eq _, hsign1, one_mul, coeff_divMinVar]
      split_ifs
      rw [htsub]
    · intro x _ hxne
      have hxvmin : x.1 ≠ vmin := fun heq ↦ hxne (Subtype.ext heq)
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hxν
      · generalize ((c ⟨(insert x.1 W.1).erase _, _⟩).1 idx) = g
        rw [coeff_divMinVar]
        split_ifs with hall
        · have hvmin_in : vmin ∈ (ν - Finsupp.single x.1 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne hxvmin.symm, tsub_zero]
            exact Finsupp.mem_support_iff.mp hvmin_mem
          have hmin_le : vmin < (insert x.1 W.1).min' (Finset.insert_nonempty _ _) := by
            refine (Finset.lt_min'_iff _ _).mpr fun z hz ↦ ?_
            rcases Finset.mem_insert.mp hz with rfl | hzW
            · exact lt_of_le_of_ne (Finset.min'_le _ x.1 hxν) hxvmin.symm
            · exact hvmin_lt_w₀.trans_le (Finset.min'_le W.1 z hzW)
          exact False.elim (not_lt_of_ge (hall vmin hvmin_in) hmin_le)
        · exact mul_zero _
      · exact mul_zero _
    · exact fun h ↦ absurd (Finset.mem_attach _ xmin) h

private theorem koszulExact_free_succ {J : Type u} [Finite J] (deg : J → ℤ) (j : ℤ) (p : ℕ) :
    koszulExact (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) j (p + 1) := by
  have := Fintype.ofFinite J
  let := Classical.decEq J
  intro c hc
  refine ⟨koszulHomotopyFree deg j (p + 1) c, ?_⟩
  have hid := koszulFree_homotopy_id deg j p c
  rwa [LinearMap.mem_ker.mp hc, map_zero, add_zero] at hid

private theorem mem_range_koszulDiff_free_zero_of_coeff_zero {J : Type u} [Finite J]
    (deg : J → ℤ) {j : ℤ}
    {c : koszulTerm (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) j 0}
    (h0 : ∀ idx : J, ((c ⟨∅, Finset.card_empty⟩).1 idx).coeff 0 = 0) :
    c ∈ LinearMap.range (koszulDiff _ j 0) := by
  have := Fintype.ofFinite J
  let := Classical.decEq J
  let emp : koszulIdx V 0 := ⟨∅, Finset.card_empty⟩
  refine ⟨koszulHomotopyFree deg j 0 c, ?_⟩
  ext S : 2
  have hS : S = emp := Subtype.ext (Finset.card_eq_zero.mp S.2)
  subst hS
  refine DFinsupp.ext fun idx ↦ ?_
  have hlhs := coe_koszulDiff_apply
    (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) j 0
    (koszulHomotopyFree deg j 0 c) emp
  change ((koszulDiff (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) j 0
    (koszulHomotopyFree deg j 0 c) emp :
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) idx) = (c emp).1 idx
  rw [hlhs, DFinsupp.finsetSum_apply]
  conv_rhs => rw [eq_sum_X_mul_divMinVar_of_coeff_zero (h0 idx)]
  rw [← Finset.sum_attach Finset.univ
    (fun v ↦ MvPolynomial.X v * divMinVar v ((c emp).1 idx))]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1, Finset.mem_univ x.1⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {y : V // y ∈ Finset.univ} → V) h))
    (fun y _ ↦ ⟨⟨y.1, by simp [emp]⟩, Finset.mem_attach _ _, rfl⟩) fun x _ ↦ ?_
  have hsign : (emp.1.koszulSign x.1 : k) = 1 := by simp [emp]
  let K := koszulInsert emp (Finset.mem_compl.mp x.2)
  have hK : K.1.Nonempty := Finset.card_pos.mp (by rw [K.2]; omega)
  have hU := koszulHomotopyFree_apply deg j 0 c K hK idx
  have hmin : K.1.min' hK = x.1 := by simp [K, koszulInsert, emp]
  have herase : (⟨K.1.erase (K.1.min' hK), by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ hK), K.2]⟩ : koszulIdx V 0) = emp :=
    Subtype.ext (by
      dsimp only; rw [hmin]; change (insert x.1 emp.1).erase x.1 = emp.1
      exact Finset.erase_insert (Finset.mem_compl.mp x.2))
  rw [DFinsupp.coe_smul, Pi.smul_apply, hsign, one_smul,
    DFinsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hU]
  exact congrArg (MvPolynomial.X x.1 * ·)
    (congrArg₂ (fun u f ↦ divMinVar u f) hmin (congrArg (fun u ↦ (c u).1 idx) herase))

private theorem koszulExact_free_zero_iff {J : Type u} [Finite J] (deg : J → ℤ) (j : ℤ) :
    koszulExact (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) j 0 ↔
      ∀ idx : J, deg idx ≠ j := by
  classical
  let emp : koszulIdx V 0 := ⟨∅, Finset.card_empty⟩
  refine ⟨fun hsurj idx hdeg ↦ ?_, fun hne c ↦ ?_⟩
  · subst hdeg
    let gen : (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg).grading.piece
        (deg idx - (0 : ℕ)) :=
      ⟨TauCeti.GradedModuleCat.freeGenerator idx, by
        simpa using TauCeti.GradedModuleCat.freeGenerator_mem_free_piece
          (𝒜 := TauCeti.mvPolynomialGrade V k) (d := deg) idx⟩
    obtain ⟨x, hx⟩ := hsurj (fun _ ↦ gen)
    have hval : (koszulDiff _ (deg idx) 0 x emp :
        TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg) =
        TauCeti.GradedModuleCat.freeGenerator idx :=
      congrArg Subtype.val (congrFun hx emp)
    have h1 := congrArg (fun f :
        TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) deg ↦ (f idx).coeff 0) hval
    rw [TauCeti.GradedModuleCat.freeGenerator_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
    rw [coe_koszulDiff_apply, DFinsupp.finsetSum_apply, MvPolynomial.coeff_sum]
      at h1
    have hsum0 : ∑ u ∈ (emp.1ᶜ).attach,
        (((emp.1.koszulSign u.1 : k) • (MvPolynomial.X u.1 *
          ((x (koszulInsert emp (Finset.mem_compl.mp u.2))).1 idx))) : MvPolynomial V k).coeff 0 =
        0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X_mul']; simp
    have h10 : (0 : k) = 1 := hsum0.symm.trans (h1.trans (by simp))
    exact zero_ne_one h10
  · refine mem_range_koszulDiff_free_zero_of_coeff_zero deg fun idx ↦ ?_
    have hmem := (TauCeti.GradedModuleCat.mem_free_piece_iff _ _ _ _).mp (c emp).2 idx
    simp only [Nat.cast_zero, sub_zero] at hmem
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr (hne idx).symm) with hneg | hpos
    · have hz : (c emp).1 idx = 0 :=
        (Submodule.mem_bot k).mp (TauCeti.mvPolynomialGrade_of_neg V k hneg ▸ hmem)
      change ((c emp).1 idx).coeff 0 = 0
      rw [hz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · lift j - deg idx to ℕ using hpos.le with q hq
      rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hmem
      exact hmem.coeff_eq_zero (by simp; omega)

private noncomputable def syzygyObj
    {M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)}
    (r : TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      M.grading) : ℕ → TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)
  | 0 => M
  | 1 => TauCeti.GradedModuleCat.kernelObj r.augmentation
  | m + 2 => TauCeti.GradedModuleCat.kernelObj (r.differential m)

private noncomputable def syzygyIncl
    {M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)}
    (r : TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      M.grading) : (m : ℕ) → syzygyObj r (m + 1) ⟶ r.termObj m
  | 0 => TauCeti.GradedModuleCat.kernelι r.augmentation
  | m + 1 => TauCeti.GradedModuleCat.kernelι (r.differential m)

private noncomputable def syzygyProj
    {M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)}
    (r : TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      M.grading) : (m : ℕ) → r.termObj m ⟶ syzygyObj r m
  | 0 => r.augmentation
  | 1 => (Limits.KernelFork.IsLimit.lift' (TauCeti.GradedModuleCat.kernelIsLimit r.augmentation)
      (r.differential 0) r.differential_zero_comp_augmentation).1
  | m + 2 =>
      (Limits.KernelFork.IsLimit.lift' (TauCeti.GradedModuleCat.kernelIsLimit (r.differential m))
        (r.differential (m + 1)) (r.differential_comp_differential m)).1

/-- A graded Betti number `polyBetti M i j` vanishes if and only if the graded Koszul complex of
`M` is exact at homological degree `i` and internal degree `j`. -/
theorem polyBetti_eq_zero_iff_koszulExact
    (M : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (i : ℕ) (j : ℤ) :
    TauCeti.polyBetti M i j = 0 ↔ koszulExact M j i := by
  classical
  obtain ⟨I, hIfin, d, r, hr, hiso⟩ := TauCeti.exists_minimal_free_resolution M
  let e : ∀ n, r.termObj n ≅ TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (d n) :=
    fun n ↦ Classical.choice (hiso n)
  have hinj : ∀ m, Function.Injective (syzygyIncl r m).hom := by
    intro m; cases m <;> exact Subtype.val_injective
  have hproj_incl : ∀ m, syzygyProj r (m + 1) ≫ syzygyIncl r m = r.differential m := by
    intro m; cases m <;> exact (Limits.KernelFork.IsLimit.lift' _ _ _).2
  have hcomp : ∀ m, syzygyIncl r m ≫ syzygyProj r m = 0 := by
    intro m; cases m with
    | zero => exact TauCeti.GradedModuleCat.kernelι_comp r.augmentation
    | succ m =>
        refine TauCeti.GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ hinj m ?_
        have hval := LinearMap.congr_fun
          (congrArg TauCeti.GradedModuleCat.Hom.hom (hproj_incl m))
          ((syzygyIncl r (m + 1)).hom x)
        have hki : (syzygyIncl r (m + 1) ≫ r.differential m).hom x = 0 := by
          cases m with
          | zero => exact LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom
              (TauCeti.GradedModuleCat.kernelι_comp (r.differential 0))) x
          | succ m => exact LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom
              (TauCeti.GradedModuleCat.kernelι_comp (r.differential (m + 1)))) x
        change (syzygyIncl r m).hom ((syzygyIncl r (m + 1) ≫ syzygyProj r (m + 1)).hom x) =
          (syzygyIncl r m).hom 0
        rw [map_zero]
        change (syzygyIncl r m).hom ((syzygyProj r (m + 1)).hom ((syzygyIncl r (m + 1)).hom x)) = 0
        change (syzygyProj r (m + 1) ≫ syzygyIncl r m).hom ((syzygyIncl r (m + 1)).hom x) =
          (r.differential m).hom ((syzygyIncl r (m + 1)).hom x) at hval
        exact hval.trans hki
  have hexact : ∀ m, Function.Exact (syzygyIncl r m).hom (syzygyProj r m).hom := by
    intro m; cases m with
    | zero =>
        intro x
        exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
    | succ m =>
        intro x
        have hval : ∀ x', (syzygyIncl r m).hom ((syzygyProj r (m + 1)).hom x') =
            (r.differential m).hom x' := fun x' ↦
          LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom (hproj_incl m)) x'
        refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
        · have hdx : (r.differential m).hom x = 0 := by rw [← hval x, hx, map_zero]
          cases m with
          | zero => exact ⟨⟨x, hdx⟩, rfl⟩
          | succ m => exact ⟨⟨x, hdx⟩, rfl⟩
        · refine hinj m ?_
          rw [map_zero, hval x, ← hy]
          cases m with
          | zero => exact y.2
          | succ m => exact y.2
  have hsurj : ∀ m, Function.Surjective (syzygyProj r m).hom := by
    intro m; cases m with
    | zero => exact r.surjective_π
    | succ m =>
        intro y
        have hval : ∀ x', (syzygyIncl r m).hom ((syzygyProj r (m + 1)).hom x') =
            (r.differential m).hom x' := fun x' ↦
          LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom (hproj_incl m)) x'
        cases m with
        | zero =>
            obtain ⟨x, hx⟩ := (r.exact_d_π y.1).mp y.2
            exact ⟨x, hinj 0 (by rw [hval x]; exact hx)⟩
        | succ m =>
            obtain ⟨x, hx⟩ := (r.exact_d_d m y.1).mp y.2
            exact ⟨x, hinj (m + 1) (by rw [hval x]; exact hx)⟩
  let emp : koszulIdx V 0 := ⟨∅, Finset.card_empty⟩
  have hkill : ∀ (m : ℕ) (a : koszulTerm (syzygyObj r (m + 1)) j 0),
      koszulMap (syzygyIncl r m) j 0 a ∈ LinearMap.range (koszulDiff (r.termObj m) j 0) := by
    intro m a
    have hpos : (syzygyIncl r m).hom (a emp).1 ∈
        (⨆ (q : ℤ) (_ : 0 < q), TauCeti.mvPolynomialGrade V k q) •
          (⊤ : Submodule k (r.termObj m)) := by
      cases m with
      | zero =>
          obtain ⟨y, hy⟩ := (r.exact_d_π (a emp).1.1).mp (a emp).1.2
          change ((a emp).1.1 : r.termObj 0) ∈ _
          rw [← hy]
          exact TauCeti.GradedProjectiveResolution.isMinimal_iff.mp hr 0 y
      | succ m =>
          obtain ⟨y, hy⟩ := (r.exact_d_d m (a emp).1.1).mp (a emp).1.2
          change ((a emp).1.1 : r.termObj (m + 1)) ∈ _
          rw [← hy]
          exact TauCeti.GradedProjectiveResolution.isMinimal_iff.mp hr (m + 1) y
    have hpos_free := map_mem_pos_smul (e m).hom hpos
    have hmem_range := mem_range_koszulDiff_free_zero_of_coeff_zero (d m)
      (c := koszulMap (e m).hom j 0 (koszulMap (syzygyIncl r m) j 0 a)) fun idx ↦ by
        rw [← MvPolynomial.constantCoeff_eq]
        exact constantCoeff_eq_zero_of_mem_pos_smul_free hpos_free idx
    obtain ⟨x, hx⟩ := hmem_range
    refine ⟨koszulMap (e m).inv j 1 x, ?_⟩
    rw [koszulDiff_koszulMap, hx, koszulMap_comp, (e m).hom_inv_id, koszulMap_id]
  have hterm_succ : ∀ (m p : ℕ), koszulExact (r.termObj m) j (p + 1) :=
    fun m p ↦ (koszulExact_of_iso (e m) j (p + 1)).mpr (koszulExact_free_succ (d m) j p)
  have hshift : ∀ (q m : ℕ), koszulExact (syzygyObj r m) j q ↔
      koszulExact (syzygyObj r (m + q)) j 0 := by
    intro q
    induction q with
    | zero => intro m; simp
    | succ q ih =>
        intro m
        cases q with
        | zero =>
            rw [koszulExact_one_iff (hcomp m) (hinj m) (hexact m) (hsurj m) (hterm_succ m 0)
              (hkill m)]
        | succ r =>
            rw [koszulExact_succ_succ_iff (hcomp m) (hinj m) (hexact m) (hsurj m)
              (hterm_succ m r) (hterm_succ m (r + 1)), ih (m + 1),
              show m + 1 + (r + 1) = m + (r + 2) by omega]
  have hbase : koszulExact (syzygyObj r i) j 0 ↔ ∀ idx : I i, d i idx ≠ j :=
    (koszulExact_zero_iff (hcomp i) (hexact i) (hsurj i) (hkill i)).trans
      ((koszulExact_of_iso (e i) j 0).trans (koszulExact_free_zero_iff (d i) j))
  rw [TauCeti.polyBetti_eq_card_of_minimal_free hr (e i) j, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  simpa only [Finset.mem_univ, true_implies, syzygyObj, zero_add, hbase.symm] using
    (hshift i 0).symm

end KoszulExactness

end Papers.arxiv_2502_07320
