module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen,
   "Complete and cocomplete Lie algebras with injective and projective properties",
   arXiv:2511.12531, https://arxiv.org/abs/2511.12531v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OuterAction
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Papers.arxiv_2511_12531.CocompleteCohomology

import PaperLib.LinearAlgebra.Eigenspace.BaseChange
import PaperLib.LinearAlgebra.Eigenspace.Dual
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Almost Abelian Cocomplete Lie Algebras (`arXiv:2511.12531`, Section 4.2 & Theorem 3)

This module formalizes Section 4.2 and Theorem 3 of `arXiv:2511.12531`:

1. **Almost abelian Lie algebras** (`IsAlmostAbelian`,
   `exists_codimOne_abelian_ideal_of_isAlmostAbelian`,
   `derivedSeries_two_eq_bot_of_isAlmostAbelian`, `almostAbelianDeriv`, `almostAbelianLie`,
   `exists_almostAbelianLie_equiv`, `lieEquiv_almostAbelianLie_of_isAlmostAbelian`): every
   non-abelian finite-dimensional Lie algebra with a codimension-1 abelian subalgebra admits a
   codimension-1 abelian ideal, is 2-step solvable, and is isomorphic to
   `AbelianLie (Fin n → K) ⋊⁅almostAbelianDeriv D⁆ AbelianLie K` for a nonzero
   `D : Module.End K (Fin n → K)`.
2. **Second cohomology of almost abelian Lie algebras** (`dualCancelSubmodule`,
   `secondCohomology_almostAbelianLie_equiv`): computation of `H²(V ⋊_D K, K)` as the direct
   product of `D`-cancelled alternating 2-forms on `V` and `V^* / im D^T`.
3. **Classification criterion for cocompleteness** (`isCocomplete_almostAbelianLie_iff_algClosed`,
   `isCocomplete_almostAbelianLie_iff_complex`, `isCocomplete_almostAbelianLie_iff_real`): over
   an algebraically closed field of characteristic zero (in particular `ℂ`) or over `ℝ`,
   `almostAbelianLie D` is cocomplete if and only if `D` is invertible and `D` (or `D ⊗_ℝ id_ℂ`
   when `K = ℝ`) has no pair of eigenvalues summing to zero.

## Main declarations

* `Papers.arxiv_2511_12531.IsAlmostAbelian`,
  `Papers.arxiv_2511_12531.exists_codimOne_abelian_ideal_of_isAlmostAbelian`,
  `Papers.arxiv_2511_12531.derivedSeries_two_eq_bot_of_isAlmostAbelian`,
  `Papers.arxiv_2511_12531.almostAbelianDeriv`,
  `Papers.arxiv_2511_12531.almostAbelianLie`,
  `Papers.arxiv_2511_12531.lieEquiv_almostAbelianLie_of_isAlmostAbelian`
* `Papers.arxiv_2511_12531.dualCancelSubmodule`,
  `Papers.arxiv_2511_12531.secondCohomology_almostAbelianLie_equiv`
* `Papers.arxiv_2511_12531.isCocomplete_almostAbelianLie_iff_algClosed`,
  `Papers.arxiv_2511_12531.isCocomplete_almostAbelianLie_iff_complex`,
  `Papers.arxiv_2511_12531.isCocomplete_almostAbelianLie_iff_real`

## Source correspondence

* `ArXiv_Version.tex`: Subsection 4.2 (`D341`, `R342`, `L343`) and Theorem `thm3` (`thm3-1`,
  `thm3-2`).

## Formalization Notes

* None in statements; the backward direction of `thm3` is proved cleanly via generalized
  eigenspaces (`Module.End.maxGenEigenspace`) and their duals rather than assuming every
  endomorphism is diagonalizable.
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra LieModule.Cohomology Module
open scoped TensorProduct

section AlmostAbelianDefs

/-- A Lie algebra `C` over a field `K` is *almost abelian* if it is non-abelian and contains an
abelian Lie subalgebra `S` satisfying `Module.finrank K S + 1 = Module.finrank K C`. -/
def IsAlmostAbelian (K C : Type*) [Field K] [LieRing C] [LieAlgebra K C] : Prop :=
  ¬ IsLieAbelian C ∧
    ∃ S : LieSubalgebra K C, IsLieAbelian S ∧ Module.finrank K S + 1 = Module.finrank K C

/-- Definitional expansion of `IsAlmostAbelian`. -/
theorem isAlmostAbelian_def (K C : Type*) [Field K] [LieRing C] [LieAlgebra K C] :
    IsAlmostAbelian K C =
      (¬ IsLieAbelian C ∧
        ∃ S : LieSubalgebra K C,
          IsLieAbelian S ∧ Module.finrank K S + 1 = Module.finrank K C) := by
  rfl

private lemma isCompl_subalgebra_span_singleton
    {K C : Type*} [Field K] [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    {P : Submodule K C} (hdim : Module.finrank K P + 1 = Module.finrank K C)
    {y : C} (hy : y ∉ P) :
    IsCompl P (Submodule.span K {y}) := by
  have hy0 : y ≠ 0 := fun h0 ↦ hy (h0 ▸ P.zero_mem)
  have hdisj : Disjoint P (Submodule.span K {y}) :=
    Submodule.disjoint_span_singleton.mpr fun hyP ↦ absurd hyP hy
  have hfin1 : Module.finrank K (Submodule.span K {y}) = 1 := finrank_span_singleton hy0
  have hfin : Module.finrank K ↥(P ⊔ Submodule.span K {y}) = Module.finrank K C := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span K {y})
    rw [hdisj.eq_bot, finrank_bot K C, add_zero, hfin1] at hadd
    omega
  exact ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hfin)⟩

private lemma exists_functional_ker_eq_of_codimOne
    {K C : Type*} [Field K] [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    {P : Submodule K C} (hdim : Module.finrank K P + 1 = Module.finrank K C)
    {y : C} (hy : y ∉ P) :
    ∃ φ : C →ₗ[K] K, LinearMap.ker φ = P ∧ φ y = 1 := by
  have hy0 : y ≠ 0 := fun h0 ↦ hy (h0 ▸ P.zero_mem)
  have hc := isCompl_subalgebra_span_singleton hdim hy
  let proj := Submodule.projectionOnto (Submodule.span K {y}) P hc.symm
  let φ : C →ₗ[K] K := (LinearEquiv.coord K C y hy0).toLinearMap.comp proj
  refine ⟨φ, ?_, ?_⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.map_eq_zero_iff]
    exact Submodule.projectionOnto_apply_eq_zero_iff hc.symm
  · have hproj : proj y = ⟨y, Submodule.mem_span_singleton_self y⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hc.symm (Submodule.mem_span_singleton_self y)
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hproj]
    exact LinearEquiv.coord_self K C y hy0

/-- Every finite-dimensional almost abelian Lie algebra contains a codimension-`1` abelian
**ideal**. -/
theorem exists_codimOne_abelian_ideal_of_isAlmostAbelian
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (hC : IsAlmostAbelian K C) :
    ∃ I : LieIdeal K C, IsLieAbelian I ∧ Module.finrank K I + 1 = Module.finrank K C := by
  rcases hC with ⟨_, S, hSab, hSdim⟩
  by_cases hIdeal : ∀ x : C, ∀ s ∈ S, ⁅x, s⁆ ∈ S
  · refine ⟨{ toSubmodule := S.toSubmodule, lie_mem := fun {x s} hs ↦ hIdeal x s hs }, ?_, hSdim⟩
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
      simpa [Subtype.ext_iff] using trivial_lie_zero S S ⟨a, ha⟩ ⟨b, hb⟩⟩
  · push Not at hIdeal
    rcases hIdeal with ⟨y₀, s₁, hs₁, huS⟩
    let u : C := ⁅y₀, s₁⁆
    have hy₀ : y₀ ∉ S := fun hy ↦ huS (S.lie_mem hy hs₁)
    obtain ⟨φ, hker, hφy₀⟩ := exists_functional_ker_eq_of_codimOne hSdim hy₀
    have hφ_iff (z : C) : φ z = 0 ↔ z ∈ S := by
      rw [← LinearMap.mem_ker, hker]; rfl
    have hφu : φ u ≠ 0 := fun hu0 ↦ huS ((hφ_iff u).mp hu0)
    let adMap : C →ₗ[K] K := φ.comp (LieModule.toEnd K C C y₀)
    let W : Submodule K C := S.toSubmodule ⊓ LinearMap.ker adMap
    have hWS : W ≤ S.toSubmodule := inf_le_left
    have hSab' : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0 := fun a ha b hb ↦ by
      have h := trivial_lie_zero S S ⟨a, ha⟩ ⟨b, hb⟩
      simpa [Subtype.ext_iff] using h
    have hs₁W : s₁ ∉ W := by
      intro ⟨_, hker_ad⟩
      change adMap s₁ = 0 at hker_ad
      exact hφu hker_ad
    have hWdim : Module.finrank K W + 1 = Module.finrank K S := by
      let fS : S →ₗ[K] K := adMap.comp S.toSubmodule.subtype
      have hfS_ne : fS ≠ 0 := fun h0 ↦ hφu (LinearMap.congr_fun h0 ⟨s₁, hs₁⟩)
      have hker_fS : (LinearMap.ker fS).map S.toSubmodule.subtype = W := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.coe_subtype, fS, W, Submodule.mem_inf, LieSubalgebra.mem_toSubmodule]
        exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ⟨a.2, ha⟩, fun ⟨hxS, hxad⟩ ↦ ⟨⟨x, hxS⟩, hxad, rfl⟩⟩
      have hfin_ker : Module.finrank K (LinearMap.ker fS) = Module.finrank K W := by
        rw [← hker_fS]
        exact (Submodule.equivMapOfInjective S.toSubmodule.subtype
          Subtype.coe_injective (LinearMap.ker fS)).finrank_eq
      have hrange : LinearMap.range fS = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          have hle := Submodule.finrank_le (LinearMap.range fS)
          have hne : LinearMap.range fS ≠ ⊥ := mt LinearMap.range_eq_bot.mp hfS_ne
          have _ : Nontrivial (LinearMap.range fS) := Submodule.nontrivial_iff_ne_bot.mpr hne
          have hpos : 0 < Module.finrank K (LinearMap.range fS) := Module.finrank_pos
          rw [finrank_self] at hle ⊢
          omega)
      have hrk := LinearMap.finrank_range_add_finrank_ker fS
      rw [hrange, finrank_top, finrank_self, hfin_ker, add_comm] at hrk
      exact hrk
    have huW : u ∉ W := fun ⟨huS', _⟩ ↦ huS huS'
    have hdisjWu : Disjoint W (Submodule.span K {u}) :=
      Submodule.disjoint_span_singleton.mpr fun huW' ↦ absurd huW' huW
    let Isub : Submodule K C := W ⊔ Submodule.span K {u}
    have hu0 : u ≠ 0 := fun h0 ↦ huS (by simp [u, h0])
    have hIdim : Module.finrank K Isub + 1 = Module.finrank K C := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {u})
      rw [hdisjWu.eq_bot, finrank_bot K C, add_zero, finrank_span_singleton hu0] at hadd
      change Module.finrank K Isub = Module.finrank K W + 1 at hadd
      omega
    have hIab : ∀ a ∈ Isub, ∀ b ∈ Isub, ⁅a, b⁆ = 0 := by
      have hwu : ∀ w ∈ W, ⁅u, w⁆ = 0 := fun w ⟨hwS, hwad⟩ ↦ by
        have h1 : ⁅s₁, w⁆ = 0 := hSab' s₁ hs₁ w hwS
        have h2 : ⁅y₀, w⁆ ∈ S := (hφ_iff _).mp (LinearMap.mem_ker.mp hwad)
        have h3 : ⁅s₁, ⁅y₀, w⁆⁆ = 0 := hSab' s₁ hs₁ _ h2
        have hjac := leibniz_lie y₀ s₁ w
        rw [h1, h3, lie_zero, add_zero] at hjac
        exact hjac.symm
      intro a ha b hb
      rcases Submodule.mem_sup.mp ha with ⟨w₁, hw₁, _, hsp₁, rfl⟩
      rcases Submodule.mem_sup.mp hb with ⟨w₂, hw₂, _, hsp₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsp₁ with ⟨c₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsp₂ with ⟨c₂, rfl⟩
      have huw₁ : ⁅w₁, u⁆ = 0 := by rw [← lie_skew, hwu w₁ hw₁, neg_zero]
      rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, smul_lie, lie_smul,
        hSab' w₁ (hWS hw₁) w₂ (hWS hw₂), lie_self, smul_zero, smul_zero, add_zero,
        huw₁, hwu w₂ hw₂, smul_zero, smul_zero, zero_add, zero_add]
    have hs₁I : s₁ ∉ Isub := by
      intro hs₁mem
      rcases Submodule.mem_sup.mp hs₁mem with ⟨w, hw, _, hsp, heq⟩
      rcases Submodule.mem_span_singleton.mp hsp with ⟨c, rfl⟩
      have hcS : c • u ∈ S := by
        have hsub : s₁ - w ∈ S := S.sub_mem hs₁ (hWS hw)
        have heq' : c • u = s₁ - w := by rw [← heq]; abel
        rwa [heq']
      have hc0 : c = 0 := by
        by_contra hne
        exact huS (by simpa [hne] using S.smul_mem c⁻¹ hcS)
      rw [hc0, zero_smul, add_zero] at heq
      exact hs₁W (heq ▸ hw)
    have hIsup : Isub ⊔ Submodule.span K {s₁} = ⊤ :=
      (isCompl_subalgebra_span_singleton hIdim hs₁I).codisjoint.eq_top
    have hs₁_stable : ∀ x ∈ Isub, ⁅s₁, x⁆ ∈ Isub := fun x hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨w, hw, _, hsp, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsp with ⟨c, rfl⟩
      rw [lie_add, lie_smul, hSab' s₁ hs₁ w (hWS hw), zero_add]
      have hsu_diff : u - φ u • y₀ ∈ S := by
        rw [← hφ_iff, map_sub, map_smul, hφy₀, smul_eq_mul, mul_one, sub_self]
      have hlie_su : ⁅s₁, u⁆ = -(φ u) • u := by
        have h0 : ⁅s₁, u - φ u • y₀⁆ = 0 := hSab' s₁ hs₁ _ hsu_diff
        rw [lie_sub, lie_smul, sub_eq_zero] at h0
        rw [h0, ← lie_skew, smul_neg, neg_smul]
      rw [hlie_su, ← smul_assoc]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    refine ⟨{ toSubmodule := Isub, lie_mem := fun {d x} hx ↦ ?_ }, ?_, hIdim⟩
    · have hd : d ∈ Isub ⊔ Submodule.span K {s₁} := hIsup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hd with ⟨i, hi, _, hsp, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsp with ⟨b, rfl⟩
      rw [add_lie, smul_lie, hIab i hi x hx, zero_add]
      exact Isub.smul_mem b (hs₁_stable x hx)
    · exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (hIab a ha b hb)⟩

private lemma isLieAbelian_of_finrank_le_one
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : Module.finrank K L ≤ 1) : IsLieAbelian L := by
  refine ⟨fun x y ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · have : Subsingleton L := Module.finrank_zero_iff.mp h0
    exact Subsingleton.elim _ _
  · obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp h1
    obtain ⟨a, rfl⟩ := hv.2 x
    obtain ⟨b, rfl⟩ := hv.2 y
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- Every finite-dimensional almost abelian Lie algebra is 2-step solvable:
`LieAlgebra.derivedSeries K C 2 = ⊥`. -/
theorem derivedSeries_two_eq_bot_of_isAlmostAbelian
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (hC : IsAlmostAbelian K C) :
    LieAlgebra.derivedSeries K C 2 = ⊥ := by
  obtain ⟨I, hIab, hIdim⟩ := exists_codimOne_abelian_ideal_of_isAlmostAbelian hC
  have hQdim : Module.finrank K (C ⧸ I) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank I.toSubmodule
    change Module.finrank K (C ⧸ I) + Module.finrank K I = Module.finrank K C at h
    omega
  have _ : IsLieAbelian (C ⧸ I) := isLieAbelian_of_finrank_le_one hQdim.le
  have hIbot : ⁅I, I⁆ = ⊥ := (LieSubmodule.lie_eq_bot_iff I I).mpr fun a ha b hb ↦ by
    have h := trivial_lie_zero I I ⟨a, ha⟩ ⟨b, hb⟩
    simpa [Subtype.ext_iff] using h
  have hder1 : LieAlgebra.derivedSeries K C 1 ≤ I := by
    have hmap : (LieAlgebra.derivedSeries K C 1).map I.mkQ =
        LieAlgebra.derivedSeries K (C ⧸ I) 1 :=
      LieIdeal.derivedSeries_map_eq 1 I.mkQ_surjective
    have hbot : LieAlgebra.derivedSeries K (C ⧸ I) 1 = ⊥ := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_eq_bot_iff]
      intro x _ y _
      exact trivial_lie_zero (C ⧸ I) (C ⧸ I) x y
    rw [hbot, LieIdeal.map_eq_bot_iff, I.mkQ_ker] at hmap
    exact hmap
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, ← le_bot_iff, ← hIbot]
  exact LieSubmodule.mono_lie hder1 hder1

/-- The Lie algebra homomorphism
`AbelianLie K →ₗ⁅K⁆ LieDerivation K (AbelianLie V) (AbelianLie V)` sending `t` to `t.val • D`. -/
def almostAbelianDeriv {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) :
    AbelianLie K →ₗ⁅K⁆ LieDerivation K (AbelianLie V) (AbelianLie V) where
  toFun t :=
    { toLinearMap :=
        { toFun := fun v ↦ ⟨t.val • D v.val⟩
          map_add' := fun v₁ v₂ ↦ by
            apply AbelianLie.ext
            change t.val • D (v₁.val + v₂.val) = t.val • D v₁.val + t.val • D v₂.val
            rw [map_add, smul_add]
          map_smul' := fun c v ↦ by
            apply AbelianLie.ext
            change t.val • D (c • v.val) = c • (t.val • D v.val)
            rw [map_smul, smul_comm] }
      leibniz' := fun _ _ ↦ by
        rw [AbelianLie.lie_eq_zero, AbelianLie.lie_eq_zero, AbelianLie.lie_eq_zero,
          sub_self, map_zero] }
  map_add' t₁ t₂ := by
    apply LieDerivation.ext; intro v; apply AbelianLie.ext
    change (t₁.val + t₂.val) • D v.val = t₁.val • D v.val + t₂.val • D v.val
    rw [add_smul]
  map_smul' c t := by
    apply LieDerivation.ext; intro v; apply AbelianLie.ext
    change (c • t.val) • D v.val = c • (t.val • D v.val)
    rw [smul_smul, smul_eq_mul]
  map_lie' {t₁ t₂} := by
    apply LieDerivation.ext; intro v; apply AbelianLie.ext
    rw [LieDerivation.commutator_apply]
    change ⁅t₁, t₂⁆.val • D v.val =
      t₁.val • D (t₂.val • D v.val) - t₂.val • D (t₁.val • D v.val)
    rw [AbelianLie.lie_eq_zero, AbelianLie.val_zero, zero_smul, map_smul, map_smul,
      smul_smul, smul_smul, mul_comm t₁.val t₂.val, sub_self]

/-- Definitional expansion of `almostAbelianDeriv`. -/
theorem almostAbelianDeriv_def {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) (t : AbelianLie K) (v : AbelianLie V) :
    almostAbelianDeriv D t v = ⟨t.val • D v.val⟩ := by
  rfl

/-- Evaluation of `almostAbelianDeriv D t v` on the underlying module `V`. -/
@[simp]
theorem almostAbelianDeriv_apply_val {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) (t : AbelianLie K) (v : AbelianLie V) :
    (almostAbelianDeriv D t v).val = t.val • D v.val := by
  rfl

/-- Scoped `Module.Finite` instance for `AbelianLie M`, enabling `FiniteDimensional` on
`almostAbelianLie D`. -/
scoped instance instModuleFiniteAbelianLie {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] : Module.Finite R (AbelianLie M) :=
  Module.Finite.equiv (AbelianLie.linearEquiv R M)

/-- The semidirect sum `AbelianLie V ⋊⁅almostAbelianDeriv D⁆ AbelianLie K` associated to an
endomorphism `D : Module.End K V`. -/
abbrev almostAbelianLie {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) : Type _ :=
  AbelianLie V ⋊⁅almostAbelianDeriv D⁆ AbelianLie K

/-- Exact Lie bracket formula in `almostAbelianLie D`. -/
theorem almostAbelianLie_lie_mk {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) (v₁ v₂ : AbelianLie V) (t₁ t₂ : AbelianLie K) :
    ⁅(⟨v₁, t₁⟩ : almostAbelianLie D), (⟨v₂, t₂⟩ : almostAbelianLie D)⁆ =
      ⟨⟨t₁.val • D v₂.val - t₂.val • D v₁.val⟩, 0⟩ := by
  rw [SemiDirectSum.lie_eq_mk_of_isLieAbelian]
  ext <;> simp

/-- `almostAbelianLie D` is almost abelian if and only if `D ≠ 0`. -/
theorem isAlmostAbelian_almostAbelianLie_iff
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Module.End K V) :
    IsAlmostAbelian K (almostAbelianLie D) ↔ D ≠ 0 := by
  constructor
  · intro ⟨hnonab, _⟩ h0
    apply hnonab
    refine ⟨fun ⟨v₁, t₁⟩ ⟨v₂, t₂⟩ ↦ ?_⟩
    rw [almostAbelianLie_lie_mk, h0]
    ext <;> simp
  · intro hD
    refine ⟨fun hab ↦ hD (LinearMap.ext fun v ↦ ?_),
      (SemiDirectSum.inl (almostAbelianDeriv D)).range, inferInstance, ?_⟩
    · have h := hab.trivial ⟨0, ⟨1⟩⟩ ⟨⟨v⟩, 0⟩
      rw [almostAbelianLie_lie_mk] at h
      have hv := congrArg (fun z : almostAbelianLie D ↦ z.left.val) h
      simpa using hv
    · have hinj : Function.Injective (SemiDirectSum.inl (almostAbelianDeriv D)) :=
        SemiDirectSum.inl_injective (almostAbelianDeriv D)
      have eInl : AbelianLie V ≃ₗ[K] (SemiDirectSum.inl (almostAbelianDeriv D)).range :=
        LinearEquiv.ofInjective (SemiDirectSum.inl (almostAbelianDeriv D)).toLinearMap hinj
      have hdimV : Module.finrank K (SemiDirectSum.inl (almostAbelianDeriv D)).range =
          Module.finrank K V := by
        rw [← eInl.finrank_eq, ← (AbelianLie.linearEquiv K V).finrank_eq]
      have hdimTotal : Module.finrank K (almostAbelianLie D) = Module.finrank K V + 1 := by
        rw [(SemiDirectSum.toProdl (almostAbelianDeriv D)).finrank_eq, Module.finrank_prod,
          ← (AbelianLie.linearEquiv K V).finrank_eq, ← (AbelianLie.linearEquiv K K).finrank_eq,
          finrank_self]
      rw [hdimV, hdimTotal]

private noncomputable def almostAbelianEquivOfIdeal
    {K C V : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    [AddCommGroup V] [Module K V]
    (I : LieIdeal K C) [IsLieAbelian I] (hIdim : Module.finrank K I + 1 = Module.finrank K C)
    (eI : ↥I ≃ₗ[K] V) (e₀ : C) (he₀ : e₀ ∉ I) :
    almostAbelianLie
      (eI.toLinearMap ∘ₗ (LieModule.toEnd K C ↥I e₀) ∘ₗ eI.symm.toLinearMap) ≃ₗ⁅K⁆ C := by
  let D : Module.End K V :=
    eI.toLinearMap ∘ₗ (LieModule.toEnd K C ↥I e₀) ∘ₗ eI.symm.toLinearMap
  have hD_coe (v : V) : (eI.symm (D v) : C) = ⁅e₀, (eI.symm v : C)⁆ := by
    simp only [D, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    rfl
  have hc : IsCompl I.toSubmodule (Submodule.span K {e₀}) :=
    isCompl_subalgebra_span_singleton hIdim he₀
  let φ : almostAbelianLie D →ₗ⁅K⁆ C :=
    { toFun := fun z ↦ (eI.symm z.left.val : C) + z.right.val • e₀
      map_add' := fun z w ↦ by
        change (eI.symm (z.left.val + w.left.val) : C) + (z.right.val + w.right.val) • e₀ =
          ((eI.symm z.left.val : C) + z.right.val • e₀) +
            ((eI.symm w.left.val : C) + w.right.val • e₀)
        rw [map_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun c z ↦ by
        change (eI.symm (c • z.left.val) : C) + (c * z.right.val) • e₀ =
          c • ((eI.symm z.left.val : C) + z.right.val • e₀)
        rw [map_smul, SetLike.val_smul, smul_add, smul_smul]
      map_lie' := fun {z w} ↦ by
        rcases z with ⟨v₁, t₁⟩
        rcases w with ⟨v₂, t₂⟩
        rw [almostAbelianLie_lie_mk]
        change (eI.symm (t₁.val • D v₂.val - t₂.val • D v₁.val) : C) + (0 : K) • e₀ =
          ⁅(eI.symm v₁.val : C) + t₁.val • e₀, (eI.symm v₂.val : C) + t₂.val • e₀⁆
        rw [zero_smul, add_zero, map_sub, map_smul, map_smul, Submodule.coe_sub,
          SetLike.val_smul, SetLike.val_smul, hD_coe, hD_coe]
        have hII : ⁅(eI.symm v₁.val : C), (eI.symm v₂.val : C)⁆ = 0 := by
          have h := trivial_lie_zero I I (eI.symm v₁.val) (eI.symm v₂.val)
          simpa [Subtype.ext_iff] using h
        rw [add_lie, lie_add, lie_add, hII, zero_add, lie_smul, smul_lie, smul_lie, lie_smul,
          lie_self, smul_zero, smul_zero, add_zero, ← lie_skew (eI.symm v₁.val : C) e₀,
          smul_neg, sub_eq_add_neg, add_comm] }
  refine LieEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [← LieHom.ker_eq_bot, eq_bot_iff]
    intro z hz
    rw [LieHom.mem_ker] at hz
    change (eI.symm z.left.val : C) + z.right.val • e₀ = 0 at hz
    have ht : z.right.val • e₀ ∈ I.toSubmodule := by
      have hneg : z.right.val • e₀ = -(eI.symm z.left.val : C) := eq_neg_of_add_eq_zero_right hz
      rw [hneg]
      exact I.neg_mem (eI.symm z.left.val).2
    have hzero : z.right.val = 0 := by
      by_contra ht0
      exact he₀ (by simpa [ht0] using I.smul_mem (z.right.val)⁻¹ ht)
    rw [hzero, zero_smul, add_zero] at hz
    have hv : z.left.val = 0 := eI.symm.injective (Subtype.ext (by simpa using hz))
    rcases z with ⟨⟨zv⟩, ⟨zt⟩⟩
    change zv = 0 at hv
    change zt = 0 at hzero
    subst hv hzero
    rfl
  · intro x
    have hx : x ∈ I.toSubmodule ⊔ Submodule.span K {e₀} :=
      hc.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨i, hi, _, hsp, rfl⟩
    rcases Submodule.mem_span_singleton.mp hsp with ⟨t, rfl⟩
    refine ⟨⟨⟨eI ⟨i, hi⟩⟩, ⟨t⟩⟩, ?_⟩
    simp [φ]

/-- Given a codimension-`1` abelian ideal `I` of `C`, there exists `D : Module.End K I` such that
`C` is isomorphic to `almostAbelianLie D`. -/
theorem exists_almostAbelianLie_equiv
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (I : LieIdeal K C) [IsLieAbelian I] (hIdim : Module.finrank K I + 1 = Module.finrank K C) :
    ∃ D : Module.End K ↥I, Nonempty (C ≃ₗ⁅K⁆ almostAbelianLie D) := by
  have hIne : I.toSubmodule ≠ ⊤ := fun htop ↦ by
    have h : Module.finrank K I = Module.finrank K C := by
      change Module.finrank K I.toSubmodule = Module.finrank K C
      rw [htop, finrank_top]
    omega
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : C, e₀ ∉ I := by
    by_contra hall
    push Not at hall
    exact hIne (eq_top_iff.mpr fun x _ ↦ hall x)
  exact ⟨_, ⟨(almostAbelianEquivOfIdeal I hIdim (LinearEquiv.refl K ↥I) e₀ he₀).symm⟩⟩

/-- Every finite-dimensional almost abelian Lie algebra `C` over `K` is isomorphic to
`almostAbelianLie D` for some nonzero `D : Module.End K (Fin n → K)` with
`n + 1 = Module.finrank K C`. -/
theorem lieEquiv_almostAbelianLie_of_isAlmostAbelian
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (hC : IsAlmostAbelian K C) :
    ∃ (n : ℕ) (D : Module.End K (Fin n → K)),
      n + 1 = Module.finrank K C ∧ D ≠ 0 ∧ Nonempty (C ≃ₗ⁅K⁆ almostAbelianLie D) := by
  obtain ⟨I, hIab, hIdim⟩ := exists_codimOne_abelian_ideal_of_isAlmostAbelian hC
  have hIne : I.toSubmodule ≠ ⊤ := fun htop ↦ by
    have h : Module.finrank K I = Module.finrank K C := by
      change Module.finrank K I.toSubmodule = Module.finrank K C
      rw [htop, finrank_top]
    omega
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : C, e₀ ∉ I := by
    by_contra hall
    push Not at hall
    exact hIne (eq_top_iff.mpr fun x _ ↦ hall x)
  let eI : ↥I ≃ₗ[K] (Fin (Module.finrank K I) → K) :=
    (Module.finBasisOfFinrankEq K (↥I) rfl).equivFun
  let D : Module.End K (Fin (Module.finrank K I) → K) :=
    eI.toLinearMap ∘ₗ (LieModule.toEnd K C ↥I e₀) ∘ₗ eI.symm.toLinearMap
  have eqv : C ≃ₗ⁅K⁆ almostAbelianLie D :=
    (almostAbelianEquivOfIdeal I hIdim eI e₀ he₀).symm
  have hD : D ≠ 0 := by
    rw [← isAlmostAbelian_almostAbelianLie_iff D]
    refine ⟨fun hab ↦ hC.1 ((lie_abelian_iff_equiv_lie_abelian eqv).mpr hab), ?_⟩
    obtain ⟨S, hSab, hSdim⟩ := hC.2
    refine ⟨S.map eqv.toLieHom, ?_, ?_⟩
    · exact ⟨fun ⟨_, ⟨a, ha, rfl⟩⟩ ⟨_, ⟨b, hb, rfl⟩⟩ ↦ by
        apply Subtype.ext
        change ⁅eqv.toLieHom a, eqv.toLieHom b⁆ = 0
        rw [← LieHom.map_lie]
        have h := trivial_lie_zero S S ⟨a, ha⟩ ⟨b, hb⟩
        have hab' : ⁅a, b⁆ = 0 := by simpa [Subtype.ext_iff] using h
        rw [hab', map_zero]⟩
    · have hinj : Function.Injective (eqv.toLieHom.toLinearMap.comp S.toSubmodule.subtype) :=
        eqv.injective.comp Subtype.coe_injective
      have eS : ↥S ≃ₗ[K] ↥(S.map eqv.toLieHom) :=
        (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ <| by
          ext x
          simp)
      rw [← eS.finrank_eq, ← eqv.toLinearEquiv.finrank_eq, hSdim]
  exact ⟨Module.finrank K I, D, hIdim, hD, ⟨eqv⟩⟩

end AlmostAbelianDefs

section AlmostAbelianCohomology

/-- The submodule of alternating 2-forms `ω` on `V` cancelled by `D`:
`∀ v₁ v₂, ω ![D v₁, v₂] + ω ![v₁, D v₂] = 0`. -/
def dualCancelSubmodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) : Submodule K (V [⋀^Fin 2]→ₗ[K] K) where
  carrier := {ω | ∀ v₁ v₂ : V, ω ![D v₁, v₂] + ω ![v₁, D v₂] = 0}
  zero_mem' _ _ := by simp
  add_mem' {ω₁ ω₂} h₁ h₂ v₁ v₂ := by
    simp only [add_apply]
    linear_combination h₁ v₁ v₂ + h₂ v₁ v₂
  smul_mem' c {ω} h v₁ v₂ := by
    simp only [smul_apply, smul_eq_mul]
    linear_combination c * h v₁ v₂

/-- Membership characterization for `dualCancelSubmodule D`. -/
@[simp]
theorem mem_dualCancelSubmodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) (ω : V [⋀^Fin 2]→ₗ[K] K) :
    ω ∈ dualCancelSubmodule D ↔ ∀ v₁ v₂ : V, ω ![D v₁, v₂] + ω ![v₁, D v₂] = 0 :=
  Iff.rfl

private def alternatingMapOfBilinear
    {K V N : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]
    (B : V →ₗ[K] V →ₗ[K] N) (hB : ∀ v : V, B v v = 0) :
    V [⋀^Fin 2]→ₗ[K] N where
  toFun v := B (v 0) (v 1)
  map_update_add' m i x y := by
    fin_cases i
    · change B (Function.update m 0 (x + y) 0) (Function.update m 0 (x + y) 1) =
        B (Function.update m 0 x 0) (Function.update m 0 x 1) +
        B (Function.update m 0 y 0) (Function.update m 0 y 1)
      simp [map_add]
    · change B (Function.update m 1 (x + y) 0) (Function.update m 1 (x + y) 1) =
        B (Function.update m 1 x 0) (Function.update m 1 x 1) +
        B (Function.update m 1 y 0) (Function.update m 1 y 1)
      simp [map_add]
  map_update_smul' m i c x := by
    fin_cases i
    · change B (Function.update m 0 (c • x) 0) (Function.update m 0 (c • x) 1) =
        c • B (Function.update m 0 x 0) (Function.update m 0 x 1)
      simp [map_smul]
    · change B (Function.update m 1 (c • x) 0) (Function.update m 1 (c • x) 1) =
        c • B (Function.update m 1 x 0) (Function.update m 1 x 1)
      simp [map_smul]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hv ▸ hB (v 0)
    · exact hv ▸ hB (v 1)
    · exact absurd rfl hij

@[simp]
private lemma alternatingMapOfBilinear_apply
    {K V N : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]
    (B : V →ₗ[K] V →ₗ[K] N) (hB : ∀ v : V, B v v = 0) (v₁ v₂ : V) :
    alternatingMapOfBilinear B hB ![v₁, v₂] = B v₁ v₂ :=
  rfl

private def altToBilinear
    {K V N : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]
    (ω : V [⋀^Fin 2]→ₗ[K] N) : V →ₗ[K] V →ₗ[K] N where
  toFun x :=
    { toFun := fun y ↦ ω ![x, y]
      map_add' := fun a b ↦ by
        have h := ω.map_update_add ![x, 0] 1 a b
        have hf0 : Function.update (![x, 0] : Fin 2 → V) 1 (a + b) = ![x, a + b] := by
          ext i; fin_cases i <;> rfl
        have hf1 : Function.update (![x, 0] : Fin 2 → V) 1 a = ![x, a] := by
          ext i; fin_cases i <;> rfl
        have hf2 : Function.update (![x, 0] : Fin 2 → V) 1 b = ![x, b] := by
          ext i; fin_cases i <;> rfl
        rwa [hf0, hf1, hf2] at h
      map_smul' := fun r a ↦ by
        have h := ω.map_update_smul ![x, 0] 1 r a
        have hf0 : Function.update (![x, 0] : Fin 2 → V) 1 (r • a) = ![x, r • a] := by
          ext i; fin_cases i <;> rfl
        have hf1 : Function.update (![x, 0] : Fin 2 → V) 1 a = ![x, a] := by
          ext i; fin_cases i <;> rfl
        rwa [hf0, hf1] at h }
  map_add' a b := LinearMap.ext fun y ↦ by
    change ω ![a + b, y] = ω ![a, y] + ω ![b, y]
    have h := ω.map_update_add ![0, y] 0 a b
    have hf0 : Function.update (![0, y] : Fin 2 → V) 0 (a + b) = ![a + b, y] := by
      ext i; fin_cases i <;> rfl
    have hf1 : Function.update (![0, y] : Fin 2 → V) 0 a = ![a, y] := by
      ext i; fin_cases i <;> rfl
    have hf2 : Function.update (![0, y] : Fin 2 → V) 0 b = ![b, y] := by
      ext i; fin_cases i <;> rfl
    rwa [hf0, hf1, hf2] at h
  map_smul' r a := LinearMap.ext fun y ↦ by
    change ω ![r • a, y] = r • ω ![a, y]
    have h := ω.map_update_smul ![0, y] 0 r a
    have hf0 : Function.update (![0, y] : Fin 2 → V) 0 (r • a) = ![r • a, y] := by
      ext i; fin_cases i <;> rfl
    have hf1 : Function.update (![0, y] : Fin 2 → V) 0 a = ![a, y] := by
      ext i; fin_cases i <;> rfl
    rwa [hf0, hf1] at h

@[simp]
private lemma altToBilinear_apply
    {K V N : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]
    (ω : V [⋀^Fin 2]→ₗ[K] N) (x y : V) :
    altToBilinear ω x y = ω ![x, y] :=
  rfl

private lemma alt_swap
    {K V N : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]
    (ω : V [⋀^Fin 2]→ₗ[K] N) (x y : V) :
    ω ![x, y] = -ω ![y, x] := by
  have hs := ω.map_swap (v := ![x, y]) (i := 0) (j := 1) (by decide)
  have hsw : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    ext i; fin_cases i <;> rfl
  rw [hsw] at hs
  rw [hs, neg_neg]

private lemma fin2_vec_eq {V : Type*} (v : Fin 2 → V) : v = ![v 0, v 1] := by
  ext i; fin_cases i <;> rfl

private def inlV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) : V →ₗ[K] almostAbelianLie D :=
  (SemiDirectSum.inl (almostAbelianDeriv D)).toLinearMap.comp
    (AbelianLie.linearEquiv K V).toLinearMap

private lemma inlV_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) (v : V) :
    inlV D v = ⟨⟨v⟩, 0⟩ := by
  simp [inlV, SemiDirectSum.inl_eq_mk, AbelianLie.linearEquiv_apply]

private def cocycleToForm
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V)
    (c : twoCocycle K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K)) :
    dualCancelSubmodule D := by
  let L := almostAbelianLie D
  let ev := TrivialLieModule.equiv K L K
  let B : V →ₗ[K] V →ₗ[K] K :=
    { toFun := fun v₁ ↦
        { toFun := fun v₂ ↦ ev (c.1 (inlV D v₁) (inlV D v₂))
          map_add' := fun a b ↦ by rw [map_add (inlV D), map_add (c.1 (inlV D v₁)), map_add]
          map_smul' := fun r a ↦ by
            rw [map_smul (inlV D), map_smul (c.1 (inlV D v₁)), map_smul, RingHom.id_apply,
              smul_eq_mul] }
      map_add' := fun a b ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_add (inlV D), map_add c.1, LinearMap.add_apply, map_add]
      map_smul' := fun r a ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_smul (inlV D), map_smul c.1, LinearMap.smul_apply, map_smul, RingHom.id_apply,
          smul_eq_mul] }
  refine ⟨alternatingMapOfBilinear B (fun v ↦ by simp [B]), fun v₁ v₂ ↦ ?_⟩
  change ev (c.1 (inlV D (D v₁)) (inlV D v₂)) + ev (c.1 (inlV D v₁) (inlV D (D v₂))) = 0
  let e₀ : L := ⟨0, ⟨1⟩⟩
  have hcoc := (mem_twoCocycle_iff_of_trivial K L _ c.1).mp c.2 e₀ (inlV D v₁) (inlV D v₂)
  have h0 : ⁅inlV D v₁, inlV D v₂⁆ = 0 := by
    rw [inlV_apply, inlV_apply, almostAbelianLie_lie_mk]
    ext <;> simp
  have h1 : ⁅e₀, inlV D v₁⁆ = inlV D (D v₁) := by
    rw [inlV_apply, inlV_apply, almostAbelianLie_lie_mk]
    ext <;> simp
  have h2 : ⁅e₀, inlV D v₂⁆ = inlV D (D v₂) := by
    rw [inlV_apply, inlV_apply, almostAbelianLie_lie_mk]
    ext <;> simp
  rw [h0, map_zero, h1, h2] at hcoc
  have hhc := congrArg ev hcoc
  rw [map_zero, map_add] at hhc
  exact hhc.symm

@[simp]
private lemma cocycleToForm_apply
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V)
    (c : twoCocycle K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K))
    (v : Fin 2 → V) :
    (cocycleToForm D c).1 v =
      TrivialLieModule.equiv K (almostAbelianLie D) K (c.1 ⟨⟨v 0⟩, 0⟩ ⟨⟨v 1⟩, 0⟩) := by
  dsimp only [cocycleToForm, alternatingMapOfBilinear]
  simp only [inlV_apply]
  rfl

private def cocycleToDual
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V)
    (c : twoCocycle K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K)) :
    Module.Dual K V where
  toFun v := TrivialLieModule.equiv K (almostAbelianLie D) K (c.1 ⟨0, ⟨1⟩⟩ (inlV D v))
  map_add' a b := by rw [map_add (inlV D), map_add (c.1 _), map_add]
  map_smul' r a := by
    rw [map_smul (inlV D), map_smul (c.1 _), map_smul, RingHom.id_apply, smul_eq_mul]

@[simp]
private lemma cocycleToDual_apply
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V)
    (c : twoCocycle K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K))
    (v : V) :
    cocycleToDual D c v =
      TrivialLieModule.equiv K (almostAbelianLie D) K (c.1 ⟨0, ⟨1⟩⟩ ⟨⟨v⟩, 0⟩) := by
  simp [cocycleToDual, inlV_apply]

private def formAndDualToCocycle
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V)
    (ξ : dualCancelSubmodule D) (η : Module.Dual K V) :
    twoCocycle K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K) := by
  let L := almostAbelianLie D
  let ev := TrivialLieModule.equiv K L K
  let B := altToBilinear ξ.1
  let bil : L →ₗ[K] L →ₗ[K] TrivialLieModule K L K :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ev.symm (B x.left.val y.left.val +
            x.right.val * η y.left.val - y.right.val * η x.left.val)
          map_add' := fun y₁ y₂ ↦ by
            apply ev.injective
            change B x.left.val (y₁.left.val + y₂.left.val) +
                x.right.val * η (y₁.left.val + y₂.left.val) -
                (y₁.right.val + y₂.right.val) * η x.left.val =
              ev (ev.symm (B x.left.val y₁.left.val + x.right.val * η y₁.left.val -
                  y₁.right.val * η x.left.val) +
                ev.symm (B x.left.val y₂.left.val + x.right.val * η y₂.left.val -
                  y₂.right.val * η x.left.val))
            rw [map_add ev, ev.apply_symm_apply, ev.apply_symm_apply, map_add, map_add]
            ring
          map_smul' := fun r y ↦ by
            apply ev.injective
            change B x.left.val (r • y.left.val) + x.right.val * η (r • y.left.val) -
                (r * y.right.val) * η x.left.val =
              ev ((RingHom.id K r) • ev.symm (B x.left.val y.left.val +
                x.right.val * η y.left.val - y.right.val * η x.left.val))
            rw [map_smul ev, RingHom.id_apply, ev.apply_symm_apply, map_smul, map_smul,
              smul_eq_mul, smul_eq_mul]
            ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        apply ev.injective
        change B (x₁.left.val + x₂.left.val) y.left.val +
            (x₁.right.val + x₂.right.val) * η y.left.val -
            y.right.val * η (x₁.left.val + x₂.left.val) =
          ev (ev.symm (B x₁.left.val y.left.val + x₁.right.val * η y.left.val -
              y.right.val * η x₁.left.val) +
            ev.symm (B x₂.left.val y.left.val + x₂.right.val * η y.left.val -
              y.right.val * η x₂.left.val))
        rw [map_add ev, ev.apply_symm_apply, ev.apply_symm_apply, map_add, LinearMap.add_apply,
          map_add]
        ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        apply ev.injective
        change B (r • x.left.val) y.left.val + (r * x.right.val) * η y.left.val -
            y.right.val * η (r • x.left.val) =
          ev ((RingHom.id K r) • ev.symm (B x.left.val y.left.val +
            x.right.val * η y.left.val - y.right.val * η x.left.val))
        rw [map_smul ev, RingHom.id_apply, ev.apply_symm_apply, map_smul, LinearMap.smul_apply,
          map_smul, smul_eq_mul, smul_eq_mul]
        ring }
  let ch : twoCochain K L (TrivialLieModule K L K) :=
    ⟨bil, fun x ↦ by
      change ev.symm (B x.left.val x.left.val +
          x.right.val * η x.left.val - x.right.val * η x.left.val) = 0
      have h0 : B x.left.val x.left.val = 0 :=
        ξ.1.map_eq_zero_of_eq ![x.left.val, x.left.val] (i := 0) (j := 1) rfl (by decide)
      rw [h0, zero_add, sub_self, map_zero]⟩
  refine ⟨ch, (mem_twoCocycle_iff_of_trivial K L _ ch).mpr fun x y z ↦ ?_⟩
  rcases x with ⟨⟨v₁⟩, ⟨t₁⟩⟩
  rcases y with ⟨⟨v₂⟩, ⟨t₂⟩⟩
  rcases z with ⟨⟨v₃⟩, ⟨t₃⟩⟩
  apply ev.injective
  have heval (a b : L) : ev (ch a b) = B a.left.val b.left.val +
      a.right.val * η b.left.val - b.right.val * η a.left.val :=
    ev.apply_symm_apply _
  rw [map_add, heval, heval, heval, almostAbelianLie_lie_mk, almostAbelianLie_lie_mk,
    almostAbelianLie_lie_mk]
  change B v₁ (t₂ • D v₃ - t₃ • D v₂) + t₁ * η (t₂ • D v₃ - t₃ • D v₂) - 0 * η v₁ =
    (B (t₁ • D v₂ - t₂ • D v₁) v₃ + 0 * η v₃ - t₃ * η (t₁ • D v₂ - t₂ • D v₁)) +
      (B v₂ (t₁ • D v₃ - t₃ • D v₁) + t₂ * η (t₁ • D v₃ - t₃ • D v₁) - 0 * η v₂)
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, zero_mul,
    sub_zero]
  have hD13 : B (D v₁) v₃ + B v₁ (D v₃) = 0 := (mem_dualCancelSubmodule D ξ.1).mp ξ.2 v₁ v₃
  have hD23 : B (D v₂) v₃ + B v₂ (D v₃) = 0 := (mem_dualCancelSubmodule D ξ.1).mp ξ.2 v₂ v₃
  have hD12 : B (D v₁) v₂ + B v₁ (D v₂) = 0 := (mem_dualCancelSubmodule D ξ.1).mp ξ.2 v₁ v₂
  have h21 : B v₂ (D v₁) = -B (D v₁) v₂ := alt_swap ξ.1 v₂ (D v₁)
  linear_combination t₂ * hD13 - t₁ * hD23 - t₃ * hD12 + t₃ * h21

private lemma formAndDualToCocycle_apply
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V)
    (ξ : dualCancelSubmodule D) (η : Module.Dual K V) (x y : almostAbelianLie D) :
    TrivialLieModule.equiv K (almostAbelianLie D) K ((formAndDualToCocycle D ξ η).1 x y) =
      ξ.1 ![x.left.val, y.left.val] + x.right.val * η y.left.val -
        y.right.val * η x.left.val := by
  dsimp only [formAndDualToCocycle]
  exact LinearEquiv.apply_symm_apply _ _

private noncomputable def cocycleToPairs
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V) :
    twoCocycle K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K) →ₗ[K]
      dualCancelSubmodule D × (Module.Dual K V ⧸ LinearMap.range D.dualMap) where
  toFun c := (cocycleToForm D c, Submodule.Quotient.mk (cocycleToDual D c))
  map_add' c₁ c₂ := by
    apply Prod.ext
    · ext v
      change TrivialLieModule.equiv K (almostAbelianLie D) K
          ((c₁.1 + c₂.1) ⟨⟨v 0⟩, 0⟩ ⟨⟨v 1⟩, 0⟩) =
        TrivialLieModule.equiv K (almostAbelianLie D) K (c₁.1 ⟨⟨v 0⟩, 0⟩ ⟨⟨v 1⟩, 0⟩) +
          TrivialLieModule.equiv K (almostAbelianLie D) K (c₂.1 ⟨⟨v 0⟩, 0⟩ ⟨⟨v 1⟩, 0⟩)
      rw [add_apply_apply, map_add]
    · change Submodule.Quotient.mk (cocycleToDual D (c₁ + c₂)) =
        Submodule.Quotient.mk (cocycleToDual D c₁) +
          Submodule.Quotient.mk (cocycleToDual D c₂)
      rw [← Submodule.Quotient.mk_add]
      congr 1
  map_smul' r c := by
    apply Prod.ext
    · ext v
      change TrivialLieModule.equiv K (almostAbelianLie D) K
          ((r • c.1) ⟨⟨v 0⟩, 0⟩ ⟨⟨v 1⟩, 0⟩) =
        r * TrivialLieModule.equiv K (almostAbelianLie D) K (c.1 ⟨⟨v 0⟩, 0⟩ ⟨⟨v 1⟩, 0⟩)
      rw [smul_apply_apply, map_smul, smul_eq_mul]
    · change Submodule.Quotient.mk (cocycleToDual D (r • c)) =
        (RingHom.id K r) • Submodule.Quotient.mk (cocycleToDual D c)
      rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
      congr 1

@[simp]
private lemma cocycleToPairs_apply
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V)
    (c : twoCocycle K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K)) :
    cocycleToPairs D c = (cocycleToForm D c, Submodule.Quotient.mk (cocycleToDual D c)) :=
  rfl

private lemma cocycleToPairs_d₁₂
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V)
    (f : oneCochain K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K)) :
    cocycleToPairs D (d₁₂Cocycle K (almostAbelianLie D)
      (TrivialLieModule K (almostAbelianLie D) K) f) = 0 := by
  let L := almostAbelianLie D
  let ev := TrivialLieModule.equiv K L K
  apply Prod.ext
  · ext v
    change (cocycleToForm D (d₁₂Cocycle K L (TrivialLieModule K L K) f)).1 v = 0
    rw [cocycleToForm_apply, coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial]
    have h0 : ⁅(⟨⟨v 0⟩, 0⟩ : L), (⟨⟨v 1⟩, 0⟩ : L)⁆ = 0 := by
      rw [almostAbelianLie_lie_mk]; ext <;> simp
    rw [h0, map_zero, neg_zero, map_zero]
  · change Submodule.Quotient.mk
        (cocycleToDual D (d₁₂Cocycle K L (TrivialLieModule K L K) f)) = 0
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨{ toFun := fun x ↦ -ev (f (inlV D x))
              map_add' := fun _ _ ↦ by rw [map_add (inlV D), map_add f, map_add, neg_add]
              map_smul' := fun _ _ ↦ by
                rw [map_smul (inlV D), map_smul f, map_smul, RingHom.id_apply, smul_eq_mul,
                  smul_eq_mul, mul_neg] }, ?_⟩
    ext x
    rw [LinearMap.dualMap_apply, LinearMap.coe_mk, AddHom.coe_mk, cocycleToDual_apply,
      coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial]
    have h1 : ⁅(⟨0, ⟨1⟩⟩ : L), (⟨⟨x⟩, 0⟩ : L)⁆ = inlV D (D x) := by
      rw [inlV_apply, almostAbelianLie_lie_mk]; ext <;> simp
    rw [h1, map_neg]

private def formToCocycle
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V) :
    dualCancelSubmodule D →ₗ[K]
      twoCocycle K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K) where
  toFun ξ := formAndDualToCocycle D ξ 0
  map_add' ξ₁ ξ₂ := by
    let ev := TrivialLieModule.equiv K (almostAbelianLie D) K
    apply Subtype.ext; apply Subtype.ext; ext x y; apply ev.injective
    change ev ((formAndDualToCocycle D (ξ₁ + ξ₂) 0).1 x y) =
      ev ((formAndDualToCocycle D ξ₁ 0).1 x y + (formAndDualToCocycle D ξ₂ 0).1 x y)
    rw [map_add, formAndDualToCocycle_apply, formAndDualToCocycle_apply,
      formAndDualToCocycle_apply]
    simp [add_apply]
  map_smul' r ξ := by
    let ev := TrivialLieModule.equiv K (almostAbelianLie D) K
    apply Subtype.ext; apply Subtype.ext; ext x y; apply ev.injective
    change ev ((formAndDualToCocycle D (r • ξ) 0).1 x y) =
      ev (r • (formAndDualToCocycle D ξ 0).1 x y)
    rw [map_smul, formAndDualToCocycle_apply, formAndDualToCocycle_apply]
    simp [smul_apply]

private def dualToCocycle
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V) :
    Module.Dual K V →ₗ[K]
      twoCocycle K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K) where
  toFun η := formAndDualToCocycle D 0 η
  map_add' η₁ η₂ := by
    let ev := TrivialLieModule.equiv K (almostAbelianLie D) K
    apply Subtype.ext; apply Subtype.ext; ext x y; apply ev.injective
    change ev ((formAndDualToCocycle D 0 (η₁ + η₂)).1 x y) =
      ev ((formAndDualToCocycle D 0 η₁).1 x y + (formAndDualToCocycle D 0 η₂).1 x y)
    rw [map_add, formAndDualToCocycle_apply, formAndDualToCocycle_apply,
      formAndDualToCocycle_apply]
    simp only [ZeroMemClass.coe_zero, zero_apply, zero_add, LinearMap.add_apply]
    ring
  map_smul' r η := by
    let ev := TrivialLieModule.equiv K (almostAbelianLie D) K
    apply Subtype.ext; apply Subtype.ext; ext x y; apply ev.injective
    change ev ((formAndDualToCocycle D 0 (r • η)).1 x y) =
      ev (r • (formAndDualToCocycle D 0 η).1 x y)
    rw [map_smul, formAndDualToCocycle_apply, formAndDualToCocycle_apply]
    simp only [ZeroMemClass.coe_zero, zero_apply, zero_add, LinearMap.smul_apply, smul_eq_mul]
    ring

private lemma dualMap_range_le_ker_dualToCocycle
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V) :
    LinearMap.range D.dualMap ≤
      LinearMap.ker ((secondCohomologyMk K (almostAbelianLie D)
        (TrivialLieModule K (almostAbelianLie D) K)).comp (dualToCocycle D)) := by
  let L := almostAbelianLie D
  let M := TrivialLieModule K L K
  let ev := TrivialLieModule.equiv K L K
  rintro _ ⟨g, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, secondCohomologyMk_eq_zero_iff]
  let f : oneCochain K L M :=
    { toFun := fun z ↦ ev.symm (-g z.left.val)
      map_add' := fun z₁ z₂ ↦ by
        apply ev.injective
        change -g (z₁.left.val + z₂.left.val) =
          ev (ev.symm (-g z₁.left.val) + ev.symm (-g z₂.left.val))
        rw [map_add ev, ev.apply_symm_apply, ev.apply_symm_apply, map_add, neg_add]
      map_smul' := fun r z ↦ by
        apply ev.injective
        change -g (r • z.left.val) = ev ((RingHom.id K r) • ev.symm (-g z.left.val))
        rw [map_smul ev, RingHom.id_apply, ev.apply_symm_apply, map_smul, smul_eq_mul,
          smul_eq_mul, neg_mul_eq_mul_neg] }
  refine ⟨f, ?_⟩
  apply Subtype.ext; apply Subtype.ext; ext x y; apply ev.injective
  change ev ((d₁₂Cocycle K L M f).1 x y) = ev ((dualToCocycle D (D.dualMap g)).1 x y)
  rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial]
  rcases x with ⟨⟨v₁⟩, ⟨t₁⟩⟩
  rcases y with ⟨⟨v₂⟩, ⟨t₂⟩⟩
  rw [almostAbelianLie_lie_mk]
  change ev (-(ev.symm (-g (t₁ • D v₂ - t₂ • D v₁)))) =
    ev ((formAndDualToCocycle D 0 (D.dualMap g)).1 ⟨⟨v₁⟩, ⟨t₁⟩⟩ ⟨⟨v₂⟩, ⟨t₂⟩⟩)
  rw [map_neg, ev.apply_symm_apply, formAndDualToCocycle_apply, map_sub, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  simp only [ZeroMemClass.coe_zero, zero_apply, zero_add, LinearMap.dualMap_apply]
  ring

private lemma almostAbelianLie_mk_split
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V)
    (v : V) (t : K) :
    (⟨⟨v⟩, ⟨t⟩⟩ : almostAbelianLie D) =
      (⟨⟨v⟩, 0⟩ : almostAbelianLie D) + t • (⟨0, ⟨1⟩⟩ : almostAbelianLie D) := by
  apply (SemiDirectSum.toProdl (almostAbelianDeriv D)).injective
  rw [map_add, map_smul]
  ext <;> simp [SemiDirectSum.toProdl_coe, AbelianLie.val_smul]

/-- Decomposition of the second cohomology of `almostAbelianLie D` with trivial coefficients
`K` into `D`-cancelled alternating 2-forms on `V` and the cokernel `V^* ⧸ im D^T`. -/
noncomputable def secondCohomology_almostAbelianLie_equiv
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Module.End K V) :
    LieModule.Cohomology.secondCohomology K (almostAbelianLie D)
        (TrivialLieModule K (almostAbelianLie D) K) ≃ₗ[K]
      dualCancelSubmodule D × (Module.Dual K V ⧸ LinearMap.range D.dualMap) := by
  let ev := TrivialLieModule.equiv K (almostAbelianLie D) K
  let fwd : secondCohomology K (almostAbelianLie D)
        (TrivialLieModule K (almostAbelianLie D) K) →ₗ[K]
      dualCancelSubmodule D × (Module.Dual K V ⧸ LinearMap.range D.dualMap) :=
    secondCohomologyLift K (almostAbelianLie D)
      (TrivialLieModule K (almostAbelianLie D) K) (cocycleToPairs D) (cocycleToPairs_d₁₂ D)
  let invLeft : dualCancelSubmodule D →ₗ[K]
      secondCohomology K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K) :=
    (secondCohomologyMk K (almostAbelianLie D)
      (TrivialLieModule K (almostAbelianLie D) K)).comp (formToCocycle D)
  let invRightAux : Module.Dual K V →ₗ[K]
      secondCohomology K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K) :=
    (secondCohomologyMk K (almostAbelianLie D)
      (TrivialLieModule K (almostAbelianLie D) K)).comp (dualToCocycle D)
  let invRight : (Module.Dual K V ⧸ LinearMap.range D.dualMap) →ₗ[K]
      secondCohomology K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K) :=
    Submodule.liftQ (LinearMap.range D.dualMap) invRightAux
      (dualMap_range_le_ker_dualToCocycle D)
  let inv : (dualCancelSubmodule D × (Module.Dual K V ⧸ LinearMap.range D.dualMap)) →ₗ[K]
      secondCohomology K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K) :=
    invLeft.coprod invRight
  refine LinearEquiv.ofLinearMap fwd inv ?_ ?_
  · refine LinearMap.ext fun ⟨ξ, q⟩ ↦ ?_
    rcases Submodule.Quotient.mk_surjective _ q with ⟨η, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coprod_apply, invLeft,
      invRight, Submodule.liftQ_apply, invRightAux, map_add, fwd, secondCohomologyLift_mk]
    apply Prod.ext
    · ext v
      change (cocycleToForm D (formAndDualToCocycle D ξ 0)).1 v +
        (cocycleToForm D (formAndDualToCocycle D 0 η)).1 v = ξ.1 v
      rw [cocycleToForm_apply, cocycleToForm_apply, formAndDualToCocycle_apply,
        formAndDualToCocycle_apply]
      simp [← fin2_vec_eq]
    · change Submodule.Quotient.mk (cocycleToDual D (formAndDualToCocycle D ξ 0)) +
          Submodule.Quotient.mk (cocycleToDual D (formAndDualToCocycle D 0 η)) =
        Submodule.Quotient.mk η
      have hz1 : cocycleToDual D (formAndDualToCocycle D ξ 0) = 0 := by
        ext v
        rw [cocycleToDual_apply, formAndDualToCocycle_apply]
        have h0 : ξ.1 ![0, v] = 0 := LinearMap.congr_fun (map_zero (altToBilinear ξ.1)) v
        simp [h0]
      have hz2 : cocycleToDual D (formAndDualToCocycle D 0 η) = η := by
        ext v; rw [cocycleToDual_apply, formAndDualToCocycle_apply]; simp
      rw [hz1, hz2, Submodule.Quotient.mk_zero, zero_add]
  · apply secondCohomology_hom_ext
    intro c
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, secondCohomologyLift_mk, inv,
      LinearMap.coprod_apply, invLeft, invRight, invRightAux, cocycleToPairs_apply,
      Submodule.liftQ_apply]
    change secondCohomologyMk K (almostAbelianLie D)
        (TrivialLieModule K (almostAbelianLie D) K)
        (formAndDualToCocycle D (cocycleToForm D c) 0) +
      secondCohomologyMk K (almostAbelianLie D)
        (TrivialLieModule K (almostAbelianLie D) K)
        (formAndDualToCocycle D 0 (cocycleToDual D c)) =
      secondCohomologyMk K (almostAbelianLie D) (TrivialLieModule K (almostAbelianLie D) K) c
    rw [← map_add (secondCohomologyMk K (almostAbelianLie D)
      (TrivialLieModule K (almostAbelianLie D) K))]
    congr 1
    apply Subtype.ext; apply Subtype.ext; ext x y; apply ev.injective
    rcases x with ⟨⟨v₁⟩, ⟨t₁⟩⟩
    rcases y with ⟨⟨v₂⟩, ⟨t₂⟩⟩
    have hskew (a b : almostAbelianLie D) : c.1 a b = -c.1 b a := (twoCochain_skew c.1 b a).symm
    have he₀ : c.1 (⟨0, ⟨1⟩⟩ : almostAbelianLie D) (⟨0, ⟨1⟩⟩ : almostAbelianLie D) = 0 :=
      twoCochain_alt c.1 _
    change ev ((formAndDualToCocycle D (cocycleToForm D c) 0).1 ⟨⟨v₁⟩, ⟨t₁⟩⟩ ⟨⟨v₂⟩, ⟨t₂⟩⟩ +
        (formAndDualToCocycle D 0 (cocycleToDual D c)).1 ⟨⟨v₁⟩, ⟨t₁⟩⟩ ⟨⟨v₂⟩, ⟨t₂⟩⟩) =
      ev (c.1 ⟨⟨v₁⟩, ⟨t₁⟩⟩ ⟨⟨v₂⟩, ⟨t₂⟩⟩)
    rw [map_add, formAndDualToCocycle_apply, formAndDualToCocycle_apply,
      cocycleToForm_apply, cocycleToDual_apply, cocycleToDual_apply]
    conv_rhs => rw [almostAbelianLie_mk_split D v₁ t₁, almostAbelianLie_mk_split D v₂ t₂]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, he₀, smul_zero,
      add_zero, hskew ⟨⟨v₁⟩, 0⟩ ⟨0, ⟨1⟩⟩, map_neg, ZeroMemClass.coe_zero, zero_apply,
      LinearMap.zero_apply, mul_zero, sub_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    dsimp only [ev]
    ring

end AlmostAbelianCohomology

section CocompleteCharacterization

/-- Over any field `K`, a finite-dimensional almost abelian Lie algebra `almostAbelianLie D` is
cocomplete if and only if `dualCancelSubmodule D = ⊥` and `IsUnit D`. -/
theorem isCocomplete_almostAbelianLie_iff_dualCancelSubmodule_eq_bot_and_isUnit
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Module.End K V) :
    IsCocomplete K (almostAbelianLie D) ↔ dualCancelSubmodule D = ⊥ ∧ IsUnit D := by
  rw [isCocomplete_iff_subsingleton_secondCohomology]
  have e := secondCohomology_almostAbelianLie_equiv D
  have hsub : Subsingleton (secondCohomology K (almostAbelianLie D)
        (TrivialLieModule K (almostAbelianLie D) K)) ↔
      Subsingleton (dualCancelSubmodule D) ∧
        Subsingleton (Module.Dual K V ⧸ LinearMap.range D.dualMap) := by
    constructor
    · intro h
      exact ⟨⟨fun a b ↦ Prod.ext_iff.mp (e.symm.injective.subsingleton.elim (a, 0) (b, 0)) |>.1⟩,
        ⟨fun a b ↦ Prod.ext_iff.mp (e.symm.injective.subsingleton.elim (0, a) (0, b)) |>.2⟩⟩
    · rintro ⟨_, _⟩
      exact e.injective.subsingleton
  rw [hsub, Submodule.subsingleton_iff_eq_bot]
  refine and_congr_right fun _ ↦ ?_
  rw [← Module.finrank_zero_iff (R := K), LinearMap.finrank_quotient_range_dualMap,
    Submodule.finrank_eq_zero, LinearMap.isUnit_iff_ker_eq_bot]

private def wedgeTwo {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (φ ψ : Module.Dual K V) : V [⋀^Fin 2]→ₗ[K] K :=
  alternatingMapOfBilinear
    { toFun := fun v₁ ↦
        { toFun := fun v₂ ↦ φ v₁ * ψ v₂ - φ v₂ * ψ v₁
          map_add' := fun a b ↦ by simp only [map_add]; ring
          map_smul' := fun r a ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun a b ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.add_apply, map_add, LinearMap.coe_mk, AddHom.coe_mk]; ring
      map_smul' := fun r a ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply,
          LinearMap.coe_mk, AddHom.coe_mk]; ring }
    (fun v ↦ by simp)

@[simp]
private lemma wedgeTwo_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (φ ψ : Module.Dual K V) (v₁ v₂ : V) :
    wedgeTwo φ ψ ![v₁, v₂] = φ v₁ * ψ v₂ - φ v₂ * ψ v₁ :=
  rfl

private lemma wedgeTwo_ne_zero_of_eigenvectors
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D : Module.End K V} {μ ν : K} (hμν : μ ≠ ν)
    {φ ψ : Module.Dual K V} (hφ0 : φ ≠ 0) (hψ0 : ψ ≠ 0)
    (hφ : D.dualMap φ = μ • φ) (hψ : D.dualMap ψ = ν • ψ) :
    wedgeTwo φ ψ ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ : ∃ x : V, φ x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ0 (LinearMap.ext hall)
  let c : K := ψ x * (φ x)⁻¹
  have hψ_eq : ψ = c • φ := by
    ext y
    have hy := congrArg (fun f : V [⋀^Fin 2]→ₗ[K] K ↦ f ![x, y]) h0
    simp only [wedgeTwo_apply, zero_apply, sub_eq_zero] at hy
    rw [LinearMap.smul_apply, smul_eq_mul]
    calc ψ y = (φ x * ψ y) * (φ x)⁻¹ := by
          rw [mul_assoc, mul_comm (ψ y), ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      _ = (φ y * ψ x) * (φ x)⁻¹ := by rw [hy]
      _ = c * φ y := by simp [c]; ring
  have hc0 : c ≠ 0 := fun hc ↦ hψ0 (by rw [hψ_eq, hc, zero_smul])
  have heq : ν • (c • φ) = c • (μ • φ) := by
    calc ν • (c • φ) = ν • ψ := by rw [← hψ_eq]
      _ = D.dualMap ψ := hψ.symm
      _ = D.dualMap (c • φ) := by rw [hψ_eq]
      _ = c • D.dualMap φ := map_smul D.dualMap c φ
      _ = c • (μ • φ) := by rw [hφ]
  have hx' := LinearMap.congr_fun heq x
  simp only [LinearMap.smul_apply, smul_eq_mul] at hx'
  have hdiff : c * (ν - μ) * φ x = 0 := by linear_combination hx'
  rcases mul_eq_zero.mp hdiff with hc_or | hx0
  · rcases mul_eq_zero.mp hc_or with hc0' | hsub
    · exact hc0 hc0'
    · exact hμν (sub_eq_zero.mp hsub).symm
  · exact hx hx0

private lemma dualMap_sub_neg_pow_apply
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D : Module.End K V} {ω : V [⋀^Fin 2]→ₗ[K] K} (hω : ω ∈ dualCancelSubmodule D)
    (Lω : V →ₗ[K] Module.Dual K V) (hLω : ∀ v₁ v₂, Lω v₁ v₂ = ω ![v₁, v₂])
    (μ : K) (k : ℕ) (v : V) :
    ((D.dualMap - (-μ) • (1 : Module.End K (Module.Dual K V))) ^ k) (Lω v) =
      (-1 : K) ^ k • Lω (((D - μ • (1 : Module.End K V)) ^ k) v) := by
  have hstep (w : V) :
      (D.dualMap - (-μ) • (1 : Module.End K (Module.Dual K V))) (Lω w) =
        (-1 : K) • Lω ((D - μ • (1 : Module.End K V)) w) := by
    ext v₂
    have hcancel := (mem_dualCancelSubmodule D ω).mp hω w v₂
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.dualMap_apply, hLω, map_sub, map_smul, smul_eq_mul]
    linear_combination hcancel
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hstep, smul_smul,
      mul_comm ((-1 : K) ^ k) (-1), ← pow_succ', pow_succ' (D - μ • (1 : Module.End K V)),
      mul_apply_eq_comp]

/-- Over an algebraically closed field `K` of characteristic zero, a finite-dimensional almost
abelian Lie algebra `almostAbelianLie D` is cocomplete if and only if `D` is invertible and has
no pair of eigenvalues whose sum is zero. -/
theorem isCocomplete_almostAbelianLie_iff_algClosed
    {K V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Module.End K V) :
    IsCocomplete K (almostAbelianLie D) ↔
      IsUnit D ∧ ∀ μ ν : K, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0 := by
  rw [isCocomplete_almostAbelianLie_iff_dualCancelSubmodule_eq_bot_and_isUnit]
  refine ⟨fun ⟨hcancel, hunit⟩ ↦ ⟨hunit, fun μ ν hμ hν hsum ↦ ?_⟩,
    fun ⟨hunit, hno⟩ ↦ ⟨?_, hunit⟩⟩
  · have hν_eq : ν = -μ := eq_neg_of_add_eq_zero_right hsum
    subst hν_eq
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [LinearMap.isUnit_iff_ker_eq_bot] at hunit
      exact hμ (by simpa [Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue,
        Module.End.eigenspace_zero] using hunit)
    have hμ_ne : μ ≠ -μ := fun heq ↦ hμ0 (by
      have h2 : (2 : K) * μ = 0 := by linear_combination heq
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hDμ : Module.End.HasEigenvalue (D.dualMap : Module.End K (Module.Dual K V)) μ :=
      (Module.End.hasEigenvalue_dualMap_iff D μ).mpr hμ
    have hDnegμ : Module.End.HasEigenvalue (D.dualMap : Module.End K (Module.Dual K V)) (-μ) :=
      (Module.End.hasEigenvalue_dualMap_iff D (-μ)).mpr hν
    obtain ⟨φ, hφmem, hφ0⟩ := hDμ.exists_hasEigenvector
    obtain ⟨ψ, hψmem, hψ0⟩ := hDnegμ.exists_hasEigenvector
    have hφ : D.dualMap φ = μ • φ := Module.End.mem_eigenspace_iff.mp hφmem
    have hψ : D.dualMap ψ = (-μ) • ψ := Module.End.mem_eigenspace_iff.mp hψmem
    have hmem : wedgeTwo φ ψ ∈ dualCancelSubmodule D := fun v₁ v₂ ↦ by
      simp only [wedgeTwo_apply]
      have h1 : φ (D v₁) = μ * φ v₁ := by
        simpa [smul_eq_mul] using LinearMap.congr_fun hφ v₁
      have h2 : φ (D v₂) = μ * φ v₂ := by
        simpa [smul_eq_mul] using LinearMap.congr_fun hφ v₂
      have g1 : ψ (D v₁) = (-μ) * ψ v₁ := by
        simpa [smul_eq_mul] using LinearMap.congr_fun hψ v₁
      have g2 : ψ (D v₂) = (-μ) * ψ v₂ := by
        simpa [smul_eq_mul] using LinearMap.congr_fun hψ v₂
      rw [h1, h2, g1, g2]
      ring
    rw [hcancel, Submodule.mem_bot] at hmem
    exact wedgeTwo_ne_zero_of_eigenvectors hμ_ne hφ0 hψ0 hφ hψ hmem
  · rw [eq_bot_iff]
    intro ω hω
    let Lω : V →ₗ[K] Module.Dual K V := altToBilinear ω
    have hLω_ker : ∀ μ : K, D.maxGenEigenspace μ ≤ LinearMap.ker Lω := by
      intro μ v hv
      rw [LinearMap.mem_ker]
      by_cases hbot : D.maxGenEigenspace μ = ⊥
      · rw [hbot, Submodule.mem_bot] at hv
        rw [hv, map_zero]
      · have hμ : D.HasEigenvalue μ :=
          Module.End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one hbot
        have hnegμ : ¬ D.HasEigenvalue (-μ) := fun h ↦ hno μ (-μ) hμ h (add_neg_cancel μ)
        have hmax_bot : D.maxGenEigenspace (-μ) = ⊥ := by
          by_contra hne
          exact hnegμ (Module.End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one hne)
        have hdual_bot : Module.End.maxGenEigenspace D.dualMap (-μ) = ⊥ :=
          (Module.End.genEigenspace_dualMap_eq_bot_iff D (-μ) ⊤).mpr hmax_bot
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace D μ v).mp hv
        have hmem_dual : Lω v ∈ Module.End.maxGenEigenspace D.dualMap (-μ) := by
          rw [Module.End.mem_maxGenEigenspace]
          refine ⟨k, ?_⟩
          rw [dualMap_sub_neg_pow_apply hω Lω (fun _ _ ↦ rfl) μ k v, hk, map_zero, smul_zero]
        rwa [hdual_bot, Submodule.mem_bot] at hmem_dual
    have htop : LinearMap.ker Lω = ⊤ :=
      eq_top_iff.mpr (D.iSup_maxGenEigenspace_eq_top ▸ iSup_le hLω_ker)
    rw [Submodule.mem_bot]
    ext v
    rw [fin2_vec_eq v]
    change Lω (v 0) (v 1) = 0
    have hmem : v 0 ∈ LinearMap.ker Lω := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    rw [hmem, LinearMap.zero_apply]

/-- Over `ℂ`, a finite-dimensional almost abelian Lie algebra `almostAbelianLie D` is
cocomplete if and only if `D` is invertible and has no pair of eigenvalues whose sum is zero. -/
theorem isCocomplete_almostAbelianLie_iff_complex
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (D : Module.End ℂ V) :
    IsCocomplete ℂ (almostAbelianLie D) ↔
      IsUnit D ∧ ∀ μ ν : ℂ, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0 :=
  isCocomplete_almostAbelianLie_iff_algClosed D

private noncomputable def complexRestrictAlternating
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : (ℂ ⊗[ℝ] V) [⋀^Fin 2]→ₗ[ℂ] ℂ) (part : ℂ →ₗ[ℝ] ℝ) :
    V [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  let B := altToBilinear ω
  let hsm (r : ℝ) (a : V) : (1 : ℂ) ⊗ₜ[ℝ] (r • a) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] a) := by
    change _ = algebraMap ℝ ℂ r • ((1 : ℂ) ⊗ₜ[ℝ] a)
    rw [algebraMap_smul, TensorProduct.tmul_smul]
  alternatingMapOfBilinear
    { toFun := fun v₁ ↦
        { toFun := fun v₂ ↦ part (B (1 ⊗ₜ[ℝ] v₁) (1 ⊗ₜ[ℝ] v₂))
          map_add' := fun a b ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
          map_smul' := fun r a ↦ by
            rw [hsm, map_smul, RingHom.id_apply,
              show (r : ℂ) • B (1 ⊗ₜ[ℝ] v₁) (1 ⊗ₜ[ℝ] a) = r • B (1 ⊗ₜ[ℝ] v₁) (1 ⊗ₜ[ℝ] a)
                from rfl,
              map_smul] }
      map_add' := fun a b ↦ LinearMap.ext fun v₂ ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.tmul_add, map_add]
      map_smul' := fun r a ↦ LinearMap.ext fun v₂ ↦ by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hsm, map_smul, LinearMap.smul_apply, RingHom.id_apply,
          show (r : ℂ) • B (1 ⊗ₜ[ℝ] a) (1 ⊗ₜ[ℝ] v₂) = r • B (1 ⊗ₜ[ℝ] a) (1 ⊗ₜ[ℝ] v₂) from rfl,
          map_smul] }
    (fun v ↦ by
      change part (ω ![1 ⊗ₜ[ℝ] v, 1 ⊗ₜ[ℝ] v]) = 0
      rw [ω.map_eq_zero_of_eq ![1 ⊗ₜ[ℝ] v, 1 ⊗ₜ[ℝ] v] (i := 0) (j := 1) rfl (by decide),
        map_zero])

private lemma alternating_fin2_expand
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : V [⋀^Fin 2]→ₗ[K] K) {n : ℕ} (b : Basis (Fin n) K V) (v₁ v₂ : V) :
    ω ![v₁, v₂] = ∑ i, ∑ j, b.repr v₁ i * b.repr v₂ j * ω ![b i, b j] := by
  let B := altToBilinear ω
  calc ω ![v₁, v₂] = B (∑ i, b.repr v₁ i • b i) v₂ := by rw [b.sum_repr]; rfl
    _ = ∑ i, b.repr v₁ i * B (b i) (∑ j, b.repr v₂ j • b j) := by
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, b.sum_repr]
    _ = ∑ i, ∑ j, b.repr v₁ i * b.repr v₂ j * ω ![b i, b j] := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul, altToBilinear_apply]
          ring

private lemma dualCancelSubmodule_baseChange_complex_eq_bot_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : Module.End ℝ V) :
    dualCancelSubmodule (D.baseChange ℂ) = ⊥ ↔ dualCancelSubmodule D = ⊥ := by
  constructor
  · intro hC
    rw [eq_bot_iff]
    intro ω hω
    let b := Module.finBasis ℝ V
    let bC := b.baseChange ℂ
    let B : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ :=
      { toFun := fun u ↦
          { toFun := fun w ↦ ∑ i, ∑ j, bC.repr u i * bC.repr w j * (ω ![b i, b j] : ℂ)
            map_add' := fun w₁ w₂ ↦ by
              simp only [map_add, Finsupp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c w ↦ by
              simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by
          change ∑ i, ∑ j, bC.repr (u₁ + u₂) i * bC.repr w j * (ω ![b i, b j] : ℂ) =
            (∑ i, ∑ j, bC.repr u₁ i * bC.repr w j * (ω ![b i, b j] : ℂ)) +
              (∑ i, ∑ j, bC.repr u₂ i * bC.repr w j * (ω ![b i, b j] : ℂ))
          simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ LinearMap.ext fun w ↦ by
          change ∑ i, ∑ j, bC.repr (c • u) i * bC.repr w j * (ω ![b i, b j] : ℂ) =
            c * ∑ i, ∑ j, bC.repr u i * bC.repr w j * (ω ![b i, b j] : ℂ)
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring }
    have hBalt (u : ℂ ⊗[ℝ] V) : B u u = 0 := by
      have hskew (i j : Fin (Module.finrank ℝ V)) : ω ![b i, b j] = -ω ![b j, b i] :=
        alt_swap ω (b i) (b j)
      set S := ∑ i, ∑ j, bC.repr u i * bC.repr u j * (ω ![b i, b j] : ℂ)
      have hS : S = -S := by
        calc S = ∑ j, ∑ i, bC.repr u i * bC.repr u j * (ω ![b i, b j] : ℂ) := Finset.sum_comm
          _ = ∑ j, ∑ i, -(bC.repr u j * bC.repr u i * (ω ![b j, b i] : ℂ)) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hskew i j, Complex.ofReal_neg]
              ring
          _ = -S := by simp only [Finset.sum_neg_distrib, S]
      have h2 : (2 : ℂ) * S = 0 := by linear_combination hS
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    let ωC : (ℂ ⊗[ℝ] V) [⋀^Fin 2]→ₗ[ℂ] ℂ := alternatingMapOfBilinear B hBalt
    have hωC_tmul (v₁ v₂ : V) : ωC ![1 ⊗ₜ[ℝ] v₁, 1 ⊗ₜ[ℝ] v₂] = (ω ![v₁, v₂] : ℂ) := by
      have hrepr (v : V) (i : Fin (Module.finrank ℝ V)) :
          bC.repr (1 ⊗ₜ[ℝ] v) i = (b.repr v i : ℂ) := by simp [bC]
      change ∑ i, ∑ j, bC.repr (1 ⊗ₜ[ℝ] v₁) i * bC.repr (1 ⊗ₜ[ℝ] v₂) j *
          (ω ![b i, b j] : ℂ) = (ω ![v₁, v₂] : ℂ)
      simp_rw [hrepr]
      rw [alternating_fin2_expand ω b v₁ v₂]
      push_cast
      rfl
    have hωC_mem : ωC ∈ dualCancelSubmodule (D.baseChange ℂ) := by
      intro u w
      let F : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ :=
        { toFun := fun x ↦
            { toFun := fun y ↦ B ((D.baseChange ℂ) x) y + B x ((D.baseChange ℂ) y)
              map_add' := fun y₁ y₂ ↦ by simp only [map_add]; ring
              map_smul' := fun c y ↦ by
                simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
            change B ((D.baseChange ℂ) (x₁ + x₂)) y + B (x₁ + x₂) ((D.baseChange ℂ) y) =
              (B ((D.baseChange ℂ) x₁) y + B x₁ ((D.baseChange ℂ) y)) +
                (B ((D.baseChange ℂ) x₂) y + B x₂ ((D.baseChange ℂ) y))
            simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
            change B ((D.baseChange ℂ) (c • x)) y + B (c • x) ((D.baseChange ℂ) y) =
              c * (B ((D.baseChange ℂ) x) y + B x ((D.baseChange ℂ) y))
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
      change F u w = 0
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
      | tmul a v₁ =>
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
        | tmul c v₂ =>
          have hsm₁ : a ⊗ₜ[ℝ] v₁ = a • ((1 : ℂ) ⊗ₜ[ℝ] v₁) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have hsm₂ : c ⊗ₜ[ℝ] v₂ = c • ((1 : ℂ) ⊗ₜ[ℝ] v₂) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hsm₁, hsm₂, map_smul F, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
          have h11 : F (1 ⊗ₜ[ℝ] v₁) (1 ⊗ₜ[ℝ] v₂) = 0 := by
            change B ((D.baseChange ℂ) (1 ⊗ₜ[ℝ] v₁)) (1 ⊗ₜ[ℝ] v₂) +
              B (1 ⊗ₜ[ℝ] v₁) ((D.baseChange ℂ) (1 ⊗ₜ[ℝ] v₂)) = 0
            rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
            change ωC ![1 ⊗ₜ[ℝ] D v₁, 1 ⊗ₜ[ℝ] v₂] + ωC ![1 ⊗ₜ[ℝ] v₁, 1 ⊗ₜ[ℝ] D v₂] = 0
            rw [hωC_tmul, hωC_tmul, ← Complex.ofReal_add,
              (mem_dualCancelSubmodule D ω).mp hω v₁ v₂, Complex.ofReal_zero]
          rw [h11, mul_zero, mul_zero]
    rw [hC, Submodule.mem_bot] at hωC_mem
    rw [Submodule.mem_bot]
    ext v
    rw [fin2_vec_eq v]
    apply Complex.ofReal_injective
    rw [← hωC_tmul (v 0) (v 1), hωC_mem]
    simp
  · intro hR
    rw [eq_bot_iff]
    intro ωC hωC
    let ω_re := complexRestrictAlternating ωC Complex.reLm
    let ω_im := complexRestrictAlternating ωC Complex.imLm
    have hre_mem : ω_re ∈ dualCancelSubmodule D := fun v₁ v₂ ↦ by
      have h := (mem_dualCancelSubmodule (D.baseChange ℂ) ωC).mp hωC (1 ⊗ₜ[ℝ] v₁) (1 ⊗ₜ[ℝ] v₂)
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at h
      simpa [ω_re, complexRestrictAlternating] using congrArg Complex.re h
    have him_mem : ω_im ∈ dualCancelSubmodule D := fun v₁ v₂ ↦ by
      have h := (mem_dualCancelSubmodule (D.baseChange ℂ) ωC).mp hωC (1 ⊗ₜ[ℝ] v₁) (1 ⊗ₜ[ℝ] v₂)
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at h
      simpa [ω_im, complexRestrictAlternating] using congrArg Complex.im h
    rw [hR, Submodule.mem_bot] at hre_mem him_mem
    have htmul (v₁ v₂ : V) : ωC ![1 ⊗ₜ[ℝ] v₁, 1 ⊗ₜ[ℝ] v₂] = 0 := by
      apply Complex.ext
      · have h := congrArg (fun f : V [⋀^Fin 2]→ₗ[ℝ] ℝ ↦ f ![v₁, v₂]) hre_mem
        simpa [ω_re, complexRestrictAlternating] using h
      · have h := congrArg (fun f : V [⋀^Fin 2]→ₗ[ℝ] ℝ ↦ f ![v₁, v₂]) him_mem
        simpa [ω_im, complexRestrictAlternating] using h
    rw [Submodule.mem_bot]
    ext v
    rw [fin2_vec_eq v, zero_apply]
    let B : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ := altToBilinear ωC
    change B (v 0) (v 1) = 0
    induction (v 0) using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | tmul a x =>
      induction (v 1) using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
      | tmul c y =>
        have hsm₁ : a ⊗ₜ[ℝ] x = a • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hsm₂ : c ⊗ₜ[ℝ] y = c • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsm₁, hsm₂, map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
        change a * (c * ωC ![1 ⊗ₜ[ℝ] x, 1 ⊗ₜ[ℝ] y]) = 0
        rw [htmul x y, mul_zero, mul_zero]

/-- Over `ℝ`, a finite-dimensional almost abelian Lie algebra `almostAbelianLie D` is
cocomplete if and only if `D` is invertible and its complexification `D.baseChange ℂ` has no
pair of eigenvalues whose sum is zero. -/
theorem isCocomplete_almostAbelianLie_iff_real
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : Module.End ℝ V) :
    IsCocomplete ℝ (almostAbelianLie D) ↔
      IsUnit D ∧ ∀ μ ν : ℂ,
        Module.End.HasEigenvalue (D.baseChange ℂ) μ →
          Module.End.HasEigenvalue (D.baseChange ℂ) ν → μ + ν ≠ 0 := by
  have _ : FiniteDimensional ℂ (ℂ ⊗[ℝ] V) :=
    Module.Finite.of_basis ((Module.finBasis ℝ V).baseChange ℂ)
  have hunit : IsUnit (D.baseChange ℂ) ↔ IsUnit D := by
    rw [LinearMap.isUnit_iff_range_eq_top, LinearMap.isUnit_iff_range_eq_top,
      ← LinearMap.baseChange_range, Submodule.baseChange_eq_top_iff]
  rw [isCocomplete_almostAbelianLie_iff_dualCancelSubmodule_eq_bot_and_isUnit,
    ← dualCancelSubmodule_baseChange_complex_eq_bot_iff D, ← hunit,
    ← isCocomplete_almostAbelianLie_iff_dualCancelSubmodule_eq_bot_and_isUnit,
    isCocomplete_almostAbelianLie_iff_complex, hunit]

end CocompleteCharacterization

end Papers.arxiv_2511_12531
