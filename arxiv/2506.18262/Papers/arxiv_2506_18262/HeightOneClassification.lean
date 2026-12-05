module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18262.HeightOneLemma52

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Submodule.Atom

/-!
# Classification of Height-One Simple Smooth Modules over `W_n^+` and Proposition 7.1

This module completes Section 5 (Theorem 5.5, importing Lemma 5.2 from `HeightOneLemma52`) and
Section 7.1 (Proposition 7.1) of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms:

1. **Theorem 5.5 (`\label{the second main-result}`, L783–803)**: classification of all simple
   smooth `W_n^+`-modules (`n ≥ 2`) of height `ℓ_V = 1` as precisely the nontrivial simple modules
   listed in Lemma 5.2 (parts (1)–(3)), and proof (via `HeightOneLemma52`) that every such module
   is simple, smooth, and of height `1`.
2. **Section 7.1, Proposition 7.1 (`\label{Exam-1}`, L1026–1061)**: for `n ≥ 2` and any Lie
   character `φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0)`, the induced module
   `W(φ) = Ind_{𝔤_{≥ 0}}^{W_n^+} (K v_φ)` is simple smooth of height `1` iff `φ(ω_n) ≠ 0`, and
   when `φ(ω_n) = 0`, `Span_K { ∂^α v_φ | |α| ≥ 1 }` is a `W_n^+`-submodule and is the unique
   maximal submodule of `W(φ)`.

## Main declarations

* `Papers.arxiv_2506_18262.exists_equiv_of_isIrreducible_wittHeight_eq_one`
* `Papers.arxiv_2506_18262.wittCharInduced`
* `Papers.arxiv_2506_18262.isIrreducible_wittCharInduced_iff`
* `Papers.arxiv_2506_18262.wittCharInduced_unique_maximal_submodule_of_euler_eq_zero`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial
open scoped exteriorPower

/-! ## Theorem 5.5 (`\label{the second main-result}`, L783–803) -/

section Theorem5_5

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every nonzero `LieModuleHom` into an irreducible Lie module is surjective. -/
private lemma surjective_of_ne_zero_of_isIrreducible {R L M N : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N]
    [LieModule.IsIrreducible R L N] {f : M →ₗ⁅R,L⁆ N} (hf : f ≠ 0) :
    Function.Surjective f := by
  have hrange_ne : f.range ≠ ⊥ := by
    intro hbot
    apply hf
    ext x
    have hx : f x ∈ f.range := ⟨x, rfl⟩
    rw [hbot, LieSubmodule.mem_bot] at hx
    exact hx
  have hrange_top : f.range = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top f.range).resolve_left hrange_ne
  intro y
  have hy : y ∈ f.range := by rw [hrange_top]; trivial
  exact hy

/-- Helper: `toTwist (toGl m) = 0 → m = 0`. -/
private lemma eq_zero_of_toTwist_toGl_eq_zero {R σ M : Type*} [AddCommGroup M]
    {c : R} {m : M}
    (h : TauCeti.GlTraceTwist.toTwist σ c (WittZeroGlModule.toGl (R := R) (σ := σ) m) = 0) :
    m = 0 := by
  have h1 := congrArg (fun x ↦ WittZeroGlModule.ofGl (TauCeti.GlTraceTwist.ofTwist x)) h
  simpa only [TauCeti.GlTraceTwist.ofTwist_zero, WittZeroGlModule.ofGl_zero] using h1

/-- Helper: `ofGl (ofTwist x) = 0 → x = 0`. -/
private lemma eq_zero_of_ofGl_ofTwist_eq_zero {R σ M : Type*} [AddCommGroup M]
    {c : R} {x : TauCeti.GlTraceTwist σ c (WittZeroGlModule R σ M)}
    (h : WittZeroGlModule.ofGl (TauCeti.GlTraceTwist.ofTwist x) = 0) :
    x = 0 := by
  apply TauCeti.GlTraceTwist.ofTwist_injective
  apply WittZeroGlModule.ofGl_injective
  rw [TauCeti.GlTraceTwist.ofTwist_zero, WittZeroGlModule.ofGl_zero]
  exact h

/-- Every nonzero finite-dimensional `gl_n(K)`-module contains an irreducible finite-dimensional
`gl_n(K)`-submodule (chosen by minimal `finrank`). -/
private lemma exists_minimal_isIrreducible_lieSubmodule {K : Type*} [Field K] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    (N : LieSubmodule K (Matrix (Fin n) (Fin n) K) M) (hNne : N ≠ ⊥)
    (hNfin : FiniteDimensional K N) :
    ∃ S : LieSubmodule K (Matrix (Fin n) (Fin n) K) M,
      S ≤ N ∧ FiniteDimensional K S ∧ LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) S := by
  classical
  have hex : ∃ d : ℕ, ∃ S : LieSubmodule K (Matrix (Fin n) (Fin n) K) M,
      S ≤ N ∧ S ≠ ⊥ ∧ Module.finrank K S = d :=
    ⟨Module.finrank K N, N, le_rfl, hNne, rfl⟩
  let d := Nat.find hex
  obtain ⟨S, hSN, hSne, hSd⟩ := Nat.find_spec hex
  have hSfin : FiniteDimensional K S := by
    let inc : S →ₗ[K] N :=
      { toFun := fun x ↦ ⟨x.1, hSN x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.of_injective inc fun x y hxy ↦
      Subtype.ext (congrArg (fun z : N ↦ z.1) hxy)
  have _ : Nontrivial S := (LieSubmodule.nontrivial_iff_ne_bot K _ M).mpr hSne
  refine ⟨S, hSN, hSfin, ⟨fun T ↦ ?_⟩⟩
  by_cases hTbot : T = ⊥
  · exact Or.inl hTbot
  · right
    by_contra hTtop
    let T' : LieSubmodule K (Matrix (Fin n) (Fin n) K) M := T.map S.incl
    have hT'leS : T' ≤ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hT'leN : T' ≤ N := le_trans hT'leS hSN
    have hT'ne : T' ≠ ⊥ := by
      intro hbot
      apply hTbot
      rw [LieSubmodule.eq_bot_iff]
      intro x hxT
      have hmem : x.1 ∈ T' := ⟨x, hxT, rfl⟩
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hT'ltS : T'.toSubmodule < S.toSubmodule := by
      refine lt_of_le_of_ne hT'leS fun heq ↦ hTtop ?_
      rw [eq_top_iff]
      intro x _
      have hmem : x.1 ∈ T' := by rw [← LieSubmodule.mem_toSubmodule, heq]; exact x.2
      obtain ⟨y, hyT, hyx⟩ := hmem
      exact Subtype.ext hyx ▸ hyT
    have hfin_lt : Module.finrank K T' < Module.finrank K S := by
      let U : Submodule K S := T'.toSubmodule.comap S.toSubmodule.subtype
      let eT' : T' ≃ₗ[K] U :=
        { toFun := fun x ↦ ⟨⟨x.1, hT'leS x.2⟩, x.2⟩
          invFun := fun y ↦ ⟨y.1.1, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hUne : U ≠ (⊤ : Submodule K S) := fun htop ↦
        hT'ltS.ne (le_antisymm hT'leS fun x hxS ↦ by
          have hmem : (⟨x, hxS⟩ : S) ∈ U := by rw [htop]; trivial
          exact hmem)
      rw [eT'.finrank_eq]
      exact Submodule.finrank_lt hUne
    have hmin := Nat.find_min hex (hSd ▸ hfin_lt)
    exact hmin ⟨T', hT'leN, hT'ne, rfl⟩

/-- Helper: if `F(P_0, M)` is irreducible over `W_n^+` (`M` nontrivial), then `M` is irreducible
over `gl_n(K)`. -/
private lemma isIrreducible_gl_of_isIrreducible_wittTensorCoPoly {K : Type*} [Field K]
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [Nontrivial M]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)] :
    LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M := by
  refine ⟨fun N ↦ ?_⟩
  by_cases hNbot : N = ⊥
  · exact Or.inl hNbot
  · right
    let P₀ := WeylAlgebra.CoPolyModule K (Fin n)
    let W := (WittTensorModule.mapRight P₀ N.incl).range
    have hWne : W ≠ ⊥ := by
      intro hbot
      have _ : Nontrivial N :=
        (LieSubmodule.nontrivial_iff_ne_bot K (Matrix (Fin n) (Fin n) K) M).mpr hNbot
      obtain ⟨x, hx⟩ := exists_ne (0 : N)
      have hmem : (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) x.1 :
          WittTensorModule K (Fin n) P₀ M) ∈ W :=
        ⟨WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) x,
          WittTensorModule.mapRight_tmul P₀ N.incl (WeylAlgebra.CoPolyModule.gen K (Fin n)) x⟩
      rw [hbot, LieSubmodule.mem_bot] at hmem
      have hc := congrArg (coPolyCoeff K (Fin n) M 0) hmem
      rw [← WeylAlgebra.CoPolyModule.dMonomial_zero, coPolyCoeff_tmul_dMonomial,
        ite_eq_left rfl, map_zero] at hc
      exact hx (Subtype.ext hc)
    have hWtop : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hWne
    have hcoeff_mem : ∀ u : WittTensorModule K (Fin n) P₀ N,
        coPolyCoeff K (Fin n) M 0 (WittTensorModule.mapRight P₀ N.incl u) ∈ N := by
      intro u
      induction u using WittTensorModule.induction_on with
      | add x y hx hy => rw [map_add, map_add]; exact N.add_mem hx hy
      | tmul p x =>
        rw [WittTensorModule.mapRight_tmul, coPolyCoeff_tmul]
        exact N.smul_mem _ x.2
    rw [eq_top_iff]
    intro m _
    have hmem : (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) m :
        WittTensorModule K (Fin n) P₀ M) ∈ W := by rw [hWtop]; trivial
    obtain ⟨z, hz⟩ := hmem
    have hc := congrArg (coPolyCoeff K (Fin n) M 0) hz
    rw [coPolyCoeff_tmul, WeylAlgebra.CoPolyModule.mvPolynomialEquiv_gen, coeff_one,
      ite_eq_left rfl, one_smul] at hc
    rw [← hc]
    exact hcoeff_mem z

/-- Case 2 of Theorem 5.5: when `(V^{(1)})^τ` contains a nonzero finite-dimensional
`gl_n`-submodule `N`, `V` is isomorphic to either `F(P_0, S)` (with `S ≇ V(δ_r, r)` for `1 ≤ r ≤ n`)
or `F(P_0, V(δ_r, r)) ⧸ \tilde{L}_n(P_0, r)` for some `1 ≤ r ≤ n - 1`. -/
private lemma exists_equiv_of_exists_finiteDimensional {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [IsSmoothWittModule K (Fin n) V] [Nontrivial V]
    (hht : wittHeight K (Fin n) V = 1)
    (φ : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.GlTraceTwist (Fin n) (1 : K)
          (WittZeroGlModule K (Fin n) (wittAnnSubmodule K (Fin n) V 1)))
      →ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆ V)
    (hφ_gen : ∀ m : wittAnnSubmodule K (Fin n) V 1,
      φ (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n))
        (TauCeti.GlTraceTwist.toTwist (Fin n) (1 : K) (WittZeroGlModule.toGl m))) = m.1)
    (N : LieSubmodule K (Matrix (Fin n) (Fin n) K)
      (TauCeti.GlTraceTwist (Fin n) (1 : K)
        (WittZeroGlModule K (Fin n) (wittAnnSubmodule K (Fin n) V 1))))
    (hNne : N ≠ ⊥) (hNfin : FiniteDimensional K N) :
    (∃ (M : LieSubmodule K (Matrix (Fin n) (Fin n) K)
          (TauCeti.GlTraceTwist (Fin n) (1 : K)
            (WittZeroGlModule K (Fin n) (wittAnnSubmodule K (Fin n) V 1)))),
        LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ n →
          IsEmpty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
            TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) ∧
        Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)) ∨
    (∃ r : ℕ, 1 ≤ r ∧ ∃ hrn : r ≤ n - 1,
      Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
          wittTildeLnSubmodule K n r (by omega)))) := by
  obtain ⟨S, _, _, hSirr⟩ := exists_minimal_isIrreducible_lieSubmodule N hNne hNfin
  let ψ : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) S →ₗ⁅K,
      Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆ V :=
    φ.comp (WittTensorModule.mapRight (WeylAlgebra.CoPolyModule K (Fin n)) S.incl)
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have _ : Nontrivial S := LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    let wS : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) S :=
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) s
    have heval : ψ wS = 0 := by rw [h0]; rfl
    have hmap : WittTensorModule.mapRight (WeylAlgebra.CoPolyModule K (Fin n)) S.incl wS =
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n)) s.1 :=
      WittTensorModule.mapRight_tmul _ S.incl _ s
    have hcomp : ψ wS = φ (WittTensorModule.mapRight (WeylAlgebra.CoPolyModule K (Fin n))
        S.incl wS) := rfl
    let m : wittAnnSubmodule K (Fin n) V 1 :=
      WittZeroGlModule.ofGl (TauCeti.GlTraceTwist.ofTwist s.1)
    have hs_eq : s.1 = TauCeti.GlTraceTwist.toTwist (Fin n) (1 : K)
        (WittZeroGlModule.toGl m) := rfl
    rw [hcomp, hmap, hs_eq, hφ_gen m] at heval
    exact hs (Subtype.ext (eq_zero_of_ofGl_ofTwist_eq_zero (Subtype.ext heval)))
  have hψ_surj : Function.Surjective ψ := surjective_of_ne_zero_of_isIrreducible hψ_ne
  by_cases hfund : ∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ n),
      Nonempty (S ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
        TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))
  · obtain ⟨r, hr1, hrn, ⟨eS⟩⟩ := hfund
    have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) :=
      TauCeti.isIrreducible_glIrreducible (exteriorPower.isGlDominantIntegral_fundamentalWeight r n)
    let ψ' : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) →ₗ⁅K,
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆ V :=
      ψ.comp
        (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) eS).symm.toLieModuleHom
    have hψ'_surj : Function.Surjective ψ' :=
      hψ_surj.comp (WittTensorModule.congrRight _ eS).symm.surjective
    have hquot_irr : LieModule.IsIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸ ψ'.ker) :=
      isIrreducible_of_lieModuleEquiv (lieModuleEquivQuotKerOfSurjective ψ' hψ'_surj).symm
    have hker_coatom : IsCoatom ψ'.ker :=
      TauCeti.isIrreducible_quotient_iff_isCoatom.mp hquot_irr
    have hspec := isCoatom_maximalSubmoduleWittTensorCoPoly (K := K) (σ := Fin n)
      (M := TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))
      (TauCeti.one_lie_glIrreducible_eq_smul
        (exteriorPower.isGlDominantIntegral_fundamentalWeight r n))
    have hker_eq : ψ'.ker = maximalSubmoduleWittTensorCoPoly K (Fin n)
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) :=
      le_antisymm (hspec.2 ψ'.ker hker_coatom.1) (by
        by_contra hnot
        have hlt : ψ'.ker < maximalSubmoduleWittTensorCoPoly K (Fin n) _ :=
          lt_of_le_of_ne (hspec.2 ψ'.ker hker_coatom.1) fun heq ↦ hnot (heq ▸ le_rfl)
        exact hspec.1.1 (hker_coatom.2 _ hlt))
    by_cases hr_top : r = n
    · subst hr_top
      exfalso
      have hker_Ln : ψ'.ker = wittLnSubmodule K r r le_rfl :=
        hker_eq.trans (wittLnSubmodule_top_eq_maximalSubmodule hr1).symm
      let eV := (lieModuleEquivQuotKerOfSurjective ψ' hψ'_surj).symm.trans
        (lieQuotEquivOfEq hker_Ln)
      have hfinV : Module.finrank K V = 1 := by
        rw [eV.toLinearEquiv.finrank_eq]
        exact finrank_quotient_wittLnSubmodule_top hr1
      have _ := isTrivial_of_finrank_eq_one K (Fin r) hfinV
      have h0 : wittHeight K (Fin r) V = 0 := by
        rw [wittHeight_eq_iff]
        refine ⟨?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
        have htop : wittAnnSubmodule K (Fin r) V 0 = ⊤ := by
          ext v
          simp only [mem_wittAnnSubmodule_iff, LieSubmodule.mem_top, iff_true]
          intro D _
          exact trivial_lie_zero _ V D v
        rw [htop]; exact top_ne_bot
      omega
    · have hrn' : r ≤ n - 1 := by omega
      right
      refine ⟨r, hr1, hrn', ?_⟩
      have hker_tilde : ψ'.ker = wittTildeLnSubmodule K n r hrn :=
        hker_eq.trans (wittTildeLnSubmodule_eq_maximalSubmodule hr1 hrn').1.symm
      exact ⟨(lieModuleEquivQuotKerOfSurjective ψ' hψ'_surj).symm.trans
        (lieQuotEquivOfEq hker_tilde)⟩
  · push Not at hfund
    have _ : LieModule.IsIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) S) :=
      isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental hfund
    have hψ_bij : Function.Bijective ψ := TauCeti.LieModule.bijective_of_ne_zero hψ_ne
    exact Or.inl ⟨S, hSirr, hfund, ⟨(TauCeti.LieModuleEquiv.ofBijective ψ hψ_bij).symm⟩⟩

/-- Case 1 of Theorem 5.5: when `(V^{(1)})^τ` has NO nonzero finite-dimensional `gl_n`-submodule,
`φ` is bijective (`V ≃ F(P_0, (V^{(1)})^τ)`) and `(V^{(1)})^τ` is an irreducible
infinite-dimensional `gl_n`-module. -/
private lemma exists_equiv_of_forall_finiteDimensional_eq_bot {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [Nontrivial (wittAnnSubmodule K (Fin n) V 1)]
    (φ : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.GlTraceTwist (Fin n) (1 : K)
          (WittZeroGlModule K (Fin n) (wittAnnSubmodule K (Fin n) V 1)))
      →ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆ V)
    (hφ_surj : Function.Surjective φ)
    (hφ_gen : ∀ m : wittAnnSubmodule K (Fin n) V 1,
      φ (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n))
        (TauCeti.GlTraceTwist.toTwist (Fin n) (1 : K) (WittZeroGlModule.toGl m))) = m.1)
    (hnofd : ∀ N : LieSubmodule K (Matrix (Fin n) (Fin n) K)
        (TauCeti.GlTraceTwist (Fin n) (1 : K)
          (WittZeroGlModule K (Fin n) (wittAnnSubmodule K (Fin n) V 1))),
      FiniteDimensional K N → N = ⊥) :
    ∃ (M : LieSubmodule K (Matrix (Fin n) (Fin n) K)
          (TauCeti.GlTraceTwist (Fin n) (1 : K)
            (WittZeroGlModule K (Fin n) (wittAnnSubmodule K (Fin n) V 1)))),
      LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ n →
        IsEmpty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
          TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) ∧
      Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) := by
  let V1 := wittAnnSubmodule K (Fin n) V 1
  let Mτ := TauCeti.GlTraceTwist (Fin n) (1 : K) (WittZeroGlModule K (Fin n) V1)
  have hker_bot : φ.ker = ⊥ := by
    by_contra hker_ne
    obtain ⟨m, hm_ne, hm_ker⟩ :=
      exists_ne_zero_tmul_coPolyModule_mem_of_forall_finiteDimensional_eq_bot hnofd
        (WeylAlgebra.CoPolyModule.gen_ne_zero K (Fin n)) φ.ker hker_ne
    rw [LieModuleHom.mem_ker] at hm_ker
    let v1 : V1 := WittZeroGlModule.ofGl (TauCeti.GlTraceTwist.ofTwist m)
    have hm_eq : m = TauCeti.GlTraceTwist.toTwist (Fin n) (1 : K)
        (WittZeroGlModule.toGl v1) := rfl
    rw [hm_eq, hφ_gen v1] at hm_ker
    exact hm_ne (eq_zero_of_ofGl_ofTwist_eq_zero (Subtype.ext hm_ker))
  have hφ_bij : Function.Bijective φ :=
    ⟨fun x y hxy ↦ sub_eq_zero.mp <| by
        have hmem : x - y ∈ φ.ker := by rw [LieModuleHom.mem_ker, map_sub, hxy, sub_self]
        rwa [hker_bot, LieSubmodule.mem_bot] at hmem,
      hφ_surj⟩
  let eV : V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
      WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) Mτ :=
    (TauCeti.LieModuleEquiv.ofBijective φ hφ_bij).symm
  have _ : LieModule.IsIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) Mτ) :=
    isIrreducible_of_lieModuleEquiv eV
  have _ : Nontrivial Mτ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V1)
    exact ⟨⟨TauCeti.GlTraceTwist.toTwist (Fin n) (1 : K) (WittZeroGlModule.toGl v), 0,
      fun h ↦ hv (eq_zero_of_toTwist_toGl_eq_zero h)⟩⟩
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) Mτ :=
    isIrreducible_gl_of_isIrreducible_wittTensorCoPoly
  let eTop : (⊤ : LieSubmodule K (Matrix (Fin n) (Fin n) K) Mτ) ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
      Mτ :=
    { toLinearMap := (⊤ : LieSubmodule K (Matrix (Fin n) (Fin n) K) Mτ).incl.toLinearMap
      invFun := fun m ↦ ⟨m, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  have hTop_irr : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
      (⊤ : LieSubmodule K (Matrix (Fin n) (Fin n) K) Mτ) :=
    isIrreducible_of_lieModuleEquiv eTop.symm
  have hTop_not : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      IsEmpty ((⊤ : LieSubmodule K (Matrix (Fin n) (Fin n) K) Mτ) ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
        TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) :=
    fun r _ _ ↦ ⟨fun e ↦ by
      have hfin : FiniteDimensional K (⊤ : LieSubmodule K (Matrix (Fin n) (Fin n) K) Mτ) :=
        Module.Finite.equiv e.symm.toLinearEquiv
      exact top_ne_bot (hnofd ⊤ hfin)⟩
  exact ⟨⊤, hTop_irr, hTop_not,
    ⟨eV.trans (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) eTop.symm)⟩⟩

/-- **Theorem 5.5 (`\label{the second main-result}`, forward direction)**:
Over an algebraically closed field `K` of characteristic zero, every simple smooth `W_n^+`-module
`V` with `wittHeight K (Fin n) V = 1` is isomorphic to either:
1. `F(P_0, M)` for a simple `gl_n(K)`-module `M` not isomorphic to `V(δ_r, r)` for `1 ≤ r ≤ n`
   (covering Lemma 5.2(1) and 5.2(2)), or
2. `F(P_0, V(δ_r, r)) ⧸ \tilde{L}_n(P_0, r)` for some `1 ≤ r ≤ n - 1` (Lemma 5.2(3)). -/
theorem exists_equiv_of_isIrreducible_wittHeight_eq_one {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [IsSmoothWittModule K (Fin n) V] [Nontrivial V]
    (hht : wittHeight K (Fin n) V = 1) :
    (∃ (M : LieSubmodule K (Matrix (Fin n) (Fin n) K)
          (TauCeti.GlTraceTwist (Fin n) (1 : K)
            (WittZeroGlModule K (Fin n) (wittAnnSubmodule K (Fin n) V 1)))),
        LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ n →
          IsEmpty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
            TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) ∧
        Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)) ∨
    (∃ r : ℕ, 1 ≤ r ∧ ∃ hrn : r ≤ n - 1,
      Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
          wittTildeLnSubmodule K n r (by omega)))) := by
  let V1 := wittAnnSubmodule K (Fin n) V 1
  have hV1_ne : V1 ≠ ⊥ := by
    change wittAnnSubmodule K (Fin n) V 1 ≠ ⊥
    rw [← hht]
    exact wittAnnSubmodule_wittHeight_ne_bot K (Fin n) V
  have _ : Nontrivial V1 :=
    (LieSubmodule.nontrivial_iff_ne_bot K (wittGe K (Fin n) 0) V).mpr hV1_ne
  have hV1_ann : ∀ x ∈ wittGeIdeal K (Fin n) 1, ∀ m : V1, ⁅x, m⁆ = 0 := fun x hx m ↦
    Subtype.ext ((mem_wittAnnSubmodule_iff K (Fin n) V).mp m.2 x.1
      ((mem_wittGeIdeal_iff K (Fin n)).mp hx))
  let Mτ := TauCeti.GlTraceTwist (Fin n) (1 : K) (WittZeroGlModule K (Fin n) V1)
  let incV1 : V1 →ₗ⁅K,wittGe K (Fin n) 0⁆ V := V1.incl
  have hinc_ne : incV1 ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V1)
    have := congrArg (fun f : V1 →ₗ⁅K,wittGe K (Fin n) 0⁆ V ↦ f v) h0
    exact hv (Subtype.ext this)
  let π : LieModule.Induced K (wittGe K (Fin n) 0) V1 →ₗ⁅K,
      Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆ V :=
    LieModule.Induced.lift incV1
  have hπ_surj : Function.Surjective π :=
    LieModule.Induced.surjective_lift_of_isIrreducible incV1 hinc_ne
  let iso := inducedEquivWittTensorCoPoly K (Fin n) V1 hV1_ann
  let φ : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) Mτ →ₗ⁅K,
      Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆ V :=
    π.comp iso.symm.toLieModuleHom
  have hφ_surj : Function.Surjective φ := hπ_surj.comp iso.symm.surjective
  have hφ_gen : ∀ m : V1,
      φ (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n))
        (TauCeti.GlTraceTwist.toTwist (Fin n) (1 : K) (WittZeroGlModule.toGl m))) = m.1 := by
    intro m
    dsimp only [φ, LieModuleHom.comp_apply, LieModuleEquiv.coe_toLieModuleHom]
    rw [← inducedEquivWittTensorCoPoly_of hV1_ann m, iso.symm_apply_apply]
    exact LieModule.Induced.lift_of incV1 m
  by_cases hfd : ∃ N : LieSubmodule K (Matrix (Fin n) (Fin n) K) Mτ,
      N ≠ ⊥ ∧ FiniteDimensional K N
  · obtain ⟨N, hNne, hNfin⟩ := hfd
    exact exists_equiv_of_exists_finiteDimensional hht φ hφ_gen N hNne hNfin
  · push Not at hfd
    have hnofd : ∀ N : LieSubmodule K (Matrix (Fin n) (Fin n) K) Mτ,
        FiniteDimensional K N → N = ⊥ := fun N hNfin ↦ by
      by_contra hne; exact hfd N hne hNfin
    exact Or.inl (exists_equiv_of_forall_finiteDimensional_eq_bot φ hφ_surj hφ_gen hnofd)

/-- **Theorem 5.5 (`\label{the second main-result}`, converse direction, L783–784 & L800–803)**:
for `1 ≤ n` over an algebraically closed field `K` of characteristic zero, every nontrivial module
listed in Lemma 5.2 is a simple smooth `W_n^+`-module with height `1`:
1. `F(P_0, M)` for any simple `gl_n(K)`-module `M` not isomorphic to `V(δ_r, r)` for
   `1 ≤ r ≤ n` (in particular not isomorphic to `V(δ_r, r)` for `0 ≤ r ≤ n`);
2. `F(P_0, V(δ_0, 0)) ≅ P_0` (`CoPolyWittModule K n`);
3. `F(P_0, V(δ_r, r)) ⧸ \tilde{L}_n(P_0, r)` for any `1 ≤ r ≤ n - 1` (`2 ≤ n`). -/
theorem lemma52_nontrivial_isIrreducible_smooth_wittHeight_eq_one.{u, w} {K : Type u} [Field K]
    [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (∀ (M : Type w) [AddCommGroup M] [Module K M]
        [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
        [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M],
        (∀ r : ℕ, 1 ≤ r → r ≤ n →
          IsEmpty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
            TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) →
        let _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) :=
          have _ : Nontrivial M :=
            LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) M
          nontrivial_wittTensorCoPoly K (Fin n) M
        LieModule.IsIrreducible K
            (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
            (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) ∧
          IsSmoothWittModule K (Fin n)
            (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) ∧
          wittHeight K (Fin n)
            (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) = 1) ∧
    (LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) ∧
      IsSmoothWittModule K (Fin n)
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) ∧
      (let _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) :=
        have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
            (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n)) :=
          TauCeti.isIrreducible_glIrreducible
            (exteriorPower.isGlDominantIntegral_fundamentalWeight 0 n)
        have _ : Nontrivial
            (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n)) :=
          LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) _
        nontrivial_wittTensorCoPoly K (Fin n) _
      wittHeight K (Fin n)
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))) = 1) ∧
      LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (CoPolyWittModule K n) ∧
      IsSmoothWittModule K (Fin n) (CoPolyWittModule K n) ∧
      wittHeight K (Fin n) (CoPolyWittModule K n) = 1) ∧
    (∀ (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1),
      let _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
          wittTildeLnSubmodule K n r (by omega)) :=
        nontrivial_quotient_wittTildeLnSubmodule (K := K) hr1 hrn
      LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
          (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
            (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
            wittTildeLnSubmodule K n r (by omega)) ∧
        IsSmoothWittModule K (Fin n)
          (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
            (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
            wittTildeLnSubmodule K n r (by omega)) ∧
        wittHeight K (Fin n)
          (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
            (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
            wittTildeLnSubmodule K n r (by omega)) = 1) := by
  refine ⟨fun M _ _ _ _ _ hnot ↦ ?_, ?_, fun r hr1 hrn ↦ ?_⟩
  · have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) M
    exact ⟨isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental hnot, inferInstance,
      (wittHeight_wittTensorCoPoly_of_not_equiv_fundamental hn hnot).2⟩
  · refine ⟨isIrreducible_wittTensorCoPoly_fundamentalZero K n, inferInstance,
      (wittHeight_wittTensorCoPoly_fundamentalZero hn).2,
      (wittHeight_coPolyWittModule (K := K) hn).1, inferInstance,
      (wittHeight_coPolyWittModule (K := K) hn).2.2⟩
  · exact ⟨isIrreducible_quotient_wittTildeLnSubmodule (K := K) hr1 hrn, inferInstance,
      (wittHeight_quotient_wittTildeLnSubmodule (K := K) hr1 hrn).2⟩

/-- **Theorem 5.5 (`\label{the second main-result}`, full characterization)**:
over an algebraically closed field `K` of characteristic zero (`1 ≤ n`), a nontrivial smooth
`W_n^+`-module `V` is simple of height `ℓ_V = 1` if and only if `V` is isomorphic to a nontrivial
module listed in Lemma 5.2:
1. `F(P_0, M)` for a simple `gl_n(K)`-module `M` not isomorphic to `V(δ_r, r)` for `0 ≤ r ≤ n`;
2. `P_0 ≅ F(P_0, V(δ_0, 0))` (`CoPolyWittModule K n`); or
3. `F(P_0, V(δ_r, r)) ⧸ \tilde{L}_n(P_0, r)` for some `1 ≤ r ≤ n - 1`. -/
theorem isIrreducible_wittHeight_eq_one_iff.{u, v} {K : Type u} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (V : Type v) [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [IsSmoothWittModule K (Fin n) V] [Nontrivial V] :
    (LieModule.IsIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V ∧
      wittHeight K (Fin n) V = 1) ↔
    (∃ (M : Type v) (_ : AddCommGroup M) (_ : Module K M)
        (_ : LieRingModule (Matrix (Fin n) (Fin n) K) M)
        (_ : LieModule K (Matrix (Fin n) (Fin n) K) M),
      LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M ∧
      (∀ r : ℕ, r ≤ n →
        IsEmpty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
          TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) ∧
      Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)) ∨
    Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
      CoPolyWittModule K n) ∨
    (∃ r : ℕ, 1 ≤ r ∧ ∃ hrn : r ≤ n - 1,
      Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
          wittTildeLnSubmodule K n r (by omega)))) := by
  constructor
  · rintro ⟨hirr, hht⟩
    have _ := hirr
    rcases exists_equiv_of_isIrreducible_wittHeight_eq_one hht with
      ⟨M, hMirr, hMnot, ⟨eV⟩⟩ | ⟨r, hr1, hrn, ⟨eV⟩⟩
    · by_cases h0 : Nonempty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
          TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) 0 n))
      · obtain ⟨e0⟩ := h0
        exact Or.inr (Or.inl ⟨(eV.trans
          (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) e0)).trans
          (wittTensorCoPolyFundamentalZeroEquivCoPoly K n)⟩)
      · refine Or.inl ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
          hMirr, fun r hrn ↦ ?_, ⟨eV⟩⟩
        cases r with
        | zero => exact ⟨fun e ↦ h0 ⟨e⟩⟩
        | succ d => exact hMnot (d + 1) (by omega) hrn
    · exact Or.inr (Or.inr ⟨r, hr1, hrn, ⟨eV⟩⟩)
  · rintro (⟨M, _, _, _, _, hMirr, hMnot, ⟨eV⟩⟩ | heV | ⟨r, hr1, hrn, ⟨eV⟩⟩)
    · have _ := hMirr
      have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) M
      obtain ⟨hIrrT, _, hHtT⟩ :=
        (lemma52_nontrivial_isIrreducible_smooth_wittHeight_eq_one.{u, v} hn).1 M
          fun r _ hrn ↦ hMnot r hrn
      have _ := hIrrT
      have _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) :=
        nontrivial_wittTensorCoPoly K (Fin n) M
      exact ⟨isIrreducible_of_lieModuleEquiv eV.symm, (wittHeight_congr K (Fin n) V eV).trans hHtT⟩
    · obtain ⟨eV⟩ := heV
      obtain ⟨hIrrC, _, hHtC⟩ := wittHeight_coPolyWittModule (K := K) hn
      have _ := hIrrC
      exact ⟨isIrreducible_of_lieModuleEquiv eV.symm, (wittHeight_congr K (Fin n) V eV).trans hHtC⟩
    · have _ := isIrreducible_quotient_wittTildeLnSubmodule (K := K) hr1 hrn
      have _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
          wittTildeLnSubmodule K n r (by omega)) :=
        nontrivial_quotient_wittTildeLnSubmodule (K := K) hr1 hrn
      exact ⟨isIrreducible_of_lieModuleEquiv eV.symm,
        (wittHeight_congr K (Fin n) V eV).trans
          (wittHeight_quotient_wittTildeLnSubmodule (K := K) hr1 hrn).2⟩

end Theorem5_5

/-! ## Section 7.1, Proposition 7.1 (`\label{Exam-1}`, L1026–1061) -/

section Proposition7_1

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Transport `TauCeti.glIrreducible n μ` across an equality of weights `μ = ν`. -/
private def glIrreducibleEquivOfEq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {μ ν : Fin n → K} (h : μ = ν) :
    TauCeti.glIrreducible n μ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ TauCeti.glIrreducible n ν := by
  subst h
  exact LieModuleEquiv.refl

/-- The induced `W_n^+`-module `W(φ) = Ind_{𝔤_{≥ 0}}^{W_n^+} (K v_φ)` from a Lie character
`φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0)` (Section 7.1, L1027–1033). -/
abbrev wittCharInduced (K : Type*) [Field K] (n : ℕ)
    (φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0)) :=
  LieModule.Induced K (wittGe K (Fin n) 0) (LieModule.CharModule K (wittGe K (Fin n) 0) φ)

/-- Canonical `Nontrivial` witness on `wittCharInduced K n φ`. -/
theorem nontrivial_wittCharInduced (K : Type*) [Field K] (n : ℕ)
    (φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0)) :
    Nontrivial (wittCharInduced K n φ) :=
  let eInd := LieModule.Induced.finsuppEquiv (E := LieModule.CharModule K (wittGe K (Fin n) 0) φ)
    (wittNegOne K (Fin n)) (isCompl_wittNegOne_wittGe_zero K (Fin n)) (wittNegOneBasis K (Fin n))
  ⟨⟨eInd (Finsupp.single 0 (LieModule.CharModule.gen φ)), 0, fun h ↦ by
    have h0 := eInd.injective (h.trans (map_zero eInd).symm)
    have hgen := congrArg (fun f : (Fin n →₀ ℕ) →₀ _ ↦ f 0) h0
    simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at hgen
    exact LieModule.CharModule.gen_ne_zero φ hgen⟩⟩

/-- Helper: `wittGeIdeal K (Fin n) 1` annihilates `CharModule K (wittGe K (Fin n) 0) φ`. -/
private lemma charModule_ann_wittGeIdeal_one {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0)) :
    ∀ x ∈ wittGeIdeal K (Fin n) 1,
      ∀ m : LieModule.CharModule K (wittGe K (Fin n) 0) φ, ⁅x, m⁆ = 0 :=
  fun x hx m ↦ LieModule.CharModule.ofChar_injective <| by
    rw [LieModule.CharModule.ofChar_lie, lieCharacter_wittGe_zero_eq_zero_of_mem_wittGeIdeal_one
      K (Fin n) φ hx, zero_mul, LieModule.CharModule.ofChar_zero]

/-- Canonical `IsSmoothWittModule` witness on `wittCharInduced K n φ`. -/
theorem isSmoothWittModule_wittCharInduced (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0)) :
    IsSmoothWittModule K (Fin n) (wittCharInduced K n φ) :=
  (isSmoothWittModule_congr
    (inducedEquivWittTensorCoPoly K (Fin n) _ (charModule_ann_wittGeIdeal_one φ))).mpr
    inferInstance

/-- Helper: `1`-dimensional `gl_n`-module `(K v_φ)^τ` is isomorphic to
`TauCeti.glIrreducible n (fun _ ↦ 1 + φ(ω_n) / n)`. -/
private lemma twistedCharModule_equiv_glIrreducible {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0)) :
    let μ : Fin n → K := fun _ ↦
      1 + (n : K)⁻¹ * φ ⟨wittEuler K (Fin n), wittEuler_mem_wittGe_zero K (Fin n)⟩
    TauCeti.IsGlDominantIntegral μ ∧
      Nonempty (TauCeti.GlTraceTwist (Fin n) (1 : K)
        (WittZeroGlModule K (Fin n) (LieModule.CharModule K (wittGe K (Fin n) 0) φ))
          ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
        TauCeti.glIrreducible n μ) := by
  intro μ
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdom : TauCeti.IsGlDominantIntegral μ := TauCeti.isGlDominantIntegral_const _
  let E := LieModule.CharModule K (wittGe K (Fin n) 0) φ
  let Mτ := TauCeti.GlTraceTwist (Fin n) (1 : K) (WittZeroGlModule K (Fin n) E)
  let v0 : Mτ := TauCeti.GlTraceTwist.toTwist (Fin n) (1 : K)
    (WittZeroGlModule.toGl (LieModule.CharModule.gen φ))
  have hv0_ne : v0 ≠ 0 := fun h ↦
    LieModule.CharModule.gen_ne_zero φ (eq_zero_of_toTwist_toGl_eq_zero h)
  have hact : ∀ A : Matrix (Fin n) (Fin n) K,
      ⁅A, v0⁆ = ((A.trace * (1 + (n : K)⁻¹ *
        φ ⟨wittEuler K (Fin n), wittEuler_mem_wittGe_zero K (Fin n)⟩)) • v0) := by
    intro A
    apply TauCeti.GlTraceTwist.ofTwist_injective
    apply WittZeroGlModule.ofGl_injective
    rw [TauCeti.GlTraceTwist.ofTwist_lie, TauCeti.GlTraceTwist.ofTwist_smul,
      WittZeroGlModule.ofGl_add, WittZeroGlModule.ofGl_lie, WittZeroGlModule.ofGl_smul,
      WittZeroGlModule.ofGl_smul]
    change ⁅matrixToWittGeZero K (Fin n) A, LieModule.CharModule.gen φ⁆ +
        (1 * A.trace) • LieModule.CharModule.gen φ = _
    rw [LieModule.CharModule.lie_gen, lieCharacter_wittGe_zero_apply,
      wittGeZeroToMatrix_matrixToWittGeZero, Fintype.card_fin, one_mul, ← add_smul]
    congr 1; ring
  have hhw : TauCeti.IsGlHighestWeightVector μ v0 := by
    rw [TauCeti.isGlHighestWeightVector_iff]
    refine ⟨hv0_ne, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hact]
      have htr : (Matrix.single i i (1 : K)).trace = 1 := by simp [Matrix.trace]
      rw [htr, one_mul]
    · rw [hact]
      have htr : (Matrix.single i j (1 : K)).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.single_apply]
        exact ite_eq_right fun ⟨hik, hjk⟩ ↦ hij.ne (hik.trans hjk.symm)
      rw [htr, zero_mul, zero_smul]
  have hspan_v0 : ∀ u : Mτ,
      u = LieModule.CharModule.ofChar (WittZeroGlModule.ofGl
        (TauCeti.GlTraceTwist.ofTwist u)) • v0 := fun u ↦ by
    apply TauCeti.GlTraceTwist.ofTwist_injective
    apply WittZeroGlModule.ofGl_injective
    apply LieModule.CharModule.ofChar_injective
    rw [TauCeti.GlTraceTwist.ofTwist_smul, WittZeroGlModule.ofGl_smul,
      LieModule.CharModule.ofChar_smul]
    change LieModule.CharModule.ofChar (WittZeroGlModule.ofGl (TauCeti.GlTraceTwist.ofTwist u)) =
      LieModule.CharModule.ofChar (WittZeroGlModule.ofGl (TauCeti.GlTraceTwist.ofTwist u)) *
        LieModule.CharModule.ofChar (LieModule.CharModule.gen φ)
    rw [LieModule.CharModule.ofChar_gen, mul_one]
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) Mτ := by
    have _ : Nontrivial Mτ := ⟨⟨v0, 0, hv0_ne⟩⟩
    refine ⟨fun W ↦ ?_⟩
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      have _ : Nontrivial W :=
        (LieSubmodule.nontrivial_iff_ne_bot K (Matrix (Fin n) (Fin n) K) Mτ).mpr hW
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      let c :=
        LieModule.CharModule.ofChar (WittZeroGlModule.ofGl (TauCeti.GlTraceTwist.ofTwist w.1))
      have hw_eq : w.1 = c • v0 := hspan_v0 w.1
      have hc : c ≠ 0 := fun h0 ↦ hw <| by
        apply Subtype.ext
        change w.1 = 0
        rw [hw_eq, h0, zero_smul]
      have hv0_mem : v0 ∈ W := by
        have hmem := W.smul_mem c⁻¹ w.2
        rwa [hw_eq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
      rw [eq_top_iff]
      intro u _
      rw [hspan_v0 u]
      exact W.smul_mem _ hv0_mem
  exact ⟨hdom, TauCeti.nonempty_lieModuleEquiv_glIrreducible hdom hhw⟩

/-- **Proposition 7.1 (`\label{Exam-1}`, Part 1, L1043–1045)**:
For `n ≥ 2` (over an algebraically closed field of characteristic zero) and any Lie character
`φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0)`, the induced module `W(φ)` is smooth and is
a simple `W_n^+`-module of height `1` if and only if `φ(ω_n) ≠ 0`. -/
theorem isIrreducible_wittCharInduced_iff {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) (φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0)) :
    let _ : IsSmoothWittModule K (Fin n) (wittCharInduced K n φ) :=
      isSmoothWittModule_wittCharInduced K n φ
    let _ : Nontrivial (wittCharInduced K n φ) := nontrivial_wittCharInduced K n φ
    (LieModule.IsIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (wittCharInduced K n φ) ∧
      wittHeight K (Fin n) (wittCharInduced K n φ) = 1) ↔
      φ ⟨wittEuler K (Fin n), wittEuler_mem_wittGe_zero K (Fin n)⟩ ≠ 0 := by
  let _ : IsSmoothWittModule K (Fin n) (wittCharInduced K n φ) :=
    isSmoothWittModule_wittCharInduced K n φ
  let _ : Nontrivial (wittCharInduced K n φ) := nontrivial_wittCharInduced K n φ
  let eW := inducedEquivWittTensorCoPoly K (Fin n) _ (charModule_ann_wittGeIdeal_one φ)
  let μ : Fin n → K := fun _ ↦
    1 + (n : K)⁻¹ * φ ⟨wittEuler K (Fin n), wittEuler_mem_wittGe_zero K (Fin n)⟩
  obtain ⟨hdom, ⟨eGl⟩⟩ := twistedCharModule_equiv_glIrreducible (by omega : 1 ≤ n) φ
  let Φ : wittCharInduced K n φ ≃ₗ⁅K,
      Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
      WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n μ) :=
    eW.trans (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) eGl)
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) (TauCeti.glIrreducible n μ) :=
    TauCeti.isIrreducible_glIrreducible hdom
  refine ⟨fun ⟨hirr, _⟩ h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hμ_eq : μ = exteriorPower.fundamentalWeight (K := K) n n := by
      ext i
      simp only [μ, h0, mul_zero, add_zero, exteriorPower.fundamentalWeight_apply,
        ite_eq_left i.isLt]
    let Φn : wittCharInduced K n φ ≃ₗ⁅K,
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) n n)) :=
      Φ.trans (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n))
        (glIrreducibleEquivOfEq hμ_eq))
    have _ : LieModule.IsIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) n n))) :=
      isIrreducible_of_lieModuleEquiv Φn
    have hLn_ne_bot : wittLnSubmodule K n n le_rfl ≠ ⊥ := by
      intro hbot
      let eExt := WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n))
        (exteriorPowerEquivGlIrreducible K n n le_rfl)
      let i0 : Fin n := ⟨0, by omega⟩
      let u : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (⋀[K]^n (Fin n → K)) :=
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single i0 1))
          (exteriorPower.firstBasisWedge n n le_rfl)
      have hu_mem : u ∈ (wittLnExteriorLieSubmodule K n n).toSubmodule := by
        rw [wittLnExterior_top_eq_ker_zero (by omega : 1 ≤ n), LinearMap.mem_ker,
          coPolyCoeff_tmul_dMonomial]
        exact ite_eq_right (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℕ) ≠ 0))
      have hmem : eExt u ∈ wittLnSubmodule K n n le_rfl := by
        rw [wittLnSubmodule_def]
        exact ⟨u, hu_mem, rfl⟩
      rw [hbot, LieSubmodule.mem_bot] at hmem
      have hu0 : u = 0 := eExt.injective (hmem.trans (map_zero eExt).symm)
      have hc := congrArg (coPolyCoeff K (Fin n) (⋀[K]^n (Fin n → K)) (Finsupp.single i0 1)) hu0
      rw [coPolyCoeff_tmul_dMonomial, ite_eq_left rfl, map_zero] at hc
      exact exteriorPower.firstBasisWedge_ne_zero n n le_rfl hc
    have hLn_ne_top : wittLnSubmodule K n n le_rfl ≠ ⊤ := by
      rw [wittLnSubmodule_top_eq_maximalSubmodule (by omega : 1 ≤ n)]
      have hdom_n := exteriorPower.isGlDominantIntegral_fundamentalWeight (K := K) n n
      have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) n n)) :=
        TauCeti.isIrreducible_glIrreducible hdom_n
      exact (isCoatom_maximalSubmoduleWittTensorCoPoly
        (TauCeti.one_lie_glIrreducible_eq_smul hdom_n)).1.1
    rcases IsSimpleOrder.eq_bot_or_eq_top (wittLnSubmodule K n n le_rfl) with hbot | htop
    · exact hLn_ne_bot hbot
    · exact hLn_ne_top htop
  · have hnot : ∀ r : ℕ, 1 ≤ r → r ≤ n →
        IsEmpty (TauCeti.glIrreducible n μ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
          TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) := by
      intro r hr1 hrn
      refine ⟨fun e ↦ ?_⟩
      have hEq : μ = exteriorPower.fundamentalWeight (K := K) r n :=
        (TauCeti.nonempty_lieModuleEquiv_glIrreducible_iff hdom
          (exteriorPower.isGlDominantIntegral_fundamentalWeight r n)).mp ⟨e⟩
      by_cases hrn' : r = n
      · subst hrn'
        have h0 := congrFun hEq ⟨0, by omega⟩
        simp only [μ, exteriorPower.fundamentalWeight_apply, ite_eq_left (by omega : 0 < r)] at h0
        have hmul :
            (r : K)⁻¹ * φ ⟨wittEuler K (Fin r), wittEuler_mem_wittGe_zero K (Fin r)⟩ = 0 :=
          add_left_cancel (h0.trans (add_zero (1 : K)).symm)
        have hr0 : (r : K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        exact hne ((mul_eq_zero.mp hmul).resolve_left hr0)
      · have h0 := congrFun hEq ⟨0, by omega⟩
        have hr := congrFun hEq ⟨r, by omega⟩
        simp only [μ, exteriorPower.fundamentalWeight_apply, ite_eq_left (by omega : 0 < r),
          ite_eq_right (lt_irrefl r)] at h0 hr
        exact one_ne_zero (h0.symm.trans hr)
    have _ : LieModule.IsIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n μ)) :=
      isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental hnot
    have hW_irr : LieModule.IsIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (wittCharInduced K n φ) :=
      isIrreducible_of_lieModuleEquiv Φ.symm
    have _ : Nontrivial (TauCeti.glIrreducible n μ) :=
      LieModule.nontrivial_of_isIrreducible K (Matrix (Fin n) (Fin n) K) _
    have _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n μ)) :=
      LieModule.nontrivial_of_isIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) _
    refine ⟨hW_irr, ?_⟩
    rw [wittHeight_congr K (Fin n) (wittCharInduced K n φ) Φ]
    exact wittHeight_wittTensorCoPoly_eq_one_of_isIrreducible (by omega : 1 ≤ n)

/-- **Proposition 7.1 (`\label{Exam-1}`, Part 2, L1045–1047)**:
When `φ(ω_n) = 0` (`n ≥ 1`), the subspace
`Span_K { ∂^α v_φ | α : Fin n →₀ ℕ, 1 ≤ α.degree }` is a `W_n^+`-Lie submodule of `W(φ)` and is
the unique maximal `W_n^+`-submodule of `W(φ)`. -/
theorem wittCharInduced_unique_maximal_submodule_of_euler_eq_zero {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (φ : LieAlgebra.LieCharacter K (wittGe K (Fin n) 0))
    (h0 : φ ⟨wittEuler K (Fin n), wittEuler_mem_wittGe_zero K (Fin n)⟩ = 0) :
    ∃ M : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (wittCharInduced K n φ),
      M.toSubmodule =
        Submodule.span K
          { w | ∃ α : Fin n →₀ ℕ, 1 ≤ α.degree ∧
              w = LieModule.Induced.finsuppEquiv (wittNegOne K (Fin n))
                (isCompl_wittNegOne_wittGe_zero K (Fin n)) (wittNegOneBasis K (Fin n))
                (Finsupp.single α (LieModule.CharModule.gen φ)) } ∧
      IsCoatom M ∧
      ∀ W : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
          (wittCharInduced K n φ),
        W ≠ ⊤ → W ≤ M := by
  let eW := inducedEquivWittTensorCoPoly K (Fin n) _ (charModule_ann_wittGeIdeal_one φ)
  let μ : Fin n → K := fun _ ↦
    1 + (n : K)⁻¹ * φ ⟨wittEuler K (Fin n), wittEuler_mem_wittGe_zero K (Fin n)⟩
  have hμ_eq : μ = exteriorPower.fundamentalWeight (K := K) n n := by
    ext i
    simp only [μ, h0, mul_zero, add_zero, exteriorPower.fundamentalWeight_apply, ite_eq_left i.isLt]
  obtain ⟨_, ⟨eGl⟩⟩ := twistedCharModule_equiv_glIrreducible hn φ
  let eGl' : TauCeti.GlTraceTwist (Fin n) (1 : K)
      (WittZeroGlModule K (Fin n) (LieModule.CharModule K (wittGe K (Fin n) 0) φ))
      ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ (⋀[K]^n (Fin n → K)) :=
    eGl.trans ((glIrreducibleEquivOfEq hμ_eq).trans
      (exteriorPowerEquivGlIrreducible K n n le_rfl).symm)
  let Φ : wittCharInduced K n φ ≃ₗ⁅K,
      Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
      WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^n (Fin n → K)) :=
    eW.trans (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) eGl')
  let M : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (wittCharInduced K n φ) :=
    (wittLnExteriorLieSubmodule K n n).comap Φ.toLieModuleHom
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) (⋀[K]^n (Fin n → K)) :=
    isIrreducible_exteriorPower K n n le_rfl
  have hspec := isCoatom_maximalSubmoduleWittTensorCoPoly (K := K) (σ := Fin n)
    (M := ⋀[K]^n (Fin n → K)) (c := (n : K)) (fun ω ↦ one_lie_exteriorPower_eq_smul ω)
  have hLn_eq_max : wittLnExteriorLieSubmodule K n n =
      maximalSubmoduleWittTensorCoPoly K (Fin n) (⋀[K]^n (Fin n → K)) := by
    apply le_antisymm
    · refine hspec.2 _ fun htop ↦ ?_
      have hmem : (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K (Fin n))
          (exteriorPower.firstBasisWedge n n le_rfl) :
            WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
              (⋀[K]^n (Fin n → K))) ∈ (wittLnExteriorLieSubmodule K n n).toSubmodule := by
        rw [htop]; trivial
      rw [wittLnExterior_top_eq_ker_zero hn, LinearMap.mem_ker,
        ← WeylAlgebra.CoPolyModule.dMonomial_zero, coPolyCoeff_tmul_dMonomial,
        ite_eq_left rfl] at hmem
      exact exteriorPower.firstBasisWedge_ne_zero n n le_rfl hmem
    · intro w hw
      change w ∈ (wittLnExteriorLieSubmodule K n n).toSubmodule
      rw [wittLnExterior_top_eq_ker_zero hn, LinearMap.mem_ker]
      exact coPolyCoeff_zero_eq_zero_of_ne_top (fun ω ↦ one_lie_exteriorPower_eq_smul ω)
        hspec.1.1 hw
  have hM_max :
      ∀ W : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
          (wittCharInduced K n φ), W ≠ ⊤ → W ≤ M := by
    intro W hWtop
    have hmap_ne : W.map Φ.toLieModuleHom ≠ ⊤ := fun htop ↦ hWtop <| by
      rw [eq_top_iff]; intro x _
      have hmem : Φ x ∈ W.map Φ.toLieModuleHom := by rw [htop]; trivial
      obtain ⟨y, hyW, hyx⟩ := hmem
      exact Φ.injective hyx ▸ hyW
    have hle : W.map Φ.toLieModuleHom ≤ wittLnExteriorLieSubmodule K n n := by
      rw [hLn_eq_max]; exact hspec.2 _ hmap_ne
    intro x hxW
    exact hle ⟨x, hxW, rfl⟩
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ hspec.1.1 <| by
    rw [← hLn_eq_max, eq_top_iff]; intro y _
    have hmem : Φ.symm y ∈ M := by rw [htop]; trivial
    simpa [M] using hmem
  have hM_coatom : IsCoatom M := ⟨hM_ne_top, fun W hlt ↦ by
    by_contra hW; exact not_le_of_gt hlt (hM_max W hW)⟩
  let eInd := LieModule.Induced.finsuppEquiv (E := LieModule.CharModule K (wittGe K (Fin n) 0) φ)
    (wittNegOne K (Fin n)) (isCompl_wittNegOne_wittGe_zero K (Fin n)) (wittNegOneBasis K (Fin n))
  have hM_span : M.toSubmodule =
      Submodule.span K
        { w | ∃ α : Fin n →₀ ℕ, 1 ≤ α.degree ∧
            w = eInd (Finsupp.single α (LieModule.CharModule.gen φ)) } := by
    apply le_antisymm
    · intro w hwM
      have hw0 : coPolyCoeff K (Fin n) (⋀[K]^n (Fin n → K)) 0 (Φ w) = 0 := by
        have hmem : Φ w ∈ (wittLnExteriorLieSubmodule K n n).toSubmodule := hwM
        rwa [wittLnExterior_top_eq_ker_zero hn, LinearMap.mem_ker] at hmem
      let g := eInd.symm w
      have hw_eq : w = ∑ α ∈ g.support, eInd (Finsupp.single α (g α)) := by
        have hg : g = ∑ α ∈ g.support, Finsupp.single α (g α) := (Finsupp.sum_single g).symm
        conv_lhs => rw [← eInd.apply_symm_apply w]
        change eInd g = _
        conv_lhs => rw [hg]
        rw [map_sum]
      rw [hw_eq]
      refine Submodule.sum_mem _ fun α hα ↦ ?_
      have hαne : α ≠ 0 := by
        intro hα0
        subst hα0
        have hcoeff : coPolyCoeff K (Fin n) (⋀[K]^n (Fin n → K)) 0 (Φ w) =
            eGl' (TauCeti.GlTraceTwist.toTwist (Fin n) (1 : K)
              (WittZeroGlModule.toGl (g 0))) := by
          rw [hw_eq, map_sum, map_sum, Finset.sum_eq_single (0 : Fin n →₀ ℕ)]
          · dsimp only [Φ, LieModuleEquiv.trans_apply]
            rw [inducedEquivWittTensorCoPoly_finsuppEquiv_single, WittTensorModule.congrRight_tmul,
              coPolyCoeff_tmul_dMonomial, ite_eq_left rfl]
          · intro β _ hβ0
            dsimp only [Φ, LieModuleEquiv.trans_apply]
            rw [inducedEquivWittTensorCoPoly_finsuppEquiv_single, WittTensorModule.congrRight_tmul,
              coPolyCoeff_tmul_dMonomial, ite_eq_right hβ0]
          · intro hnot; exact absurd hα hnot
        rw [hw0] at hcoeff
        have htw0 : TauCeti.GlTraceTwist.toTwist (Fin n) (1 : K)
            (WittZeroGlModule.toGl (g 0)) = 0 :=
          eGl'.injective (hcoeff.symm.trans (map_zero eGl').symm)
        exact Finsupp.mem_support_iff.mp hα (eq_zero_of_toTwist_toGl_eq_zero htw0)
      have hαdeg : 1 ≤ α.degree := Nat.pos_of_ne_zero fun hz ↦
        hαne ((Finsupp.degree_eq_zero_iff α).mp hz)
      have hg_eq : g α = LieModule.CharModule.ofChar (g α) • LieModule.CharModule.gen φ := by
        rw [← LieModule.CharModule.toChar_eq_smul_gen, LieModule.CharModule.toChar_ofChar]
      rw [hg_eq, ← Finsupp.smul_single, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hαdeg, rfl⟩)
    · rw [Submodule.span_le]
      rintro w ⟨α, hαdeg, rfl⟩
      change Φ (eInd (Finsupp.single α (LieModule.CharModule.gen φ))) ∈
        (wittLnExteriorLieSubmodule K n n).toSubmodule
      rw [wittLnExterior_top_eq_ker_zero hn, LinearMap.mem_ker]
      dsimp only [Φ, LieModuleEquiv.trans_apply]
      rw [inducedEquivWittTensorCoPoly_finsuppEquiv_single, WittTensorModule.congrRight_tmul,
        coPolyCoeff_tmul_dMonomial]
      exact ite_eq_right fun hα0 ↦ by rw [hα0] at hαdeg; simp at hαdeg
  exact ⟨M, hM_span, hM_coatom, hM_max⟩

end Proposition7_1

end Papers.arxiv_2506_18262
