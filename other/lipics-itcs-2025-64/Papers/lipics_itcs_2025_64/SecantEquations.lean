module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petteri Kaski and Mateusz Michałek, "A
   Universal Sequence of Tensors for the Asymptotic Rank Conjecture", lipics-itcs-2025-64, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.64. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_64.UniversalSequences
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equations of Secant Varieties, Border Rank, and Bounds on Asymptotic Rank

This module formalizes Section 1.4 and Section 5 of the paper:
- Topological border rank `borderRank` and the elementary proof that `R̃(T) ≤ R_(T) ≤ R(T)` over
  any complete nontrivially normed field (such as `ℝ` or `ℂ`), plus the border-rank strengthening
  of Corollary 21.
- Proposition 40: equivalence between absence of nonzero degree-`p` homogeneous polynomials
  vanishing on `S ⊆ (F^d)^{⊗ 3}` and `K_{d, p}(S)` linearly spanning `L_{d, p}`.
- Corollary 41: absence of degree-`p` homogeneous equations on the `n`-th secant variety `σ_n(X)`
  implies rank and asymptotic rank bounds.
- Corollary 42 & Theorem 8 (affine and projective versions): absence of degree-`p` equations on a
  subset / projective variety of asymptotic rank `≤ r` implies every tensor in `(F^d)^{⊗ 3}` has
  asymptotic rank at most `r * ((d^3 - 1 + p).choose (d^3 - 1)) ^ (1 / p)`.
- Theorem 44: subspace version for `Y ⊆ W ⊆ (F^d)^{⊗ 3}`.
- Example 45: numerical application to `ℂ^7 ⊗ ℂ^7 ⊗ ℂ^7`
  (`18 * (342 + 186999).choose 342 ^ (1 / 186999) < 18.25`).
-/

public section

namespace Papers.lipics_itcs_2025_64

open Cslib Cslib.Tensor Filter Finset
open scoped Topology

/-! ### Coordinate evaluation of multivariate polynomials on tensors -/

section TensorPolyEval

variable {F : Type*} [Field F]

/-- Evaluate a polynomial `P : MvPolynomial (Fin d × Fin d × Fin d) F` on a tensor
`T ∈ F^{d × d × d}`. -/
noncomputable def evalTensorPoly {d : ℕ}
    (P : MvPolynomial (Fin d × Fin d × Fin d) F) (T : Tensor F (Fin d) (Fin d) (Fin d)) : F :=
  MvPolynomial.eval (fun x : Fin d × Fin d × Fin d => T x.1 x.2.1 x.2.2) P

/-- `evalTensorPoly` is homogeneous of degree `p` for `P ∈ homogeneousSubmodule _ F p`. -/
theorem evalTensorPoly_smul {d p : ℕ} {P : MvPolynomial (Fin d × Fin d × Fin d) F}
    (hP : P.IsHomogeneous p) (c : F) (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    evalTensorPoly P (c • T) = c ^ p * evalTensorPoly P T := by
  unfold evalTensorPoly
  have hfun : (fun x : Fin d × Fin d × Fin d => (c • T) x.1 x.2.1 x.2.2) =
      c • (fun x : Fin d × Fin d × Fin d => T x.1 x.2.1 x.2.2) := by
    funext x; simp [smul_eq_mul]
  rw [hfun]
  exact hP.eval_smul c (fun x => T x.1 x.2.1 x.2.2)

private lemma isHomogeneous_rename {σ τ R : Type*} [CommSemiring R] (f : σ → τ)
    {p : ℕ} {P : MvPolynomial σ R} (hP : P.IsHomogeneous p) :
    (MvPolynomial.rename f P).IsHomogeneous p :=
  hP.rename_isHomogeneous

/-- **Proposition 40 (Span of the image of a subset):**
Over any field `F`, for any subset `S ⊆ (F^d)^{⊗ 3}`, the following are equivalent:
1. No nonzero homogeneous polynomial of degree `p` vanishes on `S`.
2. `K_{d, p}(S)` linearly spans `L_{d, p}`. -/
theorem proposition40_span_iff_no_vanishing_poly {d p : ℕ}
    (S : Set (Tensor F (Fin d) (Fin d) (Fin d))) :
    (∀ P : MvPolynomial (Fin d × Fin d × Fin d) F,
        P.IsHomogeneous p → (∀ T ∈ S, evalTensorPoly P T = 0) → P = 0) ↔
      Submodule.span F (Tensor.tpow p '' S) = fullCompSpan F d p := by
  let eUniv : {x : Fin d × Fin d × Fin d // x ∈ (Finset.univ : Finset _)} ≃
      (Fin d × Fin d × Fin d) := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hSub_le : Submodule.span F (Tensor.tpow p '' S) ≤ fullCompSpan F d p := by
    rw [Submodule.span_le]
    rintro _ ⟨T, _, rfl⟩
    exact tpow_mem_compSpan p (hasSupportIn_univ T)
  constructor
  · intro hno
    apply le_antisymm hSub_le
    set M : Submodule F (fullCompSpan F d p) :=
      Submodule.span F {v : fullCompSpan F d p | ∃ T ∈ S, v.1 = Tensor.tpow p T}
    suffices hM : M = ⊤ by
      intro x hx
      have hmem : (⟨x, hx⟩ : fullCompSpan F d p) ∈ M := by rw [hM]; trivial
      have hmap : M.map (fullCompSpan F d p).subtype =
          Submodule.span F (Tensor.tpow p '' S) := by
        rw [Submodule.map_span]
        congr 1
        ext T
        simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨T', hT', hEq⟩, rfl⟩; exact ⟨T', hT', hEq.symm⟩
        · rintro ⟨T', hT', rfl⟩
          exact ⟨⟨Tensor.tpow p T', tpow_mem_compSpan p (hasSupportIn_univ T')⟩,
            ⟨T', hT', rfl⟩, rfl⟩
      rw [← hmap]
      exact ⟨⟨x, hx⟩, hmem, rfl⟩
    by_contra hne
    obtain ⟨v, _, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
    obtain ⟨l, hlv, hlM⟩ := Submodule.exists_le_ker_of_notMem hv
    let P₀ := dualToHomogPoly F Finset.univ p l
    let P : MvPolynomial (Fin d × Fin d × Fin d) F := MvPolynomial.rename eUniv P₀.1
    have hP_hom : P.IsHomogeneous p :=
      isHomogeneous_rename eUniv ((MvPolynomial.mem_homogeneousSubmodule p _).mp P₀.2)
    have hP_van : ∀ T ∈ S, evalTensorPoly P T = 0 := by
      intro T hTS
      have hev : evalTensorPoly P T =
          MvPolynomial.eval (fun x : {x // x ∈ (Finset.univ : Finset _)} =>
            T x.1.1 x.1.2.1 x.1.2.2) P₀.1 := by
        simp only [evalTensorPoly, P, MvPolynomial.eval_rename]
        rfl
      rw [hev, eval_dualToHomogPoly Finset.univ p l (hasSupportIn_univ T)]
      exact hlM (Submodule.subset_span ⟨T, hTS, rfl⟩)
    have hP0 : P = 0 := hno P hP_hom hP_van
    have hP₀0 : P₀.1 = 0 :=
      MvPolynomial.rename_injective eUniv eUniv.injective (by simpa [P] using hP0)
    have hl0 : l = 0 := (bijective_dualToHomogPoly F Finset.univ p).1
      (Subtype.ext (by simpa [P₀] using hP₀0))
    exact hlv (by simp [hl0])
  · intro hspan P hPhom hPvan
    let P₀ : MvPolynomial {x : Fin d × Fin d × Fin d // x ∈ (Finset.univ : Finset _)} F :=
      MvPolynomial.rename eUniv.symm P
    have hP₀hom : P₀ ∈ MvPolynomial.homogeneousSubmodule _ F p := by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact isHomogeneous_rename eUniv.symm hPhom
    obtain ⟨l, hl_eq⟩ := (bijective_dualToHomogPoly F Finset.univ p).2 ⟨P₀, hP₀hom⟩
    -- Show `l` vanishes on `K_{d, p}(S)` and hence on all of `L_{d, p}`
    have hl_van : ∀ T ∈ S, l ⟨Tensor.tpow p T, tpow_mem_compSpan p (hasSupportIn_univ T)⟩ = 0 := by
      intro T hTS
      rw [← eval_dualToHomogPoly Finset.univ p l (hasSupportIn_univ T), hl_eq]
      have hev : MvPolynomial.eval (fun x : {x // x ∈ (Finset.univ : Finset _)} =>
          T x.1.1 x.1.2.1 x.1.2.2) P₀ = evalTensorPoly P T := by
        simp only [P₀, evalTensorPoly, MvPolynomial.eval_rename]
        congr 1
      rw [hev]
      exact hPvan T hTS
    have hl0 : l = 0 := by
      ext ⟨x, hx⟩
      have hmem : x ∈ Submodule.span F (Tensor.tpow p '' S) := hspan ▸ hx
      suffices hzero : ∀ y ∈ Submodule.span F (Tensor.tpow p '' S),
          ∀ hy : y ∈ fullCompSpan F d p, l ⟨y, hy⟩ = 0 from hzero x hmem hx
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨T, hTS, rfl⟩ hy'
        exact hl_van T hTS
      · intro hy'
        exact map_zero l
      · intro a b ha hb iha ihb hab
        have ha' : a ∈ fullCompSpan F d p := hSub_le ha
        have hb' : b ∈ fullCompSpan F d p := hSub_le hb
        have hsum : (⟨a + b, hab⟩ : fullCompSpan F d p) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
        rw [hsum, map_add, iha ha', ihb hb', add_zero]
      · intro c a ha iha hca
        have ha' : a ∈ fullCompSpan F d p := hSub_le ha
        have hsm : (⟨c • a, hca⟩ : fullCompSpan F d p) = c • ⟨a, ha'⟩ := rfl
        rw [hsm, map_smul, iha ha', smul_zero]
    have hP₀0 : P₀ = 0 := by
      have h1 := congrArg Subtype.val hl_eq
      rw [hl0, map_zero] at h1
      exact h1.symm
    exact MvPolynomial.rename_injective eUniv.symm eUniv.symm.injective (by simpa [P₀] using hP₀0)

/-- Helper: if `S` spans a finite-dimensional submodule `M` of dimension `k`, then every `v ∈ M`
is a linear combination of at most `k` elements of `S`. -/
theorem exists_fin_linear_comb_of_mem_span {V : Type*} [AddCommGroup V] [Module F V]
    {S : Set V} {M : Submodule F V} [FiniteDimensional F M]
    (hspan : Submodule.span F S = M) {v : V} (hv : v ∈ M) :
    ∃ (k : ℕ) (_hk : k ≤ Module.finrank F M) (s : Fin k → V) (c : Fin k → F),
      (∀ i, s i ∈ S) ∧ v = ∑ i : Fin k, c i • s i := by
  classical
  let gen : Set M := {w : M | w.1 ∈ S}
  have hgen_span : Submodule.span F gen = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w.1 ∈ Submodule.span F S := hspan.symm ▸ w.2
    have hmap : (Submodule.span F gen).map M.subtype = Submodule.span F S := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp only [gen, Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨_, _⟩, hx, rfl⟩; exact hx
      · intro hx; exact ⟨⟨x, hspan ▸ Submodule.subset_span hx⟩, hx, rfl⟩
    rw [← hmap] at hw
    obtain ⟨u, hu, huv⟩ := hw
    exact (Subtype.ext huv) ▸ hu
  obtain ⟨t, ht_sub, hspan_t, hli_t⟩ := exists_linearIndependent F gen
  rw [hgen_span] at hspan_t
  let bt : Module.Basis t F M :=
    Module.Basis.mk hli_t (by rw [Subtype.range_coe_subtype]; exact le_of_eq hspan_t.symm)
  have : Finite t := Module.Finite.finite_basis bt
  have : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card t = Module.finrank F M := (Module.finrank_eq_card_basis bt).symm
  let e : Fin (Module.finrank F M) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨Module.finrank F M, le_rfl, fun i => (e i).1.1, fun i => bt.repr ⟨v, hv⟩ (e i),
    fun i => ht_sub (e i).2, ?_⟩
  have hrepr : v = ∑ x : t, bt.repr ⟨v, hv⟩ x • (bt x).1 := by
    have h0 : (⟨v, hv⟩ : M) = ∑ x : t, bt.repr ⟨v, hv⟩ x • bt x := (bt.sum_repr ⟨v, hv⟩).symm
    calc v = (⟨v, hv⟩ : M).1 := rfl
      _ = (∑ x : t, bt.repr ⟨v, hv⟩ x • bt x).1 := congrArg Subtype.val h0
      _ = ∑ x : t, bt.repr ⟨v, hv⟩ x • (bt x).1 := by rw [Submodule.coe_sum]; rfl
  exact hrepr.trans (Fintype.sum_equiv e (fun i => bt.repr ⟨v, hv⟩ (e i) • (e i).1.1)
    (fun x => bt.repr ⟨v, hv⟩ x • (bt x).1) (fun i => by simp [bt])).symm

/-- **Corollary 42 (Absence of low-degree equations implies low asymptotic rank; affine version):**
Over any field `F`, for `d ≥ 1`, `p ≥ 1`, if `Y ⊆ (F^d)^{⊗ 3}` satisfies `R̃(T) ≤ r` for all
`T ∈ Y` (`r ≥ 0`) and no nonzero homogeneous polynomial of degree `p` vanishes on `Y`, then every
tensor in `(F^d)^{⊗ 3}` has asymptotic rank at most `r * ((d^3 - 1 +
  p).choose (d^3 - 1)) ^ (1 / p)`. -/
theorem corollary42_asympRank_bound_of_no_vanishing_poly {d p : ℕ} (hd : 1 ≤ d) (hp1 : 1 ≤ p)
    {r : ℝ} (hr0 : 0 ≤ r)
    {Y : Set (Tensor F (Fin d) (Fin d) (Fin d))}
    (hY_rank : ∀ S ∈ Y, asympRank S ≤ r)
    (hno : ∀ P : MvPolynomial (Fin d × Fin d × Fin d) F,
      P.IsHomogeneous p → (∀ S ∈ Y, evalTensorPoly P S = 0) → P = 0)
    (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    asympRank T ≤ r * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹ := by
  have hspan : Submodule.span F (Tensor.tpow p '' Y) = fullCompSpan F d p :=
    (proposition40_span_iff_no_vanishing_poly Y).mp hno
  have : FiniteDimensional F (fullCompSpan F d p) :=
    Module.Finite.of_basis (compBasis F Finset.univ p)
  obtain ⟨k, hk, s, c, hs, hTpow⟩ :=
    exists_fin_linear_comb_of_mem_span hspan (tpow_mem_compSpan p (hasSupportIn_univ T))
  have hdim : Module.finrank F (fullCompSpan F d p) = (d ^ 3 - 1 + p).choose (d ^ 3 - 1) := by
    rw [finrank_fullCompSpan]
    have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
    have heq : d ^ 3 + p - 1 = d ^ 3 - 1 + p := by omega
    rw [heq, ← Nat.choose_symm_add]
  have hk_le : k ≤ (d ^ 3 - 1 + p).choose (d ^ 3 - 1) := hdim ▸ hk
  have hs_rank : ∀ i : Fin k, asympRank (s i) ≤ r ^ p := fun i => by
    obtain ⟨S, hSY, hSeq⟩ := hs i
    rw [← hSeq, asympRank_tpow]
    exact pow_le_pow_left₀ (asympRank_nonneg S) (hY_rank S hSY) p
  have hpow : asympRank T ^ p ≤ r ^ p * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) := by
    rw [← asympRank_tpow p T, hTpow]
    have hcalc : asympRank (∑ i : Fin k, c i • s i) ≤
        r ^ p * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) :=
      calc asympRank (∑ i : Fin k, c i • s i)
          ≤ ∑ i : Fin k, asympRank (c i • s i) := asympRank_sum_le _ _
        _ ≤ ∑ i : Fin k, asympRank (s i) := Finset.sum_le_sum fun i _ => asympRank_smul_le _ _
        _ ≤ ∑ _i : Fin k, r ^ p := Finset.sum_le_sum fun i _ => hs_rank i
        _ = (k : ℝ) * r ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) * r ^ p := by gcongr
        _ = r ^ p * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) := mul_comm _ _
    exact hcalc
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hrp : 0 ≤ r ^ p * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) := by positivity
  have hres : asympRank T ≤ r * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹ :=
    calc asympRank T = (asympRank T ^ p) ^ (p : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (asympRank_nonneg T),
            mul_inv_cancel₀ hp0, Real.rpow_one]
      _ ≤ (r ^ p * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ)) ^ (p : ℝ)⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg (asympRank_nonneg T) p) hpow (by positivity)
      _ = (r ^ p) ^ (p : ℝ)⁻¹ * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹ :=
          Real.mul_rpow (pow_nonneg hr0 p) (Nat.cast_nonneg _)
      _ = r * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, mul_inv_cancel₀ hp0, Real.rpow_one]
  exact hres

/-- **Theorem 8 (Projective version):** Let `X ⊆ ℙ((F^d)^{⊗ 3})` be a projective subset contained
in the locus of tensors of asymptotic rank at most `r` (`d ≥ 1`, `p ≥ 1`). If no nonzero homogeneous
polynomial of degree `p` vanishes on `X`, then every tensor in `(F^d)^{⊗ 3}` has asymptotic rank
at most `r * ((d^3 - 1 + p).choose (d^3 - 1)) ^ (1 / p)`. -/
theorem theorem8_projective_asympRank_bound {d p : ℕ} (hd : 1 ≤ d) (hp1 : 1 ≤ p)
    {r : ℝ} (hr0 : 0 ≤ r)
    {X : Set (Projectivization F (Tensor F (Fin d) (Fin d) (Fin d)))}
    (hX_rank : ∀ (T : Tensor F (Fin d) (Fin d) (Fin d)) (hT : T ≠ 0),
      Projectivization.mk F T hT ∈ X → asympRank T ≤ r)
    (hno : ∀ P : MvPolynomial (Fin d × Fin d × Fin d) F,
      P.IsHomogeneous p →
      (∀ (T : Tensor F (Fin d) (Fin d) (Fin d)) (hT : T ≠ 0),
        Projectivization.mk F T hT ∈ X → evalTensorPoly P T = 0) → P = 0)
    (T : Tensor F (Fin d) (Fin d) (Fin d)) :
    asympRank T ≤ r * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹ := by
  let Y : Set (Tensor F (Fin d) (Fin d) (Fin d)) :=
    {S | ∃ hS : S ≠ 0, Projectivization.mk F S hS ∈ X}
  refine corollary42_asympRank_bound_of_no_vanishing_poly hd hp1 hr0 (Y := Y) ?_ ?_ T
  · rintro S ⟨hS, hmem⟩
    exact hX_rank S hS hmem
  · intro P hPhom hPvan
    exact hno P hPhom fun S hS hmem => hPvan S ⟨hS, hmem⟩

end TensorPolyEval

/-! ### Topological border rank and Corollary 41 -/

section BorderRankAndSecant

/-- The `n`-th secant locus `σ_n(X)` of the Segre variety in `(𝕜^d)^{⊗ 3}`: the topological
closure of the set of tensors of rank at most `n`. -/
def secantLocus (𝕜 : Type*) [NontriviallyNormedField 𝕜] (d n : ℕ) :
    Set (Tensor 𝕜 (Fin d) (Fin d) (Fin d)) :=
  closure {T : Tensor 𝕜 (Fin d) (Fin d) (Fin d) | Tensor.Rank n T}

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The topological border rank `R_(T)` of a tensor `T ∈ (𝕜^d)^{⊗ 3}`: the smallest `r : ℕ`
such that `T ∈ closure {S | Rank r S}` (every neighborhood of `T` contains a tensor of
rank `≤ r`). -/
noncomputable def borderRank {d : ℕ} (T : Tensor 𝕜 (Fin d) (Fin d) (Fin d)) : ℕ :=
  sInf {r : ℕ | T ∈ secantLocus 𝕜 d r}

/-- `borderRank T ≤ tensorRank T`. -/
theorem borderRank_le_tensorRank {d : ℕ} (T : Tensor 𝕜 (Fin d) (Fin d) (Fin d)) :
    borderRank T ≤ tensorRank T :=
  Nat.sInf_le (subset_closure (rank_tensorRank T))

/-- `T ∈ secantLocus 𝕜 d (borderRank T)`. -/
theorem mem_secantLocus_borderRank {d : ℕ} (T : Tensor 𝕜 (Fin d) (Fin d) (Fin d)) :
    T ∈ secantLocus 𝕜 d (borderRank T) :=
  Nat.sInf_mem (s := {r : ℕ | T ∈ secantLocus 𝕜 d r})
    ⟨tensorRank T, subset_closure (rank_tensorRank T)⟩

/-- Continuity of the Kronecker power map `T ↦ T ^ ⊠ q`. -/
theorem continuous_tpow {d : ℕ} (q : ℕ) :
    Continuous (Tensor.tpow q : Tensor 𝕜 (Fin d) (Fin d) (Fin d) →
      Tensor 𝕜 (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)) := by
  refine continuous_pi fun I => continuous_pi fun J => continuous_pi fun K => ?_
  simp only [Tensor.tpow_apply]
  refine continuous_finsetProd _ fun ℓ _ => ?_
  exact ((continuous_apply (K ℓ)).comp ((continuous_apply (J ℓ)).comp (continuous_apply (I ℓ))))

/-- Continuity of `evalTensorPoly P`. -/
theorem continuous_evalTensorPoly {d : ℕ} (P : MvPolynomial (Fin d × Fin d × Fin d) 𝕜) :
    Continuous (evalTensorPoly P) := by
  classical
  have hrew : (evalTensorPoly P : Tensor 𝕜 (Fin d) (Fin d) (Fin d) → 𝕜) =
      fun T => ∑ m ∈ P.support, P.coeff m *
        ∏ x : Fin d × Fin d × Fin d, T x.1 x.2.1 x.2.2 ^ m x := by
    funext T
    rw [evalTensorPoly, MvPolynomial.eval_eq']
  rw [hrew]
  refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun x _ => ?_
  exact ((continuous_apply x.2.2).comp ((continuous_apply x.2.1).comp
    (continuous_apply x.1))).pow _

variable [CompleteSpace 𝕜]

/-- **Key bound relating asymptotic rank and topological border rank:**
Over any complete nontrivially normed field `𝕜` (such as `ℝ` or `ℂ`), every tensor `T` in
`secantLocus 𝕜 d r` satisfies `R̃(T) ≤ r`, and in particular `R̃(T) ≤ R_(T)`. -/
theorem asympRank_le_of_mem_secantLocus {d r : ℕ} (hd : 1 ≤ d)
    {T : Tensor 𝕜 (Fin d) (Fin d) (Fin d)} (hT : T ∈ secantLocus 𝕜 d r) :
    asympRank T ≤ (r : ℝ) := by
  have hq_bound : ∀ q : ℕ, 1 ≤ q →
      (tensorRank (Tensor.tpow q T) : ℝ) ≤
        ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) * (r : ℝ) ^ q := by
    intro q _
    set M : Submodule 𝕜 (Tensor 𝕜 (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)) :=
      Submodule.span 𝕜 (Tensor.tpow q '' {S : Tensor 𝕜 (Fin d) (Fin d) (Fin d) | Tensor.Rank r S})
    have hM_le : M ≤ fullCompSpan 𝕜 d q := by
      rw [Submodule.span_le]
      rintro _ ⟨S, _, rfl⟩
      exact tpow_mem_compSpan q (hasSupportIn_univ S)
    have : FiniteDimensional 𝕜 (fullCompSpan 𝕜 d q) :=
      Module.Finite.of_basis (compBasis 𝕜 Finset.univ q)
    have : FiniteDimensional 𝕜 M := Submodule.finiteDimensional_of_le hM_le
    have hM_closed : IsClosed (M : Set (Tensor 𝕜 (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)))
      := M.isClosed_of_finiteDimensional
    have hTpow_mem : Tensor.tpow q T ∈ M := by
      have h1 : Tensor.tpow q T ∈
          closure (Tensor.tpow q '' {S : Tensor 𝕜 (Fin d) (Fin d) (Fin d) | Tensor.Rank r S}) :=
        image_closure_subset_closure_image (continuous_tpow (𝕜 := 𝕜) q) ⟨T, hT, rfl⟩
      have hsub : Tensor.tpow q '' {S : Tensor 𝕜 (Fin d) (Fin d) (Fin d) | Tensor.Rank r S} ⊆
          (M : Set _) := Submodule.subset_span
      exact hM_closed.closure_subset_iff.mpr hsub h1
    obtain ⟨k, hk, s, c, hs, hsum⟩ := exists_fin_linear_comb_of_mem_span (M := M) rfl hTpow_mem
    have hdim_M : Module.finrank 𝕜 M ≤ (d ^ 3 - 1 + q).choose (d ^ 3 - 1) := by
      have h1 : Module.finrank 𝕜 M ≤ Module.finrank 𝕜 (fullCompSpan 𝕜 d q) :=
        Submodule.finrank_mono hM_le
      rw [finrank_fullCompSpan] at h1
      have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
      have heq : d ^ 3 + q - 1 = d ^ 3 - 1 + q := by omega
      rw [heq, ← Nat.choose_symm_add] at h1
      have heq2 : d ^ 3 - 1 + q - (d ^ 3 - 1) = q := by omega
      simpa only [heq2] using h1
    have hrank : tensorRank (Tensor.tpow q T) ≤ k * r ^ q := by
      rw [hsum]
      calc tensorRank (∑ i : Fin k, c i • s i)
          ≤ ∑ i : Fin k, tensorRank (c i • s i) := tensorRank_sum_le _ _
        _ ≤ ∑ i : Fin k, tensorRank (s i) := Finset.sum_le_sum fun i _ => tensorRank_smul_le _ _
        _ ≤ ∑ _i : Fin k, r ^ q := by
            refine Finset.sum_le_sum fun i _ => ?_
            obtain ⟨S, hSr, hSeq⟩ := hs i
            rw [← hSeq]
            exact tensorRank_le_of_rank (hSr.tpow q)
        _ = k * r ^ q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hle_nat : tensorRank (Tensor.tpow q T) ≤ (d ^ 3 - 1 + q).choose (d ^ 3 - 1) * r ^ q :=
      hrank.trans (Nat.mul_le_mul_right _ (hk.trans hdim_M))
    exact_mod_cast hle_nat
  have hlim : Tendsto (fun q : ℕ =>
      (((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) ^ (q : ℝ)⁻¹) * (r : ℝ))
      atTop (𝓝 (1 * (r : ℝ))) := (tendsto_choose_rpow_inv (d ^ 3 - 1)).mul_const _
  rw [one_mul] at hlim
  refine le_of_tendsto_of_tendsto (tendsto_asympRank T) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  exact calc (tensorRank (Tensor.tpow q T) : ℝ) ^ (q : ℝ)⁻¹
      ≤ (((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) * (r : ℝ) ^ q) ^ (q : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hq_bound q hq) (by positivity)
    _ = ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) ^ (q : ℝ)⁻¹ * ((r : ℝ) ^ q) ^ (q : ℝ)⁻¹ :=
        Real.mul_rpow (Nat.cast_nonneg _) (by positivity)
    _ = ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) ^ (q : ℝ)⁻¹ * (r : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r), mul_inv_cancel₀ hq0,
          Real.rpow_one]

/-- `R̃(T) ≤ R_(T)` over any complete nontrivially normed field (e.g. `ℝ` or `ℂ`). -/
theorem asympRank_le_borderRank {d : ℕ} (hd : 1 ≤ d) (T : Tensor 𝕜 (Fin d) (Fin d) (Fin d)) :
    asympRank T ≤ (borderRank T : ℝ) :=
  asympRank_le_of_mem_secantLocus hd (mem_secantLocus_borderRank T)

/-- **Corollary 41 (Absence of low-degree equations on the `n`-th secant variety):**
Over a complete nontrivially normed field `𝕜` (such as `ℂ`), suppose no nonzero homogeneous
polynomial of degree `p ≥ 1` vanishes on the `n`-th secant variety `σ_n(X)`. Then:
1. Every tensor in `L_{d, p}` has rank at most `((d^3 - 1 + p).choose (d^3 - 1)) * n ^ p`.
2. Every tensor in `(𝕜^d)^{⊗ 3}` has asymptotic rank at most `n * ((d^3 - 1 +
  p).choose (d^3 - 1)) ^ (1 / p)`. -/
theorem corollary41_secant_equations {d n p : ℕ} (hd : 1 ≤ d) (hp1 : 1 ≤ p)
    (hno : ∀ P : MvPolynomial (Fin d × Fin d × Fin d) 𝕜,
      P.IsHomogeneous p → (∀ S ∈ secantLocus 𝕜 d n, evalTensorPoly P S = 0) → P = 0) :
    (∀ T ∈ fullCompSpan 𝕜 d p,
      tensorRank T ≤ (d ^ 3 - 1 + p).choose (d ^ 3 - 1) * n ^ p) ∧
    (∀ T : Tensor 𝕜 (Fin d) (Fin d) (Fin d),
      asympRank T ≤ (n : ℝ) * ((d ^ 3 - 1 + p).choose (d ^ 3 - 1) : ℝ) ^ (p : ℝ)⁻¹) := by
  have hno_rank : ∀ P : MvPolynomial (Fin d × Fin d × Fin d) 𝕜,
      P.IsHomogeneous p → (∀ S : Tensor 𝕜 (Fin d) (Fin d) (Fin d), Tensor.Rank n S →
        evalTensorPoly P S = 0) → P = 0 := by
    intro P hPhom hPvan
    refine hno P hPhom fun S hS => ?_
    have hclosed : IsClosed {U : Tensor 𝕜 (Fin d) (Fin d) (Fin d) | evalTensorPoly P U = 0} :=
      isClosed_eq (continuous_evalTensorPoly P) continuous_const
    exact hclosed.closure_subset_iff.mpr (fun S hSn => hPvan S hSn) hS
  have hspan : Submodule.span 𝕜
      (Tensor.tpow p '' {S : Tensor 𝕜 (Fin d) (Fin d) (Fin d) | Tensor.Rank n S}) =
      fullCompSpan 𝕜 d p :=
    (proposition40_span_iff_no_vanishing_poly _).mp hno_rank
  have hpart1 : ∀ T ∈ fullCompSpan 𝕜 d p,
      tensorRank T ≤ (d ^ 3 - 1 + p).choose (d ^ 3 - 1) * n ^ p := by
    intro T hT
    have : FiniteDimensional 𝕜 (fullCompSpan 𝕜 d p) :=
      Module.Finite.of_basis (compBasis 𝕜 Finset.univ p)
    obtain ⟨k, hk, s, c, hs, hsum⟩ := exists_fin_linear_comb_of_mem_span hspan hT
    have hdim : Module.finrank 𝕜 (fullCompSpan 𝕜 d p) = (d ^ 3 - 1 + p).choose (d ^ 3 - 1) := by
      rw [finrank_fullCompSpan]
      have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
      have heq : d ^ 3 + p - 1 = d ^ 3 - 1 + p := by omega
      rw [heq, ← Nat.choose_symm_add]
    have hrank_le : tensorRank T ≤ k * n ^ p := by
      rw [hsum]
      calc tensorRank (∑ i : Fin k, c i • s i)
          ≤ ∑ i : Fin k, tensorRank (c i • s i) := tensorRank_sum_le _ _
        _ ≤ ∑ i : Fin k, tensorRank (s i) := Finset.sum_le_sum fun i _ => tensorRank_smul_le _ _
        _ ≤ ∑ _i : Fin k, n ^ p := by
            refine Finset.sum_le_sum fun i _ => ?_
            obtain ⟨S, hSn, hSeq⟩ := hs i
            rw [← hSeq]
            exact tensorRank_le_of_rank (hSn.tpow p)
        _ = k * n ^ p := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hrank_le.trans (Nat.mul_le_mul_right _ (hdim ▸ hk))
  refine ⟨hpart1, fun T => ?_⟩
  exact corollary42_asympRank_bound_of_no_vanishing_poly hd hp1 (Nat.cast_nonneg n)
    (Y := secantLocus 𝕜 d n) (fun S hS => asympRank_le_of_mem_secantLocus hd hS) hno T

/-- **Corollary 21 (Strengthened with border rank over `ℝ` or `ℂ`):**
Either the extended asymptotic rank conjecture holds (and `ω = 2`), or there is `d ≥ 2` such that
for every `C : ℕ` and all sufficiently large `q`, some `T^{(g)}` (`g ∈ C_q^{[d]^3}`) has
asymptotic rank, border rank, and rank all strictly greater than `C * d^q`. -/
theorem corollary21_dichotomy_with_borderRank :
    (ExtendedAsymptoticRankConjecture 𝕜 ∧ omega 𝕜 = 2) ∨
    (∃ d ≥ 2, ∀ C : ℕ, ∀ᶠ q in atTop,
      ∃ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
        let T' := Tensor.reindex finFunctionFinEquiv finFunctionFinEquiv
          finFunctionFinEquiv (compTensor 𝕜 q g.1)
        (C : ℝ) * ((d ^ q : ℕ) : ℝ) < asympRank T' ∧
        (C : ℝ) * ((d ^ q : ℕ) : ℝ) < (borderRank T' : ℝ) ∧
        (C : ℝ) * ((d ^ q : ℕ) : ℝ) < (tensorRank T' : ℝ)) := by
  rcases corollary21_dichotomy 𝕜 with hleft | ⟨d, hd, hright⟩
  · exact Or.inl hleft
  · right
    refine ⟨d, hd, fun C => ?_⟩
    filter_upwards [hright C] with q ⟨g, hasymp, hrank⟩
    refine ⟨g, ?_, ?_, ?_⟩
    · simpa only [asympRank_reindex] using hasymp
    · have h1 := asympRank_le_borderRank (Nat.one_le_pow q d (by omega))
        (Tensor.reindex finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv
          (compTensor 𝕜 q g.1))
      rw [asympRank_reindex] at h1
      exact hasymp.trans_le h1
    · simpa only [tensorRank_reindex] using hrank

end BorderRankAndSecant

/-! ### Theorem 44: Subspace version -/

section SubspaceVersion

variable {F : Type*} [Field F]

/-- **Theorem 44 (Subspace version):** Let `W ⊆ (F^d)^{⊗ 3}` be a linear subspace with
`dim W ≥ 1`, and let `Y ⊆ W` be a subset such that every `S ∈ Y` has `R̃(S) ≤ r` (`r ≥ 0`).
Suppose that for `p ≥ 1` and a basis `b : Fin (dim W) → W`, no nonzero homogeneous polynomial of
degree `p` in the `b`-coordinates vanishes on `Y`. Then every tensor `T ∈ W` has asymptotic rank
at most `r * ((dim W - 1 + p).choose (dim W - 1)) ^ (1 / p)`. -/
theorem theorem44_subspace_asympRank_bound {d p : ℕ} (hp1 : 1 ≤ p)
    {r : ℝ} (hr0 : 0 ≤ r)
    (W : Submodule F (Tensor F (Fin d) (Fin d) (Fin d)))
    (hW : 1 ≤ Module.finrank F W)
    (b : Module.Basis (Fin (Module.finrank F W)) F W)
    {Y : Set W}
    (hY_rank : ∀ S ∈ Y, asympRank S.1 ≤ r)
    (hno : ∀ P : MvPolynomial (Fin (Module.finrank F W)) F,
      P.IsHomogeneous p → (∀ S ∈ Y, MvPolynomial.eval (fun i => b.repr S i) P = 0) → P = 0)
    (T : W) :
    asympRank T.1 ≤
      r * ((Module.finrank F W - 1 + p).choose (Module.finrank F W - 1) : ℝ) ^ (p : ℝ)⁻¹ := by
  classical
  let k : ℕ := Module.finrank F W
  let LW : Submodule F (Tensor F (Fin p → Fin d) (Fin p → Fin d) (Fin p → Fin d)) :=
    Submodule.span F (Set.range fun S : W => Tensor.tpow p S.1)
  let LY : Submodule F (Tensor F (Fin p → Fin d) (Fin p → Fin d) (Fin p → Fin d)) :=
    Submodule.span F (Set.range fun S : Y => Tensor.tpow p S.1.1)
  let tupleCountK (a : Fin p → Fin k) : Sym (Fin k) p :=
    ⟨(Finset.univ : Finset (Fin p)).val.map a, by simp⟩
  let Wtensor (m : Sym (Fin k) p) :
      Tensor F (Fin p → Fin d) (Fin p → Fin d) (Fin p → Fin d) :=
    ∑ a ∈ Finset.univ.filter (fun a : Fin p → Fin k => tupleCountK a = m),
      Tensor.tprodPi fun ℓ : Fin p => (b (a ℓ)).1
  have htpow_exp : ∀ S : W,
      Tensor.tpow p S.1 =
        ∑ m : Sym (Fin k) p,
          (∏ i : Fin k, b.repr S i ^ m.1.count i) • Wtensor m := by
    intro S
    have hS : S.1 = ∑ i : Fin k, b.repr S i • (b i).1 := by
      calc S.1 = (∑ i : Fin k, b.repr S i • b i).1 := congrArg Subtype.val (b.sum_repr S).symm
        _ = ∑ i : Fin k, b.repr S i • (b i).1 := by rw [Submodule.coe_sum]; rfl
    funext I J K
    simp only [Tensor.tpow_apply, hS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.prod_sum]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin p → Fin k)))
      (t := (Finset.univ : Finset (Sym (Fin k) p)))
      (g := tupleCountK) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Wtensor, Finset.sum_apply, Tensor.tprodPi_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hm : tupleCountK a = m := (Finset.mem_filter.mp ha).2
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← hm]
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset (Fin k)))
      (g := a) (fun _ _ => Finset.mem_univ _) (fun ℓ => b.repr S (a ℓ))
    rw [← hfib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hconst : ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin p => a ℓ = i), b.repr S (a ℓ) =
        ∏ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin p => a ℓ = i), b.repr S i :=
      Finset.prod_congr rfl fun ℓ hℓ => by rw [(Finset.mem_filter.mp hℓ).2]
    rw [hconst, Finset.prod_const]
    congr 1
    simp [tupleCountK]
  have hLW_le : LW ≤ Submodule.span F (Set.range Wtensor) := by
    rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    dsimp only
    rw [htpow_exp S]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  have hfin_span : Module.finrank F (Submodule.span F (Set.range Wtensor)) ≤
      (k - 1 + p).choose (k - 1) := by
    have h1 := finrank_span_le_card (R := F) (Set.range Wtensor)
    have h2 : (Set.range Wtensor).toFinset.card ≤ Fintype.card (Sym (Fin k) p) := by
      have := Set.toFinset_range Wtensor
      rw [this]
      exact Finset.card_image_le
    have hcard : Fintype.card (Sym (Fin k) p) = (k - 1 + p).choose (k - 1) := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin]
      have heq : k + p - 1 = k - 1 + p := by omega
      rw [heq, ← Nat.choose_symm_add]
    exact (h1.trans (by simpa using h2)).trans_eq hcard
  have hdim_LW : Module.finrank F LW ≤ (k - 1 + p).choose (k - 1) :=
    (Submodule.finrank_mono hLW_le).trans hfin_span
  have hLY_eq_LW : LY = LW := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨S, rfl⟩
      exact Submodule.subset_span ⟨S.1, rfl⟩
    · set M : Submodule F LW :=
        Submodule.span F {v : LW | ∃ S ∈ Y, v.1 = Tensor.tpow p S.1}
      suffices hM : M = ⊤ by
        intro x hx
        have hmem : (⟨x, hx⟩ : LW) ∈ M := by rw [hM]; trivial
        have hmap : M.map LW.subtype = LY := by
          rw [Submodule.map_span]
          congr 1
          ext U
          simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype, Set.mem_range]
          constructor
          · rintro ⟨⟨_, _⟩, ⟨S, hSY, hEq⟩, rfl⟩; exact ⟨⟨S, hSY⟩, hEq.symm⟩
          · rintro ⟨⟨S, hSY⟩, rfl⟩
            exact ⟨⟨Tensor.tpow p S.1, Submodule.subset_span ⟨S, rfl⟩⟩, ⟨S, hSY, rfl⟩, rfl⟩
        rw [← hmap]
        exact ⟨⟨x, hx⟩, hmem, rfl⟩
      by_contra hne
      obtain ⟨v, _, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
      obtain ⟨l, hlv, hlM⟩ := Submodule.exists_le_ker_of_notMem hv
      obtain ⟨lExt, hlExt⟩ := LinearMap.exists_extend (p := LW) l
      let symToFinsupp (m : Sym (Fin k) p) : Fin k →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm (fun i => m.1.count i)
      have hdeg_m : ∀ m : Sym (Fin k) p, (symToFinsupp m).degree = p := fun m => by
        rw [Finsupp.degree_eq_sum]
        change ∑ i : Fin k, m.1.count i = p
        have hcard : ∀ s : Multiset (Fin k), ∑ i : Fin k, s.count i = s.card :=
          fun s => Multiset.induction_on s (by simp) fun a s ih => by
            simp [Multiset.count_cons, Finset.sum_add_distrib, ih]
        exact (hcard m.1).trans m.2
      let P : MvPolynomial (Fin k) F :=
        ∑ m : Sym (Fin k) p, lExt (Wtensor m) • MvPolynomial.monomial (symToFinsupp m) 1
      have hPhom : P.IsHomogeneous p := by
        rw [← MvPolynomial.mem_homogeneousSubmodule]
        refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_monomial (1 : F) (hdeg_m m)
      have hPeval : ∀ S : W,
          MvPolynomial.eval (fun i => b.repr S i) P =
            l ⟨Tensor.tpow p S.1, Submodule.subset_span ⟨S, rfl⟩⟩ := fun S => by
        have hcomp := congrFun (congrArg DFunLike.coe hlExt)
          ⟨Tensor.tpow p S.1, Submodule.subset_span ⟨S, rfl⟩⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hcomp
        rw [← hcomp, htpow_exp S, map_sum lExt]
        dsimp only [P]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_smul lExt, smul_eq_mul,
          MvPolynomial.eval_monomial, one_mul, mul_comm]
        congr 1
        have hprod : (symToFinsupp m).prod (fun i n => (b.repr S i) ^ n) =
            ∏ i : Fin k, (b.repr S i) ^ (symToFinsupp m i) :=
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
        rw [hprod]
        refine Finset.prod_congr rfl fun i _ => rfl
      have hP0 : P = 0 := hno P hPhom fun S hSY => by
        rw [hPeval S]
        exact hlM (Submodule.subset_span ⟨S, hSY, rfl⟩)
      have hl0 : l = 0 := by
        ext ⟨x, hx⟩
        suffices hzero : ∀ y ∈ LW, ∀ hy : y ∈ LW, l ⟨y, hy⟩ = 0 from hzero x hx hx
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨S, rfl⟩ hy'
          have h1 := hPeval S
          rw [hP0, map_zero] at h1
          exact h1.symm
        · intro hy'
          exact map_zero l
        · intro a b ha hb iha ihb hab
          have hsum : (⟨a + b, hab⟩ : LW) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [hsum, map_add, iha ha, ihb hb, add_zero]
        · intro c a ha iha hca
          have hsm : (⟨c • a, hca⟩ : LW) = c • ⟨a, ha⟩ := rfl
          rw [hsm, map_smul, iha ha, smul_zero]
      exact hlv (by simp [hl0])
  have hT_mem : Tensor.tpow p T.1 ∈ LW := Submodule.subset_span ⟨T, rfl⟩
  have hLY_span : Submodule.span F (Set.range fun S : Y => Tensor.tpow p S.1.1) = LW := hLY_eq_LW
  obtain ⟨m, hm, s, c, hs, hTpow⟩ := exists_fin_linear_comb_of_mem_span hLY_span hT_mem
  have hs_rank : ∀ i : Fin m, asympRank (s i) ≤ r ^ p := fun i => by
    obtain ⟨S, hSeq⟩ := hs i
    rw [← hSeq, asympRank_tpow]
    exact pow_le_pow_left₀ (asympRank_nonneg S.1.1) (hY_rank S.1 S.2) p
  have hpow : asympRank T.1 ^ p ≤ r ^ p * ((k - 1 + p).choose (k - 1) : ℝ) := by
    rw [← asympRank_tpow p T.1, hTpow]
    calc asympRank (∑ i : Fin m, c i • s i)
        ≤ ∑ i : Fin m, asympRank (c i • s i) := asympRank_sum_le _ _
      _ ≤ ∑ i : Fin m, asympRank (s i) := Finset.sum_le_sum fun i _ => asympRank_smul_le _ _
      _ ≤ ∑ _i : Fin m, r ^ p := Finset.sum_le_sum fun i _ => hs_rank i
      _ = (m : ℝ) * r ^ p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((k - 1 + p).choose (k - 1) : ℝ) * r ^ p := by
          gcongr
          exact_mod_cast hm.trans hdim_LW
      _ = r ^ p * ((k - 1 + p).choose (k - 1) : ℝ) := mul_comm _ _
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  calc asympRank T.1 = (asympRank T.1 ^ p) ^ (p : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (asympRank_nonneg T.1),
          mul_inv_cancel₀ hp0, Real.rpow_one]
    _ ≤ (r ^ p * ((k - 1 + p).choose (k - 1) : ℝ)) ^ (p : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (asympRank_nonneg T.1) p) hpow (by positivity)
    _ = (r ^ p) ^ (p : ℝ)⁻¹ * ((k - 1 + p).choose (k - 1) : ℝ) ^ (p : ℝ)⁻¹ :=
        Real.mul_rpow (pow_nonneg hr0 p) (Nat.cast_nonneg _)
    _ = r * ((k - 1 + p).choose (k - 1) : ℝ) ^ (p : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, mul_inv_cancel₀ hp0, Real.rpow_one]

end SubspaceVersion

/-! ### Example 45: Numerical application to `ℂ^7 ⊗ ℂ^7 ⊗ ℂ^7` -/

section Example45

private theorem choose_rpow_lt_of_bound (N K M B : ℕ) (q c : ℝ)
    (hK : K ≠ 0) (hM : 0 < M) (hB : 0 < B) (hq : 1 ≤ q)
    (hBK : 3 * B ≤ K) (hNB : (N : ℝ) / (B : ℝ) ≤ c) (hc0 : 0 ≤ c)
    (hK_mul : K * 546 ≤ M) (hc_lt : c < q ^ (546 : ℕ)) :
    ((N.choose K : ℝ) ^ (M : ℝ)⁻¹) < q := by
  have h1 : N.choose K * Nat.factorial K ≤ N ^ K := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N K
  have hfac : ∀ k : ℕ, k ^ k ≤ 3 ^ k * Nat.factorial k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · norm_num
      · have hbin : (k + 1) ^ k ≤ 3 * k ^ k := by
          have hq' : ((k + 1 : ℚ) / k) ^ k ≤ 3 := by
            have hkpos : (0 : ℚ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
            rw [show (k + 1 : ℚ) / k = 1 + (1 : ℚ) / k by field_simp [hkpos.ne']]
            rw [add_pow]
            have hterm : ∀ j ∈ Finset.range (k + 1),
                (1 : ℚ) ^ j * ((1 : ℚ) / k) ^ (k - j) * (k.choose j : ℚ) ≤
                  if k - j = 0 then 1 else (1 : ℚ) / (2 : ℚ) ^ (k - j - 1) := by
              intro j hj
              rw [one_pow, one_mul]
              have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [← Nat.choose_symm hjle]
              set m := k - j
              by_cases hm : m = 0
              · simp [hm]
              · rw [ite_eq_right hm]
                have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
                have hfac2 : 2 ^ (m - 1) ≤ Nat.factorial m := by
                  have hrec : ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) ≤ Nat.factorial n := by
                    intro n hn
                    induction n with
                    | zero => omega
                    | succ n' ihn =>
                      rcases eq_or_ne n' 0 with rfl | hn'
                      · simp
                      · rw [Nat.add_sub_cancel, Nat.factorial_succ]
                        have hih := ihn (Nat.pos_of_ne_zero hn')
                        have h2le : 2 ≤ n' + 1 := by omega
                        calc 2 ^ n' = 2 * 2 ^ (n' - 1) := by
                              rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn')]
                          _ ≤ (n' + 1) * Nat.factorial n' := Nat.mul_le_mul h2le hih
                  exact hrec m hm1
                have hch : k.choose m * Nat.factorial m ≤ k ^ m := by
                  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
                  exact Nat.descFactorial_le_pow k m
                have hch2 : k.choose m * 2 ^ (m - 1) ≤ k ^ m :=
                  (Nat.mul_le_mul_left _ hfac2).trans hch
                have hch2' : (k.choose m : ℚ) * (2 : ℚ) ^ (m - 1) ≤ (k : ℚ) ^ m := by
                  exact_mod_cast hch2
                rw [one_div, one_div, inv_pow]
                have hkpow : (0 : ℚ) < (k : ℚ) ^ m := pow_pos hkpos m
                have h2pow : (0 : ℚ) < (2 : ℚ) ^ (m - 1) :=
                  pow_pos (by norm_num : (0 : ℚ) < 2) (m - 1)
                rw [mul_comm (((k : ℚ) ^ m)⁻¹), ← div_eq_mul_inv, div_le_iff₀ hkpow,
                  ← div_eq_inv_mul, le_div_iff₀ h2pow]
                exact hch2'
            calc ∑ j ∈ Finset.range (k + 1),
                    (1 : ℚ) ^ j * ((1 : ℚ) / k) ^ (k - j) * (k.choose j : ℚ)
                ≤ ∑ j ∈ Finset.range (k + 1),
                    (if k - j = 0 then (1 : ℚ) else 1 / 2 ^ (k - j - 1)) :=
                  Finset.sum_le_sum hterm
              _ = ∑ m ∈ Finset.range (k + 1),
                    (if m = 0 then (1 : ℚ) else 1 / 2 ^ (m - 1)) := by
                  refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
                  · intro j hj
                    have hj' : j < k + 1 := Finset.mem_range.mp hj
                    exact Finset.mem_range.mpr (by omega)
                  · intro a ha b hb hab
                    have ha' := Finset.mem_range.mp ha
                    have hb' := Finset.mem_range.mp hb
                    omega
                  · intro m hm
                    have hm' := Finset.mem_range.mp hm
                    refine ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
                  · intro j _; rfl
              _ ≤ 3 := by
                  rw [Finset.sum_range_succ']
                  simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
                  have hgeom : ∑ m ∈ Finset.range k, (1 : ℚ) / 2 ^ m ≤ 2 := by
                    have hsum : ∀ n : ℕ, ∑ m ∈ Finset.range n, (1 : ℚ) / 2 ^ m = 2 - 2 / 2 ^ n := by
                      intro n
                      induction n with
                      | zero => norm_num
                      | succ n ihn =>
                        rw [Finset.sum_range_succ, ihn, pow_succ]
                        ring
                    rw [hsum k]
                    have hpos : (0 : ℚ) ≤ 2 / 2 ^ k := by positivity
                    linarith
                  linarith
          have hkpos : (0 : ℚ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
          rw [div_pow, div_le_iff₀ (pow_pos hkpos k)] at hq'
          exact_mod_cast hq'
        calc (k + 1) ^ (k + 1) = (k + 1) * (k + 1) ^ k := pow_succ' _ _
          _ ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ hbin
          _ ≤ (k + 1) * (3 * (3 ^ k * Nat.factorial k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
          _ = 3 ^ (k + 1) * Nat.factorial (k + 1) := by
              rw [pow_succ', Nat.factorial_succ]; ring
  have hfacB : B ^ K ≤ Nat.factorial K := by
    have h := hfac K
    have hmul : 3 ^ K * B ^ K ≤ K ^ K := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hBK K
    exact Nat.le_of_mul_le_mul_left (hmul.trans h) (by positivity)
  have hch_rat : (N.choose K : ℝ) ≤ c ^ K := by
    have h1' : (N.choose K : ℝ) * (Nat.factorial K : ℝ) ≤ (N : ℝ) ^ K := by
      exact_mod_cast h1
    have hfac' : (B : ℝ) ^ K ≤ (Nat.factorial K : ℝ) := by exact_mod_cast hfacB
    have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    have hfac_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
    have h1'' := (le_div_iff₀ hfac_pos).mpr h1'
    calc (N.choose K : ℝ)
        ≤ (N : ℝ) ^ K / (Nat.factorial K : ℝ) := h1''
      _ ≤ (N : ℝ) ^ K / (B : ℝ) ^ K :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hBpos K) hfac'
      _ = ((N : ℝ) / (B : ℝ)) ^ K := (div_pow _ _ _).symm
      _ ≤ c ^ K := pow_le_pow_left₀ (by positivity) hNB K
  have hlt_pow : (N.choose K : ℝ) < q ^ M := by
    calc (N.choose K : ℝ)
        ≤ c ^ K := hch_rat
      _ < (q ^ (546 : ℕ)) ^ K := pow_lt_pow_left₀ hc_lt hc0 hK
      _ = q ^ (546 * K) := (pow_mul q 546 K).symm
      _ = q ^ (K * 546) := by rw [mul_comm]
      _ ≤ q ^ M := pow_le_pow_right₀ hq hK_mul
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h := Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt_pow (inv_pos.mpr hMpos)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
    mul_inv_cancel₀ hMpos.ne', Real.rpow_one] at h

/-- **Example 45 numerical bound:**
`18 * ((7 ^ 3 - 1 + 186999).choose (7 ^ 3 - 1)) ^ (1 / 186999) < 18.25`.
Combined with Corollary 41 and the result of [36, Section 3.2] (that no nonzero homogeneous
equation of degree `186999` vanishes on the 18th secant variety of `(ℙ^6)^3`), every tensor in
`ℂ^7 ⊗ ℂ^7 ⊗ ℂ^7` has asymptotic rank strictly less than `18.25`. -/
theorem example45_numerical_bound :
    (18 : ℝ) * (((7 ^ 3 - 1 + 186999).choose (7 ^ 3 - 1) : ℝ) ^ ((186999 : ℕ) : ℝ)⁻¹) <
      (18.25 : ℝ) := by
  have hstep1 : (1086 / 1000 : ℝ) ≤ (73 / 72 : ℝ) ^ (6 : ℕ) := by
    have ha : (10279 / 10000 : ℝ) ≤ (73 / 72 : ℝ) ^ (2 : ℕ) := by norm_num
    have hb : (1086 / 1000 : ℝ) ≤ (10279 / 10000 : ℝ) ^ (3 : ℕ) := by norm_num
    calc (1086 / 1000 : ℝ) ≤ (10279 / 10000 : ℝ) ^ (3 : ℕ) := hb
      _ ≤ ((73 / 72 : ℝ) ^ (2 : ℕ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) ha 3
      _ = (73 / 72 : ℝ) ^ (6 : ℕ) := by rw [← pow_mul]
  have hstep2 : (1778 / 1000 : ℝ) ≤ (1086 / 1000 : ℝ) ^ (7 : ℕ) := by
    have ha : (1179 / 1000 : ℝ) ≤ (1086 / 1000 : ℝ) ^ (2 : ℕ) := by norm_num
    have hb : (1638 / 1000 : ℝ) ≤ (1179 / 1000 : ℝ) ^ (3 : ℕ) := by norm_num
    have hc : (1778 / 1000 : ℝ) ≤ (1638 / 1000 : ℝ) * (1086 / 1000 : ℝ) := by norm_num
    have h6 : (1638 / 1000 : ℝ) ≤ (1086 / 1000 : ℝ) ^ (6 : ℕ) :=
      calc (1638 / 1000 : ℝ) ≤ (1179 / 1000 : ℝ) ^ (3 : ℕ) := hb
        _ ≤ ((1086 / 1000 : ℝ) ^ (2 : ℕ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) ha 3
        _ = (1086 / 1000 : ℝ) ^ (6 : ℕ) := by rw [← pow_mul]
    calc (1778 / 1000 : ℝ) ≤ (1638 / 1000 : ℝ) * (1086 / 1000 : ℝ) := hc
      _ ≤ (1086 / 1000 : ℝ) ^ (6 : ℕ) * (1086 / 1000 : ℝ) := by gcongr
      _ = (1086 / 1000 : ℝ) ^ (7 : ℕ) := by rw [← pow_succ]
  have hstep3 : (1644 : ℝ) < (1778 / 1000 : ℝ) ^ (13 : ℕ) := by
    have ha : (316 / 100 : ℝ) ≤ (1778 / 1000 : ℝ) ^ (2 : ℕ) := by norm_num
    have hb : (998 / 100 : ℝ) ≤ (316 / 100 : ℝ) ^ (2 : ℕ) := by norm_num
    have hc : (994 : ℝ) ≤ (998 / 100 : ℝ) ^ (3 : ℕ) := by norm_num
    have hd : (1644 : ℝ) < (994 : ℝ) * (1778 / 1000 : ℝ) := by norm_num
    have h4 : (998 / 100 : ℝ) ≤ (1778 / 1000 : ℝ) ^ (4 : ℕ) :=
      calc (998 / 100 : ℝ) ≤ (316 / 100 : ℝ) ^ (2 : ℕ) := hb
        _ ≤ ((1778 / 1000 : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) ha 2
        _ = (1778 / 1000 : ℝ) ^ (4 : ℕ) := by rw [← pow_mul]
    have h12 : (994 : ℝ) ≤ (1778 / 1000 : ℝ) ^ (12 : ℕ) :=
      calc (994 : ℝ) ≤ (998 / 100 : ℝ) ^ (3 : ℕ) := hc
        _ ≤ ((1778 / 1000 : ℝ) ^ (4 : ℕ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h4 3
        _ = (1778 / 1000 : ℝ) ^ (12 : ℕ) := by rw [← pow_mul]
    calc (1644 : ℝ) < (994 : ℝ) * (1778 / 1000 : ℝ) := hd
      _ ≤ (1778 / 1000 : ℝ) ^ (12 : ℕ) * (1778 / 1000 : ℝ) := by gcongr
      _ = (1778 / 1000 : ℝ) ^ (13 : ℕ) := by rw [← pow_succ]
  have h546 : (1644 : ℝ) < (73 / 72 : ℝ) ^ (546 : ℕ) := by
    calc (1644 : ℝ) < (1778 / 1000 : ℝ) ^ (13 : ℕ) := hstep3
      _ ≤ ((1086 / 1000 : ℝ) ^ (7 : ℕ)) ^ (13 : ℕ) := pow_le_pow_left₀ (by norm_num) hstep2 13
      _ ≤ (((73 / 72 : ℝ) ^ (6 : ℕ)) ^ (7 : ℕ)) ^ (13 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hstep1 7) 13
      _ = (73 / 72 : ℝ) ^ (546 : ℕ) := by
          rw [← pow_mul, ← pow_mul, show 6 * 7 * 13 = 546 by norm_num]
  have hroot :
      (((7 ^ 3 - 1 + 186999).choose (7 ^ 3 - 1) : ℝ) ^ ((186999 : ℕ) : ℝ)⁻¹) <
        (73 / 72 : ℝ) :=
    choose_rpow_lt_of_bound (7 ^ 3 - 1 + 186999) (7 ^ 3 - 1) 186999 114 (73 / 72) 1644
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h546
  calc (18 : ℝ) * (((7 ^ 3 - 1 + 186999).choose (7 ^ 3 - 1) : ℝ) ^ ((186999 : ℕ) : ℝ)⁻¹)
      < (18 : ℝ) * (73 / 72 : ℝ) := mul_lt_mul_of_pos_left hroot (by norm_num)
    _ = (18.25 : ℝ) := by norm_num

end Example45

end Papers.lipics_itcs_2025_64
