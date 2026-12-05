module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06757.ComplexHomogeneous
public import Papers.arxiv_2505_06757.DilationStructure

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Homogeneous Convolutions on Finitely Generated Abelian Groups (`arXiv:2505.06757v1`)

This module formalizes Section 4, Theorem 1.3, the integer part of Example 1.4,
and Remark 1.6 from Rachel Greenfeld and Terence Tao, *Some variants of the periodic tiling
conjecture* (`arXiv:2505.06757v1`). All declarations in this module hold under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2505_06757.main_1`,
  `Papers.arxiv_2505_06757.main_1_iff_periodic`,
  `Papers.arxiv_2505_06757.main_1_periodic_iff_char`,
  `Papers.arxiv_2505_06757.main_1_iff_char`,
  `Papers.arxiv_2505_06757.main_1_compact`,
  `main_1_of_mem_compactlySupportedSubgroup`: Theorem 1.3, equivalence of nontrivial bounded
  integer solutions to $f * a = 0$,
  nontrivial lattice-periodic integer solutions, and vanishing of $\widehat{f}(\chi)$ at a
  finite-order character $\chi : G \to S^1$.
* `Papers.arxiv_2505_06757.example14Filter_not_exists_convLp_eq_zero_int`,
  `example14FilterComplex_not_exists_isOfFinOrder_fourierCoeffChar_eq_zero`: full integer part
  of Example 1.4 ($f = 3 \cdot \mathbf{1}_{\{-1, 1\}} - 2 \cdot \mathbf{1}_{\{0\}}$ has no
  nontrivial bounded integer solution to $f * a = 0$).
* `Papers.arxiv_2505_06757.main_1_const_iff_of_sum_ne_zero`,
  `Papers.arxiv_2505_06757.not_exists_convLp_eq_constLp_of_sum_eq_zero`: Remark 1.6,
  characterizing $f * a = k$ for $f * 1 \neq 0$ and refuting $f * a = k \neq 0$ when $f * 1 = 0$.

## Source correspondence

* `ptc_variants.tex:252-258, 524-547`: `main_1`, `main_1_iff_periodic`,
  `main_1_periodic_iff_char`, `main_1_iff_char`, `main_1_compact`,
  `main_1_of_mem_compactlySupportedSubgroup`.
* `ptc_variants.tex:264-265`:
  `example14FilterComplex_not_exists_isOfFinOrder_fourierCoeffChar_eq_zero`,
  `example14Filter_not_exists_convLp_eq_zero_int`.
* `ptc_variants.tex:280-281`: `main_1_const_iff_of_sum_ne_zero`,
  `not_exists_convLp_eq_constLp_of_sum_eq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06757

/-! ### 1. Additive Transport and Finite Quotient Fourier Orthogonality -/

private noncomputable def compAddEquivLp {G G₀ R : Type*} [NormedAddCommGroup R]
    (φ : G₀ ≃ G) (a : BoundedFun G R) : BoundedFun G₀ R :=
  mkBoundedFun (fun y ↦ a (φ y)) ‖a‖ (fun y ↦ norm_boundedFun_apply_le a (φ y))

@[simp]
private lemma compAddEquivLp_apply {G G₀ R : Type*} [NormedAddCommGroup R]
    (φ : G₀ ≃ G) (a : BoundedFun G R) (y : G₀) :
    compAddEquivLp φ a y = a (φ y) := by
  simp [compAddEquivLp]

private lemma convLp_equivMapDomain_gen {G G₀ R : Type*} [AddCommGroup G] [AddCommGroup G₀]
    [NormedCommRing R] (e : G ≃+ G₀) (f : G →₀ R) (a : BoundedFun G R) (y : G₀) :
    convLp (f.equivMapDomain e.toEquiv) (compAddEquivLp e.symm.toEquiv a) y =
      convLp f a (e.symm y) := by
  rw [convLp_apply, convLp_apply]
  change (f.equivMapDomain e.toEquiv).sum
      (fun x c ↦ c * compAddEquivLp e.symm.toEquiv a (y - x)) =
    f.sum (fun z c ↦ c * a (e.symm y - z))
  rw [Finsupp.sum_equivMapDomain]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  dsimp only
  have hca : compAddEquivLp e.symm.toEquiv a (y - e.toEquiv z) = a (e.symm (y - e.toEquiv z)) :=
    compAddEquivLp_apply _ _ _
  have hsub : e.symm (y - e.toEquiv z) = e.symm y - z := by
    rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_sub, AddEquiv.symm_apply_apply]
  rw [hca, hsub]

private lemma compAddEquivLp_mem_periodicSubgroup_iff {G G₀ R : Type*} [AddCommGroup G]
    [AddCommGroup G₀] [NormedAddCommGroup R] (e : G ≃+ G₀) (a : BoundedFun G R) :
    compAddEquivLp e.symm.toEquiv a ∈ periodicSubgroup G₀ R ↔ a ∈ periodicSubgroup G R := by
  rw [mem_periodicSubgroup_iff, mem_periodicSubgroup_iff]
  have h0 : (compAddEquivLp e.symm.toEquiv a : G₀ → R) = (a : G → R) ∘ e.symm := by ext y; simp
  have h1 : (a : G → R) = (compAddEquivLp e.symm.toEquiv a : G₀ → R) ∘ e := by ext x; simp
  exact ⟨fun h ↦ h1 ▸ h.comp_addEquiv e, fun h ↦ h0 ▸ h.comp_addEquiv e.symm⟩

private lemma compAddEquivLp_ne_zero_iff {G G₀ R : Type*} [Add G] [Add G₀]
    [NormedAddCommGroup R] (e : G ≃+ G₀) (a : BoundedFun G R) :
    compAddEquivLp e.symm.toEquiv a ≠ 0 ↔ a ≠ 0 := by
  constructor
  · intro h ha; apply h; ext y; simp [ha]
  · intro h ha; apply h; ext x; simpa using congrArg (fun u : BoundedFun G₀ R ↦ u (e x)) ha

private noncomputable def finsuppAddEquivFunInt {d : ℕ} : (Fin d →₀ ℤ) ≃+ (Fin d → ℤ) :=
  { Finsupp.equivFunOnFinite with map_add' := fun _ _ ↦ rfl }

private lemma circle_coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, Circle.coe_mul, ih]

private lemma circle_star_coe (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
  rw [Complex.star_def]; exact (Circle.coe_inv_eq_conj z).symm

private noncomputable def finProdChar {ι : Type*} [Fintype ι] {N : ι → ℕ}
    [∀ i, NeZero (N i)] (k : ∀ i, ZMod (N i)) : AddChar (∀ i, ZMod (N i)) Circle where
  toFun h := ∏ i : ι, ZMod.toCircle (k i * h i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' h₁ h₂ := by
    simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

private lemma finProdChar_coe {ι : Type*} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    (k h : ∀ i, ZMod (N i)) :
    (finProdChar k h : ℂ) = ∏ i : ι, (ZMod.toCircle (k i * h i) : ℂ) :=
  circle_coe_prod Finset.univ fun i ↦ ZMod.toCircle (k i * h i)

private lemma finProdChar_symm {ι : Type*} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    (k h : ∀ i, ZMod (N i)) :
    finProdChar k h = finProdChar h k := by
  simp only [finProdChar, AddChar.coe_mk]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [mul_comm]

private lemma sum_finProdChar_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    [∀ i, NeZero (N i)] (h : ∀ i, ZMod (N i)) :
    ∑ k : ∀ i, ZMod (N i), (finProdChar k h : ℂ) =
      if h = 0 then (Fintype.card (∀ i, ZMod (N i)) : ℂ) else 0 := by
  simp_rw [finProdChar_coe]
  have hsum : (∑ k : ∀ i, ZMod (N i), ∏ i : ι, (ZMod.toCircle (k i * h i) : ℂ)) =
      ∏ i : ι, ∑ ki : ZMod (N i), (ZMod.toCircle (ki * h i) : ℂ) :=
    (Fintype.prod_sum fun i ki ↦ (ZMod.toCircle (ki * h i) : ℂ)).symm
  rw [hsum]
  have hfac : ∀ i : ι,
      (∑ ki : ZMod (N i), (ZMod.toCircle (ki * h i) : ℂ)) =
        if h i = 0 then (Fintype.card (ZMod (N i)) : ℂ) else 0 := by
    intro i
    let ψ : AddChar (ZMod (N i)) ℂ :=
      ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulRight (h i))
    have hψ : ∀ ki : ZMod (N i), (ZMod.toCircle (ki * h i) : ℂ) = ψ ki := fun ki ↦ by
      simp [ψ, ZMod.stdAddChar_apply]
    simp_rw [hψ]
    classical
    rw [AddChar.sum_eq_ite ψ]
    have hzero : ψ = 0 ↔ h i = 0 := by
      constructor
      · intro h0
        have h1 : ψ 1 = 1 := by simp [h0]
        exact ZMod.injective_stdAddChar (by simpa [ψ] using h1)
      · intro hi; ext ki; simp [ψ, hi]
    simp only [hzero]
  simp_rw [hfac]
  split_ifs with hh
  · subst hh; simp [Fintype.card_pi]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hh
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi₀)

private lemma sum_finProdChar_mul_star {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    [∀ i, NeZero (N i)] (k k₀ : ∀ i, ZMod (N i)) :
    ∑ h : ∀ i, ZMod (N i), (finProdChar k h : ℂ) * star (finProdChar k₀ h : ℂ) =
      if k = k₀ then (Fintype.card (∀ i, ZMod (N i)) : ℂ) else 0 := by
  have hterm : ∀ h : ∀ i, ZMod (N i),
      (finProdChar k h : ℂ) * star (finProdChar k₀ h : ℂ) = (finProdChar h (k - k₀) : ℂ) := by
    intro h
    rw [circle_star_coe, ← Circle.coe_mul, finProdChar_symm k h, finProdChar_symm k₀ h,
      sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  simp_rw [hterm, sum_finProdChar_eq_ite, sub_eq_zero]

/-! ### 2. Equivalences `(ii) ↔ (iii)` of Theorem 1.3 -/

private lemma periodic_to_char {G : Type*} [AddCommGroup G] (f : G →₀ ℤ)
    (hap : ∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp f ap = 0) :
    ∃ χ : AddChar G Circle, IsOfFinOrder χ ∧
      fourierCoeffChar (f.mapRange Int.cast Int.cast_zero) χ = 0 := by
  classical
  rcases hap with ⟨ap, hap_per, hap_ne, hap_conv⟩
  rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff] at hap_per
  rcases hap_per with ⟨Γ, hΓ, hper⟩
  have : Γ.FiniteIndex := hΓ
  obtain ⟨ι, hfin, p, hp, epow, ⟨e₀⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite (G := G ⧸ Γ)
  let : Fintype ι := hfin
  let N : ι → ℕ := fun i ↦ p i ^ epow i
  have (i : ι) : NeZero (N i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let H := ∀ i : ι, ZMod (N i)
  let e : (G ⧸ Γ) ≃+ H := e₀.trans (DirectSum.addEquivProd _)
  let s : (G ⧸ Γ) → G := Function.surjInv QuotientAddGroup.mk_surjective
  have hs : ∀ q : G ⧸ Γ, (s q : G ⧸ Γ) = q := Function.surjInv_eq QuotientAddGroup.mk_surjective
  let b : H → ℤ := fun h ↦ ap (s (e.symm h))
  have hap_eq_b : ∀ x : G, ap x = b (e (x : G ⧸ Γ)) := by
    intro x; dsimp [b]; rw [e.symm_apply_apply]
    have hmem : x - s (x : G ⧸ Γ) ∈ Γ := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs, sub_self]
    have hsum : s (x : G ⧸ Γ) + (x - s (x : G ⧸ Γ)) = x := add_sub_cancel _ _
    rw [← hsum, hper _ _ hmem, add_sub_cancel]
  let χ : H → AddChar G Circle :=
    fun k ↦ (finProdChar k).compAddMonoidHom (e.toAddMonoidHom.comp (QuotientAddGroup.mk' Γ))
  have hχ_coe : ∀ (k : H) (x : G), (χ k x : ℂ) = (finProdChar k (e (x : G ⧸ Γ)) : ℂ) :=
    fun _ _ ↦ rfl
  have hχ_fin : ∀ k : H, IsOfFinOrder (χ k) := by
    intro k
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨Fintype.card H, Fintype.card_pos, ?_⟩
    ext x
    rw [pow_apply, one_apply]
    congr 1
    change finProdChar k (e (x : G ⧸ Γ)) ^ Fintype.card H = 1
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  let c : H → ℂ :=
    fun k ↦ (Fintype.card H : ℂ)⁻¹ * ∑ u : H, (b u : ℂ) * star (finProdChar k u : ℂ)
  have hb_exp : ∀ h : H, (b h : ℂ) = ∑ k : H, c k * (finProdChar k h : ℂ) := by
    intro h; symm
    have hsum_k : ∀ u : H, (∑ k : H, (finProdChar k h : ℂ) * star (finProdChar k u : ℂ)) =
        if h = u then (Fintype.card H : ℂ) else 0 := fun u ↦ by
      have hterm : ∀ k : H,
          (finProdChar k h : ℂ) * star (finProdChar k u : ℂ) = (finProdChar k (h - u) : ℂ) := by
        intro k
        rw [circle_star_coe, ← Circle.coe_mul, sub_eq_add_neg, AddChar.map_add_eq_mul,
          AddChar.map_neg_eq_inv]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, sum_finProdChar_eq_ite (h - u)]
      dsimp only [H]
      by_cases hhu : h = u
      · simp only [hhu, sub_self, ↓reduceIte]
      · simp only [hhu, sub_eq_zero, ↓reduceIte]
    calc
      ∑ k : H, c k * (finProdChar k h : ℂ)
        = ∑ k : H, ∑ u : H, ((finProdChar k h : ℂ) * star (finProdChar k u : ℂ)) *
            ((Fintype.card H : ℂ)⁻¹ * (b u : ℂ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [c]; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ∑ u : H, (∑ k : H, (finProdChar k h : ℂ) * star (finProdChar k u : ℂ)) *
            ((Fintype.card H : ℂ)⁻¹ * (b u : ℂ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ u : H, if h = u then (b u : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hsum_k u]
          split_ifs with hhu
          · have hcard : (Fintype.card H : ℂ) ≠ 0 := by
              exact_mod_cast (Fintype.card_ne_zero (α := H))
            rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
          · simp
      _ = (b h : ℂ) := by simp
  have hap_exp : ∀ x : G, (ap x : ℂ) = ∑ k : H, c k * (χ k x : ℂ) := fun x ↦ by
    rw [hap_eq_b x, hb_exp]; rfl
  let fC : G →₀ ℂ := f.mapRange Int.cast Int.cast_zero
  have hf_supp : fC.support ⊆ f.support := Finsupp.support_mapRange
  have hconv_exp : ∀ h : H,
      ∑ k : H, (c k * fourierCoeffChar fC (χ k)) * (finProdChar k h : ℂ) = 0 := by
    intro h
    let x := s (e.symm h)
    have hx : e (x : G ⧸ Γ) = h := by
      change e (s (e.symm h) : G ⧸ Γ) = h; rw [hs, e.apply_symm_apply]
    have hconv0 : (convLp f ap x : ℂ) = 0 := by
      rw [hap_conv, lp.coeFn_zero, Pi.zero_apply, Int.cast_zero]
    rw [convLp_apply, Int.cast_sum] at hconv0
    have hsum1 : (∑ y ∈ f.support, (f y : ℂ) * (ap (x - y) : ℂ)) = 0 := by
      simpa [Int.cast_mul] using hconv0
    have hsum2 : (∑ y ∈ f.support, (f y : ℂ) * (ap (x - y) : ℂ)) =
        ∑ k : H, c k * ((χ k x : ℂ) * fourierCoeffChar fC (χ k)) := by
      calc
        ∑ y ∈ f.support, (f y : ℂ) * (ap (x - y) : ℂ)
          = ∑ y ∈ f.support, (f y : ℂ) * ∑ k : H, c k * (χ k (x - y) : ℂ) :=
              Finset.sum_congr rfl fun y _ ↦ by rw [hap_exp]
        _ = ∑ y ∈ f.support, ∑ k : H, c k * ((f y : ℂ) * (χ k (x - y) : ℂ)) :=
              Finset.sum_congr rfl fun y _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : H, c k * ∑ y ∈ f.support, (f y : ℂ) * (χ k (x - y) : ℂ) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ k : H, c k * convLp fC (charToLp (χ k)) x := by
              refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k * ·) ?_
              rw [convLp_apply]; symm
              refine Finset.sum_subset hf_supp (fun y _ hy ↦ ?_) |>.trans ?_
              · rw [Finsupp.notMem_support_iff.mp hy, zero_mul]
              · exact Finset.sum_congr rfl fun y _ ↦ by simp [fC]
        _ = ∑ k : H, c k * ((χ k x : ℂ) * fourierCoeffChar fC (χ k)) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [convLp_charToLp_apply]
    rw [hsum1] at hsum2
    have hsum3 : (∑ k : H, c k * ((χ k x : ℂ) * fourierCoeffChar fC (χ k))) =
        ∑ k : H, (c k * fourierCoeffChar fC (χ k)) * (finProdChar k h : ℂ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hχ_coe, hx]; ring
    exact hsum3.symm.trans hsum2.symm
  have hprod_zero : ∀ k₀ : H, c k₀ * fourierCoeffChar fC (χ k₀) = 0 := by
    intro k₀
    have h0 : ∑ h : H, (∑ k : H, (c k * fourierCoeffChar fC (χ k)) * (finProdChar k h : ℂ)) *
        star (finProdChar k₀ h : ℂ) = 0 := by simp [hconv_exp]
    have h1 : ∑ k : H, (c k * fourierCoeffChar fC (χ k)) *
        ∑ h : H, (finProdChar k h : ℂ) * star (finProdChar k₀ h : ℂ) = 0 := by
      calc
        ∑ k : H, (c k * fourierCoeffChar fC (χ k)) *
            ∑ h : H, (finProdChar k h : ℂ) * star (finProdChar k₀ h : ℂ)
          = ∑ k : H, ∑ h : H, ((c k * fourierCoeffChar fC (χ k)) * (finProdChar k h : ℂ)) *
              star (finProdChar k₀ h : ℂ) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
        _ = ∑ h : H, (∑ k : H, (c k * fourierCoeffChar fC (χ k)) * (finProdChar k h : ℂ)) *
              star (finProdChar k₀ h : ℂ) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun h _ ↦ (Finset.sum_mul _ _ _).symm
        _ = 0 := h0
    have h1' : ∑ k : H, (c k * fourierCoeffChar fC (χ k)) *
        (if k = k₀ then (Fintype.card ((i : ι) → ZMod (N i)) : ℂ) else 0) = 0 := by
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_finProdChar_mul_star (N := N) k k₀]
    have h2 : (c k₀ * fourierCoeffChar fC (χ k₀)) *
        (Fintype.card ((i : ι) → ZMod (N i)) : ℂ) = 0 := by
      rw [Finset.sum_eq_single k₀] at h1'
      · simpa using h1'
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    have hcard : (Fintype.card ((i : ι) → ZMod (N i)) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := (i : ι) → ZMod (N i)))
    exact (mul_eq_zero.mp h2).resolve_right hcard
  have hx₀ : ∃ x₀ : G, ap x₀ ≠ 0 := by
    by_contra hno; push Not at hno; exact hap_ne (by ext x; exact hno x)
  rcases hx₀ with ⟨x₀, hx₀⟩
  have hsum_ne : ∑ k : H, c k * (χ k x₀ : ℂ) ≠ 0 := by
    rw [← hap_exp x₀]; exact_mod_cast hx₀
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hck : c k₀ ≠ 0 := fun hc ↦ hk₀ (by simp [hc])
  exact ⟨χ k₀, hχ_fin k₀, (mul_eq_zero.mp (hprod_zero k₀)).resolve_left hck⟩

private lemma finiteIndex_range_nsmul {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {m : ℕ} (hm : 0 < m) : (m • AddMonoidHom.id G).range.FiniteIndex := by
  classical
  let Γ := (m • AddMonoidHom.id G).range
  obtain ⟨S, hSgen, hSfin⟩ := AddGroup.fg_iff.mp (inferInstance : AddGroup.FG G)
  let S₀ : Finset G := hSfin.toFinset
  have hm_quot : ∀ q : G ⧸ Γ, m • q = 0 := fun q ↦ by
    induction q using QuotientAddGroup.induction_on with
    | H x => rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact ⟨x, rfl⟩
  let Φ : (S₀ → Fin m) → (G ⧸ Γ) := fun α ↦ ∑ s ∈ S₀.attach, (α s).val • (s.1 : G ⧸ Γ)
  have hΦ_surj : Function.Surjective Φ := by
    let A : AddSubgroup G :=
      { carrier := {x : G | ∃ α : S₀ → Fin m, (x : G ⧸ Γ) = Φ α}
        zero_mem' := ⟨fun _ ↦ ⟨0, hm⟩, by simp [Φ]⟩
        add_mem' := by
          rintro x y ⟨α, hx⟩ ⟨β, hy⟩
          refine ⟨fun s ↦ ⟨((α s).val + (β s).val) % m, Nat.mod_lt _ hm⟩, ?_⟩
          rw [QuotientAddGroup.mk_add, hx, hy]
          simp only [Φ, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← add_nsmul]
          have hdiv := Nat.div_add_mod ((α s).val + (β s).val) m
          calc
            ((α s).val + (β s).val) • (s.1 : G ⧸ Γ)
              = (m * (((α s).val + (β s).val) / m) +
                  ((α s).val + (β s).val) % m) • (s.1 : G ⧸ Γ) := by rw [hdiv]
            _ = (((α s).val + (β s).val) / m) • (m • (s.1 : G ⧸ Γ)) +
                  (((α s).val + (β s).val) % m) • (s.1 : G ⧸ Γ) := by rw [add_nsmul, mul_nsmul]
            _ = (((α s).val + (β s).val) % m) • (s.1 : G ⧸ Γ) := by
                rw [hm_quot, smul_zero, zero_add]
        neg_mem' := by
          rintro x ⟨α, hx⟩
          refine ⟨fun s ↦ ⟨(m - (α s).val) % m, Nat.mod_lt _ hm⟩, ?_⟩
          rw [QuotientAddGroup.mk_neg, neg_eq_iff_add_eq_zero, hx]
          simp only [Φ, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [← add_nsmul]
          have hmod_eq : ((m - (α s).val) % m + (α s).val) % m = 0 := by
            have hlt := (α s).isLt
            have hsub : m - (α s).val < m ∨ (α s).val = 0 := by omega
            rcases hsub with h1 | h0
            · rw [Nat.mod_eq_of_lt h1, Nat.sub_add_cancel hlt.le, Nat.mod_self]
            · simp [h0]
          have hdiv := Nat.div_add_mod ((m - (α s).val) % m + (α s).val) m
          rw [hmod_eq, add_zero] at hdiv
          rw [add_comm ((α s).val), ← hdiv, mul_nsmul, hm_quot, smul_zero] }
    have hSub : S ≤ A := by
      intro s hs
      have hs₀ : s ∈ S₀ := hSfin.mem_toFinset.mpr hs
      refine ⟨fun t ↦ if t.1 = s then ⟨1 % m, Nat.mod_lt _ hm⟩ else ⟨0, hm⟩, ?_⟩
      dsimp [Φ]; rw [Finset.sum_eq_single ⟨s, hs₀⟩]
      · simp only [↓reduceIte]
        have hdiv := Nat.div_add_mod 1 m
        calc
          (s : G ⧸ Γ) = 1 • (s : G ⧸ Γ) := (one_nsmul _).symm
          _ = (m * (1 / m) + 1 % m) • (s : G ⧸ Γ) := by rw [hdiv]
          _ = (1 / m) • (m • (s : G ⧸ Γ)) + (1 % m) • (s : G ⧸ Γ) := by rw [add_nsmul, mul_nsmul]
          _ = (1 % m) • (s : G ⧸ Γ) := by rw [hm_quot, smul_zero, zero_add]
      · intro t _ ht; simp [show t.1 ≠ s from fun h ↦ ht (Subtype.ext h)]
      · intro hnot; exact absurd (Finset.mem_attach S₀ ⟨s, hs₀⟩) hnot
    have hTop : (⊤ : AddSubgroup G) ≤ A := by rw [← hSgen, AddSubgroup.closure_le]; exact hSub
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x => obtain ⟨α, hα⟩ := hTop (AddSubgroup.mem_top x); exact ⟨α, hα.symm⟩
  have : Finite (G ⧸ Γ) := Finite.of_surjective Φ hΦ_surj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma char_to_periodic {G : Type*} [AddCommGroup G] [AddGroup.FG G] (f : G →₀ ℤ)
    (hχ : ∃ χ : AddChar G Circle, IsOfFinOrder χ ∧
      fourierCoeffChar (f.mapRange Int.cast Int.cast_zero) χ = 0) :
    ∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp f ap = 0 := by
  classical
  rcases hχ with ⟨χ, hfin, hcoeff⟩
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let Γ : AddSubgroup G := (m • AddMonoidHom.id G).range
  have hΓ : Γ.FiniteIndex := finiteIndex_range_nsmul hm_pos
  let bQ : G → ℚ := fun x ↦ ratRetractionComplex (χ x : ℂ)
  have hbQ_per : ∀ x : G, ∀ γ ∈ Γ, bQ (x + γ) = bQ x := by
    rintro x _ ⟨y, rfl⟩
    change bQ (x + m • y) = bQ x
    dsimp [bQ]
    have hmy : χ (m • y) = 1 := by
      rw [AddChar.map_nsmul_eq_pow, ← pow_apply, hm_pow, one_apply]
    rw [AddChar.map_add_eq_mul, hmy, mul_one]
  have hbQ_lat : AddCommGroup.IsLatticePeriodicFun G bQ :=
    AddCommGroup.isLatticePeriodicFun_iff.mpr ⟨Γ, hΓ, hbQ_per⟩
  let R : Finset ℚ := hbQ_lat.finite_range.toFinset
  let M : ℕ := ∏ q ∈ R, q.den
  have hM_pos : 0 < M := Finset.prod_pos fun q _ ↦ q.den_pos
  let apFun : G → ℤ := fun x ↦ (bQ x).num * ((M / (bQ x).den : ℕ) : ℤ)
  have hap_rat : ∀ x : G, (apFun x : ℚ) = (M : ℚ) * bQ x := by
    intro x
    have hxR : bQ x ∈ R := hbQ_lat.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
    have hdvd : (bQ x).den ∣ M := Finset.dvd_prod_of_mem (fun q : ℚ ↦ q.den) hxR
    have hden_ne : ((bQ x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bQ x).den_pos.ne'
    have hap_int : apFun x * ((bQ x).den : ℤ) = (bQ x).num * (M : ℤ) := by
      dsimp [apFun]; rw [mul_assoc]; congr 1
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hap_q : (apFun x : ℚ) * ((bQ x).den : ℚ) = (bQ x).num * (M : ℚ) := by
      exact_mod_cast hap_int
    rw [eq_div_of_mul_eq hden_ne hap_q]
    conv_rhs => rw [← (bQ x).num_div_den]
    ring
  have hap_per : AddCommGroup.IsLatticePeriodicFun G apFun := by
    rw [AddCommGroup.isLatticePeriodicFun_iff]
    exact ⟨Γ, hΓ, fun x γ hγ ↦ by dsimp [apFun]; rw [hbQ_per x γ hγ]⟩
  let ap : BoundedFun G ℤ := periodicToBoundedFun apFun hap_per
  refine ⟨ap, periodicToBoundedFun_mem_periodicSubgroup apFun hap_per, ?_, ?_⟩
  · intro hap0
    have hq0 : (ap 0 : ℚ) = 0 := by simp [show ap 0 = 0 by rw [hap0]; rfl]
    have hb0 : bQ 0 = 1 := by
      dsimp [bQ]; rw [AddChar.map_zero_eq_one, Circle.coe_one]
      simpa using ratRetractionComplex_ratCast 1
    have hM0 : (M : ℚ) = 0 := by simpa [ap, hap_rat 0, hb0] using hq0
    exact hM_pos.ne' (Nat.cast_eq_zero.mp hM0)
  · ext x
    rw [lp.coeFn_zero, Pi.zero_apply]
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, convLp_apply, Int.cast_sum]
    have hsum : (∑ y ∈ f.support, ((f y * ap (x - y) : ℤ) : ℚ)) =
        (M : ℚ) * ratRetractionComplex
          (convLp (f.mapRange Int.cast Int.cast_zero) (charToLp χ) x) := by
      have hfC_supp : (f.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero).support = f.support := by
        ext y; simp
      rw [convLp_apply, hfC_supp, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hap_x : (ap (x - y) : ℚ) = (M : ℚ) * bQ (x - y) := by
        dsimp [ap]; rw [periodicToBoundedFun_apply, hap_rat]
      rw [Int.cast_mul, hap_x, Finsupp.mapRange_apply, charToLp_apply]
      have hsmul : ((f y : ℂ) * (χ (x - y) : ℂ)) = (f y : ℤ) • (χ (x - y) : ℂ) :=
        (zsmul_eq_mul (χ (x - y) : ℂ) (f y)).symm
      rw [hsmul, map_zsmul, zsmul_eq_mul]
      change (f y : ℚ) * ((M : ℚ) * bQ (x - y)) = (M : ℚ) * ((f y : ℚ) * bQ (x - y))
      ring
    rw [hsum, (convLp_charToLp_eq_zero_iff (f.mapRange Int.cast Int.cast_zero) χ).mpr hcoeff,
      lp.coeFn_zero, Pi.zero_apply, map_zero, mul_zero]

/-! ### 3. Rank-Nullity Helper and Direction `(i) → (ii)` by Dimension Induction -/

private lemma addMonoidHom_finite_eq_zero {H : Type*} [AddCommGroup H] [Finite H]
    (φ : H →+ ℚ) (h : H) : φ h = 0 := by
  have : Fintype H := Fintype.ofFinite H
  have hmul : ((Fintype.card H : ℕ) : ℚ) * φ h = 0 := by
    rw [← nsmul_eq_mul, ← map_nsmul, card_nsmul_eq_zero, map_zero]
  have hcard : ((Fintype.card H : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := H))
  exact (mul_eq_zero.mp hmul).resolve_left hcard

private noncomputable def prodAddMonoidHomRatEquiv {d : ℕ} {H : Type*} [AddCommGroup H] [Finite H] :
    (((Fin d → ℤ) × H) →+ ℚ) ≃ₗ[ℚ] (Fin d → ℚ) where
  toFun φ i := φ (Pi.single i 1, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    { toFun := fun p ↦ ∑ i : Fin d, (p.1 i : ℚ) * c i
      map_zero' := by simp
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }
  left_inv φ := by
    ext ⟨v, h⟩
    have hv : (v, h) = (∑ i : Fin d, (v i) • (Pi.single i (1 : ℤ), (0 : H))) + (0, h) := by
      ext j
      · simp [Prod.fst_sum, Pi.single_apply]
      · simp [Prod.snd_sum]
    calc
      ∑ i : Fin d, (v i : ℚ) * φ (Pi.single i 1, 0)
        = ∑ i : Fin d, v i • φ (Pi.single i 1, 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [zsmul_eq_mul]
      _ = φ (∑ i : Fin d, v i • (Pi.single i (1 : ℤ), (0 : H))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ (map_zsmul φ _ _).symm
      _ = φ ((∑ i : Fin d, v i • (Pi.single i (1 : ℤ), (0 : H))) + (0, h)) := by
            have h0 : φ (0, h) = 0 :=
              addMonoidHom_finite_eq_zero (φ.comp (AddMonoidHom.inr (Fin d → ℤ) H)) h
            rw [map_add, h0, add_zero]
      _ = φ (v, h) := by rw [← hv]
  right_inv c := by
    ext i
    simp [Pi.single_apply]

private lemma finrank_prod_addMonoidHom_rat {d : ℕ} {H : Type*} [AddCommGroup H] [Finite H] :
    Module.finrank ℚ (((Fin d → ℤ) × H) →+ ℚ) = d := by
  rw [(prodAddMonoidHomRatEquiv (d := d) (H := H)).finrank_eq, Module.finrank_fin_fun]

private lemma quotient_rank_eq {d : ℕ} {H : Type*} [AddCommGroup H] [Finite H]
    (w₀ : Fin (d + 1) → ℤ) (hw₀ : w₀ ≠ 0) :
    ∃ (H' : Type) (_ : AddCommGroup H') (_ : Finite H'),
      Nonempty ((((Fin (d + 1) → ℤ) × H) ⧸
        AddSubgroup.zmultiples (w₀, (0 : H))) ≃+ ((Fin d → ℤ) × H')) := by
  let G₁ := (Fin (d + 1) → ℤ) × H
  let K : AddSubgroup G₁ := AddSubgroup.zmultiples (w₀, (0 : H))
  let G' := G₁ ⧸ K
  have : AddGroup.FG H := AddGroup.fg_iff.mpr ⟨Set.univ, AddSubgroup.closure_univ, Set.finite_univ⟩
  obtain ⟨d', ι', hfin', p', hp', epow', ⟨e₀⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (G := G')
  let : Fintype ι' := hfin'
  have (i : ι') : NeZero (p' i ^ epow' i) := ⟨pow_ne_zero _ (hp' i).ne_zero⟩
  let H' := ∀ i : ι', ZMod (p' i ^ epow' i)
  let e' : G' ≃+ (Fin d' → ℤ) × H' :=
    e₀.trans (finsuppAddEquivFunInt.prodCongr (DirectSum.addEquivProd _))
  have hd_eq : d' = d := by
    let pull : (G' →+ ℚ) →ₗ[ℚ] (G₁ →+ ℚ) :=
      { toFun := fun ψ ↦ ψ.comp (QuotientAddGroup.mk' K)
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
    let ev : (G₁ →+ ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun φ ↦ φ (w₀, 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hpull_inj : Function.Injective pull := by
      intro ψ₁ ψ₂ h
      refine DFunLike.ext _ _ fun q ↦ ?_
      induction q using QuotientAddGroup.induction_on with
      | H x => exact DFunLike.congr_fun h x
    have hrange_pull : LinearMap.range pull = LinearMap.ker ev := by
      ext φ
      simp only [LinearMap.mem_range, LinearMap.mem_ker, pull, ev, LinearMap.coe_mk,
        AddHom.coe_mk]
      constructor
      · rintro ⟨ψ, rfl⟩
        have hmk : (QuotientAddGroup.mk (w₀, (0 : H)) : G') = 0 := by
          rw [QuotientAddGroup.eq_zero_iff]
          exact AddSubgroup.mem_zmultiples _
        change ψ (QuotientAddGroup.mk (w₀, (0 : H)) : G') = 0
        rw [hmk, map_zero]
      · intro hφ
        have hker : K ≤ φ.ker := by
          rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
          exact hφ
        exact ⟨QuotientAddGroup.lift K φ hker, by ext; rfl⟩
    have hev_surj : LinearMap.range ev = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (d + 1), w₀ i₀ ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hw₀ (funext hno)
      let φ₀ : G₁ →+ ℚ :=
        { toFun := fun p ↦ (q / (w₀ i₀ : ℚ)) * (p.1 i₀ : ℚ)
          map_zero' := by simp
          map_add' := fun ⟨v₁, _⟩ ⟨v₂, _⟩ ↦ by
            change (q / (w₀ i₀ : ℚ)) * ((v₁ i₀ + v₂ i₀ : ℤ) : ℚ) =
              (q / (w₀ i₀ : ℚ)) * (v₁ i₀ : ℚ) + (q / (w₀ i₀ : ℚ)) * (v₂ i₀ : ℚ)
            push_cast; ring }
      refine ⟨φ₀, ?_⟩
      change (q / (w₀ i₀ : ℚ)) * (w₀ i₀ : ℚ) = q
      exact div_mul_cancel₀ q (Int.cast_ne_zero.mpr hi₀)
    let eQ : (G' →+ ℚ) ≃ₗ[ℚ] (((Fin d' → ℤ) × H') →+ ℚ) :=
      { toFun := fun ψ ↦ ψ.comp e'.symm.toAddMonoidHom
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl
        invFun := fun ψ ↦ ψ.comp e'.toAddMonoidHom
        left_inv := fun ψ ↦ by ext q; simp
        right_inv := fun ψ ↦ by ext x; simp }
    have : Module.Finite ℚ (G₁ →+ ℚ) :=
      (prodAddMonoidHomRatEquiv (d := d + 1) (H := H)).symm.finiteDimensional
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    rw [hev_surj, finrank_top, finrank_prod_addMonoidHom_rat, Module.finrank_self,
      ← hrange_pull, LinearMap.finrank_range_of_inj hpull_inj, eQ.finrank_eq,
      finrank_prod_addMonoidHom_rat] at hrk
    omega
  subst hd_eq
  exact ⟨H', inferInstance, inferInstance, ⟨e'⟩⟩

private lemma convLp_mapDomain_hom {G G' R : Type*} [AddCommGroup G] [AddCommGroup G']
    [NormedCommRing R] (φ : G →+ G') (f : G →₀ R) (a : BoundedFun G' R) (x : G) :
    convLp (f.mapDomain φ) a (φ x) = ∑ y ∈ f.support, f y * a (φ (x - y)) := by
  rw [convLp_apply]
  have h := Finsupp.sum_mapDomain_index_addMonoidHom (f := φ) (s := f) fun z ↦
    ⟨⟨fun c ↦ c * a (φ x - z), zero_mul _⟩, fun c₁ c₂ ↦ add_mul c₁ c₂ _⟩
  refine h.trans (Finset.sum_congr rfl fun y _ ↦ ?_)
  change f y * a (φ x - φ y) = f y * a (φ (x - y))
  rw [map_sub]

private lemma iter_diffOpLp_convLp {G R : Type*} [AddCommGroup G] [NormedCommRing R]
    (L : List G) (f : G →₀ R) (a : BoundedFun G R) :
    L.foldr (fun w b ↦ diffOpLp w b) (convLp f a) =
      convLp f (L.foldr (fun w b ↦ diffOpLp w b) a) := by
  induction L with
  | nil => rfl
  | cons w ws ih => simp only [List.foldr_cons, ih, diffOpLp_convLp]

private lemma foldr_diffOpLp_zero {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (L : List G) : L.foldr (fun w u ↦ diffOpLp w u) (0 : BoundedFun G R) = 0 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma foldr_diffOpLp_sub {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (L : List G) (a b : BoundedFun G R) :
    L.foldr (fun w u ↦ diffOpLp w u) (a - b) =
      L.foldr (fun w u ↦ diffOpLp w u) a - L.foldr (fun w u ↦ diffOpLp w u) b := by
  induction L with
  | nil => rfl
  | cons w ws ih => simp only [List.foldr_cons, ih, map_sub]

private lemma foldr_diffOpLp_sum {G R ι : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (L : List G) (s : Finset ι) (F : ι → BoundedFun G R) :
    L.foldr (fun w u ↦ diffOpLp w u) (∑ i ∈ s, F i) =
      ∑ i ∈ s, L.foldr (fun w u ↦ diffOpLp w u) (F i) := by
  induction L with
  | nil => rfl
  | cons w ws ih => simp only [List.foldr_cons, ih, map_sum]

private lemma foldr_diffOpLp_intToReal {G : Type*} [AddCommGroup G]
    (L : List G) (a : BoundedFun G ℤ) :
    L.foldr (fun w u ↦ diffOpLp w u) (intToRealBoundedFun G a) =
      intToRealBoundedFun G (L.foldr (fun w u ↦ diffOpLp w u) a) := by
  induction L with
  | nil => rfl
  | cons w ws ih => simp only [List.foldr_cons, ih, intToRealBoundedFun_diffOpLp]

private lemma foldr_diffOpLp_comm {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (L : List G) (v : G) (a : BoundedFun G R) :
    L.foldr (fun w u ↦ diffOpLp w u) (diffOpLp v a) =
      diffOpLp v (L.foldr (fun w u ↦ diffOpLp w u) a) := by
  induction L with
  | nil => rfl
  | cons w ws ih => simp only [List.foldr_cons, ih, diffOpLp_comm]

private lemma foldr_diffOpLp_eq_zero_of_mem {G R : Type*} [AddCommGroup G] [NormedAddCommGroup R]
    (L : List G) {v : G} (hv : v ∈ L) {a : BoundedFun G R} (ha : diffOpLp v a = 0) :
    L.foldr (fun w u ↦ diffOpLp w u) a = 0 := by
  induction L with
  | nil => simp at hv
  | cons w ws ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hv with rfl | hmem
    · rw [← foldr_diffOpLp_comm, ha, foldr_diffOpLp_zero]
    · rw [ih hmem, map_zero]

private lemma minimal_diffOpLp_annihilator {d : ℕ} {H : Type*} [AddCommGroup H]
    (f : ((Fin (d + 1) → ℤ) × H) →₀ ℤ)
    (a : BoundedFun ((Fin (d + 1) → ℤ) × H) ℤ) (hane : a ≠ 0) (ha : convLp f a = 0)
    (L : List (Fin (d + 1) → ℤ)) (hL_ne : L ≠ []) (hL_nz : ∀ w ∈ L, w ≠ 0)
    (hL_zero : L.foldr (fun w b ↦ diffOpLp (w, (0 : H)) b) a = 0) :
    ∃ (a' : BoundedFun ((Fin (d + 1) → ℤ) × H) ℤ) (w₀ : Fin (d + 1) → ℤ),
      a' ≠ 0 ∧ convLp f a' = 0 ∧ w₀ ≠ 0 ∧ diffOpLp (w₀, (0 : H)) a' = 0 := by
  induction L with
  | nil => exact absurd rfl hL_ne
  | cons w ws ih =>
    let b := ws.foldr (fun u c ↦ diffOpLp (u, (0 : H)) c) a
    have hb_conv : convLp f b = 0 := by
      have hb_eq : b = (ws.map (·, (0 : H))).foldr (fun u c ↦ diffOpLp u c) a := by
        dsimp [b]; rw [List.foldr_map]
      rw [hb_eq, ← iter_diffOpLp_convLp, ha, foldr_diffOpLp_zero]
    by_cases hb : b = 0
    · have hws_ne : ws ≠ [] := fun h0 ↦ hane (by simpa [b, h0] using hb)
      exact ih hws_ne (fun u hu ↦ hL_nz u (by simp [hu])) hb
    · exact ⟨b, w, hb, hb_conv, hL_nz w (by simp), hL_zero⟩

private lemma exists_periodic_of_convLp_eq_zero_model :
    ∀ (d : ℕ) {H : Type} [AddCommGroup H] [Finite H]
      (f : ((Fin d → ℤ) × H) →₀ ℤ),
      (∃ a : BoundedFun ((Fin d → ℤ) × H) ℤ, a ≠ 0 ∧ convLp f a = 0) →
        ∃ ap : BoundedFun ((Fin d → ℤ) × H) ℤ,
          ap ∈ periodicSubgroup ((Fin d → ℤ) × H) ℤ ∧ ap ≠ 0 ∧ convLp f ap = 0
  | 0, H, _, _, f, ⟨a, hane, ha⟩ => by
    have : Finite ((Fin 0 → ℤ) × H) := inferInstance
    refine ⟨a, ?_, hane, ha⟩
    rw [mem_periodicSubgroup_iff]
    exact AddCommGroup.isLatticePeriodicFun_of_finite _
  | d + 1, H, _, _, f, ⟨a, hane, ha⟩ => by
    classical
    let G₁ := (Fin (d + 1) → ℤ) × H
    by_cases hkill : ∃ (L : List (Fin (d + 1) → ℤ)),
        L ≠ [] ∧ (∀ w ∈ L, w ≠ 0) ∧ L.foldr (fun w b ↦ diffOpLp (w, (0 : H)) b) a = 0
    · obtain ⟨L, hL_ne, hL_nz, hL_zero⟩ := hkill
      obtain ⟨a', w₀, ha'_ne, ha'_conv, hw₀_ne, ha'_diff⟩ :=
        minimal_diffOpLp_annihilator f a hane ha L hL_ne hL_nz hL_zero
      let K : AddSubgroup G₁ := AddSubgroup.zmultiples (w₀, (0 : H))
      let G' := G₁ ⧸ K
      let π : G₁ →+ G' := QuotientAddGroup.mk' K
      have hper_a' : IsRelPeriodic K (a' : G₁ → ℤ) := by
        rw [isRelPeriodic_iff]
        intro x γ hγ
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hγ
        exact isDirPeriodic_iff.mp ((diffOpLp_eq_zero_iff.mp ha'_diff).zsmul k) x
      let s : G' → G₁ := Function.surjInv QuotientAddGroup.mk_surjective
      have hs : ∀ q : G', (s q : G') = q := Function.surjInv_eq QuotientAddGroup.mk_surjective
      let aBar : BoundedFun G' ℤ :=
        mkBoundedFun (fun q ↦ a' (s q)) ‖a'‖ (fun q ↦ norm_boundedFun_apply_le a' (s q))
      have haBar_eq : ∀ x : G₁, aBar (π x) = a' x := by
        intro x
        dsimp [aBar]; rw [mkBoundedFun_apply]
        have hmem : s (π x) - x ∈ K := by
          rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
          change (s (π x) : G') - π x = 0
          rw [hs, sub_self]
        have hper := (isRelPeriodic_iff.mp hper_a') x (s (π x) - x) hmem
        simpa [add_sub_cancel] using hper
      have haBar_ne : aBar ≠ 0 := by
        intro h0
        apply ha'_ne; ext x
        have h1 := congrArg (fun u : BoundedFun G' ℤ ↦ u (π x)) h0
        simpa [haBar_eq x] using h1
      let fBar : G' →₀ ℤ := f.mapDomain π
      have haBar_conv : convLp fBar aBar = 0 := by
        ext q
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        change convLp (f.mapDomain π) aBar (π x) = 0
        rw [convLp_mapDomain_hom π f aBar x]
        have h1 : (∑ y ∈ f.support, f y * aBar (π (x - y))) =
            ∑ y ∈ f.support, f y * a' (x - y) :=
          Finset.sum_congr rfl fun y _ ↦ by rw [haBar_eq]
        rw [h1, ← convLp_apply, ha'_conv]; rfl
      obtain ⟨H', _, _, ⟨e'⟩⟩ := quotient_rank_eq (H := H) w₀ hw₀_ne
      let f₀ := fBar.equivMapDomain e'.toEquiv
      let a₀ := compAddEquivLp e'.symm.toEquiv aBar
      have ha₀_ne : a₀ ≠ 0 := (compAddEquivLp_ne_zero_iff e' aBar).mpr haBar_ne
      have ha₀_conv : convLp f₀ a₀ = 0 := by
        ext z; rw [convLp_equivMapDomain_gen e' fBar aBar z, haBar_conv]; rfl
      obtain ⟨ap₀, hap₀_per, hap₀_ne, hap₀_conv⟩ :=
        exists_periodic_of_convLp_eq_zero_model d f₀ ⟨a₀, ha₀_ne, ha₀_conv⟩
      let apBar := compAddEquivLp e'.toEquiv ap₀
      have hapBar_per : apBar ∈ periodicSubgroup G' ℤ := by
        have h0 := (compAddEquivLp_mem_periodicSubgroup_iff e'.symm ap₀).mpr hap₀_per
        simpa [apBar, AddEquiv.symm_symm] using h0
      have hapBar_ne : apBar ≠ 0 := by
        have h0 := (compAddEquivLp_ne_zero_iff e'.symm ap₀).mpr hap₀_ne
        simpa [apBar, AddEquiv.symm_symm] using h0
      have hapBar_conv : convLp fBar apBar = 0 := by
        ext q
        have h0 := congrArg (fun u : BoundedFun ((Fin d → ℤ) × H') ℤ ↦ u (e' q)) hap₀_conv
        have h1 : convLp fBar apBar q = convLp f₀ ap₀ (e' q) := by
          have hcomp : compAddEquivLp e'.symm.toEquiv apBar = ap₀ := by ext z; simp [apBar]
          have h2 := convLp_equivMapDomain_gen e' fBar apBar (e' q)
          rw [hcomp] at h2
          simpa [f₀] using h2.symm
        rw [h1, h0]; rfl
      rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff] at hapBar_per
      obtain ⟨Γ', hΓ', hper'⟩ := hapBar_per
      have : Γ'.FiniteIndex := hΓ'
      let Γ := Γ'.comap π
      have hΓ_fin : Finite (G₁ ⧸ Γ) := by
        let j : (G₁ ⧸ Γ) → (G' ⧸ Γ') := QuotientAddGroup.map Γ Γ' π le_rfl
        have hj : Function.Injective j := by
          intro q₁ q₂ hq
          induction q₁ using QuotientAddGroup.induction_on with
          | H x₁ =>
            induction q₂ using QuotientAddGroup.induction_on with
            | H x₂ =>
              dsimp [j] at hq
              rw [QuotientAddGroup.eq] at hq ⊢
              simpa [Γ, map_add, map_neg] using hq
        exact Finite.of_injective j hj
      have hΓ : Γ.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
      let ap : BoundedFun G₁ ℤ :=
        mkBoundedFun (fun x ↦ apBar (π x)) ‖apBar‖ (fun x ↦ norm_boundedFun_apply_le apBar (π x))
      refine ⟨ap, ?_, ?_, ?_⟩
      · rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff]
        exact ⟨Γ, hΓ, fun x γ hγ ↦ by simpa [ap, map_add] using hper' (π x) (π γ) hγ⟩
      · intro h0
        apply hapBar_ne; ext q
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        have h1 := congrArg (fun u : BoundedFun G₁ ℤ ↦ u x) h0
        rw [mkBoundedFun_apply] at h1
        exact h1
      · ext x
        have hconv := congrArg (fun u : BoundedFun G' ℤ ↦ u (π x)) hapBar_conv
        change convLp (f.mapDomain π) apBar (π x) = 0 at hconv
        rw [convLp_mapDomain_hom π f apBar x] at hconv
        simpa [ap, convLp_apply] using hconv
    · have hnonzero : ∀ (L : List (Fin (d + 1) → ℤ)),
          (∀ w ∈ L, w ≠ 0) → L.foldr (fun w b ↦ diffOpLp (w, (0 : H)) b) a ≠ 0 := by
        intro L hL_nz
        by_cases hL : L = []
        · subst hL; exact hane
        · intro h0; exact hkill ⟨L, hL, hL_nz, h0⟩
      have hstruct : ∀ v₀ : Fin (d + 1) → ℤ,
          ∃ (L : List (Fin (d + 1) → ℤ)) (φ : (Fin (d + 1) → ℤ) → BoundedFun G₁ ℝ),
            (∀ u ∈ L, u ≠ 0) ∧
            intToRealBoundedFun G₁ (convLp (sliceFinsupp f v₀) a) =
              - ∑ w ∈ structureDirections f v₀, φ w ∧
            ∀ w ∈ structureDirections f v₀,
              ∃ u ∈ L, diffOpLp (u, (0 : H)) (φ w) = 0 := by
        intro v₀
        obtain ⟨φ, hφ_per, hdecomp⟩ :=
          structure_theorem f (zero_mem (periodicSubgroup G₁ ℤ)) a ha v₀
        have hq_exists : ∀ w : Fin (d + 1) → ℤ,
            ∃ q : ℕ, 0 < q ∧ (w ∈ structureDirections f v₀ →
              IsDirPeriodic ((q • w, (0 : H)) : G₁) (φ w : G₁ → ℝ)) := by
          intro w
          by_cases hw : w ∈ structureDirections f v₀
          · obtain ⟨q, hq_pos, hq⟩ := eventuallyDivisible_iff.mp (hφ_per w hw)
            exact ⟨q, hq_pos, fun _ ↦ hq q hq_pos dvd_rfl⟩
          · exact ⟨1, Nat.one_pos, fun h ↦ absurd h hw⟩
        choose q hq_pos hq_per using hq_exists
        let L : List (Fin (d + 1) → ℤ) := (structureDirections f v₀).toList.map fun w ↦ q w • w
        refine ⟨L, φ, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
          have hw_ne := ne_zero_of_mem_structureDirections (Finset.mem_toList.mp hw)
          have hq_ne : (q w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hq_pos w).ne'
          intro h0
          rw [← Nat.cast_smul_eq_nsmul ℤ] at h0
          exact hw_ne ((smul_eq_zero.mp h0).resolve_left hq_ne)
        · simpa [map_zero, zero_sub] using hdecomp
        · intro w hw
          exact ⟨q w • w, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩,
            diffOpLp_eq_zero_iff.mpr (hq_per w hw)⟩
      choose Lv₀ φv₀ hLv₀_nz hdecompv₀ hkillv₀ using hstruct
      let L : List (Fin (d + 1) → ℤ) := (sliceSupport f).toList.flatMap Lv₀
      have hL_nz : ∀ u ∈ L, u ≠ 0 := fun u hu ↦ by
        rcases List.mem_flatMap.mp hu with ⟨v₀, _, huv⟩; exact hLv₀_nz v₀ u huv
      let L₁ : List G₁ := L.map (·, (0 : H))
      let aTilde : BoundedFun G₁ ℤ := L₁.foldr (fun w b ↦ diffOpLp w b) a
      have haTilde_ne : aTilde ≠ 0 := by
        have haTilde_eq : aTilde = L.foldr (fun w b ↦ diffOpLp (w, (0 : H)) b) a := by
          dsimp [aTilde, L₁]; rw [List.foldr_map]
        exact haTilde_eq ▸ hnonzero L hL_nz
      have haTilde_slice : ∀ v₀ : Fin (d + 1) → ℤ, convLp (sliceFinsupp f v₀) aTilde = 0 := by
        intro v₀
        by_cases hv₀ : v₀ ∈ sliceSupport f
        · apply intToRealBoundedFun_injective G₁
          rw [map_zero, intToRealBoundedFun_convLp, ← foldr_diffOpLp_intToReal,
            ← iter_diffOpLp_convLp, ← intToRealBoundedFun_convLp, hdecompv₀ v₀]
          have hneg : L₁.foldr (fun w u ↦ diffOpLp w u)
              (- ∑ w ∈ structureDirections f v₀, φv₀ v₀ w) =
              - L₁.foldr (fun w u ↦ diffOpLp w u)
                (∑ w ∈ structureDirections f v₀, φv₀ v₀ w) := by
            have h0 := foldr_diffOpLp_sub L₁ 0 (∑ w ∈ structureDirections f v₀, φv₀ v₀ w)
            simpa [foldr_diffOpLp_zero] using h0
          rw [hneg, foldr_diffOpLp_sum]
          have hsum0 : ∑ w ∈ structureDirections f v₀,
              L₁.foldr (fun u b ↦ diffOpLp u b) (φv₀ v₀ w) = 0 := by
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            obtain ⟨u, huLv₀, hu_kill⟩ := hkillv₀ v₀ w hw
            have huL : u ∈ L := List.mem_flatMap.mpr ⟨v₀, Finset.mem_toList.mpr hv₀, huLv₀⟩
            exact foldr_diffOpLp_eq_zero_of_mem L₁ (List.mem_map.mpr ⟨u, huL, rfl⟩) hu_kill
          rw [hsum0, neg_zero]
        · have hf0 : sliceFinsupp f v₀ = 0 := by
            by_contra hne; exact hv₀ ((mem_sliceSupport_iff f v₀).mpr hne)
          rw [hf0, convLp_zero_left]
      obtain ⟨⟨wStar, hStar⟩, haTilde_pt⟩ : ∃ x : G₁, aTilde x ≠ 0 := by
        by_contra hno; push Not at hno; exact haTilde_ne (by ext x; exact hno x)
      let ap : BoundedFun G₁ ℤ :=
        mkBoundedFun (fun p ↦ aTilde (wStar, p.2)) ‖aTilde‖
          (fun p ↦ norm_boundedFun_apply_le aTilde (wStar, p.2))
      refine ⟨ap, ?_, ?_, ?_⟩
      · rw [mem_periodicSubgroup_iff, AddCommGroup.isLatticePeriodicFun_iff]
        let Γ : AddSubgroup G₁ := (⊤ : AddSubgroup (Fin (d + 1) → ℤ)).prod (⊥ : AddSubgroup H)
        have hΓ_fin : Finite (G₁ ⧸ Γ) := by
          let ψ : H →+ (G₁ ⧸ Γ) :=
            (QuotientAddGroup.mk' Γ).comp (AddMonoidHom.inr (Fin (d + 1) → ℤ) H)
          have hψ_surj : Function.Surjective ψ := by
            intro q
            obtain ⟨⟨v, h⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
            refine ⟨h, ?_⟩
            change (QuotientAddGroup.mk ((0 : Fin (d + 1) → ℤ), h) : G₁ ⧸ Γ) =
              QuotientAddGroup.mk (v, h)
            rw [QuotientAddGroup.eq]
            refine ⟨AddSubgroup.mem_top _, ?_⟩
            change -h + h = 0; exact neg_add_cancel h
          exact Finite.of_surjective ψ hψ_surj
        have hΓ : Γ.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
        refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
        have hγ2 : γ.2 = 0 := AddSubgroup.mem_bot.mp hγ.2
        simp [ap, hγ2]
      · intro h0
        have h1 := congrArg (fun u : BoundedFun G₁ ℤ ↦ u (wStar, hStar)) h0
        rw [mkBoundedFun_apply] at h1; exact haTilde_pt h1
      · ext ⟨v, h⟩
        rw [lp.coeFn_zero, Pi.zero_apply]
        have hf_sum : convLp f ap (v, h) =
            ∑ v₀ ∈ sliceSupport f, convLp (sliceFinsupp f v₀) ap (v, h) := by
          conv_lhs => rw [← sum_sliceFinsupp f]
          have hsum_conv : ∀ s : Finset (Fin (d + 1) → ℤ),
              convLp (∑ v₀ ∈ s, sliceFinsupp f v₀) ap =
                ∑ v₀ ∈ s, convLp (sliceFinsupp f v₀) ap := fun s ↦
            map_sum (⟨⟨(convLp · ap), convLp_zero_left ap⟩, (convLp_add_left · · ap)⟩ :
              (G₁ →₀ ℤ) →+ BoundedFun G₁ ℤ) (sliceFinsupp f) s
          rw [hsum_conv]
          have hpt : ∀ (s : Finset (Fin (d + 1) → ℤ)) (F : (Fin (d + 1) → ℤ) → BoundedFun G₁ ℤ)
              (x : G₁), (∑ i ∈ s, F i : BoundedFun G₁ ℤ) x = ∑ i ∈ s, F i x :=
            fun s F x ↦ map_sum (⟨⟨(· x), rfl⟩, fun _ _ ↦ rfl⟩ : BoundedFun G₁ ℤ →+ ℤ) F s
          exact hpt _ _ (v, h)
        rw [hf_sum]
        refine Finset.sum_eq_zero fun v₀ _ ↦ ?_
        have h0 := congrArg (fun u : BoundedFun G₁ ℤ ↦ u (wStar + v₀, h)) (haTilde_slice v₀)
        rw [lp.coeFn_zero, Pi.zero_apply, convLp_apply] at h0
        rw [convLp_apply, ← h0]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp1 : p.1 = v₀ := by
          by_contra hne
          have hmem := Finsupp.mem_support_iff.mp hp
          rw [sliceFinsupp_apply] at hmem; simp [hne] at hmem
        have hap_eq : ap ((v, h) - p) = aTilde ((wStar + v₀, h) - p) := by
          dsimp [ap]; rw [mkBoundedFun_apply]
          change aTilde (wStar, h - p.2) = aTilde (wStar + v₀ - p.1, h - p.2)
          rw [hp1, add_sub_cancel_right]
        rw [hap_eq]

private lemma unbounded_to_periodic {G : Type*} [AddCommGroup G] [AddGroup.FG G] (f : G →₀ ℤ)
    (ha : ∃ a : BoundedFun G ℤ, a ≠ 0 ∧ convLp f a = 0) :
    ∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp f ap = 0 := by
  classical
  rcases ha with ⟨a, hane, hconv⟩
  obtain ⟨d, ι, hfin, p, hp, epow, ⟨e₀⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := G)
  let : Fintype ι := hfin
  have (i : ι) : NeZero (p i ^ epow i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let H := ∀ i : ι, ZMod (p i ^ epow i)
  let e : G ≃+ (Fin d → ℤ) × H :=
    e₀.trans (finsuppAddEquivFunInt.prodCongr (DirectSum.addEquivProd _))
  let f₀ := f.equivMapDomain e.toEquiv
  let a₀ := compAddEquivLp e.symm.toEquiv a
  have ha₀_ne : a₀ ≠ 0 := (compAddEquivLp_ne_zero_iff e a).mpr hane
  have ha₀_conv : convLp f₀ a₀ = 0 := by
    ext y; rw [convLp_equivMapDomain_gen e f a y, hconv]; rfl
  obtain ⟨ap₀, hap₀_per, hap₀_ne, hap₀_conv⟩ :=
    exists_periodic_of_convLp_eq_zero_model d f₀ ⟨a₀, ha₀_ne, ha₀_conv⟩
  let ap := compAddEquivLp e.toEquiv ap₀
  refine ⟨ap, ?_, ?_, ?_⟩
  · have h0 := (compAddEquivLp_mem_periodicSubgroup_iff e.symm ap₀).mpr hap₀_per
    simpa [ap, AddEquiv.symm_symm] using h0
  · have h0 := (compAddEquivLp_ne_zero_iff e.symm ap₀).mpr hap₀_ne
    simpa [ap, AddEquiv.symm_symm] using h0
  · ext x
    have h0 := congrArg (fun u : BoundedFun ((Fin d → ℤ) × H) ℤ ↦ u (e x)) hap₀_conv
    have h1 : convLp f ap x = convLp f₀ ap₀ (e x) := by
      have hcomp : compAddEquivLp e.symm.toEquiv ap = ap₀ := by ext z; simp [ap]
      have h2 := convLp_equivMapDomain_gen e f ap (e x)
      rw [hcomp] at h2
      simpa [f₀] using h2.symm
    rw [h1, h0]; rfl

/-! ### 4. Theorem 1.3 -/

/-- **Theorem 1.3** (`\label{main-1}`, `ptc_variants.tex:252-258, 524-547`): for a finitely
generated abelian group $G$ and $f : G \to_0 \mathbb{Z}$, existence of a nontrivial bounded
integer solution $a \in \ell^\infty(G, \mathbb{Z}) \setminus \{0\}$ to $f * a = 0$ is equivalent
to existence of a nontrivial lattice-periodic solution
$a_{\mathrm{p}} \in \ell^\infty(G, \mathbb{Z})_{\mathrm{p}} \setminus \{0\}$, and also
equivalent to $\widehat{f}(\chi) = 0$ for some finite-order unitary character
$\chi : G \to S^1$. -/
theorem main_1 {G : Type*} [AddCommGroup G] [AddGroup.FG G] (f : G →₀ ℤ) :
    ((∃ a : BoundedFun G ℤ, a ≠ 0 ∧ convLp f a = 0) ↔
      (∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp f ap = 0)) ∧
    ((∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp f ap = 0) ↔
      (∃ χ : AddChar G Circle, IsOfFinOrder χ ∧
        fourierCoeffChar (f.mapRange Int.cast Int.cast_zero) χ = 0)) := by
  refine ⟨⟨unbounded_to_periodic f, fun ⟨ap, _, hne, hc⟩ ↦ ⟨ap, hne, hc⟩⟩,
    ⟨periodic_to_char f, char_to_periodic f⟩⟩

/-- Equivalence between bounded and lattice-periodic nontrivial solutions to $f * a = 0$ in
$\mathbb{Z}$. -/
theorem main_1_iff_periodic {G : Type*} [AddCommGroup G] [AddGroup.FG G] (f : G →₀ ℤ) :
    (∃ a : BoundedFun G ℤ, a ≠ 0 ∧ convLp f a = 0) ↔
      ∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp f ap = 0 :=
  (main_1 f).1

/-- Equivalence between lattice-periodic nontrivial solutions to $f * a_{\mathrm{p}} = 0$ in
$\mathbb{Z}$ and vanishing of $\widehat{f}(\chi)$ at a finite-order unitary character. -/
theorem main_1_periodic_iff_char {G : Type*} [AddCommGroup G] [AddGroup.FG G] (f : G →₀ ℤ) :
    (∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp f ap = 0) ↔
      ∃ χ : AddChar G Circle, IsOfFinOrder χ ∧
        fourierCoeffChar (f.mapRange Int.cast Int.cast_zero) χ = 0 :=
  (main_1 f).2

/-- Equivalence between nontrivial bounded integer solutions to $f * a = 0$ and vanishing of
$\widehat{f}(\chi)$ at a finite-order unitary character. -/
theorem main_1_iff_char {G : Type*} [AddCommGroup G] [AddGroup.FG G] (f : G →₀ ℤ) :
    (∃ a : BoundedFun G ℤ, a ≠ 0 ∧ convLp f a = 0) ↔
      ∃ χ : AddChar G Circle, IsOfFinOrder χ ∧
        fourierCoeffChar (f.mapRange Int.cast Int.cast_zero) χ = 0 :=
  (main_1 f).1.trans (main_1 f).2

/-- Compactly supported subgroup formulation of Theorem 1.3. -/
theorem main_1_compact {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (f : compactlySupportedSubgroup G ℤ) :
    ((∃ a : BoundedFun G ℤ, a ≠ 0 ∧ convLp (boundedFunToFinsupp f) a = 0) ↔
      (∃ ap : BoundedFun G ℤ,
        ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp (boundedFunToFinsupp f) ap = 0)) ∧
    ((∃ ap : BoundedFun G ℤ,
        ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp (boundedFunToFinsupp f) ap = 0) ↔
      (∃ χ : AddChar G Circle, IsOfFinOrder χ ∧
        fourierCoeffChar ((boundedFunToFinsupp f).mapRange Int.cast Int.cast_zero) χ = 0)) :=
  main_1 (boundedFunToFinsupp f)

/-- Membership-based compactly supported formulation of Theorem 1.3. -/
theorem main_1_of_mem_compactlySupportedSubgroup {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {f : BoundedFun G ℤ} (hf : f ∈ compactlySupportedSubgroup G ℤ) :
    ((∃ a : BoundedFun G ℤ, a ≠ 0 ∧ convLp (boundedFunToFinsupp ⟨f, hf⟩) a = 0) ↔
      (∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧
        convLp (boundedFunToFinsupp ⟨f, hf⟩) ap = 0)) ∧
    ((∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧
        convLp (boundedFunToFinsupp ⟨f, hf⟩) ap = 0) ↔
      (∃ χ : AddChar G Circle, IsOfFinOrder χ ∧
        fourierCoeffChar
          ((boundedFunToFinsupp ⟨f, hf⟩).mapRange Int.cast Int.cast_zero) χ = 0)) :=
  main_1_compact ⟨f, hf⟩

/-! ### 5. Full Example 1.4 (`ptc_variants.tex:264-265`) -/

/-- No finite-order unitary character $\chi : \mathbb{Z} \to S^1$ satisfies
$\widehat{f}(\chi) = 0$ for the Example 1.4 filter
$f = 3 \cdot \mathbf{1}_{\{-1, 1\}} - 2 \cdot \mathbf{1}_{\{0\}}$. -/
theorem example14FilterComplex_not_exists_isOfFinOrder_fourierCoeffChar_eq_zero :
    ¬ ∃ χ : AddChar ℤ Circle, IsOfFinOrder χ ∧
      fourierCoeffChar example14FilterComplex χ = 0 := by
  classical
  rintro ⟨χ, hfin, hχ⟩
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let z : ℂ := (χ 1 : ℂ)
  have hz_pow : z ^ m = 1 := by
    have h1 : ((χ ^ m) 1 : ℂ) = 1 := by rw [hm_pow]; simp
    simpa [z, pow_apply] using h1
  have hinv_pow : (z⁻¹) ^ m = 1 := by rw [inv_pow, hz_pow, inv_one]
  have hsupp : example14FilterComplex.support ⊆ ({-1, 0, 1} : Finset ℤ) := by
    intro x hx
    rw [Finsupp.mem_support_iff, example14FilterComplex_apply, Int.cast_ne_zero,
      example14Filter_apply] at hx
    by_contra hnot
    have hx1 : x ≠ -1 := fun h ↦ hnot (by simp [h])
    have hx0 : x ≠ 0 := fun h ↦ hnot (by simp [h])
    have hx2 : x ≠ 1 := fun h ↦ hnot (by simp [h])
    simp [indicatorFinsupp_apply, hx1, hx0, hx2] at hx
  rw [fourierCoeffChar_def] at hχ
  rw [Finset.sum_subset hsupp fun x _ hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]] at hχ
  have h1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by norm_num
  have h0 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by norm_num
  rw [Finset.sum_insert h1, Finset.sum_insert h0, Finset.sum_singleton] at hχ
  have hf_neg1 : example14FilterComplex (-1) = 3 := by simp [example14Filter_apply]
  have hf_0 : example14FilterComplex 0 = -2 := by simp [example14Filter_apply]
  have hf_1 : example14FilterComplex 1 = 3 := by simp [example14Filter_apply]
  have hc_neg1 : star (χ (-1) : ℂ) = z := by
    rw [circle_star_coe, ← AddChar.map_neg_eq_inv, neg_neg]
  have hc_0 : star (χ 0 : ℂ) = 1 := by simp
  have hc_1 : star (χ 1 : ℂ) = z⁻¹ := by rw [circle_star_coe, Circle.coe_inv]
  rw [hf_neg1, hf_0, hf_1, hc_neg1, hc_0, hc_1] at hχ
  have hsum_eq : z + z⁻¹ = ((2 / 3 : ℚ) : ℂ) := by
    push_cast; linear_combination (1 / 3 : ℂ) * hχ
  have hint_z : IsIntegral ℤ z :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm_pos.ne', by simp [hz_pow]⟩
  have hint_inv : IsIntegral ℤ (z⁻¹) :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm_pos.ne', by simp [hinv_pow]⟩
  have hint_sum : IsIntegral ℤ (algebraMap ℚ ℂ (2 / 3 : ℚ)) := by
    change IsIntegral ℤ ((2 / 3 : ℚ) : ℂ); rw [← hsum_eq]; exact hint_z.add hint_inv
  have hint_rat : IsIntegral ℤ (2 / 3 : ℚ) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).mp hint_sum
  obtain ⟨k, hk⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint_rat
  have h3k : ((3 * k : ℤ) : ℚ) = (2 : ℤ) := by
    have hk' : (k : ℚ) = 2 / 3 := hk; push_cast; linarith
  have h3k_int : 3 * k = 2 := Int.cast_injective h3k
  omega

/-- Full Example 1.4 (`ptc_variants.tex:264-265`): $f = 3 \cdot \mathbf{1}_{\{-1, 1\}} -
2 \cdot \mathbf{1}_{\{0\}}$ admits no nonzero bounded integer solution to $f * a = 0$ (in
contrast to `example14FilterComplex_exists_convLp_eq_zero` over $\mathbb{C}$). -/
theorem example14Filter_not_exists_convLp_eq_zero_int :
    ¬ ∃ a : BoundedFun ℤ ℤ, a ≠ 0 ∧ convLp example14Filter a = 0 := by
  rw [main_1_iff_char example14Filter, ← example14FilterComplex_def]
  exact example14FilterComplex_not_exists_isOfFinOrder_fourierCoeffChar_eq_zero

/-! ### 6. Remark 1.6 (`ptc_variants.tex:280-281`) -/

private lemma convLp_zsmul_right {G : Type*} [AddCommGroup G] (f : G →₀ ℤ) (c : ℤ)
    (a : BoundedFun G ℤ) :
    convLp f (c • a) = c • convLp f a := by
  ext x
  have hpt : ∀ (u : BoundedFun G ℤ) (z : G), (c • u) z = c * u z :=
    fun u z ↦ zsmul_eq_mul (u z) c
  rw [convLp_apply, hpt, convLp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hpt]; ring

private lemma ne_zero_of_ne_constLp {G : Type*} [AddCommGroup G] (f : G →₀ ℤ)
    (hf : ∑ y ∈ f.support, f y ≠ 0) {k : ℤ} {a : BoundedFun G ℤ}
    (ha_nc : ∀ c : ℤ, a ≠ constLp G c) (hconv : convLp f a = constLp G k) :
    ((∑ y ∈ f.support, f y) • a - constLp G k) ≠ 0 ∧
      convLp f ((∑ y ∈ f.support, f y) • a - constLp G k) = 0 := by
  let S : ℤ := ∑ y ∈ f.support, f y
  have hpt : ∀ (u : BoundedFun G ℤ) (z : G), (S • u) z = S * u z :=
    fun u z ↦ zsmul_eq_mul (u z) S
  refine ⟨?_, ?_⟩
  · intro h0
    have hsmul : S • a = constLp G k := sub_eq_zero.mp h0
    have ha0 : S * a 0 = k := by
      have h := congrArg (fun u : BoundedFun G ℤ ↦ u 0) hsmul
      simpa [hpt a 0, constLp_apply] using h
    apply ha_nc (a 0); ext x
    have hax : S * a x = k := by
      have h := congrArg (fun u : BoundedFun G ℤ ↦ u x) hsmul
      simpa [hpt a x, constLp_apply] using h
    rw [constLp_apply]
    exact mul_left_cancel₀ hf (hax.trans ha0.symm)
  · rw [convLp_sub_right, convLp_zsmul_right, hconv, convLp_constLp]
    ext x
    rw [lp.coeFn_zero, Pi.zero_apply, lp.coeFn_sub, Pi.sub_apply, hpt, constLp_apply,
      constLp_apply]
    dsimp [S]; ring

/-- **Remark 1.6** (nonzero-sum inhomogeneous equivalence, `ptc_variants.tex:280-281`): when
$f : G \to_0 \mathbb{Z}$ satisfies $\sum_y f(y) \neq 0$, solvability of $f * a = 0$ for a
nonzero $a \in \ell^\infty(G, \mathbb{Z})$ (resp. $\ell^\infty(G, \mathbb{Z})_{\mathrm{p}}$) is
equivalent to solvability of $f * a = k$ for some integer $k \in \mathbb{Z}$ and non-constant
$a$ in the same space. -/
theorem main_1_const_iff_of_sum_ne_zero {G : Type*} [AddCommGroup G] (f : G →₀ ℤ)
    (hf : ∑ y ∈ f.support, f y ≠ 0) :
    ((∃ a : BoundedFun G ℤ, a ≠ 0 ∧ convLp f a = 0) ↔
      (∃ (k : ℤ) (a : BoundedFun G ℤ),
        (∀ c : ℤ, a ≠ constLp G c) ∧ convLp f a = constLp G k)) ∧
    ((∃ ap : BoundedFun G ℤ, ap ∈ periodicSubgroup G ℤ ∧ ap ≠ 0 ∧ convLp f ap = 0) ↔
      (∃ (k : ℤ) (ap : BoundedFun G ℤ), ap ∈ periodicSubgroup G ℤ ∧
        (∀ c : ℤ, ap ≠ constLp G c) ∧ convLp f ap = constLp G k)) := by
  constructor
  · constructor
    · rintro ⟨a, hane, ha⟩
      refine ⟨0, a, fun c hc ↦ ?_, by simpa using ha⟩
      have h0 : convLp f (constLp G c) = 0 := hc ▸ ha
      rw [convLp_constLp] at h0
      have hsc : (∑ y ∈ f.support, f y) * c = 0 := by
        simpa using congrArg (fun u : BoundedFun G ℤ ↦ u 0) h0
      have hc0 : c = 0 := (mul_eq_zero.mp hsc).resolve_left hf
      subst hc0; exact hane (by simpa using hc)
    · rintro ⟨k, a, ha_nc, ha⟩; exact ⟨_, ne_zero_of_ne_constLp f hf ha_nc ha⟩
  · constructor
    · rintro ⟨ap, hap_per, hap_ne, hap⟩
      refine ⟨0, ap, hap_per, fun c hc ↦ ?_, by simpa using hap⟩
      have h0 : convLp f (constLp G c) = 0 := hc ▸ hap
      rw [convLp_constLp] at h0
      have hsc : (∑ y ∈ f.support, f y) * c = 0 := by
        simpa using congrArg (fun u : BoundedFun G ℤ ↦ u 0) h0
      have hc0 : c = 0 := (mul_eq_zero.mp hsc).resolve_left hf
      subst hc0; exact hap_ne (by simpa using hc)
    · rintro ⟨k, ap, hap_per, hap_nc, hap⟩
      have hpair := ne_zero_of_ne_constLp f hf hap_nc hap
      refine ⟨_, sub_mem (zsmul_mem hap_per _) (constLp_mem_periodicSubgroup G k), hpair⟩

private lemma not_exists_convLp_eq_constLp_model {d : ℕ} {H : Type} [AddCommGroup H] [Finite H]
    (f : ((Fin d → ℤ) × H) →₀ ℂ) (hf : ∑ y ∈ f.support, f y = 0) {k : ℂ} (hk : k ≠ 0)
    (a : BoundedFun ((Fin d → ℤ) × H) ℂ) :
    convLp f a ≠ constLp ((Fin d → ℤ) × H) k := by
  classical
  intro hconv
  let : Fintype H := Fintype.ofFinite H
  let G := (Fin d → ℤ) × H
  let R : ℕ := f.support.sup fun y ↦ Finset.univ.sup fun i : Fin d ↦ (y.1 i).natAbs
  have hR : ∀ y ∈ f.support, ∀ i : Fin d, -(R : ℤ) ≤ y.1 i ∧ y.1 i ≤ (R : ℤ) := by
    intro y hy i
    have hle1 : (y.1 i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (y.1 j).natAbs :=
      Finset.le_sup (f := fun j : Fin d ↦ (y.1 j).natAbs) (Finset.mem_univ i)
    have hle2 : (Finset.univ.sup fun j : Fin d ↦ (y.1 j).natAbs) ≤ R :=
      Finset.le_sup (f := fun z : G ↦ Finset.univ.sup fun j : Fin d ↦ (z.1 j).natAbs) hy
    have hle' : ((y.1 i).natAbs : ℤ) ≤ (R : ℤ) := by exact_mod_cast (hle1.trans hle2)
    rw [Int.natCast_natAbs] at hle'; exact abs_le.mp hle'
  let S : ℕ → Finset G := fun N ↦
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (N : ℤ)) ×ˢ (Finset.univ : Finset H)
  let I : ℕ → Finset G := fun N ↦
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (R : ℤ) ((N : ℤ) - (R : ℤ))) ×ˢ
      (Finset.univ : Finset H)
  have hS_card : ∀ N : ℕ, (S N).card = N ^ d * Fintype.card H := fun N ↦ by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Int.card_Ico, sub_zero, Int.toNat_natCast, Finset.card_univ]
  have hI_card : ∀ N : ℕ, 2 * R ≤ N → (I N).card = (N - 2 * R) ^ d * Fintype.card H := by
    intro N hN
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Int.card_Ico, Finset.card_univ]
    congr 2; omega
  have hI_sub_S : ∀ N : ℕ, I N ⊆ S N := by
    intro N z hz
    rcases Finset.mem_product.mp hz with ⟨hz1, _⟩
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, Finset.mem_univ _⟩
    have hzi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz1 i)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hI_sub_map : ∀ (N : ℕ) (y : G), y ∈ f.support →
      I N ⊆ (S N).map ⟨(· - y), sub_left_injective⟩ := by
    intro N y hy z hz
    rw [Finset.mem_map]
    refine ⟨z + y, ?_, add_sub_cancel_right z y⟩
    rcases Finset.mem_product.mp hz with ⟨hz1, _⟩
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, Finset.mem_univ _⟩
    have hzi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz1 i)
    have hyi := hR y hy i
    rw [Prod.fst_add, Pi.add_apply]
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let B : ℝ := 2 * (∑ y ∈ f.support, ‖f y‖) * ‖a‖
  have hbound : ∀ N : ℕ, 2 * R ≤ N → 1 ≤ N →
      ‖k‖ ≤ B * (1 - ((1 - (2 * (R : ℝ)) / (N : ℝ)) ^ d)) := by
    intro N hN hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := H))
    have hS_pos : (0 : ℝ) < ((S N).card : ℝ) := by
      rw [hS_card]; push_cast; positivity
    have h_lhs : ∑ x ∈ S N, convLp f a x = ((S N).card : ℂ) * k := by
      have hterm : ∀ x ∈ S N, convLp f a x = k := fun x _ ↦ by rw [hconv, constLp_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have h_rhs : ∑ x ∈ S N, convLp f a x =
        ∑ y ∈ f.support, f y *
          ((∑ z ∈ (S N).map ⟨(· - y), sub_left_injective⟩ \ I N, a z) -
            ∑ z ∈ S N \ I N, a z) := by
      calc
        ∑ x ∈ S N, convLp f a x
          = ∑ x ∈ S N, ∑ y ∈ f.support, f y * a (x - y) :=
              Finset.sum_congr rfl fun x _ ↦ convLp_apply f a x
        _ = ∑ y ∈ f.support, f y * ∑ x ∈ S N, a (x - y) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ y ∈ f.support, f y * (∑ x ∈ S N, a (x - y) - ∑ x ∈ S N, a x) := by
              have h0 : ∑ y ∈ f.support, f y * ∑ x ∈ S N, a x = 0 := by
                rw [← Finset.sum_mul, hf, zero_mul]
              rw [← sub_zero (∑ y ∈ f.support, f y * ∑ x ∈ S N, a (x - y)), ← h0,
                ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ = ∑ y ∈ f.support, f y *
              ((∑ z ∈ (S N).map ⟨(· - y), sub_left_injective⟩ \ I N, a z) -
                ∑ z ∈ S N \ I N, a z) := by
              refine Finset.sum_congr rfl fun y hy ↦ congrArg (f y * ·) ?_
              have hmap : ∑ x ∈ S N, a (x - y) =
                  ∑ z ∈ (S N).map ⟨(· - y), sub_left_injective⟩, a z := by
                rw [Finset.sum_map]; rfl
              rw [hmap, ← Finset.sum_sdiff (hI_sub_map N y hy), ← Finset.sum_sdiff (hI_sub_S N)]
              ring
    have h_norm_sum : ‖((S N).card : ℂ) * k‖ ≤
        (∑ y ∈ f.support, ‖f y‖) * (2 * ((S N).card - (I N).card : ℝ) * ‖a‖) := by
      rw [← h_lhs, h_rhs]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (f y))
      have hsub1 :
          ((S N).map ⟨(· - y), sub_left_injective⟩ \ I N).card = (S N).card - (I N).card := by
        rw [Finset.card_sdiff_of_subset (hI_sub_map N y hy), Finset.card_map]
      have hsub2 : (S N \ I N).card = (S N).card - (I N).card :=
        Finset.card_sdiff_of_subset (hI_sub_S N)
      have hle_diff : ∀ s : Finset G, s.card = (S N).card - (I N).card →
          ‖∑ z ∈ s, a z‖ ≤ ((S N).card - (I N).card : ℝ) * ‖a‖ := fun s hs ↦
        (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun z _ ↦ norm_boundedFun_apply_le a z).trans <| by
            rw [Finset.sum_const, nsmul_eq_mul, hs, Nat.cast_sub (Finset.card_le_card (hI_sub_S N))]
      have htri := norm_sub_le
        (∑ z ∈ (S N).map ⟨(· - y), sub_left_injective⟩ \ I N, a z) (∑ z ∈ S N \ I N, a z)
      calc
        ‖(∑ z ∈ (S N).map ⟨(· - y), sub_left_injective⟩ \ I N, a z) -
            ∑ z ∈ S N \ I N, a z‖
          ≤ ((S N).card - (I N).card : ℝ) * ‖a‖ + ((S N).card - (I N).card : ℝ) * ‖a‖ :=
            htri.trans (add_le_add (hle_diff _ hsub1) (hle_diff _ hsub2))
        _ = 2 * ((S N).card - (I N).card : ℝ) * ‖a‖ := by ring
    rw [norm_mul, Complex.norm_natCast] at h_norm_sum
    have hdiff_eq : ((S N).card - (I N).card : ℝ) / ((S N).card : ℝ) =
        1 - (1 - (2 * (R : ℝ)) / (N : ℝ)) ^ d := by
      rw [hS_card N, hI_card N hN]
      push_cast
      have hsub_cast : ((N - 2 * R : ℕ) : ℝ) = (N : ℝ) - 2 * (R : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 * R ≤ N)]; push_cast; ring
      rw [hsub_cast]
      have hdiv_pow : ((N : ℝ) - 2 * (R : ℝ)) ^ d / (N : ℝ) ^ d =
          (1 - 2 * (R : ℝ) / (N : ℝ)) ^ d := by
        rw [← div_pow, sub_div, div_self hN_pos.ne']
      rw [sub_div, div_self (mul_ne_zero (pow_ne_zero d hN_pos.ne') hH_pos.ne'),
        mul_div_mul_right _ _ hH_pos.ne', hdiv_pow]
    calc
      ‖k‖ = ((S N).card : ℝ)⁻¹ * (((S N).card : ℝ) * ‖k‖) :=
            (inv_mul_cancel_left₀ hS_pos.ne' _).symm
      _ ≤ ((S N).card : ℝ)⁻¹ *
            ((∑ y ∈ f.support, ‖f y‖) * (2 * ((S N).card - (I N).card : ℝ) * ‖a‖)) :=
            mul_le_mul_of_nonneg_left h_norm_sum (inv_nonneg.mpr hS_pos.le)
      _ = B * (((S N).card - (I N).card : ℝ) / ((S N).card : ℝ)) := by
            dsimp [B]; rw [div_eq_mul_inv]; ring
      _ = B * (1 - (1 - (2 * (R : ℝ)) / (N : ℝ)) ^ d) := by rw [hdiff_eq]
  have htend : Filter.Tendsto (fun N : ℕ ↦ B * (1 - (1 - (2 * (R : ℝ)) / (N : ℝ)) ^ d))
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_const_div_atTop_nhds_zero_nat (2 * (R : ℝ))
    have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - (2 * (R : ℝ)) / (N : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have h2 : Filter.Tendsto (fun N : ℕ ↦ ((1 : ℝ) - (2 * (R : ℝ)) / (N : ℝ)) ^ d)
        Filter.atTop (nhds 1) := by
      simpa using h1.pow d
    have h3 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - (1 - (2 * (R : ℝ)) / (N : ℝ)) ^ d)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    simpa using (tendsto_const_nhds (x := B)).mul h3
  have hle0 : ‖k‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend <| by
    filter_upwards [Filter.eventually_ge_atTop (max (2 * R) 1)] with N hN
    exact hbound N (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN)
  exact hk (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg k)))

/-- **Remark 1.6** (zero-sum non-solvability via amenability, `ptc_variants.tex:281`): if
$f : G \to_0 \mathbb{C}$ satisfies $\sum_y f(y) = 0$, then for every nonzero $k \in \mathbb{C}$
and every $a \in \ell^\infty(G, \mathbb{C})$, $f * a \neq k$. -/
theorem not_exists_convLp_eq_constLp_of_sum_eq_zero {G : Type*} [AddCommGroup G]
    (f : G →₀ ℂ) (hf : ∑ y ∈ f.support, f y = 0) {k : ℂ} (hk : k ≠ 0)
    (a : BoundedFun G ℂ) :
    convLp f a ≠ constLp G k := by
  classical
  let G₀ := AddSubgroup.closure (f.support : Set G)
  have hmem : ∀ (x : G) (hx : x ∈ G₀),
      (⟨x, hx⟩ : G₀) ∈ AddSubgroup.closure (G₀.subtype ⁻¹' (f.support : Set G)) := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact AddSubgroup.subset_closure (by simpa using hy)
    | zero => exact zero_mem _
    | add y z _ _ ihy ihz => exact add_mem ihy ihz
    | neg y _ ihy => exact neg_mem ihy
  have : AddGroup.FG G₀ := by
    rw [AddGroup.fg_iff]
    refine ⟨G₀.subtype ⁻¹' (f.support : Set G), ?_,
      (f.support.finite_toSet).preimage Subtype.val_injective.injOn⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _; exact hmem x hx
  let f₀ : G₀ →₀ ℂ := f.comapDomain G₀.subtype Subtype.val_injective.injOn
  have hf₀_supp : f₀.support = f.support.preimage G₀.subtype Subtype.val_injective.injOn := by
    ext ⟨y, hy⟩; simp [f₀, Finsupp.mem_support_iff]
  have hf₀ : ∑ y ∈ f₀.support, f₀ y = 0 := by
    rw [hf₀_supp, ← hf]
    refine Finset.sum_bij (fun y _ ↦ y.1) ?_ ?_ ?_ ?_
    · intro y hy; simpa using hy
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro z hz; exact ⟨⟨z, AddSubgroup.subset_closure hz⟩, by simpa using hz, rfl⟩
    · intro y _; simp [f₀, Finsupp.comapDomain_apply]
  let a₀ : BoundedFun G₀ ℂ :=
    mkBoundedFun (fun x : G₀ ↦ a x.1) ‖a‖ (fun x ↦ norm_boundedFun_apply_le a x.1)
  obtain ⟨d, ι, hfin, p, hp, epow, ⟨e₀⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := G₀)
  let : Fintype ι := hfin
  have (i : ι) : NeZero (p i ^ epow i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let H := ∀ i : ι, ZMod (p i ^ epow i)
  let e : G₀ ≃+ (Fin d → ℤ) × H :=
    e₀.trans (finsuppAddEquivFunInt.prodCongr (DirectSum.addEquivProd _))
  let f₁ := f₀.equivMapDomain e.toEquiv
  let a₁ := compAddEquivLp e.symm.toEquiv a₀
  have hf₁ : ∑ y ∈ f₁.support, f₁ y = 0 := by
    rw [← hf₀]
    change f₁.sum (fun _ c ↦ c) = f₀.sum (fun _ c ↦ c)
    exact Finsupp.sum_equivMapDomain e.toEquiv f₀ (fun _ c ↦ c)
  intro hconv
  have ha₀_conv : convLp f₀ a₀ = constLp G₀ k := by
    ext ⟨x, hx⟩
    rw [constLp_apply, convLp_apply]
    have hxconv := congrArg (fun u : BoundedFun G ℂ ↦ u x) hconv
    rw [convLp_apply, constLp_apply] at hxconv
    rw [← hxconv, hf₀_supp]
    refine Finset.sum_bij (fun y _ ↦ y.1) ?_ ?_ ?_ ?_
    · intro y hy; simpa using hy
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro z hz; exact ⟨⟨z, AddSubgroup.subset_closure hz⟩, by simpa using hz, rfl⟩
    · intro y _; simp [f₀, a₀, Finsupp.comapDomain_apply]
  have ha₁_conv : convLp f₁ a₁ = constLp ((Fin d → ℤ) × H) k := by
    ext y; rw [convLp_equivMapDomain_gen e f₀ a₀ y, ha₀_conv, constLp_apply, constLp_apply]
  exact not_exists_convLp_eq_constLp_model f₁ hf₁ hk a₁ ha₁_conv

end Papers.arxiv_2505_06757
