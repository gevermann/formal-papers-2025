module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Padé, Stephen Fenner, Daniel Grier,
   Thomas Thierauf, "Tight bounds on depth-2 QAC-circuits computing parity", arXiv:2504.06433
   (v1), https://arxiv.org/abs/2504.06433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06433.ShpilkaVolkovich
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.Variables

/-!
# Block-Homogeneity and Linear Reduction Helpers for Multilinear Polynomials

Formalizes weighted block-homogeneity preservation under block-preserving linear substitutions
(`isIndecomposablePoly_of_block_homog_map`, `not_isConstPoly_of_isWeightedHomogeneous_one`),
small-field specialization lemmas (`exists_one_two_linear_ne_zero`,
`exists_one_two_three_linear_ne_zero`), binary concatenation sum identities
(`sum_append_linear`, `sum_append_bilinear`, `sum_sub_bilinear`), and variable-support bounds.

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 3
  (`\label{lem:all-contact-one-zero}` through `\label{lem:most-general}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_06433

open Finset MvPolynomial

/-! ### 3. Block-homogeneity and linear reduction helpers -/

section BlockHelpers

lemma fun_false_ne_fun_true {k : ℕ} (hk : 1 ≤ k) :
    (fun _ : Fin k ↦ false) ≠ (fun _ : Fin k ↦ true) := by
  intro h
  have := congrFun h ⟨0, hk⟩
  simp at this

lemma not_isConstPoly_C_mul_X_add_C {σ F : Type*} [Field F] {a b : F} (ha : a ≠ 0)
    (v : σ) : ¬ IsConstPoly (MvPolynomial.C a * MvPolynomial.X v + MvPolynomial.C b) := by
  classical
  intro h
  obtain ⟨r, hr⟩ := isConstPoly_iff_exists_C.mp h
  have h1 := congrArg (fun p : MvPolynomial σ F ↦ p.coeff (Finsupp.single v 1)) hr
  have hne : Finsupp.single v 1 ≠ (0 : σ →₀ ℕ) := by
    intro h0
    simpa using DFunLike.congr_fun h0 v
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    MvPolynomial.coeff_C, MvPolynomial.coeff_C] at h1
  split_ifs at h1 <;> simp_all

lemma specializeCompl_linear_sum {σ ι F : Type*} [CommSemiring F] [Fintype ι]
    [DecidableEq ι] (g : ι → σ) (hg : Function.Injective g)
    (f : ι → F) (a : σ → F) (v : σ) :
    (∀ i₀, v = g i₀ → MvPolynomial.specializeCompl {v} a
      (∑ i, MvPolynomial.C (f i) * MvPolynomial.X (g i)) =
        MvPolynomial.C (f i₀) * MvPolynomial.X (g i₀) +
          MvPolynomial.C (∑ i ∈ Finset.univ.erase i₀, f i * a (g i))) ∧
    ((∀ i, v ≠ g i) → MvPolynomial.specializeCompl {v} a
      (∑ i, MvPolynomial.C (f i) * MvPolynomial.X (g i)) =
        MvPolynomial.C (∑ i, f i * a (g i))) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro i₀ rfl
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    · simp
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : g i ≠ g i₀ := fun h ↦ (Finset.mem_erase.mp hi).1 (hg h)
      simp [hne, map_mul]
  · intro hne
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : g i ∉ ({v} : Set σ) := by simpa using (hne i).symm
    rw [map_mul, MvPolynomial.specializeCompl_C,
      MvPolynomial.specializeCompl_X_of_notMem a hnot, ← map_mul]

lemma exists_mem_support_mul_weight_of_extremal {σ F : Type*} [CommRing F] [IsDomain F]
    {w : σ → ℕ} {p q : MvPolynomial σ F} {a b : σ →₀ ℕ}
    (ha : a ∈ p.support) (hb : b ∈ q.support)
    (hext : ((∀ x ∈ p.support, Finsupp.weight w a ≤ Finsupp.weight w x) ∧
        (∀ y ∈ q.support, Finsupp.weight w b ≤ Finsupp.weight w y)) ∨
      ((∀ x ∈ p.support, Finsupp.weight w x ≤ Finsupp.weight w a) ∧
        (∀ y ∈ q.support, Finsupp.weight w y ≤ Finsupp.weight w b))) :
    ∃ c ∈ (p * q).support, Finsupp.weight w c = Finsupp.weight w a + Finsupp.weight w b := by
  classical
  let da := Finsupp.weight w a
  let db := Finsupp.weight w b
  let p₀ := MvPolynomial.weightedHomogeneousComponent w da p
  let q₀ := MvPolynomial.weightedHomogeneousComponent w db q
  have hp₀ : p₀.coeff a ≠ 0 := by
    simpa [p₀, da, MvPolynomial.coeff_weightedHomogeneousComponent] using ha
  have hq₀ : q₀.coeff b ≠ 0 := by
    simpa [q₀, db, MvPolynomial.coeff_weightedHomogeneousComponent] using hb
  obtain ⟨c, hc⟩ := MvPolynomial.ne_zero_iff.mp
    (mul_ne_zero (MvPolynomial.ne_zero_iff.mpr ⟨a, hp₀⟩) (MvPolynomial.ne_zero_iff.mpr ⟨b, hq₀⟩))
  have hwc : Finsupp.weight w c = da + db :=
    ((MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous da p).mul
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous db q)) hc
  have hcoeff : (p₀ * q₀).coeff c = (p * q).coeff c := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    simp only [p₀, q₀, MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases h0 : p.coeff xy.1 * q.coeff xy.2 = 0
    · split_ifs <;> simp [h0]
    have hx : xy.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h0)
    have hy : xy.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h0)
    have hsum : Finsupp.weight w xy.1 + Finsupp.weight w xy.2 = da + db := by
      rw [← map_add, Finset.mem_antidiagonal.mp hxy, hwc]
    rcases hext with ⟨hminp, hminq⟩ | ⟨hmaxp, hmaxq⟩
    · have := hminp xy.1 hx; have := hminq xy.2 hy
      have e1 : Finsupp.weight w xy.1 = da := by omega
      have e2 : Finsupp.weight w xy.2 = db := by omega
      simp [e1, e2]
    · have := hmaxp xy.1 hx; have := hmaxq xy.2 hy
      have e1 : Finsupp.weight w xy.1 = da := by omega
      have e2 : Finsupp.weight w xy.2 = db := by omega
      simp [e1, e2]
  exact ⟨c, MvPolynomial.mem_support_iff.mpr (hcoeff ▸ hc), hwc⟩

lemma isWeightedHomogeneous_mul_factors {σ F : Type*} [CommRing F] [IsDomain F]
    {w : σ → ℕ} {p q : MvPolynomial σ F} {d : ℕ} (hpq : p * q ≠ 0)
    (hwh : (p * q).IsWeightedHomogeneous w d) :
    ∃ dp dq : ℕ, dp + dq = d ∧
      p.IsWeightedHomogeneous w dp ∧ q.IsWeightedHomogeneous w dq := by
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hpq
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hpq
  obtain ⟨a_min, ha_min, hmin_p⟩ :=
    p.support.exists_min_image (Finsupp.weight w) (MvPolynomial.support_nonempty.mpr hp0)
  obtain ⟨b_min, hb_min, hmin_q⟩ :=
    q.support.exists_min_image (Finsupp.weight w) (MvPolynomial.support_nonempty.mpr hq0)
  obtain ⟨a_max, ha_max, hmax_p⟩ :=
    p.support.exists_max_image (Finsupp.weight w) (MvPolynomial.support_nonempty.mpr hp0)
  obtain ⟨b_max, hb_max, hmax_q⟩ :=
    q.support.exists_max_image (Finsupp.weight w) (MvPolynomial.support_nonempty.mpr hq0)
  obtain ⟨c_min, hc_min, hw_min⟩ :=
    exists_mem_support_mul_weight_of_extremal ha_min hb_min (Or.inl ⟨hmin_p, hmin_q⟩)
  obtain ⟨c_max, hc_max, hw_max⟩ :=
    exists_mem_support_mul_weight_of_extremal ha_max hb_max (Or.inr ⟨hmax_p, hmax_q⟩)
  have hd_min : Finsupp.weight w a_min + Finsupp.weight w b_min = d :=
    hw_min.symm.trans (hwh (MvPolynomial.mem_support_iff.mp hc_min))
  have hd_max : Finsupp.weight w a_max + Finsupp.weight w b_max = d :=
    hw_max.symm.trans (hwh (MvPolynomial.mem_support_iff.mp hc_max))
  have := hmin_p a_max ha_max
  have := hmin_q b_max hb_max
  refine ⟨Finsupp.weight w a_min, Finsupp.weight w b_min, hd_min, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have := hmin_p x (MvPolynomial.mem_support_iff.mpr hx)
    have := hmax_p x (MvPolynomial.mem_support_iff.mpr hx)
    omega
  · have := hmin_q y (MvPolynomial.mem_support_iff.mpr hy)
    have := hmax_q y (MvPolynomial.mem_support_iff.mpr hy)
    omega

lemma notMem_vars_of_isWeightedHomogeneous_zero {σ ι F : Type*} [CommSemiring F]
    [DecidableEq ι] {blk : σ → ι} {q : MvPolynomial σ F} {i : ι}
    (hq : q.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 0)
    {v : σ} (hv : blk v = i) : v ∉ q.vars := by
  intro hvq
  obtain ⟨m, hm, hmv⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hvq
  have hwt := hq (MvPolynomial.mem_support_iff.mp hm)
  have hle := Finsupp.le_weight_of_ne_zero' (fun u ↦ if blk u = i then 1 else 0)
    (Finsupp.mem_support_iff.mp hmv)
  simp [hv, hwt] at hle

lemma not_isConstPoly_of_isWeightedHomogeneous_one {σ ι F : Type*} [CommSemiring F]
    [DecidableEq ι] {blk : σ → ι} {q : MvPolynomial σ F} {i : ι} (hq0 : q ≠ 0)
    (hq : q.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 1) :
    ¬ IsConstPoly q := by
  intro hconst
  obtain ⟨c, rfl⟩ := isConstPoly_iff_exists_C.mp hconst
  have hc0 : c ≠ 0 := fun h ↦ hq0 (by rw [h, map_zero])
  have h0 : (0 : σ →₀ ℕ) ∈ (MvPolynomial.C c : MvPolynomial σ F).support := by simp [hc0]
  have hwt := hq (MvPolynomial.mem_support_iff.mp h0)
  simp at hwt

lemma isWeightedHomogeneous_sum {σ ι F : Type*} [CommSemiring F] (s : Finset ι)
    (f : ι → MvPolynomial σ F) (w : σ → ℕ) (d : ℕ)
    (hf : ∀ k ∈ s, (f k).IsWeightedHomogeneous w d) :
    (∑ k ∈ s, f k).IsWeightedHomogeneous w d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.isWeightedHomogeneous_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

lemma map_isWeightedHomogeneous {σ σ' F : Type*} [CommSemiring F]
    {w : σ → ℕ} {w' : σ' → ℕ} (φ : MvPolynomial σ F →ₐ[F] MvPolynomial σ' F)
    (hX : ∀ v : σ, (φ (MvPolynomial.X v)).IsWeightedHomogeneous w' (w v))
    {g : MvPolynomial σ F} {d : ℕ} (hg : g.IsWeightedHomogeneous w d) :
    (φ g).IsWeightedHomogeneous w' d := by
  classical
  rw [g.as_sum, map_sum]
  refine isWeightedHomogeneous_sum _ _ _ _ fun m hm ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod,
    ← hg (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact (MvPolynomial.IsWeightedHomogeneous.prod m.support (fun v ↦ φ (MvPolynomial.X v ^ m v))
    (fun v ↦ m v * w v) fun v _ ↦ by
      rw [map_pow]; simpa [smul_eq_mul] using (hX v).pow (m v)).C_mul (g.coeff m)

lemma isIndecomposablePoly_of_block_homog_map {σ σ' ι : Type*}
    [DecidableEq ι] (blk : σ → ι) (blk' : σ' → ι)
    (P : MvPolynomial σ ℂ) (P' : MvPolynomial σ' ℂ)
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ' ℂ) (hφP : φ P = P')
    (hP'0 : P' ≠ 0) (hP'_indec : IsIndecomposablePoly P')
    (hP_homog : ∀ i : ι, P.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 1)
    (hφ_var : ∀ v : σ, ∀ i : ι,
      (φ (MvPolynomial.X v)).IsWeightedHomogeneous
        (fun v' ↦ if blk' v' = i then 1 else 0) (if blk v = i then 1 else 0)) :
    IsIndecomposablePoly P := by
  rintro ⟨g, h, hg, hh, _, hgh⟩
  have hP'gh : P' = φ g * φ h := by rw [← hφP, hgh, map_mul]
  have hg'0 : φ g ≠ 0 := fun h0 ↦ hP'0 (by rw [hP'gh, h0, zero_mul])
  have hh'0 : φ h ≠ 0 := fun h0 ↦ hP'0 (by rw [hP'gh, h0, mul_zero])
  have hP0 : g * h ≠ 0 := fun h0 ↦ hP'0 (by rw [← hφP, hgh, h0, map_zero])
  have hdeg : ∀ i : ι, ∃ dgi dhi : ℕ, dgi + dhi = 1 ∧
      g.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) dgi ∧
      h.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) dhi :=
    fun i ↦ isWeightedHomogeneous_mul_factors hP0 (hgh ▸ hP_homog i)
  choose dg dh hsum hwg hwh using hdeg
  have hwg' : ∀ i : ι, (φ g).IsWeightedHomogeneous (fun v' ↦ if blk' v' = i then 1 else 0) (dg i) :=
    fun i ↦ map_isWeightedHomogeneous φ (fun v ↦ hφ_var v i) (hwg i)
  have hwh' : ∀ i : ι, (φ h).IsWeightedHomogeneous (fun v' ↦ if blk' v' = i then 1 else 0) (dh i) :=
    fun i ↦ map_isWeightedHomogeneous φ (fun v ↦ hφ_var v i) (hwh i)
  have hdisj' : Disjoint (φ g).vars (φ h).vars := by
    rw [Finset.disjoint_left]
    intro v' hv'g hv'h
    have hs := hsum (blk' v')
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : dg (blk' v') ≤ 1) with h0 | h1
    · exact notMem_vars_of_isWeightedHomogeneous_zero (h0 ▸ hwg' (blk' v')) rfl hv'g
    · have hdh0 : dh (blk' v') = 0 := by omega
      exact notMem_vars_of_isWeightedHomogeneous_zero (hdh0 ▸ hwh' (blk' v')) rfl hv'h
  obtain ⟨vg, hvg⟩ := Finset.nonempty_iff_ne_empty.mpr hg
  have hdg_pos : dg (blk vg) = 1 := by
    have hs := hsum (blk vg)
    by_contra hne
    exact notMem_vars_of_isWeightedHomogeneous_zero ((by omega : dg (blk vg) = 0) ▸ hwg (blk vg))
      rfl hvg
  obtain ⟨vh, hvh⟩ := Finset.nonempty_iff_ne_empty.mpr hh
  have hdh_pos : dh (blk vh) = 1 := by
    have hs := hsum (blk vh)
    by_contra hne
    exact notMem_vars_of_isWeightedHomogeneous_zero ((by omega : dh (blk vh) = 0) ▸ hwh (blk vh))
      rfl hvh
  exact hP'_indec ⟨φ g, φ h,
    not_isConstPoly_of_isWeightedHomogeneous_one hg'0 (hdg_pos ▸ hwg' (blk vg)),
    not_isConstPoly_of_isWeightedHomogeneous_one hh'0 (hdh_pos ▸ hwh' (blk vh)),
    hdisj', hP'gh⟩

lemma isIndecomposablePoly_of_two_block_specializations {σ σ₀ σ₁ ι : Type*}
    [DecidableEq ι] (blk : σ → ι) (blk₀ : σ₀ → ι) (blk₁ : σ₁ → ι)
    (i₀ i₁ i₂ : ι) (hi₀₁ : i₀ ≠ i₁) (hi₂₀ : i₂ ≠ i₀) (hi₂₁ : i₂ ≠ i₁)
    (hblk₀_ne : ∀ v', blk₀ v' ≠ i₀) (hblk₁_ne : ∀ v', blk₁ v' ≠ i₁)
    (P : MvPolynomial σ ℂ)
    (hP_homog : ∀ i : ι, P.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 1)
    (P₀ : MvPolynomial σ₀ ℂ) (φ₀ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ₀ ℂ)
    (hφ₀P : φ₀ P = P₀) (hP₀0 : P₀ ≠ 0) (hP₀_indec : IsIndecomposablePoly P₀)
    (hφ₀_var : ∀ v : σ, ∀ i : ι, i ≠ i₀ →
      (φ₀ (MvPolynomial.X v)).IsWeightedHomogeneous
        (fun v' ↦ if blk₀ v' = i then 1 else 0) (if blk v = i then 1 else 0))
    (P₁ : MvPolynomial σ₁ ℂ) (φ₁ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ₁ ℂ)
    (hφ₁P : φ₁ P = P₁) (hP₁0 : P₁ ≠ 0) (hP₁_indec : IsIndecomposablePoly P₁)
    (hφ₁_var : ∀ v : σ, ∀ i : ι, i ≠ i₁ →
      (φ₁ (MvPolynomial.X v)).IsWeightedHomogeneous
        (fun v' ↦ if blk₁ v' = i then 1 else 0) (if blk v = i then 1 else 0)) :
    IsIndecomposablePoly P := by
  rintro ⟨g, h, hg, hh, _, hgh⟩
  have hP0 : g * h ≠ 0 := fun h0 ↦ hP₀0 (by rw [← hφ₀P, hgh, h0, map_zero])
  have hdeg : ∀ i : ι, ∃ dgi dhi : ℕ, dgi + dhi = 1 ∧
      g.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) dgi ∧
      h.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) dhi :=
    fun i ↦ isWeightedHomogeneous_mul_factors hP0 (hgh ▸ hP_homog i)
  choose dg dh hsum hwg hwh using hdeg
  have hstep : ∀ (u w : MvPolynomial σ ℂ) (du dw : ι → ℕ),
      g * h = u * w →
      (∀ i, du i + dw i = 1) →
      (∀ i, u.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) (du i)) →
      (∀ i, w.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) (dw i)) →
      ¬ IsConstPoly u → ¬ IsConstPoly w →
      IsConstPoly (φ₀ u) → False := by
    intro u w du dw huw hdsum hwu hww hu_nc hw_nc hφ₀u_c
    have hP₀uw : P₀ = φ₀ u * φ₀ w := by rw [← hφ₀P, hgh, huw, map_mul]
    have hφ₀u0 : φ₀ u ≠ 0 := fun h0 ↦ hP₀0 (by rw [hP₀uw, h0, zero_mul])
    have hdu0 : ∀ i : ι, i ≠ i₀ → du i = 0 := by
      intro i hi
      by_contra hne
      have h1 : du i = 1 := by have := hdsum i; omega
      exact not_isConstPoly_of_isWeightedHomogeneous_one hφ₀u0
        (map_isWeightedHomogeneous φ₀ (fun v ↦ hφ₀_var v i hi) (h1 ▸ hwu i)) hφ₀u_c
    obtain ⟨vu, hvu⟩ := Finset.nonempty_iff_ne_empty.mpr hu_nc
    have hdu_i₀ : du i₀ = 1 := by
      have hpos : du (blk vu) = 1 := by
        have := hdsum (blk vu)
        by_contra hne
        exact notMem_vars_of_isWeightedHomogeneous_zero
          ((by omega : du (blk vu) = 0) ▸ hwu (blk vu)) rfl hvu
      by_cases hblk : blk vu = i₀
      · exact hblk ▸ hpos
      · exact False.elim (by have := hdu0 (blk vu) hblk; omega)
    have hdw_i₂ : dw i₂ = 1 := by have := hdsum i₂; have := hdu0 i₂ hi₂₀; omega
    have hP₁uw : P₁ = φ₁ u * φ₁ w := by rw [← hφ₁P, hgh, huw, map_mul]
    have hφ₁u0 : φ₁ u ≠ 0 := fun h0 ↦ hP₁0 (by rw [hP₁uw, h0, zero_mul])
    have hφ₁w0 : φ₁ w ≠ 0 := fun h0 ↦ hP₁0 (by rw [hP₁uw, h0, mul_zero])
    have hwu₁ : ∀ i : ι, i ≠ i₁ →
        (φ₁ u).IsWeightedHomogeneous (fun v' ↦ if blk₁ v' = i then 1 else 0) (du i) :=
      fun i hi ↦ map_isWeightedHomogeneous φ₁ (fun v ↦ hφ₁_var v i hi) (hwu i)
    have hww₁ : ∀ i : ι, i ≠ i₁ →
        (φ₁ w).IsWeightedHomogeneous (fun v' ↦ if blk₁ v' = i then 1 else 0) (dw i) :=
      fun i hi ↦ map_isWeightedHomogeneous φ₁ (fun v ↦ hφ₁_var v i hi) (hww i)
    have hdisj₁ : Disjoint (φ₁ u).vars (φ₁ w).vars := by
      rw [Finset.disjoint_left]
      intro v' hv'u hv'w
      have hs := hdsum (blk₁ v')
      have hbi₁ := hblk₁_ne v'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : du (blk₁ v') ≤ 1) with h0 | h1
      · exact notMem_vars_of_isWeightedHomogeneous_zero (h0 ▸ hwu₁ (blk₁ v') hbi₁) rfl hv'u
      · exact notMem_vars_of_isWeightedHomogeneous_zero
          ((by omega : dw (blk₁ v') = 0) ▸ hww₁ (blk₁ v') hbi₁) rfl hv'w
    exact hP₁_indec ⟨φ₁ u, φ₁ w,
      not_isConstPoly_of_isWeightedHomogeneous_one hφ₁u0 (hdu_i₀ ▸ hwu₁ i₀ hi₀₁),
      not_isConstPoly_of_isWeightedHomogeneous_one hφ₁w0 (hdw_i₂ ▸ hww₁ i₂ hi₂₁),
      hdisj₁, hP₁uw⟩
  have hP₀gh : P₀ = φ₀ g * φ₀ h := by rw [← hφ₀P, hgh, map_mul]
  have hg₀0 : φ₀ g ≠ 0 := fun h0 ↦ hP₀0 (by rw [hP₀gh, h0, zero_mul])
  have hh₀0 : φ₀ h ≠ 0 := fun h0 ↦ hP₀0 (by rw [hP₀gh, h0, mul_zero])
  have hdisj₀ : Disjoint (φ₀ g).vars (φ₀ h).vars := by
    rw [Finset.disjoint_left]
    intro v' hv'g hv'h
    have hs := hsum (blk₀ v')
    have hbi₀ := hblk₀_ne v'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : dg (blk₀ v') ≤ 1) with h0 | h1
    · exact notMem_vars_of_isWeightedHomogeneous_zero
        (h0 ▸ map_isWeightedHomogeneous φ₀ (fun v ↦ hφ₀_var v (blk₀ v') hbi₀) (hwg (blk₀ v')))
        rfl hv'g
    · exact notMem_vars_of_isWeightedHomogeneous_zero
        ((by omega : dh (blk₀ v') = 0) ▸
          map_isWeightedHomogeneous φ₀ (fun v ↦ hφ₀_var v (blk₀ v') hbi₀) (hwh (blk₀ v')))
        rfl hv'h
  by_cases hc_g : IsConstPoly (φ₀ g)
  · exact hstep g h dg dh rfl hsum hwg hwh hg hh hc_g
  · by_cases hc_h : IsConstPoly (φ₀ h)
    · exact hstep h g dh dg (mul_comm g h) (fun i ↦ add_comm (dg i) (dh i) ▸ hsum i)
        hwh hwg hh hg hc_h
    · exact hP₀_indec ⟨φ₀ g, φ₀ h, hc_g, hc_h, hdisj₀, hP₀gh⟩

lemma exists_one_two_three_linear_ne_zero {a₀ a₁ b₀ b₁ : ℂ}
    (ha : a₁ ≠ 0) (hb : b₀ ≠ 0 ∨ b₁ ≠ 0) :
    ∃ r ∈ ({1, 2, 3} : Finset ℂ), a₀ + r * a₁ ≠ 0 ∧ b₀ + r * b₁ ≠ 0 := by
  by_contra! h
  rcases eq_or_ne b₁ 0 with rfl | hb₁
  · have hb₀ : b₀ ≠ 0 := hb.resolve_right (not_not.mpr rfl)
    have ha1 : a₀ + 1 * a₁ = 0 := by
      by_contra ha1'
      exact absurd (by simpa using h 1 (by simp) ha1') hb₀
    have ha2 : a₀ + 2 * a₁ = 0 := by
      by_contra ha2'
      exact absurd (by simpa using h 2 (by simp) ha2') hb₀
    apply ha; linear_combination ha2 - ha1
  · have h' : ∀ r ∈ ({1, 2, 3} : Finset ℂ), a₀ + r * a₁ = 0 ∨ b₀ + r * b₁ = 0 := fun r hr ↦ by
      by_cases ha' : a₀ + r * a₁ = 0
      · exact Or.inl ha'
      · exact Or.inr (h r hr ha')
    rcases h' 1 (by simp) with h1a | h1b <;>
      rcases h' 2 (by simp) with h2a | h2b <;>
      rcases h' 3 (by simp) with h3a | h3b
    · apply ha; linear_combination h2a - h1a
    · apply ha; linear_combination h2a - h1a
    · apply ha; linear_combination (h3a - h1a) / 2
    · apply hb₁; linear_combination h3b - h2b
    · apply ha; linear_combination h3a - h2a
    · apply hb₁; linear_combination (h3b - h1b) / 2
    · apply hb₁; linear_combination h2b - h1b
    · apply hb₁; linear_combination h2b - h1b

lemma coeff_bilinear_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℂ) (a₀ : α) (b₀ : β) :
    (∑ a, ∑ b, MvPolynomial.C (M a b) * MvPolynomial.X (Sum.inl a) *
      MvPolynomial.X (Sum.inr b)).coeff
        (Finsupp.single (Sum.inl a₀) 1 + Finsupp.single (Sum.inr b₀) 1) = M a₀ b₀ := by
  classical
  have hterm : ∀ a b, MvPolynomial.C (M a b) * MvPolynomial.X (Sum.inl a) *
      MvPolynomial.X (Sum.inr b) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1)
        (M a b) := by
    intro a b
    simp only [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial]
  simp_rw [hterm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single a₀ _ (by simp)]
  · rw [Finset.sum_eq_single b₀ _ (by simp)]
    · simp
    · intro b _ hb
      split_ifs with heq
      · have := congrArg (fun f : α ⊕ β →₀ ℕ ↦ f (Sum.inr b)) heq
        simp [hb] at this
      · rfl
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with heq
    · have := congrArg (fun f : α ⊕ β →₀ ℕ ↦ f (Sum.inl a)) heq
      simp [ha] at this
    · rfl

lemma exists_bilinear_three_ne_zero {α β : Type*} [Fintype α] [Fintype β]
    (A B C : α → β → ℂ)
    (hA : ∃ a b, A a b ≠ 0) (hB : ∃ a b, B a b ≠ 0) (hC : ∃ a b, C a b ≠ 0) :
    ∃ (x : α → ℂ) (y : β → ℂ),
      (∑ a, ∑ b, A a b * x a * y b) ≠ 0 ∧
      (∑ a, ∑ b, B a b * x a * y b) ≠ 0 ∧
      (∑ a, ∑ b, C a b * x a * y b) ≠ 0 := by
  classical
  let poly : (α → β → ℂ) → MvPolynomial (α ⊕ β) ℂ := fun M ↦
    ∑ a, ∑ b, MvPolynomial.C (M a b) * MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)
  have hne : ∀ M : α → β → ℂ, (∃ a b, M a b ≠ 0) → poly M ≠ 0 := by
    rintro M ⟨a₀, b₀, hab⟩ h0
    have hcoeff := congrArg
      (fun p : MvPolynomial (α ⊕ β) ℂ ↦
        p.coeff (Finsupp.single (Sum.inl a₀) 1 + Finsupp.single (Sum.inr b₀) 1)) h0
    rw [coeff_bilinear_sum] at hcoeff
    exact hab (by simpa using hcoeff)
  have hprod : poly A * poly B * poly C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hne A hA) (hne B hB)) (hne C hC)
  have hex : ∃ z : α ⊕ β → ℂ, MvPolynomial.eval z (poly A * poly B * poly C) ≠ 0 := by
    by_contra! hz
    exact hprod (MvPolynomial.funext fun z ↦ by simpa using hz z)
  obtain ⟨z, hz⟩ := hex
  simp only [map_mul, mul_ne_zero_iff] at hz
  have heval : ∀ M : α → β → ℂ, MvPolynomial.eval z (poly M) =
      ∑ a, ∑ b, M a b * z (Sum.inl a) * z (Sum.inr b) := fun M ↦ by simp [poly]
  exact ⟨fun a ↦ z (Sum.inl a), fun b ↦ z (Sum.inr b),
    heval A ▸ hz.1.1, heval B ▸ hz.1.2, heval C ▸ hz.2⟩

/-- Equivalence identifying `(Fin k₁ → Bool) × (Fin k₂ → Bool)` with `Fin (k₁ + k₂) → Bool`
via `Fin.append`. -/
def piFinAddEquiv (k₁ k₂ : ℕ) :
    (Fin k₁ → Bool) × (Fin k₂ → Bool) ≃ (Fin (k₁ + k₂) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun s := (fun i ↦ s (Fin.castAdd k₂ i), fun j ↦ s (Fin.natAdd k₁ j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv s := by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp [Fin.append_left]
    · simp [Fin.append_right]

lemma piFinAddEquiv_true (k₁ k₂ : ℕ) :
    piFinAddEquiv k₁ k₂ (fun _ ↦ true, fun _ ↦ true) = (fun _ ↦ true) := by
  ext idx
  refine Fin.addCases (fun i ↦ by simp [piFinAddEquiv, Fin.append_left])
    (fun j ↦ by simp [piFinAddEquiv, Fin.append_right]) idx

lemma sum_piFinAdd {M : Type*} [AddCommMonoid M] (k₁ k₂ : ℕ)
    (f : (Fin (k₁ + k₂) → Bool) → M) :
    (∑ s : Fin (k₁ + k₂) → Bool, f s) =
      ∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool, f (Fin.append s₁ s₂) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (piFinAddEquiv k₁ k₂) _ _ fun _ ↦ rfl).symm

lemma isMultilinearPoly_C_mul_X {σ F : Type*} [CommSemiring F] (c : F) (v : σ) :
    IsMultilinearPoly (MvPolynomial.C c * MvPolynomial.X v) :=
  isMultilinearPoly_mul_of_disjoint_vars (fun _ ↦ by simp) (isMultilinearPoly_X v) (by simp)

lemma isMultilinearPoly_C_mul_X_mul_X {σ F : Type*} [CommSemiring F] (c : F)
    {u v : σ} (huv : u ≠ v) :
    IsMultilinearPoly (MvPolynomial.C c * MvPolynomial.X u * MvPolynomial.X v) := by
  classical
  rcases subsingleton_or_nontrivial F with _ | _
  · have h0 : (MvPolynomial.C c * MvPolynomial.X u * MvPolynomial.X v : MvPolynomial σ F) = 0 :=
      Subsingleton.elim _ _
    rw [h0]
    simp [isMultilinearPoly_def]
  refine isMultilinearPoly_mul_of_disjoint_vars (isMultilinearPoly_C_mul_X c u)
    (isMultilinearPoly_X v) ?_
  have hsub : (MvPolynomial.C c * MvPolynomial.X u).vars ⊆ {u} :=
    (MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset (MvPolynomial.vars_C.le.trans (Finset.empty_subset _))
        MvPolynomial.vars_X.le)
  exact Finset.disjoint_of_subset_left hsub
    (Finset.disjoint_of_subset_right MvPolynomial.vars_X.le (Finset.disjoint_singleton.mpr huv))

lemma vars_sum_image_subset {σ ι F : Type*} [CommSemiring F] [DecidableEq σ]
    (s : Finset ι) (g : ι → σ) (f : ι → MvPolynomial σ F)
    (hf : ∀ k ∈ s, (f k).vars ⊆ {g k}) :
    (∑ k ∈ s, f k).vars ⊆ s.image g := by
  intro v hv
  obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset s f hv)
  exact Finset.mem_image.mpr ⟨k, hk, (Finset.mem_singleton.mp (hf k hk hvk)).symm⟩

lemma vars_C_mul_X_le {σ : Type*} (c : ℂ) (x : σ) :
    (MvPolynomial.C c * MvPolynomial.X x).vars ⊆ {x} := by
  classical
  exact (MvPolynomial.vars_mul _ _).trans
    (Finset.union_subset (MvPolynomial.vars_C.le.trans (Finset.empty_subset _))
      MvPolynomial.vars_X.le)

lemma vars_C_mul_X_mul_X_le {σ : Type*} [DecidableEq σ] (c : ℂ) (x y : σ) :
    (MvPolynomial.C c * MvPolynomial.X x * MvPolynomial.X y).vars ⊆ {x, y} :=
  (MvPolynomial.vars_mul _ _).trans
    (Finset.union_subset
      ((vars_C_mul_X_le c x).trans
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {y})))
      (MvPolynomial.vars_X.le.trans
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))))

end BlockHelpers

end Papers.arxiv_2504_06433
