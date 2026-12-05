module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Topkara and A. Muhammed Uludağ,
   "Equivariant Modular Functions and Quantizations of Continued Fractions",
   arXiv:2509.06036 (v1), https://arxiv.org/abs/2509.06036.
   Copyright (c) 2025 Mustafa Topkara and A. Muhammed Uludağ, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2509_06036.Specializations

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cyclotomic Kernels and Finite / Solvable Specialization Quotients

Formalization of Section 4 (`arXiv:2509.06036v1`, lines 1205–1218):
Proposition 4.2 (`\label{prop:cyclotome}`, the cyclotomic kernel characterization of `T_r^m`),
the `S₃` isomorphism at `r = -1`, finiteness of `PSL₂(ℤ, q = exp(2πi / k))` for `2 ≤ k ≤ 5`
(`k ∈ {2, 3, 4, 5}`, corresponding to the finite spherical triangle groups `S₃`, `A₄`, `S₄`, `A₅`),
and solvability at `k = 6` (`q = ω`).

## Main declarations

* `ModularGroup.specT_pow`, `ModularGroup.specT_pow_smul_coe`,
  `ModularGroup.specT_pow_eq_one_iff`, `ModularGroup.specT_zpow_eq_one_iff`,
  `ModularGroup.mgoSpecPSLRep_pslT_pow_eq_one_iff`,
  `ModularGroup.conjSpecPSLRepPlus_pslT_pow_eq_one_iff`,
  `ModularGroup.conjSpecPSLRepMinus_pslT_pow_eq_one_iff`: Proposition 4.2 (`prop:cyclotome`).
* `ModularGroup.mgoSpecPSLImageNegOneEquivPerm`,
  `ModularGroup.conjSpecPSLPlusImageNegOneEquivPerm`,
  `ModularGroup.conjSpecPSLMinusImageNegOneEquivPerm`: `PSL₂(ℤ, q = -1) ≃* Equiv.Perm (Fin 3)`
  and `PSL₂^±(ℤ, q = -1) ≃* Equiv.Perm (Fin 3)` (`line 1217`).
* `ModularGroup.finite_mgoSpecPSLImage_exp_two_pi_mul_I_div` and
  `ModularGroup.isSolvable_mgoSpecPSLImage_sixthRootOmega`: finiteness of
  `PSL₂(ℤ, q = exp(2πi / k))` for `2 ≤ k ≤ 5` (`k ∈ {2, 3, 4, 5}`) and solvability at
  `k = 6` (`line 1218`).

## Source correspondence

* `arXiv:2509.06036v1`, Section 4, Proposition 4.2 (`prop:cyclotome`, lines 1205–1215):
  `ModularGroup.specT_pow_eq_one_iff`, `ModularGroup.mgoSpecPSLRep_pslT_pow_eq_one_iff`,
  `ModularGroup.conjSpecPSLRepPlus_pslT_pow_eq_one_iff`,
  `ModularGroup.conjSpecPSLRepMinus_pslT_pow_eq_one_iff`.
* `arXiv:2509.06036v1`, Section 4 (`lines 1216–1218`):
  `ModularGroup.mgoSpecPSLImageNegOneEquivPerm`,
  `ModularGroup.finite_mgoSpecPSLImage_exp_two_pi_mul_I_div`,
  `ModularGroup.isSolvable_mgoSpecPSLImage_sixthRootOmega`.
-/

public section

open OnePoint
open scoped MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.Matrix.ProjGenLinGroup (mkFinTwo mkFinTwo_def mkFinTwo_mul
  mkFinTwo_inv mkFinTwo_eq_mkFinTwo_iff mkFinTwo_smul_coe)
open ModularGroup.QuantAux

namespace ModularGroup

private lemma mkFinTwo_eq_one_iff {a b c d : ℂ} (h : IsUnit (a * d - b * c)) :
    mkFinTwo a b c d h = 1 ↔ b = 0 ∧ c = 0 ∧ a = d := by
  have h1 : (1 : PGL(2, ℂ)) = mkFinTwo 1 0 0 1 (by simp) := by
    rw [mkFinTwo_def, eq_comm, _root_.Matrix.ProjGenLinGroup.mk_eq_one]
    have hgl : Papers.arxiv_2509_06036.Matrix.GeneralLinearGroup.mkFinTwo 1 0 0 1 (by simp) =
        (1 : GL (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hgl]
    exact Subgroup.one_mem (Subgroup.center (GL (Fin 2) ℂ))
  rw [h1, mkFinTwo_eq_mkFinTwo_iff]
  constructor
  · rintro ⟨u, ha, hb, hc, hd⟩
    have hu : (u : ℂ) ≠ 0 := u.ne_zero
    exact ⟨(mul_eq_zero.mp hb).resolve_right hu,
      (mul_eq_zero.mp hc).resolve_right hu,
      mul_right_cancel₀ hu (ha.trans hd.symm)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have ha : a ≠ 0 := by simpa using h.ne_zero
    refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha), ?_, by simp, by simp, ?_⟩ <;>
      simp [mul_inv_cancel₀ ha]

/-! ### 1. Proposition 4.2: cyclotomic kernel of `T_r^m` (lines 1205–1215) -/

/-- Matrix representation of `(specT r hr) ^ m` for `m : ℕ`. -/
theorem specT_pow {r : ℂ} (hr : r ≠ 0) (m : ℕ) :
    (specT r hr) ^ m =
      mkFinTwo (r ^ m) (∑ i ∈ Finset.range m, r ^ i) 0 1
        (by simpa using pow_ne_zero m hr) := by
  induction m with
  | zero =>
    rw [pow_zero, eq_comm, mkFinTwo_eq_one_iff]
    simp
  | succ m ih =>
    rw [pow_succ', ih, specT_def, mkFinTwo_mul, mkFinTwo_eq_mkFinTwo_iff]
    refine ⟨1, ?_, ?_, ?_, ?_⟩
    · simp [pow_succ']
    · simp only [Units.val_one, mul_one, Finset.sum_range_succ', pow_succ',
        ← Finset.mul_sum, pow_zero]
    · simp
    · simp

/-- Explicit Möbius formula `T_r^m(x) = r^m x + (1 - r^m) / (1 - r)` for `r ≠ 1`
(`arXiv:2509.06036v1`, line 1213). -/
theorem specT_pow_smul_coe {r : ℂ} (hr : r ≠ 0) (hr1 : r ≠ 1) (m : ℕ) (x : ℂ) :
    ((specT r hr) ^ m) • (x : OnePoint ℂ) =
      (((r ^ m * x + (1 - r ^ m) / (1 - r) : ℂ) : OnePoint ℂ)) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  have hgeom : ∑ i ∈ Finset.range m, r ^ i = (1 - r ^ m) / (1 - r) := by
    apply eq_div_of_mul_eq h1r
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [specT_pow, mkFinTwo_smul_coe]
  simp [hgeom]

/-- Proposition 4.2 (`prop:cyclotome`, `ℕ`-exponent form, `arXiv:2509.06036v1`, lines 1205–1215):
for `r ≠ 0` and `m ≠ 0`, `(specT r hr) ^ m = 1 ↔ r ≠ 1 ∧ r ^ m = 1`. -/
theorem specT_pow_eq_one_iff {r : ℂ} (hr : r ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    (specT r hr) ^ m = 1 ↔ r ≠ 1 ∧ r ^ m = 1 := by
  by_cases hr1 : r = 1
  · subst hr1
    rw [specT_pow]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ne_eq,
      not_true_eq_false, false_and, iff_false]
    intro h1
    rw [mkFinTwo_eq_one_iff] at h1
    have hm0 : (m : ℂ) = 0 := h1.1
    exact hm (Nat.cast_eq_zero.mp hm0)
  · have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have hgeom : (1 - r) * (∑ i ∈ Finset.range m, r ^ i) = 1 - r ^ m := by
      clear hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    rw [specT_pow, mkFinTwo_eq_one_iff]
    simp only [ne_eq, hr1, not_false_eq_true, true_and]
    constructor
    · rintro ⟨hsum0, _⟩
      have h0 : 1 - r ^ m = 0 := by rw [← hgeom, hsum0, mul_zero]
      exact (sub_eq_zero.mp h0).symm
    · intro hrm
      have hsum0 : ∑ i ∈ Finset.range m, r ^ i = 0 := by
        apply (mul_eq_zero.mp (hgeom.trans (sub_eq_zero.mpr hrm.symm))).resolve_left h1r
      exact ⟨hsum0, hrm⟩

/-- Proposition 4.2 (`ℤ`-exponent form): for `r ≠ 0` and `m ≠ 0`,
`(specT r hr) ^ m = 1 ↔ r ≠ 1 ∧ r ^ m = 1`. -/
theorem specT_zpow_eq_one_iff {r : ℂ} (hr : r ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    (specT r hr) ^ m = 1 ↔ r ≠ 1 ∧ r ^ m = 1 := by
  cases m with
  | ofNat n =>
    have hn : n ≠ 0 := Int.ofNat_ne_zero.mp hm
    simpa using specT_pow_eq_one_iff hr hn
  | negSucc n =>
    rw [zpow_negSucc, inv_eq_one, zpow_negSucc, inv_eq_one]
    exact specT_pow_eq_one_iff hr (Nat.succ_ne_zero n)

/-- Proposition 4.2 for `Ψ_r`: `mgoSpecPSLRep r hr (pslT ^ m) = 1 ↔ r ≠ 1 ∧ r ^ m = 1` (`m ≠ 0`). -/
theorem mgoSpecPSLRep_pslT_pow_eq_one_iff {r : ℂ} (hr : r ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    mgoSpecPSLRep r hr (pslT ^ m) = 1 ↔ r ≠ 1 ∧ r ^ m = 1 := by
  rw [map_pow, mgoSpecPSLRep_pslT, specT_pow_eq_one_iff hr hm]

/-- Proposition 4.2 for `Ψ_r^+`: `conjSpecPSLRepPlus r hr (pslT ^ m) = 1 ↔ r ≠ 1 ∧ r ^ m = 1`
(`m ≠ 0`). -/
theorem conjSpecPSLRepPlus_pslT_pow_eq_one_iff {r : ℂ} (hr : r ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    conjSpecPSLRepPlus r hr (pslT ^ m) = 1 ↔ r ≠ 1 ∧ r ^ m = 1 := by
  rw [map_pow, conjSpecPSLRepPlus_pslT, specT_pow_eq_one_iff hr hm]

/-- Proposition 4.2 for `Ψ_r^-`: `conjSpecPSLRepMinus r hr (pslT ^ m) = 1 ↔ r ≠ 1 ∧ r ^ m = 1`
(`m ≠ 0`). -/
theorem conjSpecPSLRepMinus_pslT_pow_eq_one_iff {r : ℂ} (hr : r ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    conjSpecPSLRepMinus r hr (pslT ^ m) = 1 ↔ r ≠ 1 ∧ r ^ m = 1 := by
  rw [map_pow, conjSpecPSLRepMinus_pslT, specT_pow_eq_one_iff hr hm]

/-! ### 2. `r = -1`: isomorphism with the symmetric group `S₃` (line 1217) -/

private noncomputable def negOnePermToPGLVal (σ : Equiv.Perm (Fin 3)) : PGL(2, ℂ) :=
  if σ = 1 then 1
  else if σ = Equiv.swap 0 1 then mkFinTwo (-1) 1 0 1 (by norm_num)
  else if σ = Equiv.swap 1 2 then mkFinTwo 0 1 1 0 (by norm_num)
  else if σ = Equiv.swap 1 2 * Equiv.swap 0 1 then mkFinTwo 0 1 (-1) 1 (by norm_num)
  else if σ = Equiv.swap 0 1 * Equiv.swap 1 2 then mkFinTwo 1 (-1) 1 0 (by norm_num)
  else mkFinTwo (-1) 0 (-1) 1 (by norm_num)

private lemma perm_fin3_eq_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert σ
  decide

private lemma negOnePermToPGLVal_one : negOnePermToPGLVal 1 = 1 := by
  simp [negOnePermToPGLVal]

private lemma negOnePermToPGLVal_swap01 :
    negOnePermToPGLVal (Equiv.swap 0 1) = mkFinTwo (-1) 1 0 1 (by norm_num) := by
  simp only [negOnePermToPGLVal]
  split_ifs <;> first | exfalso; revert ‹_›; decide | rfl

private lemma negOnePermToPGLVal_swap12 :
    negOnePermToPGLVal (Equiv.swap 1 2) = mkFinTwo 0 1 1 0 (by norm_num) := by
  simp only [negOnePermToPGLVal]
  split_ifs <;> first | exfalso; revert ‹_›; decide | rfl

private lemma negOnePermToPGLVal_cycle1 :
    negOnePermToPGLVal (Equiv.swap 1 2 * Equiv.swap 0 1) =
      mkFinTwo 0 1 (-1) 1 (by norm_num) := by
  simp only [negOnePermToPGLVal]
  split_ifs <;> first | exfalso; revert ‹_›; decide | rfl

private lemma negOnePermToPGLVal_cycle2 :
    negOnePermToPGLVal (Equiv.swap 0 1 * Equiv.swap 1 2) =
      mkFinTwo 1 (-1) 1 0 (by norm_num) := by
  simp only [negOnePermToPGLVal]
  split_ifs <;> first | exfalso; revert ‹_›; decide | rfl

private lemma negOnePermToPGLVal_longest :
    negOnePermToPGLVal (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) =
      mkFinTwo (-1) 0 (-1) 1 (by norm_num) := by
  simp only [negOnePermToPGLVal]
  split_ifs <;> first | exfalso; revert ‹_›; decide | rfl

private lemma negOnePermToPGLVal_mul (a b : Equiv.Perm (Fin 3)) :
    negOnePermToPGLVal (a * b) = negOnePermToPGLVal a * negOnePermToPGLVal b := by
  let p0 : Equiv.Perm (Fin 3) := 1
  let p1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1
  have ha : a = p0 ∨ a = p1 ∨ a = p2 ∨ a = p3 ∨ a = p4 ∨ a = p5 := perm_fin3_eq_cases a
  have hb : b = p0 ∨ b = p1 ∨ b = p2 ∨ b = p3 ∨ b = p4 ∨ b = p5 := perm_fin3_eq_cases b
  have hclosed (x y : Equiv.Perm (Fin 3))
      (hx : x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 ∨ x = p5)
      (hy : y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3 ∨ y = p4 ∨ y = p5) :
      x * y = p0 ∨ x * y = p1 ∨ x * y = p2 ∨ x * y = p3 ∨ x * y = p4 ∨ x * y = p5 := by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [p0, p1, p2, p3, p4, p5] <;>
      decide
  have hab := hclosed a b ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hab with h | h | h | h | h | h <;>
    first
    | (exfalso; dsimp only [p0, p1, p2, p3, p4, p5] at h; exact absurd h (by decide))
    | (rw [h]
       dsimp only [p0, p1, p2, p3, p4, p5]
       simp only [negOnePermToPGLVal_one, negOnePermToPGLVal_swap01, negOnePermToPGLVal_swap12,
         negOnePermToPGLVal_cycle1, negOnePermToPGLVal_cycle2, negOnePermToPGLVal_longest]
       first
       | simp only [mul_one, one_mul]
       | (rw [mkFinTwo_mul]
          first
          | (rw [eq_comm, mkFinTwo_eq_one_iff]; norm_num)
          | (rw [mkFinTwo_eq_mkFinTwo_iff]
             first
             | solve | refine ⟨1, ?_⟩; simp; repeat constructor <;> ring
             | solve | refine ⟨-1, ?_⟩; simp)))

private noncomputable def negOnePermToPGL : Equiv.Perm (Fin 3) →* PGL(2, ℂ) where
  toFun := negOnePermToPGLVal
  map_one' := negOnePermToPGLVal_one
  map_mul' := negOnePermToPGLVal_mul

private lemma negOnePermToPGLVal_eq_one_iff (σ : Equiv.Perm (Fin 3)) :
    negOnePermToPGLVal σ = 1 ↔ σ = 1 := by
  rcases perm_fin3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [negOnePermToPGLVal_one]
  all_goals
    simp only [negOnePermToPGLVal]
    split_ifs <;>
      first
      | exfalso; revert ‹_›; decide
      | (rw [mkFinTwo_eq_one_iff]
         exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩)

private lemma negOnePermToPGL_injective : Function.Injective negOnePermToPGL := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  exact (negOnePermToPGLVal_eq_one_iff σ).mp hσ

private lemma negOnePermToPGL_range_eq :
    negOnePermToPGL.range = mgoSpecPSLImage (-1) (by norm_num) := by
  have hT_eq : negOnePermToPGL (Equiv.swap 0 1) = specT (-1) (by norm_num) := by
    rw [negOnePermToPGL, MonoidHom.coe_mk, OneHom.coe_mk, negOnePermToPGLVal_swap01, specT_def]
  have hS_eq : negOnePermToPGL (Equiv.swap 1 2) = specS (-1) (by norm_num) := by
    rw [negOnePermToPGL, MonoidHom.coe_mk, OneHom.coe_mk, negOnePermToPGLVal_swap12, specS_def,
      mkFinTwo_eq_mkFinTwo_iff]
    use -1
    simp
  rw [mgoSpecPSLImage_eq_closure]
  have hS_mem : specS (-1) (by norm_num) ∈
      Subgroup.closure ({specS (-1) (by norm_num), specT (-1) (by norm_num)} : Set PGL(2, ℂ)) :=
    Subgroup.subset_closure (by simp)
  have hT_mem : specT (-1) (by norm_num) ∈
      Subgroup.closure ({specS (-1) (by norm_num), specT (-1) (by norm_num)} : Set PGL(2, ℂ)) :=
    Subgroup.subset_closure (by simp)
  apply le_antisymm
  · rintro _ ⟨σ, rfl⟩
    rcases perm_fin3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · rw [hT_eq]; exact hT_mem
    · rw [hS_eq]; exact hS_mem
    · rw [map_mul, hS_eq, hT_eq]; exact Subgroup.mul_mem _ hS_mem hT_mem
    · rw [map_mul, hT_eq, hS_eq]; exact Subgroup.mul_mem _ hT_mem hS_mem
    · rw [map_mul, map_mul, hT_eq, hS_eq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hT_mem hS_mem) hT_mem
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨Equiv.swap 1 2, hS_eq⟩
    · exact ⟨Equiv.swap 0 1, hT_eq⟩

/-- At `q = -1`, `PSL₂(ℤ, q = -1)` is isomorphic to the symmetric group `S₃` (`Equiv.Perm (Fin 3)`)
(`arXiv:2509.06036v1`, line 1217). -/
noncomputable def mgoSpecPSLImageNegOneEquivPerm :
    mgoSpecPSLImage (-1) (by norm_num) ≃* Equiv.Perm (Fin 3) :=
  ((MulEquiv.subgroupCongr negOnePermToPGL_range_eq.symm).trans
    (MulEquiv.ofBijective negOnePermToPGL.rangeRestrict
      ⟨fun _ _ h ↦ negOnePermToPGL_injective (congrArg Subtype.val h),
        negOnePermToPGL.rangeRestrict_surjective⟩).symm)

private lemma neg_one_ne_sixthRootOmega : (-1 : ℂ) ≠ Complex.sixthRootOmega := fun h ↦ by
  linarith [show Complex.sixthRootOmega.im = 0 by simp [← h], Complex.sixthRootOmega_im_pos]

private lemma neg_one_ne_sixthRootOmega_inv : (-1 : ℂ) ≠ Complex.sixthRootOmega⁻¹ := fun h ↦ by
  linarith [show Complex.sixthRootOmega⁻¹.im = 0 by simp [← h], Complex.sixthRootOmega_inv_im_neg]

private lemma conjSpecPSLPlusImage_eq_map_conj (r : ℂ) (hr : r ≠ 0)
    (hrω : r ≠ Complex.sixthRootOmega) :
    mgoSpecPSLImage r hr =
      (conjSpecPSLPlusImage r hr).map
        (MulAut.conj (specNPlus r hrω) : PGL(2, ℂ) →* PGL(2, ℂ)) := by
  rw [mgoSpecPSLImage_def, conjSpecPSLPlusImage_def, MonoidHom.map_range,
    conj_specNPlus_comp_conjSpecPSLRepPlus hr hrω]

private lemma conjSpecPSLMinusImage_eq_map_conj (r : ℂ) (hr : r ≠ 0)
    (hrωi : r ≠ Complex.sixthRootOmega⁻¹) :
    mgoSpecPSLImage r hr =
      (conjSpecPSLMinusImage r hr).map
        (MulAut.conj (specNMinus r hrωi) : PGL(2, ℂ) →* PGL(2, ℂ)) := by
  rw [mgoSpecPSLImage_def, conjSpecPSLMinusImage_def, MonoidHom.map_range,
    conj_specNMinus_comp_conjSpecPSLRepMinus hr hrωi]

/-- At `q = -1`, `PSL₂^+(ℤ, q = -1)` is isomorphic to `Equiv.Perm (Fin 3)` (`line 1217`). -/
noncomputable def conjSpecPSLPlusImageNegOneEquivPerm :
    conjSpecPSLPlusImage (-1) (by norm_num) ≃* Equiv.Perm (Fin 3) :=
  ((MulAut.conj (specNPlus (-1) neg_one_ne_sixthRootOmega)).subgroupMap
    (conjSpecPSLPlusImage (-1) (by norm_num))).trans
    ((MulEquiv.subgroupCongr
      (conjSpecPSLPlusImage_eq_map_conj (-1) (by norm_num) neg_one_ne_sixthRootOmega).symm).trans
      mgoSpecPSLImageNegOneEquivPerm)

/-- At `q = -1`, `PSL₂^-(ℤ, q = -1)` is isomorphic to `Equiv.Perm (Fin 3)` (`line 1217`). -/
noncomputable def conjSpecPSLMinusImageNegOneEquivPerm :
    conjSpecPSLMinusImage (-1) (by norm_num) ≃* Equiv.Perm (Fin 3) :=
  ((MulAut.conj (specNMinus (-1) neg_one_ne_sixthRootOmega_inv)).subgroupMap
    (conjSpecPSLMinusImage (-1) (by norm_num))).trans
    ((MulEquiv.subgroupCongr
      (conjSpecPSLMinusImage_eq_map_conj (-1) (by norm_num)
        neg_one_ne_sixthRootOmega_inv).symm).trans
      mgoSpecPSLImageNegOneEquivPerm)

/-! ### 3. Finiteness for `k ∈ {2, 3, 4, 5}` and solvability for `k = 6` (line 1218) -/

private lemma finite_closure_of_cosetReps {G : Type*} [Group G] {s t : G} {k : ℕ}
    (hk : 0 < k) (hs : s ^ 2 = 1) (ht : t ^ k = 1) (R : Finset G) (h1R : (1 : G) ∈ R)
    (hR_t : ∀ r ∈ R, ∃ r' ∈ R, ∃ a < k, t * r = r' * t ^ a)
    (hR_s : ∀ r ∈ R, ∃ r' ∈ R, ∃ a < k, s * r = r' * t ^ a) :
    Finite (Subgroup.closure ({s, t} : Set G)) := by
  classical
  let S : Finset G := R.biUnion fun r ↦ (Finset.range k).image fun a ↦ r * t ^ a
  have hmemS (r : G) (hr : r ∈ R) (b : ℕ) : r * t ^ b ∈ S := by
    have hpow : t ^ b = t ^ (b % k) := by
      conv_lhs => rw [← Nat.div_add_mod b k]
      rw [pow_add, pow_mul, ht, one_pow, one_mul]
    rw [hpow]
    exact Finset.mem_biUnion.mpr
      ⟨r, hr, Finset.mem_image.mpr ⟨b % k, Finset.mem_range.mpr (Nat.mod_lt b hk), rfl⟩⟩
  have hmul_t {x : G} (hx : x ∈ S) : t * x ∈ S := by
    rcases Finset.mem_biUnion.mp hx with ⟨r, hrR, hxa⟩
    rcases Finset.mem_image.mp hxa with ⟨a, _, rfl⟩
    obtain ⟨r', hr'R, a', _, htr⟩ := hR_t r hrR
    rw [← mul_assoc, htr, mul_assoc, ← pow_add]
    exact hmemS r' hr'R (a' + a)
  have hmul_s {x : G} (hx : x ∈ S) : s * x ∈ S := by
    rcases Finset.mem_biUnion.mp hx with ⟨r, hrR, hxa⟩
    rcases Finset.mem_image.mp hxa with ⟨a, _, rfl⟩
    obtain ⟨r', hr'R, a', _, hsr⟩ := hR_s r hrR
    rw [← mul_assoc, hsr, mul_assoc, ← pow_add]
    exact hmemS r' hr'R (a' + a)
  have hmul_t_pow (n : ℕ) {x : G} (hx : x ∈ S) : t ^ n * x ∈ S := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact hmul_t ih
  have ht_inv : t⁻¹ = t ^ (k - 1) :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hk, ht])
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [← sq, hs])
  have hcl : ∀ g ∈ Subgroup.closure ({s, t} : Set G),
      (∀ x ∈ S, g * x ∈ S) ∧ (∀ x ∈ S, g⁻¹ * x ∈ S) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact ⟨fun x hx ↦ hmul_s hx, fun x hx ↦ by rw [hs_inv]; exact hmul_s hx⟩
      · exact ⟨fun x hx ↦ hmul_t hx, fun x hx ↦ by rw [ht_inv]; exact hmul_t_pow (k - 1) hx⟩
    | one => exact ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      exact ⟨fun x hx ↦ by rw [mul_assoc]; exact ih₁.1 _ (ih₂.1 x hx),
        fun x hx ↦ by rw [mul_inv_rev, mul_assoc]; exact ih₂.2 _ (ih₁.2 x hx)⟩
    | inv g _ ih =>
      exact ⟨ih.2, fun x hx ↦ by rw [inv_inv]; exact ih.1 x hx⟩
  have hsub : (Subgroup.closure ({s, t} : Set G) : Set G) ⊆ (S : Set G) := by
    intro g hg
    have h1S : (1 : G) ∈ S := by simpa using hmemS 1 h1R 0
    simpa using (hcl g hg).1 1 h1S
  exact Set.Finite.to_subtype (S.finite_toSet.subset hsub)

private lemma mgoSpecPSL_sts_relation {r : ℂ} (hr : r ≠ 0) :
    specS r hr * specT r hr * specS r hr = (specT r hr)⁻¹ * specS r hr * (specT r hr)⁻¹ := by
  have hs2 : specS r hr * specS r hr = 1 := by rw [← sq, specS_sq hr]
  have hts3 : specT r hr * specS r hr * specT r hr * specS r hr * specT r hr * specS r hr = 1 := by
    have h : (specT r hr * specS r hr) ^ 3 = 1 := by
      rw [← mgoSpecPSLRep_pslT, ← mgoSpecPSLRep_pslS, ← map_mul, ← map_pow,
        pslT_mul_pslS_pow_three, map_one]
    rw [pow_three] at h
    simpa [mul_assoc] using h
  have h1 : specT r hr * (specS r hr * specT r hr * specS r hr) =
      specS r hr * (specT r hr)⁻¹ := by
    apply mul_right_cancel (b := specT r hr)
    calc
      specT r hr * (specS r hr * specT r hr * specS r hr) * specT r hr =
          (specT r hr * specS r hr * specT r hr * specS r hr * specT r hr * specS r hr) *
            specS r hr := by
        rw [mul_assoc _ (specS r hr) (specS r hr), hs2, mul_one]; group
      _ = specS r hr := by rw [hts3, one_mul]
      _ = specS r hr * (specT r hr)⁻¹ * specT r hr := by rw [mul_assoc, inv_mul_cancel, mul_one]
  calc
    specS r hr * specT r hr * specS r hr =
        (specT r hr)⁻¹ * (specT r hr * (specS r hr * specT r hr * specS r hr)) := by
      rw [inv_mul_cancel_left]
    _ = (specT r hr)⁻¹ * (specS r hr * (specT r hr)⁻¹) := by rw [h1]
    _ = (specT r hr)⁻¹ * specS r hr * (specT r hr)⁻¹ := by rw [mul_assoc]

private lemma finite_mgoSpecPSLImage_of_pow_three {r : ℂ} (hr : r ≠ 0) (hr1 : r ≠ 1)
    (hr3 : r ^ 3 = 1) : Finite (mgoSpecPSLImage r hr) := by
  classical
  rw [mgoSpecPSLImage_eq_closure]
  set s := specS r hr
  set t := specT r hr
  have hs2 : s ^ 2 = 1 := specS_sq hr
  have ht3 : t ^ 3 = 1 := (specT_pow_eq_one_iff hr (by decide)).mpr ⟨hr1, hr3⟩
  have htinv : t⁻¹ = t ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, ht3])
  have hsts : s * t * s = t ^ 2 * s * t ^ 2 := by
    simpa [s, t, htinv] using mgoSpecPSL_sts_relation hr
  have hs1 : s * s = 1 := by rw [← sq, hs2]
  have ht4 : t ^ 4 = t := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, ht3, one_mul, pow_one]
  have hst2s : s * t ^ 2 * s = t * s * t := by
    calc
      s * t ^ 2 * s = (s * t * s) * (s * t * s) := by
        rw [sq]
        calc
          s * (t * t) * s = s * t * (s * s) * t * s := by rw [hs1]; group
          _ = (s * t * s) * (s * t * s) := by group
      _ = (t ^ 2 * s * t ^ 2) * (t ^ 2 * s * t ^ 2) := by rw [hsts]
      _ = t ^ 2 * s * t ^ 4 * s * t ^ 2 := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; group
      _ = t ^ 2 * (s * t * s) * t ^ 2 := by rw [ht4]; group
      _ = t ^ 2 * (t ^ 2 * s * t ^ 2) * t ^ 2 := by rw [hsts]
      _ = t ^ 4 * s * t ^ 4 := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; group
      _ = t * s * t := by rw [ht4]
  refine finite_closure_of_cosetReps (by decide) hs2 ht3 {1, s, t * s, t ^ 2 * s} (by simp)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, 1, by decide, by simp⟩
    · exact ⟨t * s, by simp, 0, by decide, by simp⟩
    · exact ⟨t ^ 2 * s, by simp, 0, by decide, by simp [sq, mul_assoc]⟩
    · exact ⟨s, by simp, 0, by decide, by
        rw [← mul_assoc, ← pow_succ', ht3, one_mul, pow_zero, mul_one]⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨s, by simp, 0, by decide, by simp⟩
    · exact ⟨1, by simp, 0, by decide, by rw [← sq, hs2, pow_zero, mul_one]⟩
    · exact ⟨t ^ 2 * s, by simp, 2, by decide, by simpa [mul_assoc] using hsts⟩
    · exact ⟨t * s, by simp, 1, by decide, by simpa [mul_assoc] using hst2s⟩

private lemma finite_mgoSpecPSLImage_of_pow_four {r : ℂ} (hr : r ≠ 0) (hr1 : r ≠ 1)
    (hr4 : r ^ 4 = 1) : Finite (mgoSpecPSLImage r hr) := by
  classical
  rw [mgoSpecPSLImage_eq_closure]
  set s := specS r hr
  set t := specT r hr
  have hs2 : s ^ 2 = 1 := specS_sq hr
  have ht4 : t ^ 4 = 1 := (specT_pow_eq_one_iff hr (by decide)).mpr ⟨hr1, hr4⟩
  have htinv : t⁻¹ = t ^ 3 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, ht4])
  have hsts : s * t * s = t ^ 3 * s * t ^ 3 := by
    simpa [s, t, htinv] using mgoSpecPSL_sts_relation hr
  have hst3s : s * t ^ 3 * s = t * s * t := by
    calc
      s * t ^ 3 * s = (t * t ^ 3) * s * t ^ 3 * s := by rw [← pow_succ', ht4, one_mul]
      _ = t * (t ^ 3 * s * t ^ 3) * s := by group
      _ = t * (s * t * s) * s := by rw [hsts]
      _ = t * s * t * (s ^ 2) := by rw [sq]; group
      _ = t * s * t := by rw [hs2, mul_one]
  have htst2s : t * (s * t ^ 2 * s) = (s * t ^ 2 * s) * t ^ 3 := by
    have h33 : t ^ 3 * t ^ 3 = t ^ 4 * t ^ 2 := by rw [← pow_add, ← pow_add]
    calc
      t * (s * t ^ 2 * s) = (t * s * t) * (t * s) := by rw [sq]; group
      _ = (s * t ^ 3 * s) * (t * s) := by rw [hst3s]
      _ = s * (t ^ 3 * t ^ 3) * s * t ^ 3 := by
        calc
          (s * t ^ 3 * s) * (t * s) = s * t ^ 3 * (s * t * s) := by group
          _ = s * t ^ 3 * (t ^ 3 * s * t ^ 3) := by rw [hsts]
          _ = s * (t ^ 3 * t ^ 3) * s * t ^ 3 := by group
      _ = s * (t ^ 4 * t ^ 2) * s * t ^ 3 := by rw [h33]
      _ = (s * t ^ 2 * s) * t ^ 3 := by rw [ht4, one_mul]
  refine finite_closure_of_cosetReps (by decide) hs2 ht4
    {1, s, t * s, t ^ 2 * s, t ^ 3 * s, s * t ^ 2 * s} (by simp)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, 1, by decide, by simp⟩
    · exact ⟨t * s, by simp, 0, by decide, by simp⟩
    · exact ⟨t ^ 2 * s, by simp, 0, by decide, by simp [sq, mul_assoc]⟩
    · exact ⟨t ^ 3 * s, by simp, 0, by decide, by simp [pow_succ', mul_assoc]⟩
    · exact ⟨s, by simp, 0, by decide, by
        rw [← mul_assoc, ← pow_succ', ht4, one_mul, pow_zero, mul_one]⟩
    · exact ⟨s * t ^ 2 * s, by simp, 3, by decide, htst2s⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨s, by simp, 0, by decide, by simp⟩
    · exact ⟨1, by simp, 0, by decide, by rw [← sq, hs2, pow_zero, mul_one]⟩
    · exact ⟨t ^ 3 * s, by simp, 3, by decide, by simpa [mul_assoc] using hsts⟩
    · exact ⟨s * t ^ 2 * s, by simp, 0, by decide, by simp [mul_assoc]⟩
    · exact ⟨t * s, by simp, 1, by decide, by simpa [mul_assoc] using hst3s⟩
    · exact ⟨t ^ 2 * s, by simp, 0, by decide, by
        rw [← mul_assoc, ← mul_assoc, ← sq, hs2, one_mul, pow_zero, mul_one]⟩

private lemma finite_mgoSpecPSLImage_of_pow_five {r : ℂ} (hr : r ≠ 0) (hr1 : r ≠ 1)
    (hr5 : r ^ 5 = 1) : Finite (mgoSpecPSLImage r hr) := by
  classical
  rw [mgoSpecPSLImage_eq_closure]
  set s := specS r hr
  set t := specT r hr
  have hs2 : s ^ 2 = 1 := specS_sq hr
  have ht5 : t ^ 5 = 1 := (specT_pow_eq_one_iff hr (by decide)).mpr ⟨hr1, hr5⟩
  have htinv : t⁻¹ = t ^ 4 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, ht5])
  have hsts : s * t * s = t ^ 4 * s * t ^ 4 := by
    simpa [s, t, htinv] using mgoSpecPSL_sts_relation hr
  have hst4s : s * t ^ 4 * s = t * s * t := by
    calc
      s * t ^ 4 * s = (t * t ^ 4) * s * t ^ 4 * s := by rw [← pow_succ', ht5, one_mul]
      _ = t * (t ^ 4 * s * t ^ 4) * s := by group
      _ = t * (s * t * s) * s := by rw [hsts]
      _ = t * s * t * (s ^ 2) := by rw [sq]; group
      _ = t * s * t := by rw [hs2, mul_one]
  let u : PGL(2, ℂ) := s * t ^ 2 * s
  have h44 : t ^ 4 * t ^ 4 = t ^ 5 * t ^ 3 := by rw [← pow_add, ← pow_add]
  have hs_u : s * u = t ^ 2 * s := by
    dsimp [u]
    rw [← mul_assoc, ← mul_assoc, ← sq, hs2, one_mul]
  have hst3s : s * t ^ 3 * s = t * u * t := by
    calc
      s * t ^ 3 * s = s * (t ^ 5 * t ^ 3) * s := by rw [ht5, one_mul]
      _ = s * (t ^ 4 * t ^ 4) * s := by rw [h44]
      _ = (s * t ^ 4 * s) * (s * t ^ 4 * s) := by
        calc
          s * (t ^ 4 * t ^ 4) * s = s * t ^ 4 * (s ^ 2) * t ^ 4 * s := by rw [hs2]; group
          _ = (s * t ^ 4 * s) * (s * t ^ 4 * s) := by rw [sq]; group
      _ = (t * s * t) * (t * s * t) := by rw [hst4s]
      _ = t * u * t := by dsimp [u]; rw [sq]; group
  have ht5' : t * t ^ 4 = 1 := by rw [← pow_succ', ht5]
  have hs_tu : s * (t * u) = (t ^ 3 * s) * t ^ 4 := by
    calc
      s * (t * u) = s * (t * u) * (t * t ^ 4) := by rw [ht5', mul_one]
      _ = s * (t * u * t) * t ^ 4 := by group
      _ = s * (s * t ^ 3 * s) * t ^ 4 := by rw [hst3s]
      _ = (s ^ 2) * t ^ 3 * s * t ^ 4 := by rw [sq]; group
      _ = (t ^ 3 * s) * t ^ 4 := by rw [hs2, one_mul]
  have hs_t4u : s * (t ^ 4 * u) = (t ^ 2 * u) * t := by
    have ht4_split : t ^ 4 = t ^ 3 * t := by rw [← pow_succ]
    calc
      s * (t ^ 4 * u) = s * ((t ^ 3 * t) * u) * 1 := by rw [ht4_split, mul_one]
      _ = s * t ^ 3 * (t * u) * (t * t ^ 4) := by rw [← ht5']; group
      _ = s * t ^ 3 * (t * u * t) * t ^ 4 := by group
      _ = s * t ^ 3 * (s * t ^ 3 * s) * t ^ 4 := by rw [hst3s]
      _ = s * (t ^ 4 * t ^ 4) * s * (t ^ 4 * t ^ 4) * s * t ^ 4 := by
        rw [h44, ht5, one_mul]; group
      _ = s * t ^ 4 * (t ^ 4 * s * t ^ 4) * t ^ 4 * s * t ^ 4 := by group
      _ = s * t ^ 4 * (s * t * s) * t ^ 4 * s * t ^ 4 := by rw [← hsts]
      _ = (s * t ^ 4 * s) * (t * s) * t ^ 4 * s * t ^ 4 := by group
      _ = (t * s * t) * (t * s) * t ^ 4 * s * t ^ 4 := by rw [hst4s]
      _ = t * u * (t ^ 4 * s * t ^ 4) := by
        dsimp [u]
        calc
          t * s * t * (t * s) * t ^ 4 * s * t ^ 4 =
              t * s * (t * t) * s * t ^ 4 * s * t ^ 4 := by group
          _ = t * (s * t ^ 2 * s) * (t ^ 4 * s * t ^ 4) := by rw [← sq]; group
      _ = t * u * (s * t * s) := by rw [← hsts]
      _ = t * (s * t ^ 2 * s) * (s * t * s) := by dsimp [u]
      _ = t * s * t ^ 2 * (s * s) * t * s := by group
      _ = t * s * t ^ 2 * (s ^ 2) * t * s := by rw [← sq]
      _ = t * (s * t ^ 3 * s) := by
        rw [hs2, mul_one]
        calc
          t * s * t ^ 2 * t * s = t * (s * (t ^ 2 * t) * s) := by group
          _ = t * (s * t ^ 3 * s) := by rw [← pow_succ]
      _ = t * (t * u * t) := by rw [hst3s]
      _ = (t ^ 2 * u) * t := by rw [sq]; group
  have hs_t2u : s * (t ^ 2 * u) = (t ^ 4 * u) * t ^ 4 := by
    calc
      s * (t ^ 2 * u) = s * (t ^ 2 * u) * (t * t ^ 4) := by rw [ht5', mul_one]
      _ = s * ((t ^ 2 * u) * t) * t ^ 4 := by group
      _ = s * (s * (t ^ 4 * u)) * t ^ 4 := by rw [hs_t4u]
      _ = (s ^ 2) * (t ^ 4 * u) * t ^ 4 := by rw [sq]; group
      _ = (t ^ 4 * u) * t ^ 4 := by rw [hs2, one_mul]
  have ht_st3u : t * (s * t ^ 3 * u) = (s * t ^ 3 * u) * t ^ 4 := by
    have hfix : s * (t ^ 3 * u) = t * (s * t ^ 3 * u) * t := by
      calc
        s * (t ^ 3 * u) = s * t ^ 3 * 1 * u := by group
        _ = (s * t ^ 3 * s) * (s * u) := by rw [← hs2, sq]; group
        _ = (t * u * t) * (t ^ 2 * s) := by rw [hst3s, hs_u]
        _ = t * s * t ^ 2 * (s * t ^ 3 * s) := by
          dsimp [u]; rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add]; group
        _ = t * s * t ^ 2 * (t * u * t) := by rw [hst3s]
        _ = t * (s * t ^ 3 * u) * t := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add]; group
    calc
      t * (s * t ^ 3 * u) = t * (s * t ^ 3 * u) * (t * t ^ 4) := by rw [ht5', mul_one]
      _ = (t * (s * t ^ 3 * u) * t) * t ^ 4 := by group
      _ = (s * (t ^ 3 * u)) * t ^ 4 := by rw [← hfix]
      _ = (s * t ^ 3 * u) * t ^ 4 := by group
  refine finite_closure_of_cosetReps (by decide) hs2 ht5
    {1, s, t * s, t ^ 2 * s, t ^ 3 * s, t ^ 4 * s,
      u, t * u, t ^ 2 * u, t ^ 3 * u, t ^ 4 * u, s * t ^ 3 * u}
    (by simp) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, 1, by decide, by simp⟩
    · exact ⟨t * s, by simp, 0, by decide, by simp⟩
    · exact ⟨t ^ 2 * s, by simp, 0, by decide, by simp [sq, mul_assoc]⟩
    · exact ⟨t ^ 3 * s, by simp, 0, by decide, by simp [pow_succ', mul_assoc]⟩
    · exact ⟨t ^ 4 * s, by simp, 0, by decide, by simp [pow_succ', mul_assoc]⟩
    · exact ⟨s, by simp, 0, by decide, by
        rw [← mul_assoc, ← pow_succ', ht5, one_mul, pow_zero, mul_one]⟩
    · exact ⟨t * u, by simp, 0, by decide, by simp⟩
    · exact ⟨t ^ 2 * u, by simp, 0, by decide, by simp [sq, mul_assoc]⟩
    · exact ⟨t ^ 3 * u, by simp, 0, by decide, by simp [pow_succ', mul_assoc]⟩
    · exact ⟨t ^ 4 * u, by simp, 0, by decide, by simp [pow_succ', mul_assoc]⟩
    · exact ⟨u, by simp, 0, by decide, by
        rw [← mul_assoc, ← pow_succ', ht5, one_mul, pow_zero, mul_one]⟩
    · exact ⟨s * t ^ 3 * u, by simp, 4, by decide, ht_st3u⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨s, by simp, 0, by decide, by simp⟩
    · exact ⟨1, by simp, 0, by decide, by rw [← sq, hs2, pow_zero, mul_one]⟩
    · exact ⟨t ^ 4 * s, by simp, 4, by decide, by simpa [mul_assoc] using hsts⟩
    · exact ⟨u, by simp, 0, by decide, by simp [u, mul_assoc]⟩
    · exact ⟨t * u, by simp, 1, by decide, by simpa [mul_assoc] using hst3s⟩
    · exact ⟨t * s, by simp, 1, by decide, by simpa [mul_assoc] using hst4s⟩
    · exact ⟨t ^ 2 * s, by simp, 0, by decide, by simpa using hs_u⟩
    · exact ⟨t ^ 3 * s, by simp, 4, by decide, hs_tu⟩
    · exact ⟨t ^ 4 * u, by simp, 4, by decide, hs_t2u⟩
    · exact ⟨s * t ^ 3 * u, by simp, 0, by decide, by simp [mul_assoc]⟩
    · exact ⟨t ^ 2 * u, by simp, 1, by decide, by simpa using hs_t4u⟩
    · refine ⟨t ^ 3 * u, by simp, 0, by decide, ?_⟩
      simp only [pow_zero, mul_one]
      calc
        s * (s * t ^ 3 * u) = (s ^ 2) * (t ^ 3 * u) := by rw [sq]; group
        _ = t ^ 3 * u := by rw [hs2, one_mul]

/-- For `2 ≤ k ≤ 5` (`k ∈ {2, 3, 4, 5}`), `PSL₂(ℤ, q = exp(2πi / k))` is finite
(`arXiv:2509.06036v1`, line 1218; note that at `k = 1`, `PSL₂(ℤ, q = 1) = PSL(2, ℤ)` is
infinite). -/
theorem finite_mgoSpecPSLImage_exp_two_pi_mul_I_div {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    (hr : Complex.exp (2 * Real.pi * Complex.I / k) ≠ 0 := Complex.exp_ne_zero _) :
    Finite (mgoSpecPSLImage (Complex.exp (2 * Real.pi * Complex.I / k)) hr) := by
  interval_cases k
  · have harg : (2 : ℂ) * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I := by
      push_cast; ring
    have hr_neg1 : Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) = -1 := by
      rw [harg, Complex.exp_pi_mul_I]
    have hsub : mgoSpecPSLImage (Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ))) hr =
        mgoSpecPSLImage (-1) (by norm_num) := by
      simp only [mgoSpecPSLImage_def, hr_neg1]
    rw [hsub]
    exact Finite.of_equiv (Equiv.Perm (Fin 3)) mgoSpecPSLImageNegOneEquivPerm.symm
  · have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) 3 :=
      Complex.isPrimitiveRoot_exp 3 (by decide)
    exact finite_mgoSpecPSLImage_of_pow_three hr (hprim.ne_one (by decide)) hprim.pow_eq_one
  · have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ))) 4 :=
      Complex.isPrimitiveRoot_exp 4 (by decide)
    exact finite_mgoSpecPSLImage_of_pow_four hr (hprim.ne_one (by decide)) hprim.pow_eq_one
  · have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))) 5 :=
      Complex.isPrimitiveRoot_exp 5 (by decide)
    exact finite_mgoSpecPSLImage_of_pow_five hr (hprim.ne_one (by decide)) hprim.pow_eq_one

private lemma isSolvable_of_dyck_two_three_six {G : Type*} [Group G] {s t : G}
    (hs2 : s ^ 2 = 1) (ht6 : t ^ 6 = 1) (hts3 : (t * s) ^ 3 = 1)
    (hgen : Subgroup.closure ({s, t} : Set G) = ⊤) : Group.IsSolvable G := by
  let u : G := t * s
  let v : G := t * u * t⁻¹
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [← sq, hs2])
  have hu3 : u ^ 3 = 1 := hts3
  have hv3 : v ^ 3 = 1 := by
    dsimp [v]
    rw [conj_pow, hu3, mul_one, mul_inv_cancel]
  have hu_inv : u⁻¹ = u ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hu3])
  have hv_inv : v⁻¹ = v ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hv3])
  have hvu : v * u = t ^ 2 := by
    dsimp [v, u]
    calc
      t * (t * s) * t⁻¹ * (t * s) = t * t * s * (t⁻¹ * t) * s := by group
      _ = t ^ 2 * (s ^ 2) := by rw [inv_mul_cancel, mul_one, sq, sq]; group
      _ = t ^ 2 := by rw [hs2, mul_one]
  have hvu3 : (v * u) ^ 3 = 1 := by
    rw [hvu, ← pow_mul, ht6]
  have huvu : u * v * u = v ^ 2 * u ^ 2 * v ^ 2 := by
    have h1 : v * u * v * u * v * u = 1 := by
      have h := hvu3
      rw [pow_three] at h
      simpa [mul_assoc] using h
    have hv2_eq : v ^ 2 = v⁻¹ := hv_inv.symm
    have hu2_eq : u ^ 2 = u⁻¹ := hu_inv.symm
    rw [hv2_eq, hu2_eq]
    apply mul_left_cancel (a := v)
    apply mul_right_cancel (b := v)
    calc
      v * (u * v * u) * v = (v * u * v * u * v * u) * u⁻¹ := by
        have hassoc : (v * u * v * u * v * u) * u⁻¹ = (v * u * v * u * v) * (u * u⁻¹) := by
          simp only [mul_assoc]
        rw [hassoc, mul_inv_cancel, mul_one]; simp only [mul_assoc]
      _ = u⁻¹ := by rw [h1, one_mul]
      _ = (v * v⁻¹) * u⁻¹ * (v⁻¹ * v) := by
        rw [mul_inv_cancel, one_mul, inv_mul_cancel, mul_one]
      _ = v * (v⁻¹ * u⁻¹ * v⁻¹) * v := by simp only [mul_assoc]
  let x : G := u * v ^ 2
  let y : G := u ^ 2 * v
  have hxy : x * y = y * x := by
    calc
      x * y = u * v ^ 2 * u ^ 2 * (1 * v) := by dsimp [x, y]; group
      _ = u * v ^ 2 * u ^ 2 * (v ^ 3 * v) := by rw [hv3]
      _ = u * (v ^ 2 * u ^ 2 * v ^ 2) * v ^ 2 := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add]; group
      _ = u * (u * v * u) * v ^ 2 := by rw [← huvu]
      _ = y * x := by dsimp [x, y]; rw [show u ^ 2 = u * u by exact sq u]; group
  let H : Subgroup G := Subgroup.closure ({x, y} : Set G)
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := Subgroup.subset_closure (by simp)
  have htu_conj : t⁻¹ * u * t = u ^ 2 * v * u := by
    have ht2_inv : (t ^ 2)⁻¹ = u ^ 2 * v ^ 2 := by
      rw [← hvu, mul_inv_rev, hu_inv, hv_inv]
    calc
      t⁻¹ * u * t = (t ^ 2)⁻¹ * (t * u * t⁻¹) * t ^ 2 := by
        rw [sq, mul_inv_rev]
        simp only [← mul_assoc, inv_mul_cancel_right]
      _ = (u ^ 2 * v ^ 2) * v * (v * u) := by dsimp [v]; rw [ht2_inv, hvu]
      _ = u ^ 2 * (v ^ 3) * v * u := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add]; group
      _ = u ^ 2 * v * u := by rw [hv3, mul_one]
  have htv_conj : t⁻¹ * v * t = u := by
    dsimp [v]; simp only [← mul_assoc, inv_mul_cancel, inv_mul_cancel_right, one_mul]
  have ht_inv_x : t⁻¹ * x * t ∈ H := by
    have heq : t⁻¹ * x * t = y := by
      calc
        t⁻¹ * x * t = t⁻¹ * (u * (v * v)) * t := by dsimp [x]; rw [sq]
        _ = (t⁻¹ * u * t) * ((t⁻¹ * v * t) * (t⁻¹ * v * t)) := by
          simp only [← mul_assoc, mul_inv_cancel_right]
        _ = (u ^ 2 * v * u) * u ^ 2 := by rw [htu_conj, htv_conj, sq]
        _ = u ^ 2 * v * (u ^ 3) := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add]; group
        _ = y := by dsimp [y]; rw [hu3, mul_one]
    rw [heq]; exact hyH
  have ht_inv_y : t⁻¹ * y * t ∈ H := by
    have heq : t⁻¹ * y * t = y * x⁻¹ := by
      calc
        t⁻¹ * y * t = t⁻¹ * ((u * u) * v) * t := by dsimp [y]; rw [sq]
        _ = ((t⁻¹ * u * t) * (t⁻¹ * u * t)) * (t⁻¹ * v * t) := by
          simp only [← mul_assoc, mul_inv_cancel_right]
        _ = (u ^ 2 * v * u) * (u ^ 2 * v * u) * u := by rw [htu_conj, htv_conj]
        _ = u ^ 2 * v * (u * u ^ 2) * v * u ^ 2 := by rw [sq]; group
        _ = u ^ 2 * v * (u ^ 3) * v * u ^ 2 := by rw [← pow_succ']
        _ = (u ^ 2 * v) * (v * u ^ 2) := by rw [hu3, mul_one]; group
        _ = y * x⁻¹ := by
          dsimp [x, y]; rw [mul_inv_rev, ← hv_inv, inv_inv, ← hu_inv]
    rw [heq]; exact H.mul_mem hyH (H.inv_mem hxH)
  have hu_inv_x : u⁻¹ * x * u ∈ H := by
    have heq : u⁻¹ * x * u = y⁻¹ := by
      calc
        u⁻¹ * x * u = (u ^ 3) * v ^ 2 * u := by
          dsimp [x]; rw [hu_inv, show (3 : ℕ) = 2 + 1 by rfl, pow_add]; group
        _ = v ^ 2 * u := by rw [hu3, one_mul]
        _ = y⁻¹ := by dsimp [y]; rw [mul_inv_rev, ← hu_inv, inv_inv, ← hv_inv]
    rw [heq]; exact H.inv_mem hyH
  have hu_inv_y : u⁻¹ * y * u ∈ H := by
    have heq : u⁻¹ * y * u = y⁻¹ * x := by
      calc
        u⁻¹ * y * u = (u ^ 4) * v * u := by
          dsimp [y]; rw [hu_inv, show (4 : ℕ) = 2 + 2 by rfl, pow_add]; group
        _ = (u ^ 3 * u) * v * u := by rw [pow_succ]
        _ = u * v * u := by rw [hu3, one_mul]
        _ = v ^ 2 * u ^ 2 * v ^ 2 := huvu
        _ = (v ^ 2 * u) * (u * v ^ 2) := by rw [show u ^ 2 = u * u by exact sq u]; group
        _ = y⁻¹ * x := by
          dsimp [x, y]; rw [mul_inv_rev, ← hu_inv, inv_inv, ← hv_inv]
    rw [heq]; exact H.mul_mem (H.inv_mem hyH) hxH
  have hconj_t_inv : ∀ h ∈ H, t⁻¹ * h * t ∈ H := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ht_inv_x
      · exact ht_inv_y
    | one => simp
    | mul a b _ _ iha ihb =>
      have : t⁻¹ * (a * b) * t = (t⁻¹ * a * t) * (t⁻¹ * b * t) := by
        simp only [← mul_assoc, mul_inv_cancel_right]
      rw [this]; exact H.mul_mem iha ihb
    | inv a _ iha =>
      have : t⁻¹ * a⁻¹ * t = (t⁻¹ * a * t)⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      rw [this]; exact H.inv_mem iha
  have hconj_t : ∀ h ∈ H, t * h * t⁻¹ ∈ H := by
    have ht_eq : t = (t⁻¹) ^ 5 :=
      Eq.trans (inv_inv t).symm
        (inv_eq_of_mul_eq_one_left (by rw [← pow_succ, inv_pow, ht6, inv_one]))
    have ht_inv_eq : t⁻¹ = t ^ 5 :=
      inv_eq_of_mul_eq_one_left (by rw [← pow_succ, ht6])
    intro h hh
    have h1 := hconj_t_inv h hh
    have h2 := hconj_t_inv _ h1
    have h3 := hconj_t_inv _ h2
    have h4 := hconj_t_inv _ h3
    have h5 := hconj_t_inv _ h4
    have hrew : t * h * t⁻¹ =
        t⁻¹ * (t⁻¹ * (t⁻¹ * (t⁻¹ * (t⁻¹ * h * t) * t) * t) * t) * t := by
      calc
        t * h * t⁻¹ = (t⁻¹) ^ 5 * h * t⁻¹ := by conv_lhs => arg 1; arg 1; rw [ht_eq]
        _ = (t⁻¹) ^ 5 * h * t ^ 5 := by rw [ht_inv_eq]
        _ = t⁻¹ * (t⁻¹ * (t⁻¹ * (t⁻¹ * (t⁻¹ * h * t) * t) * t) * t) * t := by
          simp only [pow_succ', pow_zero, mul_one, ← mul_assoc]
    rw [hrew]; exact h5
  have hconj_u_inv : ∀ h ∈ H, u⁻¹ * h * u ∈ H := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact hu_inv_x
      · exact hu_inv_y
    | one => simp
    | mul a b _ _ iha ihb =>
      have : u⁻¹ * (a * b) * u = (u⁻¹ * a * u) * (u⁻¹ * b * u) := by
        simp only [← mul_assoc, mul_inv_cancel_right]
      rw [this]; exact H.mul_mem iha ihb
    | inv a _ iha =>
      have : u⁻¹ * a⁻¹ * u = (u⁻¹ * a * u)⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      rw [this]; exact H.inv_mem iha
  have hconj_u : ∀ h ∈ H, u * h * u⁻¹ ∈ H := by
    have hu_eq : u = (u⁻¹) ^ 2 :=
      Eq.trans (inv_inv u).symm
        (inv_eq_of_mul_eq_one_left (by rw [← pow_succ, inv_pow, hu3, inv_one]))
    intro h hh
    have h1 := hconj_u_inv h hh
    have h2 := hconj_u_inv _ h1
    have hrew : u * h * u⁻¹ = u⁻¹ * (u⁻¹ * h * u) * u := by
      calc
        u * h * u⁻¹ = (u⁻¹) ^ 2 * h * u⁻¹ := by conv_lhs => arg 1; arg 1; rw [hu_eq]
        _ = (u⁻¹) ^ 2 * h * u ^ 2 := by rw [hu_inv]
        _ = u⁻¹ * (u⁻¹ * h * u) * u := by simp only [sq, ← mul_assoc]
    rw [hrew]; exact h2
  have hgen_tu : Subgroup.closure ({t, u} : Set G) = ⊤ := by
    rw [eq_top_iff]
    have hsub : Subgroup.closure ({s, t} : Set G) ≤ Subgroup.closure ({t, u} : Set G) := by
      rw [Subgroup.closure_le]
      rintro z (hz | hz)
      · have hs_eq : s = t⁻¹ * u := by
          dsimp [u]; simp only [← mul_assoc, inv_mul_cancel, one_mul]
        rw [hz, hs_eq]
        exact (Subgroup.closure _).mul_mem
          ((Subgroup.closure _).inv_mem (Subgroup.subset_closure (by simp)))
          (Subgroup.subset_closure (by simp))
      · rw [hz]; exact Subgroup.subset_closure (by simp)
    rw [hgen] at hsub
    exact hsub
  have hconj_all : ∀ g ∈ Subgroup.closure ({t, u} : Set G),
      ∀ n ∈ H, g * n * g⁻¹ ∈ H ∧ g⁻¹ * n * g ∈ H := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact fun n hn ↦ ⟨hconj_t n hn, hconj_t_inv n hn⟩
      · exact fun n hn ↦ ⟨hconj_u n hn, hconj_u_inv n hn⟩
    | one => intro n hn; simpa using hn
    | mul a b _ _ iha ihb =>
      intro n hn
      refine ⟨?_, ?_⟩
      · have : (a * b) * n * (a * b)⁻¹ = a * (b * n * b⁻¹) * a⁻¹ := by
          simp only [mul_inv_rev, mul_assoc]
        rw [this]; exact (iha _ (ihb n hn).1).1
      · have : (a * b)⁻¹ * n * (a * b) = b⁻¹ * (a⁻¹ * n * a) * b := by
          simp only [mul_inv_rev, mul_assoc]
        rw [this]; exact (ihb _ (iha n hn).2).2
    | inv a _ iha =>
      intro n hn
      simpa using (iha n hn).symm
  have hnorm : H.Normal := ⟨fun h hh g ↦ (hconj_all g (by rw [hgen_tu]; trivial) h hh).1⟩
  have : H.Normal := hnorm
  have hH_comm : ∀ a b : H, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    ext
    change a * b = b * a
    induction ha using Subgroup.closure_induction with
    | mem z hz =>
      induction hb using Subgroup.closure_induction with
      | mem w hw =>
        rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
        · rfl
        · exact hxy
        · exact hxy.symm
        · rfl
      | one => simp
      | mul w₁ w₂ _ _ ih1 ih2 =>
        calc
          z * (w₁ * w₂) = (z * w₁) * w₂ := by group
          _ = (w₁ * z) * w₂ := by rw [ih1]
          _ = w₁ * (z * w₂) := by group
          _ = w₁ * (w₂ * z) := by rw [ih2]
          _ = (w₁ * w₂) * z := by group
      | inv w _ ih =>
        calc
          z * w⁻¹ = 1 * (z * w⁻¹) := (one_mul _).symm
          _ = (w⁻¹ * w) * (z * w⁻¹) := by rw [inv_mul_cancel]
          _ = w⁻¹ * (w * z) * w⁻¹ := by simp only [mul_assoc]
          _ = w⁻¹ * (z * w) * w⁻¹ := by rw [ih]
          _ = w⁻¹ * z * (w * w⁻¹) := by simp only [mul_assoc]
          _ = w⁻¹ * z := by rw [mul_inv_cancel, mul_one]
    | one => simp
    | mul z₁ z₂ _ _ ih1 ih2 =>
      calc
        (z₁ * z₂) * b = z₁ * (z₂ * b) := by group
        _ = z₁ * (b * z₂) := by rw [ih2]
        _ = (z₁ * b) * z₂ := by group
        _ = (b * z₁) * z₂ := by rw [ih1]
        _ = b * (z₁ * z₂) := by group
    | inv z _ ih =>
      calc
        z⁻¹ * b = (z⁻¹ * b) * 1 := (mul_one _).symm
        _ = (z⁻¹ * b) * (z * z⁻¹) := by rw [mul_inv_cancel]
        _ = z⁻¹ * (b * z) * z⁻¹ := by simp only [mul_assoc]
        _ = z⁻¹ * (z * b) * z⁻¹ := by rw [ih]
        _ = (z⁻¹ * z) * b * z⁻¹ := by simp only [mul_assoc]
        _ = b * z⁻¹ := by rw [inv_mul_cancel, one_mul]
  let _ : CommGroup H := { mul_comm := hH_comm }
  have hH_solv : Group.IsSolvable H := inferInstance
  have hQ_comm : ∀ q₁ q₂ : G ⧸ H, q₁ * q₂ = q₂ * q₁ := by
    have hcomm_tu : (QuotientGroup.mk t : G ⧸ H) * QuotientGroup.mk u =
        QuotientGroup.mk u * QuotientGroup.mk t := by
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have hmem : (t * u)⁻¹ * (u * t) = y⁻¹ * x := by
        calc
          (t * u)⁻¹ * (u * t) = (u⁻¹ * t⁻¹) * (u * t) := by rw [mul_inv_rev]
          _ = u⁻¹ * (t⁻¹ * u * t) := by simp only [mul_assoc]
          _ = u⁻¹ * (u ^ 2 * v * u) := by rw [htu_conj]
          _ = (u⁻¹ * u) * u * v * u := by rw [sq]; simp only [← mul_assoc]
          _ = u * v * u := by rw [inv_mul_cancel, one_mul]
          _ = v ^ 2 * u ^ 2 * v ^ 2 := huvu
          _ = (v ^ 2 * u) * (u * v ^ 2) := by rw [show u ^ 2 = u * u by exact sq u]; group
          _ = y⁻¹ * x := by
            dsimp [x, y]; rw [mul_inv_rev, ← hu_inv, inv_inv, ← hv_inv]
      rw [hmem]
      exact H.mul_mem (H.inv_mem hyH) hxH
    have hQ_gen : Subgroup.closure
        ({(QuotientGroup.mk t : G ⧸ H), QuotientGroup.mk u} : Set (G ⧸ H)) = ⊤ := by
      rw [eq_top_iff]
      rintro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hsub : Subgroup.closure ({t, u} : Set G) ≤
          (Subgroup.closure
            ({(QuotientGroup.mk t : G ⧸ H), QuotientGroup.mk u} : Set (G ⧸ H))).comap
            (QuotientGroup.mk' H) := by
        rw [Subgroup.closure_le]
        rintro z (hz | hz)
        · rw [hz]; exact Subgroup.subset_closure (by simp)
        · rw [hz]; exact Subgroup.subset_closure (by simp)
      have hg : g ∈ Subgroup.closure ({t, u} : Set G) := by rw [hgen_tu]; trivial
      exact hsub hg
    intro q₁ q₂
    have hq1 : q₁ ∈ Subgroup.closure
        ({(QuotientGroup.mk t : G ⧸ H), QuotientGroup.mk u} : Set (G ⧸ H)) := by
      rw [hQ_gen]; trivial
    have hq2 : q₂ ∈ Subgroup.closure
        ({(QuotientGroup.mk t : G ⧸ H), QuotientGroup.mk u} : Set (G ⧸ H)) := by
      rw [hQ_gen]; trivial
    induction hq1 using Subgroup.closure_induction with
    | mem z hz =>
      induction hq2 using Subgroup.closure_induction with
      | mem w hw =>
        rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
        · rfl
        · exact hcomm_tu
        · exact hcomm_tu.symm
        · rfl
      | one => simp
      | mul w₁ w₂ _ _ ih1 ih2 =>
        calc
          z * (w₁ * w₂) = (z * w₁) * w₂ := by group
          _ = (w₁ * z) * w₂ := by rw [ih1]
          _ = w₁ * (z * w₂) := by group
          _ = w₁ * (w₂ * z) := by rw [ih2]
          _ = (w₁ * w₂) * z := by group
      | inv w _ ih =>
        calc
          z * w⁻¹ = 1 * (z * w⁻¹) := (one_mul _).symm
          _ = (w⁻¹ * w) * (z * w⁻¹) := by rw [inv_mul_cancel]
          _ = w⁻¹ * (w * z) * w⁻¹ := by simp only [mul_assoc]
          _ = w⁻¹ * (z * w) * w⁻¹ := by rw [ih]
          _ = w⁻¹ * z * (w * w⁻¹) := by simp only [mul_assoc]
          _ = w⁻¹ * z := by rw [mul_inv_cancel, mul_one]
    | one => simp
    | mul z₁ z₂ _ _ ih1 ih2 =>
      calc
        (z₁ * z₂) * q₂ = z₁ * (z₂ * q₂) := by group
        _ = z₁ * (q₂ * z₂) := by rw [ih2]
        _ = (z₁ * q₂) * z₂ := by group
        _ = (q₂ * z₁) * z₂ := by rw [ih1]
        _ = q₂ * (z₁ * z₂) := by group
    | inv z _ ih =>
      calc
        z⁻¹ * q₂ = (z⁻¹ * q₂) * 1 := (mul_one _).symm
        _ = (z⁻¹ * q₂) * (z * z⁻¹) := by rw [mul_inv_cancel]
        _ = z⁻¹ * (q₂ * z) * z⁻¹ := by simp only [mul_assoc]
        _ = z⁻¹ * (z * q₂) * z⁻¹ := by rw [ih]
        _ = (z⁻¹ * z) * q₂ * z⁻¹ := by simp only [mul_assoc]
        _ = q₂ * z⁻¹ := by rw [inv_mul_cancel, one_mul]
  let _ : CommGroup (G ⧸ H) := { mul_comm := hQ_comm }
  have hQ_solv : Group.IsSolvable (G ⧸ H) := inferInstance
  exact Group.isSolvable_of_ker_le_range H.subtype (QuotientGroup.mk' H)
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

/-- At `k = 6` (`r = exp(2πi / 6) = ω`), `PSL₂(ℤ, q = ω)` is solvable
(`arXiv:2509.06036v1`, line 1218). -/
theorem isSolvable_mgoSpecPSLImage_sixthRootOmega
    (hr : Complex.sixthRootOmega ≠ 0 := Complex.sixthRootOmega_ne_zero) :
    Group.IsSolvable (mgoSpecPSLImage Complex.sixthRootOmega hr) := by
  let ω := Complex.sixthRootOmega
  let G := mgoSpecPSLImage ω hr
  let s : G := ⟨specS ω hr, by
    dsimp [G]
    rw [mgoSpecPSLImage_eq_closure]
    exact Subgroup.subset_closure (by simp)⟩
  let t : G := ⟨specT ω hr, by
    dsimp [G]
    rw [mgoSpecPSLImage_eq_closure]
    exact Subgroup.subset_closure (by simp)⟩
  have hs2 : s ^ 2 = 1 := Subtype.ext (specS_sq hr)
  have ht6 : t ^ 6 = 1 := Subtype.ext
    ((specT_pow_eq_one_iff hr (by decide)).mpr
      ⟨Complex.isPrimitiveRoot_sixthRootOmega.ne_one (by decide), Complex.sixthRootOmega_pow_six⟩)
  have hts3 : (t * s) ^ 3 = 1 := by
    apply Subtype.ext
    change (specT ω hr * specS ω hr) ^ 3 = 1
    rw [← mgoSpecPSLRep_pslT, ← mgoSpecPSLRep_pslS, ← map_mul, ← map_pow,
      pslT_mul_pslS_pow_three, map_one]
  have hgen : Subgroup.closure ({s, t} : Set G) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ _
    have hg' : g ∈ Subgroup.closure ({specS ω hr, specT ω hr} : Set PGL(2, ℂ)) := by
      simpa [G, mgoSpecPSLImage_eq_closure] using hg
    have hsub : Subgroup.closure ({specS ω hr, specT ω hr} : Set PGL(2, ℂ)) ≤
        (Subgroup.closure ({s, t} : Set G)).map G.subtype := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact ⟨s, Subgroup.subset_closure (by simp), rfl⟩
      · exact ⟨t, Subgroup.subset_closure (by simp), rfl⟩
    obtain ⟨⟨x', hx'⟩, hx, hxg⟩ := hsub hg'
    cases hxg
    exact hx
  exact isSolvable_of_dyck_two_three_six hs2 ht6 hts3 hgen

end ModularGroup

end Papers.arxiv_2509_06036
