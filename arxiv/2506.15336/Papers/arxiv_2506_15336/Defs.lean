module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krishnendu Gongopadhyay and Rahul Mondal, "Conjugate Reversibility in Complex Special Linear
Groups", arXiv:2506.15336, https://arxiv.org/abs/2506.15336. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Conjugate Reversibility, `c`-Reciprocal Polynomials, and Dynamical Classification in `SL(n, ℂ)`

This module formalizes the foundational definitions, Section 1 dynamical classification, and
Section 2 conjugacy invariance and involution-product decomposition from Krishnendu Gongopadhyay
and Rahul Mondal, *Conjugate Reversibility in Complex Special Linear Groups* (`arXiv:2506.15336`,
`main.tex`). All declarations are isolated inside
`namespace Papers.arxiv_2506_15336`.

## Main declarations

- **Conjugate-reciprocal polynomials**:
  - `IsCReciprocal`, `isCReciprocal_def`, `isCReciprocal_iff_roots`, `IsCReciprocal.mul`,
    `isCReciprocal_C`, `isCReciprocal_X_sub_C_iff`, `isCReciprocal_pair`,
    `isCReciprocal_iff_coeff_eq`, `charpoly_isCReciprocal_iff_coeff`.
- **Conjugate reversibility and strong conjugate reversibility**:
  - `coe_map_starRingEnd`, `map_starRingEnd_invol`, `cReverses`, `cReverses_def`,
    `IsInvolutoryCSymmetry`, `isInvolutoryCSymmetry_def`, `IsCReversible`, `isCReversible_def`,
    `IsStronglyCReversible`, `isStronglyCReversible_def`,
    `IsStronglyCReversible.isCReversible`, `IsInvolutoryCSymmetry.star_mul_eq_one`,
    `IsInvolutoryCSymmetry.inv`, `IsCReversible.conj`, `IsStronglyCReversible.conj`,
    `isStronglyCReversible_iff_exists_mul_involutoryCSymmetry`.
- **Dynamical classification in `SL(n, ℂ)`**:
  - `IsElliptic`, `isElliptic_def`, `IsParabolic`, `isParabolic_def`,
    `IsLoxodromic`, `isLoxodromic_def`, `IsLoxoparabolic`, `isLoxoparabolic_def`,
    `classification_exhaustive_exclusive`, `IsRegular`, `isRegular_def`,
    `isRegular_iff_nodup_roots`, `IsRegular.isSemisimple`, `IsKLoxodromic`,
    `isKLoxodromic_def`, `isKLoxodromic_iff_isCReciprocal_and_card_gt_one`.

## Source correspondence

- Section 1 (`lines 93–96, 107–126`):
  - Conjugate reversibility & strong conjugate reversibility (`lines 93–96`): `cReverses`,
    `IsInvolutoryCSymmetry`, `IsCReversible`, `IsStronglyCReversible`.
  - `\label{def:classification}` (`lines 107–120`): `IsElliptic`, `IsParabolic`, `IsLoxodromic`,
    `IsLoxoparabolic`, `classification_exhaustive_exclusive`.
  - $k$-loxodromic, regular, and $c$-reciprocal polynomials (`lines 122–126`): `IsKLoxodromic`,
    `IsRegular`, `IsCReciprocal`, `isKLoxodromic_iff_isCReciprocal_and_card_gt_one`.
- Section 2 (`\label{sec:prelim}`, `lines 206–243`):
  - Conjugacy invariance (`lines 208–225`): `IsCReversible.conj`, `IsStronglyCReversible.conj`.
  - Product of two involutory $c$-symmetries (`lines 226–243`):
    `isStronglyCReversible_iff_exists_mul_involutoryCSymmetry`.

## Formalization Notes

None in the definitions and results of this file (see `CentralizerAndPSL.lean` and
`README.md#formalization-notes`
for the two misstatements in Sections 1–2 regarding `PSL(n, ℂ)` lifts and extended centralizers).
-/

@[expose] public section

namespace Papers.arxiv_2506_15336

open Polynomial Complex Matrix.SpecialLinearGroup
open scoped MatrixGroups Polynomial

/-! ### Section 1: `c`-reciprocal polynomials -/

private noncomputable def conjInv (z : ℂ) : ℂ := (star z)⁻¹

private lemma conjInv_involutive : Function.Involutive conjInv := fun z ↦ by
  simp [conjInv, star_inv₀]

private lemma conjInv_eq_self_iff {z : ℂ} (hz : z ≠ 0) : conjInv z = z ↔ ‖z‖ = 1 := by
  have hsq : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  constructor
  · intro h
    have h1 : z * star z = 1 := by
      have h' : (star z)⁻¹ = z := h
      nth_rw 1 [← h']
      exact inv_mul_cancel₀ (star_ne_zero.mpr hz)
    rw [hsq] at h1
    have hnorm : (‖z‖ : ℝ) ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
    nlinarith [norm_nonneg z]
  · intro h
    have h1 : z * star z = 1 := by rw [hsq, h, one_pow, Complex.ofReal_one]
    rw [mul_comm] at h1
    exact inv_eq_of_mul_eq_one_right h1

/-- A complex polynomial `f` is `c`-reciprocal if it is nonzero, does not vanish at `0`, and every
complex number `μ` has the same root multiplicity as `(star μ)⁻¹`. -/
def IsCReciprocal (f : ℂ[X]) : Prop :=
  f ≠ 0 ∧ f.eval 0 ≠ 0 ∧ ∀ μ : ℂ, f.rootMultiplicity μ = f.rootMultiplicity (star μ)⁻¹

/-- Definitional characterization of `IsCReciprocal`. -/
@[simp, grind =]
theorem isCReciprocal_def (f : ℂ[X]) :
    IsCReciprocal f ↔
      f ≠ 0 ∧ f.eval 0 ≠ 0 ∧ ∀ μ : ℂ, f.rootMultiplicity μ = f.rootMultiplicity (star μ)⁻¹ :=
  Iff.rfl

/-- A nonzero polynomial over `ℂ` is `c`-reciprocal if and only if it does not vanish at `0` and
its multiset of roots is preserved by `μ ↦ (star μ)⁻¹`. -/
theorem isCReciprocal_iff_roots {f : ℂ[X]} (hf : f ≠ 0) :
    IsCReciprocal f ↔ f.eval 0 ≠ 0 ∧ f.roots = f.roots.map fun μ ↦ (star μ)⁻¹ := by
  classical
  rw [isCReciprocal_def, and_iff_right hf]
  refine and_congr_right fun _ ↦ ?_
  rw [Multiset.ext]
  have hmap : (f.roots.map fun μ ↦ (star μ)⁻¹) = f.roots.map conjInv := rfl
  constructor
  · intro h a
    have ha := h (conjInv a)
    have hinv : (star (conjInv a))⁻¹ = a := conjInv_involutive a
    rw [hinv] at ha
    nth_rw 2 [← conjInv_involutive a]
    rw [hmap, Multiset.count_map_eq_count' conjInv _ conjInv_involutive.injective,
      Polynomial.count_roots, Polynomial.count_roots]
    exact ha.symm
  · intro h a
    have ha := h (conjInv a)
    rw [hmap, Multiset.count_map_eq_count' conjInv _ conjInv_involutive.injective,
      Polynomial.count_roots, Polynomial.count_roots] at ha
    exact ha.symm

/-- The product of two `c`-reciprocal polynomials is `c`-reciprocal. -/
theorem IsCReciprocal.mul {f g : ℂ[X]} (hf : IsCReciprocal f) (hg : IsCReciprocal g) :
    IsCReciprocal (f * g) := by
  rcases hf with ⟨hf0, hfe0, hfm⟩
  rcases hg with ⟨hg0, hge0, hgm⟩
  refine ⟨mul_ne_zero hf0 hg0, by simp [eval_mul, hfe0, hge0], fun μ ↦ ?_⟩
  rw [rootMultiplicity_mul (mul_ne_zero hf0 hg0), rootMultiplicity_mul (mul_ne_zero hf0 hg0),
    hfm μ, hgm μ]

/-- A constant polynomial `C a` is `c`-reciprocal if and only if `a ≠ 0`. -/
theorem isCReciprocal_C {a : ℂ} : IsCReciprocal (C a) ↔ a ≠ 0 := by
  constructor
  · intro h ha; rw [ha, C_0, isCReciprocal_def] at h; exact h.1 rfl
  · intro ha; refine ⟨C_ne_zero.mpr ha, by simpa using ha, fun μ ↦ ?_⟩
    simp [rootMultiplicity_eq_zero, ha]

/-- A monic linear polynomial `X - C μ` is `c`-reciprocal if and only if `‖μ‖ = 1`. -/
theorem isCReciprocal_X_sub_C_iff {μ : ℂ} : IsCReciprocal (X - C μ) ↔ ‖μ‖ = 1 := by
  constructor
  · rintro ⟨_, he0, hmult⟩
    have hμ : μ ≠ 0 := by simpa using he0
    have h1 := hmult μ
    rw [rootMultiplicity_X_sub_C, ite_eq_left rfl] at h1
    by_contra hnorm
    have hne : conjInv μ ≠ μ := mt (conjInv_eq_self_iff hμ).mp hnorm
    have h2 : rootMultiplicity (conjInv μ) (X - C μ) = 0 := by
      rw [rootMultiplicity_X_sub_C]
      exact ite_eq_right hne
    change 1 = rootMultiplicity (conjInv μ) (X - C μ) at h1
    omega
  · intro hnorm
    have hμ : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    refine ⟨X_sub_C_ne_zero μ, by simp [hμ], fun z ↦ ?_⟩
    rw [rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    have hself : (star μ)⁻¹ = μ := (conjInv_eq_self_iff hμ).mpr hnorm
    have hiff : z = μ ↔ (star z)⁻¹ = μ :=
      ⟨by rintro rfl; exact hself, fun h ↦ by
        have h' : conjInv (star z)⁻¹ = conjInv μ := congrArg conjInv h
        have h1 : conjInv μ = μ := hself
        have h2 : conjInv (star z)⁻¹ = z := conjInv_involutive z
        rw [h1, h2] at h'; exact h'⟩
    by_cases hzm : z = μ
    · rw [ite_eq_left hzm, ite_eq_left (hiff.mp hzm)]
    · rw [ite_eq_right hzm, ite_eq_right (mt hiff.mpr hzm)]

/-- For any nonzero `μ : ℂ`, the quadratic `(X - C μ) * (X - C (star μ)⁻¹)` is `c`-reciprocal. -/
theorem isCReciprocal_pair {μ : ℂ} (hμ : μ ≠ 0) :
    IsCReciprocal ((X - C μ) * (X - C (star μ)⁻¹)) := by
  have hne : (X - C μ) * (X - C (star μ)⁻¹) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero μ) (X_sub_C_ne_zero _)
  rw [isCReciprocal_iff_roots hne]
  refine ⟨by simp [eval_mul, hμ], ?_⟩
  rw [roots_mul hne, roots_X_sub_C, roots_X_sub_C]
  change ({μ} + {conjInv μ} : Multiset ℂ) = Multiset.map conjInv ({μ} + {conjInv μ})
  rw [Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, conjInv_involutive μ,
    add_comm]

private lemma reverse_prod_X_sub_C {s : Multiset ℂ} (hs : (0 : ℂ) ∉ s) :
    (s.map fun a ↦ X - C a).prod.reverse =
      C (s.map fun a ↦ -a).prod * (s.map fun a ↦ X - C a⁻¹).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    have hrev1 : (1 : ℂ[X]).reverse = 1 := by rw [← C_1, reverse_C]
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, mul_one, hrev1]
  | @cons a s ih =>
    have ha : a ≠ 0 := fun h ↦ hs (h ▸ Multiset.mem_cons_self 0 s)
    have hlin : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
      ext i
      rcases lt_or_ge i 2 with hi | hi
      · interval_cases i <;> simp [coeff_reverse, revAt, ha]
      · have hdeg1 : (X - C a).natDegree = 1 := natDegree_X_sub_C a
        have h1 : (X - C a).reverse.natDegree < i :=
          (reverse_natDegree_le _).trans_lt (hdeg1 ▸ lt_of_lt_of_le (by decide : 1 < 2) hi)
        have h2 : (C (-a) * (X - C a⁻¹)).natDegree < i := by
          have : (C (-a) * (X - C a⁻¹)).natDegree ≤ 1 := by
            grw [natDegree_mul_le, natDegree_C, natDegree_X_sub_C]
          exact this.trans_lt (lt_of_lt_of_le (by decide : 1 < 2) hi)
        rw [coeff_eq_zero_of_natDegree_lt h1, coeff_eq_zero_of_natDegree_lt h2]
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, hlin,
      ih fun h ↦ hs (Multiset.mem_cons_of_mem h), map_mul, map_neg]
    ring

/-- A monic complex polynomial `f` is `c`-reciprocal if and only if `f.coeff 0 ≠ 0` and every
coefficient `f.coeff i` (`i ≤ f.natDegree`) satisfies
`f.coeff i = (star (f.coeff 0))⁻¹ * star (f.coeff (f.natDegree - i))`. -/
theorem isCReciprocal_iff_coeff_eq {f : ℂ[X]} (hf : f.Monic) :
    IsCReciprocal f ↔
      f.coeff 0 ≠ 0 ∧
        ∀ i ≤ f.natDegree,
          f.coeff i = (star (f.coeff 0))⁻¹ * star (f.coeff (f.natDegree - i)) := by
  have hprod : (f.roots.map fun a ↦ X - C a).prod = f :=
    ((IsAlgClosed.splits f).eq_prod_roots_of_monic hf).symm
  have hmap_star : f.map (starRingEnd ℂ) = (f.roots.map fun a ↦ X - C (starRingEnd ℂ a)).prod := by
    conv_lhs => rw [← hprod]
    simp [Polynomial.map_multiset_prod]
  have hdeg_star : (f.map (starRingEnd ℂ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective (starRingEnd ℂ)) f
  have hrev_formula (he0 : f.eval 0 ≠ 0) :
      (f.map (starRingEnd ℂ)).reverse =
        C (star (f.coeff 0)) * ((f.roots.map fun a ↦ X - C (star a)⁻¹).prod) := by
    have h0_mem : (0 : ℂ) ∉ f.roots.map (starRingEnd ℂ) := by
      rw [Multiset.mem_map]; rintro ⟨a, ha, ha0⟩
      obtain rfl := star_eq_zero.mp ha0; exact he0 ((mem_roots hf.ne_zero).mp ha)
    have hprod_c : ((f.roots.map (starRingEnd ℂ)).map fun a ↦ -a).prod = star (f.coeff 0) := by
      have hev0 : f.coeff 0 = (-1) ^ f.roots.card * f.roots.prod := by
        rw [coeff_zero_eq_eval_zero]; conv_lhs => rw [← hprod]; simp [Polynomial.eval_multiset_prod]
      rw [Multiset.prod_map_neg, Multiset.card_map, hev0]
      simp [map_multiset_prod]
    have h1 : (f.roots.map fun a ↦ X - C (starRingEnd ℂ a)) =
        (f.roots.map (starRingEnd ℂ)).map fun a ↦ X - C a := by rw [Multiset.map_map]; rfl
    have h2 : ((f.roots.map (starRingEnd ℂ)).map fun a ↦ X - C a⁻¹) =
        f.roots.map fun a ↦ X - C (star a)⁻¹ := by rw [Multiset.map_map]; rfl
    rw [hmap_star, h1, reverse_prod_X_sub_C h0_mem, hprod_c, h2]
  rw [isCReciprocal_iff_roots hf.ne_zero]
  constructor
  · rintro ⟨he0, hroots⟩
    have hc0 : f.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
    refine ⟨hc0, fun i hi ↦ ?_⟩
    have hrev : (f.map (starRingEnd ℂ)).reverse = C (star (f.coeff 0)) * f := by
      rw [hrev_formula he0]; congr 1
      have hsub : (f.roots.map fun a ↦ X - C (star a)⁻¹) =
          (f.roots.map fun μ ↦ (star μ)⁻¹).map fun a ↦ X - C a := by rw [Multiset.map_map]; rfl
      rw [hsub, ← hroots, hprod]
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff i) hrev
    rw [coeff_reverse, hdeg_star, revAt_le hi, coeff_map, starRingEnd_apply, coeff_C_mul] at hcoeff
    exact (eq_inv_mul_iff_mul_eq₀ (star_ne_zero.mpr hc0)).mpr hcoeff.symm
  · rintro ⟨hc0, hcoeff⟩
    have he0 : f.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
    refine ⟨he0, ?_⟩
    have hrev : (f.map (starRingEnd ℂ)).reverse = C (star (f.coeff 0)) * f := by
      ext i
      rcases le_or_gt i f.natDegree with hi | hi
      · rw [coeff_reverse, hdeg_star, revAt_le hi, coeff_map, starRingEnd_apply,
          coeff_C_mul, hcoeff i hi, mul_inv_cancel_left₀ (star_ne_zero.mpr hc0)]
      · have h1 : (f.map (starRingEnd ℂ)).reverse.natDegree < i :=
          (reverse_natDegree_le _).trans_lt (hdeg_star.symm ▸ hi)
        have h2 : (C (star (f.coeff 0)) * f).natDegree < i :=
          (natDegree_C_mul_le _ _).trans_lt hi
        rw [coeff_eq_zero_of_natDegree_lt h1, coeff_eq_zero_of_natDegree_lt h2]
    have hpeq := mul_left_cancel₀ (C_ne_zero.mpr (star_ne_zero.mpr hc0))
      ((hrev_formula he0).symm.trans hrev)
    have hreq := congrArg Polynomial.roots hpeq
    rw [show (Multiset.map (fun a ↦ X - C (star a)⁻¹) f.roots) =
        (f.roots.map fun a ↦ (star a)⁻¹).map fun b ↦ X - C b by rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C] at hreq
    exact hreq.symm

/-- For `A : SL(n, ℂ)`, its characteristic polynomial is `c`-reciprocal if and only if
`A.charpoly.coeff i = (-1) ^ n * star (A.charpoly.coeff (n - i))` for all `i ≤ n`. -/
theorem charpoly_isCReciprocal_iff_coeff {n : ℕ} (A : SL(n, ℂ)) :
    IsCReciprocal (A : Matrix (Fin n) (Fin n) ℂ).charpoly ↔
      ∀ i ≤ n,
        (A : Matrix (Fin n) (Fin n) ℂ).charpoly.coeff i =
          (-1) ^ n * star ((A : Matrix (Fin n) (Fin n) ℂ).charpoly.coeff (n - i)) := by
  have hmon : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdet := Matrix.det_eq_sign_charpoly_coeff (A : Matrix (Fin n) (Fin n) ℂ)
  rw [A.det_coe, Fintype.card_fin] at hdet
  have hc0 : (A : Matrix (Fin n) (Fin n) ℂ).charpoly.coeff 0 = (-1) ^ n := by
    have hmul := congrArg (fun z : ℂ ↦ (-1 : ℂ) ^ n * z) hdet.symm
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_one] at hmul
    exact hmul
  have hinv : (star ((A : Matrix (Fin n) (Fin n) ℂ).charpoly.coeff 0))⁻¹ = (-1 : ℂ) ^ n := by
    rw [hc0]
    simp only [star_pow, star_neg, star_one, ← inv_pow, inv_neg, inv_one]
  rw [isCReciprocal_iff_coeff_eq hmon, hdeg, hinv]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rw [hc0]; exact pow_ne_zero n (by norm_num), h⟩⟩

/-! ### Section 2: Conjugate reversibility and strong conjugate reversibility in `SL(n, ℂ)` -/

/-- Entrywise conjugation of `g : SL(n, ℂ)` coerces to `Matrix.map (starRingEnd ℂ)` on the
underlying matrix. -/
theorem coe_map_starRingEnd {n : ℕ} (g : SL(n, ℂ)) :
    ((map (starRingEnd ℂ) g : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
      (g : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) :=
  rfl

/-- Entrywise complex conjugation on `SL(n, ℂ)` is an involution. -/
@[simp]
theorem map_starRingEnd_invol {n : ℕ} (g : SL(n, ℂ)) :
    map (starRingEnd ℂ) (map (starRingEnd ℂ) g) = g := by
  ext i j
  simp

/-- An element `h : SL(n, ℂ)` conjugate-reverses `g : SL(n, ℂ)` if
`h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹`. -/
def cReverses {n : ℕ} (g h : SL(n, ℂ)) : Prop :=
  h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹

/-- Definitional characterization of `cReverses`. -/
theorem cReverses_def {n : ℕ} (g h : SL(n, ℂ)) :
    cReverses g h ↔ h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹ :=
  Iff.rfl

/-- An element `h : SL(n, ℂ)` is an involutory `c`-symmetry if `h * map (starRingEnd ℂ) h = 1`. -/
def IsInvolutoryCSymmetry {n : ℕ} (h : SL(n, ℂ)) : Prop :=
  h * map (starRingEnd ℂ) h = 1

/-- Definitional characterization of `IsInvolutoryCSymmetry`. -/
theorem isInvolutoryCSymmetry_def {n : ℕ} (h : SL(n, ℂ)) :
    IsInvolutoryCSymmetry h ↔ h * map (starRingEnd ℂ) h = 1 :=
  Iff.rfl

/-- An element `g : SL(n, ℂ)` is conjugate reversible (`c`-reversible) if there exists
`h : SL(n, ℂ)` such that `h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹`. -/
def IsCReversible {n : ℕ} (g : SL(n, ℂ)) : Prop :=
  ∃ h : SL(n, ℂ), h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹

/-- Definitional characterization of `IsCReversible`. -/
theorem isCReversible_def {n : ℕ} (g : SL(n, ℂ)) :
    IsCReversible g ↔ ∃ h : SL(n, ℂ), h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹ :=
  Iff.rfl

/-- An element `g : SL(n, ℂ)` is strongly `c`-reversible if it is conjugate-reversed by some
involutory `c`-symmetry `h : SL(n, ℂ)`. -/
def IsStronglyCReversible {n : ℕ} (g : SL(n, ℂ)) : Prop :=
  ∃ h : SL(n, ℂ), h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹ ∧ h * map (starRingEnd ℂ) h = 1

/-- Definitional characterization of `IsStronglyCReversible`. -/
theorem isStronglyCReversible_def {n : ℕ} (g : SL(n, ℂ)) :
    IsStronglyCReversible g ↔
      ∃ h : SL(n, ℂ), h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹ ∧ h * map (starRingEnd ℂ) h = 1 :=
  Iff.rfl

/-- Every strongly `c`-reversible element of `SL(n, ℂ)` is `c`-reversible. -/
theorem IsStronglyCReversible.isCReversible {n : ℕ} {g : SL(n, ℂ)}
    (hg : IsStronglyCReversible g) : IsCReversible g :=
  ⟨hg.choose, hg.choose_spec.1⟩

/-- If `h` is an involutory `c`-symmetry, then `map (starRingEnd ℂ) h * h = 1`. -/
theorem IsInvolutoryCSymmetry.star_mul_eq_one {n : ℕ} {h : SL(n, ℂ)}
    (hh : IsInvolutoryCSymmetry h) : map (starRingEnd ℂ) h * h = 1 := by
  rw [isInvolutoryCSymmetry_def] at hh
  rw [eq_inv_of_mul_eq_one_right hh, inv_mul_cancel]

/-- The inverse of an involutory `c`-symmetry is an involutory `c`-symmetry. -/
theorem IsInvolutoryCSymmetry.inv {n : ℕ} {h : SL(n, ℂ)} (hh : IsInvolutoryCSymmetry h) :
    IsInvolutoryCSymmetry h⁻¹ := by
  rw [isInvolutoryCSymmetry_def, map_inv]
  simpa [mul_inv_rev] using congrArg Inv.inv hh.star_mul_eq_one

/-- Conjugating a `c`-reversible element in `SL(n, ℂ)` yields a `c`-reversible element. -/
theorem IsCReversible.conj {n : ℕ} {g : SL(n, ℂ)} (hg : IsCReversible g) (k : SL(n, ℂ)) :
    IsCReversible (k * g * k⁻¹) := by
  obtain ⟨h, hh⟩ := hg
  refine ⟨map (starRingEnd ℂ) k * h * k⁻¹, ?_⟩
  calc map (starRingEnd ℂ) k * h * k⁻¹ * (k * g * k⁻¹) * (map (starRingEnd ℂ) k * h * k⁻¹)⁻¹
      = map (starRingEnd ℂ) k * (h * g * h⁻¹) * (map (starRingEnd ℂ) k)⁻¹ := by group
    _ = (map (starRingEnd ℂ) (k * g * k⁻¹))⁻¹ := by
        rw [hh]; simp [map_mul, map_inv, mul_assoc]

/-- Conjugating a strongly `c`-reversible element in `SL(n, ℂ)` yields a strongly `c`-reversible
element. -/
theorem IsStronglyCReversible.conj {n : ℕ} {g : SL(n, ℂ)} (hg : IsStronglyCReversible g)
    (k : SL(n, ℂ)) : IsStronglyCReversible (k * g * k⁻¹) := by
  obtain ⟨h, hh, hsym⟩ := hg
  refine ⟨map (starRingEnd ℂ) k * h * k⁻¹, ?_, ?_⟩
  · calc map (starRingEnd ℂ) k * h * k⁻¹ * (k * g * k⁻¹) * (map (starRingEnd ℂ) k * h * k⁻¹)⁻¹
        = map (starRingEnd ℂ) k * (h * g * h⁻¹) * (map (starRingEnd ℂ) k)⁻¹ := by group
      _ = (map (starRingEnd ℂ) (k * g * k⁻¹))⁻¹ := by
          rw [hh]; simp [map_mul, map_inv, mul_assoc]
  · calc (map (starRingEnd ℂ) k * h * k⁻¹) * map (starRingEnd ℂ) (map (starRingEnd ℂ) k * h * k⁻¹)
        = map (starRingEnd ℂ) k * (h * map (starRingEnd ℂ) h) * (map (starRingEnd ℂ) k)⁻¹ := by
          simp [map_mul, map_inv]; group
      _ = 1 := by rw [hsym]; group

/-- An element of `SL(n, ℂ)` is strongly `c`-reversible if and only if it is a product of two
involutory `c`-symmetries. -/
theorem isStronglyCReversible_iff_exists_mul_involutoryCSymmetry {n : ℕ} (g : SL(n, ℂ)) :
    IsStronglyCReversible g ↔
      ∃ a b : SL(n, ℂ), IsInvolutoryCSymmetry a ∧ IsInvolutoryCSymmetry b ∧ g = a * b := by
  constructor
  · rintro ⟨h, hh, hsym⟩
    refine ⟨h⁻¹, (map (starRingEnd ℂ) g)⁻¹ * h, IsInvolutoryCSymmetry.inv hsym, ?_,
      by rw [← hh]; group⟩
    rw [isInvolutoryCSymmetry_def, map_mul, map_inv, map_starRingEnd_invol]
    have hmul : (map (starRingEnd ℂ) g)⁻¹ * h * g⁻¹ = h := by rw [← hh]; group
    calc (map (starRingEnd ℂ) g)⁻¹ * h * (g⁻¹ * map (starRingEnd ℂ) h)
        = ((map (starRingEnd ℂ) g)⁻¹ * h * g⁻¹) * map (starRingEnd ℂ) h := by group
      _ = 1 := by rw [hmul, hsym]
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a⁻¹, ?_, IsInvolutoryCSymmetry.inv ha⟩
    have ha' : (map (starRingEnd ℂ) a)⁻¹ = a := (eq_inv_of_mul_eq_one_left ha).symm
    have hb' : (map (starRingEnd ℂ) b)⁻¹ = b := (eq_inv_of_mul_eq_one_left hb).symm
    calc a⁻¹ * (a * b) * (a⁻¹)⁻¹ = b * a := by group
      _ = (map (starRingEnd ℂ) (a * b))⁻¹ := by simp [map_mul, ha', hb']

/-! ### Section 3: Dynamical classification in `SL(n, ℂ)` -/

/-- An element `g : SL(n, ℂ)` is elliptic if it is semisimple and all eigenvalues lie on the unit
circle. -/
def IsElliptic {n : ℕ} (g : SL(n, ℂ)) : Prop :=
  Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) ∧
    ∀ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ = 1

/-- Definitional characterization of `IsElliptic`. -/
theorem isElliptic_def {n : ℕ} (g : SL(n, ℂ)) :
    IsElliptic g ↔
      Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) ∧
        ∀ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ = 1 :=
  Iff.rfl

/-- An element `g : SL(n, ℂ)` is parabolic if it is not semisimple and all eigenvalues lie on the
unit circle. -/
def IsParabolic {n : ℕ} (g : SL(n, ℂ)) : Prop :=
  ¬ Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) ∧
    ∀ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ = 1

/-- Definitional characterization of `IsParabolic`. -/
theorem isParabolic_def {n : ℕ} (g : SL(n, ℂ)) :
    IsParabolic g ↔
      ¬ Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) ∧
        ∀ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ = 1 :=
  Iff.rfl

/-- An element `g : SL(n, ℂ)` is loxodromic if it is semisimple and has at least one eigenvalue
not on the unit circle. -/
def IsLoxodromic {n : ℕ} (g : SL(n, ℂ)) : Prop :=
  Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) ∧
    ∃ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ ≠ 1

/-- Definitional characterization of `IsLoxodromic`. -/
theorem isLoxodromic_def {n : ℕ} (g : SL(n, ℂ)) :
    IsLoxodromic g ↔
      Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) ∧
        ∃ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ ≠ 1 :=
  Iff.rfl

/-- An element `g : SL(n, ℂ)` is loxoparabolic if it is not semisimple and has at least one
eigenvalue not on the unit circle. -/
def IsLoxoparabolic {n : ℕ} (g : SL(n, ℂ)) : Prop :=
  ¬ Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) ∧
    ∃ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ ≠ 1

/-- Definitional characterization of `IsLoxoparabolic`. -/
theorem isLoxoparabolic_def {n : ℕ} (g : SL(n, ℂ)) :
    IsLoxoparabolic g ↔
      ¬ Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) ∧
        ∃ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ ≠ 1 :=
  Iff.rfl

/-- Every element of `SL(n, ℂ)` belongs to at least one and at most one of the four dynamical
classes (`IsElliptic`, `IsParabolic`, `IsLoxodromic`, `IsLoxoparabolic`). -/
theorem classification_exhaustive_exclusive {n : ℕ} (g : SL(n, ℂ)) :
    (IsElliptic g ∨ IsParabolic g ∨ IsLoxodromic g ∨ IsLoxoparabolic g) ∧
      ¬ (IsElliptic g ∧ IsParabolic g) ∧
      ¬ (IsElliptic g ∧ IsLoxodromic g) ∧
      ¬ (IsElliptic g ∧ IsLoxoparabolic g) ∧
      ¬ (IsParabolic g ∧ IsLoxodromic g) ∧
      ¬ (IsParabolic g ∧ IsLoxoparabolic g) ∧
      ¬ (IsLoxodromic g ∧ IsLoxoparabolic g) := by
  by_cases hss : Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) <;>
  by_cases hun : ∀ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ = 1
  · exact ⟨Or.inl ⟨hss, hun⟩, by simp [isElliptic_def, isParabolic_def, isLoxodromic_def,
      isLoxoparabolic_def, hss]⟩
  · have hex : ∃ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ ≠ 1 := by
      push Not at hun; exact hun
    exact ⟨Or.inr (Or.inr (Or.inl ⟨hss, hex⟩)), by simp [isElliptic_def, isParabolic_def,
      isLoxodromic_def, isLoxoparabolic_def, hss]⟩
  · exact ⟨Or.inr (Or.inl ⟨hss, hun⟩), by simp [isElliptic_def, isParabolic_def, isLoxodromic_def,
      isLoxoparabolic_def, hss]⟩
  · have hex : ∃ μ ∈ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ ≠ 1 := by
      push Not at hun; exact hun
    exact ⟨Or.inr (Or.inr (Or.inr ⟨hss, hex⟩)), by simp [isElliptic_def, isParabolic_def,
      isLoxodromic_def, isLoxoparabolic_def, hss]⟩

/-- An element `g : SL(n, ℂ)` is regular if its characteristic polynomial is squarefree. -/
def IsRegular {n : ℕ} (g : SL(n, ℂ)) : Prop :=
  Squarefree (g : Matrix (Fin n) (Fin n) ℂ).charpoly

/-- Definitional characterization of `IsRegular`. -/
theorem isRegular_def {n : ℕ} (g : SL(n, ℂ)) :
    IsRegular g ↔ Squarefree (g : Matrix (Fin n) (Fin n) ℂ).charpoly :=
  Iff.rfl

/-- An element of `SL(n, ℂ)` is regular if and only if its characteristic polynomial has no
repeated roots. -/
theorem isRegular_iff_nodup_roots {n : ℕ} (g : SL(n, ℂ)) :
    IsRegular g ↔ (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.Nodup := by
  have hne : (g : Matrix (Fin n) (Fin n) ℂ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hsp : (g : Matrix (Fin n) (Fin n) ℂ).charpoly.Splits := IsAlgClosed.splits _
  rw [isRegular_def, ← PerfectField.separable_iff_squarefree,
    Polynomial.nodup_roots_iff_of_splits hne hsp]

/-- Every regular element of `SL(n, ℂ)` is semisimple. -/
theorem IsRegular.isSemisimple {n : ℕ} {g : SL(n, ℂ)} (hg : IsRegular g) :
    Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [isRegular_def, ← Matrix.charpoly_toLin'] at hg
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hg
    (LinearMap.aeval_self_charpoly (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)))

/-- An element `g : SL(n, ℂ)` is `k`-loxodromic if `2 * k ≤ n` and the roots of its characteristic
polynomial consist of `k` pairs `(r j * exp (I * θ j), (r j)⁻¹ * exp (I * θ j))` with `1 < r j`
and `n - 2 * k` unit-modulus complex numbers `μ j`. -/
def IsKLoxodromic {n : ℕ} (k : ℕ) (g : SL(n, ℂ)) : Prop :=
  2 * k ≤ n ∧
    ∃ (r : Fin k → ℝ) (θ : Fin k → ℝ) (μ : Fin (n - 2 * k) → ℂ),
      (∀ j, 1 < r j) ∧
      (∀ j, ‖μ j‖ = 1) ∧
      (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots =
        (Finset.univ.val.map fun j ↦ (r j : ℂ) * Complex.exp (Complex.I * θ j)) +
          (Finset.univ.val.map fun j ↦ ((r j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j)) +
          (Finset.univ.val.map μ)

/-- Definitional characterization of `IsKLoxodromic`. -/
theorem isKLoxodromic_def {n : ℕ} (k : ℕ) (g : SL(n, ℂ)) :
    IsKLoxodromic k g ↔
      2 * k ≤ n ∧
        ∃ (r : Fin k → ℝ) (θ : Fin k → ℝ) (μ : Fin (n - 2 * k) → ℂ),
          (∀ j, 1 < r j) ∧
          (∀ j, ‖μ j‖ = 1) ∧
          (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots =
            (Finset.univ.val.map fun j ↦ (r j : ℂ) * Complex.exp (Complex.I * θ j)) +
              (Finset.univ.val.map fun j ↦ ((r j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j)) +
              (Finset.univ.val.map μ) :=
  Iff.rfl

private lemma norm_ofReal_mul_exp_I_mul {r : ℝ} (θ : ℝ) (hr : 0 < r) :
    ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ = r := by
  rw [norm_mul, Complex.norm_of_nonneg hr.le, mul_comm Complex.I (θ : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma star_inv_ofReal_mul_exp_I_mul {r : ℝ} (θ : ℝ) :
    (star ((r : ℂ) * Complex.exp (Complex.I * θ)))⁻¹ =
      ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * θ) := by
  have hstar :
      star ((r : ℂ) * Complex.exp (Complex.I * θ)) =
        (r : ℂ) * Complex.exp (-Complex.I * θ) := by
    change (starRingEnd ℂ) ((r : ℂ) * Complex.exp (Complex.I * θ)) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [mul_comm]
  rw [hstar, mul_inv, ← Complex.ofReal_inv, ← Complex.exp_neg, neg_mul, neg_neg]

private lemma exists_fin_map_eq {α : Type*} (m : Multiset α) :
    ∃ f : Fin m.card → α, m = Finset.univ.val.map f := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m
  refine ⟨fun j ↦ l[j.1], ?_⟩
  change (l : Multiset α) = Finset.univ.val.map (fun j : Fin l.length ↦ l[j.1])
  rw [Fin.univ_def, Multiset.map_coe, Multiset.coe_eq_coe]
  exact (List.ext_get (by simp) fun i _ _ ↦ by simp :
    l = List.map (fun j : Fin l.length ↦ l[j.1]) (List.finRange l.length)) ▸ List.Perm.refl l

private lemma multiset_filter_trichotomy {α : Type*} (m : Multiset α) (f : α → ℝ) :
    m = m.filter (fun x ↦ 1 < f x) + m.filter (fun x ↦ f x < 1) +
      m.filter (fun x ↦ f x = 1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.filter_cons]
    rcases lt_trichotomy (f a) 1 with hlt | heq | hgt <;>
    · split_ifs <;> try linarith
      nth_rw 1 [ih]; rw [← Multiset.singleton_add]; abel

/-- An element `g : SL(n, ℂ)` is `k`-loxodromic if and only if its characteristic polynomial is
`c`-reciprocal and has exactly `k` roots (counted with multiplicity) of modulus strictly greater
than `1`. -/
theorem isKLoxodromic_iff_isCReciprocal_and_card_gt_one {n : ℕ} (k : ℕ) (g : SL(n, ℂ)) :
    IsKLoxodromic k g ↔
      IsCReciprocal (g : Matrix (Fin n) (Fin n) ℂ).charpoly ∧
        (Multiset.filter (fun z : ℂ ↦ 1 < ‖z‖)
          (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots).card = k := by
  have hchar_ne : (g : Matrix (Fin n) (Fin n) ℂ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have heval0 : (g : Matrix (Fin n) (Fin n) ℂ).charpoly.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hdet := Matrix.det_eq_sign_charpoly_coeff (g : Matrix (Fin n) (Fin n) ℂ)
    rw [g.det_coe] at hdet; intro h0; rw [h0, mul_zero] at hdet; exact one_ne_zero hdet
  constructor
  · rintro ⟨hk, r, θ, μ, hr, hμ, hroots⟩
    have hmap_eq :
        (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.map (fun z : ℂ ↦ (star z)⁻¹) =
          (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots := by
      rw [hroots, Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_map,
        Multiset.map_map]
      have h1 :
          ((fun z : ℂ ↦ (star z)⁻¹) ∘ fun j : Fin k ↦ (r j : ℂ) * Complex.exp (Complex.I * θ j)) =
            fun j : Fin k ↦ ((r j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j) := funext fun j ↦ by
        simpa [Complex.ofReal_inv] using star_inv_ofReal_mul_exp_I_mul (r := r j) (θ j)
      have h2 :
          ((fun z : ℂ ↦ (star z)⁻¹) ∘ fun j : Fin k ↦
              ((r j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j)) =
            fun j : Fin k ↦ (r j : ℂ) * Complex.exp (Complex.I * θ j) := funext fun j ↦ by
        simpa [Complex.ofReal_inv, inv_inv] using star_inv_ofReal_mul_exp_I_mul (r := (r j)⁻¹) (θ j)
      have h3 : ((fun z : ℂ ↦ (star z)⁻¹) ∘ μ) = μ := funext fun j ↦ by
        have hsq : star (μ j) * μ j = 1 := by
          rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ j]
          simp
        exact (eq_inv_of_mul_eq_one_right hsq).symm
      rw [h1, h2, h3]; abel
    refine ⟨(isCReciprocal_iff_roots hchar_ne).mpr ⟨heval0, hmap_eq.symm⟩, ?_⟩
    rw [hroots, Multiset.filter_add, Multiset.filter_add]
    have hf1 : Multiset.filter (fun z : ℂ ↦ 1 < ‖z‖)
          (Finset.univ.val.map fun j ↦ (r j : ℂ) * Complex.exp (Complex.I * θ j)) =
        Finset.univ.val.map fun j ↦ (r j : ℂ) * Complex.exp (Complex.I * θ j) := by
      rw [Multiset.filter_eq_self]; rintro z hz; obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hz
      rw [norm_ofReal_mul_exp_I_mul (θ j) (zero_lt_one.trans (hr j))]; exact hr j
    have hf2 : Multiset.filter (fun z : ℂ ↦ 1 < ‖z‖)
          (Finset.univ.val.map fun j ↦ ((r j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j)) = 0 := by
      rw [Multiset.filter_eq_nil]; rintro z hz; obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hz
      rw [← Complex.ofReal_inv,
        norm_ofReal_mul_exp_I_mul (θ j) (inv_pos.mpr (zero_lt_one.trans (hr j))), not_lt]
      exact (inv_lt_one_of_one_lt₀ (hr j)).le
    have hf3 : Multiset.filter (fun z : ℂ ↦ 1 < ‖z‖) (Finset.univ.val.map μ) = 0 := by
      rw [Multiset.filter_eq_nil]
      rintro z hz; obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hz; rw [hμ j]; exact lt_irrefl 1
    rw [hf1, hf2, hf3, add_zero, add_zero, Multiset.card_map, ← Finset.card_def, Finset.card_fin]
  · rintro ⟨hrec, hcard⟩
    obtain ⟨-, hmap⟩ := (isCReciprocal_iff_roots hchar_ne).mp hrec
    set s := (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots
    set s_gt := s.filter (fun z : ℂ ↦ 1 < ‖z‖)
    set s_lt := s.filter (fun z : ℂ ↦ ‖z‖ < 1)
    set s_eq := s.filter (fun z : ℂ ↦ ‖z‖ = 1)
    have h0_notMem : (0 : ℂ) ∉ s := fun h0 ↦ heval0 ((Polynomial.mem_roots hchar_ne).mp h0)
    have hs_lt_eq : s_lt = s_gt.map (fun z : ℂ ↦ (star z)⁻¹) := by
      have hflt : s_lt = (s.map (fun z : ℂ ↦ (star z)⁻¹)).filter (fun w : ℂ ↦ ‖w‖ < 1) := by
        dsimp [s_lt]; (conv_lhs => rw [hmap]); simp only [starRingEnd_apply]
      rw [hflt, Multiset.filter_map]
      exact congrArg (Multiset.map _) <| Multiset.filter_congr fun z hz ↦ by
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ h0_notMem (h0 ▸ hz)
        rw [Function.comp_apply, norm_inv, ← starRingEnd_apply, Complex.norm_conj, inv_lt_one_iff₀]
        exact ⟨fun h ↦ h.resolve_left hnz.not_ge, Or.inr⟩
    have hs_decomp : s = s_gt + s_lt + s_eq := multiset_filter_trichotomy s (fun z : ℂ ↦ ‖z‖)
    have hs_card : s.card = n := by
      rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin]
    have hcard_sum : s_gt.card + s_lt.card + s_eq.card = n := by
      rw [← Multiset.card_add, ← Multiset.card_add, ← hs_decomp, hs_card]
    have hcard_lt : s_lt.card = k := by rw [hs_lt_eq, Multiset.card_map, hcard]
    have hk : 2 * k ≤ n := by omega
    have hcard_eq : s_eq.card = n - 2 * k := by omega
    obtain ⟨z_fn, hz_fn⟩ := exists_fin_map_eq s_gt
    obtain ⟨μ_fn, hμ_fn⟩ := exists_fin_map_eq s_eq
    let e_k : Fin k ≃ Fin s_gt.card := finCongr hcard.symm
    let e_eq : Fin (n - 2 * k) ≃ Fin s_eq.card := finCongr hcard_eq.symm
    let r : Fin k → ℝ := fun j ↦ ‖z_fn (e_k j)‖
    let θ : Fin k → ℝ := fun j ↦ Complex.arg (z_fn (e_k j))
    let μ : Fin (n - 2 * k) → ℂ := fun j ↦ μ_fn (e_eq j)
    have hr : ∀ j, 1 < r j := fun j ↦ by
      have hmem : z_fn (e_k j) ∈ Finset.univ.val.map z_fn :=
        Multiset.mem_map_of_mem _ (Finset.mem_univ (e_k j))
      rw [← hz_fn] at hmem; exact (Multiset.mem_filter.mp hmem).2
    have hμ : ∀ j, ‖μ j‖ = 1 := fun j ↦ by
      have hmem : μ_fn (e_eq j) ∈ Finset.univ.val.map μ_fn :=
        Multiset.mem_map_of_mem _ (Finset.mem_univ (e_eq j))
      rw [← hμ_fn] at hmem; exact (Multiset.mem_filter.mp hmem).2
    have hmap_equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β),
        Finset.univ.val.map e = Finset.univ.val := fun e ↦
      congrArg Finset.val (by ext x; simp : Finset.univ.map e.toEmbedding = Finset.univ)
    refine ⟨hk, r, θ, μ, hr, hμ, ?_⟩
    have hgt_map :
        s_gt = Finset.univ.val.map fun j : Fin k ↦ (r j : ℂ) * Complex.exp (Complex.I * θ j) := by
      rw [hz_fn]
      have heq_fn : (fun j : Fin k ↦ (r j : ℂ) * Complex.exp (Complex.I * θ j)) = z_fn ∘ e_k :=
        funext fun j ↦ by dsimp [r, θ]; rw [mul_comm Complex.I _, Complex.norm_mul_exp_arg_mul_I]
      rw [heq_fn, ← Multiset.map_map, hmap_equiv e_k]
    have hlt_map :
        s_lt = Finset.univ.val.map fun j : Fin k ↦
          ((r j)⁻¹ : ℂ) * Complex.exp (Complex.I * θ j) := by
      rw [hs_lt_eq, hgt_map, Multiset.map_map]
      refine congrArg (fun f ↦ Finset.univ.val.map f) (funext fun j ↦ ?_)
      simpa [Complex.ofReal_inv] using star_inv_ofReal_mul_exp_I_mul (r := r j) (θ j)
    have heq_map : s_eq = Finset.univ.val.map μ := by
      rw [hμ_fn]
      change Finset.univ.val.map μ_fn = Finset.univ.val.map (μ_fn ∘ e_eq)
      rw [← Multiset.map_map, hmap_equiv e_eq]
    rw [← hgt_map, ← hlt_map, ← heq_map]; exact hs_decomp

end Papers.arxiv_2506_15336
