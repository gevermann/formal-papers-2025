module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01349.InverseCotangent
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TauCeti.NumberTheory.Cyclotomic.Adjoin

import PaperLib.NumberTheory.ArithmeticHyperbolic.MaximalRealCyclotomic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.Aut

/-!
# Cyclotomic Galois Action, Linear Independence, and Subfield Generation

This module formalizes the Galois-theoretic results of Section 2 of Kurt Girstmair's
*"Hecke's inverse cotangent numbers"* (`arXiv:2503.01349`), establishing cyclotomic membership of
$\mathrm{ct}_j^{(r)}$ and $\widehat{\mathrm{ct}}_j^{(r)}$, the Galois actions
$\sigma_k(\mathrm{ct}_j^{(r)}) = \mathrm{ct}_{kj}^{(r)}$ (`2.9`) and
$\sigma_k(\widehat{\mathrm{ct}}_j^{(r)}) = \widehat{\mathrm{ct}}_{jk^*}^{(r)}$ (`2.9.1`),
$\mathbb{Q}$-linear independence over $\mathcal{R}$, and Proposition 1.1 (`p1.1`) identifying
$\mathbb{Q}(\widehat{\mathrm{ct}}_j^{(r)})$ with $\mathbb{Q}(\zeta_n)$ or
$\mathbb{Q}(\zeta_n + \zeta_n^{-1})$.

## Main declarations

* `Papers.«arxiv-2503.01349».cotangentNum_mem_cycField`,
  `Papers.«arxiv-2503.01349».invCotangentNum_mem_cycField`: membership of $\mathrm{ct}_j^{(r)}$
  and $\widehat{\mathrm{ct}}_j^{(r)}$ in $\mathbb{Q}(\zeta_n)$.
* `Papers.«arxiv-2503.01349».galAut`, `Papers.«arxiv-2503.01349».galAut_zetaCyc`,
  `Papers.«arxiv-2503.01349».galAut_neg_one_eq_star`: the cyclotomic Galois automorphism
  $\sigma_k : \zeta_n \mapsto \zeta_n^k$ and complex conjugation $\sigma_{-1}$.
* `Papers.«arxiv-2503.01349».galAut_cotangentNum`,
  `Papers.«arxiv-2503.01349».galAut_invCotangentNum`: the Galois action formulas (`2.9`) and
  (`2.9.1`).
* `Papers.«arxiv-2503.01349».linearIndependent_cotangentNum`,
  `Papers.«arxiv-2503.01349».linearIndependent_invCotangentNum`: $\mathbb{Q}$-linear independence
  of $\{\mathrm{ct}_j^{(r)} \mid j \in \mathcal{R}\}$ and
  $\{\widehat{\mathrm{ct}}_j^{(r)} \mid j \in \mathcal{R}\}$.
* `Papers.«arxiv-2503.01349».finrank_maxRealCycField_and_mem_iff`,
  `Papers.«arxiv-2503.01349».adjoin_invCotangentNum_eq`: degree and real-fixed characterization of
  $\mathbb{Q}(\zeta_n + \zeta_n^{-1})$, and Proposition 1.1 (`p1.1`).

## Source correspondence

* `main.tex` (`arXiv:2503.01349`):
  - Eq. `(2.9)`–`(2.9.1)`: `galAut_cotangentNum`, `galAut_invCotangentNum`,
    `linearIndependent_cotangentNum`, `linearIndependent_invCotangentNum`.
  - Proposition 2 (`p1.1`): `adjoin_invCotangentNum_eq`.
-/

@[expose] public section

open Complex Filter Finset IntermediateField Matrix
open scoped Topology ArithmeticFunction.Moebius Cyclotomic Real

namespace Papers.arxiv_2503_01349

/-! ### Cyclotomic Membership, Galois Action (`2.9`, `2.9.1`), and Proposition 1.1 (`p1.1`) -/

/-- For `n ≥ 3`, `r ≥ 1`, and `¬ n ∣ j`, $\mathrm{ct}_j^{(r)} \in \mathbb{Q}(\zeta_n)$. -/
theorem cotangentNum_mem_cycField {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) {j : ℤ}
    (hjn : ¬ (n : ℤ) ∣ j) :
    cotangentNum n r j ∈ cycField n := by
  have hn0 : 0 < n := by omega
  have h1 : cotangentNum n 1 j ∈ cycField n := by
    rw [cotangentNum_one_eq_div_zetaCyc hn0 hjn]
    exact div_mem (add_mem (one_mem _) (zpow_mem (zetaCyc_mem_cycField n) j))
      (sub_mem (one_mem _) (zpow_mem (zetaCyc_mem_cycField n) j))
  rw [cotangentNum_eq_aeval hn0 hr hjn]
  have hval : ((Polynomial.aeval (⟨cotangentNum n 1 j, h1⟩ : cycField n)
      (Polynomial.iCotDerivPoly (r - 1)) : cycField n) : ℂ) =
      Polynomial.aeval (cotangentNum n 1 j) (Polynomial.iCotDerivPoly (r - 1)) :=
    algHom_aeval_int (cycField n).val ⟨cotangentNum n 1 j, h1⟩ (Polynomial.iCotDerivPoly (r - 1))
  exact hval ▸ (Polynomial.aeval (⟨cotangentNum n 1 j, h1⟩ : cycField n)
    (Polynomial.iCotDerivPoly (r - 1))).2

/-- For `n ≥ 3`, `r ≥ 1`, and `IsCoprime j n`,
$\widehat{\mathrm{ct}}_j^{(r)} \in \mathbb{Q}(\zeta_n)$. -/
theorem invCotangentNum_mem_cycField {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) {j : ℤ}
    (hj : IsCoprime j n) :
    invCotangentNum n r j ∈ cycField n := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  let M : Matrix (halfResidues n) (halfResidues n) (cycField n) :=
    Matrix.of fun a b ↦
      ⟨cotangentMatrix n r a b, by
        rw [cotangentMatrix_apply hn hr]
        have hcop_b : IsCoprime (b.1 : ℤ) n :=
          Int.isCoprime_iff_nat_coprime.mpr (mem_halfResidues_iff.mp b.2).2.2
        have hcop : IsCoprime ((a.1 : ℤ) * (invMod n b.1 : ℤ)) n :=
          IsCoprime.mul_left (Int.isCoprime_iff_nat_coprime.mpr (mem_halfResidues_iff.mp a.2).2.2)
            (isCoprime_of_mul_modEq_one (mul_invMod_modEq hcop_b))
        exact cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn hcop)⟩
  have hmap : M.map (cycField n).val.toRingHom = cotangentMatrix n r := by
    ext a b; rfl
  have hdet : M.det ≠ 0 := by
    intro h0
    have hdetC : (cotangentMatrix n r).det = 0 := by
      rw [← hmap]
      exact (RingHom.map_det (cycField n).val.toRingHom M).symm.trans (by rw [h0, map_zero])
    exact Matrix.det_ne_zero_of_right_inverse (cotangentMatrix_mul_invCotangentMatrix hn hr) hdetC
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hCinv : cotangentMatrix n r * (M⁻¹.map (cycField n).val.toRingHom) = 1 := by
    rw [← hmap, ← Matrix.map_mul, hMinv, Matrix.map_one _ (map_zero _) (map_one _)]
  have heq_inv : invCotangentMatrix n r = M⁻¹.map (cycField n).val.toRingHom := by
    rw [invCotangentMatrix_eq_inv hn hr, Matrix.inv_eq_right_inv hCinv]
  have hmem_half (l : halfResidues n) : invCotangentNum n r (l.1 : ℤ) ∈ cycField n := by
    have h1 : (1 : ℕ) ∈ halfResidues n := one_mem_halfResidues hn
    have hinv1 : invMod n 1 = 1 := by
      have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
      have hmod := mul_invMod_modEq (n := n) (j := 1) isCoprime_one_left
      rw [one_mul, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_one] at hmod
      have hle := invMod_mem_Icc (n := n) 1
      have hlt : invMod n 1 < n := by
        by_contra hge
        have heq_n : invMod n 1 = n := by omega
        rw [heq_n, ZMod.natCast_self] at hmod
        exact zero_ne_one' (ZMod n) hmod
      have hmod' : ((invMod n 1 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        simpa only [Nat.cast_one] using hmod
      rw [ZMod.natCast_eq_natCast_iff] at hmod'
      exact Nat.ModEq.eq_of_lt_of_lt hmod' hlt (by omega)
    have hentry := congrFun (congrFun heq_inv l) ⟨1, h1⟩
    rw [invCotangentMatrix_apply hn l ⟨1, h1⟩] at hentry
    change invCotangentNum n r ((l.1 : ℤ) * (invMod n 1 : ℤ)) = ((M⁻¹ l ⟨1, h1⟩ : cycField n) : ℂ)
      at hentry
    rw [hinv1, Nat.cast_one, mul_one] at hentry
    rw [hentry]
    exact (M⁻¹ l ⟨1, h1⟩).2
  let u := unitOfIsCoprime n hj
  have hj_mod : j ≡ ((u : ZMod n).val : ℤ) [ZMOD n] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
      val_unitOfIsCoprime]
  rw [invCotangentNum_congr n r hj_mod]
  rcases (halfResiduesSumEquivUnits n hn).surjective u with ⟨l | l, hl⟩
  · have hval : ((u : ZMod n).val : ℤ) = (l.1 : ℤ) := by
      have hu_eq : (u : ZMod n) = (l.1 : ZMod n) := by
        rw [← hl, halfResiduesSumEquivUnits_apply_inl, val_halfResiduesUnit]
      rw [hu_eq, ZMod.val_natCast_of_lt (pos_and_lt_of_mem_halfResidues hn l.2).2]
    rw [hval]
    exact hmem_half l
  · have hmod_neg : (((u : ZMod n).val : ℤ)) ≡ -(l.1 : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, ← hl,
        halfResiduesSumEquivUnits_apply_inr, Units.val_neg, val_halfResiduesUnit, Int.cast_neg,
        Int.cast_natCast]
    have hcop_l : IsCoprime (l.1 : ℤ) n :=
      Int.isCoprime_iff_nat_coprime.mpr (mem_halfResidues_iff.mp l.2).2.2
    rw [invCotangentNum_congr n r hmod_neg, invCotangentNum_neg hn0 hr hcop_l]
    exact mul_mem (zpow_mem (neg_mem (one_mem _)) r) (hmem_half l)

/-- The Galois automorphism $\sigma_k \in \mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$ sending
$\zeta_n \mapsto \zeta_n^k$, for $\gcd(k, n) = 1$. -/
noncomputable def galAut (n : ℕ) [NeZero n] {k : ℤ} (hk : IsCoprime k n) :
    cycField n ≃ₐ[ℚ] cycField n :=
  have : IsCyclotomicExtension {n} ℚ (cycField n) := isCyclotomicExtension_cycField
  (IsCyclotomicExtension.autEquivPow (cycField n)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm (unitOfIsCoprime n hk)

/-- `galAut n hk` maps the generator `zetaCyc n` to `(zetaCyc n)^k`. -/
theorem galAut_zetaCyc (n : ℕ) [NeZero n] {k : ℤ} (hk : IsCoprime k n) :
    ((galAut n hk ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ : cycField n) : ℂ) =
      (zetaCyc n) ^ k := by
  have : IsCyclotomicExtension {n} ℚ (cycField n) := isCyclotomicExtension_cycField
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  let z : cycField n := ⟨zetaCyc n, zetaCyc_mem_cycField n⟩
  have hzpow : z ^ n = 1 := by
    ext
    change (zetaCyc n) ^ n = 1
    exact (isPrimitiveRoot_zetaCyc (NeZero.ne n)).pow_eq_one
  have hspec := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (cycField n) hirr
    (galAut n hk) hzpow
  have heq_u : IsCyclotomicExtension.autEquivPow (cycField n) hirr (galAut n hk) =
      unitOfIsCoprime n hk :=
    MulEquiv.apply_symm_apply _ _
  rw [heq_u] at hspec
  have hval : ((galAut n hk z : cycField n) : ℂ) =
      (zetaCyc n) ^ ((unitOfIsCoprime n hk : (ZMod n)ˣ) : ZMod n).val :=
    congrArg Subtype.val hspec
  rw [hval]
  have hmod : (((unitOfIsCoprime n hk : (ZMod n)ˣ) : ZMod n).val : ℤ) ≡ k [ZMOD n] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
      val_unitOfIsCoprime]
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
  have hk_eq : k = (((unitOfIsCoprime n hk : (ZMod n)ˣ) : ZMod n).val : ℤ) + (n : ℤ) * q := by
    linarith
  have hpow : (zetaCyc n) ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]
    exact (isPrimitiveRoot_zetaCyc (NeZero.ne n)).pow_eq_one
  rw [← zpow_natCast]
  conv_rhs => rw [hk_eq]
  rw [zpow_add₀ ((isPrimitiveRoot_zetaCyc (NeZero.ne n)).ne_zero (NeZero.ne n)),
    _root_.zpow_mul, hpow, _root_.one_zpow, mul_one]

/-- `galAut n (-1)` acts on `cycField n` as complex conjugation `star`. -/
theorem galAut_neg_one_eq_star (n : ℕ) [NeZero n] (x : cycField n) :
    ((galAut n (isCoprime_neg_one n) x : cycField n) : ℂ) = star (x : ℂ) := by
  have : IsCyclotomicExtension {n} ℚ (cycField n) := isCyclotomicExtension_cycField
  have hprim : IsPrimitiveRoot (⟨zetaCyc n, zetaCyc_mem_cycField n⟩ : cycField n) n :=
    IsPrimitiveRoot.of_map_of_injective (f := (cycField n).val)
      (isPrimitiveRoot_zetaCyc (NeZero.ne n)) Subtype.val_injective
  have hstar_mem : ∀ y : cycField n, star (y : ℂ) ∈ cycField n := by
    intro y
    have hle : cycField n ≤
        { carrier := {w : ℂ | star w ∈ cycField n}
          mul_mem' := fun {a b} ha hb ↦ by
            change star (a * b) ∈ cycField n
            rw [star_mul]
            exact mul_mem hb ha
          one_mem' := by change star (1 : ℂ) ∈ cycField n; simp
          add_mem' := fun {a b} ha hb ↦ by
            change star (a + b) ∈ cycField n
            rw [star_add]
            exact add_mem ha hb
          zero_mem' := by change star (0 : ℂ) ∈ cycField n; simp
          inv_mem' := fun {a} ha ↦ by
            change star a⁻¹ ∈ cycField n
            rw [star_inv₀]
            exact inv_mem ha
          algebraMap_mem' := fun q ↦ by
            change star (algebraMap ℚ ℂ q) ∈ cycField n
            rw [eq_ratCast, star_ratCast]
            exact _root_.algebraMap_mem (cycField n) q } := by
      rw [cycField_def, IntermediateField.adjoin_simple_le_iff]
      change star (zetaCyc n) ∈ cycField n
      rw [(isPrimitiveRoot_zetaCyc (NeZero.ne n)).star_eq_inv (NeZero.ne n)]
      exact inv_mem (zetaCyc_mem_cycField n)
    exact hle y.2
  let conjAlg : cycField n →ₐ[ℚ] cycField n :=
    { toFun := fun y ↦ ⟨star (y : ℂ), hstar_mem y⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp
      commutes' := fun q ↦ by ext; simp }
  have hagree : (galAut n (isCoprime_neg_one n)).toAlgHom = conjAlg := by
    apply (hprim.powerBasis ℚ).algHom_ext
    have hgen := hprim.powerBasis_gen ℚ
    ext
    change ((galAut n (isCoprime_neg_one n)) (hprim.powerBasis ℚ).gen : ℂ) =
      (conjAlg (hprim.powerBasis ℚ).gen : ℂ)
    rw [hgen, galAut_zetaCyc, _root_.zpow_neg_one]
    exact ((isPrimitiveRoot_zetaCyc (NeZero.ne n)).star_eq_inv (NeZero.ne n)).symm
  exact congrArg Subtype.val (AlgHom.congr_fun hagree x)

/-- Galois action $\sigma_k(\mathrm{ct}_j^{(r)}) = \mathrm{ct}_{k j}^{(r)}$ for `n ≥ 3`,
`r ≥ 1`, `IsCoprime k n`, and `¬ n ∣ j`. -/
theorem galAut_cotangentNum {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) {k j : ℤ}
    (hk : IsCoprime k n) (hjn : ¬ (n : ℤ) ∣ j) :
    ((galAut n hk ⟨cotangentNum n r j, cotangentNum_mem_cycField hn hr hjn⟩ : cycField n) : ℂ) =
      cotangentNum n r (k * j) := by
  have hn0 : 0 < n := by omega
  have hkj : ¬ (n : ℤ) ∣ (k * j) := fun hd ↦ hjn (hk.symm.dvd_of_dvd_mul_left hd)
  have h1 : ((galAut n hk ⟨cotangentNum n 1 j, cotangentNum_mem_cycField hn le_rfl hjn⟩ :
      cycField n) : ℂ) = cotangentNum n 1 (k * j) := by
    have hval1 : (⟨cotangentNum n 1 j, cotangentNum_mem_cycField hn le_rfl hjn⟩ : cycField n) =
        (1 + ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ ^ j) /
          (1 - ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ ^ j) := by
      ext
      exact cotangentNum_one_eq_div_zetaCyc hn0 hjn
    rw [hval1, map_div₀, map_add, map_sub, map_one, map_zpow₀]
    change (1 + ((galAut n hk ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ : cycField n) : ℂ) ^ j) /
      (1 - ((galAut n hk ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ : cycField n) : ℂ) ^ j) = _
    rw [galAut_zetaCyc, ← _root_.zpow_mul, cotangentNum_one_eq_div_zetaCyc hn0 hkj]
  have hval_r : (⟨cotangentNum n r j, cotangentNum_mem_cycField hn hr hjn⟩ : cycField n) =
      Polynomial.aeval (⟨cotangentNum n 1 j, cotangentNum_mem_cycField hn le_rfl hjn⟩ :
        cycField n) (Polynomial.iCotDerivPoly (r - 1)) := by
    ext
    change cotangentNum n r j = (cycField n).val (Polynomial.aeval _ _)
    rw [algHom_aeval_int (cycField n).val, cotangentNum_eq_aeval hn0 hr hjn]
    rfl
  rw [hval_r]
  have haev := algHom_aeval_int (galAut n hk).toAlgHom
    (⟨cotangentNum n 1 j, cotangentNum_mem_cycField hn le_rfl hjn⟩ : cycField n)
    (Polynomial.iCotDerivPoly (r - 1))
  change (cycField n).val ((galAut n hk).toAlgHom (Polynomial.aeval _ _)) = _
  rw [haev]
  change (cycField n).val (Polynomial.aeval _ _) = _
  rw [algHom_aeval_int (cycField n).val]
  change Polynomial.aeval
    ((galAut n hk ⟨cotangentNum n 1 j, cotangentNum_mem_cycField hn le_rfl hjn⟩ : cycField n) : ℂ)
    (Polynomial.iCotDerivPoly (r - 1)) = _
  rw [h1, cotangentNum_eq_aeval hn0 hr hkj]

/-- Galois action $\sigma_k(\widehat{\mathrm{ct}}_j^{(r)}) =
\widehat{\mathrm{ct}}_{j k^*}^{(r)}$ for `n ≥ 3`, `r ≥ 1`, `IsCoprime k n`, and `IsCoprime j n`. -/
theorem galAut_invCotangentNum {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) {k j : ℤ}
    (hk : IsCoprime k n) (hj : IsCoprime j n) :
    ((galAut n hk ⟨invCotangentNum n r j, invCotangentNum_mem_cycField hn hr hj⟩ :
        cycField n) : ℂ) =
      invCotangentNum n r (j * (invMod n k : ℤ)) := by
  have hn0 : 0 < n := by omega
  let uk : (ZMod n)ˣ := unitOfIsCoprime n hk
  suffices hgen : ∀ u : (ZMod n)ˣ,
      ((galAut n hk ⟨invCotangentNum n r ((u⁻¹ : (ZMod n)ˣ).val.val : ℤ),
          invCotangentNum_mem_cycField hn hr
            (ZMod.val_coe_unit_coprime u⁻¹).isCoprime⟩ :
        cycField n) : ℂ) =
      invCotangentNum n r ((((uk * u)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) by
    let uj : (ZMod n)ˣ := unitOfIsCoprime n hj
    have h1 : j ≡ ((uj⁻¹)⁻¹ : (ZMod n)ˣ).val.val [ZMOD n] := by
      rw [inv_inv, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact (val_unitOfIsCoprime n hj).symm
    have h2 : j * (invMod n k : ℤ) ≡
        ((((uk * uj⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_mul, Int.cast_natCast, natCast_invMod_zmod, ZMod.natCast_zmod_val,
        mul_inv, inv_inv, Units.val_mul]
      dsimp only [uk, uj]
      rw [val_unitOfIsCoprime, ← ZMod.inv_coe_unit, val_unitOfIsCoprime, mul_comm]
    have hsub : (⟨invCotangentNum n r j, invCotangentNum_mem_cycField hn hr hj⟩ : cycField n) =
        ⟨invCotangentNum n r ((uj⁻¹)⁻¹.val.val : ℤ),
          invCotangentNum_mem_cycField hn hr
            (ZMod.val_coe_unit_coprime (uj⁻¹)⁻¹).isCoprime⟩ := by
      ext
      exact invCotangentNum_congr n r h1
    rw [hsub, hgen uj⁻¹, invCotangentNum_congr n r h2]
  intro u
  let x : halfResidues n → ℂ := fun l ↦
    ((galAut n hk ⟨invCotangentNum n r ((((halfResiduesUnit n l * u⁻¹ : (ZMod n)ˣ) :
        ZMod n).val : ℤ)), invCotangentNum_mem_cycField hn hr
      (ZMod.val_coe_unit_coprime (halfResiduesUnit n l * u⁻¹)).isCoprime⟩ : cycField n) : ℂ) -
    invCotangentNum n r ((((halfResiduesUnit n l * (uk * u)⁻¹ : (ZMod n)ˣ) :
      ZMod n).val : ℤ))
  have hzero : cotangentMatrix n r *ᵥ x = 0 := by
    ext s
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hsplit : ∑ l : halfResidues n, cotangentMatrix n r s l * x l =
        (∑ l : halfResidues n, cotangentMatrix n r s l *
          ((galAut n hk ⟨invCotangentNum n r ((((halfResiduesUnit n l * u⁻¹ : (ZMod n)ˣ) :
              ZMod n).val : ℤ)), invCotangentNum_mem_cycField hn hr
            (ZMod.val_coe_unit_coprime (halfResiduesUnit n l * u⁻¹)).isCoprime⟩ :
            cycField n) : ℂ)) -
        (∑ l : halfResidues n, cotangentMatrix n r s l *
          invCotangentNum n r ((((halfResiduesUnit n l * (uk * u)⁻¹ : (ZMod n)ˣ) :
            ZMod n).val : ℤ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by dsimp [x]; ring
    rw [hsplit]
    let us : (ZMod n)ˣ := halfResiduesUnit n s
    let zsum : cycField n := ⟨∑ l : halfResidues n,
      cotangentNum n r ((((uk⁻¹ * us * (halfResiduesUnit n l)⁻¹ : (ZMod n)ˣ) :
        ZMod n).val : ℤ)) *
      invCotangentNum n r ((((halfResiduesUnit n l * u⁻¹ : (ZMod n)ˣ) :
        ZMod n).val : ℤ)),
      sum_mem fun l _ ↦ mul_mem
        (cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn
          (ZMod.val_coe_unit_coprime (uk⁻¹ * us * (halfResiduesUnit n l)⁻¹)).isCoprime))
        (invCotangentNum_mem_cycField hn hr
          (ZMod.val_coe_unit_coprime (halfResiduesUnit n l * u⁻¹)).isCoprime)⟩
    have hfirst : (∑ l : halfResidues n, cotangentMatrix n r s l *
          ((galAut n hk ⟨invCotangentNum n r ((((halfResiduesUnit n l * u⁻¹ : (ZMod n)ˣ) :
              ZMod n).val : ℤ)), invCotangentNum_mem_cycField hn hr
            (ZMod.val_coe_unit_coprime (halfResiduesUnit n l * u⁻¹)).isCoprime⟩ :
            cycField n) : ℂ)) =
        ((galAut n hk zsum : cycField n) : ℂ) := by
      have hz_eq : zsum = ∑ l : halfResidues n,
          (⟨cotangentNum n r ((((uk⁻¹ * us * (halfResiduesUnit n l)⁻¹ : (ZMod n)ˣ) :
            ZMod n).val : ℤ)), cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn
              (ZMod.val_coe_unit_coprime
                (uk⁻¹ * us * (halfResiduesUnit n l)⁻¹)).isCoprime)⟩ : cycField n) *
          ⟨invCotangentNum n r ((((halfResiduesUnit n l * u⁻¹ : (ZMod n)ˣ) :
            ZMod n).val : ℤ)), invCotangentNum_mem_cycField hn hr
              (ZMod.val_coe_unit_coprime (halfResiduesUnit n l * u⁻¹)).isCoprime⟩ := by
        ext
        simp only [zsum, IntermediateField.coe_sum, IntermediateField.coe_mul]
      have hgal_sum : galAut n hk zsum =
          ∑ l : halfResidues n,
            (galAut n hk ⟨cotangentNum n r ((((uk⁻¹ * us * (halfResiduesUnit n l)⁻¹ : (ZMod n)ˣ) :
              ZMod n).val : ℤ)), cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn
                (ZMod.val_coe_unit_coprime
                  (uk⁻¹ * us * (halfResiduesUnit n l)⁻¹)).isCoprime)⟩) *
            (galAut n hk ⟨invCotangentNum n r ((((halfResiduesUnit n l * u⁻¹ : (ZMod n)ˣ) :
              ZMod n).val : ℤ)), invCotangentNum_mem_cycField hn hr
                (ZMod.val_coe_unit_coprime (halfResiduesUnit n l * u⁻¹)).isCoprime⟩) := by
        rw [hz_eq, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ map_mul _ _ _
      rw [hgal_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Subalgebra.coe_mul]
      refine congrArg (· * _) ?_
      rw [galAut_cotangentNum hn hr hk (not_dvd_of_isCoprime hn
        (ZMod.val_coe_unit_coprime (uk⁻¹ * us * (halfResiduesUnit n l)⁻¹)).isCoprime)]
      rw [cotangentMatrix_apply hn hr s l]
      have hcop_s : IsCoprime (s.1 : ℤ) n := (mem_halfResidues_iff.mp s.2).2.2.isCoprime
      have hcop_l : IsCoprime (l.1 : ℤ) n := (mem_halfResidues_iff.mp l.2).2.2.isCoprime
      refine cotangentNum_congr hn0 hr (not_dvd_of_isCoprime hn
        (hcop_s.mul_left (isCoprime_of_mul_modEq_one (mul_invMod_modEq hcop_l)))) ?_
      simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast,
        natCast_invMod_zmod, ZMod.natCast_zmod_val, Units.val_mul, val_halfResiduesUnit,
        val_unitOfIsCoprime, ← ZMod.inv_coe_unit, uk, us]
      rw [← mul_assoc, ← mul_assoc, ZMod.mul_inv_of_unit _ (isUnit_intCast_zmod n hk), one_mul]
    have hfold2 : 2 * (zsum : ℂ) =
        ∑ v : (ZMod n)ˣ,
          cotangentNum n r ((((uk⁻¹ * us * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
            invCotangentNum n r ((((v * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) := by
      rw [sum_units_eq_two_mul_sum_halfResidues hn
        (fun v : (ZMod n)ˣ ↦
          cotangentNum n r ((((uk⁻¹ * us * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
            invCotangentNum n r ((((v * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)))
        (cot_mul_invCot_neg_unit hn hr (uk⁻¹ * us) u), nsmul_eq_mul, Nat.cast_ofNat]
    have hsecond : (∑ l : halfResidues n, cotangentMatrix n r s l *
          invCotangentNum n r ((((halfResiduesUnit n l * (uk * u)⁻¹ : (ZMod n)ˣ) :
            ZMod n).val : ℤ))) = (zsum : ℂ) := by
      have hfold1 : 2 * (∑ l : halfResidues n, cotangentMatrix n r s l *
            invCotangentNum n r ((((halfResiduesUnit n l * (uk * u)⁻¹ : (ZMod n)ˣ) :
              ZMod n).val : ℤ))) =
          ∑ v : (ZMod n)ˣ,
            cotangentNum n r ((((us * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
              invCotangentNum n r ((((v * (uk * u)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) := by
        rw [sum_units_eq_two_mul_sum_halfResidues hn
          (fun v : (ZMod n)ˣ ↦ cotangentNum n r ((((us * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
            invCotangentNum n r ((((v * (uk * u)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)))
          (cot_mul_invCot_neg_unit hn hr us (uk * u)), nsmul_eq_mul, Nat.cast_ofNat]
        refine congrArg (2 * ·) ?_
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [cotangentMatrix_apply hn hr s l]
        refine congrArg (· * _) ?_
        refine cotangentNum_congr hn0 hr
          (not_dvd_of_isCoprime hn ((mem_halfResidues_iff.mp s.2).2.2.isCoprime.mul_left
            (isCoprime_of_mul_modEq_one (mul_invMod_modEq
              (mem_halfResidues_iff.mp l.2).2.2.isCoprime)))) ?_
        rw [← ZMod.intCast_eq_intCast_iff]
        simp only [Int.cast_mul, Int.cast_natCast, natCast_invMod_zmod,
          ZMod.natCast_zmod_val, Units.val_mul]
        dsimp only [us]
        rw [val_halfResiduesUnit, ← ZMod.inv_coe_unit, val_halfResiduesUnit]
      have hbij : ∑ v : (ZMod n)ˣ,
            cotangentNum n r ((((us * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
              invCotangentNum n r ((((v * (uk * u)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) =
          ∑ v : (ZMod n)ˣ,
            cotangentNum n r ((((uk⁻¹ * us * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
              invCotangentNum n r ((((v * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) := by
        refine Finset.sum_bij (fun v _ ↦ uk⁻¹ * v) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ hab ↦ mul_left_cancel hab)
          (fun v _ ↦ ⟨uk * v, Finset.mem_univ _, inv_mul_cancel_left uk v⟩)
          (fun v _ ↦ ?_)
        have h1 : uk⁻¹ * us * (uk⁻¹ * v)⁻¹ = us * v⁻¹ := by
          simp only [mul_inv, inv_inv, mul_left_comm, mul_assoc, mul_inv_cancel_left]
        have h2 : uk⁻¹ * v * u⁻¹ = v * (uk * u)⁻¹ := by
          rw [mul_inv, mul_assoc, mul_left_comm uk⁻¹ v u⁻¹]
        rw [h1, h2]
      apply mul_left_cancel₀ (two_ne_zero' ℂ)
      rw [hfold1, hbij, ← hfold2]
    let q : ℚ := (if uk⁻¹ * us = u then (1 : ℚ) else 0) +
      (-1 : ℚ) ^ r * (if uk⁻¹ * us = -u then 1 else 0)
    have hq_eq : zsum = algebraMap ℚ (cycField n) q := by
      ext
      have hz2 : 2 * (zsum : ℂ) =
          2 * ((if uk⁻¹ * us = u then (1 : ℂ) else 0) +
            (-1 : ℂ) ^ r * (if uk⁻¹ * us = -u then 1 else 0)) := by
        rw [hfold2]
        exact sum_units_cot_mul_invCot hn hr (uk⁻¹ * us) u
      have hz_val := mul_left_cancel₀ (two_ne_zero' ℂ) hz2
      rw [hz_val]
      change _ = (q : ℂ)
      dsimp [q]
      push_cast
      split_ifs <;> ring
    rw [hfirst, hsecond, hq_eq, AlgEquiv.commutes, sub_self]
  have hx0 : x = 0 := by
    calc x = (1 : Matrix (halfResidues n) (halfResidues n) ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (invCotangentMatrix n r * cotangentMatrix n r) *ᵥ x := by
            rw [invCotangentMatrix_mul_cotangentMatrix hn hr]
      _ = invCotangentMatrix n r *ᵥ (cotangentMatrix n r *ᵥ x) :=
            (Matrix.mulVec_mulVec x (invCotangentMatrix n r) (cotangentMatrix n r)).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  have h1_mem : 1 ∈ halfResidues n := one_mem_halfResidues hn
  have hx1 := congrFun hx0 ⟨1, h1_mem⟩
  rw [Pi.zero_apply, sub_eq_zero] at hx1
  have hu1 : halfResiduesUnit n ⟨1, h1_mem⟩ = 1 := by
    ext
    simp [val_halfResiduesUnit]
  have hx1' : ((galAut n hk ⟨invCotangentNum n r ((((1 * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)),
      invCotangentNum_mem_cycField hn hr
        (ZMod.val_coe_unit_coprime (1 * u⁻¹)).isCoprime⟩ : cycField n) : ℂ) =
      invCotangentNum n r ((((1 * (uk * u)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) := by
    simpa only [hu1] using hx1
  simpa only [one_mul] using hx1'

/-- $\mathbb{Q}$-linear independence of $\{\mathrm{ct}_j^{(r)} \mid j \in \mathcal{R}\}$. -/
theorem linearIndependent_cotangentNum {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    LinearIndependent ℚ (fun j : halfResidues n ↦ cotangentNum n r (j.1 : ℤ)) := by
  have : NeZero n := ⟨by omega⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : Matrix.vecMul (fun j : halfResidues n ↦ (c j : ℂ)) (cotangentMatrix n r) = 0 := by
    ext k
    rw [Pi.zero_apply, Matrix.vecMul, dotProduct]
    have hcop_inv : IsCoprime (invMod n k.1 : ℤ) n :=
      isCoprime_of_mul_modEq_one (mul_invMod_modEq
        (mem_halfResidues_iff.mp k.2).2.2.isCoprime)
    let σ := galAut n hcop_inv
    let zsum : cycField n := ⟨∑ j : halfResidues n, c j • cotangentNum n r (j.1 : ℤ),
      sum_mem fun j _ ↦ by
        rw [Rat.smul_def]
        exact mul_mem (_root_.algebraMap_mem (cycField n) (c j))
          (cotangentNum_mem_cycField hn hr (not_dvd_of_mem_halfResidues hn j.2))⟩
    have hz0 : zsum = 0 := by ext; exact hc
    have hσ0 : ((σ zsum : cycField n) : ℂ) = 0 := by
      rw [hz0, map_zero, ZeroMemClass.coe_zero]
    have hσ_expand : ((σ zsum : cycField n) : ℂ) =
        ∑ j : halfResidues n, (c j : ℂ) * cotangentMatrix n r j k := by
      have hz_eq : zsum =
          ∑ j : halfResidues n, algebraMap ℚ (cycField n) (c j) *
            ⟨cotangentNum n r (j.1 : ℤ),
              cotangentNum_mem_cycField hn hr (not_dvd_of_mem_halfResidues hn j.2)⟩ := by
        ext
        simp only [zsum, IntermediateField.coe_sum, Algebra.smul_def]
        rfl
      have hσ_sum : σ zsum =
          ∑ j : halfResidues n, algebraMap ℚ (cycField n) (c j) *
            σ ⟨cotangentNum n r (j.1 : ℤ),
              cotangentNum_mem_cycField hn hr (not_dvd_of_mem_halfResidues hn j.2)⟩ := by
        rw [hz_eq, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, AlgEquiv.commutes]
      rw [hσ_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Subalgebra.coe_mul]
      have hcj : ((algebraMap ℚ (cycField n) (c j) : cycField n) : ℂ) = (c j : ℂ) := rfl
      rw [hcj]
      change (c j : ℂ) * ((galAut n hcop_inv ⟨cotangentNum n r (j.1 : ℤ), _⟩ : cycField n) : ℂ) = _
      rw [galAut_cotangentNum hn hr hcop_inv (not_dvd_of_mem_halfResidues hn j.2),
        cotangentMatrix_apply hn hr j k, mul_comm (j.1 : ℤ)]
    rw [← hσ_expand, hσ0]
  have hcC : (fun j : halfResidues n ↦ (c j : ℂ)) = 0 := by
    calc (fun j : halfResidues n ↦ (c j : ℂ))
        = Matrix.vecMul (fun j : halfResidues n ↦ (c j : ℂ)) 1 := (Matrix.vecMul_one _).symm
      _ = Matrix.vecMul (fun j : halfResidues n ↦ (c j : ℂ))
            (cotangentMatrix n r * invCotangentMatrix n r) := by
          rw [cotangentMatrix_mul_invCotangentMatrix hn hr]
      _ = Matrix.vecMul (Matrix.vecMul (fun j : halfResidues n ↦ (c j : ℂ)) (cotangentMatrix n r))
            (invCotangentMatrix n r) :=
          (Matrix.vecMul_vecMul (fun j : halfResidues n ↦ (c j : ℂ))
            (cotangentMatrix n r) (invCotangentMatrix n r)).symm
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  intro j
  exact Rat.cast_injective (by simpa only [Pi.zero_apply, Rat.cast_zero] using congrFun hcC j)

/-- $\mathbb{Q}$-linear independence of
$\{\widehat{\mathrm{ct}}_j^{(r)} \mid j \in \mathcal{R}\}$. -/
theorem linearIndependent_invCotangentNum {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    LinearIndependent ℚ (fun j : halfResidues n ↦ invCotangentNum n r (j.1 : ℤ)) := by
  have : NeZero n := ⟨by omega⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : Matrix.vecMul (fun j : halfResidues n ↦ (c j : ℂ)) (invCotangentMatrix n r) = 0 := by
    ext k
    rw [Pi.zero_apply, Matrix.vecMul, dotProduct]
    have hcop_k : IsCoprime (k.1 : ℤ) n :=
      (mem_halfResidues_iff.mp k.2).2.2.isCoprime
    let σ := galAut n hcop_k
    let zsum : cycField n := ⟨∑ j : halfResidues n, c j • invCotangentNum n r (j.1 : ℤ),
      sum_mem fun j _ ↦ by
        rw [Rat.smul_def]
        exact mul_mem (_root_.algebraMap_mem (cycField n) (c j))
          (invCotangentNum_mem_cycField hn hr (mem_halfResidues_iff.mp j.2).2.2.isCoprime)⟩
    have hz0 : zsum = 0 := by ext; exact hc
    have hσ0 : ((σ zsum : cycField n) : ℂ) = 0 := by
      rw [hz0, map_zero, ZeroMemClass.coe_zero]
    have hσ_expand : ((σ zsum : cycField n) : ℂ) =
        ∑ j : halfResidues n, (c j : ℂ) * invCotangentMatrix n r j k := by
      have hz_eq : zsum =
          ∑ j : halfResidues n, algebraMap ℚ (cycField n) (c j) *
            ⟨invCotangentNum n r (j.1 : ℤ),
              invCotangentNum_mem_cycField hn hr (mem_halfResidues_iff.mp j.2).2.2.isCoprime⟩ := by
        ext
        simp only [zsum, IntermediateField.coe_sum, Algebra.smul_def]
        rfl
      have hσ_sum : σ zsum =
          ∑ j : halfResidues n, algebraMap ℚ (cycField n) (c j) *
            σ ⟨invCotangentNum n r (j.1 : ℤ),
              invCotangentNum_mem_cycField hn hr (mem_halfResidues_iff.mp j.2).2.2.isCoprime⟩ := by
        rw [hz_eq, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, AlgEquiv.commutes]
      rw [hσ_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Subalgebra.coe_mul]
      have hcj : ((algebraMap ℚ (cycField n) (c j) : cycField n) : ℂ) = (c j : ℂ) := rfl
      rw [hcj]
      change (c j : ℂ) * ((galAut n hcop_k ⟨invCotangentNum n r (j.1 : ℤ), _⟩ : cycField n) : ℂ) = _
      rw [galAut_invCotangentNum hn hr hcop_k (mem_halfResidues_iff.mp j.2).2.2.isCoprime,
        invCotangentMatrix_apply hn j k]
    rw [← hσ_expand, hσ0]
  have hcC : (fun j : halfResidues n ↦ (c j : ℂ)) = 0 := by
    calc (fun j : halfResidues n ↦ (c j : ℂ))
        = Matrix.vecMul (fun j : halfResidues n ↦ (c j : ℂ)) 1 := (Matrix.vecMul_one _).symm
      _ = Matrix.vecMul (fun j : halfResidues n ↦ (c j : ℂ))
            (invCotangentMatrix n r * cotangentMatrix n r) := by
          rw [invCotangentMatrix_mul_cotangentMatrix hn hr]
      _ = Matrix.vecMul (Matrix.vecMul (fun j : halfResidues n ↦ (c j : ℂ))
            (invCotangentMatrix n r)) (cotangentMatrix n r) :=
          (Matrix.vecMul_vecMul (fun j : halfResidues n ↦ (c j : ℂ))
            (invCotangentMatrix n r) (cotangentMatrix n r)).symm
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  intro j
  exact Rat.cast_injective (by simpa only [Pi.zero_apply, Rat.cast_zero] using congrFun hcC j)

/-- Complex conjugation on `cotangentNum n r j`: `star (ct_j^{(r)}) = (-1)^r ct_j^{(r)}`. -/
theorem star_cotangentNum {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) {j : ℤ}
    (hjn : ¬ (n : ℤ) ∣ j) :
    star (cotangentNum n r j) = (-1 : ℂ) ^ r * cotangentNum n r j := by
  have : NeZero n := ⟨by omega⟩
  rw [← galAut_neg_one_eq_star n ⟨cotangentNum n r j, cotangentNum_mem_cycField hn hr hjn⟩,
    galAut_cotangentNum hn hr (isCoprime_neg_one n) hjn, neg_one_mul,
    cotangentNum_neg (by omega) hr hjn]

/-- Complex conjugation on `invCotangentNum n r j`:
`star (\hat{ct}_j^{(r)}) = (-1)^r \hat{ct}_j^{(r)}`. -/
theorem star_invCotangentNum {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) {j : ℤ}
    (hj : IsCoprime j n) :
    star (invCotangentNum n r j) = (-1 : ℂ) ^ r * invCotangentNum n r j := by
  have : NeZero n := ⟨by omega⟩
  have hinv_neg : invMod n (-1) ≡ -1 [ZMOD n] := by
    have hmul := mul_invMod_modEq (n := n) (j := -1) (isCoprime_neg_one n)
    calc (invMod n (-1) : ℤ) ≡ -((-1 : ℤ) * (invMod n (-1) : ℤ)) [ZMOD n] := by
          rw [neg_mul, neg_neg, one_mul]
      _ ≡ -1 [ZMOD n] := hmul.neg
  have hmod : j * (invMod n (-1) : ℤ) ≡ -j [ZMOD n] := by
    calc j * (invMod n (-1) : ℤ) ≡ j * (-1) [ZMOD n] := hinv_neg.mul_left j
      _ = -j := by ring
  rw [← galAut_neg_one_eq_star n ⟨invCotangentNum n r j, invCotangentNum_mem_cycField hn hr hj⟩,
    galAut_invCotangentNum hn hr (isCoprime_neg_one n) hj,
    invCotangentNum_congr n r hmod, invCotangentNum_neg (by omega) hr hj]

/-- Degree `[ℚ(ζ_n) : ℚ] = φ(n)` for `n ≥ 3`. -/
theorem finrank_cycField {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℚ (cycField n) = n.totient := by
  have : NeZero n := ⟨by omega⟩
  have : IsCyclotomicExtension {n} ℚ (cycField n) := isCyclotomicExtension_cycField
  exact IsCyclotomicExtension.Rat.finrank n (cycField n)

/-- Degree `[ℚ(ζ_n + ζ_n⁻¹) : ℚ] = φ(n) / 2` and real characterization of `maxRealCycField n`. -/
theorem finrank_maxRealCycField_and_mem_iff {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℚ (maxRealCycField n) = n.totient / 2 ∧
      ∀ w : ℂ, w ∈ maxRealCycField n ↔ (w ∈ cycField n ∧ star w = w) := by
  have : NeZero n := ⟨by omega⟩
  have : IsCyclotomicExtension {n} ℚ (cycField n) := isCyclotomicExtension_cycField
  have : FiniteDimensional ℚ (cycField n) :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ (cycField n)
  let hζ := isPrimitiveRoot_zetaCyc (by omega : n ≠ 0)
  let z : cycField n := ⟨zetaCyc n, zetaCyc_mem_cycField n⟩
  let ρ : cycField n := z + z⁻¹
  let F_sub : IntermediateField ℚ (cycField n) := ℚ⟮ρ⟯
  have hmap : F_sub.map (cycField n).val = maxRealCycField n := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, maxRealCycField_def]
    congr 1
  let eF : F_sub ≃ₗ[ℚ] maxRealCycField n :=
    { toFun := fun x ↦ ⟨(x : ℂ), hmap ▸ ⟨x, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, maxRealCycField_le_cycField n y.2⟩, by
        have hy : y.1 ∈ F_sub.map (cycField n).val := hmap.symm ▸ y.2
        obtain ⟨z, hz, hzy⟩ := hy
        have hzy' : z = ⟨y.1, maxRealCycField_le_cycField n y.2⟩ := Subtype.ext hzy
        exact hzy' ▸ hz⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl
      map_add' := fun a b ↦ by ext; rfl
      map_smul' := fun q a ↦ by ext; rfl }
  have hfin_eq : Module.finrank ℚ F_sub = Module.finrank ℚ (maxRealCycField n) := eF.finrank_eq
  let σ : cycField n ≃ₐ[ℚ] cycField n := galAut n (isCoprime_neg_one n)
  let H : Subgroup (cycField n ≃ₐ[ℚ] cycField n) := Subgroup.zpowers σ
  have hσ_sq : σ ^ 2 = 1 := by
    ext y
    change ((σ (σ y) : cycField n) : ℂ) = (y : ℂ)
    rw [galAut_neg_one_eq_star, galAut_neg_one_eq_star, star_star]
  have hσ_ne : σ ≠ 1 := by
    intro h1
    have hz_eq : (σ z : ℂ) = (z : ℂ) := by rw [h1]; rfl
    rw [galAut_neg_one_eq_star] at hz_eq
    change star (zetaCyc n) = zetaCyc n at hz_eq
    rw [hζ.star_eq_inv (by omega)] at hz_eq
    have hsq : (zetaCyc n) ^ 2 = 1 := by
      calc (zetaCyc n) ^ 2 = zetaCyc n * zetaCyc n := sq _
        _ = zetaCyc n * (zetaCyc n)⁻¹ := by rw [hz_eq]
        _ = 1 := mul_inv_cancel₀ (hζ.ne_zero (by omega))
    have hdvd : n ∣ 2 := hζ.dvd_of_pow_eq_one 2 hsq
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hord : orderOf σ = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hσ_sq) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hσ_ne
    · exact h2
  have hcardH : Nat.card H = 2 := by
    rw [Nat.card_zpowers, hord]
  have hF_le : F_sub ≤ IntermediateField.fixedField H := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
    suffices hσρ : σ ρ = ρ by
      clear hτ
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih => rw [_root_.zpow_add, zpow_one, AlgEquiv.mul_apply, hσρ, ih]
      | pred k ih =>
        have hinv : σ⁻¹ ρ = ρ := by
          apply σ.injective
          exact (AlgEquiv.apply_symm_apply σ ρ).trans hσρ.symm
        rw [_root_.zpow_sub, zpow_one, AlgEquiv.mul_apply, hinv, ih]
    ext
    change (σ ρ : ℂ) = zetaCyc n + (zetaCyc n)⁻¹
    rw [galAut_neg_one_eq_star]
    change star (zetaCyc n + (zetaCyc n)⁻¹) = _
    rw [star_add, star_inv₀, hζ.star_eq_inv (by omega), inv_inv, add_comm]
  have hz_not : z ∉ F_sub := by
    intro hz
    have hmem := hF_le hz
    rw [IntermediateField.mem_fixedField_iff] at hmem
    have hfix := hmem σ (Subgroup.mem_zpowers σ)
    have hz_eq : (σ z : ℂ) = (z : ℂ) := congrArg Subtype.val hfix
    rw [galAut_neg_one_eq_star] at hz_eq
    change star (zetaCyc n) = zetaCyc n at hz_eq
    rw [hζ.star_eq_inv (by omega)] at hz_eq
    have hsq : (zetaCyc n) ^ 2 = 1 := by
      calc (zetaCyc n) ^ 2 = zetaCyc n * zetaCyc n := sq _
        _ = zetaCyc n * (zetaCyc n)⁻¹ := by rw [hz_eq]
        _ = 1 := mul_inv_cancel₀ (hζ.ne_zero (by omega))
    have hdvd : n ∣ 2 := hζ.dvd_of_pow_eq_one 2 hsq
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have htop : IntermediateField.adjoin F_sub ({z} : Set (cycField n)) = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_top, eq_top_iff]
    rintro ⟨w, hw⟩ _
    have hw' :
        w ∈ ((IntermediateField.adjoin F_sub ({z} : Set (cycField n))).restrictScalars ℚ).map
          (cycField n).val := by
      have hadj : cycField n ≤
          ((IntermediateField.adjoin F_sub ({z} : Set (cycField n))).restrictScalars ℚ).map
            (cycField n).val := by
        change ℚ⟮zetaCyc n⟯ ≤ _
        rw [IntermediateField.adjoin_simple_le_iff]
        refine ⟨z, IntermediateField.mem_adjoin_simple_self F_sub z, rfl⟩
      exact hadj hw
    obtain ⟨y, hy, hyw⟩ := hw'
    have hy_eq : y = ⟨w, hw⟩ := Subtype.ext hyw
    rwa [← hy_eq]
  let P : Polynomial F_sub :=
    Polynomial.X ^ 2 - Polynomial.C ⟨ρ, IntermediateField.mem_adjoin_simple_self ℚ ρ⟩ *
      Polynomial.X + 1
  have hP_monic : P.Monic := by
    dsimp [P]
    monicity!
  have hP_eval : Polynomial.aeval z P = 0 := by
    simp only [P, map_add, map_sub, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
      map_one]
    change z ^ 2 - ρ * z + 1 = 0
    have hz0 : z ≠ 0 := by
      intro h0
      exact hζ.ne_zero (by omega) (congrArg Subtype.val h0)
    dsimp [ρ]
    rw [add_mul, inv_mul_cancel₀ hz0]
    ring
  have hz_int : IsIntegral F_sub z := ⟨P, hP_monic, hP_eval⟩
  have hdeg_le : (minpoly F_sub z).natDegree ≤ 2 := by
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F_sub z hP_eval) hP_monic.ne_zero
    have hP_deg : P.natDegree ≤ 2 := by
      dsimp [P]
      compute_degree!
    omega
  have hfin_top : Module.finrank F_sub (cycField n) ≤ 2 := by
    have h1 := IntermediateField.adjoin.finrank hz_int
    rw [htop] at h1
    have htop_fin : Module.finrank F_sub (⊤ : IntermediateField F_sub (cycField n)) =
        Module.finrank F_sub (cycField n) :=
      (IntermediateField.topEquiv (F := F_sub) (E := cycField n)).toLinearEquiv.finrank_eq
    omega
  have hfin_ne_one : Module.finrank F_sub (cycField n) ≠ 1 := by
    intro h1
    have hbot : (⊥ : IntermediateField F_sub (cycField n)) = ⊤ :=
      IntermediateField.eq_of_le_of_finrank_eq bot_le
        (by
          have htop :=
            (IntermediateField.topEquiv (F := F_sub) (E := cycField n)).toLinearEquiv.finrank_eq
          rw [IntermediateField.finrank_bot]
          exact (htop.trans h1).symm)
    have hz_mem : z ∈ (⊥ : IntermediateField F_sub (cycField n)) := hbot ▸ trivial
    obtain ⟨⟨y, hy⟩, hyz⟩ := IntermediateField.mem_bot.mp hz_mem
    exact hz_not (hyz ▸ hy)
  have hfin_pos : 0 < Module.finrank F_sub (cycField n) := Module.finrank_pos
  have hfin_two : Module.finrank F_sub (cycField n) = 2 := by omega
  have hfixed_two : Module.finrank (IntermediateField.fixedField H) (cycField n) = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcardH]
  have htower1 := Module.finrank_mul_finrank ℚ F_sub (cycField n)
  have htower2 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H) (cycField n)
  rw [hfin_two, finrank_cycField hn] at htower1
  rw [hfixed_two, finrank_cycField hn] at htower2
  have hsub_eq : F_sub = IntermediateField.fixedField H :=
    IntermediateField.eq_of_le_of_finrank_eq hF_le (by omega)
  refine ⟨by rw [← hfin_eq]; omega, fun w ↦ ⟨fun hw ↦ ?_, fun ⟨hw_cyc, hstar⟩ ↦ ?_⟩⟩
  · exact ⟨maxRealCycField_le_cycField n hw,
      hζ.star_eq_self_of_mem_adjoin_add_inv (by omega) hw⟩
  · have hfix : ⟨w, hw_cyc⟩ ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro τ hτ
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
      suffices hσw : σ ⟨w, hw_cyc⟩ = ⟨w, hw_cyc⟩ by
        clear hτ
        induction m using Int.induction_on with
        | zero => simp
        | succ k ih => rw [_root_.zpow_add, zpow_one, AlgEquiv.mul_apply, hσw, ih]
        | pred k ih =>
          have hinv : σ⁻¹ ⟨w, hw_cyc⟩ = ⟨w, hw_cyc⟩ := by
            apply σ.injective
            exact (AlgEquiv.apply_symm_apply σ ⟨w, hw_cyc⟩).trans hσw.symm
          rw [_root_.zpow_sub, zpow_one, AlgEquiv.mul_apply, hinv, ih]
      ext
      exact (galAut_neg_one_eq_star n ⟨w, hw_cyc⟩).trans hstar
    rw [← hsub_eq] at hfix
    rw [← hmap]
    exact ⟨⟨w, hw_cyc⟩, hfix, rfl⟩

/-- For $n \ge 3$, $r \ge 1$, and $\gcd(j, n) = 1$,
$\mathbb{Q}(\widehat{\mathrm{ct}}_j^{(r)}) = \mathbb{Q}(\zeta_n)$ if $r$ is odd, and
$\mathbb{Q}(\zeta_n + \zeta_n^{-1})$ if $r$ is even. -/
theorem adjoin_invCotangentNum_eq {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) {j : ℤ}
    (hj : IsCoprime j n) :
    ℚ⟮invCotangentNum n r j⟯ =
      if Odd r then cycField n else maxRealCycField n := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  let K : IntermediateField ℚ ℂ := ℚ⟮invCotangentNum n r j⟯
  have hK_le : K ≤ cycField n := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact invCotangentNum_mem_cycField hn hr hj
  let x₀ : cycField n := ⟨invCotangentNum n r j, invCotangentNum_mem_cycField hn hr hj⟩
  let K_sub : IntermediateField ℚ (cycField n) := ℚ⟮x₀⟯
  have hmap : K_sub.map (cycField n).val = K := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let eK : K_sub ≃ₗ[ℚ] K :=
    { toFun := fun x ↦ ⟨(x : ℂ), hmap ▸ ⟨x, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hK_le y.2⟩, by
        have hy : y.1 ∈ K_sub.map (cycField n).val := hmap.symm ▸ y.2
        obtain ⟨z, hz, hzy⟩ := hy
        have hzy' : z = ⟨y.1, hK_le y.2⟩ := Subtype.ext hzy
        exact hzy' ▸ hz⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl
      map_add' := fun a b ↦ by ext; rfl
      map_smul' := fun q a ↦ by ext; rfl }
  have hfin_eq : Module.finrank ℚ K_sub = Module.finrank ℚ K := eK.finrank_eq
  have : IsCyclotomicExtension {n} ℚ (cycField n) := isCyclotomicExtension_cycField
  have : IsAbelianGalois ℚ (cycField n) := IsCyclotomicExtension.isAbelianGalois {n} ℚ (cycField n)
  have : Normal ℚ K_sub := inferInstance
  have hmem_half (l : halfResidues n) : invCotangentNum n r (l.1 : ℤ) ∈ K := by
    have hcop_l : IsCoprime (l.1 : ℤ) n :=
      Int.isCoprime_iff_nat_coprime.mpr (mem_halfResidues_iff.mp l.2).2.2
    let k : ℤ := j * (invMod n l.1 : ℤ)
    have hcop_invl : IsCoprime (invMod n l.1 : ℤ) n :=
      isCoprime_of_mul_modEq_one (mul_invMod_modEq hcop_l)
    have hk : IsCoprime k n := hj.mul_left hcop_invl
    have hσ_mem : (galAut n hk x₀ : ℂ) ∈ K := by
      rw [← hmap]
      exact ⟨(galAut n hk).restrictNormal K_sub
        ⟨x₀, IntermediateField.mem_adjoin_simple_self ℚ x₀⟩,
        ((galAut n hk).restrictNormal K_sub
          ⟨x₀, IntermediateField.mem_adjoin_simple_self ℚ x₀⟩).2,
        congrArg (cycField n).val (AlgEquiv.restrictNormal_commutes (galAut n hk) K_sub
          ⟨x₀, IntermediateField.mem_adjoin_simple_self ℚ x₀⟩)⟩
    rw [galAut_invCotangentNum hn hr hk hj] at hσ_mem
    have hmod : j * (invMod n k : ℤ) ≡ (l.1 : ℤ) [ZMOD n] := by
      have hk_mul : k * (invMod n k : ℤ) ≡ 1 [ZMOD n] := mul_invMod_modEq hk
      have hl_mul : (l.1 : ℤ) * (invMod n l.1 : ℤ) ≡ 1 [ZMOD n] := mul_invMod_modEq hcop_l
      calc j * (invMod n k : ℤ)
          ≡ (j * (invMod n k : ℤ)) * ((l.1 : ℤ) * (invMod n l.1 : ℤ)) [ZMOD n] := by
            simpa using (hl_mul.symm.mul_left (j * (invMod n k : ℤ)))
        _ = (l.1 : ℤ) * (k * (invMod n k : ℤ)) := by dsimp [k]; ring
        _ ≡ (l.1 : ℤ) * 1 [ZMOD n] := hk_mul.mul_left (l.1 : ℤ)
        _ = (l.1 : ℤ) := mul_one _
    rwa [← invCotangentNum_congr n r hmod]
  let V : Submodule ℚ ℂ :=
    Submodule.span ℚ (Set.range (fun l : halfResidues n ↦ invCotangentNum n r (l.1 : ℤ)))
  have hV_le : V ≤ K.toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact hmem_half l
  have hV_fin : Module.finrank ℚ V = n.totient / 2 := by
    rw [finrank_span_eq_card (linearIndependent_invCotangentNum hn hr), Fintype.card_coe,
      card_halfResidues hn]
  have : FiniteDimensional ℚ (cycField n) :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ (cycField n)
  have : FiniteDimensional ℚ K_sub :=
    FiniteDimensional.of_injective K_sub.val.toLinearMap Subtype.val_injective
  have : FiniteDimensional ℚ K := Module.Finite.equiv eK
  have hK_ge : n.totient / 2 ≤ Module.finrank ℚ K := by
    rw [← hV_fin]
    exact Submodule.finrank_mono hV_le
  have hreal := finrank_maxRealCycField_and_mem_iff hn
  by_cases hodd : Odd r
  · rw [ite_eq_left hodd]
    have hK_gt : n.totient / 2 < Module.finrank ℚ K := by
      rcases lt_or_eq_of_le hK_ge with hlt | heq
      · exact hlt
      · exfalso
        have hVK : V = K.toSubalgebra.toSubmodule :=
          Submodule.eq_of_le_of_finrank_eq hV_le (hV_fin.trans heq)
        have h1V : (1 : ℂ) ∈ V := by
          rw [hVK]
          exact one_mem K
        let W : Submodule ℚ ℂ :=
          { carrier := {w : ℂ | star w = -w}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb ↦ by
              change star (a + b) = -(a + b)
              rw [star_add, ha, hb, neg_add]
            smul_mem' := fun q {a} ha ↦ by
              change star (q • a) = -(q • a)
              rw [star_smul, star_trivial, ha, smul_neg] }
        have hVW : V ≤ W := by
          rw [Submodule.span_le]
          rintro _ ⟨l, rfl⟩
          change star (invCotangentNum n r (l.1 : ℤ)) = -invCotangentNum n r (l.1 : ℤ)
          rw [star_invCotangentNum hn hr (mem_halfResidues_iff.mp l.2).2.2.isCoprime,
            hodd.neg_one_pow, neg_one_mul]
        have h1W : star (1 : ℂ) = -(1 : ℂ) := hVW h1V
        rw [star_one] at h1W
        exact two_ne_zero (by linear_combination h1W : (2 : ℂ) = 0)
    have htower := Module.finrank_mul_finrank ℚ K_sub (cycField n)
    rw [finrank_cycField hn, hfin_eq] at htower
    have hdvd : Module.finrank ℚ K ∣ n.totient := ⟨Module.finrank K_sub (cycField n), htower.symm⟩
    have h2card := two_mul_card_halfResidues hn
    rw [card_halfResidues hn] at h2card
    have hfin_K : Module.finrank ℚ K = n.totient := by
      set d := Module.finrank ℚ K
      obtain ⟨m, hm⟩ := hdvd
      have hm_ne0 : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hm
        have := Nat.totient_pos.mpr hn0
        omega
      have hm_lt2 : m < 2 := by
        by_contra hm_ge2
        have hmul : d * 2 ≤ d * m := Nat.mul_le_mul_left d (by omega)
        nlinarith
      have hm1 : m = 1 := by omega
      rw [hm1, mul_one] at hm
      exact hm.symm
    exact IntermediateField.eq_of_le_of_finrank_eq hK_le (hfin_K.trans (finrank_cycField hn).symm)
  · rw [ite_eq_right hodd]
    have heven : Even r := Nat.not_odd_iff_even.mp hodd
    have hK_le_real : K ≤ maxRealCycField n := by
      rw [IntermediateField.adjoin_simple_le_iff, hreal.2]
      refine ⟨invCotangentNum_mem_cycField hn hr hj, ?_⟩
      rw [star_invCotangentNum hn hr hj, heven.neg_one_pow, one_mul]
    let z_cyc : cycField n := ⟨zetaCyc n, zetaCyc_mem_cycField n⟩
    let F_sub : IntermediateField ℚ (cycField n) := ℚ⟮z_cyc + z_cyc⁻¹⟯
    have hF_map : F_sub.map (cycField n).val = maxRealCycField n := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, maxRealCycField_def]
      congr 1
    have : FiniteDimensional ℚ F_sub :=
      FiniteDimensional.of_injective F_sub.val.toLinearMap Subtype.val_injective
    let eR : F_sub ≃ₗ[ℚ] maxRealCycField n :=
      { toFun := fun x ↦ ⟨(x : ℂ), hF_map ▸ ⟨x, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, maxRealCycField_le_cycField n y.2⟩, by
          have hy : y.1 ∈ F_sub.map (cycField n).val := hF_map.symm ▸ y.2
          obtain ⟨z, hz, hzy⟩ := hy
          have hzy' : z = ⟨y.1, maxRealCycField_le_cycField n y.2⟩ := Subtype.ext hzy
          exact hzy' ▸ hz⟩
        left_inv := fun x ↦ by ext; rfl
        right_inv := fun y ↦ by ext; rfl
        map_add' := fun a b ↦ by ext; rfl
        map_smul' := fun q a ↦ by ext; rfl }
    have : FiniteDimensional ℚ (maxRealCycField n) := Module.Finite.equiv eR
    have hK_le_fin : Module.finrank ℚ K ≤ Module.finrank ℚ (maxRealCycField n) :=
      Submodule.finrank_mono
        (show K.toSubalgebra.toSubmodule ≤ (maxRealCycField n).toSubalgebra.toSubmodule
          from hK_le_real)
    change K = maxRealCycField n
    exact IntermediateField.eq_of_le_of_finrank_eq hK_le_real (by omega)

end Papers.arxiv_2503_01349
