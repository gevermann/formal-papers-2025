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

public import Papers.arxiv_2503_01349.CyclotomicGalois
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.GaussSum

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Character Coordinates and Unitary Diagonalization

Formalization of Section 6 (Part 1) of Kurt Girstmair's *"Hecke's inverse cotangent numbers"*
(`arXiv:2503.01349`, `main.tex`:703–803): Leopoldt's $\chi$-coordinates $y(\chi \mid a)$, primitive
Gauss sums $\tau(\chi_f)$, $\mathbb{Q}$-dimension of $\sum_{(j,n)=1} \mathbb{Q}\sigma_j(a)$,
equivariance `(6.2)`, reconstruction `(6.4)`, parity support on $\mathcal{X}^{(r)}$, unitary
diagonalization `(6.6)`–`(6.8)` via $X \Delta \overline{X}^T = A$, and `(6.10)`–`(6.12)`.

## Main declarations

* `Papers.«arxiv-2503.01349».galAutUnit`, `Papers.«arxiv-2503.01349».charGaussSum`,
  `Papers.«arxiv-2503.01349».charCoord`: $\sigma_u$, $\tau(\chi_f)$, and $y(\chi \mid a)$.
* `Papers.«arxiv-2503.01349».finrank_span_galAut_eq_card_charCoord_ne_zero`: $\mathbb{Q}$-dimension
  of $\sum_{(j,n)=1}\mathbb{Q}\sigma_j(a)$ equals $\#\{\chi : y(\chi \mid a) \ne 0\}$.
* `Papers.«arxiv-2503.01349».charCoord_galAut`, `Papers.«arxiv-2503.01349».reconstruction_formula`:
  Eqs. `(6.2)` and `(6.4)`.
* `Papers.«arxiv-2503.01349».parityChars`, `Papers.«arxiv-2503.01349».galoisConjMatrix`,
  `Papers.«arxiv-2503.01349».unitaryCharMatrix`, `Papers.«arxiv-2503.01349».diagCharMatrix`,
  `Papers.«arxiv-2503.01349».unitaryCharMatrix_mul_diagCharMatrix_mul_conjTranspose`:
  $\mathcal{X}^{(r)}$, $A$ `(6.6)`, unitary $X$, $\Delta$, and `X * Δ * Xᴴ = A` `(6.8)`.
* `Papers.«arxiv-2503.01349».gammaMatrix`, `Papers.«arxiv-2503.01349».gammaHatMatrix`,
  `Papers.«arxiv-2503.01349».charCoord_invCotangentNum_one_eq`: $\Gamma$, $\widehat{\Gamma}$
  `(6.10)`, nonvanishing of $y(\overline{\chi} \mid \mathrm{ct}_1^{(r)})$, and `(6.12)`.

## Source correspondence

* `main.tex` (`arXiv:2503.01349`, lines 703–803).
-/

@[expose] public section

open Complex Filter Finset IntermediateField Matrix
open scoped Topology ArithmeticFunction.Moebius Cyclotomic Real

namespace Papers.arxiv_2503_01349

/-- Scoped classical decidable equality on `DirichletCharacter ℂ n`. -/
noncomputable scoped instance instDecidableEqDirichletCharacterComplex {n : ℕ} :
    DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _

/-! ### Unit-Indexed Galois Automorphisms and Character Gauss Sums -/

/-- Unit-indexed cyclotomic Galois automorphism $\sigma_u : \zeta_n \mapsto \zeta_n^u$. -/
noncomputable def galAutUnit (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) : cycField n ≃ₐ[ℚ] cycField n :=
  have := isCyclotomicExtension_cycField (n := n)
  (IsCyclotomicExtension.autEquivPow (cycField n)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm u

theorem galAut_eq_galAutUnit (n : ℕ) [NeZero n] {k : ℤ} (hk : IsCoprime k n) :
    galAut n hk = galAutUnit n (unitOfIsCoprime n hk) := rfl
theorem galAutUnit_eq_galAut (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    galAutUnit n u = galAut n (ZMod.val_coe_unit_coprime u).isCoprime := by
  rw [galAut_eq_galAutUnit]; congr 1; ext
  rw [val_unitOfIsCoprime, Int.cast_natCast, ZMod.natCast_zmod_val]
@[simp] theorem galAutUnit_one (n : ℕ) [NeZero n] : galAutUnit n 1 = 1 := by
  have := isCyclotomicExtension_cycField (n := n); simp only [galAutUnit, map_one]
theorem galAutUnit_mul (n : ℕ) [NeZero n] (u v : (ZMod n)ˣ) :
    galAutUnit n (u * v) = galAutUnit n u * galAutUnit n v := by
  have := isCyclotomicExtension_cycField (n := n); simp only [galAutUnit, map_mul]
theorem galAutUnit_injective (n : ℕ) [NeZero n] : Function.Injective (galAutUnit n) := by
  have := isCyclotomicExtension_cycField (n := n); intro u v h
  exact (IsCyclotomicExtension.autEquivPow (cycField n)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm.injective h

/-- `galAutUnit n (-1)` acts as complex conjugation `star`. -/
theorem galAutUnit_neg_one_eq_star (n : ℕ) [NeZero n] (a : cycField n) :
    ((galAutUnit n (-1) a : cycField n) : ℂ) = star (a : ℂ) := by
  have hu : unitOfIsCoprime n (isCoprime_neg_one n) = -1 := by ext; simp [val_unitOfIsCoprime]
  rw [← hu, ← galAut_eq_galAutUnit]; exact galAut_neg_one_eq_star n a
private lemma galAutUnit_smul_rat {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (q : ℚ) (a : cycField n) :
    ((galAutUnit n u (q • a) : cycField n) : ℂ) = (q : ℂ) * (galAutUnit n u a : ℂ) := by
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Subalgebra.coe_mul]; rfl
private lemma char_inv_unit {n : ℕ} (χ : DirichletCharacter ℂ n) (u : (ZMod n)ˣ) :
    χ⁻¹ (u : ZMod n) = χ (u : ZMod n)⁻¹ := by
  rw [ZMod.inv_coe_unit u]; apply mul_right_cancel₀ (u.isUnit.map χ).ne_zero
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit,
    ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

/-- The Gauss sum $\tau(\chi_f) = \sum_{j = 1}^{f_\chi} \chi_f(j) \zeta_{f_\chi}^{-j}$. -/
noncomputable def charGaussSum {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) : ℂ :=
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  gaussSum χ.primitiveCharacter (ZMod.stdAddChar.mulShift (-1))
theorem charGaussSum_def {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) : charGaussSum χ =
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    gaussSum χ.primitiveCharacter (ZMod.stdAddChar.mulShift (-1)) := rfl
private lemma isPrimitive_stdAddChar_mulShift_neg_one (f : ℕ) [NeZero f] :
    (ZMod.stdAddChar (N := f)).mulShift (-1) |>.IsPrimitive := fun _ ha h ↦
  ZMod.isPrimitive_stdAddChar f (neg_ne_zero.mpr ha) (by simpa [AddChar.mulShift_mulShift] using h)
private lemma modRep_natCast_val {m j : ℕ} (h1 : 1 ≤ j) (hm : j ≤ m) :
    modRep m (j : ZMod m).val = j := by
  rw [modRep_def]; by_cases hjm : j = m
  · simp [hjm]
  · have hj0 : (j : ZMod m) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff j m).mp h0); omega
    simp [hj0, Int.cast_natCast, ZMod.val_natCast_of_lt (lt_of_le_of_ne hm hjm)]
/-- Sum representation $\tau(\chi_f) = \sum_{j=1}^{f_\chi} \chi_f(j)\zeta_{f_\chi}^{-j}$. -/
theorem charGaussSum_eq_sum_Icc {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    charGaussSum χ = ∑ j ∈ Finset.Icc 1 χ.conductor,
      χ.primitiveCharacter (j : ZMod χ.conductor) * (zetaCyc χ.conductor) ^ (-(j : ℤ)) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let φ (a : ZMod χ.conductor) : ℕ := modRep χ.conductor a.val
  have hcast (a) : (φ a : ZMod χ.conductor) = a := by
    rw [natCast_modRep_zmod, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [charGaussSum_def, gaussSum]
  refine Finset.sum_nbij' φ (fun j ↦ (j : ZMod χ.conductor))
    (fun _ _ ↦ Finset.mem_Icc.mpr (modRep_mem_Icc _)) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ ↦ hcast a)
    (fun j hj ↦ modRep_natCast_val (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    (fun a _ ↦ ?_)
  rw [hcast, AddChar.mulShift_apply, ← neg_eq_neg_one_mul, show (-a : ZMod χ.conductor) =
      ((-(φ a : ℤ) : ℤ) : ZMod χ.conductor) by rw [Int.cast_neg, Int.cast_natCast, hcast],
    ZMod.stdAddChar_coe]; congr 1; rw [zetaCyc_def, ← Complex.exp_int_mul]; congr 1
  have hfC : (χ.conductor : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.conductor_ne_zero; push_cast; ring
/-- Nonvanishing of $\tau(\chi_f)$. -/
theorem charGaussSum_ne_zero {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    charGaussSum χ ≠ 0 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; rw [charGaussSum_def]
  exact DirichletCharacter.gaussSum_ne_zero_of_isPrimitive
    χ.primitiveCharacter_isPrimitive (isPrimitive_stdAddChar_mulShift_neg_one χ.conductor)
/-- Parity product $\tau(\chi_f) \tau(\overline{\chi}_f) = (-1)^r f_\chi$ when
$\chi(-1) = (-1)^r$. -/
theorem charGaussSum_mul_charGaussSum_inv {n r : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ (-1) = (-1 : ℂ) ^ r) :
    charGaussSum χ * charGaussSum χ⁻¹ = (-1 : ℂ) ^ r * (χ.conductor : ℂ) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have : NeZero χ⁻¹.conductor := ⟨χ⁻¹.conductor_ne_zero⟩
  have step : ∀ {f : ℕ} [NeZero f] (_ : f = χ.conductor) (hd : f ∣ n)
      (ψ : DirichletCharacter ℂ f), DirichletCharacter.changeLevel hd ψ =
        DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ →
      gaussSum ψ (ZMod.stdAddChar.mulShift (-1)) =
        gaussSum χ.primitiveCharacter⁻¹ (ZMod.stdAddChar.mulShift (-1)) := by
    rintro f _ rfl hd ψ hψ
    exact congrArg (gaussSum · _) (DirichletCharacter.changeLevel_injective hd hψ)
  rw [charGaussSum_def, charGaussSum_def, step χ.conductor_inv χ⁻¹.conductor_dvd_level
    χ⁻¹.primitiveCharacter (by rw [DirichletCharacter.changeLevel_primitiveCharacter, map_inv,
      DirichletCharacter.changeLevel_primitiveCharacter])]
  have h := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
    χ.primitiveCharacter_isPrimitive (isPrimitive_stdAddChar_mulShift_neg_one χ.conductor)
  have hneg : χ.primitiveCharacter (-1) = (-1 : ℂ) ^ r := by
    simpa only [Int.cast_neg, Int.cast_one, hχ] using
      DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ (isCoprime_neg_one n)
  rwa [ZMod.card, hneg] at h

/-! ### Leopoldt's Character Coordinates, Eqs. `(6.2)`, `(6.4)`, and `ℚ`-Dimension -/

/-- Leopoldt's $\chi$-coordinate $y(\chi \mid a)$ defined by
$y(\chi \mid a)\,\tau(\overline{\chi}_f) = \sum_u \overline{\chi}(u)\,\sigma_u(a)$. -/
noncomputable def charCoord {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a : cycField n) : ℂ :=
  (∑ u : (ZMod n)ˣ, χ⁻¹ (u : ZMod n) * (galAutUnit n u a : ℂ)) / charGaussSum χ⁻¹
theorem charCoord_def {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a : cycField n) :
    charCoord χ a =
      (∑ u : (ZMod n)ˣ, χ⁻¹ (u : ZMod n) * (galAutUnit n u a : ℂ)) / charGaussSum χ⁻¹ := rfl
theorem charCoord_mul_charGaussSum_inv {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (a : cycField n) : charCoord χ a * charGaussSum χ⁻¹ =
      ∑ u : (ZMod n)ˣ, χ⁻¹ (u : ZMod n) * (galAutUnit n u a : ℂ) :=
  div_mul_cancel₀ _ (charGaussSum_ne_zero χ⁻¹)
/-- Residue-range defining equation $y(\chi \mid a)\,\tau(\overline{\chi}_f) =
\sum_{1 \le j \le n,\, (j, n) = 1} \overline{\chi}(j)\,\sigma_j(a)$. -/
theorem charCoord_mul_charGaussSum_inv_Icc {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (a : cycField n) : charCoord χ a * charGaussSum χ⁻¹ =
      ∑ j ∈ ((Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n)).attach,
        χ⁻¹ (j.1 : ZMod n) * (galAut n (Nat.isCoprime_iff_coprime.mpr
          (Finset.mem_filter.mp j.2).2) a : ℂ) := by
  rw [charCoord_mul_charGaussSum_inv]
  let φ (u : (ZMod n)ˣ) : ℕ := modRep n (u : ZMod n).val
  have hcast (u : (ZMod n)ˣ) : (φ u : ZMod n) = (u : ZMod n) := by
    rw [natCast_modRep_zmod, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmem (u : (ZMod n)ˣ) : φ u ∈ (Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (modRep_mem_Icc _),
      (ZMod.isUnit_iff_coprime _ n).mp (by rw [hcast]; exact u.isUnit)⟩
  refine Finset.sum_nbij' (fun u ↦ ⟨φ u, hmem u⟩)
    (fun j ↦ ZMod.unitOfCoprime j.1 (Finset.mem_filter.mp j.2).2) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) (fun u _ ↦ by ext; exact hcast u)
    (fun j _ ↦ by ext; have hj := Finset.mem_Icc.mp (Finset.mem_filter.mp j.2).1;
                   exact modRep_natCast_val hj.1 hj.2) (fun u _ ↦ ?_)
  dsimp only; rw [show galAutUnit n u = galAut n (Nat.isCoprime_iff_coprime.mpr
      (Finset.mem_filter.mp (hmem u)).2) by
    rw [galAut_eq_galAutUnit]; congr 1; ext; rw [val_unitOfIsCoprime, Int.cast_natCast, hcast],
    ← hcast u]
theorem charCoord_add {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a b : cycField n) :
    charCoord χ (a + b) = charCoord χ a + charCoord χ b := by
  simp only [charCoord_def, map_add, IntermediateField.coe_add, mul_add, Finset.sum_add_distrib,
    add_div]
theorem charCoord_smul_rat {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (q : ℚ)
    (a : cycField n) : charCoord χ (q • a) = (q : ℂ) * charCoord χ a := by
  rw [charCoord_def, charCoord_def]
  simp_rw [galAutUnit_smul_rat, mul_left_comm (χ⁻¹ _), ← Finset.mul_sum, mul_div_assoc]
private lemma charCoord_sum {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (χ : DirichletCharacter ℂ n) (f : ι → cycField n) :
    charCoord χ (∑ i ∈ s, f i) = ∑ i ∈ s, charCoord χ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [charCoord_def]
  | @insert x s hx ih => simp [Finset.sum_insert hx, charCoord_add, ih]

/-- Galois equivariance (unit form): $y(\chi \mid \sigma_u(a)) = \chi(u)\,y(\chi \mid a)$. -/
theorem charCoord_galAutUnit {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (u : (ZMod n)ˣ)
    (a : cycField n) : charCoord χ (galAutUnit n u a) = χ (u : ZMod n) * charCoord χ a := by
  rw [charCoord_def, charCoord_def, mul_div_assoc']; congr 1
  have hmul : ∀ v : (ZMod n)ˣ, χ⁻¹ ((v * u⁻¹ : (ZMod n)ˣ) : ZMod n) *
      (galAutUnit n (v * u⁻¹) (galAutUnit n u a) : ℂ) =
      χ (u : ZMod n) * (χ⁻¹ (v : ZMod n) * (galAutUnit n v a : ℂ)) := by
    intro v; rw [← AlgEquiv.mul_apply, ← galAutUnit_mul, inv_mul_cancel_right, Units.val_mul,
      map_mul, ← ZMod.inv_coe_unit u, ← char_inv_unit, inv_inv, mul_comm (χ⁻¹ _), mul_assoc]
  rw [← Fintype.sum_equiv (Equiv.mulRight u⁻¹)
    (fun v ↦ χ (u : ZMod n) * (χ⁻¹ (v : ZMod n) * (galAutUnit n v a : ℂ)))
    (fun w ↦ χ⁻¹ (w : ZMod n) * (galAutUnit n w (galAutUnit n u a) : ℂ))
    (fun v ↦ (hmul v).symm), Finset.mul_sum]
/-- Galois equivariance: $y(\chi \mid \sigma_k(a)) = \chi(k)\,y(\chi \mid a)$. -/
theorem charCoord_galAut {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) {k : ℤ}
    (hk : IsCoprime k n) (a : cycField n) :
    charCoord χ (galAut n hk a) = χ (k : ZMod n) * charCoord χ a := by
  rw [galAut_eq_galAutUnit, charCoord_galAutUnit, val_unitOfIsCoprime]
/-- Reconstruction formula:
$a = \frac{1}{\varphi(n)} \sum_{\chi \in \mathcal{X}} y(\chi \mid a)\,\tau(\overline{\chi}_f)$. -/
theorem reconstruction_formula {n : ℕ} [NeZero n] (a : cycField n) :
    (a : ℂ) = (n.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ n, charCoord χ a * charGaussSum χ⁻¹ := by
  have hsum : ∑ χ : DirichletCharacter ℂ n, charCoord χ a * charGaussSum χ⁻¹ =
      ∑ u : (ZMod n)ˣ, (galAutUnit n u a : ℂ) * ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (u : ZMod n) := by
    simp_rw [charCoord_mul_charGaussSum_inv]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have horth (u : (ZMod n)ˣ) : ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (u : ZMod n) =
      if u = 1 then (n.totient : ℂ) else 0 := by
    have h := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) u.isUnit 1
    simp only [map_one, mul_one] at h
    rw [Finset.sum_congr rfl (fun χ _ ↦ char_inv_unit χ u), h]
    congr 1; exact propext Units.val_eq_one
  simp_rw [horth] at hsum
  rw [hsum, Finset.sum_eq_single 1 (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd (mem_univ 1) h)]
  simp only [↓reduceIte, galAutUnit_one, AlgEquiv.one_apply]
  field_simp [Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne']
/-- Combined reconstruction:
$\sigma_u(a) = \varphi(n)^{-1} \sum_{\chi} y(\chi \mid a)\,\tau(\overline{\chi}_f)\,\chi(u)$. -/
theorem galAutUnit_eq_sum_charCoord {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (a : cycField n) :
    (galAutUnit n u a : ℂ) = (n.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ n, charCoord χ a * charGaussSum χ⁻¹ * χ (u : ZMod n) := by
  rw [reconstruction_formula (galAutUnit n u a)]; congr 1
  exact Finset.sum_congr rfl fun χ _ ↦ by rw [charCoord_galAutUnit]; ring
private lemma linearIndependent_complex_of_rat {d N : ℕ} {v : Fin d → Fin N → ℚ}
    (hv : LinearIndependent ℚ v) : LinearIndependent ℂ (fun i j ↦ (v i j : ℂ)) := by
  let f : (Fin d → ℚ) →ₗ[ℚ] (Fin N → ℚ) := Fintype.linearCombination ℚ v
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hv))
  let M (k : Fin d) (j : Fin N) : ℚ := (g (Pi.single j 1)) k
  have hM (k i : Fin d) : ∑ j : Fin N, M k j * v i j = if k = i then 1 else 0 := by
    have hfi : f (Pi.single i 1) = v i := by
      ext j; rw [Fintype.linearCombination_apply, Finset.sum_apply, Finset.sum_eq_single i
        (fun _ _ hc ↦ by simp [hc]) (fun h ↦ absurd (mem_univ i) h)]; simp
    have hgf : g (v i) = Pi.single i 1 := by
      simpa [hfi] using LinearMap.congr_fun hg (Pi.single i 1)
    have hvi : v i = ∑ j, v i j • Pi.single j (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [← Pi.single_apply i (1 : ℚ) k, ← hgf]; conv_rhs => rw [hvi, map_sum]
    simp only [M, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hsum : ∑ j, (M k j : ℂ) * ∑ i, c i * (v i j : ℂ) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hj := congrFun hc j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hj; rw [hj, mul_zero]
  rw [show (∑ j, (M k j : ℂ) * ∑ i, c i * (v i j : ℂ)) =
      ∑ i, c i * ((∑ j, M k j * v i j : ℚ) : ℂ) by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum
  simp_rw [hM] at hsum; rw [Finset.sum_eq_single k (fun _ _ hx ↦ by simp [Ne.symm hx])
    (fun h ↦ absurd (mem_univ k) h)] at hsum; simpa using hsum
private lemma sum_zmod_eq_sum_units {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n) :
    ∑ u : (ZMod n)ˣ, ψ (u : ZMod n) = ∑ x : ZMod n, ψ x := by
  classical
  symm; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod n ↦ IsUnit x),
    Finset.sum_eq_zero fun x hx ↦ MulChar.map_nonunit ψ (Finset.mem_filter.mp hx).2, add_zero]
  exact Finset.sum_bij (fun x hx ↦ (Finset.mem_filter.mp hx).2.unit)
    (fun _ _ ↦ Finset.mem_univ _) (fun x hx y hy hxy ↦ by
      rw [← (Finset.mem_filter.mp hx).2.unit_spec, ← (Finset.mem_filter.mp hy).2.unit_spec, hxy])
    (fun u _ ↦ ⟨(u : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by ext; simp⟩)
    (fun _ _ ↦ by simp)
private lemma column_orthogonality_units {n : ℕ} [NeZero n] (ψ χ : DirichletCharacter ℂ n) :
    ∑ u : (ZMod n)ˣ, ψ⁻¹ (u : ZMod n) * χ (u : ZMod n) =
      if ψ = χ then (n.totient : ℂ) else 0 := by
  rw [show (∑ u : (ZMod n)ˣ, ψ⁻¹ (u : ZMod n) * χ (u : ZMod n)) = ∑ x : ZMod n, (ψ⁻¹ * χ) x by
    rw [← sum_zmod_eq_sum_units (ψ⁻¹ * χ)]; rfl]
  split_ifs with h
  · subst h; rw [inv_mul_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one (inv_mul_eq_one.not.mpr h)
/-- The $\mathbb{Q}$-dimension of $\sum_{(j, n)=1} \mathbb{Q}\sigma_j(a)$ equals the number of
Dirichlet characters $\chi \bmod n$ with $y(\chi \mid a) \ne 0$. -/
theorem finrank_span_galAut_eq_card_charCoord_ne_zero {n : ℕ} [NeZero n] (a : cycField n) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun u : (ZMod n)ˣ ↦ galAutUnit n u a)) =
      (Finset.univ.filter fun χ : DirichletCharacter ℂ n ↦ charCoord χ a ≠ 0).card := by
  have := isCyclotomicExtension_cycField (n := n)
  have := IsCyclotomicExtension.finiteDimensional {n} ℚ (cycField n)
  let N := Module.finrank ℚ (cycField n); let e := Module.finBasis ℚ (cycField n)
  let E : (ZMod n)ˣ → Fin N → ℂ := fun w j ↦ (galAutUnit n w (e j) : ℂ)
  have hgal_repr (w) (x : cycField n) :
      (galAutUnit n w x : ℂ) = ∑ j, (e.repr x j : ℂ) * E w j := by
    conv_lhs => rw [← e.sum_repr x, map_sum, IntermediateField.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ galAutUnit_smul_rat w _ _
  let L_E : ((ZMod n)ˣ → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun α j ↦ ∑ w, E w j * α w
      map_add' := fun _ _ ↦ by ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [Finset.mul_sum, mul_left_comm] }
  have hL_inj : Function.Injective L_E := by
    rw [injective_iff_map_eq_zero]; intro α hα
    let σ (w : (ZMod n)ˣ) : cycField n →ₐ[ℚ] ℂ := (cycField n).val.comp (galAutUnit n w).toAlgHom
    have hσ : Function.Injective σ := fun _ _ hw ↦ galAutUnit_injective n
      (AlgEquiv.coe_toAlgHom_injective (AlgHom.ext fun x ↦ Subtype.ext (congrArg (· x) hw)))
    refine funext (Fintype.linearIndependent_iff.mp ((linearIndependent_algHom_toLinearMap ℚ
      (cycField n) ℂ).comp σ hσ) α (LinearMap.ext fun x ↦ ?_))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, σ, AlgHom.toLinearMap_apply,
      AlgHom.coe_comp, Function.comp_apply, AlgEquiv.toAlgHom_apply, IntermediateField.coe_val,
      LinearMap.zero_apply]
    simp_rw [hgal_repr _ x, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show (∑ w, α w * ((e.repr x j : ℂ) * E w j)) = (e.repr x j : ℂ) * L_E α j by
      dsimp [L_E]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      congrFun hα j, Pi.zero_apply, mul_zero]
  have hL_surj : Function.Surjective L_E :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, ZMod.card_units_eq_totient]
      exact (IsCyclotomicExtension.Rat.finrank n (cycField n)).symm)).mp hL_inj
  have hE_inj (y : Fin N → ℂ) (hy : ∀ w, ∑ j, y j * E w j = 0) : y = 0 := by
    ext i; obtain ⟨α, hα⟩ := hL_surj (Pi.single i 1)
    have h0 : ∑ w, α w * ∑ j, y j * E w j = 0 := Finset.sum_eq_zero fun w _ ↦ by rw [hy w, mul_zero]
    simp_rw [Finset.mul_sum] at h0; rw [Finset.sum_comm] at h0
    have h1 : ∑ j, L_E α j * y j = 0 := by
      rw [← h0]; refine Finset.sum_congr rfl fun j _ ↦ ?_; change (∑ w, E w j * α w) * y j = _
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa [fun j ↦ congrFun hα j, Pi.single_apply] using h1
  let V := Submodule.span ℚ (Set.range fun u : (ZMod n)ˣ ↦ galAutUnit n u a)
  let b := Module.finBasis ℚ V; let d := Module.finrank ℚ V
  let v : Fin d → cycField n := fun i ↦ (b i : cycField n)
  let S := Finset.univ.filter fun χ : DirichletCharacter ℂ n ↦ charCoord χ a ≠ 0
  let Ψ (x : cycField n) (χ : S) : ℂ := charCoord χ.1 x
  have hΨv_li : LinearIndependent ℂ (fun i : Fin d ↦ Ψ (v i)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hvan : ∀ x ∈ V, ∀ χ, χ ∉ S → charCoord χ x = 0 := by
      intro x hx; induction hx using Submodule.span_induction with
      | mem _ hm => obtain ⟨u, rfl⟩ := hm; intro χ hχ
                    rw [charCoord_galAutUnit, (by simpa [S] using hχ : charCoord χ a = 0), mul_zero]
      | zero => intro _ _; simp [charCoord_def]
      | add _ _ _ _ ih1 ih2 => intro χ hχ; rw [charCoord_add, ih1 χ hχ, ih2 χ hχ, add_zero]
      | smul _ _ _ ih => intro χ hχ; rw [charCoord_smul_rat, ih χ hχ, mul_zero]
    have hall (χ) : ∑ i : Fin d, c i * charCoord χ (v i) = 0 := by
      by_cases hχ : χ ∈ S
      · simpa [Ψ] using congrFun hc ⟨χ, hχ⟩
      · exact Finset.sum_eq_zero fun i _ ↦ by rw [hvan (v i) (b i).2 χ hχ, mul_zero]
    have hgal0 (w) : ∑ i : Fin d, c i * (galAutUnit n w (v i) : ℂ) = 0 := by
      simp_rw [galAutUnit_eq_sum_charCoord, mul_left_comm (c _) (n.totient : ℂ)⁻¹, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun χ _ ↦ ?_
      rw [show (∑ i : Fin d, (n.totient : ℂ)⁻¹ * (c i * (charCoord χ (v i) * charGaussSum χ⁻¹ *
          χ (w : ZMod n)))) = (n.totient : ℂ)⁻¹ * ((∑ i : Fin d, c i * charCoord χ (v i)) *
          (charGaussSum χ⁻¹ * χ (w : ZMod n))) by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hall χ, zero_mul, mul_zero]
    have hy0 : (fun j : Fin N ↦ ∑ i : Fin d, c i * (e.repr (v i) j : ℂ)) = 0 := by
      refine hE_inj _ fun w ↦ ?_; have h := hgal0 w
      simp_rw [hgal_repr w, Finset.mul_sum] at h; rw [← h, Finset.sum_comm]
      simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    let f_rep : cycField n →ₗ[ℚ] (Fin N → ℚ) :=
      (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin N)).toLinearMap.comp e.repr.toLinearMap
    exact Fintype.linearIndependent_iff.mp (linearIndependent_complex_of_rat
      ((b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)).map' f_rep
        (LinearMap.ker_eq_bot.mpr ((Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin N)).injective.comp
          e.repr.injective)))) c (funext fun j ↦ by
      simpa [f_rep, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hy0 j)
  have hd_le : d ≤ S.card := by
    simpa [Module.finrank_pi, Fintype.card_coe] using hΨv_li.fintype_card_le_finrank
  have hS_le : S.card ≤ d := by
    let W := Submodule.span ℂ (Set.range fun i : Fin d ↦ Ψ (v i))
    have hΨu (u : (ZMod n)ˣ) : Ψ (galAutUnit n u a) ∈ W := by
      let g : V := ⟨galAutUnit n u a, Submodule.subset_span ⟨u, rfl⟩⟩
      have hc : (g : cycField n) = ∑ i : Fin d, b.repr g i • v i := by
        have hs := congrArg Subtype.val (b.sum_repr g).symm
        change (g : cycField n) = ((∑ i, b.repr g i • b i : V) : cycField n) at hs
        rw [hs, Submodule.coe_sum]; rfl
      rw [show Ψ (galAutUnit n u a) = ∑ i : Fin d, (b.repr g i : ℂ) • Ψ (v i) by
        ext χ; change charCoord χ.1 (g : cycField n) = _
        rw [hc, charCoord_sum]; simp [Ψ, charCoord_smul_rat]]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hW_top : W = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      rw [show y = ∑ ψ : S, y ψ • Pi.single ψ (1 : ℂ) by
        ext; simp [Finset.sum_apply, Pi.single_apply]]
      refine Submodule.sum_mem _ fun ψ _ ↦ Submodule.smul_mem _ _ ?_
      rw [show Pi.single ψ (1 : ℂ) = ∑ u : (ZMod n)ˣ, ((n.totient : ℂ)⁻¹ *
          (charCoord ψ.1 a)⁻¹ * ψ.1⁻¹ (u : ZMod n)) • Ψ (galAutUnit n u a) by
        ext χ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Ψ, charCoord_galAutUnit,
          Pi.single_apply]
        simp_rw [mul_assoc, ← Finset.mul_sum]; simp_rw [← mul_assoc, ← Finset.sum_mul,
          column_orthogonality_units]
        by_cases hψχ : ψ = χ
        · subst hψχ; simp only [↓reduceIte]
          field_simp [Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne',
            (Finset.mem_filter.mp ψ.2).2]
        · rw [ite_eq_right (fun h ↦ hψχ (Subtype.ext h))]; simp [Ne.symm hψχ]]
      exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (hΨu u)
    have hfin := Submodule.finrank_mono (le_of_eq hW_top.symm)
    rw [finrank_top, Module.finrank_pi, Fintype.card_coe] at hfin
    exact hfin.trans ((finrank_span_le_card _).trans (by
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)))
  change d = S.card; omega

/-! ### Parity Characters, Matrix `A`, Unitary Matrix `X`, and Diagonalization `(6.6)`–`(6.8)` -/

/-- The subset $\mathcal{X}^{(r)} = \{\chi \in \mathcal{X} \mid \chi(-1) = (-1)^r\}$. -/
noncomputable def parityChars (n r : ℕ) : Finset (DirichletCharacter ℂ n) :=
  Finset.univ.filter fun χ ↦ χ (-1) = (-1 : ℂ) ^ r
@[simp] theorem mem_parityChars_iff {n r : ℕ} {χ : DirichletCharacter ℂ n} :
    χ ∈ parityChars n r ↔ χ (-1) = (-1 : ℂ) ^ r := by simp [parityChars]
theorem inv_mem_parityChars_iff {n r : ℕ} {χ : DirichletCharacter ℂ n} :
    χ⁻¹ ∈ parityChars n r ↔ χ ∈ parityChars n r := by
  simp only [mem_parityChars_iff, MulChar.inv_apply_eq_inv']
  rcases neg_one_pow_eq_or ℂ r with hr | hr <;> rw [hr]
  · exact inv_eq_one
  · exact ⟨fun h ↦ by rw [← inv_inv (χ (-1)), h]; norm_num, fun h ↦ by rw [h]; norm_num⟩

/-- For $n \ge 3$, $2 \cdot \#\mathcal{X}^{(r)} = \varphi(n)$ and
$\#\mathcal{X}^{(r)} = \varphi(n)/2$. -/
theorem two_mul_card_parityChars {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    2 * (parityChars n r).card = n.totient := by
  have : NeZero n := ⟨by omega⟩
  have h := DirichletCharacter.two_mul_card_apply_neg_one_mul_apply_neg_one_eq (R := ℂ)
    (a := n) (b := 1) (Or.inl (by omega)) (neg_one_pow_eq_or ℂ r)
  have heq : Nat.card {q : DirichletCharacter ℂ n × DirichletCharacter ℂ 1 //
      q.1 (-1) * q.2 (-1) = (-1 : ℂ) ^ r} = (parityChars n r).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]; refine Nat.card_congr
      { toFun := fun ⟨⟨χ, ψ⟩, hq⟩ ↦ ⟨χ, mem_parityChars_iff.mpr (by
          rw [Subsingleton.elim ψ 1] at hq; simpa using hq)⟩
        invFun := fun ⟨χ, hχ⟩ ↦ ⟨(χ, 1), by simpa using mem_parityChars_iff.mp hχ⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rwa [heq, Nat.totient_one, mul_one] at h
theorem card_parityChars {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    (parityChars n r).card = n.totient / 2 := by have h := two_mul_card_parityChars hn r; omega

/-- Parity support: if $\overline{a} = (-1)^r a$, then $y(\chi \mid a) = 0$ for
$\chi \notin \mathcal{X}^{(r)}$. -/
theorem charCoord_eq_zero_of_not_mem_parityChars {n r : ℕ} [NeZero n] {a : cycField n}
    (ha : star (a : ℂ) = (-1 : ℂ) ^ r * (a : ℂ)) {χ : DirichletCharacter ℂ n}
    (hχ : χ ∉ parityChars n r) : charCoord χ a = 0 := by
  have hgal : galAutUnit n (-1) a = ((-1 : ℚ) ^ r) • a := by
    ext; rw [galAutUnit_neg_one_eq_star, ha, IntermediateField.coe_smul, Rat.smul_def]
    push_cast; rfl
  have h1 := congrArg (charCoord χ) hgal; rw [charCoord_galAutUnit, charCoord_smul_rat] at h1
  push_cast at h1; change χ ((-1 : (ZMod n)ˣ) : ZMod n) * _ = _ at h1
  rw [Units.val_neg, Units.val_one] at h1
  exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left
    (sub_ne_zero.mpr (mem_parityChars_iff.not.mp hχ))

/-- The Galois-conjugate matrix $A = (\sigma_{j k^*}(a))_{j, k \in \mathcal{R}}$. -/
noncomputable def galoisConjMatrix (n : ℕ) [NeZero n] (a : cycField n) :
    Matrix (halfResidues n) (halfResidues n) ℂ :=
  Matrix.of fun j k ↦ (galAutUnit n (halfResiduesUnit n j * (halfResiduesUnit n k)⁻¹) a : ℂ)
theorem galoisConjMatrix_apply (n : ℕ) [NeZero n] (a : cycField n) (j k : halfResidues n) :
    galoisConjMatrix n a j k =
      (galAutUnit n (halfResiduesUnit n j * (halfResiduesUnit n k)⁻¹) a : ℂ) := rfl

/-- The rectangular character matrix
$X = \sqrt{2 / \varphi(n)}\,(\chi(k))_{k \in \mathcal{R}, \chi \in \mathcal{X}^{(r)}}$. -/
noncomputable def unitaryCharMatrix (n r : ℕ) : Matrix (halfResidues n) (parityChars n r) ℂ :=
  Matrix.of fun k χ ↦ (Real.sqrt (2 / (n.totient : ℝ)) : ℂ) * χ.1 (k.1 : ZMod n)
theorem unitaryCharMatrix_apply (n r : ℕ) (k : halfResidues n) (χ : parityChars n r) :
    unitaryCharMatrix n r k χ = (Real.sqrt (2 / (n.totient : ℝ)) : ℂ) * χ.1 (k.1 : ZMod n) := rfl
private lemma sqrt_two_div_totient_mul_self (n : ℕ) :
    (Real.sqrt (2 / (n.totient : ℝ)) : ℂ) * (Real.sqrt (2 / (n.totient : ℝ)) : ℂ) =
      2 / (n.totient : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
private lemma unitary_char_gram_entry {n r : ℕ} (hn : 3 ≤ n) {χ₁ χ₂ : DirichletCharacter ℂ n}
    (h1 : χ₁ (-1) = (-1 : ℂ) ^ r) (h2 : χ₂ (-1) = (-1 : ℂ) ^ r) :
    ∑ k : halfResidues n, ((Real.sqrt (2 / (n.totient : ℝ)) : ℂ) * χ₁ (k.1 : ZMod n)) *
        ((Real.sqrt (2 / (n.totient : ℝ)) : ℂ) * χ₂ (k.1 : ZMod n)) =
      if χ₁ * χ₂ = 1 then 1 else 0 := by
  have : NeZero n := ⟨by omega⟩
  have htotC : (n.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  have hfac : ∑ k : halfResidues n, ((Real.sqrt (2 / (n.totient : ℝ)) : ℂ) * χ₁ (k.1 : ZMod n)) *
        ((Real.sqrt (2 / (n.totient : ℝ)) : ℂ) * χ₂ (k.1 : ZMod n)) =
      (2 / (n.totient : ℂ)) * ∑ k : halfResidues n, χ₁ (k.1 : ZMod n) * χ₂ (k.1 : ZMod n) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_mul_mul_comm, sqrt_two_div_totient_mul_self]
  have heven (u : (ZMod n)ˣ) : χ₁ ((-u : (ZMod n)ˣ) : ZMod n) * χ₂ ((-u : (ZMod n)ˣ) : ZMod n) =
      χ₁ (u : ZMod n) * χ₂ (u : ZMod n) := by
    rw [Units.val_neg, ← neg_one_mul (u : ZMod n), map_mul, map_mul, h1, h2]
    have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
    linear_combination (χ₁ (u : ZMod n) * χ₂ (u : ZMod n)) * hsq
  have hfold := sum_units_eq_two_mul_sum_halfResidues hn
    (fun u : (ZMod n)ˣ ↦ χ₁ (u : ZMod n) * χ₂ (u : ZMod n)) heven
  simp only [nsmul_eq_mul, Nat.cast_ofNat, val_halfResiduesUnit] at hfold
  rw [hfac, div_eq_mul_inv, mul_comm (2 : ℂ), mul_assoc,
    show 2 * ∑ k : halfResidues n, χ₁ (k.1 : ZMod n) * χ₂ (k.1 : ZMod n) =
      ∑ x : ZMod n, (χ₁ * χ₂) x by rw [← hfold, ← sum_zmod_eq_sum_units]; rfl]
  split_ifs with h12
  · rw [h12, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, inv_mul_cancel₀ htotC]
  · rw [MulChar.sum_eq_zero_of_ne_one h12, mul_zero]

/-- Dual unitarity $\overline{X}^T X = I$. -/
theorem conjTranspose_mul_unitaryCharMatrix {n r : ℕ} (hn : 3 ≤ n) :
    (unitaryCharMatrix n r)ᴴ * unitaryCharMatrix n r = 1 := by
  ext χ₁ χ₂; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, unitaryCharMatrix_apply, star_mul', MulChar.star_apply',
    Complex.star_def, Complex.conj_ofReal]
  rw [unitary_char_gram_entry hn
    (mem_parityChars_iff.mp (inv_mem_parityChars_iff.mpr χ₁.2)) (mem_parityChars_iff.mp χ₂.2)]
  by_cases h12 : χ₁ = χ₂
  · subst h12; simp
  · simp [h12, show χ₁.1⁻¹ * χ₂.1 ≠ 1 from fun h ↦ h12 (Subtype.ext (inv_mul_eq_one.mp h))]

/-- Explicit bijection $\mathcal{R} \simeq \mathcal{X}^{(r)}$ and square unitary membership. -/
noncomputable def halfResiduesEquivParityChars {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    halfResidues n ≃ parityChars n r := Fintype.equivOfCardEq (by
  rw [Fintype.card_coe, Fintype.card_coe, card_halfResidues hn, card_parityChars hn r])
theorem submatrix_unitaryCharMatrix_mem_unitaryGroup {n r : ℕ} (hn : 3 ≤ n)
    (e : halfResidues n ≃ parityChars n r) :
    (unitaryCharMatrix n r).submatrix id e ∈ Matrix.unitaryGroup (halfResidues n) ℂ := by
  have hleft : ((unitaryCharMatrix n r).submatrix id e)ᴴ *
      ((unitaryCharMatrix n r).submatrix id e) = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    change ((unitaryCharMatrix n r)ᴴ * unitaryCharMatrix n r) (e a) (e b) = _
    rw [conjTranspose_mul_unitaryCharMatrix hn, Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab]
  rw [Matrix.mem_unitaryGroup_iff]; exact _root_.mul_eq_one_comm.mp hleft

/-- Unitarity $X \overline{X}^T = I$. -/
theorem unitaryCharMatrix_mul_conjTranspose {n r : ℕ} (hn : 3 ≤ n) :
    unitaryCharMatrix n r * (unitaryCharMatrix n r)ᴴ = 1 := by
  let e := halfResiduesEquivParityChars hn r
  have hu := Matrix.mem_unitaryGroup_iff.mp (submatrix_unitaryCharMatrix_mem_unitaryGroup hn e)
  ext j k; have hj := congrFun (congrFun hu j) k; rw [Matrix.mul_apply, Matrix.one_apply] at hj ⊢
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm.trans hj

/-- The diagonal eigenvalue matrix
$\Delta = \bigl(\tfrac{1}{2} y(\chi \mid a)\,\tau(\overline{\chi}_f)\,\delta_{\chi,\psi}
\bigr)_{\chi,\psi \in \mathcal{X}^{(r)}}$. -/
noncomputable def diagCharMatrix (n r : ℕ) [NeZero n] (a : cycField n) :
    Matrix (parityChars n r) (parityChars n r) ℂ :=
  Matrix.diagonal fun χ ↦ (1 / 2 : ℂ) * charCoord χ.1 a * charGaussSum χ.1⁻¹
theorem diagCharMatrix_apply (n r : ℕ) [NeZero n] (a : cycField n) (χ ψ : parityChars n r) :
    diagCharMatrix n r a χ ψ =
      if χ = ψ then (1 / 2 : ℂ) * charCoord χ.1 a * charGaussSum χ.1⁻¹ else 0 := rfl

/-- Unitary diagonalization: when $\overline{a} = (-1)^r a$, $X \Delta \overline{X}^T = A$. -/
theorem unitaryCharMatrix_mul_diagCharMatrix_mul_conjTranspose {n r : ℕ} [NeZero n]
    {a : cycField n} (ha : star (a : ℂ) = (-1 : ℂ) ^ r * (a : ℂ)) :
    unitaryCharMatrix n r * diagCharMatrix n r a * (unitaryCharMatrix n r)ᴴ =
      galoisConjMatrix n a := by
  ext j k
  rw [diagCharMatrix, Matrix.mul_apply, galoisConjMatrix_apply, galAutUnit_eq_sum_charCoord]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, unitaryCharMatrix_apply, star_mul',
    MulChar.star_apply', Complex.star_def, Complex.conj_ofReal]
  have hterm (χ : DirichletCharacter ℂ n) : χ (j.1 : ZMod n) * χ⁻¹ (k.1 : ZMod n) =
      χ ((halfResiduesUnit n j * (halfResiduesUnit n k)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    rw [← val_halfResiduesUnit n j, ← val_halfResiduesUnit n k, char_inv_unit,
      ZMod.inv_coe_unit (halfResiduesUnit n k), ← map_mul, ← Units.val_mul]
  have hsum : ∑ χ : parityChars n r, (Real.sqrt (2 / (n.totient : ℝ)) : ℂ) *
        χ.1 (j.1 : ZMod n) * ((1 / 2 : ℂ) * charCoord χ.1 a * charGaussSum χ.1⁻¹) *
        ((Real.sqrt (2 / (n.totient : ℝ)) : ℂ) * χ.1⁻¹ (k.1 : ZMod n)) =
      (n.totient : ℂ)⁻¹ * ∑ χ ∈ parityChars n r, charCoord χ a * charGaussSum χ⁻¹ *
          χ ((halfResiduesUnit n j * (halfResiduesUnit n k)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    rw [← Finset.sum_coe_sort (parityChars n r), Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_; rw [← hterm χ.1]
    have hcoeff : (Real.sqrt (2 / (n.totient : ℝ)) : ℂ) *
        (Real.sqrt (2 / (n.totient : ℝ)) : ℂ) * (1 / 2 : ℂ) = (n.totient : ℂ)⁻¹ := by
      rw [sqrt_two_div_totient_mul_self]; ring
    linear_combination (charCoord χ.1 a * charGaussSum χ.1⁻¹ *
      (χ.1 (j.1 : ZMod n) * χ.1⁻¹ (k.1 : ZMod n))) * hcoeff
  rw [hsum, Finset.sum_subset (Finset.subset_univ (parityChars n r)) fun χ _ hχ ↦ by
    rw [charCoord_eq_zero_of_not_mem_parityChars ha hχ, zero_mul, zero_mul]]

/-! ### Specialization to $\mathrm{ct}_1^{(r)}$ and $\widehat{\mathrm{ct}}_1^{(r)}$ -/

theorem galoisConjMatrix_cotangentNum_one {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) :
    galoisConjMatrix n ⟨cotangentNum n r 1,
      cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ =
      cotangentMatrix n r := by
  ext j k; rw [galoisConjMatrix_apply, cotangentMatrix_apply hn hr j k, galAutUnit_eq_galAut,
    galAut_cotangentNum hn hr _ (not_dvd_of_isCoprime hn isCoprime_one_left)]
  refine cotangentNum_congr (by omega) hr (not_dvd_of_isCoprime hn (by
    simpa only [mul_one] using (ZMod.val_coe_unit_coprime
      (halfResiduesUnit n j * (halfResiduesUnit n k)⁻¹)).isCoprime)) ?_
  simp only [mul_one, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
    Int.cast_mul, natCast_invMod_zmod, Units.val_mul, ← ZMod.inv_coe_unit, val_halfResiduesUnit]
theorem galoisConjMatrix_invCotangentNum_one {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) :
    galoisConjMatrix n ⟨invCotangentNum n r 1,
      invCotangentNum_mem_cycField hn hr isCoprime_one_left⟩ = (invCotangentMatrix n r)ᵀ := by
  ext j k; rw [galoisConjMatrix_apply, Matrix.transpose_apply, invCotangentMatrix_apply hn k j,
    galAutUnit_eq_galAut, galAut_invCotangentNum hn hr _ isCoprime_one_left]
  refine invCotangentNum_congr n r ?_
  let u := halfResiduesUnit n j * (halfResiduesUnit n k)⁻¹
  have hu : (invMod n ((u : ZMod n).val : ℤ) : ZMod n) = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    rw [natCast_invMod_zmod, Int.cast_natCast, ZMod.natCast_zmod_val, ← ZMod.inv_coe_unit]
  rw [← ZMod.intCast_eq_intCast_iff, one_mul, Int.cast_natCast, hu, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, natCast_invMod_zmod, Int.cast_natCast,
    show u⁻¹ = halfResiduesUnit n k * (halfResiduesUnit n j)⁻¹ by
      dsimp [u]; rw [mul_inv, inv_inv, mul_comm],
    Units.val_mul, ← ZMod.inv_coe_unit, val_halfResiduesUnit, val_halfResiduesUnit]

/-- The diagonal matrix $\Gamma = \bigl(\tfrac{1}{2} y(\chi \mid \mathrm{ct}_1^{(r)})\,
\tau(\overline{\chi}_f)\,\delta_{\chi, \psi}\bigr)_{\chi, \psi \in \mathcal{X}^{(r)}}$. -/
noncomputable def gammaMatrix (n r : ℕ) [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) :
    Matrix (parityChars n r) (parityChars n r) ℂ := diagCharMatrix n r ⟨cotangentNum n r 1,
  cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩
/-- The diagonal matrix $\widehat{\Gamma} = \bigl(\tfrac{1}{2}
y(\chi \mid \widehat{\mathrm{ct}}_1^{(r)})\,\tau(\overline{\chi}_f)\,
\delta_{\chi, \psi}\bigr)_{\chi, \psi \in \mathcal{X}^{(r)}}$. -/
noncomputable def gammaHatMatrix (n r : ℕ) [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) :
    Matrix (parityChars n r) (parityChars n r) ℂ := diagCharMatrix n r ⟨invCotangentNum n r 1,
  invCotangentNum_mem_cycField hn hr isCoprime_one_left⟩

/-- Unitary congruence $\mathrm{Ct}^{(r)} = X \Gamma \overline{X}^T$. -/
theorem cotangentMatrix_eq_unitary_conj_gammaMatrix {n r : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hr : 1 ≤ r) : cotangentMatrix n r =
      unitaryCharMatrix n r * gammaMatrix n r hn hr * (unitaryCharMatrix n r)ᴴ := by
  rw [gammaMatrix, unitaryCharMatrix_mul_diagCharMatrix_mul_conjTranspose
    (star_cotangentNum hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)),
    galoisConjMatrix_cotangentNum_one hn hr]
private lemma unitary_conj_cancel {n r : ℕ} (hn : 3 ≤ n)
    (D : Matrix (parityChars n r) (parityChars n r) ℂ) : (unitaryCharMatrix n r)ᴴ *
      (unitaryCharMatrix n r * D * (unitaryCharMatrix n r)ᴴ) * unitaryCharMatrix n r = D := by
  simp only [Matrix.mul_assoc, conjTranspose_mul_unitaryCharMatrix hn, Matrix.mul_one]
  rw [← Matrix.mul_assoc, conjTranspose_mul_unitaryCharMatrix hn, Matrix.one_mul]

/-- Invertibility of $\Gamma$. -/
theorem isUnit_gammaMatrix {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) :
    IsUnit (gammaMatrix n r hn hr) := by
  have hmul : gammaMatrix n r hn hr *
      ((unitaryCharMatrix n r)ᴴ * invCotangentMatrix n r * unitaryCharMatrix n r) = 1 := by
    rw [show gammaMatrix n r hn hr = (unitaryCharMatrix n r)ᴴ * cotangentMatrix n r *
      unitaryCharMatrix n r by rw [cotangentMatrix_eq_unitary_conj_gammaMatrix hn hr,
        unitary_conj_cancel hn]]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (unitaryCharMatrix n r)ᴴ, unitaryCharMatrix_mul_conjTranspose hn,
      Matrix.one_mul, ← Matrix.mul_assoc (cotangentMatrix n r),
      cotangentMatrix_mul_invCotangentMatrix hn hr, Matrix.one_mul,
      conjTranspose_mul_unitaryCharMatrix hn]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_right_inverse hmul))
/-- Unitary congruence $\widehat{\mathrm{Ct}}^{(r)} = X \Gamma^{-1} \overline{X}^T$. -/
theorem invCotangentMatrix_eq_unitary_conj_gammaMatrix_inv {n r : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hr : 1 ≤ r) : invCotangentMatrix n r =
      unitaryCharMatrix n r * (gammaMatrix n r hn hr)⁻¹ * (unitaryCharMatrix n r)ᴴ := by
  have hΓ := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gammaMatrix hn hr)
  have hright : cotangentMatrix n r *
      (unitaryCharMatrix n r * (gammaMatrix n r hn hr)⁻¹ * (unitaryCharMatrix n r)ᴴ) = 1 := by
    rw [cotangentMatrix_eq_unitary_conj_gammaMatrix hn hr]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (unitaryCharMatrix n r)ᴴ, conjTranspose_mul_unitaryCharMatrix hn,
      Matrix.one_mul, ← Matrix.mul_assoc (gammaMatrix n r hn hr), Matrix.mul_nonsing_inv _ hΓ,
      Matrix.one_mul, unitaryCharMatrix_mul_conjTranspose hn]
  rw [invCotangentMatrix_eq_inv hn hr, Matrix.inv_eq_right_inv hright]
/-- Unitary congruence $(\widehat{\mathrm{Ct}}^{(r)})^T = X \widehat{\Gamma} \overline{X}^T$. -/
theorem invCotangentMatrix_transpose_eq_unitary_conj_gammaHatMatrix {n r : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hr : 1 ≤ r) : (invCotangentMatrix n r)ᵀ =
      unitaryCharMatrix n r * gammaHatMatrix n r hn hr * (unitaryCharMatrix n r)ᴴ := by
  rw [gammaHatMatrix, unitaryCharMatrix_mul_diagCharMatrix_mul_conjTranspose
    (star_invCotangentNum hn hr isCoprime_one_left), galoisConjMatrix_invCotangentNum_one hn hr]

/-- Nonvanishing of $y(\chi \mid \mathrm{ct}_1^{(r)})$ for every $\chi \in \mathcal{X}^{(r)}$. -/
theorem charCoord_cotangentNum_one_ne_zero {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    {χ : DirichletCharacter ℂ n} (hχ : χ ∈ parityChars n r) :
    charCoord χ ⟨cotangentNum n r 1,
      cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ ≠ 0 := by
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gammaMatrix hn hr)).ne_zero
  rw [gammaMatrix, diagCharMatrix, Matrix.det_diagonal] at hdet
  exact fun h0 ↦ Finset.prod_ne_zero_iff.mp hdet ⟨χ, hχ⟩ (Finset.mem_univ _) (by simp [h0])
private lemma gammaMatrix_inv_eq_diagonal {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) :
    (gammaMatrix n r hn hr)⁻¹ = Matrix.diagonal fun χ : parityChars n r ↦
      ((1 / 2 : ℂ) * charCoord χ.1 ⟨cotangentNum n r 1,
        cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ *
        charGaussSum χ.1⁻¹)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [gammaMatrix, diagCharMatrix, Matrix.diagonal_mul_diagonal]
  ext χ ψ; rw [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs with h
  · exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
      (charCoord_cotangentNum_one_ne_zero hn hr χ.2)) (charGaussSum_ne_zero χ.1⁻¹))
  · rfl

/-- Matrix identity $\widehat{\Gamma} = \overline{X}^T \overline{X} \Gamma^{-1} X^T X$. -/
theorem gammaHatMatrix_eq_conj_gammaMatrix_inv {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) :
    gammaHatMatrix n r hn hr = (unitaryCharMatrix n r)ᴴ * (unitaryCharMatrix n r).map star *
      (gammaMatrix n r hn hr)⁻¹ * (unitaryCharMatrix n r)ᵀ * unitaryCharMatrix n r := by
  have hT : (invCotangentMatrix n r)ᵀ = (unitaryCharMatrix n r).map star *
      (gammaMatrix n r hn hr)⁻¹ * (unitaryCharMatrix n r)ᵀ := by
    rw [invCotangentMatrix_eq_unitary_conj_gammaMatrix_inv hn hr, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.mul_assoc, show ((unitaryCharMatrix n r)ᴴ)ᵀ =
        (unitaryCharMatrix n r).map star from by ext _ _; rfl,
      gammaMatrix_inv_eq_diagonal hn hr, Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  rw [← unitary_conj_cancel hn (gammaHatMatrix n r hn hr),
    ← invCotangentMatrix_transpose_eq_unitary_conj_gammaHatMatrix hn hr, hT]
  simp only [Matrix.mul_assoc]

private lemma conjTranspose_mul_map_star_unitaryCharMatrix {n r : ℕ} (hn : 3 ≤ n) :
    (unitaryCharMatrix n r)ᴴ * (unitaryCharMatrix n r).map star =
      Matrix.of fun χ₁ χ₂ : parityChars n r ↦ if χ₂.1 = χ₁.1⁻¹ then (1 : ℂ) else 0 := by
  ext χ₁ χ₂; rw [Matrix.mul_apply, Matrix.of_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, unitaryCharMatrix_apply, star_mul',
    MulChar.star_apply']
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [unitary_char_gram_entry hn (mem_parityChars_iff.mp (inv_mem_parityChars_iff.mpr χ₁.2))
    (mem_parityChars_iff.mp (inv_mem_parityChars_iff.mpr χ₂.2))]
  by_cases h12 : χ₂.1 = χ₁.1⁻¹
  · simp [h12]
  · simp [h12, show χ₁.1⁻¹ * χ₂.1⁻¹ ≠ 1 from fun h ↦
      h12 (by rw [← inv_inv χ₂.1, eq_inv_of_mul_eq_one_right h, inv_inv])]
private lemma transpose_mul_unitaryCharMatrix {n r : ℕ} (hn : 3 ≤ n) :
    (unitaryCharMatrix n r)ᵀ * unitaryCharMatrix n r =
      Matrix.of fun χ₁ χ₂ : parityChars n r ↦ if χ₂.1 = χ₁.1⁻¹ then (1 : ℂ) else 0 := by
  ext χ₁ χ₂; rw [Matrix.mul_apply, Matrix.of_apply]
  simp only [Matrix.transpose_apply, unitaryCharMatrix_apply]
  rw [unitary_char_gram_entry hn (mem_parityChars_iff.mp χ₁.2) (mem_parityChars_iff.mp χ₂.2)]
  by_cases h12 : χ₂.1 = χ₁.1⁻¹
  · simp [h12]
  · simp [h12, show χ₁.1 * χ₂.1 ≠ 1 from fun h ↦ h12 (eq_inv_of_mul_eq_one_right h)]

/-- For $\chi \in \mathcal{X}^{(r)}$,
$y(\chi \mid \widehat{\mathrm{ct}}_1^{(r)})\,\tau(\overline{\chi}_f) =
4\,y(\overline{\chi} \mid \mathrm{ct}_1^{(r)})^{-1}\,\tau(\chi_f)^{-1}$. -/
theorem charCoord_invCotangentNum_one_mul_charGaussSum_inv {n r : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hr : 1 ≤ r) {χ : DirichletCharacter ℂ n} (hχ : χ ∈ parityChars n r) :
    charCoord χ ⟨invCotangentNum n r 1, invCotangentNum_mem_cycField hn hr isCoprime_one_left⟩ *
      charGaussSum χ⁻¹ = 4 * (charCoord χ⁻¹ ⟨cotangentNum n r 1,
        cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩)⁻¹ *
      (charGaussSum χ)⁻¹ := by
  let ct1 : cycField n := ⟨cotangentNum n r 1,
    cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩
  let J : Matrix (parityChars n r) (parityChars n r) ℂ :=
    Matrix.of fun χ₁ χ₂ ↦ if χ₂.1 = χ₁.1⁻¹ then (1 : ℂ) else 0
  have hgh := congrFun (congrFun (gammaHatMatrix_eq_conj_gammaMatrix_inv hn hr) ⟨χ, hχ⟩) ⟨χ, hχ⟩
  rw [gammaHatMatrix, diagCharMatrix_apply, ite_eq_left rfl,
    conjTranspose_mul_map_star_unitaryCharMatrix hn, gammaMatrix_inv_eq_diagonal hn hr,
    Matrix.mul_assoc _ (unitaryCharMatrix n r)ᵀ, transpose_mul_unitaryCharMatrix hn] at hgh
  let χ_inv : parityChars n r := ⟨χ⁻¹, inv_mem_parityChars_iff.mpr hχ⟩
  have hprod : (J * (Matrix.diagonal fun ψ : parityChars n r ↦
      ((1 / 2 : ℂ) * charCoord ψ.1 ct1 * charGaussSum ψ.1⁻¹)⁻¹) * J) ⟨χ, hχ⟩ ⟨χ, hχ⟩ =
      ((1 / 2 : ℂ) * charCoord χ⁻¹ ct1 * charGaussSum χ)⁻¹ := by
    rw [Matrix.mul_apply]; simp only [J, Matrix.mul_diagonal, Matrix.of_apply]
    rw [Finset.sum_eq_single χ_inv (fun ψ _ hψ ↦ by
      rw [ite_eq_right (fun h ↦ hψ (Subtype.ext h)), zero_mul, zero_mul])
      (fun h ↦ absurd (mem_univ χ_inv) h)]; simp [χ_inv, ct1]
  have hgh' := hgh.trans hprod; have h2 := congrArg (2 * ·) hgh'
  rw [mul_inv, mul_inv, show (1 / 2 : ℂ)⁻¹ = 2 by norm_num] at h2; linear_combination h2

/-- For $n \ge 3$, $r \ge 1$, and $\chi \in \mathcal{X}^{(r)}$,
$y(\chi \mid \widehat{\mathrm{ct}}_1^{(r)}) =
\frac{4(-1)^r}{f_\chi}\,y(\overline{\chi} \mid \mathrm{ct}_1^{(r)})^{-1}$. -/
theorem charCoord_invCotangentNum_one_eq {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    {χ : DirichletCharacter ℂ n} (hχ : χ ∈ parityChars n r) :
    charCoord χ ⟨invCotangentNum n r 1, invCotangentNum_mem_cycField hn hr isCoprime_one_left⟩ =
      4 * (-1 : ℂ) ^ r / (χ.conductor : ℂ) * (charCoord χ⁻¹ ⟨cotangentNum n r 1,
        cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩)⁻¹ := by
  have h1 := charCoord_invCotangentNum_one_mul_charGaussSum_inv hn hr hχ
  have hprod := charGaussSum_mul_charGaussSum_inv (n := n) (r := r) (mem_parityChars_iff.mp hχ)
  have hsign : ((-1 : ℂ) ^ r)⁻¹ = (-1 : ℂ) ^ r := by
    rcases neg_one_pow_eq_or ℂ r with hr' | hr' <;> rw [hr'] <;> simp
  rw [← mul_inv_cancel_right₀ (charGaussSum_ne_zero χ⁻¹) (charCoord χ _), h1,
    mul_assoc _ _ (charGaussSum χ⁻¹)⁻¹, ← mul_inv, hprod, mul_inv, hsign]; ring

end Papers.arxiv_2503_01349
