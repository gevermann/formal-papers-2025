module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.MixedStates

import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walsh–Hadamard Orthogonality and Fourier Inversion on `𝔽₂ⁿ`

Additive and multiplicative Walsh–Hadamard transform identities on `QubitBasis n := Fin n → ZMod 2`,
reusing `Cslib.BitString.sum_chi` from `CslibFrontier.Foundations.BooleanAnalysis.Fourier`.
These power both the phase-gadget synthesis in Section 3 (`prop:univcpm`) and the Fourier normal
form uniqueness theorem in Section 5 (`prop:uniquefnf`, `main.tex:390-392, 520-538`).

## Main definitions

- `bitDot`: Inner product `x · y = ∑ i, x i * y i` in `ZMod 2`.
- `fourierParam`: Explicit inversion formula
  `λ_y = ∏_x (v_x / v_0)^(-2 (-1)^{x · y} / 2^n)` (`main.tex:391`).

## Main results

- `sum_neg_one_pow_bitDot`: `∑_x (-1)^(x · z) = if z = 0 then 2^n else 0` (`main.tex:532`).
- `walsh_dot_orthogonality`:
  `(-2 / 2^n) * ∑_x (y · x) * (-1)^(x · z) = δ_{y=z} - δ_{z=0}` (`main.tex:533`).
- `exists_walsh_phase_expansion`: Every `φ : QubitBasis n → ℝ` expands uniquely as
  `φ x = c₀ + ∑_{y ≠ 0} c_y (x · y)`.
- `fourier_mul_inversion` and `fourier_mul_unique`: Multiplicative Fourier inversion and uniqueness
  for strictly positive vectors `v : QubitBasis n → ℝ≥0` (`prop:uniquefnf`, `main.tex:523-538`).
-/

public section

namespace Papers.arxiv_2508_04296

open scoped NNReal

/-! ### Inner product and character orthogonality on `𝔽₂ⁿ` -/

/-- The `𝔽₂`-valued dot product `x · y = ∑ i, x i * y i` on `QubitBasis n`. -/
def bitDot {n : ℕ} (x y : QubitBasis n) : ZMod 2 :=
  ∑ i : Fin n, x i * y i

theorem bitDot_comm {n : ℕ} (x y : QubitBasis n) : bitDot x y = bitDot y x := by
  unfold bitDot
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem bitDot_zero_left {n : ℕ} (y : QubitBasis n) : bitDot 0 y = 0 := by
  simp [bitDot]

theorem bitDot_zero_right {n : ℕ} (x : QubitBasis n) : bitDot x 0 = 0 := by
  simp [bitDot]

theorem bitDot_add_left {n : ℕ} (x₁ x₂ y : QubitBasis n) :
    bitDot (x₁ + x₂) y = bitDot x₁ y + bitDot x₂ y := by
  simp [bitDot, add_mul, Finset.sum_add_distrib]

theorem bitDot_add_right {n : ℕ} (x y₁ y₂ : QubitBasis n) :
    bitDot x (y₁ + y₂) = bitDot x y₁ + bitDot x y₂ := by
  simp [bitDot, mul_add, Finset.sum_add_distrib]

@[simp]
theorem bitDot_zero_dim (x y : QubitBasis 0) : bitDot x y = 0 := by
  simp [bitDot]

@[simp]
theorem bitDot_one (x y : QubitBasis 1) : bitDot x y = x 0 * y 0 := by
  simp [bitDot]

theorem bitDot_splitBasis {n m : ℕ} (x y : QubitBasis (n + m)) :
    bitDot x y =
      bitDot (splitBasis n m x).1 (splitBasis n m y).1 +
      bitDot (splitBasis n m x).2 (splitBasis n m y).2 := by
  simp only [bitDot, splitBasis_apply_fst, splitBasis_apply_snd]
  exact Fin.sum_univ_add (fun i ↦ x i * y i)

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Sum over `ZMod 2` splits into its `0` and `1` terms. -/
theorem sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  change ∑ x : Fin 2, f x = f 0 + f 1
  exact Fin.sum_univ_two f

/-- Equivalence between `ZMod 2` and `Bool` sending `0 ↦ false`, `1 ↦ true`. -/
private def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then 1 else 0
  left_inv z := by fin_cases z <;> rfl
  right_inv b := by cases b <;> rfl

/-- Equivalence between `QubitBasis n` and `Fin n → Bool`. -/
private def basisEquivBitString (n : ℕ) : QubitBasis n ≃ (Fin n → Bool) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) zmod2EquivBool

private theorem neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · norm_num [ZMod.val_zero]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · rw [h2]; norm_num [ZMod.val_zero, ZMod.val_one]

private theorem neg_one_pow_bitDot_eq_chi {n : ℕ} (x z : QubitBasis n) :
    (-1 : ℝ) ^ (bitDot x z).val =
      Cslib.BitString.chi ℝ (Finset.univ.filter fun i : Fin n ↦ z i = 1)
        (basisEquivBitString n x) := by
  rw [Cslib.BitString.chi_eq_prod_univ]
  have hprod : ∀ s : Finset (Fin n),
      (-1 : ℝ) ^ (∑ i ∈ s, x i * z i).val = ∏ i ∈ s, (-1 : ℝ) ^ (x i * z i).val := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_val_add, ih]
  change (-1 : ℝ) ^ (∑ i : Fin n, x i * z i).val = _
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
    simp [hx, hz, basisEquivBitString, zmod2EquivBool, ZMod.val_one]

/-- Character orthogonality on `𝔽₂ⁿ`: `∑_x (-1)^(x · z) = 2^n δ_{z=0}` (`main.tex:532`). -/
theorem sum_neg_one_pow_bitDot {n : ℕ} (z : QubitBasis n) :
    ∑ x : QubitBasis n, (-1 : ℝ) ^ (bitDot x z).val =
      if z = 0 then (2 : ℝ) ^ n else 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ z i = 1
  have hrew : ∑ x : QubitBasis n, (-1 : ℝ) ^ (bitDot x z).val =
      ∑ b : Fin n → Bool, Cslib.BitString.chi ℝ S b := by
    rw [← (basisEquivBitString n).sum_comp (fun b ↦ Cslib.BitString.chi ℝ S b)]
    refine Finset.sum_congr rfl fun x _ ↦ neg_one_pow_bitDot_eq_chi x z
  rw [hrew, Cslib.BitString.sum_chi]
  simp only [Fintype.card_fin]
  have hS : S = ∅ ↔ z = 0 := by
    constructor
    · intro h
      funext i
      have hi : i ∉ S := by rw [h]; exact Finset.notMem_empty i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases zmod2_eq_zero_or_one (z i) with h0 | h1
      · exact h0
      · exact (hi h1).elim
    · intro h
      subst h
      ext i
      simp [S]
  by_cases hz : z = 0
  · simp [hz, hS.mpr hz]
  · have hSne : S ≠ ∅ := fun h ↦ hz (hS.mp h)
    simp [hz, hSne]

/-- Core identity `(a.val : ℝ) = (1 - (-1)^a.val) / 2` for `a : ZMod 2` (`main.tex:533`). -/
private theorem zmod2_val_eq_half_one_sub (a : ZMod 2) :
    (a.val : ℝ) = (1 - (-1 : ℝ) ^ a.val) / 2 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    norm_num [ZMod.val_zero, ZMod.val_one]

/-- Key Walsh–Hadamard orthogonality identity (`main.tex:533`):
`(-2 / 2^n) * ∑_x (y · x) * (-1)^(x · z) = δ_{y=z} - δ_{z=0}`. -/
theorem walsh_dot_orthogonality {n : ℕ} (y z : QubitBasis n) :
    (-2 : ℝ) / (2 : ℝ) ^ n *
      ∑ x : QubitBasis n, ((bitDot y x).val : ℝ) * (-1 : ℝ) ^ (bitDot x z).val =
      (if y = z then (1 : ℝ) else 0) - (if z = 0 then (1 : ℝ) else 0) := by
  have hsum :
      ∑ x : QubitBasis n, ((bitDot y x).val : ℝ) * (-1 : ℝ) ^ (bitDot x z).val =
      (1 / 2 : ℝ) * (∑ x : QubitBasis n, (-1 : ℝ) ^ (bitDot x z).val) -
      (1 / 2 : ℝ) * (∑ x : QubitBasis n, (-1 : ℝ) ^ (bitDot x (y + z)).val) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [zmod2_val_eq_half_one_sub (bitDot y x), bitDot_add_right, bitDot_comm x y,
      neg_one_pow_val_add]
    ring
  rw [hsum, sum_neg_one_pow_bitDot z, sum_neg_one_pow_bitDot (y + z)]
  have hyz : y + z = 0 ↔ y = z := by
    constructor
    · intro h
      funext i
      have hi : y i + z i = 0 := congr_fun h i
      rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
        rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
        simp_all [show (1 + 1 : ZMod 2) = 0 by decide]
    · intro h
      subst h
      funext i
      rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
        simp [hy, show (1 + 1 : ZMod 2) = 0 by decide]
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  by_cases h1 : y = z
  · have hsum0 : y + z = 0 := hyz.mpr h1
    rw [hsum0]
    by_cases h2 : z = 0
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      field_simp [h2n]
      ring
  · have hne : y + z ≠ 0 := fun h ↦ h1 (hyz.mp h)
    by_cases h2 : z = 0
    · subst h2
      simp only [add_zero, h1, ↓reduceIte]
      field_simp [h2n]
      ring
    · simp [h1, h2, hne]

/-! ### Additive Walsh–Hadamard expansion -/

/-- Additive Walsh–Hadamard expansion: every real-valued function `φ : 𝔽₂ⁿ → ℝ` has a unique
expansion `φ x = φ 0 + ∑_{y ≠ 0} c_y (x · y)`. -/
theorem walsh_additive_expansion {n : ℕ} (φ : QubitBasis n → ℝ) :
    let c : QubitBasis n → ℝ := fun y ↦
      if y = 0 then 0
      else (-2 : ℝ) / (2 : ℝ) ^ n *
        ∑ z : QubitBasis n, (φ z - φ 0) * (-1 : ℝ) ^ (bitDot z y).val
    ∀ x : QubitBasis n,
      φ 0 + ∑ y : QubitBasis n, c y * ((bitDot x y).val : ℝ) = φ x := by
  intro c x
  have hsum :
      ∑ y : QubitBasis n, c y * ((bitDot x y).val : ℝ) =
      ∑ z : QubitBasis n, (φ z - φ 0) *
        ((-2 : ℝ) / (2 : ℝ) ^ n *
          ∑ y : QubitBasis n, ((bitDot x y).val : ℝ) * (-1 : ℝ) ^ (bitDot y z).val) := by
    have h0 : ∀ y : QubitBasis n,
        c y * ((bitDot x y).val : ℝ) =
        ((-2 : ℝ) / (2 : ℝ) ^ n *
          ∑ z : QubitBasis n, (φ z - φ 0) * (-1 : ℝ) ^ (bitDot z y).val) *
          ((bitDot x y).val : ℝ) := by
      intro y
      by_cases hy : y = 0
      · subst hy; simp [c, bitDot_zero_right]
      · simp [c, hy]
    simp_rw [h0, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [bitDot_comm z y]
    ring
  rw [hsum]
  simp_rw [walsh_dot_orthogonality]
  have heval :
      ∑ z : QubitBasis n, (φ z - φ 0) *
        ((if x = z then (1 : ℝ) else 0) - (if z = 0 then (1 : ℝ) else 0)) =
      φ x - φ 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ z : QubitBasis n, (φ z - φ 0) * (if x = z then (1 : ℝ) else 0) = φ x - φ 0 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have h2 : ∑ z : QubitBasis n, (φ z - φ 0) * (if z = 0 then (1 : ℝ) else 0) = 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [h1, h2, sub_zero]
  rw [heval]
  ring

/-- Uniqueness of the additive Walsh–Hadamard coefficients. -/
theorem walsh_additive_unique {n : ℕ} (c₀ : ℝ) (c : QubitBasis n → ℝ)
    (φ : QubitBasis n → ℝ)
    (hφ : ∀ x : QubitBasis n, c₀ + ∑ y : QubitBasis n, c y * ((bitDot x y).val : ℝ) = φ x) :
    c₀ = φ 0 ∧
      ∀ z : QubitBasis n, z ≠ 0 →
        c z = (-2 : ℝ) / (2 : ℝ) ^ n *
          ∑ x : QubitBasis n, (φ x - φ 0) * (-1 : ℝ) ^ (bitDot x z).val := by
  have hc0_eq : c₀ = φ 0 := by
    have h0 := hφ 0
    simpa [bitDot_zero_left] using h0
  refine ⟨hc0_eq, fun z hz ↦ ?_⟩
  have hsub : ∀ x : QubitBasis n,
      φ x - φ 0 = ∑ y : QubitBasis n, c y * ((bitDot y x).val : ℝ) := by
    intro x
    rw [← hφ x, hc0_eq]
    have hcomm : ∑ y : QubitBasis n, c y * ((bitDot x y).val : ℝ) =
        ∑ y : QubitBasis n, c y * ((bitDot y x).val : ℝ) :=
      Finset.sum_congr rfl fun y _ ↦ by rw [bitDot_comm]
    linarith
  simp_rw [hsub, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ y : QubitBasis n,
      (-2 : ℝ) / (2 : ℝ) ^ n *
        ∑ x : QubitBasis n, c y * ((bitDot y x).val : ℝ) * (-1 : ℝ) ^ (bitDot x z).val =
      c y * (if y = z then (1 : ℝ) else 0) := by
    intro y
    have hfact :
        ∑ x : QubitBasis n, c y * ((bitDot y x).val : ℝ) * (-1 : ℝ) ^ (bitDot x z).val =
        c y * ∑ x : QubitBasis n, ((bitDot y x).val : ℝ) * (-1 : ℝ) ^ (bitDot x z).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hfact, ← mul_assoc, mul_comm ((-2 : ℝ) / (2 : ℝ) ^ n) (c y), mul_assoc,
      walsh_dot_orthogonality y z]
    simp [hz]
  simp_rw [hterm]
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hy; simp [hy]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-! ### Multiplicative Fourier inversion on `ℝ₊*` (`prop:uniquefnf`, `main.tex:390-392, 520-538`) -/

/-- Explicit Fourier normal form parameter `λ_y = ∏_x (v_x / v_0)^(-2 (-1)^{x·y} / 2^n)`
for `y ≠ 0` (`main.tex:391`). -/
noncomputable def fourierParam {n : ℕ} (v : QubitBasis n → ℝ≥0) (y : QubitBasis n) : ℝ≥0 :=
  if y = 0 then 1
  else ⟨∏ x : QubitBasis n,
      ((v x : ℝ) / (v 0 : ℝ)) ^ ((-2 : ℝ) * (-1 : ℝ) ^ (bitDot x y).val / (2 : ℝ) ^ n),
    Finset.prod_nonneg fun x _ ↦
      Real.rpow_nonneg (div_nonneg (v x).coe_nonneg (v 0).coe_nonneg) _⟩

theorem fourierParam_zero {n : ℕ} (v : QubitBasis n → ℝ≥0) : fourierParam v 0 = 1 := by
  simp [fourierParam]

theorem fourierParam_pos {n : ℕ} {v : QubitBasis n → ℝ≥0} (hv : ∀ x, 0 < v x)
    (y : QubitBasis n) : 0 < fourierParam v y := by
  by_cases hy : y = 0
  · subst hy; simp [fourierParam]
  · rw [← NNReal.coe_lt_coe]
    simp only [fourierParam, hy, ↓reduceIte, NNReal.coe_zero]
    exact Finset.prod_pos fun x _ ↦
      Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.mpr (hv x)) (NNReal.coe_pos.mpr (hv 0))) _

/-- Log of `fourierParam v y` equals the additive Walsh–Hadamard coefficient of `log ∘ v`. -/
private theorem log_fourierParam {n : ℕ} {v : QubitBasis n → ℝ≥0} (hv : ∀ x, 0 < v x)
    (y : QubitBasis n) :
    Real.log (fourierParam v y : ℝ) =
      if y = 0 then 0
      else (-2 : ℝ) / (2 : ℝ) ^ n *
        ∑ x : QubitBasis n, (Real.log (v x : ℝ) - Real.log (v 0 : ℝ)) *
          (-1 : ℝ) ^ (bitDot x y).val := by
  by_cases hy : y = 0
  · subst hy; simp [fourierParam]
  · simp only [fourierParam, hy, ↓reduceIte]
    change Real.log (∏ x : QubitBasis n,
      ((v x : ℝ) / (v 0 : ℝ)) ^ ((-2 : ℝ) * (-1 : ℝ) ^ (bitDot x y).val / (2 : ℝ) ^ n)) = _
    have hpos : ∀ x : QubitBasis n, 0 < (v x : ℝ) / (v 0 : ℝ) := fun x ↦
      div_pos (NNReal.coe_pos.mpr (hv x)) (NNReal.coe_pos.mpr (hv 0))
    rw [Real.log_prod fun x _ ↦ ne_of_gt (Real.rpow_pos_of_pos (hpos x) _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.log_rpow (hpos x),
      Real.log_div (ne_of_gt (NNReal.coe_pos.mpr (hv x))) (ne_of_gt (NNReal.coe_pos.mpr (hv 0)))]
    ring

/-- Multiplicative Fourier inversion (`prop:uniquefnf`, `main.tex:537`):
for any full-support vector `v : 𝔽₂ⁿ → ℝ≥0`, `v_0 * ∏_{y ≠ 0} (fourierParam v y)^(x · y) = v x`. -/
theorem fourier_mul_inversion {n : ℕ} {v : QubitBasis n → ℝ≥0} (hv : ∀ x, 0 < v x)
    (x : QubitBasis n) :
    v 0 * ∏ y : QubitBasis n, (fourierParam v y) ^ (bitDot x y).val = v x := by
  apply NNReal.coe_injective
  have hLpos : 0 < ((v 0 * ∏ y : QubitBasis n, (fourierParam v y) ^ (bitDot x y).val : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (mul_pos (hv 0) (Finset.prod_pos fun y _ ↦
      pow_pos (fourierParam_pos hv y) _))
  have hRpos : 0 < (v x : ℝ) := NNReal.coe_pos.mpr (hv x)
  apply Real.log_injOn_pos hLpos hRpos
  simp only [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_pow]
  rw [Real.log_mul (ne_of_gt (NNReal.coe_pos.mpr (hv 0)))
    (ne_of_gt (Finset.prod_pos fun y _ ↦ pow_pos (NNReal.coe_pos.mpr (fourierParam_pos hv y)) _))]
  rw [Real.log_prod fun y _ ↦
    ne_of_gt (pow_pos (NNReal.coe_pos.mpr (fourierParam_pos hv y)) _)]
  have hpow : ∀ y : QubitBasis n,
      Real.log ((fourierParam v y : ℝ) ^ (bitDot x y).val) =
      Real.log (fourierParam v y : ℝ) * ((bitDot x y).val : ℝ) := fun y ↦ by
    rw [Real.log_pow, mul_comm]
  simp_rw [hpow, log_fourierParam hv]
  exact walsh_additive_expansion (fun z ↦ Real.log (v z : ℝ)) x

/-- Uniqueness of multiplicative Fourier parameters (`prop:uniquefnf`, `main.tex:524-535`). -/
theorem fourier_mul_unique {n : ℕ} {v : QubitBasis n → ℝ≥0} (hv : ∀ x, 0 < v x)
    {Λ : ℝ≥0} (hΛ : 0 < Λ) {μ : QubitBasis n → ℝ≥0} (hμ0 : μ 0 = 1) (hμ : ∀ y, 0 < μ y)
    (heq : ∀ x : QubitBasis n, Λ * ∏ y : QubitBasis n, (μ y) ^ (bitDot x y).val = v x) :
    Λ = v 0 ∧ μ = fourierParam v := by
  have hlog : ∀ x : QubitBasis n,
      Real.log (Λ : ℝ) +
        ∑ y : QubitBasis n, Real.log (μ y : ℝ) * ((bitDot x y).val : ℝ) =
      Real.log (v x : ℝ) := by
    intro x
    have hx := congr_arg (fun r : ℝ≥0 ↦ Real.log (r : ℝ)) (heq x)
    simp only [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_pow] at hx
    rw [Real.log_mul (ne_of_gt (NNReal.coe_pos.mpr hΛ))
      (ne_of_gt (Finset.prod_pos fun y _ ↦ pow_pos (NNReal.coe_pos.mpr (hμ y)) _))] at hx
    rw [Real.log_prod fun y _ ↦ ne_of_gt (pow_pos (NNReal.coe_pos.mpr (hμ y)) _)] at hx
    simpa only [Real.log_pow, mul_comm] using hx
  obtain ⟨hΛ_log, hμ_log⟩ :=
    walsh_additive_unique (Real.log (Λ : ℝ)) (fun y ↦ Real.log (μ y : ℝ))
      (fun z ↦ Real.log (v z : ℝ)) hlog
  constructor
  · exact NNReal.coe_injective
      (Real.log_injOn_pos (NNReal.coe_pos.mpr hΛ) (NNReal.coe_pos.mpr (hv 0)) hΛ_log)
  · funext y
    by_cases hy : y = 0
    · subst hy; rw [hμ0, fourierParam_zero]
    · apply NNReal.coe_injective
      apply Real.log_injOn_pos (NNReal.coe_pos.mpr (hμ y))
        (NNReal.coe_pos.mpr (fourierParam_pos hv y))
      rw [hμ_log y hy, log_fourierParam hv y]
      simp [hy]

end Papers.arxiv_2508_04296
