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

public import Papers.arxiv_2508_04296.DiscardZX
public import Papers.arxiv_2508_04296.WalshFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Decohered ZX-Calculus: Syntax, Semantics, Embedding, and Wire Combinators

This module defines the probability parameter algebra (`Prob`, generalized XOR), the syntax and
direct `Mat_{ℝ≥0}` semantics of the decohered ZX-calculus (`DecZX`, `DecZX.interp`), its
grey-wire embedding into the discard ZX-calculus (`DecZX.toDiscardZX`), and compact-closed wire
combinators (`idDiag`, `scaleDiag`, `permDiag`, `swapBlock`, `cupN`, `capN`) following Section 4
and Section 5.1 of Carette, Cojocaru, and Vilmart, *The decohered ZX-calculus* (`arXiv:2508.04296`,
`main.tex:297-360`).

## Main definitions

- `Prob` and `Prob.xor` (`main.tex:312, 324-325`): Probability parameters `p ∈ [0, 1]` with the
  generalized XOR commutative monoid `p ⊕ q = p + q - 2pq`.
- `DecZX` and `DecZX.interp` (`main.tex:303-312`): Generators and direct interpretation in
  `Mat_{ℝ≥0}`.
- `DecZX.toDiscardZX` (`main.tex:261, 312`): Grey-wire embedding into `DiscardZX`.
- `DecZX.permDiag`, `DecZX.swapBlock`, `DecZX.cupN`, `DecZX.capN`: Wire permutations and
  `n`-qubit Bell states/effects.

## Main results

- `Prob.xor_comm`, `Prob.xor_assoc`, `Prob.xor_zero`, `Prob.xor_half`, `Prob.xor_one`.
- `DecZX.interp_toDiscardZX`: Exact compatibility of `DecZX.toDiscardZX` with the wave-map
  functor (`main.tex:312`).
- `DecZX.interp_permDiag`, `DecZX.interp_swapBlock`, `DecZX.interp_cupN`, `DecZX.interp_capN`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

/-! ### Index-arithmetic helpers for `splitBasis` -/

theorem splitBasis_symm_apply_lt {a b : ℕ} (x : QubitBasis a) (y : QubitBasis b)
    (i : Fin (a + b)) (hi : i.val < a) :
    (splitBasis a b).symm (x, y) i = x ⟨i.val, hi⟩ := by
  have heq : i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
  conv_lhs => rw [heq]
  exact splitBasis_symm_castAdd a b x y ⟨i.val, hi⟩

theorem splitBasis_symm_apply_ge {a b : ℕ} (x : QubitBasis a) (y : QubitBasis b)
    (i : Fin (a + b)) (hi : a ≤ i.val) :
    (splitBasis a b).symm (x, y) i = y ⟨i.val - a, by omega⟩ := by
  have heq : i = Fin.natAdd a ⟨i.val - a, by omega⟩ := Fin.ext (by simp; omega)
  conv_lhs => rw [heq]
  exact splitBasis_symm_natAdd a b x y ⟨i.val - a, by omega⟩

/-! ### Probability parameters and generalized XOR (`main.tex:312, 324-325`) -/

/-- Probability parameter `p ∈ [0, 1]` for decohered red spiders (`main.tex:312`). -/
@[ext]
structure Prob where
  /-- Underlying nonnegative real value `p ∈ [0, 1]`. -/
  val : ℝ≥0
  /-- Upper bound `p ≤ 1`. -/
  le_one : val ≤ 1

namespace Prob

/-- Zero probability `0 ∈ [0, 1]`. -/
def zero : Prob := ⟨0, zero_le_one⟩

/-- Unit probability `1 ∈ [0, 1]`. -/
def one : Prob := ⟨1, le_rfl⟩

/-- Fair coin probability `1/2 ∈ [0, 1]`. -/
noncomputable def half : Prob := ⟨(2 : ℝ≥0)⁻¹, by norm_num⟩

/-- Complement probability `1 - p ∈ [0, 1]`. -/
def compl (p : Prob) : Prob := ⟨1 - p.val, tsub_le_self⟩

/-- Classical bit probability (`0 ↦ 0`, `1 ↦ 1`). -/
def ofBit (b : ZMod 2) : Prob := if b = 0 then zero else one

/-- Generalized XOR `p ⊕ q = p + q - 2pq = p(1 - q) + (1 - p)q` (`main.tex:324`). -/
def xor (p q : Prob) : Prob :=
  ⟨p.val * q.compl.val + p.compl.val * q.val, by
    have hp : p.val + p.compl.val = 1 := add_tsub_cancel_of_le p.le_one
    have hq : q.val + q.compl.val = 1 := add_tsub_cancel_of_le q.le_one
    have hsum : (p.val * q.compl.val + p.compl.val * q.val) +
        (p.compl.val * q.compl.val + p.val * q.val) = 1 := by
      calc (p.val * q.compl.val + p.compl.val * q.val) +
            (p.compl.val * q.compl.val + p.val * q.val)
          = (p.val + p.compl.val) * (q.val + q.compl.val) := by ring
        _ = 1 * 1 := by rw [hp, hq]
        _ = 1 := one_mul 1
    exact le_iff_exists_add.mpr ⟨_, hsum.symm⟩⟩

/-- Conversion `μ ↦ μ / (1 + μ) ∈ [0, 1)` from green parameter to red probability
(`main.tex:297, 312`). -/
noncomputable def fromParam (μ : ℝ≥0) : Prob :=
  ⟨μ / (1 + μ), by
    rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < 1 + μ), one_mul]
    exact le_add_of_nonneg_left zero_le_one⟩

@[simp]
theorem zero_val : zero.val = 0 := by rfl

@[simp]
theorem one_val : one.val = 1 := by rfl

@[simp]
theorem half_val : half.val = (2 : ℝ≥0)⁻¹ := by rfl

@[simp]
theorem compl_val (p : Prob) : p.compl.val = 1 - p.val := by rfl

@[simp]
theorem compl_zero : zero.compl = one := by
  apply Prob.ext; simp [zero, one, compl]

@[simp]
theorem compl_one : one.compl = zero := by
  apply Prob.ext; simp [zero, one, compl]

@[simp]
theorem compl_half : half.compl = half := by
  apply Prob.ext
  change (1 - half.val : ℝ≥0) = half.val
  rw [tsub_eq_iff_eq_add_of_le half.le_one, half_val]
  norm_num

theorem add_compl_val (p : Prob) : p.val + p.compl.val = 1 :=
  add_tsub_cancel_of_le p.le_one

theorem compl_add_val (p : Prob) : p.compl.val + p.val = 1 := by
  rw [add_comm, add_compl_val]

@[simp]
theorem compl_compl (p : Prob) : p.compl.compl = p := by
  apply Prob.ext; exact tsub_tsub_cancel_of_le p.le_one

@[simp]
theorem xor_val (p q : Prob) :
    (p.xor q).val = p.val * q.compl.val + p.compl.val * q.val := by rfl

theorem xor_compl_val (p q : Prob) :
    (p.xor q).compl.val = p.compl.val * q.compl.val + p.val * q.val := by
  have hp := p.add_compl_val
  have hq := q.add_compl_val
  have hsum : (p.xor q).val + (p.compl.val * q.compl.val + p.val * q.val) = 1 := by
    rw [xor_val]
    calc (p.val * q.compl.val + p.compl.val * q.val) +
          (p.compl.val * q.compl.val + p.val * q.val)
        = (p.val + p.compl.val) * (q.val + q.compl.val) := by ring
      _ = 1 * 1 := by rw [hp, hq]
      _ = 1 := one_mul 1
  exact tsub_eq_of_eq_add_rev hsum.symm

theorem xor_val_real (p q : Prob) :
    ((p.xor q).val : ℝ) = (p.val : ℝ) + (q.val : ℝ) - 2 * (p.val : ℝ) * (q.val : ℝ) := by
  have hp : (p.compl.val : ℝ) = 1 - (p.val : ℝ) := NNReal.coe_sub p.le_one
  have hq : (q.compl.val : ℝ) = 1 - (q.val : ℝ) := NNReal.coe_sub q.le_one
  rw [xor_val, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hp, hq]
  ring

theorem xor_comm (p q : Prob) : p.xor q = q.xor p := by
  apply Prob.ext; simp only [xor_val]; ring

theorem xor_assoc (p q r : Prob) : (p.xor q).xor r = p.xor (q.xor r) := by
  apply Prob.ext; simp only [xor_val, xor_compl_val]; ring

@[simp]
theorem xor_zero (p : Prob) : p.xor zero = p := by
  apply Prob.ext; simp [xor_val]

@[simp]
theorem zero_xor (p : Prob) : zero.xor p = p := by
  rw [xor_comm, xor_zero]

@[simp]
theorem xor_half (p : Prob) : p.xor half = half := by
  apply Prob.ext
  simp only [xor_val, compl_half, half_val]
  calc p.val * (2 : ℝ≥0)⁻¹ + p.compl.val * (2 : ℝ≥0)⁻¹
      = (p.val + p.compl.val) * (2 : ℝ≥0)⁻¹ := by ring
    _ = 1 * (2 : ℝ≥0)⁻¹ := by rw [p.add_compl_val]
    _ = (2 : ℝ≥0)⁻¹ := one_mul _

@[simp]
theorem half_xor (p : Prob) : half.xor p = half := by
  rw [xor_comm, xor_half]

@[simp]
theorem xor_one (p : Prob) : p.xor one = p.compl := by
  apply Prob.ext; simp [xor_val]

@[simp]
theorem one_xor (p : Prob) : one.xor p = p.compl := by
  rw [xor_comm, xor_one]

@[simp]
theorem ofBit_zero : ofBit 0 = zero := by simp [ofBit]

@[simp]
theorem ofBit_one : ofBit 1 = one := by simp [ofBit]

theorem ofBit_add (a b : ZMod 2) : ofBit (a + b) = (ofBit a).xor (ofBit b) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 + 1 : ZMod 2) = 0 by decide]

@[simp]
theorem fromParam_val (μ : ℝ≥0) : (fromParam μ).val = μ / (1 + μ) := by rfl

theorem fromParam_compl_val (μ : ℝ≥0) : (fromParam μ).compl.val = 1 / (1 + μ) := by
  rw [compl_val, tsub_eq_iff_eq_add_of_le (fromParam μ).le_one, fromParam_val]
  have hne : (1 + μ : ℝ≥0) ≠ 0 := by positivity
  rw [← add_div, div_self hne]

@[simp]
theorem fromParam_zero : fromParam 0 = zero := by
  apply Prob.ext; simp [fromParam]

@[simp]
theorem fromParam_one : fromParam 1 = half := by
  apply Prob.ext
  simp only [fromParam_val, half_val]
  rw [show (1 + 1 : ℝ≥0) = 2 by norm_num, one_div]

theorem fromParam_inv {μ : ℝ≥0} (hμ : μ ≠ 0) :
    fromParam μ⁻¹ = (fromParam μ).compl := by
  apply Prob.ext
  simp only [fromParam_val, fromParam_compl_val]
  have h1 : (1 + μ : ℝ≥0) ≠ 0 := by positivity
  have h2 : (1 + μ⁻¹ : ℝ≥0) ≠ 0 := by positivity
  rw [div_eq_div_iff h2 h1, one_mul]
  field_simp [hμ]
  ring

theorem fromParam_toParam {p : Prob} (hp : p ≠ one) :
    fromParam (p.val / p.compl.val) = p := by
  have hne : p.compl.val ≠ 0 := by
    intro h0
    apply hp
    apply Prob.ext
    have h1 := p.add_compl_val
    rw [h0, add_zero] at h1
    exact h1
  apply Prob.ext
  simp only [fromParam_val]
  have hsum : 1 + p.val / p.compl.val = 1 / p.compl.val := by
    rw [one_add_div hne, compl_add_val]
  rw [hsum, div_div_div_cancel_right₀ hne, div_one]

end Prob

/-! ### Nonnegative elementary matrices and deterministic maps -/

/-- Deterministic matrix `|z⟩ ↦ |f z⟩` over `ℝ≥0`. -/
def detMatNNReal {n m : ℕ} (f : QubitBasis n → QubitBasis m) :
    Matrix (QubitBasis m) (QubitBasis n) ℝ≥0 :=
  Matrix.of fun u z ↦ if u = f z then 1 else 0

@[simp]
theorem detMatNNReal_apply {n m : ℕ} (f : QubitBasis n → QubitBasis m)
    (u : QubitBasis m) (z : QubitBasis n) :
    detMatNNReal f u z = if u = f z then 1 else 0 := by rfl

theorem detMatNNReal_congr {n m : ℕ} {f g : QubitBasis n → QubitBasis m}
    (h : ∀ z, f z = g z) : detMatNNReal f = detMatNNReal g := by
  ext u z; simp [detMatNNReal_apply, h z]

theorem detMatNNReal_id (n : ℕ) :
    detMatNNReal (id : QubitBasis n → QubitBasis n) = 1 := by
  ext u z; simp [detMatNNReal_apply, Matrix.one_apply]

theorem detMatNNReal_mul {n k m : ℕ} (g : QubitBasis k → QubitBasis m)
    (f : QubitBasis n → QubitBasis k) :
    detMatNNReal g * detMatNNReal f = detMatNNReal (g ∘ f) := by
  ext u z
  simp only [Matrix.mul_apply, detMatNNReal_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f z)]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem mul_detMatNNReal {n k m : ℕ} (M : Matrix (QubitBasis m) (QubitBasis k) ℝ≥0)
    (f : QubitBasis n → QubitBasis k) (u : QubitBasis m) (z : QubitBasis n) :
    (M * detMatNNReal f) u z = M u (f z) := by
  simp only [Matrix.mul_apply, detMatNNReal_apply]
  rw [Finset.sum_eq_single (f z)]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem detMatNNReal_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (f : QubitBasis n₁ → QubitBasis m₁) (g : QubitBasis n₂ → QubitBasis m₂) :
    tensorMat (detMatNNReal f) (detMatNNReal g) =
      detMatNNReal (fun z ↦ (splitBasis m₁ m₂).symm
        (f (splitBasis n₁ n₂ z).1, g (splitBasis n₁ n₂ z).2)) := by
  ext u z
  simp only [tensorMat_apply, detMatNNReal_apply]
  have hiff : ((splitBasis m₁ m₂ u).1 = f (splitBasis n₁ n₂ z).1 ∧
      (splitBasis m₁ m₂ u).2 = g (splitBasis n₁ n₂ z).2) ↔
      u = (splitBasis m₁ m₂).symm (f (splitBasis n₁ n₂ z).1, g (splitBasis n₁ n₂ z).2) := by
    constructor
    · rintro ⟨h1, h2⟩
      apply (splitBasis m₁ m₂).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext h1 h2
    · intro h; subst h; simp
  by_cases h : u = (splitBasis m₁ m₂).symm (f (splitBasis n₁ n₂ z).1, g (splitBasis n₁ n₂ z).2)
  · simp [h]
  · have h' : ¬((splitBasis m₁ m₂ u).1 = f (splitBasis n₁ n₂ z).1 ∧
        (splitBasis m₁ m₂ u).2 = g (splitBasis n₁ n₂ z).2) := fun hx ↦ h (hiff.mp hx)
    by_cases h1 : (splitBasis m₁ m₂ u).1 = f (splitBasis n₁ n₂ z).1
    · have h2 : (splitBasis m₁ m₂ u).2 ≠ g (splitBasis n₁ n₂ z).2 := fun h2 ↦ h' ⟨h1, h2⟩
      simp [h, h1, h2]
    · simp [h, h1]

theorem detMatNNReal_cast {n m n' m' : ℕ} (hm : m = m') (hn : n = n')
    (f : QubitBasis n → QubitBasis m) :
    castMat hm hn (detMatNNReal f) =
      detMatNNReal (castBasis hm ∘ f ∘ (castBasis hn).symm) := by
  ext u z
  simp only [castMat_apply, detMatNNReal_apply, Function.comp_apply]
  have hiff : (castBasis hm).symm u = f ((castBasis hn).symm z) ↔
      u = castBasis hm (f ((castBasis hn).symm z)) := by
    constructor
    · intro h; rw [← h, Equiv.apply_symm_apply]
    · intro h; rw [h, Equiv.symm_apply_apply]
  by_cases h : u = castBasis hm (f ((castBasis hn).symm z))
  · simp [h]
  · have h' : (castBasis hm).symm u ≠ f ((castBasis hn).symm z) := fun hx ↦ h (hiff.mp hx)
    simp [h, h']

/-- Nonnegative 2-qubit swap matrix (`main.tex:304`). -/
def swapMatNNReal : Matrix (QubitBasis 2) (QubitBasis 2) ℝ≥0 :=
  Matrix.of fun u z ↦ if u 0 = z 1 ∧ u 1 = z 0 then 1 else 0

/-- Nonnegative Bell state `1/2 (|00⟩ + |11⟩)` (`main.tex:304`). -/
noncomputable def cupMatNNReal : Matrix (QubitBasis 2) (QubitBasis 0) ℝ≥0 :=
  Matrix.of fun u _ ↦ if u 0 = u 1 then (2 : ℝ≥0)⁻¹ else 0

/-- Nonnegative Bell effect `2 (⟨00| + ⟨11|)` (`main.tex:304`). -/
def capMatNNReal : Matrix (QubitBasis 0) (QubitBasis 2) ℝ≥0 :=
  Matrix.of fun _ z ↦ if z 0 = z 1 then 2 else 0

/-- Nonnegative decohered green spider matrix `2^{n-1} (|0⟩^m⟨0|^n + μ|1⟩^m⟨1|^n)`
(`main.tex:306`). -/
noncomputable def gSpiderMatNNReal (n m : ℕ) (μ : ℝ≥0) :
    Matrix (QubitBasis m) (QubitBasis n) ℝ≥0 :=
  ((2 : ℝ≥0) ^ n / 2) • Matrix.of fun u z ↦
    (if u = 0 ∧ z = 0 then 1 else 0) + (if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ else 0)

/-- Nonnegative decohered red spider matrix (`main.tex:306-309`). -/
noncomputable def rSpiderMatNNReal (n m : ℕ) (p : Prob) :
    Matrix (QubitBasis m) (QubitBasis n) ℝ≥0 :=
  ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m) • Matrix.of fun u z ↦
    if parityZMod u + parityZMod z = 0 then p.compl.val else p.val

@[simp]
theorem swapMatNNReal_apply (u z : QubitBasis 2) :
    swapMatNNReal u z = if u 0 = z 1 ∧ u 1 = z 0 then 1 else 0 := by rfl

@[simp]
theorem cupMatNNReal_apply (u : QubitBasis 2) (z : QubitBasis 0) :
    cupMatNNReal u z = if u 0 = u 1 then (2 : ℝ≥0)⁻¹ else 0 := by rfl

@[simp]
theorem capMatNNReal_apply (u : QubitBasis 0) (z : QubitBasis 2) :
    capMatNNReal u z = if z 0 = z 1 then 2 else 0 := by rfl

@[simp]
theorem gSpiderMatNNReal_apply (n m : ℕ) (μ : ℝ≥0) (u : QubitBasis m) (z : QubitBasis n) :
    gSpiderMatNNReal n m μ u z =
      ((2 : ℝ≥0) ^ n / 2) *
        ((if u = 0 ∧ z = 0 then 1 else 0) +
          (if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ else 0)) := by rfl

@[simp]
theorem rSpiderMatNNReal_apply (n m : ℕ) (p : Prob) (u : QubitBasis m) (z : QubitBasis n) :
    rSpiderMatNNReal n m p u z =
      ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m) *
        (if parityZMod u + parityZMod z = 0 then p.compl.val else p.val) := by rfl

theorem swapMatNNReal_eq_detMat :
    swapMatNNReal = detMatNNReal (fun z i ↦ if i = 0 then z 1 else z 0) := by
  ext u z
  simp only [swapMatNNReal_apply, detMatNNReal_apply]
  have hiff : (u 0 = z 1 ∧ u 1 = z 0) ↔ u = fun i ↦ if i = 0 then z 1 else z 0 := by
    constructor
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
    · intro h; subst h; simp
  by_cases h : u = fun i ↦ if i = 0 then z 1 else z 0
  · simp [h]
  · have h' : ¬(u 0 = z 1 ∧ u 1 = z 0) := fun hx ↦ h (hiff.mp hx)
    simp [h, h']

/-! ### Decohered ZX-diagrams and direct `Mat_{ℝ≥0}` semantics (`main.tex:303-312`) -/

/-- Syntax of decohered ZX-diagrams `n → m` (`main.tex:303-312`). -/
inductive DecZX : ℕ → ℕ → Type where
  | empty : DecZX 0 0
  | wire : DecZX 1 1
  | swap : DecZX 2 2
  | cup : DecZX 0 2
  | cap : DecZX 2 0
  | gSpider (n m : ℕ) (μ : ℝ≥0) : DecZX n m
  | rSpider (n m : ℕ) (p : Prob) : DecZX n m
  | scalar (s : ℝ≥0) : DecZX 0 0
  | par {n₁ m₁ n₂ m₂ : ℕ} (D₁ : DecZX n₁ m₁) (D₂ : DecZX n₂ m₂) :
      DecZX (n₁ + n₂) (m₁ + m₂)
  | seq {n k m : ℕ} (D₁ : DecZX n k) (D₂ : DecZX k m) : DecZX n m

namespace DecZX

/-- Cast arities of a decohered ZX-diagram along equalities of wire counts. -/
@[expose] def castDiag {n m n' m' : ℕ} (hn : n = n') (hm : m = m') (D : DecZX n m) : DecZX n' m' :=
  hn ▸ hm ▸ D

@[simp]
theorem castDiag_rfl {n m : ℕ} (D : DecZX n m) : castDiag rfl rfl D = D := by rfl

/-- Direct matrix interpretation `⟦D⟧ ∈ M_{2^m × 2^n}(ℝ≥0)` (`main.tex:303-310`). -/
noncomputable def interp : {n m : ℕ} → DecZX n m → Matrix (QubitBasis m) (QubitBasis n) ℝ≥0
  | _, _, empty => 1
  | _, _, wire => 1
  | _, _, swap => swapMatNNReal
  | _, _, cup => cupMatNNReal
  | _, _, cap => capMatNNReal
  | _, _, gSpider n m μ => gSpiderMatNNReal n m μ
  | _, _, rSpider n m p => rSpiderMatNNReal n m p
  | _, _, scalar s => Matrix.of fun _ _ ↦ s
  | _, _, par D₁ D₂ => tensorMat D₁.interp D₂.interp
  | _, _, seq D₁ D₂ => D₂.interp * D₁.interp

@[simp]
theorem interp_empty : empty.interp = 1 := by rfl

@[simp]
theorem interp_wire : wire.interp = 1 := by rfl

@[simp]
theorem interp_swap : swap.interp = swapMatNNReal := by rfl

@[simp]
theorem interp_cup : cup.interp = cupMatNNReal := by rfl

@[simp]
theorem interp_cap : cap.interp = capMatNNReal := by rfl

@[simp]
theorem interp_gSpider (n m : ℕ) (μ : ℝ≥0) :
    (gSpider n m μ).interp = gSpiderMatNNReal n m μ := by rfl

@[simp]
theorem interp_rSpider (n m : ℕ) (p : Prob) :
    (rSpider n m p).interp = rSpiderMatNNReal n m p := by rfl

@[simp]
theorem interp_scalar (s : ℝ≥0) : (scalar s).interp = Matrix.of fun _ _ ↦ s := by rfl

@[simp]
theorem interp_par {n₁ m₁ n₂ m₂ : ℕ} (D₁ : DecZX n₁ m₁) (D₂ : DecZX n₂ m₂) :
    (par D₁ D₂).interp = tensorMat D₁.interp D₂.interp := by rfl

@[simp]
theorem interp_seq {n k m : ℕ} (D₁ : DecZX n k) (D₂ : DecZX k m) :
    (seq D₁ D₂).interp = D₂.interp * D₁.interp := by rfl

@[simp]
theorem interp_castDiag {n m n' m' : ℕ} (hn : n = n') (hm : m = m') (D : DecZX n m) :
    (castDiag hn hm D).interp = castMat hm hn D.interp := by
  subst hn; subst hm
  ext x y; simp [castDiag, castMat_apply]

/-! ### Embedding into the discard ZX-calculus (`main.tex:261, 312`) -/

/-- Embed a decohered ZX-diagram into the discard ZX-calculus with grey (decohered) wires
(`main.tex:261, 312`). -/
noncomputable def toDiscardZX : {n m : ℕ} → DecZX n m → DiscardZX n m
  | _, _, empty => DiscardZX.decDiag DiscardZX.empty
  | _, _, wire => DiscardZX.decDiag DiscardZX.wire
  | _, _, swap => DiscardZX.decDiag DiscardZX.swap
  | _, _, cup => DiscardZX.decDiag DiscardZX.cup
  | _, _, cap => DiscardZX.decDiag DiscardZX.cap
  | _, _, scalar s => DiscardZX.decDiag (DiscardZX.scalar s)
  | _, _, gSpider n m μ =>
    let α : ℝ := Real.arccos (1 - 2 * ((μ : ℝ) / (1 + (μ : ℝ))))
    let leg : DiscardZX n (n + 1) :=
      DiscardZX.castDiag (by omega : n + 0 = n) rfl
        (DiscardZX.par (DiscardZX.decWireN n) (DiscardZX.decDiag (DiscardZX.rSpider 0 1 α)))
    let body : DiscardZX n m :=
      DiscardZX.seq leg (DiscardZX.decDiag (DiscardZX.gSpider (n + 1) m 0))
    DiscardZX.castDiag (by omega : 0 + n = n) (by omega : 0 + m = m)
      (DiscardZX.par (DiscardZX.decDiag (DiscardZX.scalar ((1 + μ) / 2))) body)
  | _, _, rSpider n m p =>
    let β : ℝ := Real.arccos (1 - 2 * (p.val : ℝ))
    DiscardZX.decDiag (DiscardZX.rSpider n m β)
  | _, _, par D₁ D₂ => DiscardZX.par (toDiscardZX D₁) (toDiscardZX D₂)
  | _, _, seq D₁ D₂ => DiscardZX.seq (toDiscardZX D₁) (toDiscardZX D₂)

private theorem castMat_waveMap {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) :
    CPMap.cast hn hm (waveMap M) = waveMap (castMat hm hn M) := by
  subst hn; subst hm
  rw [CPMap.cast_rfl]
  congr 1; ext x y; simp [castMat_apply]

private theorem smulNNReal_id0_eq_waveMap (s : ℝ≥0) :
    CPMap.smulNNReal s (CPMap.id 0) = waveMap (Matrix.of fun (_ _ : QubitBasis 0) ↦ s) := by
  rw [← decoherenceMap_zero, ← waveMap_one, ← waveMap_smulNNReal]
  congr 1; ext u z
  have hu : u = z := Subsingleton.elim _ _
  simp [hu]

/-- Exact compatibility of the embedding `toDiscardZX`: the discard-ZX interpretation of
`toDiscardZX D` equals the wave map `uwave(⟦D⟧)` for every decohered ZX-diagram `D`
(`main.tex:312`). -/
theorem interp_toDiscardZX :
    ∀ {n m : ℕ} (D : DecZX n m), (toDiscardZX D).interp = waveMap D.interp
  | _, _, empty => by
    rw [toDiscardZX, DiscardZX.interp_decDiag, DiscardZX.interp_empty, decohere_id, interp_empty,
      waveMap_one]
  | _, _, wire => by
    rw [toDiscardZX, DiscardZX.interp_decDiag, DiscardZX.interp_wire, decohere_id, interp_wire,
      waveMap_one]
  | _, _, swap => by
    rw [toDiscardZX, DiscardZX.interp_decDiag, DiscardZX.decohere_interp_swap, interp_swap]
    congr 1
  | _, _, cup => by
    rw [toDiscardZX, DiscardZX.interp_decDiag, DiscardZX.decohere_interp_cup, interp_cup,
      ← waveMap_smulNNReal]
    congr 1; ext u z
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, cupMatNNReal_apply]
    split_ifs <;> simp
  | _, _, cap => by
    rw [toDiscardZX, DiscardZX.interp_decDiag, DiscardZX.decohere_interp_cap, interp_cap,
      ← waveMap_smulNNReal]
    congr 1; ext u z
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, capMatNNReal_apply]
    split_ifs <;> simp
  | _, _, scalar s => by
    rw [toDiscardZX, DiscardZX.interp_decDiag, DiscardZX.decohere_interp_scalar, interp_scalar,
      smulNNReal_id0_eq_waveMap]
  | _, _, gSpider n m μ => by
    unfold toDiscardZX
    dsimp only
    set α : ℝ := Real.arccos (1 - 2 * ((μ : ℝ) / (1 + (μ : ℝ))))
    have hpos : (0 : ℝ) < 1 + (μ : ℝ) := by positivity
    have hmem : 1 - 2 * ((μ : ℝ) / (1 + (μ : ℝ))) ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · have hle : (μ : ℝ) / (1 + (μ : ℝ)) ≤ 1 := by
          rw [div_le_one hpos]; linarith [μ.coe_nonneg]
        linarith
      · have hnn : (0 : ℝ) ≤ (μ : ℝ) / (1 + (μ : ℝ)) := by positivity
        linarith
    have hcos : Real.cos α = 1 - 2 * ((μ : ℝ) / (1 + (μ : ℝ))) := Real.cos_arccos hmem.1 hmem.2
    have hq : NNReal.mk ((1 + Real.cos α) / 2) (by linarith [Real.neg_one_le_cos α]) =
        (1 : ℝ≥0) / ((1 : ℝ≥0) + μ) := by
      apply NNReal.coe_injective
      change (1 + Real.cos α) / 2 = (1 : ℝ) / (1 + (μ : ℝ))
      rw [hcos]; field_simp [ne_of_gt hpos]; ring
    have hp : NNReal.mk ((1 - Real.cos α) / 2) (by linarith [Real.cos_le_one α]) =
        μ / ((1 : ℝ≥0) + μ) := by
      apply NNReal.coe_injective
      change (1 - Real.cos α) / 2 = (μ : ℝ) / (1 + (μ : ℝ))
      rw [hcos]; field_simp [ne_of_gt hpos]; ring
    have hr : (DiscardZX.decDiag (DiscardZX.rSpider 0 1 α)).interp =
        waveMap (Matrix.of fun (u : QubitBasis 1) (_ : QubitBasis 0) ↦
          if u 0 = 0 then (1 : ℝ≥0) / (1 + μ) else μ / (1 + μ)) := by
      rw [DiscardZX.interp_decDiag]
      have h := DiscardZX.decohere_interp_rSpider 0 1 α
      dsimp only at h
      rw [h, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0), CPMap.smulNNReal_one]
      congr 1; ext u z
      simp only [Matrix.of_apply, parityZMod_one, parityZMod_zero_dim, add_zero]
      by_cases hu : u 0 = 0
      · simp only [hu, ↓reduceIte]; exact congr_arg NNReal.toReal hq
      · simp only [hu, ↓reduceIte]; exact congr_arg NNReal.toReal hp
    have hg : (DiscardZX.decDiag (DiscardZX.gSpider (n + 1) m 0)).interp =
        waveMap (gSpiderMatNNReal (n + 1) m 1) := by
      rw [DiscardZX.interp_decDiag, DiscardZX.decohere_interp_gSpider (n + 1) m (by omega) 0,
        ← waveMap_smulNNReal]
      congr 1
    have hsc : (DiscardZX.decDiag (DiscardZX.scalar ((1 + μ) / 2))).interp =
        waveMap (Matrix.of fun (_ _ : QubitBasis 0) ↦ ((1 + μ) / 2 : ℝ≥0)) := by
      rw [DiscardZX.interp_decDiag, DiscardZX.decohere_interp_scalar, smulNNReal_id0_eq_waveMap]
    rw [DiscardZX.interp_castDiag, DiscardZX.interp_par, DiscardZX.interp_seq,
      DiscardZX.interp_castDiag, DiscardZX.interp_par, DiscardZX.interp_decWireN, ← waveMap_one,
      hr, hg, hsc, waveMap_tensor, castMat_waveMap, waveMap_comp, waveMap_tensor, castMat_waveMap]
    congr 1
    ext u z
    simp only [castMat_apply, tensorMat_apply, Matrix.of_apply, Matrix.mul_apply,
      gSpiderMatNNReal_apply, Matrix.one_apply, interp_gSpider]
    have hu2 : (splitBasis 0 m ((castBasis (by omega : 0 + m = m)).symm u)).2 = u := by
      funext i; simp
    have hz2 : (splitBasis 0 n ((castBasis (by omega : 0 + n = n)).symm z)).2 = z := by
      funext i; simp
    have hz1 : (splitBasis n 0 ((castBasis (by omega : n + 0 = n)).symm z)).1 = z := by
      funext i; rw [splitBasis_apply_fst, castBasis_symm_apply]; rfl
    rw [hu2, hz2, hz1]
    have h01 : (0 : QubitBasis (n + 1)) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    have hsplit0 : (splitBasis n 1 (0 : QubitBasis (n + 1))) = (0, 0) := by
      refine Prod.ext ?_ ?_ <;> (funext i; simp)
    have hsplit1 : (splitBasis n 1 (fun _ : Fin (n + 1) ↦ (1 : ZMod 2))) =
        (fun _ ↦ 1, fun _ ↦ 1) := by
      refine Prod.ext ?_ ?_ <;> (funext i; simp)
    have hsum : (∑ w : QubitBasis (n + 1),
        (((2 : ℝ≥0) ^ (n + 1) / 2) *
          ((if u = 0 ∧ w = 0 then (1 : ℝ≥0) else 0) +
            if u = (fun _ ↦ 1) ∧ w = (fun _ ↦ 1) then 1 else 0)) *
        ((if (splitBasis n 1 w).1 = z then 1 else 0) *
          if (splitBasis n 1 w).2 0 = 0 then (1 : ℝ≥0) / (1 + μ) else μ / (1 + μ))) =
        ((2 : ℝ≥0) ^ n) *
          ((if u = 0 ∧ z = 0 then (1 : ℝ≥0) / (1 + μ) else 0) +
            if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ / (1 + μ) else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : QubitBasis (n + 1)))]
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (fun _ ↦ 1)⟩)]
      have hrest : ∑ w ∈ (Finset.univ.erase (0 : QubitBasis (n + 1))).erase (fun _ ↦ 1),
          (((2 : ℝ≥0) ^ (n + 1) / 2) *
            ((if u = 0 ∧ w = 0 then (1 : ℝ≥0) else 0) +
              if u = (fun _ ↦ 1) ∧ w = (fun _ ↦ 1) then 1 else 0)) *
          ((if (splitBasis n 1 w).1 = z then 1 else 0) *
            if (splitBasis n 1 w).2 0 = 0 then (1 : ℝ≥0) / (1 + μ) else μ / (1 + μ)) = 0 := by
        apply Finset.sum_eq_zero
        intro w hw
        have hw1 : w ≠ (fun _ ↦ 1) := (Finset.mem_erase.mp hw).1
        have hw0 : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        simp [hw0, hw1]
      rw [hrest, add_zero, hsplit0, hsplit1]
      have h2n : (2 : ℝ≥0) ^ (n + 1) / 2 = (2 : ℝ≥0) ^ n := by
        rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
      rw [h2n]
      have h0z : ((0 : QubitBasis n) = z) ↔ (z = 0) := eq_comm
      have h1z : ((fun _ : Fin n ↦ (1 : ZMod 2)) = z) ↔ (z = fun _ ↦ 1) := eq_comm
      simp only [h01, h01.symm, and_true, and_false, ↓reduceIte, add_zero, zero_add,
        Pi.zero_apply, one_ne_zero, h0z, h1z]
      have h1 : ((2 : ℝ≥0) ^ n * if u = 0 then (1 : ℝ≥0) else 0) *
          ((if z = 0 then 1 else 0) * (1 / (1 + μ))) =
          (2 : ℝ≥0) ^ n * (if u = 0 ∧ z = 0 then 1 / (1 + μ) else 0) := by
        by_cases hu : u = 0 <;> by_cases hz : z = 0 <;> simp [hu, hz]
      have h2 : ((2 : ℝ≥0) ^ n * if u = (fun _ ↦ 1) then (1 : ℝ≥0) else 0) *
          ((if z = (fun _ ↦ 1) then 1 else 0) * (μ / (1 + μ))) =
          (2 : ℝ≥0) ^ n * (if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ / (1 + μ) else 0) := by
        by_cases hu : u = (fun _ ↦ 1) <;> by_cases hz : z = (fun _ ↦ 1) <;> simp [hu, hz]
      rw [h1, h2, ← mul_add]
    have hrf : ∀ x : QubitBasis (n + 1), (castBasis (rfl : n + 1 = n + 1)).symm x = x :=
      fun _ ↦ by funext i; rw [castBasis_symm_apply]; rfl
    simp only [hrf]
    rw [hsum]
    have hne : (1 + μ : ℝ≥0) ≠ 0 := by positivity
    have ha : ((1 + μ) / 2 : ℝ≥0) * (if u = 0 ∧ z = 0 then (1 : ℝ≥0) / (1 + μ) else 0) =
        (1 / 2 : ℝ≥0) * (if u = 0 ∧ z = 0 then 1 else 0) := by
      split_ifs <;> [field_simp [hne]; simp]
    have hb : ((1 + μ) / 2 : ℝ≥0) *
        (if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ / (1 + μ) else 0) =
        (1 / 2 : ℝ≥0) * (if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ else 0) := by
      split_ifs <;> [field_simp [hne]; simp]
    apply congr_arg NNReal.toReal
    calc ((1 + μ) / 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n *
            ((if u = 0 ∧ z = 0 then 1 / (1 + μ) else 0) +
              if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ / (1 + μ) else 0))
        = (2 : ℝ≥0) ^ n * (((1 + μ) / 2) * (if u = 0 ∧ z = 0 then 1 / (1 + μ) else 0) +
            ((1 + μ) / 2) * (if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ / (1 + μ) else 0)) := by
            ring
      _ = (2 : ℝ≥0) ^ n * ((1 / 2) * (if u = 0 ∧ z = 0 then 1 else 0) +
            (1 / 2) * (if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ else 0)) := by rw [ha, hb]
      _ = ((2 : ℝ≥0) ^ n / 2) * ((if u = 0 ∧ z = 0 then 1 else 0) +
            if u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ else 0) := by ring
  | _, _, rSpider n m p => by
    unfold toDiscardZX
    dsimp only
    rw [DiscardZX.interp_decDiag]
    set β : ℝ := Real.arccos (1 - 2 * (p.val : ℝ))
    have hmem : 1 - 2 * (p.val : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
      have hp1 : (p.val : ℝ) ≤ 1 := p.le_one
      have hp0 : (0 : ℝ) ≤ (p.val : ℝ) := p.val.coe_nonneg
      exact ⟨by linarith, by linarith⟩
    have hcos : Real.cos β = 1 - 2 * (p.val : ℝ) := Real.cos_arccos hmem.1 hmem.2
    have h := DiscardZX.decohere_interp_rSpider n m β
    dsimp only at h
    have hq' : (⟨(1 + Real.cos β) / 2, by linarith [Real.neg_one_le_cos β]⟩ : ℝ≥0) =
        p.compl.val := by
      apply NNReal.coe_injective
      change (1 + Real.cos β) / 2 = (p.compl.val : ℝ)
      rw [hcos, Prob.compl_val, NNReal.coe_sub p.le_one]; push_cast; ring
    have hp' : (⟨(1 - Real.cos β) / 2, by linarith [Real.cos_le_one β]⟩ : ℝ≥0) = p.val := by
      apply NNReal.coe_injective
      change (1 - Real.cos β) / 2 = (p.val : ℝ)
      rw [hcos]; ring
    rw [h, hq', hp', ← waveMap_smulNNReal, interp_rSpider]
    rfl
  | _, _, par D₁ D₂ => by
    rw [toDiscardZX, DiscardZX.interp_par, interp_toDiscardZX D₁, interp_toDiscardZX D₂,
      waveMap_tensor, interp_par]
  | _, _, seq D₁ D₂ => by
    rw [toDiscardZX, DiscardZX.interp_seq, interp_toDiscardZX D₁, interp_toDiscardZX D₂,
      waveMap_comp, interp_seq]

/-! ### Wire permutations, scalars, and `n`-qubit Bell states/effects -/

/-- `n`-qubit identity diagram `idDiag n : n → n`. -/
@[expose] def idDiag : (n : ℕ) → DecZX n n
  | 0 => empty
  | n + 1 => par (idDiag n) wire

@[simp]
theorem interp_idDiag (n : ℕ) : (idDiag n).interp = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [idDiag, interp_par, ih, interp_wire]
    ext x y
    simp only [tensorMat_apply, Matrix.one_apply]
    have hiff : ((splitBasis n 1 x).1 = (splitBasis n 1 y).1 ∧
        (splitBasis n 1 x).2 = (splitBasis n 1 y).2) ↔ x = y := by
      constructor
      · rintro ⟨h1, h2⟩; exact (splitBasis n 1).injective (Prod.ext h1 h2)
      · intro h; subst h; exact ⟨rfl, rfl⟩
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬((splitBasis n 1 x).1 = (splitBasis n 1 y).1 ∧
          (splitBasis n 1 x).2 = (splitBasis n 1 y).2) := fun hx ↦ h (hiff.mp hx)
      by_cases h1 : (splitBasis n 1 x).1 = (splitBasis n 1 y).1
      · have h2 : (splitBasis n 1 x).2 ≠ (splitBasis n 1 y).2 := fun h2 ↦ h' ⟨h1, h2⟩
        simp [h, h1, h2]
      · simp [h, h1]

/-- Multiply any diagram by a nonnegative scalar `s : ℝ≥0`. -/
@[expose] def scaleDiag (s : ℝ≥0) {n m : ℕ} (D : DecZX n m) : DecZX n m :=
  castDiag (Nat.zero_add n) (Nat.zero_add m) (par (scalar s) D)

theorem scaleDiag_eq_par (s : ℝ≥0) {n m : ℕ} (D : DecZX n m) :
    scaleDiag s D = castDiag (Nat.zero_add n) (Nat.zero_add m) (par (scalar s) D) := by rfl

@[simp]
theorem interp_scaleDiag (s : ℝ≥0) {n m : ℕ} (D : DecZX n m) :
    (scaleDiag s D).interp = s • D.interp := by
  ext u z
  simp only [scaleDiag, interp_castDiag, interp_par, interp_scalar, castMat_apply,
    tensorMat_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hu : (splitBasis 0 m ((castBasis (Nat.zero_add m)).symm u)).2 = u := by funext i; simp
  have hz : (splitBasis 0 n ((castBasis (Nat.zero_add n)).symm z)).2 = z := by funext i; simp
  rw [hu, hz]

/-- Basis action of a wire permutation `σ : Equiv.Perm (Fin n)`: wire `j` routes to `σ j`. -/
def permBasis {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : QubitBasis n) : QubitBasis n :=
  fun i ↦ z (σ.symm i)

@[simp]
theorem permBasis_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : QubitBasis n) (i : Fin n) :
    permBasis σ z i = z (σ.symm i) := by rfl

theorem permBasis_one {n : ℕ} : permBasis (1 : Equiv.Perm (Fin n)) = id := by
  funext z i; rfl

theorem permBasis_mul {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    permBasis (τ * σ) = permBasis τ ∘ permBasis σ := by
  funext z i
  change z ((τ * σ)⁻¹ i) = z (σ⁻¹ (τ⁻¹ i))
  rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]

/-- Disjoint union of two permutations `σ ∈ S_n` and `τ ∈ S_m` on `Fin (n + m)`. -/
def sumPerm {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (n + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

@[simp]
theorem sumPerm_castAdd {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (i : Fin n) :
    sumPerm σ τ (Fin.castAdd m i) = Fin.castAdd m (σ i) := by
  simp [sumPerm, finSumFinEquiv_symm_apply_castAdd]

@[simp]
theorem sumPerm_natAdd {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    sumPerm σ τ (Fin.natAdd n j) = Fin.natAdd n (τ j) := by
  simp [sumPerm, finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem sumPerm_symm {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    (sumPerm σ τ).symm = sumPerm σ.symm τ.symm := by
  ext i; rfl

/-- Block-swap permutation swapping the first `n` wires and the last `m` wires. -/
@[expose] def swapBlockPerm (n m : ℕ) : Equiv.Perm (Fin (n + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm m n))))

theorem swapBlockPerm_castAdd (n m : ℕ) (i : Fin n) :
    swapBlockPerm n m (Fin.castAdd m i) = Fin.cast (Nat.add_comm m n) (Fin.natAdd m i) := by
  rw [swapBlockPerm, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
    finSumFinEquiv_apply_right]
  rfl

theorem swapBlockPerm_natAdd (n m : ℕ) (j : Fin m) :
    swapBlockPerm n m (Fin.natAdd n j) = Fin.cast (Nat.add_comm m n) (Fin.castAdd n j) := by
  rw [swapBlockPerm, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
    finSumFinEquiv_apply_left]
  rfl

theorem swapBlockPerm_val (n m : ℕ) (i : Fin (n + m)) :
    (swapBlockPerm n m i).val = if i.val < n then i.val + m else i.val - n := by
  by_cases hi : i.val < n
  · have h : i = Fin.castAdd m ⟨i.val, hi⟩ := Fin.ext rfl
    conv_lhs => rw [h]
    rw [swapBlockPerm_castAdd]
    simp only [Fin.val_cast, Fin.val_natAdd, hi, ↓reduceIte]
    omega
  · have h : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [h]
    rw [swapBlockPerm_natAdd]
    simp only [Fin.val_cast, Fin.val_castAdd, hi, ↓reduceIte]

/-- Cycle permutation moving position `0` to position `k` (`1..k` shift down by `1`). -/
def moveZeroPerm : {n : ℕ} → Fin (n + 1) → Equiv.Perm (Fin (n + 1))
  | _, ⟨0, _⟩ => 1
  | 0, ⟨k + 1, hk⟩ => absurd hk (by omega)
  | m + 1, ⟨k + 1, hk⟩ =>
    let tail : Equiv.Perm (Fin (1 + (m + 1))) :=
      sumPerm (1 : Equiv.Perm (Fin 1)) (moveZeroPerm ⟨k, by omega⟩)
    let sw : Equiv.Perm (Fin (2 + m)) :=
      sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin m))
    let e1 : Fin (1 + (m + 1)) ≃ Fin (m + 2) := finCongr (by omega)
    let e2 : Fin (2 + m) ≃ Fin (m + 2) := finCongr (by omega)
    (e2.symm.trans (sw.trans e2)).trans (e1.symm.trans (tail.trans e1))

private theorem moveZeroPerm_zero {n : ℕ} (k : Fin (n + 1)) : moveZeroPerm k 0 = k := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by omega)
    subst hk; rfl
  | succ m ih =>
    rcases k with ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ k =>
      change (finCongr (by omega : 1 + (m + 1) = m + 2))
        (sumPerm (1 : Equiv.Perm (Fin 1)) (moveZeroPerm ⟨k, by omega⟩)
          ((finCongr (by omega : 1 + (m + 1) = m + 2)).symm
            ((finCongr (by omega : 2 + m = m + 2))
              (sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin m))
                ((finCongr (by omega : 2 + m = m + 2)).symm (0 : Fin (m + 2))))))) =
        ⟨k + 1, hk⟩
      have h0 : (finCongr (by omega : 2 + m = m + 2)).symm (0 : Fin (m + 2)) =
          Fin.castAdd m (0 : Fin 2) := Fin.ext (by simp)
      rw [h0, sumPerm_castAdd, Equiv.swap_apply_left]
      have h1 : (finCongr (by omega : 1 + (m + 1) = m + 2)).symm
          ((finCongr (by omega : 2 + m = m + 2)) (Fin.castAdd m (1 : Fin 2))) =
          Fin.natAdd 1 (0 : Fin (m + 1)) := Fin.ext (by simp)
      rw [h1, sumPerm_natAdd, ih ⟨k, by omega⟩]
      ext; simp; omega

/-- Diagram moving wire `0` to position `k` (`moveZeroPerm k`). -/
def moveZeroDiag : {n : ℕ} → Fin (n + 1) → DecZX (n + 1) (n + 1)
  | n, ⟨0, _⟩ => idDiag (n + 1)
  | 0, ⟨k + 1, hk⟩ => absurd hk (by omega)
  | m + 1, ⟨k + 1, hk⟩ =>
    seq (castDiag (by omega : 2 + m = m + 2) (by omega : 2 + m = m + 2) (par swap (idDiag m)))
      (castDiag (by omega : 1 + (m + 1) = m + 2) (by omega : 1 + (m + 1) = m + 2)
        (par wire (moveZeroDiag ⟨k, by omega⟩)))

private theorem interp_moveZeroDiag {n : ℕ} (k : Fin (n + 1)) :
    (moveZeroDiag k).interp = detMatNNReal (permBasis (moveZeroPerm k)) := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    simp [moveZeroDiag, moveZeroPerm, permBasis_one, detMatNNReal_id]
  | succ m ih =>
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      simp [moveZeroDiag, moveZeroPerm, permBasis_one, detMatNNReal_id]
    | succ k =>
      simp only [moveZeroDiag, interp_seq, interp_castDiag, interp_par, interp_swap,
        interp_idDiag, interp_wire, ih, swapMatNNReal_eq_detMat, ← detMatNNReal_id,
        detMatNNReal_tensor, detMatNNReal_cast, detMatNNReal_mul]
      apply detMatNNReal_congr
      intro z
      funext i
      simp only [Function.comp_apply, castBasis_apply, permBasis_apply, moveZeroPerm,
        Equiv.symm_trans_apply, Equiv.symm_symm, sumPerm_symm, Equiv.symm_swap, id_eq]
      have hstep : ∀ (w : QubitBasis (m + 2)) (j : Fin (m + 2)),
          ((splitBasis 1 (m + 1)).symm
              (((splitBasis 1 (m + 1)) ((castBasis (by omega : 1 + (m + 1) = m + 2)).symm w)).1,
                permBasis (moveZeroPerm ⟨k, by omega⟩)
                  ((splitBasis 1 (m + 1))
                    ((castBasis (by omega : 1 + (m + 1) = m + 2)).symm w)).2))
            ((finCongr (by omega : m + 2 = 1 + (m + 1))) j) =
          w ((finCongr (by omega : 1 + (m + 1) = m + 2))
            ((sumPerm (Equiv.symm (1 : Equiv.Perm (Fin 1))) (moveZeroPerm ⟨k, by omega⟩).symm)
              ((finCongr (by omega : 1 + (m + 1) = m + 2)).symm j))) := by
        intro w j
        by_cases hj : j.val = 0
        · rw [splitBasis_symm_apply_lt _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
            splitBasis_apply_fst, castBasis_symm_apply]
          have h0 : (finCongr (by omega : 1 + (m + 1) = m + 2)).symm j =
              Fin.castAdd (m + 1) (0 : Fin 1) := Fin.ext (by simp [hj])
          rw [h0, sumPerm_castAdd]
          congr 1; ext; simp [hj]
        · rw [splitBasis_symm_apply_ge _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
            permBasis_apply, splitBasis_apply_snd, castBasis_symm_apply]
          have h1 : (finCongr (by omega : 1 + (m + 1) = m + 2)).symm j =
              Fin.natAdd 1 ⟨j.val - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [h1, sumPerm_natAdd]
          congr 1
      rw [hstep]
      set j' : Fin (m + 2) := (finCongr (by omega : 1 + (m + 1) = m + 2))
        ((sumPerm (Equiv.symm (1 : Equiv.Perm (Fin 1))) (moveZeroPerm ⟨k, by omega⟩).symm)
          ((finCongr (by omega : 1 + (m + 1) = m + 2)).symm i))
      simp only [castBasis_apply]
      by_cases hj0 : j'.val = 0
      · rw [splitBasis_symm_apply_lt _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega)]
        have ha : (⟨((finCongr (by omega : m + 2 = 2 + m)) j').val,
            by simp only [finCongr_apply, Fin.val_cast]; omega⟩ : Fin 2) = 0 :=
          Fin.ext (by simp [hj0])
        simp only [ha, ↓reduceIte, splitBasis_apply_fst, castBasis_symm_apply]
        have hb : (finCongr (by omega : 2 + m = m + 2)).symm j' = Fin.castAdd m (0 : Fin 2) :=
          Fin.ext (by simp [hj0])
        rw [hb, sumPerm_castAdd, Equiv.swap_apply_left]
      · by_cases hj1 : j'.val = 1
        · rw [splitBasis_symm_apply_lt _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega)]
          have ha : (⟨((finCongr (by omega : m + 2 = 2 + m)) j').val,
              by simp only [finCongr_apply, Fin.val_cast]; omega⟩ : Fin 2) ≠ 0 := fun h ↦ by
            have := congr_arg Fin.val h; simp [hj1] at this
          simp only [ha, ↓reduceIte, splitBasis_apply_fst, castBasis_symm_apply]
          have hb : (finCongr (by omega : 2 + m = m + 2)).symm j' = Fin.castAdd m (1 : Fin 2) :=
            Fin.ext (by simp [hj1])
          rw [hb, sumPerm_castAdd, Equiv.swap_apply_right]
        · rw [splitBasis_symm_apply_ge _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
            splitBasis_apply_snd, castBasis_symm_apply]
          have hb : (finCongr (by omega : 2 + m = m + 2)).symm j' =
              Fin.natAdd 2 ⟨j'.val - 2, by omega⟩ := Fin.ext (by simp; omega)
          rw [hb, sumPerm_natAdd]
          congr 1

/-- Restrict a permutation of `Fin (n + 1)` fixing `0` to `Fin n`. -/
def restrictPerm {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (h0 : τ 0 = 0) :
    Equiv.Perm (Fin n) where
  toFun i := (τ i.succ).pred (by
    intro h; exact Fin.succ_ne_zero i (τ.injective (h.trans h0.symm)))
  invFun i := (τ.symm i.succ).pred (by
    intro h
    have h0' : τ.symm 0 = 0 := (Equiv.symm_apply_eq τ).mpr h0.symm
    exact Fin.succ_ne_zero i (τ.symm.injective (h.trans h0'.symm)))
  left_inv i := by simp
  right_inv i := by simp

private theorem restrictPerm_symm_succ {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (h0 : τ 0 = 0)
    (i : Fin n) : ((restrictPerm τ h0).symm i).succ = τ.symm i.succ := by
  simp [restrictPerm]

/-- Wire permutation diagram `permDiag σ : n → n` built from `swap` and `wire`. -/
def permDiag : {n : ℕ} → Equiv.Perm (Fin n) → DecZX n n
  | 0, _ => empty
  | n + 1, σ =>
    let k := σ 0
    let τ : Equiv.Perm (Fin (n + 1)) := (moveZeroPerm k).symm * σ
    have h0 : τ 0 = 0 := by
      simp only [τ, Equiv.Perm.mul_apply, k]
      exact (Equiv.symm_apply_eq (moveZeroPerm (σ 0))).mpr (moveZeroPerm_zero (σ 0)).symm
    let σ' : Equiv.Perm (Fin n) := restrictPerm τ h0
    seq (castDiag (by omega : 1 + n = n + 1) (by omega : 1 + n = n + 1)
          (par wire (permDiag σ')))
      (moveZeroDiag k)

theorem interp_permDiag :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), (permDiag σ).interp = detMatNNReal (permBasis σ)
  | 0, σ => by
    simp only [permDiag, interp_empty, ← detMatNNReal_id]
    apply detMatNNReal_congr
    intro z; exact Subsingleton.elim _ _
  | n + 1, σ => by
    unfold permDiag
    dsimp only
    set k := σ 0
    set τ : Equiv.Perm (Fin (n + 1)) := (moveZeroPerm k).symm * σ
    have h0 : τ 0 = 0 := by
      simp only [τ, Equiv.Perm.mul_apply, k]
      exact (Equiv.symm_apply_eq (moveZeroPerm (σ 0))).mpr (moveZeroPerm_zero (σ 0)).symm
    set σ' : Equiv.Perm (Fin n) := restrictPerm τ h0
    simp only [interp_seq, interp_castDiag, interp_par, interp_wire, interp_permDiag σ',
      interp_moveZeroDiag, ← detMatNNReal_id, detMatNNReal_tensor, detMatNNReal_cast,
      detMatNNReal_mul]
    apply detMatNNReal_congr
    intro z
    funext i
    simp only [Function.comp_apply, permBasis_apply, castBasis_apply, id_eq]
    set j : Fin (n + 1) := (moveZeroPerm k).symm i
    have hσj : σ.symm i = τ.symm j := by
      change σ⁻¹ i = τ⁻¹ j
      simp only [j, τ, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def,
        Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [hσj]
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj
      have hτj : τ.symm j = 0 := by rw [hj0]; exact (Equiv.symm_apply_eq τ).mpr h0.symm
      rw [splitBasis_symm_apply_lt _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
        splitBasis_apply_fst, castBasis_symm_apply, hτj]
      congr 1
    · rw [splitBasis_symm_apply_ge _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
        permBasis_apply, splitBasis_apply_snd, castBasis_symm_apply]
      have hj' : j = (⟨j.val - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
      have hsucc : (⟨j.val - 1, by omega⟩ : Fin n) =
          ⟨((finCongr (by omega : n + 1 = 1 + n)) j).val - 1, by simp; omega⟩ := by
        ext; simp
      rw [← hsucc]
      have hτj := restrictPerm_symm_succ τ h0 ⟨j.val - 1, by omega⟩
      have hτj' : τ.symm j = (σ'.symm ⟨j.val - 1, by omega⟩).succ := by
        conv_lhs => rw [hj']
        exact hτj.symm
      rw [hτj']
      congr 1; ext; simp

/-- Block-swap diagram `swapBlock n m : n + m → m + n`. -/
@[expose] def swapBlock (n m : ℕ) : DecZX (n + m) (m + n) :=
  castDiag rfl (Nat.add_comm n m) (permDiag (swapBlockPerm n m))

theorem swapBlock_eq_permDiag (n m : ℕ) :
    swapBlock n m = castDiag rfl (Nat.add_comm n m) (permDiag (swapBlockPerm n m)) := by rfl

theorem interp_swapBlock (n m : ℕ) :
    (swapBlock n m).interp =
      detMatNNReal (fun z ↦
        (splitBasis m n).symm ((splitBasis n m z).2, (splitBasis n m z).1)) := by
  simp only [swapBlock, interp_castDiag, interp_permDiag, detMatNNReal_cast]
  apply detMatNNReal_congr
  intro z
  funext i
  simp only [Function.comp_apply, castBasis_apply, castBasis_symm_apply, permBasis_apply,
    swapBlockPerm, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumComm_symm,
    finCongr_refl, Equiv.refl_apply]
  have hcc : (finCongr (Nat.add_comm m n)).symm ((finCongr (Nat.add_comm m n)) i) = i :=
    Equiv.symm_apply_apply _ _
  rw [hcc]
  by_cases hi : i.val < m
  · rw [splitBasis_symm_apply_lt _ _ _ hi, splitBasis_apply_snd]
    have heq : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
    conv_lhs => rw [heq]
    rw [finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
      finSumFinEquiv_apply_right]
  · rw [splitBasis_symm_apply_ge _ _ _ (by omega), splitBasis_apply_fst]
    have heq : i = Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [heq]
    rw [finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
      finSumFinEquiv_apply_left]

/-- Permutation placing wires `(n, 2n+1)` together at the end `(2n, 2n+1)` for `capN`/`cupN`. -/
def pairLastPerm (n : ℕ) : Equiv.Perm (Fin ((n + 1) + (n + 1))) :=
  let e1 : Fin ((n + 1) + (n + 1)) ≃ Fin (n + ((1 + n) + 1)) := finCongr (by omega)
  let e2 : Fin (n + ((1 + n) + 1)) ≃ Fin ((n + 1) + (n + 1)) := finCongr (by omega)
  let inner : Equiv.Perm (Fin (1 + n)) := swapBlockPerm 1 n
  let mid' : Equiv.Perm (Fin (n + ((1 + n) + 1))) :=
    sumPerm (1 : Equiv.Perm (Fin n)) (sumPerm inner (1 : Equiv.Perm (Fin 1)))
  e1.trans (mid'.trans e2)

theorem pairLastPerm_apply (n : ℕ) (i : Fin ((n + 1) + (n + 1))) :
    (pairLastPerm n i).val =
      if i.val < n then i.val
      else if i.val = n then n + n
      else if i.val < n + 1 + n then i.val - 1
      else n + n + 1 := by
  simp only [pairLastPerm, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  by_cases h1 : i.val < n
  · have hi : Fin.cast (by omega : (n + 1) + (n + 1) = n + ((1 + n) + 1)) i =
        Fin.castAdd ((1 + n) + 1) ⟨i.val, h1⟩ := Fin.ext (by simp)
    rw [hi, sumPerm_castAdd]
    simp [h1]
  · by_cases h2 : i.val = n
    · have hi : Fin.cast (by omega : (n + 1) + (n + 1) = n + ((1 + n) + 1)) i =
          Fin.natAdd n (Fin.castAdd 1 (Fin.castAdd n (0 : Fin 1))) := Fin.ext (by simp; omega)
      rw [hi, sumPerm_natAdd, sumPerm_castAdd]
      have hsw : swapBlockPerm 1 n (Fin.castAdd n (0 : Fin 1)) =
          Fin.cast (Nat.add_comm n 1) (Fin.natAdd n (0 : Fin 1)) := by
        simp [swapBlockPerm, finSumFinEquiv_symm_apply_castAdd]
      rw [hsw]
      simp [h2]
    · by_cases h3 : i.val < n + 1 + n
      · have hi : Fin.cast (by omega : (n + 1) + (n + 1) = n + ((1 + n) + 1)) i =
            Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 ⟨i.val - (n + 1), by omega⟩)) :=
          Fin.ext (by simp; omega)
        rw [hi, sumPerm_natAdd, sumPerm_castAdd]
        have hsw : swapBlockPerm 1 n (Fin.natAdd 1 ⟨i.val - (n + 1), by omega⟩) =
            Fin.cast (Nat.add_comm n 1) (Fin.castAdd 1 ⟨i.val - (n + 1), by omega⟩) := by
          rw [swapBlockPerm, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
            finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
            finSumFinEquiv_apply_left]
          rfl
        rw [hsw]
        simp [h1, h2, h3]; omega
      · have hi : Fin.cast (by omega : (n + 1) + (n + 1) = n + ((1 + n) + 1)) i =
            Fin.natAdd n (Fin.natAdd (1 + n) (0 : Fin 1)) := Fin.ext (by simp; omega)
        rw [hi, sumPerm_natAdd, sumPerm_natAdd]
        simp [h1, h2, h3]; omega

/-- `n`-qubit Bell state `cupN n : 0 → n + n` with `⟦cupN n⟧ = 2^{-n} ∑_x |x, x⟩`. -/
@[expose] def cupN : (n : ℕ) → DecZX 0 (n + n)
  | 0 => empty
  | n + 1 =>
    seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup))
      (castDiag (by omega : (n + 1) + (n + 1) = (n + n) + 2) rfl
        (permDiag (pairLastPerm n).symm))

/-- `n`-qubit Bell effect `capN n : n + n → 0` with `⟦capN n⟧ = 2^n ∑_x ⟨x, x|`. -/
@[expose] def capN : (n : ℕ) → DecZX (n + n) 0
  | 0 => empty
  | n + 1 =>
    seq (castDiag rfl (by omega : (n + 1) + (n + 1) = (n + n) + 2) (permDiag (pairLastPerm n)))
      (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap))

theorem interp_cupN (n : ℕ) :
    (cupN n).interp =
      ((2 : ℝ≥0) ^ n)⁻¹ • Matrix.of fun (u : QubitBasis (n + n)) (_ : QubitBasis 0) ↦
        if (splitBasis n n u).1 = (splitBasis n n u).2 then 1 else 0 := by
  induction n with
  | zero =>
    ext u z
    have huz : u = z := funext fun i ↦ Fin.elim0 i
    have hsp : (splitBasis 0 0 z).1 = (splitBasis 0 0 z).2 := Subsingleton.elim _ _
    simp [cupN, huz, hsp]
  | succ n ih =>
    simp only [cupN, interp_seq, interp_castDiag, interp_par, interp_cup, interp_permDiag, ih,
      detMatNNReal_cast]
    ext u z
    simp only [Matrix.mul_apply, detMatNNReal_apply, Function.comp_apply, castMat_apply,
      tensorMat_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, cupMatNNReal_apply]
    let e : (n + 1) + (n + 1) = (n + n) + 2 := by omega
    let w0 : QubitBasis ((n + n) + 2) := castBasis e (permBasis (pairLastPerm n) u)
    have huniq : ∀ w : QubitBasis ((n + n) + 2),
        (u = castBasis rfl (permBasis (pairLastPerm n).symm ((castBasis e).symm w))) ↔
          w = w0 := by
      intro w
      constructor
      · intro h
        funext i
        simp only [w0, castBasis_apply, permBasis_apply]
        have hi := congr_fun h ((pairLastPerm n).symm ((finCongr e.symm) i))
        simp only [castBasis_apply, castBasis_symm_apply, permBasis_apply, Equiv.symm_symm,
          finCongr_refl, Equiv.refl_apply, Equiv.apply_symm_apply] at hi
        rw [hi]
        congr 1
      · intro h; subst h
        funext i
        simp only [w0, castBasis_apply, castBasis_symm_apply, permBasis_apply, Equiv.symm_symm,
          finCongr_refl, Equiv.refl_apply]
        have h1 : (finCongr e.symm) ((finCongr e) (pairLastPerm n i)) = pairLastPerm n i :=
          Fin.ext (by simp)
        rw [h1, Equiv.symm_apply_apply]
    have hsum : (∑ w : QubitBasis ((n + n) + 2),
        (if u = castBasis rfl (permBasis (pairLastPerm n).symm ((castBasis e).symm w)) then
            (1 : ℝ≥0) else 0) *
        ((((2 : ℝ≥0) ^ n)⁻¹ *
            if (splitBasis n n (splitBasis (n + n) 2 w).1).1 =
                (splitBasis n n (splitBasis (n + n) 2 w).1).2 then 1 else 0) *
          if (splitBasis (n + n) 2 w).2 0 = (splitBasis (n + n) 2 w).2 1 then (2 : ℝ≥0)⁻¹
          else 0)) =
        (((2 : ℝ≥0) ^ n)⁻¹ *
            if (splitBasis n n (splitBasis (n + n) 2 w0).1).1 =
                (splitBasis n n (splitBasis (n + n) 2 w0).1).2 then 1 else 0) *
          if (splitBasis (n + n) 2 w0).2 0 = (splitBasis (n + n) 2 w0).2 1 then (2 : ℝ≥0)⁻¹
          else 0 := by
      rw [Finset.sum_eq_single w0]
      · simp [(huniq w0).mpr rfl]
      · intro w _ hw
        have hne : u ≠ castBasis rfl (permBasis (pairLastPerm n).symm ((castBasis e).symm w)) :=
          fun h ↦ hw ((huniq w).mp h)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrf : ∀ w : QubitBasis ((n + n) + 2), (castBasis rfl).symm w = w := fun _ ↦ by
      funext i; rw [castBasis_symm_apply]; rfl
    simp only [hrf]
    rw [hsum]
    have hw_eval : ∀ (idx : Fin ((n + 1) + (n + 1))),
        w0 (finCongr e (pairLastPerm n idx)) = u idx := by
      intro idx
      simp only [w0, castBasis_apply, permBasis_apply]
      have h1 : (finCongr e.symm) (finCongr e (pairLastPerm n idx)) = pairLastPerm n idx :=
        Fin.ext (by simp)
      rw [h1, Equiv.symm_apply_apply]
    have hfst : ∀ i : Fin n,
        (splitBasis n n (splitBasis (n + n) 2 w0).1).1 i =
          (splitBasis (n + 1) (n + 1) u).1 (Fin.castAdd 1 i) := by
      intro i
      have hidx : Fin.castAdd 2 (Fin.castAdd n i) =
          finCongr e (pairLastPerm n (Fin.castAdd (n + 1) (Fin.castAdd 1 i))) := by
        ext; simp [pairLastPerm_apply]
      simp only [splitBasis_apply_fst, hidx, hw_eval]
    have hsnd : ∀ i : Fin n,
        (splitBasis n n (splitBasis (n + n) 2 w0).1).2 i =
          (splitBasis (n + 1) (n + 1) u).2 (Fin.castAdd 1 i) := by
      intro i
      have hidx : Fin.castAdd 2 (Fin.natAdd n i) =
          finCongr e (pairLastPerm n (Fin.natAdd (n + 1) (Fin.castAdd 1 i))) := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
          pairLastPerm_apply]
        split_ifs <;> omega
      simp only [splitBasis_apply_fst, splitBasis_apply_snd, hidx, hw_eval]
    have hl0 : (splitBasis (n + n) 2 w0).2 0 =
        (splitBasis (n + 1) (n + 1) u).1 (Fin.natAdd n 0) := by
      have hidx : Fin.natAdd (n + n) (0 : Fin 2) =
          finCongr e (pairLastPerm n (Fin.castAdd (n + 1) (Fin.natAdd n (0 : Fin 1)))) := by
        ext; simp [pairLastPerm_apply]
      simp only [splitBasis_apply_snd, splitBasis_apply_fst, hidx, hw_eval]
    have hl1 : (splitBasis (n + n) 2 w0).2 1 =
        (splitBasis (n + 1) (n + 1) u).2 (Fin.natAdd n 0) := by
      have hidx : Fin.natAdd (n + n) (1 : Fin 2) =
          finCongr e (pairLastPerm n (Fin.natAdd (n + 1) (Fin.natAdd n (0 : Fin 1)))) := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_zero, Fin.val_one,
          pairLastPerm_apply]
        split_ifs <;> omega
      simp only [splitBasis_apply_snd, hidx, hw_eval]
    have hiff : ((splitBasis n n (splitBasis (n + n) 2 w0).1).1 =
          (splitBasis n n (splitBasis (n + n) 2 w0).1).2 ∧
          (splitBasis (n + n) 2 w0).2 0 = (splitBasis (n + n) 2 w0).2 1) ↔
        (splitBasis (n + 1) (n + 1) u).1 = (splitBasis (n + 1) (n + 1) u).2 := by
      constructor
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : i.val < n
        · have heq : i = Fin.castAdd 1 ⟨i.val, hi⟩ := Fin.ext rfl
          rw [heq, ← hfst, ← hsnd, h1]
        · have heq : i = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp; omega)
          rw [heq, ← hl0, ← hl1, h2]
      · intro h
        refine ⟨funext fun i ↦ by rw [hfst, hsnd, h], by rw [hl0, hl1, h]⟩
    have hpow : ((2 : ℝ≥0) ^ (n + 1))⁻¹ = ((2 : ℝ≥0) ^ n)⁻¹ * (2 : ℝ≥0)⁻¹ := by
      rw [pow_succ, mul_inv]
    by_cases h : (splitBasis (n + 1) (n + 1) u).1 = (splitBasis (n + 1) (n + 1) u).2
    · rcases hiff.mpr h with ⟨h1, h2⟩
      simp only [h, h1, h2, ↓reduceIte, mul_one, hpow]
    · have h' : ¬((splitBasis n n (splitBasis (n + n) 2 w0).1).1 =
          (splitBasis n n (splitBasis (n + n) 2 w0).1).2 ∧
          (splitBasis (n + n) 2 w0).2 0 = (splitBasis (n + n) 2 w0).2 1) := fun hx ↦ h (hiff.mp hx)
      by_cases h1 : (splitBasis n n (splitBasis (n + n) 2 w0).1).1 =
          (splitBasis n n (splitBasis (n + n) 2 w0).1).2
      · have h2 : (splitBasis (n + n) 2 w0).2 0 ≠ (splitBasis (n + n) 2 w0).2 1 :=
          fun h2 ↦ h' ⟨h1, h2⟩
        simp only [h, h1, h2, ↓reduceIte, mul_zero]
      · simp only [h, h1, ↓reduceIte, mul_zero, zero_mul]

theorem interp_capN (n : ℕ) :
    (capN n).interp =
      (2 : ℝ≥0) ^ n • Matrix.of fun (_ : QubitBasis 0) (z : QubitBasis (n + n)) ↦
        if (splitBasis n n z).1 = (splitBasis n n z).2 then 1 else 0 := by
  induction n with
  | zero =>
    ext u z
    have hsp : (splitBasis 0 0 z).1 = (splitBasis 0 0 z).2 := Subsingleton.elim _ _
    have huz : u = z := Subsingleton.elim _ _
    simp [capN, hsp, huz]
  | succ n ih =>
    simp only [capN, interp_seq, interp_castDiag, interp_par, interp_cap, interp_permDiag, ih,
      detMatNNReal_cast]
    ext u z
    rw [mul_detMatNNReal]
    simp only [Function.comp_apply, castMat_apply, tensorMat_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, capMatNNReal_apply]
    let e : (n + 1) + (n + 1) = (n + n) + 2 := by omega
    set w0 : QubitBasis ((n + n) + 2) := castBasis e (permBasis (pairLastPerm n) z)
    have hsub : (castBasis e) (permBasis (pairLastPerm n) ((castBasis rfl).symm z)) = w0 := by
      funext i; simp only [w0, castBasis_apply, castBasis_symm_apply, permBasis_apply]; rfl
    have hrf : (castBasis (rfl : (n + n) + 2 = (n + n) + 2)).symm w0 = w0 := by
      funext i; rw [castBasis_symm_apply]; rfl
    rw [hsub, hrf]
    have hw_eval : ∀ (idx : Fin ((n + 1) + (n + 1))),
        w0 (finCongr e (pairLastPerm n idx)) = z idx := by
      intro idx
      simp only [w0, castBasis_apply, permBasis_apply]
      have h1 : (finCongr e.symm) (finCongr e (pairLastPerm n idx)) = pairLastPerm n idx :=
        Fin.ext (by simp)
      rw [h1, Equiv.symm_apply_apply]
    have hfst : ∀ i : Fin n,
        (splitBasis n n (splitBasis (n + n) 2 w0).1).1 i =
          (splitBasis (n + 1) (n + 1) z).1 (Fin.castAdd 1 i) := by
      intro i
      have hidx : Fin.castAdd 2 (Fin.castAdd n i) =
          finCongr e (pairLastPerm n (Fin.castAdd (n + 1) (Fin.castAdd 1 i))) := by
        ext; simp [pairLastPerm_apply]
      simp only [splitBasis_apply_fst, hidx, hw_eval]
    have hsnd : ∀ i : Fin n,
        (splitBasis n n (splitBasis (n + n) 2 w0).1).2 i =
          (splitBasis (n + 1) (n + 1) z).2 (Fin.castAdd 1 i) := by
      intro i
      have hidx : Fin.castAdd 2 (Fin.natAdd n i) =
          finCongr e (pairLastPerm n (Fin.natAdd (n + 1) (Fin.castAdd 1 i))) := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
          pairLastPerm_apply]
        split_ifs <;> omega
      simp only [splitBasis_apply_fst, splitBasis_apply_snd, hidx, hw_eval]
    have hl0 : (splitBasis (n + n) 2 w0).2 0 =
        (splitBasis (n + 1) (n + 1) z).1 (Fin.natAdd n 0) := by
      have hidx : Fin.natAdd (n + n) (0 : Fin 2) =
          finCongr e (pairLastPerm n (Fin.castAdd (n + 1) (Fin.natAdd n (0 : Fin 1)))) := by
        ext; simp [pairLastPerm_apply]
      simp only [splitBasis_apply_snd, splitBasis_apply_fst, hidx, hw_eval]
    have hl1 : (splitBasis (n + n) 2 w0).2 1 =
        (splitBasis (n + 1) (n + 1) z).2 (Fin.natAdd n 0) := by
      have hidx : Fin.natAdd (n + n) (1 : Fin 2) =
          finCongr e (pairLastPerm n (Fin.natAdd (n + 1) (Fin.natAdd n (0 : Fin 1)))) := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_zero, Fin.val_one,
          pairLastPerm_apply]
        split_ifs <;> omega
      simp only [splitBasis_apply_snd, hidx, hw_eval]
    have hiff : ((splitBasis n n (splitBasis (n + n) 2 w0).1).1 =
          (splitBasis n n (splitBasis (n + n) 2 w0).1).2 ∧
          (splitBasis (n + n) 2 w0).2 0 = (splitBasis (n + n) 2 w0).2 1) ↔
        (splitBasis (n + 1) (n + 1) z).1 = (splitBasis (n + 1) (n + 1) z).2 := by
      constructor
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : i.val < n
        · have heq : i = Fin.castAdd 1 ⟨i.val, hi⟩ := Fin.ext rfl
          rw [heq, ← hfst, ← hsnd, h1]
        · have heq : i = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp; omega)
          rw [heq, ← hl0, ← hl1, h2]
      · intro h
        refine ⟨funext fun i ↦ by rw [hfst, hsnd, h], by rw [hl0, hl1, h]⟩
    by_cases h : (splitBasis (n + 1) (n + 1) z).1 = (splitBasis (n + 1) (n + 1) z).2
    · rcases hiff.mpr h with ⟨h1, h2⟩
      simp only [h, h1, h2, ↓reduceIte, mul_one, pow_succ]
    · have h' : ¬((splitBasis n n (splitBasis (n + n) 2 w0).1).1 =
          (splitBasis n n (splitBasis (n + n) 2 w0).1).2 ∧
          (splitBasis (n + n) 2 w0).2 0 = (splitBasis (n + n) 2 w0).2 1) := fun hx ↦ h (hiff.mp hx)
      by_cases h1 : (splitBasis n n (splitBasis (n + n) 2 w0).1).1 =
          (splitBasis n n (splitBasis (n + n) 2 w0).1).2
      · have h2 : (splitBasis (n + n) 2 w0).2 0 ≠ (splitBasis (n + n) 2 w0).2 1 :=
          fun h2 ↦ h' ⟨h1, h2⟩
        simp only [h, h1, h2, ↓reduceIte, mul_zero]
      · simp only [h, h1, ↓reduceIte, mul_zero, zero_mul]

end DecZX
end Papers.arxiv_2508_04296
