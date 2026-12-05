module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.CoherentNoiseTwirling
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import PaperLib.LinearAlgebra.QuantumInformation.QAOA

/-!
# Coherent Error Propagation and Constant-Excitation Invariance

Formalization of coherent $Z$-rotation propagation rules through Pauli-$X$ operators and
controlled Clifford gates ($CX$, $C_0X$, $CZ$, $C_0Z$), collective coherent error conjugation by
Pauli-$X$, and transversal diagonal $Z$-rotation invariance of $w$-constant-excitation ($w$-CE)
stabilizer codes.

## Main declarations

- `singleMask`, `pairMask`: single-qubit and two-qubit Boolean support masks for `multiZRot`.
- `pauliX_comp_multiZRot`, `cnotOp_comp_multiZRot`, `c0notOp_comp_multiZRot`,
  `czOp_comp_multiZRot`, `c0zOp_comp_multiZRot`: general multi-qubit $Z^{\mathbf{c}}$-rotation
  conjugation laws across $X$, $CX$, $C_0X$, $CZ$, and $C_0Z$.
- `pauliZRot_comp_pauliX`, `pauliZRot_comp_pauliX_left`, `pauliZRot_comp_pauliX_trig`,
  `pauliZRot_comp_pauliX_of_ne`: single-qubit coherent error propagation through $X$.
- `cnotOp_comp_pauliZRot_tgt`, `c0notOp_comp_pauliZRot_tgt`: target $Z$-rotation propagation
  past $CX$ and $C_0X$ (Lemma `\label{lemma:CE_identity}`, Eqs. `\label{eq:CE2}`).
- `cnotOp_comp_pauliZRot_ctrl`, `cnotOp_comp_pauliZRot_of_ne_tgt`,
  `c0notOp_comp_pauliZRot_ctrl`, `c0notOp_comp_pauliZRot_of_ne_tgt`,
  `czOp_comp_pauliZRot_ctrl`, `czOp_comp_pauliZRot`, `c0zOp_comp_pauliZRot`: commutation of
  controlled gates with non-target and diagonal $Z$-rotations.
- `ccErrorOp_eq_foldr_pauliZRot`, `ccErrorOp_comp_pauliX`, `ccErrorOp_comp_pauliX_left`:
  transversal product form of `ccErrorOp` and propagation of $X_j$ through collective coherent
  noise.
- `ccErrorOp_neg_eq_smul_of_isCECode`, `ccErrorOp_neg_mem_codespace_of_isCECode`,
  `ccErrorOp_neg_map_codespace_eq_of_isCECode`,
  `ccErrorOp_neg_pi_div_two_pow_eq_smul_of_isCECode`,
  `ccErrorOp_neg_pi_div_two_pow_mem_codespace_of_isCECode`: invariance of $w$-CE codespaces under
  transversal diagonal $Z$-rotations, including $\exp(i(\pi / 2^k) \sum_j Z_j)$.

## Source correspondence

- `arXiv:2507.10395v2`, Section V (`\label{lemma:CE_identity}`, Eqs. `\label{eq:CE1}`).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

section ZRotationMasksAndParity

/-- Boolean support mask selecting the single qubit coordinate `j`. -/
def singleMask {n : ℕ} (j : Fin n) : Fin n → Bool :=
  fun i ↦ decide (i = j)

lemma singleMask_def {n : ℕ} (j : Fin n) : singleMask j = fun i ↦ decide (i = j) := by rfl

@[simp, grind =] lemma singleMask_apply {n : ℕ} (j i : Fin n) :
    singleMask j i = decide (i = j) := by rfl

lemma singleMask_self {n : ℕ} (j : Fin n) : singleMask j j = true := by simp

lemma singleMask_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) : singleMask j i = false := by simp [h]

lemma pauliZRot_eq_multiZRot {n : ℕ} (j : Fin n) (θ : ℝ) :
    pauliZRot j θ = multiZRot (singleMask j) (-θ) := by
  rw [pauliZRot_def, singleMask_def]

lemma pauliZRot_add {n : ℕ} (j : Fin n) (θ₁ θ₂ : ℝ) :
    pauliZRot j (θ₁ + θ₂) = pauliZRot j θ₁ ∘ₗ pauliZRot j θ₂ := by
  rw [pauliZRot_def, pauliZRot_def, pauliZRot_def, neg_add, multiZRot_add]

/-- Boolean support mask taking the coordinatewise XOR of indicators at `i` and `j`. -/
def pairMask {n : ℕ} (i j : Fin n) : Fin n → Bool :=
  fun k ↦ xor (decide (k = i)) (decide (k = j))

lemma pairMask_def {n : ℕ} (i j : Fin n) :
    pairMask i j = fun k ↦ xor (decide (k = i)) (decide (k = j)) := by rfl

@[simp, grind =] lemma pairMask_apply {n : ℕ} (i j k : Fin n) :
    pairMask i j k = xor (decide (k = i)) (decide (k = j)) := by rfl

lemma pairMask_eq_or_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    pairMask i j k = (decide (k = i) || decide (k = j)) := by
  by_cases hki : k = i <;> simp [hki, h]

lemma pairMask_eq_update_singleMask {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt) :
    pairMask ctrl tgt = Function.update (singleMask tgt) ctrl (!(singleMask tgt ctrl)) := by
  ext k; by_cases hkc : k = ctrl <;> simp [hkc, h]

private lemma zParitySign_eq_prod {n : ℕ} (c y : Fin n → Bool) :
    zParitySign c y = ∏ k : Fin n, if c k then QuantumInformation.bitSpin (y k) else 1 := by
  rw [zParitySign_def]
  let s := Finset.univ.filter fun j : Fin n ↦ c j && y j
  have hpow : (if Even s.card then (1 : ℝ) else -1) = (-1 : ℝ) ^ s.card := by
    rcases Nat.even_or_odd s.card with he | ho
    · rw [ite_eq_left he, he.neg_one_pow]
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]
  change (if Even s.card then (1 : ℝ) else -1) = _
  rw [hpow, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum Finset.univ]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  cases c k <;> cases y k <;> simp

private lemma zParitySign_bitFlip {n : ℕ} (c : Fin n → Bool) (j : Fin n) (y : Fin n → Bool) :
    zParitySign c (QuantumInformation.bitFlip j y) =
      (if c j then (-1 : ℝ) else 1) * zParitySign c y := by
  rw [zParitySign_eq_prod, zParitySign_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun k : Fin n ↦ if c k then QuantumInformation.bitSpin (y k) else 1)
      (Finset.mem_univ j)]
  have hrest :
      (∏ k ∈ Finset.univ.erase j,
        if c k then QuantumInformation.bitSpin (QuantumInformation.bitFlip j y k) else 1) =
      ∏ k ∈ Finset.univ.erase j, if c k then QuantumInformation.bitSpin (y k) else 1 :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [QuantumInformation.bitFlip_ne y (Finset.ne_of_mem_erase hk)]
  rw [hrest, QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not]
  cases c j <;> simp

private lemma prod_split_two {n : ℕ} {a b : Fin n} (hab : a ≠ b) (f : Fin n → ℝ) :
    (∏ k : Fin n, f k) = f a * f b * ∏ k ∈ (Finset.univ.erase a).erase b, f k := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), mul_assoc]

private lemma zParitySign_cnotPerm {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt)
    (c y : Fin n → Bool) :
    zParitySign c (cnotPerm ctrl tgt y) =
      zParitySign (if c tgt then Function.update c ctrl (!c ctrl) else c) y := by
  rw [zParitySign_eq_prod, zParitySign_eq_prod]
  by_cases hct : c tgt
  · simp only [hct, ↓reduceIte]
    let c' := Function.update c ctrl (!c ctrl)
    rw [prod_split_two h, prod_split_two h]
    have hrest :
        (∏ k ∈ (Finset.univ.erase ctrl).erase tgt,
          if c k then QuantumInformation.bitSpin (cnotPerm ctrl tgt y k) else 1) =
        ∏ k ∈ (Finset.univ.erase ctrl).erase tgt,
          if c' k then QuantumInformation.bitSpin (y k) else 1 := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkt : k ≠ tgt := Finset.ne_of_mem_erase hk
      have hkc : k ≠ ctrl := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [c', Function.update_of_ne hkc, cnotPerm_apply, h, QuantumInformation.bitFlip_ne y hkt]
    have hhead :
        (if c ctrl then QuantumInformation.bitSpin (cnotPerm ctrl tgt y ctrl) else 1) *
          (if c tgt then QuantumInformation.bitSpin (cnotPerm ctrl tgt y tgt) else 1) =
        (if c' ctrl then QuantumInformation.bitSpin (y ctrl) else 1) *
          (if c' tgt then QuantumInformation.bitSpin (y tgt) else 1) := by
      simp only [c', Function.update_self, Function.update_of_ne h.symm, hct, ↓reduceIte,
        cnotPerm_apply, h, QuantumInformation.bitFlip_ne y h, QuantumInformation.bitFlip_same]
      cases c ctrl <;> cases y ctrl <;> cases y tgt <;> simp
    rw [hrest, hhead]
  · simp only [hct, Bool.false_eq_true, ↓reduceIte]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hkt : k = tgt
    · subst hkt; simp [hct]
    · simp [cnotPerm_apply, h, QuantumInformation.bitFlip_ne y hkt]

end ZRotationMasksAndParity

section MultiZRotConjugation

/-- Conjugating a multi-qubit $Z^{\mathbf{c}}$-rotation $\exp(i\phi Z^{\mathbf{c}})$ by $X_j$
negates the angle $\phi$ when $c_j = \mathrm{true}$ and leaves it unchanged otherwise. -/
theorem pauliX_comp_multiZRot {n : ℕ} (j : Fin n) (c : Fin n → Bool) (φ : ℝ) :
    (pauliX j).toLinearMap ∘ₗ multiZRot c φ =
      multiZRot c (if c j then -φ else φ) ∘ₗ (pauliX j).toLinearMap := by
  ext ψ y
  simp only [LinearMap.comp_apply, pauliX_toLinearMap, QuantumInformation.pauliXOp_apply,
    multiZRot_apply, zParitySign_bitFlip]
  cases c j <;> simp

/-- Conjugating a multi-qubit $Z^{\mathbf{c}}$-rotation $\exp(i\phi Z^{\mathbf{c}})$ by
$CX_{\mathrm{ctrl},\mathrm{tgt}}$ ($\mathrm{ctrl} \ne \mathrm{tgt}$) toggles the control bit
of $\mathbf{c}$ when $c_{\mathrm{tgt}} = \mathrm{true}$. -/
theorem cnotOp_comp_multiZRot {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt)
    (c : Fin n → Bool) (φ : ℝ) :
    cnotOp ctrl tgt ∘ₗ multiZRot c φ =
      multiZRot (if c tgt then Function.update c ctrl (!c ctrl) else c) φ ∘ₗ
        cnotOp ctrl tgt := by
  ext ψ y
  simp only [LinearMap.comp_apply, cnotOp_apply, multiZRot_apply, zParitySign_cnotPerm h]

/-- Conjugating a multi-qubit $Z^{\mathbf{c}}$-rotation $\exp(i\phi Z^{\mathbf{c}})$ by
$C_0X_{\mathrm{ctrl},\mathrm{tgt}}$ ($\mathrm{ctrl} \ne \mathrm{tgt}$) toggles the control bit
of $\mathbf{c}$ and negates $\phi$ when $c_{\mathrm{tgt}} = \mathrm{true}$. -/
theorem c0notOp_comp_multiZRot {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt)
    (c : Fin n → Bool) (φ : ℝ) :
    c0notOp ctrl tgt ∘ₗ multiZRot c φ =
      multiZRot (if c tgt then Function.update c ctrl (!c ctrl) else c)
        (if c tgt then -φ else φ) ∘ₗ c0notOp ctrl tgt := by
  rw [c0notOp_eq_pauliX_comp_cnotOp h, LinearMap.comp_assoc, cnotOp_comp_multiZRot h,
    ← LinearMap.comp_assoc, pauliX_comp_multiZRot, LinearMap.comp_assoc]
  cases hct : c tgt <;> simp [hct, h.symm]

/-- Controlled-$Z$ commutes with every multi-qubit $Z^{\mathbf{c}}$-rotation. -/
theorem czOp_comp_multiZRot {n : ℕ} (ctrl tgt : Fin n) (c : Fin n → Bool) (φ : ℝ) :
    czOp ctrl tgt ∘ₗ multiZRot c φ = multiZRot c φ ∘ₗ czOp ctrl tgt := by
  ext ψ y; simp only [LinearMap.comp_apply, czOp_apply, multiZRot_apply]; ring

/-- Zero-controlled-$Z$ commutes with every multi-qubit $Z^{\mathbf{c}}$-rotation. -/
theorem c0zOp_comp_multiZRot {n : ℕ} (ctrl tgt : Fin n) (c : Fin n → Bool) (φ : ℝ) :
    c0zOp ctrl tgt ∘ₗ multiZRot c φ = multiZRot c φ ∘ₗ c0zOp ctrl tgt := by
  ext ψ y; simp only [LinearMap.comp_apply, c0zOp_apply, multiZRot_apply]; ring

end MultiZRotConjugation

section CoherentPropagationIdentities

/-- Conjugating a single-qubit $Z$-rotation $\exp(-i\theta Z_j)$ by $X_j$ on the right moves $X_j$
to the left and yields $\exp(+i 2\theta Z_j) \exp(-i\theta Z_j)$. -/
theorem pauliZRot_comp_pauliX {n : ℕ} (j : Fin n) (θ : ℝ) :
    pauliZRot j θ ∘ₗ (pauliX j).toLinearMap =
      (pauliX j).toLinearMap ∘ₗ pauliZRot j (-2 * θ) ∘ₗ pauliZRot j θ := by
  have hflip : (pauliX j).toLinearMap ∘ₗ pauliZRot j (-θ) =
      pauliZRot j θ ∘ₗ (pauliX j).toLinearMap := by
    rw [pauliZRot_eq_multiZRot j (-θ), neg_neg, pauliX_comp_multiZRot]
    simp [pauliZRot_eq_multiZRot]
  rw [← hflip, ← pauliZRot_add]; congr 2; ring

/-- Left-commuted form of single-qubit coherent propagation through $X_j$:
$\exp(-i\theta Z_j) X_j = \exp(-i 2\theta Z_j) X_j \exp(-i\theta Z_j)$. -/
theorem pauliZRot_comp_pauliX_left {n : ℕ} (j : Fin n) (θ : ℝ) :
    pauliZRot j θ ∘ₗ (pauliX j).toLinearMap =
      multiZRot (singleMask j) (-2 * θ) ∘ₗ (pauliX j).toLinearMap ∘ₗ pauliZRot j θ := by
  rw [pauliZRot_comp_pauliX, ← LinearMap.comp_assoc, pauliZRot_eq_multiZRot j (-2 * θ),
    show -(-2 * θ) = 2 * θ by ring, pauliX_comp_multiZRot]
  simp [LinearMap.comp_assoc]

/-- Trigonometric form of single-qubit coherent propagation through $X_j$:
$\exp(-i\theta Z_j) X_j = (\cos(2\theta) X_j + \sin(2\theta) Y_j) \exp(-i\theta Z_j)$. -/
theorem pauliZRot_comp_pauliX_trig {n : ℕ} (j : Fin n) (θ : ℝ) :
    pauliZRot j θ ∘ₗ (pauliX j).toLinearMap =
      ((Real.cos (2 * θ) : ℂ) • (pauliX j).toLinearMap +
        (Real.sin (2 * θ) : ℂ) • (pauliY j).toLinearMap) ∘ₗ pauliZRot j θ := by
  rw [pauliZRot_comp_pauliX_left, ← LinearMap.comp_assoc]
  congr 1
  have hpz : pauliZBool (singleMask j) = pauliZ j := by
    ext <;> simp [pauliZBool_def, singleMask_apply]
  have hzx : (pauliZ j).toLinearMap ∘ₗ (pauliX j).toLinearMap =
      Complex.I • (pauliY j).toLinearMap := by
    rw [pauliZ_toLinearMap, pauliX_toLinearMap, pauliY_toLinearMap,
      QuantumInformation.pauliZOp_comp_pauliXOp_same]
  rw [multiZRot_def, hpz, show (-2 * θ : ℝ) = -(2 * θ) by ring, Real.cos_neg, Real.sin_neg,
    LinearMap.add_comp, LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.id_comp, hzx,
    smul_smul]
  have hcoeff : Complex.I * (-Real.sin (2 * θ) : ℂ) * Complex.I = (Real.sin (2 * θ) : ℂ) := by
    calc Complex.I * (-Real.sin (2 * θ) : ℂ) * Complex.I
        = -(Complex.I * Complex.I) * (Real.sin (2 * θ) : ℂ) := by ring
      _ = (Real.sin (2 * θ) : ℂ) := by rw [Complex.I_mul_I]; ring
  push_cast at hcoeff ⊢
  rw [hcoeff]

/-- Single-qubit $Z$-rotations and $X$ operators on distinct sites commute. -/
theorem pauliZRot_comp_pauliX_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) (θ : ℝ) :
    pauliZRot i θ ∘ₗ (pauliX j).toLinearMap = (pauliX j).toLinearMap ∘ₗ pauliZRot i θ := by
  rw [pauliZRot_eq_multiZRot, pauliX_comp_multiZRot, singleMask_ne h.symm]; simp

/-- Propagating a target $Z$-rotation $\exp(-i\theta Z_{\mathrm{tgt}})$ past
$CX_{\mathrm{ctrl},\mathrm{tgt}}$ ($\mathrm{ctrl} \ne \mathrm{tgt}$) produces the two-qubit
rotation $\exp(-i\theta Z_{\mathrm{ctrl}} Z_{\mathrm{tgt}})$. -/
theorem cnotOp_comp_pauliZRot_tgt {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt) (θ : ℝ) :
    cnotOp ctrl tgt ∘ₗ pauliZRot tgt θ =
      multiZRot (pairMask ctrl tgt) (-θ) ∘ₗ cnotOp ctrl tgt := by
  rw [pauliZRot_eq_multiZRot, cnotOp_comp_multiZRot h, singleMask_self]
  simp only [↓reduceIte, ← pairMask_eq_update_singleMask h]

/-- Propagating a target $Z$-rotation $\exp(-i\theta Z_{\mathrm{tgt}})$ past
$C_0X_{\mathrm{ctrl},\mathrm{tgt}}$ ($\mathrm{ctrl} \ne \mathrm{tgt}$) produces the two-qubit
rotation $\exp(+i\theta Z_{\mathrm{ctrl}} Z_{\mathrm{tgt}})$. -/
theorem c0notOp_comp_pauliZRot_tgt {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt) (θ : ℝ) :
    c0notOp ctrl tgt ∘ₗ pauliZRot tgt θ =
      multiZRot (pairMask ctrl tgt) θ ∘ₗ c0notOp ctrl tgt := by
  rw [pauliZRot_eq_multiZRot, c0notOp_comp_multiZRot h, singleMask_self]
  simp only [↓reduceIte, neg_neg, ← pairMask_eq_update_singleMask h]

/-- Controlled-NOT commutes with any single-qubit $Z$-rotation outside its target qubit. -/
theorem cnotOp_comp_pauliZRot_of_ne_tgt {n : ℕ} {ctrl tgt j : Fin n} (h : j ≠ tgt) (θ : ℝ) :
    cnotOp ctrl tgt ∘ₗ pauliZRot j θ = pauliZRot j θ ∘ₗ cnotOp ctrl tgt := by
  ext ψ y
  have hj : cnotPerm ctrl tgt y j = y j := by
    rw [cnotPerm_apply]; split_ifs <;> simp [QuantumInformation.bitFlip_ne y h]
  simp only [LinearMap.comp_apply, cnotOp_apply, pauliZRot_apply, hj]

/-- Controlled-NOT commutes with a single-qubit $Z$-rotation on its control qubit. -/
theorem cnotOp_comp_pauliZRot_ctrl {n : ℕ} (ctrl tgt : Fin n) (θ : ℝ) :
    cnotOp ctrl tgt ∘ₗ pauliZRot ctrl θ = pauliZRot ctrl θ ∘ₗ cnotOp ctrl tgt := by
  by_cases hct : ctrl = tgt
  · subst hct; ext ψ y; simp [cnotPerm_apply]
  · exact cnotOp_comp_pauliZRot_of_ne_tgt hct θ

/-- Zero-controlled NOT commutes with any single-qubit $Z$-rotation not on its target. -/
theorem c0notOp_comp_pauliZRot_of_ne_tgt {n : ℕ} {ctrl tgt j : Fin n} (h : j ≠ tgt) (θ : ℝ) :
    c0notOp ctrl tgt ∘ₗ pauliZRot j θ = pauliZRot j θ ∘ₗ c0notOp ctrl tgt := by
  ext ψ y
  have hj : c0notPerm ctrl tgt y j = y j := by
    rw [c0notPerm_apply]; split_ifs <;> simp [QuantumInformation.bitFlip_ne y h]
  simp only [LinearMap.comp_apply, c0notOp_apply, pauliZRot_apply, hj]

/-- Zero-controlled NOT commutes with a single-qubit $Z$-rotation on its control qubit. -/
theorem c0notOp_comp_pauliZRot_ctrl {n : ℕ} (ctrl tgt : Fin n) (θ : ℝ) :
    c0notOp ctrl tgt ∘ₗ pauliZRot ctrl θ = pauliZRot ctrl θ ∘ₗ c0notOp ctrl tgt := by
  by_cases hct : ctrl = tgt
  · subst hct; ext ψ y; simp [c0notPerm_apply]
  · exact c0notOp_comp_pauliZRot_of_ne_tgt hct θ

/-- Controlled-$Z$ commutes with a single-qubit $Z$-rotation on its control qubit. -/
theorem czOp_comp_pauliZRot_ctrl {n : ℕ} (ctrl tgt : Fin n) (θ : ℝ) :
    czOp ctrl tgt ∘ₗ pauliZRot ctrl θ = pauliZRot ctrl θ ∘ₗ czOp ctrl tgt := by
  rw [pauliZRot_def, czOp_comp_multiZRot]

/-- Controlled-$Z$ commutes with every single-qubit $Z$-rotation. -/
theorem czOp_comp_pauliZRot {n : ℕ} (ctrl tgt j : Fin n) (θ : ℝ) :
    czOp ctrl tgt ∘ₗ pauliZRot j θ = pauliZRot j θ ∘ₗ czOp ctrl tgt := by
  rw [pauliZRot_def, czOp_comp_multiZRot]

/-- Zero-controlled-$Z$ commutes with every single-qubit $Z$-rotation. -/
theorem c0zOp_comp_pauliZRot {n : ℕ} (ctrl tgt j : Fin n) (θ : ℝ) :
    c0zOp ctrl tgt ∘ₗ pauliZRot j θ = pauliZRot j θ ∘ₗ c0zOp ctrl tgt := by
  rw [pauliZRot_def, c0zOp_comp_multiZRot]

end CoherentPropagationIdentities

section CollectiveCoherentAndCEInvariance

private lemma foldr_pauliZRot_apply {n : ℕ} (θ : ℝ) (l : List (Fin n))
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (l.foldr (fun j acc ↦ pauliZRot j θ ∘ₗ acc) LinearMap.id ψ).ofLp y =
      Complex.exp (-Complex.I * (θ : ℂ) *
        (l.map fun j ↦ (QuantumInformation.bitSpin (y j) : ℂ)).sum) * ψ.ofLp y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, pauliZRot_apply, ih, List.map_cons,
      List.sum_cons, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring

/-- The collective coherent error unitary `ccErrorOp n θ` factors as the transversal product of
single-qubit $Z$-rotations `pauliZRot j θ` over all qubits `j : Fin n`. -/
theorem ccErrorOp_eq_foldr_pauliZRot (n : ℕ) (θ : ℝ) :
    ccErrorOp n θ =
      (List.finRange n).foldr (fun j acc ↦ pauliZRot j θ ∘ₗ acc) LinearMap.id := by
  ext ψ y
  rw [ccErrorOp_def, QuantumInformation.diagPhaseUnitary_apply, foldr_pauliZRot_apply]
  have hsum : ((∑ j : Fin n, QuantumInformation.bitSpin (y j) : ℝ) : ℂ) =
      ((List.finRange n).map fun j ↦ (QuantumInformation.bitSpin (y j) : ℂ)).sum := by
    push_cast; rw [Fin.sum_univ_def]
  rw [hsum]

/-- The collective coherent error operator commutes with every $Z^{\mathbf{c}}$-rotation. -/
theorem ccErrorOp_comp_multiZRot {n : ℕ} (c : Fin n → Bool) (θ φ : ℝ) :
    ccErrorOp n θ ∘ₗ multiZRot c φ = multiZRot c φ ∘ₗ ccErrorOp n θ := by
  ext ψ y; simp only [LinearMap.comp_apply, ccErrorOp_def,
    QuantumInformation.diagPhaseUnitary_apply, multiZRot_apply]; ring

private lemma sum_bitSpin_bitFlip {n : ℕ} (j : Fin n) (y : Fin n → Bool) :
    (∑ k : Fin n, QuantumInformation.bitSpin (QuantumInformation.bitFlip j y k)) =
      (∑ k : Fin n, QuantumInformation.bitSpin (y k)) - 2 * QuantumInformation.bitSpin (y j) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ QuantumInformation.bitSpin (y k))
      (Finset.mem_univ j)]
  have hrest :
      (∑ k ∈ Finset.univ.erase j,
        QuantumInformation.bitSpin (QuantumInformation.bitFlip j y k)) =
      ∑ k ∈ Finset.univ.erase j, QuantumInformation.bitSpin (y k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [QuantumInformation.bitFlip_ne y (Finset.ne_of_mem_erase hk)]
  rw [hrest, QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not]; ring

/-- Conjugating a collective coherent error layer by a single-qubit $X_j$ error produces an
additional single-qubit $Z$-rotation on site $j$:
$\exp(-i\theta \sum_\ell Z_\ell) X_j =
X_j \exp(+i 2\theta Z_j) \exp(-i\theta \sum_\ell Z_\ell)$. -/
theorem ccErrorOp_comp_pauliX {n : ℕ} (j : Fin n) (θ : ℝ) :
    ccErrorOp n θ ∘ₗ (pauliX j).toLinearMap =
      (pauliX j).toLinearMap ∘ₗ pauliZRot j (-2 * θ) ∘ₗ ccErrorOp n θ := by
  ext ψ y
  simp only [LinearMap.comp_apply, ccErrorOp_def, QuantumInformation.diagPhaseUnitary_apply,
    pauliX_toLinearMap, QuantumInformation.pauliXOp_apply, pauliZRot_apply,
    QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not, sum_bitSpin_bitFlip,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Left-commuted form of collective coherent error propagation past a single-qubit $X_j$ error:
$\exp(-i\theta \sum_\ell Z_\ell) X_j =
\exp(-i 2\theta Z_j) X_j \exp(-i\theta \sum_\ell Z_\ell)$. -/
theorem ccErrorOp_comp_pauliX_left {n : ℕ} (j : Fin n) (θ : ℝ) :
    ccErrorOp n θ ∘ₗ (pauliX j).toLinearMap =
      multiZRot (singleMask j) (-2 * θ) ∘ₗ (pauliX j).toLinearMap ∘ₗ ccErrorOp n θ := by
  rw [ccErrorOp_comp_pauliX, ← LinearMap.comp_assoc, pauliZRot_eq_multiZRot j (-2 * θ),
    show -(-2 * θ) = 2 * θ by ring, pauliX_comp_multiZRot]
  simp [LinearMap.comp_assoc]

/-- On any $w$-CE stabilizer code, the transversal diagonal gate $\exp(i\phi \sum_j Z_j)$ acts on
every codeword as scalar multiplication by $\exp(i\phi(n - 2w))$. -/
theorem ccErrorOp_neg_eq_smul_of_isCECode {n w : ℕ} {S : StabilizerCode n}
    (hS : IsCECode w S) (φ : ℝ) {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ S.codespace) :
    ccErrorOp n (-φ) ψ =
      Complex.exp (Complex.I * φ * ((n : ℤ) - 2 * (w : ℤ))) • ψ := by
  rw [ccErrorOp_eq_smul_of_mem_fixedWeightSubspace (-φ) (hS hψ)]; congr 2; push_cast; ring

/-- Every $w$-CE stabilizer codespace is invariant under arbitrary transversal diagonal
$Z$-rotations $\exp(i\phi \sum_j Z_j)$. -/
theorem ccErrorOp_neg_mem_codespace_of_isCECode {n w : ℕ} {S : StabilizerCode n}
    (hS : IsCECode w S) (φ : ℝ) {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ S.codespace) :
    ccErrorOp n (-φ) ψ ∈ S.codespace := by
  rw [ccErrorOp_neg_eq_smul_of_isCECode hS φ hψ]; exact S.codespace.smul_mem _ hψ

/-- The codespace of any $w$-CE stabilizer code is mapped onto itself by the transversal diagonal
$Z$-rotation $\exp(i\phi \sum_j Z_j)$. -/
theorem ccErrorOp_neg_map_codespace_eq_of_isCECode {n w : ℕ} {S : StabilizerCode n}
    (hS : IsCECode w S) (φ : ℝ) :
    Submodule.map (ccErrorOp n (-φ)) S.codespace = S.codespace := by
  apply le_antisymm
  · rintro _ ⟨ψ, hψ, rfl⟩; exact ccErrorOp_neg_mem_codespace_of_isCECode hS φ hψ
  · intro ψ hψ
    let c : ℂ := Complex.exp (Complex.I * φ * ((n : ℤ) - 2 * (w : ℤ)))
    refine ⟨c⁻¹ • ψ, S.codespace.smul_mem c⁻¹ hψ, ?_⟩
    rw [map_smul, ccErrorOp_neg_eq_smul_of_isCECode hS φ hψ, smul_smul,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]

/-- Specialization of transversal diagonal $Z$-rotation action on a $w$-CE stabilizer code to the
Clifford-hierarchy angle $\phi = \pi / 2^k$. -/
theorem ccErrorOp_neg_pi_div_two_pow_eq_smul_of_isCECode {n w : ℕ} {S : StabilizerCode n}
    (hS : IsCECode w S) (k : ℕ) {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ S.codespace) :
    ccErrorOp n (-(Real.pi / 2 ^ k)) ψ =
      Complex.exp (Complex.I * (Real.pi / 2 ^ k) * ((n : ℤ) - 2 * (w : ℤ))) • ψ := by
  rw [ccErrorOp_neg_eq_smul_of_isCECode hS (Real.pi / 2 ^ k) hψ]; push_cast; rfl

/-- Every $w$-CE stabilizer codespace is invariant under transversal $e^{i(\pi / 2^k) Z}$
gates for every $k \in \mathbb{N}$. -/
theorem ccErrorOp_neg_pi_div_two_pow_mem_codespace_of_isCECode {n w : ℕ} {S : StabilizerCode n}
    (hS : IsCECode w S) (k : ℕ) {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ S.codespace) :
    ccErrorOp n (-(Real.pi / 2 ^ k)) ψ ∈ S.codespace := by
  exact ccErrorOp_neg_mem_codespace_of_isCECode hS (Real.pi / 2 ^ k) hψ

end CollectiveCoherentAndCEInvariance

end Papers.arxiv_2507_10395
