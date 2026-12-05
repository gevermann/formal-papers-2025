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

public import Papers.arxiv_2508_04296.DecoheredMaps
import Papers.arxiv_2508_04296.WalshFourier

/-!
# Discard ZX-Calculus and Decohered Generators

This module formalizes Section 3 and Section 4.1 of Carette, Cojocaru, and Vilmart,
*The decohered ZX-calculus* (`arXiv:2508.04296`, `main.tex:168-312`).

## Main definitions

- `DiscardZX n m` (`main.tex:174-191`): Inductive syntax of discard ZX-diagrams with `n` inputs and
  `m` outputs.
- `DiscardZX.interp` (`main.tex:227-241`): Inductive interpretation of a discard ZX-diagram as a
  completely positive map `CPMap n m`.
- `DiscardZX.DiagramEq` (`main.tex:193-223`): Compact closed prop and core discard ZX rules.
- `DiscardZX.decWire`, `DiscardZX.decWireN`, `DiscardZX.decDiag` (`main.tex:255-257`): Picturing
  decoherence inside the discard ZX-calculus.

## Main results

- `DiscardZX.DiagramEq.sound` (`main.tex:243`): Soundness of the discard ZX equational rules.
- `DiscardZX.interp_decWire` and `DiscardZX.interp_decDiag` (`main.tex:257`): Exact picturing of
  the decoherence map `δ_n` and decohered maps `f°`.
- `decohere_interp_gSpider`, `decohere_interp_had`, `decohere_interp_disc`, and
  `decohere_interp_rSpider` (`main.tex:265-296`): Computation of the decohered maps associated
  with the discard ZX generators.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix ComplexOrder NNReal

/-! ### `CPMap` scalar and cast helpers -/

/-- Transport a CP map along equalities of qubit counts. -/
def CPMap.cast {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (f : CPMap n₁ m₁) :
    CPMap n₂ m₂ :=
  hn ▸ hm ▸ f

@[simp]
theorem CPMap.cast_rfl {n m : ℕ} (f : CPMap n m) : CPMap.cast rfl rfl f = f := by rfl

theorem CPMap.cast_apply {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (f : CPMap n₁ m₁) (ρ : Matrix (QubitBasis n₂) (QubitBasis n₂) ℂ)
    (x y : QubitBasis m₂) :
    CPMap.cast hn hm f ρ x y =
      f (Matrix.reindex (castBasis hn).symm (castBasis hn).symm ρ)
        ((castBasis hm).symm x) ((castBasis hm).symm y) := by
  subst hn; subst hm; simp

theorem CPMap.cast_pureMap {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (A : Matrix (QubitBasis m₁) (QubitBasis n₁) ℂ) :
    CPMap.cast hn hm (pureMap A) = pureMap (castMat hm hn A) := by
  subst hn; subst hm; simp

theorem CPMap.cast_smulNNReal {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : ℝ≥0) (f : CPMap n₁ m₁) :
    CPMap.cast hn hm (CPMap.smulNNReal c f) = CPMap.smulNNReal c (CPMap.cast hn hm f) := by
  subst hn; subst hm; rfl

theorem CPMap.smulNNReal_one {n m : ℕ} (f : CPMap n m) : CPMap.smulNNReal 1 f = f := by
  ext ρ i j
  simp [CPMap.smulNNReal_apply]

theorem CPMap.smulNNReal_smulNNReal {n m : ℕ} (a b : ℝ≥0) (f : CPMap n m) :
    CPMap.smulNNReal a (CPMap.smulNNReal b f) = CPMap.smulNNReal (a * b) f := by
  ext ρ i j
  simp [CPMap.smulNNReal_apply, mul_assoc]

theorem CPMap.smulNNReal_comp {n k m : ℕ} (c : ℝ≥0) (f : CPMap k m) (g : CPMap n k) :
    (CPMap.smulNNReal c f).comp g = CPMap.smulNNReal c (f.comp g) := by
  ext ρ i j
  simp [CPMap.smulNNReal_apply, CPMap.comp_apply]

theorem CPMap.comp_smulNNReal {n k m : ℕ} (c : ℝ≥0) (f : CPMap k m) (g : CPMap n k) :
    f.comp (CPMap.smulNNReal c g) = CPMap.smulNNReal c (f.comp g) := by
  ext ρ i j
  simp [CPMap.smulNNReal_apply, CPMap.comp_apply]

theorem CPMap.smulNNReal_tensor {n₁ m₁ n₂ m₂ : ℕ} (c : ℝ≥0)
    (f : CPMap n₁ m₁) (g : CPMap n₂ m₂) :
    (CPMap.smulNNReal c f).tensor g = CPMap.smulNNReal c (f.tensor g) := by
  apply CPMap.ext
  apply tensorLinMap_ext
  intro ρ₁ ρ₂
  rw [CPMap.tensor_toLinearMap, CPMap.smulNNReal_toLinearMap, CPMap.smulNNReal_toLinearMap,
    CPMap.tensor_toLinearMap, LinearMap.smul_apply, tensorLinMap_tensorMat, tensorLinMap_tensorMat,
    LinearMap.smul_apply]
  ext u v
  simp [tensorMat_apply, mul_assoc]

theorem CPMap.tensor_smulNNReal {n₁ m₁ n₂ m₂ : ℕ} (c : ℝ≥0)
    (f : CPMap n₁ m₁) (g : CPMap n₂ m₂) :
    f.tensor (CPMap.smulNNReal c g) = CPMap.smulNNReal c (f.tensor g) := by
  apply CPMap.ext
  apply tensorLinMap_ext
  intro ρ₁ ρ₂
  rw [CPMap.tensor_toLinearMap, CPMap.smulNNReal_toLinearMap, CPMap.smulNNReal_toLinearMap,
    CPMap.tensor_toLinearMap, LinearMap.smul_apply, tensorLinMap_tensorMat, tensorLinMap_tensorMat,
    LinearMap.smul_apply]
  ext u v
  simp only [tensorMat_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem pureMap_smul_complex {n m : ℕ} (c : ℂ) (A : Matrix (QubitBasis m) (QubitBasis n) ℂ) :
    pureMap (c • A) = CPMap.smulNNReal (‖c‖₊ ^ 2) (pureMap A) := by
  ext ρ i j
  rw [CPMap.smulNNReal_toLinearMap, LinearMap.smul_apply]
  simp only [pureMap_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
    Matrix.smul_apply, smul_eq_mul, NNReal.coe_pow, coe_nnNorm]
  have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc star c * (c * (A * ρ * Aᴴ) i j) = (c * star c) * (A * ρ * Aᴴ) i j := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (A * ρ * Aᴴ) i j := by rw [hcc]

theorem decohere_smulNNReal {n m : ℕ} (c : ℝ≥0) (f : CPMap n m) :
    decohere (CPMap.smulNNReal c f) = CPMap.smulNNReal c (decohere f) := by
  rw [decohere_eq, decohere_eq, CPMap.smulNNReal_comp, CPMap.comp_smulNNReal]

theorem waveMap_smulNNReal {n m : ℕ} (c : ℝ≥0) (A : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) :
    waveMap (c • A) = CPMap.smulNNReal c (waveMap A) := by
  ext ρ i j
  rw [CPMap.smulNNReal_toLinearMap, LinearMap.smul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, waveMap_apply, NNReal.coe_mul, Complex.ofReal_mul]
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  · ring

/-! ### Parity helper on bitstrings -/

/-- Parity (Hamming weight mod 2) of a computational basis word `x ∈ 𝔽₂ⁿ`. -/
def parityZMod {n : ℕ} (x : QubitBasis n) : ZMod 2 := ∑ i : Fin n, x i

@[simp]
theorem parityZMod_zero (n : ℕ) : parityZMod (0 : QubitBasis n) = 0 := by
  simp [parityZMod]

theorem parityZMod_splitBasis {n m : ℕ} (x : QubitBasis (n + m)) :
    parityZMod x = parityZMod (splitBasis n m x).1 + parityZMod (splitBasis n m x).2 := by
  simp only [parityZMod, splitBasis_apply_fst, splitBasis_apply_snd]
  exact Fin.sum_univ_add x

@[simp]
theorem parityZMod_zero_dim (x : QubitBasis 0) : parityZMod x = 0 := by
  simp [parityZMod]

@[simp]
theorem parityZMod_one (x : QubitBasis 1) : parityZMod x = x 0 := by
  simp [parityZMod]

private theorem neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [h2, ZMod.val_one]

/-! ### Elementary generator matrices (`main.tex:236-240`) -/

/-- Swap matrix on 2 qubits: `∑_{x,y} |xy⟩⟨yx|`. -/
def swapMat : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
  Matrix.of fun x y ↦ if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0

@[simp]
theorem swapMat_apply (x y : QubitBasis 2) :
    swapMat x y = if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0 := by rfl

/-- Bell state matrix (unnormalized): `|00⟩ + |11⟩`. -/
def cupMat : Matrix (QubitBasis 2) (QubitBasis 0) ℂ :=
  Matrix.of fun x _ ↦ if x 0 = x 1 then 1 else 0

@[simp]
theorem cupMat_apply (x : QubitBasis 2) (y : QubitBasis 0) :
    cupMat x y = if x 0 = x 1 then 1 else 0 := by rfl

/-- Bell effect matrix (unnormalized): `⟨00| + ⟨11|`. -/
def capMat : Matrix (QubitBasis 0) (QubitBasis 2) ℂ :=
  Matrix.of fun _ y ↦ if y 0 = y 1 then 1 else 0

@[simp]
theorem capMat_apply (x : QubitBasis 0) (y : QubitBasis 2) :
    capMat x y = if y 0 = y 1 then 1 else 0 := by rfl

/-- Green spider matrix: `|0⟩^{⊗ m}⟨0|^{⊗ n} + e^{iα} |1⟩^{⊗ m}⟨1|^{⊗ n}`. -/
noncomputable def gSpiderMat (n m : ℕ) (α : ℝ) : Matrix (QubitBasis m) (QubitBasis n) ℂ :=
  Matrix.of fun x y ↦
    (if x = 0 ∧ y = 0 then (1 : ℂ) else 0) +
    (if x = (fun _ ↦ 1) ∧ y = (fun _ ↦ 1) then Complex.exp (Complex.I * α) else 0)

@[simp]
theorem gSpiderMat_apply (n m : ℕ) (α : ℝ) (x : QubitBasis m) (y : QubitBasis n) :
    gSpiderMat n m α x y =
      (if x = 0 ∧ y = 0 then (1 : ℂ) else 0) +
      (if x = (fun _ ↦ 1) ∧ y = (fun _ ↦ 1) then Complex.exp (Complex.I * α) else 0) := by rfl

/-- Red spider matrix in the computational basis:
`∑_{x,y} ((1 + (-1)^{|x|+|y|} e^{iα}) / 2) |x⟩⟨y|` (`main.tex:279`). -/
noncomputable def rSpiderMat (n m : ℕ) (α : ℝ) : Matrix (QubitBasis m) (QubitBasis n) ℂ :=
  Matrix.of fun x y ↦
    (1 + (-1 : ℂ) ^ (parityZMod x + parityZMod y).val * Complex.exp (Complex.I * α)) / 2

@[simp]
theorem rSpiderMat_apply (n m : ℕ) (α : ℝ) (x : QubitBasis m) (y : QubitBasis n) :
    rSpiderMat n m α x y =
      (1 + (-1 : ℂ) ^ (parityZMod x + parityZMod y).val * Complex.exp (Complex.I * α)) / 2 := by
  rfl

/-- Hadamard matrix `|+⟩⟨0| + |-⟩⟨1| = (1 / √2) [[1, 1], [1, -1]]`. -/
noncomputable def hadMat : Matrix (QubitBasis 1) (QubitBasis 1) ℂ :=
  Matrix.of fun x y ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (x 0 * y 0).val

@[simp]
theorem hadMat_apply (x y : QubitBasis 1) :
    hadMat x y = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (x 0 * y 0).val := by rfl

/-- Normalized `|+⟩^{⊗ n}` amplitude vector. -/
noncomputable def plusKet (n : ℕ) : QubitBasis n → ℂ :=
  fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n

/-- Normalized `|-⟩^{⊗ n}` amplitude vector. -/
noncomputable def minusKet (n : ℕ) : QubitBasis n → ℂ :=
  fun x ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ (parityZMod x).val

/-- Red spider matrix in the `|±⟩` basis (`main.tex:238`):
`|+⟩^{⊗ m}⟨+|^{⊗ n} + e^{iα} |-⟩^{⊗ m}⟨-|^{⊗ n}`. -/
noncomputable def rSpiderPlusMinusMat (n m : ℕ) (α : ℝ) :
    Matrix (QubitBasis m) (QubitBasis n) ℂ :=
  Matrix.of fun x y ↦
    plusKet m x * plusKet n y + Complex.exp (Complex.I * α) * (minusKet m x * minusKet n y)

/-- Equivalence between the `|±⟩`-basis red spider formula (`main.tex:238`) and the
computational-basis formula (`main.tex:279`). -/
theorem rSpider_pureMap_eq_plusMinus (n m : ℕ) (α : ℝ) :
    CPMap.smulNNReal ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m) (pureMap (rSpiderMat n m α)) =
    CPMap.smulNNReal ((2 : ℝ≥0) ^ n / 2) (pureMap (rSpiderPlusMinusMat n m α)) := by
  let c : ℂ := ((2 : ℝ) * (1 / Real.sqrt 2) ^ (m + n) : ℝ)
  have hmat : rSpiderPlusMinusMat n m α = c • rSpiderMat n m α := by
    ext x y
    simp only [rSpiderPlusMinusMat, rSpiderMat, plusKet, minusKet, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, c, neg_one_pow_zmod2_add]
    push_cast
    rw [pow_add]
    ring
  rw [hmat, pureMap_smul_complex, CPMap.smulNNReal_smulNNReal]
  congr 1
  apply NNReal.eq
  have hpos : (0 : ℝ) ≤ (2 : ℝ) * (1 / Real.sqrt 2) ^ (m + n) := by positivity
  simp only [c, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, coe_nnNorm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  have hsq : ((1 / Real.sqrt 2 : ℝ) ^ (m + n)) ^ 2 = (1 / 2 : ℝ) ^ (m + n) := by
    rw [← pow_mul, mul_comm, pow_mul, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← one_div]
  have hpowm : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  calc (2 : ℝ) / 2 ^ m
      = (2 ^ n / 2) * (4 * (1 / 2) ^ (m + n)) := by
          rw [one_div, inv_pow, pow_add]
          field_simp [hpowm]
          ring
    _ = (2 ^ n / 2) * ((2 * (1 / Real.sqrt 2) ^ (m + n)) ^ 2) := by
          rw [mul_pow, hsq]; norm_num

/-! ### Discard ZX-diagram syntax and interpretation (`main.tex:174-241`) -/

/-- Inductive syntax of discard ZX-diagrams `D : n → m` (`main.tex:174-191`). -/
inductive DiscardZX : ℕ → ℕ → Type where
  | empty : DiscardZX 0 0
  | wire : DiscardZX 1 1
  | swap : DiscardZX 2 2
  | cup : DiscardZX 0 2
  | cap : DiscardZX 2 0
  | gSpider (n m : ℕ) (α : ℝ) : DiscardZX n m
  | rSpider (n m : ℕ) (α : ℝ) : DiscardZX n m
  | had : DiscardZX 1 1
  | scalar (s : ℝ≥0) : DiscardZX 0 0
  | disc : DiscardZX 1 0
  | par {a b c d : ℕ} : DiscardZX a b → DiscardZX c d → DiscardZX (a + c) (b + d)
  | seq {a b c : ℕ} : DiscardZX a b → DiscardZX b c → DiscardZX a c

namespace DiscardZX

/-- Transport a discard ZX-diagram along equalities of wire counts. -/
def castDiag {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (D : DiscardZX n₁ m₁) :
    DiscardZX n₂ m₂ :=
  hn ▸ hm ▸ D

@[simp]
theorem castDiag_rfl {n m : ℕ} (D : DiscardZX n m) : castDiag rfl rfl D = D := by rfl

/-- Identity diagram `id_n : n → n` as the `n`-fold parallel product of `wire` (`main.tex:193`). -/
def idDiag : (n : ℕ) → DiscardZX n n
  | 0 => empty
  | n + 1 => par (idDiag n) wire

/-- `n`-qubit discard diagram `d_n : n → 0`. -/
def discN : (n : ℕ) → DiscardZX n 0
  | 0 => empty
  | n + 1 => castDiag rfl (by omega) (par (discN n) disc)

/-- Inductive CP-map interpretation `⟦D⟧ : CPMap n m` (`main.tex:227-241`). -/
noncomputable def interp : {n m : ℕ} → DiscardZX n m → CPMap n m
  | _, _, empty => CPMap.id 0
  | _, _, wire => CPMap.id 1
  | _, _, swap => pureMap swapMat
  | _, _, cup => CPMap.smulNNReal (1 / 2) (pureMap cupMat)
  | _, _, cap => CPMap.smulNNReal 2 (pureMap capMat)
  | _, _, gSpider n m α => CPMap.smulNNReal ((2 : ℝ≥0) ^ n / 2) (pureMap (gSpiderMat n m α))
  | _, _, rSpider n m α => CPMap.smulNNReal ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m) (pureMap (rSpiderMat n m α))
  | _, _, had => pureMap hadMat
  | _, _, scalar s => CPMap.smulNNReal s (CPMap.id 0)
  | _, _, disc => discardMap 1
  | _, _, par D₁ D₂ => D₁.interp.tensor D₂.interp
  | _, _, seq D₁ D₂ => D₂.interp.comp D₁.interp

@[simp] theorem interp_empty : empty.interp = CPMap.id 0 := by rfl
@[simp] theorem interp_wire : wire.interp = CPMap.id 1 := by rfl
@[simp] theorem interp_swap : swap.interp = pureMap swapMat := by rfl
@[simp] theorem interp_cup : cup.interp = CPMap.smulNNReal (1 / 2) (pureMap cupMat) := by rfl
@[simp] theorem interp_cap : cap.interp = CPMap.smulNNReal 2 (pureMap capMat) := by rfl
@[simp] theorem interp_gSpider (n m : ℕ) (α : ℝ) :
    (gSpider n m α).interp = CPMap.smulNNReal ((2 : ℝ≥0) ^ n / 2) (pureMap (gSpiderMat n m α)) := by
  rfl
@[simp] theorem interp_rSpider (n m : ℕ) (α : ℝ) :
    (rSpider n m α).interp =
      CPMap.smulNNReal ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m) (pureMap (rSpiderMat n m α)) := by rfl
@[simp] theorem interp_had : had.interp = pureMap hadMat := by rfl
@[simp] theorem interp_scalar (s : ℝ≥0) : (scalar s).interp = CPMap.smulNNReal s (CPMap.id 0) := by
  rfl
@[simp] theorem interp_disc : disc.interp = discardMap 1 := by rfl
@[simp] theorem interp_par {a b c d : ℕ} (D₁ : DiscardZX a b) (D₂ : DiscardZX c d) :
    (par D₁ D₂).interp = D₁.interp.tensor D₂.interp := by rfl
@[simp] theorem interp_seq {a b c : ℕ} (D₁ : DiscardZX a b) (D₂ : DiscardZX b c) :
    (seq D₁ D₂).interp = D₂.interp.comp D₁.interp := by rfl

@[simp]
theorem interp_castDiag {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (D : DiscardZX n₁ m₁) :
    (castDiag hn hm D).interp = CPMap.cast hn hm D.interp := by
  subst hn; subst hm; rfl

@[simp]
theorem interp_idDiag (n : ℕ) : (idDiag n).interp = CPMap.id n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [idDiag, interp, ih, CPMap.tensor_id]

@[simp]
theorem interp_discN (n : ℕ) : (discN n).interp = discardMap n := by
  induction n with
  | zero =>
    ext ρ a b
    rw [discN, interp_empty, CPMap.id_apply,
      discardMap_apply, Matrix.trace, Fintype.sum_unique]
    rw [Matrix.diag_apply]
    congr 1 <;> exact Subsingleton.elim _ _
  | succ n ih =>
    change CPMap.cast rfl (by omega : 0 + 0 = 0) ((discN n).interp.tensor (discardMap 1)) =
      discardMap (n + 1)
    rw [ih]
    have hcast : CPMap.cast (rfl : n + 1 = n + 1) (by omega : 0 + 0 = 0)
        ((discardMap n).tensor (discardMap 1)) =
        (discardMap n).tensor (discardMap 1) := rfl
    rw [hcast]
    apply CPMap.ext
    apply tensorLinMap_ext
    intro ρ₁ ρ₂
    rw [CPMap.tensor_toLinearMap, tensorLinMap_tensorMat]
    ext u v
    simp [tensorMat_apply, tensorMat_trace]

/-! ### Discard ZX equational theory and soundness (`main.tex:193-243`) -/

/-- Core equational rules of the discard ZX-calculus: compact closed prop laws plus fundamental
ZX and discard identities (`main.tex:193-223`). -/
inductive DiagramEq : {n m : ℕ} → DiscardZX n m → DiscardZX n m → Prop where
  | refl {n m : ℕ} (D : DiscardZX n m) : DiagramEq D D
  | symm {n m : ℕ} {D₁ D₂ : DiscardZX n m} : DiagramEq D₁ D₂ → DiagramEq D₂ D₁
  | trans {n m : ℕ} {D₁ D₂ D₃ : DiscardZX n m} :
      DiagramEq D₁ D₂ → DiagramEq D₂ D₃ → DiagramEq D₁ D₃
  | par_cong {a b c d : ℕ} {D₁ D₁' : DiscardZX a b} {D₂ D₂' : DiscardZX c d} :
      DiagramEq D₁ D₁' → DiagramEq D₂ D₂' → DiagramEq (par D₁ D₂) (par D₁' D₂')
  | seq_cong {a b c : ℕ} {D₁ D₁' : DiscardZX a b} {D₂ D₂' : DiscardZX b c} :
      DiagramEq D₁ D₁' → DiagramEq D₂ D₂' → DiagramEq (seq D₁ D₂) (seq D₁' D₂')
  | seq_assoc {a b c d : ℕ} (D₁ : DiscardZX a b) (D₂ : DiscardZX b c) (D₃ : DiscardZX c d) :
      DiagramEq (seq (seq D₁ D₂) D₃) (seq D₁ (seq D₂ D₃))
  | seq_id_left {a b : ℕ} (D : DiscardZX a b) : DiagramEq (seq (idDiag a) D) D
  | seq_id_right {a b : ℕ} (D : DiscardZX a b) : DiagramEq (seq D (idDiag b)) D
  | interchange {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
      (D₁ : DiscardZX a₁ b₁) (D₂ : DiscardZX b₁ c₁)
      (E₁ : DiscardZX a₂ b₂) (E₂ : DiscardZX b₂ c₂) :
      DiagramEq (seq (par D₁ E₁) (par D₂ E₂)) (par (seq D₁ D₂) (seq E₁ E₂))
  | swap_involutive : DiagramEq (seq swap swap) (idDiag 2)
  | snake_left :
      DiagramEq (seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 3) (par cup wire))
          (castDiag (by omega : 1 + 2 = 3) (by omega : 1 + 0 = 1) (par wire cap))) wire
  | snake_right :
      DiagramEq (seq (castDiag (by omega : 1 + 0 = 1) (by omega : 1 + 2 = 3) (par wire cup))
          (castDiag (by omega : 2 + 1 = 3) (by omega : 0 + 1 = 1) (par cap wire))) wire
  | had_involutive : DiagramEq (seq had had) wire
  | gSpider_id : DiagramEq (gSpider 1 1 0) wire
  | rSpider_id : DiagramEq (rSpider 1 1 0) wire
  | scalar_mul (s₁ s₂ : ℝ≥0) : DiagramEq (par (scalar s₁) (scalar s₂)) (scalar (s₁ * s₂))
  | scalar_one : DiagramEq (scalar 1) empty
  | disc_had : DiagramEq (seq had disc) disc
  | disc_gSpider_phase (α : ℝ) : DiagramEq (seq (gSpider 1 1 α) disc) disc
  | disc_rSpider_phase (α : ℝ) : DiagramEq (seq (rSpider 1 1 α) disc) disc

private theorem swapMat_mul_swapMat : swapMat * swapMat = 1 := by
  ext x y
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply]
  have hfin2 : ∀ u v : QubitBasis 2, (u 0 = v 0 ∧ u 1 = v 1) ↔ u = v := by
    intro u v
    constructor
    · intro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
    · rintro rfl; exact ⟨rfl, rfl⟩
  let z0 : QubitBasis 2 := fun i ↦ if i = 0 then x 1 else x 0
  rw [Finset.sum_eq_single z0]
  · simp only [z0, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : ¬(x 1 = y 1 ∧ x 0 = y 0) := fun h ↦ hxy ((hfin2 x y).mp ⟨h.2, h.1⟩)
      simp [hxy, hne]
  · intro z _ hz
    have hne : ¬(x 0 = z 1 ∧ x 1 = z 0) := by
      intro ⟨h0, h1⟩
      apply hz
      funext i
      fin_cases i
      · simpa [z0] using h1.symm
      · simpa [z0] using h0.symm
    simp [hne]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

private theorem hadMat_mul_hadMat : hadMat * hadMat = 1 := by
  ext x y
  simp only [Matrix.mul_apply, hadMat, Matrix.of_apply, Matrix.one_apply]
  have hsum :
      ∑ z : QubitBasis 1,
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (x 0 * z 0).val) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (z 0 * y 0).val) =
      (1 / 2 : ℂ) * ∑ z : ZMod 2, (-1 : ℂ) ^ (x 0 * z).val * (-1 : ℂ) ^ (z * y 0).val := by
    let e : QubitBasis 1 ≃ ZMod 2 := Equiv.funUnique (Fin 1) (ZMod 2)
    rw [← e.sum_comp (fun a : ZMod 2 ↦ (-1 : ℂ) ^ (x 0 * a).val * (-1 : ℂ) ^ (a * y 0).val)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      push_cast
      rfl
    calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (x 0 * z 0).val) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (z 0 * y 0).val)
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ (x 0 * z 0).val * (-1 : ℂ) ^ (z 0 * y 0).val) := by ring
      _ = (1 / 2 : ℂ) * ((-1 : ℂ) ^ (x 0 * e z).val * (-1 : ℂ) ^ (e z * y 0).val) := by
          rw [hsq]; rfl
  rw [hsum]
  have heq : x = y ↔ x 0 = y 0 := by
    constructor
    · intro h; exact congr_fun h 0
    · intro h; funext i; fin_cases i; exact h
  have h1 : ∀ a b : ZMod 2,
      (1 / 2 : ℂ) * ∑ z : ZMod 2, (-1 : ℂ) ^ (a * z).val * (-1 : ℂ) ^ (z * b).val =
      if a = b then 1 else 0 := by
    intro a b
    rw [sum_zmod2]
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      norm_num [ZMod.val_zero, ZMod.val_one]
  rw [h1 (x 0) (y 0)]
  by_cases hxy : x = y
  · simp [hxy]
  · have hne : x 0 ≠ y 0 := fun h ↦ hxy (heq.mpr h)
    simp [hxy, hne]

private theorem hadMat_conjTranspose_mul : hadMatᴴ * hadMat = 1 := by
  have hH : hadMatᴴ = hadMat := by
    ext x y
    simp only [Matrix.conjTranspose_apply, hadMat, Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal, map_pow, map_neg, map_one]
    rw [mul_comm (y 0), mul_comm]
  rw [hH, hadMat_mul_hadMat]

private theorem gSpiderMat_one_one_unitary (α : ℝ) :
    (gSpiderMat 1 1 α)ᴴ * gSpiderMat 1 1 α = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gSpiderMat, Matrix.of_apply,
    Matrix.one_apply]
  let e : QubitBasis 1 ≃ ZMod 2 := Equiv.funUnique (Fin 1) (ZMod 2)
  rw [← e.symm.sum_comp]
  have h0 : ∀ a : ZMod 2, e.symm a = 0 ↔ a = 0 := fun a ↦
    ⟨fun h ↦ by simpa [e] using congr_fun h 0, fun h ↦ by funext i; fin_cases i; simpa [e] using h⟩
  have h1 : ∀ a : ZMod 2, e.symm a = (fun _ ↦ 1) ↔ a = 1 := fun a ↦
    ⟨fun h ↦ by simpa [e] using congr_fun h 0, fun h ↦ by funext i; fin_cases i; simpa [e] using h⟩
  have heq_e : ∀ a b : ZMod 2, e.symm a = e.symm b ↔ a = b := fun _ _ ↦ e.symm.injective.eq_iff
  have hx : x = e.symm (x 0) := by funext i; fin_cases i; rfl
  have hy : y = e.symm (y 0) := by funext i; fin_cases i; rfl
  rw [hx, hy]
  have hmain : ∀ a b : ZMod 2,
      ∑ z : ZMod 2,
        star ((if e.symm z = 0 ∧ e.symm a = 0 then (1 : ℂ) else 0) +
          if e.symm z = (fun _ ↦ 1) ∧ e.symm a = (fun _ ↦ 1) then Complex.exp (Complex.I * α)
          else 0) *
        ((if e.symm z = 0 ∧ e.symm b = 0 then (1 : ℂ) else 0) +
          if e.symm z = (fun _ ↦ 1) ∧ e.symm b = (fun _ ↦ 1) then Complex.exp (Complex.I * α)
          else 0) =
      if e.symm a = e.symm b then 1 else 0 := by
    intro a b
    have hce : star (Complex.exp (Complex.I * α)) * Complex.exp (Complex.I * α) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      have : -Complex.I * (α : ℂ) + Complex.I * (α : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [sum_zmod2]
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp [h0, h1, heq_e]
    simpa [Complex.star_def] using hce
  exact hmain (x 0) (y 0)

private theorem rSpiderMat_one_one_unitary (α : ℝ) :
    (rSpiderMat 1 1 α)ᴴ * rSpiderMat 1 1 α = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rSpiderMat, Matrix.of_apply,
    Matrix.one_apply, parityZMod, Fin.sum_univ_one]
  let e : QubitBasis 1 ≃ ZMod 2 := Equiv.funUnique (Fin 1) (ZMod 2)
  rw [← e.symm.sum_comp]
  have heq : x = y ↔ x 0 = y 0 := by
    constructor
    · intro h; exact congr_fun h 0
    · intro h; funext i; fin_cases i; exact h
  have hmain : ∀ a b : ZMod 2,
      ∑ z : ZMod 2,
        star ((1 + (-1 : ℂ) ^ (z + a).val * Complex.exp (Complex.I * α)) / 2) *
        ((1 + (-1 : ℂ) ^ (z + b).val * Complex.exp (Complex.I * α)) / 2) =
      if a = b then 1 else 0 := by
    intro a b
    have hce : star (Complex.exp (Complex.I * α)) * Complex.exp (Complex.I * α) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      have : -Complex.I * (α : ℂ) + Complex.I * (α : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [sum_zmod2]
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp only [zero_add, add_zero, h2, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one,
        one_mul, neg_mul, star_div₀, star_add, star_one, star_neg, star_ofNat,
        one_ne_zero, zero_ne_one, ↓reduceIte]
    · linear_combination (1 / 2 : ℂ) * hce
    · linear_combination -(1 / 2 : ℂ) * hce
    · linear_combination -(1 / 2 : ℂ) * hce
    · linear_combination (1 / 2 : ℂ) * hce
  have hres :
      ∑ i : ZMod 2,
        star ((1 + (-1 : ℂ) ^ (e.symm i 0 + x 0).val * Complex.exp (Complex.I * α)) / 2) *
        ((1 + (-1 : ℂ) ^ (e.symm i 0 + y 0).val * Complex.exp (Complex.I * α)) / 2) =
      if x 0 = y 0 then 1 else 0 := by
    simpa [e] using hmain (x 0) (y 0)
  rw [hres]
  by_cases hxy : x = y
  · simp [hxy]
  · have hne : x 0 ≠ y 0 := fun h ↦ hxy (heq.mpr h)
    simp [hxy, hne]

private theorem snake_left_mat :
    castMat (by omega : 1 + 0 = 1) (by omega : 1 + 2 = 3)
        (tensorMat (1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) capMat) *
      castMat (by omega : 2 + 1 = 3) (by omega : 0 + 1 = 1)
        (tensorMat cupMat (1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ)) = 1 := by
  ext x y
  simp only [Matrix.mul_apply, castMat_apply, tensorMat_apply, Matrix.one_apply, capMat_apply,
    cupMat_apply]
  have hs10 : ∀ u : QubitBasis 1,
      (splitBasis 1 0 ((castBasis (by omega : 1 + 0 = 1)).symm u)).1 = u := by
    intro u; funext i; fin_cases i; rw [splitBasis_apply_fst]; simp
  have hs01 : ∀ u : QubitBasis 1,
      (splitBasis 0 1 ((castBasis (by omega : 0 + 1 = 1)).symm u)).2 = u := by
    intro u; funext i; fin_cases i; rw [splitBasis_apply_snd]; simp
  have hs12_1 : ∀ z : QubitBasis 3,
      (splitBasis 1 2 ((castBasis (by omega : 1 + 2 = 3)).symm z)).1 = fun _ ↦ z 0 := by
    intro z; funext i; fin_cases i; rw [splitBasis_apply_fst]; simp
  have hs12_2 : ∀ z : QubitBasis 3,
      (splitBasis 1 2 ((castBasis (by omega : 1 + 2 = 3)).symm z)).2 0 = z 1 ∧
      (splitBasis 1 2 ((castBasis (by omega : 1 + 2 = 3)).symm z)).2 1 = z 2 := by
    intro z; constructor <;> (rw [splitBasis_apply_snd]; simp)
  have hs21_1 : ∀ z : QubitBasis 3,
      (splitBasis 2 1 ((castBasis (by omega : 2 + 1 = 3)).symm z)).1 0 = z 0 ∧
      (splitBasis 2 1 ((castBasis (by omega : 2 + 1 = 3)).symm z)).1 1 = z 1 := by
    intro z; constructor <;> (rw [splitBasis_apply_fst]; simp)
  have hs21_2 : ∀ z : QubitBasis 3,
      (splitBasis 2 1 ((castBasis (by omega : 2 + 1 = 3)).symm z)).2 = fun _ ↦ z 2 := by
    intro z; funext i; fin_cases i; rw [splitBasis_apply_snd]; simp
  let z0 : QubitBasis 3 := fun _ ↦ x 0
  rw [Finset.sum_eq_single z0]
  · rw [hs10, hs01, hs12_1, (hs12_2 z0).1, (hs12_2 z0).2, (hs21_1 z0).1, (hs21_1 z0).2, hs21_2]
    have h1 : (fun _ : Fin 1 ↦ z0 0) = x := by funext i; fin_cases i; rfl
    simp [z0, h1]
  · intro z _ hz
    rw [hs10, hs01, hs12_1, (hs12_2 z).1, (hs12_2 z).2, (hs21_1 z).1, (hs21_1 z).2, hs21_2]
    have hne : ¬(x = (fun _ ↦ z 0) ∧ z 1 = z 2 ∧ z 0 = z 1) := by
      rintro ⟨h0, h12, h01⟩
      apply hz
      funext i
      have hx0 : z 0 = x 0 := (congr_fun h0 0).symm
      fin_cases i
      · exact hx0
      · exact h01.symm.trans hx0
      · exact h12.symm.trans (h01.symm.trans hx0)
    by_cases h0 : x = fun _ ↦ z 0
    · by_cases h12 : z 1 = z 2
      · have h01 : z 0 ≠ z 1 := fun h01 ↦ hne ⟨h0, h12, h01⟩
        simp [h01]
      · simp [h12]
    · simp [h0]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

private theorem snake_right_mat :
    castMat (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 3)
        (tensorMat capMat (1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ)) *
      castMat (by omega : 1 + 2 = 3) (by omega : 1 + 0 = 1)
        (tensorMat (1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) cupMat) = 1 := by
  ext x y
  simp only [Matrix.mul_apply, castMat_apply, tensorMat_apply, Matrix.one_apply, capMat_apply,
    cupMat_apply]
  have hs10 : ∀ u : QubitBasis 1,
      (splitBasis 1 0 ((castBasis (by omega : 1 + 0 = 1)).symm u)).1 = u := by
    intro u; funext i; fin_cases i; rw [splitBasis_apply_fst]; simp
  have hs01 : ∀ u : QubitBasis 1,
      (splitBasis 0 1 ((castBasis (by omega : 0 + 1 = 1)).symm u)).2 = u := by
    intro u; funext i; fin_cases i; rw [splitBasis_apply_snd]; simp
  have hs12_1 : ∀ z : QubitBasis 3,
      (splitBasis 1 2 ((castBasis (by omega : 1 + 2 = 3)).symm z)).1 = fun _ ↦ z 0 := by
    intro z; funext i; fin_cases i; rw [splitBasis_apply_fst]; simp
  have hs12_2 : ∀ z : QubitBasis 3,
      (splitBasis 1 2 ((castBasis (by omega : 1 + 2 = 3)).symm z)).2 0 = z 1 ∧
      (splitBasis 1 2 ((castBasis (by omega : 1 + 2 = 3)).symm z)).2 1 = z 2 := by
    intro z; constructor <;> (rw [splitBasis_apply_snd]; simp)
  have hs21_1 : ∀ z : QubitBasis 3,
      (splitBasis 2 1 ((castBasis (by omega : 2 + 1 = 3)).symm z)).1 0 = z 0 ∧
      (splitBasis 2 1 ((castBasis (by omega : 2 + 1 = 3)).symm z)).1 1 = z 1 := by
    intro z; constructor <;> (rw [splitBasis_apply_fst]; simp)
  have hs21_2 : ∀ z : QubitBasis 3,
      (splitBasis 2 1 ((castBasis (by omega : 2 + 1 = 3)).symm z)).2 = fun _ ↦ z 2 := by
    intro z; funext i; fin_cases i; rw [splitBasis_apply_snd]; simp
  let z0 : QubitBasis 3 := fun _ ↦ x 0
  rw [Finset.sum_eq_single z0]
  · rw [hs10, hs01, hs12_1, (hs12_2 z0).1, (hs12_2 z0).2, (hs21_1 z0).1, (hs21_1 z0).2, hs21_2]
    have h1 : (fun _ : Fin 1 ↦ z0 0) = x := by funext i; fin_cases i; rfl
    simp [z0, h1]
  · intro z _ hz
    rw [hs10, hs01, hs12_1, (hs12_2 z).1, (hs12_2 z).2, (hs21_1 z).1, (hs21_1 z).2, hs21_2]
    have hne : ¬(z 0 = z 1 ∧ x = (fun _ ↦ z 2) ∧ z 1 = z 2) := by
      rintro ⟨h01, h2, h12⟩
      apply hz
      funext i
      have hx2 : z 2 = x 0 := (congr_fun h2 0).symm
      fin_cases i
      · exact h01.trans (h12.trans hx2)
      · exact h12.trans hx2
      · exact hx2
    by_cases h01 : z 0 = z 1
    · by_cases h2 : x = fun _ ↦ z 2
      · have h12 : z 1 ≠ z 2 := fun h12 ↦ hne ⟨h01, h2, h12⟩
        simp [h12]
      · simp [h2]
    · simp [h01]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Soundness of the discard ZX equational rules (`main.tex:243`). -/
theorem DiagramEq.sound {n m : ℕ} {D₁ D₂ : DiscardZX n m} (h : DiagramEq D₁ D₂) :
    D₁.interp = D₂.interp := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_cong _ _ ih₁ ih₂ => simp [interp_par, ih₁, ih₂]
  | seq_cong _ _ ih₁ ih₂ => simp [interp_seq, ih₁, ih₂]
  | seq_assoc _ _ _ => simp [interp_seq, CPMap.comp_assoc]
  | seq_id_left _ => simp [interp_seq, CPMap.comp_id]
  | seq_id_right _ => simp [interp_seq, CPMap.id_comp]
  | interchange _ _ _ _ => simp [interp_seq, interp_par, CPMap.tensor_comp]
  | swap_involutive =>
    simp [interp_seq, interp_swap, ← pureMap_mul, swapMat_mul_swapMat, pureMap_one]
  | snake_left =>
    simp only [interp_seq, interp_castDiag, interp_par, interp_cup, interp_cap, interp_wire,
      CPMap.smulNNReal_tensor, CPMap.tensor_smulNNReal, CPMap.cast_smulNNReal,
      CPMap.comp_smulNNReal, CPMap.smulNNReal_comp, CPMap.smulNNReal_smulNNReal,
      ← pureMap_one, ← pureMap_tensor, CPMap.cast_pureMap, ← pureMap_mul, snake_left_mat]
    have h2 : (1 / 2 : ℝ≥0) * 2 = 1 := by norm_num
    rw [h2, CPMap.smulNNReal_one]
  | snake_right =>
    simp only [interp_seq, interp_castDiag, interp_par, interp_cup, interp_cap, interp_wire,
      CPMap.smulNNReal_tensor, CPMap.tensor_smulNNReal, CPMap.cast_smulNNReal,
      CPMap.comp_smulNNReal, CPMap.smulNNReal_comp, CPMap.smulNNReal_smulNNReal,
      ← pureMap_one, ← pureMap_tensor, CPMap.cast_pureMap, ← pureMap_mul, snake_right_mat]
    have h2 : (1 / 2 : ℝ≥0) * 2 = 1 := by norm_num
    rw [h2, CPMap.smulNNReal_one]
  | had_involutive =>
    simp [interp_seq, interp_had, ← pureMap_mul, hadMat_mul_hadMat, pureMap_one]
  | gSpider_id =>
    have hmat : gSpiderMat 1 1 0 = 1 := by
      ext x y
      simp only [gSpiderMat_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Matrix.one_apply]
      have hx := zmod2_eq_zero_or_one (x 0)
      have hy := zmod2_eq_zero_or_one (y 0)
      have h0 : ∀ u : QubitBasis 1, u = 0 ↔ u 0 = 0 := fun u ↦
        ⟨fun h ↦ congr_fun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩
      have h1 : ∀ u : QubitBasis 1, u = (fun _ ↦ 1) ↔ u 0 = 1 := fun u ↦
        ⟨fun h ↦ congr_fun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩
      have heq : x = y ↔ x 0 = y 0 :=
        ⟨fun h ↦ congr_fun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        simp [h0, h1, heq, hx, hy]
    simp [interp_gSpider, hmat, pureMap_one, CPMap.smulNNReal_one]
  | rSpider_id =>
    have hmat : rSpiderMat 1 1 0 = 1 := by
      ext x y
      simp only [rSpiderMat_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_one, Matrix.one_apply, parityZMod_one]
      have heq : x = y ↔ x 0 = y 0 :=
        ⟨fun h ↦ congr_fun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (y 0) with hy | hy
      · have hxy : x = y := heq.mpr (hx.trans hy.symm)
        simp [hy, hxy]
      · have hxy : x ≠ y := fun h ↦ zero_ne_one (hx.symm.trans ((heq.mp h).trans hy))
        simp [hx, hy, hxy, ZMod.val_one]
      · have hxy : x ≠ y := fun h ↦ one_ne_zero (hx.symm.trans ((heq.mp h).trans hy))
        simp [hx, hy, hxy, ZMod.val_one]
      · have hxy : x = y := heq.mpr (hx.trans hy.symm)
        simp [hy, hxy, h2]
    simp [interp_rSpider, hmat, pureMap_one, CPMap.smulNNReal_one]
  | scalar_mul s₁ s₂ =>
    simp [interp_par, interp_scalar, CPMap.smulNNReal_tensor, CPMap.tensor_smulNNReal,
      CPMap.smulNNReal_smulNNReal, CPMap.tensor_id, mul_comm]
  | scalar_one =>
    simp [interp_scalar, CPMap.smulNNReal_one]
  | disc_had =>
    ext ρ a b
    simp only [interp, CPMap.comp_apply, discardMap_apply, pureMap_apply]
    rw [Matrix.trace_mul_cycle, hadMat_conjTranspose_mul, Matrix.one_mul]
  | disc_gSpider_phase α =>
    ext ρ a b
    simp only [interp, CPMap.comp_apply, discardMap_apply, CPMap.smulNNReal_apply, pureMap_apply,
      pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0), NNReal.coe_one, Complex.ofReal_one,
      one_smul]
    rw [Matrix.trace_mul_cycle, gSpiderMat_one_one_unitary α, Matrix.one_mul]
  | disc_rSpider_phase α =>
    ext ρ a b
    simp only [interp, CPMap.comp_apply, discardMap_apply, CPMap.smulNNReal_apply, pureMap_apply,
      pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0), NNReal.coe_one, Complex.ofReal_one,
      one_smul]
    rw [Matrix.trace_mul_cycle, rSpiderMat_one_one_unitary α, Matrix.one_mul]

/-! ### Picturing decoherence (`main.tex:255-257`) -/

/-- Single-qubit decoherence diagram `(disc ⊗ wire) ∘ gSpider 1 2 0 : 1 → 1` (`main.tex:257`). -/
def decWire : DiscardZX 1 1 :=
  seq (gSpider 1 2 0) (castDiag rfl (by omega) (par disc wire))

/-- `n`-qubit decoherence diagram `decWire^{⊗ n} : n → n`. -/
def decWireN : (n : ℕ) → DiscardZX n n
  | 0 => empty
  | n + 1 => par (decWireN n) decWire

/-- Decohering a discard ZX-diagram on both inputs and outputs (`main.tex:257`). -/
def decDiag {n m : ℕ} (D : DiscardZX n m) : DiscardZX n m :=
  seq (decWireN n) (seq D (decWireN m))

theorem interp_decWire : decWire.interp = decoherenceMap 1 := by
  ext ρ x y
  simp only [decWire, interp_seq, interp_gSpider, interp_castDiag, interp_par, interp_disc,
    interp_wire, CPMap.comp_apply, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
    CPMap.smulNNReal_one]
  have hcast :
      (CPMap.cast (rfl : 1 + 1 = 1 + 1) (by omega : 0 + 1 = 1)
        ((discardMap 1).tensor (CPMap.id 1)))
        (pureMap (gSpiderMat 1 2 0) ρ) x y =
      ((discardMap 1).tensor (CPMap.id 1) (pureMap (gSpiderMat 1 2 0) ρ))
        ((splitBasis 0 1).symm (Fin.elim0, x))
        ((splitBasis 0 1).symm (Fin.elim0, y)) := by
    rw [CPMap.cast_apply]
    have hre : Matrix.reindex (castBasis (rfl : 1 + 1 = 1 + 1)).symm
        (castBasis (rfl : 1 + 1 = 1 + 1)).symm (pureMap (gSpiderMat 1 2 0) ρ) =
        pureMap (gSpiderMat 1 2 0) ρ := by
      simp
    have hx : (castBasis (by omega : 0 + 1 = 1)).symm x = (splitBasis 0 1).symm (Fin.elim0, x) := by
      funext i
      have hi : i = Fin.natAdd 0 0 := Fin.ext (by omega)
      rw [hi, castBasis_symm_apply, splitBasis_symm_natAdd]
      rfl
    have hy : (castBasis (by omega : 0 + 1 = 1)).symm y = (splitBasis 0 1).symm (Fin.elim0, y) := by
      funext i
      have hi : i = Fin.natAdd 0 0 := Fin.ext (by omega)
      rw [hi, castBasis_symm_apply, splitBasis_symm_natAdd]
      rfl
    rw [hre, hx, hy]
  rw [hcast, discardMap_tensor_id_apply, Cslib.Quantum.partialTraceLeft_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pureMap_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, gSpiderMat_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, decoherenceMap_apply]
  let e : QubitBasis 1 ≃ ZMod 2 := Equiv.funUnique (Fin 1) (ZMod 2)
  have hx : x = e.symm (x 0) := by funext i; fin_cases i; rfl
  have hy : y = e.symm (y 0) := by funext i; fin_cases i; rfl
  rw [hx, hy]
  have hsum : ∀ a b : ZMod 2,
      ∑ k : QubitBasis 1,
        ∑ w : QubitBasis 1,
          (∑ v : QubitBasis 1,
            ((if (splitBasis 1 1).symm (k, e.symm a) = 0 ∧ v = 0 then (1 : ℂ) else 0) +
             if (splitBasis 1 1).symm (k, e.symm a) = (fun _ ↦ 1) ∧ v = (fun _ ↦ 1) then 1
             else 0) * ρ v w) *
          star ((if (splitBasis 1 1).symm (k, e.symm b) = 0 ∧ w = 0 then (1 : ℂ) else 0) +
            if (splitBasis 1 1).symm (k, e.symm b) = (fun _ ↦ 1) ∧ w = (fun _ ↦ 1) then 1
            else 0) =
      if e.symm a = e.symm b then ρ (e.symm a) (e.symm a) else 0 := by
    intro a b
    rw [← e.symm.sum_comp]
    have hsp0 : ∀ c d : ZMod 2,
        (splitBasis 1 1).symm (e.symm c, e.symm d) 0 = c := fun c d ↦ by
      have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
      rw [h0, splitBasis_symm_castAdd]; rfl
    have hsp1 : ∀ c d : ZMod 2,
        (splitBasis 1 1).symm (e.symm c, e.symm d) 1 = d := fun c d ↦ by
      have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
      rw [h1, splitBasis_symm_natAdd]; rfl
    have h0 : ∀ c d : ZMod 2, ((splitBasis 1 1).symm (e.symm c, e.symm d) = 0) ↔ c = 0 ∧ d = 0 := by
      intro c d
      constructor
      · intro h
        exact ⟨by simpa [hsp0] using congr_fun h 0, by simpa [hsp1] using congr_fun h 1⟩
      · rintro ⟨rfl, rfl⟩
        funext i; fin_cases i
        · exact hsp0 0 0
        · exact hsp1 0 0
    have h1 : ∀ c d : ZMod 2,
        ((splitBasis 1 1).symm (e.symm c, e.symm d) = (fun _ ↦ 1)) ↔ c = 1 ∧ d = 1 := by
      intro c d
      constructor
      · intro h
        exact ⟨by simpa [hsp0] using congr_fun h 0, by simpa [hsp1] using congr_fun h 1⟩
      · rintro ⟨rfl, rfl⟩
        funext i; fin_cases i
        · exact hsp0 1 1
        · exact hsp1 1 1
    have h0' : ∀ u : ZMod 2, e.symm u = 0 ↔ u = 0 := fun u ↦
      ⟨fun h ↦ by simpa [e] using congr_fun h 0, fun h ↦ by subst h; funext i; rfl⟩
    have h1' : ∀ u : ZMod 2, e.symm u = (fun _ ↦ 1) ↔ u = 1 := fun u ↦
      ⟨fun h ↦ by simpa [e] using congr_fun h 0, fun h ↦ by subst h; funext i; rfl⟩
    have h0e : e.symm 0 = 0 := (h0' 0).mpr rfl
    have h1e : e.symm 1 = (fun _ ↦ 1) := (h1' 1).mpr rfl
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    have h10 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ 0 := h01.symm
    have hinner : ∀ c d : ZMod 2,
        ∑ w : QubitBasis 1,
          (∑ v : QubitBasis 1,
            ((if (c = 0 ∧ a = 0) ∧ v = 0 then (1 : ℂ) else 0) +
             if (c = 1 ∧ a = 1) ∧ v = (fun _ ↦ 1) then 1 else 0) * ρ v w) *
          star ((if (c = 0 ∧ d = 0) ∧ w = 0 then (1 : ℂ) else 0) +
            if (c = 1 ∧ d = 1) ∧ w = (fun _ ↦ 1) then 1 else 0) =
        (if c = 0 ∧ a = 0 ∧ d = 0 then ρ 0 0 else 0) +
        (if c = 1 ∧ a = 1 ∧ d = 1 then ρ (fun _ ↦ 1) (fun _ ↦ 1) else 0) := by
      intro c d
      rw [← e.symm.sum_comp]
      have hsum_v : ∀ w : ZMod 2,
          ∑ v : QubitBasis 1,
            ((if (c = 0 ∧ a = 0) ∧ v = 0 then (1 : ℂ) else 0) +
             if (c = 1 ∧ a = 1) ∧ v = (fun _ ↦ 1) then 1 else 0) * ρ v (e.symm w) =
          (if c = 0 ∧ a = 0 then ρ 0 (e.symm w) else 0) +
          (if c = 1 ∧ a = 1 then ρ (fun _ ↦ 1) (e.symm w) else 0) := by
        intro w
        rw [← e.symm.sum_comp, sum_zmod2]
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          simp [h0e, h1e, h01, h10]
      simp_rw [hsum_v]
      rw [sum_zmod2]
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one d with rfl | rfl <;>
        simp [h0e, h1e, h01, h10]
    simp_rw [h0, h1, hinner]
    rw [sum_zmod2]
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp [h0e, h1e, h01, h10]
  exact hsum (x 0) (y 0)

theorem interp_decWireN (n : ℕ) : (decWireN n).interp = decoherenceMap n := by
  induction n with
  | zero => exact decoherenceMap_zero.symm
  | succ n ih =>
    simp [decWireN, ih, interp_decWire, decoherenceMap_tensor]

theorem interp_decDiag {n m : ℕ} (D : DiscardZX n m) :
    (decDiag D).interp = decohere D.interp := by
  simp [decDiag, decohere_eq, interp_decWireN, CPMap.comp_assoc]

/-! ### Decohered maps of the discard ZX generators (`main.tex:265-296`) -/

theorem decohere_interp_id (n : ℕ) :
    decohere (idDiag n).interp = waveMap (1 : Matrix (QubitBasis n) (QubitBasis n) ℝ≥0) := by
  rw [interp_idDiag, ← pureMap_one, decohere_pureMap]
  congr 1
  ext x y
  by_cases h : x = y <;> simp [entrywiseNormSq_apply, Matrix.one_apply, h]

theorem decohere_interp_swap :
    decohere swap.interp =
      waveMap (Matrix.of fun x y : QubitBasis 2 ↦
        if x 0 = y 1 ∧ x 1 = y 0 then (1 : ℝ≥0) else 0) := by
  rw [interp_swap, decohere_pureMap]
  congr 1
  ext x y
  by_cases h : x 0 = y 1 ∧ x 1 = y 0 <;> simp [entrywiseNormSq_apply, swapMat_apply, h]

theorem decohere_interp_cup :
    decohere cup.interp =
      CPMap.smulNNReal (1 / 2)
        (waveMap (Matrix.of fun (x : QubitBasis 2) (_ : QubitBasis 0) ↦
          if x 0 = x 1 then (1 : ℝ≥0) else 0)) := by
  rw [interp_cup, decohere_smulNNReal, decohere_pureMap]
  congr 2
  ext x y
  by_cases h : x 0 = x 1 <;> simp [entrywiseNormSq_apply, cupMat_apply, h]

theorem decohere_interp_cap :
    decohere cap.interp =
      CPMap.smulNNReal 2
        (waveMap (Matrix.of fun (_ : QubitBasis 0) (y : QubitBasis 2) ↦
          if y 0 = y 1 then (1 : ℝ≥0) else 0)) := by
  rw [interp_cap, decohere_smulNNReal, decohere_pureMap]
  congr 2
  ext x y
  by_cases h : y 0 = y 1 <;> simp [entrywiseNormSq_apply, capMat_apply, h]

/-- Decohered green spiders with at least one leg (`n + m > 0`) lose their complex phase `α`
(`main.tex:270-273`). -/
theorem decohere_interp_gSpider (n m : ℕ) (hnm : 0 < n + m) (α : ℝ) :
    decohere (gSpider n m α).interp =
      CPMap.smulNNReal ((2 : ℝ≥0) ^ n / 2)
        (waveMap (Matrix.of fun (x : QubitBasis m) (y : QubitBasis n) ↦
          (if x = 0 ∧ y = 0 then (1 : ℝ≥0) else 0) +
          (if x = (fun _ ↦ 1) ∧ y = (fun _ ↦ 1) then 1 else 0))) := by
  rw [interp_gSpider, decohere_smulNNReal, decohere_pureMap]
  congr 2
  ext x y
  simp only [entrywiseNormSq_apply, gSpiderMat_apply, Matrix.of_apply, NNReal.coe_add]
  have hdisj : ¬((x = 0 ∧ y = 0) ∧ (x = (fun _ ↦ 1) ∧ y = (fun _ ↦ 1))) := by
    rintro ⟨h0, h1⟩
    by_cases hm : m = 0
    · have hn : n ≠ 0 := by omega
      have : (0 : ZMod 2) = 1 := by
        have := congr_fun (h0.2.symm.trans h1.2) ⟨0, Nat.pos_of_ne_zero hn⟩
        simp at this
      exact zero_ne_one this
    · have : (0 : ZMod 2) = 1 := by
        have := congr_fun (h0.1.symm.trans h1.1) ⟨0, Nat.pos_of_ne_zero hm⟩
        simp at this
      exact zero_ne_one this
  have hnorm : ‖Complex.exp (Complex.I * α)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α
  split_ifs with h0 h1
  · exact (hdisj ⟨h0, h1⟩).elim
  · simp
  · simp [hnorm]
  · simp

/-- For a legless (`0 → 0`) green spider, `gSpider 0 0 α` retains its scalar phase as
`(1 + cos α) · id_0`. -/
theorem decohere_interp_gSpider_zero_zero (α : ℝ) :
    let s : ℝ≥0 := ⟨1 + Real.cos α, by linarith [Real.neg_one_le_cos α]⟩
    decohere (gSpider 0 0 α).interp = CPMap.smulNNReal s (CPMap.id 0) := by
  intro s
  rw [interp_gSpider, decohere_smulNNReal, decohere_pureMap]
  ext ρ a b
  have ha : a = b := Subsingleton.elim _ _
  subst ha
  rw [CPMap.smulNNReal_toLinearMap, CPMap.smulNNReal_toLinearMap, LinearMap.smul_apply,
    LinearMap.smul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, waveMap_apply, ↓reduceIte, Fintype.sum_unique,
    CPMap.id_apply, entrywiseNormSq_apply, pow_zero, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  have hgs : ∀ u v : QubitBasis 0, gSpiderMat 0 0 α u v = 1 + Complex.exp (Complex.I * α) := by
    intro u v
    rw [gSpiderMat_apply]
    have h0 : u = 0 ∧ v = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have h1 : u = (fun _ ↦ 1) ∧ v = (fun _ ↦ 1) := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    simp only [eq_true h0, eq_true h1, ↓reduceIte]
  have hρ : ∀ u : QubitBasis 0, ρ u u = ρ a a := fun u ↦ by
    congr 1 <;> exact Subsingleton.elim _ _
  rw [hgs, hρ]
  have hcos : Complex.exp (Complex.I * α) = Real.cos α + Real.sin α * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hnorm : ‖(1 : ℂ) + Complex.exp (Complex.I * α)‖ ^ 2 = 2 * (1 + Real.cos α) := by
    rw [hcos, Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 + (Real.cos α + Real.sin α * Complex.I : ℂ)).re = 1 + Real.cos α := by
      rw [Complex.add_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (1 + (Real.cos α + Real.sin α * Complex.I : ℂ)).im = Real.sin α := by
      rw [Complex.add_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, him]
    nlinarith [Real.sin_sq_add_cos_sq α]
  rw [hnorm]
  have hs : (s : ℝ) = 1 + Real.cos α := rfl
  rw [hs]
  push_cast
  ring

theorem decohere_interp_scalar (s : ℝ≥0) :
    decohere (scalar s).interp = CPMap.smulNNReal s (CPMap.id 0) := by
  rw [interp_scalar, decohere_smulNNReal]
  congr 1
  simp [decohere_eq, decoherenceMap_zero, CPMap.comp_id]

/-- Decohered Hadamard gate equals `(1/2) · ⟦all-ones⟧` = decohered `gSpider 0 1 0 ∘ gSpider 1 0 0`
(`main.tex:273-277`). -/
theorem decohere_interp_had :
    decohere had.interp =
      CPMap.smulNNReal (1 / 2)
        (waveMap (Matrix.of fun (_ _ : QubitBasis 1) ↦ (1 : ℝ≥0))) ∧
    decohere had.interp = decohere (seq (gSpider 1 0 0) (gSpider 0 1 0)).interp := by
  have h1 : decohere had.interp =
      CPMap.smulNNReal (1 / 2) (waveMap (Matrix.of fun (_ _ : QubitBasis 1) ↦ (1 : ℝ≥0))) := by
    rw [interp_had, decohere_pureMap, ← waveMap_smulNNReal]
    congr 1
    ext x y
    simp only [entrywiseNormSq_apply, hadMat_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, mul_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg, norm_one, one_pow]
    rw [abs_of_nonneg (by positivity), one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hcomp : (seq (gSpider 1 0 0) (gSpider 0 1 0)).interp =
      CPMap.smulNNReal (1 / 2) (pureMap (Matrix.of fun (_ _ : QubitBasis 1) ↦ (1 : ℂ))) := by
    simp only [interp_seq, interp_gSpider, pow_zero, pow_one,
      div_self (by norm_num : (2 : ℝ≥0) ≠ 0), CPMap.smulNNReal_one, CPMap.smulNNReal_comp,
      ← pureMap_mul]
    congr 2
    ext x y
    simp only [Matrix.mul_apply, gSpiderMat_apply, Matrix.of_apply, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Fintype.sum_unique]
    have h_g : ∀ (d : QubitBasis 0) (u : QubitBasis 1),
        ((if u = 0 ∧ d = 0 then (1 : ℂ) else 0) +
         if u = (fun _ ↦ 1) ∧ d = (fun _ ↦ 1) then 1 else 0) = 1 ∧
        ((if d = 0 ∧ u = 0 then (1 : ℂ) else 0) +
         if d = (fun _ ↦ 1) ∧ u = (fun _ ↦ 1) then 1 else 0) = 1 := by
      intro d u
      have hd0 : d = 0 := Subsingleton.elim _ _
      have hd1 : d = (fun _ ↦ 1) := Subsingleton.elim _ _
      have hu01 : (u = 0 ∨ u = (fun _ ↦ 1)) ∧ ¬(u = 0 ∧ u = (fun _ ↦ 1)) := by
        refine ⟨?_, fun ⟨h1, h2⟩ ↦ zero_ne_one (congr_fun (h1.symm.trans h2) 0)⟩
        rcases zmod2_eq_zero_or_one (u 0) with h | h
        · left; funext i; fin_cases i; exact h
        · right; funext i; fin_cases i; exact h
      constructor
      · by_cases h1 : u = 0 ∧ d = 0
        · have h2 : ¬(u = (fun _ ↦ 1) ∧ d = (fun _ ↦ 1)) := fun h2 ↦ hu01.2 ⟨h1.1, h2.1⟩
          simp only [eq_true h1, eq_false h2, ↓reduceIte, add_zero]
        · have h2 : u = (fun _ ↦ 1) ∧ d = (fun _ ↦ 1) := by
            rcases hu01.1 with h | h
            · exact (h1 ⟨h, hd0⟩).elim
            · exact ⟨h, hd1⟩
          simp only [eq_false h1, eq_true h2, ↓reduceIte, zero_add]
      · by_cases h1 : d = 0 ∧ u = 0
        · have h2 : ¬(d = (fun _ ↦ 1) ∧ u = (fun _ ↦ 1)) := fun h2 ↦ hu01.2 ⟨h1.2, h2.2⟩
          simp only [eq_true h1, eq_false h2, ↓reduceIte, add_zero]
        · have h2 : d = (fun _ ↦ 1) ∧ u = (fun _ ↦ 1) := by
            rcases hu01.1 with h | h
            · exact (h1 ⟨hd0, h⟩).elim
            · exact ⟨hd1, h⟩
          simp only [eq_false h1, eq_true h2, ↓reduceIte, zero_add]
    rw [(h_g _ x).1, (h_g _ y).2, mul_one]
  rw [hcomp, decohere_smulNNReal, decohere_pureMap]
  congr 2
  ext x y
  simp [entrywiseNormSq_apply]

/-- Decohered discard equals decohered `gSpider 1 0 0` (`main.tex:277-279`). -/
theorem decohere_interp_disc :
    decohere disc.interp =
      waveMap (Matrix.of fun (_ : QubitBasis 0) (_ : QubitBasis 1) ↦ (1 : ℝ≥0)) ∧
    decohere disc.interp = decohere (gSpider 1 0 0).interp := by
  have h1 : decohere disc.interp =
      waveMap (Matrix.of fun (_ : QubitBasis 0) (_ : QubitBasis 1) ↦ (1 : ℝ≥0)) := by
    ext ρ a b
    have ha : a = b := by funext i; exact Fin.elim0 i
    subst ha
    simp only [interp_disc, decohere_eq, CPMap.comp_apply, decoherenceMap_apply, ↓reduceIte,
      discardMap_apply, Matrix.trace, Matrix.diag_apply, waveMap_apply, Matrix.of_apply,
      NNReal.coe_one, Complex.ofReal_one, one_mul]
  refine ⟨h1, ?_⟩
  rw [h1, interp_gSpider, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0), CPMap.smulNNReal_one,
    decohere_pureMap]
  congr 1
  ext x y
  have hx0 : x = 0 := Subsingleton.elim _ _
  have hx1 : x = (fun _ ↦ 1) := Subsingleton.elim _ _
  have hy0 : y = 0 ↔ y 0 = 0 :=
    ⟨fun h ↦ congr_fun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩
  have hy1 : y = (fun _ ↦ 1) ↔ y 0 = 1 :=
    ⟨fun h ↦ congr_fun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩
  have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
  simp only [entrywiseNormSq_apply, gSpiderMat_apply, Matrix.of_apply, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, NNReal.coe_one]
  rcases zmod2_eq_zero_or_one (y 0) with hy | hy
  · have hy0' : y = 0 := hy0.mpr hy
    simp [hx0, hy0', h01]
  · have hy1' : y = (fun _ ↦ 1) := hy1.mpr hy
    simp [hx1, hy1', h01.symm]

/-- Decohered red spider with phase `α` yields the probabilistic red spider with parameter
`p = (1 - cos α) / 2 ∈ [0, 1]` (`main.tex:279-285`). -/
theorem decohere_interp_rSpider (n m : ℕ) (α : ℝ) :
    let p : ℝ≥0 := ⟨(1 - Real.cos α) / 2, by linarith [Real.cos_le_one α]⟩
    let q : ℝ≥0 := ⟨(1 + Real.cos α) / 2, by linarith [Real.neg_one_le_cos α]⟩
    decohere (rSpider n m α).interp =
      CPMap.smulNNReal ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m)
        (waveMap (Matrix.of fun (x : QubitBasis m) (y : QubitBasis n) ↦
          if parityZMod x + parityZMod y = 0 then q else p)) := by
  intro p q
  rw [interp_rSpider, decohere_smulNNReal, decohere_pureMap]
  congr 2
  ext x y
  simp only [entrywiseNormSq_apply, rSpiderMat_apply, Matrix.of_apply]
  have hcos : Complex.exp (Complex.I * α) = Real.cos α + Real.sin α * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rcases zmod2_eq_zero_or_one (parityZMod x + parityZMod y) with hpar | hpar
  · simp only [hpar, ZMod.val_zero, pow_zero, one_mul, ↓reduceIte]
    rw [hcos, Complex.sq_norm, Complex.normSq_div, Complex.normSq_ofNat]
    have hre : (1 + (Real.cos α + Real.sin α * Complex.I : ℂ)).re = 1 + Real.cos α := by
      rw [Complex.add_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (1 + (Real.cos α + Real.sin α * Complex.I : ℂ)).im = Real.sin α := by
      rw [Complex.add_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.normSq_apply, hre, him]
    change ((1 + Real.cos α) * (1 + Real.cos α) + Real.sin α * Real.sin α) / (2 * 2) =
      (1 + Real.cos α) / 2
    nlinarith [Real.sin_sq_add_cos_sq α]
  · simp only [hpar, ZMod.val_one, pow_one, neg_mul, one_mul, one_ne_zero, ↓reduceIte]
    rw [hcos, Complex.sq_norm, Complex.normSq_div, Complex.normSq_ofNat]
    have hre : (1 + -(Real.cos α + Real.sin α * Complex.I : ℂ)).re = 1 - Real.cos α := by
      rw [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (1 + -(Real.cos α + Real.sin α * Complex.I : ℂ)).im = -Real.sin α := by
      rw [Complex.add_im, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.normSq_apply, hre, him]
    change ((1 - Real.cos α) * (1 - Real.cos α) + -Real.sin α * -Real.sin α) / (2 * 2) =
      (1 - Real.cos α) / 2
    nlinarith [Real.sin_sq_add_cos_sq α]

end DiscardZX

end Papers.arxiv_2508_04296
