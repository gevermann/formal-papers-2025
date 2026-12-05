module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nges Brian Njungle, Michel A. Kinsy,
   "Activate Me!: Designing Efficient Activation Functions for Privacy-Preserving Machine
   Learning with Fully Homomorphic Encryption", arXiv:2508.11575,
   https://arxiv.org/abs/2508.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.SIS.Module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Geometry.Neuromanifold.Activation

/-!
# Core Definitions for FHE-Compatible Activation Functions

Core mathematical definitions and interfaces for Njungle and Kinsy,
*Activate Me!: Designing Efficient Activation Functions for Privacy-Preserving Machine Learning
with Fully Homomorphic Encryption* (`arXiv:2508.11575`).

## Main definitions

* `Papers.arxiv_2508_11575.LWERelation` and `RLWERelation`: Section 3.2 Equation (1)
  (`main.tex:173-175`) and its Ring-LWE specialization via `Cslib.Crypto.LWE` and
  `Cslib.Crypto.ModuleLWE`.
* `squareAct`, `squareLayer`, `relu`, `reluLayer`: Section 4.1 Equation (2) (`main.tex:205`)
  and Section 4.2 Equation (3) (`main.tex:240`), reusing `TauCeti.Neuromanifold.powerActivation`
  and `TauCeti.Neuromanifold.reluActivation`.
* `chebyshevExtremum`, `chebyshevRoot`, `scaleInput`, `scaledReluTarget`, `algo2LiteralExact`,
  `algo2RepairedExact`, `chebyshevReluPoly`, `scaledChebyshevReluPoly`: Section 4.2.1 Equations
  (4)–(8) and Algorithm 2 (`main.tex:249-291`).
* `CKKSScheme`, `CKKSScheme.ApproxCorrect`, `ckksSquare`, `evalChebyshevT`, `ckksChebyshevReLU`:
  SIMD approximate homomorphic encryption with multiplicative-depth tracking for Algorithms 1
  and 2 (`main.tex:212-224, 271-291`).
* `SchemeSwitchEnv`, `SchemeSwitchEnv.CompareApproxCorrect`, `ltIndicator`, `leIndicator`,
  `schemeSwitchReLU`: CKKS–TFHE scheme-switching interface and Algorithm 3 (`main.tex:313-329`).
-/

public section

namespace Papers.arxiv_2508_11575

open Polynomial
open scoped NNReal

/-! ### Section 3.2: LWE and Ring-LWE Background -/

/-- The Learning with Errors (LWE) linear equation `A *ᵥ s + e = b` over `ZMod q`
(Section 3.2, Equation (1), `main.tex:173-175`). -/
def LWERelation {m n q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e b : Fin m → ZMod q) : Prop :=
  Matrix.mulVec A s + e = b

/-- Characterization of `LWERelation` in terms of `Cslib.Crypto.LWE.publicMatrix` and
`Cslib.Crypto.LWE.augmentedMatrix` when `q = 2 ^ w`. -/
theorem lweRelation_iff_publicMatrix_eq {m n w : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (s : Fin n → ZMod (2 ^ w)) (e b : Fin m → ZMod (2 ^ w)) :
    LWERelation A s e b ↔
      Cslib.Crypto.LWE.publicMatrix A s e = Cslib.Crypto.LWE.augmentedMatrix A b := by
  rw [Cslib.Crypto.LWE.publicMatrix_eq_augmentedMatrix, Cslib.Crypto.LWE.augmentedMatrix_inj]
  simp [LWERelation]

/-- Ring-LWE (Section 3.2, `main.tex:171, 178`) realized as the rank-1 specialization
(`d = 1`) of `Cslib.Crypto.ModuleLWE.sample` over `ZMod q[X] / (X^n + 1)`. -/
def RLWERelation {m n q : ℕ}
    (A : Matrix (Fin m) (Fin 1) (Fin n → ZMod q))
    (s : Fin 1 → Fin n → ZMod q) (e b : Fin m → Fin n → ZMod q) : Prop :=
  Cslib.Crypto.ModuleLWE.sample A s e = b

/-- Flattening a Ring-LWE relation recovers an instance of the standard LWE equation (1)
via `Cslib.Crypto.ModuleLWE.flattenPolyVec_sample`. -/
theorem rlweRelation_implies_lweRelation {m n q : ℕ}
    {A : Matrix (Fin m) (Fin 1) (Fin n → ZMod q)}
    {s : Fin 1 → Fin n → ZMod q} {e b : Fin m → Fin n → ZMod q}
    (h : RLWERelation A s e b) :
    LWERelation (Cslib.Crypto.expandModuleMatrix A)
      (Cslib.Crypto.flattenPolyVec s)
      (Cslib.Crypto.flattenPolyVec e)
      (Cslib.Crypto.flattenPolyVec b) := by
  unfold LWERelation
  rw [← Cslib.Crypto.ModuleLWE.flattenPolyVec_sample, h]

/-! ### Section 4.1 & 4.2: Square and ReLU Activation Functions -/

/-- The scalar square activation function `f(x) = x^2`
(Section 4.1, Equation (2), `main.tex:205`). -/
def squareAct (x : ℝ) : ℝ := x ^ 2

/-- Coordinatewise square activation layer, reusing `TauCeti.Neuromanifold.powerActivation 2`. -/
abbrev squareLayer (ι : Type*) : PUnit → (ι → ℝ) → (ι → ℝ) :=
  TauCeti.Neuromanifold.powerActivation 2

/-- Each coordinate of `squareLayer` applies `squareAct`. -/
theorem squareLayer_apply {ι : Type*} (p : PUnit) (x : ι → ℝ) (i : ι) :
    squareLayer ι p x i = squareAct (x i) := by
  dsimp only [squareLayer]
  rw [TauCeti.Neuromanifold.powerActivation_apply]
  rfl

/-- The scalar Rectified Linear Unit (ReLU) activation function `f(x) = max(0, x)`
(Section 4.2, Equation (3), `main.tex:240`). -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Coordinatewise ReLU activation layer, reusing `TauCeti.Neuromanifold.reluActivation`. -/
abbrev reluLayer (ι : Type*) : PUnit → (ι → ℝ) → (ι → ℝ) :=
  TauCeti.Neuromanifold.reluActivation

/-- Each coordinate of `reluLayer` applies `relu`. -/
theorem reluLayer_apply {ι : Type*} (p : PUnit) (x : ι → ℝ) (i : ι) :
    reluLayer ι p x i = relu (x i) := by
  dsimp only [reluLayer]
  rw [TauCeti.Neuromanifold.reluActivation_apply]
  rfl

/-! ### Section 4.2.1: Chebyshev Polynomials, Scaling, and Approximation of ReLU -/

/-- The formula `cos(k * π / n)` written in Section 4.2.1 Equation (7) (`main.tex:257`).
As proved in `ChebyshevReLU.lean`, these points are extrema of `T_n` rather than roots. -/
noncomputable def chebyshevExtremum (n k : ℕ) : ℝ :=
  Real.cos (k * Real.pi / n)

/-- The true `k`-th root `cos((2k + 1) * π / (2n))` (`0 ≤ k < n`) of the `n`-th Chebyshev
polynomial `T_n` of the first kind, repairing Equation (7) (`main.tex:257`). -/
noncomputable def chebyshevRoot (n k : ℕ) : ℝ :=
  Real.cos ((2 * k + 1) * Real.pi / (2 * n))

/-- Input normalization `x_s = (1 / β) * x` mapping `[-β, β]` into `[-1, 1]`
(Section 4.2.1, Equation (8), `main.tex:265`). -/
noncomputable def scaleInput (β x : ℝ) : ℝ :=
  (1 / β) * x

/-- Scaled piecewise-linear target function defined in Algorithm 2 line 6 (`main.tex:285`):
`f(z) = 0` if `z < 0`, and `β * z` otherwise. -/
noncomputable def scaledReluTarget (β z : ℝ) : ℝ :=
  if z < 0 then 0 else β * z

/-- Literal exact-arithmetic evaluation of Algorithm 2 (`main.tex:281-285`), which multiplies by
`β` when `β > 1` before applying `scaledReluTarget β`. -/
noncomputable def algo2LiteralExact (β x : ℝ) : ℝ :=
  scaledReluTarget β (if 1 < β then β * x else x)

/-- Repaired exact-arithmetic evaluation of Algorithm 2 using Equation (8) normalization
`v = (1 / β) * x` when `β > 1` (`main.tex:265, 281-285`). -/
noncomputable def algo2RepairedExact (β x : ℝ) : ℝ :=
  scaledReluTarget β (if 1 < β then scaleInput β x else x)

/-- The `k`-th even Chebyshev expansion coefficient `2 * (-1)^(k + 1) / (π * (4k^2 - 1))`
(`k ≥ 1`) of `relu` on `[-1, 1]`. -/
noncomputable def chebyshevReluEvenCoeff (k : ℕ) : ℝ :=
  2 * (-1 : ℝ) ^ (k + 1) / (Real.pi * (4 * (k : ℝ) ^ 2 - 1))

/-- Degree-`D` Chebyshev polynomial truncation approximating `relu` on `[-1, 1]`:
`1/π` for `D = 0`, and `1/π + (1/2) T_1(x) + ∑_{k=1}^{D/2} chebyshevReluEvenCoeff k * T_{2k}(x)`
for `D ≥ 1`. -/
noncomputable def chebyshevReluPoly (D : ℕ) : Polynomial ℝ :=
  if D = 0 then
    Polynomial.C (1 / Real.pi)
  else
    Polynomial.C (1 / Real.pi) +
      Polynomial.C ((1 : ℝ) / 2) * Polynomial.Chebyshev.T ℝ 1 +
      ∑ k ∈ Finset.Icc 1 (D / 2),
        Polynomial.C (chebyshevReluEvenCoeff k) * Polynomial.Chebyshev.T ℝ (2 * k : ℕ)

/-- Degree-`D` Chebyshev polynomial approximating `scaledReluTarget β` on `[-1, 1]`,
matching `ChebyshevFunction(f(z), v, D)` in Algorithm 2 line 7 (`main.tex:287`). -/
noncomputable def scaledChebyshevReluPoly (β : ℝ) (D : ℕ) : Polynomial ℝ :=
  Polynomial.C β * chebyshevReluPoly D

/-! ### Section 4.1–4.3: CKKS Approximate SIMD Scheme and Scheme Switching -/

/-- A CKKS-style SIMD approximate homomorphic encryption scheme over `d` real slots
with explicit multiplicative-depth tracking (Sections 3.2 and 4, `main.tex:178-179, 212-329`). -/
structure CKKSScheme (d : ℕ) where
  /-- Type of slot-packed ciphertexts. -/
  Ciphertext : Type*
  /-- Encrypt a vector of `d` real numbers into a fresh ciphertext. -/
  encrypt : (Fin d → ℝ) → Ciphertext
  /-- Decrypt a ciphertext to a vector of `d` real numbers. -/
  decrypt : Ciphertext → (Fin d → ℝ)
  /-- Consumed multiplicative depth of a ciphertext. -/
  mulDepth : Ciphertext → ℕ
  /-- Homomorphic slotwise ciphertext-ciphertext addition. -/
  add : Ciphertext → Ciphertext → Ciphertext
  /-- Homomorphic slotwise ciphertext-ciphertext subtraction. -/
  sub : Ciphertext → Ciphertext → Ciphertext
  /-- Homomorphic slotwise ciphertext-ciphertext multiplication. -/
  mul : Ciphertext → Ciphertext → Ciphertext
  /-- Homomorphic slotwise plaintext-ciphertext addition `p + c`. -/
  addPlain : (Fin d → ℝ) → Ciphertext → Ciphertext
  /-- Homomorphic slotwise plaintext-ciphertext subtraction `p - c`. -/
  subPlain : (Fin d → ℝ) → Ciphertext → Ciphertext
  /-- Homomorphic slotwise plaintext-ciphertext multiplication `p * c`. -/
  mulPlain : (Fin d → ℝ) → Ciphertext → Ciphertext

namespace CKKSScheme

/-- Approximate homomorphic correctness and multiplicative-depth semantics for `CKKSScheme d`
with nonnegative slotwise error bounds for each primitive operation. -/
structure ApproxCorrect {d : ℕ} (S : CKKSScheme d)
    (εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain : ℝ≥0) : Prop where
  /-- Fresh encryption approximates the plaintext vector within `εEnc`. -/
  decrypt_encrypt : ∀ (x : Fin d → ℝ) (i : Fin d),
    |S.decrypt (S.encrypt x) i - x i| ≤ εEnc
  /-- Homomorphic addition approximates slotwise sum within `εAdd`. -/
  decrypt_add : ∀ (c₁ c₂ : S.Ciphertext) (i : Fin d),
    |S.decrypt (S.add c₁ c₂) i - (S.decrypt c₁ i + S.decrypt c₂ i)| ≤ εAdd
  /-- Homomorphic subtraction approximates slotwise difference within `εSub`. -/
  decrypt_sub : ∀ (c₁ c₂ : S.Ciphertext) (i : Fin d),
    |S.decrypt (S.sub c₁ c₂) i - (S.decrypt c₁ i - S.decrypt c₂ i)| ≤ εSub
  /-- Homomorphic multiplication approximates slotwise product within `εMul`. -/
  decrypt_mul : ∀ (c₁ c₂ : S.Ciphertext) (i : Fin d),
    |S.decrypt (S.mul c₁ c₂) i - S.decrypt c₁ i * S.decrypt c₂ i| ≤ εMul
  /-- Plaintext-ciphertext addition approximates `p + dec c` within `εAddPlain`. -/
  decrypt_addPlain : ∀ (p : Fin d → ℝ) (c : S.Ciphertext) (i : Fin d),
    |S.decrypt (S.addPlain p c) i - (p i + S.decrypt c i)| ≤ εAddPlain
  /-- Plaintext-ciphertext subtraction approximates `p - dec c` within `εSubPlain`. -/
  decrypt_subPlain : ∀ (p : Fin d → ℝ) (c : S.Ciphertext) (i : Fin d),
    |S.decrypt (S.subPlain p c) i - (p i - S.decrypt c i)| ≤ εSubPlain
  /-- Plaintext-ciphertext multiplication approximates `p * dec c` within `εMulPlain`. -/
  decrypt_mulPlain : ∀ (p : Fin d → ℝ) (c : S.Ciphertext) (i : Fin d),
    |S.decrypt (S.mulPlain p c) i - p i * S.decrypt c i| ≤ εMulPlain
  /-- Fresh ciphertexts have multiplicative depth `0`. -/
  depth_encrypt : ∀ (x : Fin d → ℝ), S.mulDepth (S.encrypt x) = 0
  /-- Ciphertext-ciphertext addition preserves the maximum multiplicative depth. -/
  depth_add : ∀ (c₁ c₂ : S.Ciphertext),
    S.mulDepth (S.add c₁ c₂) = max (S.mulDepth c₁) (S.mulDepth c₂)
  /-- Ciphertext-ciphertext subtraction preserves the maximum multiplicative depth. -/
  depth_sub : ∀ (c₁ c₂ : S.Ciphertext),
    S.mulDepth (S.sub c₁ c₂) = max (S.mulDepth c₁) (S.mulDepth c₂)
  /-- Ciphertext-ciphertext multiplication consumes one multiplicative level. -/
  depth_mul : ∀ (c₁ c₂ : S.Ciphertext),
    S.mulDepth (S.mul c₁ c₂) = max (S.mulDepth c₁) (S.mulDepth c₂) + 1
  /-- Plaintext-ciphertext addition consumes zero multiplicative levels. -/
  depth_addPlain : ∀ (p : Fin d → ℝ) (c : S.Ciphertext),
    S.mulDepth (S.addPlain p c) = S.mulDepth c
  /-- Plaintext-ciphertext subtraction consumes zero multiplicative levels. -/
  depth_subPlain : ∀ (p : Fin d → ℝ) (c : S.Ciphertext),
    S.mulDepth (S.subPlain p c) = S.mulDepth c
  /-- Plaintext-ciphertext multiplication consumes one multiplicative level (rescaling). -/
  depth_mulPlain : ∀ (p : Fin d → ℝ) (c : S.Ciphertext),
    S.mulDepth (S.mulPlain p c) = S.mulDepth c + 1

end CKKSScheme

/-- Algorithm 1 (`\label{algo:square}`, `main.tex:212-224`): homomorphic square activation
`y ← CKKSmultiply(x, x)`. -/
def ckksSquare {d : ℕ} (S : CKKSScheme d) (x : S.Ciphertext) : S.Ciphertext :=
  S.mul x x

/-- Logarithmic-depth homomorphic evaluation of the Chebyshev basis polynomial `T_k(c)`
using the doubling identities `T_{2m}(x) = 2 T_m(x)^2 - 1` and
`T_{2m+1}(x) = 2 T_m(x) T_{m+1}(x) - x`. -/
def evalChebyshevT {d : ℕ} (S : CKKSScheme d) : ℕ → S.Ciphertext → S.Ciphertext
  | 0, _ => S.encrypt (fun _ => 1)
  | 1, c => c
  | n + 2, c =>
    let k := n + 2
    if k % 2 = 0 then
      let tm := evalChebyshevT S (k / 2) c
      let sq := S.mul tm tm
      S.addPlain (fun _ => -1) (S.add sq sq)
    else
      let tm := evalChebyshevT S (k / 2) c
      let tm1 := evalChebyshevT S (k / 2 + 1) c
      let pr := S.mul tm tm1
      S.sub (S.add pr pr) c
termination_by n => n
decreasing_by all_goals omega

/-- Homomorphic evaluation of the degree-`D` scaled Chebyshev polynomial
`scaledChebyshevReluPoly β D` on a CKKS ciphertext `v` using `evalChebyshevT`. -/
noncomputable def ckksEvalChebyshevReluPoly {d : ℕ} (S : CKKSScheme d)
    (β : ℝ) (D : ℕ) (v : S.Ciphertext) : S.Ciphertext :=
  if D = 0 then
    S.encrypt (fun _ => β / Real.pi)
  else
    let linear := S.addPlain (fun _ => β / Real.pi) (S.mulPlain (fun _ => β / 2) v)
    (List.range (D / 2)).foldl
      (fun acc j =>
        let k := j + 1
        let tk := evalChebyshevT S (2 * k) v
        let term := S.mulPlain (fun _ => β * chebyshevReluEvenCoeff k) tk
        S.add acc term)
      linear

/-- Repaired Algorithm 2 (`\label{alg:secure_relu}`, `main.tex:271-291`): scales `x` by `1 / β`
when `β > 1` (per Equation (8)) and evaluates the degree-`D` Chebyshev approximation of
`f(z) = β * ReLU(z)` in CKKS. -/
noncomputable def ckksChebyshevReLU {d : ℕ} (S : CKKSScheme d)
    (β : ℝ) (D : ℕ) (x : S.Ciphertext) : S.Ciphertext :=
  let v := if 1 < β then S.mulPlain (fun _ => 1 / β) x else x
  ckksEvalChebyshevReluPoly S β D v

/-- Strict comparison indicator returning `1` when `a < b` and `0` otherwise. -/
noncomputable def ltIndicator (a b : ℝ) : ℝ :=
  if a < b then 1 else 0

/-- Non-strict comparison indicator returning `1` when `a ≤ b` and `0` otherwise. -/
noncomputable def leIndicator (a b : ℝ) : ℝ :=
  if a ≤ b then 1 else 0

/-- A CKKS–TFHE scheme-switching environment supporting conversion from CKKS ciphertexts to TFHE
ciphertexts and slotwise TFHE comparison returning a CKKS mask ciphertext
(Section 4.3, Algorithm 3, `main.tex:313-329`). -/
structure SchemeSwitchEnv (d : ℕ) where
  /-- Underlying CKKS approximate SIMD scheme. -/
  ckks : CKKSScheme d
  /-- Type of TFHE ciphertexts holding `d` switched slots. -/
  TfheCiphertext : Type*
  /-- `CKKSSwitchToTFHEW`: switch a CKKS ciphertext into TFHE. -/
  ckksToTfhe : ckks.Ciphertext → TfheCiphertext
  /-- `TFHECompare`: compare two TFHE ciphertexts slotwise and switch the comparison bitmask
  back to a CKKS ciphertext. -/
  tfheCompare : TfheCiphertext → TfheCiphertext → ckks.Ciphertext

namespace SchemeSwitchEnv

/-- Approximate comparison correctness for a CKKS–TFHE scheme-switching environment with
comparison deadzone tolerance `τ` and post-switch CKKS error bound `εComp`:
- When `|dec c₁ i - dec c₂ i| ≥ τ`, the comparison bit agrees with `ltIndicator` within `εComp`.
- Inside the switching deadzone `|dec c₁ i - dec c₂ i| < τ`, the comparison output still lies
  within `εComp` of a valid binary bit `0` or `1`.
- The comparison output returned from TFHE is fresh (`mulDepth = 0`). -/
structure CompareApproxCorrect {d : ℕ} (E : SchemeSwitchEnv d) (τ εComp : ℝ≥0) : Prop where
  /-- Outside the switching margin `τ`, `tfheCompare` approximates `ltIndicator` within `εComp`. -/
  decrypt_compare_far : ∀ (c₁ c₂ : E.ckks.Ciphertext) (i : Fin d),
    (τ : ℝ) ≤ |E.ckks.decrypt c₁ i - E.ckks.decrypt c₂ i| →
      |E.ckks.decrypt (E.tfheCompare (E.ckksToTfhe c₁) (E.ckksToTfhe c₂)) i -
        ltIndicator (E.ckks.decrypt c₁ i) (E.ckks.decrypt c₂ i)| ≤ εComp
  /-- For all inputs (including within `τ`), the returned comparison slot approximates some
  binary bit `0` or `1` within `εComp`. -/
  decrypt_compare_bit : ∀ (c₁ c₂ : E.ckks.Ciphertext) (i : Fin d),
    ∃ b : Bool,
      |E.ckks.decrypt (E.tfheCompare (E.ckksToTfhe c₁) (E.ckksToTfhe c₂)) i -
        (if b then (1 : ℝ) else 0)| ≤ εComp
  /-- Freshly switched comparison ciphertexts from TFHE have multiplicative depth `0`. -/
  depth_compare : ∀ (c₁ c₂ : E.ckks.Ciphertext),
    E.ckks.mulDepth (E.tfheCompare (E.ckksToTfhe c₁) (E.ckksToTfhe c₂)) = 0

end SchemeSwitchEnv

/-- Algorithm 3 (`\label{algo:schemeswitch_relu}`, `main.tex:313-329`): Secure Scheme-Switching
ReLU Algorithm. Converts `cEnc` and `cSec` to TFHE, computes `cComp ← TFHECompare`, forms
`cSign ← CKKSSubtract(mask_1, cComp)`, and returns `CKKSMultiply(cSign, cEnc)`. -/
def schemeSwitchReLU {d : ℕ} (E : SchemeSwitchEnv d)
    (cEnc cSec : E.ckks.Ciphertext) : E.ckks.Ciphertext :=
  let tcEnc := E.ckksToTfhe cEnc
  let tcSec := E.ckksToTfhe cSec
  let cComp := E.tfheCompare tcEnc tcSec
  let mask : Fin d → ℝ := fun _ => 1
  let cSign := E.ckks.subPlain mask cComp
  E.ckks.mul cSign cEnc

/-! ### Basic Semantic API Lemmas -/

/-- Exact evaluation formula for `squareAct`. -/
theorem squareAct_eq (x : ℝ) : squareAct x = x ^ 2 := by rfl

/-- Exact evaluation formula for `relu`. -/
theorem relu_eq_max (x : ℝ) : relu x = max 0 x := by rfl

/-- Exact evaluation formula for `chebyshevExtremum`. -/
theorem chebyshevExtremum_eq (n k : ℕ) :
    chebyshevExtremum n k = Real.cos (k * Real.pi / n) := by rfl

/-- Exact evaluation formula for `chebyshevRoot`. -/
theorem chebyshevRoot_eq (n k : ℕ) :
    chebyshevRoot n k = Real.cos ((2 * k + 1) * Real.pi / (2 * n)) := by rfl

/-- Exact evaluation formula for `scaleInput`. -/
theorem scaleInput_eq (β x : ℝ) : scaleInput β x = (1 / β) * x := by rfl

/-- `scaledReluTarget β z` equals `β * relu z` for all real `β` and `z`. -/
theorem scaledReluTarget_eq_mul_relu (β z : ℝ) :
    scaledReluTarget β z = β * relu z := by
  unfold scaledReluTarget relu
  split_ifs with h
  · rw [max_eq_left (le_of_lt h), mul_zero]
  · push Not at h
    rw [max_eq_right h]

/-- Base case `k = 0` of `evalChebyshevT`. -/
@[simp]
theorem evalChebyshevT_zero {d : ℕ} (S : CKKSScheme d) (c : S.Ciphertext) :
    evalChebyshevT S 0 c = S.encrypt (fun _ => 1) := by
  simp [evalChebyshevT]

/-- Base case `k = 1` of `evalChebyshevT`. -/
@[simp]
theorem evalChebyshevT_one {d : ℕ} (S : CKKSScheme d) (c : S.Ciphertext) :
    evalChebyshevT S 1 c = c := by
  simp [evalChebyshevT]

/-- Exact formula for `ckksSquare`. -/
theorem ckksSquare_eq {d : ℕ} (S : CKKSScheme d) (x : S.Ciphertext) :
    ckksSquare S x = S.mul x x := by rfl

/-- Exact formula for `schemeSwitchReLU`. -/
theorem schemeSwitchReLU_eq {d : ℕ} (E : SchemeSwitchEnv d)
    (cEnc cSec : E.ckks.Ciphertext) :
    schemeSwitchReLU E cEnc cSec =
      E.ckks.mul
        (E.ckks.subPlain (fun _ => 1)
          (E.tfheCompare (E.ckksToTfhe cEnc) (E.ckksToTfhe cSec)))
        cEnc := by rfl

/-- Exact formula for `ltIndicator`. -/
theorem ltIndicator_eq (a b : ℝ) : ltIndicator a b = if a < b then 1 else 0 := by rfl

/-- Exact formula for `leIndicator`. -/
theorem leIndicator_eq (a b : ℝ) : leIndicator a b = if a ≤ b then 1 else 0 := by rfl

/-- Exact formula for `algo2LiteralExact`. -/
theorem algo2LiteralExact_eq (β x : ℝ) :
    algo2LiteralExact β x = scaledReluTarget β (if 1 < β then β * x else x) := by rfl

/-- Exact formula for `algo2RepairedExact`. -/
theorem algo2RepairedExact_eq (β x : ℝ) :
    algo2RepairedExact β x = scaledReluTarget β (if 1 < β then scaleInput β x else x) := by rfl

/-- Exact formula for `chebyshevReluEvenCoeff`. -/
theorem chebyshevReluEvenCoeff_eq (k : ℕ) :
    chebyshevReluEvenCoeff k = 2 * (-1 : ℝ) ^ (k + 1) / (Real.pi * (4 * (k : ℝ) ^ 2 - 1)) := by
  rfl

/-- Exact formula for `chebyshevReluPoly` at `D = 0`. -/
@[simp]
theorem chebyshevReluPoly_zero : chebyshevReluPoly 0 = Polynomial.C (1 / Real.pi) := by
  simp [chebyshevReluPoly]

/-- Exact formula for `chebyshevReluPoly` at `D ≠ 0`. -/
theorem chebyshevReluPoly_of_ne_zero {D : ℕ} (hD : D ≠ 0) :
    chebyshevReluPoly D =
      Polynomial.C (1 / Real.pi) +
        Polynomial.C ((1 : ℝ) / 2) * Polynomial.Chebyshev.T ℝ 1 +
        ∑ k ∈ Finset.Icc 1 (D / 2),
          Polynomial.C (chebyshevReluEvenCoeff k) * Polynomial.Chebyshev.T ℝ (2 * k : ℕ) := by
  simp [chebyshevReluPoly, hD]

/-- Exact formula for `scaledChebyshevReluPoly`. -/
theorem scaledChebyshevReluPoly_eq (β : ℝ) (D : ℕ) :
    scaledChebyshevReluPoly β D = Polynomial.C β * chebyshevReluPoly D := by rfl

/-- Exact formula for `ckksChebyshevReLU`. -/
theorem ckksChebyshevReLU_eq {d : ℕ} (S : CKKSScheme d) (β : ℝ) (D : ℕ) (x : S.Ciphertext) :
    ckksChebyshevReLU S β D x =
      ckksEvalChebyshevReluPoly S β D (if 1 < β then S.mulPlain (fun _ => 1 / β) x else x) := by
  rfl

/-- Exact formula for `ckksEvalChebyshevReluPoly` at `D = 0`. -/
@[simp]
theorem ckksEvalChebyshevReluPoly_zero {d : ℕ} (S : CKKSScheme d) (β : ℝ) (v : S.Ciphertext) :
    ckksEvalChebyshevReluPoly S β 0 v = S.encrypt (fun _ => β / Real.pi) := by
  simp [ckksEvalChebyshevReluPoly]

/-- Exact formula for `ckksEvalChebyshevReluPoly` at `D ≠ 0`. -/
theorem ckksEvalChebyshevReluPoly_of_ne_zero {d : ℕ} (S : CKKSScheme d) (β : ℝ) {D : ℕ}
    (hD : D ≠ 0) (v : S.Ciphertext) :
    ckksEvalChebyshevReluPoly S β D v =
      (List.range (D / 2)).foldl
        (fun acc j =>
          let k := j + 1
          let tk := evalChebyshevT S (2 * k) v
          let term := S.mulPlain (fun _ => β * chebyshevReluEvenCoeff k) tk
          S.add acc term)
        (S.addPlain (fun _ => β / Real.pi) (S.mulPlain (fun _ => β / 2) v)) := by
  simp [ckksEvalChebyshevReluPoly, hD]

/-- Even step of `evalChebyshevT` for `m ≥ 1`. -/
theorem evalChebyshevT_two_mul {d : ℕ} (S : CKKSScheme d) {m : ℕ} (hm : 1 ≤ m)
    (c : S.Ciphertext) :
    evalChebyshevT S (2 * m) c =
      let tm := evalChebyshevT S m c
      let sq := S.mul tm tm
      S.addPlain (fun _ => -1) (S.add sq sq) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 2 := ⟨2 * m - 2, by omega⟩
  rw [hk, evalChebyshevT]
  have hmod : (k + 2) % 2 = 0 := by omega
  have hdiv : (k + 2) / 2 = m := by omega
  simp only [hmod, ↓reduceIte, hdiv]

/-- Odd step of `evalChebyshevT` for `m ≥ 1`. -/
theorem evalChebyshevT_two_mul_add_one {d : ℕ} (S : CKKSScheme d) {m : ℕ} (hm : 1 ≤ m)
    (c : S.Ciphertext) :
    evalChebyshevT S (2 * m + 1) c =
      let tm := evalChebyshevT S m c
      let tm1 := evalChebyshevT S (m + 1) c
      let pr := S.mul tm tm1
      S.sub (S.add pr pr) c := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m + 1 = k + 2 := ⟨2 * m - 1, by omega⟩
  rw [hk, evalChebyshevT]
  have hmod : (k + 2) % 2 ≠ 0 := by omega
  have hdiv : (k + 2) / 2 = m := by omega
  simp only [hmod, ↓reduceIte, hdiv]

end Papers.arxiv_2508_11575
