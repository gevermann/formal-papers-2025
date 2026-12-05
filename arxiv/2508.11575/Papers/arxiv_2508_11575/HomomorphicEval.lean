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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2508_11575.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_11575.Activations
import Papers.arxiv_2508_11575.ChebyshevReLU

/-!
# Homomorphic Evaluation, Multiplicative Depth, Error Bounds, and Concrete Witnesses

Formalizes the homomorphic evaluation guarantees for all three activation-function algorithms
in Section 4 of Njungle and Kinsy (`arXiv:2508.11575`):

* **Algorithm 1 (`algo:square`, `main.tex:212-224, 423`)**: homomorphic square activation
  consumes multiplicative depth `1` (`depth_ckksSquare`) and satisfies an explicit quadratic
  CKKS error bound (`decrypt_ckksSquare_approx`).
* **Algorithm 2 (`alg:secure_relu`, `main.tex:271-295`)**: logarithmic-depth Chebyshev
  doubling evaluation (`evalChebyshevT`) consumes depth `≤ depth c + Nat.clog 2 k`, giving
  total depth `≤ depth x + Nat.clog 2 D + 2` for `ckksChebyshevReLU` — in particular depth
  `≤ 8` on fresh ciphertexts at `D = 50` (`main.tex:295`) — together with exact homomorphic
  decryption matching `scaledChebyshevReluPoly β D` and uniform ReLU approximation error
  `≤ β / (π * (2 * (D / 2) + 1))`.
* **Algorithm 3 (`algo:schemeswitch_relu`, `main.tex:297-329`)**: CKKS–TFHE scheme-switching
  ReLU consumes multiplicative depth `1` (`depth_schemeSwitchReLU`, `main.tex:307`), works
  under both strict (`<`) and non-strict (`≤`) zero-threshold comparison, recovers general
  thresholding when `cSec` encrypts `t`, and satisfies a uniform approximate CKKS–TFHE error
  bound across all real inputs including the comparison deadzone
  (`decrypt_schemeSwitchReLU_approx`).
* **Concrete non-degenerate witnesses**: instantiates `CKKSScheme` and `SchemeSwitchEnv` on a
  secret-key noisy affine ciphertext space with discrete `ℤ`-quantized TFHE slots (`d = 4`,
  nonzero secret key, nonzero noise and quantization parameters), witnessing joint
  satisfiability of all hypotheses.
-/

public section

namespace Papers.arxiv_2508_11575

open Polynomial Polynomial.Chebyshev
open scoped NNReal

/-! ### Algorithm 1 (`algo:square`): Homomorphic Square Activation -/

/-- Algorithm 1 (`main.tex:212-224, 423`) consumes exactly one multiplicative level. -/
theorem depth_ckksSquare {d : ℕ} {S : CKKSScheme d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain : ℝ≥0}
    (hS : S.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (c : S.Ciphertext) :
    S.mulDepth (ckksSquare S c) = S.mulDepth c + 1 := by
  rw [ckksSquare_eq, hS.depth_mul, max_self]

/-- On a fresh ciphertext, Algorithm 1 has multiplicative depth `1` (`main.tex:423`). -/
theorem depth_ckksSquare_fresh {d : ℕ} {S : CKKSScheme d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain : ℝ≥0}
    (hS : S.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (x : Fin d → ℝ) :
    S.mulDepth (ckksSquare S (S.encrypt x)) = 1 := by
  rw [depth_ckksSquare hS, hS.depth_encrypt]

/-- Approximate CKKS error bound for Algorithm 1 (`algo:square`, `main.tex:212-224`):
if slot `i` of `c` approximates `x i` within `ε ≥ 0`, then `ckksSquare S c` approximates
`squareAct (x i)` within `2 * |x i| * ε + ε^2 + εMul`. -/
theorem decrypt_ckksSquare_approx {d : ℕ} {S : CKKSScheme d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain : ℝ≥0}
    (hS : S.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (c : S.Ciphertext) (x : Fin d → ℝ) (i : Fin d) {ε : ℝ}
    (hc : |S.decrypt c i - x i| ≤ ε) :
    |S.decrypt (ckksSquare S c) i - squareAct (x i)| ≤
      2 * |x i| * ε + ε ^ 2 + (εMul : ℝ) := by
  rw [ckksSquare_eq, squareAct_eq]
  have hmul := hS.decrypt_mul c c i
  set u := S.decrypt c i
  set δ := u - x i
  have hε_nonneg : 0 ≤ ε := (abs_nonneg δ).trans hc
  have hdecomp : S.decrypt (S.mul c c) i - x i ^ 2 =
      (S.decrypt (S.mul c c) i - u * u) + (2 * x i * δ + δ ^ 2) := by
    dsimp [δ]
    ring
  rw [hdecomp]
  have htri1 : |(S.decrypt (S.mul c c) i - u * u) + (2 * x i * δ + δ ^ 2)| ≤
      |S.decrypt (S.mul c c) i - u * u| + |2 * x i * δ + δ ^ 2| := abs_add_le _ _
  have htri2 : |2 * x i * δ + δ ^ 2| ≤ 2 * |x i| * |δ| + |δ| ^ 2 := by
    calc
      |2 * x i * δ + δ ^ 2| ≤ |2 * x i * δ| + |δ ^ 2| := abs_add_le _ _
      _ = 2 * |x i| * |δ| + |δ| ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_pow]
  have hsq : |δ| ^ 2 ≤ ε ^ 2 := by nlinarith [abs_nonneg δ]
  have hlin : 2 * |x i| * |δ| ≤ 2 * |x i| * ε := by
    have : 0 ≤ 2 * |x i| := by positivity
    nlinarith
  linarith

/-- Exact homomorphic correctness of Algorithm 1 when multiplication noise is zero. -/
theorem decrypt_ckksSquare_exact {d : ℕ} {S : CKKSScheme d}
    {εEnc εAdd εSub εAddPlain εSubPlain εMulPlain : ℝ≥0}
    (hS : S.ApproxCorrect εEnc εAdd εSub 0 εAddPlain εSubPlain εMulPlain)
    (c : S.Ciphertext) (i : Fin d) :
    S.decrypt (ckksSquare S c) i = squareAct (S.decrypt c i) := by
  have h := decrypt_ckksSquare_approx hS c (S.decrypt c) i (ε := 0) (by simp)
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, NNReal.coe_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-! ### Algorithm 2 (`alg:secure_relu`): Chebyshev Depth and Homomorphic Evaluation -/

/-- Helper arithmetic bound: `Nat.clog 2 m + 1 ≤ Nat.clog 2 (2 * m)` for `m ≥ 1`. -/
private lemma clog_two_add_one_le_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.clog 2 m + 1 ≤ Nat.clog 2 (2 * m) := by
  set j := Nat.clog 2 (2 * m)
  have hj_ge : 1 ≤ j := by
    have hlt : 1 < 2 * m := by omega
    have := Nat.clog_pos (by norm_num : 1 < 2) hlt
    omega
  have hpow : 2 * m ≤ 2 ^ j := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * m)
  have hpow' : 2 ^ j = 2 * 2 ^ (j - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel, pow_succ']
  have hm_le : m ≤ 2 ^ (j - 1) := by omega
  have hclog : Nat.clog 2 m ≤ j - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hm_le
  omega

/-- Helper arithmetic bound: `Nat.clog 2 (m + 1) + 1 ≤ Nat.clog 2 (2 * m + 1)` for `m ≥ 1`. -/
private lemma clog_two_succ_add_one_le_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.clog 2 (m + 1) + 1 ≤ Nat.clog 2 (2 * m + 1) := by
  set j := Nat.clog 2 (2 * m + 1)
  have hj_ge : 2 ≤ j := by
    by_contra hlt
    have hj1 : j ≤ 1 := by omega
    have hpow : 2 * m + 1 ≤ 2 ^ j := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * m + 1)
    have hpow2 : 2 ^ j ≤ 2 := by
      have : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj1
      simpa using this
    omega
  have hpow : 2 * m + 1 ≤ 2 ^ j := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * m + 1)
  have hpow' : 2 ^ j = 2 * 2 ^ (j - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel, pow_succ']
  have hm1_le : m + 1 ≤ 2 ^ (j - 1) := by omega
  have hclog : Nat.clog 2 (m + 1) ≤ j - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hm1_le
  omega

/-- Logarithmic multiplicative depth of `evalChebyshevT`: for every `k ≥ 1`,
`S.mulDepth (evalChebyshevT S k c) ≤ S.mulDepth c + Nat.clog 2 k`. -/
theorem depth_evalChebyshevT_le {d : ℕ} {S : CKKSScheme d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain : ℝ≥0}
    (hS : S.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (c : S.Ciphertext) :
    ∀ k : ℕ, 1 ≤ k → S.mulDepth (evalChebyshevT S k c) ≤ S.mulDepth c + Nat.clog 2 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp
    · by_cases heven : k % 2 = 0
      · set m := k / 2
        have hm1 : 1 ≤ m := by omega
        have hkm : k = 2 * m := by omega
        have hlt : m < k := by omega
        rw [hkm, evalChebyshevT_two_mul S hm1 c]
        dsimp only
        rw [hS.depth_addPlain, hS.depth_add, max_self, hS.depth_mul, max_self]
        have ihm := ih m hlt hm1
        have hclog := clog_two_add_one_le_two_mul hm1
        omega
      · set m := k / 2
        have hm1 : 1 ≤ m := by omega
        have hkm : k = 2 * m + 1 := by omega
        have hlt1 : m < k := by omega
        have hlt2 : m + 1 < k := by omega
        rw [hkm, evalChebyshevT_two_mul_add_one S hm1 c]
        dsimp only
        rw [hS.depth_sub, hS.depth_add, max_self, hS.depth_mul]
        have ihm := ih m hlt1 hm1
        have ihm1 := ih (m + 1) hlt2 (by omega)
        have hmono : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (by omega)
        have hclog := clog_two_succ_add_one_le_two_mul_add_one hm1
        omega

/-- Multiplicative depth of `ckksEvalChebyshevReluPoly` for degree `D ≥ 1` is at most
`S.mulDepth v + Nat.clog 2 D + 1`. -/
theorem depth_ckksEvalChebyshevReluPoly_le {d : ℕ} {S : CKKSScheme d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain : ℝ≥0}
    (hS : S.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (β : ℝ) {D : ℕ} (hD : 1 ≤ D) (v : S.Ciphertext) :
    S.mulDepth (ckksEvalChebyshevReluPoly S β D v) ≤ S.mulDepth v + Nat.clog 2 D + 1 := by
  have hDne : D ≠ 0 := by omega
  rw [ckksEvalChebyshevReluPoly_of_ne_zero S β hDne v]
  set B := S.mulDepth v + Nat.clog 2 D + 1
  have hfold : ∀ (l : List ℕ) (acc : S.Ciphertext),
      (∀ j ∈ l, 2 * (j + 1) ≤ D) →
      S.mulDepth acc ≤ B →
      S.mulDepth (l.foldl
        (fun acc j =>
          let k := j + 1
          let tk := evalChebyshevT S (2 * k) v
          let term := S.mulPlain (fun _ => β * chebyshevReluEvenCoeff k) tk
          S.add acc term)
        acc) ≤ B := by
    intro l
    induction l with
    | nil =>
      intro acc _ hacc
      exact hacc
    | cons j tl ih =>
      intro acc hmem hacc
      simp only [List.foldl_cons]
      refine ih _ (fun j' hj' => hmem j' (List.mem_cons_of_mem j hj')) ?_
      rw [hS.depth_add, hS.depth_mulPlain]
      refine max_le hacc ?_
      have hjD : 2 * (j + 1) ≤ D := hmem j List.mem_cons_self
      have htk := depth_evalChebyshevT_le hS v (2 * (j + 1)) (by omega)
      have hclog : Nat.clog 2 (2 * (j + 1)) ≤ Nat.clog 2 D := Nat.clog_mono_right 2 hjD
      omega
  refine hfold (List.range (D / 2)) _ ?_ ?_
  · intro j hj
    rw [List.mem_range] at hj
    omega
  · rw [hS.depth_addPlain, hS.depth_mulPlain]
    omega

/-- Multiplicative depth of repaired Algorithm 2 (`ckksChebyshevReLU`) for degree `D ≥ 1` is at
most `S.mulDepth x + Nat.clog 2 D + 2`. -/
theorem depth_ckksChebyshevReLU_le {d : ℕ} {S : CKKSScheme d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain : ℝ≥0}
    (hS : S.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (β : ℝ) {D : ℕ} (hD : 1 ≤ D) (x : S.Ciphertext) :
    S.mulDepth (ckksChebyshevReLU S β D x) ≤ S.mulDepth x + Nat.clog 2 D + 2 := by
  rw [ckksChebyshevReLU_eq]
  have h1 := depth_ckksEvalChebyshevReluPoly_le hS β hD
    (if 1 < β then S.mulPlain (fun _ => 1 / β) x else x)
  split_ifs at h1 ⊢
  · rw [hS.depth_mulPlain] at h1
    omega
  · omega

/-- At the paper's chosen Chebyshev degree `D = 50` (`main.tex:295`), `ckksChebyshevReLU` on a
fresh ciphertext consumes multiplicative depth at most `8` (`Nat.clog 2 50 + 2 = 8`). -/
theorem depth_ckksChebyshevReLU_50_fresh {d : ℕ} {S : CKKSScheme d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain : ℝ≥0}
    (hS : S.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (β : ℝ) (m : Fin d → ℝ) :
    S.mulDepth (ckksChebyshevReLU S β 50 (S.encrypt m)) ≤ 8 := by
  have h := depth_ckksChebyshevReLU_le hS β (by omega : 1 ≤ 50) (S.encrypt m)
  rw [hS.depth_encrypt] at h
  have hclog : Nat.clog 2 50 = 6 := by decide
  omega

/-- Algebraic Chebyshev doubling identity `T_{2m}(x) = 2 T_m(x)^2 - 1`. -/
private lemma eval_T_two_mul (m : ℕ) (x : ℝ) :
    (T ℝ (2 * m : ℕ)).eval x = 2 * ((T ℝ m).eval x) ^ 2 - 1 := by
  have hmul := T_mul ℝ 2 (m : ℤ)
  have hev := congrArg (fun p : Polynomial ℝ => p.eval x) hmul
  simp only [Polynomial.eval_comp, T_two, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hev
  simpa [Int.cast_mul, Int.cast_ofNat] using hev

/-- Algebraic Chebyshev odd-doubling identity `T_{2m+1}(x) = 2 T_m(x) T_{m+1}(x) - x`. -/
private lemma eval_T_two_mul_add_one (m : ℕ) (x : ℝ) :
    (T ℝ (2 * m + 1 : ℕ)).eval x =
      2 * (T ℝ m).eval x * (T ℝ (m + 1 : ℕ)).eval x - x := by
  have hprod := T_mul_T ℝ ((m + 1 : ℕ) : ℤ) (m : ℤ)
  have hev := congrArg (fun p : Polynomial ℝ => p.eval x) hprod
  have hadd : ((m + 1 : ℕ) : ℤ) + (m : ℤ) = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
  have hsub : ((m + 1 : ℕ) : ℤ) - (m : ℤ) = 1 := by push_cast; ring
  rw [hadd, hsub, T_one] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add,
    Polynomial.eval_X] at hev
  linarith

/-- Helper: exact decryption of `evalChebyshevT` when CKKS noise is zero. -/
theorem decrypt_evalChebyshevT_exact {d : ℕ} {S : CKKSScheme d}
    (hS : S.ApproxCorrect 0 0 0 0 0 0 0) (c : S.Ciphertext) (i : Fin d) :
    ∀ k : ℕ, S.decrypt (evalChebyshevT S k c) i = (T ℝ k).eval (S.decrypt c i) := by
  have henc : ∀ x : Fin d → ℝ, S.decrypt (S.encrypt x) i = x i := fun x =>
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_encrypt x i))
  have hadd : ∀ c₁ c₂, S.decrypt (S.add c₁ c₂) i = S.decrypt c₁ i + S.decrypt c₂ i :=
    fun c₁ c₂ => sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_add c₁ c₂ i))
  have hsub : ∀ c₁ c₂, S.decrypt (S.sub c₁ c₂) i = S.decrypt c₁ i - S.decrypt c₂ i :=
    fun c₁ c₂ => sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_sub c₁ c₂ i))
  have hmul : ∀ c₁ c₂, S.decrypt (S.mul c₁ c₂) i = S.decrypt c₁ i * S.decrypt c₂ i :=
    fun c₁ c₂ => sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_mul c₁ c₂ i))
  have haddP : ∀ p c', S.decrypt (S.addPlain p c') i = p i + S.decrypt c' i :=
    fun p c' => sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_addPlain p c' i))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [henc, T_zero]
    | 1 => simp [T_one]
    | n + 2 =>
      by_cases heven : (n + 2) % 2 = 0
      · set m := (n + 2) / 2
        have hm1 : 1 ≤ m := by omega
        have hkm : n + 2 = 2 * m := by omega
        have hlt : m < n + 2 := by omega
        rw [hkm, evalChebyshevT_two_mul S hm1 c]
        dsimp only
        rw [haddP, hadd, hmul, ih m hlt, eval_T_two_mul]
        ring
      · set m := (n + 2) / 2
        have hm1 : 1 ≤ m := by omega
        have hkm : n + 2 = 2 * m + 1 := by omega
        have hlt1 : m < n + 2 := by omega
        have hlt2 : m + 1 < n + 2 := by omega
        rw [hkm, evalChebyshevT_two_mul_add_one S hm1 c]
        dsimp only
        rw [hsub, hadd, hmul, ih m hlt1, ih (m + 1) hlt2, eval_T_two_mul_add_one]
        ring

/-- Exact decryption of `ckksEvalChebyshevReluPoly` in noiseless CKKS recovers
`(scaledChebyshevReluPoly β D).eval (S.decrypt v i)`. -/
theorem decrypt_ckksEvalChebyshevReluPoly_exact {d : ℕ} {S : CKKSScheme d}
    (hS : S.ApproxCorrect 0 0 0 0 0 0 0) (β : ℝ) (D : ℕ) (v : S.Ciphertext) (i : Fin d) :
    S.decrypt (ckksEvalChebyshevReluPoly S β D v) i =
      (scaledChebyshevReluPoly β D).eval (S.decrypt v i) := by
  have henc : ∀ x : Fin d → ℝ, S.decrypt (S.encrypt x) i = x i := fun x =>
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_encrypt x i))
  have hadd : ∀ c₁ c₂, S.decrypt (S.add c₁ c₂) i = S.decrypt c₁ i + S.decrypt c₂ i :=
    fun c₁ c₂ => sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_add c₁ c₂ i))
  have haddP : ∀ p c', S.decrypt (S.addPlain p c') i = p i + S.decrypt c' i :=
    fun p c' => sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_addPlain p c' i))
  have hmulP : ∀ p c', S.decrypt (S.mulPlain p c') i = p i * S.decrypt c' i :=
    fun p c' => sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_mulPlain p c' i))
  by_cases hD : D = 0
  · subst hD
    rw [ckksEvalChebyshevReluPoly_zero, henc, scaledChebyshevReluPoly_eq,
      chebyshevReluPoly_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
    ring
  · rw [ckksEvalChebyshevReluPoly_of_ne_zero S β hD v, scaledChebyshevReluPoly_eq,
      chebyshevReluPoly_of_ne_zero hD]
    have hfold : ∀ (N : ℕ) (acc : S.Ciphertext),
        S.decrypt ((List.range N).foldl
          (fun acc j =>
            let k := j + 1
            let tk := evalChebyshevT S (2 * k) v
            let term := S.mulPlain (fun _ => β * chebyshevReluEvenCoeff k) tk
            S.add acc term)
          acc) i =
        S.decrypt acc i +
          ∑ k ∈ Finset.Icc 1 N,
            (β * chebyshevReluEvenCoeff k) * (T ℝ (2 * k : ℕ)).eval (S.decrypt v i) := by
      intro N
      induction N with
      | zero =>
        intro acc
        simp
      | succ N ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hadd,
          ih acc, hmulP, decrypt_evalChebyshevT_exact hS v i (2 * (N + 1))]
        have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
    rw [hfold (D / 2), haddP, hmulP]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      T_one, Polynomial.eval_X]
    have hsum_eval :
        (∑ k ∈ Finset.Icc 1 (D / 2),
          Polynomial.C (chebyshevReluEvenCoeff k) * T ℝ (2 * k : ℕ)).eval (S.decrypt v i) =
        ∑ k ∈ Finset.Icc 1 (D / 2),
          chebyshevReluEvenCoeff k * (T ℝ (2 * k : ℕ)).eval (S.decrypt v i) := by
      simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
        map_sum (Polynomial.evalRingHom (S.decrypt v i))
          (fun k => Polynomial.C (chebyshevReluEvenCoeff k) * T ℝ (2 * k : ℕ))
          (Finset.Icc 1 (D / 2))
    rw [hsum_eval, mul_add, mul_add, Finset.mul_sum]
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 (D / 2),
          β * (chebyshevReluEvenCoeff k * (T ℝ (2 * k : ℕ)).eval (S.decrypt v i)) =
        ∑ k ∈ Finset.Icc 1 (D / 2),
          β * chebyshevReluEvenCoeff k * (T ℝ (2 * k : ℕ)).eval (S.decrypt v i) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq]
    ring

/-- End-to-end ReLU approximation bound for repaired Algorithm 2 (`ckksChebyshevReLU`) in
noiseless CKKS: for `β ≥ 1`, `D ≥ 1`, and `|S.decrypt c i| ≤ β`,
`|S.decrypt (ckksChebyshevReLU S β D c) i - relu (S.decrypt c i)| ≤ β / (π * (2*(D/2) + 1))`. -/
theorem decrypt_ckksChebyshevReLU_exact_bound {d : ℕ} {S : CKKSScheme d}
    (hS : S.ApproxCorrect 0 0 0 0 0 0 0) {β : ℝ} (hβ : 1 ≤ β) {D : ℕ} (hD : 1 ≤ D)
    (c : S.Ciphertext) (i : Fin d) (hx : |S.decrypt c i| ≤ β) :
    |S.decrypt (ckksChebyshevReLU S β D c) i - relu (S.decrypt c i)| ≤
      β / (Real.pi * (2 * ((D / 2 : ℕ) : ℝ) + 1)) := by
  have hmulP : ∀ p c', S.decrypt (S.mulPlain p c') i = p i * S.decrypt c' i :=
    fun p c' => sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_mulPlain p c' i))
  rw [ckksChebyshevReLU_eq, decrypt_ckksEvalChebyshevReluPoly_exact hS]
  by_cases hgt : 1 < β
  · rw [ite_eq_left hgt, hmulP]
    have hxs : 1 / β * S.decrypt c i = scaleInput β (S.decrypt c i) := (scaleInput_eq _ _).symm
    rw [hxs]
    exact abs_eval_scaledChebyshevReluPoly_sub_relu_le (by linarith) hD hx
  · have heq : β = 1 := le_antisymm (le_of_not_gt hgt) hβ
    rw [ite_eq_right hgt, heq]
    have hxs : scaleInput 1 (S.decrypt c i) = S.decrypt c i := by rw [scaleInput_eq]; ring
    have hbound := abs_eval_scaledChebyshevReluPoly_sub_relu_le zero_lt_one hD (heq ▸ hx)
    rwa [hxs] at hbound

/-! ### Algorithm 3 (`algo:schemeswitch_relu`): Scheme-Switching ReLU -/

/-- Exact plaintext identity underlying Algorithm 3 (`main.tex:324-326`) with strict `<`
comparison: `(1 - ltIndicator x 0) * x = relu x`. -/
theorem one_sub_ltIndicator_mul_eq_relu (x : ℝ) :
    (1 - ltIndicator x 0) * x = relu x := by
  rw [ltIndicator_eq]
  split_ifs with h
  · rw [relu_eq_zero_of_nonpos (le_of_lt h)]
    ring
  · push Not at h
    rw [relu_eq_self_of_nonneg h]
    ring

/-- Algorithm 3 also yields exact `relu x` under non-strict `≤` comparison at threshold `0`:
`(1 - leIndicator x 0) * x = relu x`. -/
theorem one_sub_leIndicator_mul_eq_relu (x : ℝ) :
    (1 - leIndicator x 0) * x = relu x := by
  rw [leIndicator_eq]
  split_ifs with h
  · rw [relu_eq_zero_of_nonpos h]
    ring
  · push Not at h
    rw [relu_eq_self_of_nonneg (le_of_lt h)]
    ring

/-- General threshold semantics of Algorithm 3 when `cSec` encrypts threshold `t`:
`(1 - ltIndicator x t) * x = if x < t then 0 else x`. -/
theorem one_sub_ltIndicator_mul_threshold (x t : ℝ) :
    (1 - ltIndicator x t) * x = if x < t then 0 else x := by
  rw [ltIndicator_eq]
  split_ifs <;> ring

/-- Algorithm 3 (`main.tex:307, 313-329`) consumes exactly one multiplicative level on `cEnc`
when the TFHE comparison result is freshly switched back to CKKS. -/
theorem depth_schemeSwitchReLU {d : ℕ} {E : SchemeSwitchEnv d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain τ εComp : ℝ≥0}
    (hS : E.ckks.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (hE : E.CompareApproxCorrect τ εComp)
    (cEnc cSec : E.ckks.Ciphertext) :
    E.ckks.mulDepth (schemeSwitchReLU E cEnc cSec) = E.ckks.mulDepth cEnc + 1 := by
  rw [schemeSwitchReLU_eq, hS.depth_mul, hS.depth_subPlain, hE.depth_compare,
    Nat.zero_max]

/-- On a fresh ciphertext, Algorithm 3 has multiplicative depth `1` (`main.tex:307`). -/
theorem depth_schemeSwitchReLU_fresh {d : ℕ} {E : SchemeSwitchEnv d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain τ εComp : ℝ≥0}
    (hS : E.ckks.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (hE : E.CompareApproxCorrect τ εComp)
    (x : Fin d → ℝ) (cSec : E.ckks.Ciphertext) :
    E.ckks.mulDepth (schemeSwitchReLU E (E.ckks.encrypt x) cSec) = 1 := by
  rw [depth_schemeSwitchReLU hS hE, hS.depth_encrypt]

/-- Quantitative approximate CKKS–TFHE error bound for Algorithm 3 (`main.tex:310, 313-329`),
uniformly over all real inputs `x = dec cEnc i` (including inside the comparison switching
deadzone `|x| ≤ τ + δZero`) when `cSec` encrypts `0` within tolerance `δZero ≥ 0`:
`|dec (schemeSwitchReLU E cEnc cSec) i - relu x| ≤ (τ + δZero) + (εComp + εSubPlain) * |x| + εMul`.
-/
theorem decrypt_schemeSwitchReLU_approx {d : ℕ} {E : SchemeSwitchEnv d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain τ εComp : ℝ≥0}
    (hS : E.ckks.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (hE : E.CompareApproxCorrect τ εComp)
    (cEnc cSec : E.ckks.Ciphertext) (i : Fin d) {δZero : ℝ}
    (hδ : 0 ≤ δZero) (hZero : |E.ckks.decrypt cSec i| ≤ δZero) :
    |E.ckks.decrypt (schemeSwitchReLU E cEnc cSec) i - relu (E.ckks.decrypt cEnc i)| ≤
      ((τ : ℝ) + δZero) + ((εComp : ℝ) + (εSubPlain : ℝ)) * |E.ckks.decrypt cEnc i| +
        (εMul : ℝ) := by
  rw [schemeSwitchReLU_eq]
  set cComp := E.tfheCompare (E.ckksToTfhe cEnc) (E.ckksToTfhe cSec)
  set cSign := E.ckks.subPlain (fun _ => 1) cComp
  set x := E.ckks.decrypt cEnc i
  set z := E.ckks.decrypt cSec i
  set compVal := E.ckks.decrypt cComp i
  set signVal := E.ckks.decrypt cSign i
  have hmul := hS.decrypt_mul cSign cEnc i
  have hsub := hS.decrypt_subPlain (fun _ => 1) cComp i
  -- Establish a reference bit `bVal ∈ {0, 1}` with `|compVal - bVal| ≤ εComp`
  -- and `|(1 - bVal) * x - relu x| ≤ τ + δZero`.
  have hbit : ∃ bVal : ℝ, |compVal - bVal| ≤ (εComp : ℝ) ∧
      |(1 - bVal) * x - relu x| ≤ (τ : ℝ) + δZero := by
    by_cases hfar : (τ : ℝ) + δZero < |x|
    · refine ⟨ltIndicator x 0, ?_, ?_⟩
      · have hxz : (τ : ℝ) ≤ |x - z| := by
          have htri : |x| ≤ |x - z| + |z| := by
            calc
              |x| = |(x - z) + z| := by ring_nf
              _ ≤ |x - z| + |z| := abs_add_le _ _
          linarith
        have hcmp := hE.decrypt_compare_far cEnc cSec i hxz
        have hlt_eq : ltIndicator x z = ltIndicator x 0 := by
          rw [ltIndicator_eq, ltIndicator_eq]
          have hgz : δZero < |x| := by linarith [τ.coe_nonneg]
          rcases lt_or_ge x 0 with hxneg | hxnonneg
          · rw [abs_of_neg hxneg] at hgz
            have hxz_lt : x < z := by linarith [(abs_le.mp hZero).1]
            simp [hxneg, hxz_lt]
          · rw [abs_of_nonneg hxnonneg] at hgz
            have hxz_ge : z ≤ x := by linarith [(abs_le.mp hZero).2]
            simp [not_lt.mpr hxnonneg, not_lt.mpr hxz_ge]
        rwa [← hlt_eq]
      · rw [one_sub_ltIndicator_mul_eq_relu, sub_self, abs_zero]
        linarith [τ.coe_nonneg]
    · push Not at hfar
      obtain ⟨b, hb⟩ := hE.decrypt_compare_bit cEnc cSec i
      refine ⟨if b then (1 : ℝ) else 0, hb, ?_⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul]
        have hdiff : |x - relu x| ≤ |x| := by
          rcases le_total 0 x with hx | hx
          · rw [relu_eq_self_of_nonneg hx, sub_self, abs_zero]
            exact abs_nonneg x
          · rw [relu_eq_zero_of_nonpos hx, sub_zero]
        exact hdiff.trans hfar
      | true =>
        simp only [↓reduceIte, sub_self, zero_mul, zero_sub, abs_neg]
        have hrelu_le : |relu x| ≤ |x| := by
          rw [abs_of_nonneg (relu_nonneg x)]
          rcases le_total 0 x with hx | hx
          · rw [relu_eq_self_of_nonneg hx, abs_of_nonneg hx]
          · rw [relu_eq_zero_of_nonpos hx]
            exact abs_nonneg x
        exact hrelu_le.trans hfar
  obtain ⟨bVal, hbComp, hbRelu⟩ := hbit
  have hsignErr : |signVal - (1 - bVal)| ≤ (εComp : ℝ) + (εSubPlain : ℝ) := by
    have hdecomp : signVal - (1 - bVal) = (signVal - (1 - compVal)) + (bVal - compVal) := by ring
    rw [hdecomp]
    have htri := abs_add_le (signVal - (1 - compVal)) (bVal - compVal)
    rw [abs_sub_comm bVal compVal] at htri
    linarith
  have htotal : E.ckks.decrypt (E.ckks.mul cSign cEnc) i - relu x =
      (E.ckks.decrypt (E.ckks.mul cSign cEnc) i - signVal * x) +
      (signVal - (1 - bVal)) * x + ((1 - bVal) * x - relu x) := by ring
  rw [htotal]
  have htri1 := abs_add_le
    ((E.ckks.decrypt (E.ckks.mul cSign cEnc) i - signVal * x) + (signVal - (1 - bVal)) * x)
    ((1 - bVal) * x - relu x)
  have htri2 := abs_add_le
    (E.ckks.decrypt (E.ckks.mul cSign cEnc) i - signVal * x)
    ((signVal - (1 - bVal)) * x)
  rw [abs_mul] at htri2
  have hmul_bound : |signVal - (1 - bVal)| * |x| ≤
      ((εComp : ℝ) + (εSubPlain : ℝ)) * |x| := by gcongr
  linarith

/-- End-to-end approximate CKKS–TFHE error bound for Algorithm 3 on freshly encrypted inputs
`cEnc = encrypt m` and `cSec = encrypt 0`. -/
theorem decrypt_schemeSwitchReLU_fresh_approx {d : ℕ} {E : SchemeSwitchEnv d}
    {εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain τ εComp : ℝ≥0}
    (hS : E.ckks.ApproxCorrect εEnc εAdd εSub εMul εAddPlain εSubPlain εMulPlain)
    (hE : E.CompareApproxCorrect τ εComp)
    (m : Fin d → ℝ) (i : Fin d) :
    |E.ckks.decrypt (schemeSwitchReLU E (E.ckks.encrypt m) (E.ckks.encrypt 0)) i - relu (m i)| ≤
      ((τ : ℝ) + 2 * (εEnc : ℝ)) +
        ((εComp : ℝ) + (εSubPlain : ℝ)) * (|m i| + (εEnc : ℝ)) + (εMul : ℝ) := by
  have hm := hS.decrypt_encrypt m i
  have h0 : |E.ckks.decrypt (E.ckks.encrypt 0) i| ≤ (εEnc : ℝ) := by
    simpa using hS.decrypt_encrypt 0 i
  have hstep := decrypt_schemeSwitchReLU_approx hS hE (E.ckks.encrypt m) (E.ckks.encrypt 0) i
    εEnc.coe_nonneg h0
  have hlip : |relu (E.ckks.decrypt (E.ckks.encrypt m) i) - relu (m i)| ≤ (εEnc : ℝ) := by
    have h := lipschitzWith_relu.dist_le_mul (E.ckks.decrypt (E.ckks.encrypt m) i) (m i)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    exact h.trans hm
  have hx_le : |E.ckks.decrypt (E.ckks.encrypt m) i| ≤ |m i| + (εEnc : ℝ) := by
    have htri : |E.ckks.decrypt (E.ckks.encrypt m) i| ≤
        |E.ckks.decrypt (E.ckks.encrypt m) i - m i| + |m i| := by
      calc
        |E.ckks.decrypt (E.ckks.encrypt m) i|
          = |(E.ckks.decrypt (E.ckks.encrypt m) i - m i) + m i| := by ring_nf
        _ ≤ |E.ckks.decrypt (E.ckks.encrypt m) i - m i| + |m i| := abs_add_le _ _
    linarith
  have htri :
      |E.ckks.decrypt (schemeSwitchReLU E (E.ckks.encrypt m) (E.ckks.encrypt 0)) i - relu (m i)| ≤
        |E.ckks.decrypt (schemeSwitchReLU E (E.ckks.encrypt m) (E.ckks.encrypt 0)) i -
          relu (E.ckks.decrypt (E.ckks.encrypt m) i)| +
        |relu (E.ckks.decrypt (E.ckks.encrypt m) i) - relu (m i)| := by
    have heq :
        E.ckks.decrypt (schemeSwitchReLU E (E.ckks.encrypt m) (E.ckks.encrypt 0)) i - relu (m i) =
          (E.ckks.decrypt (schemeSwitchReLU E (E.ckks.encrypt m) (E.ckks.encrypt 0)) i -
            relu (E.ckks.decrypt (E.ckks.encrypt m) i)) +
          (relu (E.ckks.decrypt (E.ckks.encrypt m) i) - relu (m i)) := by ring
    rw [heq]
    exact abs_add_le _ _
  have hmul_mono :
      ((εComp : ℝ) + (εSubPlain : ℝ)) * |E.ckks.decrypt (E.ckks.encrypt m) i| ≤
        ((εComp : ℝ) + (εSubPlain : ℝ)) * (|m i| + (εEnc : ℝ)) := by
    have hnn : 0 ≤ (εComp : ℝ) + (εSubPlain : ℝ) := by positivity
    nlinarith
  linarith

/-- Exact noiseless correctness of Algorithm 3 (`main.tex:313-329`) when `cSec` encrypts `0`. -/
theorem decrypt_schemeSwitchReLU_exact {d : ℕ} {E : SchemeSwitchEnv d}
    (hS : E.ckks.ApproxCorrect 0 0 0 0 0 0 0)
    (hE : E.CompareApproxCorrect 0 0)
    (cEnc cSec : E.ckks.Ciphertext) (i : Fin d)
    (hZero : E.ckks.decrypt cSec i = 0) :
    E.ckks.decrypt (schemeSwitchReLU E cEnc cSec) i = relu (E.ckks.decrypt cEnc i) := by
  have h := decrypt_schemeSwitchReLU_approx hS hE cEnc cSec i le_rfl (by simp [hZero])
  simp only [NNReal.coe_zero, add_zero, zero_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- General threshold exactness of Algorithm 3 when `cSec` encrypts an arbitrary threshold `t`
in the noiseless setting (explaining why `cSec` must encrypt `0` for ReLU). -/
theorem decrypt_schemeSwitchReLU_threshold_exact {d : ℕ} {E : SchemeSwitchEnv d}
    (hS : E.ckks.ApproxCorrect 0 0 0 0 0 0 0)
    (hE : E.CompareApproxCorrect 0 0)
    (cEnc cSec : E.ckks.Ciphertext) (i : Fin d) :
    E.ckks.decrypt (schemeSwitchReLU E cEnc cSec) i =
      if E.ckks.decrypt cEnc i < E.ckks.decrypt cSec i then 0 else E.ckks.decrypt cEnc i := by
  rw [schemeSwitchReLU_eq]
  have hmul : E.ckks.decrypt
      (E.ckks.mul (E.ckks.subPlain (fun _ => 1)
        (E.tfheCompare (E.ckksToTfhe cEnc) (E.ckksToTfhe cSec))) cEnc) i =
      E.ckks.decrypt (E.ckks.subPlain (fun _ => 1)
        (E.tfheCompare (E.ckksToTfhe cEnc) (E.ckksToTfhe cSec))) i *
        E.ckks.decrypt cEnc i :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_mul _ _ i))
  have hsub : E.ckks.decrypt (E.ckks.subPlain (fun _ => 1)
        (E.tfheCompare (E.ckksToTfhe cEnc) (E.ckksToTfhe cSec))) i =
      1 - E.ckks.decrypt (E.tfheCompare (E.ckksToTfhe cEnc) (E.ckksToTfhe cSec)) i :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_subPlain _ _ i))
  have hcmp : E.ckks.decrypt (E.tfheCompare (E.ckksToTfhe cEnc) (E.ckksToTfhe cSec)) i =
      ltIndicator (E.ckks.decrypt cEnc i) (E.ckks.decrypt cSec i) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by
      simpa using hE.decrypt_compare_far cEnc cSec i (abs_nonneg _)))
  rw [hmul, hsub, hcmp, one_sub_ltIndicator_mul_threshold]

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete secret-key noisy affine CKKS scheme over `d` real SIMD slots with secret key `s`,
encryption noise `ηEnc`, and multiplication noise `ηMul`. Ciphertexts are triples
`(mask, body, depth)` decrypting via `body - mask * s`. -/
def noisyAffineCKKS (d : ℕ) (s : Fin d → ℝ) (ηEnc ηMul : ℝ≥0) : CKKSScheme d where
  Ciphertext := (Fin d → ℝ) × (Fin d → ℝ) × ℕ
  encrypt x := (fun _ => 1, fun i => s i + x i + (ηEnc : ℝ), 0)
  decrypt c i := c.2.1 i - c.1 i * s i
  mulDepth c := c.2.2
  add c₁ c₂ := (fun i => c₁.1 i + c₂.1 i, fun i => c₁.2.1 i + c₂.2.1 i, max c₁.2.2 c₂.2.2)
  sub c₁ c₂ := (fun i => c₁.1 i - c₂.1 i, fun i => c₁.2.1 i - c₂.2.1 i, max c₁.2.2 c₂.2.2)
  mul c₁ c₂ :=
    (fun i => c₁.1 i + c₂.1 i,
     fun i => (c₁.1 i + c₂.1 i) * s i +
       (c₁.2.1 i - c₁.1 i * s i) * (c₂.2.1 i - c₂.1 i * s i) + (ηMul : ℝ),
     max c₁.2.2 c₂.2.2 + 1)
  addPlain p c := (c.1, fun i => p i + c.2.1 i, c.2.2)
  subPlain p c := (fun i => -c.1 i, fun i => p i - c.2.1 i, c.2.2)
  mulPlain p c := (fun i => p i * c.1 i, fun i => p i * c.2.1 i, c.2.2 + 1)

/-- `noisyAffineCKKS d s ηEnc ηMul` satisfies `CKKSScheme.ApproxCorrect` with exact error bounds
`(ηEnc, 0, 0, ηMul, 0, 0, 0)`. -/
theorem noisyAffineCKKS_approxCorrect (d : ℕ) (s : Fin d → ℝ) (ηEnc ηMul : ℝ≥0) :
    (noisyAffineCKKS d s ηEnc ηMul).ApproxCorrect ηEnc 0 0 ηMul 0 0 0 := by
  refine
    { decrypt_encrypt := fun x i => ?_
      decrypt_add := fun c₁ c₂ i => ?_
      decrypt_sub := fun c₁ c₂ i => ?_
      decrypt_mul := fun c₁ c₂ i => ?_
      decrypt_addPlain := fun p c i => ?_
      decrypt_subPlain := fun p c i => ?_
      decrypt_mulPlain := fun p c i => ?_
      depth_encrypt := fun _ => rfl
      depth_add := fun _ _ => rfl
      depth_sub := fun _ _ => rfl
      depth_mul := fun _ _ => rfl
      depth_addPlain := fun _ _ => rfl
      depth_subPlain := fun _ _ => rfl
      depth_mulPlain := fun _ _ => rfl }
  · change |(s i + x i + (ηEnc : ℝ) - 1 * s i) - x i| ≤ (ηEnc : ℝ)
    have : s i + x i + (ηEnc : ℝ) - 1 * s i - x i = (ηEnc : ℝ) := by ring
    rw [this, abs_of_nonneg ηEnc.coe_nonneg]
  · change |(c₁.2.1 i + c₂.2.1 i - (c₁.1 i + c₂.1 i) * s i) -
      ((c₁.2.1 i - c₁.1 i * s i) + (c₂.2.1 i - c₂.1 i * s i))| ≤ (0 : ℝ≥0)
    have : (c₁.2.1 i + c₂.2.1 i - (c₁.1 i + c₂.1 i) * s i) -
        ((c₁.2.1 i - c₁.1 i * s i) + (c₂.2.1 i - c₂.1 i * s i)) = 0 := by ring
    rw [this, abs_zero]
    exact le_rfl
  · change |(c₁.2.1 i - c₂.2.1 i - (c₁.1 i - c₂.1 i) * s i) -
      ((c₁.2.1 i - c₁.1 i * s i) - (c₂.2.1 i - c₂.1 i * s i))| ≤ (0 : ℝ≥0)
    have : (c₁.2.1 i - c₂.2.1 i - (c₁.1 i - c₂.1 i) * s i) -
        ((c₁.2.1 i - c₁.1 i * s i) - (c₂.2.1 i - c₂.1 i * s i)) = 0 := by ring
    rw [this, abs_zero]
    exact le_rfl
  · change |(((c₁.1 i + c₂.1 i) * s i +
      (c₁.2.1 i - c₁.1 i * s i) * (c₂.2.1 i - c₂.1 i * s i) + (ηMul : ℝ)) -
      (c₁.1 i + c₂.1 i) * s i) -
      (c₁.2.1 i - c₁.1 i * s i) * (c₂.2.1 i - c₂.1 i * s i)| ≤ (ηMul : ℝ)
    have : (((c₁.1 i + c₂.1 i) * s i +
        (c₁.2.1 i - c₁.1 i * s i) * (c₂.2.1 i - c₂.1 i * s i) + (ηMul : ℝ)) -
        (c₁.1 i + c₂.1 i) * s i) -
        (c₁.2.1 i - c₁.1 i * s i) * (c₂.2.1 i - c₂.1 i * s i) = (ηMul : ℝ) := by ring
    rw [this, abs_of_nonneg ηMul.coe_nonneg]
  · change |(p i + c.2.1 i - c.1 i * s i) - (p i + (c.2.1 i - c.1 i * s i))| ≤ (0 : ℝ≥0)
    have : (p i + c.2.1 i - c.1 i * s i) - (p i + (c.2.1 i - c.1 i * s i)) = 0 := by ring
    rw [this, abs_zero]
    exact le_rfl
  · change |(p i - c.2.1 i - (-c.1 i) * s i) - (p i - (c.2.1 i - c.1 i * s i))| ≤ (0 : ℝ≥0)
    have : (p i - c.2.1 i - (-c.1 i) * s i) - (p i - (c.2.1 i - c.1 i * s i)) = 0 := by ring
    rw [this, abs_zero]
    exact le_rfl
  · change |(p i * c.2.1 i - p i * c.1 i * s i) - p i * (c.2.1 i - c.1 i * s i)| ≤ (0 : ℝ≥0)
    have : (p i * c.2.1 i - p i * c.1 i * s i) - p i * (c.2.1 i - c.1 i * s i) = 0 := by ring
    rw [this, abs_zero]
    exact le_rfl

/-- Concrete CKKS–TFHE scheme-switching environment built on `noisyAffineCKKS` with discrete
`ℤ`-quantized TFHE slots at resolution `M` (`ckksToTfhe` quantizes via `⌊M * dec c i⌋`). -/
noncomputable def quantizedSchemeSwitchEnv (d : ℕ) (s : Fin d → ℝ) (ηEnc ηMul : ℝ≥0)
    (M : ℕ) : SchemeSwitchEnv d where
  ckks := noisyAffineCKKS d s ηEnc ηMul
  TfheCiphertext := Fin d → ℤ
  ckksToTfhe c i := ⌊(M : ℝ) * (noisyAffineCKKS d s ηEnc ηMul).decrypt c i⌋
  tfheCompare t₁ t₂ :=
    (noisyAffineCKKS d s ηEnc ηMul).encrypt (fun i => if t₁ i < t₂ i then 1 else 0)

/-- `quantizedSchemeSwitchEnv` satisfies `CompareApproxCorrect` with switching quantization
tolerance `τ = (1 / M : ℝ≥0)` and comparison error `ηEnc` whenever `M > 0`. -/
theorem quantizedSchemeSwitchEnv_compareApproxCorrect (d : ℕ) (s : Fin d → ℝ)
    (ηEnc ηMul : ℝ≥0) {M : ℕ} (hM : 0 < M) :
    (quantizedSchemeSwitchEnv d s ηEnc ηMul M).CompareApproxCorrect
      ⟨(1 : ℝ) / M, by positivity⟩ ηEnc := by
  have hS := noisyAffineCKKS_approxCorrect d s ηEnc ηMul
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine
    { decrypt_compare_far := fun c₁ c₂ i hfar => ?_
      decrypt_compare_bit := fun c₁ c₂ i => ?_
      depth_compare := fun _ _ => rfl }
  · set x := (noisyAffineCKKS d s ηEnc ηMul).decrypt c₁ i
    set y := (noisyAffineCKKS d s ηEnc ηMul).decrypt c₂ i
    have hiff : (⌊(M : ℝ) * x⌋ < ⌊(M : ℝ) * y⌋) ↔ x < y := by
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        have hmono : ⌊(M : ℝ) * y⌋ ≤ ⌊(M : ℝ) * x⌋ :=
          Int.floor_mono (mul_le_mul_of_nonneg_left hge (le_of_lt hMpos))
        omega
      · intro hlt
        have hsep : (1 : ℝ) / M ≤ y - x := by
          have h1 : |x - y| = y - x := by rw [abs_of_neg (by linarith)]; ring
          change ((⟨(1 : ℝ) / M, by positivity⟩ : ℝ≥0) : ℝ) ≤ |x - y| at hfar
          simpa [h1] using hfar
        have hmul : (M : ℝ) * x + 1 ≤ (M : ℝ) * y := by
          have := mul_le_mul_of_nonneg_left hsep (le_of_lt hMpos)
          have hne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
          have h1 : (M : ℝ) * (1 / M) = 1 := by field_simp [hne]
          linarith
        have h1 : (⌊(M : ℝ) * x⌋ : ℝ) ≤ (M : ℝ) * x := Int.floor_le _
        have h2 : (M : ℝ) * y - 1 < (⌊(M : ℝ) * y⌋ : ℝ) := Int.sub_one_lt_floor _
        have hlt_real : (⌊(M : ℝ) * x⌋ : ℝ) < (⌊(M : ℝ) * y⌋ : ℝ) := by linarith
        exact_mod_cast hlt_real
    have hbit_eq : (if ⌊(M : ℝ) * x⌋ < ⌊(M : ℝ) * y⌋ then (1 : ℝ) else 0) = ltIndicator x y := by
      rw [ltIndicator_eq]
      by_cases h : x < y
      · simp [h, hiff.mpr h]
      · have h' : ¬ ⌊(M : ℝ) * x⌋ < ⌊(M : ℝ) * y⌋ := fun hc => h (hiff.mp hc)
        simp [h, h']
    have henc := hS.decrypt_encrypt
      (fun j => if ⌊(M : ℝ) * (noisyAffineCKKS d s ηEnc ηMul).decrypt c₁ j⌋ <
          ⌊(M : ℝ) * (noisyAffineCKKS d s ηEnc ηMul).decrypt c₂ j⌋ then (1 : ℝ) else 0) i
    change |(noisyAffineCKKS d s ηEnc ηMul).decrypt
      ((noisyAffineCKKS d s ηEnc ηMul).encrypt
        (fun j => if ⌊(M : ℝ) * (noisyAffineCKKS d s ηEnc ηMul).decrypt c₁ j⌋ <
          ⌊(M : ℝ) * (noisyAffineCKKS d s ηEnc ηMul).decrypt c₂ j⌋ then (1 : ℝ) else 0)) i -
      ltIndicator x y| ≤ (ηEnc : ℝ)
    rw [← hbit_eq]
    exact henc
  · refine ⟨decide (⌊(M : ℝ) * (noisyAffineCKKS d s ηEnc ηMul).decrypt c₁ i⌋ <
        ⌊(M : ℝ) * (noisyAffineCKKS d s ηEnc ηMul).decrypt c₂ i⌋), ?_⟩
    have henc := hS.decrypt_encrypt
      (fun j => if ⌊(M : ℝ) * (noisyAffineCKKS d s ηEnc ηMul).decrypt c₁ j⌋ <
          ⌊(M : ℝ) * (noisyAffineCKKS d s ηEnc ηMul).decrypt c₂ j⌋ then (1 : ℝ) else 0) i
    simpa [quantizedSchemeSwitchEnv] using henc

/-- Joint non-vacuity witness on a concrete non-degenerate 4-slot noisy CKKS–TFHE instance
(`d = 4`, secret key `![3, -5, 7, 11]`, encryption noise `1 / 1000`, multiplication noise
`1 / 500`, TFHE quantization resolution `M = 100`): all hypotheses of `ApproxCorrect` and
`CompareApproxCorrect` hold simultaneously with strictly positive error parameters, and
Algorithms 1–3 satisfy their depth and error theorems. -/
theorem nonvacuity_noisy_ckks_tfhe_witness :
    let s : Fin 4 → ℝ := ![3, -5, 7, 11]
    let ηEnc : ℝ≥0 := ⟨1 / 1000, by norm_num⟩
    let ηMul : ℝ≥0 := ⟨1 / 500, by norm_num⟩
    let E := quantizedSchemeSwitchEnv 4 s ηEnc ηMul 100
    E.ckks.ApproxCorrect ηEnc 0 0 ηMul 0 0 0 ∧
      E.CompareApproxCorrect ⟨1 / 100, by norm_num⟩ ηEnc ∧
      (∀ m : Fin 4 → ℝ, E.ckks.mulDepth (ckksSquare E.ckks (E.ckks.encrypt m)) = 1) ∧
      (∀ m : Fin 4 → ℝ, E.ckks.mulDepth (ckksChebyshevReLU E.ckks 4 50 (E.ckks.encrypt m)) ≤ 8) ∧
      (∀ m : Fin 4 → ℝ,
        E.ckks.mulDepth (schemeSwitchReLU E (E.ckks.encrypt m) (E.ckks.encrypt 0)) = 1) := by
  intro s ηEnc ηMul E
  have hS : E.ckks.ApproxCorrect ηEnc 0 0 ηMul 0 0 0 :=
    noisyAffineCKKS_approxCorrect 4 s ηEnc ηMul
  have hE : E.CompareApproxCorrect ⟨1 / 100, by norm_num⟩ ηEnc := by
    have h := quantizedSchemeSwitchEnv_compareApproxCorrect 4 s ηEnc ηMul (M := 100) (by norm_num)
    simpa using h
  exact ⟨hS, hE, fun m => depth_ckksSquare_fresh hS m,
    fun m => depth_ckksChebyshevReLU_50_fresh hS 4 m,
    fun m => depth_schemeSwitchReLU_fresh hS hE m _⟩

/-- Joint non-vacuity witness for the exact (noiseless) 4-slot CKKS–TFHE specialization
(`s = ![3, -5, 7, 11]`, `ηEnc = ηMul = 0`), simultaneously inhabiting `ApproxCorrect` and
exact `CompareApproxCorrect 0 0` for Algorithms 1, 2, and 3. -/
theorem nonvacuity_exact_ckks_tfhe_witness :
    let s : Fin 4 → ℝ := ![3, -5, 7, 11]
    let S := noisyAffineCKKS 4 s 0 0
    let E : SchemeSwitchEnv 4 :=
      { ckks := S
        TfheCiphertext := Fin 4 → ℝ
        ckksToTfhe := S.decrypt
        tfheCompare := fun t₁ t₂ => S.encrypt (fun i => ltIndicator (t₁ i) (t₂ i)) }
    E.ckks.ApproxCorrect 0 0 0 0 0 0 0 ∧
      E.CompareApproxCorrect 0 0 ∧
      (∀ m : Fin 4 → ℝ, ∀ i : Fin 4,
        E.ckks.decrypt (schemeSwitchReLU E (E.ckks.encrypt m) (E.ckks.encrypt 0)) i =
          relu (m i)) := by
  intro s S E
  have hS : E.ckks.ApproxCorrect 0 0 0 0 0 0 0 := noisyAffineCKKS_approxCorrect 4 s 0 0
  have hE : E.CompareApproxCorrect 0 0 :=
    { decrypt_compare_far := fun c₁ c₂ i _ => by
        simpa [E] using
          hS.decrypt_encrypt (fun j => ltIndicator (S.decrypt c₁ j) (S.decrypt c₂ j)) i
      decrypt_compare_bit := fun c₁ c₂ i => by
        refine ⟨decide (S.decrypt c₁ i < S.decrypt c₂ i), ?_⟩
        have h := hS.decrypt_encrypt (fun j => ltIndicator (S.decrypt c₁ j) (S.decrypt c₂ j)) i
        simpa [E, ltIndicator_eq] using h
      depth_compare := fun _ _ => rfl }
  refine ⟨hS, hE, fun m i => ?_⟩
  have hdecM : E.ckks.decrypt (E.ckks.encrypt m) i = m i :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_encrypt m i))
  have hdec0 : E.ckks.decrypt (E.ckks.encrypt 0) i = 0 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hS.decrypt_encrypt 0 i))
  rw [decrypt_schemeSwitchReLU_exact hS hE (E.ckks.encrypt m) (E.ckks.encrypt 0) i hdec0, hdecM]

end Papers.arxiv_2508_11575
