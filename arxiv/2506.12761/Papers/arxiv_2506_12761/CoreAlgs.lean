module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Taeho Kim, Ji Won Yoon,
   "Versatile and Fast Location-Based Private Information Retrieval with Fully Homomorphic
   Encryption over the Torus", arXiv:2506.12761, https://arxiv.org/abs/2506.12761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2506_12761.TFHE

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

/-!
# Core VeLoPIR Algorithms: Comparisons, Equality, Tree Reduction, and Validation Modes

This module formalizes Section 4.2 ("Core Algorithms", `main.tex:293-337`) and Section 6.1
("Core Functionality Optimizations", `main.tex:389-432`) of Joon Soo Yoo, Taeho Kim, and
Ji Won Yoon, *Versatile and Fast Location-Based Private Information Retrieval with Fully
Homomorphic Encryption over the Torus* (`arXiv:2506.12761`).

## Main definitions

- `Papers.arxiv_2506_12761.homCompLE`, `homCompL`, `homCompLEOpt`, `homCompLOpt`:
  nonlinear TFHE less-than-or-equal and strict-less-than comparison circuits and their parallelized
  `HomXNOR`-precomputed variants (`main.tex:308-318, 392-402`).
- `Papers.arxiv_2506_12761.pairwiseReduceStep`, `treeReduce`, `treeReduceDepth`:
  generic pairwise binary-tree parallel reduction used in `HomEqOPT` (`main.tex:405`) and
  `HomSumOPT` (`main.tex:448-458`).
- `Papers.arxiv_2506_12761.homEQ`, `homEQOpt`: sequential and log-depth parallel homomorphic
  equality circuits (`main.tex:327-330, 405`).
- `Papers.arxiv_2506_12761.IntVBox`, `intV`, `intVOpt`, `intVDim`: 2D and `d`-dimensional
  Interval Validation (`main.tex:296-305, 419-428`).
- `Papers.arxiv_2506_12761.CoVPoint`, `coV`, `coVOpt`, `coVDim`, `idM`, `idMOpt`:
  Coordinate Validation and Identifier Matching (`main.tex:326-336, 430-431`).

## Main results

- `Papers.arxiv_2506_12761.thm_homCompLE_correct` (Theorem 1 / `thm:comple`, `main.tex:312, 700`):
  correctness of `HomCompLE`.
- `Papers.arxiv_2506_12761.cor_homCompL_correct` (Corollary 1 / `cor:compl`, `main.tex:318, 704`):
  correctness of `HomCompL`.
- `Papers.arxiv_2506_12761.lem_homEQ_correct` (Lemma 1 / `lem:EQ`, `main.tex:330, 708`) and
  `homEQOpt_correct`, `homEQOpt_depth`: correctness and `Nat.clog 2 l` depth of `HomEQ` /
  `HomEqOPT`.
- `Papers.arxiv_2506_12761.thm_intV_correct` (Theorem 2 / `thm:bb1`, `main.tex:321, 712`) and
  `intVDim_correct`: correctness of Interval Validation (`IntV`).
- `Papers.arxiv_2506_12761.thm_coV_correct` (Theorem / `thm:bb2`, `main.tex:336`) and
  `cor_idM_correct`: correctness of Coordinate Validation (`CoV`) and Identifier Matching (`IdM`).
-/

public section

namespace Papers.arxiv_2506_12761

/-! ### 1. Homomorphic Comparisons (`HomCompLE`, `HomCompL`, and Innermost Optimization) -/

/-- Prefix loop of `HomCompLE` / `HomCompL` (`main.tex:394-397`): processes bits `0, ..., k - 1`
via `t₁ ← HomXNOR(ct₁[i], ct₂[i])` and `t₂ ← HomMUX(t₁, t₂, ct₂[i])`. -/
noncomputable def homCompPrefix {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (init : TLWECiphertext n) (ct₁ ct₂ : TLWEWord n l) :
    (k : ℕ) → k ≤ l → TLWECiphertext n
  | 0, _ => init
  | k + 1, hk =>
    let prev := homCompPrefix bs init ct₁ ct₂ k (Nat.le_of_succ_le hk)
    let i : Fin l := ⟨k, hk⟩
    let t₁ := homXNOR bs (ct₁ i) (ct₂ i)
    homMUX bs t₁ prev (ct₂ i)

/-- Sequential `HomMUX` scan consuming precomputed `t₁[i] = HomXNOR(ct₁[i], ct₂[i])` for the
innermost parallel optimization `HomCompLeOPT` (`main.tex:392-402`). -/
noncomputable def homCompMuxScan {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (init : TLWECiphertext n) (t₁Vec ct₂ : TLWEWord n l) :
    (k : ℕ) → k ≤ l → TLWECiphertext n
  | 0, _ => init
  | k + 1, hk =>
    let prev := homCompMuxScan bs init t₁Vec ct₂ k (Nat.le_of_succ_le hk)
    let i : Fin l := ⟨k, hk⟩
    homMUX bs (t₁Vec i) prev (ct₂ i)

/-- `HomCompLE` (`Algorithm~\ref{alg:HomCompLE}`, `main.tex:309-312, 392-397`): evaluates
`x ≤ y` homomorphically by initializing `t₂` to a trivial encryption of `1`. -/
noncomputable def homCompLE {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWEWord n l) : TLWECiphertext n :=
  homCompPrefix bs (tlweTrivial true) ct₁ ct₂ l le_rfl

/-- `HomCompL` (`Algorithm~\ref{alg:HomCompL}`, `main.tex:315-318`): identical to `HomCompLE`
except `t₂` is initialized to a trivial encryption of `0`. -/
noncomputable def homCompL {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWEWord n l) : TLWECiphertext n :=
  homCompPrefix bs (tlweTrivial false) ct₁ ct₂ l le_rfl

/-- Innermost-optimized `HomCompLeOPT` (`Algorithm~\ref{alg:HomCompLeOPT}`, `main.tex:399`):
evaluates all `l` `HomXNOR` gates independently before the sequential `HomMUX` chain. -/
noncomputable def homCompLEOpt {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWEWord n l) : TLWECiphertext n :=
  let t₁Vec : TLWEWord n l := fun i ↦ homXNOR bs (ct₁ i) (ct₂ i)
  homCompMuxScan bs (tlweTrivial true) t₁Vec ct₂ l le_rfl

/-- Innermost-optimized `HomCompLOPT` (`main.tex:402`). -/
noncomputable def homCompLOpt {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWEWord n l) : TLWECiphertext n :=
  let t₁Vec : TLWEWord n l := fun i ↦ homXNOR bs (ct₁ i) (ct₂ i)
  homCompMuxScan bs (tlweTrivial false) t₁Vec ct₂ l le_rfl

private lemma homCompMuxScan_eq_prefix {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (init : TLWECiphertext n) (ct₁ ct₂ : TLWEWord n l) :
    ∀ (k : ℕ) (hk : k ≤ l),
      homCompMuxScan bs init (fun i ↦ homXNOR bs (ct₁ i) (ct₂ i)) ct₂ k hk =
        homCompPrefix bs init ct₁ ct₂ k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [homCompMuxScan, homCompPrefix]
    rw [homCompMuxScan_eq_prefix bs init ct₁ ct₂ k (Nat.le_of_succ_le hk)]

/-- Exact ciphertext equivalence between `HomCompLeOPT` and `HomCompLE` (`main.tex:399`). -/
theorem homCompLEOpt_eq_homCompLE {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWEWord n l) :
    homCompLEOpt bs ct₁ ct₂ = homCompLE bs ct₁ ct₂ :=
  homCompMuxScan_eq_prefix bs (tlweTrivial true) ct₁ ct₂ l le_rfl

/-- Exact ciphertext equivalence between `HomCompLOPT` and `HomCompL` (`main.tex:402`). -/
theorem homCompLOpt_eq_homCompL {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWEWord n l) :
    homCompLOpt bs ct₁ ct₂ = homCompL bs ct₁ ct₂ :=
  homCompMuxScan_eq_prefix bs (tlweTrivial false) ct₁ ct₂ l le_rfl

private def cmpBool (init : Bool) (u v : ℕ) : Bool :=
  if init then decide (u ≤ v) else decide (u < v)

private lemma nat_mod_two_pow_succ (a k : ℕ) :
    a % 2 ^ (k + 1) = a % 2 ^ k + 2 ^ k * (a.testBit k).toNat := by
  have h1 := Nat.div_add_mod a (2 ^ k)
  have h2 := Nat.div_add_mod (a / 2 ^ k) 2
  have htb : (a.testBit k).toNat = (a / 2 ^ k) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (a / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hm : (a / 2 ^ k) % 2 = 1
    · simp [hm]
    · have hm0 : (a / 2 ^ k) % 2 = 0 := by omega
      simp [hm0]
  rw [htb]
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  have hdecomp : a = 2 ^ (k + 1) * ((a / 2 ^ k) / 2) +
      (a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2)) := by
    rw [hpow]
    calc
      a = 2 ^ k * (a / 2 ^ k) + a % 2 ^ k := h1.symm
      _ = 2 ^ k * (2 * ((a / 2 ^ k) / 2) + (a / 2 ^ k) % 2) + a % 2 ^ k := by rw [h2]
      _ = 2 ^ k * 2 * ((a / 2 ^ k) / 2) + (a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
        omega
  have hbound : a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2) < 2 ^ (k + 1) := by
    have hm1 : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hm2 : (a / 2 ^ k) % 2 ≤ 1 := by omega
    have hmul : 2 ^ k * ((a / 2 ^ k) % 2) ≤ 2 ^ k := by
      simpa using Nat.mul_le_mul_left (2 ^ k) hm2
    rw [hpow]
    omega
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]

private lemma cmpBool_step (init : Bool) (a b k : ℕ) :
    (if (a.testBit k == b.testBit k) then cmpBool init (a % 2 ^ k) (b % 2 ^ k)
      else b.testBit k) = cmpBool init (a % 2 ^ (k + 1)) (b % 2 ^ (k + 1)) := by
  have ha := nat_mod_two_pow_succ a k
  have hb := nat_mod_two_pow_succ b k
  have hma : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hmb : b % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  cases hta : a.testBit k <;> cases htb : b.testBit k <;> cases init <;>
    simp only [hta, htb, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero] at ha hb <;>
    simp only [cmpBool, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, ha, hb]
  all_goals
    first
    | (simp; omega)
    | (congr 1; exact propext (by omega))

private lemma homCompPrefix_valid {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    (init : Bool) {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    ∀ (k : ℕ) (hk : k ≤ l),
      IsValidTLWE s (1 / 16) (homCompPrefix bs (tlweTrivial init) ct₁ ct₂ k hk)
        (cmpBool init (x.toNat % 2 ^ k) (y.toNat % 2 ^ k))
  | 0, _ => by
    have h0 : cmpBool init (x.toNat % 2 ^ 0) (y.toNat % 2 ^ 0) = init := by
      cases init <;> simp [cmpBool, Nat.mod_one]
    rw [h0]
    exact isValidTLWE_trivial s init (by norm_num)
  | k + 1, hk => by
    have hprev := homCompPrefix_valid hbs init h₁ h₂ k (Nat.le_of_succ_le hk)
    let i : Fin l := ⟨k, hk⟩
    have hx : IsValidTLWE s (1 / 16) (ct₁ i) (x.toNat.testBit k) := by
      simpa [i, BitVec.getLsbD] using h₁.bit i
    have hy : IsValidTLWE s (1 / 16) (ct₂ i) (y.toNat.testBit k) := by
      simpa [i, BitVec.getLsbD] using h₂.bit i
    have ht₁ := homXNOR_valid hbs hx hy
    have hmux := homMUX_valid hbs ht₁ hprev hy
    rw [cmpBool_step init x.toNat y.toNat k] at hmux
    exact hmux

/-- **Theorem 1 (`thm:comple`, `appendix:proof_LE`, `main.tex:312, 700`)**:
Correctness of `HomCompLE`. For any `(1/16)`-valid TLWE encryptions of `x, y : BitVec l`,
`homCompLE bs ct₁ ct₂` is a `(1/16)`-valid TLWE encryption of `decide (x ≤ y)`. -/
theorem thm_homCompLE_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    IsValidTLWE s (1 / 16) (homCompLE bs ct₁ ct₂) (decide (x ≤ y)) := by
  have h := homCompPrefix_valid hbs true h₁ h₂ l le_rfl
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
  have hcmp : cmpBool true x.toNat y.toNat = decide (x ≤ y) := by
    simp [cmpBool, BitVec.le_def]
  simpa [homCompLE, hcmp] using h

/-- Decryption form of Theorem 1 (`thm:comple`): `Dec_s(HomCompLE(ct₁, ct₂)) = decide (x ≤ y)`. -/
theorem tlweDecrypt_homCompLE {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    tlweDecrypt s (homCompLE bs ct₁ ct₂) = decide (x ≤ y) :=
  tlweDecrypt_eq_of_isValid_sixteenth (thm_homCompLE_correct hbs h₁ h₂)

/-- **Corollary 1 (`cor:compl`, `appendix:proof_L`, `main.tex:318, 704`)**:
Correctness of `HomCompL`. Initializing `t₂` to `tlweTrivial false` yields a `(1/16)`-valid TLWE
encryption of `decide (x < y)`. -/
theorem cor_homCompL_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    IsValidTLWE s (1 / 16) (homCompL bs ct₁ ct₂) (decide (x < y)) := by
  have h := homCompPrefix_valid hbs false h₁ h₂ l le_rfl
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
  have hcmp : cmpBool false x.toNat y.toNat = decide (x < y) := by
    simp [cmpBool, BitVec.lt_def]
  simpa [homCompL, hcmp] using h

/-- Decryption form of Corollary 1 (`cor:compl`): `Dec_s(HomCompL(ct₁, ct₂)) = decide (x < y)`. -/
theorem tlweDecrypt_homCompL {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    tlweDecrypt s (homCompL bs ct₁ ct₂) = decide (x < y) :=
  tlweDecrypt_eq_of_isValid_sixteenth (cor_homCompL_correct hbs h₁ h₂)

/-- Correctness of innermost-optimized `HomCompLeOPT` (`main.tex:399`). -/
theorem homCompLEOpt_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    IsValidTLWE s (1 / 16) (homCompLEOpt bs ct₁ ct₂) (decide (x ≤ y)) := by
  rw [homCompLEOpt_eq_homCompLE]
  exact thm_homCompLE_correct hbs h₁ h₂

/-- Correctness of innermost-optimized `HomCompLOPT` (`main.tex:402`). -/
theorem homCompLOpt_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    IsValidTLWE s (1 / 16) (homCompLOpt bs ct₁ ct₂) (decide (x < y)) := by
  rw [homCompLOpt_eq_homCompL]
  exact cor_homCompL_correct hbs h₁ h₂

/-! ### 2. Pairwise Binary-Tree Parallel Reduction (used by `HomEqOPT` and `HomSumOPT`) -/

/-- One round of pairwise parallel reduction on a list (`main.tex:405, 449-457`). -/
def pairwiseReduceStep {α : Type*} (op : α → α → α) : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest => op a b :: pairwiseReduceStep op rest

/-- Length of one pairwise reduction round is `(xs.length + 1) / 2`. -/
@[simp]
theorem length_pairwiseReduceStep {α : Type*} (op : α → α → α) :
    ∀ xs : List α, (pairwiseReduceStep op xs).length = (xs.length + 1) / 2
  | [] => by simp [pairwiseReduceStep]
  | [_] => by simp [pairwiseReduceStep]
  | a :: b :: rest => by
    simp only [pairwiseReduceStep, List.length_cons, length_pairwiseReduceStep op rest]
    omega

/-- Number of parallel pairwise reduction rounds required to reduce a list of length `m`
(`main.tex:405, 449-457`). -/
def treeReduceDepth : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
    have : (m + 2 + 1) / 2 < m + 2 := by omega
    treeReduceDepth ((m + 2 + 1) / 2) + 1
termination_by m => m

/-- Exact logarithmic parallel depth: `treeReduceDepth m = Nat.clog 2 m` (`main.tex:405, 457`). -/
theorem treeReduceDepth_eq_clog : ∀ m : ℕ, treeReduceDepth m = Nat.clog 2 m
  | 0 => by simp [treeReduceDepth]
  | 1 => by simp [treeReduceDepth]
  | m + 2 => by
    have hlt : (m + 2 + 1) / 2 < m + 2 := by omega
    conv_lhs => rw [treeReduceDepth]
    rw [treeReduceDepth_eq_clog ((m + 2 + 1) / 2)]
    have hclog := Nat.clog_of_two_le (b := 2) (n := m + 2) (by decide) (by omega)
    have hdiv : (m + 2 + 2 - 1) / 2 = (m + 2 + 1) / 2 := by omega
    rw [hdiv] at hclog
    exact hclog.symm
termination_by m => m

/-- Parallel pairwise binary-tree reduction (`main.tex:405, 449-457`). -/
def treeReduce {α : Type*} (op : α → α → α) (default : α) : List α → α
  | [] => default
  | [a] => a
  | a :: b :: rest =>
    have : (pairwiseReduceStep op (a :: b :: rest)).length < (a :: b :: rest).length := by
      simp only [length_pairwiseReduceStep, List.length_cons]
      omega
    treeReduce op default (pairwiseReduceStep op (a :: b :: rest))
termination_by xs => xs.length

private lemma forall₂_pairwiseReduceStep {n : ℕ} {s : TLWESecretKey n}
    {op : TLWECiphertext n → TLWECiphertext n → TLWECiphertext n} {f : Bool → Bool → Bool}
    (hop : ∀ c₁ c₂ b₁ b₂,
      IsValidTLWE s (1 / 16) c₁ b₁ → IsValidTLWE s (1 / 16) c₂ b₂ →
        IsValidTLWE s (1 / 16) (op c₁ c₂) (f b₁ b₂)) :
    ∀ {cts : List (TLWECiphertext n)} {bs : List Bool},
      List.Forall₂ (IsValidTLWE s (1 / 16)) cts bs →
        List.Forall₂ (IsValidTLWE s (1 / 16)) (pairwiseReduceStep op cts) (pairwiseReduceStep f bs)
  | [], [], .nil => .nil
  | [_], [_], .cons h .nil => .cons h .nil
  | _ :: _ :: _, _ :: _ :: _, .cons h₁ (.cons h₂ hrest) =>
    .cons (hop _ _ _ _ h₁ h₂) (forall₂_pairwiseReduceStep hop hrest)

private lemma foldr_pairwiseReduceStep {f : Bool → Bool → Bool} {idBit : Bool}
    (hassoc : ∀ a b c, f (f a b) c = f a (f b c)) :
    ∀ bs : List Bool, (pairwiseReduceStep f bs).foldr f idBit = bs.foldr f idBit
  | [] => by simp [pairwiseReduceStep]
  | [_] => rfl
  | a :: b :: rest => by
    simp only [pairwiseReduceStep, List.foldr_cons, foldr_pairwiseReduceStep hassoc rest, hassoc]

/-- Correctness of parallel binary-tree reduction for any associative Boolean gate `op` with
right-identity `idBit`: preserves `(1/16)`-validity and agrees with `List.foldr f idBit`. -/
theorem treeReduce_valid {n : ℕ} {s : TLWESecretKey n}
    {op : TLWECiphertext n → TLWECiphertext n → TLWECiphertext n} {f : Bool → Bool → Bool}
    {idBit : Bool} (hassoc : ∀ a b c, f (f a b) c = f a (f b c))
    (hid : ∀ a, f a idBit = a)
    (hop : ∀ c₁ c₂ b₁ b₂,
      IsValidTLWE s (1 / 16) c₁ b₁ → IsValidTLWE s (1 / 16) c₂ b₂ →
        IsValidTLWE s (1 / 16) (op c₁ c₂) (f b₁ b₂)) :
    ∀ {cts : List (TLWECiphertext n)} {bs : List Bool},
      List.Forall₂ (IsValidTLWE s (1 / 16)) cts bs →
        IsValidTLWE s (1 / 16) (treeReduce op (tlweTrivial idBit) cts) (bs.foldr f idBit)
  | [], [], .nil => by
    simpa [treeReduce] using isValidTLWE_trivial s idBit (by norm_num)
  | [c], [b], .cons h .nil => by
    simpa [treeReduce, hid] using h
  | c₁ :: c₂ :: crest, b₁ :: b₂ :: brest, .cons h₁ (.cons h₂ hrest) => by
    have hstep := forall₂_pairwiseReduceStep hop (.cons h₁ (.cons h₂ hrest))
    have hlt : (pairwiseReduceStep op (c₁ :: c₂ :: crest)).length <
        (c₁ :: c₂ :: crest).length := by
      simp only [length_pairwiseReduceStep, List.length_cons]
      omega
    have hrec := treeReduce_valid hassoc hid hop hstep
    rw [foldr_pairwiseReduceStep hassoc (b₁ :: b₂ :: brest)] at hrec
    simpa [treeReduce] using hrec
termination_by cts _ _ => cts.length

/-! ### 3. Homomorphic Equality (`HomEQ` and `HomEqOPT`) -/

/-- Sequential `HomEQ` (`Algorithm~\ref{alg:HomEQ}`, `main.tex:327-330`): computes bitwise
`HomXNOR(ct₁[i], ct₂[i])` and folds with `HomAND`. -/
noncomputable def homEQ {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWEWord n l) : TLWECiphertext n :=
  (List.ofFn fun i : Fin l ↦ homXNOR bs (ct₁ i) (ct₂ i)).foldr (homAND bs) (tlweTrivial true)

/-- Parallel-optimized `HomEqOPT` (`main.tex:405`): computes all `l` `HomXNOR` gates in parallel
and reduces them via pairwise `HomAND` binary-tree reduction of depth `Nat.clog 2 l`. -/
noncomputable def homEQOpt {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWEWord n l) : TLWECiphertext n :=
  treeReduce (homAND bs) (tlweTrivial true)
    (List.ofFn fun i : Fin l ↦ homXNOR bs (ct₁ i) (ct₂ i))

private lemma forall₂_ofFn {α β : Type*} {R : α → β → Prop} :
    ∀ {m : ℕ} {f : Fin m → α} {g : Fin m → β},
      (∀ i : Fin m, R (f i) (g i)) → List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | _ + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (forall₂_ofFn fun i ↦ h i.succ)

private lemma foldr_and_eq_true_iff :
    ∀ bs : List Bool, bs.foldr (· && ·) true = true ↔ ∀ b ∈ bs, b = true
  | [] => by simp
  | b :: rest => by
    simp [foldr_and_eq_true_iff rest]

private lemma foldr_and_ofFn_eq {l : ℕ} (x y : BitVec l) :
    (List.ofFn fun i : Fin l ↦ (x.getLsbD i.val == y.getLsbD i.val)).foldr (· && ·) true =
      decide (x = y) := by
  have hall : (List.ofFn fun i : Fin l ↦ (x.getLsbD i.val == y.getLsbD i.val)).foldr
      (· && ·) true = true ↔ ∀ i : Fin l, x.getLsbD i.val = y.getLsbD i.val := by
    rw [foldr_and_eq_true_iff]
    simp [List.mem_ofFn]
  by_cases heq : x = y
  · rw [decide_eq_true heq]
    subst heq
    exact hall.mpr fun _ ↦ rfl
  · rw [decide_eq_false heq]
    cases hval : (List.ofFn fun i : Fin l ↦ (x.getLsbD i.val == y.getLsbD i.val)).foldr
        (· && ·) true
    · rfl
    · exact False.elim (heq (BitVec.eq_of_getLsbD_eq fun i hi ↦ hall.mp hval ⟨i, hi⟩))

private lemma foldr_homAND_valid {n : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs) :
    ∀ {cts : List (TLWECiphertext n)} {bits : List Bool},
      List.Forall₂ (IsValidTLWE s (1 / 16)) cts bits →
        IsValidTLWE s (1 / 16) (cts.foldr (homAND bs) (tlweTrivial true))
          (bits.foldr (· && ·) true)
  | [], [], .nil => isValidTLWE_trivial s true (by norm_num)
  | _ :: _, _ :: _, .cons h hrest =>
    homAND_valid hbs h (foldr_homAND_valid hbs hrest)

/-- **Lemma 1 (`lem:EQ`, `appendix:proof_EQ`, `main.tex:330, 708`)**:
Correctness of `HomEQ`: outputs a `(1/16)`-valid TLWE encryption of `decide (x = y)`. -/
theorem lem_homEQ_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    IsValidTLWE s (1 / 16) (homEQ bs ct₁ ct₂) (decide (x = y)) := by
  have hf₂ : List.Forall₂ (IsValidTLWE s (1 / 16))
      (List.ofFn fun i : Fin l ↦ homXNOR bs (ct₁ i) (ct₂ i))
      (List.ofFn fun i : Fin l ↦ (x.getLsbD i.val == y.getLsbD i.val)) :=
    forall₂_ofFn fun i ↦ homXNOR_valid hbs (h₁.bit i) (h₂.bit i)
  have hres := foldr_homAND_valid hbs hf₂
  rw [foldr_and_ofFn_eq x y] at hres
  exact hres

/-- Decryption form of Lemma 1 (`lem:EQ`): `Dec_s(HomEQ(ct₁, ct₂)) = decide (x = y)`. -/
theorem tlweDecrypt_homEQ {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    tlweDecrypt s (homEQ bs ct₁ ct₂) = decide (x = y) :=
  tlweDecrypt_eq_of_isValid_sixteenth (lem_homEQ_correct hbs h₁ h₂)

/-- Correctness of parallel-optimized `HomEqOPT` (`main.tex:405`). -/
theorem homEQOpt_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ct₁ ct₂ : TLWEWord n l} {x y : BitVec l}
    (h₁ : IsValidTLWEWord s (1 / 16) ct₁ x) (h₂ : IsValidTLWEWord s (1 / 16) ct₂ y) :
    IsValidTLWE s (1 / 16) (homEQOpt bs ct₁ ct₂) (decide (x = y)) := by
  have hf₂ : List.Forall₂ (IsValidTLWE s (1 / 16))
      (List.ofFn fun i : Fin l ↦ homXNOR bs (ct₁ i) (ct₂ i))
      (List.ofFn fun i : Fin l ↦ (x.getLsbD i.val == y.getLsbD i.val)) :=
    forall₂_ofFn fun i ↦ homXNOR_valid hbs (h₁.bit i) (h₂.bit i)
  have htr := treeReduce_valid (s := s) (op := homAND bs) (f := (· && ·)) (idBit := true)
    (fun a b c ↦ Bool.and_assoc a b c) (fun a ↦ Bool.and_true a)
    (fun _ _ _ _ ha hb ↦ homAND_valid hbs ha hb) hf₂
  rw [foldr_and_ofFn_eq x y] at htr
  exact htr

/-- Parallel reduction depth of `HomEqOPT` on `l`-bit inputs is `Nat.clog 2 l` (`main.tex:405`). -/
theorem homEQOpt_depth (l : ℕ) :
    treeReduceDepth (List.ofFn fun _ : Fin l ↦ ()).length = Nat.clog 2 l := by
  simp [treeReduceDepth_eq_clog]

/-! ### 4. Operational Modes: `IntV`, `CoV`, and `IdM` -/

/-- A 2D geographic bounding box `(x_left, x_right) × (y_left, y_right)` for Interval Validation
(`main.tex:297-300`). -/
@[ext]
structure IntVBox (l : ℕ) where
  /-- Lower bound on latitude `x_left`. -/
  xLeft : BitVec l
  /-- Strict upper bound on latitude `x_right`. -/
  xRight : BitVec l
  /-- Lower bound on longitude `y_left`. -/
  yLeft : BitVec l
  /-- Strict upper bound on longitude `y_right`. -/
  yRight : BitVec l

/-- Plaintext interval membership condition `x_left ≤ x < x_right ∧ y_left ≤ y < y_right`
(`main.tex:300`). -/
def IntVBox.contains {l : ℕ} (box : IntVBox l) (x y : BitVec l) : Prop :=
  box.xLeft ≤ x ∧ x < box.xRight ∧ box.yLeft ≤ y ∧ y < box.yRight

/-- Characterization of 2D interval membership (`main.tex:300`). -/
theorem IntVBox.contains_iff {l : ℕ} (box : IntVBox l) (x y : BitVec l) :
    box.contains x y ↔ box.xLeft ≤ x ∧ x < box.xRight ∧ box.yLeft ≤ y ∧ y < box.yRight :=
  Iff.rfl

instance instDecidableIntVBoxContains {l : ℕ} (box : IntVBox l) (x y : BitVec l) :
    Decidable (box.contains x y) :=
  inferInstanceAs (Decidable (box.xLeft ≤ x ∧ x < box.xRight ∧ box.yLeft ≤ y ∧ y < box.yRight))

/-- Encrypted 2D bounding box `(Enc(x_left), Enc(x_right), Enc(y_left), Enc(y_right))`. -/
@[ext]
structure EncryptedIntVBox (n l : ℕ) where
  /-- Encrypted lower latitude bound. -/
  xLeft : TLWEWord n l
  /-- Encrypted upper latitude bound. -/
  xRight : TLWEWord n l
  /-- Encrypted lower longitude bound. -/
  yLeft : TLWEWord n l
  /-- Encrypted upper longitude bound. -/
  yRight : TLWEWord n l

/-- Validity of an encrypted 2D bounding box encrypting `box`. -/
def IsValidEncryptedIntVBox {n l : ℕ} (s : TLWESecretKey n) (B : ℝ)
    (enc : EncryptedIntVBox n l) (box : IntVBox l) : Prop :=
  IsValidTLWEWord s B enc.xLeft box.xLeft ∧
  IsValidTLWEWord s B enc.xRight box.xRight ∧
  IsValidTLWEWord s B enc.yLeft box.yLeft ∧
  IsValidTLWEWord s B enc.yRight box.yRight

/-- Construct `IsValidEncryptedIntVBox` from validity of its four encrypted bounds. -/
theorem isValidEncryptedIntVBox_intro {n l : ℕ} {s : TLWESecretKey n} {B : ℝ}
    {enc : EncryptedIntVBox n l} {box : IntVBox l}
    (hxL : IsValidTLWEWord s B enc.xLeft box.xLeft)
    (hxR : IsValidTLWEWord s B enc.xRight box.xRight)
    (hyL : IsValidTLWEWord s B enc.yLeft box.yLeft)
    (hyR : IsValidTLWEWord s B enc.yRight box.yRight) :
    IsValidEncryptedIntVBox s B enc box :=
  ⟨hxL, hxR, hyL, hyR⟩

/-- Interval Validation `IntV` (`Algorithm~\ref{alg:InterValid}`, `main.tex:296-305, 419-428`). -/
noncomputable def intV {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (enc : EncryptedIntVBox n l) (x y : TLWEWord n l) : TLWECiphertext n :=
  let vxLeft := homCompLE bs enc.xLeft x
  let vxRight := homCompL bs x enc.xRight
  let vyLeft := homCompLE bs enc.yLeft y
  let vyRight := homCompL bs y enc.yRight
  let vx := homAND bs vxLeft vxRight
  let vy := homAND bs vyLeft vyRight
  homAND bs vx vy

/-- Optimized Interval Validation `IntV` using `HomCompLeOPT` / `HomCompLOPT`
(`main.tex:419-428`). -/
noncomputable def intVOpt {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (enc : EncryptedIntVBox n l) (x y : TLWEWord n l) : TLWECiphertext n :=
  let vxLeft := homCompLEOpt bs enc.xLeft x
  let vxRight := homCompLOpt bs x enc.xRight
  let vyLeft := homCompLEOpt bs enc.yLeft y
  let vyRight := homCompLOpt bs y enc.yRight
  let vx := homAND bs vxLeft vxRight
  let vy := homAND bs vyLeft vyRight
  homAND bs vx vy

/-- Exact ciphertext equality between `intVOpt` and `intV`. -/
theorem intVOpt_eq_intV {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (enc : EncryptedIntVBox n l) (x y : TLWEWord n l) :
    intVOpt bs enc x y = intV bs enc x y := by
  simp only [intVOpt, intV, homCompLEOpt_eq_homCompLE, homCompLOpt_eq_homCompL]

/-- **Theorem 2 (`thm:bb1`, `appendix:proof_bb1`, `main.tex:321, 712`)**:
Correctness of Interval Validation (`IntV`): outputs a `(1/16)`-valid TLWE encryption of
`decide (x_left ≤ x ∧ x < x_right ∧ y_left ≤ y ∧ y < y_right)`. -/
theorem thm_intV_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {enc : EncryptedIntVBox n l} {box : IntVBox l} {encX encY : TLWEWord n l} {x y : BitVec l}
    (hbox : IsValidEncryptedIntVBox s (1 / 16) enc box)
    (hx : IsValidTLWEWord s (1 / 16) encX x) (hy : IsValidTLWEWord s (1 / 16) encY y) :
    IsValidTLWE s (1 / 16) (intV bs enc encX encY) (decide (box.contains x y)) := by
  rcases hbox with ⟨hxL, hxR, hyL, hyR⟩
  have h1 := thm_homCompLE_correct hbs hxL hx
  have h2 := cor_homCompL_correct hbs hx hxR
  have h3 := thm_homCompLE_correct hbs hyL hy
  have h4 := cor_homCompL_correct hbs hy hyR
  have hcomb := homAND_valid hbs (homAND_valid hbs h1 h2) (homAND_valid hbs h3 h4)
  have hbool : ((decide (box.xLeft ≤ x) && decide (x < box.xRight)) &&
      (decide (box.yLeft ≤ y) && decide (y < box.yRight))) = decide (box.contains x y) := by
    simp only [IntVBox.contains, Bool.and_assoc]
    by_cases h1 : box.xLeft ≤ x <;> by_cases h2 : x < box.xRight <;>
      by_cases h3 : box.yLeft ≤ y <;> by_cases h4 : y < box.yRight <;>
      simp [h1, h2, h3, h4]
  rw [hbool] at hcomb
  exact hcomb

/-- Decryption form of Theorem 2 (`thm:bb1`). -/
theorem tlweDecrypt_intV {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {enc : EncryptedIntVBox n l} {box : IntVBox l} {encX encY : TLWEWord n l} {x y : BitVec l}
    (hbox : IsValidEncryptedIntVBox s (1 / 16) enc box)
    (hx : IsValidTLWEWord s (1 / 16) encX x) (hy : IsValidTLWEWord s (1 / 16) encY y) :
    tlweDecrypt s (intV bs enc encX encY) = decide (box.contains x y) :=
  tlweDecrypt_eq_of_isValid_sixteenth (thm_intV_correct hbs hbox hx hy)

/-- `d`-dimensional generalization of Interval Validation (`main.tex:208, 428, 466`): checks
`left i ≤ coord i < right i` across all `d` coordinate axes. -/
noncomputable def intVDim {n d l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encLeft encRight encCoord : Fin d → TLWEWord n l) : TLWECiphertext n :=
  treeReduce (homAND bs) (tlweTrivial true)
    (List.ofFn fun j : Fin d ↦
      homAND bs (homCompLE bs (encLeft j) (encCoord j)) (homCompL bs (encCoord j) (encRight j)))

/-- Correctness of `d`-dimensional Interval Validation (`main.tex:208, 428`). -/
theorem intVDim_correct {n d l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {encLeft encRight encCoord : Fin d → TLWEWord n l} {left right coord : Fin d → BitVec l}
    (hL : ∀ j, IsValidTLWEWord s (1 / 16) (encLeft j) (left j))
    (hR : ∀ j, IsValidTLWEWord s (1 / 16) (encRight j) (right j))
    (hC : ∀ j, IsValidTLWEWord s (1 / 16) (encCoord j) (coord j)) :
    IsValidTLWE s (1 / 16) (intVDim bs encLeft encRight encCoord)
      (decide (∀ j : Fin d, left j ≤ coord j ∧ coord j < right j)) := by
  have hf₂ : List.Forall₂ (IsValidTLWE s (1 / 16))
      (List.ofFn fun j : Fin d ↦
        homAND bs (homCompLE bs (encLeft j) (encCoord j)) (homCompL bs (encCoord j) (encRight j)))
      (List.ofFn fun j : Fin d ↦ decide (left j ≤ coord j) && decide (coord j < right j)) :=
    forall₂_ofFn fun j ↦ homAND_valid hbs (thm_homCompLE_correct hbs (hL j) (hC j))
      (cor_homCompL_correct hbs (hC j) (hR j))
  have htr := treeReduce_valid (s := s) (op := homAND bs) (f := (· && ·)) (idBit := true)
    (fun a b c ↦ Bool.and_assoc a b c) (fun a ↦ Bool.and_true a)
    (fun _ _ _ _ ha hb ↦ homAND_valid hbs ha hb) hf₂
  have hfold : (List.ofFn fun j : Fin d ↦
      decide (left j ≤ coord j) && decide (coord j < right j)).foldr (· && ·) true =
      decide (∀ j : Fin d, left j ≤ coord j ∧ coord j < right j) := by
    have hall : (List.ofFn fun j : Fin d ↦
        decide (left j ≤ coord j) && decide (coord j < right j)).foldr (· && ·) true = true ↔
        ∀ j : Fin d, left j ≤ coord j ∧ coord j < right j := by
      rw [foldr_and_eq_true_iff]
      simp [List.mem_ofFn]
    by_cases hprop : ∀ j : Fin d, left j ≤ coord j ∧ coord j < right j
    · rw [decide_eq_true hprop]
      exact hall.mpr hprop
    · rw [decide_eq_false hprop]
      cases hval : (List.ofFn fun j : Fin d ↦
          decide (left j ≤ coord j) && decide (coord j < right j)).foldr (· && ·) true
      · rfl
      · exact False.elim (hprop (hall.mp hval))
  rw [hfold] at htr
  exact htr

/-- A 2D target coordinate `(x, y)` for Coordinate Validation (`CoV`, `main.tex:326-336`). -/
@[ext]
structure CoVPoint (l : ℕ) where
  /-- Target latitude coordinate. -/
  x : BitVec l
  /-- Target longitude coordinate. -/
  y : BitVec l

/-- Plaintext coordinate equality `x = pt.x ∧ y = pt.y` (`main.tex:327`). -/
def CoVPoint.matches {l : ℕ} (pt : CoVPoint l) (x y : BitVec l) : Prop :=
  x = pt.x ∧ y = pt.y

/-- Characterization of 2D coordinate matching (`main.tex:327`). -/
theorem CoVPoint.matches_iff {l : ℕ} (pt : CoVPoint l) (x y : BitVec l) :
    pt.matches x y ↔ x = pt.x ∧ y = pt.y :=
  Iff.rfl

instance instDecidableCoVPointMatches {l : ℕ} (pt : CoVPoint l) (x y : BitVec l) :
    Decidable (pt.matches x y) :=
  inferInstanceAs (Decidable (x = pt.x ∧ y = pt.y))

/-- Encrypted 2D target coordinate `(Enc(x_i), Enc(y_i))`. -/
@[ext]
structure EncryptedCoVPoint (n l : ℕ) where
  /-- Encrypted target latitude. -/
  x : TLWEWord n l
  /-- Encrypted target longitude. -/
  y : TLWEWord n l

/-- Validity of an encrypted 2D coordinate encrypting `pt`. -/
def IsValidEncryptedCoVPoint {n l : ℕ} (s : TLWESecretKey n) (B : ℝ)
    (enc : EncryptedCoVPoint n l) (pt : CoVPoint l) : Prop :=
  IsValidTLWEWord s B enc.x pt.x ∧ IsValidTLWEWord s B enc.y pt.y

/-- Construct `IsValidEncryptedCoVPoint` from validity of its two encrypted coordinates. -/
theorem isValidEncryptedCoVPoint_intro {n l : ℕ} {s : TLWESecretKey n} {B : ℝ}
    {enc : EncryptedCoVPoint n l} {pt : CoVPoint l}
    (hx : IsValidTLWEWord s B enc.x pt.x) (hy : IsValidTLWEWord s B enc.y pt.y) :
    IsValidEncryptedCoVPoint s B enc pt :=
  ⟨hx, hy⟩

/-- Coordinate Validation `CoV` (`Algorithm~\ref{alg:BB2}`, `main.tex:326-336, 430-431`). -/
noncomputable def coV {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (enc : EncryptedCoVPoint n l) (x y : TLWEWord n l) : TLWECiphertext n :=
  homAND bs (homEQ bs x enc.x) (homEQ bs y enc.y)

/-- Parallel-optimized Coordinate Validation `CoV` using `HomEqOPT` (`main.tex:405, 430-431`). -/
noncomputable def coVOpt {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (enc : EncryptedCoVPoint n l) (x y : TLWEWord n l) : TLWECiphertext n :=
  homAND bs (homEQOpt bs x enc.x) (homEQOpt bs y enc.y)

/-- **Theorem (`thm:bb2`, `main.tex:336`)**:
Correctness of Coordinate Validation (`CoV`): outputs a `(1/16)`-valid TLWE encryption of
`decide (x = pt.x ∧ y = pt.y)`. -/
theorem thm_coV_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {enc : EncryptedCoVPoint n l} {pt : CoVPoint l} {encX encY : TLWEWord n l} {x y : BitVec l}
    (hpt : IsValidEncryptedCoVPoint s (1 / 16) enc pt)
    (hx : IsValidTLWEWord s (1 / 16) encX x) (hy : IsValidTLWEWord s (1 / 16) encY y) :
    IsValidTLWE s (1 / 16) (coV bs enc encX encY) (decide (pt.matches x y)) := by
  have hcomb := homAND_valid hbs (lem_homEQ_correct hbs hx hpt.1) (lem_homEQ_correct hbs hy hpt.2)
  have hbool : (decide (x = pt.x) && decide (y = pt.y)) = decide (pt.matches x y) := by
    simp only [CoVPoint.matches]
    by_cases h1 : x = pt.x <;> by_cases h2 : y = pt.y <;> simp [h1, h2]
  rw [hbool] at hcomb
  exact hcomb

/-- Decryption form of Theorem (`thm:bb2`) for `CoV`. -/
theorem tlweDecrypt_coV {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {enc : EncryptedCoVPoint n l} {pt : CoVPoint l} {encX encY : TLWEWord n l} {x y : BitVec l}
    (hpt : IsValidEncryptedCoVPoint s (1 / 16) enc pt)
    (hx : IsValidTLWEWord s (1 / 16) encX x) (hy : IsValidTLWEWord s (1 / 16) encY y) :
    tlweDecrypt s (coV bs enc encX encY) = decide (pt.matches x y) :=
  tlweDecrypt_eq_of_isValid_sixteenth (thm_coV_correct hbs hpt hx hy)

/-- Correctness of parallel-optimized `coVOpt`. -/
theorem coVOpt_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {enc : EncryptedCoVPoint n l} {pt : CoVPoint l} {encX encY : TLWEWord n l} {x y : BitVec l}
    (hpt : IsValidEncryptedCoVPoint s (1 / 16) enc pt)
    (hx : IsValidTLWEWord s (1 / 16) encX x) (hy : IsValidTLWEWord s (1 / 16) encY y) :
    IsValidTLWE s (1 / 16) (coVOpt bs enc encX encY) (decide (pt.matches x y)) := by
  have hcomb := homAND_valid hbs (homEQOpt_correct hbs hx hpt.1) (homEQOpt_correct hbs hy hpt.2)
  have hbool : (decide (x = pt.x) && decide (y = pt.y)) = decide (pt.matches x y) := by
    simp only [CoVPoint.matches]
    by_cases h1 : x = pt.x <;> by_cases h2 : y = pt.y <;> simp [h1, h2]
  rw [hbool] at hcomb
  exact hcomb

/-- `d`-dimensional generalization of Coordinate Validation (`main.tex:431, 466`). -/
noncomputable def coVDim {n d l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encTarget encCoord : Fin d → TLWEWord n l) : TLWECiphertext n :=
  treeReduce (homAND bs) (tlweTrivial true)
    (List.ofFn fun j : Fin d ↦ homEQOpt bs (encCoord j) (encTarget j))

/-- Correctness of `d`-dimensional Coordinate Validation. -/
theorem coVDim_correct {n d l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {encTarget encCoord : Fin d → TLWEWord n l} {target coord : Fin d → BitVec l}
    (hT : ∀ j, IsValidTLWEWord s (1 / 16) (encTarget j) (target j))
    (hC : ∀ j, IsValidTLWEWord s (1 / 16) (encCoord j) (coord j)) :
    IsValidTLWE s (1 / 16) (coVDim bs encTarget encCoord) (decide (coord = target)) := by
  have hf₂ : List.Forall₂ (IsValidTLWE s (1 / 16))
      (List.ofFn fun j : Fin d ↦ homEQOpt bs (encCoord j) (encTarget j))
      (List.ofFn fun j : Fin d ↦ decide (coord j = target j)) :=
    forall₂_ofFn fun j ↦ homEQOpt_correct hbs (hC j) (hT j)
  have htr := treeReduce_valid (s := s) (op := homAND bs) (f := (· && ·)) (idBit := true)
    (fun a b c ↦ Bool.and_assoc a b c) (fun a ↦ Bool.and_true a)
    (fun _ _ _ _ ha hb ↦ homAND_valid hbs ha hb) hf₂
  have hfold : (List.ofFn fun j : Fin d ↦ decide (coord j = target j)).foldr (· && ·) true =
      decide (coord = target) := by
    have hall : (List.ofFn fun j : Fin d ↦ decide (coord j = target j)).foldr (· && ·) true =
        true ↔ coord = target := by
      rw [foldr_and_eq_true_iff]
      simp [List.mem_ofFn, funext_iff]
    by_cases hprop : coord = target
    · rw [decide_eq_true hprop]
      exact hall.mpr hprop
    · rw [decide_eq_false hprop]
      cases hval : (List.ofFn fun j : Fin d ↦ decide (coord j = target j)).foldr (· && ·) true
      · rfl
      · exact False.elim (hprop (hall.mp hval))
  rw [hfold] at htr
  exact htr

/-- Identifier Matching `IdM` (`main.tex:274-277, 333-336`): directly evaluates `HomEQ` on the
encrypted identifier without an additional `HomAND`. -/
noncomputable def idM {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encLocId encClientId : TLWEWord n l) : TLWECiphertext n :=
  homEQ bs encClientId encLocId

/-- Parallel-optimized Identifier Matching `IdM` using `HomEqOPT`. -/
noncomputable def idMOpt {n l : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encLocId encClientId : TLWEWord n l) : TLWECiphertext n :=
  homEQOpt bs encClientId encLocId

/-- Correctness of Identifier Matching (`IdM`, `main.tex:277, 333-336`). -/
theorem cor_idM_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {encLocId encClientId : TLWEWord n l} {locId clientId : BitVec l}
    (hL : IsValidTLWEWord s (1 / 16) encLocId locId)
    (hC : IsValidTLWEWord s (1 / 16) encClientId clientId) :
    IsValidTLWE s (1 / 16) (idM bs encLocId encClientId) (decide (clientId = locId)) :=
  lem_homEQ_correct hbs hC hL

/-- Correctness of parallel-optimized Identifier Matching (`idMOpt`). -/
theorem idMOpt_correct {n l : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {encLocId encClientId : TLWEWord n l} {locId clientId : BitVec l}
    (hL : IsValidTLWEWord s (1 / 16) encLocId locId)
    (hC : IsValidTLWEWord s (1 / 16) encClientId clientId) :
    IsValidTLWE s (1 / 16) (idMOpt bs encLocId encClientId) (decide (clientId = locId)) :=
  homEQOpt_correct hbs hC hL

end Papers.arxiv_2506_12761
