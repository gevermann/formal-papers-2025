module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshav Sinha, Sumitra, Richa Kumari,
   Akashdeep Bhardwaj, Shawon Rahman, "Enhancing Distributed Authorization With Lagrange
   Interpolation And Attribute-Based Encryption", arXiv:2512.21525,
   https://arxiv.org/abs/2512.21525, DOI: https://doi.org/10.5121/ijcnc.2025.17608. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Algorithmic Time Complexity (Table 2) and Storage Overhead Comparison (Table 5)

This module formalizes the algorithmic complexity bounds in Section 3.4 Table 2 (`paper.md:355-372`)
and the storage overhead comparisons in Section 4.2.2 Table 5 (`paper.md:467-492`) of
*Enhancing Distributed Authorization With Lagrange Interpolation And Attribute-Based Encryption*
(`arXiv:2512.21525`):

- **Table 2 step counts and asymptotic `Asymptotics.IsBigO` bounds**:
  - Encryption pipeline: `LCG` (`O(count)`), `XOR` (`O(min(n₁, n₂))`), `InvolutionCipher` (`O(n)`),
    and combined `EncryptData` (`O(count + n)`).
  - Authorization & key-sharing pipeline: `KeyDistribution` (`O(n)`), `ShamirSecretSharing`
    (`O(n * k)`), `InterpolationFunction` (`O(k²)`), `GenerateParabolicEquation` (`O(1)`),
    `AuthorizationKeyReconstruction` (`O(1)`), and combined `MultipartyAuthorizationKeyGeneration`
    (`O(n + n * k + k² + 1)`).
- **Table 5 storage overhead comparisons**:
  - User-side storage `(n + 1) * |p|` vs. DAC-MACS `(n_AA + 3) * |p|` and Sinha et al.
    `(m + 1) * |P_i|`.
  - Organization-server storage `(t_c + 1) * |p|` vs. DAC-MACS `(3 t_c + 3) * |p|` (exact factor-3
    reduction) and Sinha et al. `(K_c + 1) * |P_i|`.
-/

public section

namespace Papers.arxiv_2512_21525

open Asymptotics Filter

/-! ## 1. Proposed Algorithm Step Counts and Asymptotic Bounds (Table 2, `paper.md:355-372`) -/

/-- Exact iteration step count of `LCG` generating `count` random bits (Table 2, row 1). -/
def lcgSteps (count : ℕ) : ℕ := count

/-- Exact iteration step count of `XOR` on bit lists of lengths `n₁, n₂` (Table 2, row 2). -/
def xorSteps (n₁ n₂ : ℕ) : ℕ := min n₁ n₂

/-- Exact iteration step count of `InvolutionCipher` on a bit list of length `n`
(Table 2, row 3). -/
def involutionSteps (n : ℕ) : ℕ := n

/-- Combined step count of `EncryptData` (`LCG` + `XOR` + `InvolutionCipher`, Table 2, row 4). -/
def encryptDataSteps (count n : ℕ) : ℕ :=
  lcgSteps count + xorSteps n count + involutionSteps (min n count)

/-- Iteration step count of `KeyDistribution` over `n` participants (Table 2, row 5). -/
def keyDistributionSteps (n : ℕ) : ℕ := n

/-- Step count of `ShamirSecretSharing`: generating `k - 1` random coefficients plus evaluating a
degree-`(k - 1)` polynomial at `n` participant points (Table 2, row 6). -/
def shamirShareSteps (n k : ℕ) : ℕ := (k - 1) + n * k

/-- Step count of `InterpolationFunction` with nested loops of length `k` (Table 2, row 7). -/
def interpolationSteps (k : ℕ) : ℕ := k * k

/-- Constant step count of `GenerateParabolicEquation` (Table 2, row 8). -/
def parabolicGenSteps : ℕ := 1

/-- Constant step count of `AuthorizationKeyReconstruction` with fixed `k = 3` (Table 2, row 9). -/
def authReconstructSteps : ℕ := 1

/-- Combined step count of `MultipartyAuthorizationKeyGeneration` (Table 2, row 10). -/
def multipartyKeyGenSteps (n k : ℕ) : ℕ :=
  keyDistributionSteps n + shamirShareSteps n k + interpolationSteps k +
    parabolicGenSteps + authReconstructSteps

/-- Explicit linear bound `encryptDataSteps count n ≤ 3 * (count + n)` (Table 2, row 4). -/
theorem encryptDataSteps_le (count n : ℕ) :
    encryptDataSteps count n ≤ 3 * (count + n) := by
  unfold encryptDataSteps lcgSteps xorSteps involutionSteps
  omega

/-- Asymptotic `O(count + n)` complexity of `EncryptData` along any parameter family
`(count t, n t)` (Table 2, row 4, `paper.md:361,371`). -/
theorem encryptDataSteps_isBigO {ι : Type*} (l : Filter ι) (count n : ι → ℕ) :
    (fun t => (encryptDataSteps (count t) (n t) : ℝ)) =O[l]
      (fun t => ((count t + n t : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 3 (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast encryptDataSteps_le (count t) (n t)

/-- Explicit bound `shamirShareSteps n k ≤ 2 * (n * k)` whenever `1 ≤ n` (Table 2, row 6). -/
theorem shamirShareSteps_le {n k : ℕ} (hn : 1 ≤ n) :
    shamirShareSteps n k ≤ 2 * (n * k) := by
  unfold shamirShareSteps
  have hk : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
  omega

/-- Asymptotic `O(n * k)` complexity of `ShamirSecretSharing` along any parameter family with
`1 ≤ n t` (Table 2, row 6, `paper.md:363`). -/
theorem shamirShareSteps_isBigO {ι : Type*} (l : Filter ι) {n k : ι → ℕ}
    (hn : ∀ᶠ t in l, 1 ≤ n t) :
    (fun t => (shamirShareSteps (n t) (k t) : ℝ)) =O[l]
      (fun t => ((n t * k t : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 2 (hn.mono fun t ht => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast shamirShareSteps_le ht

/-- Asymptotic `O(k²)` complexity of `InterpolationFunction` (Table 2, row 7, `paper.md:364`). -/
theorem interpolationSteps_isBigO {ι : Type*} (l : Filter ι) (k : ι → ℕ) :
    (fun t => (interpolationSteps (k t) : ℝ)) =O[l] (fun t => ((k t ^ 2 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  unfold interpolationSteps
  rw [sq]

/-- Explicit bound `multipartyKeyGenSteps n k ≤ 2 * (n + n * k + k ^ 2 + 1)` whenever `1 ≤ n`
(Table 2, row 10, `paper.md:367,371`). -/
theorem multipartyKeyGenSteps_le {n k : ℕ} (hn : 1 ≤ n) :
    multipartyKeyGenSteps n k ≤ 2 * (n + n * k + k ^ 2 + 1) := by
  unfold multipartyKeyGenSteps keyDistributionSteps shamirShareSteps interpolationSteps
    parabolicGenSteps authReconstructSteps
  have hk : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
  rw [sq]
  omega

/-- Asymptotic `O(n + n * k + k² + 1)` complexity of `MultipartyAuthorizationKeyGeneration` along
any parameter family with `1 ≤ n t` (Table 2, row 10, `paper.md:367,371`). -/
theorem multipartyKeyGenSteps_isBigO {ι : Type*} (l : Filter ι) {n k : ι → ℕ}
    (hn : ∀ᶠ t in l, 1 ≤ n t) :
    (fun t => (multipartyKeyGenSteps (n t) (k t) : ℝ)) =O[l]
      (fun t => ((n t + n t * k t + k t ^ 2 + 1 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 2 (hn.mono fun t ht => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast multipartyKeyGenSteps_le ht

/-- Dominant-term bound: for `1 ≤ n` and `1 ≤ k`, the combined complexity `n + n * k + k² + 1` is
at most `3 * (n * k + k²)`. -/
theorem multipartyKeyGenSteps_dominant_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    multipartyKeyGenSteps n k ≤ 6 * (n * k + k ^ 2) := by
  have h1 := multipartyKeyGenSteps_le (k := k) hn
  have hn_le : n ≤ n * k := Nat.le_mul_of_pos_right n (by omega)
  have h1_le : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  omega

/-! ## 2. Storage Overhead Comparison (Table 5, `paper.md:467-492`) -/

/-- User-side storage overhead `(n_AA + 3) * |p|` in DAC-MACS [12] (Table 5, `paper.md:470`). -/
def userStorageDacMacs (nAA pSize : ℕ) : ℕ := (nAA + 3) * pSize

/-- User-side storage overhead `(m + 1) * |P_i|` in Sinha et al. [11] (Table 5, `paper.md:470`). -/
def userStorageSinha (m piSize : ℕ) : ℕ := (m + 1) * piSize

/-- User-side storage overhead `(n + 1) * |p|` in the proposed model (Table 5, `paper.md:470`). -/
def userStorageProposed (n pSize : ℕ) : ℕ := (n + 1) * pSize

/-- Organization-server storage overhead `(3 t_c + 3) * |p|` in DAC-MACS [12]
(Table 5, `paper.md:471`). -/
def serverStorageDacMacs (tc pSize : ℕ) : ℕ := (3 * tc + 3) * pSize

/-- Organization-server storage overhead `(K_c + 1) * |P_i|` in Sinha et al. [11]
(Table 5, `paper.md:471`). -/
def serverStorageSinha (kc piSize : ℕ) : ℕ := (kc + 1) * piSize

/-- Organization-server storage overhead `(t_c + 1) * |p|` in the proposed model
(Table 5, `paper.md:471`). -/
def serverStorageProposed (tc pSize : ℕ) : ℕ := (tc + 1) * pSize

/-- **Table 5 — User storage vs. DAC-MACS (`paper.md:470,489`)**:
whenever a user holds at most as many attributes as the authority manages (`n ≤ n_AA`), the
proposed model saves at least `2 * |p|` bits of user storage (strictly less for `0 < |p|`). -/
theorem userStorage_proposed_lt_dacMacs {n nAA pSize : ℕ} (hle : n ≤ nAA) (hp : 0 < pSize) :
    userStorageProposed n pSize + 2 * pSize ≤ userStorageDacMacs nAA pSize ∧
      userStorageProposed n pSize < userStorageDacMacs nAA pSize := by
  unfold userStorageProposed userStorageDacMacs
  have h1 : (n + 1) * pSize + 2 * pSize = (n + 3) * pSize := by ring
  have h2 : (n + 3) * pSize ≤ (nAA + 3) * pSize := Nat.mul_le_mul_right pSize (by omega)
  exact ⟨h1 ▸ h2, by omega⟩

/-- **Table 5 — User storage vs. Sinha et al. [11] (`paper.md:470,489`)**:
when `n ≤ m` and `|p| ≤ |P_i|` (e.g. 256-bit curve elements vs. 512–1024-bit pairing elements),
the proposed model's user storage is at most Sinha et al.'s, and strictly smaller when
`|p| < |P_i|`. -/
theorem userStorage_proposed_le_sinha {n m pSize piSize : ℕ} (hnm : n ≤ m) (hsz : pSize ≤ piSize) :
    userStorageProposed n pSize ≤ userStorageSinha m piSize ∧
      (pSize < piSize → userStorageProposed n pSize < userStorageSinha m piSize) := by
  unfold userStorageProposed userStorageSinha
  refine ⟨Nat.mul_le_mul (by omega) hsz, fun hlt => ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right pSize (by omega : n + 1 ≤ m + 1))
    (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos m))

/-- **Table 5 — Organization-server storage vs. DAC-MACS (`paper.md:471,491`)**:
the proposed model achieves an exact factor-of-3 reduction in server storage compared to DAC-MACS:
`serverStorageDacMacs tc pSize = 3 * serverStorageProposed tc pSize`. -/
theorem serverStorage_dacMacs_eq_three_mul_proposed (tc pSize : ℕ) :
    serverStorageDacMacs tc pSize = 3 * serverStorageProposed tc pSize := by
  unfold serverStorageDacMacs serverStorageProposed
  ring

/-- **Table 5 — Organization-server storage vs. Sinha et al. [11] (`paper.md:471,491`)**:
when `t_c ≤ K_c` and `|p| ≤ |P_i|`, the proposed server storage is at most Sinha et al.'s, and
strictly smaller whenever `|p| < |P_i|`. -/
theorem serverStorage_proposed_le_sinha {tc kc pSize piSize : ℕ}
    (htk : tc ≤ kc) (hsz : pSize ≤ piSize) :
    serverStorageProposed tc pSize ≤ serverStorageSinha kc piSize ∧
      (pSize < piSize → serverStorageProposed tc pSize < serverStorageSinha kc piSize) := by
  unfold serverStorageProposed serverStorageSinha
  refine ⟨Nat.mul_le_mul (by omega) hsz, fun hlt => ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right pSize (by omega : tc + 1 ≤ kc + 1))
    (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos kc))

/-- Concrete Table 5 numerical check with the paper's typical bit sizes `|p| = 256` bits,
`|P_i| = 512` bits (`paper.md:476-477`), and 10 attributes (`n = n_AA = m = t_c = K_c = 10`). -/
theorem table5_concrete_witness :
    userStorageProposed 10 256 = 2816 ∧
      userStorageDacMacs 10 256 = 3328 ∧
      userStorageSinha 10 512 = 5632 ∧
      serverStorageProposed 10 256 = 2816 ∧
      serverStorageDacMacs 10 256 = 8448 ∧
      serverStorageSinha 10 512 = 5632 := by
  decide

end Papers.arxiv_2512_21525
