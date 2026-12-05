module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Brož, Vladimír Sedláček, "XTS mode
   revisited: high hopes for key scopes?", arXiv:2502.18631, https://arxiv.org/abs/2502.18631.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.BitString.Collision
public import CslibFrontier.Probability.IID.Birthday
public import Papers.arxiv_2502_18631.AES128
public import Papers.arxiv_2502_18631.GF128
public import Papers.arxiv_2502_18631.XTS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security Limits of XTS Mode and Key-Scope Assignment Schemes

Formalizes Sections 4 and 5 (`main.tex:188-243`) of Brož and Sedláček (`arXiv:2502.18631`):

- **Section 4.1 (`sec:key-scopes`)**: the masked-input collision equation (1)
  `P_{N,j} ⊕ T_{N,j} = P_{N',j'} ⊕ T_{N',j'}` (`main.tex:194-196`), the CCA arbitrary-plaintext
  forgery attack (`main.tex:193-198`), birthday collision probability upper and lower bounds
  (`main.tex:200-205`) reusing `CslibFrontier.Probability.IID.Birthday` and
  `CslibFrontier.Probability.BitString.Collision`, and the exact IEEE 1619-2025 evaluations for
  `1 TiB` (`2^{36}` blocks, `2^{-56}`) and `256 TiB` (`2^{44}` blocks, `2^{-40}`).
- **Section 4.3 (`Distinct K, K_T`)**: Rogaway's chosen-ciphertext attack when `K = K_T` and
  `j = 0` (`main.tex:213-224`) — single-query tweak recovery, recovery of every sector tweak,
  known-plaintext and arbitrary-plaintext CCA forgery, and the proof that starting at `j ≥ 1`
  (up to `2^{128} - 2`) blocks the `C = 0` self-cancellation.
- **Section 5 (`sec:discussion`)**: linear versus rotating (`N mod m`) key-scope assignment
  schemes (`main.tex:237-243`) — exact per-key block bounds, non-uniformity of linear scopes,
  uniformity (at most one sector difference) of rotating scopes, and the sharp maximal device
  size characterization `S ≤ m * (B / J)`.

## Main definitions

- `IsTweakInputCollision`: Equation (1) (`main.tex:195`),
  `P_{N,j} ⊕ T_{N,j} = P_{N',j'} ⊕ T_{N',j'}`.
- `linearKeyIndex`, `rotatingKeyIndex`: linear and rotating key-scope schedules
  (`main.tex:239-241`).

## Main results

- `isTweakInputCollision_iff_ciphertext`, `ciphertext_xor_eq_plaintext_xor_of_collision`:
  ciphertext-side detection of Eq. (1).
- `cca_collision_forgery_from_tweaks`, `cca_collision_forgery_from_collision`: CCA forgery to
  any chosen plaintext `P*` (`main.tex:198`).
- `birthday_collision_prob_le_choose_div`, `birthday_collision_prob_le_sq_div`,
  `birthday_collision_prob_le_one_sub_exp`, `birthday_collision_prob_ge_min`,
  `xts_random_tweak_collision_le`, `xts_random_tweak_collision_ge`: birthday collision bounds
  on `BitString n` and XTS masked inputs (`main.tex:200-205`).
- `keyScope_1TiB_estimate`, `keyScope_256TiB_estimate`: exact evaluations `2^{-56}` and `2^{-40}`.
- `rogaway_same_key_tweak_recovery`, `rogaway_same_key_all_sector_tweaks`,
  `rogaway_same_key_known_plaintext_forgery`, `rogaway_same_key_cca_arbitrary_plaintext`,
  `rogaway_zero_ciphertext_attack_fails_of_pos`: Rogaway's `K = K_T, j = 0` attack and the
  `j ≥ 1` countermeasure (`main.tex:213-224`).
- `linearKeyScope_blocks_le`, `linearKeyScope_unused_keys`,
  `rotatingKeyScope_sector_count`, `rotatingKeyScope_uniform`,
  `rotatingKeyScope_blocks_le_iff_max_device_size`: key-scope assignment theorems
  (`main.tex:237-243`).
-/

public section

namespace Papers.arxiv_2502_18631

open Cslib Cslib.Probability

/-! ### Section 4.1: Equation (1) collision and CCA arbitrary-plaintext forgery -/

section CollisionAttack

variable {Key : Type*}

/-- **Equation (1) (`\label{collision}`, `main.tex:194-196`)**: two XTS block positions `(N, j)`
and `(N', j')` collide at the block-cipher input when
`P_{N,j} ⊕ T_{N,j} = P_{N',j'} ⊕ T_{N',j'}`. -/
def IsTweakInputCollision (E : Key → Equiv.Perm (BitString 128)) (K_T : Key)
    (N : BitString 128) (j : ℕ) (P : BitString 128)
    (N' : BitString 128) (j' : ℕ) (P' : BitString 128) : Prop :=
  P + xtsTweak E K_T N j = P' + xtsTweak E K_T N' j'

/-- Equation (1) holds if and only if the unmasked ciphertexts coincide:
`C_{N,j} ⊕ T_{N,j} = C_{N',j'} ⊕ T_{N',j'}`. -/
theorem isTweakInputCollision_iff_ciphertext (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) (P : BitString 128)
    (N' : BitString 128) (j' : ℕ) (P' : BitString 128) :
    IsTweakInputCollision E K_T N j P N' j' P' ↔
      xtsEncryptBlock E K K_T N j P + xtsTweak E K_T N j =
        xtsEncryptBlock E K K_T N' j' P' + xtsTweak E K_T N' j' := by
  simp only [IsTweakInputCollision, xtsEncryptBlock_add_tweak]
  exact (E K).injective.eq_iff.symm

/-- Under Eq. (1), the tweak difference `T_{N,j} ⊕ T_{N',j'}` equals the plaintext difference
`P_{N,j} ⊕ P_{N',j'}`. -/
theorem tweak_xor_eq_plaintext_xor_of_collision {E : Key → Equiv.Perm (BitString 128)}
    {K_T : Key} {N : BitString 128} {j : ℕ} {P : BitString 128}
    {N' : BitString 128} {j' : ℕ} {P' : BitString 128}
    (hcol : IsTweakInputCollision E K_T N j P N' j' P') :
    xtsTweak E K_T N j + xtsTweak E K_T N' j' = P + P' := by
  have h1 : P + (P + xtsTweak E K_T N j) = P + (P' + xtsTweak E K_T N' j') :=
    congrArg (P + ·) hcol
  rw [BitString.add_cancel_left] at h1
  calc xtsTweak E K_T N j + xtsTweak E K_T N' j'
      = (P + (P' + xtsTweak E K_T N' j')) + xtsTweak E K_T N' j' := by rw [h1]
    _ = P + (P' + xtsTweak E K_T N' j' + xtsTweak E K_T N' j') := by ac_rfl
    _ = P + P' := by rw [BitString.add_cancel_right]

/-- Under Eq. (1), the ciphertext XOR equals the plaintext XOR:
`C_{N,j} ⊕ C_{N',j'} = P_{N,j} ⊕ P_{N',j'}` (allowing detection without knowing `T_{N,j}`). -/
theorem ciphertext_xor_eq_plaintext_xor_of_collision {E : Key → Equiv.Perm (BitString 128)}
    {K K_T : Key} {N : BitString 128} {j : ℕ} {P : BitString 128}
    {N' : BitString 128} {j' : ℕ} {P' : BitString 128}
    (hcol : IsTweakInputCollision E K_T N j P N' j' P') :
    xtsEncryptBlock E K K_T N j P + xtsEncryptBlock E K K_T N' j' P' = P + P' := by
  have hE : E K (P + xtsTweak E K_T N j) = E K (P' + xtsTweak E K_T N' j') :=
    congrArg (E K) hcol
  have ht := tweak_xor_eq_plaintext_xor_of_collision hcol
  rw [xtsEncryptBlock_eq_cipher_add_tweak, xtsEncryptBlock_eq_cipher_add_tweak, hE]
  calc E K (P' + xtsTweak E K_T N' j') + xtsTweak E K_T N j +
        (E K (P' + xtsTweak E K_T N' j') + xtsTweak E K_T N' j')
      = (E K (P' + xtsTweak E K_T N' j') + E K (P' + xtsTweak E K_T N' j')) +
        (xtsTweak E K_T N j + xtsTweak E K_T N' j') := by ac_rfl
    _ = xtsTweak E K_T N j + xtsTweak E K_T N' j' := by rw [BitString.add_self, zero_add]
    _ = P + P' := ht

/-- **CCA forgery from known tweaks (`main.tex:193-198`)**: knowing tweaks `T_{N,j}` and
`T_{N',j'}` (or merely their XOR `Δ = T_{N,j} ⊕ T_{N',j'}`), an adversary who can overwrite
`P_{N,j}` with `P* ⊕ Δ` obtains a ciphertext `C_{N,j}^{ov}` such that `C_{N,j}^{ov} ⊕ Δ`
decrypts at `(N', j')` to any chosen target plaintext `P*`. -/
theorem cca_collision_forgery_from_tweaks (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) (N' : BitString 128) (j' : ℕ) (P_target : BitString 128) :
    let Δ := xtsTweak E K_T N j + xtsTweak E K_T N' j'
    let C_ov := xtsEncryptBlock E K K_T N j (P_target + Δ)
    xtsDecryptBlock E K K_T N' j' (C_ov + Δ) = P_target := by
  dsimp only
  rw [xtsDecryptBlock_eq_invCipher_add_tweak, xtsEncryptBlock_eq_cipher_add_tweak]
  have h1 : P_target + (xtsTweak E K_T N j + xtsTweak E K_T N' j') + xtsTweak E K_T N j =
      P_target + xtsTweak E K_T N' j' := by
    calc P_target + (xtsTweak E K_T N j + xtsTweak E K_T N' j') + xtsTweak E K_T N j
        = P_target + xtsTweak E K_T N' j' + (xtsTweak E K_T N j + xtsTweak E K_T N j) := by ac_rfl
      _ = P_target + xtsTweak E K_T N' j' := by rw [BitString.add_self, add_zero]
  have h2 : E K (P_target + xtsTweak E K_T N' j') + xtsTweak E K_T N j +
        (xtsTweak E K_T N j + xtsTweak E K_T N' j') + xtsTweak E K_T N' j' =
      E K (P_target + xtsTweak E K_T N' j') := by
    calc E K (P_target + xtsTweak E K_T N' j') + xtsTweak E K_T N j +
          (xtsTweak E K_T N j + xtsTweak E K_T N' j') + xtsTweak E K_T N' j'
        = E K (P_target + xtsTweak E K_T N' j') +
          (xtsTweak E K_T N j + xtsTweak E K_T N j) +
          (xtsTweak E K_T N' j' + xtsTweak E K_T N' j') := by ac_rfl
      _ = E K (P_target + xtsTweak E K_T N' j') := by
          rw [BitString.add_self, BitString.add_self, add_zero, add_zero]
  rw [h1, h2, Equiv.symm_apply_apply, BitString.add_cancel_right]

/-- **CCA forgery directly from Eq. (1) (`main.tex:193-198`)**: given any collision
`P_{N,j} ⊕ T_{N,j} = P_{N',j'} ⊕ T_{N',j'}`, overwriting `P_{N,j}` with `P* ⊕ P_{N,j} ⊕ P_{N',j'}`
and setting `C'_{N',j'} := C^{ov}_{N,j} ⊕ P_{N,j} ⊕ P_{N',j'}` forces decryption at `(N', j')` to
yield any chosen target plaintext `P*` — without requiring separate access to `T_{N,j}` or
`T_{N',j'}`. -/
theorem cca_collision_forgery_from_collision {E : Key → Equiv.Perm (BitString 128)}
    {K K_T : Key} {N : BitString 128} {j : ℕ} {P : BitString 128}
    {N' : BitString 128} {j' : ℕ} {P' : BitString 128}
    (hcol : IsTweakInputCollision E K_T N j P N' j' P') (P_target : BitString 128) :
    let C_ov := xtsEncryptBlock E K K_T N j (P_target + (P + P'))
    xtsDecryptBlock E K K_T N' j' (C_ov + (P + P')) = P_target := by
  rw [← tweak_xor_eq_plaintext_xor_of_collision hcol]
  exact cca_collision_forgery_from_tweaks E K K_T N j N' j' P_target

/-- Concrete non-vacuity witness on genuine AES-128 (`aes128Perm`) with distinct keys `K ≠ K_T`,
distinct block positions `(N, 0) ≠ (N, 1)`, a colliding plaintext pair satisfying Eq. (1), and a
nontrivial target plaintext `P_target`. -/
theorem cca_collision_forgery_witness_aes128 :
    ∃ (K K_T N P P' P_target : BitString 128),
      K ≠ K_T ∧ P ≠ P' ∧ P_target ≠ 0 ∧
      IsTweakInputCollision aes128Perm K_T N 0 P N 1 P' ∧
      let C_ov := xtsEncryptBlock aes128Perm K K_T N 0 (P_target + (P + P'))
      xtsDecryptBlock aes128Perm K K_T N 1 (C_ov + (P + P')) = P_target := by
  let K : BitString 128 := BitString.equivBitVec.symm example1K
  let K_T : BitString 128 := BitString.equivBitVec.symm example1KT
  let N : BitString 128 := BitString.equivBitVec.symm example1N
  let P : BitString 128 := BitString.equivBitVec.symm example1P0
  let P_target : BitString 128 := BitString.equivBitVec.symm example1P1
  let P' : BitString 128 := P + xtsTweak aes128Perm K_T N 0 + xtsTweak aes128Perm K_T N 1
  have hK : K ≠ K_T := by
    intro h
    have hv := congrArg BitString.equivBitVec h
    simp only [K, K_T, Equiv.apply_symm_apply] at hv
    exact (by decide : example1K ≠ example1KT) hv
  have hN0 : aes128Perm K_T N ≠ 0 := by
    intro h
    have hv := congrArg BitString.equivBitVec h
    rw [equivBitVec_aes128Perm, BitString.equivBitVec_zero] at hv
    simp only [K_T, N, Equiv.apply_symm_apply, example1_tweak0] at hv
    exact (by decide : 0x6752ca5febca0f3fc8dc9dfc2a916295#128 ≠ 0#128) hv
  have hTne : xtsTweak aes128Perm K_T N 0 ≠ xtsTweak aes128Perm K_T N 1 :=
    xtsTweak_ne_of_lt aes128Perm K_T N hN0 (by norm_num) (by norm_num) (by omega)
  have hPne : P ≠ P' := by
    intro h
    have h0 : P + P = P + P' := congrArg (P + ·) h
    rw [BitString.add_self] at h0
    have h1 : xtsTweak aes128Perm K_T N 0 + xtsTweak aes128Perm K_T N 1 = 0 := by
      have : P + (P + xtsTweak aes128Perm K_T N 0 + xtsTweak aes128Perm K_T N 1) =
          xtsTweak aes128Perm K_T N 0 + xtsTweak aes128Perm K_T N 1 := by
        calc P + (P + xtsTweak aes128Perm K_T N 0 + xtsTweak aes128Perm K_T N 1)
            = (P + P) + (xtsTweak aes128Perm K_T N 0 + xtsTweak aes128Perm K_T N 1) := by ac_rfl
          _ = xtsTweak aes128Perm K_T N 0 + xtsTweak aes128Perm K_T N 1 := by
              rw [BitString.add_self, zero_add]
      rw [← this, ← h0]
    have h2 : xtsTweak aes128Perm K_T N 0 = xtsTweak aes128Perm K_T N 1 := by
      calc xtsTweak aes128Perm K_T N 0
          = xtsTweak aes128Perm K_T N 0 +
              (xtsTweak aes128Perm K_T N 1 + xtsTweak aes128Perm K_T N 1) := by
              rw [BitString.add_self, add_zero]
        _ = (xtsTweak aes128Perm K_T N 0 + xtsTweak aes128Perm K_T N 1) +
              xtsTweak aes128Perm K_T N 1 := by ac_rfl
        _ = xtsTweak aes128Perm K_T N 1 := by rw [h1, zero_add]
    exact hTne h2
  have hPt : P_target ≠ 0 := by
    intro h
    have hv := congrArg BitString.equivBitVec h
    simp only [P_target, Equiv.apply_symm_apply, BitString.equivBitVec_zero] at hv
    exact (by decide : example1P1 ≠ 0#128) hv
  have hcol : IsTweakInputCollision aes128Perm K_T N 0 P N 1 P' := by
    simp only [IsTweakInputCollision, P', BitString.add_cancel_right]
  exact ⟨K, K_T, N, P, P', P_target, hK, hPne, hPt, hcol,
    cca_collision_forgery_from_collision hcol P_target⟩

end CollisionAttack

/-! ### Section 4.1: Birthday collision probability bounds and key-scope estimates -/

private lemma one_sub_descFactorial_div_pow_le (N : ℕ) (hN : 1 ≤ N) :
    ∀ q : ℕ, 1 - (N.descFactorial q : ℝ) / (N : ℝ) ^ q ≤ (q.choose 2 : ℝ) / (N : ℝ) := by
  intro q
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  induction q with
  | zero => simp
  | succ q ih =>
    by_cases hqN : q < N
    · have hdf : (N.descFactorial (q + 1) : ℝ) = (N.descFactorial q : ℝ) * (N - q : ℝ) := by
        rw [Nat.descFactorial_succ]
        have hsub : ((N - q : ℕ) : ℝ) = (N : ℝ) - (q : ℝ) := Nat.cast_sub (by omega)
        push_cast
        rw [hsub, mul_comm]
      have hP_le : (N.descFactorial q : ℝ) / (N : ℝ) ^ q ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.descFactorial_le_pow N q
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) / (N : ℝ) := by positivity
      have hstep : 1 - (N.descFactorial (q + 1) : ℝ) / (N : ℝ) ^ (q + 1) =
          (1 - (N.descFactorial q : ℝ) / (N : ℝ) ^ q) +
            ((N.descFactorial q : ℝ) / (N : ℝ) ^ q) * ((q : ℝ) / (N : ℝ)) := by
        rw [hdf, pow_succ]
        field_simp
        ring
      have hchoose : ((q + 1).choose 2 : ℝ) = (q.choose 2 : ℝ) + (q : ℝ) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        push_cast
        ring
      rw [hstep, hchoose, add_div]
      nlinarith
    · have h0 : N.descFactorial (q + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, Nat.cast_zero, zero_div, sub_zero]
      rw [le_div_iff₀ hNpos, one_mul]
      have h2 : 2 * N ≤ (q + 1) * q := by
        have hqge : N ≤ q := by omega
        calc 2 * N ≤ (N + 1) * N := by nlinarith
          _ ≤ (q + 1) * q := Nat.mul_le_mul (by omega) hqge
      have hch : (q + 1).choose 2 = (q + 1) * q / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hgeN : N ≤ (q + 1).choose 2 := by
        rw [hch]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      exact_mod_cast hgeN

/-- **Exact birthday collision upper bound on `BitString n`**: the probability that `q`
independent uniform `n`-bit blocks contain a collision (`¬ Injective`) is at most
`q.choose 2 / 2 ^ n`. -/
theorem birthday_collision_prob_le_choose_div (n q : ℕ) :
    ((PMF.iid (PMF.uniformOfFintype (BitString n)) q).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal ≤ (q.choose 2 : ℝ) / (2 : ℝ) ^ n := by
  have hc := PMF.toOuterMeasure_toReal_add_compl
    (PMF.iid (PMF.uniformOfFintype (BitString n)) q) {x | Function.Injective x}
  change _ + ((PMF.iid (PMF.uniformOfFintype (BitString n)) q).toOuterMeasure
    {x | ¬ Function.Injective x}).toReal = 1 at hc
  rw [PMF.iid_uniformOfFintype_injective] at hc
  have hcard : Fintype.card (BitString n) = 2 ^ n := BitString.card
  rw [hcard] at hc
  have hbound := one_sub_descFactorial_div_pow_le (2 ^ n) Nat.one_le_two_pow q
  push_cast at hc hbound ⊢
  linarith

/-- **Quadratic birthday upper bound (`main.tex:203`)**: for `q` independent uniform `n`-bit
blocks, the collision probability is at most `q ^ 2 / (2 * 2 ^ n) ≤ q ^ 2 / 2 ^ n`. -/
theorem birthday_collision_prob_le_sq_div (n q : ℕ) :
    ((PMF.iid (PMF.uniformOfFintype (BitString n)) q).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal ≤ (q : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  refine (birthday_collision_prob_le_choose_div n q).trans ?_
  gcongr
  have hch : q.choose 2 ≤ q ^ 2 := by
    rw [Nat.choose_two_right]
    calc q * (q - 1) / 2 ≤ q * (q - 1) := Nat.div_le_self _ _
      _ ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
      _ = q ^ 2 := (sq q).symm
  exact_mod_cast hch

/-- Exponential birthday upper bound on `BitString n`, instantiating
`Cslib.Probability.PMF.iid_uniformOfFintype_not_injective_le_one_sub_exp_neg`. -/
theorem birthday_collision_prob_le_one_sub_exp {n q : ℕ} (hq : 2 * q ≤ 2 ^ n + 2) :
    ((PMF.iid (PMF.uniformOfFintype (BitString n)) q).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal ≤
      1 - Real.exp (-((q : ℝ) * (q - 1) / (2 : ℝ) ^ n)) := by
  have h := PMF.iid_uniformOfFintype_not_injective_le_one_sub_exp_neg
    (α := BitString n) (k := q) (by simpa [BitString.card] using hq)
  simpa [BitString.card] using h

/-- Birthday collision lower bound on `BitString n` (`main.tex:200`), instantiating
`Cslib.Probability.PMF.min_le_iid_not_injective`: as `q` approaches `2^{n/2}`, a collision
occurs with non-negligible probability `≥ min (q (q - 1) / (4 · 2^n), 0.63)`. -/
theorem birthday_collision_prob_ge_min (n q : ℕ) :
    min ((q : ℝ) * (q - 1) / (4 * (2 : ℝ) ^ n)) 0.63 ≤
      ((PMF.iid (PMF.uniformOfFintype (BitString n)) q).toOuterMeasure
        {x | ¬ Function.Injective x}).toReal := by
  have h := PMF.min_le_iid_not_injective (PMF.uniformOfFintype (BitString n)) q
  simpa [BitString.card] using h

/-- Connecting XTS masked inputs `s ↦ P s ⊕ g (sectorNum s)` under a uniform random tweak
function `g : BitString 128 → BitString 128` to the i.i.d. uniform law via
`Cslib.BitString.map_xorEvalPoints_uniformOfFintype`. -/
theorem xts_random_tweak_inputs_eq_iid {S : ℕ} {sectorNum : Fin S → BitString 128}
    (hsec : Function.Injective sectorNum) (P : Fin S → BitString 128) :
    (PMF.uniformOfFintype (BitString 128 → BitString 128)).map
      (fun g (s : Fin S) => P s + g (sectorNum s)) =
      PMF.iid (PMF.uniformOfFintype (BitString 128)) S := by
  have hcomm : (fun (g : BitString 128 → BitString 128) (s : Fin S) => P s + g (sectorNum s)) =
      fun g s => g (sectorNum s) + P s := by
    funext g s; exact add_comm _ _
  rw [hcomm, BitString.map_xorEvalPoints_uniformOfFintype hsec P]
  ext v
  simp only [PMF.uniformOfFintype_apply, PMF.iid_apply, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_pow, ENNReal.inv_pow]

/-- Collision probability upper bound `S^2 / 2^{128}` for `S` distinct XTS sectors under a
uniform random tweak function (`main.tex:203`). -/
theorem xts_random_tweak_collision_le {S : ℕ} {sectorNum : Fin S → BitString 128}
    (hsec : Function.Injective sectorNum) (P : Fin S → BitString 128) :
    (((PMF.uniformOfFintype (BitString 128 → BitString 128)).map
      (fun g (s : Fin S) => P s + g (sectorNum s))).toOuterMeasure
        {x | ¬ Function.Injective x}).toReal ≤ (S : ℝ) ^ 2 / (2 : ℝ) ^ 128 := by
  rw [xts_random_tweak_inputs_eq_iid hsec P]
  exact birthday_collision_prob_le_sq_div 128 S

/-- Collision probability lower bound for `S` distinct XTS sectors under a uniform random tweak
function (`main.tex:200`). -/
theorem xts_random_tweak_collision_ge {S : ℕ} {sectorNum : Fin S → BitString 128}
    (hsec : Function.Injective sectorNum) (P : Fin S → BitString 128) :
    min ((S : ℝ) * (S - 1) / (4 * (2 : ℝ) ^ 128)) 0.63 ≤
      (((PMF.uniformOfFintype (BitString 128 → BitString 128)).map
        (fun g (s : Fin S) => P s + g (sectorNum s))).toOuterMeasure
          {x | ¬ Function.Injective x}).toReal := by
  rw [xts_random_tweak_inputs_eq_iid hsec P]
  exact birthday_collision_prob_ge_min 128 S

/-- **1 TiB key-scope estimate (`main.tex:203`, footnote 4)**:
for `S · J = 2^{36}` blocks (1 TiB), `(S · J)^2 / 2^{128} = 2^{-56} < 2^{-53}`. -/
theorem keyScope_1TiB_estimate :
    ((2 ^ 36 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 = (2 : ℝ) ^ (-56 : ℤ) ∧
      ((2 ^ 36 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 < (2 : ℝ) ^ (-53 : ℤ) := by
  constructor <;> norm_num

/-- **256 TiB key-scope estimate (`main.tex:203`, footnote 4)**:
for `S · J = 2^{44}` blocks (256 TiB), `(S · J)^2 / 2^{128} = 2^{-40} < 2^{-37}`. -/
theorem keyScope_256TiB_estimate :
    ((2 ^ 44 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 = (2 : ℝ) ^ (-40 : ℤ) ∧
      ((2 ^ 44 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 < (2 : ℝ) ^ (-37 : ℤ) := by
  constructor <;> norm_num

/-- Under the strict IEEE 1619-2025 key scope `S · J ≤ 2^{36}` (1 TiB, `main.tex:191, 203`), the
birthday collision probability is at most `2^{-56}`. -/
theorem birthday_collision_1TiB_le {S J : ℕ} (hSJ : S * J ≤ 2 ^ 36) :
    ((PMF.iid (PMF.uniformOfFintype (BitString 128)) (S * J)).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal ≤ (2 : ℝ) ^ (-56 : ℤ) := by
  refine (birthday_collision_prob_le_sq_div 128 (S * J)).trans ?_
  rw [← keyScope_1TiB_estimate.1]
  gcongr

/-- Under the relaxed IEEE 1619-2025 key scope `S · J ≤ 2^{44}` (256 TiB, `main.tex:191, 203`),
the birthday collision probability is at most `2^{-40}`. -/
theorem birthday_collision_256TiB_le {S J : ℕ} (hSJ : S * J ≤ 2 ^ 44) :
    ((PMF.iid (PMF.uniformOfFintype (BitString 128)) (S * J)).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal ≤ (2 : ℝ) ^ (-40 : ℤ) := by
  refine (birthday_collision_prob_le_sq_div 128 (S * J)).trans ?_
  rw [← keyScope_256TiB_estimate.1]
  gcongr

/-! ### Section 4.3: Distinct `K, K_T` (Rogaway Section 6 CCA attack) -/

section RogawayAttack

variable {Key : Type*}

/-- **Rogaway Section 6 single-query tweak recovery (`main.tex:213-218`)**:
when `K = K_T` and block indexation starts at `j = 0`, querying XTS decryption of the single
ciphertext block `0` at `(N, 0)` yields `D_{K,K}^{N,0}(0) = N ⊕ T_{N,0}`, so XORing with `N`
immediately recovers the secret tweak `T_{N,0} = E_K(N)`. -/
theorem rogaway_same_key_tweak_recovery (E : Key → Equiv.Perm (BitString 128)) (K : Key)
    (N : BitString 128) :
    xtsDecryptBlock E K K N 0 0 + N = xtsTweak E K N 0 := by
  rw [xtsDecryptBlock_zero, xtsTweak_zero, Equiv.symm_apply_apply]
  calc N + E K N + N = (N + N) + E K N := by ac_rfl
    _ = E K N := by rw [BitString.add_self, zero_add]

/-- From the single decryption query `D_{K,K}^{N,0}(0)`, the adversary computes every tweak
`T_{N,j}` in sector `N` without knowing `K`. -/
theorem rogaway_same_key_all_sector_tweaks (E : Key → Equiv.Perm (BitString 128)) (K : Key)
    (N : BitString 128) (j : ℕ) :
    mulAlphaBitString^[j] (xtsDecryptBlock E K K N 0 0 + N) = xtsTweak E K N j := by
  rw [rogaway_same_key_tweak_recovery, xtsTweak_zero, xtsTweak_eq_iter]

/-- **Single-query ciphertext forgery (`main.tex:214-218`)**: using solely the single decryption
query `P_0 = D_{K,K}^{N,0}(0)` (zero encryption queries), the adversary constructs a ciphertext
`C* = T_{N,0} ⊕ T_{N,j}` that decrypts at `(N, j)` to the predictable plaintext `N ⊕ T_{N,j}`. -/
theorem rogaway_same_key_known_plaintext_forgery (E : Key → Equiv.Perm (BitString 128)) (K : Key)
    (N : BitString 128) (j : ℕ) :
    let T0 := xtsDecryptBlock E K K N 0 0 + N
    let Tj := mulAlphaBitString^[j] T0
    xtsDecryptBlock E K K N j (T0 + Tj) = N + Tj := by
  dsimp only
  rw [rogaway_same_key_tweak_recovery, xtsTweak_zero, ← xtsTweak_eq_iter,
    xtsDecryptBlock_eq_invCipher_add_tweak, BitString.add_cancel_right, Equiv.symm_apply_apply]

/-- **Full CCA arbitrary-plaintext manipulation when `K = K_T` and `j = 0` (`main.tex:214-218`)**:
after recovering `T_{N,0}` and `T_{N,j}` from `D_{K,K}^{N,0}(0)`, a CCA adversary can craft a
ciphertext at any block `j` in sector `N` that decrypts to any desired plaintext `P*`. -/
theorem rogaway_same_key_cca_arbitrary_plaintext (E : Key → Equiv.Perm (BitString 128)) (K : Key)
    (N : BitString 128) (j : ℕ) (P_target : BitString 128) :
    let T0 := xtsDecryptBlock E K K N 0 0 + N
    let Tj := mulAlphaBitString^[j] T0
    let C0 := xtsEncryptBlock E K K N 0 (P_target + (T0 + Tj))
    xtsDecryptBlock E K K N j (C0 + (T0 + Tj)) = P_target := by
  dsimp only
  rw [rogaway_same_key_tweak_recovery, xtsTweak_zero, ← xtsTweak_eq_iter, ← xtsTweak_zero E K N]
  exact cca_collision_forgery_from_tweaks E K K N 0 N j P_target

/-- **Why starting at `j = 1` blocks the `C = 0` tweak-recovery identity (`main.tex:217-221`)**:
for any `1 ≤ j < 2^{128} - 1` and `E_K(N) ≠ 0`, `α^j ≠ 1` implies `T_{N,j} ≠ E_K(N)`, so
decrypting `0` at `(N, j)` does not recover `T_{N,j}`. -/
theorem rogaway_zero_ciphertext_attack_fails_of_pos (E : Key → Equiv.Perm (BitString 128)) (K : Key)
    (N : BitString 128) (hN : E K N ≠ 0) {j : ℕ} (hpos : 1 ≤ j) (hj : j < 2 ^ 128 - 1) :
    xtsDecryptBlock E K K N j 0 + N ≠ xtsTweak E K N j := by
  intro heq
  rw [xtsDecryptBlock_zero] at heq
  have h1 : (E K).symm (xtsTweak E K N j) = N := by
    have hadd := congrArg (· + xtsTweak E K N j + N) heq
    have hlhs : (E K).symm (xtsTweak E K N j) + xtsTweak E K N j + N + xtsTweak E K N j + N =
        (E K).symm (xtsTweak E K N j) := by
      calc (E K).symm (xtsTweak E K N j) + xtsTweak E K N j + N + xtsTweak E K N j + N
          = (E K).symm (xtsTweak E K N j) + (xtsTweak E K N j + xtsTweak E K N j) + (N + N) := by
              ac_rfl
        _ = (E K).symm (xtsTweak E K N j) := by
              rw [BitString.add_self, BitString.add_self, add_zero, add_zero]
    have hrhs : xtsTweak E K N j + xtsTweak E K N j + N = N := by
      rw [BitString.add_self, zero_add]
    rw [hlhs, hrhs] at hadd
    exact hadd
  have h2 : xtsTweak E K N j = E K N := by
    have := congrArg (E K) h1
    simpa using this
  have h3 : xtsTweak E K N j = xtsTweak E K N 0 := by rwa [xtsTweak_zero]
  exact xtsTweak_ne_of_lt E K N hN hj (by positivity) (by omega) h3

/-- Concrete non-vacuity witness for Rogaway's attack and the `j ≥ 1` guard on genuine AES-128
(`aes128Perm`). -/
theorem rogaway_attack_witness_aes128 :
    ∃ (K N P_target : BitString 128),
      P_target ≠ 0 ∧ aes128Perm K N ≠ 0 ∧
      xtsDecryptBlock aes128Perm K K N 0 0 + N = xtsTweak aes128Perm K N 0 ∧
      xtsDecryptBlock aes128Perm K K N 1 0 + N ≠ xtsTweak aes128Perm K N 1 := by
  let K : BitString 128 := BitString.equivBitVec.symm example1KT
  let N : BitString 128 := BitString.equivBitVec.symm example1N
  let P_target : BitString 128 := BitString.equivBitVec.symm example1P0
  have hPt : P_target ≠ 0 := by
    intro h
    have hv := congrArg BitString.equivBitVec h
    simp only [P_target, Equiv.apply_symm_apply, BitString.equivBitVec_zero] at hv
    exact (by decide : example1P0 ≠ 0#128) hv
  have hKN : aes128Perm K N ≠ 0 := by
    intro h
    have hv := congrArg BitString.equivBitVec h
    rw [equivBitVec_aes128Perm, BitString.equivBitVec_zero] at hv
    simp only [K, N, Equiv.apply_symm_apply, example1_tweak0] at hv
    exact (by decide : 0x6752ca5febca0f3fc8dc9dfc2a916295#128 ≠ 0#128) hv
  exact ⟨K, N, P_target, hPt, hKN,
    rogaway_same_key_tweak_recovery aes128Perm K N,
    rogaway_zero_ciphertext_attack_fails_of_pos aes128Perm K N hKN le_rfl (by norm_num)⟩

end RogawayAttack

/-! ### Section 5: Linear versus rotating key-scope assignment schemes -/

/-- Linear key-scope index for sector `N` (`main.tex:239`): each key encrypts `B / J` consecutive
sectors (at most `B` blocks). -/
@[expose] def linearKeyIndex (J B N : ℕ) : ℕ := N / (B / J)

/-- Rotating key-scope index for sector `N` across `m` keys (`main.tex:241`): sector `N` uses
the `(N mod m)`-th XTS key. -/
@[expose] def rotatingKeyIndex (m N : ℕ) : ℕ := N % m

/-- **Linear key-scope bound (`main.tex:239`)**: for any sector block count `0 < J ≤ B` and any
device size `S`, every key `k` is assigned at most `B` blocks. -/
theorem linearKeyScope_blocks_le {J B : ℕ} (hJ : 0 < J) (hJB : J ≤ B) (S k : ℕ) :
    ((Finset.range S).filter (fun N => linearKeyIndex J B N = k)).card * J ≤ B := by
  let q := B / J
  have hq : 0 < q := Nat.div_pos hJB hJ
  have hsub : (Finset.range S).filter (fun N => linearKeyIndex J B N = k) ⊆
      Finset.Ico (k * q) ((k + 1) * q) := by
    intro N hN
    obtain ⟨_, hN2⟩ := Finset.mem_filter.mp hN
    simp only [Finset.mem_Ico]
    have hdiv : N / q = k := hN2
    have hlo : k * q ≤ N := by
      calc k * q = q * (N / q) := by rw [hdiv, mul_comm]
        _ ≤ N := Nat.mul_div_le N q
    have hhi : N < (k + 1) * q := by
      have hrem : N % q < q := Nat.mod_lt N hq
      have heq : q * (N / q) + N % q = N := Nat.div_add_mod N q
      rw [hdiv] at heq
      nlinarith
    exact ⟨hlo, hhi⟩
  have hcard : ((Finset.range S).filter (fun N => linearKeyIndex J B N = k)).card ≤ q := by
    calc ((Finset.range S).filter (fun N => linearKeyIndex J B N = k)).card
        ≤ (Finset.Ico (k * q) ((k + 1) * q)).card := Finset.card_le_card hsub
      _ = (k + 1) * q - k * q := Nat.card_Ico _ _
      _ = q := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  calc ((Finset.range S).filter (fun N => linearKeyIndex J B N = k)).card * J
      ≤ q * J := Nat.mul_le_mul_right J hcard
    _ = J * (B / J) := mul_comm q J
    _ ≤ B := Nat.mul_div_le B J

/-- **Non-uniform utilization of linear key scopes (`main.tex:239`)**: when stored data fits
within the first key's scope (`S ≤ B / J`), every key `k ≥ 1` encrypts zero sectors. -/
theorem linearKeyScope_unused_keys {J B S k : ℕ} (hS : S ≤ B / J) (hk : 1 ≤ k) :
    ((Finset.range S).filter (fun N => linearKeyIndex J B N = k)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro N hN
  simp only [Finset.mem_range] at hN
  simp only [linearKeyIndex]
  have h0 : N / (B / J) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hN hS)
  omega

/-- **Exact sector count for rotating key scopes (`main.tex:241`)**: across `S` sectors and `m > 0`
keys, key `k < m` encrypts exactly `S / m + (if k < S % m then 1 else 0)` sectors. -/
theorem rotatingKeyScope_sector_count {m : ℕ} (hm : 0 < m) (S : ℕ) {k : ℕ} (hk : k < m) :
    ((Finset.range S).filter (fun N => rotatingKeyIndex m N = k)).card =
      S / m + if k < S % m then 1 else 0 := by
  let c := S / m + if k < S % m then 1 else 0
  have hbij : ((Finset.range S).filter (fun N => rotatingKeyIndex m N = k)).card =
      (Finset.range c).card := by
    refine Finset.card_bij (fun N _ => N / m) ?_ ?_ ?_
    · intro N hN
      obtain ⟨hN_range, hN_mod⟩ := Finset.mem_filter.mp hN
      rw [Finset.mem_range] at hN_range ⊢
      change N % m = k at hN_mod
      have heq : m * (N / m) + k = N := by
        have := Nat.div_add_mod N m
        rw [hN_mod] at this
        exact this
      have hS : m * (S / m) + S % m = S := Nat.div_add_mod S m
      have hSrem : S % m < m := Nat.mod_lt S hm
      by_cases hlt : k < S % m
      · simp only [c, hlt, ↓reduceIte]
        have : m * (N / m) < m * (S / m + 1) := by nlinarith
        exact (Nat.mul_lt_mul_left hm).mp this
      · simp only [c, hlt, ↓reduceIte, add_zero]
        have : m * (N / m) < m * (S / m) := by nlinarith
        exact (Nat.mul_lt_mul_left hm).mp this
    · intro N₁ hN₁ N₂ hN₂ hdiv
      obtain ⟨_, hN₁_mod⟩ := Finset.mem_filter.mp hN₁
      obtain ⟨_, hN₂_mod⟩ := Finset.mem_filter.mp hN₂
      change N₁ % m = k at hN₁_mod
      change N₂ % m = k at hN₂_mod
      have h1 := Nat.div_add_mod N₁ m
      have h2 := Nat.div_add_mod N₂ m
      rw [hN₁_mod] at h1
      rw [hN₂_mod, ← hdiv] at h2
      omega
    · intro t ht
      simp only [Finset.mem_range] at ht
      refine ⟨m * t + k, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have hS : m * (S / m) + S % m = S := Nat.div_add_mod S m
          by_cases hlt : k < S % m
          · simp only [c, hlt, ↓reduceIte] at ht
            by_cases hteq : t = S / m
            · subst hteq; omega
            · have hle : t + 1 ≤ S / m := by omega
              have hmul : m * t + m ≤ m * (S / m) := by
                simpa [Nat.mul_succ] using Nat.mul_le_mul_left m hle
              omega
          · simp only [c, hlt, ↓reduceIte, add_zero] at ht
            have hle : t + 1 ≤ S / m := by omega
            have hmul : m * t + m ≤ m * (S / m) := by
              simpa [Nat.mul_succ] using Nat.mul_le_mul_left m hle
            omega
        · change (m * t + k) % m = k
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk]
      · rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hk, add_zero]
  rw [hbij, Finset.card_range]

/-- **Uniform key utilization of rotating key scopes (`main.tex:242`)**: any two keys `k₁, k₂ < m`
encrypt sector counts differing by at most `1`. -/
theorem rotatingKeyScope_uniform {m : ℕ} (hm : 0 < m) (S : ℕ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < m) (hk₂ : k₂ < m) :
    let c₁ := ((Finset.range S).filter (fun N => rotatingKeyIndex m N = k₁)).card
    let c₂ := ((Finset.range S).filter (fun N => rotatingKeyIndex m N = k₂)).card
    c₁ ≤ c₂ + 1 ∧ c₂ ≤ c₁ + 1 := by
  dsimp only
  rw [rotatingKeyScope_sector_count hm S hk₁, rotatingKeyScope_sector_count hm S hk₂]
  split_ifs <;> omega

/-- **Sharp maximal device size for rotating key scopes (`main.tex:241-242`)**: across `m > 0`
keys and sector block size `J > 0`, every key respects the key-scope block limit `B` if and only
if the total number of sectors obeys `S ≤ m * (B / J)`. -/
theorem rotatingKeyScope_blocks_le_iff_max_device_size {m J : ℕ} (hm : 0 < m) (hJ : 0 < J)
    (S B : ℕ) :
    (∀ k < m, ((Finset.range S).filter (fun N => rotatingKeyIndex m N = k)).card * J ≤ B) ↔
      S ≤ m * (B / J) := by
  constructor
  · intro hall
    have hS : m * (S / m) + S % m = S := Nat.div_add_mod S m
    by_cases hrem : S % m = 0
    · have h0 := hall 0 hm
      rw [rotatingKeyScope_sector_count hm S hm] at h0
      simp only [hrem, Nat.not_lt_zero, ↓reduceIte, add_zero] at h0
      have hq : S / m ≤ B / J := (Nat.le_div_iff_mul_le hJ).mpr h0
      have : m * (S / m) ≤ m * (B / J) := Nat.mul_le_mul_left m hq
      omega
    · have h0 := hall 0 hm
      rw [rotatingKeyScope_sector_count hm S hm] at h0
      have hpos : 0 < S % m := Nat.pos_of_ne_zero hrem
      simp only [hpos, ↓reduceIte] at h0
      have hq : S / m + 1 ≤ B / J := (Nat.le_div_iff_mul_le hJ).mpr h0
      have hrem_lt : S % m < m := Nat.mod_lt S hm
      nlinarith
  · intro hS k hk
    rw [rotatingKeyScope_sector_count hm S hk]
    rw [← Nat.le_div_iff_mul_le hJ]
    have hdiv : m * (S / m) + S % m = S := Nat.div_add_mod S m
    by_cases hlt : k < S % m
    · simp only [hlt, ↓reduceIte]
      have : m * (S / m) < m * (B / J) := by omega
      have hlt' : S / m < B / J := (Nat.mul_lt_mul_left hm).mp this
      omega
    · simp only [hlt, ↓reduceIte, add_zero]
      have : m * (S / m) ≤ m * (B / J) := by omega
      exact (Nat.mul_le_mul_left_iff hm).mp this

/-- Concrete non-vacuity witness for linear and rotating key scopes on 4 KiB sectors (`J = 2^8`),
relaxed key scope `B = 2^{44}` blocks (256 TiB), and `m = 4` keys (`1 PiB` max device). -/
theorem keyScope_schemes_witness :
    let J := 2 ^ 8
    let B := 2 ^ 44
    let m := 4
    let S := m * (B / J)
    (∀ k, ((Finset.range S).filter (fun N => linearKeyIndex J B N = k)).card * J ≤ B) ∧
    (∀ k < m, ((Finset.range S).filter (fun N => rotatingKeyIndex m N = k)).card * J ≤ B) ∧
    ¬ (∀ k < m,
        ((Finset.range (S + 1)).filter (fun N => rotatingKeyIndex m N = k)).card * J ≤ B) := by
  dsimp only
  refine ⟨fun k => linearKeyScope_blocks_le (by positivity) (by norm_num) _ k, ?_, ?_⟩
  · exact (rotatingKeyScope_blocks_le_iff_max_device_size (by omega) (by positivity) _ _).mpr le_rfl
  · rw [rotatingKeyScope_blocks_le_iff_max_device_size (by omega) (by positivity)]
    omega

end Papers.arxiv_2502_18631
