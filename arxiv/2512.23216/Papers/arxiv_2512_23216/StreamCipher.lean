module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Paul, Keshav Sinha, "Multiparty
   Authorization for Secure Data Storage in Cloud Environments using Improved Attribute-Based
   Encryption", arXiv:2512.23216, https://arxiv.org/abs/2512.23216. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23216.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# KM Generator and Functional-Based Stream Cipher (Sections 3.1.1 & 3.2)

Formalization of the pseudorandom padding recurrence (Section 3.1.1, Eq. 1) and the
involutory Functional-Based Stream Cipher (Section 3.2, Eqs. 2–8) of `arXiv:2512.23216`.

## Main results

* **KM generator bounds (Eq. 1)**: `kmStep_lt`, `kmSeed_lt_of_pos`, `kmSeed_lt_of_init_lt`.
* **Group anti-involutions (Eqs. 2–3)**: `IsGroupAntiInvolution.bijective`,
  `IsGroupAntiInvolution.map_one`, `IsGroupAntiInvolution.map_inv`, and a non-abelian
  witness on `Equiv.Perm (Fin 3)` (`groupAntiInvolution_perm_fin3_witness`).
* **FBSC sharp encryption/decryption (Eqs. 6–7)**: `fbscEnc_mem_Icc`, `fbscEnc_involutive`,
  `fbscEnc_strictAntiOn`, `fbscEnc_bijOn`, `fbscEnc_natPow_eq`, proving exact decryption
  `f(f(x)) = x` and bijectivity on `[0, PK_{SK}^{R_n}]` for `0 < R_n`.
* **Counterexample to unguarded Eq. (7)**: `fbscEnc_unguarded_counterexample`, showing that
  on the paper's unguarded domain `PK_{SK}, x ∈ ℤ_{>0}` (`paper.md:142`), taking `PK_{SK} = 1`,
  `R_n = 2`, `x = 4` violates `f(f(x)) = x` (`f(4) = 1`, `f(f(4)) = 0 ≠ 4`).
* **File authorization XOR key (Eq. 8)**: `fileAuthKey_involutive`,
  `fileAuthKey_injective_left`, `fileAuthKey_ne_of_key_ne`.
* **Non-vacuity witness**: `fbsc_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2512_23216

/-! ### Section 3.1.1: KM Pseudorandom Generator (Eq. 1) -/

/-- Every KM generator transition output lies strictly below a positive modulus
(Section 3.1.1, Eq. 1). -/
theorem kmStep_lt {modulus : ℕ} (hmod : 0 < modulus) (mFactor iFactor seed : ℕ) :
    kmStep modulus mFactor iFactor seed < modulus := by
  rw [kmStep_eq]
  exact Nat.mod_lt _ hmod

/-- For every positive step `k ≥ 1`, the KM generator state lies in `[0, modulus)`
(Section 3.1.1, Eq. 1). -/
theorem kmSeed_lt_of_pos {modulus : ℕ} (hmod : 0 < modulus) (mFactor iFactor init k : ℕ)
    (hk : 0 < k) :
    kmSeed modulus mFactor iFactor init k < modulus := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k' =>
    rw [kmSeed_succ]
    exact kmStep_lt hmod mFactor iFactor _

/-- When the initial seed lies in `[0, modulus)`, every KM generator output stays in
`[0, modulus)`. -/
theorem kmSeed_lt_of_init_lt {modulus init : ℕ} (hinit : init < modulus)
    (mFactor iFactor k : ℕ) :
    kmSeed modulus mFactor iFactor init k < modulus := by
  cases k with
  | zero => simpa only [kmSeed_zero] using hinit
  | succ k' =>
    exact kmSeed_lt_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le init) hinit)
      mFactor iFactor init (k' + 1) (Nat.succ_pos k')

/-! ### Section 3.2: Involutions and Anti-Homomorphisms (Eqs. 2–3) -/

/-- Every group anti-involution is a bijection (Section 3.2, Eqs. 2–3). -/
theorem IsGroupAntiInvolution.bijective {G : Type*} [Group G] {f : G → G}
    (hf : IsGroupAntiInvolution f) :
    Function.Bijective f :=
  ((isGroupAntiInvolution_iff f).mp hf).1.bijective

/-- Every group anti-involution fixes the identity element `1`. -/
theorem IsGroupAntiInvolution.map_one {G : Type*} [Group G] {f : G → G}
    (hf : IsGroupAntiInvolution f) :
    f 1 = 1 := by
  have hinv := ((isGroupAntiInvolution_iff f).mp hf).1
  have hanti := ((isGroupAntiInvolution_iff f).mp hf).2
  have hmul : f 1 * f 1 = f 1 := by
    calc f 1 * f 1 = f (1 * 1) := (hanti 1 1).symm
      _ = f 1 := by simp only [mul_one]
  exact mul_right_cancel (by simpa only [one_mul] using hmul)

/-- Every group anti-involution commutes with group inversion: `f(a⁻¹) = (f a)⁻¹`. -/
theorem IsGroupAntiInvolution.map_inv {G : Type*} [Group G] {f : G → G}
    (hf : IsGroupAntiInvolution f) (a : G) :
    f a⁻¹ = (f a)⁻¹ := by
  have hanti := ((isGroupAntiInvolution_iff f).mp hf).2
  apply eq_inv_of_mul_eq_one_left
  calc f a⁻¹ * f a = f (a * a⁻¹) := (hanti a a⁻¹).symm
    _ = f 1 := by simp only [mul_inv_cancel]
    _ = 1 := hf.map_one

/-- Group inversion `g ↦ g⁻¹` is a group anti-involution on every group `G`. -/
theorem isGroupAntiInvolution_inv (G : Type*) [Group G] :
    IsGroupAntiInvolution (fun g : G ↦ g⁻¹) := by
  rw [isGroupAntiInvolution_iff]
  exact ⟨inv_involutive, fun a b => mul_inv_rev a b⟩

/-- Non-degenerate non-abelian witness for `IsGroupAntiInvolution` on `Equiv.Perm (Fin 3)`
(`S₃`), where `σ * τ ≠ τ * σ` and inversion is a nontrivial anti-involution. -/
theorem groupAntiInvolution_perm_fin3_witness :
    ∃ (f : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)) (σ τ : Equiv.Perm (Fin 3)),
      IsGroupAntiInvolution f ∧ σ * τ ≠ τ * σ ∧ f (σ * τ) ≠ f σ * f τ := by
  refine ⟨Inv.inv, Equiv.swap 0 1, Equiv.swap 1 2, isGroupAntiInvolution_inv _, ?_, ?_⟩ <;>
    decide

/-! ### Section 3.2: Functional-Based Stream Cipher (Eqs. 6–7) -/

/-- Auxiliary: for `0 < r` and `0 ≤ x ≤ pkSK ^ r` (with `0 ≤ pkSK`), `x ^ (1 / r) ≤ pkSK`. -/
private theorem rpow_inv_le_of_le_rpow {pkSK r x : ℝ} (hr : 0 < r) (hpk : 0 ≤ pkSK)
    (hx : 0 ≤ x) (hle : x ≤ pkSK ^ r) :
    x ^ (1 / r) ≤ pkSK := by
  have hinv_pos : 0 ≤ 1 / r := by positivity
  calc x ^ (1 / r) ≤ (pkSK ^ r) ^ (1 / r) := Real.rpow_le_rpow hx hle hinv_pos
    _ = pkSK ^ (r * (1 / r)) := (Real.rpow_mul hpk r (1 / r)).symm
    _ = pkSK ^ (1 : ℝ) := by rw [mul_one_div_cancel hr.ne']
    _ = pkSK := Real.rpow_one pkSK

/-- The FBSC encryption map `f(x) = (pkSK - x^(1/r))^r` maps `[0, pkSK^r]` into itself whenever
`0 < r` and `0 ≤ pkSK` (Section 3.2, Eq. 6). -/
theorem fbscEnc_mem_Icc {pkSK r x : ℝ} (hr : 0 < r) (hpk : 0 ≤ pkSK)
    (hx : x ∈ Set.Icc 0 (pkSK ^ r)) :
    fbscEnc pkSK r x ∈ Set.Icc 0 (pkSK ^ r) := by
  rw [fbscEnc_eq]
  have hroot_nonneg : 0 ≤ x ^ (1 / r) := Real.rpow_nonneg hx.1 (1 / r)
  have hroot_le : x ^ (1 / r) ≤ pkSK := rpow_inv_le_of_le_rpow hr hpk hx.1 hx.2
  have hdiff_nonneg : 0 ≤ pkSK - x ^ (1 / r) := sub_nonneg.mpr hroot_le
  have hdiff_le : pkSK - x ^ (1 / r) ≤ pkSK := sub_le_self pkSK hroot_nonneg
  exact ⟨Real.rpow_nonneg hdiff_nonneg r, Real.rpow_le_rpow hdiff_nonneg hdiff_le hr.le⟩

/-- **Sharp FBSC Decryption Identity (Section 3.2, Eqs. 6–7)**: for every `r > 0`, `pkSK ≥ 0`,
and plaintext `x ∈ [0, pkSK^r]`, applying `fbscEnc pkSK r` twice recovers `x` exactly:
`f(f(x)) = x`. -/
theorem fbscEnc_involutive {pkSK r x : ℝ} (hr : 0 < r) (hpk : 0 ≤ pkSK)
    (hx : x ∈ Set.Icc 0 (pkSK ^ r)) :
    fbscEnc pkSK r (fbscEnc pkSK r x) = x := by
  have hroot_le : x ^ (1 / r) ≤ pkSK := rpow_inv_le_of_le_rpow hr hpk hx.1 hx.2
  have hdiff_nonneg : 0 ≤ pkSK - x ^ (1 / r) := sub_nonneg.mpr hroot_le
  rw [fbscEnc_eq, fbscEnc_eq, ← Real.rpow_mul hdiff_nonneg, mul_one_div_cancel hr.ne',
    Real.rpow_one, sub_sub_cancel, ← Real.rpow_mul hx.1, one_div_mul_cancel hr.ne',
    Real.rpow_one]

/-- On `[0, pkSK^r]` (`r > 0`, `pkSK ≥ 0`), the FBSC encryption map `fbscEnc pkSK r` is strictly
antitone (hence injective and order-reversing). -/
theorem fbscEnc_strictAntiOn {pkSK r : ℝ} (hr : 0 < r) (hpk : 0 ≤ pkSK) :
    StrictAntiOn (fbscEnc pkSK r) (Set.Icc 0 (pkSK ^ r)) := by
  intro x hx y hy hxy
  rw [fbscEnc_eq, fbscEnc_eq]
  have hinv_pos : 0 < 1 / r := one_div_pos.mpr hr
  have hroot_lt : x ^ (1 / r) < y ^ (1 / r) := Real.rpow_lt_rpow hx.1 hxy hinv_pos
  have hdiff_nonneg : 0 ≤ pkSK - y ^ (1 / r) :=
    sub_nonneg.mpr (rpow_inv_le_of_le_rpow hr hpk hy.1 hy.2)
  have hdiff_lt : pkSK - y ^ (1 / r) < pkSK - x ^ (1 / r) := sub_lt_sub_left hroot_lt pkSK
  exact Real.rpow_lt_rpow hdiff_nonneg hdiff_lt hr

/-- On `[0, pkSK^r]` (`r > 0`, `pkSK ≥ 0`), `fbscEnc pkSK r` is a bijection onto `[0, pkSK^r]`
that is its own inverse (Section 3.2, Eqs. 6–7). -/
theorem fbscEnc_bijOn {pkSK r : ℝ} (hr : 0 < r) (hpk : 0 ≤ pkSK) :
    Set.BijOn (fbscEnc pkSK r) (Set.Icc 0 (pkSK ^ r)) (Set.Icc 0 (pkSK ^ r)) := by
  refine ⟨fun x hx => fbscEnc_mem_Icc hr hpk hx,
    (fbscEnc_strictAntiOn hr hpk).injOn, ?_⟩
  intro y hy
  exact ⟨fbscEnc pkSK r y, fbscEnc_mem_Icc hr hpk hy, fbscEnc_involutive hr hpk hy⟩

/-- For any positive integer exponent `n : ℕ`, `fbscEnc pkSK (n : ℝ) x` coincides with the integer
power `(pkSK - x ^ (1 / (n : ℝ))) ^ n`. -/
theorem fbscEnc_natPow_eq (pkSK x : ℝ) (n : ℕ) :
    fbscEnc pkSK (n : ℝ) x = (pkSK - x ^ (1 / (n : ℝ))) ^ n := by
  rw [fbscEnc_eq, Real.rpow_natCast]

/-- **Counterexample to unguarded Eq. (7)** (`paper.md:132-142`): on the paper's stated domain
`PK_{SK}, x ∈ ℤ_{>0}` without the upper bound `x ≤ PK_{SK}^{R_n}`, taking positive integers
`PK_{SK} = 1`, `R_n = 2`, `x = 4` yields `f(4) = (1 - √4)² = 1` and `f(f(4)) = (1 - √1)² = 0 ≠ 4`,
refuting `f(f(x)) = x` without the domain condition `x ≤ PK_{SK}^{R_n}`. -/
theorem fbscEnc_unguarded_counterexample :
    ∃ (pkSK x r : ℕ), 0 < pkSK ∧ 0 < x ∧ 0 < r ∧
      fbscEnc (pkSK : ℝ) (r : ℝ) (fbscEnc (pkSK : ℝ) (r : ℝ) (x : ℝ)) ≠ (x : ℝ) := by
  refine ⟨1, 4, 2, by decide, by decide, by decide, ?_⟩
  have h4 : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h1 : (1 : ℝ) ^ (1 / (2 : ℝ)) = 1 := Real.one_rpow _
  have hstep1 : fbscEnc (1 : ℝ) (2 : ℝ) (4 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, fbscEnc_natPow_eq, Nat.cast_ofNat, h4]
    norm_num
  have hstep2 : fbscEnc (1 : ℝ) (2 : ℝ) (1 : ℝ) = 0 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, fbscEnc_natPow_eq, Nat.cast_ofNat, h1]
    norm_num
  rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat, hstep1, hstep2]
  norm_num

/-- Unconditional non-degenerate witness for `fbscEnc_involutive`: with `PK_{SK} = 5`, `R_n = 2`,
and `x = 9 ∈ (0, 25)`, `fbscEnc 5 2 9 = 4` and `fbscEnc 5 2 4 = 9`. -/
theorem fbsc_nonvacuity_witness :
    (0 : ℝ) < 2 ∧ (0 : ℝ) ≤ 5 ∧ (9 : ℝ) ∈ Set.Icc 0 ((5 : ℝ) ^ (2 : ℝ)) ∧
      fbscEnc 5 2 9 = 4 ∧ fbscEnc 5 2 (fbscEnc 5 2 9) = 9 := by
  have hmem : (9 : ℝ) ∈ Set.Icc 0 ((5 : ℝ) ^ (2 : ℝ)) := by
    constructor <;> norm_num
  have h9 : (9 : ℝ) ^ (1 / (2 : ℝ)) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have henc : fbscEnc 5 2 9 = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, fbscEnc_natPow_eq, Nat.cast_ofNat, h9]
    norm_num
  exact ⟨by norm_num, by norm_num, hmem, henc,
    fbscEnc_involutive (by norm_num) (by norm_num) hmem⟩

/-! ### Section 3.2: File Authorization XOR Key (Eq. 8) -/

/-- Applying `fileAuthKey · fileName` twice recovers the original secret key (Eq. 8). -/
theorem fileAuthKey_involutive {w : ℕ} (fileName : BitVec w) :
    Function.Involutive (fun secretKey => fileAuthKey secretKey fileName) := by
  intro secretKey
  simp only [fileAuthKey_eq, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- For a fixed file name, distinct secret keys yield distinct file authorization keys (Eq. 8). -/
theorem fileAuthKey_injective_left {w : ℕ} (fileName : BitVec w) :
    Function.Injective (fun secretKey => fileAuthKey secretKey fileName) :=
  (fileAuthKey_involutive fileName).injective

/-- Updating the secret key from `oldKey` to `newKey` changes the file authorization key `FK_i`
if and only if `oldKey ≠ newKey` (Section 3.2, Eq. 8). -/
theorem fileAuthKey_ne_of_key_ne {w : ℕ} {oldKey newKey : BitVec w} (fileName : BitVec w)
    (hne : oldKey ≠ newKey) :
    fileAuthKey oldKey fileName ≠ fileAuthKey newKey fileName :=
  fun h => hne (fileAuthKey_injective_left fileName h)

end Papers.arxiv_2512_23216
