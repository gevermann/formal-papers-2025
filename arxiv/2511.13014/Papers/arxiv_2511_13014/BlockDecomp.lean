module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Maximal Palindromes in
   MPC: Simple and Optimal", arXiv:2511.13014, https://arxiv.org/abs/2511.13014. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13014.KarpRabin
public import Papers.arxiv_2511_13014.LcpReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Block Decomposition, Superblock Covering, and Modular-Decomposition LCP

Formalizes the integer block-decomposition geometry (`mpcMachines`, `mpcBlockLen`), superblock
covering of all `2n + 1` centers (`superblockStart`, `centerOwner`,
`superblock_covers_all_centers`), boundary soundness (`radius_prefix_boundary`,
`radius_suffix_boundary`), and the modular decomposition of `S' = S · S^R` with two-stage LCP
answering (`modDecompTable`, `modLcpFromData`, `modLcpFromData_eq_lcpAt`) from Section 3
(`sec:algo`) of Solon P. Pissis, *Maximal Palindromes in MPC: Simple and Optimal*
(`arXiv:2511.13014`).
-/

public section

namespace Papers.arxiv_2511_13014

open Cslib.Algorithms.Lean.Palindrome

/-! ### Part 1: Integer Block-Decomposition Geometry -/

/-- Number of machines `M := max 1 ⌊n^ε⌋`. -/
noncomputable def mpcMachines (n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.floor ((n : ℝ) ^ ε))

/-- Block length `ℓ' := ⌈n / M⌉ = (n + M - 1) / M`. -/
noncomputable def mpcBlockLen (n : ℕ) (ε : ℝ) : ℕ :=
  let M := mpcMachines n ε
  (n + M - 1) / M

/-- Exact parameter geometry for all `ε ∈ (0, 1)` (used by both MPC and AMPC). -/
theorem ampc_geometry {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let M := mpcMachines n ε
    let ℓ' := mpcBlockLen n ε
    1 ≤ M ∧ 1 ≤ ℓ' ∧ M ≤ n ∧
      (M : ℝ) ≤ (n : ℝ) ^ ε ∧ (n : ℝ) ^ ε < 2 * (M : ℝ) ∧
      n ≤ M * ℓ' ∧ M * ℓ' ≤ 2 * n ∧
      (ℓ' : ℝ) ≤ 3 * (n : ℝ) ^ (1 - ε) := by
  dsimp only
  set M := mpcMachines n ε with hM_def
  set ℓ' := mpcBlockLen n ε with hℓ_def
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_r hε0.le
  have hpow_le_n : (n : ℝ) ^ ε ≤ (n : ℝ) := by
    calc
      (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_r hε1.le
      _ = (n : ℝ) := Real.rpow_one _
  have hfl_ge1 : 1 ≤ Nat.floor ((n : ℝ) ^ ε) := Nat.le_floor (by exact_mod_cast hpow_ge1)
  have hM_eq : M = Nat.floor ((n : ℝ) ^ ε) := max_eq_right hfl_ge1
  have hM1 : 1 ≤ M := by omega
  have hM_le_rpow : (M : ℝ) ≤ (n : ℝ) ^ ε := by
    rw [hM_eq]; exact Nat.floor_le (by linarith)
  have hM_le_n : M ≤ n := by
    have : (M : ℝ) ≤ (n : ℝ) := hM_le_rpow.trans hpow_le_n
    exact_mod_cast this
  have hrpow_lt : (n : ℝ) ^ ε < 2 * (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ε)
    rw [← hM_eq] at hlt
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hℓ_eq : ℓ' = (n + M - 1) / M := rfl
  have hℓ1 : 1 ≤ ℓ' := by
    rw [hℓ_eq]
    exact Nat.div_pos (by omega) (by omega)
  have hn_le_Mℓ : n ≤ M * ℓ' := by
    rw [hℓ_eq]
    have hdiv := Nat.div_add_mod (n + M - 1) M
    have hmod := Nat.mod_lt (n + M - 1) (by omega : 0 < M)
    omega
  have hMℓ_le_2n : M * ℓ' ≤ 2 * n := by
    rw [hℓ_eq]
    have hle : M * ((n + M - 1) / M) ≤ n + M - 1 := Nat.mul_div_le (n + M - 1) M
    omega
  have hℓ_rpow : (ℓ' : ℝ) ≤ 3 * (n : ℝ) ^ (1 - ε) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMℓ_r : (M : ℝ) * (ℓ' : ℝ) ≤ (n : ℝ) + (M : ℝ) := by
      have : M * ℓ' ≤ n + M := by
        rw [hℓ_eq]
        have := Nat.mul_div_le (n + M - 1) M
        omega
      exact_mod_cast this
    have hdiv_r : (ℓ' : ℝ) ≤ (n : ℝ) / (M : ℝ) + 1 := by
      have h1 : (ℓ' : ℝ) ≤ ((n : ℝ) + (M : ℝ)) / (M : ℝ) := (le_div_iff₀' hM_pos).mpr hMℓ_r
      have h2 : ((n : ℝ) + (M : ℝ)) / (M : ℝ) = (n : ℝ) / (M : ℝ) + 1 := by
        rw [add_div, div_self hM_pos.ne']
      linarith
    have hpow_1m : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := Real.one_le_rpow hn_r (by linarith)
    have hprod_pow : (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
    have hquot : (n : ℝ) / (M : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε) := by
      rw [div_le_iff₀ hM_pos]
      calc
        (n : ℝ) = (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) := hprod_pow.symm
        _ ≤ (2 * (M : ℝ)) * (n : ℝ) ^ (1 - ε) :=
          mul_le_mul_of_nonneg_right hrpow_lt.le (by linarith)
        _ = 2 * (n : ℝ) ^ (1 - ε) * (M : ℝ) := by ring
    linarith
  exact ⟨hM1, hℓ1, hM_le_n, hM_le_rpow, hrpow_lt, hn_le_Mℓ, hMℓ_le_2n, hℓ_rpow⟩

/-- Extra MPC constraint for `ε ∈ (0, 0.5]`: `M ≤ ℓ'`, ensuring every machine can store a message
from every other machine in a single round. -/
theorem mpc_geometry {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    mpcMachines n ε ≤ mpcBlockLen n ε := by
  have hg := ampc_geometry hn hε0 (by linarith)
  set M := mpcMachines n ε
  set ℓ' := mpcBlockLen n ε
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_sq : (M : ℝ) * (M : ℝ) ≤ (n : ℝ) := by
    have hle : (M : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hg.2.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hn_r hε_half)
    calc
      (M : ℝ) * (M : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul hle hle (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) :=
        (Real.rpow_add (by linarith : (0 : ℝ) < (n : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ)).symm
      _ = (n : ℝ) := by norm_num
  have hM_sq_nat : M * M ≤ n := by exact_mod_cast hM_sq
  have hMℓ := hg.2.2.2.2.2.1
  nlinarith

/-! ### Part 2: Superblock Covering of All `2n + 1` Centers -/

/-- Superblock starting index in `S` assigned to machine `k` when `4 * ℓ' < n`.
Machine `0` holds `[0, 4ℓ')`, machines `1 ≤ k ≤ n/ℓ' - 4` hold `[kℓ', (k+4)ℓ')`,
machine `n/ℓ' - 3` holds `[n - 4ℓ', n)` for interior `B₂ = [n - 3ℓ', n - 2ℓ')`, and
machine `n/ℓ' - 2` holds `[n - 4ℓ', n)` for the right boundary `[n - 2ℓ', n]`. -/
@[expose] def superblockStart (n ℓ' k : ℕ) : ℕ :=
  let q := n / ℓ'
  if k = 0 then 0
  else if k + 4 ≤ q then k * ℓ'
  else n - 4 * ℓ'

/-- Every superblock lies strictly inside `[0, n]`. -/
theorem superblockStart_add_le {n ℓ' k : ℕ} (h4 : 4 * ℓ' < n) :
    superblockStart n ℓ' k + 4 * ℓ' ≤ n := by
  unfold superblockStart
  dsimp only
  split_ifs with h0 hq
  · omega
  · have hqle : (n / ℓ') * ℓ' ≤ n := Nat.div_mul_le_self n ℓ'
    have hmul : (k + 4) * ℓ' ≤ (n / ℓ') * ℓ' := Nat.mul_le_mul_right ℓ' hq
    nlinarith
  · omega

/-- Superblock starting index for machine `0` is `0`. -/
@[simp] theorem superblockStart_zero (n ℓ' : ℕ) : superblockStart n ℓ' 0 = 0 := rfl

/-- Superblock starting index for interior machines `k ≥ 1` with `k + 4 ≤ n / ℓ'`. -/
theorem superblockStart_of_add_four_le {n ℓ' k : ℕ} (hk0 : k ≠ 0) (hk : k + 4 ≤ n / ℓ') :
    superblockStart n ℓ' k = k * ℓ' := by
  unfold superblockStart
  simp [hk0, hk]

/-- Superblock starting index for trailing machines `k ≠ 0` with `n / ℓ' < k + 4`. -/
theorem superblockStart_of_not_add_four_le {n ℓ' k : ℕ} (hk0 : k ≠ 0) (hk : ¬ k + 4 ≤ n / ℓ') :
    superblockStart n ℓ' k = n - 4 * ℓ' := by
  unfold superblockStart
  simp [hk0, hk]

/-- Boundary soundness (left): for any center `c ≤ 4 * ℓ'`, the local radius inside
`S.extract 0 (4 * ℓ')` equals `radius S c`. -/
theorem radius_prefix_boundary {α : Type*} [DecidableEq α] {S : List α} {ℓ' c : ℕ}
    (h4 : 4 * ℓ' ≤ S.length) (hc : c ≤ 4 * ℓ') :
    radius (S.extract 0 (4 * ℓ')) c = radius S c := by
  have hlen : (S.extract 0 (4 * ℓ')).length = 4 * ℓ' := by
    simpa using length_extract_add (S := S) (i := 0) (m := 4 * ℓ') (by omega)
  have hiff : ∀ k, IsPalRadius (S.extract 0 (4 * ℓ')) c k ↔ IsPalRadius S c k := by
    intro k
    unfold IsPalRadius
    rw [hlen]
    have hsub : ∀ h1 : k ≤ c / 2,
        (S.extract 0 (4 * ℓ')).extract (c / 2 - k) ((c + 1) / 2 + k) =
          S.extract (c / 2 - k) ((c + 1) / 2 + k) := by
      intro h1
      simp only [List.extract_eq_take_drop, List.drop_zero, List.drop_take, List.take_take,
        Nat.sub_zero]
      have : min ((c + 1) / 2 + k - (c / 2 - k)) (4 * ℓ' - (c / 2 - k)) =
          (c + 1) / 2 + k - (c / 2 - k) := by omega
      rw [this]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, hsub h1 ▸ h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, (hsub h1).symm ▸ h3⟩
  have hle1 : radius (S.extract 0 (4 * ℓ')) c ≤ radius S c :=
    (isPalRadius_iff_le_radius (w := S) (c := c) (by omega)).mp
      ((hiff _).mp ((isPalRadius_iff_le_radius (w := S.extract 0 (4 * ℓ')) (c := c)
        (by omega)).mpr le_rfl))
  have hle2 : radius S c ≤ radius (S.extract 0 (4 * ℓ')) c :=
    (isPalRadius_iff_le_radius (w := S.extract 0 (4 * ℓ')) (c := c) (by omega)).mp
      ((hiff _).mpr ((isPalRadius_iff_le_radius (w := S) (c := c) (by omega)).mpr le_rfl))
  omega

/-- Boundary soundness (right): for any center `2 * S.length - 4 * ℓ' ≤ c ≤ 2 * S.length`,
the local radius inside `S.extract (S.length - 4 * ℓ') S.length` at shifted center
`c - 2 * (S.length - 4 * ℓ')` equals `radius S c`. -/
theorem radius_suffix_boundary {α : Type*} [DecidableEq α] {S : List α} {ℓ' c : ℕ}
    (h4 : 4 * ℓ' ≤ S.length) (hc1 : 2 * S.length - 4 * ℓ' ≤ c) (hc2 : c ≤ 2 * S.length) :
    radius (S.extract (S.length - 4 * ℓ') S.length) (c - 2 * (S.length - 4 * ℓ')) = radius S c := by
  set i := S.length - 4 * ℓ' with hi_def
  have hi_add : i + 4 * ℓ' = S.length := by omega
  have hlen : (S.extract i S.length).length = 4 * ℓ' := by
    rw [← hi_add]; exact length_extract_add (by omega)
  have hiff : ∀ k, IsPalRadius (S.extract i S.length) (c - 2 * i) k ↔ IsPalRadius S c k := by
    intro k
    unfold IsPalRadius
    rw [hlen]
    have hext : ∀ (h1 : k ≤ (c - 2 * i) / 2) (h2 : (c - 2 * i + 1) / 2 + k ≤ 4 * ℓ'),
        (S.extract i S.length).extract ((c - 2 * i) / 2 - k) ((c - 2 * i + 1) / 2 + k) =
          S.extract (c / 2 - k) ((c + 1) / 2 + k) := by
      intro h1 h2
      simp only [List.extract_eq_take_drop, List.drop_take, List.drop_drop, List.take_take]
      have ha : i + ((c - 2 * i) / 2 - k) = c / 2 - k := by omega
      have hb : min ((c - 2 * i + 1) / 2 + k - ((c - 2 * i) / 2 - k))
          (S.length - i - ((c - 2 * i) / 2 - k)) = (c + 1) / 2 + k - (c / 2 - k) := by omega
      rw [ha, hb]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by omega, by omega, hext h1 h2 ▸ h3⟩
    · rintro ⟨h1, h2, h3⟩
      have h1' : k ≤ (c - 2 * i) / 2 := by omega
      have h2' : (c - 2 * i + 1) / 2 + k ≤ 4 * ℓ' := by omega
      exact ⟨h1', h2', (hext h1' h2').symm ▸ h3⟩
  have hle1 : radius (S.extract i S.length) (c - 2 * i) ≤ radius S c :=
    (isPalRadius_iff_le_radius (w := S) (c := c) (by omega)).mp
      ((hiff _).mp ((isPalRadius_iff_le_radius (w := S.extract i S.length) (c := c - 2 * i)
        (by omega)).mpr le_rfl))
  have hle2 : radius S c ≤ radius (S.extract i S.length) (c - 2 * i) :=
    (isPalRadius_iff_le_radius (w := S.extract i S.length) (c := c - 2 * i) (by omega)).mp
      ((hiff _).mpr ((isPalRadius_iff_le_radius (w := S) (c := c) (by omega)).mpr le_rfl))
  omega

/-- Owner machine for every center `c ≤ 2 * n` when `4 * ℓ' < n` and `n ≤ M * ℓ'`. -/
@[expose] def centerOwner (n ℓ' c : ℕ) : ℕ :=
  let q := n / ℓ'
  if c ≤ 4 * ℓ' then 0
  else if 2 * n - 4 * ℓ' ≤ c then q - 2
  else if 2 * n - 6 * ℓ' + 1 ≤ c then q - 3
  else (c - 1) / (2 * ℓ') - 1

/-- Every center `c ≤ 2 * n` is assigned to a valid machine `< M` whose superblock covers `c`
(either as a boundary center on machines `0` or `q - 2`, or as an interior `B₂` center on
machines `1 ≤ k ≤ q - 3`). -/
theorem superblock_covers_all_centers {n M ℓ' c : ℕ}
    (h4 : 4 * ℓ' < n) (hℓ : 1 ≤ ℓ') (hM : n ≤ M * ℓ') (hc : c ≤ 2 * n) :
    let q := n / ℓ'
    let k := centerOwner n ℓ' c
    k < M ∧
      ((k = 0 ∧ c ≤ 4 * ℓ') ∨
       (k = q - 2 ∧ 2 * n - 4 * ℓ' ≤ c) ∨
       (1 ≤ k ∧ k ≤ q - 3 ∧ centerInB2 (superblockStart n ℓ' k) ℓ' c)) := by
  dsimp only
  set q := n / ℓ' with hq_def
  have hq4 : 4 ≤ q := by
    rw [hq_def, Nat.le_div_iff_mul_le (by omega)]; omega
  have hqM : q ≤ M := by
    rw [hq_def, Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
  have hq_mul : q * ℓ' ≤ n := Nat.div_mul_le_self n ℓ'
  have hq_hi : n < (q + 1) * ℓ' := by
    have := Nat.div_add_mod n ℓ'
    have := Nat.mod_lt n (by omega : 0 < ℓ')
    nlinarith
  unfold centerOwner
  dsimp only
  split_ifs with h1 h2 h3
  · exact ⟨by omega, Or.inl ⟨rfl, h1⟩⟩
  · exact ⟨by omega, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, le_rfl, ?_⟩)⟩
    have hsb : superblockStart n ℓ' (q - 3) = n - 4 * ℓ' := by
      unfold superblockStart
      dsimp only
      split_ifs <;> omega
    rw [hsb, centerInB2_iff]
    omega
  · set k := (c - 1) / (2 * ℓ') - 1
    have h2ℓ_pos : 0 < 2 * ℓ' := by omega
    have hdiv_ge2 : 2 ≤ (c - 1) / (2 * ℓ') := by
      rw [Nat.le_div_iff_mul_le h2ℓ_pos]; omega
    have hdiv_le : (c - 1) / (2 * ℓ') ≤ q - 3 := by
      rw [Nat.div_le_iff_le_mul_add_pred h2ℓ_pos]
      have h5ℓ : 5 * ℓ' < n := by omega
      have hq5 : 5 ≤ q := by nlinarith
      have hq_eq : (q - 2) * (2 * ℓ') + 6 * ℓ' = (q + 1) * (2 * ℓ') := by
        have hq2 : q - 2 + 3 = q + 1 := by omega
        calc
          (q - 2) * (2 * ℓ') + 6 * ℓ' = (q - 2 + 3) * (2 * ℓ') := by ring
          _ = (q + 1) * (2 * ℓ') := by rw [hq2]
      have h2n_lt : 2 * n < (q + 1) * (2 * ℓ') := by nlinarith
      have hlt : c - 1 < (q - 2) * (2 * ℓ') := by omega
      have heq : (2 * ℓ') * (q - 3) + (2 * ℓ' - 1) = (q - 2) * (2 * ℓ') - 1 := by
        have : q - 2 = (q - 3) + 1 := by omega
        have hmul : (2 * ℓ') * (q - 3) + 2 * ℓ' = (q - 2) * (2 * ℓ') := by
          rw [this]; ring
        omega
      omega
    have hk1 : 1 ≤ k := by omega
    have hk_hi : k + 4 ≤ q := by omega
    have hsb : superblockStart n ℓ' k = k * ℓ' := by
      unfold superblockStart
      dsimp only
      split_ifs <;> omega
    refine ⟨by omega, Or.inr (Or.inr ⟨hk1, by omega, ?_⟩)⟩
    rw [hsb, centerInB2_iff]
    have hmod := Nat.div_add_mod (c - 1) (2 * ℓ')
    have hmlt := Nat.mod_lt (c - 1) h2ℓ_pos
    have hk_eq : (c - 1) / (2 * ℓ') = k + 1 := by omega
    rw [hk_eq] at hmod
    have hcpos : 1 ≤ c := by omega
    have hmul : 2 * ℓ' * (k + 1) = 2 * (k * ℓ') + 2 * ℓ' := by ring
    omega

/-! ### Part 3: Modular Decomposition and Exact Two-Stage LCP Querying -/

/-- The modular-decomposition fingerprint table stored by machine `y : Fin M`: entry `t`
(`t < 2 * ℓ'`) holds the KR hash of the length-`M` fragment of `S'` starting at `y + t * M`. -/
@[expose] def modDecompTable (p : ℕ) (x : ZMod p) (S' : List ℕ) (M ℓ' : ℕ) (y : Fin M) :
    List (ZMod p) :=
  (List.range (2 * ℓ')).map fun t =>
    krHash p x (S'.extract (y.val + t * M) (y.val + (t + 1) * M))

/-- Length of each machine's modular-decomposition table is `2 * ℓ'`. -/
@[simp] theorem length_modDecompTable (p : ℕ) (x : ZMod p) (S' : List ℕ) (M ℓ' : ℕ) (y : Fin M) :
    (modDecompTable p x S' M ℓ' y).length = 2 * ℓ' := by
  simp [modDecompTable]

/-- Characterization of `modDecompTable` via `List.map` over `List.range (2 * ℓ')`. -/
theorem modDecompTable_eq_map (p : ℕ) (x : ZMod p) (S' : List ℕ) (M ℓ' : ℕ) (y : Fin M) :
    modDecompTable p x S' M ℓ' y =
      (List.range (2 * ℓ')).map fun t =>
        krHash p x (S'.extract (y.val + t * M) (y.val + (t + 1) * M)) := rfl

/-- Overlapping raw window of `S'` stored by machine `k : Fin M`: covers `[k * 2ℓ', (k+2) * 2ℓ')`,
so any length-`M` substring (`M ≤ 2ℓ'`) starting in `[k * 2ℓ', (k+1) * 2ℓ')` lies inside it. -/
@[expose] def rawWindow (S' : List ℕ) (ℓ' k : ℕ) : List ℕ :=
  S'.extract (k * (2 * ℓ')) ((k + 2) * (2 * ℓ'))

/-- Characterization of `rawWindow` as a contiguous slice extraction. -/
theorem rawWindow_eq_extract (S' : List ℕ) (ℓ' k : ℕ) :
    rawWindow S' ℓ' k = S'.extract (k * (2 * ℓ')) ((k + 2) * (2 * ℓ')) := rfl

/-- Length of `rawWindow S' ℓ' k` is at most `4 * ℓ'`. -/
theorem length_rawWindow_le (S' : List ℕ) (ℓ' k : ℕ) :
    (rawWindow S' ℓ' k).length ≤ 4 * ℓ' := by
  unfold rawWindow
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
  have : (k + 2) * (2 * ℓ') = k * (2 * ℓ') + 4 * ℓ' := by ring
  omega

/-- First-stage fingerprint scan: given tables `tabI`, `tabJ` (for `i % M`, `j % M`), find the
number `t*` of consecutive matching length-`M` blocks starting at `i` and `j`. -/
@[expose] def scanMatchingBlocks {p : ℕ} (N M i j : ℕ) (tabI tabJ : List (ZMod p)) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    if i + (acc + 1) * M ≤ N ∧ j + (acc + 1) * M ≤ N ∧
        tabI.getD (i / M + acc) 0 = tabJ.getD (j / M + acc) 0 then
      scanMatchingBlocks N M i j tabI tabJ fuel (acc + 1)
    else
      acc

/-- Two-stage modular-decomposition LCP answer:
Stage 1 counts `t*` matching length-`M` blocks via KR fingerprints; Stage 2 compares at most `M`
raw characters inside the two fetched raw windows `winI`, `winJ`. -/
@[expose] def modLcpFromData {p : ℕ} (N M ℓ' i j : ℕ)
    (tabI tabJ : List (ZMod p)) (winI winJ : List ℕ) : ℕ :=
  let t := scanMatchingBlocks N M i j tabI tabJ (2 * ℓ') 0
  let i' := i + t * M
  let j' := j + t * M
  let offI := i' % (2 * ℓ')
  let offJ := j' % (2 * ℓ')
  let rem := min M (min (N - i') (min (N - j') (List.lcpLen (winI.drop offI) (winJ.drop offJ))))
  t * M + rem

/-- Boundary case of `modLcpFromData`: if Stage 1 already reaches the end of `S'`, the remainder
is `0` independently of the fetched raw windows `winI`, `winJ`. -/
theorem modLcpFromData_of_end_reached {p : ℕ} (N M ℓ' i j : ℕ)
    (tabI tabJ : List (ZMod p)) (winI winJ : List ℕ)
    (h : let t := scanMatchingBlocks N M i j tabI tabJ (2 * ℓ') 0
      i + t * M = N ∨ j + t * M = N) :
    modLcpFromData N M ℓ' i j tabI tabJ winI winJ =
      scanMatchingBlocks N M i j tabI tabJ (2 * ℓ') 0 * M := by
  dsimp only at h
  unfold modLcpFromData
  dsimp only
  set t := scanMatchingBlocks N M i j tabI tabJ (2 * ℓ') 0
  rcases h with h1 | h2
  · have h0 : min M (min (N - (i + t * M))
        (min (N - (j + t * M)) (List.lcpLen (winI.drop ((i + t * M) % (2 * ℓ')))
          (winJ.drop ((j + t * M) % (2 * ℓ')))))) = 0 := by omega
    rw [h0, Nat.add_zero]
  · have h0 : min M (min (N - (i + t * M))
        (min (N - (j + t * M)) (List.lcpLen (winI.drop ((i + t * M) % (2 * ℓ')))
          (winJ.drop ((j + t * M) % (2 * ℓ')))))) = 0 := by omega
    rw [h0, Nat.add_zero]

/-- Exactness of `scanMatchingBlocks` under fixed-length-`M` collision-freeness. -/
theorem scanMatchingBlocks_spec {p : ℕ} {x : ZMod p} {S' : List ℕ} {M ℓ' i j : ℕ}
    (hM : 1 ≤ M) (hcover : S'.length ≤ 2 * M * ℓ') (hi : i ≤ S'.length) (hj : j ≤ S'.length)
    (hcf : IsFixedLenCollisionFree p x S' M) :
    let tabI := modDecompTable p x S' M ℓ' ⟨i % M, Nat.mod_lt i (by omega)⟩
    let tabJ := modDecompTable p x S' M ℓ' ⟨j % M, Nat.mod_lt j (by omega)⟩
    let t := scanMatchingBlocks S'.length M i j tabI tabJ (2 * ℓ') 0
    t * M ≤ lcpAt S' i j ∧ lcpAt S' i j < (t + 1) * M := by
  dsimp only
  set tabI := modDecompTable p x S' M ℓ' ⟨i % M, Nat.mod_lt i (by omega)⟩
  set tabJ := modDecompTable p x S' M ℓ' ⟨j % M, Nat.mod_lt j (by omega)⟩
  have htab_eq : ∀ (pos u : ℕ), pos + (u + 1) * M ≤ S'.length →
      (modDecompTable p x S' M ℓ' ⟨pos % M, Nat.mod_lt pos (by omega)⟩).getD (pos / M + u) 0 =
        krHash p x (S'.extract (pos + u * M) (pos + (u + 1) * M)) := by
    intro pos u hle
    have hidx_lt : pos / M + u < 2 * ℓ' := by
      have hdiv := Nat.div_add_mod pos M
      have hmul : (pos / M + u + 1) * M = M * (pos / M) + (u + 1) * M := by ring
      have hmul_le : (pos / M + u + 1) * M ≤ S'.length := by omega
      nlinarith
    rw [modDecompTable, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hidx_lt),
      Option.getD_some, List.getElem_map, List.getElem_range]
    have hdiv := Nat.div_add_mod pos M
    have ha : pos % M + (pos / M + u) * M = pos + u * M := by nlinarith
    have hb : pos % M + (pos / M + u + 1) * M = pos + (u + 1) * M := by nlinarith
    rw [ha, hb]
  -- Induction invariant on `scanMatchingBlocks`.
  have hloop : ∀ (fuel acc : ℕ),
      acc + fuel = 2 * ℓ' →
      acc * M ≤ lcpAt S' i j →
      let t := scanMatchingBlocks S'.length M i j tabI tabJ fuel acc
      t * M ≤ lcpAt S' i j ∧ lcpAt S' i j < (t + 1) * M := by
    intro fuel
    induction fuel with
    | zero =>
      intro acc hsum hle
      simp only [scanMatchingBlocks]
      refine ⟨hle, ?_⟩
      have hl1 := lcpAt_le_sub_left S' i j
      have hacc : acc = 2 * ℓ' := by omega
      rw [hacc]
      have : (2 * ℓ' + 1) * M = 2 * M * ℓ' + M := by ring
      omega
    | succ fuel ih =>
      intro acc hsum hle
      unfold scanMatchingBlocks
      split_ifs with hcond
      · obtain ⟨h1, h2, hhash⟩ := hcond
        rw [htab_eq i acc h1, htab_eq j acc h2] at hhash
        have hlen_i : i + acc * M + M = i + (acc + 1) * M := by ring
        have hlen_j : j + acc * M + M = j + (acc + 1) * M := by ring
        rw [← hlen_i, ← hlen_j] at hhash
        have heq_blk := hcf (i + acc * M) (j + acc * M) (by omega) (by omega) hhash
        have hle' : (acc + 1) * M ≤ lcpAt S' i j := by
          rw [le_lcpAt_iff] at hle ⊢
          refine ⟨by omega, by omega, fun u hu => ?_⟩
          by_cases hlt : u < acc * M
          · exact hle.2.2 u hlt
          · have hk : u - acc * M < M := by omega
            have hq := congrArg (·[u - acc * M]?) heq_blk
            simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop,
              Nat.add_sub_cancel_left, hk, ↓reduceIte] at hq
            have hidx1 : i + acc * M + (u - acc * M) = i + u := by omega
            have hidx2 : j + acc * M + (u - acc * M) = j + u := by omega
            rwa [hidx1, hidx2] at hq
        exact ih (acc + 1) (by omega) hle'
      · refine ⟨hle, ?_⟩
        by_contra hge
        have hge' : (acc + 1) * M ≤ lcpAt S' i j := by omega
        rw [le_lcpAt_iff] at hge'
        apply hcond
        refine ⟨by omega, by omega, ?_⟩
        rw [htab_eq i acc (by omega), htab_eq j acc (by omega)]
        congr 1
        apply List.ext_getElem?
        intro u
        simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop]
        have hsub1 : i + (acc + 1) * M - (i + acc * M) = M := by
          have : (acc + 1) * M = acc * M + M := by ring
          omega
        have hsub2 : j + (acc + 1) * M - (j + acc * M) = M := by
          have : (acc + 1) * M = acc * M + M := by ring
          omega
        rw [hsub1, hsub2]
        by_cases hu : u < M
        · simp only [hu, ↓reduceIte]
          have hidx1 : i + acc * M + u = i + (acc * M + u) := by omega
          have hidx2 : j + acc * M + u = j + (acc * M + u) := by omega
          rw [hidx1, hidx2]
          exact hge'.2.2 (acc * M + u) (by nlinarith)
        · simp [hu]
  exact hloop (2 * ℓ') 0 (by omega) (by simp)

/-- **Exactness of modular-decomposition two-stage LCP** (`main.tex:240-245`):
Whenever `krHash p x` is length-`M`-collision-free on `S'`, `modLcpFromData` returns
`lcpAt S' i j` identically. -/
theorem modLcpFromData_eq_lcpAt {p : ℕ} {x : ZMod p} {S' : List ℕ} {M ℓ' i j : ℕ}
    (hM : 1 ≤ M) (hMℓ : M ≤ ℓ') (hcover : S'.length ≤ 2 * M * ℓ')
    (hi : i ≤ S'.length) (hj : j ≤ S'.length)
    (hcf : IsFixedLenCollisionFree p x S' M) :
    let tabI := modDecompTable p x S' M ℓ' ⟨i % M, Nat.mod_lt i (by omega)⟩
    let tabJ := modDecompTable p x S' M ℓ' ⟨j % M, Nat.mod_lt j (by omega)⟩
    let t := scanMatchingBlocks S'.length M i j tabI tabJ (2 * ℓ') 0
    let winI := rawWindow S' ℓ' ((i + t * M) / (2 * ℓ'))
    let winJ := rawWindow S' ℓ' ((j + t * M) / (2 * ℓ'))
    modLcpFromData S'.length M ℓ' i j tabI tabJ winI winJ = lcpAt S' i j := by
  dsimp only
  set tabI := modDecompTable p x S' M ℓ' ⟨i % M, Nat.mod_lt i (by omega)⟩
  set tabJ := modDecompTable p x S' M ℓ' ⟨j % M, Nat.mod_lt j (by omega)⟩
  set t := scanMatchingBlocks S'.length M i j tabI tabJ (2 * ℓ') 0
  have hspec := scanMatchingBlocks_spec hM hcover hi hj hcf
  obtain ⟨hlo, hhi⟩ := hspec
  change t * M ≤ lcpAt S' i j at hlo
  change lcpAt S' i j < (t + 1) * M at hhi
  unfold modLcpFromData
  dsimp only
  set i' := i + t * M
  set j' := j + t * M
  have hi'_le : i' ≤ S'.length := by have := lcpAt_le_sub_left S' i j; omega
  have hj'_le : j' ≤ S'.length := by have := lcpAt_le_sub_right S' i j; omega
  have hlcp_split : lcpAt S' i j = t * M + lcpAt S' i' j' :=
    lcpAt_eq_add_lcpAt_add hlo
  have hrem_lt : lcpAt S' i' j' < M := by nlinarith
  -- Show `(rawWindow S' ℓ' (pos / (2*ℓ'))).drop (pos % (2*ℓ'))` agrees with `S'.drop pos`
  -- on the first `min M (S'.length - pos)` characters!
  have hwin_take : ∀ (pos : ℕ), pos ≤ S'.length →
      ((rawWindow S' ℓ' (pos / (2 * ℓ'))).drop (pos % (2 * ℓ'))).take (min M (S'.length - pos)) =
        (S'.drop pos).take (min M (S'.length - pos)) := by
    intro pos hpos
    unfold rawWindow
    have h2ℓ_pos : 0 < 2 * ℓ' := by omega
    have hdiv := Nat.div_add_mod pos (2 * ℓ')
    have hmod := Nat.mod_lt pos h2ℓ_pos
    simp only [List.extract_eq_take_drop, List.drop_take, List.drop_drop, List.take_take]
    have hstart : pos / (2 * ℓ') * (2 * ℓ') + pos % (2 * ℓ') = pos := by
      rw [mul_comm] at hdiv; exact hdiv
    have hlen_ge : min M (S'.length - pos) ≤
        (pos / (2 * ℓ') + 2) * (2 * ℓ') - pos / (2 * ℓ') * (2 * ℓ') - pos % (2 * ℓ') := by
      have : (pos / (2 * ℓ') + 2) * (2 * ℓ') = pos / (2 * ℓ') * (2 * ℓ') + 4 * ℓ' := by ring
      omega
    rw [hstart, Nat.min_eq_left hlen_ge]
  have hrem_eq : min M (min (S'.length - i') (min (S'.length - j')
      (List.lcpLen ((rawWindow S' ℓ' (i' / (2 * ℓ'))).drop (i' % (2 * ℓ')))
        ((rawWindow S' ℓ' (j' / (2 * ℓ'))).drop (j' % (2 * ℓ')))))) = lcpAt S' i' j' := by
    set wI := (rawWindow S' ℓ' (i' / (2 * ℓ'))).drop (i' % (2 * ℓ'))
    set wJ := (rawWindow S' ℓ' (j' / (2 * ℓ'))).drop (j' % (2 * ℓ'))
    have hkey : ∀ k ≤ min M (min (S'.length - i') (S'.length - j')),
        k ≤ List.lcpLen wI wJ ↔ k ≤ lcpAt S' i' j' := by
      intro k hk
      have hk1 : k ≤ min M (S'.length - i') := by omega
      have hk2 : k ≤ min M (S'.length - j') := by omega
      have hti : wI.take k = (S'.drop i').take k := by
        rw [← Nat.min_eq_left hk1, ← List.take_take, hwin_take i' hi'_le, List.take_take]
      have htj : wJ.take k = (S'.drop j').take k := by
        rw [← Nat.min_eq_left hk2, ← List.take_take, hwin_take j' hj'_le, List.take_take]
      have hli : k ≤ wI.length := by
        have hlen := congrArg List.length hti
        rw [List.length_take, List.length_take] at hlen
        have hdrop : (S'.drop i').length = S'.length - i' := List.length_drop
        omega
      have hlj : k ≤ wJ.length := by
        have hlen := congrArg List.length htj
        rw [List.length_take, List.length_take] at hlen
        have hdrop : (S'.drop j').length = S'.length - j' := List.length_drop
        omega
      rw [List.le_lcpLen_iff, le_lcpAt_iff_take_eq, hti, htj]
      have hdi : k ≤ S'.length - i' := by omega
      have hdj : k ≤ S'.length - j' := by omega
      exact ⟨fun ⟨_, _, h⟩ => ⟨hdi, hdj, h⟩, fun ⟨_, _, h⟩ => ⟨hli, hlj, h⟩⟩
    have hl_le : lcpAt S' i' j' ≤ min M (min (S'.length - i') (S'.length - j')) := by
      have := lcpAt_le_sub_left S' i' j'
      have := lcpAt_le_sub_right S' i' j'
      omega
    have hge : lcpAt S' i' j' ≤ List.lcpLen wI wJ := (hkey _ hl_le).mpr le_rfl
    set lhs := min M (min (S'.length - i') (min (S'.length - j') (List.lcpLen wI wJ)))
    have hlhs_le : lhs ≤ min M (min (S'.length - i') (S'.length - j')) := by omega
    have hlhs_lcp : lhs ≤ lcpAt S' i' j' := (hkey lhs hlhs_le).mp (by omega)
    omega
  rw [hlcp_split, hrem_eq]


end Papers.arxiv_2511_13014
