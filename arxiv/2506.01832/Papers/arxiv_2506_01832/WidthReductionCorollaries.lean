module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.DedekindMixing
public import Papers.arxiv_2506_01832.PGroups
public import Papers.arxiv_2506_01832.GKMPrg
public import Papers.arxiv_2506_01832.WidthReduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main PRG corollaries (`cor:intro`, Section 1 & Section 8) and non-vacuity witnesses

This module combines Theorem 1.3 (`thm_reduction_no_spill`) with:
- `isMixing_dedekind_two_group` and `cor_prg_p_groups` to prove `cor_intro_dedekind_2group`:
  an unconditional PRG for `(ℓ, w, 0)`-block products over every Dedekind `2`-group `ℚ₈ × ℤ₂^t`
  with seed length `O_t((w + log(ℓ / ε)) * log^2(w + log(ℓ / ε)) + log log n * log(...))`.
- `isMixing_of_commGroup` and `claim_gkm_prg` to prove `cor_intro_comm_unconditional`:
  an unconditional PRG for `(ℓ, w, 0)`-block products over any finite commutative group.
- `isMixing_of_commGroup` and `gkm_prg_of_linear_form_prg` to prove `cor_intro_comm_of_gkm`:
  the conditional GKM-to-width-`w` reduction for any finite commutative group.
- Intended-domain non-vacuity witnesses on `QuaternionGroup 2` and `Multiplicative (ZMod 6)`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Padding block-product length and `2`-group membership -/

/-- Pad an `(ℓ', w, q)`-block product to length `ℓ_cap ≥ ℓ'` with identity blocks, preserving
evaluation on every input `x : BitString n`. -/
def BlockProduct.padLen {n ℓ' w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ' w q G) (ℓ_cap : ℕ) :
    BlockProduct n ℓ_cap w q G where
  spill := B.spill
  blocks i := if hi : i.1 < ℓ' then B.blocks ⟨i.1, hi⟩ else ∅
  card_spill := B.card_spill
  card_blocks i := by
    split_ifs with hi
    · exact B.card_blocks ⟨i.1, hi⟩
    · simp
  disjoint_spill i := by
    split_ifs with hi
    · exact B.disjoint_spill ⟨i.1, hi⟩
    · exact Finset.disjoint_empty_right _
  pairwise_disjoint i j hij := by
    dsimp only
    split_ifs with hi hj
    · exact B.pairwise_disjoint fun heq => hij (Fin.ext (Fin.mk.inj heq))
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  spillPrefix := B.spillPrefix
  blockFn i u :=
    if hi : i.1 < ℓ' then
      B.blockFn ⟨i.1, hi⟩ (fun j => u ⟨j.1, by simp only [hi, ↓reduceDIte]; exact j.2⟩)
    else 1
  spillAfter i a := if hi : i.1 < ℓ' then B.spillAfter ⟨i.1, hi⟩ a else 1

/-- Padding a block product with identity blocks preserves `BlockProduct.eval`. -/
theorem BlockProduct.eval_padLen {n ℓ' ℓ_cap w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ' w q G) (hℓ : ℓ' ≤ ℓ_cap) (x : BitString n) :
    (B.padLen ℓ_cap).eval x = B.eval x := by
  simp only [BlockProduct.eval_eq_prod]
  dsimp only [BlockProduct.padLen]
  congr 1
  let f (i : ℕ) : G :=
    if hi : i < ℓ' then
      B.blockFn ⟨i, hi⟩ ((B.blocks ⟨i, hi⟩).restrict x) * B.spillAfter ⟨i, hi⟩ (B.spill.restrict x)
    else 1
  have hfr : ∀ k : ℕ, List.range k = (List.finRange k).map Fin.val := fun k => by
    refine List.ext_getElem
      (by simp only [List.length_range, List.length_map, List.length_finRange])
      fun i _ _ => by
        simp only [List.getElem_range, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  have h1 : ((List.finRange ℓ_cap).map fun i =>
      (if hi : i.1 < ℓ' then
        B.blockFn ⟨i.1, hi⟩ (fun j =>
          ((if hi' : i.1 < ℓ' then B.blocks ⟨i.1, hi'⟩ else ∅).restrict x)
            ⟨j.1, by simp only [hi, ↓reduceDIte]; exact j.2⟩)
      else 1) * (if hi : i.1 < ℓ' then B.spillAfter ⟨i.1, hi⟩ (B.spill.restrict x) else 1)) =
      (List.range ℓ_cap).map f := by
    rw [hfr ℓ_cap, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, f]
    split_ifs with hlt
    · rfl
    · simp
  have h2 : ((List.finRange ℓ').map fun i =>
      B.blockFn i ((B.blocks i).restrict x) * B.spillAfter i (B.spill.restrict x)) =
      (List.range ℓ').map f := by
    rw [hfr ℓ', List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, f, i.2, ↓reduceDIte]
  rw [h1, h2]
  have hsplit : ℓ_cap = ℓ' + (ℓ_cap - ℓ') := by omega
  conv_lhs => rw [hsplit, List.range_add, List.map_append, List.prod_append]
  have htail : (((List.range (ℓ_cap - ℓ')).map (ℓ' + ·)).map f).prod = 1 := by
    rw [List.map_map]
    refine List.prod_eq_one fun g hg => ?_
    rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, f, show ¬ (ℓ' + k < ℓ') by omega, ↓reduceDIte]
  rw [htail, mul_one]

/-- Every Dedekind `2`-group `ℚ₈ × ℤ₂^t` is a finite `2`-group of order `2 ^ (3 + t)`. -/
theorem isPGroup_dedekind_two_group (t : ℕ) :
    IsPGroup 2 (QuaternionGroup 2 × (Fin t → Multiplicative (ZMod 2))) := by
  rw [IsPGroup.iff_card]
  refine ⟨3 + t, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    QuaternionGroup.card, Fintype.card_multiplicative, ZMod.card, pow_add]
  norm_num

/-! ### Error-rescaling and parameter-bounding helper -/

/-- Shared fixed-point error rescaling for `thm_reduction_no_spill`: given `c_G ≥ 1`, `m`,
`ε > 0`, `w`, and `ℓ`, produces a rescaled error `ε' ∈ (0, 1 / 2]` such that:
1. `(c_G : ℝ) * (A' : ℝ) * ε' ≤ ε`;
2. `L' ≤ L₀ + A₀ + 2 * Nat.clog 2 (c_G + 2) + 8`;
3. `A' ≤ A₀ + 2 * Nat.clog 2 (c_G + 2) + 10`;
4. `Nat.ceil (Real.log (1 / min ε' 1)) ≤ L'`;
5. `Nat.clog 2 (ℓ_cap' + 3 * L' + 2) ≤`
`   Nat.clog 2 (ℓ + 2) + 35 * Nat.clog 2 (m + 2) + 35 * L' + 400`. -/
private lemma rescale_eps_params {c_G m ℓ w : ℕ} (hcG : 1 ≤ c_G)
    {ε : ℝ} (hε0 : 0 < ε) :
    let ε₀ : ℝ := min ε (1 / 2)
    let L₀ : ℕ := max 1 (Nat.clog 2 (Nat.ceil (1 / ε₀) + 1) + 1)
    let A₀ : ℕ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L₀ + 2)
    let logC : ℕ := Nat.clog 2 (c_G + 2)
    let logM : ℕ := Nat.clog 2 (m + 2)
    let D : ℕ := A₀ + 2 * logC + 10
    let ε' : ℝ := ε₀ / ((4 * c_G * D : ℕ) : ℝ)
    let L' : ℕ := max 1 (Nat.clog 2 (Nat.ceil (1 / ε') + 1) + 1)
    let A' : ℕ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L' + 2)
    let w₀' : ℕ := max 12 (max (Nat.clog 2 (m + 1)) (Nat.clog 2 (L' + 1) + 12))
    let ℓ_cap' : ℕ := max ℓ (m ^ 5 * 2 ^ (30 * w₀'))
    0 < ε' ∧ ε' ≤ 1 / 2 ∧
    (c_G : ℝ) * (A' : ℝ) * ε' ≤ ε ∧
    L' ≤ L₀ + A₀ + 2 * logC + 8 ∧
    A' ≤ D ∧
    Nat.ceil (Real.log (1 / min ε' 1)) ≤ L' ∧
    Nat.clog 2 (ℓ_cap' + 3 * L' + 2) ≤
      Nat.clog 2 (ℓ + 2) + 35 * logM + 35 * L' + 400 := by
  intro ε₀ L₀ A₀ logC logM D ε' L' A' w₀' ℓ_cap'
  have hε₀_pos : 0 < ε₀ := lt_min hε0 (by norm_num)
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hL₀_pos : 1 ≤ L₀ := le_max_left _ _
  have hA₀_pos : 1 ≤ A₀ := Nat.clog_pos (by norm_num) (by omega)
  have hlogC_pos : 1 ≤ logC := Nat.clog_pos (by norm_num) (by omega)
  have hD_pos : 10 ≤ D := by dsimp only [D]; omega
  set M : ℕ := 4 * c_G * D
  have hM_ge4 : 4 ≤ M := by
    have h1 : 1 ≤ c_G * D := Nat.mul_pos hcG (by omega)
    calc 4 ≤ 4 * (c_G * D) := by omega
      _ = M := by dsimp only [M]; ring
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hε'_pos : 0 < ε' := div_pos hε₀_pos hM_r_pos
  have hε'_half : ε' ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    exact (div_le_self hε₀_pos.le h1).trans hε₀_half
  -- Bound `Nat.clog 2 (M + 1) ≤ A₀ + 2 * logC + 7`.
  have hlogM_le : Nat.clog 2 (M + 1) ≤ A₀ + 2 * logC + 7 := by
    have h1 : M + 1 ≤ 2 ^ (A₀ + 2 * logC + 7) := by
      have hc_pow : c_G ≤ 2 ^ logC := by
        have := Nat.le_pow_clog (by norm_num : 1 < 2) (c_G + 2)
        dsimp only [logC]; omega
      have h2A : 2 ≤ 2 ^ A₀ := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ A₀ := Nat.pow_le_pow_right (by norm_num) hA₀_pos
      have h2C : 2 ≤ 2 ^ logC := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ logC := Nat.pow_le_pow_right (by norm_num) hlogC_pos
      have hA_pow : A₀ ≤ 2 ^ A₀ := Nat.le_of_lt Nat.lt_two_pow_self
      have hC_pow : logC ≤ 2 ^ logC := Nat.le_of_lt Nat.lt_two_pow_self
      have hD_le : D ≤ 16 * (2 ^ A₀ * 2 ^ logC) := by
        have h1 : A₀ ≤ 2 ^ A₀ * 2 ^ logC := hA_pow.trans (Nat.le_mul_of_pos_right _ (by omega))
        have h2 : logC ≤ 2 ^ A₀ * 2 ^ logC := hC_pow.trans (Nat.le_mul_of_pos_left _ (by omega))
        have h3 : 4 ≤ 2 ^ A₀ * 2 ^ logC := Nat.mul_le_mul h2A h2C
        dsimp only [D]; omega
      have hM_le : M ≤ 64 * (2 ^ A₀ * (2 ^ logC * 2 ^ logC)) := by
        calc M = 4 * c_G * D := rfl
          _ ≤ 4 * 2 ^ logC * (16 * (2 ^ A₀ * 2 ^ logC)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 hc_pow) hD_le
          _ = 64 * (2 ^ A₀ * (2 ^ logC * 2 ^ logC)) := by ring
      have hpow_eq : 2 ^ (A₀ + 2 * logC + 7) = 128 * (2 ^ A₀ * (2 ^ logC * 2 ^ logC)) := by
        rw [show A₀ + 2 * logC + 7 = (A₀ + (logC + logC)) + 7 by omega, pow_add, pow_add, pow_add,
          show (2 : ℕ) ^ 7 = 128 by norm_num]
        ring
      have hpos : 1 ≤ 2 ^ A₀ * (2 ^ logC * 2 ^ logC) := by
        have := Nat.mul_pos (by omega : 0 < 2 ^ A₀) (Nat.mul_pos (by omega : 0 < 2 ^ logC)
          (by omega : 0 < 2 ^ logC))
        omega
      rw [hpow_eq]; omega
    exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h1
  -- Bound `L' ≤ L₀ + Nat.clog 2 (M + 1) + 1 ≤ L₀ + A₀ + 2 * logC + 8`.
  have hL'_le : L' ≤ L₀ + A₀ + 2 * logC + 8 := by
    have hceil_le : Nat.ceil (1 / ε') ≤ M * Nat.ceil (1 / ε₀) := by
      refine Nat.ceil_le.mpr ?_
      have hinv : 1 / ε' = (M : ℝ) * (1 / ε₀) := by
        dsimp only [ε', M]; field_simp
      rw [hinv]
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    have hpow_c0 : Nat.ceil (1 / ε₀) + 1 ≤ 2 ^ L₀ :=
      (Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / ε₀) + 1)).trans
        (Nat.pow_le_pow_right (by norm_num) (le_trans (Nat.le_succ _) (le_max_right _ _)))
    have hpow_M : M + 1 ≤ 2 ^ Nat.clog 2 (M + 1) := Nat.le_pow_clog (by norm_num : 1 < 2) _
    have hpow_tot : Nat.ceil (1 / ε') + 1 ≤ 2 ^ (Nat.clog 2 (M + 1) + L₀) := by
      calc Nat.ceil (1 / ε') + 1 ≤ M * Nat.ceil (1 / ε₀) + 1 := Nat.add_le_add_right hceil_le 1
        _ ≤ (M + 1) * (Nat.ceil (1 / ε₀) + 1) := by
            rw [Nat.add_mul, Nat.mul_add, one_mul, mul_one]; omega
        _ ≤ 2 ^ Nat.clog 2 (M + 1) * 2 ^ L₀ := Nat.mul_le_mul hpow_M hpow_c0
        _ = 2 ^ (Nat.clog 2 (M + 1) + L₀) := (pow_add 2 _ _).symm
    have hcl : Nat.clog 2 (Nat.ceil (1 / ε') + 1) ≤ Nat.clog 2 (M + 1) + L₀ :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hpow_tot
    dsimp only [L']; omega
  -- Bound `A' ≤ D`.
  have hA'_le : A' ≤ D := by
    have h1 : w + Nat.clog 2 (ℓ + 2) + L' + 2 ≤ 2 ^ D := by
      have hSA : w + Nat.clog 2 (ℓ + 2) + L₀ + 2 ≤ 2 ^ A₀ :=
        Nat.le_pow_clog (by norm_num : 1 < 2) _
      have h2A_le : 2 ^ A₀ ≤ 2 ^ (A₀ + 2 * logC + 9) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlin_le : A₀ + 2 * logC + 8 ≤ 2 ^ (A₀ + 2 * logC + 9) :=
        (by omega : A₀ + 2 * logC + 8 ≤ A₀ + 2 * logC + 9).trans
          (Nat.le_of_lt Nat.lt_two_pow_self)
      have hpowD : 2 ^ D = 2 * 2 ^ (A₀ + 2 * logC + 9) := by
        rw [show D = (A₀ + 2 * logC + 9) + 1 by dsimp only [D], pow_succ']
      rw [hpowD]; omega
    exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h1
  -- Error bound `(c_G : ℝ) * (A' : ℝ) * ε' ≤ ε`.
  have herr_le : (c_G : ℝ) * (A' : ℝ) * ε' ≤ ε := by
    have hA'_r : (A' : ℝ) ≤ (D : ℝ) := by exact_mod_cast hA'_le
    have hstep : (c_G : ℝ) * (A' : ℝ) * ε' ≤ (c_G : ℝ) * (D : ℝ) * ε' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA'_r (by positivity)) hε'_pos.le
    have hcalc : (c_G : ℝ) * (D : ℝ) * ε' = ε₀ / 4 := by
      dsimp only [ε', M]
      have hcG_ne : (c_G : ℝ) ≠ 0 := by exact_mod_cast (by omega : c_G ≠ 0)
      have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      push_cast
      field_simp
    linarith [hstep, hcalc, hε₀_le, hε₀_pos]
  -- Bound `Nat.ceil (Real.log (1 / min ε' 1)) ≤ L'`.
  have hlog_eps : Nat.ceil (Real.log (1 / min ε' 1)) ≤ L' := by
    have hmin_eq : min ε' 1 = ε' := min_eq_left (hε'_half.trans (by norm_num))
    rw [hmin_eq]
    refine Nat.ceil_le.mpr ?_
    have hinv_le : 1 / ε' ≤ (2 : ℝ) ^ L' := by
      have h1 : 1 / ε' ≤ (Nat.ceil (1 / ε') : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / ε') ≤ 2 ^ L' := by
        have hc := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / ε') + 1)
        have hp : 2 ^ Nat.clog 2 (Nat.ceil (1 / ε') + 1) ≤ 2 ^ L' :=
          Nat.pow_le_pow_right (by norm_num) (le_trans (Nat.le_succ _) (le_max_right _ _))
        omega
      exact h1.trans (by exact_mod_cast h2)
    have hlog_le : Real.log (1 / ε') ≤ Real.log ((2 : ℝ) ^ L') :=
      Real.log_le_log (one_div_pos.mpr hε'_pos) hinv_le
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    calc Real.log (1 / ε') ≤ Real.log ((2 : ℝ) ^ L') := hlog_le
      _ = (L' : ℝ) * Real.log 2 := Real.log_pow 2 L'
      _ ≤ (L' : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      _ = (L' : ℝ) := mul_one _
  -- Bound `Nat.clog 2 (ℓ_cap' + 3 * L' + 2) ≤ Nat.clog 2 (ℓ + 2) + 35 * logM + 35 * L' + 400`.
  have hcap_clog : Nat.clog 2 (ℓ_cap' + 3 * L' + 2) ≤
      Nat.clog 2 (ℓ + 2) + 35 * logM + 35 * L' + 400 := by
    have hL'_pos : 1 ≤ L' := le_max_left _ _
    have hw0'_le : w₀' ≤ logM + L' + 12 := by
      have h1 : Nat.clog 2 (m + 1) ≤ logM := Nat.clog_mono_right 2 (by omega)
      have h2 : Nat.clog 2 (L' + 1) ≤ L' := by
        refine (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr ?_
        have : ∀ k ≥ 1, k + 1 ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            rw [pow_succ']; omega
        exact this L' hL'_pos
      dsimp only [w₀']; omega
    have hm5_pow : m ^ 5 ≤ 2 ^ (5 * logM) := by
      have hm1 : m ≤ 2 ^ logM := by
        have := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 2)
        dsimp only [logM]; omega
      calc m ^ 5 ≤ (2 ^ logM) ^ 5 := Nat.pow_le_pow_left hm1 5
        _ = 2 ^ (5 * logM) := by rw [← pow_mul, Nat.mul_comm]
    have hstart_pow : m ^ 5 * 2 ^ (30 * w₀') ≤ 2 ^ (35 * logM + 30 * L' + 360) := by
      calc m ^ 5 * 2 ^ (30 * w₀')
          ≤ 2 ^ (5 * logM) * 2 ^ (30 * (logM + L' + 12)) :=
            Nat.mul_le_mul hm5_pow (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 ^ (5 * logM + 30 * (logM + L' + 12)) := (pow_add 2 _ _).symm
        _ = 2 ^ (35 * logM + 30 * L' + 360) := congrArg (2 ^ ·) (by omega)
    have hℓ_pow : ℓ ≤ 2 ^ Nat.clog 2 (ℓ + 2) := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (ℓ + 2); omega
    have h3L_pow : 3 * L' + 2 ≤ 2 ^ (3 * L' + 2) := Nat.le_of_lt Nat.lt_two_pow_self
    set E : ℕ := Nat.clog 2 (ℓ + 2) + 35 * logM + 35 * L' + 398
    have h1 : ℓ_cap' ≤ 2 ^ E := by
      dsimp only [ℓ_cap']
      refine max_le (hℓ_pow.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [E]; omega)))
        (hstart_pow.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [E]; omega)))
    have h2 : 3 * L' + 2 ≤ 2 ^ E :=
      h3L_pow.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [E]; omega))
    have hsum : ℓ_cap' + 3 * L' + 2 ≤ 2 ^ (E + 2) := by
      have hpow : 2 ^ (E + 2) = 4 * 2 ^ E := by
        rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_comm]
      rw [hpow]; omega
    exact ((Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hsum).trans (by dsimp only [E]; omega)
  exact ⟨hε'_pos, hε'_half, herr_le, hL'_le, hA'_le, hlog_eps, hcap_clog⟩

/-! ### Corollary 1.1 (`cor:intro`): PRGs for Dedekind `2`-groups and commutative groups -/

/-- **Corollary 1.1 (`cor:intro`, Dedekind `2`-group case, unconditional)**:
For every Dedekind `2`-group `G = ℚ₈ × ℤ₂^t`, there exists a constant `C_t : ℕ` such that for all
`n, ℓ, w : ℕ` and `ε > 0`, letting `L₀ := max 1 (Nat.clog 2 (Nat.ceil (1 / min ε (1 / 2)) + 1) + 1)`
and `A₀ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L₀ + 2)`, there is an explicit PRG
`P : BitString s → BitString n` with seed length
`s ≤ C_t * ((w + Nat.clog 2 (ℓ + 2) + L₀ + 1) * A₀ ^ 2 + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) * A₀)`
that `ε`-fools every `(ℓ, w, 0)`-block product over `G`. -/
theorem cor_intro_dedekind_2group (t : ℕ) :
    let G := QuaternionGroup 2 × (Fin t → Multiplicative (ZMod 2))
    ∃ C_t : ℕ, ∀ (n ℓ w : ℕ) {ε : ℝ}, 0 < ε →
      let L₀ : ℕ := max 1 (Nat.clog 2 (Nat.ceil (1 / min ε (1 / 2)) + 1) + 1)
      let A₀ : ℕ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L₀ + 2)
      ∃ (s : ℕ) (P : BitString s → BitString n),
        s ≤ C_t * ((w + Nat.clog 2 (ℓ + 2) + L₀ + 1) * A₀ ^ 2 +
          Nat.clog 2 (Nat.clog 2 (n + 2) + 2) * A₀) ∧
        FoolsBlockProducts ℓ w 0 G (genDist P) ε := by
  intro G
  have hmix : IsMixing G := isMixing_dedekind_two_group t
  have h2grp : IsPGroup 2 G := isPGroup_dedekind_two_group t
  obtain ⟨c_G, hcG, hred⟩ := thm_reduction_no_spill hmix
  obtain ⟨c₁, hp1⟩ := cor_prg_p_groups h2grp
  let m : ℕ := Fintype.card G
  let logC : ℕ := Nat.clog 2 (c_G + 2)
  let logM : ℕ := Nat.clog 2 (m + 2)
  let K_D : ℕ := 2 * logC + 11
  let K_L : ℕ := 2 * logC + 10
  let K_cap : ℕ := 35 * logM + 40 + 400
  let C_t : ℕ := c_G * ((c₁ + 1) * (K_cap + 10) * K_L + 4) * K_D ^ 2 + c_G * (c₁ + 2) * K_D
  refine ⟨C_t, ?_⟩
  intro n ℓ w ε hε0 L₀ A₀
  have hL₀_pos : 1 ≤ L₀ := le_max_left _ _
  have hA₀_pos : 1 ≤ A₀ := Nat.clog_pos (by norm_num) (by omega)
  have hres := rescale_eps_params (m := m) (ℓ := ℓ) (w := w) hcG hε0
  rcases hres with ⟨hε'_pos, hε'_half, herr_le, hL'_le, hA'_le, hlog_eps, hcap_clog⟩
  set ε' : ℝ := min ε (1 / 2) / ((4 * c_G * (A₀ + 2 * logC + 10) : ℕ) : ℝ)
  set L' : ℕ := max 1 (Nat.clog 2 (Nat.ceil (1 / ε') + 1) + 1)
  set A' : ℕ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L' + 2)
  set ℓ_cap' : ℕ := max ℓ (Fintype.card G ^ 5 *
    2 ^ (30 * max 12 (max (Nat.clog 2 (Fintype.card G + 1)) (Nat.clog 2 (L' + 1) + 12))))
  obtain ⟨s₁, P₁, hs₁_le, hP₁_full⟩ := hp1 n ℓ_cap' (3 * L') hε'_pos
  have hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L') G),
      ℓ' ≤ ℓ_cap' → FoolsFn (genDist P₁) ε' B'.eval := by
    intro ℓ' B' hℓ'
    have hf := hP₁_full (B'.padLen ℓ_cap')
    have heq : (B'.padLen ℓ_cap').eval = B'.eval := funext fun x => B'.eval_padLen hℓ' x
    rwa [heq] at hf
  obtain ⟨s, P, hs_le, hP⟩ := hred n ℓ w s₁ hε'_pos hε'_half P₁ hP₁
  refine ⟨s, P, ?_, fun B => (hP B).trans herr_le⟩
  set S : ℕ := w + Nat.clog 2 (ℓ + 2) + L₀ + 1
  set LLn : ℕ := Nat.clog 2 (Nat.clog 2 (n + 2) + 2)
  have h1_S : 1 ≤ S := by omega
  have hA₀_S : A₀ ≤ S := by
    refine (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr ?_
    have h4 : 2 ≤ S := by
      have : 1 ≤ Nat.clog 2 (ℓ + 2) := Nat.clog_pos (by norm_num) (by omega)
      omega
    have hpow : ∀ k ≥ 2, k + 1 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        rw [pow_succ']; omega
    exact hpow S h4
  have hL'_S : L' ≤ K_L * S := by
    have h1 : L₀ + A₀ + 2 * logC + 8 ≤ (2 * logC + 10) * S := by
      have h2 : 2 * logC + 8 ≤ (2 * logC + 8) * S := Nat.le_mul_of_pos_right _ h1_S
      have h3 : L₀ ≤ S := by omega
      have heq : (2 * logC + 10) * S = S + S + (2 * logC + 8) * S := by ring
      omega
    exact hL'_le.trans h1
  have hA'_A0 : A' ≤ K_D * A₀ := by
    have h1 : A₀ + 2 * logC + 10 ≤ (2 * logC + 11) * A₀ := by
      have h2 : 2 * logC + 10 ≤ (2 * logC + 10) * A₀ := Nat.le_mul_of_pos_right _ hA₀_pos
      have heq : (2 * logC + 11) * A₀ = A₀ + (2 * logC + 10) * A₀ := by ring
      omega
    exact hA'_le.trans h1
  have hs₁_S : s₁ ≤ c₁ * ((K_cap + 10) * K_L * S + LLn) := by
    have h1 : Nat.clog 2 (ℓ_cap' + 3 * L' + 2) + 3 * L' + Nat.ceil (Real.log (1 / min ε' 1)) +
        LLn + 1 ≤ (K_cap + 10) * K_L * S + LLn := by
      have hcap' : Nat.clog 2 (ℓ_cap' + 3 * L' + 2) ≤
          Nat.clog 2 (ℓ + 2) + 35 * logM + 35 * L' + 400 := hcap_clog
      have h1a : Nat.clog 2 (ℓ + 2) + 35 * logM + 35 * L' + 400 + 3 * L' + L' + 1 ≤
          (K_cap + 10) * K_L * S := by
        have hKL1 : 1 ≤ K_L := by dsimp only [K_L]; omega
        have h39L : 39 * L' ≤ 39 * (K_L * S) := Nat.mul_le_mul_left 39 hL'_S
        have hconst : Nat.clog 2 (ℓ + 2) + 35 * logM + 401 ≤ (35 * logM + 402) * S := by
          have h1 : 35 * logM + 401 ≤ (35 * logM + 401) * S := Nat.le_mul_of_pos_right _ h1_S
          have h2 : Nat.clog 2 (ℓ + 2) ≤ S := by omega
          have heq : (35 * logM + 402) * S = S + (35 * logM + 401) * S := by ring
          omega
        have hconst2 : (35 * logM + 402) * S ≤ (35 * logM + 402) * (K_L * S) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left S hKL1)
        have hsum : (35 * logM + 402) * (K_L * S) + 39 * (K_L * S) ≤
            (K_cap + 10) * K_L * S := by
          have h450 : K_cap + 10 = 35 * logM + 450 := rfl
          rw [← Nat.add_mul, Nat.mul_assoc, h450]
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left (by decide) _
        omega
      omega
    exact hs₁_le.trans (Nat.mul_le_mul_left c₁ h1)
  have hA0_le_A02 : A₀ ≤ A₀ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right A₀ hA₀_pos
  have hKL1 : 1 ≤ K_L := by dsimp only [K_L]; omega
  have hKD1 : 1 ≤ K_D := by dsimp only [K_D]; omega
  have hS_term : Nat.clog 2 (ℓ + 2) + L' + w + 1 ≤ (K_L + 1) * S := by
    have h1 : Nat.clog 2 (ℓ + 2) + w + 1 ≤ S := by omega
    have heq : (K_L + 1) * S = K_L * S + S := by ring
    omega
  have hterm1 : (s₁ + LLn) * A' ≤
      (c₁ * (K_cap + 10) * K_L * K_D) * (S * A₀ ^ 2) + ((c₁ + 1) * K_D) * (LLn * A₀) := by
    have h1 : s₁ + LLn ≤ (c₁ * (K_cap + 10) * K_L) * S + (c₁ + 1) * LLn := by
      have heq : c₁ * ((K_cap + 10) * K_L * S + LLn) + LLn =
          (c₁ * (K_cap + 10) * K_L) * S + (c₁ + 1) * LLn := by ring
      omega
    calc (s₁ + LLn) * A'
        ≤ ((c₁ * (K_cap + 10) * K_L) * S + (c₁ + 1) * LLn) * (K_D * A₀) :=
          Nat.mul_le_mul h1 hA'_A0
      _ = (c₁ * (K_cap + 10) * K_L * K_D) * (S * A₀) + ((c₁ + 1) * K_D) * (LLn * A₀) := by ring
      _ ≤ (c₁ * (K_cap + 10) * K_L * K_D) * (S * A₀ ^ 2) + ((c₁ + 1) * K_D) * (LLn * A₀) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left S hA0_le_A02)) _
  have hterm2 : (Nat.clog 2 (ℓ + 2) + L' + w + 1) * A' ^ 2 ≤
      ((K_L + 1) * K_D ^ 2) * (S * A₀ ^ 2) := by
    have hA'2 : A' ^ 2 ≤ K_D ^ 2 * A₀ ^ 2 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hA'_A0 2
    calc (Nat.clog 2 (ℓ + 2) + L' + w + 1) * A' ^ 2
        ≤ ((K_L + 1) * S) * (K_D ^ 2 * A₀ ^ 2) := Nat.mul_le_mul hS_term hA'2
      _ = ((K_L + 1) * K_D ^ 2) * (S * A₀ ^ 2) := by ring
  have hcoeff1 : c_G * (c₁ * (K_cap + 10) * K_L * K_D + (K_L + 1) * K_D ^ 2) ≤ C_t := by
    have hKD_le : K_D ≤ K_D ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right K_D hKD1
    have h1 : c₁ * (K_cap + 10) * K_L * K_D ≤ c₁ * (K_cap + 10) * K_L * K_D ^ 2 :=
      Nat.mul_le_mul_left _ hKD_le
    have h2 : (K_L + 1) * K_D ^ 2 ≤ (K_cap + 10) * K_L * K_D ^ 2 := by
      have hKL2 : K_L + 1 ≤ (K_cap + 10) * K_L := by
        have : 2 ≤ K_cap + 10 := by dsimp only [K_cap]; omega
        have : 2 * K_L ≤ (K_cap + 10) * K_L := Nat.mul_le_mul_right K_L this
        omega
      exact Nat.mul_le_mul_right _ hKL2
    have h3 : c₁ * (K_cap + 10) * K_L * K_D ^ 2 + (K_cap + 10) * K_L * K_D ^ 2 =
        (c₁ + 1) * (K_cap + 10) * K_L * K_D ^ 2 := by ring
    have h4 : (c₁ + 1) * (K_cap + 10) * K_L * K_D ^ 2 ≤
        ((c₁ + 1) * (K_cap + 10) * K_L + 4) * K_D ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : c_G * (c₁ * (K_cap + 10) * K_L * K_D + (K_L + 1) * K_D ^ 2) ≤
        c_G * (((c₁ + 1) * (K_cap + 10) * K_L + 4) * K_D ^ 2) :=
      Nat.mul_le_mul_left c_G (by linarith only [h1, h2, h3, h4])
    dsimp only [C_t]
    have heq : c_G * (((c₁ + 1) * (K_cap + 10) * K_L + 4) * K_D ^ 2) =
        c_G * ((c₁ + 1) * (K_cap + 10) * K_L + 4) * K_D ^ 2 := by ring
    omega
  have hcoeff2 : c_G * ((c₁ + 1) * K_D) ≤ C_t := by
    have h1 : c_G * ((c₁ + 1) * K_D) ≤ c_G * (c₁ + 2) * K_D := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right K_D (Nat.mul_le_mul_left c_G (by omega))
    dsimp only [C_t]; omega
  calc s ≤ c_G * ((s₁ + LLn) * A' + (Nat.clog 2 (ℓ + 2) + L' + w + 1) * A' ^ 2) := hs_le
    _ ≤ c_G * (((c₁ * (K_cap + 10) * K_L * K_D) * (S * A₀ ^ 2) + ((c₁ + 1) * K_D) * (LLn * A₀)) +
          ((K_L + 1) * K_D ^ 2) * (S * A₀ ^ 2)) :=
        Nat.mul_le_mul_left c_G (Nat.add_le_add hterm1 hterm2)
    _ = (c_G * (c₁ * (K_cap + 10) * K_L * K_D + (K_L + 1) * K_D ^ 2)) * (S * A₀ ^ 2) +
          (c_G * ((c₁ + 1) * K_D)) * (LLn * A₀) := by ring
    _ ≤ C_t * (S * A₀ ^ 2) + C_t * (LLn * A₀) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hcoeff1) (Nat.mul_le_mul_right _ hcoeff2)
    _ = C_t * (S * A₀ ^ 2 + LLn * A₀) := by ring

/-- **Corollary 1.1 (`cor:intro`, commutative groups, unconditional)**:
For every finite commutative group `G`, there exists a constant `C_G : ℕ` such that for all
`n, ℓ, w : ℕ` and `ε > 0`, letting `L₀ := max 1 (Nat.clog 2 (Nat.ceil (1 / min ε (1 / 2)) + 1) + 1)`
and `A₀ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L₀ + 2)`, there is an explicit unconditional PRG
`P : BitString s → BitString n` (via `claim_gkm_prg` + `thm_reduction_no_spill`) with seed length
`s ≤ C_G * ((w + Nat.clog 2 (ℓ + 2) + L₀ + 1) ^ 2 * A₀ ^ 2 +`
`  Nat.clog 2 (Nat.clog 2 (n + 2) + 2) * A₀)`
that `ε`-fools every `(ℓ, w, 0)`-block product over `G`. -/
theorem cor_intro_comm_unconditional {G : Type*} [CommGroup G] [Fintype G] :
    ∃ C_G : ℕ, ∀ (n ℓ w : ℕ) {ε : ℝ}, 0 < ε →
      let L₀ : ℕ := max 1 (Nat.clog 2 (Nat.ceil (1 / min ε (1 / 2)) + 1) + 1)
      let A₀ : ℕ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L₀ + 2)
      ∃ (s : ℕ) (P : BitString s → BitString n),
        s ≤ C_G * ((w + Nat.clog 2 (ℓ + 2) + L₀ + 1) ^ 2 * A₀ ^ 2 +
          Nat.clog 2 (Nat.clog 2 (n + 2) + 2) * A₀) ∧
        FoolsBlockProducts ℓ w 0 G (genDist P) ε := by
  have hmix : IsMixing G := isMixing_of_commGroup G
  obtain ⟨c_G, hcG, hred⟩ := thm_reduction_no_spill hmix
  obtain ⟨c₁, hgkm⟩ := claim_gkm_prg (G := G)
  let m : ℕ := Fintype.card G
  let logC : ℕ := Nat.clog 2 (c_G + 2)
  let logM : ℕ := Nat.clog 2 (m + 2)
  let K_D : ℕ := 2 * logC + 11
  let K_L : ℕ := 2 * logC + 10
  let K_cap : ℕ := 35 * logM + 40 + 400
  let C_G : ℕ := c_G * (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 + K_L + 2) * K_D ^ 2 + 5 * c_G * K_D
  refine ⟨C_G, ?_⟩
  intro n ℓ w ε hε0 L₀ A₀
  have hL₀_pos : 1 ≤ L₀ := le_max_left _ _
  have hA₀_pos : 1 ≤ A₀ := Nat.clog_pos (by norm_num) (by omega)
  have hres := rescale_eps_params (m := m) (ℓ := ℓ) (w := w) hcG hε0
  rcases hres with ⟨hε'_pos, hε'_half, herr_le, hL'_le, hA'_le, hlog_eps, hcap_clog⟩
  set ε' : ℝ := min ε (1 / 2) / ((4 * c_G * (A₀ + 2 * logC + 10) : ℕ) : ℝ)
  set L' : ℕ := max 1 (Nat.clog 2 (Nat.ceil (1 / ε') + 1) + 1)
  set A' : ℕ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L' + 2)
  set ℓ_cap' : ℕ := max ℓ (Fintype.card G ^ 5 *
    2 ^ (30 * max 12 (max (Nat.clog 2 (Fintype.card G + 1)) (Nat.clog 2 (L' + 1) + 12))))
  obtain ⟨s₁, P₁, hs₁_le, hP₁_full⟩ := hgkm n ℓ_cap' (3 * L') hε'_pos
  have hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L') G),
      ℓ' ≤ ℓ_cap' → FoolsFn (genDist P₁) ε' B'.eval := by
    intro ℓ' B' hℓ'
    have hf := hP₁_full (B'.padLen ℓ_cap')
    have heq : (B'.padLen ℓ_cap').eval = B'.eval := funext fun x => B'.eval_padLen hℓ' x
    rwa [heq] at hf
  obtain ⟨s, P, hs_le, hP⟩ := hred n ℓ w s₁ hε'_pos hε'_half P₁ hP₁
  refine ⟨s, P, ?_, fun B => (hP B).trans herr_le⟩
  set S : ℕ := w + Nat.clog 2 (ℓ + 2) + L₀ + 1
  set LLn : ℕ := Nat.clog 2 (Nat.clog 2 (n + 2) + 2)
  have h1_S : 1 ≤ S := by omega
  have hA₀_S : A₀ ≤ S := by
    refine (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr ?_
    have h4 : 2 ≤ S := by
      have : 1 ≤ Nat.clog 2 (ℓ + 2) := Nat.clog_pos (by norm_num) (by omega)
      omega
    have hpow : ∀ k ≥ 2, k + 1 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        rw [pow_succ']; omega
    exact hpow S h4
  have hL'_S : L' ≤ K_L * S := by
    have h1 : L₀ + A₀ + 2 * logC + 8 ≤ (2 * logC + 10) * S := by
      have h2 : 2 * logC + 8 ≤ (2 * logC + 8) * S := Nat.le_mul_of_pos_right _ h1_S
      have h3 : L₀ ≤ S := by omega
      have heq : (2 * logC + 10) * S = S + S + (2 * logC + 8) * S := by ring
      omega
    exact hL'_le.trans h1
  have hA'_A0 : A' ≤ K_D * A₀ := by
    have h1 : A₀ + 2 * logC + 10 ≤ (2 * logC + 11) * A₀ := by
      have h2 : 2 * logC + 10 ≤ (2 * logC + 10) * A₀ := Nat.le_mul_of_pos_right _ hA₀_pos
      have heq : (2 * logC + 11) * A₀ = A₀ + (2 * logC + 10) * A₀ := by ring
      omega
    exact hA'_le.trans h1
  have hfac_S : Nat.clog 2 (ℓ_cap' + 3 * L' + 2) + 3 * L' +
      Nat.ceil (Real.log (1 / min ε' 1)) + 1 ≤ (K_cap + 10) * K_L * S := by
    have hKL1 : 1 ≤ K_L := by dsimp only [K_L]; omega
    have hcap' : Nat.clog 2 (ℓ_cap' + 3 * L' + 2) ≤
        Nat.clog 2 (ℓ + 2) + 35 * logM + 35 * L' + 400 := hcap_clog
    have h39L : 39 * L' ≤ 39 * (K_L * S) := Nat.mul_le_mul_left 39 hL'_S
    have hconst : Nat.clog 2 (ℓ + 2) + 35 * logM + 401 ≤ (35 * logM + 402) * S := by
      have h1 : 35 * logM + 401 ≤ (35 * logM + 401) * S := Nat.le_mul_of_pos_right _ h1_S
      have h2 : Nat.clog 2 (ℓ + 2) ≤ S := by omega
      have heq : (35 * logM + 402) * S = S + (35 * logM + 401) * S := by ring
      omega
    have hconst2 : (35 * logM + 402) * S ≤ (35 * logM + 402) * (K_L * S) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left S hKL1)
    have hsum : (35 * logM + 402) * (K_L * S) + 39 * (K_L * S) ≤
        (K_cap + 10) * K_L * S := by
      have h450 : K_cap + 10 = 35 * logM + 450 := rfl
      rw [← Nat.add_mul, Nat.mul_assoc, h450]
      refine Nat.mul_le_mul_right _ ?_
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (by decide) _
    omega
  have hs₁_S2 : s₁ ≤ c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * S ^ 2 + 4 * LLn := by
    have hfac2 : Nat.clog 2 (ℓ_cap' + 3 * L' + 2) + Nat.ceil (Real.log (1 / min ε' 1)) + 1 ≤
        (K_cap + 10) * K_L * S := by omega
    have hprod : c₁ * (Nat.clog 2 (ℓ_cap' + 3 * L' + 2) + 3 * L' +
          Nat.ceil (Real.log (1 / min ε' 1)) + 1) *
        (Nat.clog 2 (ℓ_cap' + 3 * L' + 2) + Nat.ceil (Real.log (1 / min ε' 1)) + 1) ≤
        c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * S ^ 2 := by
      calc c₁ * (Nat.clog 2 (ℓ_cap' + 3 * L' + 2) + 3 * L' +
              Nat.ceil (Real.log (1 / min ε' 1)) + 1) *
            (Nat.clog 2 (ℓ_cap' + 3 * L' + 2) + Nat.ceil (Real.log (1 / min ε' 1)) + 1)
          ≤ c₁ * ((K_cap + 10) * K_L * S) * ((K_cap + 10) * K_L * S) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left c₁ hfac_S) hfac2
        _ = c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * S ^ 2 := by ring
    exact hs₁_le.trans (Nat.add_le_add_right hprod (4 * LLn))
  have hA0_le_A02 : A₀ ≤ A₀ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right A₀ hA₀_pos
  have hS_le_S2 : S ≤ S ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right S h1_S
  have hKD1 : 1 ≤ K_D := by dsimp only [K_D]; omega
  have hKD_le : K_D ≤ K_D ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right K_D hKD1
  have hterm1 : (s₁ + LLn) * A' ≤
      (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * K_D ^ 2) * (S ^ 2 * A₀ ^ 2) + (5 * K_D) * (LLn * A₀) := by
    have h1 : s₁ + LLn ≤ (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2) * S ^ 2 + 5 * LLn := by omega
    calc (s₁ + LLn) * A'
        ≤ ((c₁ * (K_cap + 10) ^ 2 * K_L ^ 2) * S ^ 2 + 5 * LLn) * (K_D * A₀) :=
          Nat.mul_le_mul h1 hA'_A0
      _ = (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * K_D) * (S ^ 2 * A₀) + (5 * K_D) * (LLn * A₀) := by
          ring
      _ ≤ (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * K_D ^ 2) * (S ^ 2 * A₀ ^ 2) +
            (5 * K_D) * (LLn * A₀) :=
          Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hKD_le)
            (Nat.mul_le_mul_left (S ^ 2) hA0_le_A02)) _
  have hterm2 : (Nat.clog 2 (ℓ + 2) + L' + w + 1) * A' ^ 2 ≤
      ((K_L + 1) * K_D ^ 2) * (S ^ 2 * A₀ ^ 2) := by
    have hS_term : Nat.clog 2 (ℓ + 2) + L' + w + 1 ≤ (K_L + 1) * S ^ 2 := by
      have h1 : Nat.clog 2 (ℓ + 2) + L' + w + 1 ≤ (K_L + 1) * S := by
        have : Nat.clog 2 (ℓ + 2) + w + 1 ≤ S := by omega
        have heq : (K_L + 1) * S = K_L * S + S := by ring
        omega
      exact h1.trans (Nat.mul_le_mul_left (K_L + 1) hS_le_S2)
    have hA'2 : A' ^ 2 ≤ K_D ^ 2 * A₀ ^ 2 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hA'_A0 2
    calc (Nat.clog 2 (ℓ + 2) + L' + w + 1) * A' ^ 2
        ≤ ((K_L + 1) * S ^ 2) * (K_D ^ 2 * A₀ ^ 2) := Nat.mul_le_mul hS_term hA'2
      _ = ((K_L + 1) * K_D ^ 2) * (S ^ 2 * A₀ ^ 2) := by ring
  have hcoeff1 : c_G * (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * K_D ^ 2 + (K_L + 1) * K_D ^ 2) ≤ C_G := by
    have heq : c_G * (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * K_D ^ 2 + (K_L + 1) * K_D ^ 2) =
        c_G * (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 + K_L + 1) * K_D ^ 2 := by ring
    rw [heq]
    have h1 : c_G * (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 + K_L + 1) * K_D ^ 2 ≤
        c_G * (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 + K_L + 2) * K_D ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c_G (by omega))
    dsimp only [C_G]; omega
  have hcoeff2 : c_G * (5 * K_D) ≤ C_G := by
    have heq : c_G * (5 * K_D) = 5 * c_G * K_D := by ring
    dsimp only [C_G]; omega
  calc s ≤ c_G * ((s₁ + LLn) * A' + (Nat.clog 2 (ℓ + 2) + L' + w + 1) * A' ^ 2) := hs_le
    _ ≤ c_G * (((c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * K_D ^ 2) * (S ^ 2 * A₀ ^ 2) +
            (5 * K_D) * (LLn * A₀)) + ((K_L + 1) * K_D ^ 2) * (S ^ 2 * A₀ ^ 2)) :=
        Nat.mul_le_mul_left c_G (Nat.add_le_add hterm1 hterm2)
    _ = (c_G * (c₁ * (K_cap + 10) ^ 2 * K_L ^ 2 * K_D ^ 2 + (K_L + 1) * K_D ^ 2)) *
          (S ^ 2 * A₀ ^ 2) + (c_G * (5 * K_D)) * (LLn * A₀) := by ring
    _ ≤ C_G * (S ^ 2 * A₀ ^ 2) + C_G * (LLn * A₀) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hcoeff1) (Nat.mul_le_mul_right _ hcoeff2)
    _ = C_G * (S ^ 2 * A₀ ^ 2 + LLn * A₀) := by ring

/-- **Corollary 1.1 (`cor:intro`, commutative groups, conditional on a linear-form PRG)**:
For every finite commutative group `G`, there exists `c_G ≥ 1` such that any PRG
`P₁ : BitString s₁ → BitString n` that `(ε / (2 * √|G|))`-fools integer linear forms of `L1`
weight up to `|G| * ℓ_cap + 2 ^ (Nat.clog 2 (|G| * ℓ_cap + 1)) * 2 ^ (3 * L)` lifts via
`gkm_prg_of_linear_form_prg` + `thm_reduction_no_spill` to a PRG of seed length
`s ≤ c_G * ((s₁ + Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) * A +`
`  (Nat.clog 2 (ℓ + 2) + L + w + 1) * A ^ 2)`
that `(c_G * A * ε)`-fools every `(ℓ, w, 0)`-block product over `G`. -/
theorem cor_intro_comm_of_gkm {G : Type*} [CommGroup G] [Fintype G] :
    ∃ c_G : ℕ, 1 ≤ c_G ∧ ∀ (n ℓ w s₁ : ℕ) {ε : ℝ}
      (_hε0 : 0 < ε) (_hεhalf : ε ≤ 1 / 2),
      let L : ℕ := max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1)
      let ℓ_cap : ℕ := max ℓ (Fintype.card G ^ 5 *
        2 ^ (30 * max 12 (max (Nat.clog 2 (Fintype.card G + 1)) (Nat.clog 2 (L + 1) + 12))))
      let A : ℕ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L + 2)
      ∀ (P₁ : BitString s₁ → BitString n),
        (∀ wt : Fin n → ℤ,
          (∑ j : Fin n, |(wt j : ℝ)|) ≤
            (Fintype.card G : ℝ) * (ℓ_cap : ℝ) +
              (2 : ℝ) ^ (Nat.clog 2 (Fintype.card G * ℓ_cap + 1)) * (2 : ℝ) ^ (3 * L) →
          let lf : BitString n → ℤ := fun x => ∑ j : Fin n, wt j * (if x j then 1 else 0)
          (∑ z ∈ Finset.univ.image lf,
            |(((genDist P₁).map lf) z).toReal - (((uniformBits n).map lf) z).toReal|) / 2 ≤
            ε / (2 * Real.sqrt (Fintype.card G : ℝ))) →
        ∃ (s : ℕ) (P : BitString s → BitString n),
          s ≤ c_G * ((s₁ + Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) * A +
            (Nat.clog 2 (ℓ + 2) + L + w + 1) * A ^ 2) ∧
          FoolsBlockProducts ℓ w 0 G (genDist P) ((c_G : ℝ) * (A : ℝ) * ε) := by
  obtain ⟨c_G, hcG, hred⟩ := thm_reduction_no_spill (isMixing_of_commGroup G)
  refine ⟨c_G, hcG, ?_⟩
  intro n ℓ w s₁ ε hε0 hεhalf L ℓ_cap A P₁ hP₁_lin
  have hsq_pos : (0 : ℝ) < Real.sqrt (Fintype.card G : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := G))
  have hδ0 : 0 ≤ ε / (2 * Real.sqrt (Fintype.card G : ℝ)) := by positivity
  have hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
      ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval := by
    intro ℓ' B' hℓ'
    have hf := gkm_prg_of_linear_form_prg (G := G) (ℓ := ℓ_cap) (q := 3 * L) hδ0 P₁ hP₁_lin
      (B'.padLen ℓ_cap)
    have heq_eval : (B'.padLen ℓ_cap).eval = B'.eval := funext fun x => B'.eval_padLen hℓ' x
    have heq_err : 2 * Real.sqrt (Fintype.card G : ℝ) *
        (ε / (2 * Real.sqrt (Fintype.card G : ℝ))) = ε := by
      have hne : Real.sqrt (Fintype.card G : ℝ) ≠ 0 := hsq_pos.ne'
      field_simp
    rw [heq_eval, heq_err] at hf
    exact hf
  exact hred n ℓ w s₁ hε0 hεhalf P₁ hP₁

/-! ### Intended-domain non-vacuity witnesses -/

/-- Joint non-vacuity witness for `cor_intro_dedekind_2group` on the non-commutative Hamiltonian
group `ℚ₈ × ℤ₂^0 ≅ ℚ₈`: instantiates the theorem on a genuine non-commutative mixing `2`-group. -/
theorem witness_cor_intro_dedekind_Q8 :
    let G := QuaternionGroup 2 × (Fin 0 → Multiplicative (ZMod 2))
    (∃ g h : G, g * h ≠ h * g) ∧
    ∃ (s : ℕ) (P : BitString s → BitString 16),
      FoolsBlockProducts 4 2 0 G (genDist P) (1 / 4) := by
  refine ⟨⟨(QuaternionGroup.a 1, fun i => i.elim0), (QuaternionGroup.xa 0, fun i => i.elim0), ?_⟩,
    ?_⟩
  · intro heq
    have h1 := congrArg Prod.fst heq
    simp only [Prod.fst_mul] at h1
    exact absurd h1 (by decide)
  · obtain ⟨_, hcor⟩ := cor_intro_dedekind_2group 0
    obtain ⟨s, P, _, hf⟩ := hcor 16 4 2 (ε := 1 / 4) (by norm_num)
    exact ⟨s, P, hf⟩

/-- Joint non-vacuity witness for `cor_intro_comm_unconditional` on the non-prime-power finite
commutative group `Multiplicative (ZMod 6)`: instantiates the theorem outside prime-power order. -/
theorem witness_cor_intro_comm_Z6 :
    Fintype.card (Multiplicative (ZMod 6)) = 6 ∧
    ∃ (s : ℕ) (P : BitString s → BitString 16),
      FoolsBlockProducts 4 2 0 (Multiplicative (ZMod 6)) (genDist P) (1 / 4) := by
  refine ⟨by simp, ?_⟩
  obtain ⟨_, hcor⟩ := cor_intro_comm_unconditional (G := Multiplicative (ZMod 6))
  obtain ⟨s, P, _, hf⟩ := hcor 16 4 2 (ε := 1 / 4) (by norm_num)
  exact ⟨s, P, hf⟩

end Papers.arxiv_2506_01832
