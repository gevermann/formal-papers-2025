module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
   and Liyang Zhou, "Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
   Sub-packetization", arXiv:2511.09251 (v1, 2025), https://arxiv.org/abs/2511.09251.
   Original paper copyright (c) 2025 Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries for Binary MDS Array Codes with Optimal Access or Repair

This module develops the foundational infrastructure for Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
and Liyang Zhou, *"Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
Sub-packetization"* (`arXiv:2511.09251v1`), built directly on `TauCeti.LinearArrayCode`,
`TauCeti.arrayCheckedBy`, `TauCeti.IsMDSArrayCode`, `TauCeti.HasLinearRepair`, and
`TauCeti.IsMSRCode`:

1. **$s$-ary digit expansions and coordinate replacements** (`sDigit`, `replaceDigit`,
   `finReplaceDigit`): arithmetic specification of the $v$-th $s$-ary digit $a_v$ and the
   single-digit replacement $a(v, u)$ for $0 \le a \le s^t - 1$, including commutativity,
   idempotence, injectivity, base-digit reconstruction, filter cardinalities, and the zero-digit
   additive identity $a(v, u) = a + u s^v$ when $a_v = 0$.
2. **Block parity-check matrices and Proposition 1**: block-matrix
   constructors `blockMatrix` and `flattenBlockMatrix`, membership characterization
   `mem_arrayCheckedBy_blockMatrix_iff` matching `\eqref{eqn:def-C}`, the full-rank $r \times r$
   block submatrix criterion `prop_pre_MDS`, and base-code MDS column-sum elimination
   `baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero`.
3. **$2m \times 2m$ block coefficient solvers**: `psiPairMatrix` and kernel-vanishing lemmas
   `eq_zero_of_psiPair_mulVec` and `eq_zero_of_psiPair_mulVec_swap` for the coefficient matrices
   $\mathbf{\Psi}_1, \mathbf{\Psi}_2, \mathbf{\Psi}_3, \mathbf{\Psi}_4$.
4. **Direct-access repair and cut-set optimality**: `HasDirectAccessRepair`,
   `HasLinearDirectAccessRepair`, `IsOptimalAccessNode`, and `HasOptimalAccessBandwidth`,
   bridging raw coordinate access directly to `TauCeti.HasLinearRepair` and
   `TauCeti.IsMDSArrayCode.cutSet_bound`.

## Main declarations

- `sDigit`, `sDigit_def`, `sDigit_lt`, `sDigit_zero`, `replaceDigit`, `replaceDigit_def`,
  `replaceDigit_lt`, `sDigit_replaceDigit_self`, `sDigit_replaceDigit_ne`, `replaceDigit_self`,
  `replaceDigit_idem`, `replaceDigit_comm`, `replaceDigit_injective`,
  `replaceDigit_eq_add_of_sDigit_eq_zero`, `nat_eq_of_forall_sDigit_eq`, `finReplaceDigit`,
  `finReplaceDigit_val`, `sDigit_finReplaceDigit_self`, `sDigit_finReplaceDigit_ne`,
  `finReplaceDigit_self`, `finReplaceDigit_idem`, `finReplaceDigit_comm`,
  `finReplaceDigit_injective`, `sDigit_filter_card`.
- `blockMatrix`, `blockMatrix_def`, `blockMatrix_apply`, `eBlock`, `flattenBlockMatrix`,
  `flattenBlockMatrix_def`, `flattenBlockMatrix_apply`, `chunk`, `chunk_def`, `chunk_apply`,
  `chunk_inj`, `chunkLinearEquiv`, `chunk_flattenBlockMatrix_mulVec`,
  `mem_arrayCheckedBy_blockMatrix_iff`, `mem_arrayCheckedBy_flattenBlockMatrix_iff`,
  `mulVec_eq_zero_of_rank_eq`, `rank_eq_of_mulVec_eq_zero`, `prop_pre_MDS`,
  `prop_pre_MDS_injective`, `isMDSArrayCode_of_blockRow_kernel_trivial`,
  `baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero`.
- `psiPairMatrix`, `psiPairMatrix_def`, `eq_zero_of_psiPair_mulVec`,
  `eq_zero_of_psiPair_mulVec_swap`, `psiPairMatrix_rank_of_unit_add`,
  `psiPairMatrix_rank_of_add_rank`.
- `HasDirectAccessRepair`, `hasDirectAccessRepair_def`, `HasLinearDirectAccessRepair`,
  `hasLinearDirectAccessRepair_def`, `HasLinearDirectAccessRepair.hasDirectAccessRepair`,
  `HasLinearDirectAccessRepair.hasLinearRepair`, `exists_linear_recover_of_ker_eq_zero`,
  `hasLinearDirectAccessRepair_of_eq_zero`, `hasLinearRepair_of_eq_zero`, `IsOptimalAccessNode`,
  `isOptimalAccessNode_def`, `HasOptimalAccessBandwidth`, `hasOptimalAccessBandwidth_def`,
  `IsOptimalRepairNode`, `isOptimalRepairNode_def`, `HasOptimalRepairBandwidth`,
  `hasOptimalRepairBandwidth_def`, `IsOptimalAccessNode.isOptimalRepairNode`,
  `HasOptimalAccessBandwidth.hasOptimalRepairBandwidth`,
  `HasOptimalAccessBandwidth.isMSRCode_of_full_helpers`,
  `IsOptimalAccessNode.optimal_of_hasExactRepair`,
  `IsOptimalRepairNode.optimal_of_hasExactRepair`.

## Source correspondence

- `arXiv:2511.09251`
  `Generic_Construction_of_Optimal-Access_Binary_MDS_Array_Codes_with_Smaller_Sub-packetization.tex`
  (compiled main LaTeX source):
  - Notation (lines 162–176): `sDigit`, `replaceDigit`, `finReplaceDigit`, `sDigit_filter_card`.
  - Section II-A (`\eqref{eqn:PC-matrix-H}`, `\eqref{eqn:def-C}`, Proposition 1
    `\label{prop:pre-MDS}`, lines 181–213): `blockMatrix`, `flattenBlockMatrix`,
    `mem_arrayCheckedBy_blockMatrix_iff`, `prop_pre_MDS`.
  - Section II-B (`\label{pre:opt-access}`, `\eqref{eqn:lower-bound}`, lines 215–235):
    `HasDirectAccessRepair`, `HasLinearDirectAccessRepair`, `IsOptimalAccessNode`,
    `HasOptimalAccessBandwidth`, `IsOptimalRepairNode`, `HasOptimalRepairBandwidth`,
    `IsOptimalAccessNode.optimal_of_hasExactRepair`,
    `IsOptimalRepairNode.optimal_of_hasExactRepair`.

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

/-! ### 1. Base-`s` Digit Expansion and Digit Replacement -/

section BaseSDigits

/-- The `v`-th `s`-ary digit `a_v = (a / s ^ v) % s` of `a : ℕ`. -/
@[expose] def sDigit (s a v : ℕ) : ℕ :=
  (a / s ^ v) % s

/-- Defining equation for `sDigit`. -/
theorem sDigit_def (s a v : ℕ) : sDigit s a v = (a / s ^ v) % s := rfl

/-- When `0 < s`, every `s`-ary digit is strictly less than `s`. -/
@[simp]
theorem sDigit_lt {s a v : ℕ} (hs : 0 < s) : sDigit s a v < s :=
  Nat.mod_lt _ hs

/-- Every `s`-ary digit of `0` is `0`. -/
@[simp]
theorem sDigit_zero (s v : ℕ) : sDigit s 0 v = 0 := by
  simp [sDigit]

/-- Two natural numbers strictly below `s ^ t` with identical `s`-ary digits at all positions
`v < t` are equal. -/
theorem nat_eq_of_forall_sDigit_eq {s t a b : ℕ} (hs : 0 < s)
    (ha : a < s ^ t) (hb : b < s ^ t)
    (hd : ∀ v < t, sDigit s a v = sDigit s b v) : a = b := by
  induction t generalizing a b with
  | zero =>
    simp only [pow_zero] at ha hb
    omega
  | succ t ih =>
    have hpow : s ^ (t + 1) = s * s ^ t := pow_succ' s t
    have ha_div : a / s < s ^ t := by
      rw [Nat.div_lt_iff_lt_mul hs]
      exact ha.trans_eq (hpow.trans (mul_comm s (s ^ t)))
    have hb_div : b / s < s ^ t := by
      rw [Nat.div_lt_iff_lt_mul hs]
      exact hb.trans_eq (hpow.trans (mul_comm s (s ^ t)))
    have hdiv_eq : a / s = b / s := by
      refine ih ha_div hb_div fun v hv ↦ ?_
      have hv1 := hd (v + 1) (Nat.succ_lt_succ hv)
      simpa [sDigit_def, pow_succ', Nat.div_div_eq_div_mul] using hv1
    have hmod_eq : a % s = b % s := by
      have h0 := hd 0 (Nat.zero_lt_succ t)
      simpa [sDigit_def] using h0
    calc
      a = s * (a / s) + a % s := (Nat.div_add_mod a s).symm
      _ = s * (b / s) + b % s := by rw [hdiv_eq, hmod_eq]
      _ = b := Nat.div_add_mod b s

/-- Replaces the `v`-th `s`-ary digit of `a` with `u`:
`a(v, u) = (a / s ^ (v + 1)) * s ^ (v + 1) + u * s ^ v + a % s ^ v`. -/
@[expose] def replaceDigit (s a v u : ℕ) : ℕ :=
  (a / s ^ (v + 1)) * s ^ (v + 1) + u * s ^ v + a % s ^ v

/-- Defining equation for `replaceDigit`. -/
theorem replaceDigit_def (s a v u : ℕ) :
    replaceDigit s a v u = (a / s ^ (v + 1)) * s ^ (v + 1) + u * s ^ v + a % s ^ v := rfl

private lemma mul_pow_add_mod_lt {s a v u : ℕ} (hu : u < s) :
    u * s ^ v + a % s ^ v < s ^ (v + 1) := by
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le u) hu
  have hsv : 0 < s ^ v := pow_pos hs v
  have hrem : a % s ^ v < s ^ v := Nat.mod_lt a hsv
  calc
    u * s ^ v + a % s ^ v < u * s ^ v + s ^ v := Nat.add_lt_add_left hrem _
    _ = (u + 1) * s ^ v := by ring
    _ ≤ s * s ^ v := Nat.mul_le_mul_right _ hu
    _ = s ^ (v + 1) := by ring

/-- Replacing a digit by `u < s` at position `v < t` keeps `a < s ^ t` strictly below `s ^ t`. -/
theorem replaceDigit_lt {s t a v u : ℕ} (ha : a < s ^ t) (hv : v < t) (hu : u < s) :
    replaceDigit s a v u < s ^ t := by
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le u) hu
  have hsv1 : 0 < s ^ (v + 1) := pow_pos hs (v + 1)
  obtain ⟨d, hd⟩ : ∃ d, t = (v + 1) + d := ⟨t - (v + 1), by omega⟩
  have hpow_split : s ^ t = s ^ d * s ^ (v + 1) := by
    rw [hd, pow_add, mul_comm]
  have hq_lt : a / s ^ (v + 1) < s ^ d := by
    rw [Nat.div_lt_iff_lt_mul hsv1]
    exact ha.trans_eq hpow_split
  have hq_le : (a / s ^ (v + 1)) * s ^ (v + 1) + s ^ (v + 1) ≤ s ^ t := by
    calc
      (a / s ^ (v + 1)) * s ^ (v + 1) + s ^ (v + 1)
          = (a / s ^ (v + 1) + 1) * s ^ (v + 1) := by ring
      _ ≤ s ^ d * s ^ (v + 1) := Nat.mul_le_mul_right _ hq_lt
      _ = s ^ t := hpow_split.symm
  rw [replaceDigit_def, add_assoc]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (mul_pow_add_mod_lt hu) _) hq_le

/-- Reading position `v` of `replaceDigit s a v u` returns `u` whenever `u < s`. -/
@[simp]
theorem sDigit_replaceDigit_self {s a v u : ℕ} (hu : u < s) :
    sDigit s (replaceDigit s a v u) v = u := by
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le u) hu
  have hsv : 0 < s ^ v := pow_pos hs v
  rw [sDigit_def, replaceDigit_def]
  have hrew :
      (a / s ^ (v + 1)) * s ^ (v + 1) + u * s ^ v + a % s ^ v =
        a % s ^ v + s ^ v * (s * (a / s ^ (v + 1)) + u) := by
    rw [pow_succ']
    ring
  rw [hrew, Nat.add_mul_div_left _ _ hsv, Nat.div_eq_of_lt (Nat.mod_lt a hsv), zero_add,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

private lemma add_mul_div_mul {x y p q : ℕ} (hp : 0 < p) (hy : y < p) :
    (x * p + y) / (p * q) = x / q := by
  rw [← Nat.div_div_eq_div_mul, add_comm, Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt hy, zero_add]

/-- Reading position `v' ≠ v` of `replaceDigit s a v u` returns the original digit `sDigit s a v'`
whenever `u < s`. -/
theorem sDigit_replaceDigit_ne {s a v v' u : ℕ} (hne : v' ≠ v) (hu : u < s) :
    sDigit s (replaceDigit s a v u) v' = sDigit s a v' := by
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le u) hu
  rw [sDigit_def, sDigit_def, replaceDigit_def]
  rcases lt_trichotomy v' v with hlt | rfl | hgt
  · obtain ⟨d, hd⟩ : ∃ d, v = v' + 1 + d := ⟨v - (v' + 1), by omega⟩
    have hsv' : 0 < s ^ v' := pow_pos hs v'
    have hpow_v : s ^ v = s ^ v' * (s * s ^ d) := by
      rw [hd, pow_add, pow_add, pow_one, mul_assoc]
    have hpow_v1 : s ^ (v + 1) = s ^ v' * (s * (s ^ d * s)) := by
      rw [pow_succ, hpow_v]
      ring
    have hrew :
        (a / s ^ (v + 1)) * s ^ (v + 1) + u * s ^ v + a % s ^ v =
          a % s ^ v + s ^ v' * (s * ((a / s ^ (v + 1)) * (s ^ d * s) + u * s ^ d)) := by
      rw [hpow_v, hpow_v1]
      ring
    rw [hrew, Nat.add_mul_div_left _ _ hsv', Nat.add_mul_mod_self_left]
    obtain ⟨k, hk⟩ : ∃ k, s ^ v = s ^ (v' + 1) * k := ⟨s ^ d, by rw [hd, pow_add]⟩
    have hmod_mod : (a % s ^ v) % s ^ (v' + 1) = a % s ^ (v' + 1) :=
      Nat.mod_mod_of_dvd a ⟨k, hk⟩
    have h1 : (a % s ^ v) % s ^ (v' + 1) / s ^ v' = (a % s ^ v) / s ^ v' % s := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    have h2 : a % s ^ (v' + 1) / s ^ v' = (a / s ^ v') % s := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [← h1, hmod_mod, h2]
  · exact absurd rfl hne
  · obtain ⟨d, hd⟩ : ∃ d, v' = (v + 1) + d := ⟨v' - (v + 1), by omega⟩
    have hsv1 : 0 < s ^ (v + 1) := pow_pos hs (v + 1)
    have hpow : s ^ v' = s ^ (v + 1) * s ^ d := by rw [hd, pow_add]
    rw [add_assoc, hpow, add_mul_div_mul hsv1 (mul_pow_add_mod_lt hu), Nat.div_div_eq_div_mul,
      ← hpow]

/-- Replacing position `v` of `a` with its existing digit `sDigit s a v` recovers `a`. -/
@[simp]
theorem replaceDigit_self (s a v : ℕ) :
    replaceDigit s a v (sDigit s a v) = a := by
  rcases Nat.eq_zero_or_pos s with rfl | _
  · rcases v with rfl | v <;> simp [replaceDigit_def, sDigit_def]; omega
  · rw [replaceDigit_def, sDigit_def]
    have hdiv : a / s ^ (v + 1) * s + (a / s ^ v) % s = a / s ^ v := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, mul_comm]
      exact Nat.div_add_mod (a / s ^ v) s
    calc
      (a / s ^ (v + 1)) * s ^ (v + 1) + ((a / s ^ v) % s) * s ^ v + a % s ^ v
          = (a / s ^ (v + 1) * s + (a / s ^ v) % s) * s ^ v + a % s ^ v := by
            rw [pow_succ']
            ring
      _ = (a / s ^ v) * s ^ v + a % s ^ v := by rw [hdiv]
      _ = a := by rw [mul_comm]; exact Nat.div_add_mod a (s ^ v)

/-- Repeated digit replacement at the same position `v` overwrites the earlier value. -/
@[simp]
theorem replaceDigit_idem {s a v u w : ℕ} (hu : u < s) :
    replaceDigit s (replaceDigit s a v u) v w = replaceDigit s a v w := by
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le u) hu
  have hsv : 0 < s ^ v := pow_pos hs v
  have hsv1 : 0 < s ^ (v + 1) := pow_pos hs (v + 1)
  have hdiv : replaceDigit s a v u / s ^ (v + 1) = a / s ^ (v + 1) := by
    rw [replaceDigit_def, add_assoc, add_comm, Nat.add_mul_div_right _ _ hsv1,
      Nat.div_eq_of_lt (mul_pow_add_mod_lt hu), zero_add]
  have hmod : replaceDigit s a v u % s ^ v = a % s ^ v := by
    rw [replaceDigit_def]
    have hrew :
        (a / s ^ (v + 1)) * s ^ (v + 1) + u * s ^ v + a % s ^ v =
          a % s ^ v + s ^ v * ((a / s ^ (v + 1)) * s + u) := by
      rw [pow_succ']
      ring
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt a hsv)]
  calc
    replaceDigit s (replaceDigit s a v u) v w
        = (replaceDigit s a v u / s ^ (v + 1)) * s ^ (v + 1) + w * s ^ v +
            replaceDigit s a v u % s ^ v := rfl
    _ = (a / s ^ (v + 1)) * s ^ (v + 1) + w * s ^ v + a % s ^ v := by rw [hdiv, hmod]
    _ = replaceDigit s a v w := rfl

/-- Digit replacements at distinct positions `v₁ ≠ v₂` commute. -/
theorem replaceDigit_comm {s a v₁ v₂ u₁ u₂ : ℕ}
    (hne : v₁ ≠ v₂) (hu₁ : u₁ < s) (hu₂ : u₂ < s) :
    replaceDigit s (replaceDigit s a v₁ u₁) v₂ u₂ =
      replaceDigit s (replaceDigit s a v₂ u₂) v₁ u₁ := by
  rcases eq_or_ne s 1 with rfl | hs1
  · obtain rfl : u₁ = 0 := by omega
    obtain rfl : u₂ = 0 := by omega
    simp [replaceDigit_def]
  · have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le u₁) hu₁
    have hs_gt : 1 < s := by omega
    let T : ℕ := max (a + 1) (max v₁ v₂ + 1)
    have ha_lt : a < s ^ T := by
      calc
        a < s ^ a := Nat.lt_pow_self hs_gt
        _ ≤ s ^ T := Nat.pow_le_pow_right hs (by omega)
    have hv₁ : v₁ < T := by omega
    have hv₂ : v₂ < T := by omega
    refine nat_eq_of_forall_sDigit_eq hs
      (replaceDigit_lt (replaceDigit_lt ha_lt hv₁ hu₁) hv₂ hu₂)
      (replaceDigit_lt (replaceDigit_lt ha_lt hv₂ hu₂) hv₁ hu₁)
      fun v _ ↦ ?_
    by_cases h1 : v = v₁
    · subst h1
      rw [sDigit_replaceDigit_ne hne hu₂, sDigit_replaceDigit_self hu₁,
        sDigit_replaceDigit_self hu₁]
    · by_cases h2 : v = v₂
      · subst h2
        rw [sDigit_replaceDigit_self hu₂, sDigit_replaceDigit_ne (Ne.symm hne) hu₁,
          sDigit_replaceDigit_self hu₂]
      · rw [sDigit_replaceDigit_ne h2 hu₂, sDigit_replaceDigit_ne h1 hu₁,
          sDigit_replaceDigit_ne h1 hu₁, sDigit_replaceDigit_ne h2 hu₂]

/-- Digit replacement at position `v` is injective in the new digit `u < s`. -/
theorem replaceDigit_injective {s a v u₁ u₂ : ℕ} (hu₁ : u₁ < s) (hu₂ : u₂ < s)
    (heq : replaceDigit s a v u₁ = replaceDigit s a v u₂) : u₁ = u₂ := by
  have h := congrArg (fun x ↦ sDigit s x v) heq
  simpa [sDigit_replaceDigit_self hu₁, sDigit_replaceDigit_self hu₂] using h

/-- When `sDigit s a v = 0`, replacing digit `v` with `u` equals `a + u * s ^ v`. -/
theorem replaceDigit_eq_add_of_sDigit_eq_zero {s a v u : ℕ}
    (ha : sDigit s a v = 0) :
    replaceDigit s a v u = a + u * s ^ v := by
  have hself : replaceDigit s a v 0 = a := ha ▸ replaceDigit_self s a v
  rw [replaceDigit_def] at hself ⊢
  omega

/-- Bundled `Fin (s ^ t)` digit replacement `a(v, u)` for `a : Fin (s ^ t)`, `v : Fin t`, and
`u : Fin s`. -/
@[expose] def finReplaceDigit {s t : ℕ} (a : Fin (s ^ t)) (v : Fin t) (u : Fin s) : Fin (s ^ t) :=
  ⟨replaceDigit s a.1 v.1 u.1, replaceDigit_lt a.2 v.2 u.2⟩

/-- Underlying natural number of `finReplaceDigit`. -/
@[simp, grind =]
theorem finReplaceDigit_val {s t : ℕ} (a : Fin (s ^ t)) (v : Fin t) (u : Fin s) :
    (finReplaceDigit a v u).1 = replaceDigit s a.1 v.1 u.1 := rfl

/-- Reading digit `v` of `finReplaceDigit a v u` yields `u.1`. -/
theorem sDigit_finReplaceDigit_self {s t : ℕ} (a : Fin (s ^ t)) (v : Fin t) (u : Fin s) :
    sDigit s (finReplaceDigit a v u).1 v.1 = u.1 :=
  sDigit_replaceDigit_self u.2

/-- Reading digit `v' ≠ v.1` of `finReplaceDigit a v u` yields `sDigit s a.1 v'`. -/
theorem sDigit_finReplaceDigit_ne {s t : ℕ} (a : Fin (s ^ t)) (v : Fin t) {v' : ℕ}
    (hne : v' ≠ v.1) (u : Fin s) :
    sDigit s (finReplaceDigit a v u).1 v' = sDigit s a.1 v' :=
  sDigit_replaceDigit_ne hne u.2

/-- Replacing digit `v` of `a : Fin (s ^ t)` with its own `s`-ary digit returns `a`. -/
@[simp]
theorem finReplaceDigit_self {s t : ℕ} (a : Fin (s ^ t)) (v : Fin t) :
    finReplaceDigit a v ⟨sDigit s a.1 v.1, sDigit_lt (by
      by_contra hs0
      obtain rfl : s = 0 := by omega
      have ht0 : t ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le v.1) v.2)
      exact absurd (lt_of_lt_of_eq a.2 (zero_pow ht0)) (Nat.not_lt_zero a.1))⟩ = a := by
  ext
  exact replaceDigit_self s a.1 v.1

/-- Repeated `finReplaceDigit` at the same coordinate `v` overwrites the earlier digit. -/
@[simp]
theorem finReplaceDigit_idem {s t : ℕ} (a : Fin (s ^ t)) (v : Fin t) (u w : Fin s) :
    finReplaceDigit (finReplaceDigit a v u) v w = finReplaceDigit a v w := by
  ext
  exact replaceDigit_idem u.2

/-- `finReplaceDigit` at distinct coordinates `v₁ ≠ v₂` commutes. -/
theorem finReplaceDigit_comm {s t : ℕ} (a : Fin (s ^ t)) {v₁ v₂ : Fin t}
    (hne : v₁ ≠ v₂) (u₁ u₂ : Fin s) :
    finReplaceDigit (finReplaceDigit a v₁ u₁) v₂ u₂ =
      finReplaceDigit (finReplaceDigit a v₂ u₂) v₁ u₁ := by
  ext
  exact replaceDigit_comm (Fin.val_ne_of_ne hne) u₁.2 u₂.2

/-- `finReplaceDigit a v` is injective in `u : Fin s`. -/
theorem finReplaceDigit_injective {s t : ℕ} (a : Fin (s ^ t)) (v : Fin t) :
    Function.Injective (finReplaceDigit a v) := by
  intro u₁ u₂ heq
  ext
  exact replaceDigit_injective u₁.2 u₂.2 (congrArg Fin.val heq)

/-- Fixing the `v`-th `s`-ary digit of `a : Fin (s ^ t)` to `u : Fin s` leaves `s ^ (t - 1)`
indices. -/
theorem sDigit_filter_card {s t : ℕ} (hs : 0 < s) (v : Fin t) (u : Fin s) :
    (Finset.univ.filter fun a : Fin (s ^ t) ↦ sDigit s a.1 v.1 = u.1).card = s ^ (t - 1) := by
  have hv_pos : 0 < t := lt_of_le_of_lt (Nat.zero_le v.1) v.2
  have hsv : 0 < s ^ v.1 := pow_pos hs v.1
  have hsv1 : 0 < s ^ (v.1 + 1) := pow_pos hs (v.1 + 1)
  have ht_split : s ^ t = s ^ (t - (v.1 + 1)) * s ^ (v.1 + 1) := by
    rw [← pow_add]
    congr 1
    omega
  let S : Finset (Fin (s ^ t)) :=
    Finset.univ.filter fun a : Fin (s ^ t) ↦ sDigit s a.1 v.1 = u.1
  have hbij : S.card = (Finset.univ : Finset (Fin (s ^ (t - (v.1 + 1))) × Fin (s ^ v.1))).card := by
    refine Finset.card_bij
      (fun a _ ↦
        (⟨a.1 / s ^ (v.1 + 1), by
            rw [Nat.div_lt_iff_lt_mul hsv1]
            exact a.2.trans_eq ht_split⟩,
         ⟨a.1 % s ^ v.1, Nat.mod_lt a.1 hsv⟩))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      have ha₁_dig : sDigit s a₁.1 v.1 = u.1 := (Finset.mem_filter.mp ha₁).2
      have ha₂_dig : sDigit s a₂.1 v.1 = u.1 := (Finset.mem_filter.mp ha₂).2
      have hdiv : a₁.1 / s ^ (v.1 + 1) = a₂.1 / s ^ (v.1 + 1) :=
        congrArg (fun p ↦ p.1.1) heq
      have hmod : a₁.1 % s ^ v.1 = a₂.1 % s ^ v.1 :=
        congrArg (fun p ↦ p.2.1) heq
      ext
      calc
        a₁.1 = replaceDigit s a₁.1 v.1 (sDigit s a₁.1 v.1) := (replaceDigit_self s a₁.1 v.1).symm
        _ = (a₁.1 / s ^ (v.1 + 1)) * s ^ (v.1 + 1) + u.1 * s ^ v.1 + a₁.1 % s ^ v.1 := by
              rw [replaceDigit_def, ha₁_dig]
        _ = (a₂.1 / s ^ (v.1 + 1)) * s ^ (v.1 + 1) + u.1 * s ^ v.1 + a₂.1 % s ^ v.1 := by
              rw [hdiv, hmod]
        _ = replaceDigit s a₂.1 v.1 (sDigit s a₂.1 v.1) := by
              rw [replaceDigit_def, ha₂_dig]
        _ = a₂.1 := replaceDigit_self s a₂.1 v.1
    · rintro ⟨q, r⟩ _
      let val : ℕ := q.1 * s ^ (v.1 + 1) + u.1 * s ^ v.1 + r.1
      have hlow : u.1 * s ^ v.1 + r.1 < s ^ (v.1 + 1) := by
        calc
          u.1 * s ^ v.1 + r.1 < u.1 * s ^ v.1 + s ^ v.1 := Nat.add_lt_add_left r.2 _
          _ = (u.1 + 1) * s ^ v.1 := by ring
          _ ≤ s * s ^ v.1 := Nat.mul_le_mul_right _ u.2
          _ = s ^ (v.1 + 1) := by ring
      have hval_lt : val < s ^ t := by
        have h1 : q.1 * s ^ (v.1 + 1) + s ^ (v.1 + 1) ≤ s ^ t := by
          calc
            q.1 * s ^ (v.1 + 1) + s ^ (v.1 + 1) = (q.1 + 1) * s ^ (v.1 + 1) := by ring
            _ ≤ s ^ (t - (v.1 + 1)) * s ^ (v.1 + 1) := Nat.mul_le_mul_right _ q.2
            _ = s ^ t := ht_split.symm
        dsimp [val]
        omega
      let a : Fin (s ^ t) := ⟨val, hval_lt⟩
      have hrew1 : val = r.1 + s ^ v.1 * (s * q.1 + u.1) := by
        dsimp [val]
        rw [pow_succ']
        ring
      have hadig : sDigit s a.1 v.1 = u.1 := by
        dsimp [a, sDigit]
        rw [hrew1, Nat.add_mul_div_left _ _ hsv, Nat.div_eq_of_lt r.2, zero_add,
          Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hadig⟩, ?_⟩
      ext
      · dsimp [a, val]
        rw [add_assoc, add_comm, Nat.add_mul_div_right _ _ hsv1, Nat.div_eq_of_lt hlow, zero_add]
      · dsimp [a]
        rw [hrew1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  congr 1
  omega

/-- Rewriting a sum over all `b : Fin (s ^ t)` by splitting `b = a(v, i)` with `a_v = 0` and
`i : Fin s`. -/
theorem sum_fin_pow_eq_sum_zeroDigit_replace {M : Type*} [AddCommMonoid M] {s t : ℕ}
    (hs : 0 < s) (v : Fin t) (f : Fin (s ^ t) → M) :
    (∑ a ∈ Finset.univ.filter fun a : Fin (s ^ t) ↦ sDigit s a.1 v.1 = 0,
      ∑ i : Fin s, f (finReplaceDigit a v i)) = ∑ b : Fin (s ^ t), f b := by
  let S0 : Finset (Fin (s ^ t)) :=
    Finset.univ.filter fun a : Fin (s ^ t) ↦ sDigit s a.1 v.1 = 0
  rw [← Finset.sum_coe_sort S0, ← Finset.sum_product']
  let z : Fin s := ⟨0, hs⟩
  let φ : S0 × Fin s ≃ Fin (s ^ t) :=
    { toFun := fun p ↦ finReplaceDigit p.1.1 v p.2
      invFun := fun b ↦
        (⟨finReplaceDigit b v z, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, sDigit_finReplaceDigit_self b v z⟩⟩,
         ⟨sDigit s b.1 v.1, sDigit_lt hs⟩)
      left_inv := fun ⟨⟨a, ha⟩, i⟩ ↦ by
        have ha0 : sDigit s a.1 v.1 = 0 := (Finset.mem_filter.mp ha).2
        refine Prod.ext (Subtype.ext ?_) ?_
        · dsimp only
          rw [finReplaceDigit_idem]
          ext
          rw [finReplaceDigit_val, replaceDigit_eq_add_of_sDigit_eq_zero ha0]
          simp [z]
        · simp
      right_inv := fun b ↦ by
        simp [z] }
  exact Fintype.sum_equiv φ (fun p ↦ f (finReplaceDigit p.1.1 v p.2)) f fun _ ↦ rfl

/-- Base-`s` expansion identity `∑ i : Fin t, sDigit s a i * s ^ i = a` for `a < s ^ t` and
`0 < s`. -/
theorem sum_sDigit_mul_pow {s t a : ℕ} (hs : 0 < s) (ha : a < s ^ t) :
    (∑ i : Fin t, sDigit s a i.1 * s ^ i.1) = a := by
  induction t generalizing a with
  | zero =>
    simp only [pow_zero] at ha
    simp [Nat.lt_one_iff.mp ha]
  | succ t ih =>
    have ha_div : a / s < s ^ t := by
      rw [Nat.div_lt_iff_lt_mul hs, mul_comm, ← pow_succ']
      exact ha
    rw [Fin.sum_univ_succ, Fin.val_zero]
    have h0 : sDigit s a 0 * s ^ 0 = a % s := by simp [sDigit_def]
    have htail : (∑ j : Fin t, sDigit s a j.succ.1 * s ^ j.succ.1) = s * (a / s) := by
      calc
        (∑ j : Fin t, sDigit s a j.succ.1 * s ^ j.succ.1)
            = ∑ j : Fin t, s * (sDigit s (a / s) j.1 * s ^ j.1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Fin.val_succ, sDigit_def, pow_succ', Nat.div_div_eq_div_mul]
              ring
        _ = s * ∑ j : Fin t, sDigit s (a / s) j.1 * s ^ j.1 := (Finset.mul_sum _ _ _).symm
        _ = s * (a / s) := by rw [ih ha_div]
    rw [h0, htail, add_comm]
    exact Nat.div_add_mod a s

end BaseSDigits

/-! ### 2. Block Parity-Check Matrices and Proposition 1 -/

section BlockMatrices

/-- Assembles an `I × J` family of `M × N` matrices into a single block matrix over
`(I × M) × (J × N)`. -/
def blockMatrix {R I J M N : Type*} (B : I → J → Matrix M N R) :
    Matrix (I × M) (J × N) R :=
  Matrix.of fun (i, m) (j, n) ↦ B i j m n

/-- Defining equation for `blockMatrix`. -/
theorem blockMatrix_def {R I J M N : Type*} (B : I → J → Matrix M N R) :
    blockMatrix B = Matrix.of fun (i, m) (j, n) ↦ B i j m n := by rfl

/-- Entrywise evaluation of `blockMatrix`. -/
@[simp, grind =]
theorem blockMatrix_apply {R I J M N : Type*} (B : I → J → Matrix M N R)
    (i : I) (m : M) (j : J) (n : N) :
    blockMatrix B (i, m) (j, n) = B i j m n := by rfl

/-- Entrywise evaluation of `blockMatrix B *ᵥ x` at `(i, m)`. -/
@[simp]
theorem blockMatrix_mulVec_apply {F I J M N : Type*} [CommSemiring F] [Fintype J] [Fintype N]
    (B : I → J → Matrix M N F) (x : J × N → F) (i : I) (m : M) :
    (blockMatrix B *ᵥ x) (i, m) = ∑ j : J, ∑ n : N, B i j m n * x (j, n) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Canonical index equivalence identifying `(a, p) : Fin L' × Fin m` with `Fin (m * L')`. -/
def eBlock (m L' : ℕ) : Fin L' × Fin m ≃ Fin (m * L') :=
  finProdFinEquiv.trans (finCongr (mul_comm L' m))

/-- Defining formula for `eBlock`. -/
theorem eBlock_def (m L' : ℕ) :
    eBlock m L' = finProdFinEquiv.trans (finCongr (mul_comm L' m)) := by rfl

/-- Flattens an `L' × L'` block matrix of `m × m` matrices into a single
`Matrix (Fin (m * L')) (Fin (m * L')) F`. -/
def flattenBlockMatrix {F : Type*} {L' m : ℕ}
    (B : Fin L' → Fin L' → Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m * L')) (Fin (m * L')) F :=
  (blockMatrix B).reindex (eBlock m L') (eBlock m L')

/-- Defining formula for `flattenBlockMatrix`. -/
theorem flattenBlockMatrix_def {F : Type*} {L' m : ℕ}
    (B : Fin L' → Fin L' → Matrix (Fin m) (Fin m) F) :
    flattenBlockMatrix B = (blockMatrix B).reindex (eBlock m L') (eBlock m L') := by rfl

/-- Entrywise evaluation of `flattenBlockMatrix B` at flattened indices `eBlock m L' (a, p)` and
`eBlock m L' (b, q)`. -/
@[simp, grind =]
theorem flattenBlockMatrix_apply {F : Type*} {L' m : ℕ}
    (B : Fin L' → Fin L' → Matrix (Fin m) (Fin m) F)
    (a b : Fin L') (p q : Fin m) :
    flattenBlockMatrix B (eBlock m L' (a, p)) (eBlock m L' (b, q)) = B a b p q := by
  rw [flattenBlockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    (eBlock m L').symm_apply_apply, (eBlock m L').symm_apply_apply, blockMatrix_apply]

/-- Extracts the `a`-th `m`-symbol data chunk from `v : Fin (m * L') → F`. -/
def chunk {F : Type*} (m L' : ℕ) (v : Fin (m * L') → F) (a : Fin L') : Fin m → F :=
  fun p ↦ v (eBlock m L' (a, p))

/-- Defining formula for `chunk`. -/
theorem chunk_def {F : Type*} (m L' : ℕ) (v : Fin (m * L') → F) (a : Fin L') :
    chunk m L' v a = fun p ↦ v (eBlock m L' (a, p)) := by rfl

/-- Entrywise evaluation of `chunk`. -/
@[simp, grind =]
theorem chunk_apply {F : Type*} (m L' : ℕ) (v : Fin (m * L') → F) (a : Fin L') (p : Fin m) :
    chunk m L' v a p = v (eBlock m L' (a, p)) := by rfl

/-- Chunk decomposition is injective on `Fin (m * L') → F`. -/
theorem chunk_inj {F : Type*} (m L' : ℕ) :
    Function.Injective (chunk (F := F) m L') := by
  intro v₁ v₂ heq
  ext x
  have hx := congrFun (congrFun heq ((eBlock m L').symm x).1) ((eBlock m L').symm x).2
  simpa [chunk] using hx

/-- `F`-linear equivalence decomposing a vector `Fin (m * L') → F` into `L'` chunks of length
`m` via `chunk m L'`. -/
def chunkLinearEquiv (F : Type*) [Semiring F] (m L' : ℕ) :
    (Fin (m * L') → F) ≃ₗ[F] (Fin L' → Fin m → F) where
  toFun := chunk m L'
  invFun f x := f ((eBlock m L').symm x).1 ((eBlock m L').symm x).2
  left_inv v := by ext x; simp [chunk]
  right_inv f := by ext a p; simp [chunk]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `chunkLinearEquiv`. -/
@[simp, grind =]
theorem chunkLinearEquiv_apply (F : Type*) [Semiring F] (m L' : ℕ) (v : Fin (m * L') → F) :
    chunkLinearEquiv F m L' v = chunk m L' v := by rfl

/-- Extracting chunk `a` from `(chunkLinearEquiv F m L').symm f` yields `f a`. -/
@[simp, grind =]
theorem chunk_chunkLinearEquiv_symm (F : Type*) [Semiring F] (m L' : ℕ)
    (f : Fin L' → Fin m → F) (a : Fin L') :
    chunk m L' ((chunkLinearEquiv F m L').symm f) a = f a :=
  congrFun ((chunkLinearEquiv F m L').apply_symm_apply f) a

/-- Block-matrix-vector multiplication decomposes chunkwise via `chunk`. -/
theorem chunk_flattenBlockMatrix_mulVec {F : Type*} [CommSemiring F] {L' m : ℕ}
    (B : Fin L' → Fin L' → Matrix (Fin m) (Fin m) F) (v : Fin (m * L') → F) (a : Fin L') :
    chunk m L' (flattenBlockMatrix B *ᵥ v) a = ∑ b : Fin L', B a b *ᵥ chunk m L' v b := by
  ext p
  simp only [chunk, flattenBlockMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [← (Fintype.sum_equiv (eBlock m L') _ _ fun z ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  change (blockMatrix B) ((eBlock m L').symm (eBlock m L' (a, p)))
    ((eBlock m L').symm (eBlock m L' (b, q))) * v (eBlock m L' (b, q)) =
    B a b p q * v (eBlock m L' (b, q))
  rw [(eBlock m L').symm_apply_apply (a, p), (eBlock m L').symm_apply_apply (b, q),
    blockMatrix_apply]

/-- Membership characterization for the array code checked by a block parity-check matrix:
`c ∈ arrayCheckedBy (blockMatrix H)` iff `∑ j, H i j *ᵥ c j = 0` for all `i`. -/
theorem mem_arrayCheckedBy_blockMatrix_iff {F : Type*} [Field F] {r n l : ℕ}
    (H : Fin r → Fin n → Matrix (Fin l) (Fin l) F) (c : Fin n → Fin l → F) :
    c ∈ TauCeti.arrayCheckedBy (blockMatrix H) ↔
      ∀ i : Fin r, ∑ j : Fin n, H i j *ᵥ c j = 0 := by
  rw [TauCeti.mem_arrayCheckedBy_iff]
  constructor
  · intro h i
    ext m
    have hm := congrFun h (i, m)
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, blockMatrix_apply,
      Fintype.sum_prod_type] using hm
  · intro h
    ext ⟨i, m⟩
    have hm := congrFun (h i) m
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, blockMatrix_apply,
      Fintype.sum_prod_type] using hm

/-- Membership characterization when each `l × l` block `H i j` is flattened from `L' × L'`
blocks of size `m × m` (`l = m * L'`). -/
theorem mem_arrayCheckedBy_flattenBlockMatrix_iff {F : Type*} [Field F] {r n L' m : ℕ}
    (H : Fin r → Fin n → Fin L' → Fin L' → Matrix (Fin m) (Fin m) F)
    (c : Fin n → Fin (m * L') → F) :
    c ∈ TauCeti.arrayCheckedBy (blockMatrix fun i j ↦ flattenBlockMatrix (H i j)) ↔
      ∀ (i : Fin r) (a : Fin L'),
        ∑ j : Fin n, ∑ b : Fin L', H i j a b *ᵥ chunk m L' (c j) b = 0 := by
  rw [mem_arrayCheckedBy_blockMatrix_iff]
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro h a
    have ha := congrArg (fun v ↦ chunk m L' v a) h
    change chunk m L' (∑ j : Fin n, flattenBlockMatrix (H i j) *ᵥ c j) a = 0 at ha
    calc
      ∑ j : Fin n, ∑ b : Fin L', H i j a b *ᵥ chunk m L' (c j) b
          = ∑ j : Fin n, chunk m L' (flattenBlockMatrix (H i j) *ᵥ c j) a := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact (chunk_flattenBlockMatrix_mulVec (H i j) (c j) a).symm
      _ = 0 := by
              ext p
              simpa [chunk, Finset.sum_apply] using congrFun ha p
  · intro h
    refine chunk_inj m L' ?_
    ext a p
    have hap := congrFun (h a) p
    simp only [Finset.sum_apply] at hap
    calc
      chunk m L' (∑ j : Fin n, flattenBlockMatrix (H i j) *ᵥ c j) a p
          = ∑ j : Fin n, chunk m L' (flattenBlockMatrix (H i j) *ᵥ c j) a p := by
              simp [chunk, Finset.sum_apply]
      _ = ∑ j : Fin n, (∑ b : Fin L', H i j a b *ᵥ chunk m L' (c j) b) p := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [chunk_flattenBlockMatrix_mulVec]
      _ = 0 := by simpa [Finset.sum_apply] using hap

/-- A square matrix over a field of full rank `Fintype.card ι` has trivial right kernel. -/
theorem mulVec_eq_zero_of_rank_eq {F ι : Type*} [Field F] [Fintype ι]
    {M : Matrix ι ι F} (hM : M.rank = Fintype.card ι) {x : ι → F} (hx : M *ᵥ x = 0) :
    x = 0 := by
  have hrk := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = Module.finrank F (ι → F) at hrk
  rw [hM, Module.finrank_fintype_fun_eq_card] at hrk
  have hker0 : Module.finrank F (LinearMap.ker M.mulVecLin) = 0 := by omega
  have hinj : Function.Injective M.mulVecLin :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  exact hinj (by simpa [Matrix.mulVecLin_apply] using hx)

/-- Conversely, a square matrix over a field with trivial right kernel has full rank
`Fintype.card ι`. -/
theorem rank_eq_of_mulVec_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    {M : Matrix ι ι F} (hM : ∀ x : ι → F, M *ᵥ x = 0 → x = 0) :
    M.rank = Fintype.card ι := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hM x (by simpa [Matrix.mulVecLin_apply] using hx)
  have hrk := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = Module.finrank F (ι → F) at hrk
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card] at hrk
  exact hrk

/-- The `(k + r, k, l)` array code checked by an `r × (k + r)` block matrix `H` of `l × l`
blocks over a field `F` is MDS if and only if every `r × r` block column submatrix `H'`
(`0 ≤ j₀ < j₁ < ... < j_{r-1} ≤ k + r - 1`) has full rank `r * l`. -/
theorem prop_pre_MDS {F : Type*} [Field F] {k r l : ℕ}
    (H : Fin r → Fin (k + r) → Matrix (Fin l) (Fin l) F) :
    TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix H)) k ↔
      ∀ cols : Fin r → Fin (k + r), StrictMono cols →
        (blockMatrix (fun a b : Fin r ↦ H a (cols b))).rank = r * l := by
  have hk : k ≤ Fintype.card (Fin (k + r)) := by simp
  have hρ : Fintype.card (Fin r × Fin l) =
      (Fintype.card (Fin (k + r)) - k) * Fintype.card (Fin l) := by
    simp
  rw [TauCeti.isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective (blockMatrix H) k hk hρ]
  simp only [Fintype.card_fin, Nat.add_sub_cancel_left]
  constructor
  · intro hinj cols hcols
    let Fset : Finset (Fin (k + r)) := Finset.univ.image cols
    have hFset : Fset.card = r := by
      rw [Finset.card_image_of_injective _ hcols.injective, Finset.card_fin]
    have hsub_inj := hinj Fset hFset
    let eCol : Fin r ≃ Fset :=
      { toFun := fun b ↦ ⟨cols b, Finset.mem_image_of_mem cols (Finset.mem_univ b)⟩
        invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
        left_inv := fun b ↦ hcols.injective (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem cols (Finset.mem_univ b)))).2
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
    have heCol_apply : ∀ b : Fin r, (eCol b).1 = cols b := fun _ ↦ rfl
    have heCol_symm_apply : ∀ b : Fin r, eCol.symm (eCol b) = b := fun b ↦ eCol.symm_apply_apply b
    have hcard_dom : Fintype.card (Fin r × Fin l) = r * l := by simp
    rw [← hcard_dom]
    refine rank_eq_of_mulVec_eq_zero fun x hx ↦ ?_
    let y : Fset × Fin l → F := fun p ↦ x (eCol.symm p.1, p.2)
    have hy0 :
        ((blockMatrix H).submatrix id (fun p : Fset × Fin l ↦ (p.1.1, p.2))).mulVecLin y = 0 := by
      ext ⟨i, m⟩
      have hxm := congrFun hx (i, m)
      rw [blockMatrix_mulVec_apply, Pi.zero_apply] at hxm
      change ∑ p : Fset × Fin l, H i p.1.1 m p.2 * y p = 0
      rw [Fintype.sum_prod_type, ← hxm]
      refine (Fintype.sum_equiv eCol
        (fun b : Fin r ↦ ∑ n : Fin l, H i (cols b) m n * x (b, n))
        (fun p : Fset ↦ ∑ n : Fin l, H i p.1 m n * y (p, n)) fun b ↦ ?_).symm
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [y]
      rw [heCol_apply, heCol_symm_apply]
    have hy_zero : y = 0 := hsub_inj (hy0.trans (LinearMap.map_zero _).symm)
    ext ⟨b, n⟩
    have hyb := congrFun hy_zero (eCol b, n)
    dsimp [y] at hyb
    rwa [heCol_symm_apply] at hyb
  · intro hrk Fset hF
    let oiso : Fin r ≃o Fset := Fset.orderIsoOfFin hF
    let cols : Fin r → Fin (k + r) := fun b ↦ (oiso b).1
    have hcols : StrictMono cols := fun a b hab ↦ oiso.strictMono hab
    have hrk_sub := hrk cols hcols
    have hoiso_symm : ∀ p : Fset, oiso (oiso.symm p) = p := fun p ↦ oiso.apply_symm_apply p
    have hcard_dom : Fintype.card (Fin r × Fin l) = r * l := by simp
    rw [injective_iff_map_eq_zero]
    intro y hy
    let x : Fin r × Fin l → F := fun p ↦ y (oiso p.1, p.2)
    have hx0 : blockMatrix (fun a b : Fin r ↦ H a (cols b)) *ᵥ x = 0 := by
      ext ⟨i, m⟩
      have hym := congrFun hy (i, m)
      change ∑ p : Fset × Fin l, H i p.1.1 m p.2 * y p = 0 at hym
      rw [Fintype.sum_prod_type] at hym
      rw [blockMatrix_mulVec_apply, Pi.zero_apply, ← hym]
      refine Fintype.sum_equiv oiso.toEquiv
        (fun b : Fin r ↦ ∑ n : Fin l, H i (cols b) m n * x (b, n))
        (fun p : Fset ↦ ∑ n : Fin l, H i p.1 m n * y (p, n)) fun b ↦ ?_
      rfl
    have hx_zero : x = 0 := mulVec_eq_zero_of_rank_eq (hrk_sub.trans hcard_dom.symm) hx0
    ext ⟨p, n⟩
    have hxp := congrFun hx_zero (oiso.symm p, n)
    dsimp [x] at hxp
    rwa [hoiso_symm] at hxp

/-- Right-kernel form of the block parity-check MDS criterion: the code checked by
`blockMatrix H` is `(k + r, k)` MDS iff for every `StrictMono cols : Fin r → Fin (k + r)`,
the block system `∑ j, H i (cols j) *ᵥ x j = 0` (`∀ i`) implies `∀ j, x j = 0`. -/
theorem prop_pre_MDS_injective {F : Type*} [Field F] {k r l : ℕ}
    (H : Fin r → Fin (k + r) → Matrix (Fin l) (Fin l) F) :
    TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix H)) k ↔
      ∀ cols : Fin r → Fin (k + r), StrictMono cols →
        ∀ x : Fin r → Fin l → F,
          (∀ i : Fin r, ∑ j : Fin r, H i (cols j) *ᵥ x j = 0) →
          ∀ j : Fin r, x j = 0 := by
  rw [prop_pre_MDS]
  have hcard_dom : Fintype.card (Fin r × Fin l) = r * l := by simp
  refine forall_congr' fun cols ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hrk x hx
    have hx_flat : blockMatrix (fun a b : Fin r ↦ H a (cols b)) *ᵥ (fun p ↦ x p.1 p.2) = 0 := by
      ext ⟨i, m⟩
      have hi := congrFun (hx i) m
      simpa [blockMatrix_mulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Fintype.sum_prod_type] using hi
    have hzero := mulVec_eq_zero_of_rank_eq (hrk.trans hcard_dom.symm) hx_flat
    intro j
    ext n
    exact congrFun hzero (j, n)
  · intro hker
    rw [← hcard_dom]
    refine rank_eq_of_mulVec_eq_zero fun x hx ↦ ?_
    have hx' : ∀ i : Fin r, ∑ j : Fin r, H i (cols j) *ᵥ (fun n ↦ x (j, n)) = 0 := by
      intro i
      ext m
      have hi := congrFun hx (i, m)
      simpa [blockMatrix_mulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Fintype.sum_prod_type] using hi
    have hzero := hker (fun j n ↦ x (j, n)) hx'
    ext ⟨j, n⟩
    exact congrFun (hzero j) n

/-- Sufficiency direction of `prop_pre_MDS_injective` for proving MDS of constructed array
codes. -/
theorem isMDSArrayCode_of_blockRow_kernel_trivial {F : Type*} [Field F] {k r l : ℕ}
    (H : Fin r → Fin (k + r) → Matrix (Fin l) (Fin l) F)
    (hker : ∀ cols : Fin r → Fin (k + r), StrictMono cols →
      ∀ x : Fin r → Fin l → F,
        (∀ i : Fin r, ∑ j : Fin r, H i (cols j) *ᵥ x j = 0) →
        ∀ j : Fin r, x j = 0) :
    TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix H)) k :=
  (prop_pre_MDS_injective H).mpr hker

/-- Base-code MDS column-sum elimination: if `A` is the `r × (K + r)` block parity-check matrix of
a `(K + r, K, m)` MDS array code and `col : Fin r → Fin (K + r)` is injective, then any
`y : Fin r → Fin m → F` satisfying `∑ p, A i (col p) *ᵥ y p = 0` for all `i` vanishes
identically. -/
theorem baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero {F : Type*} [Field F] {K r m : ℕ}
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {col : Fin r → Fin (K + r)} (hcol : Function.Injective col)
    {y : Fin r → Fin m → F}
    (hy : ∀ i : Fin r, ∑ p : Fin r, A i (col p) *ᵥ y p = 0) :
    ∀ p : Fin r, y p = 0 := by
  let Fset : Finset (Fin (K + r)) := Finset.univ.image col
  have hFset : Fset.card = r := by
    rw [Finset.card_image_of_injective _ hcol, Finset.card_fin]
  let oiso : Fin r ≃o Fset := Fset.orderIsoOfFin hFset
  let e : Fin r ≃ Fin r :=
    { toFun := fun p ↦ oiso.symm ⟨col p, Finset.mem_image_of_mem col (Finset.mem_univ p)⟩
      invFun := fun q ↦ Classical.choose (Finset.mem_image.mp (oiso q).2)
      left_inv := fun p ↦ by
        apply hcol
        refine (Classical.choose_spec (Finset.mem_image.mp (oiso (oiso.symm
          ⟨col p, Finset.mem_image_of_mem col (Finset.mem_univ p)⟩)).2)).2.trans ?_
        exact congrArg Subtype.val (oiso.apply_symm_apply
          ⟨col p, Finset.mem_image_of_mem col (Finset.mem_univ p)⟩)
      right_inv := fun q ↦ by
        apply oiso.injective
        rw [oiso.apply_symm_apply]
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp (oiso q).2)).2 }
  have hcol_e : ∀ q : Fin r, col (e.symm q) = (oiso q).1 := fun q ↦
    (Classical.choose_spec (Finset.mem_image.mp (oiso q).2)).2
  have he_symm_apply : ∀ p : Fin r, e.symm (e p) = p := fun p ↦ e.symm_apply_apply p
  have hy' : ∀ i : Fin r, ∑ q : Fin r, A i (oiso q).1 *ᵥ y (e.symm q) = 0 := by
    intro i
    rw [← hy i]
    refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
    have hpe : col (e.symm (e p)) = col p := by rw [he_symm_apply]
    rw [hcol_e (e p)] at hpe
    rw [hpe, he_symm_apply]
  have hzero := (prop_pre_MDS_injective A).mp hA (fun q ↦ (oiso q).1)
    (fun a b hab ↦ oiso.strictMono hab) (fun q ↦ y (e.symm q)) hy'
  intro p
  have hp := hzero (e p)
  rwa [he_symm_apply] at hp

end BlockMatrices

/-! ### 3. `2m × 2m` Block Coefficient Matrix Solvers -/

section PsiPairSolvers

/-- The `2m × 2m` block matrix `[[Ψ₁, Ψ₄], [Ψ₃, Ψ₂]]` used in Generic Constructions 1 and 2. -/
def psiPairMatrix {F : Type*} {m : ℕ}
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F :=
  Matrix.fromBlocks Ψ₁ Ψ₄ Ψ₃ Ψ₂

/-- Defining equation for `psiPairMatrix`. -/
theorem psiPairMatrix_def {F : Type*} {m : ℕ}
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) :
    psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄ = Matrix.fromBlocks Ψ₁ Ψ₄ Ψ₃ Ψ₂ := by rfl

/-- If `[[Ψ₁, Ψ₄], [Ψ₃, Ψ₂]]` has full rank `2 * m` over a field `F`, then
`Ψ₁ *ᵥ x + Ψ₄ *ᵥ y = 0` and `Ψ₃ *ᵥ x + Ψ₂ *ᵥ y = 0` force `x = 0` and `y = 0`. -/
theorem eq_zero_of_psiPair_mulVec {F : Type*} [Field F] {m : ℕ}
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {x y : Fin m → F}
    (h1 : Ψ₁ *ᵥ x + Ψ₄ *ᵥ y = 0)
    (h2 : Ψ₃ *ᵥ x + Ψ₂ *ᵥ y = 0) :
    x = 0 ∧ y = 0 := by
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by
    simp [two_mul]
  have hmul : psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄ *ᵥ Sum.elim x y = 0 := by
    rw [psiPairMatrix_def, Matrix.fromBlocks_mulVec]
    change Sum.elim (Ψ₁ *ᵥ x + Ψ₄ *ᵥ y) (Ψ₃ *ᵥ x + Ψ₂ *ᵥ y) = 0
    rw [h1, h2]
    ext z
    rcases z with i | i <;> rfl
  have hzero := mulVec_eq_zero_of_rank_eq (hΨ.trans hcard.symm) hmul
  exact ⟨funext fun i ↦ congrFun hzero (Sum.inl i),
    funext fun i ↦ congrFun hzero (Sum.inr i)⟩

/-- Swapped variant of `eq_zero_of_psiPair_mulVec`: if `[[Ψ₁, Ψ₄], [Ψ₃, Ψ₂]]` has full rank
`2 * m`, then `Ψ₂ *ᵥ x + Ψ₃ *ᵥ y = 0` and `Ψ₄ *ᵥ x + Ψ₁ *ᵥ y = 0` force `x = 0` and `y = 0`. -/
theorem eq_zero_of_psiPair_mulVec_swap {F : Type*} [Field F] {m : ℕ}
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {x y : Fin m → F}
    (h1 : Ψ₂ *ᵥ x + Ψ₃ *ᵥ y = 0)
    (h2 : Ψ₄ *ᵥ x + Ψ₁ *ᵥ y = 0) :
    x = 0 ∧ y = 0 := by
  have hpair := eq_zero_of_psiPair_mulVec hΨ
    (by simpa [add_comm] using h2) (by simpa [add_comm] using h1)
  exact ⟨hpair.2, hpair.1⟩

private lemma psiPair_one_kernel_eq {F : Type*} [Field F] (hchar : (2 : F) = 0) {m : ℕ}
    (Ψ₄ : Matrix (Fin m) (Fin m) F) (z : Fin m ⊕ Fin m → F)
    (hz : psiPairMatrix (1 : Matrix (Fin m) (Fin m) F) 1 1 Ψ₄ *ᵥ z = 0) :
    (fun i ↦ z (Sum.inl i)) = (fun i ↦ z (Sum.inr i)) ∧
      ((1 : Matrix (Fin m) (Fin m) F) + Ψ₄) *ᵥ (fun i ↦ z (Sum.inr i)) = 0 := by
  let I : Matrix (Fin m) (Fin m) F := 1
  let x : Fin m → F := fun i ↦ z (Sum.inl i)
  let y : Fin m → F := fun i ↦ z (Sum.inr i)
  have hzx : z = Sum.elim x y := by
    ext s
    rcases s with i | i <;> rfl
  rw [hzx, psiPairMatrix_def, Matrix.fromBlocks_mulVec] at hz
  have h1 : x + Ψ₄ *ᵥ y = 0 := by
    ext i
    have hi := congrFun hz (Sum.inl i)
    change (I *ᵥ (Sum.elim x y ∘ Sum.inl) + Ψ₄ *ᵥ (Sum.elim x y ∘ Sum.inr)) i = 0 at hi
    simpa [I] using hi
  have h2 : x + y = 0 := by
    ext i
    have hi := congrFun hz (Sum.inr i)
    change (I *ᵥ (Sum.elim x y ∘ Sum.inl) + I *ᵥ (Sum.elim x y ∘ Sum.inr)) i = 0 at hi
    simpa [I] using hi
  have hxy : x = y := by
    ext i
    have hi : x i + y i = 0 := congrFun h2 i
    have h2y : y i + y i = 0 := by
      calc
        y i + y i = (1 : F) * y i + (1 : F) * y i := by rw [one_mul]
        _ = ((1 : F) + 1) * y i := (add_mul 1 1 (y i)).symm
        _ = (2 : F) * y i := by norm_num
        _ = 0 := by rw [hchar, zero_mul]
    calc
      x i = x i + (y i + y i) := by rw [h2y, add_zero]
      _ = (x i + y i) + y i := (add_assoc (x i) (y i) (y i)).symm
      _ = y i := by rw [hi, zero_add]
  refine ⟨hxy, ?_⟩
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  change y + Ψ₄ *ᵥ y = 0
  rw [hxy] at h1
  exact h1

/-- Standard simplified coefficient choice from the paper (`Ψ₁ = Ψ₂ = Ψ₃ = 1` and `1 + Ψ₄`
invertible): over any field of characteristic `2`, `[[1, Ψ₄], [1, 1]]` has full rank `2 * m`. -/
theorem psiPairMatrix_rank_of_unit_add {F : Type*} [Field F] (hchar : (2 : F) = 0) {m : ℕ}
    (Ψ₄ : Matrix (Fin m) (Fin m) F)
    (hunit : IsUnit ((1 : Matrix (Fin m) (Fin m) F) + Ψ₄)) :
    (psiPairMatrix (1 : Matrix (Fin m) (Fin m) F) 1 1 Ψ₄).rank = 2 * m := by
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by simp [two_mul]
  rw [← hcard]
  refine rank_eq_of_mulVec_eq_zero fun z hz ↦ ?_
  obtain ⟨hxy, hy_prod⟩ := psiPair_one_kernel_eq hchar Ψ₄ z hz
  obtain ⟨u, hu⟩ := hunit
  have hy0 : (fun i ↦ z (Sum.inr i)) = 0 := by
    have h1y : ((↑u⁻¹ : Matrix (Fin m) (Fin m) F) *
        (↑u : Matrix (Fin m) (Fin m) F)) *ᵥ (fun i ↦ z (Sum.inr i)) =
        fun i ↦ z (Sum.inr i) := by
      rw [u.inv_mul, Matrix.one_mulVec]
    rw [← h1y, ← Matrix.mulVec_mulVec, hu, hy_prod, Matrix.mulVec_zero]
  have hx0 : (fun i ↦ z (Sum.inl i)) = 0 := hxy.trans hy0
  ext s
  rcases s with i | i
  · exact congrFun hx0 i
  · exact congrFun hy0 i

/-- Full-rank variant of `psiPairMatrix_rank_of_unit_add`: if `(2 : F) = 0` and `(1 + Ψ₄).rank = m`,
then `[[1, Ψ₄], [1, 1]]` has full rank `2 * m`. -/
theorem psiPairMatrix_rank_of_add_rank {F : Type*} [Field F] (hchar : (2 : F) = 0) {m : ℕ}
    (Ψ₄ : Matrix (Fin m) (Fin m) F)
    (hadd : ((1 : Matrix (Fin m) (Fin m) F) + Ψ₄).rank = m) :
    (psiPairMatrix (1 : Matrix (Fin m) (Fin m) F) 1 1 Ψ₄).rank = 2 * m := by
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by simp [two_mul]
  rw [← hcard]
  refine rank_eq_of_mulVec_eq_zero fun z hz ↦ ?_
  obtain ⟨hxy, hy_prod⟩ := psiPair_one_kernel_eq hchar Ψ₄ z hz
  have hy0 : (fun i ↦ z (Sum.inr i)) = 0 :=
    mulVec_eq_zero_of_rank_eq (by simpa using hadd) hy_prod
  have hx0 : (fun i ↦ z (Sum.inl i)) = 0 := hxy.trans hy0
  ext s
  rcases s with i | i
  · exact congrFun hx0 i
  · exact congrFun hy0 i

end PsiPairSolvers

/-! ### 4. Direct-Access Repair and Cut-Set Optimality (Section II-B) -/

section DirectAccessAndCutSet

/-- A direct-access exact-repair scheme for failed node `j` of `C ⊆ ν → (α → F)` using surviving
helper set `D` (`j ∉ D`) reads only the raw subpacket subset `S i ⊆ α` from each helper `i ∈ D`
(without performing local arithmetic at helpers) and reconstructs `c j`. -/
def HasDirectAccessRepair {F ν α : Type*} (C : Set (ν → (α → F)))
    (j : ν) (D : Set ν) (S : D → Set α) : Prop :=
  j ∉ D ∧
    ∃ recover : (∀ i : D, S i → F) → (α → F),
      ∀ c ∈ C, recover (fun i a ↦ c i.1 a.1) = c j

/-- Defining conjunction for `HasDirectAccessRepair`. -/
theorem hasDirectAccessRepair_def {F ν α : Type*} (C : Set (ν → (α → F)))
    (j : ν) (D : Set ν) (S : D → Set α) :
    HasDirectAccessRepair C j D S ↔
      j ∉ D ∧
        ∃ recover : (∀ i : D, S i → F) → (α → F),
          ∀ c ∈ C, recover (fun i a ↦ c i.1 a.1) = c j := by
  exact Iff.rfl

/-- A linear direct-access exact-repair scheme for failed node `j` of a linear array code `C`
from helper set `D` reads only the raw subpacket subset `S i ⊆ α` from each helper `i ∈ D` and
reconstructs `c j` via an `F`-linear map. -/
def HasLinearDirectAccessRepair {F ν α : Type*} [Semiring F] (C : TauCeti.LinearArrayCode F ν α)
    (j : ν) (D : Set ν) (S : D → Set α) : Prop :=
  j ∉ D ∧
    ∃ recover : (∀ i : D, S i → F) →ₗ[F] (α → F),
      ∀ c ∈ C, recover (fun i a ↦ c i.1 a.1) = c j

/-- Defining conjunction for `HasLinearDirectAccessRepair`. -/
theorem hasLinearDirectAccessRepair_def {F ν α : Type*} [Semiring F]
    (C : TauCeti.LinearArrayCode F ν α) (j : ν) (D : Set ν) (S : D → Set α) :
    HasLinearDirectAccessRepair C j D S ↔
      j ∉ D ∧
        ∃ recover : (∀ i : D, S i → F) →ₗ[F] (α → F),
          ∀ c ∈ C, recover (fun i a ↦ c i.1 a.1) = c j := by
  exact Iff.rfl

/-- Every linear direct-access repair scheme induces a direct-access repair scheme on the
underlying set of codewords. -/
theorem HasLinearDirectAccessRepair.hasDirectAccessRepair {F ν α : Type*} [Semiring F]
    {C : TauCeti.LinearArrayCode F ν α} {j : ν} {D : Set ν} {S : D → Set α}
    (h : HasLinearDirectAccessRepair C j D S) :
    HasDirectAccessRepair (C : Set (ν → (α → F))) j D S := by
  obtain ⟨hjD, recover, hrec⟩ := h
  exact ⟨hjD, recover, hrec⟩

/-- Every linear direct-access repair scheme accessing `S i` coordinates from helper `i ∈ D`
induces a `TauCeti.HasLinearRepair` scheme downloading `Nat.card (S i)` symbols per helper. -/
theorem HasLinearDirectAccessRepair.hasLinearRepair {F ν α : Type*} [Semiring F] [Finite α]
    {C : TauCeti.LinearArrayCode F ν α} {j : ν} {D : Set ν} {S : D → Set α}
    (h : HasLinearDirectAccessRepair C j D S) :
    TauCeti.HasLinearRepair C j D (fun i ↦ Nat.card (S i)) := by
  classical
  obtain ⟨hjD, recover, hrec⟩ := h
  have hfin : ∀ i : D, Finite (S i) := fun i ↦ Subtype.finite
  let e : ∀ i : D, Fin (Nat.card (S i)) ≃ S i := fun i ↦
    @Fintype.equivFinOfCardEq (S i) (Fintype.ofFinite (S i)) (Nat.card (S i))
      (@Set.fintypeCard_eq_ncard α (S i) (Fintype.ofFinite (S i))) |>.symm
  let helper : ∀ i : D, (α → F) →ₗ[F] (Fin (Nat.card (S i)) → F) := fun i ↦
    { toFun := fun v k ↦ v (e i k).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let pull : (∀ i : D, Fin (Nat.card (S i)) → F) →ₗ[F] (∀ i : D, S i → F) :=
    { toFun := fun g i a ↦ g i ((e i).symm a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨hjD, helper, recover.comp pull, fun c hc ↦ ?_⟩
  have hmatch : (pull fun i ↦ helper i (c i.1)) = fun i a ↦ c i.1 a.1 := by
    ext i a
    exact congrArg (fun x : S i ↦ c i.1 x.1) ((e i).apply_symm_apply a)
  change recover (pull fun i ↦ helper i (c i.1)) = c j
  rw [hmatch]
  exact hrec c hc

/-- Node `j` of an `(n, k)` array code `C` possesses the **optimal access property** for `d`
helper nodes when `1 ≤ k ≤ d ≤ Fintype.card ν - 1`, `(d - k + 1) ∣ d * Fintype.card α`, and
there exists a `d`-element helper set `D` (`j ∉ D`) and accessed coordinate subsets
`S : D → Set α` linearly repairing `j` with total accessed symbols achieving the bound
`(d - k + 1) * ∑ᶠ i : D, Nat.card (S i) = d * Fintype.card α`. -/
def IsOptimalAccessNode {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : TauCeti.LinearArrayCode F ν α) (k d : ℕ) (j : ν) : Prop :=
  1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧
    (d - k + 1) ∣ d * Fintype.card α ∧
      ∃ (D : Set ν) (S : D → Set α), j ∉ D ∧ D.ncard = d ∧
        HasLinearDirectAccessRepair C j D S ∧
        (d - k + 1) * (∑ᶠ i : D, Nat.card (S i)) = d * Fintype.card α

/-- Defining conjunction for `IsOptimalAccessNode`. -/
theorem isOptimalAccessNode_def {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : TauCeti.LinearArrayCode F ν α) (k d : ℕ) (j : ν) :
    IsOptimalAccessNode C k d j ↔
      1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧
        (d - k + 1) ∣ d * Fintype.card α ∧
          ∃ (D : Set ν) (S : D → Set α), j ∉ D ∧ D.ncard = d ∧
            HasLinearDirectAccessRepair C j D S ∧
            (d - k + 1) * (∑ᶠ i : D, Nat.card (S i)) = d * Fintype.card α := by
  exact Iff.rfl

/-- An `(n, k)` array code `C` achieves **optimal access bandwidth** for `d` helper nodes when
every node `j : ν` possesses the optimal access property (`IsOptimalAccessNode C k d j`). -/
def HasOptimalAccessBandwidth {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : TauCeti.LinearArrayCode F ν α) (k d : ℕ) : Prop :=
  ∀ j : ν, IsOptimalAccessNode C k d j

/-- Defining universal quantification for `HasOptimalAccessBandwidth`. -/
theorem hasOptimalAccessBandwidth_def {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : TauCeti.LinearArrayCode F ν α) (k d : ℕ) :
    HasOptimalAccessBandwidth C k d ↔ ∀ j : ν, IsOptimalAccessNode C k d j := by
  exact Iff.rfl

/-- Any `(n, k)` MDS array code over a finite field where node `j` has optimal access bandwidth
for `d` helper nodes achieves the minimum exact-repair download and access volume
`∑ᶠ i : D, Nat.card (S i) ≤ ∑ i : D', β' i` against every `d`-helper exact-repair scheme. -/
theorem IsOptimalAccessNode.optimal_of_hasExactRepair {F ν α : Type*} [Field F] [Finite F]
    [Fintype ν] [Fintype α] {C : TauCeti.LinearArrayCode F ν α} {k d : ℕ}
    (hmds : TauCeti.IsMDSArrayCode C k) {j : ν} (hopt : IsOptimalAccessNode C k d j) :
    ∃ (D : Set ν) (S : D → Set α), j ∉ D ∧ D.ncard = d ∧
      HasLinearDirectAccessRepair C j D S ∧
      ∀ {D' : Set ν} [Fintype D'], D'.ncard = d →
        {β' : D' → ℕ} → TauCeti.HasExactRepair (C : Set (ν → (α → F))) j D' β' →
        (∑ᶠ i : D, Nat.card (S i)) ≤ ∑ i : D', β' i := by
  rcases hopt with ⟨hk, hkd, -, -, D, S, hjD, hD, hlin, hbw⟩
  refine ⟨D, S, hjD, hD, hlin, fun {D'} _ hD' {β'} hrep' ↦ ?_⟩
  have hcut := hmds.cutSet_bound hk hD' hkd hrep'
  have hm_pos : 0 < d - k + 1 := by omega
  exact Nat.le_of_mul_le_mul_left (hbw.symm ▸ hcut) hm_pos

/-- When `d = Fintype.card ν - 1` (all `n - 1` surviving nodes participate as helpers), an `(n, k)`
MDS array code with `HasOptimalAccessBandwidth C k d` is a `TauCeti.IsMSRCode C k d`. -/
theorem HasOptimalAccessBandwidth.isMSRCode_of_full_helpers {F ν α : Type*} [Field F]
    [Fintype ν] [Nonempty ν] [Fintype α] {C : TauCeti.LinearArrayCode F ν α} {k d : ℕ}
    (hmds : TauCeti.IsMDSArrayCode C k) (hd : d = Fintype.card ν - 1)
    (hopt : HasOptimalAccessBandwidth C k d) :
    TauCeti.IsMSRCode C k d := by
  obtain ⟨j₀⟩ := ‹Nonempty ν›
  obtain ⟨hk, hkd, hd1, hdvd, -⟩ := hopt j₀
  refine ⟨hmds, hk, hkd, hd1, hdvd, fun j D hjD hD ↦ ?_⟩
  obtain ⟨-, -, -, -, D₀, S₀, hjD₀, hD₀, hlin₀, hbw₀⟩ := hopt j
  have hsub : D ⊆ ({j}ᶜ : Set ν) := fun x hx hxj ↦ hjD (hxj ▸ hx)
  have hsub₀ : D₀ ⊆ ({j}ᶜ : Set ν) := fun x hx hxj ↦ hjD₀ (hxj ▸ hx)
  have hcompl_card : ({j}ᶜ : Set ν).ncard = d := by
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, hd]
  have hDeq : D = ({j}ᶜ : Set ν) :=
    Set.eq_of_subset_of_ncard_le hsub (hD ▸ hcompl_card.le) (Set.toFinite _)
  have hD₀eq : D₀ = ({j}ᶜ : Set ν) :=
    Set.eq_of_subset_of_ncard_le hsub₀ (hD₀ ▸ hcompl_card.le) (Set.toFinite _)
  obtain rfl : D₀ = D := hD₀eq.trans hDeq.symm
  exact ⟨fun i ↦ Nat.card (S₀ i), hlin₀.hasLinearRepair, hbw₀⟩

/-- Linear recovery criterion over a field: if `obs` and `target` are `F`-linear maps on a
submodule `C ≤ M` such that `obs c = 0` implies `target c = 0` for all `c ∈ C`, then `target`
factors on `C` through an `F`-linear map `recover : W →ₗ[F] V`. -/
theorem exists_linear_recover_of_ker_eq_zero {F M W V : Type*} [Field F]
    [AddCommGroup M] [Module F M] [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V]
    (C : Submodule F M) (obs : M →ₗ[F] W) (target : M →ₗ[F] V)
    (hker : ∀ c ∈ C, obs c = 0 → target c = 0) :
    ∃ recover : W →ₗ[F] V, ∀ c ∈ C, recover (obs c) = target c := by
  let obsC : C →ₗ[F] W := obs.comp C.subtype
  let targetC : C →ₗ[F] V := target.comp C.subtype
  have hsub : LinearMap.ker obsC ≤ LinearMap.ker targetC := fun x hx ↦
    hker x.1 x.2 hx
  let fRange : ↥obsC.range →ₗ[F] V :=
    ((LinearMap.ker obsC).liftQ targetC hsub).comp obsC.quotKerEquivRange.symm.toLinearMap
  obtain ⟨recover, hrec⟩ := fRange.exists_extend
  refine ⟨recover, fun c hc ↦ ?_⟩
  let x : C := ⟨c, hc⟩
  have hx := LinearMap.congr_fun hrec ⟨obsC x, LinearMap.mem_range_self obsC x⟩
  change recover (obsC x) =
    (LinearMap.ker obsC).liftQ targetC hsub
      (obsC.quotKerEquivRange.symm (obsC.quotKerEquivRange (Submodule.Quotient.mk x))) at hx
  rw [LinearEquiv.symm_apply_apply] at hx
  exact hx

/-- Homogeneous uniqueness criterion for `HasLinearDirectAccessRepair`: if `j ∉ D` and every
codeword `c ∈ C` whose accessed helper coordinates `S i` all vanish satisfies `c j = 0`, then
`HasLinearDirectAccessRepair C j D S` holds. -/
theorem hasLinearDirectAccessRepair_of_eq_zero {F ν α : Type*} [Field F]
    (C : TauCeti.LinearArrayCode F ν α) (j : ν) (D : Set ν) (hjD : j ∉ D) (S : D → Set α)
    (hzero : ∀ c ∈ C, (∀ (i : D) (a : S i), c i.1 a.1 = 0) → c j = 0) :
    HasLinearDirectAccessRepair C j D S := by
  let obs : (ν → (α → F)) →ₗ[F] (∀ i : D, S i → F) :=
    { toFun := fun c i a ↦ c i.1 a.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let target : (ν → (α → F)) →ₗ[F] (α → F) :=
    { toFun := fun c ↦ c j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨recover, hrec⟩ := exists_linear_recover_of_ker_eq_zero C obs target fun c hc hobs ↦
    hzero c hc fun i a ↦ congrFun (congrFun hobs i) a
  exact ⟨hjD, recover, hrec⟩

/-- Given `F`-linear helper maps `helper i : (α → F) →ₗ[F] (Fin (β i) → F)` for `i : D`, if
every `c ∈ C` with `∀ i : D, helper i (c i.1) = 0` satisfies `c j = 0`, then there exists an
`F`-linear decoder `recover` reconstructing `c j` from `fun i ↦ helper i (c i.1)`. -/
theorem exists_linear_recover_of_helper_eq_zero {F ν α : Type*} [Field F]
    (C : TauCeti.LinearArrayCode F ν α) (j : ν) (D : Set ν) (β : D → ℕ)
    (helper : ∀ i : D, (α → F) →ₗ[F] (Fin (β i) → F))
    (hzero : ∀ c ∈ C, (∀ i : D, helper i (c i.1) = 0) → c j = 0) :
    ∃ recover : (∀ i : D, Fin (β i) → F) →ₗ[F] (α → F),
      ∀ c ∈ C, recover (fun i ↦ helper i (c i.1)) = c j := by
  let obs : (ν → (α → F)) →ₗ[F] (∀ i : D, Fin (β i) → F) :=
    { toFun := fun c i ↦ helper i (c i.1)
      map_add' := fun c₁ c₂ ↦ by ext i k; exact congrFun ((helper i).map_add (c₁ i.1) (c₂ i.1)) k
      map_smul' := fun r c ↦ by ext i k; exact congrFun ((helper i).map_smul r (c i.1)) k }
  let target : (ν → (α → F)) →ₗ[F] (α → F) :=
    { toFun := fun c ↦ c j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact exists_linear_recover_of_ker_eq_zero C obs target fun c hc hobs ↦
    hzero c hc fun i ↦ congrFun hobs i

/-- Homogeneous uniqueness criterion for `TauCeti.HasLinearRepair`: given `F`-linear helper maps
`helper i : (α → F) →ₗ[F] (Fin (β i) → F)` for `i : D`, if `j ∉ D` and every `c ∈ C` with
`∀ i : D, helper i (c i.1) = 0` satisfies `c j = 0`, then `TauCeti.HasLinearRepair C j D β`
holds. -/
theorem hasLinearRepair_of_eq_zero {F ν α : Type*} [Field F]
    (C : TauCeti.LinearArrayCode F ν α) (j : ν) (D : Set ν) (hjD : j ∉ D) (β : D → ℕ)
    (helper : ∀ i : D, (α → F) →ₗ[F] (Fin (β i) → F))
    (hzero : ∀ c ∈ C, (∀ i : D, helper i (c i.1) = 0) → c j = 0) :
    TauCeti.HasLinearRepair C j D β := by
  obtain ⟨recover, hrec⟩ := exists_linear_recover_of_helper_eq_zero C j D β helper hzero
  exact ⟨hjD, helper, recover, hrec⟩

/-- Node `j` of an `(n, k)` array code `C` possesses the **optimal repair property** for `d`
helper nodes when `1 ≤ k ≤ d ≤ Fintype.card ν - 1`, `(d - k + 1) ∣ d * Fintype.card α`, and
there exists a `d`-element helper set `D` (`j ∉ D`) and download counts `β : D → ℕ` linearly
repairing `j` with total downloaded symbols achieving the cut-set bound
`(d - k + 1) * ∑ᶠ i : D, β i = d * Fintype.card α`. -/
def IsOptimalRepairNode {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : TauCeti.LinearArrayCode F ν α) (k d : ℕ) (j : ν) : Prop :=
  1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧
    (d - k + 1) ∣ d * Fintype.card α ∧
      ∃ (D : Set ν) (β : D → ℕ), j ∉ D ∧ D.ncard = d ∧
        TauCeti.HasLinearRepair C j D β ∧
        (d - k + 1) * (∑ᶠ i : D, β i) = d * Fintype.card α

/-- Defining conjunction for `IsOptimalRepairNode`. -/
theorem isOptimalRepairNode_def {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : TauCeti.LinearArrayCode F ν α) (k d : ℕ) (j : ν) :
    IsOptimalRepairNode C k d j ↔
      1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧
        (d - k + 1) ∣ d * Fintype.card α ∧
          ∃ (D : Set ν) (β : D → ℕ), j ∉ D ∧ D.ncard = d ∧
            TauCeti.HasLinearRepair C j D β ∧
            (d - k + 1) * (∑ᶠ i : D, β i) = d * Fintype.card α := by
  exact Iff.rfl

/-- An `(n, k)` array code `C` achieves **optimal repair bandwidth** for `d` helper nodes when
every node `j : ν` possesses the optimal repair property (`IsOptimalRepairNode C k d j`). -/
def HasOptimalRepairBandwidth {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : TauCeti.LinearArrayCode F ν α) (k d : ℕ) : Prop :=
  ∀ j : ν, IsOptimalRepairNode C k d j

/-- Defining universal quantification for `HasOptimalRepairBandwidth`. -/
theorem hasOptimalRepairBandwidth_def {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : TauCeti.LinearArrayCode F ν α) (k d : ℕ) :
    HasOptimalRepairBandwidth C k d ↔ ∀ j : ν, IsOptimalRepairNode C k d j := by
  exact Iff.rfl

/-- Optimal access at node `j` implies optimal repair at node `j`. -/
theorem IsOptimalAccessNode.isOptimalRepairNode {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    {C : TauCeti.LinearArrayCode F ν α} {k d : ℕ} {j : ν}
    (h : IsOptimalAccessNode C k d j) :
    IsOptimalRepairNode C k d j := by
  rcases h with ⟨hk, hkd, hd1, hdvd, D, S, hjD, hD, hlin, hbw⟩
  exact ⟨hk, hkd, hd1, hdvd, D, fun i ↦ Nat.card (S i), hjD, hD, hlin.hasLinearRepair, hbw⟩

/-- Optimal access bandwidth implies optimal repair bandwidth. -/
theorem HasOptimalAccessBandwidth.hasOptimalRepairBandwidth {F ν α : Type*} [Field F]
    [Fintype ν] [Fintype α] {C : TauCeti.LinearArrayCode F ν α} {k d : ℕ}
    (h : HasOptimalAccessBandwidth C k d) :
    HasOptimalRepairBandwidth C k d :=
  fun j ↦ (h j).isOptimalRepairNode

/-- Any `(n, k)` MDS array code over a finite field where node `j` has optimal repair bandwidth
for `d` helper nodes achieves the minimum exact-repair download volume
`∑ᶠ i : D, β i ≤ ∑ i : D', β' i` against every `d`-helper exact-repair scheme. -/
theorem IsOptimalRepairNode.optimal_of_hasExactRepair {F ν α : Type*} [Field F] [Finite F]
    [Fintype ν] [Fintype α] {C : TauCeti.LinearArrayCode F ν α} {k d : ℕ}
    (hmds : TauCeti.IsMDSArrayCode C k) {j : ν} (hopt : IsOptimalRepairNode C k d j) :
    ∃ (D : Set ν) (β : D → ℕ), j ∉ D ∧ D.ncard = d ∧
      TauCeti.HasLinearRepair C j D β ∧
      ∀ {D' : Set ν} [Fintype D'], D'.ncard = d →
        {β' : D' → ℕ} → TauCeti.HasExactRepair (C : Set (ν → (α → F))) j D' β' →
        (∑ᶠ i : D, β i) ≤ ∑ i : D', β' i := by
  rcases hopt with ⟨hk, hkd, -, -, D, β, hjD, hD, hlin, hbw⟩
  refine ⟨D, β, hjD, hD, hlin, fun {D'} _ hD' {β'} hrep' ↦ ?_⟩
  have hcut := hmds.cutSet_bound hk hD' hkd hrep'
  have hm_pos : 0 < d - k + 1 := by omega
  exact Nat.le_of_mul_le_mul_left (hbw.symm ▸ hcut) hm_pos

end DirectAccessAndCutSet

end Papers.arxiv_2511_09251
