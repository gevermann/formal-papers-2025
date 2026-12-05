module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Băloi, "A new approach in
   constructing isogenies of elliptic curves in characteristic three", arXiv:2509.00427,
   https://arxiv.org/abs/2509.00427. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00427.Defs
public import TauCeti.RingTheory.LaurentSeries.Ramified

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Laurent Series Splitting and Characteristic-Three Hensel Lemma

Formalizes Sections 1.1 and 1.2 of the paper: the derivative-eigenspace decomposition
`K((X)) = V₁ ⊕ V₋₁ ⊕ V₀` in characteristic 3, explicit projections `alphaPart`, `betaPart`,
`gammaPart` (rationality equivalence and `K[[X]]` / `(1 / X) K[[X]]` preservation), Lemma
`detgamma` solving `γ^3 + A γ = ψ` in `V₀ ∩ K[[X]]`, and Remarks 1 and 2.

## Main declarations
- `subspaceV0`, `subspaceV1`, `subspaceV2`: `K`-subspaces `V₀`, `V₁`, `V₋₁` (`V₂`) of `K⸨X⸩`.
- `alphaPart`, `betaPart`, `gammaPart`: projections onto `V₁`, `V₂`, `V₀` (`split1`, `split`,
  `split2`, `isRational_iff_parts_rational`).
- `IsPowerSeries`: membership predicate for `K[[X]] ⊆ K⸨X⸩`.
- `detgammaSeries`, `detgamma_exists_iff`, `detgamma_unique`: Hensel-type lemma `detgamma`.
- `remark1Series`, `remark1Series_equation`, `remark1Series_not_rational`,
  `remark2_no_laurent_sol`: Remarks 1 and 2.

## Source correspondence & formalization notes
- `\label{split1}`, `\label{split2}` (`art_MB.tex` L235–L268);
  `\label{detgamma}`, `\label{recgammacoeff}` (L272–L304);
  Remarks 1 and 2 (L307–L311).
- Lemma `detgamma`'s recurrence restores the factor `A` omitted in the prose
  of `\label{recgammacoeff}`, and Remark 1 non-rationality is proved over any char-3 field.
-/

public section

namespace Papers.arxiv_2509_00427

open HahnSeries LaurentSeries Polynomial
open scoped LaurentSeries PowerSeries RatFunc

section Subspaces

variable (K : Type*) [Field K]

/-- Subspace `V₀ = {S ∈ K((X)) | S' = 0}`. -/
def subspaceV0 : Submodule K K⸨X⸩ where
  carrier := {S : K⸨X⸩ | LaurentSeries.derivative K S = 0}
  zero_mem' := by simp
  add_mem' ha hb := by change LaurentSeries.derivative K _ = 0; rw [map_add, ha, hb, add_zero]
  smul_mem' c a ha := by
    change LaurentSeries.derivative K _ = 0; rw [LinearMap.map_smul, ha, smul_zero]

/-- Subspace `V₁ = {S ∈ K((X)) | S' = S / X}`. -/
def subspaceV1 : Submodule K K⸨X⸩ where
  carrier := {S : K⸨X⸩ | LaurentSeries.derivative K S = single (-1 : ℤ) 1 * S}
  zero_mem' := by simp
  add_mem' ha hb := by
    change LaurentSeries.derivative K _ = single (-1 : ℤ) 1 * _; rw [map_add, ha, hb, mul_add]
  smul_mem' c a ha := by
    change LaurentSeries.derivative K _ = single (-1 : ℤ) 1 * _
    rw [LinearMap.map_smul, ha, mul_smul_comm]

/-- Subspace `V₋₁` (also written `V₂`) `= {S ∈ K((X)) | S' = -S / X}`. -/
def subspaceV2 : Submodule K K⸨X⸩ where
  carrier := {S : K⸨X⸩ | LaurentSeries.derivative K S = -(single (-1 : ℤ) 1 * S)}
  zero_mem' := by simp
  add_mem' ha hb := by
    change LaurentSeries.derivative K _ = -(single (-1 : ℤ) 1 * _)
    rw [map_add, ha, hb, mul_add, neg_add]
  smul_mem' c a ha := by
    change LaurentSeries.derivative K _ = -(single (-1 : ℤ) 1 * _)
    rw [LinearMap.map_smul, ha, mul_smul_comm, smul_neg]

variable {K}

theorem subspaceV0_def :
    (subspaceV0 K : Set K⸨X⸩) = {S : K⸨X⸩ | LaurentSeries.derivative K S = 0} := by rfl
theorem subspaceV1_def :
    (subspaceV1 K : Set K⸨X⸩) =
      {S : K⸨X⸩ | LaurentSeries.derivative K S = single (-1 : ℤ) 1 * S} := by rfl
theorem subspaceV2_def :
    (subspaceV2 K : Set K⸨X⸩) =
      {S : K⸨X⸩ | LaurentSeries.derivative K S = -(single (-1 : ℤ) 1 * S)} := by rfl

@[simp] theorem mem_subspaceV0_iff (S : K⸨X⸩) :
    S ∈ subspaceV0 K ↔ LaurentSeries.derivative K S = 0 := Iff.rfl
@[simp] theorem mem_subspaceV1_iff (S : K⸨X⸩) :
    S ∈ subspaceV1 K ↔ LaurentSeries.derivative K S = single (-1 : ℤ) 1 * S := Iff.rfl
@[simp] theorem mem_subspaceV2_iff (S : K⸨X⸩) :
    S ∈ subspaceV2 K ↔ LaurentSeries.derivative K S = -(single (-1 : ℤ) 1 * S) := Iff.rfl

theorem C_mem_V0 (c : K) : HahnSeries.C c ∈ subspaceV0 K := by
  rw [mem_subspaceV0_iff, LaurentSeries.derivative_eq_zero_iff]
  intro n; rw [HahnSeries.C_apply, HahnSeries.coeff_single]; split_ifs <;> simp [*]

theorem C_mul_mem_V0 (c : K) {S : K⸨X⸩} (hS : S ∈ subspaceV0 K) :
    HahnSeries.C c * S ∈ subspaceV0 K := by
  rw [HahnSeries.C_mul_eq_smul]; exact Submodule.smul_mem _ c hS
theorem C_mul_mem_V1 (c : K) {S : K⸨X⸩} (hS : S ∈ subspaceV1 K) :
    HahnSeries.C c * S ∈ subspaceV1 K := by
  rw [HahnSeries.C_mul_eq_smul]; exact Submodule.smul_mem _ c hS
theorem C_mul_mem_V2 (c : K) {S : K⸨X⸩} (hS : S ∈ subspaceV2 K) :
    HahnSeries.C c * S ∈ subspaceV2 K := by
  rw [HahnSeries.C_mul_eq_smul]; exact Submodule.smul_mem _ c hS

/-- In `V₁`, the second derivative vanishes unconditionally. -/
theorem derivative_derivative_eq_zero_of_mem_V1 {S : K⸨X⸩} (hS : S ∈ subspaceV1 K) :
    LaurentSeries.derivative K (LaurentSeries.derivative K S) = 0 := by
  rw [mem_subspaceV1_iff] at hS; rw [hS, LaurentSeries.derivative_single_mul, hS]
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one, HahnSeries.single_neg, neg_mul,
    ← mul_assoc, single_mul_single, show (-1 : ℤ) - 1 = -2 from rfl,
    show (-1 : ℤ) + -1 = -2 from rfl, neg_add_cancel]

theorem derivative_mem_V0_of_mem_V1 {S : K⸨X⸩} (hS : S ∈ subspaceV1 K) :
    LaurentSeries.derivative K S ∈ subspaceV0 K :=
  (mem_subspaceV0_iff _).mpr (derivative_derivative_eq_zero_of_mem_V1 hS)

theorem div_single_one_eq_single_neg_one_mul (S : K⸨X⸩) :
    S / single (1 : ℤ) 1 = single (-1 : ℤ) 1 * S := by
  rw [div_eq_inv_mul]; congr 1; symm
  exact eq_inv_of_mul_eq_one_left (by rw [single_mul_single, neg_add_cancel, mul_one]; rfl)

theorem mul_mem_V0_of_mem_V0 {S T : K⸨X⸩} (hS : S ∈ subspaceV0 K) (hT : T ∈ subspaceV0 K) :
    S * T ∈ subspaceV0 K := by
  rw [mem_subspaceV0_iff] at hS hT ⊢
  rw [LaurentSeries.derivative_mul, hS, hT, zero_mul, mul_zero, add_zero]

theorem mul_mem_V1_of_mem_V0_mem_V1 {S T : K⸨X⸩}
    (hS : S ∈ subspaceV0 K) (hT : T ∈ subspaceV1 K) : S * T ∈ subspaceV1 K := by
  rw [mem_subspaceV0_iff] at hS; rw [mem_subspaceV1_iff] at hT ⊢
  rw [LaurentSeries.derivative_mul, hS, hT, zero_mul, zero_add]; ring

theorem mul_mem_V2_of_mem_V0_mem_V2 {S T : K⸨X⸩}
    (hS : S ∈ subspaceV0 K) (hT : T ∈ subspaceV2 K) : S * T ∈ subspaceV2 K := by
  rw [mem_subspaceV0_iff] at hS; rw [mem_subspaceV2_iff] at hT ⊢
  rw [LaurentSeries.derivative_mul, hS, hT, zero_mul, zero_add]; ring

theorem mul_mem_V0_of_mem_V1_mem_V2 {S T : K⸨X⸩}
    (hS : S ∈ subspaceV1 K) (hT : T ∈ subspaceV2 K) : S * T ∈ subspaceV0 K := by
  rw [mem_subspaceV1_iff] at hS; rw [mem_subspaceV2_iff] at hT
  rw [mem_subspaceV0_iff, LaurentSeries.derivative_mul, hS, hT]; ring

theorem inv_mem_V0 {S : K⸨X⸩} (hS : S ∈ subspaceV0 K) : S⁻¹ ∈ subspaceV0 K := by
  rw [mem_subspaceV0_iff] at hS ⊢; rw [LaurentSeries.derivative_inv, hS, mul_zero, neg_zero]

theorem div_mem_V0 {S T : K⸨X⸩} (hS : S ∈ subspaceV0 K) (hT : T ∈ subspaceV0 K) :
    S / T ∈ subspaceV0 K := by rw [div_eq_mul_inv]; exact mul_mem_V0_of_mem_V0 hS (inv_mem_V0 hT)

theorem pow_mem_V0 {S : K⸨X⸩} (hS : S ∈ subspaceV0 K) (n : ℕ) : S ^ n ∈ subspaceV0 K := by
  induction n with
  | zero => simpa using C_mem_V0 (1 : K)
  | succ _ ih => rw [pow_succ]; exact mul_mem_V0_of_mem_V0 ih hS

private lemma coeff_deriv_sub_zsmul_eq_zero_iff (a : ℤ) (S : K⸨X⸩) :
    LaurentSeries.derivative K S - a • (single (-1 : ℤ) 1 * S) = 0 ↔
      ∀ n : ℤ, ((n - a : ℤ) : K) * S.coeff n = 0 := by
  rw [HahnSeries.ext_iff, funext_iff]; refine ⟨fun h n ↦ ?_, fun h k ↦ ?_⟩
  · have h0 := h (n - 1)
    rw [HahnSeries.coeff_zero, LaurentSeries.coeff_derivative_sub_zsmul_single_mul] at h0
    simpa [sub_add_cancel] using h0
  · rw [HahnSeries.coeff_zero, LaurentSeries.coeff_derivative_sub_zsmul_single_mul]
    simpa [add_sub_assoc] using h (k + 1)

section CharThreeSubspaces

variable [CharP K 3]

private lemma three_laurent_eq_zero : (3 : K⸨X⸩) = 0 := by
  have h := congrArg (HahnSeries.C (Γ := ℤ)) (CharP.cast_eq_zero K 3)
  rw [map_natCast, map_zero] at h; exact_mod_cast h

/-- In characteristic 3, `S ∈ V₀` iff all coefficients at indices not divisible by 3 vanish. -/
theorem mem_subspaceV0_iff_coeff (S : K⸨X⸩) :
    S ∈ subspaceV0 K ↔ ∀ n : ℤ, ¬ ((3 : ℤ) ∣ n) → S.coeff n = 0 := by
  rw [mem_subspaceV0_iff, LaurentSeries.derivative_eq_zero_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n ↦ ?_⟩
  · have h0 := h n; rw [zsmul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with hc | hc
    · rw [CharP.intCast_eq_zero_iff K 3 n] at hc; exact absurd (by exact_mod_cast hc) hn
    · exact hc
  · rw [zsmul_eq_mul]; by_cases hn : (3 : ℤ) ∣ n
    · rw [(CharP.intCast_eq_zero_iff K 3 n).mpr (by exact_mod_cast hn), zero_mul]
    · rw [h n hn, mul_zero]

/-- In characteristic 3, `S ∈ V₁` iff all coefficients at indices `n % 3 ≠ 1` vanish. -/
theorem mem_subspaceV1_iff_coeff (S : K⸨X⸩) :
    S ∈ subspaceV1 K ↔ ∀ n : ℤ, n % 3 ≠ 1 → S.coeff n = 0 := by
  rw [mem_subspaceV1_iff, ← sub_eq_zero, ← one_zsmul (single (-1 : ℤ) 1 * S),
    coeff_deriv_sub_zsmul_eq_zero_iff]
  refine ⟨fun h n hn ↦ (mul_eq_zero.mp (h n)).resolve_left fun hc ↦ hn ?_, fun h n ↦ ?_⟩
  · rw [CharP.intCast_eq_zero_iff K 3 (n - 1)] at hc; omega
  · by_cases hn : n % 3 = 1
    · rw [(CharP.intCast_eq_zero_iff K 3 (n - 1)).mpr
        (by exact_mod_cast (by omega : (3 : ℤ) ∣ n - 1)), zero_mul]
    · rw [h n hn, mul_zero]

/-- In characteristic 3, `S ∈ V₂` iff all coefficients at indices `n % 3 ≠ 2` vanish. -/
theorem mem_subspaceV2_iff_coeff (S : K⸨X⸩) :
    S ∈ subspaceV2 K ↔ ∀ n : ℤ, n % 3 ≠ 2 → S.coeff n = 0 := by
  rw [mem_subspaceV2_iff, ← sub_eq_zero, sub_neg_eq_add,
    ← sub_neg_eq_add _ (single (-1 : ℤ) 1 * S), ← neg_one_zsmul (single (-1 : ℤ) 1 * S),
    coeff_deriv_sub_zsmul_eq_zero_iff]
  refine ⟨fun h n hn ↦ (mul_eq_zero.mp (h n)).resolve_left fun hc ↦ hn ?_, fun h n ↦ ?_⟩
  · rw [show n - (-1 : ℤ) = n + 1 from rfl, CharP.intCast_eq_zero_iff K 3 (n + 1)] at hc; omega
  · by_cases hn : n % 3 = 2
    · rw [show n - (-1 : ℤ) = n + 1 from rfl, (CharP.intCast_eq_zero_iff K 3 (n + 1)).mpr
        (by exact_mod_cast (by omega : (3 : ℤ) ∣ n + 1)), zero_mul]
    · rw [h n hn, mul_zero]

/-- In characteristic 3, for `S ∈ V₂`, `S'' = -(X⁻² * S)`. -/
theorem derivative_derivative_eq_of_mem_V2 {S : K⸨X⸩} (hS : S ∈ subspaceV2 K) :
    LaurentSeries.derivative K (LaurentSeries.derivative K S) = -(single (-2 : ℤ) 1 * S) := by
  rw [mem_subspaceV2_iff] at hS; rw [hS, map_neg, LaurentSeries.derivative_single_mul, hS]
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one, HahnSeries.single_neg, neg_mul,
    mul_neg, ← mul_assoc, single_mul_single, show (-1 : ℤ) - 1 = -2 from rfl,
    show (-1 : ℤ) + -1 = -2 from rfl]
  linear_combination (single (-2 : ℤ) 1 * S) * three_laurent_eq_zero (K := K)

theorem derivative_mem_V1_of_mem_V2 {S : K⸨X⸩} (hS : S ∈ subspaceV2 K) :
    LaurentSeries.derivative K S ∈ subspaceV1 K := by
  rw [mem_subspaceV1_iff, derivative_derivative_eq_of_mem_V2 hS]
  rw [mem_subspaceV2_iff] at hS
  rw [hS, mul_neg, ← mul_assoc, single_mul_single, one_mul, show (-1 : ℤ) + -1 = -2 from rfl]

private lemma pow_three_eq_single_mul_expand_powerSeriesPart (S : K⸨X⸩) :
    S ^ 3 = single (3 * S.order) 1 *
      (((S.powerSeriesPart.expand 3 three_ne_zero).map (frobenius K 3) : K⟦X⟧) : K⸨X⸩) := by
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart S, mul_pow]
  congr 1
  · rw [pow_three, single_mul_single, single_mul_single, one_mul, one_mul,
      show S.order + (S.order + S.order) = 3 * S.order from by omega]
  · rw [PowerSeries.map_frobenius_expand (R := K) (p := 3) three_ne_zero]
    exact (PowerSeries.coe_pow _ 3).symm

/-- In characteristic 3, for any `S`, `(S ^ 3).coeff (3 * n) = (S.coeff n) ^ 3`. -/
theorem coeff_pow_three_mul_three (S : K⸨X⸩) (n : ℤ) :
    (S ^ 3).coeff (3 * n) = (S.coeff n) ^ 3 := by
  rw [pow_three_eq_single_mul_expand_powerSeriesPart, coeff_single_mul, one_mul,
    PowerSeries.coeff_coe]
  split_ifs with hlt
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_pow three_ne_zero]
  · set q : ℕ := (n - S.order).toNat
    have hnat : (3 * n - 3 * S.order).natAbs = 3 * q := by
      have hq : 3 * n - 3 * S.order = ((3 * q : ℕ) : ℤ) := by simp only [q]; omega
      rw [hq, Int.natAbs_natCast]
    rw [hnat, PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, frobenius_def,
      LaurentSeries.powerSeriesPart_coeff]; congr 2; omega

/-- In characteristic 3, `(S ^ 3).coeff k = 0` whenever `¬ (3 : ℤ) ∣ k`. -/
theorem coeff_pow_three_of_not_dvd (S : K⸨X⸩) {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) :
    (S ^ 3).coeff k = 0 := by
  rw [pow_three_eq_single_mul_expand_powerSeriesPart, coeff_single_mul, one_mul,
    PowerSeries.coeff_coe]
  split_ifs with hlt
  · rfl
  · have hndvd : ¬ 3 ∣ (k - 3 * S.order).natAbs := fun hd ↦ hk <| by
      have hdv := Int.ofNat_dvd_left.mpr hd; omega
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand,
      ite_eq_right_iff.mpr fun hd ↦ absurd hd hndvd, map_zero]

/-- In characteristic 3, `(S ^ 3).coeff k = (S.coeff (k / 3)) ^ 3` if `3 ∣ k` else `0`. -/
theorem coeff_pow_three_of_char_three (S : K⸨X⸩) (k : ℤ) :
    (S ^ 3).coeff k = if (3 : ℤ) ∣ k then (S.coeff (k / 3)) ^ 3 else 0 := by
  split_ifs with h
  · rcases h with ⟨n, rfl⟩; rw [coeff_pow_three_mul_three, Int.mul_ediv_cancel_left _ (by decide)]
  · exact coeff_pow_three_of_not_dvd S h

theorem pow_three_mem_V0 (S : K⸨X⸩) : S ^ 3 ∈ subspaceV0 K :=
  (mem_subspaceV0_iff_coeff _).mpr fun _ hk ↦ coeff_pow_three_of_not_dvd S hk

theorem single_mem_V0 {m : ℤ} (hm : (3 : ℤ) ∣ m) (c : K) : single m c ∈ subspaceV0 K :=
  (mem_subspaceV0_iff_coeff _).mpr fun _ _ ↦ coeff_single_of_ne (by omega)
theorem single_mem_V1 {m : ℤ} (hm : m % 3 = 1) (c : K) : single m c ∈ subspaceV1 K :=
  (mem_subspaceV1_iff_coeff _).mpr fun _ _ ↦ coeff_single_of_ne (by omega)
theorem single_mem_V2 {m : ℤ} (hm : m % 3 = 2) (c : K) : single m c ∈ subspaceV2 K :=
  (mem_subspaceV2_iff_coeff _).mpr fun _ _ ↦ coeff_single_of_ne (by omega)

theorem mul_mem_V2_of_mem_V1 {S T : K⸨X⸩} (hS : S ∈ subspaceV1 K) (hT : T ∈ subspaceV1 K) :
    S * T ∈ subspaceV2 K := by
  rw [mem_subspaceV1_iff] at hS hT; rw [mem_subspaceV2_iff, LaurentSeries.derivative_mul, hS, hT]
  linear_combination (single (-1 : ℤ) 1 * (S * T)) * three_laurent_eq_zero (K := K)

theorem mul_mem_V1_of_mem_V2 {S T : K⸨X⸩} (hS : S ∈ subspaceV2 K) (hT : T ∈ subspaceV2 K) :
    S * T ∈ subspaceV1 K := by
  rw [mem_subspaceV2_iff] at hS hT; rw [mem_subspaceV1_iff, LaurentSeries.derivative_mul, hS, hT]
  linear_combination -(single (-1 : ℤ) 1 * (S * T)) * three_laurent_eq_zero (K := K)

theorem single_mul_mem_V0_of_mem_V1 {m : ℤ} (hm : m % 3 = 2) (c : K) {S : K⸨X⸩}
    (hS : S ∈ subspaceV1 K) : single m c * S ∈ subspaceV0 K := by
  rw [mul_comm]; exact mul_mem_V0_of_mem_V1_mem_V2 hS (single_mem_V2 hm c)
theorem single_mul_mem_V1_of_mem_V2 {m : ℤ} (hm : m % 3 = 2) (c : K) {S : K⸨X⸩}
    (hS : S ∈ subspaceV2 K) : single m c * S ∈ subspaceV1 K :=
  mul_mem_V1_of_mem_V2 (single_mem_V2 hm c) hS
theorem single_mul_mem_V2_of_mem_V0 {m : ℤ} (hm : m % 3 = 2) (c : K) {S : K⸨X⸩}
    (hS : S ∈ subspaceV0 K) : single m c * S ∈ subspaceV2 K := by
  rw [mul_comm]; exact mul_mem_V2_of_mem_V0_mem_V2 hS (single_mem_V2 hm c)
theorem single_mul_mem_V1_of_mem_V0 {m : ℤ} (hm : m % 3 = 1) (c : K) {S : K⸨X⸩}
    (hS : S ∈ subspaceV0 K) : single m c * S ∈ subspaceV1 K := by
  rw [mul_comm]; exact mul_mem_V1_of_mem_V0_mem_V1 hS (single_mem_V1 hm c)
theorem single_mul_mem_V2_of_mem_V1 {m : ℤ} (hm : m % 3 = 1) (c : K) {S : K⸨X⸩}
    (hS : S ∈ subspaceV1 K) : single m c * S ∈ subspaceV2 K :=
  mul_mem_V2_of_mem_V1 (single_mem_V1 hm c) hS
theorem single_mul_mem_V0_of_mem_V2 {m : ℤ} (hm : m % 3 = 1) (c : K) {S : K⸨X⸩}
    (hS : S ∈ subspaceV2 K) : single m c * S ∈ subspaceV0 K :=
  mul_mem_V0_of_mem_V1_mem_V2 (single_mem_V1 hm c) hS

end CharThreeSubspaces

end Subspaces

section Splitting

variable {K : Type*} [Field K]

/-- The `V₁`-component of a Laurent series `S` (sum of `S.coeff (3n+1) X^{3n+1}`). -/
noncomputable def alphaPart (S : K⸨X⸩) : K⸨X⸩ :=
  single (1 : ℤ) 1 * LaurentSeries.expand K 3 (LaurentSeries.contract 3 S 1)

/-- The `V₂`-component of a Laurent series `S` (sum of `S.coeff (3n+2) X^{3n+2}`). -/
noncomputable def betaPart (S : K⸨X⸩) : K⸨X⸩ :=
  single (2 : ℤ) 1 * LaurentSeries.expand K 3 (LaurentSeries.contract 3 S 2)

/-- The `V₀`-component of a Laurent series `S` (sum of `S.coeff (3n) X^{3n}`). -/
noncomputable def gammaPart (S : K⸨X⸩) : K⸨X⸩ :=
  LaurentSeries.expand K 3 (LaurentSeries.contract 3 S 0)

theorem alphaPart_def (S : K⸨X⸩) : alphaPart S =
    single (1 : ℤ) 1 * LaurentSeries.expand K 3 (LaurentSeries.contract 3 S 1) := by rfl
theorem betaPart_def (S : K⸨X⸩) : betaPart S =
    single (2 : ℤ) 1 * LaurentSeries.expand K 3 (LaurentSeries.contract 3 S 2) := by rfl
theorem gammaPart_def (S : K⸨X⸩) : gammaPart S =
    LaurentSeries.expand K 3 (LaurentSeries.contract 3 S 0) := by rfl

private lemma coeff_single_mul_expand_contract (S : K⸨X⸩) (r : Fin ((3 : ℕ+) : ℕ)) (n : ℤ) :
    (single (r : ℤ) 1 * LaurentSeries.expand K 3 (LaurentSeries.contract 3 S r)).coeff n =
      if n % 3 = r then S.coeff n else 0 := by
  rw [coeff_single_mul, one_mul]; split_ifs with hn
  · rw [show n - r = ((3 : ℕ+) : ℤ) * ((n - r) / 3) from by
        simp only [PNat.val_ofNat, Nat.cast_ofNat]; omega,
      LaurentSeries.coeff_expand_mul, LaurentSeries.coeff_contract]
    congr 1; simp only [PNat.val_ofNat]; omega
  · exact LaurentSeries.coeff_expand_of_not_dvd 3 _
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; omega)

@[simp] theorem coeff_alphaPart (S : K⸨X⸩) (n : ℤ) :
    (alphaPart S).coeff n = if n % 3 = 1 then S.coeff n else 0 :=
  coeff_single_mul_expand_contract S 1 n
@[simp] theorem coeff_betaPart (S : K⸨X⸩) (n : ℤ) :
    (betaPart S).coeff n = if n % 3 = 2 then S.coeff n else 0 :=
  coeff_single_mul_expand_contract S 2 n
@[simp] theorem coeff_gammaPart (S : K⸨X⸩) (n : ℤ) :
    (gammaPart S).coeff n = if n % 3 = 0 then S.coeff n else 0 := by
  have h := coeff_single_mul_expand_contract S 0 n
  rw [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero,
    ← HahnSeries.C_apply, HahnSeries.C_one, one_mul] at h
  exact h

@[simp] theorem alphaPart_zero : alphaPart (0 : K⸨X⸩) = 0 := by ext n; simp
@[simp] theorem betaPart_zero : betaPart (0 : K⸨X⸩) = 0 := by ext n; simp
@[simp] theorem gammaPart_zero : gammaPart (0 : K⸨X⸩) = 0 := by ext n; simp
theorem alphaPart_add (S T : K⸨X⸩) : alphaPart (S + T) = alphaPart S + alphaPart T := by
  ext n; simp only [HahnSeries.coeff_add, coeff_alphaPart]; split_ifs <;> ring
theorem betaPart_add (S T : K⸨X⸩) : betaPart (S + T) = betaPart S + betaPart T := by
  ext n; simp only [HahnSeries.coeff_add, coeff_betaPart]; split_ifs <;> ring
theorem gammaPart_add (S T : K⸨X⸩) : gammaPart (S + T) = gammaPart S + gammaPart T := by
  ext n; simp only [HahnSeries.coeff_add, coeff_gammaPart]; split_ifs <;> ring

/-- Decomposition `\label{split1}`: `S = alphaPart S + betaPart S + gammaPart S`. -/
theorem alphaPart_add_betaPart_add_gammaPart (S : K⸨X⸩) :
    alphaPart S + betaPart S + gammaPart S = S := by
  ext n; simp only [HahnSeries.coeff_add, coeff_alphaPart, coeff_betaPart, coeff_gammaPart]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> simp [h]

section CharThreeSplitting

variable [CharP K 3]

theorem alphaPart_mem_V1 (S : K⸨X⸩) : alphaPart S ∈ subspaceV1 K :=
  (mem_subspaceV1_iff_coeff _).mpr fun n hn ↦ by simp [hn]
theorem betaPart_mem_V2 (S : K⸨X⸩) : betaPart S ∈ subspaceV2 K :=
  (mem_subspaceV2_iff_coeff _).mpr fun n hn ↦ by simp [hn]
theorem gammaPart_mem_V0 (S : K⸨X⸩) : gammaPart S ∈ subspaceV0 K :=
  (mem_subspaceV0_iff_coeff _).mpr fun n hn ↦ by
    rw [coeff_gammaPart, ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hn]

/-- Uniqueness of the direct-sum decomposition `\label{split}`. -/
theorem eq_parts_of_add_eq {α β γ S : K⸨X⸩}
    (hα : α ∈ subspaceV1 K) (hβ : β ∈ subspaceV2 K) (hγ : γ ∈ subspaceV0 K)
    (hsum : α + β + γ = S) : α = alphaPart S ∧ β = betaPart S ∧ γ = gammaPart S := by
  rw [mem_subspaceV1_iff_coeff] at hα; rw [mem_subspaceV2_iff_coeff] at hβ
  rw [mem_subspaceV0_iff_coeff] at hγ; rw [← hsum]
  refine ⟨?_, ?_, ?_⟩ <;> ext n <;>
    simp only [coeff_alphaPart, coeff_betaPart, coeff_gammaPart, HahnSeries.coeff_add] <;>
    split_ifs with h
  · rw [hβ n (by omega), hγ n (by omega), add_zero, add_zero]
  · exact hα n h
  · rw [hα n (by omega), hγ n (by omega), zero_add, add_zero]
  · exact hβ n h
  · rw [hα n (by omega), hβ n (by omega), zero_add, zero_add]
  · exact hγ n (by omega)

@[simp] theorem alphaPart_eq_self_of_mem_V1 {S : K⸨X⸩} (hS : S ∈ subspaceV1 K) :
    alphaPart S = S := (eq_parts_of_add_eq hS (zero_mem _) (zero_mem _) (by simp)).1.symm
@[simp] theorem betaPart_eq_self_of_mem_V2 {S : K⸨X⸩} (hS : S ∈ subspaceV2 K) :
    betaPart S = S := (eq_parts_of_add_eq (zero_mem _) hS (zero_mem _) (by simp)).2.1.symm
@[simp] theorem gammaPart_eq_self_of_mem_V0 {S : K⸨X⸩} (hS : S ∈ subspaceV0 K) :
    gammaPart S = S := (eq_parts_of_add_eq (zero_mem _) (zero_mem _) hS (by simp)).2.2.symm

theorem disjoint_subspaceV1_subspaceV2 : Disjoint (subspaceV1 K) (subspaceV2 K) := by
  rw [Submodule.disjoint_def]; intro x hx1 hx2
  rw [mem_subspaceV1_iff_coeff] at hx1; rw [mem_subspaceV2_iff_coeff] at hx2; ext n
  by_cases hn : n % 3 = 1; exacts [hx2 n (by omega), hx1 n hn]

theorem disjoint_subspaceV1_sup_subspaceV2_subspaceV0 :
    Disjoint (subspaceV1 K ⊔ subspaceV2 K) (subspaceV0 K) := by
  rw [Submodule.disjoint_def]; intro x hx12 hx0
  rw [Submodule.mem_sup] at hx12; rcases hx12 with ⟨a, ha, b, hb, rfl⟩
  have h0 := eq_parts_of_add_eq ha hb (Submodule.neg_mem _ hx0) (add_neg_cancel (a + b))
  rw [h0.1, h0.2.1, alphaPart_zero, betaPart_zero, add_zero]

theorem subspaceV1_sup_subspaceV2_sup_subspaceV0 :
    subspaceV1 K ⊔ subspaceV2 K ⊔ subspaceV0 K = ⊤ :=
  eq_top_iff.mpr fun S _ ↦ alphaPart_add_betaPart_add_gammaPart S ▸ Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left (alphaPart_mem_V1 S)))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (betaPart_mem_V2 S))))
    (Submodule.mem_sup_right (gammaPart_mem_V0 S))

/-- Explicit relation `X * S' = alphaPart S - betaPart S`. -/
theorem single_one_mul_derivative_eq (S : K⸨X⸩) :
    single (1 : ℤ) 1 * LaurentSeries.derivative K S = alphaPart S - betaPart S := by
  have h1 := (mem_subspaceV1_iff (alphaPart S)).mp (alphaPart_mem_V1 S)
  have h2 := (mem_subspaceV2_iff (betaPart S)).mp (betaPart_mem_V2 S)
  have h0 := (mem_subspaceV0_iff (gammaPart S)).mp (gammaPart_mem_V0 S)
  conv_lhs => rw [← alphaPart_add_betaPart_add_gammaPart S]
  rw [map_add, map_add, h1, h2, h0, add_zero, mul_add, mul_neg,
    ← mul_assoc, ← mul_assoc, single_mul_single, one_mul, add_neg_cancel,
    ← HahnSeries.C_apply, HahnSeries.C_one, one_mul]; ring

/-- Explicit relation `X² * S'' = -betaPart S`. -/
theorem single_two_mul_derivative_derivative_eq (S : K⸨X⸩) :
    single (2 : ℤ) 1 * LaurentSeries.derivative K (LaurentSeries.derivative K S) =
      -betaPart S := by
  have h1 := derivative_derivative_eq_zero_of_mem_V1 (alphaPart_mem_V1 S)
  have h2 := derivative_derivative_eq_of_mem_V2 (betaPart_mem_V2 S)
  have h0 := (mem_subspaceV0_iff (gammaPart S)).mp (gammaPart_mem_V0 S)
  conv_lhs => rw [← alphaPart_add_betaPart_add_gammaPart S]
  simp only [map_add, h0, add_zero, h1, h2, zero_add, mul_neg, ← mul_assoc,
    single_mul_single, one_mul, add_neg_cancel, ← HahnSeries.C_apply, HahnSeries.C_one]

/-- Formula `\label{split2}` (1): `α = X S' - X² S''`. -/
theorem alphaPart_eq_deriv (S : K⸨X⸩) :
    alphaPart S = single (1 : ℤ) 1 * LaurentSeries.derivative K S -
      single (2 : ℤ) 1 * LaurentSeries.derivative K (LaurentSeries.derivative K S) := by
  rw [single_one_mul_derivative_eq, single_two_mul_derivative_derivative_eq]; ring

/-- Formula `\label{split2}` (2): `β = -X² S''`. -/
theorem betaPart_eq_deriv (S : K⸨X⸩) : betaPart S =
    -(single (2 : ℤ) 1 * LaurentSeries.derivative K (LaurentSeries.derivative K S)) := by
  rw [single_two_mul_derivative_derivative_eq, neg_neg]

/-- Formula `\label{split2}` (3): `γ = S - X S' - X² S''`. -/
theorem gammaPart_eq_deriv (S : K⸨X⸩) :
    gammaPart S = S - single (1 : ℤ) 1 * LaurentSeries.derivative K S -
      single (2 : ℤ) 1 * LaurentSeries.derivative K (LaurentSeries.derivative K S) := by
  have hsum := alphaPart_add_betaPart_add_gammaPart S
  rw [single_one_mul_derivative_eq, single_two_mul_derivative_derivative_eq]
  linear_combination hsum - betaPart S * three_laurent_eq_zero (K := K)

/-- A Laurent series `S ∈ K((X))` is rational in `K(X)` iff its `α`, `β`, `γ` parts are. -/
theorem isRational_iff_parts_rational (S : K⸨X⸩) :
    S ∈ Set.range (algebraMap (RatFunc K) K⸨X⸩) ↔
      alphaPart S ∈ Set.range (algebraMap (RatFunc K) K⸨X⸩) ∧
      betaPart S ∈ Set.range (algebraMap (RatFunc K) K⸨X⸩) ∧
      gammaPart S ∈ Set.range (algebraMap (RatFunc K) K⸨X⸩) := by
  refine ⟨?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨g, hg⟩⟩ ↦ ⟨a + b + g, by
    rw [map_add, map_add, ha, hb, hg, alphaPart_add_betaPart_add_gammaPart]⟩⟩
  rintro ⟨f, rfl⟩
  have hx1 : algebraMap (RatFunc K) K⸨X⸩ RatFunc.X = single (1 : ℤ) 1 := RatFunc.coe_X
  have hx2 : algebraMap (RatFunc K) K⸨X⸩ (RatFunc.X ^ 2) = single (2 : ℤ) 1 := by
    rw [map_pow, hx1, pow_two, single_mul_single, one_mul]; rfl
  have hd1 := coe_ratFunc_deriv f; have hd2 := coe_ratFunc_deriv (RatFunc.deriv f)
  refine ⟨⟨RatFunc.X * RatFunc.deriv f - RatFunc.X ^ 2 * RatFunc.deriv (RatFunc.deriv f), by
      rw [alphaPart_eq_deriv, map_sub, map_mul, map_mul, hx1, hx2, hd1, hd2, ← hd1]⟩,
    ⟨-(RatFunc.X ^ 2 * RatFunc.deriv (RatFunc.deriv f)), by
      rw [betaPart_eq_deriv, map_neg, map_mul, hx2, hd2, ← hd1]⟩,
    ⟨f - RatFunc.X * RatFunc.deriv f - RatFunc.X ^ 2 * RatFunc.deriv (RatFunc.deriv f), by
      rw [gammaPart_eq_deriv, map_sub, map_sub, map_mul, map_mul, hx1, hx2, hd1, hd2, ← hd1]⟩⟩

end CharThreeSplitting

end Splitting

section PowerSeriesPredicate

variable {K : Type*} [Field K]

/-- Predicate expressing `S ∈ K[[X]]` (all negative-exponent coefficients vanish). -/
def IsPowerSeries (S : K⸨X⸩) : Prop := ∀ n : ℤ, n < 0 → S.coeff n = 0

theorem isPowerSeries_def (S : K⸨X⸩) :
    IsPowerSeries S = (∀ n : ℤ, n < 0 → S.coeff n = 0) := (rfl)
@[simp] theorem isPowerSeries_iff (S : K⸨X⸩) :
    IsPowerSeries S ↔ ∀ n : ℤ, n < 0 → S.coeff n = 0 := Iff.rfl
theorem isPowerSeries_iff_mem_range_ofPowerSeries (S : K⸨X⸩) :
    IsPowerSeries S ↔ S ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) :=
  (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff (f := S)).symm

theorem isPowerSeries_zero : IsPowerSeries (0 : K⸨X⸩) := fun _ _ ↦ rfl
theorem isPowerSeries_one : IsPowerSeries (1 : K⸨X⸩) :=
  fun _ hn ↦ coeff_single_of_ne (by omega)
theorem isPowerSeries_C (c : K) : IsPowerSeries (HahnSeries.C c : K⸨X⸩) :=
  fun _ hn ↦ by rw [HahnSeries.C_apply]; exact coeff_single_of_ne (by omega)
theorem isPowerSeries_coe_powerSeries (g : K⟦X⟧) : IsPowerSeries (g : K⸨X⸩) :=
  fun _ hn ↦ by rw [PowerSeries.coeff_coe]; split_ifs; rfl
theorem isPowerSeries_single_of_nonneg {m : ℤ} (hm : 0 ≤ m) (c : K) :
    IsPowerSeries (single m c) := fun _ hn ↦ coeff_single_of_ne (by omega)
theorem isPowerSeries_add {S T : K⸨X⸩} (hS : IsPowerSeries S) (hT : IsPowerSeries T) :
    IsPowerSeries (S + T) := fun n hn ↦ by rw [HahnSeries.coeff_add, hS n hn, hT n hn, add_zero]
theorem isPowerSeries_neg {S : K⸨X⸩} (hS : IsPowerSeries S) :
    IsPowerSeries (-S) := fun n hn ↦ by rw [HahnSeries.coeff_neg, hS n hn, neg_zero]
theorem isPowerSeries_sub {S T : K⸨X⸩} (hS : IsPowerSeries S) (hT : IsPowerSeries T) :
    IsPowerSeries (S - T) := by
  rw [sub_eq_add_neg]; exact isPowerSeries_add hS (isPowerSeries_neg hT)
theorem isPowerSeries_smul (c : K) {S : K⸨X⸩} (hS : IsPowerSeries S) :
    IsPowerSeries (c • S) := fun n hn ↦ by rw [HahnSeries.coeff_smul, hS n hn, smul_zero]
theorem isPowerSeries_mul {S T : K⸨X⸩} (hS : IsPowerSeries S) (hT : IsPowerSeries T) :
    IsPowerSeries (S * T) := by
  rcases (isPowerSeries_iff_mem_range_ofPowerSeries S).mp hS with ⟨s, rfl⟩
  rcases (isPowerSeries_iff_mem_range_ofPowerSeries T).mp hT with ⟨t, rfl⟩
  rw [← PowerSeries.coe_mul]; exact isPowerSeries_coe_powerSeries (s * t)
theorem isPowerSeries_pow {S : K⸨X⸩} (hS : IsPowerSeries S) (m : ℕ) : IsPowerSeries (S ^ m) :=
  Nat.rec (by simpa using isPowerSeries_one (K := K))
    (fun _ ih ↦ by rw [pow_succ]; exact isPowerSeries_mul ih hS) m

theorem IsPowerSeries.isInPoleOneSubmodule {S : K⸨X⸩} (hS : IsPowerSeries S) :
    IsInPoleOneSubmodule S := (isInPoleOneSubmodule_iff S).mpr fun n hn ↦ hS n (by omega)
theorem isPowerSeriesTriple_iff_isPowerSeries (α β γ : K⸨X⸩) :
    IsPowerSeriesTriple α β γ ↔ IsPowerSeries α ∧ IsPowerSeries β ∧ IsPowerSeries γ := by
  simp only [isPowerSeriesTriple_iff, isPowerSeries_iff]

theorem alphaPart_coeff_le_zero_of_isPowerSeries {S : K⸨X⸩} (hS : IsPowerSeries S)
    {n : ℤ} (hn : n ≤ 0) : (alphaPart S).coeff n = 0 := by
  rw [coeff_alphaPart]; split_ifs <;> [exact hS n (by omega); rfl]
theorem betaPart_coeff_le_one_of_isPowerSeries {S : K⸨X⸩} (hS : IsPowerSeries S)
    {n : ℤ} (hn : n ≤ 1) : (betaPart S).coeff n = 0 := by
  rw [coeff_betaPart]; split_ifs <;> [exact hS n (by omega); rfl]
theorem isPowerSeries_alphaPart {S : K⸨X⸩} (hS : IsPowerSeries S) :
    IsPowerSeries (alphaPart S) :=
  fun _ hn ↦ alphaPart_coeff_le_zero_of_isPowerSeries hS (by omega)
theorem isPowerSeries_betaPart {S : K⸨X⸩} (hS : IsPowerSeries S) :
    IsPowerSeries (betaPart S) := fun _ hn ↦ betaPart_coeff_le_one_of_isPowerSeries hS (by omega)
theorem isPowerSeries_gammaPart {S : K⸨X⸩} (hS : IsPowerSeries S) :
    IsPowerSeries (gammaPart S) := fun n hn ↦ by
  rw [coeff_gammaPart]; split_ifs <;> [exact hS n hn; rfl]
theorem isPowerSeries_alphaPart_of_isInPoleOneSubmodule {S : K⸨X⸩}
    (hS : IsInPoleOneSubmodule S) : IsPowerSeries (alphaPart S) := fun n hn ↦ by
  rw [coeff_alphaPart]; split_ifs <;> [exact (isInPoleOneSubmodule_iff S).mp hS n (by omega); rfl]
theorem isPowerSeries_gammaPart_of_isInPoleOneSubmodule {S : K⸨X⸩}
    (hS : IsInPoleOneSubmodule S) : IsPowerSeries (gammaPart S) := fun n hn ↦ by
  rw [coeff_gammaPart]; split_ifs <;> [exact (isInPoleOneSubmodule_iff S).mp hS n (by omega); rfl]
theorem isInPoleOneSubmodule_betaPart {S : K⸨X⸩}
    (hS : IsInPoleOneSubmodule S) : IsInPoleOneSubmodule (betaPart S) :=
  (isInPoleOneSubmodule_iff _).mpr fun n hn ↦ by
    rw [coeff_betaPart]; split_ifs <;> [exact (isInPoleOneSubmodule_iff S).mp hS n hn; rfl]

end PowerSeriesPredicate

section DetGamma

variable {K : Type*} [Field K]

private noncomputable def detgammaCoeff (A : K) (ψ : K⸨X⸩) (c₀ : K) (n : ℕ) : K :=
  if n = 0 then c₀
  else if 3 ∣ n then A⁻¹ * (ψ.coeff (3 * (n : ℤ)) - (detgammaCoeff A ψ c₀ (n / 3)) ^ 3)
  else A⁻¹ * ψ.coeff (3 * (n : ℤ))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by omega)

/-- Explicit recursive power series in `V₀ ∩ K[[X]]` solving `γ^3 + A γ = ψ` given `c₀` with
`c₀^3 + A c₀ = ψ.coeff 0`. -/
noncomputable def detgammaSeries (A : K) (ψ : K⸨X⸩) (c₀ : K) : K⸨X⸩ :=
  LaurentSeries.expand K 3 ((PowerSeries.mk (detgammaCoeff A ψ c₀) : K⟦X⟧) : K⸨X⸩)

@[simp] theorem detgammaSeries_coeff_zero (A : K) (ψ : K⸨X⸩) (c₀ : K) :
    (detgammaSeries A ψ c₀).coeff 0 = c₀ := by
  rw [detgammaSeries, show (0 : ℤ) = ((3 : ℕ+) : ℤ) * ((0 : ℕ) : ℤ) from rfl,
    LaurentSeries.coeff_expand_mul, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk,
    detgammaCoeff]; simp

theorem detgammaSeries_isPowerSeries (A : K) (ψ : K⸨X⸩) (c₀ : K) :
    IsPowerSeries (detgammaSeries A ψ c₀) := fun k hk ↦ by
  rw [detgammaSeries, LaurentSeries.expand_coe, PowerSeries.coeff_coe]; split_ifs; rfl

section CharThreeDetGamma

variable [CharP K 3]

theorem detgammaSeries_mem_V0 (A : K) (ψ : K⸨X⸩) (c₀ : K) :
    detgammaSeries A ψ c₀ ∈ subspaceV0 K :=
  (mem_subspaceV0_iff_coeff _).mpr fun k hk ↦
    LaurentSeries.coeff_expand_of_not_dvd 3 _ (by simpa using hk)

/-- `detgammaSeries A ψ c₀` solves `γ^3 + A γ = ψ` when `A ≠ 0`, `ψ ∈ V₀ ∩ K[[X]]`, and
`c₀^3 + A c₀ = ψ.coeff 0`. -/
theorem detgammaSeries_eq {A : K} (hA : A ≠ 0) {ψ : K⸨X⸩}
    (hψV0 : ψ ∈ subspaceV0 K) (hψPS : IsPowerSeries ψ)
    {c₀ : K} (hc₀ : c₀ ^ 3 + A * c₀ = ψ.coeff 0) :
    detgammaSeries A ψ c₀ ^ 3 + HahnSeries.C A * detgammaSeries A ψ c₀ = ψ := by
  set γ := detgammaSeries A ψ c₀
  have hmul3 (n : ℕ) : γ.coeff (3 * (n : ℤ)) = detgammaCoeff A ψ c₀ n := by
    rw [show γ = detgammaSeries A ψ c₀ from rfl, detgammaSeries,
      show 3 * (n : ℤ) = ((3 : ℕ+) : ℤ) * (n : ℤ) from rfl,
      LaurentSeries.coeff_expand_mul, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
  ext k; rw [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hk0 : k < 0
  · rw [(isPowerSeries_pow (detgammaSeries_isPowerSeries A ψ c₀) 3) k hk0,
      detgammaSeries_isPowerSeries A ψ c₀ k hk0, hψPS k hk0, mul_zero, add_zero]
  · by_cases hkdvd : (3 : ℤ) ∣ k
    · rcases hkdvd with ⟨m, rfl⟩
      obtain ⟨n, hn_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
      rw [hn_eq, coeff_pow_three_mul_three, hmul3 n]
      by_cases hn0 : n = 0
      · rw [hn0, Nat.cast_zero, mul_zero, detgammaSeries_coeff_zero]; simpa [detgammaCoeff]
      · by_cases hn3 : 3 ∣ n
        · rcases hn3 with ⟨ℓ, rfl⟩
          have hrec : detgammaCoeff A ψ c₀ (3 * ℓ) =
              A⁻¹ * (ψ.coeff (9 * (ℓ : ℤ)) - (detgammaCoeff A ψ c₀ ℓ) ^ 3) := by
            conv_lhs => rw [detgammaCoeff]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ℓ, rfl⟩ h),
              Nat.mul_div_right _ (by omega)]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring_nf
          rw [Nat.cast_mul, Nat.cast_ofNat, hmul3 ℓ, hrec, mul_inv_cancel_left₀ hA,
            show 3 * (3 * (ℓ : ℤ)) = 9 * (ℓ : ℤ) from by omega]; ring
        · have hγn := (mem_subspaceV0_iff_coeff γ).mp (detgammaSeries_mem_V0 A ψ c₀) n (by omega)
          have hrec : detgammaCoeff A ψ c₀ n = A⁻¹ * ψ.coeff (3 * (n : ℤ)) := by
            conv_lhs => rw [detgammaCoeff]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          rw [hγn, zero_pow three_ne_zero, zero_add, hrec, mul_inv_cancel_left₀ hA]
    · rw [coeff_pow_three_of_not_dvd γ hkdvd,
        (mem_subspaceV0_iff_coeff γ).mp (detgammaSeries_mem_V0 A ψ c₀) k hkdvd,
        (mem_subspaceV0_iff_coeff ψ).mp hψV0 k hkdvd, mul_zero, add_zero]

/-- Lemma `\label{detgamma}` (existence). -/
theorem detgamma_exists_iff {A : K} (hA : A ≠ 0) {ψ : K⸨X⸩}
    (hψV0 : ψ ∈ subspaceV0 K) (hψPS : IsPowerSeries ψ) :
    (∃ γ : K⸨X⸩, γ ∈ subspaceV0 K ∧ IsPowerSeries γ ∧
        γ ^ 3 + HahnSeries.C A * γ = ψ) ↔ ∃ c₀ : K, c₀ ^ 3 + A * c₀ = ψ.coeff 0 := by
  refine ⟨fun ⟨γ, _, _, hγeq⟩ ↦ ⟨γ.coeff 0, ?_⟩, fun ⟨c₀, hc₀⟩ ↦
    ⟨detgammaSeries A ψ c₀, detgammaSeries_mem_V0 A ψ c₀, detgammaSeries_isPowerSeries A ψ c₀,
      detgammaSeries_eq hA hψV0 hψPS hc₀⟩⟩
  have h0 := congrArg (fun f : K⸨X⸩ ↦ f.coeff (3 * 0)) hγeq
  rw [HahnSeries.coeff_add, coeff_pow_three_mul_three] at h0; simpa using h0

/-- Lemma `\label{detgamma}` (uniqueness): solutions differ by a root `d ∈ K` of
`d^3 + A d = 0`. -/
theorem detgamma_unique {A : K} (hA : A ≠ 0) {ψ γ₁ γ₂ : K⸨X⸩}
    (h1V0 : γ₁ ∈ subspaceV0 K) (h1PS : IsPowerSeries γ₁)
    (h1eq : γ₁ ^ 3 + HahnSeries.C A * γ₁ = ψ)
    (h2V0 : γ₂ ∈ subspaceV0 K) (h2PS : IsPowerSeries γ₂)
    (h2eq : γ₂ ^ 3 + HahnSeries.C A * γ₂ = ψ) :
    ∃ d : K, d ^ 3 + A * d = 0 ∧ γ₁ - γ₂ = HahnSeries.C d := by
  set δ := γ₁ - γ₂
  have hδV0 := Submodule.sub_mem _ h1V0 h2V0; have hδPS := isPowerSeries_sub h1PS h2PS
  have hδeq : δ ^ 3 + HahnSeries.C A * δ = 0 := by
    have hsub3 : (γ₁ - γ₂) ^ 3 = γ₁ ^ 3 - γ₂ ^ 3 :=
      by linear_combination (γ₁ * γ₂ ^ 2 - γ₁ ^ 2 * γ₂) * three_laurent_eq_zero (K := K)
    change (γ₁ - γ₂) ^ 3 + HahnSeries.C A * (γ₁ - γ₂) = 0
    rw [hsub3, mul_sub]; linear_combination h1eq - h2eq
  refine ⟨δ.coeff 0, by
    have h0 := congrArg (fun f : K⸨X⸩ ↦ f.coeff (3 * 0)) hδeq
    rw [HahnSeries.coeff_add, coeff_pow_three_mul_three] at h0; simpa using h0, ?_⟩
  have hvanish : ∀ n : ℕ, n ≠ 0 → δ.coeff n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with | _ n ih =>
      intro hn0; by_cases hn3 : 3 ∣ n
      · rcases hn3 with ⟨ℓ, rfl⟩
        have h3ℓ := congrArg (fun f : K⸨X⸩ ↦ f.coeff (3 * (ℓ : ℤ))) hδeq
        rw [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
          coeff_pow_three_mul_three, ih ℓ (by omega) (by omega), zero_pow three_ne_zero, zero_add,
          HahnSeries.coeff_zero] at h3ℓ
        simpa using (mul_eq_zero.mp h3ℓ).resolve_left hA
      · exact (mem_subspaceV0_iff_coeff δ).mp hδV0 n (by omega)
  ext k; rw [HahnSeries.C_apply, HahnSeries.coeff_single]; split_ifs with hk0
  · subst hk0; rfl
  · by_cases hkneg : k < 0
    · exact hδPS k hkneg
    · simpa [Int.natAbs_of_nonneg (by omega : 0 ≤ k)] using hvanish k.natAbs (by omega)

theorem detgamma_unique_of_coeff_zero_eq {A : K} (hA : A ≠ 0) {ψ γ₁ γ₂ : K⸨X⸩}
    (h1V0 : γ₁ ∈ subspaceV0 K) (h1PS : IsPowerSeries γ₁)
    (h1eq : γ₁ ^ 3 + HahnSeries.C A * γ₁ = ψ)
    (h2V0 : γ₂ ∈ subspaceV0 K) (h2PS : IsPowerSeries γ₂)
    (h2eq : γ₂ ^ 3 + HahnSeries.C A * γ₂ = ψ)
    (hc₀ : γ₁.coeff 0 = γ₂.coeff 0) : γ₁ = γ₂ := by
  obtain ⟨d, _, hd⟩ := detgamma_unique hA h1V0 h1PS h1eq h2V0 h2PS h2eq
  have hd0 : d = 0 := by
    simpa [hc₀, HahnSeries.C_apply] using (congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) hd).symm
  rw [hd0, map_zero] at hd; exact sub_eq_zero.mp hd

end CharThreeDetGamma

end DetGamma

section Remarks

private def remark1Coeff (K : Type*) [Field K] (n : ℕ) : K :=
  if n = 0 then 0 else if n = 3 then 1 else if 3 ∣ n then -remark1Coeff K (n / 3) else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- The series `∑_{i ≥ 1} (-1)^{i-1} X^{3^i}` of Remark 1 (`art_MB.tex` L308). -/
noncomputable def remark1Series (K : Type*) [Field K] : K⸨X⸩ :=
  ((PowerSeries.mk (remark1Coeff K) : K⟦X⟧) : K⸨X⸩)

variable {K : Type*} [Field K]

private lemma remark1Coeff_three_pow {i : ℕ} (hi : 1 ≤ i) :
    remark1Coeff K (3 ^ i) = (-1 : K) ^ (i - 1) := by
  induction i with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · rw [pow_one, remark1Coeff]; norm_num
    · have hge9 : 3 ^ (j + 1) ≥ 9 :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ j + 1))
      conv_lhs => rw [remark1Coeff]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨3 ^ j, by rw [pow_succ']⟩ h),
        show 3 ^ (j + 1) / 3 = 3 ^ j from by rw [pow_succ']; exact Nat.mul_div_right _ (by omega),
        ih (by omega), show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ', neg_one_mul]

private lemma remark1Coeff_ne_zero_imp {n : ℕ} (hn : remark1Coeff K n ≠ 0) :
    ∃ i : ℕ, 1 ≤ i ∧ n = 3 ^ i := by
  induction n using Nat.strong_induction_on with | _ n ih =>
    conv at hn => rw [remark1Coeff]
    split_ifs at hn with h0 h3 hdvd
    exacts [absurd rfl hn, ⟨1, le_rfl, h3⟩,
      let ⟨i, hi, heq⟩ := ih (n / 3) (Nat.div_lt_self (by omega) (by omega))
        (fun h ↦ hn (by simp [h]))
      ⟨i + 1, by omega, by rw [pow_succ', ← heq]; omega⟩, absurd rfl hn]

private lemma remark1Coeff_pow_three (n : ℕ) : (remark1Coeff K n) ^ 3 = remark1Coeff K n := by
  by_cases h0 : remark1Coeff K n = 0
  · simp [h0]
  · obtain ⟨i, hi, rfl⟩ := remark1Coeff_ne_zero_imp h0
    rw [remark1Coeff_three_pow hi, ← pow_mul, mul_comm, pow_mul,
      show (-1 : K) ^ 3 = -1 by norm_num]

private lemma remark1Coeff_three_mul {ℓ : ℕ} (hℓ : 1 < ℓ) :
    remark1Coeff K (3 * ℓ) = -remark1Coeff K ℓ := by
  conv_lhs => rw [remark1Coeff]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ℓ, rfl⟩ h), Nat.mul_div_right _ (by omega)]

theorem coeff_remark1Series_three_pow {i : ℕ} (hi : 1 ≤ i) :
    (remark1Series K).coeff (3 ^ i : ℕ) = (-1 : K) ^ (i - 1) := by
  rw [remark1Series, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk,
    remark1Coeff_three_pow hi]

theorem coeff_remark1Series_eq_zero_of_not_three_pow {n : ℤ}
    (hn : ∀ i : ℕ, 1 ≤ i → n ≠ (3 ^ i : ℕ)) : (remark1Series K).coeff n = 0 := by
  rw [remark1Series, PowerSeries.coeff_coe]; split_ifs with hlt
  · rfl
  · by_contra hne
    obtain ⟨i, hi, heq⟩ := remark1Coeff_ne_zero_imp (by simpa [PowerSeries.coeff_mk] using hne)
    exact hn i hi (by omega)

theorem remark1Series_isPowerSeries : IsPowerSeries (remark1Series K) := by
  rw [remark1Series]; exact isPowerSeries_coe_powerSeries _

theorem remark1Series_mem_V0 [CharP K 3] : remark1Series K ∈ subspaceV0 K := by
  rw [mem_subspaceV0_iff_coeff]; intro n hn
  exact coeff_remark1Series_eq_zero_of_not_three_pow fun i hi heq ↦ hn
    (heq ▸ by exact_mod_cast dvd_pow_self (3 : ℕ) (by omega))

/-- Remark 1 equation: `(remark1Series K)^3 + remark1Series K = X^3` in characteristic 3. -/
theorem remark1Series_equation [CharP K 3] :
    remark1Series K ^ 3 + remark1Series K = single (3 : ℤ) 1 := by
  ext k; rw [HahnSeries.coeff_add, HahnSeries.coeff_single]
  by_cases hk0 : k < 0
  · rw [(isPowerSeries_pow remark1Series_isPowerSeries 3) k hk0,
      remark1Series_isPowerSeries k hk0, add_zero]; split_ifs <;> [omega; rfl]
  · by_cases hk3 : (3 : ℤ) ∣ k
    · rcases hk3 with ⟨m, rfl⟩
      obtain ⟨ℓ, hm_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
      rw [hm_eq, coeff_pow_three_mul_three]
      have hc (a : ℕ) : (remark1Series K).coeff (a : ℤ) = remark1Coeff K a := by
        rw [remark1Series, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
      rcases lt_trichotomy ℓ 1 with hℓ0 | rfl | hℓgt
      · rw [show ℓ = 0 by omega, Nat.cast_zero, mul_zero,
          show (remark1Series K).coeff 0 = 0 by simpa [remark1Coeff] using hc 0]; norm_num
      · rw [Nat.cast_one, mul_one,
          show (remark1Series K).coeff 1 = 0 by simpa [remark1Coeff] using hc 1,
          show (remark1Series K).coeff 3 = 1 by simpa [remark1Coeff] using hc 3]; norm_num
      · rw [show 3 * (ℓ : ℤ) = ((3 * ℓ : ℕ) : ℤ) from by omega, hc ℓ, hc (3 * ℓ),
          remark1Coeff_three_mul hℓgt, remark1Coeff_pow_three, add_neg_cancel]
        split_ifs <;> [omega; rfl]
    · rw [coeff_pow_three_of_not_dvd _ hk3,
        (mem_subspaceV0_iff_coeff _).mp remark1Series_mem_V0 k hk3, add_zero]
      split_ifs with heq <;> [exact absurd (by rw [heq]) hk3; rfl]

private lemma coeff_coe_poly_mul (p : K[X]) (γ : K⸨X⸩) (N : ℤ) :
    (((p : K⟦X⟧) : K⸨X⸩) * γ).coeff N =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * γ.coeff (N - j) := by
  have hp : ((p : K⟦X⟧) : K⸨X⸩) =
      ∑ j ∈ Finset.range (p.natDegree + 1), single (j : ℤ) (p.coeff j) := by
    ext k; rw [PowerSeries.coeff_coe, HahnSeries.coeff_sum]; simp_rw [HahnSeries.coeff_single]
    split_ifs with hlt
    · exact (Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> [omega; rfl]).symm
    · rw [Polynomial.coeff_coe]; by_cases hk : k.natAbs < p.natDegree + 1
      · rw [Finset.sum_eq_single k.natAbs (fun b _ hb ↦ by split_ifs <;> [omega; rfl])
          (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]; split_ifs <;> [rfl; omega]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact (Finset.sum_eq_zero fun b hb ↦ by
          rw [Finset.mem_range] at hb; split_ifs <;> [omega; rfl]).symm
  rw [hp, Finset.sum_mul, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_single_mul]

private lemma lt_three_pow : ∀ n : ℕ, n < 3 ^ n
  | 0 => by norm_num
  | k + 1 => by have := lt_three_pow k; rw [pow_succ']; omega

/-- Remark 1 non-rationality: `remark1Series K` is never a rational function in `K(X)`. -/
theorem remark1Series_not_rational :
    remark1Series K ∉ Set.range (algebraMap (RatFunc K) K⸨X⸩) := by
  rintro ⟨r, hr⟩
  have hQne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hcoe (p : K[X]) : algebraMap K[X] K⸨X⸩ p = ((p : K⟦X⟧) : K⸨X⸩) := by
    rw [IsScalarTower.algebraMap_apply K[X] K⟦X⟧ K⸨X⸩]; rfl
  have hden0 : ((r.denom : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
    rw [← hcoe]; exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] K⸨X⸩)).mpr hQne
  have hrdiv : ((r.denom : K⟦X⟧) : K⸨X⸩) * remark1Series K = ((r.num : K⟦X⟧) : K⸨X⸩) := by
    have hr1 : algebraMap (RatFunc K) K⸨X⸩ r =
        ((r.num : K⟦X⟧) : K⸨X⸩) / ((r.denom : K⟦X⟧) : K⸨X⸩) := by
      conv_lhs => rw [← RatFunc.num_div_denom r]; rw [RatFunc.algebraMap_apply_div, hcoe, hcoe]
    rw [← hr, hr1, mul_div_cancel₀ _ hden0]
  set d := r.denom.natTrailingDegree; set m := max r.num.natDegree r.denom.natDegree + 2
  set N : ℕ := 3 ^ m + d; have hm1 : 1 ≤ m := by omega
  have hN_num : (((r.num : K⟦X⟧) : K⸨X⸩)).coeff (N : ℤ) = 0 := by
    rw [LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := lt_three_pow m; omega)
  have hcoeffN := congrArg (fun f : K⸨X⸩ ↦ f.coeff (N : ℤ)) hrdiv
  rw [hN_num, coeff_coe_poly_mul] at hcoeffN
  have hd_mem : d ∈ Finset.range (r.denom.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le r.denom.natTrailingDegree_le_natDegree)
  have hsingle : (∑ j ∈ Finset.range (r.denom.natDegree + 1),
      r.denom.coeff j * (remark1Series K).coeff ((N : ℤ) - j)) =
      r.denom.coeff d * (remark1Series K).coeff (3 ^ m : ℕ) := by
    rw [Finset.sum_eq_single d (fun j hj hjd ↦ ?_) (fun h ↦ absurd hd_mem h)]; · congr 2; omega
    · rw [Finset.mem_range] at hj; rcases lt_or_gt_of_ne hjd with hlt | hgt
      · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_mul]
      · refine mul_eq_zero_of_right _
          (coeff_remark1Series_eq_zero_of_not_three_pow fun i _ heq ↦ ?_)
        have hDlt := lt_three_pow (m - 1)
        have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm1]
        rcases le_or_gt i (m - 1) with hi | hi
        · have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) hi; omega
        · have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) (by omega : m ≤ i); omega
  rw [hsingle, coeff_remark1Series_three_pow hm1] at hcoeffN
  have hlead : r.denom.coeff d ≠ 0 := by
    rw [← Polynomial.trailingCoeff]; exact Polynomial.trailingCoeff_ne_zero.mpr hQne
  exact mul_ne_zero hlead (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcoeffN

/-- Remark 2: in characteristic 3, `γ^3 + γ = X^{-3}` has no solution in `K((X))`. -/
theorem remark2_no_laurent_sol [CharP K 3] :
    ¬ ∃ γ : K⸨X⸩, γ ^ 3 + γ = single (-3 : ℤ) 1 := by
  rintro ⟨γ, hγ⟩
  have hγ0 : γ ≠ 0 := by rintro rfl; simpa using congrArg (fun f : K⸨X⸩ ↦ f.coeff (-3)) hγ
  have hlead : γ.coeff γ.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hγ0
  rcases lt_trichotomy γ.order (-1) with hlt | heq | hgt
  · have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff (3 * γ.order)) hγ
    rw [HahnSeries.coeff_add, coeff_pow_three_mul_three,
      HahnSeries.coeff_eq_zero_of_lt_order (by omega : 3 * γ.order < γ.order), add_zero,
      coeff_single_of_ne (by omega)] at hc; exact pow_ne_zero 3 hlead hc
  · have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff (-1)) hγ
    rw [HahnSeries.coeff_add, coeff_pow_three_of_not_dvd γ (by omega), zero_add,
      coeff_single_of_ne (by omega)] at hc; exact hlead (heq ▸ hc)
  · have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff (-3)) hγ
    rw [HahnSeries.coeff_add] at hc
    conv_lhs at hc =>
      lhs; rw [show (-3 : ℤ) = 3 * (-1) from rfl, coeff_pow_three_mul_three,
        HahnSeries.coeff_eq_zero_of_lt_order hgt, zero_pow three_ne_zero]
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega : (-3 : ℤ) < γ.order), zero_add,
      HahnSeries.coeff_single_same] at hc; exact zero_ne_one hc

end Remarks

end Papers.arxiv_2509_00427
