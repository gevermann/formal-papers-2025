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

public import Papers.arxiv_2509_00427.LaurentSplitting

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Formal Endomorphisms and the Plane Cubic `E_c`

Formalizes Sections 2, 2.1, 2.2, and 2.3 of `art_MB.tex`: Lemma `wond`, `psiSeries ∈ V₀`, the
equivalence between separable formal endomorphisms and rational points on `E_c` (`B ≠ 0` and
`B = 0`), and the constructive algorithm via `detgammaSeries`.

## Main declarations
- `deriv_eta_eq_sub_div_X`, `planeCubicEq2_iff_formalEq`, `separableFormalEndomorphism_wond`,
  `wondBeta`, `wondAlpha`, `wond_beta_of_alpha`, `wond_alpha_of_beta`: Lemma `wond` & `V₁ ↔ V₂`.
- `psiSeries`, `psiSeries_mem_V0`, `planeCubicEq2_iff_psiSeries`: `ψ`-series and `ψ ∈ V₀`.
- `CompatCondBNeZero`, `space_part_a_forward`, `space_part_a_backward`, `space_part_a_construct`:
  Theorem `space`(a) (`B ≠ 0`) with repaired compatibility `k^3 + A k = c^2 B α_1^2 - B`.
- `CompatC1`–`CompatC4`, `compatC2_iff_branch`, `space_part_b_forward`, `space_part_b_backward`,
  `space_part_b_construct`: Theorem `space`(b) (`B = 0`) on `V₂ ∩ (1 / X) K[[X]]`.
- `AlgorithmCompat`, `algorithmEndomorphism`, `algorithmEndomorphism_spec`,
  `exists_algorithmEndomorphism_of_separableFormalEndomorphism`: Section 2.3 algorithm.

## Source correspondence & formalization notes
- `\label{space}`, Sections 2.1–2.3 (`art_MB.tex` L328–L579).
- `art_MB.tex` L340 & L425 omit `A` and `^2` in `k^3 + A k = c^2 B α_1^2 - B`; L343 writes
  `(1/X) V₂` instead of `V₂ ∩ (1/X) K[[X]]`; L448 omits `β_{-1} = 0`; L453 writes `a_2` for `β_2`.
-/

public section

namespace Papers.arxiv_2509_00427

open HahnSeries LaurentSeries Polynomial
open scoped LaurentSeries PowerSeries RatFunc

section PrivateHelpers
variable {K : Type*} [Field K]

private lemma three_laurent_eq_zero' [CharP K 3] : (3 : K⸨X⸩) = 0 := by
  have h := congrArg (HahnSeries.C (Γ := ℤ)) (CharP.cast_eq_zero K 3)
  rw [map_natCast, map_zero] at h; exact_mod_cast h
private lemma add_pow_three_char_three [CharP K 3] (a b : K⸨X⸩) : (a + b) ^ 3 =
    a ^ 3 + b ^ 3 := by
  linear_combination (a ^ 2 * b + a * b ^ 2) * three_laurent_eq_zero' (K := K)
private lemma single_ne_zero (m : ℤ) {a : K} (ha : a ≠ 0) : single m a ≠ 0 := fun h ↦ by
  have hm := congrArg (fun f : K⸨X⸩ ↦ f.coeff m) h; simp [ha] at hm
private lemma single_one_pow_two : single (1 : ℤ) (1 : K) ^ 2 = single (2 : ℤ) 1 := by simp
private lemma single_one_pow_three : single (1 : ℤ) (1 : K) ^ 3 = single (3 : ℤ) 1 := by simp
private lemma C_mul_single_inv (m : ℤ) {a : K} (ha : a ≠ 0) :
    (HahnSeries.C a * single m (1 : K))⁻¹ = single (-m) a⁻¹ := inv_eq_of_mul_eq_one_right <| by
  rw [mul_assoc, single_mul_single, add_neg_cancel, one_mul, ← HahnSeries.C_apply, ← map_mul,
    mul_inv_cancel₀ ha, map_one]
private lemma coeff_C_mul (a : K) (f : K⸨X⸩) (n : ℤ) : (HahnSeries.C a * f).coeff n =
    a * f.coeff n := by rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
private lemma coeff_pow_three_zero [CharP K 3] (S : K⸨X⸩) :
    (S ^ 3).coeff 0 = (S.coeff 0) ^ 3 := by simpa using coeff_pow_three_mul_three S 0
private lemma derivative_single_one :
    LaurentSeries.derivative K (single (1 : ℤ) (1 : K)) = 1 := by
  ext n; rw [LaurentSeries.coeff_derivative, HahnSeries.coeff_single, HahnSeries.coeff_one]
  split_ifs <;> simp_all
private lemma derivative_C (c : K) : LaurentSeries.derivative K (HahnSeries.C c) = 0 :=
  (mem_subspaceV0_iff _).mp (C_mem_V0 c)
private lemma derivative_C_mul (c : K) (f : K⸨X⸩) : LaurentSeries.derivative K
    (HahnSeries.C c * f) = HahnSeries.C c * LaurentSeries.derivative K f := by
  rw [HahnSeries.C_mul_eq_smul, LinearMap.map_smul, HahnSeries.C_mul_eq_smul]
private lemma derivative_pow_two (f : K⸨X⸩) : LaurentSeries.derivative K (f ^ 2) =
    2 * f * LaurentSeries.derivative K f := by rw [pow_two, LaurentSeries.derivative_mul]; ring
private lemma derivative_pow_three_char_three [CharP K 3] (f : K⸨X⸩) :
    LaurentSeries.derivative K (f ^ 3) = 0 := (mem_subspaceV0_iff _).mp (pow_three_mem_V0 f)
private lemma cubic_poly_isPowerSeries (A B : K) : IsPowerSeries
    (single (1 : ℤ) (1 : K) ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 + HahnSeries.C B) :=
  let hX := isPowerSeries_single_of_nonneg (m := 1) (by omega) (1 : K)
  isPowerSeries_add (isPowerSeries_add (isPowerSeries_pow hX 3)
    (isPowerSeries_mul (isPowerSeries_C A) hX)) (isPowerSeries_C B)
private lemma coeff_nat_mul_ps {f g : K⸨X⸩} (hf : IsPowerSeries f) (hg : IsPowerSeries g)
    (n : ℕ) : (f * g).coeff (n : ℤ) =
      ∑ i ∈ Finset.range (n + 1), f.coeff (i : ℤ) * g.coeff ((n - i : ℕ) : ℤ) := by
  rcases (isPowerSeries_iff_mem_range_ofPowerSeries f).mp hf with ⟨f₀, rfl⟩
  rcases (isPowerSeries_iff_mem_range_ofPowerSeries g).mp hg with ⟨g₀, rfl⟩
  rw [← PowerSeries.coe_mul, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Nat.succ_eq_add_one]
private lemma coeff_zero_mul_ps {f g : K⸨X⸩} (hf : IsPowerSeries f) (hg : IsPowerSeries g) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by simpa using coeff_nat_mul_ps hf hg 0
private lemma coeff_one_mul_ps {f g : K⸨X⸩} (hf : IsPowerSeries f) (hg : IsPowerSeries g) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  simpa [Finset.sum_range_succ] using coeff_nat_mul_ps hf hg 1
private lemma coeff_two_mul_ps {f g : K⸨X⸩} (hf : IsPowerSeries f) (hg : IsPowerSeries g) :
    (f * g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
  simpa [Finset.sum_range_succ, add_assoc] using coeff_nat_mul_ps hf hg 2
private lemma coeff_three_mul_ps {f g : K⸨X⸩} (hf : IsPowerSeries f) (hg : IsPowerSeries g) :
    (f * g).coeff 3 = f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 +
      f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 := by
  simpa [Finset.sum_range_succ, add_assoc] using coeff_nat_mul_ps hf hg 3
private lemma coeff_le_zero_of_V1_ps [CharP K 3] {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K)
    (hαPS : IsPowerSeries α) {n : ℤ} (hn : n ≤ 0) : α.coeff n = 0 :=
  (lt_or_eq_of_le hn).elim ((isPowerSeries_iff α).mp hαPS n)
    (fun h ↦ h ▸ (mem_subspaceV1_iff_coeff α).mp hαV1 0 (by omega))
private lemma coeff_le_one_of_V2_ps [CharP K 3] {β : K⸨X⸩} (hβV2 : β ∈ subspaceV2 K)
    (hβPS : IsPowerSeries β) {n : ℤ} (hn : n ≤ 1) : β.coeff n = 0 :=
  if hneg : n < 0 then (isPowerSeries_iff β).mp hβPS n hneg
  else (mem_subspaceV2_iff_coeff β).mp hβV2 n (by omega)
private lemma sub_div_X_isPowerSeries [CharP K 3] {α β : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K)
    (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K) (hβPS : IsPowerSeries β) :
    IsPowerSeries ((α - β) / single (1 : ℤ) 1) ∧
      ((α - β) / single (1 : ℤ) 1).coeff 0 = α.coeff 1 := by
  refine ⟨(isPowerSeries_iff _).mpr fun n hn ↦ ?_, ?_⟩ <;> simp only [coeff_single_mul,
    div_single_one_eq_single_neg_one_mul, one_mul, HahnSeries.coeff_sub]
  · rw [coeff_le_zero_of_V1_ps hαV1 hαPS (by omega),
      coeff_le_one_of_V2_ps hβV2 hβPS (by omega), sub_zero]
  · rw [coeff_le_one_of_V2_ps hβV2 hβPS (by omega), sub_zero]; rfl
end PrivateHelpers

section Section2_1
variable {K : Type*} [Field K]
section DerivAndWond
variable [CharP K 3]

/-- In characteristic 3, `η' = (alphaPart η - betaPart η) / X`. -/
theorem deriv_eta_eq_sub_div_X (η : K⸨X⸩) :
    LaurentSeries.derivative K η = (alphaPart η - betaPart η) / single (1 : ℤ) 1 := by
  rw [← single_one_mul_derivative_eq η, mul_div_cancel_left₀ _ (single_ne_zero 1 one_ne_zero)]
/-- For `α ∈ V₁`, `β ∈ V₂`, `γ ∈ V₀`, `(α + β + γ)' = (α - β) / X`. -/
theorem deriv_sum_eq_sub_div_X {α β γ : K⸨X⸩}
    (hα : α ∈ subspaceV1 K) (hβ : β ∈ subspaceV2 K) (hγ : γ ∈ subspaceV0 K) :
    LaurentSeries.derivative K (α + β + γ) = (α - β) / single (1 : ℤ) 1 := by
  obtain ⟨h1, h2, _⟩ := eq_parts_of_add_eq hα hβ hγ rfl; rw [deriv_eta_eq_sub_div_X, ← h1, ← h2]
/-- For `α ∈ V₁` and `β ∈ V₂`, `((α - β) / X)' = -(X⁻² * β)`. -/
theorem deriv_sub_div_X {α β : K⸨X⸩} (hα : α ∈ subspaceV1 K) (hβ : β ∈ subspaceV2 K) :
    LaurentSeries.derivative K ((α - β) / single (1 : ℤ) 1) = -(single (-2 : ℤ) 1 * β) := by
  rw [div_single_one_eq_single_neg_one_mul, mul_sub, ← (mem_subspaceV1_iff α).mp hα,
    ← neg_neg (single (-1 : ℤ) 1 * β), ← (mem_subspaceV2_iff β).mp hβ, sub_neg_eq_add, map_add,
    derivative_derivative_eq_zero_of_mem_V1 hα, derivative_derivative_eq_of_mem_V2 hβ, zero_add]
/-- For `α ∈ V₁, β ∈ V₂, γ ∈ V₀`, the second equation of `E_c` is equivalent to `isof`. -/
theorem planeCubicEq2_iff_formalEq (A B c : K) {α β γ : K⸨X⸩}
    (hα : α ∈ subspaceV1 K) (hβ : β ∈ subspaceV2 K) (hγ : γ ∈ subspaceV0 K) :
    (HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 +
        HahnSeries.C B) * ((α - β) / single (1 : ℤ) 1) ^ 2 =
      (α + β + γ) ^ 3 + HahnSeries.C A * (α + β + γ) + HahnSeries.C B) ↔
    (HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 +
        HahnSeries.C B) * (LaurentSeries.derivative K (α + β + γ)) ^ 2 =
      (α + β + γ) ^ 3 + HahnSeries.C A * (α + β + γ) + HahnSeries.C B) := by
  rw [deriv_sum_eq_sub_div_X hα hβ hγ]
/-- General form of Lemma `\label{wond}` for any series `η` with `η' ≠ 0` satisfying `isof`. -/
theorem wond_of_formalEq {A B c : K} {η : K⸨X⸩} (hder : LaurentSeries.derivative K η ≠ 0)
    (heq : HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 +
        HahnSeries.C B) * (LaurentSeries.derivative K η) ^ 2 =
      η ^ 3 + HahnSeries.C A * η + HahnSeries.C B) :
    HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * alphaPart η +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * betaPart η =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2 := by
  set X1 : K⸨X⸩ := single (1 : ℤ) 1; set P : K⸨X⸩ := X1 ^ 3 + HahnSeries.C A * X1 + HahnSeries.C B
  have hP : LaurentSeries.derivative K P = HahnSeries.C A := by
    simp only [P, X1, map_add, derivative_pow_three_char_three, derivative_C_mul,
      derivative_single_one, derivative_C, zero_add, add_zero, mul_one]
  have hd := congrArg (LaurentSeries.derivative K) heq
  rw [LaurentSeries.derivative_mul, LaurentSeries.derivative_mul, derivative_C, zero_mul,
    zero_add, hP, derivative_pow_two, map_add, map_add, derivative_pow_three_char_three, zero_add,
    derivative_C_mul, derivative_C, add_zero] at hd
  have hdiv := (mul_eq_zero.mp (by linear_combination hd : LaurentSeries.derivative K η *
    (HahnSeries.C (c ^ 2) * HahnSeries.C A * LaurentSeries.derivative K η +
      HahnSeries.C (c ^ 2) * P * (2 * LaurentSeries.derivative K (LaurentSeries.derivative K η)) -
      HahnSeries.C A) = 0)).resolve_left hder
  have hmul : HahnSeries.C (c ^ 2 * A) * X1 * (X1 * LaurentSeries.derivative K η) +
      2 * HahnSeries.C (c ^ 2) * P * (single (2 : ℤ) 1 *
        LaurentSeries.derivative K (LaurentSeries.derivative K η)) - HahnSeries.C A * X1 ^ 2 =
      0 := by
    have h2 : single (2 : ℤ) 1 * (HahnSeries.C (c ^ 2) * HahnSeries.C A *
        LaurentSeries.derivative K η + HahnSeries.C (c ^ 2) * P * (2 *
          LaurentSeries.derivative K (LaurentSeries.derivative K η)) - HahnSeries.C A) = 0 := by
      rw [hdiv, mul_zero]
    rw [map_mul (HahnSeries.C : K →+* K⸨X⸩) (c ^ 2) A]
    linear_combination h2 + (HahnSeries.C (c ^ 2) * HahnSeries.C A *
      LaurentSeries.derivative K η - HahnSeries.C A) * single_one_pow_two (K := K)
  rw [single_one_mul_derivative_eq η, single_two_mul_derivative_derivative_eq η,
    map_mul (HahnSeries.C : K →+* K⸨X⸩) (c ^ 2) A] at hmul
  rw [map_mul (HahnSeries.C : K →+* K⸨X⸩) (c ^ 2) A]
  linear_combination hmul + (HahnSeries.C (c ^ 2) * HahnSeries.C A * X1 * betaPart η +
    HahnSeries.C (c ^ 2) * (X1 ^ 3 + HahnSeries.C B) * betaPart η) *
      three_laurent_eq_zero' (K := K)
/-- Lemma `\label{wond}` (`art_MB.tex` L350–L398) for separable formal endomorphisms. -/
theorem separableFormalEndomorphism_wond {A B c : K} {η : K⸨X⸩}
    (hη : IsSeparableFormalEndomorphism A B c η) :
    HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * alphaPart η +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * betaPart η =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2 := by
  rw [isSeparableFormalEndomorphism_iff] at hη; exact wond_of_formalEq hη.2.2.1 hη.2.2.2
end DerivAndWond

/-- Explicit `β` from `\label{wond}`: `(A X^2 - c^2 A X α) / (c^2 (X^3 + B))`. -/
noncomputable def wondBeta (A B c : K) (α : K⸨X⸩) : K⸨X⸩ :=
  (HahnSeries.C A * single (1 : ℤ) 1 ^ 2 - HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α) /
    (HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B))
/-- Definitional unfolding of `wondBeta`. -/
theorem wondBeta_def (A B c : K) (α : K⸨X⸩) : wondBeta A B c α =
    (HahnSeries.C A * single (1 : ℤ) 1 ^ 2 - HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α) /
      (HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B)) := by rfl
private lemma wondBeta_denom_ne_zero {B c : K} (hc : c ≠ 0) :
    HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) ≠ 0 :=
  mul_ne_zero (by simpa [HahnSeries.C_apply] using pow_ne_zero 2 hc) fun h ↦ by
    simpa [HahnSeries.C_apply, coeff_single_of_ne] using congrArg (fun f : K⸨X⸩ ↦ f.coeff 3) h
/-- Equivalence between `\label{wond}` and `β = wondBeta A B c α` when `c ≠ 0`. -/
theorem wond_iff_beta_eq {A B c : K} (hc : c ≠ 0) (α β : K⸨X⸩) :
    (HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2) ↔ β = wondBeta A B c α :=
  ⟨fun h ↦ by rw [wondBeta_def, eq_div_iff (wondBeta_denom_ne_zero hc)]; linear_combination h,
   fun h ↦ by rw [h, wondBeta_def, mul_div_cancel₀ _ (wondBeta_denom_ne_zero hc)]; ring⟩
/-- Solving `\label{wond}` for `β` in terms of `α` when `c ≠ 0`. -/
theorem wond_beta_of_alpha {A B c : K} (hc : c ≠ 0) {α β : K⸨X⸩}
    (hwond : HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2) : β = wondBeta A B c α :=
  (wond_iff_beta_eq hc α β).mp hwond
/-- `wondBeta A B c α` satisfies `\label{wond}` with `α` whenever `c ≠ 0`. -/
theorem wond_wondBeta {A B c : K} (hc : c ≠ 0) (α : K⸨X⸩) :
    HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * wondBeta A B c α =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2 := (wond_iff_beta_eq hc α _).mpr rfl
/-- If `α ∈ V₁`, then `wondBeta A B c α ∈ V₂` (in characteristic 3). -/
theorem wondBeta_mem_V2 [CharP K 3] {A B c : K} {α : K⸨X⸩} (hα : α ∈ subspaceV1 K) :
    wondBeta A B c α ∈ subspaceV2 K := by
  rw [wondBeta_def, div_eq_mul_inv, mul_comm]
  refine mul_mem_V2_of_mem_V0_mem_V2 (inv_mem_V0 (mul_mem_V0_of_mem_V0 (C_mem_V0 _)
    (Submodule.add_mem _ (pow_three_mem_V0 _) (C_mem_V0 _)))) (Submodule.sub_mem _ ?_ ?_)
  · rw [single_one_pow_two]; exact C_mul_mem_V2 A (single_mem_V2 (m := 2) (by decide) 1)
  · rw [mul_assoc]; exact C_mul_mem_V2 _ (single_mul_mem_V2_of_mem_V1 (m := 1) (by decide) 1 hα)
/-- If `B ≠ 0`, `c ≠ 0`, and `α ∈ K[[X]]`, then `wondBeta A B c α ∈ K[[X]]`. -/
theorem wondBeta_isPowerSeries {A B c : K} (hc : c ≠ 0) (hB : B ≠ 0) {α : K⸨X⸩}
    (hαPS : IsPowerSeries α) : IsPowerSeries (wondBeta A B c α) := by
  rw [wondBeta_def, div_eq_mul_inv]
  have hX1 := isPowerSeries_single_of_nonneg (m := 1) (by omega) (1 : K)
  set d₀ : K⟦X⟧ := PowerSeries.C (c ^ 2) * (PowerSeries.X ^ 3 + PowerSeries.C B)
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr
    (Ne.isUnit (by simp [d₀, hc, hB] : PowerSeries.constantCoeff d₀ ≠ 0))
  have hinv : (HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B))⁻¹ =
      (((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⸨X⸩) := inv_eq_of_mul_eq_one_right <| by
    rw [show HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) = (d₀ : K⸨X⸩) by
      simp [d₀], ← hu, ← PowerSeries.coe_mul, Units.mul_inv, PowerSeries.coe_one]
  exact hinv ▸ isPowerSeries_mul (isPowerSeries_sub (isPowerSeries_mul (isPowerSeries_C A)
    (isPowerSeries_pow hX1 2)) (isPowerSeries_mul (isPowerSeries_mul (isPowerSeries_C
    (c ^ 2 * A)) hX1) hαPS)) (isPowerSeries_coe_powerSeries _)
/-- For `B ≠ 0`, `β ∈ (1/X) K[[X]]` in `\label{wond}` with `α ∈ K[[X]]` lies in `K[[X]]`. -/
theorem beta_isPowerSeries_of_wond {A B c : K} (hc : c ≠ 0) (hB : B ≠ 0) {α β : K⸨X⸩}
    (hαPS : IsPowerSeries α) (hβpole : IsInPoleOneSubmodule β)
    (hwond : HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2) : IsPowerSeries β := by
  have h1 := congrArg (fun f : K⸨X⸩ ↦ f.coeff (-1)) hwond
  rw [HahnSeries.coeff_add, mul_assoc, coeff_C_mul, coeff_single_mul, one_mul,
    (isPowerSeries_iff α).mp hαPS _ (by omega), mul_zero, zero_add, mul_assoc, coeff_C_mul,
    add_mul, single_one_pow_three, HahnSeries.coeff_add, coeff_single_mul, one_mul,
    (isInPoleOneSubmodule_iff β).mp hβpole _ (by omega), coeff_C_mul, zero_add,
    single_one_pow_two, coeff_C_mul, coeff_single_of_ne (by omega), mul_zero] at h1
  exact (isPowerSeries_iff _).mpr fun n hn ↦ (lt_or_eq_of_le (by omega : n ≤ -1)).elim
    ((isInPoleOneSubmodule_iff β).mp hβpole n) fun h ↦
    h ▸ (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hc))).resolve_left hB
/-- When `B = 0`, `c ≠ 0`, `α ∈ V₁ ∩ K[[X]]`, `wondBeta A 0 c α` lies in `(1 / X) K[[X]]`. -/
theorem wondBeta_isInPoleOneSubmodule [CharP K 3] {A c : K} (hc : c ≠ 0) {α : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α) :
    IsInPoleOneSubmodule (wondBeta A 0 c α) := (isInPoleOneSubmodule_iff _).mpr fun n hn ↦ by
  rw [wondBeta_def, map_zero, add_zero, single_one_pow_three, div_eq_mul_inv,
    C_mul_single_inv 3 (pow_ne_zero 2 hc), mul_comm, coeff_single_mul, HahnSeries.coeff_sub,
    single_one_pow_two, coeff_C_mul, coeff_single_of_ne (by omega), mul_zero, zero_sub, mul_assoc,
    coeff_C_mul, coeff_single_mul, one_mul, coeff_le_zero_of_V1_ps hαV1 hαPS (by omega)]; simp
/-- Explicit `α` from `\label{wond}`: `(A X^2 - c^2 (X^3 + B) β) / (c^2 A X)`. -/
noncomputable def wondAlpha (A B c : K) (β : K⸨X⸩) : K⸨X⸩ :=
  (HahnSeries.C A * single (1 : ℤ) 1 ^ 2 -
      HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β) /
    (HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1)
/-- Definitional unfolding of `wondAlpha`. -/
theorem wondAlpha_def (A B c : K) (β : K⸨X⸩) : wondAlpha A B c β =
    (HahnSeries.C A * single (1 : ℤ) 1 ^ 2 -
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β) /
      (HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1) := by rfl
private lemma wondAlpha_denom_ne_zero {A c : K} (hA : A ≠ 0) (hc : c ≠ 0) :
    HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) (1 : K) ≠ 0 :=
  mul_ne_zero (by simpa [HahnSeries.C_apply] using mul_ne_zero (pow_ne_zero 2 hc) hA)
    (single_ne_zero 1 one_ne_zero)
/-- Equivalence between `\label{wond}` and `α = wondAlpha A B c β` when `A ≠ 0` and `c ≠ 0`. -/
theorem wond_iff_alpha_eq {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0) (α β : K⸨X⸩) :
    (HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2) ↔ α = wondAlpha A B c β :=
  ⟨fun h ↦ by
    rw [wondAlpha_def, eq_div_iff (wondAlpha_denom_ne_zero hA hc)]; linear_combination h,
   fun h ↦ by rw [h, wondAlpha_def, mul_div_cancel₀ _ (wondAlpha_denom_ne_zero hA hc)]; ring⟩
/-- Solving `\label{wond}` for `α` in terms of `β` when `A ≠ 0` and `c ≠ 0`. -/
theorem wond_alpha_of_beta {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0) {α β : K⸨X⸩}
    (hwond : HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2) : α = wondAlpha A B c β :=
  (wond_iff_alpha_eq hA hc α β).mp hwond
/-- `wondAlpha A B c β` satisfies `\label{wond}` with `β` when `A ≠ 0` and `c ≠ 0`. -/
theorem wond_wondAlpha {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0) (β : K⸨X⸩) :
    HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * wondAlpha A B c β +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2 := (wond_iff_alpha_eq hA hc _ β).mpr rfl
/-- If `β ∈ V₂`, `A ≠ 0`, `c ≠ 0`, then `wondAlpha A B c β ∈ V₁` (in characteristic 3). -/
theorem wondAlpha_mem_V1 [CharP K 3] {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0) {β : K⸨X⸩}
    (hβ : β ∈ subspaceV2 K) : wondAlpha A B c β ∈ subspaceV1 K := by
  rw [wondAlpha_def, div_eq_mul_inv, mul_comm,
    C_mul_single_inv 1 (mul_ne_zero (pow_ne_zero 2 hc) hA)]
  refine mul_mem_V1_of_mem_V2 (single_mem_V2 (m := -1) (by decide) _) (Submodule.sub_mem _
    (by rw [single_one_pow_two]; exact C_mul_mem_V2 A (single_mem_V2 (m := 2) (by decide) 1))
    (by rw [mul_assoc]; exact C_mul_mem_V2 _ (mul_mem_V2_of_mem_V0_mem_V2
      (Submodule.add_mem _ (pow_three_mem_V0 _) (C_mem_V0 _)) hβ)))
private lemma wondAlpha_coeff_lt_zero {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0) (β : K⸨X⸩)
    {n : ℤ} (hn : n < 0) : (wondAlpha A B c β).coeff n =
      (c ^ 2 * A)⁻¹ * -(c ^ 2 * (β.coeff (n - 2) + B * β.coeff (n + 1))) := by
  rw [wondAlpha_def, div_eq_mul_inv, C_mul_single_inv 1 (mul_ne_zero (pow_ne_zero 2 hc) hA),
    mul_comm, coeff_single_mul, HahnSeries.coeff_sub, single_one_pow_two, coeff_C_mul,
    coeff_single_of_ne (by omega), mul_zero, zero_sub, mul_assoc, coeff_C_mul, add_mul,
    single_one_pow_three, HahnSeries.coeff_add, coeff_single_mul, one_mul, coeff_C_mul]
  congr 2; ring_nf
/-- If `β ∈ V₂ ∩ K[[X]]`, `A ≠ 0`, `c ≠ 0`, then `wondAlpha A B c β ∈ K[[X]]`. -/
theorem wondAlpha_isPowerSeries_of_isPowerSeries [CharP K 3] {A B c : K}
    (hA : A ≠ 0) (hc : c ≠ 0) {β : K⸨X⸩} (hβV2 : β ∈ subspaceV2 K) (hβPS : IsPowerSeries β) :
    IsPowerSeries (wondAlpha A B c β) := (isPowerSeries_iff _).mpr fun n hn ↦ by
  rw [wondAlpha_coeff_lt_zero hA hc β hn, coeff_le_one_of_V2_ps hβV2 hβPS (by omega),
    coeff_le_one_of_V2_ps hβV2 hβPS (by omega)]; simp
/-- If `B = 0`, `β ∈ (1/X) K[[X]]`, `A ≠ 0`, `c ≠ 0`, then `wondAlpha A 0 c β ∈ K[[X]]`. -/
theorem wondAlpha_isPowerSeries_of_B_zero {A c : K} (hA : A ≠ 0) (hc : c ≠ 0)
    {β : K⸨X⸩} (hβpole : IsInPoleOneSubmodule β) : IsPowerSeries (wondAlpha A 0 c β) :=
  (isPowerSeries_iff _).mpr fun n hn ↦ by
    rw [wondAlpha_coeff_lt_zero hA hc β hn, (isInPoleOneSubmodule_iff β).mp hβpole _ (by omega)]
    simp
/-- Left-inverse identity for `wondBeta` and `wondAlpha`. -/
@[simp] theorem wondBeta_wondAlpha {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0) (β : K⸨X⸩) :
    wondBeta A B c (wondAlpha A B c β) = β :=
  (wond_beta_of_alpha hc (wond_wondAlpha hA hc β)).symm
/-- Right-inverse identity for `wondAlpha` and `wondBeta`. -/
@[simp] theorem wondAlpha_wondBeta {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0) (α : K⸨X⸩) :
    wondAlpha A B c (wondBeta A B c α) = α := (wond_alpha_of_beta hA hc (wond_wondBeta hc α)).symm
end Section2_1

section Section2_2
variable {K : Type*} [Field K]

/-- The series `ψ(α, β)` from `\label{psifac}` (`art_MB.tex` L422). -/
noncomputable def psiSeries (A B c : K) (α β : K⸨X⸩) : K⸨X⸩ :=
  HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 +
      HahnSeries.C B) * ((α - β) / single (1 : ℤ) 1) ^ 2 -
    α ^ 3 - β ^ 3 - HahnSeries.C A * α - HahnSeries.C A * β - HahnSeries.C B
/-- Definitional unfolding of `psiSeries`. -/
theorem psiSeries_def (A B c : K) (α β : K⸨X⸩) : psiSeries A B c α β =
    HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 +
        HahnSeries.C B) * ((α - β) / single (1 : ℤ) 1) ^ 2 - α ^ 3 - β ^ 3 -
      HahnSeries.C A * α - HahnSeries.C A * β - HahnSeries.C B := by rfl
variable [CharP K 3]
/-- In characteristic 3, the second equation of `E_c` is equivalent to `γ^3 + A γ = ψ(α, β)`. -/
theorem planeCubicEq2_iff_psiSeries (A B c : K) (α β γ : K⸨X⸩) :
    (HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 +
        HahnSeries.C B) * ((α - β) / single (1 : ℤ) 1) ^ 2 =
      (α + β + γ) ^ 3 + HahnSeries.C A * (α + β + γ) + HahnSeries.C B) ↔
    γ ^ 3 + HahnSeries.C A * γ = psiSeries A B c α β := by
  rw [psiSeries_def, add_pow_three_char_three, add_pow_three_char_three]
  constructor <;> intro h <;> linear_combination -h
/-- Whenever `α ∈ V₁`, `β ∈ V₂`, and `(α, β)` satisfies `\label{wond}`, we have `ψ' = 0`. -/
theorem psiSeries_deriv_eq_zero {A B c : K} {α β : K⸨X⸩}
    (hα : α ∈ subspaceV1 K) (hβ : β ∈ subspaceV2 K)
    (hwond : HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2) :
    LaurentSeries.derivative K (psiSeries A B c α β) = 0 := by
  set X1 : K⸨X⸩ := single (1 : ℤ) 1; set Q : K⸨X⸩ := (α - β) / X1
  set P : K⸨X⸩ := X1 ^ 3 + HahnSeries.C A * X1 + HahnSeries.C B
  have hP : LaurentSeries.derivative K P = HahnSeries.C A := by
    simp only [P, X1, map_add, derivative_pow_three_char_three, derivative_C_mul,
      derivative_single_one, derivative_C, zero_add, add_zero, mul_one]
  have hαβ : LaurentSeries.derivative K (HahnSeries.C A * α + HahnSeries.C A * β) =
      HahnSeries.C A * Q := by
    rw [map_add, derivative_C_mul, derivative_C_mul, (mem_subspaceV1_iff α).mp hα,
      (mem_subspaceV2_iff β).mp hβ]
    dsimp only [Q]; rw [div_single_one_eq_single_neg_one_mul]; ring
  have hd_all : LaurentSeries.derivative K (psiSeries A B c α β) = Q * (HahnSeries.C (c ^ 2 * A) *
      Q - 2 * HahnSeries.C (c ^ 2) * P * (single (-2 : ℤ) 1 * β) - HahnSeries.C A) := by
    rw [show psiSeries A B c α β = HahnSeries.C (c ^ 2) * P * Q ^ 2 - α ^ 3 - β ^ 3 -
      (HahnSeries.C A * α + HahnSeries.C A * β) - HahnSeries.C B by rw [psiSeries_def]; ring]
    simp only [map_sub]
    rw [mul_assoc (HahnSeries.C (c ^ 2)), derivative_C_mul, LaurentSeries.derivative_mul, hP,
      derivative_pow_two, deriv_sub_div_X hα hβ, map_mul (HahnSeries.C : K →+* K⸨X⸩) (c ^ 2) A,
      derivative_pow_three_char_three, derivative_pow_three_char_three, hαβ, derivative_C]
    ring
  have hX2Q : single (2 : ℤ) 1 * Q = X1 * (α - β) := by
    dsimp only [Q]; rw [div_single_one_eq_single_neg_one_mul, ← mul_assoc, single_mul_single,
      one_mul]; rfl
  have hX2m2 : single (2 : ℤ) 1 * (single (-2 : ℤ) (1 : K) * β) = β := by
    rw [← mul_assoc, single_mul_single, one_mul, add_neg_cancel, ← HahnSeries.C_apply,
      HahnSeries.C_one, one_mul]
  have hinner : single (2 : ℤ) 1 * (HahnSeries.C (c ^ 2 * A) * Q -
      2 * HahnSeries.C (c ^ 2) * P * (single (-2 : ℤ) 1 * β) - HahnSeries.C A) = 0 := by
    rw [mul_sub, mul_sub, mul_left_comm _ (HahnSeries.C (c ^ 2 * A)), hX2Q,
      mul_left_comm _ (2 * HahnSeries.C (c ^ 2) * P), hX2m2, ← single_one_pow_two,
      map_mul (HahnSeries.C : K →+* K⸨X⸩) (c ^ 2) A]
    rw [map_mul (HahnSeries.C : K →+* K⸨X⸩) (c ^ 2) A] at hwond
    linear_combination hwond - (HahnSeries.C (c ^ 2) * HahnSeries.C A * X1 * β +
      HahnSeries.C (c ^ 2) * (X1 ^ 3 + HahnSeries.C B) * β) * three_laurent_eq_zero' (K := K)
  rw [hd_all, (mul_eq_zero.mp hinner).resolve_left (single_ne_zero 2 one_ne_zero), mul_zero]
/-- Whenever `α ∈ V₁`, `β ∈ V₂`, and `(α, β)` satisfies `\label{wond}`, `psiSeries ∈ V₀`. -/
theorem psiSeries_mem_V0 {A B c : K} {α β : K⸨X⸩}
    (hα : α ∈ subspaceV1 K) (hβ : β ∈ subspaceV2 K)
    (hwond : HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2) : psiSeries A B c α β ∈ subspaceV0 K :=
  (mem_subspaceV0_iff _).mpr (psiSeries_deriv_eq_zero hα hβ hwond)
/-- When `α ∈ V₁ ∩ K[[X]]` and `β ∈ V₂ ∩ K[[X]]`, `psiSeries A B c α β ∈ K[[X]]`. -/
theorem psiSeries_isPowerSeries (A B c : K) {α β : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α)
    (hβV2 : β ∈ subspaceV2 K) (hβPS : IsPowerSeries β) : IsPowerSeries (psiSeries A B c α β) := by
  obtain ⟨hQPS, -⟩ := sub_div_X_isPowerSeries hαV1 hαPS hβV2 hβPS; rw [psiSeries_def]
  exact isPowerSeries_sub (isPowerSeries_sub (isPowerSeries_sub (isPowerSeries_sub
    (isPowerSeries_sub (isPowerSeries_mul (isPowerSeries_mul (isPowerSeries_C _)
      (cubic_poly_isPowerSeries A B)) (isPowerSeries_pow hQPS 2)) (isPowerSeries_pow hαPS 3))
    (isPowerSeries_pow hβPS 3)) (isPowerSeries_mul (isPowerSeries_C A) hαPS))
    (isPowerSeries_mul (isPowerSeries_C A) hβPS)) (isPowerSeries_C B)
/-- When `α ∈ V₁ ∩ K[[X]]`, `β ∈ V₂ ∩ K[[X]]`, `ψ.coeff 0 = c^2 B α_1^2 - B`. -/
theorem psiSeries_coeff_zero_of_isPowerSeries (A B c : K) {α β : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α)
    (hβV2 : β ∈ subspaceV2 K) (hβPS : IsPowerSeries β) :
    (psiSeries A B c α β).coeff 0 = c ^ 2 * B * (α.coeff 1) ^ 2 - B := by
  obtain ⟨hQPS, hQ0⟩ := sub_div_X_isPowerSeries hαV1 hαPS hβV2 hβPS
  have hQ2 : (((α - β) / single (1 : ℤ) 1) ^ 2).coeff 0 = (α.coeff 1) ^ 2 := by
    rw [pow_two, coeff_zero_mul_ps hQPS hQPS, hQ0, pow_two]
  have hP0 : (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 + HahnSeries.C B).coeff 0 =
      B := by simp [coeff_single_of_ne]
  rw [psiSeries_def]; simp only [HahnSeries.coeff_sub]
  rw [coeff_zero_mul_ps (isPowerSeries_mul (isPowerSeries_C _) (cubic_poly_isPowerSeries A B))
      (isPowerSeries_pow hQPS 2),
    coeff_zero_mul_ps (isPowerSeries_C _) (cubic_poly_isPowerSeries A B), HahnSeries.C_apply,
    HahnSeries.coeff_single_same, hP0, hQ2, coeff_pow_three_zero α, coeff_pow_three_zero β,
    coeff_C_mul, coeff_C_mul, coeff_le_zero_of_V1_ps hαV1 hαPS le_rfl,
    coeff_le_one_of_V2_ps hβV2 hβPS (by omega), zero_pow three_ne_zero, mul_zero,
    HahnSeries.C_apply, HahnSeries.coeff_single_same]; ring
end Section2_2

section TheoremSpacePartA
variable {K : Type*} [Field K]
/-- Repaired compatibility of Theorem `\label{space}`(a): `∃ k, k^3 + A k = c^2 B α_1^2 - B`. -/
def CompatCondBNeZero (A B c : K) (α : K⸨X⸩) : Prop :=
  ∃ k : K, k ^ 3 + A * k = c ^ 2 * B * (α.coeff 1) ^ 2 - B
/-- Definitional unfolding of `CompatCondBNeZero`. -/
theorem compatCondBNeZero_def (A B c : K) (α : K⸨X⸩) : CompatCondBNeZero A B c α =
    (∃ k : K, k ^ 3 + A * k = c ^ 2 * B * (α.coeff 1) ^ 2 - B) := by rfl
/-- Characterization of `CompatCondBNeZero`. -/
@[simp] theorem compatCondBNeZero_iff (A B c : K) (α : K⸨X⸩) : CompatCondBNeZero A B c α ↔
    ∃ k : K, k ^ 3 + A * k = c ^ 2 * B * (α.coeff 1) ^ 2 - B := Iff.rfl
variable [CharP K 3]
private lemma psi_eq_of_cubicPoint {A B c : K} {α β γ : K⸨X⸩}
    (hpt : IsPlaneCubicPoint A B c α β γ) : γ ^ 3 + HahnSeries.C A * γ = psiSeries A B c α β :=
  (planeCubicEq2_iff_psiSeries A B c α β γ).mp ((isPlaneCubicPoint_iff _ _ _ _ _ _).mp hpt).2
private lemma planeCubicPoint_of_separable {A B c : K} {η : K⸨X⸩}
    (hη : IsSeparableFormalEndomorphism A B c η) :
    IsPlaneCubicPoint A B c (alphaPart η) (betaPart η) (gammaPart η) :=
  (isPlaneCubicPoint_iff _ _ _ _ _ _).mpr ⟨separableFormalEndomorphism_wond hη, by
    rw [planeCubicEq2_iff_formalEq A B c (alphaPart_mem_V1 η) (betaPart_mem_V2 η)
      (gammaPart_mem_V0 η), alphaPart_add_betaPart_add_gammaPart]
    exact ((isSeparableFormalEndomorphism_iff A B c η).mp hη).2.2.2⟩
private lemma coeff_zero_cubic_lhs (A : K) (γ : K⸨X⸩) :
    (γ ^ 3 + HahnSeries.C A * γ).coeff 0 = (γ.coeff 0) ^ 3 + A * γ.coeff 0 := by
  rw [HahnSeries.coeff_add, coeff_pow_three_zero, coeff_C_mul]
private lemma compatCondBNeZero_of_cubicPoint {A B c : K} {α β γ : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K)
    (hβPS : IsPowerSeries β) (hpt : IsPlaneCubicPoint A B c α β γ) :
    CompatCondBNeZero A B c α := ⟨γ.coeff 0, by
  have h0 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) (psi_eq_of_cubicPoint hpt)
  rwa [coeff_zero_cubic_lhs, psiSeries_coeff_zero_of_isPowerSeries A B c hαV1 hαPS hβV2 hβPS]
    at h0⟩
/-- Theorem `\label{space}`(a) forward direction (`B ≠ 0`). -/
theorem space_part_a_forward {A B c : K} (hB : B ≠ 0) {η : K⸨X⸩}
    (hη : IsSeparableFormalEndomorphism A B c η) :
    alphaPart η ∈ subspaceV1 K ∧ betaPart η ∈ subspaceV2 K ∧ gammaPart η ∈ subspaceV0 K ∧
      IsPowerSeriesTriple (alphaPart η) (betaPart η) (gammaPart η) ∧
      IsPlaneCubicPoint A B c (alphaPart η) (betaPart η) (gammaPart η) ∧
      CompatCondBNeZero A B c (alphaPart η) := by
  rcases (isSeparableFormalEndomorphism_iff A B c η).mp hη with ⟨hc, hpole, -, -⟩
  have hαPS := isPowerSeries_alphaPart_of_isInPoleOneSubmodule hpole
  have hβPS := beta_isPowerSeries_of_wond hc hB hαPS (isInPoleOneSubmodule_betaPart hpole)
    (separableFormalEndomorphism_wond hη)
  have hpt := planeCubicPoint_of_separable hη
  exact ⟨alphaPart_mem_V1 η, betaPart_mem_V2 η, gammaPart_mem_V0 η,
    (isPowerSeriesTriple_iff_isPowerSeries _ _ _).mpr ⟨hαPS, hβPS,
      isPowerSeries_gammaPart_of_isInPoleOneSubmodule hpole⟩, hpt,
    compatCondBNeZero_of_cubicPoint (alphaPart_mem_V1 η) hαPS (betaPart_mem_V2 η) hβPS hpt⟩
/-- Backward direction of Theorem `\label{space}` for `α + β + γ ∈ (1/X) K[[X]]`, `A, c ≠ 0`. -/
theorem space_part_a_backward_of_isInPoleOneSubmodule {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0)
    {α β γ : K⸨X⸩} (hα : α ∈ subspaceV1 K) (hβ : β ∈ subspaceV2 K) (hγ : γ ∈ subspaceV0 K)
    (hpole : IsInPoleOneSubmodule (α + β + γ)) (hpt : IsPlaneCubicPoint A B c α β γ) :
    IsSeparableFormalEndomorphism A B c (α + β + γ) := by
  rw [isPlaneCubicPoint_iff] at hpt; rw [isSeparableFormalEndomorphism_iff]
  refine ⟨hc, hpole, fun hder ↦ ?_, (planeCubicEq2_iff_formalEq A B c hα hβ hγ).mp hpt.2⟩
  rw [deriv_sum_eq_sub_div_X hα hβ hγ, div_eq_zero_iff] at hder
  rcases hder with hsub | hX
  · have hαβ : α = β := sub_eq_zero.mp hsub
    have hm : α ∈ subspaceV1 K ⊓ subspaceV2 K := ⟨hα, hαβ ▸ hβ⟩
    rw [disjoint_subspaceV1_subspaceV2.eq_bot, Submodule.mem_bot] at hm
    have hw := hpt.1; rw [hm, ← hαβ, hm, mul_zero, mul_zero, add_zero] at hw
    have h2 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 2) hw
    rw [HahnSeries.coeff_zero, single_one_pow_two, coeff_C_mul,
      HahnSeries.coeff_single_same, mul_one] at h2; exact hA h2.symm
  · exact single_ne_zero 1 one_ne_zero hX
/-- Theorem `\label{space}`(a) backward direction: `K[[X]]`-point `(α, β, γ)` on `E_c`. -/
theorem space_part_a_backward {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0) {α β γ : K⸨X⸩}
    (hα : α ∈ subspaceV1 K) (hβ : β ∈ subspaceV2 K) (hγ : γ ∈ subspaceV0 K)
    (hPS : IsPowerSeriesTriple α β γ) (hpt : IsPlaneCubicPoint A B c α β γ) :
    IsSeparableFormalEndomorphism A B c (α + β + γ) := by
  obtain ⟨hαPS, hβPS, hγPS⟩ := (isPowerSeriesTriple_iff_isPowerSeries α β γ).mp hPS
  exact space_part_a_backward_of_isInPoleOneSubmodule hA hc hα hβ hγ (isInPoleOneSubmodule_add
    (isInPoleOneSubmodule_add hαPS.isInPoleOneSubmodule hβPS.isInPoleOneSubmodule)
    hγPS.isInPoleOneSubmodule) hpt
private lemma space_compat_core {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0)
    {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α)
    (hβpole : IsInPoleOneSubmodule (wondBeta A B c α))
    (hψPS : IsPowerSeries (psiSeries A B c α (wondBeta A B c α)))
    {k : K} (hk : k ^ 3 + A * k = (psiSeries A B c α (wondBeta A B c α)).coeff 0) :
    let β := wondBeta A B c α; let γ := detgammaSeries A (psiSeries A B c α β) k
    IsSeparableFormalEndomorphism A B c (α + β + γ) ∧ alphaPart (α + β + γ) = α ∧
      betaPart (α + β + γ) = β ∧ gammaPart (α + β + γ) = γ ∧ γ.coeff 0 = k := by
  intro β γ; have hβV2 := wondBeta_mem_V2 (A := A) (B := B) (c := c) hαV1
  have hwond := wond_wondBeta (A := A) (B := B) hc α
  have hparts := eq_parts_of_add_eq hαV1 hβV2
    (detgammaSeries_mem_V0 A (psiSeries A B c α β) k) rfl
  exact ⟨space_part_a_backward_of_isInPoleOneSubmodule hA hc hαV1 hβV2
      (detgammaSeries_mem_V0 A _ k) (isInPoleOneSubmodule_add (isInPoleOneSubmodule_add
          hαPS.isInPoleOneSubmodule hβpole)
        (detgammaSeries_isPowerSeries A _ k).isInPoleOneSubmodule)
      ((isPlaneCubicPoint_iff A B c α β γ).mpr ⟨hwond, (planeCubicEq2_iff_psiSeries A B c α β γ
        ).mpr (detgammaSeries_eq hA (psiSeries_mem_V0 hαV1 hβV2 hwond) hψPS hk)⟩),
    hparts.1.symm, hparts.2.1.symm, hparts.2.2.symm, detgammaSeries_coeff_zero A _ k⟩
/-- Constructive realization for Theorem `\label{space}`(a) (`B ≠ 0`). -/
theorem space_part_a_of_compat {A B c : K} (hA : A ≠ 0) (hB : B ≠ 0) (hc : c ≠ 0)
    {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α)
    {k : K} (hk : k ^ 3 + A * k = c ^ 2 * B * (α.coeff 1) ^ 2 - B) :
    let β := wondBeta A B c α; let γ := detgammaSeries A (psiSeries A B c α β) k
    IsSeparableFormalEndomorphism A B c (α + β + γ) ∧ alphaPart (α + β + γ) = α ∧
      betaPart (α + β + γ) = β ∧ gammaPart (α + β + γ) = γ ∧ γ.coeff 0 = k := by
  have hβPS := wondBeta_isPowerSeries (A := A) hc hB hαPS
  exact space_compat_core hA hc hαV1 hαPS hβPS.isInPoleOneSubmodule
    (psiSeries_isPowerSeries A B c hαV1 hαPS (wondBeta_mem_V2 hαV1) hβPS)
    ((psiSeries_coeff_zero_of_isPowerSeries A B c hαV1 hαPS
      (wondBeta_mem_V2 hαV1) hβPS).symm ▸ hk)
/-- Theorem `\label{space}`(a) constructive equivalence (`B ≠ 0`). -/
theorem space_part_a_construct {A B c : K} (hA : A ≠ 0) (hB : B ≠ 0) (hc : c ≠ 0)
    {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α) :
    (∃ γ : K⸨X⸩, γ ∈ subspaceV0 K ∧ IsPowerSeriesTriple α (wondBeta A B c α) γ ∧
      IsPlaneCubicPoint A B c α (wondBeta A B c α) γ) ↔ CompatCondBNeZero A B c α := by
  refine ⟨fun ⟨_, _, _, hpt⟩ ↦ compatCondBNeZero_of_cubicPoint hαV1 hαPS (wondBeta_mem_V2 hαV1)
      (wondBeta_isPowerSeries hc hB hαPS) hpt, fun ⟨k, hk⟩ ↦ ?_⟩
  have hres := space_part_a_of_compat hA hB hc hαV1 hαPS hk
  have hfwd := space_part_a_forward hB hres.1; rw [hres.2.1, hres.2.2.1, hres.2.2.2.1] at hfwd
  exact ⟨_, hfwd.2.2.1, hfwd.2.2.2.1, hfwd.2.2.2.2.1⟩
/-- For `B ≠ 0`, `α ∈ V₁ ∩ K[[X]]`: existence of `η` with `α_η = α` iff `CompatCondBNeZero`. -/
theorem exists_separableFormalEndomorphism_iff_compatCondBNeZero {A B c : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hc : c ≠ 0) {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K)
    (hαPS : IsPowerSeries α) : (∃ η : K⸨X⸩, IsSeparableFormalEndomorphism A B c η ∧
      alphaPart η = α) ↔ CompatCondBNeZero A B c α := by
  refine ⟨fun ⟨η, hη, h⟩ ↦ h ▸ (space_part_a_forward hB hη).2.2.2.2.2, fun ⟨k, hk⟩ ↦ ?_⟩
  have hres := space_part_a_of_compat hA hB hc hαV1 hαPS hk; exact ⟨_, hres.1, hres.2.1⟩
end TheoremSpacePartA

section TheoremSpacePartB
variable {K : Type*} [Field K]

/-- First compatibility condition `\label{c1}` (`art_MB.tex` L434): `β_{-1} = A / c^2 - A α_1`. -/
def CompatC1 (A c : K) (α β : K⸨X⸩) : Prop := β.coeff (-1) = A / c ^ 2 - A * α.coeff 1
/-- Definitional unfolding of `CompatC1`. -/
theorem compatC1_def (A c : K) (α β : K⸨X⸩) :
    CompatC1 A c α β = (β.coeff (-1) = A / c ^ 2 - A * α.coeff 1) := by rfl
/-- Characterization of `CompatC1`. -/
@[simp] theorem compatC1_iff (A c : K) (α β : K⸨X⸩) :
    CompatC1 A c α β ↔ β.coeff (-1) = A / c ^ 2 - A * α.coeff 1 := Iff.rfl
/-- Second compatibility `\label{c2}` (`art_MB.tex` L443): `c^2 A β_{-1}^2 - β_{-1}^3 = 0`. -/
def CompatC2 (A c : K) (β : K⸨X⸩) : Prop :=
  c ^ 2 * A * (β.coeff (-1)) ^ 2 - (β.coeff (-1)) ^ 3 = 0
/-- Definitional unfolding of `CompatC2`. -/
theorem compatC2_def (A c : K) (β : K⸨X⸩) :
    CompatC2 A c β = (c ^ 2 * A * (β.coeff (-1)) ^ 2 - (β.coeff (-1)) ^ 3 = 0) := by rfl
/-- Characterization of `CompatC2`. -/
@[simp] theorem compatC2_iff (A c : K) (β : K⸨X⸩) :
    CompatC2 A c β ↔ c ^ 2 * A * (β.coeff (-1)) ^ 2 - (β.coeff (-1)) ^ 3 = 0 := Iff.rfl
/-- Third compatibility `\label{c3}` (`art_MB.tex` L446). -/
def CompatC3 (A c : K) (α β : K⸨X⸩) : Prop :=
  c ^ 2 * ((β.coeff (-1)) ^ 2 + A * α.coeff 1 * β.coeff (-1)) - A * β.coeff (-1) = 0
/-- Definitional unfolding of `CompatC3`. -/
theorem compatC3_def (A c : K) (α β : K⸨X⸩) : CompatC3 A c α β = (c ^ 2 *
    ((β.coeff (-1)) ^ 2 + A * α.coeff 1 * β.coeff (-1)) - A * β.coeff (-1) = 0) := by rfl
/-- Characterization of `CompatC3`. -/
@[simp] theorem compatC3_iff (A c : K) (α β : K⸨X⸩) : CompatC3 A c α β ↔ c ^ 2 *
    ((β.coeff (-1)) ^ 2 + A * α.coeff 1 * β.coeff (-1)) - A * β.coeff (-1) = 0 := Iff.rfl
/-- Fourth compatibility `\label{c4}` (`art_MB.tex` L453, `a_2 := β.coeff 2`). -/
def CompatC4 (A c : K) (β : K⸨X⸩) : Prop :=
  ∃ k : K, k ^ 3 + A * k = 2 * c ^ 2 * A * β.coeff (-1) * β.coeff 2
/-- Definitional unfolding of `CompatC4`. -/
theorem compatC4_def (A c : K) (β : K⸨X⸩) : CompatC4 A c β =
    (∃ k : K, k ^ 3 + A * k = 2 * c ^ 2 * A * β.coeff (-1) * β.coeff 2) := by rfl
/-- Characterization of `CompatC4`. -/
@[simp] theorem compatC4_iff (A c : K) (β : K⸨X⸩) : CompatC4 A c β ↔
    ∃ k : K, k ^ 3 + A * k = 2 * c ^ 2 * A * β.coeff (-1) * β.coeff 2 := Iff.rfl
/-- When `c ≠ 0`, `CompatC1` automatically implies `CompatC3`. -/
theorem compatC3_of_compatC1 {A c : K} (hc : c ≠ 0) {α β : K⸨X⸩} (h1 : CompatC1 A c α β) :
    CompatC3 A c α β := by
  rw [compatC1_iff] at h1; rw [compatC3_iff, h1]; field_simp [pow_ne_zero 2 hc]; ring
/-- When `B = 0`, `c ≠ 0`, `\label{wond}` implies `CompatC1`. -/
theorem compatC1_of_wond_B_zero {A c : K} (hc : c ≠ 0) {α β : K⸨X⸩}
    (hwond : HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
        HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C 0) * β =
      HahnSeries.C A * single (1 : ℤ) 1 ^ 2) : CompatC1 A c α β := by
  have h2 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 2) hwond
  simp only [map_zero, add_zero, single_one_pow_three, single_one_pow_two, HahnSeries.coeff_add,
    mul_assoc, coeff_C_mul, coeff_single_mul, one_mul, HahnSeries.coeff_single_same,
    mul_one] at h2
  rw [show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) - 3 = -1 from rfl] at h2
  rw [compatC1_iff]; field_simp [pow_ne_zero 2 hc]; linear_combination h2
/-- Complete branch equivalence for `\label{c2}` (`art_MB.tex` L443–L448) under `CompatC1`. -/
theorem compatC2_iff_branch [CharP K 3] {A c : K} (hA : A ≠ 0) (hc : c ≠ 0) {α β : K⸨X⸩}
    (h1 : CompatC1 A c α β) :
    CompatC2 A c β ↔ (β.coeff (-1) = 0 ∧ α.coeff 1 = (c ^ 2)⁻¹) ∨
      (β.coeff (-1) = c ^ 2 * A ∧ α.coeff 1 = (c ^ 4 - 1) / (2 * c ^ 2)) := by
  rw [compatC1_iff] at h1; rw [compatC2_iff]
  have h2K : (2 : K) ≠ 0 := fun h ↦
    absurd ((CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h)) (by decide)
  refine ⟨fun h2 ↦ ?_, fun h ↦ by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> ring⟩
  rcases mul_eq_zero.mp (by linear_combination h2 :
      (β.coeff (-1)) ^ 2 * (c ^ 2 * A - β.coeff (-1)) = 0) with hb2 | hbA
  · have hb0 := sq_eq_zero_iff.mp hb2; rw [hb0, div_eq_mul_inv] at h1
    exact Or.inl ⟨hb0, mul_left_cancel₀ hA (sub_eq_zero.mp h1.symm).symm⟩
  · have hb_eq : β.coeff (-1) = c ^ 2 * A := (sub_eq_zero.mp hbA).symm
    rw [hb_eq, div_eq_mul_inv] at h1
    have hα1 : α.coeff 1 = (c ^ 2)⁻¹ - c ^ 2 :=
      mul_left_cancel₀ hA (by rw [mul_sub]; linear_combination h1)
    refine Or.inr ⟨hb_eq, ?_⟩
    rw [hα1]; field_simp [hc, h2K]; linear_combination (1 - c ^ 4) * CharP.cast_eq_zero K 3

variable [CharP K 3]

private lemma psiSeries_B_zero_decomp (A c : K) {α β : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K)
    (hβpole : IsInPoleOneSubmodule β) :
    (∀ n < -3, (psiSeries A 0 c α β).coeff n = 0) ∧
    (psiSeries A 0 c α β).coeff (-3) = c ^ 2 * A * (β.coeff (-1)) ^ 2 - (β.coeff (-1)) ^ 3 ∧
    (psiSeries A 0 c α β).coeff (-2) = 0 ∧
    (psiSeries A 0 c α β).coeff (-1) =
      c ^ 2 * ((β.coeff (-1)) ^ 2 + A * α.coeff 1 * β.coeff (-1)) - A * β.coeff (-1) ∧
    (psiSeries A 0 c α β).coeff 0 = 2 * c ^ 2 * A * β.coeff (-1) * β.coeff 2 := by
  set δ := single (1 : ℤ) 1 * β; set u := single (1 : ℤ) 1 * α - δ
  set P := HahnSeries.C (c ^ 2) * (single (2 : ℤ) 1 + HahnSeries.C A)
  set F := P * u ^ 2 - single (3 : ℤ) 1 * α ^ 3 - δ ^ 3 -
    HahnSeries.C A * single (3 : ℤ) 1 * α - HahnSeries.C A * single (2 : ℤ) 1 * δ
  have hδPS : IsPowerSeries δ := (isPowerSeries_iff _).mpr fun n hn ↦ by
    rw [coeff_single_mul, one_mul]; exact (isInPoleOneSubmodule_iff β).mp hβpole _ (by omega)
  have hX2 := isPowerSeries_single_of_nonneg (m := 2) (by omega) (1 : K)
  have hX3 := isPowerSeries_single_of_nonneg (m := 3) (by omega) (1 : K)
  have hdeq (n : ℤ) : (psiSeries A 0 c α β).coeff n = F.coeff (n + 3) := by
    have hQ : single (2 : ℤ) 1 * ((α - β) / single (1 : ℤ) 1) = u := by
      rw [div_single_one_eq_single_neg_one_mul, ← mul_assoc, single_mul_single, one_mul]
      simp [u, δ, mul_sub]
    have hmul3 : single (3 : ℤ) 1 * psiSeries A 0 c α β = F := by
      rw [psiSeries_def, map_zero, add_zero]; simp only [mul_sub, sub_zero]
      rw [show single (3 : ℤ) 1 * (HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 +
          HahnSeries.C A * single (1 : ℤ) 1) * ((α - β) / single (1 : ℤ) 1) ^ 2) = P * u ^ 2 by
        rw [← hQ]; dsimp only [P]; rw [← single_one_pow_three, ← single_one_pow_two]; ring]
      dsimp only [F, δ]; rw [← single_one_pow_three, ← single_one_pow_two]; ring
    rw [← one_mul (psiSeries A 0 c α β), ← show single (-3 : ℤ) (1 : K) * single (3 : ℤ) 1 = 1 by
      simp, mul_assoc, hmul3, coeff_single_mul, one_mul, show n - (-3 : ℤ) = n + 3 from by omega]
  have huPS : IsPowerSeries u := isPowerSeries_sub
    (isPowerSeries_mul (isPowerSeries_single_of_nonneg (m := 1) (by omega) 1) hαPS) hδPS
  have hu : u.coeff 0 = -β.coeff (-1) ∧ u.coeff 1 = 0 ∧ u.coeff 2 = α.coeff 1 ∧
      u.coeff 3 = -β.coeff 2 := by simp [u, δ, coeff_single_mul, (isPowerSeries_iff α).mp hαPS
    (-1) (by omega), coeff_le_zero_of_V1_ps hαV1 hαPS le_rfl, (mem_subspaceV2_iff_coeff β).mp hβV2
    0 (by omega), (mem_subspaceV2_iff_coeff β).mp hβV2 1 (by omega), (mem_subspaceV1_iff_coeff α
      ).mp hαV1 2 (by omega)]
  have hu2 : (u ^ 2).coeff 0 = (β.coeff (-1)) ^ 2 ∧ (u ^ 2).coeff 1 = 0 ∧
      (u ^ 2).coeff 2 = -2 * α.coeff 1 * β.coeff (-1) ∧
      (u ^ 2).coeff 3 = 2 * β.coeff (-1) * β.coeff 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pow_two, coeff_zero_mul_ps huPS huPS,
      coeff_one_mul_ps huPS huPS, coeff_two_mul_ps huPS huPS, coeff_three_mul_ps huPS huPS, hu.1,
      hu.2.1, hu.2.2.1, hu.2.2.2] <;> ring
  have hPPS := isPowerSeries_mul (isPowerSeries_C (c ^ 2)) (isPowerSeries_add hX2
    (isPowerSeries_C A))
  have hP : P.coeff 0 = c ^ 2 * A ∧ P.coeff 1 = 0 ∧ P.coeff 2 = c ^ 2 ∧ P.coeff 3 = 0 := by
    simp [P, coeff_single_of_ne]
  have hu2PS := isPowerSeries_pow huPS 2
  have hFPS : IsPowerSeries F := isPowerSeries_sub (isPowerSeries_sub (isPowerSeries_sub
    (isPowerSeries_sub (isPowerSeries_mul hPPS hu2PS) (isPowerSeries_mul hX3
      (isPowerSeries_pow hαPS 3))) (isPowerSeries_pow hδPS 3)) (isPowerSeries_mul
    (isPowerSeries_mul (isPowerSeries_C A) hX3) hαPS)) (isPowerSeries_mul
    (isPowerSeries_mul (isPowerSeries_C A) hX2) hδPS)
  have hF (k : ℤ) (hk : k ≤ 3) : F.coeff k =
      (P * u ^ 2).coeff k - (δ ^ 3).coeff k - A * δ.coeff (k - 2) := by
    have hα3 : (single (3 : ℤ) 1 * α ^ 3).coeff k = 0 := by
      rw [coeff_single_mul, one_mul]; rcases lt_or_eq_of_le hk with hlt | rfl
      · exact (isPowerSeries_iff _).mp (isPowerSeries_pow hαPS 3) _ (by omega)
      · simp [coeff_pow_three_zero, coeff_le_zero_of_V1_ps hαV1 hαPS le_rfl]
    have hAα : (HahnSeries.C A * single (3 : ℤ) 1 * α).coeff k = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_single_mul, one_mul,
        coeff_le_zero_of_V1_ps hαV1 hαPS (by omega), mul_zero]
    have hAδ : (HahnSeries.C A * single (2 : ℤ) 1 * δ).coeff k = A * δ.coeff (k - 2) := by
      rw [mul_assoc, coeff_C_mul, coeff_single_mul, one_mul]
    simp only [F, HahnSeries.coeff_sub, hα3, hAα, hAδ, sub_zero]
  have hδ0 : δ.coeff 0 = β.coeff (-1) := by simp [δ, coeff_single_mul]
  have hδ1 : δ.coeff 1 = 0 := by
    simp [δ, coeff_single_mul, (mem_subspaceV2_iff_coeff β).mp hβV2 0 (by omega)]
  have hδ3_3 : (δ ^ 3).coeff 3 = 0 := by
    rw [show (3 : ℤ) = 3 * 1 from rfl, coeff_pow_three_mul_three, hδ1, zero_pow three_ne_zero]
  refine ⟨fun n hn ↦ hdeq n ▸ (isPowerSeries_iff _).mp hFPS _ (by omega), ?_, ?_, ?_, ?_⟩
  · rw [hdeq, show (-3 : ℤ) + 3 = 0 from rfl, hF 0 (by omega), coeff_zero_mul_ps hPPS hu2PS,
      hP.1, hu2.1, coeff_pow_three_zero, hδ0, (isPowerSeries_iff δ).mp hδPS _ (by omega),
      mul_zero]; ring
  · rw [hdeq, show (-2 : ℤ) + 3 = 1 from rfl, hF 1 (by omega), coeff_one_mul_ps hPPS hu2PS, hP.1,
      hP.2.1, hu2.1, hu2.2.1, coeff_pow_three_of_not_dvd δ (by omega),
      (isPowerSeries_iff δ).mp hδPS _ (by omega), mul_zero]; ring
  · rw [hdeq, show (-1 : ℤ) + 3 = 2 from rfl, hF 2 (by omega), coeff_two_mul_ps hPPS hu2PS, hP.1,
      hP.2.1, hP.2.2.1, hu2.1, hu2.2.1, hu2.2.2.1, coeff_pow_three_of_not_dvd δ (by omega),
      sub_self, hδ0]
    linear_combination -(c ^ 2 * A * α.coeff 1 * β.coeff (-1)) * CharP.cast_eq_zero K 3
  · rw [hdeq, zero_add, hF 3 le_rfl, coeff_three_mul_ps hPPS hu2PS, hP.1, hP.2.1, hP.2.2.1,
      hP.2.2.2, hu2.1, hu2.2.1, hu2.2.2.1, hu2.2.2.2, hδ3_3, show (3 : ℤ) - 2 = 1 from rfl, hδ1,
      mul_zero]; ring

/-- For `B = 0`, `α ∈ V₁ ∩ K[[X]]`, `β ∈ V₂ ∩ (1/X) K[[X]]`, `ψ.coeff n = 0` for `n < -3`. -/
theorem psiSeries_coeff_lt_neg_three_of_B_zero (A c : K) {α β : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K)
    (hβpole : IsInPoleOneSubmodule β) {n : ℤ} (hn : n < -3) :
    (psiSeries A 0 c α β).coeff n = 0 :=
  (psiSeries_B_zero_decomp A c hαV1 hαPS hβV2 hβpole).1 n hn
/-- Exact formula for `(psiSeries A 0 c α β).coeff (-3)`: `c^2 A β_{-1}^2 - β_{-1}^3`. -/
theorem psiSeries_coeff_neg_three (A c : K) {α β : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K)
    (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K) (hβpole : IsInPoleOneSubmodule β) :
    (psiSeries A 0 c α β).coeff (-3) = c ^ 2 * A * (β.coeff (-1)) ^ 2 - (β.coeff (-1)) ^ 3 :=
  (psiSeries_B_zero_decomp A c hαV1 hαPS hβV2 hβpole).2.1
/-- Exact formula for `(psiSeries A 0 c α β).coeff (-2)`: always `0`. -/
theorem psiSeries_coeff_neg_two (A c : K) {α β : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K)
    (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K) (hβpole : IsInPoleOneSubmodule β) :
    (psiSeries A 0 c α β).coeff (-2) = 0 :=
  (psiSeries_B_zero_decomp A c hαV1 hαPS hβV2 hβpole).2.2.1
/-- Exact formula for `(psiSeries A 0 c α β).coeff (-1)`: LHS of `CompatC3`. -/
theorem psiSeries_coeff_neg_one (A c : K) {α β : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K)
    (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K) (hβpole : IsInPoleOneSubmodule β) :
    (psiSeries A 0 c α β).coeff (-1) =
      c ^ 2 * ((β.coeff (-1)) ^ 2 + A * α.coeff 1 * β.coeff (-1)) - A * β.coeff (-1) :=
  (psiSeries_B_zero_decomp A c hαV1 hαPS hβV2 hβpole).2.2.2.1
/-- Exact formula for `(psiSeries A 0 c α β).coeff 0`: `2 c^2 A β_{-1} β_2` (`CompatC4`). -/
theorem psiSeries_coeff_zero_of_B_zero (A c : K) {α β : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K)
    (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K) (hβpole : IsInPoleOneSubmodule β) :
    (psiSeries A 0 c α β).coeff 0 = 2 * c ^ 2 * A * β.coeff (-1) * β.coeff 2 :=
  (psiSeries_B_zero_decomp A c hαV1 hαPS hβV2 hβpole).2.2.2.2
/-- For `B = 0`, `psiSeries A 0 c α β ∈ K[[X]]` iff `CompatC2 A c β ∧ CompatC3 A c α β`. -/
theorem psiSeries_isPowerSeries_iff_of_B_zero (A c : K) {α β : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α)
    (hβV2 : β ∈ subspaceV2 K) (hβpole : IsInPoleOneSubmodule β) :
    IsPowerSeries (psiSeries A 0 c α β) ↔ CompatC2 A c β ∧ CompatC3 A c α β := by
  rw [isPowerSeries_iff, compatC2_iff, compatC3_iff]
  refine ⟨fun h ↦ ⟨psiSeries_coeff_neg_three A c hαV1 hαPS hβV2 hβpole ▸ h (-3) (by omega),
      psiSeries_coeff_neg_one A c hαV1 hαPS hβV2 hβpole ▸ h (-1) (by omega)⟩,
    fun ⟨h2, h3⟩ n hn ↦ ?_⟩
  rcases lt_trichotomy n (-3) with hlt | rfl | hgt
  · exact psiSeries_coeff_lt_neg_three_of_B_zero A c hαV1 hαPS hβV2 hβpole hlt
  · exact (psiSeries_coeff_neg_three A c hαV1 hαPS hβV2 hβpole).trans h2
  · rcases (by omega : n = -2 ∨ n = -1) with rfl | rfl
    · exact psiSeries_coeff_neg_two A c hαV1 hαPS hβV2 hβpole
    · exact (psiSeries_coeff_neg_one A c hαV1 hαPS hβV2 hβpole).trans h3
/-- Under `CompatC3 A c α β`, `psiSeries A 0 c α β ∈ K[[X]]` iff `CompatC2 A c β`. -/
theorem psiSeries_isPowerSeries_iff_compatC2 (A c : K) {α β : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K)
    (hβpole : IsInPoleOneSubmodule β) (hC3 : CompatC3 A c α β) :
    IsPowerSeries (psiSeries A 0 c α β) ↔ CompatC2 A c β :=
  (psiSeries_isPowerSeries_iff_of_B_zero A c hαV1 hαPS hβV2 hβpole).trans
    ⟨And.left, fun h2 ↦ ⟨h2, hC3⟩⟩
private lemma compatC4_of_cubicPoint {A c : K} {α β γ : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α) (hβV2 : β ∈ subspaceV2 K)
    (hβpole : IsInPoleOneSubmodule β) (hpt : IsPlaneCubicPoint A 0 c α β γ) :
    CompatC4 A c β := ⟨γ.coeff 0, by
  have h0 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) (psi_eq_of_cubicPoint hpt)
  rwa [coeff_zero_cubic_lhs, psiSeries_coeff_zero_of_B_zero A c hαV1 hαPS hβV2 hβpole] at h0⟩
omit [CharP K 3] in
private lemma wondBeta_B_zero_compatC3 {A c : K} (hc : c ≠ 0) (α : K⸨X⸩) :
    CompatC3 A c α (wondBeta A 0 c α) :=
  compatC3_of_compatC1 hc (compatC1_of_wond_B_zero hc (wond_wondBeta (A := A) (B := 0) hc α))
/-- Theorem `\label{space}`(b) forward direction (`B = 0`). -/
theorem space_part_b_forward {A c : K} {η : K⸨X⸩}
    (hη : IsSeparableFormalEndomorphism A 0 c η) :
    alphaPart η ∈ subspaceV1 K ∧ betaPart η ∈ subspaceV2 K ∧ gammaPart η ∈ subspaceV0 K ∧
      IsPowerSeries (alphaPart η) ∧ IsInPoleOneSubmodule (betaPart η) ∧
      IsPowerSeries (gammaPart η) ∧
      IsPlaneCubicPoint A 0 c (alphaPart η) (betaPart η) (gammaPart η) ∧
      CompatC1 A c (alphaPart η) (betaPart η) ∧ CompatC2 A c (betaPart η) ∧
      CompatC3 A c (alphaPart η) (betaPart η) ∧ CompatC4 A c (betaPart η) := by
  rcases (isSeparableFormalEndomorphism_iff A 0 c η).mp hη with ⟨hc, hpole, -, -⟩
  have hαPS := isPowerSeries_alphaPart_of_isInPoleOneSubmodule hpole
  have hβpole := isInPoleOneSubmodule_betaPart hpole
  have hγPS := isPowerSeries_gammaPart_of_isInPoleOneSubmodule hpole
  have hpt := planeCubicPoint_of_separable hη
  have hC1 := compatC1_of_wond_B_zero hc (separableFormalEndomorphism_wond hη)
  refine ⟨alphaPart_mem_V1 η, betaPart_mem_V2 η, gammaPart_mem_V0 η, hαPS, hβpole, hγPS, hpt,
    hC1, ((psiSeries_isPowerSeries_iff_of_B_zero A c (alphaPart_mem_V1 η) hαPS (betaPart_mem_V2 η)
      hβpole).mp (psi_eq_of_cubicPoint hpt ▸ isPowerSeries_add (isPowerSeries_pow hγPS 3)
        (isPowerSeries_mul (isPowerSeries_C A) hγPS))).1, compatC3_of_compatC1 hc hC1,
    compatC4_of_cubicPoint (alphaPart_mem_V1 η) hαPS (betaPart_mem_V2 η) hβpole hpt⟩
/-- Theorem `\label{space}`(b) backward direction (`B = 0`). -/
theorem space_part_b_backward {A c : K} (hA : A ≠ 0) (hc : c ≠ 0) {α β γ : K⸨X⸩}
    (hαV1 : α ∈ subspaceV1 K) (hβV2 : β ∈ subspaceV2 K) (hγV0 : γ ∈ subspaceV0 K)
    (hαPS : IsPowerSeries α) (hβpole : IsInPoleOneSubmodule β) (hγPS : IsPowerSeries γ)
    (hpt : IsPlaneCubicPoint A 0 c α β γ) : IsSeparableFormalEndomorphism A 0 c (α + β + γ) :=
  space_part_a_backward_of_isInPoleOneSubmodule hA hc hαV1 hβV2 hγV0
    (isInPoleOneSubmodule_add (isInPoleOneSubmodule_add hαPS.isInPoleOneSubmodule hβpole)
      hγPS.isInPoleOneSubmodule) hpt
/-- Constructive realization for Theorem `\label{space}`(b) (`B = 0`). -/
theorem space_part_b_of_compat {A c : K} (hA : A ≠ 0) (hc : c ≠ 0)
    {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α)
    (hC2 : CompatC2 A c (wondBeta A 0 c α))
    {k : K} (hk : k ^ 3 + A * k =
      2 * c ^ 2 * A * (wondBeta A 0 c α).coeff (-1) * (wondBeta A 0 c α).coeff 2) :
    let β := wondBeta A 0 c α; let γ := detgammaSeries A (psiSeries A 0 c α β) k
    IsSeparableFormalEndomorphism A 0 c (α + β + γ) ∧ alphaPart (α + β + γ) = α ∧
      betaPart (α + β + γ) = β ∧ gammaPart (α + β + γ) = γ ∧ γ.coeff 0 = k := by
  have hβV2 := wondBeta_mem_V2 (A := A) (B := 0) (c := c) hαV1
  have hβpole := wondBeta_isInPoleOneSubmodule (A := A) hc hαV1 hαPS
  exact space_compat_core hA hc hαV1 hαPS hβpole ((psiSeries_isPowerSeries_iff_compatC2 A c hαV1
    hαPS hβV2 hβpole (wondBeta_B_zero_compatC3 hc α)).mpr hC2)
    ((psiSeries_coeff_zero_of_B_zero A c hαV1 hαPS hβV2 hβpole).symm ▸ hk)
/-- Theorem `\label{space}`(b) constructive equivalence (`B = 0`). -/
theorem space_part_b_construct {A c : K} (hA : A ≠ 0) (hc : c ≠ 0)
    {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α) :
    (∃ γ : K⸨X⸩, γ ∈ subspaceV0 K ∧ IsPowerSeries γ ∧
      IsPlaneCubicPoint A 0 c α (wondBeta A 0 c α) γ) ↔
    CompatC2 A c (wondBeta A 0 c α) ∧ CompatC4 A c (wondBeta A 0 c α) := by
  set β := wondBeta A 0 c α; have hβV2 := wondBeta_mem_V2 (A := A) (B := 0) (c := c) hαV1
  have hβpole := wondBeta_isInPoleOneSubmodule (A := A) hc hαV1 hαPS
  refine ⟨fun ⟨γ, _, hγPS, hpt⟩ ↦ ⟨(psiSeries_isPowerSeries_iff_compatC2 A c hαV1 hαPS hβV2
      hβpole (wondBeta_B_zero_compatC3 hc α)).mp (psi_eq_of_cubicPoint hpt ▸
      isPowerSeries_add (isPowerSeries_pow hγPS 3) (isPowerSeries_mul (isPowerSeries_C A) hγPS)),
    compatC4_of_cubicPoint hαV1 hαPS hβV2 hβpole hpt⟩, fun ⟨hC2, k, hk⟩ ↦ ?_⟩
  have hres := space_part_b_of_compat hA hc hαV1 hαPS hC2 hk
  have hfwd := space_part_b_forward hres.1; rw [hres.2.1, hres.2.2.1, hres.2.2.2.1] at hfwd
  exact ⟨_, hfwd.2.2.1, hfwd.2.2.2.2.2.1, hfwd.2.2.2.2.2.2.1⟩
/-- For `B = 0`, `α ∈ V₁ ∩ K[[X]]`: `∃ η` with `α_η = α` iff `CompatC2 ∧ CompatC4`. -/
theorem exists_separableFormalEndomorphism_B_zero_iff {A c : K} (hA : A ≠ 0) (hc : c ≠ 0)
    {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α) :
    (∃ η : K⸨X⸩, IsSeparableFormalEndomorphism A 0 c η ∧ alphaPart η = α) ↔
    CompatC2 A c (wondBeta A 0 c α) ∧ CompatC4 A c (wondBeta A 0 c α) := by
  refine ⟨fun ⟨η, hη, h⟩ ↦ ?_, fun ⟨hC2, k, hk⟩ ↦ ?_⟩
  · subst h; have hfwd := space_part_b_forward hη
    rw [← wond_beta_of_alpha hc (separableFormalEndomorphism_wond hη)]
    exact ⟨hfwd.2.2.2.2.2.2.2.2.1, hfwd.2.2.2.2.2.2.2.2.2.2⟩
  · have hres := space_part_b_of_compat hA hc hαV1 hαPS hC2 hk; exact ⟨_, hres.1, hres.2.1⟩
end TheoremSpacePartB

section Section2_3Algorithm
variable {K : Type*} [Field K]
/-- Compatibility predicate for the Section 2.3 algorithm (`art_MB.tex` L566–L579). -/
def AlgorithmCompat (A B c : K) (α : K⸨X⸩) (k : K) : Prop :=
  (B ≠ 0 → k ^ 3 + A * k = c ^ 2 * B * (α.coeff 1) ^ 2 - B) ∧
  (B = 0 → CompatC2 A c (wondBeta A 0 c α) ∧
    k ^ 3 + A * k = 2 * c ^ 2 * A * (wondBeta A 0 c α).coeff (-1) * (wondBeta A 0 c α).coeff 2)
/-- Definitional unfolding of `AlgorithmCompat`. -/
theorem algorithmCompat_def (A B c : K) (α : K⸨X⸩) (k : K) : AlgorithmCompat A B c α k =
    ((B ≠ 0 → k ^ 3 + A * k = c ^ 2 * B * (α.coeff 1) ^ 2 - B) ∧
     (B = 0 → CompatC2 A c (wondBeta A 0 c α) ∧ k ^ 3 + A * k =
       2 * c ^ 2 * A * (wondBeta A 0 c α).coeff (-1) * (wondBeta A 0 c α).coeff 2)) := by rfl
/-- Expanded characterization of `AlgorithmCompat`. -/
@[simp] theorem algorithmCompat_iff (A B c : K) (α : K⸨X⸩) (k : K) :
    AlgorithmCompat A B c α k ↔
      (B ≠ 0 → k ^ 3 + A * k = c ^ 2 * B * (α.coeff 1) ^ 2 - B) ∧
      (B = 0 → (c ^ 2 * A * ((wondBeta A 0 c α).coeff (-1)) ^ 2 -
          ((wondBeta A 0 c α).coeff (-1)) ^ 3 = 0) ∧ k ^ 3 + A * k =
        2 * c ^ 2 * A * (wondBeta A 0 c α).coeff (-1) * (wondBeta A 0 c α).coeff 2) := Iff.rfl
/-- Constructive Section 2.3 algorithm (`art_MB.tex` L566–L579): `η = α + β + γ`. -/
noncomputable def algorithmEndomorphism (A B c : K) (α : K⸨X⸩) (k : K) : K⸨X⸩ :=
  let β := wondBeta A B c α; α + β + detgammaSeries A (psiSeries A B c α β) k
/-- Definitional unfolding of `algorithmEndomorphism`. -/
theorem algorithmEndomorphism_def (A B c : K) (α : K⸨X⸩) (k : K) :
    algorithmEndomorphism A B c α k = α + wondBeta A B c α +
      detgammaSeries A (psiSeries A B c α (wondBeta A B c α)) k := by rfl
variable [CharP K 3]
/-- Specification of `algorithmEndomorphism` in the case `B ≠ 0`. -/
theorem algorithmEndomorphism_spec_of_B_ne_zero {A B c : K} (hA : A ≠ 0) (hB : B ≠ 0)
    (hc : c ≠ 0) {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α)
    {k : K} (hk : k ^ 3 + A * k = c ^ 2 * B * (α.coeff 1) ^ 2 - B) :
    let η := algorithmEndomorphism A B c α k
    IsSeparableFormalEndomorphism A B c η ∧ alphaPart η = α ∧
      betaPart η = wondBeta A B c α ∧ (gammaPart η).coeff 0 = k := by
  have h := space_part_a_of_compat hA hB hc hαV1 hαPS hk; rw [algorithmEndomorphism_def]
  exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact h.2.2.2.2⟩
/-- Specification of `algorithmEndomorphism` in the case `B = 0`. -/
theorem algorithmEndomorphism_spec_of_B_zero {A c : K} (hA : A ≠ 0) (hc : c ≠ 0)
    {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α)
    (hC2 : CompatC2 A c (wondBeta A 0 c α)) {k : K} (hk : k ^ 3 + A * k =
      2 * c ^ 2 * A * (wondBeta A 0 c α).coeff (-1) * (wondBeta A 0 c α).coeff 2) :
    let η := algorithmEndomorphism A 0 c α k
    IsSeparableFormalEndomorphism A 0 c η ∧ alphaPart η = α ∧
      betaPart η = wondBeta A 0 c α ∧ (gammaPart η).coeff 0 = k := by
  have h := space_part_b_of_compat hA hc hαV1 hαPS hC2 hk; rw [algorithmEndomorphism_def]
  exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact h.2.2.2.2⟩
/-- Unified specification of the Section 2.3 algorithm (`art_MB.tex` L566–L579). -/
theorem algorithmEndomorphism_spec {A B c : K} (hA : A ≠ 0) (hc : c ≠ 0)
    {α : K⸨X⸩} (hαV1 : α ∈ subspaceV1 K) (hαPS : IsPowerSeries α)
    {k : K} (hk : AlgorithmCompat A B c α k) :
    let η := algorithmEndomorphism A B c α k
    IsSeparableFormalEndomorphism A B c η ∧ alphaPart η = α ∧
      betaPart η = wondBeta A B c α ∧ (gammaPart η).coeff 0 = k := by
  rw [algorithmCompat_def] at hk; by_cases hB : B = 0
  · subst hB; exact algorithmEndomorphism_spec_of_B_zero hA hc hαV1 hαPS (hk.2 rfl).1 (hk.2 rfl).2
  · exact algorithmEndomorphism_spec_of_B_ne_zero hA hB hc hαV1 hαPS (hk.1 hB)
/-- Completeness of the Section 2.3 algorithm when `A ≠ 0`. -/
theorem exists_algorithmEndomorphism_of_separableFormalEndomorphism {A B c : K} (hA : A ≠ 0)
    {η : K⸨X⸩} (hη : IsSeparableFormalEndomorphism A B c η) :
    η = algorithmEndomorphism A B c (alphaPart η) ((gammaPart η).coeff 0) ∧
      AlgorithmCompat A B c (alphaPart η) ((gammaPart η).coeff 0) := by
  rcases (isSeparableFormalEndomorphism_iff A B c η).mp hη with ⟨hc, hpole, -, -⟩
  have hαPS := isPowerSeries_alphaPart_of_isInPoleOneSubmodule hpole
  have hγPS := isPowerSeries_gammaPart_of_isInPoleOneSubmodule hpole
  have hwond := separableFormalEndomorphism_wond hη; have hβeq := wond_beta_of_alpha hc hwond
  have hψ := psi_eq_of_cubicPoint (planeCubicPoint_of_separable hη)
  have h0ψ : ((gammaPart η).coeff 0) ^ 3 + A * (gammaPart η).coeff 0 =
      (psiSeries A B c (alphaPart η) (betaPart η)).coeff 0 := by
    have h0 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) hψ; rwa [coeff_zero_cubic_lhs] at h0
  have hγeq := detgamma_unique_of_coeff_zero_eq hA (gammaPart_mem_V0 η) hγPS hψ
    (detgammaSeries_mem_V0 A _ _) (detgammaSeries_isPowerSeries A _ _) (detgammaSeries_eq hA
      (psiSeries_mem_V0 (alphaPart_mem_V1 η) (betaPart_mem_V2 η) hwond)
      (hψ ▸ isPowerSeries_add (isPowerSeries_pow hγPS 3)
        (isPowerSeries_mul (isPowerSeries_C A) hγPS)) h0ψ)
    (detgammaSeries_coeff_zero A _ _).symm
  refine ⟨by rw [algorithmEndomorphism_def, ← hβeq, ← hγeq, alphaPart_add_betaPart_add_gammaPart],
    (algorithmCompat_iff _ _ _ _ _).mpr ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩⟩
  · rwa [psiSeries_coeff_zero_of_isPowerSeries A B c (alphaPart_mem_V1 η) hαPS
      (betaPart_mem_V2 η) (beta_isPowerSeries_of_wond hc hB hαPS
        (isInPoleOneSubmodule_betaPart hpole) hwond)] at h0ψ
  · subst hB; rw [psiSeries_coeff_zero_of_B_zero A c (alphaPart_mem_V1 η) hαPS
      (betaPart_mem_V2 η) (isInPoleOneSubmodule_betaPart hpole)] at h0ψ
    rw [← hβeq]; exact ⟨(space_part_b_forward hη).2.2.2.2.2.2.2.2.1, h0ψ⟩
end Section2_3Algorithm
end Papers.arxiv_2509_00427
