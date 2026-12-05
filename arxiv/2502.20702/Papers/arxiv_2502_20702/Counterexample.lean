module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I.D. Shkredov, "On common energies and
   sumsets II", arXiv:2502.20702, https://arxiv.org/abs/2502.20702, DOI:
   https://doi.org/10.1016/j.disc.2026.115296. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CommonEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2502_20702.BridgeConstruction
import Papers.arxiv_2502_20702.MainBound

/-!
# Shkredov's Bridge-Set Counterexample and Introduction Main Theorem

Formalization of Shkredov's quantitative bridge-set lower bound (Section 4) and the combined
introduction upper and lower bounds (Section 1) from `main.tex`:

1. Quantitative bridge-set lower bounds (`Papers.arxiv_2502_20702.exists_bridgeSet_constr`,
   `Papers.arxiv_2502_20702.exists_bridgeSet_constr_min`) over `Fin n → ZMod p` for every integer
   `2 < p`,
   producing arbitrarily large disjoint common energy ratio `D := disjointAddCommonEnergyRatio A`
   satisfying both `c * |A| * (log (log |A|)) ^ 2 / (log |A|) ^ 2 ≤ σ[A]` and
   `exp (c * D ^ (1 / 4) * log D) ≤ σ[A]` with uniform `c = 1 / 90`.
2. Repaired introduction theorem (`Papers.arxiv_2502_20702.main_intr`, together with standalone
upper bounds
   `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy`,
   `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le`, lower
   bound
   `Papers.arxiv_2502_20702.main_intr_lower_bound`, and concrete witnesses on `ℤ`).
3. Sharpness checks (`Papers.arxiv_2502_20702.main_intr_k_zero_sharpness`,
   `Papers.arxiv_2502_20702.main_intr_k_nonpos_sharpness`) for the positivity hypothesis
   `0 < K` and the `K = 1` source-erratum counterexample
   (`Papers.arxiv_2502_20702.erratum_main_intr_log_one`) showing why `max 1 (log K)` (or
   `exp 1 ≤ K`) is needed in the introduction upper bound.

## Main declarations

* `Papers.arxiv_2502_20702.exists_bridgeSet_constr`: quantitative bridge-set construction over
  `ZMod p` (`2 < p`)
  with `16 ≤ #A`, `K₀ ≤ D`, `Real.exp 1 ≤ D`, and both asymptotic lower bounds on `σ[A]`.
* `Papers.arxiv_2502_20702.exists_bridgeSet_constr_min`: `min`-form lower bound matching
  `\label{f:constr}`.
* `Papers.arxiv_2502_20702.main_intr_k_zero_sharpness`,
  `Papers.arxiv_2502_20702.main_intr_k_nonpos_sharpness`: sharpness checks on `ℤ` at `K = 0` and
  `K ≤ 0` for the explicit `0 < K` hypothesis.
* `Papers.arxiv_2502_20702.erratum_main_intr_log_one`: counterexample on `ℤ` at `K = 1`.
* `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy`,
  `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_exists`: repaired
  introduction upper bound
  from the disjoint partition energy hypothesis for `0 < K`.
* `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le`,
  `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le_exists`:
  unshifted
  `Real.log K` upper bound when `Real.exp 1 ≤ K`.
* `Papers.arxiv_2502_20702.main_intr_lower_bound`: bridge-set lower bound matching
  `\label{f:main_intr_3}` in
  `Fin n → ZMod 3`.
* `Papers.arxiv_2502_20702.main_intr`: combined upper and lower bound theorem matching
  `\label{t:main_intr}`.
* `Papers.arxiv_2502_20702.main_intr_witness_int`,
  `Papers.arxiv_2502_20702.main_intr_exp_witness_int`: concrete non-vacuity
  witnesses on `ℤ` (`{0, 1, 2}` at `K = 1` and `{2 ^ 0, ..., 2 ^ 11}` at `K = 3`).

## Source correspondence

* `main.tex`:
  - `\label{t:constr}`:
    `Papers.arxiv_2502_20702.exists_bridgeSet_constr`,
    `Papers.arxiv_2502_20702.exists_bridgeSet_constr_min`.
  - `\label{t:main_intr}`:
    `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy`,
    `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_exists`,
    `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le`,
    `Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le_exists`,
    `Papers.arxiv_2502_20702.main_intr_lower_bound`, `Papers.arxiv_2502_20702.main_intr`,
    `Papers.arxiv_2502_20702.main_intr_witness_int`,
    `Papers.arxiv_2502_20702.main_intr_exp_witness_int`.

## Formalization Notes

1. `\label{t:main_intr}` writes unshifted `\log^2 K` in
   `\exp(O(K^{1/3} \log^2 K))` without shifting `\log K` away from `0` (or requiring `K ≥ e`).
   For the 4-element Sidon set `A = {0, 1, 3, 7} : Finset ℤ` and `K = 1 > 0`, the partition
   condition `\label{f:main_intr_1}` holds for every disjoint union `X ∪ Y = A`, yet
   `(Real.log 1) ^ 2 = 0` collapses `Real.exp (C * K ^ (1 / 3) * (Real.log K) ^ 2)` to
   `1 < 5 / 2 = σ[A]` for every `C : ℝ` (`Papers.arxiv_2502_20702.erratum_main_intr_log_one`).
   Using `max 1 (Real.log K)` for `0 < K` (or assuming `Real.exp 1 ≤ K`) repairs
   `\label{f:main_intr_2}`.
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Papers.arxiv_2502_20702

open Finset

section Helpers

private lemma exp_rpow_max_log_mono {C x y : ℝ} (hC : 0 ≤ C) (hx : 0 < x) (hxy : x ≤ y) :
    Real.exp (C * x ^ (1 / 3 : ℝ) * (max 1 (Real.log x)) ^ 2) ≤
      Real.exp (C * y ^ (1 / 3 : ℝ) * (max 1 (Real.log y)) ^ 2) := by
  have hy : 0 < y := hx.trans_le hxy
  have hxpow : x ^ (1 / 3 : ℝ) ≤ y ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hx.le hxy (by norm_num)
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  have hmax : max 1 (Real.log x) ≤ max 1 (Real.log y) := max_le_max le_rfl hlog
  have hmax_nn : 0 ≤ max 1 (Real.log x) := le_trans zero_le_one (le_max_left _ _)
  have hxpow_nn : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx.le _
  have hsq : (max 1 (Real.log x)) ^ 2 ≤ (max 1 (Real.log y)) ^ 2 :=
    pow_le_pow_left₀ hmax_nn hmax 2
  have hmul_nn : 0 ≤ C * y ^ (1 / 3 : ℝ) := mul_nonneg hC (Real.rpow_nonneg hy.le _)
  exact Real.exp_le_exp.2 (by gcongr)

private lemma two_pow_add_one_le_three_pow {r : ℕ} (hr : 1 ≤ r) : 2 ^ r + 1 ≤ 3 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hr with h1 | hgt
    · cases h1; norm_num
    · have := ih (by omega)
      rw [pow_succ', pow_succ']
      omega

private lemma four_mul_add_five_le_three_pow {r : ℕ} (hr : 3 ≤ r) : 4 * r + 5 ≤ 3 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hr with h3 | hgt
    · cases h3; norm_num
    · have hih := ih (by omega)
      have h3r : 27 ≤ 3 ^ r :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ r))
      rw [pow_succ']
      omega

private lemma disjointAddCommonEnergyRatio_le_of_forall
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {K : ℝ} (hK : 0 < K)
    (hE : ∀ X Y : Finset G, Disjoint X Y → X ∪ Y = A →
      (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) :
    disjointAddCommonEnergyRatio A ≤ K := by
  rw [disjointAddCommonEnergyRatio_le_iff]
  intro X Y hXY hU
  by_cases hX : X.Nonempty
  · by_cases hY : Y.Nonempty
    · have hAne : A.Nonempty := hX.mono (hU ▸ subset_union_left)
      have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hAne.card_pos
      have hEpos : (0 : ℝ) < E[X, Y] := by exact_mod_cast addEnergy_pos hX hY
      have h1 := (div_le_iff₀ (mul_pos hK hApos)).1 (hE X Y hXY hU)
      exact (div_le_iff₀ (mul_pos hApos hEpos)).2 (by linarith)
    · rw [not_nonempty_iff_eq_empty.1 hY]
      simp [hK.le]
  · rw [not_nonempty_iff_eq_empty.1 hX]
    simp [hK.le]

private lemma forall_disjoint_addEnergy_of_ratio_le
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {K : ℝ}
    (hA : A.Nonempty) (hK : 0 < K) (hD : disjointAddCommonEnergyRatio A ≤ K) :
    ∀ X Y : Finset G, Disjoint X Y → X ∪ Y = A →
      (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ) := by
  intro X Y hXY hU
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have h1 := card_pow_mul_le_disjointAddCommonEnergyRatio hXY hU
  have h2 : (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 ≤ (E[X, Y] : ℝ) * (K * (#A : ℝ)) := by
    calc (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2
        ≤ disjointAddCommonEnergyRatio A * (#A : ℝ) * (E[X, Y] : ℝ) := h1
      _ ≤ K * (#A : ℝ) * (E[X, Y] : ℝ) := by gcongr
      _ = (E[X, Y] : ℝ) * (K * (#A : ℝ)) := by ring
  exact (div_le_iff₀ (mul_pos hK hApos)).2 h2

private lemma two_pow_int_inj : Function.Injective (fun k : ℕ ↦ (2 : ℤ) ^ k) := by
  intro a b h
  dsimp only at h
  have hnat : (2 : ℕ) ^ a = 2 ^ b := by exact_mod_cast h
  exact Nat.pow_right_injective (by norm_num) hnat

private lemma two_pow_add_two_pow_inj {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : (2 : ℤ) ^ a + (2 : ℤ) ^ b = (2 : ℤ) ^ c + (2 : ℤ) ^ d) : a = c ∧ b = d := by
  wlog hac : a ≤ c generalizing a b c d
  · have hca : c ≤ a := le_of_not_ge hac
    obtain ⟨hc, hd⟩ := this hcd hab heq.symm hca
    exact ⟨hc.symm, hd.symm⟩
  have hnat : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d := by exact_mod_cast heq
  obtain rfl | hlt := eq_or_lt_of_le hac
  · exact ⟨rfl, Nat.pow_right_injective (by norm_num) (by omega : 2 ^ b = 2 ^ d)⟩
  · exfalso
    have hdiv1 : 2 ^ (a + 1) ∣ 2 ^ c + 2 ^ d :=
      dvd_add (Nat.pow_dvd_pow 2 hlt) (Nat.pow_dvd_pow 2 (hlt.trans hcd))
    have hdiv3 : 2 ^ (a + 1) ∣ 2 ^ a :=
      (Nat.dvd_add_left (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hab))).1 (hnat ▸ hdiv1)
    have hle : 2 ^ (a + 1) ≤ 2 ^ a := Nat.le_of_dvd (by positivity) hdiv3
    have : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self a)
    omega

end Helpers

section BridgeConstructionBounds

private lemma bridgeSet_card_log_bound {p r k d₁ : ℕ} [NeZero p] (hk : 121 ≤ k)
    (hd : d₁ = r * (k - 1)) (h2k : 2 * k ≤ p ^ r - 1) (hMp1_le : p ^ r ≤ 2 * k + 2) :
    (1 / 90 : ℝ) * (#(bridgeSet p r k d₁) : ℝ) *
      (Real.log (Real.log (#(bridgeSet p r k d₁) : ℝ))) ^ 2 /
        (Real.log (#(bridgeSet p r k d₁) : ℝ)) ^ 2 ≤ (σ[bridgeSet p r k d₁] : ℝ) := by
  let A := bridgeSet p r k d₁
  let M : ℕ := p ^ r - 1
  have hbounds := bridgeSet_constr_bounds (p := p) (r := r) (k := k) (d₁ := d₁)
    (by omega) hd.ge h2k
  have hp_pow : (p : ℝ) ^ d₁ = ((M : ℝ) + 1) ^ (k - 1) := by
    have hMp1 : (M : ℝ) + 1 = (p : ℝ) ^ r := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ p ^ r)
    rw [hd, pow_mul, hMp1]
  have h2k_le_Mp1 : 2 * (k : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 2 * k ≤ M + 1)
  have hMp1_le_3k : (M : ℝ) + 1 ≤ 3 * (k : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 3 * k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hA_lb : (2 * (k : ℝ)) ^ (k - 1) ≤ (#A : ℝ) := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    calc (2 * (k : ℝ)) ^ (k - 1) = 1 * (2 * (k : ℝ)) ^ (k - 1) := (one_mul _).symm
      _ ≤ ((k : ℝ) / 2) * ((M : ℝ) + 1) ^ (k - 1) := by gcongr
      _ = ((k : ℝ) / 2) * (p : ℝ) ^ d₁ := by rw [hp_pow]
      _ ≤ (#A : ℝ) := hbounds.1
  have hA_ub : (#A : ℝ) ≤ (3 * (k : ℝ)) ^ k := by
    calc (#A : ℝ) ≤ (k : ℝ) * (p : ℝ) ^ d₁ := hbounds.2.1
      _ = (k : ℝ) * ((M : ℝ) + 1) ^ (k - 1) := by rw [hp_pow]
      _ ≤ (3 * (k : ℝ)) * (3 * (k : ℝ)) ^ (k - 1) := by gcongr; linarith
      _ = (3 * (k : ℝ)) ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hA_pos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (by positivity) hA_lb
  have hlog2k_ge1 : 1 ≤ Real.log (2 * (k : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ 2 * k)))
  have hlogA_lb : ((k : ℝ) / 2) * Real.log (2 * (k : ℝ)) ≤ Real.log (#A : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hA_lb
    rw [Real.log_pow] at h1
    have hk_sub : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
      linarith
    exact (mul_le_mul_of_nonneg_right hk_sub (by linarith)).trans h1
  have hlogA_gt : 60 < Real.log (#A : ℝ) := by
    have hk60 : (60 : ℝ) < (k : ℝ) / 2 := by
      have : (121 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1 : (k : ℝ) / 2 ≤ ((k : ℝ) / 2) * Real.log (2 * (k : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hlog2k_ge1
    linarith
  have hlogA_pos : 0 < Real.log (#A : ℝ) := by linarith
  have hloglogA_pos : 0 < Real.log (Real.log (#A : ℝ)) := by
    rw [← Real.log_one]
    exact Real.log_lt_log zero_lt_one (by linarith)
  have hlogA_ub : Real.log (#A : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
    have h1 := Real.log_le_log hA_pos hA_ub
    rw [Real.log_pow] at h1
    have h2 : Real.log (3 * (k : ℝ)) ≤ 3 * (k : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc Real.log (#A : ℝ) ≤ (k : ℝ) * Real.log (3 * (k : ℝ)) := h1
      _ ≤ (k : ℝ) * (3 * (k : ℝ)) := by gcongr
      _ ≤ (2 * (k : ℝ)) ^ 2 := by nlinarith
  have hloglogA_ub : Real.log (Real.log (#A : ℝ)) ≤ 2 * Real.log (2 * (k : ℝ)) := by
    have h1 := Real.log_le_log hlogA_pos hlogA_ub
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hk_le_log : (k : ℝ) ≤ 4 * Real.log (#A : ℝ) / Real.log (Real.log (#A : ℝ)) := by
    rw [le_div_iff₀ hloglogA_pos]
    calc (k : ℝ) * Real.log (Real.log (#A : ℝ))
        ≤ (k : ℝ) * (2 * Real.log (2 * (k : ℝ))) := by gcongr
      _ = 4 * (((k : ℝ) / 2) * Real.log (2 * (k : ℝ))) := by ring
      _ ≤ 4 * Real.log (#A : ℝ) := by gcongr
  have h2k2_le :
      2 * (k : ℝ) ^ 2 ≤ 32 * (Real.log (#A : ℝ)) ^ 2 / (Real.log (Real.log (#A : ℝ))) ^ 2 := by
    have hsq := pow_le_pow_left₀ hk_pos.le hk_le_log 2
    rw [div_pow, mul_pow] at hsq
    calc 2 * (k : ℝ) ^ 2
        ≤ 2 * (4 ^ 2 * (Real.log (#A : ℝ)) ^ 2 / (Real.log (Real.log (#A : ℝ))) ^ 2) := by
          gcongr
      _ = 32 * (Real.log (#A : ℝ)) ^ 2 / (Real.log (Real.log (#A : ℝ))) ^ 2 := by ring
  have hdiv_le :
      (1 / 32 : ℝ) * (#A : ℝ) * (Real.log (Real.log (#A : ℝ))) ^ 2 / (Real.log (#A : ℝ)) ^ 2 ≤
        (#A : ℝ) / (2 * (k : ℝ) ^ 2) := by
    rw [show (1 / 32 : ℝ) * (#A : ℝ) * (Real.log (Real.log (#A : ℝ))) ^ 2 /
          (Real.log (#A : ℝ)) ^ 2 =
        (#A : ℝ) / (32 * (Real.log (#A : ℝ)) ^ 2 / (Real.log (Real.log (#A : ℝ))) ^ 2) by
      field_simp]
    exact div_le_div_of_nonneg_left hA_pos.le (by positivity) h2k2_le
  have h90_le :
      (1 / 90 : ℝ) * (#A : ℝ) * (Real.log (Real.log (#A : ℝ))) ^ 2 / (Real.log (#A : ℝ)) ^ 2 ≤
        (1 / 32 : ℝ) * (#A : ℝ) * (Real.log (Real.log (#A : ℝ))) ^ 2 / (Real.log (#A : ℝ)) ^ 2 := by
    have h90 : (1 / 90 : ℝ) ≤ 1 / 32 := by norm_num
    rw [mul_div_assoc, mul_assoc (1 / 90 : ℝ), mul_div_assoc, mul_assoc (1 / 32 : ℝ)]
    exact mul_le_mul_of_nonneg_right h90 (by positivity)
  exact h90_le.trans (hdiv_le.trans (hbounds.2.2.2.2 hd))

private lemma bridgeSet_exp_energy_bound {p r k d₁ : ℕ} [NeZero p] (hk : 121 ≤ k)
    (hdk : r * (k - 1) ≤ d₁) (h2k : 2 * k ≤ p ^ r - 1) (hM242 : 242 ≤ p ^ r - 1)
    (hM3k : p ^ r - 1 ≤ 3 * (k - 2))
    (hD_exp : Real.exp 1 ≤ disjointAddCommonEnergyRatio (bridgeSet p r k d₁)) :
    Real.exp ((1 / 90 : ℝ) * (disjointAddCommonEnergyRatio (bridgeSet p r k d₁)) ^ (1 / 4 : ℝ) *
      Real.log (disjointAddCommonEnergyRatio (bridgeSet p r k d₁))) ≤
        (σ[bridgeSet p r k d₁] : ℝ) := by
  let A := bridgeSet p r k d₁
  let D := disjointAddCommonEnergyRatio A
  let M : ℕ := p ^ r - 1
  have hbounds := bridgeSet_constr_bounds (p := p) (r := r) (k := k) (d₁ := d₁)
    (by omega) hdk h2k
  have hD_le : D ≤ 512 * (M : ℝ) ^ 4 := hbounds.2.2.1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_le_M : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : k ≤ M)
  have hD1 : 1 ≤ D := (by linarith [Real.exp_one_gt_two] : (1 : ℝ) ≤ Real.exp 1).trans hD_exp
  have hDpos : 0 < D := by linarith
  have hD_rpow : D ^ (1 / 4 : ℝ) ≤ 5 * (M : ℝ) := by
    have h512 : 512 * (M : ℝ) ^ 4 ≤ (5 * (M : ℝ)) ^ 4 := by rw [mul_pow]; gcongr; norm_num
    calc D ^ (1 / 4 : ℝ) ≤ ((5 * (M : ℝ)) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hDpos.le (hD_le.trans h512) (by norm_num)
      _ = ((5 * (M : ℝ)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by norm_cast
      _ = (5 * (M : ℝ)) ^ ((4 : ℝ) * (1 / 4 : ℝ)) :=
          (Real.rpow_mul (by positivity) _ _).symm
      _ = 5 * (M : ℝ) := by norm_num
  have hD_log : Real.log D ≤ 6 * Real.log (M : ℝ) := by
    have h512M : 512 * (M : ℝ) ^ 4 ≤ (M : ℝ) ^ 6 := by
      have h242 : (512 : ℝ) ≤ (M : ℝ) ^ 2 := by
        have : (242 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM242
        nlinarith
      calc 512 * (M : ℝ) ^ 4 ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 4 := by gcongr
        _ = (M : ℝ) ^ 6 := by ring
    have h1 := Real.log_le_log hDpos (hD_le.trans h512M)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hexp_arg :
      (1 / 90 : ℝ) * D ^ (1 / 4 : ℝ) * Real.log D ≤ ((k - 2 : ℕ) : ℝ) * Real.log (M : ℝ) := by
    have hM_le : (1 / 3 : ℝ) * (M : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by
      have : (M : ℝ) ≤ 3 * ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hM3k
      linarith
    calc (1 / 90 : ℝ) * D ^ (1 / 4 : ℝ) * Real.log D
        ≤ (1 / 90 : ℝ) * (5 * (M : ℝ)) * (6 * Real.log (M : ℝ)) := by gcongr
      _ = ((1 / 3 : ℝ) * (M : ℝ)) * Real.log (M : ℝ) := by ring
      _ ≤ ((k - 2 : ℕ) : ℝ) * Real.log (M : ℝ) := by gcongr
  have hM_pow_le_σ : (M : ℝ) ^ (k - 2) ≤ (σ[A] : ℝ) := by
    calc (M : ℝ) ^ (k - 2) = (M : ℝ) ^ (k - 1) / (M : ℝ) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
          field_simp
      _ ≤ (M : ℝ) ^ (k - 1) / (k : ℝ) := by gcongr
      _ ≤ (σ[A] : ℝ) := hbounds.2.2.2.1
  calc Real.exp ((1 / 90 : ℝ) * D ^ (1 / 4 : ℝ) * Real.log D)
      ≤ Real.exp (((k - 2 : ℕ) : ℝ) * Real.log (M : ℝ)) := Real.exp_le_exp.2 hexp_arg
    _ = (M : ℝ) ^ (k - 2) := by rw [Real.exp_nat_mul, Real.exp_log hMpos]
    _ ≤ (σ[A] : ℝ) := hM_pow_le_σ

/-- Quantitative lower bounds for Shkredov's bridge-set construction: for any
`2 < p` and any `K₀ : ℝ`, there exist `n : ℕ` and `A : Finset (Fin n → ZMod p)` with `16 ≤ #A`,
`K₀ ≤ D`, `Real.exp 1 ≤ D` (`D := disjointAddCommonEnergyRatio A`), and both
`(1 / 90) * #A * (log (log #A)) ^ 2 / (log #A) ^ 2 ≤ σ[A]` and
`exp ((1 / 90) * D ^ (1 / 4) * log D) ≤ σ[A]`. -/
theorem exists_bridgeSet_constr {p : ℕ} (hp : 2 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ K₀ : ℝ, ∃ (n : ℕ) (A : Finset (Fin n → ZMod p)),
      16 ≤ #A ∧ K₀ ≤ disjointAddCommonEnergyRatio A ∧
      Real.exp 1 ≤ disjointAddCommonEnergyRatio A ∧
      c * (#A : ℝ) * (Real.log (Real.log (#A : ℝ))) ^ 2 / (Real.log (#A : ℝ)) ^ 2 ≤ (σ[A] : ℝ) ∧
      Real.exp (c * (disjointAddCommonEnergyRatio A) ^ (1 / 4 : ℝ) *
        Real.log (disjointAddCommonEnergyRatio A)) ≤ (σ[A] : ℝ) := by
  refine ⟨1 / 90, by norm_num, fun K₀ ↦ ?_⟩
  let K₁ : ℝ := max (Real.exp 1) K₀
  let B : ℝ := Real.exp (2 ^ 15 * K₁ ^ (1 / 3 : ℝ) * (max 1 (Real.log K₁)) ^ 2)
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt B
  let r : ℕ := max 5 r₀
  have hr5 : 5 ≤ r := le_max_left 5 r₀
  have hB_lt : B < (2 : ℝ) ^ r := by
    have h1 : (r₀ : ℝ) < (2 : ℝ) ^ r₀ := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ r₀ ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) (le_max_right 5 r₀)
    linarith
  let M : ℕ := p ^ r - 1
  let k : ℕ := M / 2
  let d₁ : ℕ := r * (k - 1)
  let hpnz : NeZero p := ⟨by omega⟩
  let A := bridgeSet p r k d₁
  have h3r : 3 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp r
  have h3_5 : 243 ≤ 3 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr5)
  have hM242 : 242 ≤ M := by omega
  have hk121 : 121 ≤ k := by dsimp [k]; omega
  have h2k : 2 * k ≤ M := by dsimp [k]; omega
  have hMp1_le : p ^ r ≤ 2 * k + 2 := by dsimp [k, M]; omega
  have h4r5 : 4 * r + 5 ≤ 3 ^ r := four_mul_add_five_le_three_pow (by omega)
  have hrk : r ≤ k - 2 := by dsimp [k, M]; omega
  have hM3k : M ≤ 3 * (k - 2) := by dsimp [k]; omega
  have h2pow_le_M : 2 ^ r ≤ M := by
    have := two_pow_add_one_le_three_pow (by omega : 1 ≤ r)
    omega
  have hbounds := bridgeSet_constr_bounds (p := p) (r := r) (k := k) (d₁ := d₁)
    (by omega) le_rfl h2k
  have hB_lt_σ : B < (σ[A] : ℝ) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_le_M : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : k ≤ M)
    have h2_le_M : (2 : ℝ) ^ r ≤ (M : ℝ) := by exact_mod_cast h2pow_le_M
    have hM_le_pow : (M : ℝ) ≤ (M : ℝ) ^ (k - 2) :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ M)) (by omega)
    have hM_pow_le_σ : (M : ℝ) ^ (k - 2) ≤ (σ[A] : ℝ) := by
      calc (M : ℝ) ^ (k - 2) = (M : ℝ) ^ (k - 1) / (M : ℝ) := by
            rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; field_simp
        _ ≤ (M : ℝ) ^ (k - 1) / (k : ℝ) := by gcongr
        _ ≤ (σ[A] : ℝ) := hbounds.2.2.2.1
    exact hB_lt.trans_le (h2_le_M.trans (hM_le_pow.trans hM_pow_le_σ))
  have hcard16 : 16 ≤ #A := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ d₁ := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    have hk16 : (16 : ℝ) ≤ (k : ℝ) / 2 := by
      have hk_r : (121 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk121
      linarith
    have hA16_r : (16 : ℝ) ≤ (#A : ℝ) :=
      (by linarith : (16 : ℝ) ≤ 16 * 1).trans ((mul_le_mul hk16 hp1 zero_le_one
        (by positivity)).trans hbounds.1)
    exact_mod_cast hA16_r
  have hK₁_lt_D : K₁ < disjointAddCommonEnergyRatio A := by
    have hD_pos : 0 < disjointAddCommonEnergyRatio A :=
      lt_of_lt_of_le (by norm_num) (half_le_disjointAddCommonEnergyRatio (by omega))
    by_contra! hDK₁
    have hσ_le : (σ[A] : ℝ) ≤ B := (addConst_le_exp_disjointAddCommonEnergyRatio A).trans
      (exp_rpow_max_log_mono (by positivity) hD_pos hDK₁)
    linarith
  have hK₀_le : K₀ ≤ disjointAddCommonEnergyRatio A :=
    (le_max_right (Real.exp 1) K₀).trans hK₁_lt_D.le
  have hExp_le : Real.exp 1 ≤ disjointAddCommonEnergyRatio A :=
    (le_max_left (Real.exp 1) K₀).trans hK₁_lt_D.le
  exact ⟨bridgeDim r k d₁, A, hcard16, hK₀_le, hExp_le,
    bridgeSet_card_log_bound hk121 rfl h2k hMp1_le,
    bridgeSet_exp_energy_bound hk121 le_rfl h2k hM242 hM3k hExp_le⟩

/-- Min-form lower bound for Shkredov's bridge-set construction matching `\label{f:constr}`:
for any `2 < p`, there exists `c > 0` such that for every `K₀ : ℝ` there exist `n : ℕ` and
`A : Finset (Fin n → ZMod p)` with `16 ≤ #A`, `K₀ ≤ D`, `Real.exp 1 ≤ D`, and
`min (c * #A * (log (log #A)) ^ 2 / (log #A) ^ 2) (exp (c * D ^ (1 / 4) * log D)) ≤ σ[A]`. -/
theorem exists_bridgeSet_constr_min {p : ℕ} (hp : 2 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ K₀ : ℝ, ∃ (n : ℕ) (A : Finset (Fin n → ZMod p)),
      16 ≤ #A ∧ K₀ ≤ disjointAddCommonEnergyRatio A ∧
      Real.exp 1 ≤ disjointAddCommonEnergyRatio A ∧
      min (c * (#A : ℝ) * (Real.log (Real.log (#A : ℝ))) ^ 2 / (Real.log (#A : ℝ)) ^ 2)
        (Real.exp (c * (disjointAddCommonEnergyRatio A) ^ (1 / 4 : ℝ) *
          Real.log (disjointAddCommonEnergyRatio A))) ≤ (σ[A] : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_bridgeSet_constr hp
  exact ⟨c, hc, fun K₀ ↦ let ⟨n, A, h16, hK₀, hExp, hlog, _⟩ := h K₀
    ⟨n, A, h16, hK₀, hExp, le_trans (min_le_left _ _) hlog⟩⟩

end BridgeConstructionBounds

section MainIntroAndErrata

/-- Sharpness check at `K = 0` on `A = {0, 1, 3, 7} : Finset ℤ` showing that the positivity
hypothesis `0 < K` cannot be dropped in the Lean formalization of `\label{t:main_intr}`:
totalized division by `0` makes `#X ^ 2 * #Y ^ 2 / (K * #A) = 0 ≤ E[X, Y]` hold vacuously for all
partitions, while both the unshifted and shifted upper bounds evaluate to `1 < 5 / 2 = σ[A]` for
every `C : ℝ`. -/
theorem main_intr_k_zero_sharpness (C : ℝ) :
    let A : Finset ℤ := {0, 1, 3, 7}
    let K : ℝ := 0
    (∀ X Y : Finset ℤ, Disjoint X Y → X ∪ Y = A →
      (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) ∧
      Real.exp (C * K ^ (1 / 3 : ℝ) * (Real.log K) ^ 2) < (σ[A] : ℝ) ∧
      Real.exp (C * K ^ (1 / 3 : ℝ) * (max 1 (Real.log K)) ^ 2) < (σ[A] : ℝ) := by
  let A : Finset ℤ := {0, 1, 3, 7}
  have hA4 : #A = 4 := by decide
  have hAA10 : #(A + A) = 10 := by decide
  refine ⟨fun X Y _ _ ↦ by simp, ?_, ?_⟩
  all_goals rw [Real.zero_rpow (by norm_num), cast_addConst, hA4, hAA10]; norm_num

/-- Sharpness check for arbitrary `K ≤ 0` and `C : ℝ` showing that the positivity hypothesis
`0 < K` is necessary: the partition energy hypothesis holds trivially since `K * #A ≤ 0`, while
lacunary geometric sets `{2 ^ 0, ..., 2 ^ (N - 1)}` on `ℤ` satisfy `((N : ℝ) - 1) / 2 ≤ σ[A]`,
exceeding both the unshifted and shifted upper bounds. -/
theorem main_intr_k_nonpos_sharpness (C K : ℝ) (hK : K ≤ 0) :
    ∃ A : Finset ℤ, 2 ≤ #A ∧
      (∀ X Y : Finset ℤ, Disjoint X Y → X ∪ Y = A →
        (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) ∧
      Real.exp (C * K ^ (1 / 3 : ℝ) * (Real.log K) ^ 2) < (σ[A] : ℝ) ∧
      Real.exp (C * K ^ (1 / 3 : ℝ) * (max 1 (Real.log K)) ^ 2) < (σ[A] : ℝ) := by
  let B : ℝ := max (Real.exp (C * K ^ (1 / 3 : ℝ) * (Real.log K) ^ 2))
    (Real.exp (C * K ^ (1 / 3 : ℝ) * (max 1 (Real.log K)) ^ 2))
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * B + 1)
  let N : ℕ := max 2 m
  have hN2 : 2 ≤ N := le_max_left 2 m
  have hB_lt : B < ((N : ℝ) - 1) / 2 := by
    have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 2 m
    linarith
  let f : ℕ → ℤ := fun k ↦ (2 : ℤ) ^ k
  let A : Finset ℤ := (range N).image f
  have hAcard : #A = N := by rw [card_image_of_injective _ two_pow_int_inj, card_range]
  have hpart : ∀ X Y : Finset ℤ, Disjoint X Y → X ∪ Y = A →
      (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ) := by
    intro X Y _ _
    have hdiv : (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg hK (Nat.cast_nonneg _))
    exact hdiv.trans (Nat.cast_nonneg _)
  let P : Finset (ℕ × ℕ) := ((range N).offDiag).filter fun p ↦ p.1 < p.2
  have hP_union : P ∪ P.image Prod.swap = (range N).offDiag := by
    ext ⟨a, b⟩
    simp only [P, mem_union, mem_filter, mem_offDiag, mem_range, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro (⟨hmem, _⟩ | ⟨c, d, ⟨⟨hc, hd, _⟩, _⟩, rfl, rfl⟩)
      · exact hmem
      · exact ⟨hd, hc, by omega⟩
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb, hne⟩, hlt⟩
      · exact Or.inr ⟨b, a, ⟨⟨hb, ha, hne.symm⟩, hgt⟩, rfl, rfl⟩
  have hP_disj : Disjoint P (P.image Prod.swap) := by
    simp only [P, disjoint_left, mem_filter, mem_image, Prod.exists, Prod.swap_prod_mk]
    rintro ⟨a, b⟩ h1 ⟨c, d, h2, heq⟩
    simp only [Prod.mk.injEq] at heq
    omega
  have hP_card : 2 * #P = N * N - N := by
    have h1 := congr_arg card hP_union
    rw [card_union_of_disjoint hP_disj, card_image_of_injective _ Prod.swap_injective,
      offDiag_card, card_range] at h1
    omega
  have hP_le_AA : #P ≤ #(A + A) := by
    refine card_le_card_of_injOn (fun p ↦ f p.1 + f p.2) ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [P, mem_coe, mem_filter, mem_offDiag, mem_range] at hp
      exact add_mem_add (mem_image_of_mem f (mem_range.2 hp.1.1))
        (mem_image_of_mem f (mem_range.2 hp.1.2.1))
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [P, mem_coe, mem_filter] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := two_pow_add_two_pow_inj h₁.2 h₂.2 heq
      rfl
  have hσ_lb : ((N : ℝ) - 1) / 2 ≤ (σ[A] : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hP_real : 2 * (#P : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      have hNle : N ≤ N * N := Nat.le_mul_self N
      have hz : (2 * #P : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
        have hnat : 2 * #P + N = N * N := by omega
        linarith [show (N : ℤ) * ((N : ℤ) - 1) = (N : ℤ) * (N : ℤ) - (N : ℤ) by ring]
      exact_mod_cast hz
    have hAA_lb : (N : ℝ) * ((N : ℝ) - 1) / 2 ≤ (#(A + A) : ℝ) := by
      have : (#P : ℝ) ≤ (#(A + A) : ℝ) := by exact_mod_cast hP_le_AA
      linarith
    rw [cast_addConst, hAcard, le_div_iff₀ hNpos]
    linarith
  refine ⟨A, by omega, hpart, ?_, ?_⟩
  · exact (le_max_left _ _).trans_lt (hB_lt.trans_le hσ_lb)
  · exact (le_max_right _ _).trans_lt (hB_lt.trans_le hσ_lb)

/-- Source erratum counterexample at `K = 1` on `A = {0, 1, 3, 7} : Finset ℤ`: `0 < K` and
`#X ^ 2 * #Y ^ 2 / (K * #A) ≤ E[X, Y]` holds for every disjoint partition `X ∪ Y = A`, yet the
unshifted upper bound gives `Real.exp (C * K ^ (1 / 3) * (Real.log K) ^ 2) = 1 < 5 / 2 = σ[A]`
for every `C : ℝ`. -/
theorem erratum_main_intr_log_one (C : ℝ) :
    let A : Finset ℤ := {0, 1, 3, 7}
    let K : ℝ := 1
    0 < K ∧
      (∀ X Y : Finset ℤ, Disjoint X Y → X ∪ Y = A →
        (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) ∧
      Real.exp (C * K ^ (1 / 3 : ℝ) * (Real.log K) ^ 2) < (σ[A] : ℝ) := by
  let A : Finset ℤ := {0, 1, 3, 7}
  obtain ⟨hM, hlt⟩ := erratum_main_sidon_four C
  have hpart := forall_disjoint_addEnergy_of_ratio_le (A := A) (K := 1)
    ⟨0, by decide⟩ (by norm_num) hM.le
  refine ⟨by norm_num, hpart, ?_⟩
  simpa only [hM] using hlt

/-- Repaired introduction upper bound (`\label{f:main_intr_1}` to `\label{f:main_intr_2}`):
if `0 < K` and every partition `X ∪ Y = A` (`Disjoint X Y`) satisfies
`#X ^ 2 * #Y ^ 2 / (K * #A) ≤ E[X, Y]`, then
`(σ[A] : ℝ) ≤ Real.exp (2 ^ 15 * K ^ (1 / 3 : ℝ) * (max 1 (Real.log K)) ^ 2)`. -/
theorem addConst_le_exp_of_forall_disjoint_addEnergy
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K : ℝ} (hK : 0 < K)
    (hE : ∀ X Y : Finset G, Disjoint X Y → X ∪ Y = A →
      (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) :
    (σ[A] : ℝ) ≤ Real.exp (2 ^ 15 * K ^ (1 / 3 : ℝ) * (max 1 (Real.log K)) ^ 2) := by
  by_cases hA0 : #A = 0
  · rw [card_eq_zero.1 hA0, addConst_empty_left, NNRat.cast_zero]
    exact (Real.exp_pos _).le
  by_cases hA1 : #A = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.1 hA1
    simp only [cast_addConst, singleton_add_singleton, card_singleton, Nat.cast_one, div_one,
      Real.one_le_exp_iff]
    have : 0 ≤ K ^ (1 / 3 : ℝ) := Real.rpow_nonneg hK.le _
    positivity
  have hA2 : 2 ≤ #A := by omega
  have hD_pos : 0 < disjointAddCommonEnergyRatio A :=
    lt_of_lt_of_le (by norm_num) (half_le_disjointAddCommonEnergyRatio hA2)
  have hD_le : disjointAddCommonEnergyRatio A ≤ K := disjointAddCommonEnergyRatio_le_of_forall hK hE
  exact (addConst_le_exp_disjointAddCommonEnergyRatio A).trans
    (exp_rpow_max_log_mono (by positivity) hD_pos hD_le)

/-- Existential-constant form of
`Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy`. -/
theorem addConst_le_exp_of_forall_disjoint_addEnergy_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
      {K : ℝ}, 0 < K →
      (∀ X Y : Finset G, Disjoint X Y → X ∪ Y = A →
        (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) →
      (σ[A] : ℝ) ≤ Real.exp (C * K ^ (1 / 3 : ℝ) * (max 1 (Real.log K)) ^ 2) :=
  ⟨2 ^ 15, by norm_num, fun {G} _ _ A {K} hK hE ↦
    addConst_le_exp_of_forall_disjoint_addEnergy A hK hE⟩

/-- Unshifted `Real.log K` introduction upper bound when `Real.exp 1 ≤ K`. -/
theorem addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le
    {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K : ℝ} (hK : Real.exp 1 ≤ K)
    (hE : ∀ X Y : Finset G, Disjoint X Y → X ∪ Y = A →
      (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) :
    (σ[A] : ℝ) ≤ Real.exp (2 ^ 15 * K ^ (1 / 3 : ℝ) * (Real.log K) ^ 2) := by
  have hlog : 1 ≤ Real.log K := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hK
  simpa only [max_eq_right hlog] using
    addConst_le_exp_of_forall_disjoint_addEnergy A ((Real.exp_pos 1).trans_le hK) hE

/-- Existential-constant unshifted `Real.log K` upper bound when `Real.exp 1 ≤ K`. -/
theorem addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
      {K : ℝ}, Real.exp 1 ≤ K →
      (∀ X Y : Finset G, Disjoint X Y → X ∪ Y = A →
        (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) →
      (σ[A] : ℝ) ≤ Real.exp (C * K ^ (1 / 3 : ℝ) * (Real.log K) ^ 2) :=
  ⟨2 ^ 15, by norm_num, fun {G} _ _ A {K} hK hE ↦
    addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le A hK hE⟩

/-- Bridge-set lower bound matching `\label{f:main_intr_3}` over `ZMod 3`: there exists `c > 0`
such that for any `K₀ : ℝ`, there exist `n : ℕ`, `A : Finset (Fin n → ZMod 3)`, and `K ≥ K₀` with
`Real.exp 1 ≤ K` satisfying the partition energy condition `#X ^ 2 * #Y ^ 2 / (K * #A) ≤ E[X, Y]`
and `Real.exp (c * K ^ (1 / 4 : ℝ) * Real.log K) ≤ (σ[A] : ℝ)`. -/
theorem main_intr_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ K₀ : ℝ, ∃ (n : ℕ) (A : Finset (Fin n → ZMod 3)) (K : ℝ),
      K₀ ≤ K ∧ Real.exp 1 ≤ K ∧
      (∀ X Y : Finset (Fin n → ZMod 3), Disjoint X Y → X ∪ Y = A →
        (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) ∧
      Real.exp (c * K ^ (1 / 4 : ℝ) * Real.log K) ≤ (σ[A] : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_bridgeSet_constr (p := 3) (by norm_num)
  refine ⟨c, hc, fun K₀ ↦ ?_⟩
  obtain ⟨n, A, h16, hK₀, hExp, _, hexp⟩ := h K₀
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hKpos : 0 < disjointAddCommonEnergyRatio A := (Real.exp_pos 1).trans_le hExp
  exact ⟨n, A, disjointAddCommonEnergyRatio A, hK₀, hExp,
    forall_disjoint_addEnergy_of_ratio_le hAne hKpos le_rfl, hexp⟩

/-- Repaired introduction main theorem: the partition energy condition for `0 < K`
implies `(σ[A] : ℝ) ≤ Real.exp (C * K ^ (1 / 3 : ℝ) * (max 1 (Real.log K)) ^ 2)`, while for
every `K₀ : ℝ` there exists an abelian group `G`, `A : Finset G`, and `K ≥ max (Real.exp 1) K₀`
satisfying the partition hypothesis with `Real.exp (c * K ^ (1 / 4 : ℝ) * Real.log K) ≤ σ[A]`. -/
theorem main_intr :
    (∃ C : ℝ, 0 < C ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K : ℝ}, 0 < K →
        (∀ X Y : Finset G, Disjoint X Y → X ∪ Y = A →
          (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) →
        (σ[A] : ℝ) ≤ Real.exp (C * K ^ (1 / 3 : ℝ) * (max 1 (Real.log K)) ^ 2)) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ K₀ : ℝ, ∃ (G : Type) (_ : AddCommGroup G) (_ : DecidableEq G)
        (A : Finset G) (K : ℝ),
        K₀ ≤ K ∧ Real.exp 1 ≤ K ∧
        (∀ X Y : Finset G, Disjoint X Y → X ∪ Y = A →
          (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) ∧
        Real.exp (c * K ^ (1 / 4 : ℝ) * Real.log K) ≤ (σ[A] : ℝ)) := by
  refine ⟨addConst_le_exp_of_forall_disjoint_addEnergy_exists, ?_⟩
  obtain ⟨c, hc, h⟩ := main_intr_lower_bound
  refine ⟨c, hc, fun K₀ ↦ ?_⟩
  obtain ⟨n, A, K, hK₀, hExp, hpart, hlow⟩ := h K₀
  exact ⟨Fin n → ZMod 3, inferInstance, inferInstance, A, K, hK₀, hExp, hpart, hlow⟩

/-- Concrete witness on `ℤ` (`A = {0, 1, 2}` at `K = 1`) for
`Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy`. -/
theorem main_intr_witness_int :
    let A : Finset ℤ := {0, 1, 2}
    let K : ℝ := 1
    2 ≤ #A ∧ 0 < K ∧
      (∀ X Y : Finset ℤ, Disjoint X Y → X ∪ Y = A →
        (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) ∧
      (σ[A] : ℝ) ≤ Real.exp (2 ^ 15 * K ^ (1 / 3 : ℝ) * (max 1 (Real.log K)) ^ 2) := by
  intro A K
  have hpart := forall_disjoint_addEnergy_of_ratio_le (A := A) (K := 1) ⟨0, by decide⟩
    (by norm_num) (disjointAddCommonEnergyRatio_zero_one_two_int.le.trans (by norm_num))
  exact ⟨by decide, by norm_num, hpart,
    addConst_le_exp_of_forall_disjoint_addEnergy A (by norm_num) hpart⟩

/-- Concrete witness on `ℤ` (`A = {2 ^ 0, ..., 2 ^ 11}` at `K = 3`, where `Real.exp 1 ≤ K`) for
`Papers.arxiv_2502_20702.addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le`. -/
theorem main_intr_exp_witness_int :
    let A : Finset ℤ := (range 12).image (fun k : ℕ ↦ (2 : ℤ) ^ k)
    let K : ℝ := 3
    #A = 12 ∧ Real.exp 1 ≤ K ∧
      (∀ X Y : Finset ℤ, Disjoint X Y → X ∪ Y = A →
        (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ)) ∧
      (σ[A] : ℝ) ≤ Real.exp (2 ^ 15 * K ^ (1 / 3 : ℝ) * (Real.log K) ^ 2) := by
  intro A K
  have hA12 : #A = 12 := by rw [card_image_of_injective _ two_pow_int_inj, card_range]
  have hpart : ∀ X Y : Finset ℤ, Disjoint X Y → X ∪ Y = A →
      (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (K * (#A : ℝ)) ≤ (E[X, Y] : ℝ) := by
    intro X Y hXY hU
    by_cases hX0 : #X = 0
    · simp [card_eq_zero.1 hX0]
    by_cases hY0 : #Y = 0
    · simp [card_eq_zero.1 hY0]
    have hsum : (#X : ℝ) + (#Y : ℝ) = 12 := by
      exact_mod_cast (by rw [← card_union_of_disjoint hXY, hU, hA12] : #X + #Y = 12)
    have hprod_le : (#X : ℝ) * (#Y : ℝ) ≤ 3 * 12 := by
      nlinarith only [hsum, sq_nonneg ((#X : ℝ) - (#Y : ℝ))]
    have hE_ge : (#X : ℝ) * (#Y : ℝ) ≤ (E[X, Y] : ℝ) := by exact_mod_cast le_addEnergy
    have hA_r : (#A : ℝ) = 12 := by exact_mod_cast hA12
    have hK3 : K = 3 := rfl
    rw [hA_r, hK3, div_le_iff₀ (by norm_num)]
    calc (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 = ((#X : ℝ) * (#Y : ℝ)) * ((#X : ℝ) * (#Y : ℝ)) := by ring
      _ ≤ (E[X, Y] : ℝ) * (3 * 12) := mul_le_mul hE_ge hprod_le (by positivity) (by positivity)
  have hExp : Real.exp 1 ≤ K := Real.exp_one_lt_three.le
  exact ⟨hA12, hExp, hpart, addConst_le_exp_of_forall_disjoint_addEnergy_of_exp_one_le A hExp hpart⟩

end MainIntroAndErrata

end Papers.arxiv_2502_20702
