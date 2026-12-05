module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "Topologically
   conjugate classification of diagonal operators", arXiv:2505.00577,
   https://arxiv.org/abs/2505.00577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00577.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Estimates and Well-Definedness of $h^{\mathfrak{S}}_p$ on $\ell^p$

Formalizes Lemmas `guji`, `yasuo`, and `welldefined` (including equations `(2)` and `(3)`) from
Yue Xin and Bingzhe Hou, *Topologically conjugate classification of diagonal operators*
(`arXiv:2505.00577`), Section 2.

## Main declarations

- `Papers.arxiv_2505_00577.IsValidExponentSeq`: bounded real sequence `s : ℕ → ℝ` with `1 ≤ s n`.
- `Papers.arxiv_2505_00577.rpow_sub_rpow_bounds`: Lemma `guji`, bounding `a ^ s - b ^ s` for
  `0 ≤ b ≤ a < 1` and `1 ≤ s ≤ r` (`r ∈ ℕ`, `1 ≤ r`).
- `Papers.arxiv_2505_00577.rpow_add_rpow_lipschitz`: Lemma `yasuo`, proving that
  `x ↦ (a + x ^ s) ^ (1 / s)` is a contraction (`1`-Lipschitz) on `[0, ∞)` for `a > 0`, `s ≥ 1`.
- `Papers.arxiv_2505_00577.nonlinearMap`: the well-defined map
  `h^{\mathfrak{S}}_p : \ell^p \to \ell^p` (Lemma `welldefined`).
- `Papers.arxiv_2505_00577.norm_nonlinearMap_le_of_norm_rpow_le_half`,
  `Papers.arxiv_2505_00577.norm_nonlinearMap_ge_of_norm_rpow_le_half`,
  `Papers.arxiv_2505_00577.norm_nonlinearMap_bounds_of_norm_rpow_gt_half`: upper and lower
  `\ell^p`-norm estimates `(2)` and `(3)` for `h^{\mathfrak{S}}_p(x)`.

## Source correspondence

- Lemma `guji` (`diagonal_operators.tex:236-272`): `rpow_sub_rpow_bounds`.
- Lemma `yasuo` (`diagonal_operators.tex:275-292`): `rpow_add_rpow_lipschitz`,
  `rpow_add_rpow_lipschitz_nonneg`.
- Lemma `welldefined` (`diagonal_operators.tex:297-348`): `nonlinearMap_memℓp`, `nonlinearMap`,
  `tailSum_nonlinearMap_bounds`, `norm_nonlinearMap_le_of_norm_rpow_le_half`,
  `norm_nonlinearMap_ge_of_norm_rpow_le_half`, `norm_nonlinearMap_bounds_of_norm_rpow_gt_half`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00577

open Filter Function Topology
open scoped ENNReal NNReal lp

/-! ### 1. Lemma `guji`: Power difference bounds on `[0, 1)` -/

section PowerDifferenceBounds

private lemma geomSum_mul_one_sub (x : ℝ) (k : ℕ) :
    (1 - x) * ∑ j ∈ Finset.range k, x ^ j = 1 - x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    ring

private lemma geomSum_ratio_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {k m : ℕ} (hkm : k ≤ m) :
    (∑ j ∈ Finset.range m, u ^ j) * (∑ j ∈ Finset.range k, v ^ j) ≤
      (∑ j ∈ Finset.range k, u ^ j) * (∑ j ∈ Finset.range m, v ^ j) := by
  induction hkm with
  | refl => exact le_rfl
  | @step m hkm ih =>
    rw [Finset.sum_range_succ, add_mul, Finset.sum_range_succ, mul_add]
    refine add_le_add ih ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm : j ≤ m := (Finset.mem_range.mp hj).le.trans hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
    have hv : 0 ≤ v := hu.trans huv
    have hpow : u ^ d ≤ v ^ d := pow_le_pow_left₀ hu huv d
    calc
      u ^ (j + d) * v ^ j = (u * v) ^ j * u ^ d := by rw [pow_add, mul_pow]; ring
      _ ≤ (u * v) ^ j * v ^ d := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = u ^ j * v ^ (j + d) := by rw [pow_add, mul_pow]; ring

private lemma one_sub_pow_div_anti_nat {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a < 1)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (1 - b ^ m) / (1 - a ^ m) ≤ (1 - b ^ k) / (1 - a ^ k) := by
  have ha0 : 0 ≤ a := hb0.trans hba
  have hm : 1 ≤ m := hk.trans hkm
  have hak_lt : a ^ k < 1 := pow_lt_one₀ ha0 ha1 (by omega)
  have ham_lt : a ^ m < 1 := pow_lt_one₀ ha0 ha1 (by omega)
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 ≤ 1 - b := by linarith
  have h1ak : 0 < 1 - a ^ k := by linarith
  have h1am : 0 < 1 - a ^ m := by linarith
  have hSk_pos : 0 < ∑ j ∈ Finset.range k, a ^ j := by
    have hmul : (1 - a) * ∑ j ∈ Finset.range k, a ^ j = 1 - a ^ k := geomSum_mul_one_sub a k
    nlinarith
  have hSm_pos : 0 < ∑ j ∈ Finset.range m, a ^ j := by
    have hmul : (1 - a) * ∑ j ∈ Finset.range m, a ^ j = 1 - a ^ m := geomSum_mul_one_sub a m
    nlinarith
  rw [div_le_div_iff₀ h1am h1ak]
  rw [← geomSum_mul_one_sub b m, ← geomSum_mul_one_sub a k,
    ← geomSum_mul_one_sub b k, ← geomSum_mul_one_sub a m]
  have hratio := geomSum_ratio_anti hb0 hba hkm
  calc
    (1 - b) * (∑ j ∈ Finset.range m, b ^ j) * ((1 - a) * ∑ j ∈ Finset.range k, a ^ j)
      = (1 - b) * (1 - a) * ((∑ j ∈ Finset.range m, b ^ j) * ∑ j ∈ Finset.range k, a ^ j) := by
        ring
    _ ≤ (1 - b) * (1 - a) * ((∑ j ∈ Finset.range k, b ^ j) * ∑ j ∈ Finset.range m, a ^ j) :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg h1b h1a.le)
    _ = (1 - b) * (∑ j ∈ Finset.range k, b ^ j) * ((1 - a) * ∑ j ∈ Finset.range m, a ^ j) := by
        ring

private lemma one_sub_rpow_div_bounds_rat {r : ℕ} {a b : ℝ}
    (hb0 : 0 < b) (hba : b ≤ a) (ha1 : a < 1) {q : ℚ} (hq1 : 1 ≤ (q : ℝ)) (hqr : (q : ℝ) ≤ r) :
    (1 - b ^ (r : ℝ)) / (1 - a ^ (r : ℝ)) ≤ (1 - b ^ (q : ℝ)) / (1 - a ^ (q : ℝ)) ∧
      (1 - b ^ (q : ℝ)) / (1 - a ^ (q : ℝ)) ≤ (1 - b) / (1 - a) := by
  have ha0 : 0 < a := hb0.trans_le hba
  set n : ℕ := q.den
  have hn_pos : 0 < n := q.pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hq_nonneg : (0 : ℚ) ≤ q := by exact_mod_cast (zero_le_one.trans hq1)
  have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
  set m : ℕ := q.num.toNat
  have hm_cast : (m : ℝ) = (q.num : ℝ) := by
    dsimp [m]
    exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
  have hq_eq : (q : ℝ) = (m : ℝ) / (n : ℝ) := by
    rw [Rat.cast_def, hm_cast]
  have hnm : n ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) / (n : ℝ) := hq_eq ▸ hq1
    rw [one_le_div (Nat.cast_pos.mpr hn_pos)] at this
    exact Nat.cast_le.mp this
  have hmrn : m ≤ r * n := by
    have : (m : ℝ) / (n : ℝ) ≤ (r : ℝ) := hq_eq ▸ hqr
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)] at this
    rw [← Nat.cast_mul] at this
    exact Nat.cast_le.mp this
  set u : ℝ := b ^ (1 / (n : ℝ))
  set v : ℝ := a ^ (1 / (n : ℝ))
  have hu0 : 0 ≤ u := Real.rpow_nonneg hb0.le _
  have huv : u ≤ v := Real.rpow_le_rpow hb0.le hba (by positivity)
  have hv1 : v < 1 := Real.rpow_lt_one ha0.le ha1 (by positivity)
  have hpow_u : ∀ k : ℕ, u ^ k = b ^ ((k : ℝ) / (n : ℝ)) := fun k ↦ by
    rw [← Real.rpow_natCast u k, ← Real.rpow_mul hb0.le, one_div_mul_eq_div]
  have hpow_v : ∀ k : ℕ, v ^ k = a ^ ((k : ℝ) / (n : ℝ)) := fun k ↦ by
    rw [← Real.rpow_natCast v k, ← Real.rpow_mul ha0.le, one_div_mul_eq_div]
  have hun : u ^ n = b := by rw [hpow_u, div_self hn_ne, Real.rpow_one]
  have hvn : v ^ n = a := by rw [hpow_v, div_self hn_ne, Real.rpow_one]
  have hum : u ^ m = b ^ (q : ℝ) := by rw [hpow_u, hq_eq]
  have hvm : v ^ m = a ^ (q : ℝ) := by rw [hpow_v, hq_eq]
  have hurn : u ^ (r * n) = b ^ (r : ℝ) := by
    rw [hpow_u, Nat.cast_mul, mul_div_cancel_right₀ _ hn_ne]
  have hvrn : v ^ (r * n) = a ^ (r : ℝ) := by
    rw [hpow_v, Nat.cast_mul, mul_div_cancel_right₀ _ hn_ne]
  refine ⟨?_, ?_⟩
  · rw [← hurn, ← hvrn, ← hum, ← hvm]
    exact one_sub_pow_div_anti_nat hu0 huv hv1 (hn_pos.trans_le hnm) hmrn
  · rw [← hum, ← hvm, ← hun, ← hvn]
    exact one_sub_pow_div_anti_nat hu0 huv hv1 hn_pos hnm

private lemma one_sub_rpow_div_bounds {r : ℕ} (hr : 1 ≤ r) {a b s : ℝ}
    (hb0 : 0 < b) (hba : b ≤ a) (ha1 : a < 1) (hs1 : 1 ≤ s) (hsr : s ≤ (r : ℝ)) :
    (1 - b ^ (r : ℝ)) / (1 - a ^ (r : ℝ)) ≤ (1 - b ^ s) / (1 - a ^ s) ∧
      (1 - b ^ s) / (1 - a ^ s) ≤ (1 - b) / (1 - a) := by
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · simpa using one_sub_rpow_div_bounds_rat hb0 hba ha1 (q := 1) (by simp) (by exact_mod_cast hr)
  rcases eq_or_lt_of_le hsr with rfl | hsr'
  · simpa using one_sub_rpow_div_bounds_rat hb0 hba ha1 (q := r) (by exact_mod_cast hr) le_rfl
  have ha0 : 0 < a := hb0.trans_le hba
  let φ : ℝ → ℝ := fun t ↦ (1 - b ^ t) / (1 - a ^ t)
  have hcont : ContinuousAt φ s := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact continuousAt_const.sub (Real.continuousAt_const_rpow hb0.ne')
    · exact continuousAt_const.sub (Real.continuousAt_const_rpow ha0.ne')
    · have has_lt : a ^ s < 1 := Real.rpow_lt_one ha0.le ha1 (by linarith)
      linarith
  choose q hq_low hq_high using fun k : ℕ ↦
    exists_rat_btwn (sub_lt_self s (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  have hq : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (nhds s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ ↦ s - 1 / ((k : ℝ) + 1))
      (h := fun _ ↦ s) ?_ tendsto_const_nhds
      (Filter.Eventually.of_forall fun k ↦ (hq_low k).le)
      (Filter.Eventually.of_forall fun k ↦ (hq_high k).le)
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub hinv
  have hev : ∀ᶠ k in atTop, (1 : ℝ) < (q k : ℝ) ∧ (q k : ℝ) < (r : ℝ) :=
    hq.eventually (Ioo_mem_nhds hs1' hsr')
  have hbounds : ∀ᶠ k in atTop, φ r ≤ φ (q k) ∧ φ (q k) ≤ φ 1 := by
    filter_upwards [hev] with k hk
    simpa [φ] using one_sub_rpow_div_bounds_rat hb0 hba ha1 hk.1.le hk.2.le
  have hlim : Tendsto (fun k ↦ φ (q k)) atTop (nhds (φ s)) := hcont.tendsto.comp hq
  refine ⟨ge_of_tendsto hlim (hbounds.mono fun _ hk ↦ hk.1),
    le_of_tendsto hlim (hbounds.mono fun _ hk ↦ by simpa [φ] using hk.2)⟩

/-- **Lemma `guji`**: For any integer `r ≥ 1`, `0 ≤ b ≤ a < 1`, and `1 ≤ s ≤ r`,
`(1 - a) * (a ^ r - b ^ r) ≤ a ^ s - b ^ s ≤ (a - b) / (1 - a)`. -/
theorem rpow_sub_rpow_bounds {r : ℕ} (hr : 1 ≤ r) {a b s : ℝ}
    (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a < 1) (hs1 : 1 ≤ s) (hsr : s ≤ (r : ℝ)) :
    (1 - a) * (a ^ r - b ^ r) ≤ a ^ s - b ^ s ∧ a ^ s - b ^ s ≤ (a - b) / (1 - a) := by
  have ha0 : 0 ≤ a := hb0.trans hba
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · have hb_eq : b = 0 := le_antisymm hba hb0
    subst hb_eq
    simp [Real.zero_rpow hs0.ne', zero_pow (by omega : r ≠ 0)]
  rcases eq_or_lt_of_le hb0 with rfl | hb0'
  · simp only [zero_pow (by omega : r ≠ 0), Real.zero_rpow hs0.ne', sub_zero]
    refine ⟨?_, ?_⟩
    · have har_le : a ^ (r : ℝ) ≤ a ^ s := Real.rpow_le_rpow_of_exponent_ge ha0' ha1.le hsr
      rw [Real.rpow_natCast] at har_le
      have h1a : 1 - a ≤ 1 := by linarith
      calc
        (1 - a) * a ^ r ≤ 1 * a ^ r :=
          mul_le_mul_of_nonneg_right h1a (pow_nonneg ha0'.le r)
        _ = a ^ r := one_mul _
        _ ≤ a ^ s := har_le
    · have has_le : a ^ s ≤ a := by
        simpa using Real.rpow_le_rpow_of_exponent_ge ha0' ha1.le hs1
      have h1a_pos : 0 < 1 - a := by linarith
      have hdiv : a ≤ a / (1 - a) := by
        rw [le_div_iff₀ h1a_pos]
        nlinarith
      exact has_le.trans hdiv
  · obtain ⟨hlow, hhigh⟩ := one_sub_rpow_div_bounds hr hb0' hba ha1 hs1 hsr
    have h1a_pos : 0 < 1 - a := by linarith
    have has_lt : a ^ s < 1 := Real.rpow_lt_one ha0'.le ha1 hs0
    have har_lt : a ^ (r : ℝ) < 1 := Real.rpow_lt_one ha0'.le ha1 (by exact_mod_cast hr)
    have h1as_pos : 0 < 1 - a ^ s := by linarith
    have h1ar_pos : 0 < 1 - a ^ (r : ℝ) := by linarith
    have h1as_le_one : 1 - a ^ s ≤ 1 := by linarith [Real.rpow_nonneg ha0'.le s]
    have h1a_le_1as : 1 - a ≤ 1 - a ^ s := by
      have : a ^ s ≤ a := by simpa using Real.rpow_le_rpow_of_exponent_ge ha0' ha1.le hs1
      linarith
    have hid_s : a ^ s - b ^ s = ((1 - b ^ s) / (1 - a ^ s) - 1) * (1 - a ^ s) := by
      field_simp [h1as_pos.ne']
      ring
    have hid_r : ((1 - b ^ (r : ℝ)) / (1 - a ^ (r : ℝ)) - 1) * (1 - a ^ (r : ℝ)) =
        a ^ r - b ^ r := by
      rw [Real.rpow_natCast a r, Real.rpow_natCast b r] at *
      have h1ar' : 0 < 1 - a ^ r := by
        have : a ^ r < 1 := pow_lt_one₀ ha0'.le ha1 (by omega)
        linarith
      field_simp [h1ar'.ne']
      ring
    have hid_1 : ((1 - b) / (1 - a) - 1) * (1 - a) = a - b := by
      field_simp [h1a_pos.ne']
      ring
    have har_br_nonneg : 0 ≤ a ^ r - b ^ r :=
      sub_nonneg.mpr (pow_le_pow_left₀ hb0'.le hba r)
    refine ⟨?_, ?_⟩
    · rw [hid_s]
      have hratio_ge : a ^ r - b ^ r ≤ (1 - b ^ (r : ℝ)) / (1 - a ^ (r : ℝ)) - 1 := by
        have h1ar_le : 1 - a ^ (r : ℝ) ≤ 1 := by linarith [Real.rpow_nonneg ha0'.le (r : ℝ)]
        nlinarith
      calc
        (1 - a) * (a ^ r - b ^ r) ≤ (1 - a ^ s) * ((1 - b ^ s) / (1 - a ^ s) - 1) :=
          mul_le_mul h1a_le_1as (hratio_ge.trans (sub_le_sub_right hlow 1)) har_br_nonneg
            h1as_pos.le
        _ = ((1 - b ^ s) / (1 - a ^ s) - 1) * (1 - a ^ s) := mul_comm _ _
    · rw [hid_s]
      have hhigh' : (1 - b ^ s) / (1 - a ^ s) - 1 ≤ (a - b) / (1 - a) := by
        have : (1 - b) / (1 - a) - 1 = (a - b) / (1 - a) := by
          field_simp [h1a_pos.ne']
          ring
        linarith
      have hnonneg : 0 ≤ (1 - b ^ s) / (1 - a ^ s) - 1 := by
        have : 0 ≤ a ^ s - b ^ s := sub_nonneg.mpr (Real.rpow_le_rpow hb0'.le hba hs0.le)
        nlinarith [hid_s]
      calc
        ((1 - b ^ s) / (1 - a ^ s) - 1) * (1 - a ^ s)
          ≤ ((1 - b ^ s) / (1 - a ^ s) - 1) * 1 :=
          mul_le_mul_of_nonneg_left h1as_le_one hnonneg
        _ = (1 - b ^ s) / (1 - a ^ s) - 1 := mul_one _
        _ ≤ (a - b) / (1 - a) := hhigh'

end PowerDifferenceBounds

/-! ### 2. Lemma `yasuo`: Contraction property of `x ↦ (a + x ^ s) ^ (1 / s)` -/

section ContractionEstimate

/-- **Lemma `yasuo`**: For `a > 0` and `s ≥ 1`, the map `x ↦ (a + x ^ s) ^ (1 / s)` is
`1`-Lipschitz on `[0, ∞)`. -/
theorem rpow_add_rpow_lipschitz {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(a + x ^ s) ^ (1 / s) - (a + y ^ s) ^ (1 / s)| ≤ |x - y| := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let f : ℝ → ℝ := fun t ↦ (a + t ^ s) ^ (1 / s)
  let f' : ℝ → ℝ := fun t ↦ (1 / s) * (a + t ^ s) ^ (1 / s - 1) * (s * t ^ (s - 1) * 1)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hbase : a + t ^ s ≠ 0 := by linarith [Real.rpow_nonneg ht0 s]
    have hd :=
      (((hasDerivAt_id' t).rpow_const (p := s) (Or.inr hs)).const_add a).rpow_const
        (p := 1 / s) (Or.inl hbase)
    convert hd.hasDerivWithinAt using 1
    ring
  have hbound : ∀ t ∈ Set.Ici (0 : ℝ), ‖f' t‖ ≤ (1 : ℝ) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hf'_nonneg : 0 ≤ f' t := by
      dsimp [f']
      have h1 : 0 ≤ (a + t ^ s) ^ (1 / s - 1) :=
        Real.rpow_nonneg (by linarith [Real.rpow_nonneg ht0 s]) _
      have h2 : 0 ≤ t ^ (s - 1) := Real.rpow_nonneg ht0 _
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hf'_nonneg]
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · rcases eq_or_lt_of_le hs with rfl | hs1
      · simp [f']
      · have hs_sub : s - 1 ≠ 0 := by linarith
        simp [f', Real.zero_rpow hs_sub]
    · have hts_pos : 0 < t ^ s := Real.rpow_pos_of_pos ht0' s
      have hexp_nonpos : 1 / s - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hs0]
        exact hs
      have hcomp : (a + t ^ s) ^ (1 / s - 1) ≤ (t ^ s) ^ (1 / s - 1) :=
        Real.rpow_le_rpow_of_nonpos hts_pos (by linarith) hexp_nonpos
      have hsimp : (t ^ s) ^ (1 / s - 1) = t ^ (1 - s) := by
        rw [← Real.rpow_mul ht0'.le]
        congr 1
        field_simp [hs0.ne']
      have hf'_eq : f' t = t ^ (s - 1) * (a + t ^ s) ^ (1 / s - 1) := by
        dsimp [f']
        field_simp [hs0.ne']
      calc
        f' t = t ^ (s - 1) * (a + t ^ s) ^ (1 / s - 1) := hf'_eq
        _ ≤ t ^ (s - 1) * t ^ (1 - s) :=
          mul_le_mul_of_nonneg_left (hcomp.trans_eq hsimp) (Real.rpow_nonneg ht0'.le _)
        _ = t ^ ((s - 1) + (1 - s)) := (Real.rpow_add ht0' (s - 1) (1 - s)).symm
        _ = 1 := by simp
  simpa [f, Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx

/-- Extension of Lemma `yasuo` to `a ≥ 0` (trivial identity when `a = 0`). -/
theorem rpow_add_rpow_lipschitz_nonneg {a s : ℝ} (ha : 0 ≤ a) (hs : 1 ≤ s)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(a + x ^ s) ^ (1 / s) - (a + y ^ s) ^ (1 / s)| ≤ |x - y| := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [← Real.rpow_mul hx, ← Real.rpow_mul hy, mul_inv_cancel₀ hs0.ne']
  · exact rpow_add_rpow_lipschitz ha' hs hx hy

end ContractionEstimate

/-! ### 3. Lemma `welldefined`: Well-definedness and norm estimates `(2)` and `(3)` -/

section WellDefinedAndNormBounds

/-- Admissibility of an exponent sequence `\mathfrak{S} = \{s_n\}`: `1 ≤ s_n` and bounded above. -/
def IsValidExponentSeq (s : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ s n) ∧ BddAbove (Set.range s)

lemma exists_nat_upper_bound {s : ℕ → ℝ} (hs : IsValidExponentSeq s) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ n, s n ≤ (r : ℝ) := by
  rcases hs.2 with ⟨C, hC⟩
  refine ⟨max 1 (Nat.ceil C), le_max_left 1 _, fun n ↦ ?_⟩
  have hsn : s n ≤ C := hC ⟨n, rfl⟩
  have hceil : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have hmax : (Nat.ceil C : ℝ) ≤ (max 1 (Nat.ceil C) : ℕ) := by
    exact_mod_cast le_max_right 1 (Nat.ceil C)
  exact hsn.trans (hceil.trans hmax)

private lemma coord_rpow_bounds_of_tailSum_le_half {p : ℝ≥0∞} (hp : 0 < p.toReal)
    {s : ℕ → ℝ} (hs1 : ∀ n, 1 ≤ s n) {r : ℕ} (hr : 1 ≤ r) (hsr : ∀ n, s n ≤ (r : ℝ))
    (x : lp (fun _ : ℕ ↦ ℂ) p) {N : ℕ} (hN : tailSum p x N ≤ 1 / 2)
    {n : ℕ} (hn : N ≤ n) :
    (1 / 2 : ℝ) * ((tailSum p x n) ^ r - (tailSum p x (n + 1)) ^ r) ≤
      ‖nonlinearCoord p s x n‖ ^ p.toReal ∧
    ‖nonlinearCoord p s x n‖ ^ p.toReal ≤ 2 * ‖x n‖ ^ p.toReal := by
  have han_le : tailSum p x n ≤ 1 / 2 := (tailSum_antitone hp x hn).trans hN
  have hbn_le : tailSum p x (n + 1) ≤ tailSum p x n := tailSum_succ_le hp x n
  have hbn0 : 0 ≤ tailSum p x (n + 1) := tailSum_nonneg p x (n + 1)
  have han1 : tailSum p x n < 1 := by linarith
  obtain ⟨hlow, hhigh⟩ := rpow_sub_rpow_bounds hr hbn0 hbn_le han1 (hs1 n) (hsr n)
  rw [norm_nonlinearCoord_rpow hp (fun k ↦ zero_lt_one.trans_le (hs1 k)) x n]
  have h1an_ge : (1 / 2 : ℝ) ≤ 1 - tailSum p x n := by linarith
  have h1an_pos : 0 < 1 - tailSum p x n := by linarith
  have hdiff_nonneg : 0 ≤ (tailSum p x n) ^ r - (tailSum p x (n + 1)) ^ r :=
    sub_nonneg.mpr (pow_le_pow_left₀ hbn0 hbn_le r)
  have hdiff_eq : tailSum p x n - tailSum p x (n + 1) = ‖x n‖ ^ p.toReal := by
    linarith [tailSum_eq_norm_rpow_add_succ hp x n]
  refine ⟨?_, ?_⟩
  · calc
      (1 / 2 : ℝ) * ((tailSum p x n) ^ r - (tailSum p x (n + 1)) ^ r)
        ≤ (1 - tailSum p x n) * ((tailSum p x n) ^ r - (tailSum p x (n + 1)) ^ r) :=
        mul_le_mul_of_nonneg_right h1an_ge hdiff_nonneg
      _ ≤ (tailSum p x n) ^ (s n) - (tailSum p x (n + 1)) ^ (s n) := hlow
  · calc
      (tailSum p x n) ^ (s n) - (tailSum p x (n + 1)) ^ (s n)
        ≤ (tailSum p x n - tailSum p x (n + 1)) / (1 - tailSum p x n) := hhigh
      _ = ‖x n‖ ^ p.toReal / (1 - tailSum p x n) := by rw [hdiff_eq]
      _ ≤ 2 * ‖x n‖ ^ p.toReal := by
        rw [div_le_iff₀ h1an_pos]
        nlinarith [Real.rpow_nonneg (norm_nonneg (x n)) p.toReal]

/-- **Lemma `welldefined` (membership)**: `h^{\mathfrak{S}}_p(x) ∈ \ell^p` for every
`x ∈ \ell^p`. -/
theorem nonlinearMap_memℓp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) (x : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (nonlinearCoord p s x) p := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨r, hr, hsr⟩ := exists_nat_upper_bound hs
  have htend := tendsto_tailSum_zero hp0 x
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  have hN_le : tailSum p x N ≤ 1 / 2 := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSum_nonneg p x N)] at this
    exact this.le
  refine memℓp_gen ?_
  rw [← summable_nat_add_iff N]
  simp only [Nat.add_comm _ N]
  refine summable_of_sum_range_le (c := 2 * tailSum p x N)
    (fun k ↦ Real.rpow_nonneg (norm_nonneg _) _) fun M ↦ ?_
  calc
    ∑ k ∈ Finset.range M, ‖nonlinearCoord p s x (N + k)‖ ^ p.toReal
      ≤ ∑ k ∈ Finset.range M, 2 * ‖x (N + k)‖ ^ p.toReal := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hle : N ≤ N + k := Nat.le_add_right N k
        exact (coord_rpow_bounds_of_tailSum_le_half hp0 hs.1 hr hsr x hN_le hle).2
    _ = 2 * ∑ k ∈ Finset.range M, ‖x (N + k)‖ ^ p.toReal := by rw [← Finset.mul_sum]
    _ ≤ 2 * tailSum p x N := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact (summable_norm_rpow_shift hp0 x N).sum_le_tsum (Finset.range M)
          (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- **Lemma `welldefined` (operator)**: The nonlinear map
`h^{\mathfrak{S}}_p : \ell^p \to \ell^p`. -/
noncomputable def nonlinearMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (s : ℕ → ℝ) (hs : IsValidExponentSeq s) (x : lp (fun _ : ℕ ↦ ℂ) p) :
    lp (fun _ : ℕ ↦ ℂ) p :=
  ⟨nonlinearCoord p s x, nonlinearMap_memℓp hp hs x⟩

@[simp, grind =]
lemma nonlinearMap_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (s : ℕ → ℝ) (hs : IsValidExponentSeq s) (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    nonlinearMap p hp s hs x n = nonlinearCoord p s x n := rfl

/-- Positive scalar rescaling law: `h^{\mathfrak{S}}_p(t x)_n = t^{s_n} h^{\mathfrak{S}}_p(x)_n`
for `t > 0`. -/
theorem nonlinearMap_smul_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) {t : ℝ} (ht : 0 < t)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    nonlinearMap p hp s hs ((t : ℂ) • x) n =
      ((t ^ (s n) : ℝ) : ℂ) * nonlinearMap p hp s hs x n := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hs0 : ∀ k, 0 < s k := fun k ↦ zero_lt_one.trans_le (hs.1 k)
  have htail_scale : ∀ m, tailSum p ((t : ℂ) • x) m = t ^ p.toReal * tailSum p x m := fun m ↦ by
    simp only [tailSum_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, Real.mul_rpow ht.le (norm_nonneg _), tsum_mul_left]
  simp only [nonlinearMap_apply, nonlinearCoord_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    unitPhase_smul_pos ht, htail_scale]
  rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (tailSum_nonneg p x n),
    Real.mul_rpow (Real.rpow_nonneg ht.le _) (tailSum_nonneg p x (n + 1)),
    ← mul_sub, ← Real.rpow_mul ht.le, mul_comm p.toReal (s n), Real.rpow_mul ht.le,
    Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg ht.le _) _)
      (tailSum_rpow_sub_nonneg hp0 (fun k ↦ (hs0 k).le) x n),
    ← Real.rpow_mul (Real.rpow_nonneg ht.le _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Complex.ofReal_mul]
  ring

/-- Tail `p`-power estimates on `[N, ∞)` whenever `tailSum p x N ≤ 1 / 2`. -/
theorem tailSum_nonlinearMap_bounds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) {r : ℕ} (hr : 1 ≤ r) (hsr : ∀ n, s n ≤ (r : ℝ))
    (x : lp (fun _ : ℕ ↦ ℂ) p) {N : ℕ} (hN : tailSum p x N ≤ 1 / 2) :
    (1 / 2 : ℝ) * (tailSum p x N) ^ r ≤ tailSum p (nonlinearMap p hp s hs x) N ∧
      tailSum p (nonlinearMap p hp s hs x) N ≤ 2 * tailSum p x N := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  set y := nonlinearMap p hp s hs x
  have hsum_y : Summable (fun k : ℕ ↦ ‖y (N + k)‖ ^ p.toReal) := summable_norm_rpow_shift hp0 y N
  have hsum_x : Summable (fun k : ℕ ↦ ‖x (N + k)‖ ^ p.toReal) := summable_norm_rpow_shift hp0 x N
  refine ⟨?_, ?_⟩
  · have htele : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, ((tailSum p x (N + k)) ^ r - (tailSum p x (N + (k + 1))) ^ r) =
          (tailSum p x N) ^ r - (tailSum p x (N + M)) ^ r := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hlim_tele : Tendsto
        (fun M : ℕ ↦ (1 / 2 : ℝ) * ((tailSum p x N) ^ r - (tailSum p x (N + M)) ^ r))
        atTop (nhds ((1 / 2 : ℝ) * (tailSum p x N) ^ r)) := by
      have hshift : Tendsto (fun M : ℕ ↦ tailSum p x (N + M)) atTop (nhds 0) := by
        simp only [Nat.add_comm N]
        exact (tendsto_tailSum_zero hp0 x).comp (tendsto_add_atTop_nat N)
      have hpow : Tendsto (fun M : ℕ ↦ (tailSum p x (N + M)) ^ r) atTop (nhds 0) := by
        simpa [zero_pow (by omega : r ≠ 0)] using hshift.pow r
      simpa using (tendsto_const_nhds.sub hpow).const_mul (1 / 2 : ℝ)
    have hlim_y : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, ‖y (N + k)‖ ^ p.toReal)
        atTop (nhds (tailSum p y N)) := hsum_y.hasSum.tendsto_sum_nat
    refine le_of_tendsto_of_tendsto' hlim_tele hlim_y fun M ↦ ?_
    rw [← htele M, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [y, Nat.add_assoc] using
      (coord_rpow_bounds_of_tailSum_le_half hp0 hs.1 hr hsr x hN (Nat.le_add_right N k)).1
  · have hlim_y : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, ‖y (N + k)‖ ^ p.toReal)
        atTop (nhds (tailSum p y N)) := hsum_y.hasSum.tendsto_sum_nat
    have hlim_x : Tendsto (fun M : ℕ ↦ 2 * ∑ k ∈ Finset.range M, ‖x (N + k)‖ ^ p.toReal)
        atTop (nhds (2 * tailSum p x N)) :=
      (hsum_x.hasSum.tendsto_sum_nat).const_mul 2
    refine le_of_tendsto_of_tendsto' hlim_y hlim_x fun M ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact (coord_rpow_bounds_of_tailSum_le_half hp0 hs.1 hr hsr x hN (Nat.le_add_right N k)).2

/-- **Equation `(2)` (upper bound)**: For `‖x‖ ^ p ≤ 1 / 2`,
`‖h^{\mathfrak{S}}_p(x)‖_p ≤ 2 ^ (1 / p) * ‖x‖_p`. -/
theorem norm_nonlinearMap_le_of_norm_rpow_le_half {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s)
    {x : lp (fun _ : ℕ ↦ ℂ) p} (hx : ‖x‖ ^ p.toReal ≤ 1 / 2) :
    ‖nonlinearMap p hp s hs x‖ ≤ (2 : ℝ) ^ (1 / p.toReal) * ‖x‖ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨r, hr, hsr⟩ := exists_nat_upper_bound hs
  have h0 : tailSum p x 0 ≤ 1 / 2 := by rwa [tailSum_zero_eq_norm_rpow hp0]
  have hbound := (tailSum_nonlinearMap_bounds hp hs hr hsr x h0).2
  rw [tailSum_zero_eq_norm_rpow hp0, tailSum_zero_eq_norm_rpow hp0] at hbound
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hbound
    (by positivity : 0 ≤ 1 / p.toReal)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow zero_le_two (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- **Equation `(2)` (lower bound)**: For `‖x‖ ^ p ≤ 1 / 2`,
`2 ^ (-1 / p) * ‖x‖_p ^ r ≤ ‖h^{\mathfrak{S}}_p(x)‖_p`. -/
theorem norm_nonlinearMap_ge_of_norm_rpow_le_half {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) {r : ℕ} (hr : 1 ≤ r) (hsr : ∀ n, s n ≤ (r : ℝ))
    {x : lp (fun _ : ℕ ↦ ℂ) p} (hx : ‖x‖ ^ p.toReal ≤ 1 / 2) :
    (2 : ℝ) ^ (-1 / p.toReal) * ‖x‖ ^ (r : ℝ) ≤ ‖nonlinearMap p hp s hs x‖ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have h0 : tailSum p x 0 ≤ 1 / 2 := by rwa [tailSum_zero_eq_norm_rpow hp0]
  have hbound := (tailSum_nonlinearMap_bounds hp hs hr hsr x h0).1
  rw [tailSum_zero_eq_norm_rpow hp0, tailSum_zero_eq_norm_rpow hp0] at hbound
  have hrpow := Real.rpow_le_rpow (by positivity) hbound (by positivity : 0 ≤ 1 / p.toReal)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (pow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _),
    ← Real.rpow_natCast (‖x‖ ^ p.toReal) r, ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_mul (norm_nonneg _)] at hrpow
  have hhalf : ((1 / 2 : ℝ)) ^ (1 / p.toReal) = (2 : ℝ) ^ (-1 / p.toReal) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_div]
  have hexp : p.toReal * (r : ℝ) * (1 / p.toReal) = (r : ℝ) := by
    field_simp [hp0.ne']
  rwa [hhalf, hexp] at hrpow

/-- **Equation `(3)`**: For `‖x‖ ^ p > 1 / 2`,
`2 ^ (-r / p) * ‖x‖_p ≤ ‖h^{\mathfrak{S}}_p(x)‖_p ≤ 2 ^ (r / p) * ‖x‖_p ^ r`. -/
theorem norm_nonlinearMap_bounds_of_norm_rpow_gt_half {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : IsValidExponentSeq s) {r : ℕ} (hr : 1 ≤ r) (hsr : ∀ n, s n ≤ (r : ℝ))
    {x : lp (fun _ : ℕ ↦ ℂ) p} (hx : 1 / 2 < ‖x‖ ^ p.toReal) :
    (2 : ℝ) ^ (-(r : ℝ) / p.toReal) * ‖x‖ ≤ ‖nonlinearMap p hp s hs x‖ ∧
      ‖nonlinearMap p hp s hs x‖ ≤ (2 : ℝ) ^ ((r : ℝ) / p.toReal) * ‖x‖ ^ (r : ℝ) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hx_pos : 0 < ‖x‖ := by
    by_contra hle
    push Not at hle
    have hx0 : ‖x‖ = 0 := le_antisymm hle (norm_nonneg x)
    rw [hx0, Real.zero_rpow hp0.ne'] at hx
    linarith
  set t : ℝ := (2 : ℝ) ^ (1 / p.toReal) * ‖x‖
  have ht_pos : 0 < t := by positivity
  have htp : t ^ p.toReal = 2 * ‖x‖ ^ p.toReal := by
    dsimp [t]
    rw [Real.mul_rpow (by positivity) hx_pos.le, ← Real.rpow_mul zero_le_two,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have ht_gt_one : 1 < t := by
    by_contra hle
    push Not at hle
    have : t ^ p.toReal ≤ 1 := Real.rpow_le_one ht_pos.le hle hp0.le
    linarith
  set z : lp (fun _ : ℕ ↦ ℂ) p := (t⁻¹ : ℂ) • x
  have hz_norm : ‖z‖ = t⁻¹ * ‖x‖ := by
    simp [z, norm_smul, abs_of_pos ht_pos]
  have hz_rpow : ‖z‖ ^ p.toReal = 1 / 2 := by
    rw [hz_norm, Real.mul_rpow (inv_nonneg.mpr ht_pos.le) hx_pos.le,
      Real.inv_rpow ht_pos.le, htp]
    field_simp [hp0.ne']
  have hx_eq : x = (t : ℂ) • z := by
    ext n
    simp [z, ht_pos.ne']
  have hcoord : ∀ n, ‖nonlinearMap p hp s hs x n‖ ^ p.toReal =
      (t ^ (s n)) ^ p.toReal * ‖nonlinearMap p hp s hs z n‖ ^ p.toReal := fun n ↦ by
    rw [hx_eq, nonlinearMap_smul_pos hp hs ht_pos z n, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (norm_nonneg _)]
  have ht_pow_bounds : ∀ n, t ^ p.toReal ≤ (t ^ (s n)) ^ p.toReal ∧
      (t ^ (s n)) ^ p.toReal ≤ (t ^ (r : ℝ)) ^ p.toReal := fun n ↦ by
    have h1 : t ≤ t ^ (s n) := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht_gt_one.le (hs.1 n)
    have h2 : t ^ (s n) ≤ t ^ (r : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht_gt_one.le (hsr n)
    exact ⟨Real.rpow_le_rpow ht_pos.le h1 hp0.le,
      Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) h2 hp0.le⟩
  have hsum_z : Summable (fun n ↦ ‖nonlinearMap p hp s hs z n‖ ^ p.toReal) :=
    (lp.memℓp _).summable hp0
  have hsum_x : Summable (fun n ↦ ‖nonlinearMap p hp s hs x n‖ ^ p.toReal) :=
    (lp.memℓp _).summable hp0
  have hnorm_p_low : t ^ p.toReal * ‖nonlinearMap p hp s hs z‖ ^ p.toReal ≤
      ‖nonlinearMap p hp s hs x‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hp0, lp.norm_rpow_eq_tsum hp0, ← tsum_mul_left]
    refine hsum_z.mul_left _ |>.tsum_le_tsum (fun n ↦ ?_) hsum_x
    rw [hcoord n]
    exact mul_le_mul_of_nonneg_right (ht_pow_bounds n).1 (Real.rpow_nonneg (norm_nonneg _) _)
  have hnorm_p_high : ‖nonlinearMap p hp s hs x‖ ^ p.toReal ≤
      (t ^ (r : ℝ)) ^ p.toReal * ‖nonlinearMap p hp s hs z‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hp0, lp.norm_rpow_eq_tsum hp0, ← tsum_mul_left]
    refine hsum_x.tsum_le_tsum (fun n ↦ ?_) (hsum_z.mul_left _)
    rw [hcoord n]
    exact mul_le_mul_of_nonneg_right (ht_pow_bounds n).2 (Real.rpow_nonneg (norm_nonneg _) _)
  have hnorm_low : t * ‖nonlinearMap p hp s hs z‖ ≤ ‖nonlinearMap p hp s hs x‖ := by
    have := Real.rpow_le_rpow (by positivity) hnorm_p_low (by positivity : 0 ≤ 1 / p.toReal)
    rw [Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one] at this
    exact this
  have hnorm_high : ‖nonlinearMap p hp s hs x‖ ≤ t ^ (r : ℝ) * ‖nonlinearMap p hp s hs z‖ := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hnorm_p_high
      (by positivity : 0 ≤ 1 / p.toReal)
    rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg ht_pos.le _) _)
        (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.rpow_one, Real.rpow_one] at this
    exact this
  have hz_low := norm_nonlinearMap_ge_of_norm_rpow_le_half hp hs hr hsr hz_rpow.le
  have hz_high := norm_nonlinearMap_le_of_norm_rpow_le_half hp hs hz_rpow.le
  have hz_eq_two : ‖z‖ = (2 : ℝ) ^ (-1 / p.toReal) := by
    rw [hz_norm]
    dsimp [t]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one,
      ← Real.rpow_neg zero_le_two, neg_div]
  refine ⟨?_, ?_⟩
  · calc
      (2 : ℝ) ^ (-(r : ℝ) / p.toReal) * ‖x‖
        = t * ((2 : ℝ) ^ (-1 / p.toReal) * ‖z‖ ^ (r : ℝ)) := by
          rw [hz_eq_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
          dsimp [t]
          rw [mul_right_comm, ← Real.rpow_add zero_lt_two]
          congr 2
          field_simp [hp0.ne']
          ring
      _ ≤ t * ‖nonlinearMap p hp s hs z‖ := mul_le_mul_of_nonneg_left hz_low ht_pos.le
      _ ≤ ‖nonlinearMap p hp s hs x‖ := hnorm_low
  · calc
      ‖nonlinearMap p hp s hs x‖ ≤ t ^ (r : ℝ) * ‖nonlinearMap p hp s hs z‖ := hnorm_high
      _ ≤ t ^ (r : ℝ) * ((2 : ℝ) ^ (1 / p.toReal) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hz_high (Real.rpow_nonneg ht_pos.le _)
      _ = (2 : ℝ) ^ ((r : ℝ) / p.toReal) * ‖x‖ ^ (r : ℝ) := by
        rw [hz_eq_two, ← Real.rpow_add zero_lt_two]
        dsimp [t]
        rw [Real.mul_rpow (by positivity) hx_pos.le, ← Real.rpow_mul zero_le_two,
          mul_right_comm, ← Real.rpow_add zero_lt_two]
        congr 2
        field_simp [hp0.ne']
        ring

end WellDefinedAndNormBounds

end Papers.arxiv_2505_00577
