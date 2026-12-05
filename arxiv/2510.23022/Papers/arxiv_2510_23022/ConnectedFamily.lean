module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23022.Basic
public import Papers.arxiv_2510_23022.HypercubeAndGenFunc
public import Papers.arxiv_2510_23022.ComponentGenFuncs
public import Papers.arxiv_2510_23022.SparseProductFormulas
public import Papers.arxiv_2510_23022.SparseProductBounds
public import Papers.arxiv_2510_23022.SparseStepBounds
public import Papers.arxiv_2510_23022.ConnectedFamilyDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connectedness of the Sparse–Dense Family `𝒜_b`

Formalization of Lemma `\label{lemmaAb}` from Section 4.3.4 (`\ref{sssection: finish}`) of Isaac
Rajagopal, *Possible Sizes of Sumsets* (`arXiv:2510.23022`, Discrete Analysis 2026): for
`h ≥ 4`, `k ≥ 2 ^ (20 * h ^ 2)`, and `b ∈ [3, k - ⌊k ^ 0.7⌋]`, the hypercube-parameterized
family `abFamily h b (k - b)` is `h`-connected.

## Main declarations

* `Papers.arxiv_2510_23022.lemmaAb`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022), Section 4.3.4:
* Lemma `\label{lemmaAb}` and its hypercube-IVT proof (L698–737): `lemmaAb`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section ConnectedHelpers

private lemma sum_range_succ_succ_split {h : ℕ} (hh : 2 ≤ h) (f : ℕ → ℝ) :
    ∑ η ∈ Finset.range (h + 1), f η =
      (∑ η ∈ Finset.range (h - 1), f η) + f (h - 1) + f h := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.succ_sub_one, Finset.sum_range_succ]

private lemma telescope_drop {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ}
    (i : Fin d) (hn : 1 ≤ n i) (g : ℕ → ℝ) (x : Fin d → ℕ)
    (hg : ∀ a, 1 ≤ a → a + 1 ≤ n i →
      g a ≤ (f (Function.update x i a) : ℝ) - (f (Function.update x i (a + 1)) : ℝ)) :
    ∑ a ∈ Finset.Ico 1 (n i), g a ≤
      (f (Function.update x i 1) : ℝ) - (f (Function.update x i (n i)) : ℝ) := by
  have hind : ∀ m, 1 ≤ m → m ≤ n i →
      ∑ a ∈ Finset.Ico 1 m, g a ≤
        (f (Function.update x i 1) : ℝ) - (f (Function.update x i m) : ℝ) := by
    intro m hm1 hmm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hm1 with heq | hlt
      · have hm0 : m = 0 := by omega
        subst hm0; simp
      · have hm1' : 1 ≤ m := by omega
        rw [Finset.sum_Ico_succ_top hm1']
        linarith [ih hm1' (by omega), hg m hm1' hmm]
  exact hind (n i) hn le_rfl

private lemma sum_Ico_one_nat (m : ℕ) (hm : 1 ≤ m) :
    2 * ∑ a ∈ Finset.Ico 1 m, a = m * (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, mul_add, ih, show k + 1 - 1 = k by omega]
    zify [hk]
    ring

private lemma rpow_eight_tenths_sub_two {h c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    (1 / 2 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ) ≤
      ((Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)) - 1 : ℕ) : ℝ) - 1 ∧
    (1 / 2 : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) ≤
      ((Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) - 1 : ℕ) : ℝ) - 1 := by
  have hc_lt : 1 < c := lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by norm_num)) hc
  have h16 := rpow_eight_tenths_ge_16 hh hc
  have hcr89 : (c : ℝ) ^ (8 / 10 : ℝ) ≤ (c : ℝ) ^ (9 / 10 : ℝ) :=
    (Real.rpow_le_rpow_left_iff (by exact_mod_cast hc_lt)).mpr (by norm_num)
  have hbd : ∀ x : ℝ, 16 ≤ x → (1 / 2 : ℝ) * x ≤ ((Nat.floor x - 1 : ℕ) : ℝ) - 1 := by
    intro x hx
    have hfl2 : 2 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
    have hfl_r : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
    have hcast : ((Nat.floor x - 1 : ℕ) : ℝ) = (Nat.floor x : ℝ) - 1 := by
      have : 1 ≤ Nat.floor x := by omega
      zify [this]
    linarith
  exact ⟨hbd _ h16, hbd _ (h16.trans hcr89)⟩

private lemma b_and_c_le_c_pow_eight_fifths {h k b c : ℕ} (hh : 4 ≤ h)
    (hk : 2 ^ (20 * h ^ 2) ≤ k) (hb : b ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)))
    (hc : c = k - b) :
    (5 / 2 : ℝ) * (c : ℝ) + 2 * (b : ℝ) ≤ (3 / 32 : ℝ) * (c : ℝ) ^ (8 / 5 : ℝ) := by
  have hc_pow : 2 ^ (14 * h ^ 2) ≤ c := hc ▸ c_ge_pow_of_le_sub_floor hk hb
  have hc224 : 2 ^ 224 ≤ c := le_trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by nlinarith : 224 ≤ 14 * h ^ 2)) hc_pow
  have hk_rpow : (k : ℝ) ^ (7 / 10 : ℝ) ≤ 2 * (c : ℝ) := by
    have hlt : (k : ℝ) ^ (7 / 10 : ℝ) < (Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hfl_le : Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) ≤ k :=
      floor_rpow_seven_tenths_le (le_trans (Nat.one_le_pow _ 2 (by norm_num)) hk)
    have hfl_c : Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) ≤ c := by omega
    have h1c : (1 : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast le_trans (Nat.one_le_pow 224 2 (by norm_num)) hc224
    have hfl_r : (Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hfl_c
    linarith
  have hk7 : (k : ℝ) ^ 7 ≤ (2 : ℝ) ^ 10 * (c : ℝ) ^ 10 := by
    have hpow := pow_le_pow_left₀ (by positivity) hk_rpow 10
    have hlhs : ((k : ℝ) ^ (7 / 10 : ℝ)) ^ (10 : ℕ) = (k : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hlhs, mul_pow] at hpow
    exact hpow
  have hb35 : (64 * (b : ℝ)) ^ 35 ≤ (c : ℝ) ^ 56 := by
    have hbk : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : b ≤ k)
    have hb7 : (b : ℝ) ^ 7 ≤ (2 : ℝ) ^ 10 * (c : ℝ) ^ 10 :=
      (pow_le_pow_left₀ (by positivity) hbk 7).trans hk7
    have hb35' : (b : ℝ) ^ 35 ≤ (2 : ℝ) ^ 50 * (c : ℝ) ^ 50 := by
      calc (b : ℝ) ^ 35 = ((b : ℝ) ^ 7) ^ 5 := by ring
        _ ≤ ((2 : ℝ) ^ 10 * (c : ℝ) ^ 10) ^ 5 := pow_le_pow_left₀ (by positivity) hb7 5
        _ = (2 : ℝ) ^ 50 * (c : ℝ) ^ 50 := by ring
    have h2_210 : (2 : ℝ) ^ 210 ≤ (c : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 210 ≤ 224)).trans hc224
    have h2_50 : (2 : ℝ) ^ 50 ≤ (c : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 50 ≤ 224)).trans hc224
    have h1c : (1 : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast le_trans (Nat.one_le_pow 224 2 (by norm_num)) hc224
    have hc6 : (2 : ℝ) ^ 210 * (2 : ℝ) ^ 50 ≤ (c : ℝ) ^ 6 := by
      calc (2 : ℝ) ^ 210 * (2 : ℝ) ^ 50 ≤ (c : ℝ) * (c : ℝ) :=
            mul_le_mul h2_210 h2_50 (by positivity) (by positivity)
        _ = (c : ℝ) ^ 2 := by ring
        _ ≤ (c : ℝ) ^ 6 := pow_le_pow_right₀ h1c (by norm_num)
    have h64 : (64 * (b : ℝ)) ^ 35 = (2 : ℝ) ^ 210 * (b : ℝ) ^ 35 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, mul_pow, ← pow_mul]
    calc (64 * (b : ℝ)) ^ 35 = (2 : ℝ) ^ 210 * (b : ℝ) ^ 35 := h64
      _ ≤ (2 : ℝ) ^ 210 * ((2 : ℝ) ^ 50 * (c : ℝ) ^ 50) :=
          mul_le_mul_of_nonneg_left hb35' (by positivity)
      _ = ((2 : ℝ) ^ 210 * (2 : ℝ) ^ 50) * (c : ℝ) ^ 50 := by ring
      _ ≤ (c : ℝ) ^ 6 * (c : ℝ) ^ 50 := mul_le_mul_of_nonneg_right hc6 (by positivity)
      _ = (c : ℝ) ^ 56 := by ring
  have hc85 : ((c : ℝ) ^ (8 / 5 : ℝ)) ^ 35 = (c : ℝ) ^ 56 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h64b : 64 * (b : ℝ) ≤ (c : ℝ) ^ (8 / 5 : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 35 ≠ 0)).mp
      (hc85.symm ▸ hb35)
  have hc5 : (80 * (c : ℝ)) ^ 5 ≤ (c : ℝ) ^ 8 := by
    have hc3 : (80 : ℝ) ^ 5 ≤ (c : ℝ) ^ 3 := by
      have h35 : 80 ^ 5 ≤ c := by
        calc 80 ^ 5 ≤ (2 ^ 7) ^ 5 := Nat.pow_le_pow_left (by norm_num) 5
          _ = 2 ^ (7 * 5) := (pow_mul 2 7 5).symm
          _ ≤ 2 ^ 224 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
          _ ≤ c := hc224
      exact_mod_cast h35.trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) c)
    calc (80 * (c : ℝ)) ^ 5 = (80 : ℝ) ^ 5 * (c : ℝ) ^ 5 := by ring
      _ ≤ (c : ℝ) ^ 3 * (c : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hc3 (by positivity)
      _ = (c : ℝ) ^ 8 := by ring
  have hc85_5 : ((c : ℝ) ^ (8 / 5 : ℝ)) ^ 5 = (c : ℝ) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h80c : 80 * (c : ℝ) ≤ (c : ℝ) ^ (8 / 5 : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).mp
      (hc85_5.symm ▸ hc5)
  linarith

private lemma sum_Ico_mul_const_bd (m : ℕ) (hm : 1 ≤ m) (C : ℝ) :
    ∑ a ∈ Finset.Ico 1 m, (3 / 4 : ℝ) * (a : ℝ) * C =
      ((3 / 8 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1))) * C := by
  have hsum_a : (∑ a ∈ Finset.Ico 1 m, (a : ℝ)) = (1 / 2 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) := by
    have hnat := sum_Ico_one_nat m hm
    have hr : ((2 * ∑ a ∈ Finset.Ico 1 m, a : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr
    rw [Nat.cast_sub hm, Nat.cast_one] at hr
    linarith
  calc ∑ a ∈ Finset.Ico 1 m, (3 / 4 : ℝ) * (a : ℝ) * C
      = ((3 / 4 : ℝ) * C) * ∑ a ∈ Finset.Ico 1 m, (a : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = _ := by rw [hsum_a]; ring

end ConnectedHelpers

section ConnectedCases

private def AbStepSep {d : ℕ} (n : Fin d → ℕ) (f : (Fin d → ℕ) → ℤ)
    (i_cur i_prev : Fin d) : Prop :=
  ∃ M : ℝ,
    (∀ x ∈ hypercubeBox n, x i_cur + 1 ≤ n i_cur →
      (f x : ℝ) - (f (Function.update x i_cur (x i_cur + 1)) : ℝ) ≤ M) ∧
    (∀ y ∈ hypercubeBox n,
      M ≤ (f (Function.update y i_prev 1) : ℝ) -
        (f (Function.update y i_prev (n i_prev)) : ℝ))

private lemma step_le_dropMin_of_sep {d : ℕ} {n : Fin d → ℕ} (hn : ∀ j, 1 ≤ n j)
    {f : (Fin d → ℕ) → ℤ} {i_cur i_prev : Fin d}
    (hsep : AbStepSep n f i_cur i_prev) :
    ∀ x ∈ hypercubeBox n, x i_cur + 1 ≤ n i_cur →
      f x - f (Function.update x i_cur (x i_cur + 1)) ≤ dropMin n f i_prev := by
  obtain ⟨M, hM_up, hM_lo⟩ := hsep
  intro x hx hxi
  refine le_dropMin (hypercubeBox_nonempty hn) fun y hy ↦ ?_
  have h1 := hM_up x hx hxi
  have h2 := hM_lo y hy
  exact Int.cast_le.mp (show ((f x - f (Function.update x i_cur (x i_cur + 1)) : ℤ) : ℝ) ≤
    ((f (Function.update y i_prev 1) - f (Function.update y i_prev (n i_prev)) : ℤ) : ℝ) by
    push_cast; linarith)

private abbrev abStepFun (h b c : ℕ) (x : Fin (2 * h - 3) → ℕ) : ℤ :=
  ((h • abPoint h b c x).card : ℤ)

private lemma odd_drop_ge {h b c : ℕ} (hh : 4 ≤ h) (hb3 : 3 ≤ b) (hc : 2 ^ (14 * h ^ 2) ≤ c)
    {i_prev : Fin (2 * h - 3)} (hi_prev_lt : i_prev.1 < 2 * h - 4)
    (hi_prev_odd : i_prev.1 % 2 = 1) {y : Fin (2 * h - 3) → ℕ}
    (hy : y ∈ hypercubeBox (abBounds h b c)) :
    let μ := h - 1 - i_prev.1 / 2
    (3 / 32 : ℝ) * (c : ℝ) ^ (8 / 5 : ℝ) *
        (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) ≤
      (abStepFun h b c (Function.update y i_prev 1) : ℝ) -
        (abStepFun h b c (Function.update y i_prev (abBounds h b c i_prev)) : ℝ) := by
  intro μ
  have hc_pos : 1 ≤ c := Nat.one_le_of_lt (lt_of_lt_of_le (by positivity) hc)
  have hfl_sub := rpow_eight_tenths_sub_two hh hc
  have hnbnd : abBounds h b c i_prev = Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)) - 1 :=
    abBounds_odd hi_prev_lt.ne (by omega)
  have hμ2 : 2 ≤ μ := by dsimp only [μ]; omega
  have hμh : μ ≤ h - 1 := by dsimp only [μ]; omega
  let g : ℕ → ℝ := fun a ↦
    (3 / 4 : ℝ) * (a : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ)
  have hg : ∀ a, 1 ≤ a → a + 1 ≤ abBounds h b c i_prev →
      g a ≤ (abStepFun h b c (Function.update y i_prev a) : ℝ) -
        (abStepFun h b c (Function.update y i_prev (a + 1)) : ℝ) := by
    intro a ha1 han
    have hy_a : Function.update y i_prev a ∈ hypercubeBox (abBounds h b c) :=
      update_mem_hypercubeBox hy ha1 (by omega)
    have hp := abPoint_params hh hc hy_a
    obtain ⟨_, _, ht_val, hupd⟩ :=
      abPoint_update_odd hh (Function.update y i_prev a) (i := i_prev) hi_prev_lt hi_prev_odd
    rw [Function.update_self] at ht_val hupd
    rw [Function.update_idem] at hupd
    have hst := card_nsmul_abSet_step_t (μ := μ) hh hb3 hp.1 hp.2.1 hc hμ2 hμh
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    have hst' := hst.2.1
    rw [ht_val, ← abPoint_def, ← hupd] at hst'
    simpa [abStepFun, g] using hst'
  have htel := telescope_drop i_prev (abBounds_ge_one hh hc i_prev) g y hg
  have hsum_g := sum_Ico_mul_const_bd (abBounds h b c i_prev) (abBounds_ge_one hh hc i_prev)
    (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ)
  have hni_lo : (1 / 2 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ) ≤ (abBounds h b c i_prev : ℝ) - 1 := by
    rw [hnbnd]; exact hfl_sub.1
  have hni_lo2 : (1 / 2 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ) ≤ (abBounds h b c i_prev : ℝ) := by
    linarith
  have hc85 : (c : ℝ) ^ (8 / 10 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ) = (c : ℝ) ^ (8 / 5 : ℝ) := by
    rw [← Real.rpow_add (by exact_mod_cast hc_pos)]; norm_num
  have hquad : (3 / 32 : ℝ) * (c : ℝ) ^ (8 / 5 : ℝ) ≤
      (3 / 8 : ℝ) * ((abBounds h b c i_prev : ℝ) * ((abBounds h b c i_prev : ℝ) - 1)) := by
    calc (3 / 32 : ℝ) * (c : ℝ) ^ (8 / 5 : ℝ)
        = (3 / 8 : ℝ) * (((1 / 2 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ)) *
            ((1 / 2 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ))) := by rw [← hc85]; ring
      _ ≤ (3 / 8 : ℝ) * ((abBounds h b c i_prev : ℝ) * ((abBounds h b c i_prev : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hni_lo2 hni_lo (by positivity)
            (by positivity)) (by norm_num)
  calc (3 / 32 : ℝ) * (c : ℝ) ^ (8 / 5 : ℝ) *
        (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ)
      ≤ ((3 / 8 : ℝ) * ((abBounds h b c i_prev : ℝ) * ((abBounds h b c i_prev : ℝ) - 1))) *
          (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) :=
        mul_le_mul_of_nonneg_right hquad (by positivity)
    _ = ∑ a ∈ Finset.Ico 1 (abBounds h b c i_prev), g a := hsum_g.symm
    _ ≤ _ := htel

private lemma lemmaAb_sep_last {h b c : ℕ} (hh : 4 ≤ h) (hb3 : 3 ≤ b)
    (hc : 2 ^ (14 * h ^ 2) ≤ c) {i_cur i_prev : Fin (2 * h - 3)}
    (hi_eq : i_cur.1 = i_prev.1 + 1) (hlast : i_cur.1 = 2 * h - 4) :
    AbStepSep (abBounds h b c) (abStepFun h b c) i_cur i_prev := by
  have hc_pos : 1 ≤ c := Nat.one_le_of_lt (lt_of_lt_of_le (by positivity) hc)
  have hc_lt : 1 < c := lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by norm_num)) hc
  have hcr10 : 8 * (h : ℝ) ^ 4 ≤ (c : ℝ) ^ (1 / 10 : ℝ) := eight_mul_pow_four_le_c_rpow hh hc
  let M : ℝ := (5 / 2 : ℝ) * (h : ℝ) ^ 2 * (c : ℝ) *
    (Nat.choose (h - 3 + c - 1) (h - 3) : ℝ)
  refine ⟨M, ?_, ?_⟩
  · intro x hx hxi
    have hp := abPoint_params hh hc hx
    have hupd := abPoint_update_last hh hlast (x := x) (b := b) (c := c)
    have hcur_eq : (⟨2 * h - 4, by omega⟩ : Fin (2 * h - 3)) = i_cur := Fin.ext hlast.symm
    have hbnd : abBounds h b c i_cur = (h - 1) * (b - 2) + 1 := abBounds_last hlast
    have hjs : abJ h x + 1 ≤ (h - 1) * (b - 2) + 1 := by
      rw [abJ_eval hh x, hcur_eq]; omega
    have hdiff_nat :
        ((h • abPoint h b c x).card : ℝ) -
          ((h • abPoint h b c (Function.update x i_cur (x i_cur + 1))).card : ℝ) =
        ∑ η ∈ Finset.range (h - 1),
          ((η • sparseSetC h (abS h x) (abT h x) (abTh h c x)).card : ℝ) *
            ((((h - η) • denseSetB h (abJ h x) b).card : ℝ) -
              (((h - η) • denseSetB h (abJ h x + 1) b).card : ℝ)) := by
      rw [hupd, abPoint_def, card_nsmul_abSet, card_nsmul_abSet]
      push_cast
      rw [← Finset.sum_sub_distrib, sum_range_succ_succ_split (by omega : 2 ≤ h)]
      have h1_0 : ((h - h) • denseSetB h (abJ h x) b).card = 1 := by
        rw [Nat.sub_self, zero_nsmul, Finset.card_zero]
      have h2_0 : ((h - h) • denseSetB h (abJ h x + 1) b).card = 1 := by
        rw [Nat.sub_self, zero_nsmul, Finset.card_zero]
      have h1_1 : ((h - (h - 1)) • denseSetB h (abJ h x) b).card = b := by
        rw [show h - (h - 1) = 1 by omega, one_nsmul, denseSetB_card (by omega) hb3 hp.2.1]
      have h2_1 : ((h - (h - 1)) • denseSetB h (abJ h x + 1) b).card = b := by
        rw [show h - (h - 1) = 1 by omega, one_nsmul, denseSetB_card (by omega) hb3 hjs]
      simp only [h1_0, h2_0, h1_1, h2_1, sub_self, add_zero]
      exact Finset.sum_congr rfl fun η _ ↦ by ring
    have hterm : ∀ η ∈ Finset.range (h - 1),
        ((η • sparseSetC h (abS h x) (abT h x) (abTh h c x)).card : ℝ) *
          ((((h - η) • denseSetB h (abJ h x) b).card : ℝ) -
            (((h - η) • denseSetB h (abJ h x + 1) b).card : ℝ)) ≤
        (5 / 4 : ℝ) * (h : ℝ) * (Nat.choose (h - 2 + c - 1) (h - 2) : ℝ) := fun η hη ↦ by
      rw [Finset.mem_range] at hη
      have hC := card_nsmul_sparseSetC_le hh hc hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 (by omega : η ≤ h)
      have hch := choose_mono_left hc_pos (by omega : η ≤ h - 2)
      have hB := lemmadense_a (by omega) hb3 (by omega : 2 ≤ abJ h x + 1) hjs
        (by omega : 2 ≤ h - η) (by omega)
      have hBr : (((h - η) • denseSetB h (abJ h x) b).card : ℝ) -
          (((h - η) • denseSetB h (abJ h x + 1) b).card : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast hB.2
      have hBnn : (0 : ℝ) ≤ (((h - η) • denseSetB h (abJ h x) b).card : ℝ) -
          (((h - η) • denseSetB h (abJ h x + 1) b).card : ℝ) := by
        exact_mod_cast hB.1
      have hC_ch : ((η • sparseSetC h (abS h x) (abT h x) (abTh h c x)).card : ℝ) ≤
          (5 / 4 : ℝ) * (Nat.choose (h - 2 + c - 1) (h - 2) : ℝ) :=
        hC.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hch) (by norm_num))
      calc _ ≤ ((5 / 4 : ℝ) * (Nat.choose (h - 2 + c - 1) (h - 2) : ℝ)) * (h : ℝ) :=
            mul_le_mul hC_ch hBr hBnn (by positivity)
        _ = _ := by ring
    have hle_sum := (Finset.sum_le_sum hterm).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hch2 := choose_succ_le_two_mul (c := c) (r := h - 2) (by omega) (by
      have h1 : h - 2 ≤ h := Nat.sub_le h 2
      have h2 : h ≤ 14 * h ^ 2 := by nlinarith
      exact h1.trans (h2.trans (Nat.lt_two_pow_self.le.trans hc)))
    rw [show h - 2 - 1 = h - 3 by omega] at hch2
    have hh1r : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
    dsimp only [abStepFun]
    push_cast
    rw [hdiff_nat]
    calc _ ≤ ((h - 1 : ℕ) : ℝ) *
          ((5 / 4 : ℝ) * (h : ℝ) * (Nat.choose (h - 2 + c - 1) (h - 2) : ℝ)) := hle_sum
      _ ≤ (h : ℝ) * ((5 / 4 : ℝ) * (h : ℝ) *
            (2 * (c : ℝ) * (Nat.choose (h - 3 + c - 1) (h - 3) : ℝ))) :=
          mul_le_mul hh1r (mul_le_mul_of_nonneg_left hch2 (by positivity))
            (by positivity) (by positivity)
      _ = M := by dsimp [M]; ring
  · intro y hy
    have hh4 : (128 : ℝ) * (h : ℝ) ^ 2 ≤ (c : ℝ) ^ (3 / 5 : ℝ) := by
      have h128 : 128 * h ^ 2 ≤ 8 * h ^ 4 := by
        calc 128 * h ^ 2 = 8 * (16 * h ^ 2) := by ring
          _ ≤ 8 * (h ^ 2 * h ^ 2) :=
              Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ (by nlinarith))
          _ = 8 * h ^ 4 := by ring
      have h128r : (128 : ℝ) * (h : ℝ) ^ 2 ≤ (c : ℝ) ^ (1 / 10 : ℝ) :=
        le_trans (by exact_mod_cast h128) hcr10
      have hc13 : (c : ℝ) ^ (1 / 10 : ℝ) ≤ (c : ℝ) ^ (3 / 5 : ℝ) :=
        (Real.rpow_le_rpow_left_iff (by exact_mod_cast hc_lt)).mpr (by norm_num)
      exact h128r.trans hc13
    have hcoef : (5 / 2 : ℝ) * (h : ℝ) ^ 2 * (c : ℝ) ≤ (3 / 32 : ℝ) * (c : ℝ) ^ (8 / 5 : ℝ) := by
      have hc35 : (c : ℝ) ^ (3 / 5 : ℝ) * (c : ℝ) = (c : ℝ) ^ (8 / 5 : ℝ) := by
        nth_rw 2 [← Real.rpow_one (c : ℝ)]
        rw [← Real.rpow_add (by exact_mod_cast hc_pos)]; norm_num
      calc (5 / 2 : ℝ) * (h : ℝ) ^ 2 * (c : ℝ)
          ≤ (3 / 32 : ℝ) * ((128 : ℝ) * (h : ℝ) ^ 2) * (c : ℝ) := by nlinarith
        _ ≤ (3 / 32 : ℝ) * (c : ℝ) ^ (3 / 5 : ℝ) * (c : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh4 (by norm_num)) (by positivity)
        _ = _ := by rw [mul_assoc, hc35]
    have hdrop := odd_drop_ge hh hb3 hc (by omega : i_prev.1 < 2 * h - 4)
      (by omega : i_prev.1 % 2 = 1) hy
    have hμ_eq : h - (h - 1 - i_prev.1 / 2) - 1 = h - 3 := by omega
    dsimp only at hdrop
    rw [hμ_eq] at hdrop
    exact (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans hdrop

private lemma lemmaAb_sep_even {h k b c : ℕ} (hh : 4 ≤ h) (hk : 2 ^ (20 * h ^ 2) ≤ k)
    (hb3 : 3 ≤ b) (hb_hi : b ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)))
    (hc_eq : c = k - b) (hc : 2 ^ (14 * h ^ 2) ≤ c) {i_cur i_prev : Fin (2 * h - 3)}
    (hi_eq : i_cur.1 = i_prev.1 + 1) (hi_lt : i_cur.1 < 2 * h - 4) (hev : i_cur.1 % 2 = 0) :
    AbStepSep (abBounds h b c) (abStepFun h b c) i_cur i_prev := by
  let μ : ℕ := h - i_cur.1 / 2
  have hμ3 : 3 ≤ μ := by dsimp only [μ]; omega
  have hμh1 : μ ≤ h - 1 := by dsimp only [μ]; omega
  let M : ℝ := (5 / 4 : ℝ) * (Nat.choose (h - μ + c - 1) (h - μ) : ℝ) +
    (2 : ℝ) * (b : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ)
  refine ⟨M, ?_, ?_⟩
  · intro x hx _
    have hp := abPoint_params hh hc hx
    obtain ⟨_, _, hupd⟩ := abPoint_update_even hh x hi_lt hev
    have hst := card_nsmul_abSet_step_s hh hb3 hp.1 hp.2.1 hc hμ3 hμh1
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    dsimp only [abStepFun, M]
    rw [show h - i_cur.1 / 2 = μ by rfl] at hupd
    rw [hupd, abPoint_def]
    push_cast
    linarith [hst.2.2]
  · intro y hy
    have hμ_le_c : h - μ ≤ c := by
      have h1 : h - μ ≤ h := Nat.sub_le _ _
      have h2 : h ≤ 14 * h ^ 2 := by nlinarith
      exact h1.trans (h2.trans (Nat.lt_two_pow_self.le.trans hc))
    have hch := choose_succ_le_two_mul (c := c) (r := h - μ) (by omega) hμ_le_c
    have hbc := b_and_c_le_c_pow_eight_fifths hh hk hb_hi hc_eq
    have hM_le : M ≤ ((3 / 32 : ℝ) * (c : ℝ) ^ (8 / 5 : ℝ)) *
        (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) := by
      calc M ≤ (5 / 4 : ℝ) *
            (2 * (c : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ)) +
            (2 : ℝ) * (b : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hch (by norm_num)) le_rfl
        _ = ((5 / 2 : ℝ) * (c : ℝ) + 2 * (b : ℝ)) *
            (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) := by ring
        _ ≤ ((3 / 32 : ℝ) * (c : ℝ) ^ (8 / 5 : ℝ)) *
            (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hbc (by positivity)
    have hdrop := odd_drop_ge hh hb3 hc (by omega : i_prev.1 < 2 * h - 4)
      (by omega : i_prev.1 % 2 = 1) hy
    have hμ_eq : h - 1 - i_prev.1 / 2 = μ := by dsimp only [μ]; omega
    dsimp only at hdrop
    rw [hμ_eq] at hdrop
    exact hM_le.trans hdrop

private lemma lemmaAb_sep_odd {h b c : ℕ} (hh : 4 ≤ h) (hb3 : 3 ≤ b)
    (hc : 2 ^ (14 * h ^ 2) ≤ c) {i_cur i_prev : Fin (2 * h - 3)}
    (hi_eq : i_cur.1 = i_prev.1 + 1) (hi_lt : i_cur.1 < 2 * h - 4) (hodd : i_cur.1 % 2 = 1) :
    AbStepSep (abBounds h b c) (abStepFun h b c) i_cur i_prev := by
  have hc_pos : 1 ≤ c := Nat.one_le_of_lt (lt_of_lt_of_le (by positivity) hc)
  have hfl_sub := rpow_eight_tenths_sub_two hh hc
  have hcr10 : 8 * (h : ℝ) ^ 4 ≤ (c : ℝ) ^ (1 / 10 : ℝ) := eight_mul_pow_four_le_c_rpow hh hc
  have hi_prev_ev : i_prev.1 % 2 = 0 := by omega
  let μ : ℕ := h - 1 - i_cur.1 / 2
  have hμ2 : 2 ≤ μ := by dsimp only [μ]; omega
  have hμh : μ ≤ h - 1 := by dsimp only [μ]; omega
  let M : ℝ := (c : ℝ) ^ (8 / 10 : ℝ) *
    ((5 / 4 : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) +
      if μ ≤ h - 2 then
        (2 : ℝ) * (b : ℝ) * (Nat.choose (h - μ - 2 + c - 1) (h - μ - 2) : ℝ)
      else 0)
  refine ⟨M, ?_, ?_⟩
  · intro x hx _
    have hp := abPoint_params hh hc hx
    obtain ⟨_, _, _, hupd⟩ := abPoint_update_odd hh x hi_lt hodd
    have hst := card_nsmul_abSet_step_t hh hb3 hp.1 hp.2.1 hc hμ2 hμh
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    have ht_le : ((abT h x μ - 1 : ℕ) : ℝ) ≤ (c : ℝ) ^ (8 / 10 : ℝ) := by
      have hmem : μ ∈ Finset.Icc 2 (h - 1) := Finset.mem_Icc.mpr ⟨hμ2, hμh⟩
      have h1 : (abT h x μ : ℝ) ≤ (c : ℝ) ^ (8 / 10 : ℝ) :=
        le_trans (by exact_mod_cast (hp.2.2.2.1 μ hmem).2) (Nat.floor_le (by positivity))
      have h2 : 1 ≤ abT h x μ := by have := (hp.2.2.2.1 μ hmem).1; omega
      zify [h2]; linarith
    have hbd := hst.2.2.trans (mul_le_mul_of_nonneg_right ht_le (by positivity))
    dsimp only [abStepFun, M]
    rw [show h - 1 - i_cur.1 / 2 = μ by rfl] at hupd
    rw [hupd, abPoint_def]
    push_cast
    linarith [hbd]
  · intro y hy
    have hnbnd : abBounds h b c i_prev = Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) - 1 :=
      abBounds_even (by omega) hi_prev_ev
    let stepL : ℝ :=
      (3 / 4 : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) +
        if μ ≤ h - 2 then
          (3 / 4 : ℝ) * (b : ℝ) * (Nat.choose (h - μ - 2 + c - 1) (h - μ - 2) : ℝ)
        else 0
    have hg : ∀ a, 1 ≤ a → a + 1 ≤ abBounds h b c i_prev →
        stepL ≤ (abStepFun h b c (Function.update y i_prev a) : ℝ) -
          (abStepFun h b c (Function.update y i_prev (a + 1)) : ℝ) := by
      intro a ha1 han
      have hy_a : Function.update y i_prev a ∈ hypercubeBox (abBounds h b c) :=
        update_mem_hypercubeBox hy ha1 (by omega)
      have hp := abPoint_params hh hc hy_a
      obtain ⟨_, _, hupd⟩ :=
        abPoint_update_even hh (Function.update y i_prev a) (i := i_prev)
          (by omega) hi_prev_ev
      have hν_eq : h - i_prev.1 / 2 = μ + 1 := by dsimp only [μ]; omega
      rw [hν_eq, Function.update_self] at hupd
      rw [Function.update_idem] at hupd
      rcases Nat.eq_or_lt_of_le (show μ ≤ h - 1 by omega) with hμ_top | hμ_lt
      · have hst := card_nsmul_abSet_step_s_top (j := abJ h (Function.update y i_prev a))
          (b := b) hh hc hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        have heq_f : (abStepFun h b c (Function.update y i_prev a) : ℝ) -
            (abStepFun h b c (Function.update y i_prev (a + 1)) : ℝ) = 1 := by
          have hh_eq : μ + 1 = h := by omega
          rw [hh_eq] at hupd
          dsimp only [abStepFun]; rw [hupd, abPoint_def, hst]; push_cast; ring
        have hstepL : stepL = 3 / 4 := by
          dsimp only [stepL]
          rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (by omega)), hμ_top,
            show h - (h - 1) - 1 = 0 by omega]
          simp
        linarith
      · have hμ2' : μ ≤ h - 2 := by omega
        have hst := card_nsmul_abSet_step_s hh hb3 hp.1 hp.2.1 hc
          (by omega : 3 ≤ μ + 1) (by omega : μ + 1 ≤ h - 1) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        have hst' := hst.2.1
        rw [← abPoint_def, ← hupd, show h - (μ + 1) = h - μ - 1 by omega,
          show h - μ - 1 - 1 = h - μ - 2 by omega] at hst'
        simpa [abStepFun, stepL, hμ2'] using hst'
    have htel := telescope_drop i_prev (abBounds_ge_one hh hc i_prev) (fun _ ↦ stepL) y hg
    have hsum_L : ∑ _a ∈ Finset.Ico 1 (abBounds h b c i_prev), stepL =
        ((abBounds h b c i_prev : ℝ) - 1) * stepL := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (abBounds_ge_one hh hc i_prev), Nat.cast_one]
    have hni_lo : (1 / 2 : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) ≤ (abBounds h b c i_prev : ℝ) - 1 := by
      rw [hnbnd]; exact hfl_sub.2
    have hc89 : (2 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ) ≤ (3 / 8 : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) := by
      have h6 : (6 : ℝ) ≤ (c : ℝ) ^ (1 / 10 : ℝ) := by
        have h4 : (6 : ℝ) ≤ 8 * (h : ℝ) ^ 4 := by
          have : 6 ≤ 8 * h ^ 4 :=
            le_trans (by omega : 6 ≤ 8 * 4) (Nat.mul_le_mul_left 8
              (le_trans hh (Nat.le_self_pow (by norm_num : 4 ≠ 0) h)))
          exact_mod_cast this
        linarith [hcr10]
      have hmul : (c : ℝ) ^ (8 / 10 : ℝ) * (c : ℝ) ^ (1 / 10 : ℝ) = (c : ℝ) ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add (by exact_mod_cast hc_pos)]; norm_num
      calc (2 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ)
          ≤ ((3 / 8 : ℝ) * (c : ℝ) ^ (1 / 10 : ℝ)) * (c : ℝ) ^ (8 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (3 / 8 : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) := by
            rw [mul_assoc, mul_comm ((c : ℝ) ^ (1 / 10 : ℝ)), hmul]
    have hM_le : M ≤ ((abBounds h b c i_prev : ℝ) - 1) * stepL := by
      have hni_34 : (3 / 8 : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) ≤
          ((abBounds h b c i_prev : ℝ) - 1) * (3 / 4 : ℝ) := by
        linarith
      have hc8_nn : (0 : ℝ) ≤ (c : ℝ) ^ (8 / 10 : ℝ) := by positivity
      have hc1 : (5 / 4 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ) ≤
          ((abBounds h b c i_prev : ℝ) - 1) * (3 / 4 : ℝ) := by
        linarith
      have hc2 : (2 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ) ≤
          ((abBounds h b c i_prev : ℝ) - 1) * (3 / 4 : ℝ) := by
        linarith
      by_cases hμ2' : μ ≤ h - 2
      · simp only [M, stepL, ite_eq_left_iff.mpr (fun hnot ↦ absurd hμ2' hnot)]
        have ha1 : (c : ℝ) ^ (8 / 10 : ℝ) *
            ((5 / 4 : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ)) ≤
            ((abBounds h b c i_prev : ℝ) - 1) *
              ((3 / 4 : ℝ) * (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ)) := by
          calc _ = ((5 / 4 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ)) *
                  (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) := by ring
            _ ≤ (((abBounds h b c i_prev : ℝ) - 1) * (3 / 4 : ℝ)) *
                  (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) :=
                mul_le_mul_of_nonneg_right hc1 (by positivity)
            _ = _ := by ring
        have ha2 : (c : ℝ) ^ (8 / 10 : ℝ) *
            ((2 : ℝ) * (b : ℝ) * (Nat.choose (h - μ - 2 + c - 1) (h - μ - 2) : ℝ)) ≤
            ((abBounds h b c i_prev : ℝ) - 1) *
              ((3 / 4 : ℝ) * (b : ℝ) * (Nat.choose (h - μ - 2 + c - 1) (h - μ - 2) : ℝ)) := by
          calc _ = ((2 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ)) *
                  ((b : ℝ) * (Nat.choose (h - μ - 2 + c - 1) (h - μ - 2) : ℝ)) := by ring
            _ ≤ (((abBounds h b c i_prev : ℝ) - 1) * (3 / 4 : ℝ)) *
                  ((b : ℝ) * (Nat.choose (h - μ - 2 + c - 1) (h - μ - 2) : ℝ)) :=
                mul_le_mul_of_nonneg_right hc2 (by positivity)
            _ = _ := by ring
        linarith
      · simp only [M, stepL, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hμ2'), add_zero]
        calc _ = ((5 / 4 : ℝ) * (c : ℝ) ^ (8 / 10 : ℝ)) *
                (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) := by ring
          _ ≤ (((abBounds h b c i_prev : ℝ) - 1) * (3 / 4 : ℝ)) *
                (Nat.choose (h - μ - 1 + c - 1) (h - μ - 1) : ℝ) :=
              mul_le_mul_of_nonneg_right hc1 (by positivity)
          _ = _ := by ring
    exact (hM_le.trans hsum_L.symm.le).trans htel

end ConnectedCases

section MainLemmaAb

/-- Lemma `lemmaAb`: for `h ≥ 4`, `k ≥ 2 ^ (20 * h ^ 2)`, and
`b ∈ [3, k - ⌊k ^ 0.7⌋]`, the sparse–dense family `abFamily h b (k - b)` is `h`-connected. -/
theorem lemmaAb {h k b : ℕ} (hh : 4 ≤ h) (hk : 2 ^ (20 * h ^ 2) ≤ k) (hb3 : 3 ≤ b)
    (hb_hi : b ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ))) :
    IsConnectedFamily h k (abFamily h b (k - b)) := by
  let c := k - b
  have hc : 2 ^ (14 * h ^ 2) ≤ c := c_ge_pow_of_le_sub_floor hk hb_hi
  have hd : 1 ≤ 2 * h - 3 := by omega
  let n := abBounds h b c
  have hn : ∀ i, 1 ≤ n i := abBounds_ge_one hh hc
  let f : (Fin (2 * h - 3) → ℕ) → ℤ := abStepFun h b c
  have hmono : ∀ x ∈ hypercubeBox n, ∀ i (_hi : x i + 1 ≤ n i),
      f (Function.update x i (x i + 1)) ≤ f x := by
    intro x hx i hxi
    have hp := abPoint_params hh hc hx
    by_cases hi_last : i.1 = 2 * h - 4
    · have hupd := abPoint_update_last hh hi_last (x := x) (b := b) (c := c)
      dsimp only [f, abStepFun]
      rw [hupd, abPoint_def, Int.ofNat_le, card_nsmul_abSet, card_nsmul_abSet]
      refine Finset.sum_le_sum fun η hη ↦ Nat.mul_le_mul_left _ ?_
      rw [Finset.mem_range] at hη
      rcases Nat.eq_or_lt_of_le (show η ≤ h by omega) with rfl | hlt
      · rw [Nat.sub_self, zero_nsmul, zero_nsmul]
      · have hi_eq : (⟨2 * h - 4, by omega⟩ : Fin (2 * h - 3)) = i := Fin.ext hi_last.symm
        have hbnd : n i = (h - 1) * (b - 2) + 1 := abBounds_last hi_last
        have hjs : abJ h x + 1 ≤ (h - 1) * (b - 2) + 1 := by
          rw [abJ_eval hh x, hi_eq]; omega
        rcases Nat.eq_or_lt_of_le (show η ≤ h - 1 by omega) with rfl | hlt2
        · rw [show h - (h - 1) = 1 by omega, one_nsmul, one_nsmul,
            denseSetB_card (by omega) hb3 hp.2.1, denseSetB_card (by omega) hb3 hjs]
        · exact (lemmadense_step_mono (by omega) hb3 (by omega) hjs (h - η)).1
    · have hi_lt : i.1 < 2 * h - 4 := by omega
      rcases Nat.mod_two_eq_zero_or_one i.1 with hev | hodd
      · obtain ⟨hμ3, hμh, hupd⟩ := abPoint_update_even hh x hi_lt hev
        dsimp only [f, abStepFun]; rw [hupd, abPoint_def, Int.ofNat_le]
        rcases Nat.eq_or_lt_of_le hμh with hμ_top | hμ_lt
        · rw [hμ_top]
          have hs_top := card_nsmul_abSet_step_s_top (j := abJ h x) (b := b) hh hc
            hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
          omega
        · exact (card_nsmul_abSet_step_s hh hb3 hp.1 hp.2.1 hc hμ3 (by omega)
            hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).1
      · obtain ⟨hμ2, hμh, _, hupd⟩ := abPoint_update_odd hh x hi_lt hodd
        dsimp only [f, abStepFun]; rw [hupd, abPoint_def, Int.ofNat_le]
        exact (card_nsmul_abSet_step_t hh hb3 hp.1 hp.2.1 hc hμ2 hμh
          hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).1
  have hδ1 : stepMax n f ⟨0, hd⟩ = 1 := by
    have hcr : (16 : ℝ) ≤ (c : ℝ) ^ (9 / 10 : ℝ) := by
      have hc_lt : 1 < c := lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by norm_num)) hc
      exact (rpow_eight_tenths_ge_16 hh hc).trans
        ((Real.rpow_le_rpow_left_iff (by exact_mod_cast hc_lt)).mpr (by norm_num))
    have hfl3 : 3 ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) := Nat.le_floor (by norm_num; linarith)
    have hne : ((hypercubeBox n).filter fun x ↦ x ⟨0, hd⟩ + 1 ≤ n ⟨0, hd⟩).Nonempty := by
      refine ⟨fun _ ↦ 1, Finset.mem_filter.mpr ⟨mem_hypercubeBox_one hn, ?_⟩⟩
      have hb0 : n ⟨0, hd⟩ = Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) - 1 :=
        abBounds_even (by dsimp; omega) (by dsimp)
      dsimp only
      rw [hb0]
      omega
    have hstep1 : ∀ x ∈ hypercubeBox n, x ⟨0, hd⟩ + 1 ≤ n ⟨0, hd⟩ →
        f x - f (Function.update x ⟨0, hd⟩ (x ⟨0, hd⟩ + 1)) = 1 := by
      intro x hx _
      have hp := abPoint_params hh hc hx
      obtain ⟨_, _, hupd⟩ := abPoint_update_even hh x (i := ⟨0, hd⟩)
        (by dsimp; omega) rfl
      have hμh : h - (0 : ℕ) / 2 = h := by omega
      dsimp only at hupd
      rw [hμh] at hupd
      have hst := card_nsmul_abSet_step_s_top (j := abJ h x) (b := b) hh hc
        hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      dsimp only [f, abStepFun]; rw [hupd, abPoint_def, hst]; push_cast; ring
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' := Finset.mem_filter.mp hx₀
    exact le_antisymm (stepMax_le (by norm_num) fun x hx hxi ↦ (hstep1 x hx hxi).le)
      ((hstep1 x₀ hx₀'.1 hx₀'.2).symm ▸ le_stepMax hx₀'.1 hx₀'.2)
  have hstep : ∀ (i : ℕ) (hi : i + 1 < 2 * h - 3),
      stepMax n f ⟨i + 1, hi⟩ ≤ dropMin n f ⟨i, by omega⟩ := by
    intro i hi
    have hmain_sep : AbStepSep n f ⟨i + 1, hi⟩ ⟨i, by omega⟩ := by
      by_cases hlast : i + 1 = 2 * h - 4
      · exact lemmaAb_sep_last hh hb3 hc rfl hlast
      · have hi_lt : i + 1 < 2 * h - 4 := by omega
        rcases Nat.mod_two_eq_zero_or_one (i + 1) with hev | hodd
        · exact lemmaAb_sep_even hh hk hb3 hb_hi rfl hc rfl hi_lt hev
        · exact lemmaAb_sep_odd hh hb3 hc rfl hi_lt hodd
    exact stepMax_le (dropMin_nonneg hmono ⟨i, by omega⟩) (step_le_dropMin_of_sep hn hmain_sep)
  have hivt := lemmahypercubeIVT hd hn hmono hδ1 hstep
  rw [isConnectedFamily_iff]
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · rw [mem_abFamily_iff] at hA
    obtain ⟨x, hx, rfl⟩ := hA
    change (abPoint h b c x).card = k
    have hp := abPoint_params hh hc hx
    have hth := th_ge_three_fourths hh hc (fun m hm ↦ (hp.2.2.1 m hm).2)
      (fun m hm ↦ (hp.2.2.2.1 m hm).2) hp.2.2.2.2
    rw [abPoint_def, abSet_card hh hb3 hp.2.1 (fun m hm ↦ (hp.2.2.1 m hm).1)
      (fun m hm ↦ (hp.2.2.2.1 m hm).1) (by omega)]
    omega
  · refine ⟨(h • abPoint h b c n).card, (h • abPoint h b c (fun _ ↦ 1)).card, ?_⟩
    ext m
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [mem_abFamily_iff] at hA
      obtain ⟨x, hx, rfl⟩ := hA
      have hz : f x ∈ ((hypercubeBox n).image f : Set ℤ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx)
      rw [hivt, Set.mem_Icc] at hz
      exact Set.mem_Icc.mpr ⟨Int.ofNat_le.mp hz.1, Int.ofNat_le.mp hz.2⟩
    · intro hm
      rw [Set.mem_Icc] at hm
      have hz : (m : ℤ) ∈ ((hypercubeBox n).image f : Set ℤ) := by
        rw [hivt, Set.mem_Icc]; exact ⟨Int.ofNat_le.mpr hm.1, Int.ofNat_le.mpr hm.2⟩
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact ⟨abPoint h b c x, mem_abFamily_iff.mpr ⟨x, hx, rfl⟩, Int.ofNat.inj hfx⟩

end MainLemmaAb

end Papers.arxiv_2510_23022
