module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.LLPYDecoder

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Algebraic Kernel and Distance Lemmas for the `k = 2` Dual Decoder (Section 5)

This module proves the algebraic `k = 2` interpolation vanishing lemma, the one-dimensional kernel
bound for `f ↦ A₀ f + A₁ f(γ X)`, the encoding specification for `llpyEncodeDualPoly`, and the
equivalence between `llpyBlockDist` and Hamming distance over blocks.

## Main results

* `Papers.arxiv_2504_19470.LLPY.finrank_ker_k2_le_one`: kernel dimension `≤ 1` for
  `f ↦ A₀ f + A₁ f(γ X)` when `(A₀, A₁) ≠ (0, 0)`.
* `Papers.arxiv_2504_19470.LLPY.k2_interp_vanishes`: any degree-bounded `k = 2` bivariate
  interpolant vanishes on every folded codeword agreeing on `> 12 n / 25` blocks.
* `Papers.arxiv_2504_19470.LLPY.vecOfBits_llpyEncodeDualPoly`: bit-level dual encoding spec.
* `Papers.arxiv_2504_19470.LLPY.llpyBlockDist_eq_hammingDist`: block-Hamming distance spec.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Polynomial Finset
open scoped BigOperators

theorem coeff_comp_C_mul_X {F : Type*} [Field F] (f : F[X]) (c : F) (d : ℕ) :
    (f.comp (Polynomial.C c * Polynomial.X)).coeff d = f.coeff d * c ^ d := by
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ h1 h2 => simp [Polynomial.add_comp, h1, h2, add_mul]
  | monomial k a =>
    nth_rw 1 [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
      ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

/-- For `k = 2`, if `(A_0, A_1) ≠ (0, 0)` and `d ↦ γ ^ d` is injective on `Fin K`, then the linear
operator `f ↦ A_0 * f + A_1 * f(γ X)` on `Polynomial.degreeLT F K` has kernel dimension `≤ 1`. -/
theorem finrank_ker_k2_le_one {F : Type*} [Field F] {γ : F} {K : ℕ}
    (hinj : Function.Injective fun d : Fin K => γ ^ (d : ℕ))
    (A₀ A₁ : F[X]) (hne : A₀ ≠ 0 ∨ A₁ ≠ 0) :
    let L : (Fin K → F) →ₗ[F] F[X] :=
      { toFun := fun c =>
          let f : F[X] := ∑ d : Fin K, Polynomial.C (c d) * Polynomial.X ^ (d : ℕ)
          A₀ * f + A₁ * f.comp (Polynomial.C γ * Polynomial.X)
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, Polynomial.add_comp,
            mul_add]
          abel
        map_smul' := fun α c => by
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
            Polynomial.mul_comp, Polynomial.C_comp, RingHom.id_apply, Polynomial.smul_eq_C_mul]
          ring }
    Module.finrank F (LinearMap.ker L) ≤ 1 := by
  intro L
  classical
  -- Factor out the minimum trailing degree `s = min(natTrailingDegree A₀, natTrailingDegree A₁)`.
  let s : ℕ :=
    if h0 : A₀ = 0 then A₁.natTrailingDegree
    else if h1 : A₁ = 0 then A₀.natTrailingDegree
    else min A₀.natTrailingDegree A₁.natTrailingDegree
  have hdvd0 : Polynomial.X ^ s ∣ A₀ := by
    by_cases h0 : A₀ = 0
    · simp [h0]
    · rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      have hs : s ≤ A₀.natTrailingDegree := by
        dsimp only [s]; rw [dite_eq_right h0]; split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd hs)
  have hdvd1 : Polynomial.X ^ s ∣ A₁ := by
    by_cases h1 : A₁ = 0
    · simp [h1]
    · rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      have hs : s ≤ A₁.natTrailingDegree := by
        dsimp only [s]; split_ifs
        · exact le_rfl
        · exact min_le_right _ _
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd hs)
  obtain ⟨B₀, hB₀⟩ := hdvd0
  obtain ⟨B₁, hB₁⟩ := hdvd1
  have hconst_ne : B₀.coeff 0 ≠ 0 ∨ B₁.coeff 0 ≠ 0 := by
    by_cases h0 : A₀ = 0
    · right
      have h1 : A₁ ≠ 0 := hne.resolve_left (not_not.mpr h0)
      have hs : s = A₁.natTrailingDegree := by dsimp only [s]; rw [dite_eq_left h0]
      have hc : B₁.coeff 0 = A₁.coeff A₁.natTrailingDegree := by
        rw [← hs, hB₁, mul_comm]; simpa using (Polynomial.coeff_mul_X_pow B₁ s 0).symm
      rw [hc]
      exact Polynomial.trailingCoeff_ne_zero.mpr h1
    · by_cases h1 : A₁ = 0
      · left
        have hs : s = A₀.natTrailingDegree := by
          dsimp only [s]; rw [dite_eq_right h0, dite_eq_left h1]
        have hc : B₀.coeff 0 = A₀.coeff A₀.natTrailingDegree := by
          rw [← hs, hB₀, mul_comm]; simpa using (Polynomial.coeff_mul_X_pow B₀ s 0).symm
        rw [hc]
        exact Polynomial.trailingCoeff_ne_zero.mpr h0
      · have hs : s = min A₀.natTrailingDegree A₁.natTrailingDegree := by
          dsimp only [s]; rw [dite_eq_right h0, dite_eq_right h1]
        rcases le_total A₀.natTrailingDegree A₁.natTrailingDegree with hle | hle
        · left
          have hs0 : s = A₀.natTrailingDegree := by rw [hs, min_eq_left hle]
          have hc : B₀.coeff 0 = A₀.coeff A₀.natTrailingDegree := by
            rw [← hs0, hB₀, mul_comm]; simpa using (Polynomial.coeff_mul_X_pow B₀ s 0).symm
          rw [hc]
          exact Polynomial.trailingCoeff_ne_zero.mpr h0
        · right
          have hs1 : s = A₁.natTrailingDegree := by rw [hs, min_eq_right hle]
          have hc : B₁.coeff 0 = A₁.coeff A₁.natTrailingDegree := by
            rw [← hs1, hB₁, mul_comm]; simpa using (Polynomial.coeff_mul_X_pow B₁ s 0).symm
          rw [hc]
          exact Polynomial.trailingCoeff_ne_zero.mpr h1
  -- The linear polynomial `B₀.coeff 0 + B₁.coeff 0 * γ ^ d` vanishes for at most ONE `d : Fin K`.
  have huniq : ∀ d₁ d₂ : Fin K,
      B₀.coeff 0 + B₁.coeff 0 * γ ^ (d₁ : ℕ) = 0 →
      B₀.coeff 0 + B₁.coeff 0 * γ ^ (d₂ : ℕ) = 0 → d₁ = d₂ := by
    intro d₁ d₂ h1 h2
    by_cases hb1 : B₁.coeff 0 = 0
    · have hb0 := hconst_ne.resolve_right (not_not.mpr hb1)
      rw [hb1, zero_mul, add_zero] at h1; exact absurd h1 hb0
    · have heq : B₁.coeff 0 * γ ^ (d₁ : ℕ) = B₁.coeff 0 * γ ^ (d₂ : ℕ) := by
        linear_combination h1 - h2
      exact hinj (mul_left_cancel₀ hb1 heq)
  -- For any `c ∈ ker L`, `B₀ * f + B₁ * f(γ X) = 0`, so coeff `d` forces `(B₀(0)+B₁(0)γ^d) c d`
  -- to be determined by `{c u | u < d}`!
  have hker_step : ∀ (c : Fin K → F), c ∈ LinearMap.ker L →
      ∀ (d : Fin K), (∀ u : Fin K, (u : ℕ) < (d : ℕ) → c u = 0) →
        (B₀.coeff 0 + B₁.coeff 0 * γ ^ (d : ℕ)) * c d = 0 := by
    intro c hc d hprev
    have hL0 : L c = 0 := LinearMap.mem_ker.mp hc
    let f : F[X] := ∑ u : Fin K, Polynomial.C (c u) * Polynomial.X ^ (u : ℕ)
    have hf_coeff : ∀ k : ℕ, f.coeff k = if hk : k < K then c ⟨k, hk⟩ else 0 := fun k => by
      dsimp only [f]
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < K
      · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin K)]
        · simp
        · intro u _ hu; simp [show k ≠ (u : ℕ) from fun h => hu (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hk, Finset.sum_eq_zero]
        intro u _; simp [show k ≠ (u : ℕ) by omega]
    have hmul0 : Polynomial.X ^ s * (B₀ * f + B₁ * f.comp (Polynomial.C γ * Polynomial.X)) = 0 := by
      have : L c = Polynomial.X ^ s * (B₀ * f + B₁ * f.comp (Polynomial.C γ * Polynomial.X)) := by
        change A₀ * f + A₁ * f.comp (Polynomial.C γ * Polynomial.X) = _
        rw [hB₀, hB₁]; ring
      rw [← this, hL0]
    have hB_eq : B₀ * f + B₁ * f.comp (Polynomial.C γ * Polynomial.X) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero s Polynomial.X_ne_zero)
    have hd_coeff := congrArg (fun P : F[X] => P.coeff d.1) hB_eq
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
      at hd_coeff
    have hsum0 : ∑ x ∈ Finset.antidiagonal d.1, B₀.coeff x.1 * f.coeff x.2 =
        B₀.coeff 0 * c d := by
      rw [Finset.sum_eq_single (0, d.1)]
      · rw [hf_coeff d.1, dite_eq_left d.2]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hlt : b < d.1 := by
          by_contra hge
          have hb : b = d.1 := by omega
          have ha : a = 0 := by omega
          exact hne (Prod.ext ha hb)
        rw [hf_coeff b, dite_eq_left (lt_trans hlt d.2), hprev ⟨b, lt_trans hlt d.2⟩ hlt, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d.1)) hnot
    have hsum1 : ∑ x ∈ Finset.antidiagonal d.1,
        B₁.coeff x.1 * (f.comp (Polynomial.C γ * Polynomial.X)).coeff x.2 =
        B₁.coeff 0 * (c d * γ ^ (d : ℕ)) := by
      rw [Finset.sum_eq_single (0, d.1)]
      · rw [coeff_comp_C_mul_X, hf_coeff d.1, dite_eq_left d.2]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hlt : b < d.1 := by
          by_contra hge
          have hb : b = d.1 := by omega
          have ha : a = 0 := by omega
          exact hne (Prod.ext ha hb)
        rw [coeff_comp_C_mul_X, hf_coeff b, dite_eq_left (lt_trans hlt d.2),
          hprev ⟨b, lt_trans hlt d.2⟩ hlt, zero_mul, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d.1)) hnot
    rw [hsum0, hsum1] at hd_coeff
    linear_combination hd_coeff
  -- Construct an injective linear map `ker L →ₗ[F] F` (eval at the unique root `d₀`, or `0`).
  by_cases hex : ∃ d₀ : Fin K, B₀.coeff 0 + B₁.coeff 0 * γ ^ (d₀ : ℕ) = 0
  · obtain ⟨d₀, hd₀⟩ := hex
    let ev : LinearMap.ker L →ₗ[F] F :=
      { toFun := fun v => v.1 d₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj_ev : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨c, hc⟩ hcd0
      ext d
      have hzero : ∀ k (hk : k < K), c ⟨k, hk⟩ = 0 := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hk
          by_cases hkd : (⟨k, hk⟩ : Fin K) = d₀
          · rw [hkd]; exact hcd0
          · have hne_coeff : B₀.coeff 0 + B₁.coeff 0 * γ ^ k ≠ 0 := fun h0 =>
              hkd (huniq ⟨k, hk⟩ d₀ h0 hd₀)
            have hmul := hker_step c hc ⟨k, hk⟩ fun u hu => ih u.1 hu u.2
            exact (mul_eq_zero.mp hmul).resolve_left hne_coeff
      exact hzero d.1 d.2
    calc Module.finrank F (LinearMap.ker L)
        ≤ Module.finrank F F := LinearMap.finrank_le_finrank_of_injective hinj_ev
      _ = 1 := Module.finrank_self F
  · push Not at hex
    have hbot : LinearMap.ker L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      ext d
      have hzero : ∀ k (hk : k < K), c ⟨k, hk⟩ = 0 := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hk
          have hmul := hker_step c hc ⟨k, hk⟩ fun u hu => ih u.1 hu u.2
          exact (mul_eq_zero.mp hmul).resolve_left (hex ⟨k, hk⟩)
      exact hzero d.1 d.2
    rw [hbot, finrank_bot]
    exact Nat.zero_le 1

/-- For `k = 2`, any message polynomial `f` with `25 * hammingDist (frsEncode f) g < 13 * n`
satisfies the exact algebraic equation `A_0 * f + A_1 * f(γ X) = A₀` (in characteristic `2`) for
any interpolation tuple `(A₀, A_0, A_1)` vanishing on `(γ^{i m + j}, g_{i, j}, g_{i, j+1})`. -/
theorem k2_interp_vanishes {n : ℕ} (hn : 1 ≤ n)
    (g : Fin n → Fin (llpyM n) → llpyField n)
    (A₀ A_0 A_1 : (llpyField n)[X])
    (hA₀ : A₀ ∈ Polynomial.degreeLT (llpyField n) (llpyIntD0 n))
    (hA0 : A_0 ∈ Polynomial.degreeLT (llpyField n) (llpyIntD1 n))
    (hA1 : A_1 ∈ Polynomial.degreeLT (llpyField n) (llpyIntD1 n))
    (hΦ : ∀ (i : Fin n) (j : Fin (llpyM n - 1)),
      A₀.eval ((llpyGen n) ^ ((i : ℕ) * llpyM n + (j : ℕ))) +
        A_0.eval ((llpyGen n) ^ ((i : ℕ) * llpyM n + (j : ℕ))) *
          g i ⟨j.1, by have := j.2; omega⟩ +
        A_1.eval ((llpyGen n) ^ ((i : ℕ) * llpyM n + (j : ℕ))) *
          g i ⟨j.1 + 1, by have := j.2; omega⟩ = 0)
    {f : (llpyField n)[X]} (hf : f ∈ Polynomial.degreeLT (llpyField n) (llpyDualK n))
    (hdist : 25 * hammingDist (InformationTheory.frsEncode (llpyGen n) (llpyM n) n f) g < 13 * n) :
    A_0 * f + A_1 * f.comp (Polynomial.C (llpyGen n) * Polynomial.X) = A₀ := by
  have hm := llpyM_ge n
  have hKb := llpyK_bounds hn
  have hKlt : llpyDualK n < (llpyM n - 1) * n := by
    have : 5 * llpyDualK n ≤ llpyM n * n := hKb.2.2.1
    have hadd : (llpyM n - 1) * n + n = llpyM n * n := by
      have hm1 : llpyM n - 1 + 1 = llpyM n := by omega
      nlinarith
    have hle : 11 * n ≤ (llpyM n - 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  let P : (llpyField n)[X] :=
    A₀ + (A_0 * f + A_1 * f.comp (Polynomial.C (llpyGen n) * Polynomial.X))
  have hdeg_le : ∀ {D : ℕ} {q : (llpyField n)[X]},
      q ∈ Polynomial.degreeLT (llpyField n) D → q.natDegree ≤ D - 1 := fun {D q} hq => by
    by_cases h0 : q = 0
    · simp [h0]
    · have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hq)
      omega
  have hP_deg : P.natDegree < llpyIntD0 n := by
    have h0 : A₀.natDegree ≤ llpyIntD0 n - 1 := hdeg_le hA₀
    have h1 : (A_0 * f).natDegree ≤ llpyIntD0 n - 1 := by
      have ha := hdeg_le hA0; have hb := hdeg_le hf
      have := Polynomial.natDegree_mul_le (p := A_0) (q := f)
      simp only [llpyIntD0_eq, llpyIntD1_eq] at *; omega
    have h2 : (A_1 * f.comp (Polynomial.C (llpyGen n) * Polynomial.X)).natDegree ≤
        llpyIntD0 n - 1 := by
      have ha := hdeg_le hA1
      have hc : (f.comp (Polynomial.C (llpyGen n) * Polynomial.X)).natDegree ≤ f.natDegree := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd; rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_mul]
      have hb := hc.trans (hdeg_le hf)
      have := Polynomial.natDegree_mul_le (p := A_1)
        (q := f.comp (Polynomial.C (llpyGen n) * Polynomial.X))
      simp only [llpyIntD0_eq, llpyIntD1_eq] at *; omega
    have hle : P.natDegree ≤ llpyIntD0 n - 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le h0 ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)))
    have hD0_pos : 1 ≤ llpyIntD0 n := by simp only [llpyIntD0_eq, llpyIntD1_eq]; omega
    omega
  -- Count roots from agreeing blocks!
  let I_agree : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n =>
      InformationTheory.frsEncode (llpyGen n) (llpyM n) n f i = g i
  have hpart := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
    (fun i : Fin n => InformationTheory.frsEncode (llpyGen n) (llpyM n) n f i = g i)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  change I_agree.card + hammingDist (InformationTheory.frsEncode (llpyGen n) (llpyM n) n f) g = n
    at hpart
  have hagree_gt : 12 * n < 25 * I_agree.card := by omega
  have hD0_le : llpyIntD0 n ≤ I_agree.card * (llpyM n - 1) := by
    set M := (llpyM n - 1) * n - llpyDualK n
    have hdiv_le : 3 * ((M + 1) / 3) ≤ M + 1 := Nat.mul_div_le (M + 1) 3
    have hMK : M + llpyDualK n = (llpyM n - 1) * n := Nat.sub_add_cancel hKlt.le
    have h3D0 : 3 * llpyIntD0 n ≤ (llpyM n - 1) * n + 2 * llpyDualK n + 1 := by
      have hD0_eq : llpyIntD0 n = (M + 1) / 3 + llpyDualK n := by
        simp only [llpyIntD0_eq, llpyIntD1_eq]; omega
      omega
    have h5K : 5 * llpyDualK n ≤ llpyM n * n := hKb.2.2.1
    have hm1 : llpyM n - 1 + 1 = llpyM n := by omega
    have hsub : (llpyM n - 1) * n + n = llpyM n * n := by rw [← add_one_mul, hm1]
    have h11n : 11 * n ≤ (llpyM n - 1) * n := Nat.mul_le_mul_right n (by omega)
    have h25I : 12 * n + 1 ≤ 25 * I_agree.card := by omega
    have h75 : 3 * (12 * n + 1) * (llpyM n - 1) ≤ 75 * (I_agree.card * (llpyM n - 1)) := by
      calc 3 * (12 * n + 1) * (llpyM n - 1)
          ≤ 3 * (25 * I_agree.card) * (llpyM n - 1) := by gcongr
        _ = 75 * (I_agree.card * (llpyM n - 1)) := by ring
    have h25RHS : 25 * ((llpyM n - 1) * n + 2 * llpyDualK n + 1) <
        3 * (12 * n + 1) * (llpyM n - 1) := by
      have hcomm : 3 * (12 * n + 1) * (llpyM n - 1) =
          36 * ((llpyM n - 1) * n) + 3 * (llpyM n - 1) := by ring
      rw [hcomm]
      omega
    have : 75 * llpyIntD0 n ≤ 75 * (I_agree.card * (llpyM n - 1)) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hP0 : P = 0 := by
    by_contra hPne
    let φ : Fin n × Fin (llpyM n - 1) → llpyField n :=
      fun p => (llpyGen n) ^ ((p.1 : ℕ) * llpyM n + (p.2 : ℕ))
    have hφ : Function.Injective φ := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      have h1 : (i₁ : ℕ) * llpyM n + (j₁ : ℕ) < llpyM n * n := by
        calc (i₁ : ℕ) * llpyM n + (j₁ : ℕ)
            < (i₁ : ℕ) * llpyM n + llpyM n := Nat.add_lt_add_left (by have := j₁.2; omega) _
          _ = ((i₁ : ℕ) + 1) * llpyM n := by ring
          _ ≤ n * llpyM n := Nat.mul_le_mul_right _ i₁.2
          _ = llpyM n * n := mul_comm _ _
      have h2 : (i₂ : ℕ) * llpyM n + (j₂ : ℕ) < llpyM n * n := by
        calc (i₂ : ℕ) * llpyM n + (j₂ : ℕ)
            < (i₂ : ℕ) * llpyM n + llpyM n := Nat.add_lt_add_left (by have := j₂.2; omega) _
          _ = ((i₂ : ℕ) + 1) * llpyM n := by ring
          _ ≤ n * llpyM n := Nat.mul_le_mul_right _ i₂.2
          _ = llpyM n * n := mul_comm _ _
      have hidx := congrArg Fin.val (injective_llpyGen_pow n (a₁ := ⟨_, h1⟩) (a₂ := ⟨_, h2⟩) heq)
      dsimp only at hidx
      have hi : i₁.1 = i₂.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : (i₁.1 + 1) * llpyM n ≤ i₂.1 * llpyM n := Nat.mul_le_mul_right _ hlt
          rw [add_one_mul] at this
          have := j₁.2; omega
        · have : (i₂.1 + 1) * llpyM n ≤ i₁.1 * llpyM n := Nat.mul_le_mul_right _ hlt
          rw [add_one_mul] at this
          have := j₂.2; omega
      exact Prod.ext (Fin.ext hi) (Fin.ext (by simpa [hi] using hidx))
    have hsub : (I_agree ×ˢ (Finset.univ : Finset (Fin (llpyM n - 1)))).image φ ⊆
        P.roots.toFinset := by
      intro a ha
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp ha
      have hi_ag := (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2
      have hg0 : g i ⟨j.1, by have := j.2; omega⟩ = f.eval (φ (i, j)) := by
        rw [(congrFun hi_ag ⟨j.1, by have := j.2; omega⟩).symm, InformationTheory.frsEncode_apply]
      have hg1 : g i ⟨j.1 + 1, by have := j.2; omega⟩ = f.eval ((llpyGen n) * φ (i, j)) := by
        rw [(congrFun hi_ag ⟨j.1 + 1, by have := j.2; omega⟩).symm]
        simp only [InformationTheory.frsEncode_apply, φ]
        congr 1; rw [← pow_succ', show (i : ℕ) * llpyM n + (j.1 + 1) =
          (i : ℕ) * llpyM n + j.1 + 1 by omega]
      have hev : P.eval (φ (i, j)) = 0 := by
        dsimp only [P]
        rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          ← hg0, ← hg1, ← add_assoc]
        exact hΦ i j
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hev)
    have hcard : I_agree.card * (llpyM n - 1) ≤ P.natDegree := by
      calc I_agree.card * (llpyM n - 1)
          = (I_agree ×ˢ (Finset.univ : Finset (Fin (llpyM n - 1)))).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = ((I_agree ×ˢ (Finset.univ : Finset (Fin (llpyM n - 1)))).image φ).card :=
            (Finset.card_image_of_injective _ hφ).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hchar : CharP (llpyField n) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (llpyField n)).injective 2
  have hneg := eq_neg_of_add_eq_zero_right hP0
  rwa [CharTwo.neg_eq] at hneg

theorem length_llpyEncodeDualPoly (n : ℕ) (fFlat : List Bool) :
    (llpyEncodeDualPoly n fFlat).length = llpyWordBits n := by
  simp only [llpyEncodeDualPoly_eq]
  rw [List.length_flatMap]
  trans (List.replicate (n * llpyM n) (llpyT n)).sum
  · congr 1
    refine List.ext_getElem (by simp) fun q hq _ => ?_
    simp [gf2PowerToDualBits_eq, length_llpyIrredBits]
  · rw [List.sum_replicate, smul_eq_mul]
    simp only [llpyWordBits_eq, llpyBlockBits_eq]; ring

theorem vecOfBits_llpyEncodeDualPoly {n : ℕ} (_hn : 1 ≤ n) (fFlat : List Bool) :
    let f : (llpyField n)[X] :=
      ∑ d : Fin (llpyDualK n),
        Polynomial.C (fieldOfBits n (matSlice fFlat 1 (llpyT n) d.1 0)) * Polynomial.X ^ (d : ℕ)
    vecOfBits (llpyWordBits n) (llpyEncodeDualPoly n fFlat) =
      bitExpand n (llpyDualBasis n)
        ((FoldedRS.unscaleDual (injective_llpyGen_pow n)).symm
          (InformationTheory.frsEncode (llpyGen n) (llpyM n) n f)) := by
  intro f
  have ht_pos : 0 < llpyT n := by have := eight_le_llpyT n; omega
  have hp_len : (llpyIrredBits n).length = llpyT n := length_llpyIrredBits n
  ext k
  obtain ⟨⟨i, j, a⟩, rfl⟩ := (wordBitEquiv n).surjective k
  let q := (i : ℕ) * llpyM n + (j : ℕ)
  have hq_lt : q < n * llpyM n := by
    dsimp only [q]
    calc (i : ℕ) * llpyM n + (j : ℕ) < (i : ℕ) * llpyM n + llpyM n := Nat.add_lt_add_left j.2 _
      _ = ((i : ℕ) + 1) * llpyM n := by ring
      _ ≤ n * llpyM n := Nat.mul_le_mul_right _ i.2
  have hslice_cell : ∀ q' < n * llpyM n,
      (gf2PowerToDualBits (llpyIrredBits n)
        (gf2FieldMul (llpyIrredBits n) (llpyDualScaleBits n q')
          ((List.range (llpyDualK n)).foldl (fun acc d =>
            gf2Add acc (gf2FieldMul (llpyIrredBits n) (matSlice fFlat 1 (llpyT n) d 0)
              (llpyGenPowBits n (q' * d)))) (gf2Zero (llpyT n))))).length = llpyT n := by
    intro _ _; simp [gf2PowerToDualBits_eq, hp_len]
  have hbit_eq : (llpyEncodeDualPoly n fFlat).getD (wordBitEquiv n (i, j, a)) false =
      (gf2PowerToDualBits (llpyIrredBits n)
        (gf2FieldMul (llpyIrredBits n) (llpyDualScaleBits n q)
          ((List.range (llpyDualK n)).foldl (fun acc d =>
            gf2Add acc (gf2FieldMul (llpyIrredBits n) (matSlice fFlat 1 (llpyT n) d 0)
              (llpyGenPowBits n (q * d)))) (gf2Zero (llpyT n))))).getD a.1 false := by
    have hms := matSlice_matBuild (R := n * llpyM n) (C := 1) (t := llpyT n)
      (f := fun q' _ => gf2PowerToDualBits (llpyIrredBits n)
        (gf2FieldMul (llpyIrredBits n) (llpyDualScaleBits n q')
          ((List.range (llpyDualK n)).foldl (fun acc d =>
            gf2Add acc (gf2FieldMul (llpyIrredBits n) (matSlice fFlat 1 (llpyT n) d 0)
              (llpyGenPowBits n (q' * d)))) (gf2Zero (llpyT n)))))
      (fun q' hq' _ _ => hslice_cell q' hq') hq_lt (by omega : 0 < 1)
    have hmb : matBuild (n * llpyM n) 1
        (fun q' _ => gf2PowerToDualBits (llpyIrredBits n)
          (gf2FieldMul (llpyIrredBits n) (llpyDualScaleBits n q')
            ((List.range (llpyDualK n)).foldl (fun acc d =>
              gf2Add acc (gf2FieldMul (llpyIrredBits n) (matSlice fFlat 1 (llpyT n) d 0)
                (llpyGenPowBits n (q' * d)))) (gf2Zero (llpyT n))))) =
        llpyEncodeDualPoly n fFlat := by
      simp only [matBuild_eq, llpyEncodeDualPoly_eq]
      simp [List.range_one]
    rw [hmb] at hms
    rw [← hms, matSlice_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take,
      ite_eq_left a.2, List.getElem?_drop]
    congr 2; rw [wordBitEquiv_val]; dsimp only [q]; ring
  rw [vecOfBits_apply, hbit_eq, gf2PowerToDualBits_spec n _ a, fieldOfBits_gf2FieldMul,
    bitExpand_apply,
    FoldedRS.unscaleDual_symm_apply, InformationTheory.frsEncode_apply]
  dsimp only [q]
  rw [fieldOfBits_llpyDualScaleBits n i j]
  congr 2
  have hev_fold : ∀ (m' : ℕ),
      ((List.range m').foldl (fun acc d =>
        gf2Add acc (gf2FieldMul (llpyIrredBits n) (matSlice fFlat 1 (llpyT n) d 0)
          (llpyGenPowBits n (q * d)))) (gf2Zero (llpyT n))).length = llpyT n ∧
      fieldOfBits n ((List.range m').foldl (fun acc d =>
        gf2Add acc (gf2FieldMul (llpyIrredBits n) (matSlice fFlat 1 (llpyT n) d 0)
          (llpyGenPowBits n (q * d)))) (gf2Zero (llpyT n))) =
      ∑ d ∈ Finset.range m',
        fieldOfBits n (matSlice fFlat 1 (llpyT n) d 0) * ((llpyGen n) ^ q) ^ d := by
    intro m'
    induction m' with
    | zero => exact ⟨by simp [gf2Zero_eq], by simp [fieldOfBits_gf2Zero]⟩
    | succ m' ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ]
      have hmul_len : (gf2FieldMul (llpyIrredBits n) (matSlice fFlat 1 (llpyT n) m' 0)
          (llpyGenPowBits n (q * m'))).length = llpyT n := by
        rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
      refine ⟨by rw [length_gf2Add, ih.1], ?_⟩
      rw [fieldOfBits_gf2Add n ih.1 hmul_len, ih.2, fieldOfBits_gf2FieldMul,
        fieldOfBits_llpyGenPowBits, pow_mul]
  rw [(hev_fold (llpyDualK n)).2, ← Fin.sum_univ_eq_sum_range]
  dsimp only [f, q]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

theorem llpyBlockDist_eq_hammingDist {n : ℕ} {w1 w2 : List Bool}
    (hw1 : w1.length = llpyWordBits n) (hw2 : w2.length = llpyWordBits n) :
    llpyBlockDist n w1 w2 =
      hammingDist
        ((bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) w1))
        ((bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) w2)) := by
  have hfold : ∀ (k : ℕ) (P : ℕ → Bool),
      (List.range k).foldl (fun acc i => if P i then acc else acc + 1) 0 =
        ((Finset.range k).filter fun i => P i = false).card := by
    intro k P
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
      cases hPk : P k
      · rw [ite_eq_right (by simp), ite_eq_left rfl, Finset.card_insert_of_notMem (by simp)]
      · rw [ite_eq_left rfl, ite_eq_right (by simp)]
  unfold hammingDist; simp only [llpyBlockDist_eq]
  rw [hfold]
  refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi => ?_)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun i hi => ⟨i.1, ?_, rfl⟩)
  all_goals
    have heq_iff : ∀ (i : Fin n),
        (matSlice w1 1 (llpyBlockBits n) i.1 0 == matSlice w2 1 (llpyBlockBits n) i.1 0) = true ↔
        (bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) w1) i =
        (bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) w2) i := fun i => by
      rw [beq_iff_eq]
      have hlen1 : (matSlice w1 1 (llpyBlockBits n) i.1 0).length = llpyBlockBits n := by
        simp only [matSlice_eq]; rw [List.length_take, List.length_drop,
          hw1]; simp only [llpyWordBits_eq]
        have hle : (i.1 + 1) * llpyBlockBits n ≤ n * llpyBlockBits n :=
          Nat.mul_le_mul_right _ i.2
        rw [mul_one, add_zero]
        exact min_eq_left (Nat.le_sub_of_add_le (by linarith))
      have hlen2 : (matSlice w2 1 (llpyBlockBits n) i.1 0).length = llpyBlockBits n := by
        simp only [matSlice_eq]; rw [List.length_take, List.length_drop,
          hw2]; simp only [llpyWordBits_eq]
        have hle : (i.1 + 1) * llpyBlockBits n ≤ n * llpyBlockBits n :=
          Nat.mul_le_mul_right _ i.2
        rw [mul_one, add_zero]
        exact min_eq_left (Nat.le_sub_of_add_le (by linarith))
      constructor
      · intro h
        funext j
        apply (llpyDualBasis n).repr.injective
        ext a
        have hrepr : ∀ (w : List Bool),
            (llpyDualBasis n).repr
              ((bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) w) i j) a =
            bitToZ2 (w.getD (wordBitEquiv n (i, j, a)) false) := fun w => by
          have := congrFun ((bitExpand n (llpyDualBasis n)).apply_symm_apply
            (vecOfBits (llpyWordBits n) w)) (wordBitEquiv n (i, j, a))
          rwa [bitExpand_apply, vecOfBits_apply] at this
        rw [hrepr, hrepr]
        have hidx : (j : ℕ) * llpyT n + (a : ℕ) < llpyBlockBits n := by
          simp only [llpyBlockBits_eq]; have := j.2; have := a.2; nlinarith
        have hget := congrArg (fun l => l.getD ((j : ℕ) * llpyT n + (a : ℕ)) false) h
        simp only [matSlice_eq, mul_one, add_zero, List.getD_eq_getElem?_getD, List.getElem?_take,
          ite_eq_left hidx, List.getElem?_drop] at hget
        have hpos : i.1 * llpyBlockBits n + ((j : ℕ) * llpyT n + (a : ℕ)) =
            (wordBitEquiv n (i, j, a) : ℕ) := by
          rw [wordBitEquiv_val]; simp only [llpyBlockBits_eq]; ring
        rw [hpos] at hget
        simp only [List.getD_eq_getElem?_getD, hget]
      · intro h
        refine List.ext_getElem (hlen1.trans hlen2.symm) fun p hp1 hp2 => ?_
        have hpL : p < llpyBlockBits n := hlen1 ▸ hp1
        have ht_pos : 0 < llpyT n := by have := eight_le_llpyT n; omega
        let j : Fin (llpyM n) := ⟨p / llpyT n, Nat.div_lt_of_lt_mul (by
          simp only [llpyBlockBits_eq] at hpL; rwa [mul_comm])⟩
        let a : Fin (llpyT n) := ⟨p % llpyT n, Nat.mod_lt p ht_pos⟩
        have hp_eq : p = j.1 * llpyT n + a.1 := by
          dsimp only [j, a]; rw [mul_comm, Nat.div_add_mod]
        have hpos : i.1 * llpyBlockBits n + p = (wordBitEquiv n (i, j, a) : ℕ) := by
          rw [hp_eq, wordBitEquiv_val]; simp only [llpyBlockBits_eq]; ring
        have hj := congrArg (fun x => (llpyDualBasis n).repr (x j) a) h
        have hrepr : ∀ (w : List Bool),
            (llpyDualBasis n).repr
              ((bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) w) i j) a =
            bitToZ2 (w.getD (wordBitEquiv n (i, j, a)) false) := fun w => by
          have := congrFun ((bitExpand n (llpyDualBasis n)).apply_symm_apply
            (vecOfBits (llpyWordBits n) w)) (wordBitEquiv n (i, j, a))
          rwa [bitExpand_apply, vecOfBits_apply] at this
        rw [hrepr, hrepr] at hj
        have hbit : w1.getD (wordBitEquiv n (i, j, a)) false =
            w2.getD (wordBitEquiv n (i, j, a)) false := by
          have := congrArg z2ToBit hj; simpa using this
        have hg1 : (matSlice w1 1 (llpyBlockBits n) i.1 0)[p]'hp1 =
            w1.getD (wordBitEquiv n (i, j, a)) false := by
          have hget : (matSlice w1 1 (llpyBlockBits n) i.1 0).getD p false =
              (matSlice w1 1 (llpyBlockBits n) i.1 0)[p]'hp1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1, Option.getD_some]
          rw [← hget, matSlice_eq, mul_one, add_zero, List.getD_eq_getElem?_getD,
            List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hpL,
            List.getElem?_drop, hpos]
        have hg2 : (matSlice w2 1 (llpyBlockBits n) i.1 0)[p]'hp2 =
            w2.getD (wordBitEquiv n (i, j, a)) false := by
          have hget : (matSlice w2 1 (llpyBlockBits n) i.1 0).getD p false =
              (matSlice w2 1 (llpyBlockBits n) i.1 0)[p]'hp2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some]
          rw [← hget, matSlice_eq, mul_one, add_zero, List.getD_eq_getElem?_getD,
            List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hpL,
            List.getElem?_drop, hpos]
        rw [hg1, hg2, hbit]
  · rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, fun heq => ?_⟩
    have := (heq_iff ⟨i, Finset.mem_range.mp hi.1⟩).mpr heq
    simp [this] at hi
  · rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_range.mpr i.2, ?_⟩
    rw [Bool.eq_false_iff]
    intro ht
    exact hi.2 ((heq_iff i).mp ht)


end LLPY

end Papers.arxiv_2504_19470
