module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2512_23121.MatchingCompat
public import Papers.arxiv_2512_23121.RazSpiekerMarginals

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_23121.RazSpiekerContraction
import Papers.arxiv_2512_23121.RazSpiekerCycles
import Papers.arxiv_2512_23121.RazSpiekerEntropy

/-!
# Unconditional Proof of the Raz–Spieker Bound (Lemma 4.2 of `arXiv:2512.23121`)

This module combines the finite-sum information theory (`RazSpiekerEntropy`), spectral dense-digraph
simple-cycle counting (`RazSpiekerCycles`), and sequential `U`-contraction (`RazSpiekerContraction`)
to prove Lemma 4.2 (`lem:raz_spieker`, Raz & Spieker 1995) unconditionally under standard Lean
axioms:

$$C_k \ge 2^{\Omega(k \log \log k)}.$$

## Main results

* `Papers.arxiv_2512_23121.raz_spieker_rect_bound`: every nonempty 1-rectangle `(A, B)` of
  $\mathcal{M}_n$ with `exp (r ^ 120) ≤ n` (`r ≥ 2`) has `rectDeficit A B ≥ 2 * n * log r`.
* `Papers.arxiv_2512_23121.lem_raz_spieker`: Lemma 4.2 (`lem:raz_spieker`),
  `∃ c > 0, ∃ k₀, ∀ k ≥ k₀, (2 : ℝ) ^ (c * k * Real.log (Real.log k)) ≤ matchingCoverNumberNat k`.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat

/-! ### Step 1: Potential descent to a regular, quasi-independent 1-rectangle -/

/-- Potential descent: starting from a nonempty 1-rectangle `(A₀, B₀)` on `Fin n` with initial
weighted potential at most `n / 2`, sequential 1-step and `T`-step `U`-contractions produce a
nonempty 1-rectangle `(A, B)` on `Fin m` (`n / 2 ≤ m ≤ n`) with every row deficit at most `K` and
combined conditional-entropy drop at most `ε_KL`. -/
private theorem exists_regular_quasi_indep_rect {n T : ℕ} {K ε_KL : ℝ}
    (hK : 0 < K) (hε : 0 < ε_KL) (hT2 : 2 ≤ T) (h8T : 8 * T ≤ n) (hn16 : 16 ≤ n)
    {A₀ B₀ : Finset (Perm (Fin n))} (hA₀ : A₀.Nonempty) (hB₀ : B₀.Nonempty)
    (hR₀ : IsSymMatchingRect A₀ B₀)
    (hΦ₀ : (1 / K) * rectDeficit A₀ B₀ +
        ((T : ℝ) / (((n : ℝ) / 4) * ε_KL)) * (totalCorr A₀ + totalCorr B₀) ≤ (n : ℝ) / 2) :
    ∃ m : ℕ, n / 2 ≤ m ∧ m ≤ n ∧ T + 2 ≤ m ∧
      ∃ A B : Finset (Perm (Fin m)),
        A.Nonempty ∧ B.Nonempty ∧ IsSymMatchingRect A B ∧
        (∀ u : Fin m, rowDeficit A u ≤ K ∧ rowDeficit B u ≤ K) ∧
        (avgCondEnt A 0 - avgCondEnt A T) + (avgCondEnt B 0 - avgCondEnt B T) ≤ ε_KL := by
  set c₁ : ℝ := 1 / K
  set c₂ : ℝ := (T : ℝ) / (((n : ℝ) / 4) * ε_KL)
  have hc₁ : 0 < c₁ := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc₂ : 0 < c₂ := by positivity
  suffices h : ∀ (m : ℕ), m ≤ n →
      ∀ (A B : Finset (Perm (Fin m))),
        A.Nonempty → B.Nonempty → IsSymMatchingRect A B →
        (n : ℝ) / 2 ≤ (m : ℝ) - (c₁ * rectDeficit A B + c₂ * (totalCorr A + totalCorr B)) →
        ∃ m' : ℕ, n / 2 ≤ m' ∧ m' ≤ n ∧ T + 2 ≤ m' ∧
          ∃ A' B' : Finset (Perm (Fin m')),
            A'.Nonempty ∧ B'.Nonempty ∧ IsSymMatchingRect A' B' ∧
            (∀ u : Fin m', rowDeficit A' u ≤ K ∧ rowDeficit B' u ≤ K) ∧
            (avgCondEnt A' 0 - avgCondEnt A' T) + (avgCondEnt B' 0 - avgCondEnt B' T) ≤ ε_KL by
    exact h n le_rfl A₀ B₀ hA₀ hB₀ hR₀ (by linarith)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmn A B hA hB hR hinv
    have hΦ_nn : 0 ≤ c₁ * rectDeficit A B + c₂ * (totalCorr A + totalCorr B) := by
      have h1 := rectDeficit_nonneg hA hB
      have h2 := totalCorr_nonneg hA
      have h3 := totalCorr_nonneg hB
      positivity
    have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by linarith
    have hm_nat : n / 2 ≤ m := by
      have h1 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have := Nat.div_mul_le_self n 2
        have hcast : ((n / 2 * 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        rw [Nat.cast_mul] at hcast; norm_num at hcast; linarith
      exact_mod_cast h1.trans hm_ge_half
    have hmT2 : T + 2 ≤ m := by omega
    by_cases hrow : ∀ u : Fin m, rowDeficit A u ≤ K ∧ rowDeficit B u ≤ K
    · by_cases hkl : (avgCondEnt A 0 - avgCondEnt A T) + (avgCondEnt B 0 - avgCondEnt B T) ≤ ε_KL
      · exact ⟨m, hm_nat, hmn, hmT2, A, B, hA, hB, hR, hrow, hkl⟩
      · push Not at hkl
        obtain ⟨A', B', hA', hB', hR', hpot⟩ :=
          exists_T_step_contraction (by omega : T < m) hA hB hR hc₁.le hc₂.le
        have hmT_ge : (n : ℝ) / 4 ≤ ((m - T : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have h8TR : 8 * (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast h8T
          linarith
        have hdrop : (T : ℝ) ≤ c₂ * ((m - T : ℕ) : ℝ) *
            ((avgCondEnt A 0 - avgCondEnt A T) + (avgCondEnt B 0 - avgCondEnt B T)) := by
          have h1 : ((n : ℝ) / 4) * ε_KL ≤ ((m - T : ℕ) : ℝ) *
              ((avgCondEnt A 0 - avgCondEnt A T) + (avgCondEnt B 0 - avgCondEnt B T)) :=
            mul_le_mul hmT_ge hkl.le hε.le (by positivity)
          have h2 : c₂ * (((n : ℝ) / 4) * ε_KL) = (T : ℝ) := by
            dsimp only [c₂]; field_simp [hn_pos.ne', hε.ne']
          have h3 := mul_le_mul_of_nonneg_left h1 hc₂.le
          rw [h2, ← mul_assoc] at h3
          exact h3
        have hinv' : (n : ℝ) / 2 ≤ ((m - T : ℕ) : ℝ) -
            (c₁ * rectDeficit A' B' + c₂ * (totalCorr A' + totalCorr B')) := by
          rw [Nat.cast_sub (by omega)]
          linarith
        exact ih (m - T) (by omega) (by omega) A' B' hA' hB' hR' hinv'
    · push Not at hrow
      obtain ⟨u, hu⟩ := hrow
      have hsum_row : K ≤ rowDeficit A u + rowDeficit B u := by
        have hA0 := rowDeficit_nonneg (by omega) hA u
        have hB0 := rowDeficit_nonneg (by omega) hB u
        by_cases h1 : rowDeficit A u ≤ K
        · linarith [hu h1]
        · linarith
      obtain ⟨A', B', hA', hB', hR', hpot⟩ :=
        exists_one_step_contraction (by omega : 2 ≤ m) hA hB hR u hc₁.le hc₂.le
      have hdrop : (1 : ℝ) ≤ c₁ * (rowDeficit A u + rowDeficit B u) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_row hc₁.le
        have h2 : c₁ * K = 1 := by dsimp only [c₁]; field_simp [hK.ne']
        linarith
      have hinv' : (n : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) -
          (c₁ * rectDeficit A' B' + c₂ * (totalCorr A' + totalCorr B')) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
      exact ih (m - 1) (by omega) (by omega) A' B' hA' hB' hR' hinv'

/-! ### Step 2: Dense-digraph + Pinsker contradiction -/

/-- Greedy lower bound on injective tuples in a Cartesian product of large sets `F i`. -/
private lemma card_inj_mem_product_ge {m : ℕ} :
    ∀ (t : ℕ) (F : Fin t → Finset (Fin m)) {M : ℝ}, 0 ≤ M →
      (∀ i : Fin t, M + (t : ℝ) ≤ ((F i).card : ℝ)) →
      M ^ t ≤ ((Finset.univ.filter fun v : Fin t → Fin m =>
        Function.Injective v ∧ ∀ i : Fin t, v i ∈ F i).card : ℝ)
  | 0, F, _, _, _ => by
    have hcard : (Finset.univ.filter fun v : Fin 0 → Fin m =>
        Function.Injective v ∧ ∀ i : Fin 0, v i ∈ F i).card = 1 := by
      have : (Finset.univ.filter fun v : Fin 0 → Fin m =>
          Function.Injective v ∧ ∀ i : Fin 0, v i ∈ F i) = Finset.univ := by
        ext v; simp [Function.Injective]
      rw [this, Finset.card_univ, Fintype.card_unique]
    rw [hcard]; simp
  | t + 1, F, M, hM, hF => by
    classical
    let Prev : Finset (Fin t → Fin m) := Finset.univ.filter fun v' =>
      Function.Injective v' ∧ ∀ i : Fin t, v' i ∈ F i.castSucc
    have ih := card_inj_mem_product_ge t (fun i => F i.castSucc) hM (fun i => by
      have hi := hF i.castSucc
      push_cast at hi; linarith)
    let Full : Finset (Fin (t + 1) → Fin m) := Finset.univ.filter fun v =>
      Function.Injective v ∧ ∀ i : Fin (t + 1), v i ∈ F i
    have hbij : Full.card =
        ∑ v' ∈ Prev, ((F (Fin.last t)) \ (Finset.univ.image v')).card := by
      rw [← Finset.card_sigma]
      symm
      refine Finset.card_bij (fun p _ => Fin.snoc p.1 p.2) ?_ ?_ ?_
      · rintro ⟨v', y⟩ hp
        rw [Finset.mem_sigma] at hp
        have hv' := (Finset.mem_filter.mp hp.1).2
        have hy := Finset.mem_sdiff.mp hp.2
        have hy_not : ∀ i : Fin t, v' i ≠ y := fun i hi =>
          hy.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_, fun i => ?_⟩
        · refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
            intro hij
          · rfl
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact (hy_not j' hij.symm).elim
          · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact (hy_not i' hij).elim
          · simp only [Fin.snoc_castSucc] at hij
            rw [hv'.1 hij]
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa using hy.1
          · simpa using hv'.2 i'
      · rintro ⟨v₁, y₁⟩ _ ⟨v₂, y₂⟩ _ h
        have hy : y₁ = y₂ := by have := congrFun h (Fin.last t); simpa using this
        have hv : v₁ = v₂ := funext fun i => by have := congrFun h i.castSucc; simpa using this
        subst hy; subst hv; rfl
      · intro v hv
        have hvv := (Finset.mem_filter.mp hv).2
        refine ⟨⟨v ∘ Fin.castSucc, v (Fin.last t)⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvv.1.comp (Fin.castSucc_injective t),
            fun i => hvv.2 i.castSucc⟩,
           Finset.mem_sdiff.mpr ⟨hvv.2 (Fin.last t), fun hmem => by
             obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
             exact Fin.castSucc_ne_last i (hvv.1 hi)⟩⟩, ?_⟩
        funext i
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
    have hstep : ∀ v' ∈ Prev, M ≤ (((F (Fin.last t)) \ (Finset.univ.image v')).card : ℝ) := by
      intro v' _
      have himg : (Finset.univ.image v').card ≤ t := by
        calc (Finset.univ.image v').card ≤ (Finset.univ : Finset (Fin t)).card :=
              Finset.card_image_le
          _ = t := by simp
      have hsdiff : (F (Fin.last t)).card - t ≤
        ((F (Fin.last t)) \ (Finset.univ.image v')).card := by
        have h1 := Finset.le_card_sdiff (Finset.univ.image v') (F (Fin.last t))
        omega
      have hF_last := hF (Fin.last t)
      have hcast : ((F (Fin.last t)).card : ℝ) - (t : ℝ) ≤
          (((F (Fin.last t)) \ (Finset.univ.image v')).card : ℝ) := by
        by_cases hle : t ≤ (F (Fin.last t)).card
        · have : (((F (Fin.last t)).card - t : ℕ) : ℝ) ≤
              (((F (Fin.last t)) \ (Finset.univ.image v')).card : ℝ) := by exact_mod_cast hsdiff
          rwa [Nat.cast_sub hle] at this
        · push_cast at hF_last
          have : ((F (Fin.last t)).card : ℝ) < (t : ℝ) := by exact_mod_cast (not_le.mp hle)
          linarith
      push_cast at hF_last
      linarith
    have hFull_ge : (Prev.card : ℝ) * M ≤ (Full.card : ℝ) := by
      rw [hbij, Nat.cast_sum]
      calc (Prev.card : ℝ) * M = ∑ _v' ∈ Prev, M := by simp
        _ ≤ ∑ v' ∈ Prev, (((F (Fin.last t)) \ (Finset.univ.image v')).card : ℝ) :=
            Finset.sum_le_sum hstep
    rw [_root_.pow_succ]
    exact (mul_le_mul_of_nonneg_right ih hM).trans hFull_ge

/-- A 1-rectangle of $\mathcal{M}_m$ cannot contain both a permutation `a` sending `u_i ↦ v_i` and
a permutation `b` sending `u_{i+1} ↦ v_i` along any injective cycle `u` of length `2 ≤ t < m`. -/
private lemma min_tupleMarg_eq_zero_of_rect {m t : ℕ} (ht2 : 2 ≤ t) (htm : t < m)
    {A B : Finset (Perm (Fin m))} (hR : IsSymMatchingRect A B)
    (u v : Fin t → Fin m) :
    min (tupleMarg A u v) (tupleMarg B (u ∘ nextFin (by omega)) v) = 0 := by
  have h1 : 0 ≤ tupleMarg A u v := tupleMarg_nonneg A u v
  have h2 : 0 ≤ tupleMarg B (u ∘ nextFin (by omega)) v := tupleMarg_nonneg B _ v
  by_contra hne
  have hpos : 0 < min (tupleMarg A u v) (tupleMarg B (u ∘ nextFin (by omega)) v) :=
    lt_of_le_of_ne (le_min h1 h2) (Ne.symm hne)
  have hApos : 0 < tupleMarg A u v := lt_of_lt_of_le hpos (min_le_left _ _)
  have hBpos : 0 < tupleMarg B (u ∘ nextFin (by omega)) v := lt_of_lt_of_le hpos (min_le_right _ _)
  have hAne : (permSlice A u v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem; simp [tupleMarg_apply, hem] at hApos
  have hBne : (permSlice B (u ∘ nextFin (by omega)) v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem; simp [tupleMarg_apply, hem] at hBpos
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  have haA : a ∈ A := (mem_permSlice.mp ha).1
  have hav : ∀ i : Fin t, a (u i) = v i := (mem_permSlice.mp ha).2
  have hbB : b ∈ B := (mem_permSlice.mp hb).1
  have hbv : ∀ i : Fin t, b (u (nextFin (by omega) i)) = v i := (mem_permSlice.mp hb).2
  set g : Perm (Fin m) := b⁻¹ * a
  have hg_step : ∀ i : Fin t, g (u i) = u (nextFin (by omega) i) := fun i => by
    dsimp only [g]
    rw [Equiv.Perm.mul_apply, hav i, ← hbv i, ← Equiv.Perm.mul_apply, inv_mul_cancel,
      Equiv.Perm.one_apply]
  have hnext_surj : Function.Surjective (nextFin (by omega : 1 ≤ t)) := by
    intro j
    refine ⟨⟨(j.val + t - 1) % t, Nat.mod_lt _ (by omega)⟩, ?_⟩
    ext; rw [nextFin_val]; dsimp only
    by_cases hj : j.val = 0
    · rw [hj, zero_add, Nat.mod_eq_of_lt (show t - 1 < t by omega),
        show t - 1 + 1 = t by omega, Nat.mod_self]
    · rw [show j.val + t - 1 = (j.val - 1) + t by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j.val - 1 < t by omega),
        show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
  have hg_inv_mem : ∀ i : Fin t, ∃ k : Fin t, g⁻¹ (u i) = u k := by
    intro i
    obtain ⟨k, hk⟩ := hnext_surj i
    refine ⟨k, ?_⟩
    rw [← hk, ← hg_step k, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have horbit : ∀ z : ℤ, ∃ k : Fin t, (g ^ z) (u ⟨0, by omega⟩) = u k := by
    intro z
    induction z with
    | zero => exact ⟨⟨0, by omega⟩, by simp⟩
    | succ z ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨nextFin (by omega) k, ?_⟩
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hk, hg_step k]
    | pred z ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ := hg_inv_mem k
      refine ⟨k', ?_⟩
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hk, hk']
  have hex_out : ∃ x : Fin m, ∀ k : Fin t, u k ≠ x := by
    have hlt : (Finset.univ.image u).card < (Finset.univ : Finset (Fin m)).card := by
      calc (Finset.univ.image u).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
        _ = t := by simp
        _ < m := htm
        _ = (Finset.univ : Finset (Fin m)).card := by simp
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x, fun k hk => hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)⟩
  obtain ⟨x, hx⟩ := hex_out
  have hsc := (mem_singleCyclePerms_iff_sameCycle (by omega)).mp (hR a haA b hbB)
  obtain ⟨z, hz⟩ := hsc (u ⟨0, by omega⟩) x
  obtain ⟨k, hk⟩ := horbit z
  exact hx k (hk.symm.trans hz)

/-- Core contradiction: no nonempty 1-rectangle `(A, B)` on `Fin m` can simultaneously have all
row deficits at most `K` and average conditional-entropy drop at most `ε_KL`. -/
private theorem no_regular_quasi_indep_rect {m L : ℕ} {K : ℝ} (hK1 : 1 ≤ K)
    (hL_ge : 4 / (Real.exp (-(2 * (K + 1))) / 2) ≤ (L : ℝ))
    (hm_ge : 48 * (L : ℝ) ^ 2 / (Real.exp (-(2 * (K + 1))) / 2) ^ 2 ≤ (m : ℝ))
    (hm_theta : 2 * (2 * L : ℝ) ≤
      Real.exp (-(4 * (K + 1)) / Real.exp (-(2 * (K + 1)))) * (m : ℝ))
    (hTm : 2 * L < m)
    {A B : Finset (Perm (Fin m))} (hA : A.Nonempty) (hB : B.Nonempty)
    (hR : IsSymMatchingRect A B)
    (hrow : ∀ u : Fin m, rowDeficit A u ≤ K ∧ rowDeficit B u ≤ K)
    (hkl : (avgCondEnt A 0 - avgCondEnt A (2 * L)) + (avgCondEnt B 0 - avgCondEnt B (2 * L)) ≤
      ((Real.exp (-(2 * (K + 1))) * (Real.exp (-(2 * (K + 1))) / 2) *
        Real.exp (-(4 * (K + 1)) / Real.exp (-(2 * (K + 1)))) / 8) ^ (2 * (2 * L))) /
        (200 * (2 * L : ℝ))) : False := by
  classical
  set α : ℝ := Real.exp (-(2 * (K + 1)))
  set β : ℝ := α / 2
  set θ : ℝ := Real.exp (-(4 * (K + 1)) / α)
  set T : ℕ := 2 * L
  set ε_KL : ℝ := ((α * β * θ / 8) ^ (2 * T)) / (200 * (T : ℝ))
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by dsimp only [β]; linarith
  have hθ0 : 0 < θ := Real.exp_pos _
  have hθ1 : θ ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hα0.le)
  have hL4 : 4 ≤ L := by
    have h1 : (4 : ℝ) ≤ 4 / β := (le_div_iff₀ hβ0).mpr (by linarith)
    exact_mod_cast h1.trans hL_ge
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  let P := permMarg A
  let Q := permMarg B
  let SP (u : Fin m) : Finset (Fin m) := Finset.univ.filter fun v => 1 / (2 * (m : ℝ)) ≤ P u v
  let SQ (u' : Fin m) : Finset (Fin m) := Finset.univ.filter fun v => α / (4 * (m : ℝ)) ≤ Q u' v
  -- Step A: `|SP u| ≥ α * m` for every `u`
  have hSP_ge : ∀ u : Fin m, α * (m : ℝ) ≤ ((SP u).card : ℝ) := by
    intro u
    set q : ℝ := ∑ v ∈ SP u, P u v
    have h1mq : 1 - q = ∑ v ∈ (SP u)ᶜ, P u v := by
      have := Finset.sum_add_sum_compl (SP u) (P u)
      rw [sum_permMarg_right hA u] at this; linarith
    have h1mq_le : 1 - q ≤ 1 / 2 := by
      rw [h1mq]
      calc ∑ v ∈ (SP u)ᶜ, P u v
          ≤ ∑ _v ∈ (SP u)ᶜ, (1 / (2 * (m : ℝ))) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hnot : ¬ (1 / (2 * (m : ℝ)) ≤ P u v) := fun h =>
              (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            linarith
        _ = (((SP u)ᶜ).card : ℝ) * (1 / (2 * (m : ℝ))) := by simp
        _ ≤ (m : ℝ) * (1 / (2 * (m : ℝ))) := by
            have hc : (((SP u)ᶜ).card : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (by simpa using Finset.card_le_univ (SP u)ᶜ)
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 1 / 2 := by field_simp [hm_pos.ne']
    have hq_ge : 1 / 2 ≤ q := by linarith
    have hSP_ne : (SP u).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have : q = 0 := by simp [q, hem]
      linarith
    have hSP_pos : (0 : ℝ) < ((SP u).card : ℝ) := Nat.cast_pos.mpr hSP_ne.card_pos
    have hsub := finEntropy_subset_bound (permMarg_nonneg A u) (sum_permMarg_right hA u) (SP u)
    dsimp only at hsub
    rw [Fintype.card_fin] at hsub
    have hrow_u : Real.log (m : ℝ) - finEntropy (P u) ≤ K := by
      have h := (hrow u).1; rwa [rowDeficit_eq_sub] at h
    have hlog_nn : 0 ≤ Real.log (m : ℝ) - Real.log ((SP u).card : ℝ) := by
      rw [sub_nonneg]
      exact Real.log_le_log hSP_pos (by exact_mod_cast (by simpa using Finset.card_le_univ (SP u)))
    have hbound : (1 / 2 : ℝ) * (Real.log (m : ℝ) - Real.log ((SP u).card : ℝ)) ≤ K + 1 := by
      have h1 : q * (Real.log (m : ℝ) - Real.log ((SP u).card : ℝ)) ≤ K + 1 := by linarith
      nlinarith
    have hlog_div : Real.log ((m : ℝ) / ((SP u).card : ℝ)) ≤ 2 * (K + 1) := by
      rw [Real.log_div hm_pos.ne' hSP_pos.ne']; linarith
    have hexp : (m : ℝ) / ((SP u).card : ℝ) ≤ Real.exp (2 * (K + 1)) := by
      have := Real.exp_le_exp.mpr hlog_div
      rwa [Real.exp_log (div_pos hm_pos hSP_pos)] at this
    rw [div_le_iff₀ hSP_pos] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hα0.le
    rw [← mul_assoc, show α * Real.exp (2 * (K + 1)) = 1 by
      rw [← Real.exp_add]; simp] at hmul
    linarith
  -- Step B: Define digraph `D u u' ↔ θ * m ≤ |SP u ∩ SQ u'|` and prove `deg_D^+(u) ≥ β * m`
  let D (u u' : Fin m) : Prop := θ * (m : ℝ) ≤ ((SP u ∩ SQ u').card : ℝ)
  have hdeg : ∀ u : Fin m, β * (m : ℝ) ≤ ((Finset.univ.filter (D u)).card : ℝ) := by
    intro u
    let Good : Finset (Fin m) := Finset.univ.filter fun u' => α / 2 ≤ ∑ v ∈ SP u, Q u' v
    have hGood_sub : Good ⊆ Finset.univ.filter (D u) := by
      intro u' hu'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmass : α / 2 ≤ ∑ v ∈ SP u, Q u' v := (Finset.mem_filter.mp hu').2
      let Tset : Finset (Fin m) := SP u ∩ SQ u'
      set qT : ℝ := ∑ v ∈ Tset, Q u' v
      have hdiff_le : ∑ v ∈ SP u \ Tset, Q u' v ≤ α / 4 := by
        calc ∑ v ∈ SP u \ Tset, Q u' v
            ≤ ∑ _v ∈ SP u \ Tset, (α / (4 * (m : ℝ))) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hv1 := (Finset.mem_sdiff.mp hv).1
              have hv2 := (Finset.mem_sdiff.mp hv).2
              have hnotQ : ¬ (α / (4 * (m : ℝ)) ≤ Q u' v) := fun h =>
                hv2 (Finset.mem_inter.mpr ⟨hv1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
              linarith
          _ = ((SP u \ Tset).card : ℝ) * (α / (4 * (m : ℝ))) := by simp
          _ ≤ (m : ℝ) * (α / (4 * (m : ℝ))) := by
              have hc : ((SP u \ Tset).card : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (by simpa using Finset.card_le_univ (SP u \ Tset))
              exact mul_le_mul_of_nonneg_right hc (by positivity)
          _ = α / 4 := by field_simp [hm_pos.ne']
      have hsplit : ∑ v ∈ SP u, Q u' v = qT + ∑ v ∈ SP u \ Tset, Q u' v := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset Finset.inter_subset_left]
      have hqT_ge : α / 4 ≤ qT := by linarith
      have hT_ne : Tset.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have : qT = 0 := by simp [qT, hem]
        linarith
      have hT_pos : (0 : ℝ) < (Tset.card : ℝ) := Nat.cast_pos.mpr hT_ne.card_pos
      have hsub := finEntropy_subset_bound (permMarg_nonneg B u') (sum_permMarg_right hB u') Tset
      dsimp only at hsub
      rw [Fintype.card_fin] at hsub
      have hrow_u' : Real.log (m : ℝ) - finEntropy (Q u') ≤ K := by
        have h := (hrow u').2; rwa [rowDeficit_eq_sub] at h
      have hlog_nn : 0 ≤ Real.log (m : ℝ) - Real.log (Tset.card : ℝ) := by
        rw [sub_nonneg]
        exact Real.log_le_log hT_pos (by exact_mod_cast (by simpa using Finset.card_le_univ Tset))
      have hbound : (α / 4) * (Real.log (m : ℝ) - Real.log (Tset.card : ℝ)) ≤ K + 1 := by
        have h1 : qT * (Real.log (m : ℝ) - Real.log (Tset.card : ℝ)) ≤ K + 1 := by linarith
        nlinarith
      have hlog_div : Real.log ((m : ℝ) / (Tset.card : ℝ)) ≤ 4 * (K + 1) / α := by
        rw [Real.log_div hm_pos.ne' hT_pos.ne', le_div_iff₀ hα0]
        linarith
      have hexp : (m : ℝ) / (Tset.card : ℝ) ≤ Real.exp (4 * (K + 1) / α) := by
        have := Real.exp_le_exp.mpr hlog_div
        rwa [Real.exp_log (div_pos hm_pos hT_pos)] at this
      rw [div_le_iff₀ hT_pos] at hexp
      have hmul := mul_le_mul_of_nonneg_left hexp hθ0.le
      rw [← mul_assoc, show θ * Real.exp (4 * (K + 1) / α) = 1 by
        rw [← Real.exp_add]; simp [neg_div]] at hmul
      linarith
    have hsum_Q : ∑ u' : Fin m, ∑ v ∈ SP u, Q u' v = ((SP u).card : ℝ) := by
      rw [Finset.sum_comm]
      have h1 : ∀ v ∈ SP u, ∑ u' : Fin m, Q u' v = 1 := fun v _ => sum_permMarg_left hB v
      rw [Finset.sum_congr rfl h1]; simp
    have hGood_ge : β * (m : ℝ) ≤ (Good.card : ℝ) := by
      have hsplit := (Finset.sum_add_sum_compl Good (fun u' => ∑ v ∈ SP u, Q u' v)).symm
      rw [hsum_Q] at hsplit
      have h1 : ∑ u' ∈ Good, ∑ v ∈ SP u, Q u' v ≤ (Good.card : ℝ) := by
        calc ∑ u' ∈ Good, ∑ v ∈ SP u, Q u' v
            ≤ ∑ _u' ∈ Good, (1 : ℝ) := Finset.sum_le_sum fun u' _ => by
              rw [← sum_permMarg_right hB u']
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                permMarg_nonneg B u' _
          _ = (Good.card : ℝ) := by simp
      have h2 : ∑ u' ∈ Goodᶜ, ∑ v ∈ SP u, Q u' v ≤ (m : ℝ) * (α / 2) := by
        calc ∑ u' ∈ Goodᶜ, ∑ v ∈ SP u, Q u' v
            ≤ ∑ _u' ∈ Goodᶜ, (α / 2) := Finset.sum_le_sum fun u' hu' => by
              have hnot : ¬ (α / 2 ≤ ∑ v ∈ SP u, Q u' v) := fun h =>
                (Finset.mem_compl.mp hu') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              linarith
          _ = ((Goodᶜ).card : ℝ) * (α / 2) := by simp
          _ ≤ (m : ℝ) * (α / 2) := by
              have hc : ((Goodᶜ).card : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (by simpa using Finset.card_le_univ Goodᶜ)
              exact mul_le_mul_of_nonneg_right hc (by positivity)
      have hSP := hSP_ge u
      dsimp only [β]
      linarith
    have hcard_le : (Good.card : ℝ) ≤ ((Finset.univ.filter (D u)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hGood_sub
    exact hGood_ge.trans hcard_le
  -- Step C: Apply spectral dense-digraph simple-cycle counting to `D`
  obtain ⟨s, hs1, hsL, hCyc⟩ :=
    exists_many_simple_cycles_of_min_outdeg hβ0 hβ1 hL_ge hm_ge D hdeg
  set t : ℕ := 2 * s
  have ht2 : 2 ≤ t := by omega
  have htT : t ≤ T := by omega
  have htm : t < m := by omega
  let Cyc : Finset (Fin t → Fin m) := Finset.univ.filter fun u =>
    Function.Injective u ∧ ∀ i : Fin t, D (u i) (u (nextFin (by omega) i))
  -- Step D: Lower bound the double sum `S`
  let Sval : ℝ := ∑ u ∈ injTuples m t, ∑ v : Fin t → Fin m,
    min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v)
  have hS_lower : (1 / 4 : ℝ) * (m : ℝ) ^ t * (α * β * θ / 8) ^ t ≤ Sval := by
    have hCyc_sub : Cyc ⊆ injTuples m t := fun u hu =>
      mem_injTuples.mpr (Finset.mem_filter.mp hu).2.1
    have hterm_nn : ∀ u : Fin t → Fin m,
        0 ≤ ∑ v : Fin t → Fin m,
          min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v) := fun u =>
      Finset.sum_nonneg fun v _ => le_min (tupleProdMarg_nonneg A u v) (tupleProdMarg_nonneg B _ v)
    have hinner : ∀ u ∈ Cyc,
        (θ * (m : ℝ) / 2) ^ t * (α / (4 * (m : ℝ))) ^ t ≤
          ∑ v : Fin t → Fin m,
            min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v) := by
      intro u hu
      have huD : ∀ i : Fin t, D (u i) (u (nextFin (by omega) i)) := (Finset.mem_filter.mp hu).2.2
      let Lifts : Finset (Fin t → Fin m) := Finset.univ.filter fun v =>
        Function.Injective v ∧ ∀ i : Fin t, v i ∈ SP (u i) ∩ SQ (u (nextFin (by omega) i))
      have hLifts_card : (θ * (m : ℝ) / 2) ^ t ≤ (Lifts.card : ℝ) := by
        refine card_inj_mem_product_ge t (fun i => SP (u i) ∩ SQ (u (nextFin (by omega) i)))
          (by positivity) fun i => ?_
        have ht_le : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
        have hDi : θ * (m : ℝ) ≤ ((SP (u i) ∩ SQ (u (nextFin (by omega) i))).card : ℝ) := huD i
        have hTmR : 2 * (T : ℝ) ≤ θ * (m : ℝ) := by exact_mod_cast hm_theta
        linarith
      have hpt : ∀ v ∈ Lifts,
          (α / (4 * (m : ℝ))) ^ t ≤
            min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v) := by
        intro v hv
        have hmem := (Finset.mem_filter.mp hv).2.2
        have hprod_ge : ∀ (f : Fin t → ℝ), (∀ i, α / (4 * (m : ℝ)) ≤ f i) →
            (α / (4 * (m : ℝ))) ^ t ≤ ∏ i : Fin t, f i := by
          intro f hf
          have hc : 0 ≤ α / (4 * (m : ℝ)) := by positivity
          have haux : ∀ s : Finset (Fin t), (α / (4 * (m : ℝ))) ^ s.card ≤ ∏ i ∈ s, f i := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.card_cons, _root_.pow_succ', Finset.prod_cons]
              exact mul_le_mul (hf a) ih (pow_nonneg hc _) (hc.trans (hf a))
          simpa using haux Finset.univ
        apply le_min
        · rw [tupleProdMarg_apply]
          refine hprod_ge _ fun i => ?_
          have hP : 1 / (2 * (m : ℝ)) ≤ P (u i) (v i) :=
            (Finset.mem_filter.mp (Finset.mem_inter.mp (hmem i)).1).2
          have hle : α / (4 * (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          exact hle.trans hP
        · rw [tupleProdMarg_apply]
          refine hprod_ge _ fun i => ?_
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hmem i)).2).2
      calc (θ * (m : ℝ) / 2) ^ t * (α / (4 * (m : ℝ))) ^ t
          ≤ (Lifts.card : ℝ) * (α / (4 * (m : ℝ))) ^ t :=
            mul_le_mul_of_nonneg_right hLifts_card (by positivity)
        _ = ∑ _v ∈ Lifts, (α / (4 * (m : ℝ))) ^ t := by simp
        _ ≤ ∑ v ∈ Lifts, min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v) :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ v : Fin t → Fin m,
              min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
              le_min (tupleProdMarg_nonneg A u v) (tupleProdMarg_nonneg B _ v)
    calc (1 / 4 : ℝ) * (m : ℝ) ^ t * (α * β * θ / 8) ^ t
        = (1 / 4 : ℝ) *
            ((β * (m : ℝ)) ^ t * ((θ * (m : ℝ) / 2) ^ t * (α / (4 * (m : ℝ))) ^ t)) := by
          rw [mul_assoc]; congr 1
          rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1
          field_simp [hm_pos.ne']; ring
      _ = (1 / 4 : ℝ) * (β * (m : ℝ)) ^ t * ((θ * (m : ℝ) / 2) ^ t * (α / (4 * (m : ℝ))) ^ t) := by
          ring
      _ ≤ (Cyc.card : ℝ) * ((θ * (m : ℝ) / 2) ^ t * (α / (4 * (m : ℝ))) ^ t) :=
          mul_le_mul_of_nonneg_right hCyc (by positivity)
      _ = ∑ _u ∈ Cyc, ((θ * (m : ℝ) / 2) ^ t * (α / (4 * (m : ℝ))) ^ t) := by simp
      _ ≤ ∑ u ∈ Cyc, ∑ v : Fin t → Fin m,
            min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v) :=
          Finset.sum_le_sum hinner
      _ ≤ Sval := Finset.sum_le_sum_of_subset_of_nonneg hCyc_sub fun u _ _ => hterm_nn u
  -- Step E: Upper bound `Sval` via Pinsker + Cauchy–Schwarz
  have hS_upper : Sval ≤ 2 * (m : ℝ) ^ t * Real.sqrt (2 * (T : ℝ) * ε_KL) := by
    have hpt_u : ∀ u ∈ injTuples m t,
        ∑ v : Fin t → Fin m,
            min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v) ≤
          Real.sqrt (2 * tupleKL A u) + Real.sqrt (2 * tupleKL B (u ∘ nextFin (by omega))) := by
      intro u _
      have hmin_le : ∀ v : Fin t → Fin m,
          min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v) ≤
            |tupleMarg A u v - tupleProdMarg A u v| +
            |tupleMarg B (u ∘ nextFin (by omega)) v -
              tupleProdMarg B (u ∘ nextFin (by omega)) v| := by
        intro v
        have h0 := min_tupleMarg_eq_zero_of_rect ht2 htm hR u v
        have hA_nn := tupleMarg_nonneg A u v
        have hB_nn := tupleMarg_nonneg B (u ∘ nextFin (by omega)) v
        have hPA_nn := tupleProdMarg_nonneg A u v
        have hPB_nn := tupleProdMarg_nonneg B (u ∘ nextFin (by omega)) v
        rcases min_cases (tupleMarg A u v) (tupleMarg B (u ∘ nextFin (by omega)) v) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩
        · have hA0 : tupleMarg A u v = 0 := hmin.symm.trans h0
          rw [hA0, zero_sub, abs_neg, abs_of_nonneg hPA_nn]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
        · have hB0 : tupleMarg B (u ∘ nextFin (by omega)) v = 0 := hmin.symm.trans h0
          rw [hB0, zero_sub, abs_neg, abs_of_nonneg hPB_nn]
          exact (min_le_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
      have hpinA : ∑ v : Fin t → Fin m, |tupleMarg A u v - tupleProdMarg A u v| ≤
          Real.sqrt (2 * tupleKL A u) := by
        rw [tupleKL_eq_finKL]
        exact Real.le_sqrt_of_sq_le (finPinsker (tupleMarg_nonneg A u) (tupleProdMarg_nonneg A u)
          (sum_tupleMarg hA u) (sum_tupleProdMarg hA u) (tupleMarg_ac hA u))
      have hpinB : ∑ v : Fin t → Fin m,
          |tupleMarg B (u ∘ nextFin (by omega)) v - tupleProdMarg B (u ∘ nextFin (by omega)) v| ≤
          Real.sqrt (2 * tupleKL B (u ∘ nextFin (by omega))) := by
        rw [tupleKL_eq_finKL]
        exact Real.le_sqrt_of_sq_le (finPinsker (tupleMarg_nonneg B _) (tupleProdMarg_nonneg B _)
          (sum_tupleMarg hB _) (sum_tupleProdMarg hB _) (tupleMarg_ac hB _))
      calc ∑ v : Fin t → Fin m,
              min (tupleProdMarg A u v) (tupleProdMarg B (u ∘ nextFin (by omega)) v)
          ≤ ∑ v : Fin t → Fin m, (|tupleMarg A u v - tupleProdMarg A u v| +
              |tupleMarg B (u ∘ nextFin (by omega)) v -
                tupleProdMarg B (u ∘ nextFin (by omega)) v|) :=
                  Finset.sum_le_sum fun v _ => hmin_le v
        _ = (∑ v, |tupleMarg A u v - tupleProdMarg A u v|) +
            (∑ v, |tupleMarg B (u ∘ nextFin (by omega)) v -
              tupleProdMarg B (u ∘ nextFin (by omega)) v|) := Finset.sum_add_distrib
        _ ≤ Real.sqrt (2 * tupleKL A u) + Real.sqrt (2 * tupleKL B (u ∘ nextFin (by omega))) :=
            add_le_add hpinA hpinB
    -- Cauchy–Schwarz helper for `∑ u ∈ injTuples m t, Real.sqrt (2 * tupleKL S u)`
    have hCS : ∀ (S : Finset (Perm (Fin m))), S.Nonempty →
        ∑ u ∈ injTuples m t, Real.sqrt (2 * tupleKL S u) ≤
          (m : ℝ) ^ t * Real.sqrt (2 * (T : ℝ) * (avgCondEnt S 0 - avgCondEnt S T)) := by
      intro S hS
      have hdrop_nn : 0 ≤ avgCondEnt S 0 - avgCondEnt S T :=
        sub_nonneg.mpr (avgCondEnt_antitone hS (Nat.zero_le T) hTm)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (injTuples m t)
        (fun _ => (1 : ℝ)) (fun u => Real.sqrt (2 * tupleKL S u))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsq : ∑ u ∈ injTuples m t, (Real.sqrt (2 * tupleKL S u)) ^ 2 =
          2 * ∑ u ∈ injTuples m t, tupleKL S u := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => Real.sq_sqrt (by linarith [tupleKL_nonneg hS u])
      rw [hsq] at hcs
      have havg := avgTupleKL_le_mul_sub_avgCondEnt (by omega : 1 ≤ t) htT hTm hS
      have hct_pos : (0 : ℝ) < ((injTuples m t).card : ℝ) :=
        Nat.cast_pos.mpr (card_injTuples_pos (by omega))
      have hsum_kl : ∑ u ∈ injTuples m t, tupleKL S u ≤
          ((injTuples m t).card : ℝ) * ((T : ℝ) * (avgCondEnt S 0 - avgCondEnt S T)) := by
        have h1 : ∑ u ∈ injTuples m t, tupleKL S u ≤
            ((injTuples m t).card : ℝ) * ((t : ℝ) * (avgCondEnt S 0 - avgCondEnt S T)) := by
          have := (div_le_iff₀ hct_pos).mp havg; linarith
        have htR : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
        have h2 : (t : ℝ) * (avgCondEnt S 0 - avgCondEnt S T) ≤
            (T : ℝ) * (avgCondEnt S 0 - avgCondEnt S T) :=
          mul_le_mul_of_nonneg_right htR hdrop_nn
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hct_pos.le)
      have hcard_le : ((injTuples m t).card : ℝ) ≤ (m : ℝ) ^ t := by
        have hnat : (injTuples m t).card ≤ m ^ t := by
          simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (injTuples m t)
        exact_mod_cast hnat
      have hsq_bound : (∑ u ∈ injTuples m t, Real.sqrt (2 * tupleKL S u)) ^ 2 ≤
          ((m : ℝ) ^ t * Real.sqrt (2 * (T : ℝ) * (avgCondEnt S 0 - avgCondEnt S T))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc (∑ u ∈ injTuples m t, Real.sqrt (2 * tupleKL S u)) ^ 2
            ≤ ((injTuples m t).card : ℝ) * (2 * ∑ u ∈ injTuples m t, tupleKL S u) := hcs
          _ ≤ ((injTuples m t).card : ℝ) *
              (2 * (((injTuples m t).card : ℝ) * ((T : ℝ) * (avgCondEnt S 0 - avgCondEnt S T)))) :=
              mul_le_mul_of_nonneg_left (by linarith) hct_pos.le
          _ = (((injTuples m t).card : ℝ) ^ 2) * (2 * (T : ℝ) * (avgCondEnt S 0 -
            avgCondEnt S T)) := by
              ring
          _ ≤ (((m : ℝ) ^ t) ^ 2) * (2 * (T : ℝ) * (avgCondEnt S 0 - avgCondEnt S T)) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      exact le_of_sq_le_sq hsq_bound (by positivity)
    -- Reindex `B` sum via bijection `u ↦ u ∘ nextFin` on `injTuples m t`
    have hshift_B : ∑ u ∈ injTuples m t, Real.sqrt (2 * tupleKL B (u ∘ nextFin (by omega))) =
        ∑ u ∈ injTuples m t, Real.sqrt (2 * tupleKL B u) := by
      have hnext_bij : Function.Bijective (nextFin (by omega : 1 ≤ t)) := by
        refine ⟨fun i j hij => ?_, fun j => ?_⟩
        · have hv := congrArg Fin.val hij
          rw [nextFin_val, nextFin_val] at hv
          ext
          have hi := i.isLt; have hj := j.isLt
          by_cases h1 : i.val + 1 < t <;> by_cases h2 : j.val + 1 < t
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
          · rw [Nat.mod_eq_of_lt h1, show j.val + 1 = t by omega, Nat.mod_self] at hv; omega
          · rw [show i.val + 1 = t by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
          · omega
        · refine ⟨⟨(j.val + t - 1) % t, Nat.mod_lt _ (by omega)⟩, ?_⟩
          ext; rw [nextFin_val]; dsimp only
          by_cases hj : j.val = 0
          · rw [hj, zero_add, Nat.mod_eq_of_lt (show t - 1 < t by omega),
              show t - 1 + 1 = t by omega, Nat.mod_self]
          · rw [show j.val + t - 1 = (j.val - 1) + t by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show j.val - 1 < t by omega),
              show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      let eNext : Equiv.Perm (Fin t) := Equiv.ofBijective _ hnext_bij
      refine Finset.sum_bij (fun u _ => u ∘ eNext) ?_ ?_ ?_ ?_
      · intro u hu
        exact mem_injTuples.mpr ((mem_injTuples.mp hu).comp eNext.injective)
      · intro u₁ _ u₂ _ h; funext i
        have := congrFun h (eNext.symm i); simpa [Function.comp_apply] using this
      · intro u hu
        refine ⟨u ∘ eNext.symm, mem_injTuples.mpr ((mem_injTuples.mp hu).comp eNext.symm.injective),
          ?_⟩
        funext i; simp
      · intro _ _; rfl
    have hsqrt_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        Real.sqrt x + Real.sqrt y ≤ 2 * Real.sqrt (x + y) := by
      intro x y hx hy
      have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ (2 * Real.sqrt (x + y)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy, mul_pow, Real.sq_sqrt (by linarith)]
        have h2 : 2 * Real.sqrt x * Real.sqrt y ≤ x + y := by
          have : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
          rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy] at this
          linarith
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hdA : 0 ≤ avgCondEnt A 0 - avgCondEnt A T :=
      sub_nonneg.mpr (avgCondEnt_antitone hA (Nat.zero_le T) hTm)
    have hdB : 0 ≤ avgCondEnt B 0 - avgCondEnt B T :=
      sub_nonneg.mpr (avgCondEnt_antitone hB (Nat.zero_le T) hTm)
    calc Sval
        ≤ ∑ u ∈ injTuples m t,
            (Real.sqrt (2 * tupleKL A u) + Real.sqrt (2 * tupleKL B (u ∘ nextFin (by omega)))) :=
          Finset.sum_le_sum hpt_u
      _ = (∑ u ∈ injTuples m t, Real.sqrt (2 * tupleKL A u)) +
          (∑ u ∈ injTuples m t, Real.sqrt (2 * tupleKL B u)) := by
          rw [Finset.sum_add_distrib, hshift_B]
      _ ≤ (m : ℝ) ^ t * Real.sqrt (2 * (T : ℝ) * (avgCondEnt A 0 - avgCondEnt A T)) +
          (m : ℝ) ^ t * Real.sqrt (2 * (T : ℝ) * (avgCondEnt B 0 - avgCondEnt B T)) :=
          add_le_add (hCS A hA) (hCS B hB)
      _ = (m : ℝ) ^ t * (Real.sqrt (2 * (T : ℝ) * (avgCondEnt A 0 - avgCondEnt A T)) +
          Real.sqrt (2 * (T : ℝ) * (avgCondEnt B 0 - avgCondEnt B T))) := (mul_add ..).symm
      _ ≤ (m : ℝ) ^ t * (2 * Real.sqrt (2 * (T : ℝ) * (avgCondEnt A 0 - avgCondEnt A T) +
            2 * (T : ℝ) * (avgCondEnt B 0 - avgCondEnt B T))) :=
          mul_le_mul_of_nonneg_left (hsqrt_add _ _ (by positivity) (by positivity)) (by positivity)
      _ ≤ (m : ℝ) ^ t * (2 * Real.sqrt (2 * (T : ℝ) * ε_KL)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
            (by norm_num)) (by positivity)
          have hT_nn : (0 : ℝ) ≤ 2 * (T : ℝ) := by positivity
          have hkl' : (avgCondEnt A 0 - avgCondEnt A T) + (avgCondEnt B 0 - avgCondEnt B T) ≤
              ε_KL := by simpa [ε_KL, T] using hkl
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hkl' hT_nn
      _ = 2 * (m : ℝ) ^ t * Real.sqrt (2 * (T : ℝ) * ε_KL) := by ring
  -- Step F: Lower bound strictly exceeds upper bound — contradiction!
  have hcomp := hS_lower.trans hS_upper
  have hmt_pos : (0 : ℝ) < (m : ℝ) ^ t := pow_pos hm_pos t
  have hc_pos : 0 < α * β * θ / 8 := by positivity
  have hc_le1 : α * β * θ / 8 ≤ 1 := by
    have hαβ : α * β ≤ 1 := (mul_le_mul_of_nonneg_left hβ1 hα0.le).trans (by linarith)
    have hαβθ : α * β * θ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hθ1 (mul_pos hα0 hβ0).le).trans (by linarith)
    linarith
  have hpow_ge : (α * β * θ / 8) ^ T ≤ (α * β * θ / 8) ^ t :=
    pow_le_pow_of_le_one hc_pos.le hc_le1 htT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_val : Real.sqrt (2 * (T : ℝ) * ε_KL) = (1 / 10 : ℝ) * (α * β * θ / 8) ^ T := by
    have hinside : 2 * (T : ℝ) * ε_KL = ((1 / 10 : ℝ) * (α * β * θ / 8) ^ T) ^ 2 := by
      dsimp only [ε_KL]
      rw [mul_pow, ← pow_mul, show T * 2 = 2 * T by ring]
      field_simp [hT_pos.ne']; ring
    rw [hinside, Real.sqrt_sq (by positivity)]
  rw [hsqrt_val] at hcomp
  have hcancel : (1 / 4 : ℝ) * (α * β * θ / 8) ^ T ≤ (1 / 5 : ℝ) * (α * β * θ / 8) ^ T := by
    have h1 : (m : ℝ) ^ t * ((1 / 4 : ℝ) * (α * β * θ / 8) ^ T) ≤
        (m : ℝ) ^ t * ((1 / 5 : ℝ) * (α * β * θ / 8) ^ T) := by
      calc (m : ℝ) ^ t * ((1 / 4 : ℝ) * (α * β * θ / 8) ^ T)
          ≤ (m : ℝ) ^ t * ((1 / 4 : ℝ) * (α * β * θ / 8) ^ t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ge (by norm_num)) hmt_pos.le
        _ = (1 / 4 : ℝ) * (m : ℝ) ^ t * (α * β * θ / 8) ^ t := by ring
        _ ≤ 2 * (m : ℝ) ^ t * ((1 / 10 : ℝ) * (α * β * θ / 8) ^ T) := hcomp
        _ = (m : ℝ) ^ t * ((1 / 5 : ℝ) * (α * β * θ / 8) ^ T) := by ring
    exact le_of_mul_le_mul_left h1 hmt_pos
  have hcT_pos : 0 < (α * β * θ / 8) ^ T := pow_pos hc_pos T
  linarith

/-! ### Step 3: Quantitative parameter inversion and Lemma 4.2 (`lem:raz_spieker`) -/

/-- Elementary bound `exp 22 ≤ r ^ 32` for every `r ≥ 2`. -/
private lemma exp_22_le_pow_32 {r : ℝ} (hr : 2 ≤ r) : Real.exp 22 ≤ r ^ 32 := by
  have he : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp 22 = (Real.exp 1) ^ 22 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  calc (Real.exp 1) ^ 22 ≤ (2.72 : ℝ) ^ 22 := by gcongr
    _ ≤ (2 : ℝ) ^ 32 := by norm_num
    _ ≤ r ^ 32 := by gcongr

/-- Quantitative rectangle deficit bound: if `r ≥ 2` and `exp (r ^ 120) ≤ n`, then every nonempty
1-rectangle `(A, B)` of $\mathcal{M}_n$ satisfies `rectDeficit A B > 2 * n * log r`. -/
theorem raz_spieker_rect_bound {n : ℕ} {r : ℝ} (hr : 2 ≤ r)
    (hn : Real.exp (r ^ 120) ≤ (n : ℝ))
    {A B : Finset (Perm (Fin n))} (hA : A.Nonempty) (hB : B.Nonempty)
    (hR : IsSymMatchingRect A B) :
    2 * (n : ℝ) * Real.log r < rectDeficit A B := by
  by_contra hle
  push Not at hle
  have hr_pos : 0 < r := by linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos (by linarith)
  have hlogr_le : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr_pos]
  set K : ℝ := 10 * (Real.log r + 1)
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  set α : ℝ := Real.exp (-(2 * (K + 1)))
  set β : ℝ := α / 2
  set θ : ℝ := Real.exp (-(4 * (K + 1)) / α)
  set L : ℕ := ⌈4 / β⌉₊ + 4
  set T : ℕ := 2 * L
  set ε_KL : ℝ := ((α * β * θ / 8) ^ (2 * T)) / (200 * (T : ℝ))
  have hα0 : 0 < α := Real.exp_pos _
  have hβ0 : 0 < β := by positivity
  have hθ0 : 0 < θ := Real.exp_pos _
  have hL_ge : 4 / β ≤ (L : ℝ) := by
    have h1 : 4 / β ≤ (⌈4 / β⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (L : ℝ) = (⌈4 / β⌉₊ : ℝ) + 4 := by exact_mod_cast rfl
    linarith
  have hT2 : 2 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε0 : 0 < ε_KL := by positivity
  -- Polynomial bounds on `α⁻¹, β⁻¹, L, T` in terms of `r`
  have hα_inv : α⁻¹ ≤ r ^ 52 := by
    have heq : α⁻¹ = r ^ 20 * Real.exp 22 := by
      rw [show α⁻¹ = Real.exp (2 * (K + 1)) by dsimp only [α]; rw [← Real.exp_neg, neg_neg]]
      rw [show 2 * (K + 1) = (20 : ℕ) * Real.log r + 22 by dsimp only [K]; push_cast; ring]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hr_pos]
    rw [heq, show r ^ 52 = r ^ 20 * r ^ 32 by ring]
    exact mul_le_mul_of_nonneg_left (exp_22_le_pow_32 hr) (by positivity)
  have hβ_inv : β⁻¹ ≤ r ^ 53 := by
    have heq : β⁻¹ = 2 * α⁻¹ := by dsimp only [β]; rw [inv_div]; ring
    rw [heq, show r ^ 53 = r * r ^ 52 by ring]
    exact mul_le_mul hr hα_inv (by positivity) (by positivity)
  have hL_le : (L : ℝ) ≤ r ^ 57 := by
    have hceil : (⌈4 / β⌉₊ : ℝ) < 4 / β + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (L : ℝ) ≤ 4 * β⁻¹ + 5 := by
      have : (L : ℝ) = (⌈4 / β⌉₊ : ℝ) + 4 := by exact_mod_cast rfl
      rw [div_eq_mul_inv] at this hceil; linarith
    have hr53_ge1 : (1 : ℝ) ≤ r ^ 53 := one_le_pow₀ (by linarith)
    have h9 : (9 : ℝ) ≤ r ^ 4 := by
      calc (9 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
        _ ≤ r ^ 4 := by gcongr
    calc (L : ℝ) ≤ 4 * r ^ 53 + 5 * r ^ 53 := by nlinarith
      _ = 9 * r ^ 53 := by ring
      _ ≤ r ^ 4 * r ^ 53 := mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = r ^ 57 := by ring
  have hT_le : (T : ℝ) ≤ r ^ 58 := by
    have h1 : (T : ℝ) = 2 * (L : ℝ) := by exact_mod_cast rfl
    rw [h1, show r ^ 58 = r * r ^ 57 by ring]
    exact mul_le_mul hr hL_le (by positivity) (by positivity)
  have hθ_exp_le : 4 * (K + 1) / α ≤ r ^ 59 := by
    have h4K : 4 * (K + 1) ≤ r ^ 7 := by
      have h1 : 4 * (K + 1) ≤ 62 * r := by dsimp only [K]; linarith
      have h62 : (62 : ℝ) ≤ r ^ 6 := by
        calc (62 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
          _ ≤ r ^ 6 := by gcongr
      calc 4 * (K + 1) ≤ 62 * r := h1
        _ ≤ r ^ 6 * r := mul_le_mul_of_nonneg_right h62 hr_pos.le
        _ = r ^ 7 := by ring
    rw [div_eq_mul_inv, show r ^ 59 = r ^ 7 * r ^ 52 by ring]
    exact mul_le_mul h4K hα_inv (by positivity) (by positivity)
  have hθ_inv : θ⁻¹ ≤ Real.exp (r ^ 59) := by
    have heq : θ⁻¹ = Real.exp (4 * (K + 1) / α) := by
      dsimp only [θ]; rw [← Real.exp_neg, neg_div, neg_neg]
    rw [heq]; exact Real.exp_le_exp.mpr hθ_exp_le
  have hpow_le_exp : ∀ (d : ℕ), r ^ d ≤ Real.exp ((d : ℝ) * r) := fun d => by
    have h1 : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    calc r ^ d ≤ (Real.exp r) ^ d := by gcongr
      _ = Real.exp ((d : ℝ) * r) := by rw [← Real.exp_nat_mul]
  have hε_inv : ε_KL⁻¹ ≤ Real.exp (5 * r ^ 117) := by
    have hbase : 8 / (α * β * θ) ≤ Real.exp (2 * r ^ 59) := by
      have h1 : 8 / (α * β * θ) = 8 * α⁻¹ * β⁻¹ * θ⁻¹ := by field_simp [hα0.ne', hβ0.ne', hθ0.ne']
      have h8 : (8 : ℝ) ≤ r ^ 3 := by calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ r ^ 3 := by gcongr
      have hprod : 8 * α⁻¹ * β⁻¹ ≤ r ^ 108 := by
        have : 8 * α⁻¹ * β⁻¹ ≤ r ^ 3 * r ^ 52 * r ^ 53 :=
          mul_le_mul (mul_le_mul h8 hα_inv (by positivity) (by positivity)) hβ_inv
            (by positivity) (by positivity)
        linarith [show r ^ 3 * r ^ 52 * r ^ 53 = r ^ 108 by ring]
      have h108 : (108 : ℝ) * r ≤ r ^ 59 := by
        have h108' : (108 : ℝ) ≤ r ^ 58 := by
          calc (108 : ℝ) ≤ (2 : ℝ) ^ 58 := by norm_num
            _ ≤ r ^ 58 := by gcongr
        calc (108 : ℝ) * r ≤ r ^ 58 * r := mul_le_mul_of_nonneg_right h108' hr_pos.le
          _ = r ^ 59 := by ring
      have h108_exp : r ^ 108 ≤ Real.exp (r ^ 59) :=
        (hpow_le_exp 108).trans (Real.exp_le_exp.mpr (by simpa using h108))
      rw [h1, show 2 * r ^ 59 = r ^ 59 + r ^ 59 by ring, Real.exp_add]
      exact mul_le_mul (hprod.trans h108_exp) hθ_inv (by positivity) (by positivity)
    have hpow2T : (8 / (α * β * θ)) ^ (2 * T) ≤ Real.exp (4 * r ^ 117) := by
      calc (8 / (α * β * θ)) ^ (2 * T)
          ≤ (Real.exp (2 * r ^ 59)) ^ (2 * T) := by gcongr
        _ = Real.exp (((2 * T : ℕ) : ℝ) * (2 * r ^ 59)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (4 * r ^ 117) := by
            refine Real.exp_le_exp.mpr ?_
            have h2T : ((2 * T : ℕ) : ℝ) ≤ 2 * r ^ 58 := by
              rw [Nat.cast_mul]; push_cast; linarith
            calc ((2 * T : ℕ) : ℝ) * (2 * r ^ 59)
                ≤ (2 * r ^ 58) * (2 * r ^ 59) := mul_le_mul_of_nonneg_right h2T (by positivity)
              _ = 4 * r ^ 117 := by ring
    have h200T : 200 * (T : ℝ) ≤ Real.exp (r ^ 117) := by
      have h200 : (200 : ℝ) ≤ r ^ 8 := by
        calc (200 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
          _ ≤ r ^ 8 := by gcongr
      have h1 : 200 * (T : ℝ) ≤ r ^ 66 := by
        calc 200 * (T : ℝ) ≤ r ^ 8 * r ^ 58 := mul_le_mul h200 hT_le (by positivity) (by positivity)
          _ = r ^ 66 := by ring
      have h66 : (66 : ℝ) * r ≤ r ^ 117 := by
        have h66' : (66 : ℝ) ≤ r ^ 116 := by
          calc (66 : ℝ) ≤ (2 : ℝ) ^ 116 := by norm_num
            _ ≤ r ^ 116 := by gcongr
        calc (66 : ℝ) * r ≤ r ^ 116 * r := mul_le_mul_of_nonneg_right h66' hr_pos.le
          _ = r ^ 117 := by ring
      exact h1.trans ((hpow_le_exp 66).trans (Real.exp_le_exp.mpr (by simpa using h66)))
    have heq : ε_KL⁻¹ = 200 * (T : ℝ) * (8 / (α * β * θ)) ^ (2 * T) := by
      dsimp only [ε_KL]
      rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div]
    rw [heq, show 5 * r ^ 117 = r ^ 117 + 4 * r ^ 117 by ring, Real.exp_add]
    exact mul_le_mul h200T hpow2T (by positivity) (by positivity)
  have hr120_ge : 8 * r ^ 117 ≤ r ^ 120 := by
    have h8 : (8 : ℝ) ≤ r ^ 3 := by calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ r ^ 3 := by gcongr
    calc 8 * r ^ 117 ≤ r ^ 3 * r ^ 117 := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = r ^ 120 := by ring
  -- Verify all hypotheses of `exists_regular_quasi_indep_rect`
  have h8T_real : 8 * (T : ℝ) ≤ (n : ℝ) := by
    have h1 : 8 * (T : ℝ) ≤ r ^ 61 := by
      have h8 : (8 : ℝ) ≤ r ^ 3 := by calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ r ^ 3 := by gcongr
      calc 8 * (T : ℝ) ≤ r ^ 3 * r ^ 58 := mul_le_mul h8 hT_le (by positivity) (by positivity)
        _ = r ^ 61 := by ring
    have h61 : (61 : ℝ) * r ≤ r ^ 120 := by
      have h61' : (61 : ℝ) ≤ r ^ 119 := by
        calc (61 : ℝ) ≤ (2 : ℝ) ^ 119 := by norm_num
          _ ≤ r ^ 119 := by gcongr
      calc (61 : ℝ) * r ≤ r ^ 119 * r := mul_le_mul_of_nonneg_right h61' hr_pos.le
        _ = r ^ 120 := by ring
    exact h1.trans ((hpow_le_exp 61).trans ((Real.exp_le_exp.mpr (by simpa using h61)).trans hn))
  have h8T : 8 * T ≤ n := by exact_mod_cast h8T_real
  have hn16 : 16 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h40_bound : 40 * (T : ℝ) * (Real.log r + 1) * ε_KL⁻¹ ≤ (n : ℝ) := by
    have h40 : 40 * (T : ℝ) * (Real.log r + 1) ≤ Real.exp (r ^ 117) := by
      have h1 : 40 * (Real.log r + 1) ≤ r ^ 7 := by
        have h80 : (80 : ℝ) ≤ r ^ 7 := by
          calc (80 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
            _ ≤ r ^ 7 := by gcongr
        have h60 : (60 : ℝ) ≤ r ^ 6 := by
          calc (60 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
            _ ≤ r ^ 6 := by gcongr
        calc 40 * (Real.log r + 1) ≤ 40 * (r + r / 2) := by linarith
          _ = 60 * r := by ring
          _ ≤ r ^ 6 * r := mul_le_mul_of_nonneg_right h60 hr_pos.le
          _ = r ^ 7 := by ring
      have h2 : 40 * (T : ℝ) * (Real.log r + 1) ≤ r ^ 65 := by
        calc 40 * (T : ℝ) * (Real.log r + 1) = (40 * (Real.log r + 1)) * (T : ℝ) := by ring
          _ ≤ r ^ 7 * r ^ 58 := mul_le_mul h1 hT_le (by positivity) (by positivity)
          _ = r ^ 65 := by ring
      have h65 : (65 : ℝ) * r ≤ r ^ 117 := by
        have h65' : (65 : ℝ) ≤ r ^ 116 := by
          calc (65 : ℝ) ≤ (2 : ℝ) ^ 116 := by norm_num
            _ ≤ r ^ 116 := by gcongr
        calc (65 : ℝ) * r ≤ r ^ 116 * r := mul_le_mul_of_nonneg_right h65' hr_pos.le
          _ = r ^ 117 := by ring
      exact h2.trans ((hpow_le_exp 65).trans (Real.exp_le_exp.mpr (by simpa using h65)))
    calc 40 * (T : ℝ) * (Real.log r + 1) * ε_KL⁻¹
        ≤ Real.exp (r ^ 117) * Real.exp (5 * r ^ 117) :=
          mul_le_mul h40 hε_inv (by positivity) (by positivity)
      _ = Real.exp (6 * r ^ 117) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (r ^ 120) := Real.exp_le_exp.mpr (by linarith [show 0 ≤ r ^ 117 by positivity])
      _ ≤ (n : ℝ) := hn
  have hΦ₀ : (1 / K) * rectDeficit A B +
      ((T : ℝ) / (((n : ℝ) / 4) * ε_KL)) * (totalCorr A + totalCorr B) ≤ (n : ℝ) / 2 := by
    have hterm1 : (1 / K) * rectDeficit A B ≤ (n : ℝ) / 5 := by
      rw [one_div, inv_mul_le_iff₀ hK_pos]
      dsimp only [K]; nlinarith
    have htc_le : totalCorr A + totalCorr B ≤ 2 * (n : ℝ) * (Real.log r + 1) := by
      have hA_le := totalCorr_le (by omega) hA
      have hB_le := totalCorr_le (by omega) hB
      rw [rectDeficit_eq_add] at hle
      linarith
    have hterm2 : ((T : ℝ) / (((n : ℝ) / 4) * ε_KL)) * (totalCorr A + totalCorr B) ≤
        (n : ℝ) / 5 := by
      have h1 : ((T : ℝ) / (((n : ℝ) / 4) * ε_KL)) * (totalCorr A + totalCorr B) ≤
          ((T : ℝ) / (((n : ℝ) / 4) * ε_KL)) * (2 * (n : ℝ) * (Real.log r + 1)) :=
        mul_le_mul_of_nonneg_left htc_le (by positivity)
      have h2 : ((T : ℝ) / (((n : ℝ) / 4) * ε_KL)) * (2 * (n : ℝ) * (Real.log r + 1)) =
          8 * (T : ℝ) * (Real.log r + 1) * ε_KL⁻¹ := by
        field_simp [hn_pos.ne', hε0.ne']; ring
      linarith
    linarith
  obtain ⟨m, hm_half, hmn, hmT2, A', B', hA', hB', hR', hrow', hkl'⟩ :=
    exists_regular_quasi_indep_rect hK_pos hε0 hT2 h8T hn16 hA hB hR hΦ₀
  have hm_ge_n3 : (n : ℝ) / 3 ≤ (m : ℝ) := by
    have h1 : n ≤ 2 * m + 1 := by omega
    have h2 : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast h1
    have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  have hm_ge : 48 * (L : ℝ) ^ 2 / β ^ 2 ≤ (m : ℝ) := by
    have h1 : 144 * (L : ℝ) ^ 2 / β ^ 2 ≤ (n : ℝ) := by
      have h144 : (144 : ℝ) ≤ r ^ 8 := by
        calc (144 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
          _ ≤ r ^ 8 := by gcongr
      have hbound : 144 * (L : ℝ) ^ 2 / β ^ 2 ≤ r ^ 228 := by
        rw [div_eq_mul_inv, ← inv_pow]
        have hL2 : (L : ℝ) ^ 2 ≤ r ^ 114 := by
          calc (L : ℝ) ^ 2 ≤ (r ^ 57) ^ 2 := by gcongr
            _ = r ^ 114 := by ring
        have hβ2 : (β⁻¹) ^ 2 ≤ r ^ 106 := by
          calc (β⁻¹) ^ 2 ≤ (r ^ 53) ^ 2 := by gcongr
            _ = r ^ 106 := by ring
        calc 144 * (L : ℝ) ^ 2 * (β⁻¹) ^ 2
            ≤ r ^ 8 * r ^ 114 * r ^ 106 :=
              mul_le_mul (mul_le_mul h144 hL2 (by positivity) (by positivity)) hβ2
                (by positivity) (by positivity)
          _ = r ^ 228 := by ring
      have h228 : (228 : ℝ) * r ≤ r ^ 120 := by
        have h228' : (228 : ℝ) ≤ r ^ 119 := by
          calc (228 : ℝ) ≤ (2 : ℝ) ^ 119 := by norm_num
            _ ≤ r ^ 119 := by gcongr
        calc (228 : ℝ) * r ≤ r ^ 119 * r := mul_le_mul_of_nonneg_right h228' hr_pos.le
          _ = r ^ 120 := by ring
      exact hbound.trans
        ((hpow_le_exp 228).trans ((Real.exp_le_exp.mpr (by simpa using h228)).trans hn))
    have h3 : 48 * (L : ℝ) ^ 2 / β ^ 2 = (144 * (L : ℝ) ^ 2 / β ^ 2) / 3 := by ring
    linarith
  have hm_theta : 2 * (2 * L : ℝ) ≤ θ * (m : ℝ) := by
    have h1 : 6 * (T : ℝ) * θ⁻¹ ≤ (n : ℝ) := by
      have h6T : 6 * (T : ℝ) ≤ Real.exp (r ^ 59) := by
        have h6 : (6 : ℝ) ≤ r ^ 3 := by calc (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
          _ ≤ r ^ 3 := by gcongr
        have h1' : 6 * (T : ℝ) ≤ r ^ 61 := by
          calc 6 * (T : ℝ) ≤ r ^ 3 * r ^ 58 := mul_le_mul h6 hT_le (by positivity) (by positivity)
            _ = r ^ 61 := by ring
        have h61 : (61 : ℝ) * r ≤ r ^ 59 := by
          have h61' : (61 : ℝ) ≤ r ^ 58 := by
            calc (61 : ℝ) ≤ (2 : ℝ) ^ 58 := by norm_num
              _ ≤ r ^ 58 := by gcongr
          calc (61 : ℝ) * r ≤ r ^ 58 * r := mul_le_mul_of_nonneg_right h61' hr_pos.le
            _ = r ^ 59 := by ring
        -- Wait: `61 * r ≤ r^59` gives `r^61 ≤ exp(61 * r) ≤ exp(r^59)`!
        exact h1'.trans ((hpow_le_exp 61).trans (Real.exp_le_exp.mpr (by simpa using h61)))
      have h2r59 : 2 * r ^ 59 ≤ r ^ 120 := by
        have h2' : (2 : ℝ) ≤ r ^ 61 := by
          calc (2 : ℝ) ≤ (2 : ℝ) ^ 61 := by norm_num
            _ ≤ r ^ 61 := by gcongr
        calc 2 * r ^ 59 ≤ r ^ 61 * r ^ 59 := mul_le_mul_of_nonneg_right h2' (by positivity)
          _ = r ^ 120 := by ring
      calc 6 * (T : ℝ) * θ⁻¹ ≤ Real.exp (r ^ 59) * Real.exp (r ^ 59) :=
            mul_le_mul h6T hθ_inv (by positivity) (by positivity)
        _ = Real.exp (2 * r ^ 59) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (r ^ 120) := Real.exp_le_exp.mpr h2r59
        _ ≤ (n : ℝ) := hn
    have hmul := mul_le_mul_of_nonneg_left (show 2 * (T : ℝ) * θ⁻¹ ≤ (m : ℝ) by linarith) hθ0.le
    have hcancel : θ * (2 * (T : ℝ) * θ⁻¹) = 2 * (2 * L : ℝ) := by
      have hTR : (T : ℝ) = (2 * L : ℝ) := by exact_mod_cast rfl
      rw [hTR]; field_simp [hθ0.ne']
    linarith
  exact no_regular_quasi_indep_rect hK1 hL_ge hm_ge hm_theta (by omega) hA' hB' hR' hrow'
    (by simpa [ε_KL, T, α, β, θ] using hkl')

/-- **Lemma 4.2 (`lem:raz_spieker`, Raz & Spieker 1995)**:
there exist an explicit constant `c > 0` (`c = 1 / 121`) and threshold `k₀ : ℕ` such that for every
`k ≥ k₀`, the 1-rectangle cover number $C_k$ of $\mathcal{M}_k$ satisfies
$C_k \ge 2^{c \cdot k \cdot \ln \ln k}$. -/
theorem lem_raz_spieker :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (2 : ℝ) ^ (c * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤ (matchingCoverNumberNat k : ℝ) := by
  refine ⟨1 / 121, by norm_num, ⌈Real.exp ((2 : ℝ) ^ 121)⌉₊ + 10, fun k hk => ?_⟩
  have hexp_le : Real.exp ((2 : ℝ) ^ 121) ≤ (k : ℝ) := by
    have h1 : Real.exp ((2 : ℝ) ^ 121) ≤ (⌈Real.exp ((2 : ℝ) ^ 121)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp ((2 : ℝ) ^ 121)⌉₊ + 10 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast at h2; linarith
  have hk10 : 10 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogk_ge : (2 : ℝ) ^ 121 ≤ Real.log (k : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at this
  have hlogk_pos : 0 < Real.log (k : ℝ) := by positivity
  set r : ℝ := (Real.log (k : ℝ)) ^ ((1 : ℝ) / 121)
  have hr2 : 2 ≤ r := by
    have h1 : ((2 : ℝ) ^ 121) ^ ((1 : ℝ) / 121) ≤ r :=
      Real.rpow_le_rpow (by positivity) hlogk_ge (by norm_num)
    have h2 : ((2 : ℝ) ^ 121) ^ ((1 : ℝ) / 121) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hr120_le : r ^ 120 ≤ Real.log (k : ℝ) := by
    have h1 : r ^ 120 = (Real.log (k : ℝ)) ^ ((120 : ℝ) / 121) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogk_pos.le]
      norm_num
    rw [h1]
    have hlogk_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
      linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 121 by norm_num]
    calc (Real.log (k : ℝ)) ^ ((120 : ℝ) / 121)
        ≤ (Real.log (k : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogk_ge1 (by norm_num)
      _ = Real.log (k : ℝ) := Real.rpow_one _
  have hexp_r120 : Real.exp (r ^ 120) ≤ (k : ℝ) := by
    calc Real.exp (r ^ 120) ≤ Real.exp (Real.log (k : ℝ)) := Real.exp_le_exp.mpr hr120_le
      _ = (k : ℝ) := Real.exp_log hk_pos
  have hlogr : Real.log r = (1 / 121 : ℝ) * Real.log (Real.log (k : ℝ)) := by
    dsimp only [r]
    rw [Real.log_rpow hlogk_pos]
  -- Every 1-rectangle `(P₁, P₂)` of `ℳ_k` satisfies `P₁.card * P₂.card ≤ (k!)^2 * exp(-2 k log r)`
  have hrect_le : ∀ P₁ P₂ : Finset (Perm (Fin k)), IsMatchingRect P₁ P₂ →
      (P₁.card : ℝ) * (P₂.card : ℝ) ≤
        ((k ! : ℝ) ^ 2) * Real.exp (-(2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
    intro P₁ P₂ hR
    by_cases h1 : P₁.Nonempty
    · by_cases h2 : P₂.Nonempty
      · let B : Finset (Perm (Fin k)) := P₂.image (·⁻¹)
        have hB_ne : B.Nonempty := h2.image _
        have hB_card : B.card = P₂.card := Finset.card_image_of_injective P₂ inv_injective
        have hRsym : IsSymMatchingRect P₁ B := isSymMatchingRect_of_isMatchingRect hR
        have hdef := raz_spieker_rect_bound hr2 hexp_r120 h1 hB_ne hRsym
        rw [rectDeficit_eq_add, setDeficit_eq_sub, setDeficit_eq_sub, hB_card, hlogr] at hdef
        have hP1pos : (0 : ℝ) < (P₁.card : ℝ) := Nat.cast_pos.mpr h1.card_pos
        have hP2pos : (0 : ℝ) < (P₂.card : ℝ) := Nat.cast_pos.mpr h2.card_pos
        have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hlog_ineq : Real.log ((P₁.card : ℝ) * (P₂.card : ℝ)) ≤
            Real.log (((k ! : ℝ) ^ 2) *
              Real.exp (-(2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)))) := by
          rw [Real.log_mul hP1pos.ne' hP2pos.ne',
            Real.log_mul (pow_pos hfac_pos 2).ne' (Real.exp_pos _).ne',
            Real.log_pow, Real.log_exp]
          push_cast; linarith
        exact (Real.log_le_log_iff (mul_pos hP1pos hP2pos) (by positivity)).mp hlog_ineq
      · rw [Finset.not_nonempty_iff_eq_empty.mp h2]
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
        positivity
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1]
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  -- Convert the max-rectangle bound to a lower bound on `matchingCoverNumberNat k`
  set M : ℕ := ⌊((k ! : ℝ) ^ 2) *
    Real.exp (-(2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)))⌋₊
  have hM_nat : ∀ P₁ P₂ : Finset (Perm (Fin k)), IsMatchingRect P₁ P₂ → P₁.card * P₂.card ≤ M := by
    intro P₁ P₂ hR
    have hR' := hrect_le P₁ P₂ hR
    exact Nat.le_floor (by simpa [Nat.cast_mul] using hR')
  have hcov_nat := card_ones_le_cover_mul_max_rect (by omega : 1 ≤ k) hM_nat
  have hcov_real : (k ! : ℝ) * ((k - 1)! : ℝ) ≤
      (matchingCoverNumberNat k : ℝ) *
        (((k ! : ℝ) ^ 2) * Real.exp (-(2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)))) := by
    have h1 : ((k ! * (k - 1)! : ℕ) : ℝ) ≤ ((matchingCoverNumberNat k * M : ℕ) : ℝ) := by
      exact_mod_cast hcov_nat
    rw [Nat.cast_mul, Nat.cast_mul] at h1
    have hM_le : (M : ℝ) ≤ ((k ! : ℝ) ^ 2) *
        Real.exp (-(2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) :=
      Nat.floor_le (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _))
  have hfac_eq : (k : ℝ) * ((k - 1)! : ℝ) = (k ! : ℝ) := by
    have hnat : k * (k - 1)! = k ! := Nat.mul_factorial_pred (by omega)
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hC_ge_div : Real.exp ((2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) / (k : ℝ) ≤
      (matchingCoverNumberNat k : ℝ) := by
    have h1 : (k ! : ℝ) ^ 2 / (k : ℝ) ≤ (matchingCoverNumberNat k : ℝ) *
        (((k ! : ℝ) ^ 2) * Real.exp (-(2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)))) := by
      have : (k ! : ℝ) ^ 2 / (k : ℝ) = (k ! : ℝ) * ((k - 1)! : ℝ) := by
        rw [← hfac_eq]; field_simp [hk_pos.ne']
      linarith
    have h2 : (1 : ℝ) / (k : ℝ) ≤ (matchingCoverNumberNat k : ℝ) *
        Real.exp (-(2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
      have hpos2 : (0 : ℝ) < (k ! : ℝ) ^ 2 := pow_pos hfac_pos 2
      have h1' : (k ! : ℝ) ^ 2 * ((1 : ℝ) / (k : ℝ)) ≤ (k ! : ℝ) ^ 2 *
          ((matchingCoverNumberNat k : ℝ) *
            Real.exp (-(2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)))) := by
        linarith [show (k ! : ℝ) ^ 2 * (1 / (k : ℝ)) = (k ! : ℝ) ^ 2 / (k : ℝ) by ring]
      exact le_of_mul_le_mul_left h1' hpos2
    have h3 := mul_le_mul_of_nonneg_right h2
      (Real.exp_pos ((2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)))).le
    rw [mul_assoc (matchingCoverNumberNat k : ℝ), ← Real.exp_add] at h3
    have hzero : -(2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)) +
        (2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)) = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one] at h3
    linarith [show (1 : ℝ) / (k : ℝ) *
      Real.exp ((2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) =
      Real.exp ((2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) / (k : ℝ) by ring]
  -- Absorb `1 / k` into `exp((1 / 121) * k * log log k)` and compare `2 ^ x ≤ exp x`
  have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (k : ℝ)) := by
    have he_le : Real.exp 1 ≤ Real.log (k : ℝ) := by
      have : Real.exp 1 ≤ (2 : ℝ) ^ 121 := by
        have := Real.exp_one_lt_d9
        linarith [show (3 : ℝ) ≤ (2 : ℝ) ^ 121 by norm_num]
      exact this.trans hlogk_ge
    have := Real.log_le_log (Real.exp_pos 1) he_le
    rwa [Real.log_exp] at this
  have hk_le_exp : (k : ℝ) ≤ Real.exp ((1 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
    have hlog_le : Real.log (k : ℝ) ≤ (1 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)) := by
      -- Since `k ≥ exp(2^121)`, `121 * log k ≤ k`!
      have hlog_sqrt : Real.log (k : ℝ) ≤ (k : ℝ) / 121 := by
        -- Use `x ≤ exp(x)` at `x = (log k) / 2`: `(log k / 2)^2 ≤ exp (log k) = k`, so `log k ≤ 2
        -- √k`
        -- Even simpler: `t^2 / 2 ≤ exp t` for `t = log k ≥ 2^121`!
        have ht_nn : 0 ≤ Real.log (k : ℝ) := hlogk_pos.le
        have hquad := Real.pow_div_factorial_le_exp (Real.log (k : ℝ)) ht_nn 2
        rw [Real.exp_log hk_pos] at hquad
        have hfac2 : ((2 ! : ℕ) : ℝ) = 2 := by norm_num
        rw [hfac2] at hquad
        have h242 : (242 : ℝ) ≤ Real.log (k : ℝ) := by
          linarith [show (242 : ℝ) ≤ (2 : ℝ) ^ 121 by norm_num]
        nlinarith
      nlinarith
    have := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hk_pos] at this
  have hexp_ge : Real.exp ((1 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤
      (matchingCoverNumberNat k : ℝ) := by
    have hsplit : Real.exp ((2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) =
        Real.exp ((1 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) *
        Real.exp ((1 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdiv : Real.exp ((1 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤
        Real.exp ((2 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos, hsplit]
      exact mul_le_mul_of_nonneg_left hk_le_exp (Real.exp_pos _).le
    exact hdiv.trans hC_ge_div
  have h2_le_exp : (2 : ℝ) ^ ((1 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) ≤
      Real.exp ((1 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hx_nn : 0 ≤ (1 / 121 : ℝ) * (k : ℝ) * Real.log (Real.log (k : ℝ)) := by positivity
    nlinarith
  exact h2_le_exp.trans hexp_ge

end Papers.arxiv_2512_23121
