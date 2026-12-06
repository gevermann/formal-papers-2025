module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2509_16802.Rounding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair Consensus Halving and Transfer-Discrepancy Bounds

Formalizes Section 4 (`prop:T-lb`, `lem:Lipschitz`, `cor:consensushalving`) of arXiv:2509.16802:

- `abs_sub_le_two_mul_transferImbalance`: for any valuation with marginals bounded by `1`,
  `|v A - v B| ≤ 2 * T_v(A, B)` (`main.tex:455`).
- `transfer_discrepancy_lower_bound`: for every `k ≥ 2` and `n`, there exists a family of `n`
  additive valuations with marginals bounded by `1` whose `k`-color transfer-discrepancy is at
  least `(1 / 9) * √n` (`prop:T-lb`, `main.tex:445-458`), constructed explicitly via Walsh–Hadamard
  matrices.
- `transferImbalance_lipschitz`: `S ↦ T_v(S, Sᶜ)` is `1`-Lipschitz under single-item symmetric
  differences (`lem:Lipschitz`, `main.tex:468-484`).
- `consensus_halving_transfer_discrepancy`: every family of `n` arbitrary valuations admits a
  `2`-coloring with transfer-discrepancy at most `4 * √(n * log(2 * n))` (`cor:consensushalving`,
  `main.tex:106-108, 464, 488-504`).
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 1. Lower Bound on `k`-Color Transfer-Discrepancy (`prop:T-lb`) -/

/-- For any valuation `v` with marginals bounded by `1`, reversing the inequality between `A` and
`B` requires transferring at least `|v A - v B| / 2` items (`main.tex:455`). -/
theorem abs_sub_le_two_mul_transferImbalance {M : Type*} [DecidableEq M]
    {v : Valuation M} (hv : HasBoundedMarginals v 1) (A B : Finset M) :
    |v A - v B| ≤ 2 * (transferImbalance v A B : ℝ) := by
  have hle_case : ∀ X Y : Finset M, v Y ≤ v X →
      v X - v Y ≤ 2 * (transferImbalance v X Y : ℝ) := by
    intro X Y hYX
    obtain ⟨S, hSX, S', hS'Y, hcard, hval⟩ := exists_transfer_witness_of_le v hYX
    have hsd1 : symmDiff X ((X \ S) ∪ S') ⊆ S ∪ S' := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rw [Finset.mem_union]
      rcases hx with ⟨hxX, hxnot⟩ | ⟨hxU, hxnotX⟩
      · left
        by_contra hxnotS
        exact hxnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxX, hxnotS⟩))
      · right
        rcases Finset.mem_union.mp hxU with hxXS | hxS'
        · exact absurd (Finset.mem_sdiff.mp hxXS).1 hxnotX
        · exact hxS'
    have hsd2 : symmDiff ((Y \ S') ∪ S) Y ⊆ S ∪ S' := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rw [Finset.mem_union]
      rcases hx with ⟨hxV, hxnotY⟩ | ⟨hxY, hxnotV⟩
      · left
        rcases Finset.mem_union.mp hxV with hxYS' | hxS
        · exact absurd (Finset.mem_sdiff.mp hxYS').1 hxnotY
        · exact hxS
      · right
        by_contra hxnotS'
        exact hxnotV (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxY, hxnotS'⟩))
    have hc1 : (symmDiff X ((X \ S) ∪ S')).card ≤ transferImbalance v X Y := by
      rw [← hcard]
      exact le_trans (Finset.card_le_card hsd1) (Finset.card_union_le S S')
    have hc2 : (symmDiff ((Y \ S') ∪ S) Y).card ≤ transferImbalance v X Y := by
      rw [← hcard]
      exact le_trans (Finset.card_le_card hsd2) (Finset.card_union_le S S')
    have h1 := hv.abs_sub_le_card_symmDiff X ((X \ S) ∪ S')
    have h2 := hv.abs_sub_le_card_symmDiff ((Y \ S') ∪ S) Y
    have h1' : v X - v ((X \ S) ∪ S') ≤ (transferImbalance v X Y : ℝ) := by
      have hle1 : (symmDiff X ((X \ S) ∪ S')).card ≤ (transferImbalance v X Y : ℝ) := by
        exact_mod_cast hc1
      linarith [(abs_le.mp h1).2]
    have h2' : v ((Y \ S') ∪ S) - v Y ≤ (transferImbalance v X Y : ℝ) := by
      have hle2 : (symmDiff ((Y \ S') ∪ S) Y).card ≤ (transferImbalance v X Y : ℝ) := by
        exact_mod_cast hc2
      linarith [(abs_le.mp h2).2]
    linarith
  rcases le_total (v B) (v A) with hBA | hAB
  · rw [abs_of_nonneg (sub_nonneg.mpr hBA)]
    exact hle_case A B hBA
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAB), transferImbalance_symm]
    exact hle_case B A hAB

private def hadamardEntry {d : ℕ} (u v : Fin d → Bool) : ℝ :=
  ∏ r : Fin d, if u r && v r then -1 else 1

private theorem abs_hadamardEntry {d : ℕ} (u v : Fin d → Bool) : |hadamardEntry u v| = 1 := by
  unfold hadamardEntry
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  cases u r <;> cases v r <;> norm_num

private theorem sum_hadamardEntry_mul {d : ℕ} (v₁ v₂ : Fin d → Bool) :
    ∑ u : Fin d → Bool, hadamardEntry u v₁ * hadamardEntry u v₂ =
      if v₁ = v₂ then ((2 ^ d : ℕ) : ℝ) else 0 := by
  have hprod : ∀ u : Fin d → Bool,
      hadamardEntry u v₁ * hadamardEntry u v₂ =
        ∏ r : Fin d, (if u r && v₁ r then (-1 : ℝ) else 1) *
          (if u r && v₂ r then (-1 : ℝ) else 1) := fun u ↦ by
    unfold hadamardEntry
    rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun r b ↦
    (if b && v₁ r then (-1 : ℝ) else 1) * (if b && v₂ r then (-1 : ℝ) else 1))]
  by_cases heq : v₁ = v₂
  · subst heq
    rw [ite_eq_left rfl]
    have hterm : ∀ r : Fin d,
        ∑ b : Bool, (if b && v₁ r then (-1 : ℝ) else 1) *
          (if b && v₁ r then (-1 : ℝ) else 1) = 2 := fun r ↦ by
      rw [Fintype.sum_bool]
      cases v₁ r <;> norm_num
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_cast
  · rw [ite_eq_right heq]
    have hex : ∃ r : Fin d, v₁ r ≠ v₂ r := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    obtain ⟨r, hr⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    rw [Fintype.sum_bool]
    cases hv1 : v₁ r <;> cases hv2 : v₂ r <;> simp_all

private theorem sq_sub_half_div_ge {k : ℕ} (hk : 2 ≤ k) (c : ℕ) :
    (1 / 9 : ℝ) ≤ ((c : ℝ) - ((k / 2 : ℕ) : ℝ) / (k : ℝ)) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hr_lo : (1 / 3 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / (k : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hk_pos]
    have hnat : k ≤ 3 * (k / 2) := by omega
    have hreal : (k : ℝ) ≤ 3 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hr_hi : ((k / 2 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hk_pos (by norm_num)]
    have hnat : 2 * (k / 2) ≤ k := by omega
    have hreal : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith
  by_cases hc0 : c = 0
  · subst hc0
    nlinarith
  · have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc0
    nlinarith

/-- **Lower bound on `k`-color transfer-discrepancy** (`prop:T-lb`, `main.tex:445-458`):
for every `k ≥ 2` and `n`, there exist `m` items and `n` additive valuations with marginals
bounded by `1` whose `k`-color transfer-discrepancy is at least `(1 / 9) * √n`. -/
theorem transfer_discrepancy_lower_bound {n k : ℕ} (hk : 2 ≤ k) :
    ∃ (m : ℕ) (V : Fin n → Valuation (Fin m)),
      (∀ i : Fin n, IsAdditiveValuation (V i) ∧ HasBoundedMarginals (V i) 1) ∧
      (1 / 9 : ℝ) * Real.sqrt (n : ℝ) ≤ (transferDiscrepancy (by omega : 0 < k) V : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
    simp
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let d : ℕ := Nat.log 2 n
  let N : ℕ := 2 ^ d
  have hN_le : N ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 * N := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    dsimp only [N, d]
    rw [Nat.pow_succ, mul_comm] at h
    exact h
  have hN_pos : 0 < N := Nat.pow_pos (by norm_num : 0 < 2)
  let r : ℕ := k / 2
  have hk_pos : 0 < k := by omega
  have hcardB : Fintype.card (Fin d → Bool) = N := by
    simp [N]
  let eB : Fin N ≃ (Fin d → Bool) := (Fintype.equivFinOfCardEq hcardB).symm
  let M_ty := (Fin d → Bool) × Fin r
  let m : ℕ := Fintype.card M_ty
  let eM : Fin m ≃ M_ty := (Fintype.equivFin M_ty).symm
  let V : Fin n → Valuation (Fin m) := fun i S ↦
    if h : i.val < N then ∑ j ∈ S, hadamardEntry (eB ⟨i.val, h⟩) (eM j).1 else 0
  refine ⟨m, V, fun i ↦ ?_, ?_⟩
  · by_cases h : i.val < N
    · refine ⟨⟨fun j ↦ hadamardEntry (eB ⟨i.val, h⟩) (eM j).1, fun S ↦ by simp [V, h]⟩, ?_⟩
      have hbd := isAdditiveValuation_hasBoundedMarginals
        (w := fun j : Fin m ↦ hadamardEntry (eB ⟨i.val, h⟩) (eM j).1) zero_le_one
        (fun j ↦ le_of_eq (abs_hadamardEntry _ _))
      intro S j
      simpa [V, h] using hbd S j
    · refine ⟨⟨fun _ ↦ 0, fun S ↦ by simp [V, h]⟩, ?_⟩
      intro S j
      simp [V, h]
  · obtain ⟨χ, hχ⟩ := exists_coloring_transferDiscrepancy_eq (by omega : 0 < k) V
    rw [← hχ]
    -- Count how many copies of each Hadamard column `v` receive color `ℓ`.
    let c : Fin k → (Fin d → Bool) → ℕ := fun ℓ v ↦
      (Finset.univ.filter fun t : Fin r ↦ χ (eM.symm (v, t)) = ℓ).card
    have hc_sum : ∀ v : Fin d → Bool, ∑ ℓ : Fin k, (c ℓ v : ℝ) = (r : ℝ) := by
      intro v
      have hnat : ∑ ℓ : Fin k, c ℓ v = r := by
        dsimp only [c]
        have hpart := Finset.sum_card_fiberwise_eq_card_filter
          (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin k)))
          (g := fun t : Fin r ↦ χ (eM.symm (v, t)))
        simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hpart
        exact hpart
      exact_mod_cast hnat
    let y : Fin k → (Fin d → Bool) → ℝ := fun ℓ v ↦ (c ℓ v : ℝ) - (r : ℝ) / (k : ℝ)
    let val : (Fin d → Bool) → Fin k → ℝ := fun u ℓ ↦
      V ⟨(eB.symm u).val, lt_of_lt_of_le (eB.symm u).isLt hN_le⟩ (colorClass χ ℓ)
    have hval_eq : ∀ u ℓ, val u ℓ = ∑ v : Fin d → Bool, (c ℓ v : ℝ) * hadamardEntry u v := by
      intro u ℓ
      dsimp only [val, V]
      have hlt : (eB.symm u).val < N := (eB.symm u).isLt
      rw [dite_eq_left hlt]
      have heBu : eB ⟨(eB.symm u).val, hlt⟩ = u := by
        have hfin : (⟨(eB.symm u).val, hlt⟩ : Fin N) = eB.symm u := Fin.ext rfl
        rw [hfin, Equiv.apply_symm_apply]
      rw [heBu]
      have hreidx : ∑ j ∈ colorClass χ ℓ, hadamardEntry u (eM j).1 =
          ∑ p ∈ Finset.univ.filter (fun p : M_ty ↦ χ (eM.symm p) = ℓ), hadamardEntry u p.1 := by
        refine Finset.sum_equiv eM (fun j ↦ ?_) (fun j _ ↦ rfl)
        simp [mem_colorClass, Equiv.symm_apply_apply]
      rw [hreidx]
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin d → Bool)))
        (g := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcard_eq : (Finset.univ.filter fun p : M_ty ↦ χ (eM.symm p) = ℓ ∧ p.1 = v).card =
          c ℓ v := by
        dsimp only [c]
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases p with ⟨v', t⟩
          dsimp only at hp
          rw [← hp.2]; exact hp.1
        · intro p₁ hp₁ p₂ hp₂ h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨(v, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, rfl⟩, rfl⟩
      have hfilt_eq :
          (Finset.univ.filter (fun p : M_ty ↦ χ (eM.symm p) = ℓ)).filter (fun p ↦ p.1 = v) =
            Finset.univ.filter fun p : M_ty ↦ χ (eM.symm p) = ℓ ∧ p.1 = v := by
        ext p; simp
      rw [hfilt_eq]
      have hconst : ∑ p ∈ Finset.univ.filter (fun p : M_ty ↦ χ (eM.symm p) = ℓ ∧ p.1 = v),
          hadamardEntry u p.1 =
          ∑ _p ∈ Finset.univ.filter (fun p : M_ty ↦ χ (eM.symm p) = ℓ ∧ p.1 = v),
            hadamardEntry u v :=
        Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2.2]
      rw [hconst, Finset.sum_const, hcard_eq, nsmul_eq_mul]
    let avg : (Fin d → Bool) → ℝ := fun u ↦ (1 / (k : ℝ)) * ∑ ℓ : Fin k, val u ℓ
    have hdiff_eq : ∀ u ℓ, val u ℓ - avg u = ∑ v : Fin d → Bool, y ℓ v * hadamardEntry u v := by
      intro u ℓ
      have havg : avg u = ∑ v : Fin d → Bool, ((r : ℝ) / (k : ℝ)) * hadamardEntry u v := by
        dsimp only [avg]
        simp_rw [hval_eq]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_mul, hc_sum v]
        ring
      rw [hval_eq, havg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [y]; ring
    have hparseval : ∀ ℓ : Fin k,
        ∑ u : Fin d → Bool, (val u ℓ - avg u) ^ 2 = (N : ℝ) * ∑ v : Fin d → Bool, (y ℓ v) ^ 2 := by
      intro ℓ
      simp_rw [hdiff_eq, sq]
      calc ∑ u : Fin d → Bool,
              (∑ v₁ : Fin d → Bool, y ℓ v₁ * hadamardEntry u v₁) *
                (∑ v₂ : Fin d → Bool, y ℓ v₂ * hadamardEntry u v₂)
          = ∑ u : Fin d → Bool, ∑ v₁ : Fin d → Bool, ∑ v₂ : Fin d → Bool,
              y ℓ v₁ * y ℓ v₂ * (hadamardEntry u v₁ * hadamardEntry u v₂) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₂ _ ↦ by ring
        _ = ∑ v₁ : Fin d → Bool, ∑ v₂ : Fin d → Bool,
              y ℓ v₁ * y ℓ v₂ * (∑ u : Fin d → Bool, hadamardEntry u v₁ * hadamardEntry u v₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
            rw [Finset.mul_sum]
        _ = (N : ℝ) * ∑ v : Fin d → Bool, y ℓ v * y ℓ v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
            rw [Finset.sum_eq_single v₁]
            · rw [sum_hadamardEntry_mul, ite_eq_left rfl]; dsimp only [N]; ring
            · intro v₂ _ hne; rw [sum_hadamardEntry_mul, ite_eq_right hne.symm, mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have htotal : (k : ℝ) * (N : ℝ) * ((N : ℝ) / 9) ≤
        ∑ p : Fin k × (Fin d → Bool), (val p.2 p.1 - avg p.2) ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [hparseval]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hge_v : ∀ v : Fin d → Bool, (k : ℝ) * (1 / 9 : ℝ) ≤ ∑ ℓ : Fin k, (y ℓ v) ^ 2 := by
        intro v
        calc (k : ℝ) * (1 / 9 : ℝ) = ∑ _ℓ : Fin k, (1 / 9 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ ℓ : Fin k, (y ℓ v) ^ 2 :=
              Finset.sum_le_sum fun ℓ _ ↦ sq_sub_half_div_ge hk (c ℓ v)
      have hsum_v : (N : ℝ) * ((k : ℝ) * (1 / 9 : ℝ)) ≤
          ∑ v : Fin d → Bool, ∑ ℓ : Fin k, (y ℓ v) ^ 2 := by
        calc (N : ℝ) * ((k : ℝ) * (1 / 9 : ℝ))
            = ∑ _v : Fin d → Bool, ((k : ℝ) * (1 / 9 : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, hcardB, nsmul_eq_mul]
          _ ≤ ∑ v : Fin d → Bool, ∑ ℓ : Fin k, (y ℓ v) ^ 2 :=
              Finset.sum_le_sum fun v _ ↦ hge_v v
      have := mul_le_mul_of_nonneg_left hsum_v (Nat.cast_nonneg N)
      linarith
    have hex_pair : ∃ p : Fin k × (Fin d → Bool), (N : ℝ) / 9 ≤ (val p.2 p.1 - avg p.2) ^ 2 := by
      by_contra hall
      push Not at hall
      have hne : (Finset.univ : Finset (Fin k × (Fin d → Bool))).Nonempty :=
        ⟨(⟨0, hk_pos⟩, fun _ ↦ false), Finset.mem_univ _⟩
      have hlt : ∑ p : Fin k × (Fin d → Bool), (val p.2 p.1 - avg p.2) ^ 2 <
          ∑ _p : Fin k × (Fin d → Bool), ((N : ℝ) / 9) :=
        Finset.sum_lt_sum_of_nonempty hne fun p _ ↦ hall p
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hcardB,
        nsmul_eq_mul, Nat.cast_mul] at hlt
      linarith
    obtain ⟨⟨ℓ, u⟩, hlu⟩ := hex_pair
    have habs_avg : Real.sqrt (N : ℝ) / 3 ≤ |val u ℓ - avg u| := by
      have hsq : (Real.sqrt (N : ℝ) / 3) ^ 2 ≤ |val u ℓ - avg u| ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N), sq_abs]
        linarith
      nlinarith [abs_nonneg (val u ℓ - avg u), Real.sqrt_nonneg (N : ℝ)]
    have hex_l' : ∃ ℓ' : Fin k, Real.sqrt (N : ℝ) / 3 ≤ |val u ℓ - val u ℓ'| := by
      by_contra hall
      push Not at hall
      have havg_diff : (k : ℝ) * (val u ℓ - avg u) = ∑ ℓ' : Fin k, (val u ℓ - val u ℓ') := by
        dsimp only [avg]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_ne]
      have htri : (k : ℝ) * |val u ℓ - avg u| ≤ ∑ ℓ' : Fin k, |val u ℓ - val u ℓ'| := by
        rw [← abs_of_pos (Nat.cast_pos.mpr hk_pos : (0 : ℝ) < (k : ℝ)), ← abs_mul, havg_diff]
        exact Finset.abs_sum_le_sum_abs _ _
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      have hlt : ∑ ℓ' : Fin k, |val u ℓ - val u ℓ'| < ∑ _ℓ' : Fin k, Real.sqrt (N : ℝ) / 3 :=
        Finset.sum_lt_sum_of_nonempty hne fun ℓ' _ ↦ hall ℓ'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      have hge : (k : ℝ) * (Real.sqrt (N : ℝ) / 3) ≤ (k : ℝ) * |val u ℓ - avg u| :=
        mul_le_mul_of_nonneg_left habs_avg (Nat.cast_nonneg k)
      linarith
    obtain ⟨ℓ', hll'⟩ := hex_l'
    let i₀ : Fin n := ⟨(eB.symm u).val, lt_of_lt_of_le (eB.symm u).isLt hN_le⟩
    have hi₀_bd : HasBoundedMarginals (V i₀) 1 := by
      have hlt : i₀.val < N := (eB.symm u).isLt
      have hbd := isAdditiveValuation_hasBoundedMarginals
        (w := fun j : Fin m ↦ hadamardEntry (eB ⟨i₀.val, hlt⟩) (eM j).1) zero_le_one
        (fun j ↦ le_of_eq (abs_hadamardEntry _ _))
      intro S j
      simpa [V, hlt] using hbd S j
    have hT_ge : Real.sqrt (N : ℝ) / 6 ≤
        (transferImbalance (V i₀) (colorClass χ ℓ) (colorClass χ ℓ') : ℝ) := by
      have h2 := abs_sub_le_two_mul_transferImbalance hi₀_bd (colorClass χ ℓ) (colorClass χ ℓ')
      change Real.sqrt (N : ℝ) / 3 ≤ |V i₀ (colorClass χ ℓ) - V i₀ (colorClass χ ℓ')| at hll'
      linarith
    have hT_le_cd : (transferImbalance (V i₀) (colorClass χ ℓ) (colorClass χ ℓ') : ℝ) ≤
        (coloringTransferDiscrepancy V χ : ℝ) := by
      exact_mod_cast transferImbalance_le_coloringTransferDiscrepancy V χ i₀ ℓ ℓ'
    have hroot : (1 / 9 : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) / 6 := by
      have hsq : ((1 / 9 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤ (Real.sqrt (N : ℝ) / 6) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n),
          Real.sq_sqrt (Nat.cast_nonneg N)]
        have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn_lt.le
        linarith
      nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg (N : ℝ)]
    linarith

/-! ### 2. Lipschitz Property of Transfer-Imbalance (`lem:Lipschitz`) -/

private theorem compl_symmDiff_singleton {M : Type*} [Fintype M] [DecidableEq M]
    (S : Finset M) (x : M) :
    (symmDiff S {x})ᶜ = symmDiff Sᶜ {x} := by
  ext y
  simp only [Finset.mem_compl, Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

private theorem transferImbalance_symmDiff_le_succ {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) (S : Finset M) (x : M) :
    transferImbalance v (symmDiff S {x}) (symmDiff S {x})ᶜ ≤ transferImbalance v S Sᶜ + 1 := by
  have hmain : ∀ A : Finset M, v Aᶜ ≤ v A →
      transferImbalance v (symmDiff A {x}) (symmDiff A {x})ᶜ ≤ transferImbalance v A Aᶜ + 1 := by
    intro A hAcA
    set A' := symmDiff A {x}
    by_cases hsign : v A'ᶜ ≤ v A'
    · obtain ⟨R₁, hR₁A, R₂, hR₂Ac, hcard, hval⟩ := exists_transfer_witness_of_le v hAcA
      let R' : Finset M := symmDiff (R₁ ∪ R₂) {x}
      let R₁' : Finset M := R' ∩ A'
      let R₂' : Finset M := R' ∩ A'ᶜ
      have hU : (A' \ R₁') ∪ R₂' = (A \ R₁) ∪ R₂ := by
        ext y
        have h1 : y ∈ R₁ → y ∈ A := fun hy ↦ hR₁A hy
        have h2 : y ∈ R₂ → y ∉ A := fun hy ↦ Finset.mem_compl.mp (hR₂Ac hy)
        simp only [A', R', R₁', R₂', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
          Finset.mem_compl, Finset.mem_symmDiff, Finset.mem_singleton]
        tauto
      have hV : (A'ᶜ \ R₂') ∪ R₁' = (Aᶜ \ R₂) ∪ R₁ := by
        ext y
        have h1 : y ∈ R₁ → y ∈ A := fun hy ↦ hR₁A hy
        have h2 : y ∈ R₂ → y ∉ A := fun hy ↦ Finset.mem_compl.mp (hR₂Ac hy)
        simp only [A', R', R₁', R₂', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
          Finset.mem_compl, Finset.mem_symmDiff, Finset.mem_singleton]
        tauto
      have hcard' : R₁'.card + R₂'.card ≤ transferImbalance v A Aᶜ + 1 := by
        have hdisj : Disjoint R₁' R₂' := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact Finset.mem_compl.mp (Finset.mem_inter.mp hy2).2 (Finset.mem_inter.mp hy1).2
        have hunion : R₁' ∪ R₂' = R' := by
          ext y
          simp only [R₁', R₂', Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          tauto
        have hsum : R₁'.card + R₂'.card = R'.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hR'sub : R' ⊆ (R₁ ∪ R₂) ∪ {x} := by
          intro y hy
          simp only [R', Finset.mem_symmDiff, Finset.mem_union] at hy ⊢
          tauto
        have hR'le : R'.card ≤ (R₁ ∪ R₂).card + 1 := by
          calc R'.card ≤ ((R₁ ∪ R₂) ∪ {x}).card := Finset.card_le_card hR'sub
            _ ≤ (R₁ ∪ R₂).card + ({x} : Finset M).card := Finset.card_union_le _ _
            _ = (R₁ ∪ R₂).card + 1 := by simp
        have hUle : (R₁ ∪ R₂).card ≤ R₁.card + R₂.card := Finset.card_union_le R₁ R₂
        omega
      rw [transferImbalance_le_iff_of_le v hsign]
      exact ⟨R₁', Finset.inter_subset_right, R₂', Finset.inter_subset_right, hcard',
        by rw [hU, hV]; exact hval⟩
    · have hle' : v A' ≤ v A'ᶜ := le_of_not_ge hsign
      rw [transferImbalance_symm, transferImbalance_le_iff_of_le v hle']
      by_cases hxA : x ∈ A
      · have hxAc' : x ∈ A'ᶜ := by
          simp [A', hxA]
        refine ⟨{x}, Finset.singleton_subset_iff.mpr hxAc', ∅, Finset.empty_subset A',
          by simp, ?_⟩
        have h1 : (A'ᶜ \ {x}) ∪ ∅ = Aᶜ := by
          ext y
          simp only [A', Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl,
            Finset.mem_symmDiff, Finset.mem_singleton, Finset.notMem_empty, or_false]
          by_cases hyx : y = x
          · subst hyx; simp [hxA]
          · simp [hyx]
        have h2 : (A' \ ∅) ∪ {x} = A := by
          ext y
          simp only [A', Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff,
            Finset.mem_singleton, Finset.notMem_empty, not_false_eq_true, and_true]
          by_cases hyx : y = x
          · subst hyx; simp [hxA]
          · simp [hyx]
        rw [h1, h2]
        exact hAcA
      · have hxA' : x ∈ A' := by
          simp [A', Finset.mem_symmDiff, hxA]
        refine ⟨∅, Finset.empty_subset A'ᶜ, {x}, Finset.singleton_subset_iff.mpr hxA',
          by simp, ?_⟩
        have h1 : (A'ᶜ \ ∅) ∪ {x} = Aᶜ := by
          ext y
          simp only [A', Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl,
            Finset.mem_symmDiff, Finset.mem_singleton, Finset.notMem_empty, not_false_eq_true,
            and_true]
          by_cases hyx : y = x
          · subst hyx; simp [hxA]
          · simp [hyx]
        have h2 : (A' \ {x}) ∪ ∅ = A := by
          ext y
          simp only [A', Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff,
            Finset.mem_singleton, Finset.notMem_empty, or_false]
          by_cases hyx : y = x
          · subst hyx; simp [hxA]
          · simp [hyx]
        rw [h1, h2]
        exact hAcA
  rcases le_total (v Sᶜ) (v S) with hle | hge
  · exact hmain S hle
  · have h1 := hmain Sᶜ (by simpa [compl_compl] using hge)
    rw [compl_compl, compl_symmDiff_singleton, compl_compl] at h1
    rw [transferImbalance_symm v S Sᶜ, transferImbalance_symm v (symmDiff S {x}) (symmDiff S {x})ᶜ,
      compl_symmDiff_singleton]
    exact h1

/-- **Lipschitz property of transfer-imbalance** (`lem:Lipschitz`, `main.tex:468-484`):
flipping a single item `x` between `S` and `Sᶜ` changes `T_v(S, Sᶜ)` by at most `1`. -/
theorem transferImbalance_lipschitz {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) (S : Finset M) (x : M) :
    |((transferImbalance v S Sᶜ : ℕ) : ℝ) -
      ((transferImbalance v (symmDiff S {x}) (symmDiff S {x})ᶜ : ℕ) : ℝ)| ≤ 1 := by
  have h1 : transferImbalance v (symmDiff S {x}) (symmDiff S {x})ᶜ ≤
      transferImbalance v S Sᶜ + 1 := transferImbalance_symmDiff_le_succ v S x
  have h2 : transferImbalance v S Sᶜ ≤
      transferImbalance v (symmDiff S {x}) (symmDiff S {x})ᶜ + 1 := by
    have h := transferImbalance_symmDiff_le_succ v (symmDiff S {x}) x
    rwa [symmDiff_symmDiff_cancel_right] at h
  have h1' : ((transferImbalance v (symmDiff S {x}) (symmDiff S {x})ᶜ : ℕ) : ℝ) ≤
      ((transferImbalance v S Sᶜ : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  have h2' : ((transferImbalance v S Sᶜ : ℕ) : ℝ) ≤
      ((transferImbalance v (symmDiff S {x}) (symmDiff S {x})ᶜ : ℕ) : ℝ) + 1 := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-! ### 3. Upper Bound for Consensus Halving (`cor:consensushalving`) -/

private noncomputable def signedTransferVal {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) (S : Finset M) : ℝ :=
  if v Sᶜ ≤ v S then (transferImbalance v S Sᶜ : ℝ) else -(transferImbalance v S Sᶜ : ℝ)

private theorem abs_sub_signedTransferVal_compl {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) (S : Finset M) :
    |signedTransferVal v S - signedTransferVal v Sᶜ| = 2 * (transferImbalance v S Sᶜ : ℝ) := by
  unfold signedTransferVal
  rw [compl_compl, transferImbalance_symm v Sᶜ S]
  by_cases h1 : v Sᶜ ≤ v S
  · by_cases h2 : v S ≤ v Sᶜ
    · have hEq : v S = v Sᶜ := le_antisymm h2 h1
      rw [ite_eq_left h1, ite_eq_left h2, transferImbalance_eq_zero_of_eq v hEq]
      simp
    · rw [ite_eq_left h1, ite_eq_right h2]
      have hnn : (0 : ℝ) ≤ (transferImbalance v S Sᶜ : ℝ) := Nat.cast_nonneg _
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
      ring
  · have h2 : v S ≤ v Sᶜ := le_of_not_ge h1
    rw [ite_eq_right h1, ite_eq_left h2]
    have hnn : (0 : ℝ) ≤ (transferImbalance v S Sᶜ : ℝ) := Nat.cast_nonneg _
    rw [show -((transferImbalance v S Sᶜ : ℕ) : ℝ) - (transferImbalance v S Sᶜ : ℝ) =
      -(2 * (transferImbalance v S Sᶜ : ℝ)) by ring, abs_neg, abs_of_nonneg (by linarith)]

private theorem transferImbalance_le_one_of_sign_flip {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) {S : Finset M} {x : M}
    (h1 : v Sᶜ ≤ v S) (h2 : v (symmDiff S {x}) ≤ v (symmDiff S {x})ᶜ) :
    transferImbalance v S Sᶜ ≤ 1 := by
  rw [transferImbalance_le_iff_of_le v h1]
  by_cases hxS : x ∈ S
  · refine ⟨{x}, Finset.singleton_subset_iff.mpr hxS, ∅, Finset.empty_subset Sᶜ, by simp, ?_⟩
    have hA : (S \ {x}) ∪ ∅ = symmDiff S {x} := by
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty,
        or_false, Finset.mem_symmDiff]
      by_cases hyx : y = x
      · subst hyx; simp [hxS]
      · simp [hyx]
    have hB : (Sᶜ \ ∅) ∪ {x} = (symmDiff S {x})ᶜ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton,
        Finset.notMem_empty, not_false_eq_true, and_true, Finset.mem_symmDiff]
      by_cases hyx : y = x
      · subst hyx; simp [hxS]
      · simp [hyx]
    rwa [hA, hB]
  · have hxSc : x ∈ Sᶜ := Finset.mem_compl.mpr hxS
    refine ⟨∅, Finset.empty_subset S, {x}, Finset.singleton_subset_iff.mpr hxSc, by simp, ?_⟩
    have hA : (S \ ∅) ∪ {x} = symmDiff S {x} := by
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty,
        not_false_eq_true, and_true, Finset.mem_symmDiff]
      by_cases hyx : y = x
      · subst hyx; simp [hxS]
      · simp [hyx]
    have hB : (Sᶜ \ {x}) ∪ ∅ = (symmDiff S {x})ᶜ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton,
        Finset.notMem_empty, or_false, Finset.mem_symmDiff]
      by_cases hyx : y = x
      · subst hyx; simp [hxS]
      · simp [hyx]
    rwa [hA, hB]

private theorem hasBoundedMarginals_signedTransferVal {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) :
    HasBoundedMarginals (signedTransferVal v) 2 := by
  intro S x
  by_cases hxS : x ∈ S
  · rw [Finset.insert_eq_of_mem hxS, sub_self, abs_zero]; norm_num
  · have hins : insert x S = symmDiff S {x} := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | hyS)
        · exact Or.inr ⟨rfl, hxS⟩
        · exact Or.inl ⟨hyS, fun h ↦ hxS (h ▸ hyS)⟩
      · rintro (⟨hyS, _⟩ | ⟨rfl, _⟩)
        · exact Or.inr hyS
        · exact Or.inl rfl
    rw [hins]
    set S' := symmDiff S {x}
    have hlip := transferImbalance_lipschitz v S x
    unfold signedTransferVal
    by_cases h1 : v Sᶜ ≤ v S
    · by_cases h2 : v S'ᶜ ≤ v S'
      · rw [ite_eq_left h1, ite_eq_left h2, abs_sub_comm]
        linarith
      · rw [ite_eq_left h1, ite_eq_right h2]
        have hle2 : v S' ≤ v S'ᶜ := le_of_not_ge h2
        have hT1 : transferImbalance v S Sᶜ ≤ 1 :=
          transferImbalance_le_one_of_sign_flip v h1 hle2
        have hT2 : transferImbalance v S' S'ᶜ ≤ 1 := by
          have h := transferImbalance_le_one_of_sign_flip v (S := S'ᶜ) (x := x)
            (by simpa [compl_compl] using hle2)
            (by
              rw [← compl_symmDiff_singleton, symmDiff_symmDiff_cancel_right, compl_compl]
              exact h1)
          rw [compl_compl, transferImbalance_symm] at h
          exact h
        have hT1' : (transferImbalance v S Sᶜ : ℝ) ≤ 1 := by exact_mod_cast hT1
        have hT2' : (transferImbalance v S' S'ᶜ : ℝ) ≤ 1 := by exact_mod_cast hT2
        have hnn1 : (0 : ℝ) ≤ (transferImbalance v S Sᶜ : ℝ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℝ) ≤ (transferImbalance v S' S'ᶜ : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
    · have hle1 : v S ≤ v Sᶜ := le_of_not_ge h1
      by_cases h2 : v S'ᶜ ≤ v S'
      · rw [ite_eq_right h1, ite_eq_left h2]
        have hT2 : transferImbalance v S' S'ᶜ ≤ 1 :=
          transferImbalance_le_one_of_sign_flip v (S := S') (x := x) h2
            (by rwa [symmDiff_symmDiff_cancel_right])
        have hT1 : transferImbalance v S Sᶜ ≤ 1 := by
          have h := transferImbalance_le_one_of_sign_flip v (S := Sᶜ) (x := x)
            (by simpa [compl_compl] using hle1)
            (by
              rw [← compl_symmDiff_singleton, compl_compl]
              exact h2)
          rw [compl_compl, transferImbalance_symm] at h
          exact h
        have hT1' : (transferImbalance v S Sᶜ : ℝ) ≤ 1 := by exact_mod_cast hT1
        have hT2' : (transferImbalance v S' S'ᶜ : ℝ) ≤ 1 := by exact_mod_cast hT2
        have hnn1 : (0 : ℝ) ≤ (transferImbalance v S Sᶜ : ℝ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℝ) ≤ (transferImbalance v S' S'ᶜ : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
      · rw [ite_eq_right h1, ite_eq_right h2, neg_sub_neg]
        linarith

/-- **Consensus halving upper bound for arbitrary non-additive valuations**
(`cor:consensushalving`, `main.tex:106-108, 464, 488-504`): for any collection of `n` valuations
(without bounded-marginal or monotonicity assumptions), the `2`-color transfer-discrepancy is at
most `4 * √(n * log(2 * n))`. -/
theorem consensus_halving_transfer_discrepancy {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} (V : Fin n → Valuation M) :
    (transferDiscrepancy (by norm_num : 0 < 2) V : ℝ) ≤
      4 * Real.sqrt ((n : ℝ) * Real.log ((2 * n : ℕ) : ℝ)) := by
  let V' : Fin n → Valuation M := fun i ↦ signedTransferVal (V i)
  have hV' : ∀ i : Fin n, HasBoundedMarginals (V' i) 2 := fun i ↦
    hasBoundedMarginals_signedTransferVal (V i)
  have hpp2 : IsPrimePow 2 := Nat.Prime.isPrimePow Nat.prime_two
  have hdisc := nonadditive_discrepancy_scaled hpp2 (by norm_num : (0 : ℝ) ≤ 2) V' hV'
  obtain ⟨χ, hχ⟩ := (discrepancy_le_iff hpp2.pos V').mp hdisc
  have hcd_le : (transferDiscrepancy (by norm_num : 0 < 2) V : ℝ) ≤
      (coloringTransferDiscrepancy V χ : ℝ) := by
    exact_mod_cast transferDiscrepancy_le_coloringTransferDiscrepancy (by norm_num : 0 < 2) V χ
  refine le_trans hcd_le ?_
  set B : ℝ := 4 * Real.sqrt ((n : ℝ) * Real.log ((2 * n : ℕ) : ℝ))
  have hB_nn : 0 ≤ B := by positivity
  have hnat_le : coloringTransferDiscrepancy V χ ≤ Nat.floor B := by
    rw [coloringTransferDiscrepancy_le_iff]
    intro i ℓ ℓ'
    rw [Nat.le_floor_iff hB_nn]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
      fin_cases x
      · left; rfl
      · right; rfl
    have h01 : colorClass χ 1 = (colorClass χ 0)ᶜ := by
      ext j
      simp only [mem_colorClass, Finset.mem_compl]
      rcases hfin2 (χ j) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hbound01 : (transferImbalance (V i) (colorClass χ 0) (colorClass χ 1) : ℝ) ≤ B := by
      have h1 := le_trans (abs_sub_le_coloringDiscrepancy V' χ i 0 1) hχ
      rw [show V' i (colorClass χ 0) = signedTransferVal (V i) (colorClass χ 0) from rfl,
        show V' i (colorClass χ 1) = signedTransferVal (V i) (colorClass χ 0)ᶜ by rw [h01],
        abs_sub_signedTransferVal_compl, ← h01] at h1
      have hcomm : (n * 2 : ℕ) = 2 * n := mul_comm n 2
      rw [hcomm] at h1
      dsimp only [B]
      linarith
    have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by
      fin_cases ℓ
      · left; rfl
      · right; rfl
    have hℓ'_cases : ℓ' = 0 ∨ ℓ' = 1 := by
      fin_cases ℓ'
      · left; rfl
      · right; rfl
    rcases hℓ_cases with rfl | rfl <;> rcases hℓ'_cases with rfl | rfl
    · rw [transferImbalance_eq_zero_of_eq _ rfl]; simpa using hB_nn
    · exact hbound01
    · rw [transferImbalance_symm]; exact hbound01
    · rw [transferImbalance_eq_zero_of_eq _ rfl]; simpa using hB_nn
  exact le_trans (Nat.cast_le.mpr hnat_le) (Nat.floor_le hB_nn)

end Papers.arxiv_2509_16802
