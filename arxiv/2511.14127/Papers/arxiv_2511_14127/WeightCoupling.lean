module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14127.Defs
public import Papers.arxiv_2511_14127.Hypergraph

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Permutation Weight Coupling (Appendix C.1, Claim 5)

This module formalizes Claim 5 of the proof of Lemma 3.5 (`clm:lem:dyadic_weight_after_cond_5`)
and the `2^|S|` restriction-to-full-distribution transfer lemma, unconditionally under standard
Lean axioms.

## Main results

- `dyadic_weight_after_cond_claim5`: random-permutation coupling interpolation lower-bounding the
  annulus probability `Pr[|weight(g(x))/n - a/2^d| ∈ [8^(-d), 4^(-d)]]` in terms of the tail
  probability `Pr[|weight(g(x))/n - a/2^d| > 4^(-d)]`.
- `toOuterMeasure_restrictFuncSub_le`: probability transfer from `restrictFuncSub f S ρ` to `f`.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-- Helper: flipping a single input coordinate `j` changes `weight (g x)` by at most
`(depOutputs g j).card`. -/
private theorem abs_weight_update_sub_le {m n : ℕ} (g : BitString m → BitString n)
    (x : BitString m) (j : Fin m) (b : Bool) :
    |(weight (g (Function.update x j b)) : ℝ) - (weight (g x) : ℝ)| ≤
      ((depOutputs g j).card : ℝ) := by
  classical
  have hrew : (weight (g (Function.update x j b)) : ℝ) - (weight (g x) : ℝ) =
      ∑ i ∈ depOutputs g j,
        (((g (Function.update x j b) i).toNat : ℝ) - ((g x i).toNat : ℝ)) := by
    rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
    push_cast
    rw [← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    have hEq : g (Function.update x j b) i = g x i := by
      refine eq_of_eq_on_depInputs g (fun k hk => ?_)
      have hkj : k ≠ j := fun h =>
        hi ((mem_depInputs_iff_mem_depOutputs g i j).mp (h ▸ hk))
      exact Function.update_of_ne hkj b x
    simp [hEq]
  rw [hrew]
  calc
    |∑ i ∈ depOutputs g j, (((g (Function.update x j b) i).toNat : ℝ) - ((g x i).toNat : ℝ))|
        ≤ ∑ i ∈ depOutputs g j,
            |(((g (Function.update x j b) i).toNat : ℝ) - ((g x i).toNat : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ depOutputs g j, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          cases g (Function.update x j b) i <;> cases g x i <;> norm_num
    _ = ((depOutputs g j).card : ℝ) := by simp

/-- Expectation of `f (π s)` over a uniform random permutation `π : Equiv.Perm (Fin m')`. -/
private theorem perm_expect_apply {m' : ℕ} (hm' : 1 ≤ m') (f : Fin m' → ℝ) (s : Fin m') :
    (𝔼 π : Equiv.Perm (Fin m'), f (π s)) = (∑ j : Fin m', f j) / (m' : ℝ) := by
  classical
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
  have hsymm : ∀ j₁ j₂ : Fin m',
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π s = j₁)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π s = j₂)).card := by
    intro j₁ j₂
    refine Finset.card_bij (fun π _ => Equiv.swap j₁ j₂ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simp [Equiv.Perm.mul_apply, hπ]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π hπ
      refine ⟨Equiv.swap j₁ j₂ * π, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simp [Equiv.Perm.mul_apply, hπ]
  have hcard_eq : ∀ j : Fin m',
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π s = j)).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin m')) : ℝ) / (m' : ℝ) := by
    intro j
    have htot : ∑ j' : Fin m',
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π s = j')).card =
        Fintype.card (Equiv.Perm (Fin m')) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π; simp
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hconst : ∑ j' : Fin m',
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π s = j')).card =
        m' * (Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π s = j)).card := by
      rw [Finset.sum_congr rfl (fun j' _ => hsymm j' j), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hEq : (m' : ℝ) *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π s = j)).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin m')) : ℝ) := by
      exact_mod_cast (hconst.symm.trans htot)
    exact eq_div_of_mul_eq hm'_pos.ne' (by linarith)
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
    ← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin m') => π s)
      (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ j : Fin m',
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π s = j), f (π s) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π s = j)).card : ℝ) * f j := by
    intro j
    rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]),
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [hfib, hcard_eq, ← Finset.mul_sum]
  have hcardP : (Fintype.card (Equiv.Perm (Fin m')) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Negative correlation of distinct coordinates under a uniform random permutation:
for `s₁ ≠ s₂` and `2 ≤ m'`, `𝔼 π, f (π s₁) * f (π s₂) ≤ ((∑ j, f j) / m')^2`. -/
private theorem perm_expect_pair_le {m' : ℕ} (hm' : 2 ≤ m') (f : Fin m' → ℝ)
    {s₁ s₂ : Fin m'} (hs12 : s₁ ≠ s₂) :
    (𝔼 π : Equiv.Perm (Fin m'), f (π s₁) * f (π s₂)) ≤ ((∑ j : Fin m', f j) / (m' : ℝ)) ^ 2 := by
  classical
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m' - 1 by omega)
  let pairs : Finset (Fin m' × Fin m') := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hsymm2 : ∀ p₁ p₂ : Fin m' × Fin m', p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m') => (π s₁, π s₂) = p₁)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m') => (π s₁, π s₂) = p₂)).card := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2
    let τ₁ : Equiv.Perm (Fin m') := Equiv.swap a₁ a₂
    let τ : Equiv.Perm (Fin m') := Equiv.swap (τ₁ b₁) b₂ * τ₁
    have hτa : τ a₁ = a₂ := by
      have h1' : τ₁ a₁ = a₂ := Equiv.swap_apply_left a₁ a₂
      have h2' : τ₁ b₁ ≠ a₂ := fun h => h1 (τ₁.injective (h1'.trans h.symm))
      have h2_ne : a₂ ≠ b₂ := h2
      simp [τ, Equiv.Perm.mul_apply, h1', Equiv.swap_apply_of_ne_of_ne h2'.symm h2_ne]
    have hτb : τ b₁ = b₂ := by simp [τ, Equiv.Perm.mul_apply]
    refine Finset.card_bij (fun π _ => τ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hπ ⊢
      exact ⟨by simp [Equiv.Perm.mul_apply, hπ.1, hτa],
        by simp [Equiv.Perm.mul_apply, hπ.2, hτb]⟩
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π hπ
      refine ⟨τ⁻¹ * π, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hπ ⊢
      exact ⟨by rw [Equiv.Perm.mul_apply, hπ.1, ← hτa, ← Equiv.Perm.mul_apply,
          inv_mul_cancel, Equiv.Perm.one_apply],
        by rw [Equiv.Perm.mul_apply, hπ.2, ← hτb, ← Equiv.Perm.mul_apply,
          inv_mul_cancel, Equiv.Perm.one_apply]⟩
  have hpairs_card : pairs.card = m' * (m' - 1) := by
    have h1 : pairs.card + m' = m' * m' := by
      have hdisj : Disjoint pairs
          (Finset.univ.filter (fun p : Fin m' × Fin m' => p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : pairs ∪ Finset.univ.filter (fun p : Fin m' × Fin m' => p.1 = p.2) =
          Finset.univ := by
        ext p; by_cases h : p.1 = p.2 <;> simp [pairs, h]
      have hdiag : (Finset.univ.filter (fun p : Fin m' × Fin m' => p.1 = p.2)).card = m' := by
        have hbij : (Finset.univ.filter (fun p : Fin m' × Fin m' => p.1 = p.2)).card =
            Fintype.card (Fin m') := by
          refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ h
            exact Prod.ext h
              (by rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h])
          · intro i _; exact ⟨(i, i), by simp, rfl⟩
        simpa using hbij
      calc
        pairs.card + m'
            = pairs.card + (Finset.univ.filter (fun p : Fin m' × Fin m' => p.1 = p.2)).card := by
                rw [hdiag]
        _ = (pairs ∪ Finset.univ.filter (fun p : Fin m' × Fin m' => p.1 = p.2)).card :=
                (Finset.card_union_of_disjoint hdisj).symm
        _ = m' * m' := by rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have h2 : m' * (m' - 1) + m' = m' * m' := by
      calc
        m' * (m' - 1) + m' = m' * ((m' - 1) + 1) := by ring
        _ = m' * m' := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hcard_eq2 : ∀ p ∈ pairs,
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => (π s₁, π s₂) = p)).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin m')) : ℝ) / ((m' : ℝ) * ((m' - 1 : ℕ) : ℝ)) := by
    intro p hp
    have htot : ∑ q ∈ pairs,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m') => (π s₁, π s₂) = q)).card =
        Fintype.card (Equiv.Perm (Fin m')) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          pairs]
        exact ⟨(π s₁, π s₂), fun h => hs12 (π.injective h), rfl⟩
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hconst : ∑ q ∈ pairs,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m') => (π s₁, π s₂) = q)).card =
        pairs.card * (Finset.univ.filter (fun π : Equiv.Perm (Fin m') =>
          (π s₁, π s₂) = p)).card := by
      rw [Finset.sum_congr rfl (fun q hq => hsymm2 q p (Finset.mem_filter.mp hq).2
        (Finset.mem_filter.mp hp).2), Finset.sum_const, smul_eq_mul]
    have hEq : ((m' : ℝ) * ((m' - 1 : ℕ) : ℝ)) *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => (π s₁, π s₂) = p)).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin m')) : ℝ) := by
      have := hconst.symm.trans htot
      rw [hpairs_card] at this
      exact_mod_cast this
    exact eq_div_of_mul_eq (by positivity) (by linarith)
  have hpair_val : (𝔼 π : Equiv.Perm (Fin m'), f (π s₁) * f (π s₂)) =
      ((∑ j : Fin m', f j) ^ 2 - ∑ j : Fin m', f j ^ 2) /
        ((m' : ℝ) * ((m' - 1 : ℕ) : ℝ)) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun π : Equiv.Perm (Fin m') => (π s₁, π s₂))
        (t := pairs) (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hs12 (π.injective h)⟩)]
    have hfib : ∀ p ∈ pairs,
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m') => (π s₁, π s₂) = p),
          f (π s₁) * f (π s₂) =
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => (π s₁, π s₂) = p)).card : ℝ) *
          (f p.1 * f p.2) := by
      intro p _
      have hcongr : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m') => (π s₁, π s₂) = p),
          f (π s₁) * f (π s₂) = f p.1 * f p.2 := fun π hπ => by
        have h := (Finset.mem_filter.mp hπ).2
        rw [Prod.mk.injEq] at h; rw [h.1, h.2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hfib,
      Finset.sum_congr rfl (fun p hp => by rw [hcard_eq2 p hp])]
    have hsum_pairs : ∑ p ∈ pairs, f p.1 * f p.2 =
        (∑ j : Fin m', f j) ^ 2 - ∑ j : Fin m', f j ^ 2 := by
      have htot : (∑ j : Fin m', f j) ^ 2 = ∑ p : Fin m' × Fin m', f p.1 * f p.2 := by
        rw [sq, Finset.sum_mul, Fintype.sum_prod_type]
        congr 1; ext j₁; rw [Finset.mul_sum]
      rw [htot, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin m' × Fin m' => p.1 ≠ p.2)]
      have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin m' × Fin m' => ¬p.1 ≠ p.2),
          f p.1 * f p.2 = ∑ j : Fin m', f j ^ 2 := by
        refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h
          have e1 : p₁.1 = p₁.2 := not_not.mp (Finset.mem_filter.mp hp₁).2
          have e2 : p₂.1 = p₂.2 := not_not.mp (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h (e1.symm.trans (h.trans e2))
        · intro j _; exact ⟨(j, j), by simp, rfl⟩
        · intro p hp
          have e : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
          rw [e, sq]
      rw [hdiag]; simp only [pairs]; ring
    rw [← Finset.mul_sum, hsum_pairs]
    have hcardP : (Fintype.card (Equiv.Perm (Fin m')) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hpair_val]
  have hcs : (∑ j : Fin m', f j) ^ 2 ≤ (m' : ℝ) * ∑ j : Fin m', f j ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m' => (1 : ℝ)) f
  have hcast : ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ m' by omega)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), hcast]
  nlinarith

/-- Chebyshev bound on the degree sum of a single block under a uniform random permutation. -/
private theorem perm_block_tail {m' n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hm' : 2 ^ (10 * d) ≤ m') {g : BitString m' → BitString n} (hg : IsLocal d g)
    (hdeg : ∀ j : Fin m', ((depOutputs g j).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (100 * d))
    (B : Finset (Fin m')) (hBL : B.card ≤ m' / 2 ^ (10 * d)) :
    ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure
      {π | (n : ℝ) / (2 : ℝ) ^ (6 * d) <
        ∑ s ∈ B, ((depOutputs g (π s)).card : ℝ)}).toReal ≤
    4 * (d : ℝ) * ((m' / 2 ^ (10 * d) : ℕ) : ℝ) / ((2 : ℝ) ^ (88 * d) * (m' : ℝ)) := by
  classical
  set L : ℕ := m' / 2 ^ (10 * d)
  have hm'_ge2 : 2 ≤ m' := le_trans
    (le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))) hm'
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_le : (L : ℝ) ≤ (m' : ℝ) / (2 : ℝ) ^ (10 * d) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self m' (2 ^ (10 * d))
  let deg : Fin m' → ℝ := fun j => ((depOutputs g j).card : ℝ)
  let S : Equiv.Perm (Fin m') → ℝ := fun π => ∑ s ∈ B, deg (π s)
  let μS : ℝ := 𝔼 π : Equiv.Perm (Fin m'), S π
  have hμS_eq : μS = (B.card : ℝ) * ((∑ j : Fin m', deg j) / (m' : ℝ)) := by
    simp only [μS, S]
    rw [Finset.expect_sum_comm]
    simp_rw [perm_expect_apply (by omega) deg]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_deg_le : ∑ j : Fin m', deg j ≤ (d : ℝ) * (n : ℝ) := by
    simp only [deg]; exact_mod_cast sum_card_depOutputs_le hg
  have hBLr : (B.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hBL
  have hμS_le : μS ≤ (d : ℝ) * (n : ℝ) / (2 : ℝ) ^ (10 * d) := by
    rw [hμS_eq]
    have h1 : (B.card : ℝ) ≤ (m' : ℝ) / (2 : ℝ) ^ (10 * d) := le_trans hBLr hL_le
    calc
      (B.card : ℝ) * ((∑ j : Fin m', deg j) / (m' : ℝ))
          ≤ ((m' : ℝ) / (2 : ℝ) ^ (10 * d)) * (((d : ℝ) * (n : ℝ)) / (m' : ℝ)) :=
            mul_le_mul h1 (div_le_div_of_nonneg_right hsum_deg_le hm'_pos.le)
              (div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hm'_pos.le)
              (by positivity)
      _ = (d : ℝ) * (n : ℝ) / (2 : ℝ) ^ (10 * d) := by field_simp
  have hvarS : 𝔼 π : Equiv.Perm (Fin m'), (S π - μS) ^ 2 ≤
      (L : ℝ) / (m' : ℝ) * ((n : ℝ) / (2 : ℝ) ^ (100 * d)) * ((d : ℝ) * (n : ℝ)) := by
    have hvar_eq : (𝔼 π : Equiv.Perm (Fin m'), (S π - μS) ^ 2) =
        (𝔼 π : Equiv.Perm (Fin m'), S π ^ 2) - μS ^ 2 := by
      have h1 : ∀ π, (S π - μS) ^ 2 = S π ^ 2 - 2 * μS * S π + μS ^ 2 := fun π => by ring
      simp_rw [h1]
      rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
        Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
      simp only [μS]; ring
    rw [hvar_eq]
    have hS2 : (𝔼 π : Equiv.Perm (Fin m'), S π ^ 2) =
        ∑ s₁ ∈ B, ∑ s₂ ∈ B, 𝔼 π : Equiv.Perm (Fin m'), deg (π s₁) * deg (π s₂) := by
      have h1 : ∀ π, S π ^ 2 = ∑ s₁ ∈ B, ∑ s₂ ∈ B, deg (π s₁) * deg (π s₂) := fun π => by
        simp only [S, sq, Finset.sum_mul]; congr 1; ext s₁; rw [Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.expect_sum_comm]
      congr 1; ext s₁; exact Finset.expect_sum_comm _ _ _
    have hdiag_exp : ∀ s : Fin m',
        (𝔼 π : Equiv.Perm (Fin m'), deg (π s) * deg (π s)) =
        (∑ j : Fin m', deg j ^ 2) / (m' : ℝ) := by
      intro s
      simp_rw [← sq]
      exact perm_expect_apply (by omega) (fun j => deg j ^ 2) s
    have hS2_le : (𝔼 π : Equiv.Perm (Fin m'), S π ^ 2) ≤
        (B.card : ℝ) * ((∑ j : Fin m', deg j ^ 2) / (m' : ℝ)) + μS ^ 2 := by
      rw [hS2]
      have hsplit : ∀ s₁ ∈ B,
          (∑ s₂ ∈ B, 𝔼 π : Equiv.Perm (Fin m'), deg (π s₁) * deg (π s₂)) ≤
          (∑ j : Fin m', deg j ^ 2) / (m' : ℝ) +
            (B.card : ℝ) * ((∑ j : Fin m', deg j) / (m' : ℝ)) ^ 2 := by
        intro s₁ hs₁
        rw [← Finset.add_sum_erase _ _ hs₁, hdiag_exp s₁]
        refine add_le_add le_rfl ?_
        calc
          ∑ s₂ ∈ B.erase s₁, 𝔼 π : Equiv.Perm (Fin m'), deg (π s₁) * deg (π s₂)
              ≤ ∑ _s₂ ∈ B.erase s₁, ((∑ j : Fin m', deg j) / (m' : ℝ)) ^ 2 :=
                Finset.sum_le_sum (fun s₂ hs₂ =>
                  perm_expect_pair_le hm'_ge2 deg (Finset.mem_erase.mp hs₂).1.symm)
          _ = ((B.erase s₁).card : ℝ) * ((∑ j : Fin m', deg j) / (m' : ℝ)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (B.card : ℝ) * ((∑ j : Fin m', deg j) / (m' : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (by exact_mod_cast Finset.card_le_card (Finset.erase_subset s₁ B))
                  (sq_nonneg _)
      calc
        ∑ s₁ ∈ B, ∑ s₂ ∈ B, 𝔼 π : Equiv.Perm (Fin m'), deg (π s₁) * deg (π s₂)
            ≤ ∑ _s₁ ∈ B, ((∑ j : Fin m', deg j ^ 2) / (m' : ℝ) +
                (B.card : ℝ) * ((∑ j : Fin m', deg j) / (m' : ℝ)) ^ 2) :=
              Finset.sum_le_sum hsplit
        _ = (B.card : ℝ) * ((∑ j : Fin m', deg j ^ 2) / (m' : ℝ)) + μS ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, hμS_eq]; ring
    have hsum_sq : ∑ j : Fin m', deg j ^ 2 ≤
        ((n : ℝ) / (2 : ℝ) ^ (100 * d)) * ((d : ℝ) * (n : ℝ)) := by
      calc
        ∑ j : Fin m', deg j ^ 2
            ≤ ∑ j : Fin m', ((n : ℝ) / (2 : ℝ) ^ (100 * d)) * deg j := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hdeg j) (Nat.cast_nonneg _)
        _ = ((n : ℝ) / (2 : ℝ) ^ (100 * d)) * ∑ j : Fin m', deg j := by rw [← Finset.mul_sum]
        _ ≤ ((n : ℝ) / (2 : ℝ) ^ (100 * d)) * ((d : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_deg_le (by positivity)
    calc
      (𝔼 π : Equiv.Perm (Fin m'), S π ^ 2) - μS ^ 2
          ≤ (B.card : ℝ) * ((∑ j : Fin m', deg j ^ 2) / (m' : ℝ)) := by linarith
      _ ≤ (L : ℝ) * ((((n : ℝ) / (2 : ℝ) ^ (100 * d)) * ((d : ℝ) * (n : ℝ))) / (m' : ℝ)) :=
            mul_le_mul hBLr (div_le_div_of_nonneg_right hsum_sq hm'_pos.le)
              (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hm'_pos.le)
              (Nat.cast_nonneg _)
      _ = (L : ℝ) / (m' : ℝ) * ((n : ℝ) / (2 : ℝ) ^ (100 * d)) * ((d : ℝ) * (n : ℝ)) := by ring
  have hgap : (n : ℝ) / (2 : ℝ) ^ (6 * d + 1) ≤ (n : ℝ) / (2 : ℝ) ^ (6 * d) - μS := by
    have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ (4 * d - 1) := by
      have h1 : d ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le
      exact_mod_cast le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hμ_half : μS ≤ (n : ℝ) / (2 : ℝ) ^ (6 * d + 1) := by
      refine le_trans hμS_le ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (2 : ℝ) ^ (10 * d) = (2 : ℝ) ^ (6 * d + 1) * (2 : ℝ) ^ (4 * d - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hmul := mul_le_mul_of_nonneg_right hd_le
        (by positivity : (0 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (6 * d + 1))
      linarith
    have hpow2 : (2 : ℝ) ^ (6 * d + 1) = 2 * (2 : ℝ) ^ (6 * d) := by rw [pow_succ, mul_comm]
    have hsplit : (n : ℝ) / (2 : ℝ) ^ (6 * d) =
        (n : ℝ) / (2 : ℝ) ^ (6 * d + 1) + (n : ℝ) / (2 : ℝ) ^ (6 * d + 1) := by
      rw [hpow2]; ring
    linarith
  have hmarkov : ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure
      {π | (n : ℝ) / (2 : ℝ) ^ (6 * d) < S π}).toReal *
      ((n : ℝ) / (2 : ℝ) ^ (6 * d + 1)) ^ 2 ≤
      𝔼 π : Equiv.Perm (Fin m'), (S π - μS) ^ 2 := by
    rw [toOuterMeasure_uniformOfFintype_toReal, Finset.expect_eq_sum_div_card, Finset.card_univ,
      Finset.card_filter]
    push_cast
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Finset.sum_le_sum (fun π _ => ?_)
    by_cases h : π ∈ ({π | (n : ℝ) / (2 : ℝ) ^ (6 * d) < S π} : Set (Equiv.Perm (Fin m')))
    · simp only [h, ↓reduceIte, one_mul]
      have hgt : (n : ℝ) / (2 : ℝ) ^ (6 * d) < S π := h
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · simp only [h, ↓reduceIte, zero_mul]
      exact sq_nonneg _
  have hle := le_trans hmarkov hvarS
  have hden_pos : (0 : ℝ) < ((n : ℝ) / (2 : ℝ) ^ (6 * d + 1)) ^ 2 := by positivity
  have hdiv := (le_div_iff₀ hden_pos).mpr hle
  refine le_trans hdiv (le_of_eq ?_)
  have hpow : ((2 : ℝ) ^ (6 * d + 1)) ^ 2 / (2 : ℝ) ^ (100 * d) = 4 / (2 : ℝ) ^ (88 * d) := by
    rw [pow_succ (2 : ℝ) (6 * d), mul_pow, ← pow_mul, show (2 : ℝ) ^ (100 * d) =
      (2 : ℝ) ^ (6 * d * 2) * (2 : ℝ) ^ (88 * d) by rw [← pow_add]; congr 1; omega]
    field_simp; ring
  have hrew : (L : ℝ) / (m' : ℝ) * ((n : ℝ) / (2 : ℝ) ^ (100 * d)) * ((d : ℝ) * (n : ℝ)) /
      ((n : ℝ) / (2 : ℝ) ^ (6 * d + 1)) ^ 2 =
      ((2 : ℝ) ^ (6 * d + 1)) ^ 2 / (2 : ℝ) ^ (100 * d) *
        ((d : ℝ) * (L : ℝ) / (m' : ℝ)) := by field_simp
  rw [hrew, hpow]; ring

/-- Union bound over all blocks: with probability at least `7/8`, every block has total output
degree at most `n / 2^(6 d)`. -/
private theorem perm_good_prob {m' n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {g : BitString m' → BitString n} (hg : IsLocal d g)
    (hdeg : ∀ j : Fin m', ((depOutputs g j).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (100 * d)) :
    let L : ℕ := m' / 2 ^ (10 * d)
    let K : ℕ := if L = 0 then 0 else (m' + L - 1) / L
    let block : ℕ → Finset (Fin m') := fun i =>
      Finset.univ.filter (fun s : Fin m' => i * L ≤ s.1 ∧ s.1 < (i + 1) * L)
    (7 / 8 : ℝ) ≤ ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure
      {π | ∀ i < K, ∑ s ∈ block i, ((depOutputs g (π s)).card : ℝ) ≤
        (n : ℝ) / (2 : ℝ) ^ (6 * d)}).toReal := by
  classical
  intro L K block
  set Eπ : Set (Equiv.Perm (Fin m')) :=
    {π | ∀ i < K, ∑ s ∈ block i, ((depOutputs g (π s)).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (6 * d)}
  have hsum_perm : ∑ π : Equiv.Perm (Fin m'),
      (uniformOfFintype (Equiv.Perm (Fin m')) π).toReal = 1 := by
    have h := _root_.PMF.tsum_coe (uniformOfFintype (Equiv.Perm (Fin m')))
    rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
  by_cases hL0 : L = 0
  · have hK0 : K = 0 := by simp [K, hL0]
    have huniv : Eπ = Set.univ := by ext π; simp [Eπ, hK0]
    rw [huniv, toOuterMeasure_apply_toReal]
    simp only [Set.mem_univ, ↓reduceIte, hsum_perm]
    norm_num
  · have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have hm'_ge : 2 ^ (10 * d) ≤ m' := by
      by_contra hlt; push Not at hlt; exact hL0 (Nat.div_eq_of_lt hlt)
    have hK_le : (K : ℝ) ≤ 2 * (m' : ℝ) / (L : ℝ) := by
      simp only [K, hL0, ↓reduceIte]
      have h1 : (m' + L - 1) / L ≤ m' / L + 1 :=
        le_trans (Nat.div_le_div_right (Nat.sub_le _ 1)) (by rw [Nat.add_div_right _ hL_pos])
      have h2 : ((m' / L : ℕ) : ℝ) ≤ (m' : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self m' L
      have h3 : (1 : ℝ) ≤ (m' : ℝ) / (L : ℝ) := by
        rw [one_le_div (by positivity)]; exact_mod_cast Nat.div_le_self m' (2 ^ (10 * d))
      have h1r : (((m' + L - 1) / L : ℕ) : ℝ) ≤ ((m' / L : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have h2sum : 2 * (m' : ℝ) / (L : ℝ) = (m' : ℝ) / (L : ℝ) + (m' : ℝ) / (L : ℝ) := by ring
      linarith
    have hcomp_prob : ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure Eπᶜ).toReal ≤
        1 / 8 := by
      have hsub : Eπᶜ ⊆ ⋃ i ∈ Finset.range K,
          {π : Equiv.Perm (Fin m') | (n : ℝ) / (2 : ℝ) ^ (6 * d) <
            ∑ s ∈ block i, ((depOutputs g (π s)).card : ℝ)} := by
        intro π hπ
        simp only [Set.mem_compl_iff, Eπ, Set.mem_ofPred_eq, not_forall, not_le] at hπ
        obtain ⟨i, hiK, hgt⟩ := hπ
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hiK, hgt⟩
      have hmono := (uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure.mono hsub
      change (uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure Eπᶜ ≤
        (uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure _ at hmono
      have hbi := MeasureTheory.measure_biUnion_finset_le
        (μ := (uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure) (Finset.range K)
        (fun i => {π : Equiv.Perm (Fin m') | (n : ℝ) / (2 : ℝ) ^ (6 * d) <
          ∑ s ∈ block i, ((depOutputs g (π s)).card : ℝ)})
      have hle := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr (fun _ _ => toOuterMeasure_ne_top _ _)) (le_trans hmono hbi)
      rw [ENNReal.toReal_sum (fun _ _ => toOuterMeasure_ne_top _ _)] at hle
      have hblock_card : ∀ i : ℕ, (block i).card ≤ L := by
        intro i
        have hbij : (block i).card ≤ (Finset.Ico (i * L) ((i + 1) * L)).card := by
          have h1 : ((block i).image Fin.val).card = (block i).card :=
            Finset.card_image_of_injective _ Fin.val_injective
          rw [← h1]
          refine Finset.card_le_card (fun a ha => ?_)
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
          exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hs).2
        rw [Nat.card_Ico] at hbij
        have : (i + 1) * L - i * L = L := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
        omega
      calc
        ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure Eπᶜ).toReal
            ≤ ∑ i ∈ Finset.range K,
                ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure
                  {π | (n : ℝ) / (2 : ℝ) ^ (6 * d) <
                    ∑ s ∈ block i, ((depOutputs g (π s)).card : ℝ)}).toReal := hle
        _ ≤ ∑ _i ∈ Finset.range K,
              4 * (d : ℝ) * (L : ℝ) / ((2 : ℝ) ^ (88 * d) * (m' : ℝ)) :=
              Finset.sum_le_sum (fun i _ => perm_block_tail hd hn hm'_ge hg hdeg (block i)
                (hblock_card i))
        _ = (K : ℝ) * (4 * (d : ℝ) * (L : ℝ) / ((2 : ℝ) ^ (88 * d) * (m' : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * (m' : ℝ) / (L : ℝ)) *
              (4 * (d : ℝ) * (L : ℝ) / ((2 : ℝ) ^ (88 * d) * (m' : ℝ))) := by gcongr
        _ = 8 * (d : ℝ) / (2 : ℝ) ^ (88 * d) := by
              have hLne : (L : ℝ) ≠ 0 := by positivity
              have hm'_pos : 0 < m' := lt_of_lt_of_le (by positivity) hm'_ge
              have hm'ne : (m' : ℝ) ≠ 0 := by positivity
              field_simp; ring
        _ ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have h64 : 64 * d ≤ 2 ^ (88 * d) := by
                have h1 : 64 * d ≤ 2 ^ (d + 6) := by
                  have := Nat.mul_le_mul_left 64 (Nat.lt_two_pow_self (n := d)).le
                  simpa [pow_add, mul_comm] using this
                exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
              have h64r : (64 : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ (88 * d) := by exact_mod_cast h64
              linarith
    have hcompl_add : ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure Eπ).toReal +
        ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure Eπᶜ).toReal = 1 := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl (fun π _ => ?_)).trans hsum_perm
      by_cases h : π ∈ Eπ
      · simp only [h, Set.mem_compl_iff, not_true_eq_false, ↓reduceIte, add_zero]
      · simp only [h, Set.mem_compl_iff, not_false_eq_true, ↓reduceIte, zero_add]
    linarith

/-- Numeric annulus gap lower inequality: `1 / 8^d + 2 / 2^(6d) ≤ 1 / 6^d` for `d ≥ 1`. -/
private theorem annulus_gap_low {d : ℕ} (hd : 1 ≤ d) :
    1 / (8 : ℝ) ^ d + 2 / (2 : ℝ) ^ (6 * d) ≤ 1 / (6 : ℝ) ^ d := by
  have h68 : (1 / (6 : ℝ) ^ d) - (1 / (8 : ℝ) ^ d) =
      ((8 : ℝ) ^ d - (6 : ℝ) ^ d) / ((6 : ℝ) ^ d * (8 : ℝ) ^ d) := by field_simp
  have hnum : (2 : ℝ) * (6 : ℝ) ^ (d - 1) ≤ (8 : ℝ) ^ d - (6 : ℝ) ^ d := by
    have h1 : 8 ^ d ≥ 6 ^ d + 2 * 6 ^ (d - 1) := by
      have h8 : 8 ^ d = 8 * 8 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      have h6 : 6 ^ d = 6 * 6 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      have hle : 6 ^ (d - 1) ≤ 8 ^ (d - 1) := Nat.pow_le_pow_left (by norm_num) _
      omega
    have h2 : (6 : ℝ) ^ d + 2 * (6 : ℝ) ^ (d - 1) ≤ (8 : ℝ) ^ d := by exact_mod_cast h1
    linarith
  have hcmp : 2 / (2 : ℝ) ^ (6 * d) ≤
      (2 * (6 : ℝ) ^ (d - 1)) / ((6 : ℝ) ^ d * (8 : ℝ) ^ d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h86 : (6 : ℝ) ^ d * (8 : ℝ) ^ d ≤ (6 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (6 * d) := by
      have h6split : (6 : ℝ) ^ d = 6 * (6 : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      rw [h6split, mul_assoc]
      have h68' : (6 : ℝ) * (8 : ℝ) ^ d ≤ (2 : ℝ) ^ (6 * d) := by
        have hnat : 6 * 8 ^ d ≤ 2 ^ (6 * d) := by
          have h8pow : 8 ^ d = 2 ^ (3 * d) := by rw [show 8 = 2 ^ 3 by norm_num, ← pow_mul]
          rw [h8pow]
          have h6le : 6 * 2 ^ (3 * d) ≤ 8 * 2 ^ (3 * d) := Nat.mul_le_mul_right _ (by norm_num)
          have h2 : 8 * 2 ^ (3 * d) = 2 ^ (3 * d + 3) := by rw [pow_add]; ring
          exact le_trans h6le
            (by rw [h2]; exact Nat.pow_le_pow_right (by norm_num) (show 3 * d + 3 ≤ 6 * d by omega))
        exact_mod_cast hnat
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (d - 1)]
    linarith
  have h3 : (2 * (6 : ℝ) ^ (d - 1)) / ((6 : ℝ) ^ d * (8 : ℝ) ^ d) ≤
      ((8 : ℝ) ^ d - (6 : ℝ) ^ d) / ((6 : ℝ) ^ d * (8 : ℝ) ^ d) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  linarith

/-- Numeric annulus gap upper inequality: `1/6^d + 1/2^(100d) + 2/2^(6d) ≤ 1/4^d` for `d ≥ 1`. -/
private theorem annulus_gap_high {d : ℕ} (hd : 1 ≤ d) :
    1 / (6 : ℝ) ^ d + 1 / (2 : ℝ) ^ (100 * d) + 2 / (2 : ℝ) ^ (6 * d) ≤ 1 / (4 : ℝ) ^ d := by
  have h46 : 1 / (4 : ℝ) ^ d - 1 / (6 : ℝ) ^ d =
      ((6 : ℝ) ^ d - (4 : ℝ) ^ d) / ((4 : ℝ) ^ d * (6 : ℝ) ^ d) := by field_simp
  have hnum : (2 : ℝ) * (4 : ℝ) ^ (d - 1) ≤ (6 : ℝ) ^ d - (4 : ℝ) ^ d := by
    have h1 : 6 ^ d ≥ 4 ^ d + 2 * 4 ^ (d - 1) := by
      have h6 : 6 ^ d = 6 * 6 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      have h4 : 4 ^ d = 4 * 4 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      have hle : 4 ^ (d - 1) ≤ 6 ^ (d - 1) := Nat.pow_le_pow_left (by norm_num) _
      omega
    have h2 : (4 : ℝ) ^ d + 2 * (4 : ℝ) ^ (d - 1) ≤ (6 : ℝ) ^ d := by exact_mod_cast h1
    linarith
  have hsum_err : 1 / (2 : ℝ) ^ (100 * d) + 2 / (2 : ℝ) ^ (6 * d) ≤ 3 / (2 : ℝ) ^ (6 * d) := by
    have hle : (2 : ℝ) ^ (6 * d) ≤ (2 : ℝ) ^ (100 * d) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (6 * d)) hle
    have h2 : 1 / (2 : ℝ) ^ (6 * d) + 2 / (2 : ℝ) ^ (6 * d) = 3 / (2 : ℝ) ^ (6 * d) := by ring
    linarith
  have hcmp : 3 / (2 : ℝ) ^ (6 * d) ≤
      (2 * (4 : ℝ) ^ (d - 1)) / ((4 : ℝ) ^ d * (6 : ℝ) ^ d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h46_le : 3 * ((4 : ℝ) ^ d * (6 : ℝ) ^ d) ≤
        2 * (4 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (6 * d) := by
      have h4split : (4 : ℝ) ^ d = 4 * (4 : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      rw [h4split]
      have hnat : 6 * 6 ^ d ≤ 2 ^ (6 * d) := by
        have h6le : 6 ^ d ≤ 2 ^ (3 * d) := by
          calc
            6 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by norm_num) d
            _ = (2 ^ 3) ^ d := by norm_num
            _ = 2 ^ (3 * d) := by rw [← pow_mul]
        have h1 : 6 * 6 ^ d ≤ 8 * 2 ^ (3 * d) :=
          le_trans (Nat.mul_le_mul_left 6 h6le) (Nat.mul_le_mul_right _ (by norm_num))
        have h2 : 8 * 2 ^ (3 * d) = 2 ^ (3 * d + 3) := by rw [pow_add]; ring
        exact le_trans h1
          (by rw [h2]; exact Nat.pow_le_pow_right (by norm_num) (show 3 * d + 3 ≤ 6 * d by omega))
      have hreal : 6 * (6 : ℝ) ^ d ≤ (2 : ℝ) ^ (6 * d) := by exact_mod_cast hnat
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (d - 1)]
    linarith
  have h3 : (2 * (4 : ℝ) ^ (d - 1)) / ((4 : ℝ) ^ d * (6 : ℝ) ^ d) ≤
      ((6 : ℝ) ^ d - (4 : ℝ) ^ d) / ((4 : ℝ) ^ d * (6 : ℝ) ^ d) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  linarith

/-- Path interpolation along permutation `π`: replace the first `t` coordinates of `x` (in order
`π`) by those of `z`. -/
private def permPath {m' : ℕ} (x z : BitString m') (π : Equiv.Perm (Fin m'))
    (t : Fin (m' + 1)) : BitString m' :=
  fun j => if (π.symm j).1 < t.1 then z j else x j

/-- For any `(x, z, π)` with `x ∈ Ex`, `z ∈ Ez`, and good `π`, at least `L + 1` steps of
`permPath x z π` lie in the annulus `Eann`. -/
private theorem permPath_annulus_count {m' n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {g : BitString m' → BitString n}
    (hdeg : ∀ j : Fin m', ((depOutputs g j).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (100 * d))
    (a : Fin (2 ^ d + 1)) (x z : BitString m') (π : Equiv.Perm (Fin m'))
    (hx : 1 / (4 : ℝ) ^ d < |(weight (g x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|)
    (hz : |(weight (g z) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ 3 / (2 : ℝ) ^ (30 * d))
    (hπ : let L : ℕ := m' / 2 ^ (10 * d)
      let K : ℕ := if L = 0 then 0 else (m' + L - 1) / L
      ∀ i < K, ∑ s ∈ Finset.univ.filter (fun s : Fin m' => i * L ≤ s.1 ∧ s.1 < (i + 1) * L),
        ((depOutputs g (π s)).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (6 * d)) :
    m' / 2 ^ (10 * d) + 1 ≤
      (Finset.univ.filter (fun t : Fin (m' + 1) =>
        1 / (8 : ℝ) ^ d ≤
          |(weight (g (permPath x z π t)) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ∧
        |(weight (g (permPath x z π t)) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤
          1 / (4 : ℝ) ^ d)).card := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let L : ℕ := m' / 2 ^ (10 * d)
  let K : ℕ := if L = 0 then 0 else (m' + L - 1) / L
  let block : ℕ → Finset (Fin m') := fun i =>
    Finset.univ.filter (fun s : Fin m' => i * L ≤ s.1 ∧ s.1 < (i + 1) * L)
  let φ : BitString m' → ℝ := fun y => |(weight (g y) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|
  have hpath0 : permPath x z π ⟨0, Nat.succ_pos m'⟩ = x := by ext j; simp [permPath]
  have hpath_end : permPath x z π ⟨m', Nat.lt_succ_self m'⟩ = z := by
    ext j; simp [permPath, (π.symm j).isLt]
  have hpath_step : ∀ (i : ℕ) (hi : i < m'),
      permPath x z π ⟨i + 1, by omega⟩ =
        Function.update (permPath x z π ⟨i, by omega⟩) (π ⟨i, hi⟩) (z (π ⟨i, hi⟩)) := by
    intro i hi; ext j
    by_cases hj : j = π ⟨i, hi⟩
    · subst hj
      simp only [permPath, Equiv.symm_apply_apply, Nat.lt_succ_self, ↓reduceIte,
        Function.update_self]
    · have hne : (π.symm j).1 ≠ i := by
        intro hEq; apply hj
        have : π.symm j = ⟨i, hi⟩ := Fin.ext hEq
        simpa [this] using (Equiv.apply_symm_apply π j).symm
      have hiff : (π.symm j).1 < i + 1 ↔ (π.symm j).1 < i := by omega
      simp [permPath, Function.update_of_ne hj, hiff]
  have hφ_step : ∀ (i : ℕ) (hi : i < m'),
      |φ (permPath x z π ⟨i + 1, by omega⟩) - φ (permPath x z π ⟨i, by omega⟩)| ≤
        ((depOutputs g (π ⟨i, hi⟩)).card : ℝ) / (n : ℝ) := by
    intro i hi
    rw [hpath_step i hi]
    have h1 := abs_weight_update_sub_le g (permPath x z π ⟨i, by omega⟩)
      (π ⟨i, hi⟩) (z (π ⟨i, hi⟩))
    have htri : |φ (Function.update (permPath x z π ⟨i, by omega⟩) (π ⟨i, hi⟩) (z (π ⟨i, hi⟩))) -
          φ (permPath x z π ⟨i, by omega⟩)| ≤
        |(weight (g (Function.update (permPath x z π ⟨i, by omega⟩)
            (π ⟨i, hi⟩) (z (π ⟨i, hi⟩)))) : ℝ) / (n : ℝ) -
          (weight (g (permPath x z π ⟨i, by omega⟩)) : ℝ) / (n : ℝ)| := by
      simp only [φ]
      simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub
        ((weight (g (Function.update (permPath x z π ⟨i, by omega⟩)
            (π ⟨i, hi⟩) (z (π ⟨i, hi⟩)))) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d)
        ((weight (g (permPath x z π ⟨i, by omega⟩)) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d)
    refine le_trans htri ?_
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right h1 hn_pos.le
  have hφ_range : ∀ (j₁ j₂ : ℕ) (h12 : j₁ ≤ j₂) (h2m : j₂ ≤ m'),
      |φ (permPath x z π ⟨j₂, by omega⟩) - φ (permPath x z π ⟨j₁, by omega⟩)| ≤
        (∑ s ∈ Finset.univ.filter (fun s : Fin m' => j₁ ≤ s.1 ∧ s.1 < j₂),
          ((depOutputs g (π s)).card : ℝ)) / (n : ℝ) := by
    intro j₁ j₂ h12 h2m
    have hind : ∀ (r : ℕ) (hr : j₁ + r ≤ m'),
        |φ (permPath x z π ⟨j₁ + r, by omega⟩) - φ (permPath x z π ⟨j₁, by omega⟩)| ≤
          (∑ s ∈ Finset.univ.filter (fun s : Fin m' => j₁ ≤ s.1 ∧ s.1 < j₁ + r),
            ((depOutputs g (π s)).card : ℝ)) / (n : ℝ) := by
      intro r
      induction r with
      | zero =>
        intro _
        have hEq : (⟨j₁ + 0, by omega⟩ : Fin (m' + 1)) = ⟨j₁, by omega⟩ := Fin.ext (Nat.add_zero j₁)
        rw [hEq, sub_self, abs_zero]
        exact div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hn_pos.le
      | succ r ih =>
        intro hr
        have hstep := hφ_step (j₁ + r) (by omega)
        have hih := ih (by omega)
        have hidx : (⟨j₁ + (r + 1), by omega⟩ : Fin (m' + 1)) =
            ⟨j₁ + r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        have hfilt : Finset.univ.filter (fun s : Fin m' => j₁ ≤ s.1 ∧ s.1 < j₁ + (r + 1)) =
            insert ⟨j₁ + r, by omega⟩
              (Finset.univ.filter (fun s : Fin m' => j₁ ≤ s.1 ∧ s.1 < j₁ + r)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨j₁ + r, by omega⟩ : Fin m') ∉
            Finset.univ.filter (fun s : Fin m' => j₁ ≤ s.1 ∧ s.1 < j₁ + r) := by
          simp only [Finset.mem_filter, Finset.mem_univ, lt_self_iff_false, and_false,
            not_false_eq_true]
        rw [hfilt, Finset.sum_insert hnotmem, add_div]
        have htri := abs_sub_le (φ (permPath x z π ⟨j₁ + r + 1, by omega⟩))
          (φ (permPath x z π ⟨j₁ + r, by omega⟩)) (φ (permPath x z π ⟨j₁, by omega⟩))
        linarith
    have hfin : (⟨j₁ + (j₂ - j₁), by omega⟩ : Fin (m' + 1)) = ⟨j₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [hfin, Nat.add_sub_of_le h12] using hind (j₂ - j₁) (by omega)
  have h6_gt : 3 / (2 : ℝ) ^ (30 * d) < 1 / (6 : ℝ) ^ d := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 3 * 6 ^ d < 2 ^ (30 * d) := by
      have h6 : 6 ^ d ≤ 2 ^ (3 * d) := by
        calc
          6 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by norm_num) d
          _ = (2 ^ 3) ^ d := by norm_num
          _ = 2 ^ (3 * d) := by rw [← pow_mul]
      have h3 : 3 * 2 ^ (3 * d) < 2 ^ (3 * d + 2) := by
        have hpos : 0 < 2 ^ (3 * d) := by positivity
        rw [pow_add]; linarith
      have hle : 2 ^ (3 * d + 2) ≤ 2 ^ (30 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_left 3 h6
      omega
    have h1r : (3 : ℝ) * (6 : ℝ) ^ d < (2 : ℝ) ^ (30 * d) := by exact_mod_cast h1
    linarith
  have h6_lt : 1 / (6 : ℝ) ^ d < 1 / (4 : ℝ) ^ d :=
    one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  let S_hi : Finset (Fin (m' + 1)) :=
    Finset.univ.filter (fun i : Fin (m' + 1) => 1 / (6 : ℝ) ^ d ≤ φ (permPath x z π i))
  have h0_mem : ⟨0, Nat.succ_pos m'⟩ ∈ S_hi := by
    simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, hpath0]
    linarith
  obtain ⟨istar, histar_mem, histar_max⟩ := S_hi.exists_max_image Fin.val ⟨_, h0_mem⟩
  have histar_ge : 1 / (6 : ℝ) ^ d ≤ φ (permPath x z π istar) := (Finset.mem_filter.mp histar_mem).2
  have histar_lt_m' : istar.1 < m' := by
    by_contra hge; push Not at hge
    have heq : istar = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext (by dsimp; have := istar.isLt; omega)
    rw [heq, hpath_end] at histar_ge
    linarith
  have hnext_lt : φ (permPath x z π ⟨istar.1 + 1, by omega⟩) < 1 / (6 : ℝ) ^ d := by
    by_contra hge; push Not at hge
    have hle := histar_max ⟨istar.1 + 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    dsimp at hle; omega
  have histar_ub : φ (permPath x z π istar) ≤ 1 / (6 : ℝ) ^ d + 1 / (2 : ℝ) ^ (100 * d) := by
    have hstep := hφ_step istar.1 histar_lt_m'
    have hdeg_le : ((depOutputs g (π ⟨istar.1, histar_lt_m'⟩)).card : ℝ) / (n : ℝ) ≤
        1 / (2 : ℝ) ^ (100 * d) := by
      rw [div_le_iff₀ hn_pos, one_div_mul_eq_div]; exact hdeg _
    have hfin : (⟨istar.1, by omega⟩ : Fin (m' + 1)) = istar := Fin.ext rfl
    rw [hfin] at hstep
    linarith [(abs_le.mp hstep).1]
  have hwindow : ∀ (j : ℕ) (hj1 : istar.1 - L ≤ j) (hj2 : j ≤ istar.1),
      1 / (8 : ℝ) ^ d ≤ φ (permPath x z π ⟨j, by omega⟩) ∧
      φ (permPath x z π ⟨j, by omega⟩) ≤ 1 / (4 : ℝ) ^ d := by
    intro j hj1 hj2
    have hstep_win : |φ (permPath x z π istar) - φ (permPath x z π ⟨j, by omega⟩)| ≤
        2 / (2 : ℝ) ^ (6 * d) := by
      by_cases hL0 : L = 0
      · have hjEq : (⟨j, by omega⟩ : Fin (m' + 1)) = istar := Fin.ext (by dsimp; omega)
        rw [hjEq, sub_self, abs_zero]; positivity
      · have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero hL0
        have hrange := hφ_range j istar.1 hj2 (by omega)
        have hfin : (⟨istar.1, by omega⟩ : Fin (m' + 1)) = istar := Fin.ext rfl
        rw [hfin] at hrange
        refine le_trans hrange ?_
        let b₀ : ℕ := j / L
        have hsub : Finset.univ.filter (fun s : Fin m' => j ≤ s.1 ∧ s.1 < istar.1) ⊆
            block b₀ ∪ block (b₀ + 1) := by
          intro s hs
          obtain ⟨hs1, hs2⟩ := (Finset.mem_filter.mp hs).2
          have hb₀_le : b₀ * L ≤ j := Nat.div_mul_le_self j L
          have hj_lt : j < (b₀ + 1) * L := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hL_pos
          have hs_lt : s.1 < (b₀ + 2) * L := by
            have : (b₀ + 2) * L = (b₀ + 1) * L + L := by ring
            omega
          by_cases hmid : s.1 < (b₀ + 1) * L
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hmid⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hs_lt⟩)
        have hsum_le :
            ∑ s ∈ Finset.univ.filter (fun s : Fin m' => j ≤ s.1 ∧ s.1 < istar.1),
              ((depOutputs g (π s)).card : ℝ) ≤
            (∑ s ∈ block b₀, ((depOutputs g (π s)).card : ℝ)) +
            (∑ s ∈ block (b₀ + 1), ((depOutputs g (π s)).card : ℝ)) := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun s _ _ => (Nat.cast_nonneg (depOutputs g (π s)).card : (0 : ℝ) ≤ _))
          have h2 := Finset.sum_union_inter (s₁ := block b₀) (s₂ := block (b₀ + 1))
            (f := fun s => ((depOutputs g (π s)).card : ℝ))
          have h3 : (0 : ℝ) ≤ ∑ s ∈ block b₀ ∩ block (b₀ + 1),
              ((depOutputs g (π s)).card : ℝ) :=
            Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
          linarith
        have hblk : ∀ b : ℕ, ∑ s ∈ block b, ((depOutputs g (π s)).card : ℝ) ≤
            (n : ℝ) / (2 : ℝ) ^ (6 * d) := by
          intro b
          by_cases hbK : b < K
          · exact hπ b hbK
          · have hempty : block b = ∅ := by
              ext s
              simp only [block, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro hs
              have hKL : m' ≤ K * L := by
                simp only [K, hL0, ↓reduceIte]
                have hmod := Nat.div_add_mod (m' + L - 1) L
                have hlt := Nat.mod_lt (m' + L - 1) hL_pos
                have := Nat.mul_comm L ((m' + L - 1) / L)
                omega
              have hbL : m' ≤ b * L := le_trans hKL (Nat.mul_le_mul_right L (by omega))
              have := s.isLt; omega
            rw [hempty, Finset.sum_empty]; positivity
        rw [div_le_iff₀ hn_pos]
        have h2 := add_le_add (hblk b₀) (hblk (b₀ + 1))
        have hrew : 2 / (2 : ℝ) ^ (6 * d) * (n : ℝ) =
            (n : ℝ) / (2 : ℝ) ^ (6 * d) + (n : ℝ) / (2 : ℝ) ^ (6 * d) := by ring
        linarith
    have hlow := annulus_gap_low hd
    have hhigh := annulus_gap_high hd
    have hband := abs_le.mp hstep_win
    exact ⟨by linarith, by linarith⟩
  have hL_le_istar : L ≤ istar.1 := by
    by_contra hlt; push Not at hlt
    have h0_ann := hwindow 0 (by omega) (Nat.zero_le _)
    have h0_val : permPath x z π ⟨0, by omega⟩ = x := hpath0
    rw [h0_val] at h0_ann
    linarith [h0_ann.2]
  let win : Finset (Fin (m' + 1)) :=
    Finset.univ.filter (fun t : Fin (m' + 1) => istar.1 - L ≤ t.1 ∧ t.1 ≤ istar.1)
  have hwin_sub : win ⊆ Finset.univ.filter (fun t : Fin (m' + 1) =>
      1 / (8 : ℝ) ^ d ≤ φ (permPath x z π t) ∧ φ (permPath x z π t) ≤ 1 / (4 : ℝ) ^ d) := by
    intro t ht
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwindow t.1 h1 h2⟩
  have hwin_card : win.card = L + 1 := by
    have hbij : win.card = (Finset.Icc (istar.1 - L) istar.1).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro b hb
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hb
        exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Icc, Nat.sub_add_comm (Nat.sub_le _ _), Nat.sub_sub_self hL_le_istar]
  rw [show m' / 2 ^ (10 * d) + 1 = win.card from hwin_card.symm]
  exact Finset.card_le_card hwin_sub

/-- Coupling interpolation along a random permutation (`clm:lem:dyadic_weight_after_cond_5`):
if `g` is `d`-local (`d ≥ 1`) with all input degrees `≤ n / 2^(100 d)` and
`Pr[||g(x)|/n - a/2^d| > 3 / 2^(30 d)] ≤ 1/4`, then the probability of landing in the annulus
`[8^(-d), 4^(-d)]` is at least `δ / 2^(20 d)` where `δ = Pr[||g(x)|/n - a/2^d| > 4^(-d)]`. -/
theorem dyadic_weight_after_cond_claim5 {m' n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {g : BitString m' → BitString n} (hg : IsLocal d g)
    (hdeg : ∀ j : Fin m', ((depOutputs g j).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (100 * d))
    (a : Fin (2 ^ d + 1))
    (hgood : ((uniformOfFintype (BitString m')).toOuterMeasure
        {x | 3 / (2 : ℝ) ^ (30 * d) <
          |(weight (g x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal ≤ 1 / 4) :
    ((uniformOfFintype (BitString m')).toOuterMeasure
        {x | 1 / (4 : ℝ) ^ d <
          |(weight (g x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|}).toReal /
        (2 : ℝ) ^ (20 * d) ≤
      ((uniformOfFintype (BitString m')).toOuterMeasure
        {x | 1 / (8 : ℝ) ^ d ≤ |(weight (g x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ∧
          |(weight (g x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d| ≤ 1 / (4 : ℝ) ^ d}).toReal := by
  classical
  let φ : BitString m' → ℝ := fun x => |(weight (g x) : ℝ) / (n : ℝ) - (a : ℝ) / (2 : ℝ) ^ d|
  let Ex : Set (BitString m') := {x | 1 / (4 : ℝ) ^ d < φ x}
  let Ez : Set (BitString m') := {z | φ z ≤ 3 / (2 : ℝ) ^ (30 * d)}
  let Eann : Set (BitString m') := {y | 1 / (8 : ℝ) ^ d ≤ φ y ∧ φ y ≤ 1 / (4 : ℝ) ^ d}
  let L : ℕ := m' / 2 ^ (10 * d)
  let K : ℕ := if L = 0 then 0 else (m' + L - 1) / L
  let block : ℕ → Finset (Fin m') := fun i =>
    Finset.univ.filter (fun s : Fin m' => i * L ≤ s.1 ∧ s.1 < (i + 1) * L)
  let Eπ : Set (Equiv.Perm (Fin m')) :=
    {π | ∀ i < K, ∑ s ∈ block i, ((depOutputs g (π s)).card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (6 * d)}
  have hEπ_prob : (7 / 8 : ℝ) ≤
      ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure Eπ).toReal :=
    perm_good_prob hd hn hg hdeg
  have hcount_t : ∀ x z π, x ∈ Ex → z ∈ Ez → π ∈ Eπ →
      L + 1 ≤ (Finset.univ.filter (fun t : Fin (m' + 1) => permPath x z π t ∈ Eann)).card :=
    fun x z π hx hz hπ => permPath_annulus_count hd hn hdeg a x z π hx hz hπ
  -- For fixed `(π, t)`, `(x, z) ↦ permPath x z π t` pushes uniform product to `U^{m'}`.
  have hmarg_y : ∀ (π : Equiv.Perm (Fin m')) (t : Fin (m' + 1)),
      (∑ x : BitString m', ∑ z : BitString m', if permPath x z π t ∈ Eann then (1 : ℝ) else 0) =
      (Fintype.card (BitString m') : ℝ) *
        ((Finset.univ.filter (fun y : BitString m' => y ∈ Eann)).card : ℝ) := by
    intro π t
    let e : BitString m' × BitString m' ≃ BitString m' × BitString m' :=
      { toFun := fun p => (permPath p.1 p.2 π t, permPath p.2 p.1 π t)
        invFun := fun p => (permPath p.1 p.2 π t, permPath p.2 p.1 π t)
        left_inv := fun ⟨x, z⟩ => by
          refine Prod.ext ?_ ?_ <;> (ext j; simp only [permPath]; split_ifs <;> rfl)
        right_inv := fun ⟨x, z⟩ => by
          refine Prod.ext ?_ ?_ <;> (ext j; simp only [permPath]; split_ifs <;> rfl) }
    rw [← Fintype.sum_prod_type (f := fun p : BitString m' × BitString m' =>
      if permPath p.1 p.2 π t ∈ Eann then (1 : ℝ) else 0)]
    have h1 : (∑ p : BitString m' × BitString m',
          if permPath p.1 p.2 π t ∈ Eann then (1 : ℝ) else 0) =
        ∑ q : BitString m' × BitString m', if q.1 ∈ Eann then (1 : ℝ) else 0 :=
      Fintype.sum_equiv e _ _ (fun p => rfl)
    rw [h1, Fintype.sum_prod_type]
    have hinner : ∀ x : BitString m',
        (∑ _z : BitString m', if x ∈ Eann then (1 : ℝ) else 0) =
        (Fintype.card (BitString m') : ℝ) * (if x ∈ Eann then (1 : ℝ) else 0) := fun x => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have htot_eq :
      (∑ x : BitString m', ∑ z : BitString m', ∑ π : Equiv.Perm (Fin m'), ∑ t : Fin (m' + 1),
        if permPath x z π t ∈ Eann then (1 : ℝ) else 0) =
      (Fintype.card (Equiv.Perm (Fin m')) : ℝ) * ((m' + 1 : ℕ) : ℝ) *
        (Fintype.card (BitString m') : ℝ) *
        ((Finset.univ.filter (fun y : BitString m' => y ∈ Eann)).card : ℝ) := by
    have hswap :
        (∑ x : BitString m', ∑ z : BitString m', ∑ π : Equiv.Perm (Fin m'), ∑ t : Fin (m' + 1),
          if permPath x z π t ∈ Eann then (1 : ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin m'), ∑ t : Fin (m' + 1), ∑ x : BitString m', ∑ z : BitString m',
          if permPath x z π t ∈ Eann then (1 : ℝ) else 0 := by
      calc
        _ = ∑ x, ∑ π, ∑ z, ∑ t, if permPath x z π t ∈ Eann then (1 : ℝ) else 0 := by
              congr 1; ext x; rw [Finset.sum_comm]
        _ = ∑ π, ∑ x, ∑ z, ∑ t, if permPath x z π t ∈ Eann then (1 : ℝ) else 0 := Finset.sum_comm
        _ = ∑ π, ∑ x, ∑ t, ∑ z, if permPath x z π t ∈ Eann then (1 : ℝ) else 0 := by
              congr 1; ext π; congr 1; ext x; rw [Finset.sum_comm]
        _ = ∑ π, ∑ t, ∑ x, ∑ z, if permPath x z π t ∈ Eann then (1 : ℝ) else 0 := by
              congr 1; ext π; rw [Finset.sum_comm]
    rw [hswap]
    simp_rw [hmarg_y]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htot_lb :
      ((Finset.univ.filter (fun x : BitString m' => x ∈ Ex)).card : ℝ) *
      ((Finset.univ.filter (fun z : BitString m' => z ∈ Ez)).card : ℝ) *
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π ∈ Eπ)).card : ℝ) *
      ((L + 1 : ℕ) : ℝ) ≤
      ∑ x : BitString m', ∑ z : BitString m', ∑ π : Equiv.Perm (Fin m'), ∑ t : Fin (m' + 1),
        if permPath x z π t ∈ Eann then (1 : ℝ) else 0 := by
    calc
      ((Finset.univ.filter (fun x : BitString m' => x ∈ Ex)).card : ℝ) *
      ((Finset.univ.filter (fun z : BitString m' => z ∈ Ez)).card : ℝ) *
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π ∈ Eπ)).card : ℝ) *
      ((L + 1 : ℕ) : ℝ)
          = ∑ _x ∈ Finset.univ.filter (fun x : BitString m' => x ∈ Ex),
            ∑ _z ∈ Finset.univ.filter (fun z : BitString m' => z ∈ Ez),
            ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π ∈ Eπ),
              ((L + 1 : ℕ) : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : BitString m' => x ∈ Ex),
          ∑ z ∈ Finset.univ.filter (fun z : BitString m' => z ∈ Ez),
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π ∈ Eπ),
            ∑ t : Fin (m' + 1), if permPath x z π t ∈ Eann then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun z hz =>
                Finset.sum_le_sum (fun π hπ => ?_)))
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast hcount_t x z π (Finset.mem_filter.mp hx).2
                (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hπ).2
      _ ≤ ∑ x : BitString m', ∑ z : BitString m', ∑ π : Equiv.Perm (Fin m'), ∑ t : Fin (m' + 1),
            if permPath x z π t ∈ Eann then (1 : ℝ) else 0 := by
              refine Finset.sum_le_univ_sum_of_nonneg (fun x => Finset.sum_nonneg (fun z _ =>
                Finset.sum_nonneg (fun π _ => Finset.sum_nonneg (fun t _ =>
                  by split_ifs <;> norm_num))))
                |> le_trans (Finset.sum_le_sum (fun x _ =>
                  Finset.sum_le_univ_sum_of_nonneg (fun z => Finset.sum_nonneg (fun π _ =>
                    Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num)))
                  |> le_trans (Finset.sum_le_sum (fun z _ =>
                    Finset.sum_le_univ_sum_of_nonneg (fun π =>
                      Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num))))))
  have hEz_prob : (3 / 4 : ℝ) ≤ ((uniformOfFintype (BitString m')).toOuterMeasure Ez).toReal := by
    have hcompl : Ezᶜ = {x | 3 / (2 : ℝ) ^ (30 * d) < φ x} := by ext x; simp [Ez]
    have hadd : ((uniformOfFintype (BitString m')).toOuterMeasure Ez).toReal +
        ((uniformOfFintype (BitString m')).toOuterMeasure Ezᶜ).toReal = 1 := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      have hsum_x : ∑ x : BitString m', (uniformOfFintype (BitString m') x).toReal = 1 := by
        have h := _root_.PMF.tsum_coe (uniformOfFintype (BitString m'))
        rw [tsum_fintype] at h
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
      refine (Finset.sum_congr rfl (fun x _ => ?_)).trans hsum_x
      by_cases h : x ∈ Ez
      · simp only [h, Set.mem_compl_iff, not_true_eq_false, ↓reduceIte, add_zero]
      · simp only [h, Set.mem_compl_iff, not_false_eq_true, ↓reduceIte, zero_add]
    rw [hcompl] at hadd
    linarith
  have hL_ratio : 1 / (2 : ℝ) ^ (10 * d) ≤ ((L + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : m' + 1 ≤ (L + 1) * 2 ^ (10 * d) := by
      have hlt := Nat.lt_div_mul_add (a := m') (b := 2 ^ (10 * d)) (by positivity)
      have hLdef : L = m' / 2 ^ (10 * d) := rfl
      rw [← hLdef] at hlt
      have : (L + 1) * 2 ^ (10 * d) = L * 2 ^ (10 * d) + 2 ^ (10 * d) := by ring
      omega
    have hr : ((m' + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (10 * d) := by exact_mod_cast hnat
    linarith
  have hprob_lb :
      ((uniformOfFintype (BitString m')).toOuterMeasure Ex).toReal *
      ((uniformOfFintype (BitString m')).toOuterMeasure Ez).toReal *
      ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure Eπ).toReal *
      (((L + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) ≤
      ((uniformOfFintype (BitString m')).toOuterMeasure Eann).toReal := by
    rw [toOuterMeasure_uniformOfFintype_toReal, toOuterMeasure_uniformOfFintype_toReal,
      toOuterMeasure_uniformOfFintype_toReal, toOuterMeasure_uniformOfFintype_toReal]
    rw [htot_eq] at htot_lb
    have hden : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m')) : ℝ) * ((m' + 1 : ℕ) : ℝ) *
        (Fintype.card (BitString m') : ℝ) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right htot_lb hden.le
    have h1 : (Fintype.card (Equiv.Perm (Fin m')) : ℝ) ≠ 0 := by positivity
    have h2 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : (Fintype.card (BitString m') : ℝ) ≠ 0 := by positivity
    have hlhs :
        ((Finset.univ.filter (fun x : BitString m' => x ∈ Ex)).card : ℝ) *
        ((Finset.univ.filter (fun z : BitString m' => z ∈ Ez)).card : ℝ) *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π ∈ Eπ)).card : ℝ) *
        ((L + 1 : ℕ) : ℝ) /
        ((Fintype.card (Equiv.Perm (Fin m')) : ℝ) * ((m' + 1 : ℕ) : ℝ) *
          (Fintype.card (BitString m') : ℝ) ^ 2) =
        ((Finset.univ.filter (fun x : BitString m' => x ∈ Ex)).card : ℝ) /
          (Fintype.card (BitString m') : ℝ) *
        (((Finset.univ.filter (fun z : BitString m' => z ∈ Ez)).card : ℝ) /
          (Fintype.card (BitString m') : ℝ)) *
        (((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π ∈ Eπ)).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin m')) : ℝ)) *
        (((L + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) := by
      generalize ((Finset.univ.filter (fun x : BitString m' => x ∈ Ex)).card : ℝ) = cEx
      generalize ((Finset.univ.filter (fun z : BitString m' => z ∈ Ez)).card : ℝ) = cEz
      generalize ((Finset.univ.filter (fun π : Equiv.Perm (Fin m') => π ∈ Eπ)).card : ℝ) = cEπ
      field_simp
    have hrhs :
        (Fintype.card (Equiv.Perm (Fin m')) : ℝ) * ((m' + 1 : ℕ) : ℝ) *
          (Fintype.card (BitString m') : ℝ) *
          ((Finset.univ.filter (fun y : BitString m' => y ∈ Eann)).card : ℝ) /
        ((Fintype.card (Equiv.Perm (Fin m')) : ℝ) * ((m' + 1 : ℕ) : ℝ) *
          (Fintype.card (BitString m') : ℝ) ^ 2) =
        ((Finset.univ.filter (fun y : BitString m' => y ∈ Eann)).card : ℝ) /
          (Fintype.card (BitString m') : ℝ) := by
      generalize ((Finset.univ.filter (fun y : BitString m' => y ∈ Eann)).card : ℝ) = cEann
      field_simp
    rwa [hlhs, hrhs] at hdiv
  refine le_trans ?_ hprob_lb
  have hconst : 1 / (2 : ℝ) ^ (20 * d) ≤ (3 / 4 : ℝ) * (7 / 8 : ℝ) * (1 / (2 : ℝ) ^ (10 * d)) := by
    have hpow : (2 : ℝ) ^ (20 * d) = (2 : ℝ) ^ (10 * d) * (2 : ℝ) ^ (10 * d) := by
      rw [← pow_add]; congr 1; omega
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (10 * d) := by
      have : 2 ^ 1 ≤ 2 ^ (10 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    rw [hpow, ← one_div_mul_one_div]
    have h1 : (1 / (2 : ℝ) ^ (10 * d)) ≤ (3 / 4 : ℝ) * (7 / 8 : ℝ) := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2ge
      linarith
    nlinarith [one_div_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (10 * d))]
  have hEx0 : 0 ≤ ((uniformOfFintype (BitString m')).toOuterMeasure Ex).toReal :=
    ENNReal.toReal_nonneg
  calc
    ((uniformOfFintype (BitString m')).toOuterMeasure Ex).toReal / (2 : ℝ) ^ (20 * d)
        = ((uniformOfFintype (BitString m')).toOuterMeasure Ex).toReal *
            (1 / (2 : ℝ) ^ (20 * d)) := by ring
    _ ≤ ((uniformOfFintype (BitString m')).toOuterMeasure Ex).toReal *
          ((3 / 4 : ℝ) * (7 / 8 : ℝ) * (1 / (2 : ℝ) ^ (10 * d))) := by gcongr
    _ = ((uniformOfFintype (BitString m')).toOuterMeasure Ex).toReal * (3 / 4 : ℝ) *
          (7 / 8 : ℝ) * (1 / (2 : ℝ) ^ (10 * d)) := by ring
    _ ≤ ((uniformOfFintype (BitString m')).toOuterMeasure Ex).toReal *
          ((uniformOfFintype (BitString m')).toOuterMeasure Ez).toReal *
          ((uniformOfFintype (Equiv.Perm (Fin m'))).toOuterMeasure Eπ).toReal *
          (((L + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) := by gcongr

/-- Transfer any event bound from `outputDist f` to a single restriction `restrictFuncSub f S ρ`
at cost `2^|S|`. -/
theorem toOuterMeasure_restrictFuncSub_le {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) (ρ : S → Bool) (E : Set (BitString n)) :
    ((outputDist (restrictFuncSub f S ρ)).toOuterMeasure E).toReal ≤
      (2 : ℝ) ^ S.card * ((outputDist f).toOuterMeasure E).toReal := by
  classical
  have hbind : ((outputDist f).toOuterMeasure E).toReal =
      (∑ σ : S → Bool, ((outputDist (restrictFuncSub f S σ)).toOuterMeasure E).toReal) /
        (2 : ℝ) ^ S.card := by
    conv_lhs => rw [outputDist_eq_uniform_bind_restrictFuncSub f S]
    rw [toOuterMeasure_apply_toReal]
    have hpt : ∀ y : BitString n,
        (if y ∈ E then
          (((uniformOfFintype (S → Bool)).bind (fun σ =>
            outputDist (restrictFuncSub f S σ))) y).toReal else 0) =
        (∑ σ : S → Bool, if y ∈ E then
          (outputDist (restrictFuncSub f S σ) y).toReal else 0) / (2 : ℝ) ^ S.card := by
      intro y
      by_cases hy : y ∈ E
      · simp only [hy, ↓reduceIte, _root_.PMF.bind_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _))]
        have hterm : ∀ σ : S → Bool,
            (uniformOfFintype (S → Bool) σ * outputDist (restrictFuncSub f S σ) y).toReal =
            (outputDist (restrictFuncSub f S σ) y).toReal / (2 : ℝ) ^ S.card := by
          intro σ
          rw [ENNReal.toReal_mul, uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
            Nat.cast_pow, Nat.cast_ofNat, inv_mul_eq_div]
        simp_rw [hterm, ← Finset.sum_div]
      · simp [hy]
    simp_rw [hpt, ← Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl (fun σ _ => (toOuterMeasure_apply_toReal _ _).symm)
  rw [hbind, mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f :=
    fun σ => ((outputDist (restrictFuncSub f S σ)).toOuterMeasure E).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ρ)

end

end Papers.arxiv_2511_14127
