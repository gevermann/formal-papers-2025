module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPCases1
public import Papers.arxiv_2505_17314.CSPWrap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-2 CSP Symmetrization on Regular Graphs and `Ω(n^2)` Word-RAM Lower Bound

Establishes the combinatorial core of **Theorem 4.2 (Part 1)** (`article.tex:468`, `d = 2`) under
standard Lean axioms:

- `sigma_surj_of_charDeg_two` and `mkBinConstraint_inj`: for any predicate `F[idx₀]` and map
  `σ : Fin r₀ → Fin 2` whose identification `ψ(y) = F[idx₀].pred (y ∘ σ)` has `charDeg ψ = 2`,
  `σ` is surjective onto `Fin 2`, so every strictly ordered vertex pair `u < v` emits two distinct,
  uniquely recoverable constraints (`Nodup`).
- `eval_binSymPairs_weightK` and `maxCSPVal_binSymPairs_iff`: on any `r_deg`-regular duplicate-free
  list of strictly ordered pairs on `Fin N`, every weight-`k` assignment `a` evaluates to
  `symAlpha2 ψ * |E(H[S])| + symBeta2 ψ * k * r_deg + symGamma2 ψ * |E(H)|`.
- `not_maxCSPSetAtRate_deg2_of_lt_two`: unconditional `Ω(n^2)` Word-RAM lower bound (`γ < 2`) for
  `MaxCSPSetAtRate F k γ` whenever `familyDegree F = 2` and `2 < k`, proved via `m^2` disjoint
  parity-interleaved `C_4`-switches (`executes_eq_of_disjoint_mem_blocks`).
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Binary Identification Injectivity and Regular Pair-List Evaluation -/

/-- A binary variable identification `σ : Fin r → Fin 2` yielding `charDeg (φ (· ∘ σ)) = 2` hits
both `0` and `1`. -/
theorem sigma_surj_of_charDeg_two {r : ℕ} {φ : (Fin r → Bool) → Bool} {σ : Fin r → Fin 2}
    (hdeg : charDeg (fun y : Fin 2 → Bool ↦ φ (y ∘ σ)) = 2) :
    (∃ i₀ : Fin r, σ i₀ = 0) ∧ (∃ i₁ : Fin r, σ i₁ = 1) := by
  let ψ : (Fin 2 → Bool) → Bool := fun y ↦ φ (y ∘ σ)
  have hα : symAlpha2 ψ ≠ 0 := (symAlpha2_ne_zero_iff ψ).mpr hdeg
  have h00 := sum_permsFin2_boolToInt_eq ψ ![false, false]
  have h10 := sum_permsFin2_boolToInt_eq ψ ![true, false]
  have h11 := sum_permsFin2_boolToInt_eq ψ ![true, true]
  have p0 : ∀ (a b : Fin 2), (![a, b] : Fin 2 → Fin 2) 0 = a := fun _ _ ↦ rfl
  have p1 : ∀ (a b : Fin 2), (![a, b] : Fin 2 → Fin 2) 1 = b := fun _ _ ↦ rfl
  simp only [permsFin2_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Matrix.cons_val_zero, Matrix.cons_val_one, boolToInt_false, boolToInt_true]
    at h00 h10 h11
  have hfn00 : (![false, false] : Fin 2 → Bool) ∘ ![0, 1] = ![false, false] ∧
      (![false, false] : Fin 2 → Bool) ∘ ![1, 0] = ![false, false] :=
    ⟨by funext j; fin_cases j <;> rfl, by funext j; fin_cases j <;> rfl⟩
  have hfn10 : (![true, false] : Fin 2 → Bool) ∘ ![0, 1] = ![true, false] ∧
      (![true, false] : Fin 2 → Bool) ∘ ![1, 0] = ![false, true] :=
    ⟨by funext j; fin_cases j <;> rfl, by funext j; fin_cases j <;> rfl⟩
  have hfn11 : (![true, true] : Fin 2 → Bool) ∘ ![0, 1] = ![true, true] ∧
      (![true, true] : Fin 2 → Bool) ∘ ![1, 0] = ![true, true] :=
    ⟨by funext j; fin_cases j <;> rfl, by funext j; fin_cases j <;> rfl⟩
  rw [hfn00.1, hfn00.2] at h00
  rw [hfn10.1, hfn10.2] at h10
  rw [hfn11.1, hfn11.2] at h11
  refine ⟨?_, ?_⟩
  · by_contra hno0
    push Not at hno0
    have hall1 : ∀ i, σ i = 1 := fun i ↦ by have := (σ i).isLt; have := hno0 i; omega
    have heq1 : ψ ![true, false] = ψ ![false, false] :=
      congrArg φ (funext fun i ↦ by simp [hall1 i])
    have heq2 : ψ ![false, true] = ψ ![true, true] :=
      congrArg φ (funext fun i ↦ by simp [hall1 i])
    rw [heq1, heq2] at h10
    exact hα (by linarith)
  · by_contra hno1
    push Not at hno1
    have hall0 : ∀ i, σ i = 0 := fun i ↦ Fin.ext (by have := (σ i).isLt; have := hno1 i; omega)
    have heq1 : ψ ![true, false] = ψ ![true, true] :=
      congrArg φ (funext fun i ↦ by simp [hall0 i])
    have heq2 : ψ ![false, true] = ψ ![false, false] :=
      congrArg φ (funext fun i ↦ by simp [hall0 i])
    rw [heq1, heq2] at h10
    exact hα (by linarith)

/-- Single binary-identified constraint `(idx₀, ![u, v] ∘ σ)` on `Fin N`. -/
@[expose, simps] def mkBinConstraint {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) {N : ℕ} (u v : Fin N) : CSPConstraint F N where
  predIdx := idx₀
  vars := ![u, v] ∘ σ

/-- Injectivity of `mkBinConstraint` when `charDeg (F[idx₀].pred (· ∘ σ)) = 2`. -/
theorem mkBinConstraint_inj {F : ConstraintFamily} {idx₀ : Fin F.length}
    {σ : Fin (F[idx₀]).arity → Fin 2}
    (hdeg : charDeg (fun y : Fin 2 → Bool ↦ (F[idx₀]).pred (y ∘ σ)) = 2)
    {N : ℕ} {u₁ v₁ u₂ v₂ : Fin N}
    (hEq : mkBinConstraint idx₀ σ u₁ v₁ = mkBinConstraint idx₀ σ u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩ := sigma_surj_of_charDeg_two hdeg
  have hvars : (![u₁, v₁] : Fin 2 → Fin N) ∘ σ = (![u₂, v₂] : Fin 2 → Fin N) ∘ σ :=
    eq_of_heq (CSPConstraint.mk.inj hEq).2
  have h0 := congrFun hvars i₀
  have h1 := congrFun hvars i₁
  simp only [Function.comp_apply, hi₀, hi₁, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨h0, h1⟩

/-- Symmetrized constraint list `[mkBinConstraint u v, mkBinConstraint v u]` over a list of pairs.
-/
@[expose] def binSymConstraints {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) {N : ℕ} (pairs : List (Fin N × Fin N)) :
    List (CSPConstraint F N) :=
  pairs.flatMap fun p ↦ [mkBinConstraint idx₀ σ p.1 p.2, mkBinConstraint idx₀ σ p.2 p.1]

/-- `flatMap` expansion of `binSymConstraints`. -/
theorem binSymConstraints_eq {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) {N : ℕ} (pairs : List (Fin N × Fin N)) :
    binSymConstraints idx₀ σ pairs =
      pairs.flatMap fun p ↦ [mkBinConstraint idx₀ σ p.1 p.2, mkBinConstraint idx₀ σ p.2 p.1] := rfl

/-- Whenever `pairs` is duplicate-free and strictly ordered (`p.1 < p.2`), `binSymConstraints` is
`Nodup`. -/
theorem nodup_binSymConstraints {F : ConstraintFamily} {idx₀ : Fin F.length}
    {σ : Fin (F[idx₀]).arity → Fin 2}
    (hdeg : charDeg (fun y : Fin 2 → Bool ↦ (F[idx₀]).pred (y ∘ σ)) = 2)
    {N : ℕ} {pairs : List (Fin N × Fin N)} (hnd : pairs.Nodup)
    (hord : ∀ p ∈ pairs, p.1.val < p.2.val) :
    (binSymConstraints idx₀ σ pairs).Nodup := by
  induction pairs with
  | nil => simp [binSymConstraints]
  | cons p ps ih =>
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    have hp_lt : p.1.val < p.2.val := hord p List.mem_cons_self
    have hps_ord : ∀ q ∈ ps, q.1.val < q.2.val :=
      fun q hq ↦ hord q (List.mem_cons_of_mem p hq)
    dsimp only [binSymConstraints]
    rw [List.flatMap_cons]
    refine List.Nodup.append ?_ (ih hps_nd hps_ord) ?_
    · rw [List.nodup_cons, List.mem_singleton]
      refine ⟨fun hEq ↦ ?_, List.nodup_singleton _⟩
      have ⟨h12, _⟩ := mkBinConstraint_inj hdeg hEq
      exact Nat.ne_of_lt hp_lt (congrArg Fin.val h12)
    · intro c hc1 hc2
      rw [List.mem_flatMap] at hc2
      obtain ⟨q, hq_in, hcq⟩ := hc2
      have hq_lt := hps_ord q hq_in
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1 hcq
      rcases hc1 with rfl | rfl <;> rcases hcq with hEq | hEq
      · obtain ⟨h1, h2⟩ := mkBinConstraint_inj hdeg hEq
        exact hp_not ((Prod.ext h1 h2) ▸ hq_in)
      · obtain ⟨h1, h2⟩ := mkBinConstraint_inj hdeg hEq
        have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
      · obtain ⟨h1, h2⟩ := mkBinConstraint_inj hdeg hEq
        have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
      · obtain ⟨h1, h2⟩ := mkBinConstraint_inj hdeg hEq
        exact hp_not ((Prod.ext h2 h1) ▸ hq_in)

/-- Exact evaluation of `binSymConstraints` on an `r_deg`-regular duplicate-free pair list for any
weight-`k` assignment `a : Fin N → Bool`. -/
theorem eval_binSymPairs_weightK {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) {N k r_deg : ℕ}
    {pairs : List (Fin N × Fin N)} (hnd : pairs.Nodup)
    (hord : ∀ p ∈ pairs, p.1.val < p.2.val)
    (hreg : ∀ w : Fin N, #(pairs.toFinset.filter fun p ↦ p.1 = w ∨ p.2 = w) = r_deg)
    {a : Fin N → Bool} (ha : IsWeightK k a) :
    let ψ : (Fin 2 → Bool) → Bool := fun y ↦ (F[idx₀]).pred (y ∘ σ)
    let S : Finset (Fin N) := Finset.univ.filter fun u ↦ a u = true
    let Φ : CSPInstance F := { n := N, constraints := binSymConstraints idx₀ σ pairs }
    (Φ.eval a : ℤ) =
      symAlpha2 ψ * (#(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) : ℤ) +
      symBeta2 ψ * (k : ℤ) * (r_deg : ℤ) +
      symGamma2 ψ * (pairs.length : ℤ) := by
  intro ψ S Φ
  have hScard : S.card = k := ha
  rw [CSPInstance.eval_cast_eq_sum]
  dsimp only [Φ, binSymConstraints]
  rw [List.map_flatMap, list_sum_flatMap, ← list_sum_toFinset _ hnd]
  have hpair_ev : ∀ p ∈ pairs.toFinset,
      (([mkBinConstraint idx₀ σ p.1 p.2, mkBinConstraint idx₀ σ p.2 p.1].map fun c ↦
        boolToInt ((F[c.predIdx]).pred (a ∘ c.vars)))).sum =
      symAlpha2 ψ * (boolToInt (a p.1) * boolToInt (a p.2)) +
      symBeta2 ψ * (boolToInt (a p.1) + boolToInt (a p.2)) +
      symGamma2 ψ := fun p _ ↦ by
    let x : Fin 2 → Bool := ![a p.1, a p.2]
    have hEq := sum_permsFin2_boolToInt_eq ψ x
    have h0 : x ∘ ![0, 1] = ![a p.1, a p.2] := by funext j; fin_cases j <;> rfl
    have h1 : x ∘ ![1, 0] = ![a p.2, a p.1] := by funext j; fin_cases j <;> rfl
    have hc0 : a ∘ (![p.1, p.2] ∘ σ) = (![a p.1, a p.2] : Fin 2 → Bool) ∘ σ := by
      funext i
      dsimp only [Function.comp_apply]
      cases σ i with
      | mk val isLt =>
        rcases val with _ | _ | val
        · rfl
        · rfl
        · omega
    have hc1 : a ∘ (![p.2, p.1] ∘ σ) = (![a p.2, a p.1] : Fin 2 → Bool) ∘ σ := by
      funext i
      dsimp only [Function.comp_apply]
      cases σ i with
      | mk val isLt =>
        rcases val with _ | _ | val
        · rfl
        · rfl
        · omega
    simp only [permsFin2_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      h0, h1, x, Matrix.cons_val_zero, Matrix.cons_val_one] at hEq
    simpa only [mkBinConstraint, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hc0, hc1, ψ] using hEq
  rw [Finset.sum_congr rfl hpair_ev]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hcard_P : pairs.toFinset.card = pairs.length := List.toFinset_card_of_nodup hnd
  have h1 : (∑ p ∈ pairs.toFinset, boolToInt (a p.1) * boolToInt (a p.2)) =
      (#(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) : ℤ) := by
    have ht : ∀ p ∈ pairs.toFinset,
        boolToInt (a p.1) * boolToInt (a p.2) = if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℤ) else 0 :=
      fun p _ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        cases a p.1 <;> cases a p.2 <;> rfl
    rw [Finset.sum_congr rfl ht, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (∑ p ∈ pairs.toFinset, (boolToInt (a p.1) + boolToInt (a p.2))) =
      (k : ℤ) * (r_deg : ℤ) := by
    have ht : ∀ p ∈ pairs.toFinset,
        boolToInt (a p.1) + boolToInt (a p.2) =
          ∑ w ∈ S, if p.1 = w ∨ p.2 = w then (1 : ℤ) else 0 := fun p hp ↦ by
      have hp_lt := hord p (List.mem_toFinset.mp hp)
      have hne : p.1 ≠ p.2 := fun h ↦ Nat.ne_of_lt hp_lt (congrArg Fin.val h)
      have hsplit : ∀ w ∈ S,
          (if p.1 = w ∨ p.2 = w then (1 : ℤ) else 0) =
            (if p.1 = w then 1 else 0) + (if p.2 = w then 1 else 0) := fun w _ ↦ by
        by_cases h1w : p.1 = w <;> by_cases h2w : p.2 = w
        · exact absurd (h1w.trans h2w.symm) hne
        · simp [h1w, h2w]
        · simp [h1w, h2w]
        · simp [h1w, h2w]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hs_u : ∀ u : Fin N, (∑ w ∈ S, if u = w then (1 : ℤ) else 0) = boolToInt (a u) :=
        fun u ↦ by
          by_cases hu : u ∈ S
          · rw [Finset.sum_eq_single u (fun w _ hwu ↦ ite_eq_right hwu.symm)
              (fun h ↦ absurd hu h), ite_eq_left rfl]
            have ha_u : a u = true := (Finset.mem_filter.mp hu).2
            simp [ha_u]
          · rw [Finset.sum_eq_zero fun w hw ↦ ite_eq_right fun hEq : u = w ↦ hu (hEq ▸ hw)]
            have ha_u : a u = false :=
              Bool.eq_false_iff.mpr fun ht ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ht⟩)
            simp [ha_u]
      rw [hs_u p.1, hs_u p.2]
    rw [Finset.sum_congr rfl ht, Finset.sum_comm]
    have hw_sum : ∀ w ∈ S,
        (∑ p ∈ pairs.toFinset, if p.1 = w ∨ p.2 = w then (1 : ℤ) else 0) = (r_deg : ℤ) :=
      fun w _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hreg w]
    rw [Finset.sum_congr rfl hw_sum, Finset.sum_const, hScard, nsmul_eq_mul]
  rw [← Finset.sum_add_distrib, h1, h2, hcard_P]
  ring

private lemma ordered_pair_set_eq {N : ℕ} {p q : Fin N × Fin N}
    (hp : p.1.val < p.2.val) (hq : q.1.val < q.2.val)
    (hEq : ({p.1, p.2} : Finset (Fin N)) = {q.1, q.2}) : p = q := by
  have hm₁ : p.1 ∈ ({q.1, q.2} : Finset (Fin N)) := hEq ▸ Finset.mem_insert_self _ _
  have hm₂ : p.2 ∈ ({q.1, q.2} : Finset (Fin N)) :=
    hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases Finset.mem_insert.mp hm₁ with h1 | h1 <;>
    rcases Finset.mem_insert.mp hm₂ with h2 | h2
  · exact absurd (h1.trans h2.symm) fun h ↦ Nat.ne_of_lt hp (congrArg Fin.val h)
  · exact Prod.ext h1 (Finset.mem_singleton.mp h2)
  · have v1 := congrArg Fin.val (Finset.mem_singleton.mp h1)
    have v2 := congrArg Fin.val h2; omega
  · have v1 := congrArg Fin.val (Finset.mem_singleton.mp h1)
    have v2 := congrArg Fin.val (Finset.mem_singleton.mp h2); omega

private lemma card_induced_pairs_le_choose {N k : ℕ} {pairs : List (Fin N × Fin N)}
    (hord : ∀ p ∈ pairs, p.1.val < p.2.val) {S : Finset (Fin N)} (hS : S.card = k) :
    #(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) ≤ k.choose 2 := by
  rw [← hS, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun p ↦ ({p.1, p.2} : Finset (Fin N)))
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ ordered_pair_set_eq
      (hord p₁ (List.mem_toFinset.mp (Finset.mem_filter.mp hp₁).1))
      (hord p₂ (List.mem_toFinset.mp (Finset.mem_filter.mp hp₂).1)) hEq)
  obtain ⟨hp_in, h1S, h2S⟩ := Finset.mem_filter.mp hp
  have hlt := hord p (List.mem_toFinset.mp hp_in)
  refine Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_,
    Finset.card_pair fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)⟩
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact h1S
  · rw [Finset.mem_singleton.mp hz']; exact h2S

/-- Exact threshold characterization of `maxCSPVal k Φ` on an `r_deg`-regular pair list (`k ≤ N`):
- when `0 < symAlpha2 ψ`, `τ ≤ maxCSPVal k Φ` iff `τ = maxCSPVal k Φ` iff there exists a `k`-subset
  `S` containing all `k.choose 2` pairs;
- when `symAlpha2 ψ < 0`, `τ ≤ maxCSPVal k Φ` iff `τ = maxCSPVal k Φ` iff there exists a `k`-subset
  `S` containing `0` pairs. -/
theorem maxCSPVal_binSymPairs_iff {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2)
    (hdeg : charDeg (fun y : Fin 2 → Bool ↦ (F[idx₀]).pred (y ∘ σ)) = 2)
    {N k r_deg : ℕ} (hkN : k ≤ N)
    {pairs : List (Fin N × Fin N)} (hnd : pairs.Nodup)
    (hord : ∀ p ∈ pairs, p.1.val < p.2.val)
    (hreg : ∀ w : Fin N, #(pairs.toFinset.filter fun p ↦ p.1 = w ∨ p.2 = w) = r_deg) :
    let ψ : (Fin 2 → Bool) → Bool := fun y ↦ (F[idx₀]).pred (y ∘ σ)
    let Φ : CSPInstance F := { n := N, constraints := binSymConstraints idx₀ σ pairs }
    let τ : ℤ := (if 0 < symAlpha2 ψ then (k.choose 2 : ℤ) * symAlpha2 ψ else 0) +
      symBeta2 ψ * (k : ℤ) * (r_deg : ℤ) + symGamma2 ψ * (pairs.length : ℤ)
    (maxCSPVal k Φ : ℤ) ≤ τ ∧
    (τ ≤ (maxCSPVal k Φ : ℤ) ↔
      if 0 < symAlpha2 ψ then
        ∃ S : Finset (Fin N), S.card = k ∧
          ∀ u ∈ S, ∀ v ∈ S, u.val < v.val → (u, v) ∈ pairs.toFinset
      else
        ∃ S : Finset (Fin N), S.card = k ∧
          ∀ u ∈ S, ∀ v ∈ S, u.val < v.val → (u, v) ∉ pairs.toFinset) := by
  intro ψ Φ τ
  have hα : symAlpha2 ψ ≠ 0 := (symAlpha2_ne_zero_iff ψ).mpr hdeg
  obtain ⟨⟨aMax, haMax, hMaxEq⟩, _⟩ := exists_attains_maxCSPVal_and_minCSPVal Φ hkN
  have hub_all : ∀ a, IsWeightK k a → (Φ.eval a : ℤ) ≤ τ := fun a ha ↦ by
    have hev := eval_binSymPairs_weightK idx₀ σ hnd hord hreg ha
    let S : Finset (Fin N) := Finset.univ.filter fun u ↦ a u = true
    have hle := card_induced_pairs_le_choose hord (S := S) ha
    dsimp only [ψ, Φ, τ] at hev ⊢
    split_ifs with hpos
    · have : symAlpha2 ψ * (#(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) : ℤ) ≤
          (k.choose 2 : ℤ) * symAlpha2 ψ := by
        rw [mul_comm (symAlpha2 ψ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hpos.le
      linarith
    · have hneg : symAlpha2 ψ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα
      have : symAlpha2 ψ * (#(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
      linarith
  have hmax_le : (maxCSPVal k Φ : ℤ) ≤ τ := hMaxEq ▸ hub_all aMax haMax
  refine ⟨hmax_le, ?_⟩
  by_cases hpos : 0 < symAlpha2 ψ
  · rw [ite_eq_left hpos]
    constructor
    · intro hge
      have heq_τ : (Φ.eval aMax : ℤ) = τ := le_antisymm (hub_all aMax haMax) (hMaxEq ▸ hge)
      have hev := eval_binSymPairs_weightK idx₀ σ hnd hord hreg haMax
      let S : Finset (Fin N) := Finset.univ.filter fun u ↦ aMax u = true
      have hScard : S.card = k := haMax
      dsimp only [ψ, Φ, τ] at hev heq_τ
      rw [ite_eq_left hpos] at heq_τ
      have hm_eq : #(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) = k.choose 2 := by
        have h1 : (k.choose 2 : ℤ) * symAlpha2 ψ ≤
            (#(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) : ℤ) * symAlpha2 ψ := by linarith
        have h2 : k.choose 2 ≤ #(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) := by
          exact_mod_cast le_of_mul_le_mul_right h1 hpos
        exact le_antisymm (card_induced_pairs_le_choose hord hScard) h2
      refine ⟨S, hScard, fun u hu v hv huv ↦ ?_⟩
      let f : Fin N × Fin N → Finset (Fin N) := fun p ↦ {p.1, p.2}
      let filt := pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S
      have himg_sub : filt.image f ⊆ S.powersetCard 2 := fun e he ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hp_in, h1, h2⟩ := Finset.mem_filter.mp hp
        have hlt := hord p (List.mem_toFinset.mp hp_in)
        refine Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_,
          Finset.card_pair fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact h1
        · rw [Finset.mem_singleton.mp hz']; exact h2
      have hinj_f : Set.InjOn f (filt : Set _) := fun p₁ hp₁ p₂ hp₂ hEq ↦
        ordered_pair_set_eq
          (hord p₁ (List.mem_toFinset.mp (Finset.mem_filter.mp hp₁).1))
          (hord p₂ (List.mem_toFinset.mp (Finset.mem_filter.mp hp₂).1)) hEq
      have himg_eq : filt.image f = S.powersetCard 2 :=
        Finset.eq_of_subset_of_card_le himg_sub
          (by rw [Finset.card_powersetCard, hScard, Finset.card_image_of_injOn hinj_f, hm_eq])
      have hpair_mem : ({u, v} : Finset (Fin N)) ∈ filt.image f := by
        rw [himg_eq]
        refine Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_,
          Finset.card_pair fun h ↦ Nat.ne_of_lt huv (congrArg Fin.val h)⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu
        · rw [Finset.mem_singleton.mp hz']; exact hv
      obtain ⟨p, hp_filt, hp_eq⟩ := Finset.mem_image.mp hpair_mem
      have hp_uv : p = (u, v) := ordered_pair_set_eq
        (hord p (List.mem_toFinset.mp (Finset.mem_filter.mp hp_filt).1)) huv hp_eq
      exact hp_uv ▸ (Finset.mem_filter.mp hp_filt).1
    · rintro ⟨S, hScard, hSclq⟩
      let a : Fin N → Bool := fun u ↦ decide (u ∈ S)
      have hS_eq : (Finset.univ.filter fun u : Fin N ↦ a u = true) = S := by ext u; simp [a]
      have ha : IsWeightK k a := by change #(Finset.univ.filter _) = k; rw [hS_eq]; exact hScard
      have hev := eval_binSymPairs_weightK idx₀ σ hnd hord hreg ha
      dsimp only [ψ, Φ] at hev
      rw [hS_eq] at hev
      have hm_ge : k.choose 2 ≤ #(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) := by
        let filt := pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S
        let f : Fin N × Fin N → Finset (Fin N) := fun p ↦ {p.1, p.2}
        have hsub : S.powersetCard 2 ⊆ filt.image f := fun e he ↦ by
          obtain ⟨heS, he2⟩ := Finset.mem_powersetCard.mp he
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
          have hu : u ∈ S := heS (Finset.mem_insert_self u {v})
          have hv : v ∈ S := heS (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          rcases lt_trichotomy u.val v.val with hlt | hv_eq | hgt
          · exact Finset.mem_image.mpr
              ⟨(u, v), Finset.mem_filter.mpr ⟨hSclq u hu v hv hlt, hu, hv⟩, rfl⟩
          · exact absurd (Fin.ext hv_eq) huv
          · exact Finset.mem_image.mpr
              ⟨(v, u), Finset.mem_filter.mpr ⟨hSclq v hv u hu hgt, hv, hu⟩, Finset.pair_comm v u⟩
        calc k.choose 2 = (S.powersetCard 2).card := by rw [Finset.card_powersetCard, hScard]
          _ ≤ (filt.image f).card := Finset.card_le_card hsub
          _ ≤ filt.card := Finset.card_image_le
      have hm_eq := le_antisymm (card_induced_pairs_le_choose hord hScard) hm_ge
      have hle_max := (minCSPVal_le_eval_and_eval_le_maxCSPVal Φ ha).2
      have hle_int : (Φ.eval a : ℤ) ≤ (maxCSPVal k Φ : ℤ) := by exact_mod_cast hle_max
      dsimp only [τ]; rw [ite_eq_left hpos]; rw [hm_eq] at hev; linarith
  · rw [ite_eq_right hpos]
    have hneg : symAlpha2 ψ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα
    constructor
    · intro hge
      have heq_τ : (Φ.eval aMax : ℤ) = τ := le_antisymm (hub_all aMax haMax) (hMaxEq ▸ hge)
      have hev := eval_binSymPairs_weightK idx₀ σ hnd hord hreg haMax
      let S : Finset (Fin N) := Finset.univ.filter fun u ↦ aMax u = true
      dsimp only [ψ, Φ, τ] at hev heq_τ
      rw [ite_eq_right hpos, zero_add] at heq_τ
      have hm0 : #(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) = 0 := by
        by_contra hne0
        have hgt : (0 : ℤ) < (#(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) : ℤ) :=
          by exact_mod_cast Nat.pos_of_ne_zero hne0
        have := mul_neg_of_neg_of_pos hneg hgt
        linarith
      refine ⟨S, haMax, fun u hu v hv _ huv_in ↦ ?_⟩
      have : 0 < #(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) :=
        Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨huv_in, hu, hv⟩⟩
      omega
    · rintro ⟨S, hScard, hSind⟩
      let a : Fin N → Bool := fun u ↦ decide (u ∈ S)
      have hS_eq : (Finset.univ.filter fun u : Fin N ↦ a u = true) = S := by ext u; simp [a]
      have ha : IsWeightK k a := by change #(Finset.univ.filter _) = k; rw [hS_eq]; exact hScard
      have hev := eval_binSymPairs_weightK idx₀ σ hnd hord hreg ha
      dsimp only [ψ, Φ] at hev
      rw [hS_eq] at hev
      have hm0 : #(pairs.toFinset.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) = 0 := by
        rw [Finset.card_eq_zero]
        refine Finset.eq_empty_of_forall_notMem fun p hp ↦ ?_
        obtain ⟨hp_in, h1, h2⟩ := Finset.mem_filter.mp hp
        exact hSind p.1 h1 p.2 h2 (hord p (List.mem_toFinset.mp hp_in)) hp_in
      have hle_int : (Φ.eval a : ℤ) ≤ (maxCSPVal k Φ : ℤ) :=
        by exact_mod_cast (minCSPVal_le_eval_and_eval_le_maxCSPVal Φ ha).2
      dsimp only [τ]; rw [ite_eq_right hpos, zero_add]; rw [hm0, Nat.cast_zero, mul_zero] at hev
      linarith

/-! ### 2. Unconditional `Ω(n^2)` Word-RAM Lower Bound for `familyDegree F = 2` (`γ < 2`) -/

private def deg2SlotPairs (k m : ℕ) (posAlpha : Bool) (flip : Fin m × Fin m → Bool) :
    List (Fin (k * (2 * m)) × Fin (k * (2 * m))) :=
  if hk : 2 ≤ k then
    (List.finRange m).flatMap fun x ↦
      (List.finRange m).flatMap fun y ↦
        let matchBit : Bool := if posAlpha then flip (x, y) else !(flip (x, y))
        let b₀ : ℕ := if matchBit then 0 else 1
        let b₁ : ℕ := if matchBit then 1 else 0
        have hb₀ : b₀ < 2 := by dsimp [b₀]; split_ifs <;> decide
        have hb₁ : b₁ < 2 := by dsimp [b₁]; split_ifs <;> decide
        [(⟨2 * x.val, by have := x.isLt; nlinarith⟩,
          ⟨2 * m + (2 * y.val + b₀), by have := y.isLt; nlinarith⟩),
         (⟨2 * x.val + 1, by have := x.isLt; nlinarith⟩,
          ⟨2 * m + (2 * y.val + b₁), by have := y.isLt; nlinarith⟩)]
  else []

private def isNonSlotEdge (k m : ℕ) (posAlpha : Bool)
    (u v : Fin (k * (2 * m))) : Bool :=
  u.val < v.val && !(u.val < 2 * m && 2 * m ≤ v.val && v.val < 4 * m) &&
    let i₁ := u.val / (2 * m)
    let r₁ := u.val % (2 * m)
    let i₂ := v.val / (2 * m)
    let r₂ := v.val % (2 * m)
    let inG : Bool := (i₁ < i₂) && decide (r₁ % 2 = r₂ % 2)
    if posAlpha then inG else !inG

private def deg2SwitchPairs (k m : ℕ) (posAlpha : Bool) (flip : Fin m × Fin m → Bool) :
    List (Fin (k * (2 * m)) × Fin (k * (2 * m))) :=
  deg2SlotPairs k m posAlpha flip ++
    ((List.finRange (k * (2 * m))).flatMap fun u ↦
      ((List.finRange (k * (2 * m))).filter fun v ↦
        isNonSlotEdge k m posAlpha u v).map fun v ↦ (u, v))

private lemma mem_deg2SwitchPairs_iff {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (posAlpha : Bool) (flip : Fin m × Fin m → Bool) (u v : Fin (k * (2 * m))) :
    (u, v) ∈ deg2SwitchPairs k m posAlpha flip ↔
      u.val < v.val ∧
      (let i₁ := u.val / (2 * m)
       let r₁ := u.val % (2 * m)
       let i₂ := v.val / (2 * m)
       let r₂ := v.val % (2 * m)
       let inG : Bool :=
         if i₁ = i₂ then false
         else if i₁ = 0 ∧ i₂ = 1 then
           decide (r₁ % 2 = r₂ % 2) ==
             flip (⟨r₁ / 2, by have := Nat.mod_lt u.val (by omega : 0 < 2 * m); omega⟩,
                   ⟨r₂ / 2, by have := Nat.mod_lt v.val (by omega : 0 < 2 * m); omega⟩)
         else decide (r₁ % 2 = r₂ % 2)
       (if posAlpha then inG else !inG) = true) := by
  have h2m_pos : 0 < 2 * m := by omega
  have hk2 : 2 ≤ k := by omega
  dsimp only [deg2SwitchPairs]
  rw [List.mem_append]
  by_cases hslot : u.val < 2 * m ∧ 2 * m ≤ v.val ∧ v.val < 4 * m
  · have hnot_rhs : ¬((u, v) ∈ ((List.finRange (k * (2 * m))).flatMap fun u' ↦
        ((List.finRange (k * (2 * m))).filter fun v' ↦
          isNonSlotEdge k m posAlpha u' v').map fun v' ↦ (u', v'))) := by
      simp only [isNonSlotEdge, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, Prod.mk.injEq]
      rintro ⟨u', v', h, rfl, rfl⟩
      simp [hslot.1, hslot.2.1, hslot.2.2] at h
    rw [or_iff_left hnot_rhs]
    dsimp only [deg2SlotPairs]
    rw [dite_eq_left hk2]
    have hi1 : u.val / (2 * m) = 0 := Nat.div_eq_of_lt hslot.1
    have hr1 : u.val % (2 * m) = u.val := Nat.mod_eq_of_lt hslot.1
    have hi2 : v.val / (2 * m) = 1 := by
      have hv_eq : v.val = 2 * m + (v.val - 2 * m) := by omega
      rw [hv_eq, Nat.add_div_left _ h2m_pos, Nat.div_eq_of_lt (by omega)]
    have hr2 : v.val % (2 * m) = v.val - 2 * m := by
      have hv_eq : v.val = (v.val - 2 * m) + 2 * m * 1 := by omega
      conv_lhs => rw [hv_eq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have huv_lt : u.val < v.val := by omega
    simp only [huv_lt, true_and, hi1, hr1, hi2, hr2, Nat.zero_ne_one, ↓reduceIte, and_self,
      List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
    let x₀ : Fin m := ⟨u.val / 2, by omega⟩
    let y₀ : Fin m := ⟨(v.val - 2 * m) / 2, by omega⟩
    constructor
    · rintro ⟨x, y, hEq | hEq⟩ <;>
      · obtain ⟨hu_eq, hv_eq⟩ := Prod.mk.inj hEq
        have hu_v := congrArg Fin.val hu_eq
        have hv_v := congrArg Fin.val hv_eq
        dsimp only at hu_v hv_v
        have hx : x = x₀ := Fin.ext (by dsimp [x₀]; omega)
        have hy : y = y₀ := Fin.ext (by
          dsimp [y₀]
          by_cases hmB : (if posAlpha then flip (x, y) else !(flip (x, y))) = true <;>
            (simp only [hmB, Bool.false_eq_true, ↓reduceIte] at hv_v; omega))
        subst hx hy
        cases posAlpha <;> cases hfl : flip (x₀, y₀) <;>
          simp only [hfl, Bool.false_eq_true, Bool.not_true, Bool.not_false,
            ↓reduceIte] at hv_v ⊢ <;>
          (simp [BEq.beq]; omega)
    · intro hcond
      have hdm_u := Nat.div_add_mod u.val 2
      have hdm_v := Nat.div_add_mod (v.val - 2 * m) 2
      have hx₀_eq : (⟨u.val / 2, by have := Nat.mod_lt u.val h2m_pos; omega⟩ : Fin m) = x₀ :=
        Fin.ext rfl
      have hy₀_eq : (⟨(v.val - 2 * m) / 2,
          by have := Nat.mod_lt v.val h2m_pos; omega⟩ : Fin m) = y₀ := Fin.ext rfl
      rw [hx₀_eq, hy₀_eq] at hcond
      refine ⟨x₀, y₀, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one u.val with hu0 | hu1
      · refine Or.inl (Prod.ext (Fin.ext (by dsimp [x₀]; omega)) (Fin.ext ?_))
        dsimp only [y₀]
        rcases Nat.mod_two_eq_zero_or_one (v.val - 2 * m) with hv0 | hv1
        · cases posAlpha <;> cases hfl : flip (x₀, y₀) <;>
            simp [hu0, hv0, hfl, BEq.beq] at hcond ⊢ <;> omega
        · cases posAlpha <;> cases hfl : flip (x₀, y₀) <;>
            simp [hu0, hv1, hfl, BEq.beq] at hcond ⊢ <;> omega
      · refine Or.inr (Prod.ext (Fin.ext (by dsimp [x₀]; omega)) (Fin.ext ?_))
        dsimp only [y₀]
        rcases Nat.mod_two_eq_zero_or_one (v.val - 2 * m) with hv0 | hv1
        · cases posAlpha <;> cases hfl : flip (x₀, y₀) <;>
            simp [hu1, hv0, hfl, BEq.beq] at hcond ⊢ <;> omega
        · cases posAlpha <;> cases hfl : flip (x₀, y₀) <;>
            simp [hu1, hv1, hfl, BEq.beq] at hcond ⊢ <;> omega
  · have hnot_lhs : (u, v) ∉ deg2SlotPairs k m posAlpha flip := by
      dsimp only [deg2SlotPairs]
      rw [dite_eq_left hk2]
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro ⟨x, y, hEq | hEq⟩ <;>
      · obtain ⟨hu_eq, hv_eq⟩ := Prod.mk.inj hEq
        have hu_v := congrArg Fin.val hu_eq; have hv_v := congrArg Fin.val hv_eq
        dsimp only at hu_v hv_v
        have hx_lt := x.isLt; have hy_lt := y.isLt
        have hb_lt : (if (if posAlpha then flip (x, y) else !flip (x, y)) = true
            then (0 : ℕ) else 1) < 2 ∧
            (if (if posAlpha then flip (x, y) else !flip (x, y)) = true
            then (1 : ℕ) else 0) < 2 := by split_ifs <;> decide
        exact hslot ⟨by omega, by omega, by omega⟩
    rw [or_iff_right hnot_lhs]
    dsimp only [isNonSlotEdge]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨u', v', hcond, hu_eq, hv_eq⟩
      subst u' v'
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      obtain ⟨⟨hlt, _⟩, hpos_c⟩ := hcond
      refine ⟨hlt, ?_⟩
      have hi_le : u.val / (2 * m) ≤ v.val / (2 * m) := Nat.div_le_div_right hlt.le
      have hnot01 : ¬(u.val / (2 * m) = 0 ∧ v.val / (2 * m) = 1) := by
        rintro ⟨h0, h1⟩
        have hu_lt : u.val < 2 * m := by
          have hd := Nat.div_add_mod u.val (2 * m); rw [h0] at hd
          have hm1 := Nat.mod_lt u.val h2m_pos
          omega
        have hv_ge : 2 * m ≤ v.val ∧ v.val < 4 * m := by
          have hd := Nat.div_add_mod v.val (2 * m); rw [h1] at hd
          have hm2 := Nat.mod_lt v.val h2m_pos
          omega
        exact hslot ⟨hu_lt, hv_ge⟩
      by_cases hij : u.val / (2 * m) = v.val / (2 * m)
      · simp only [hij, lt_irrefl, decide_false, Bool.false_and, ↓reduceIte] at hpos_c ⊢
        exact hpos_c
      · have hij_lt : u.val / (2 * m) < v.val / (2 * m) := lt_of_le_of_ne hi_le hij
        simp only [hij, ↓reduceIte, hnot01, hij_lt, decide_true, Bool.true_and] at hpos_c ⊢
        exact hpos_c
    · rintro ⟨hlt, hpos_c⟩
      refine ⟨u, v, ?_, rfl, rfl⟩
      have hns_b : (!(u.val < 2 * m && 2 * m ≤ v.val && v.val < 4 * m)) = true := by
        cases hb1 : decide (u.val < 2 * m) <;>
          cases hb2 : decide (2 * m ≤ v.val) <;>
          cases hb3 : decide (v.val < 4 * m)
        all_goals try rfl
        simp only [decide_eq_true_eq] at hb1 hb2 hb3
        exfalso; exact hslot ⟨hb1, hb2, hb3⟩
      change (decide (u.val < v.val) &&
        !(decide (u.val < 2 * m) && decide (2 * m ≤ v.val) && decide (v.val < 4 * m)) && _) = true
      rw [decide_eq_true hlt, hns_b, Bool.true_and, Bool.true_and]
      have hi_le : u.val / (2 * m) ≤ v.val / (2 * m) := Nat.div_le_div_right hlt.le
      have hnot01 : ¬(u.val / (2 * m) = 0 ∧ v.val / (2 * m) = 1) := by
        rintro ⟨h0, h1⟩
        have hd1 := Nat.div_add_mod u.val (2 * m); rw [h0] at hd1
        have hm1 := Nat.mod_lt u.val h2m_pos
        have hd2 := Nat.div_add_mod v.val (2 * m); rw [h1] at hd2
        have hm2 := Nat.mod_lt v.val h2m_pos
        exact hslot ⟨by omega, by omega, by omega⟩
      by_cases hij : u.val / (2 * m) = v.val / (2 * m)
      · simp only [hij, lt_irrefl, decide_false, Bool.false_and, ↓reduceIte] at hpos_c ⊢
        exact hpos_c
      · have hij_lt : u.val / (2 * m) < v.val / (2 * m) := lt_of_le_of_ne hi_le hij
        simp only [hij, ↓reduceIte, hnot01, hij_lt, decide_true, Bool.true_and] at hpos_c ⊢
        exact hpos_c

private lemma nodup_deg2SwitchPairs {k m : ℕ} (hk : 3 ≤ k) (_hm : 1 ≤ m)
    (posAlpha : Bool) (flip : Fin m × Fin m → Bool) :
    (deg2SwitchPairs k m posAlpha flip).Nodup := by
  have hk2 : 2 ≤ k := by omega
  dsimp only [deg2SwitchPairs]
  refine List.Nodup.append ?_ ?_ ?_
  · dsimp only [deg2SlotPairs]
    rw [dite_eq_left hk2, List.nodup_flatMap]
    refine ⟨fun x _ ↦ List.nodup_flatMap.mpr ⟨fun y _ ↦ ?_, ?_⟩, ?_⟩
    · rw [List.nodup_cons, List.mem_singleton]
      refine ⟨fun hEq ↦ ?_, List.nodup_singleton _⟩
      have hv := congrArg (fun p ↦ p.1.val) hEq; dsimp at hv; omega
    · refine (List.nodup_finRange m).pairwise_of_forall_ne fun y₁ _ y₂ _ hne ↦ ?_
      dsimp only [Function.onFun]; rw [List.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      have hy1 : (p.2.val - 2 * m) / 2 = y₁.val := by
        rcases hp1 with rfl | rfl <;>
          (dsimp only; split_ifs <;> omega)
      have hy2 : (p.2.val - 2 * m) / 2 = y₂.val := by
        rcases hp2 with rfl | rfl <;>
          (dsimp only; split_ifs <;> omega)
      exact hne (Fin.ext (hy1.symm.trans hy2))
    · refine (List.nodup_finRange m).pairwise_of_forall_ne fun x₁ _ x₂ _ hne ↦ ?_
      dsimp only [Function.onFun]; rw [List.disjoint_left]
      intro p hp1 hp2
      rw [List.mem_flatMap] at hp1 hp2
      obtain ⟨y₁, _, h1⟩ := hp1; obtain ⟨y₂, _, h2⟩ := hp2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      have hx1 : p.1.val / 2 = x₁.val := by rcases h1 with rfl | rfl <;> (dsimp; omega)
      have hx2 : p.1.val / 2 = x₂.val := by rcases h2 with rfl | rfl <;> (dsimp; omega)
      exact hne (Fin.ext (hx1.symm.trans hx2))
  · rw [List.nodup_flatMap]
    refine ⟨fun u _ ↦ ((List.nodup_finRange _).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2,
      (List.nodup_finRange _).pairwise_of_forall_ne fun u₁ _ u₂ _ hne ↦ ?_⟩
    dsimp only [Function.onFun]; rw [List.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, h1⟩ := List.mem_map.mp hp1
    obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
    exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  · intro p hp1 hp2
    dsimp only [deg2SlotPairs] at hp1
    rw [dite_eq_left hk2] at hp1
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hp1
    obtain ⟨x, y, rfl | rfl⟩ := hp1 <;>
    · rw [List.mem_flatMap] at hp2
      obtain ⟨u', _, hp2'⟩ := hp2
      rw [List.mem_map] at hp2'
      obtain ⟨v', hv'_mem, hEq_uv⟩ := hp2'
      have hc := (List.mem_filter.mp hv'_mem).2
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq_uv
      dsimp only [isNonSlotEdge] at hc
      have hx_lt := x.isLt; have hy_lt := y.isLt
      have hu_lt : u'.val < 2 * m := by
        have hv1 := congrArg Fin.val h1; dsimp only at hv1; omega
      have hv_ge : 2 * m ≤ v'.val ∧ v'.val < 4 * m := by
        have hv2 := congrArg Fin.val h2; dsimp only at hv2; split_ifs at hv2 <;> omega
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      have h12 := hc.1.2
      simp [hu_lt, hv_ge.1, hv_ge.2] at h12

private lemma ord_deg2SwitchPairs {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (posAlpha : Bool) (flip : Fin m × Fin m → Bool) :
    ∀ p ∈ deg2SwitchPairs k m posAlpha flip, p.1.val < p.2.val := fun ⟨u, v⟩ hp ↦
  ((mem_deg2SwitchPairs_iff hk hm posAlpha flip u v).mp hp).1

private lemma length_deg2SwitchPairs_eq {k m : ℕ} (posAlpha : Bool)
    (flip₁ flip₂ : Fin m × Fin m → Bool) :
    (deg2SwitchPairs k m posAlpha flip₁).length =
      (deg2SwitchPairs k m posAlpha flip₂).length := by
  have hsl : ∀ fl, (deg2SlotPairs k m posAlpha fl).length =
      if 2 ≤ k then 2 * m * m else 0 := fun fl ↦ by
    dsimp only [deg2SlotPairs]
    by_cases hk2 : 2 ≤ k
    · rw [dite_eq_left hk2, ite_eq_left hk2, List.length_flatMap]
      have hinner : ∀ x : Fin m,
          (((List.finRange m).flatMap fun y : Fin m ↦
            let matchBit : Bool := if posAlpha then fl (x, y) else !(fl (x, y))
            let b₀ : ℕ := if matchBit then 0 else 1
            let b₁ : ℕ := if matchBit then 1 else 0
            have hb₀ : b₀ < 2 := by dsimp [b₀]; split_ifs <;> decide
            have hb₁ : b₁ < 2 := by dsimp [b₁]; split_ifs <;> decide
            ([(⟨2 * x.val, by have := x.isLt; nlinarith⟩,
               ⟨2 * m + (2 * y.val + b₀), by have := y.isLt; nlinarith⟩),
              (⟨2 * x.val + 1, by have := x.isLt; nlinarith⟩,
               ⟨2 * m + (2 * y.val + b₁), by have := y.isLt; nlinarith⟩)] :
              List (Fin (k * (2 * m)) × Fin (k * (2 * m)))))).length = 2 * m := fun _ ↦ by
        rw [List.length_flatMap]; simp [Nat.mul_comm]
      rw [List.map_congr_left (g := fun _ ↦ 2 * m) (fun x _ ↦ hinner x), List.map_const',
        List.sum_replicate, List.length_finRange, smul_eq_mul]
      ring
    · rw [dite_eq_right hk2, ite_eq_right hk2]; rfl
  simp only [deg2SwitchPairs, List.length_append, hsl]

private lemma regular_deg2SwitchPairs_true {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (flip : Fin m × Fin m → Bool) (w : Fin (k * (2 * m))) :
    #((deg2SwitchPairs k m true flip).toFinset.filter fun p ↦ p.1 = w ∨ p.2 = w) =
      (k - 1) * m := by
  have h2m : 0 < 2 * m := by omega
  let iw : Fin k := ⟨w.val / (2 * m),
    Nat.div_lt_of_lt_mul (by linarith [w.isLt])⟩
  let rw_rem := w.val % (2 * m)
  have hrw_lt : rw_rem < 2 * m := Nat.mod_lt w.val h2m
  let others : Finset (Fin k × Fin m) := ((Finset.univ : Finset (Fin k)).erase iw) ×ˢ Finset.univ
  have hcard_oth : others.card = (k - 1) * m := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ iw),
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_oth]
  symm
  let tBit (j : Fin k) (t : Fin m) : ℕ :=
    if iw.val = 0 ∧ j.val = 1 then
      if flip (⟨rw_rem / 2, by omega⟩, t) then rw_rem % 2 else 1 - rw_rem % 2
    else if j.val = 0 ∧ iw.val = 1 then
      if flip (t, ⟨rw_rem / 2, by omega⟩) then rw_rem % 2 else 1 - rw_rem % 2
    else rw_rem % 2
  have hbit_lt : ∀ j t, tBit j t < 2 := fun j t ↦ by
    have := Nat.mod_lt rw_rem (by decide : 0 < 2); dsimp only [tBit]; split_ifs <;> omega
  let nb (jt : Fin k × Fin m) : Fin (k * (2 * m)) :=
    ⟨jt.1.val * (2 * m) + (2 * jt.2.val + tBit jt.1 jt.2), by
      have hb := hbit_lt jt.1 jt.2; have ht := jt.2.isLt
      calc jt.1.val * (2 * m) + (2 * jt.2.val + tBit jt.1 jt.2)
          < jt.1.val * (2 * m) + 2 * m := Nat.add_lt_add_left (by omega) _
        _ = (jt.1.val + 1) * (2 * m) := by ring
        _ ≤ k * (2 * m) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt jt.1.isLt)⟩
  have hnb_div : ∀ jt, (nb jt).val / (2 * m) = jt.1.val := fun jt ↦ by
    dsimp only [nb]
    have hb := hbit_lt jt.1 jt.2; have ht := jt.2.isLt
    rw [Nat.mul_comm jt.1.val (2 * m), Nat.mul_add_div h2m, Nat.div_eq_of_lt (by omega),
      Nat.add_zero]
  have hnb_mod : ∀ jt, (nb jt).val % (2 * m) = 2 * jt.2.val + tBit jt.1 jt.2 := fun jt ↦ by
    dsimp only [nb]
    have hb := hbit_lt jt.1 jt.2; have ht := jt.2.isLt
    rw [Nat.mul_comm jt.1.val (2 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  refine Finset.card_bij
    (fun jt _ ↦ if (nb jt).val < w.val then (nb jt, w) else (w, nb jt)) ?_ ?_ ?_
  · rintro ⟨j, t⟩ hjt
    have hj_ne : j ≠ iw := (Finset.mem_erase.mp (Finset.mem_product.mp hjt).1).1
    have hj_val_ne : j.val ≠ iw.val := fun h ↦ hj_ne (Fin.ext h)
    have hnb_ne_w : (nb (j, t)).val ≠ w.val := fun hEq ↦ by
      have hd := congrArg (· / (2 * m)) hEq
      rw [hnb_div] at hd; exact hj_val_ne hd
    have hw_mod := Nat.mod_lt rw_rem (by decide : 0 < 2)
    have hnb_m2 : ((nb (j, t)).val % (2 * m)) % 2 = tBit j t := by
      rw [hnb_mod]; dsimp only; have := hbit_lt j t; omega
    have hnb_d2 : ((nb (j, t)).val % (2 * m)) / 2 = t.val := by
      rw [hnb_mod]; dsimp only; have := hbit_lt j t; omega
    by_cases hlt : (nb (j, t)).val < w.val
    · rw [ite_eq_left hlt]
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        ((mem_deg2SwitchPairs_iff hk hm true flip _ _).mpr ⟨hlt, ?_⟩), Or.inr rfl⟩
      simp only [↓reduceIte, hnb_div, show w.val / (2 * m) = iw.val from rfl, hj_val_ne,
        hnb_m2, show (w.val % (2 * m)) % 2 = rw_rem % 2 from rfl]
      by_cases h01 : j.val = 0 ∧ iw.val = 1
      · rw [ite_eq_left h01]
        have htb : tBit j t =
            if flip (t, ⟨rw_rem / 2, by omega⟩) then rw_rem % 2 else 1 - rw_rem % 2 := by
          dsimp only [tBit]; rw [ite_eq_right (by omega), ite_eq_left h01]
        have hf_eq : (⟨(nb (j, t)).val % (2 * m) / 2,
            by have := Nat.mod_lt (nb (j, t)).val h2m; omega⟩ : Fin m) = t := Fin.ext hnb_d2
        rw [hf_eq, htb]
        cases flip (t, ⟨rw_rem / 2, by omega⟩) <;> simp [BEq.beq]; omega
      · rw [ite_eq_right h01]
        have hnot10 : ¬(iw.val = 0 ∧ j.val = 1) := fun h ↦ by
          have : j.val ≤ iw.val := by
            have := Nat.div_le_div_right (c := 2 * m) hlt.le
            rw [hnb_div] at this; exact this
          omega
        have htb : tBit j t = rw_rem % 2 := by
          dsimp only [tBit]; rw [ite_eq_right hnot10, ite_eq_right h01]
        simp [htb]
    · rw [ite_eq_right hlt]
      have hgt : w.val < (nb (j, t)).val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hnb_ne_w.symm
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        ((mem_deg2SwitchPairs_iff hk hm true flip _ _).mpr ⟨hgt, ?_⟩), Or.inl rfl⟩
      simp only [↓reduceIte, hnb_div, show w.val / (2 * m) = iw.val from rfl, hj_val_ne.symm,
        hnb_m2, show (w.val % (2 * m)) % 2 = rw_rem % 2 from rfl]
      by_cases h01 : iw.val = 0 ∧ j.val = 1
      · rw [ite_eq_left h01]
        have htb : tBit j t =
            if flip (⟨rw_rem / 2, by omega⟩, t) then rw_rem % 2 else 1 - rw_rem % 2 := by
          dsimp only [tBit]; rw [ite_eq_left h01]
        have hf_eq : (⟨(nb (j, t)).val % (2 * m) / 2,
            by have := Nat.mod_lt (nb (j, t)).val h2m; omega⟩ : Fin m) = t := Fin.ext hnb_d2
        rw [hf_eq, htb]
        cases flip (⟨rw_rem / 2, by omega⟩, t) <;> simp [BEq.beq]; omega
      · rw [ite_eq_right h01]
        have hnot10 : ¬(j.val = 0 ∧ iw.val = 1) := fun h ↦ by
          have : iw.val ≤ j.val := by
            have := Nat.div_le_div_right (c := 2 * m) hgt.le
            rw [hnb_div] at this; exact this
          omega
        have htb : tBit j t = rw_rem % 2 := by
          dsimp only [tBit]; rw [ite_eq_right h01, ite_eq_right hnot10]
        simp [htb]
  · rintro ⟨j₁, t₁⟩ h₁ ⟨j₂, t₂⟩ h₂ hEq
    have hj₁_ne : j₁ ≠ iw := (Finset.mem_erase.mp (Finset.mem_product.mp h₁).1).1
    have hnb₁_ne : nb (j₁, t₁) ≠ w := fun h ↦
      hj₁_ne (Fin.ext (by have := congrArg (fun u ↦ u.val / (2 * m)) h; rwa [hnb_div] at this))
    have hnb_eq : nb (j₁, t₁) = nb (j₂, t₂) := by
      split_ifs at hEq with c1 c2 c2
      · exact (Prod.mk.inj hEq).1
      · exact absurd (Prod.mk.inj hEq).1 hnb₁_ne
      · exact absurd (Prod.mk.inj hEq).2 hnb₁_ne
      · exact (Prod.mk.inj hEq).2
    have hj_eq : j₁ = j₂ := Fin.ext (by
      have := congrArg (fun u ↦ u.val / (2 * m)) hnb_eq; rwa [hnb_div, hnb_div] at this)
    subst hj_eq
    have ht_eq : t₁ = t₂ := Fin.ext (by
      have hm_eq := congrArg (fun u ↦ (u.val % (2 * m)) / 2) hnb_eq
      rw [hnb_mod, hnb_mod] at hm_eq
      dsimp only at hm_eq
      have := hbit_lt j₁ t₁; have := hbit_lt j₁ t₂; omega)
    exact Prod.ext rfl ht_eq
  · rintro ⟨u, v⟩ hp
    obtain ⟨hp_in, h_inc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlt, hcond⟩ := (mem_deg2SwitchPairs_iff hk hm true flip u v).mp
      (List.mem_toFinset.mp hp_in)
    simp only [↓reduceIte] at hcond
    have hw_mod := Nat.mod_lt rw_rem (by decide : 0 < 2)
    rcases h_inc with hu_w | hv_w
    · -- `u = w`, `w < v`:
      dsimp only at hu_w; subst hu_w
      let j : Fin k := ⟨v.val / (2 * m),
        Nat.div_lt_of_lt_mul (by linarith [v.isLt])⟩
      let t : Fin m := ⟨(v.val % (2 * m)) / 2, by have := Nat.mod_lt v.val h2m; omega⟩
      have hj_ne : j ≠ iw := fun h ↦ by
        have hv_eq : u.val / (2 * m) = v.val / (2 * m) := (congrArg Fin.val h).symm
        simp [hv_eq] at hcond
      refine ⟨(j, t), Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
      suffices hnb_v : nb (j, t) = v by
        rw [hnb_v, ite_eq_right (Nat.not_lt_of_gt hlt)]
      ext
      have hv_dm := Nat.div_add_mod v.val (2 * m); rw [Nat.mul_comm] at hv_dm
      have hr_dm := Nat.div_add_mod (v.val % (2 * m)) 2
      have hv_m2 := Nat.mod_lt (v.val % (2 * m)) (by decide : 0 < 2)
      have hj_ne_val : iw.val ≠ j.val := fun h ↦ hj_ne (Fin.ext h.symm)
      have hnot10 : ¬(j.val = 0 ∧ iw.val = 1) := fun h ↦ by
        have : iw.val ≤ j.val := Nat.div_le_div_right hlt.le
        omega
      suffices htb : tBit j t = (v.val % (2 * m)) % 2 by
        dsimp only [nb, j, t]; rw [htb]; omega
      simp only [show u.val / (2 * m) = iw.val from rfl, show v.val / (2 * m) = j.val from rfl,
        hj_ne_val, ↓reduceIte] at hcond
      by_cases h01 : iw.val = 0 ∧ j.val = 1
      · rw [ite_eq_left h01] at hcond
        dsimp only [tBit]; rw [ite_eq_left h01]
        cases hfl : flip (⟨rw_rem / 2, by omega⟩, t)
        · dsimp only [rw_rem, t] at hfl hw_mod ⊢
          rw [hfl] at hcond
          simp only [BEq.beq, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
          cases hb_eq : decide ((u.val % (2 * m)) % 2 = (v.val % (2 * m)) % 2)
          · have hne_m : (u.val % (2 * m)) % 2 ≠ (v.val % (2 * m)) % 2 := of_decide_eq_false hb_eq
            omega
          · rw [hb_eq] at hcond; cases hcond
        · dsimp only [rw_rem, t] at hfl hw_mod ⊢
          rw [hfl] at hcond
          simp only [BEq.beq, ↓reduceIte] at hcond ⊢
          cases hb_eq : decide ((u.val % (2 * m)) % 2 = (v.val % (2 * m)) % 2)
          · rw [hb_eq] at hcond; cases hcond
          · exact (of_decide_eq_true hb_eq)
      · rw [ite_eq_right h01, decide_eq_true_eq] at hcond
        dsimp only [tBit]; rw [ite_eq_right h01, ite_eq_right hnot10]
        exact hcond
    · -- `v = w`, `u < w`:
      dsimp only at hv_w; subst hv_w
      let j : Fin k := ⟨u.val / (2 * m),
        Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩
      let t : Fin m := ⟨(u.val % (2 * m)) / 2, by have := Nat.mod_lt u.val h2m; omega⟩
      have hj_ne : j ≠ iw := fun h ↦ by
        have hv_eq : u.val / (2 * m) = v.val / (2 * m) := congrArg Fin.val h
        simp [hv_eq] at hcond
      refine ⟨(j, t), Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
      suffices hnb_u : nb (j, t) = u by
        rw [hnb_u, ite_eq_left hlt]
      ext
      have hu_dm := Nat.div_add_mod u.val (2 * m); rw [Nat.mul_comm] at hu_dm
      have hr_dm := Nat.div_add_mod (u.val % (2 * m)) 2
      have hu_m2 := Nat.mod_lt (u.val % (2 * m)) (by decide : 0 < 2)
      have hj_ne_val : j.val ≠ iw.val := fun h ↦ hj_ne (Fin.ext h)
      have hnot01 : ¬(iw.val = 0 ∧ j.val = 1) := fun h ↦ by
        have : j.val ≤ iw.val := Nat.div_le_div_right hlt.le
        omega
      suffices htb : tBit j t = (u.val % (2 * m)) % 2 by
        dsimp only [nb, j, t]; rw [htb]; omega
      simp only [show u.val / (2 * m) = j.val from rfl, show v.val / (2 * m) = iw.val from rfl,
        hj_ne_val, ↓reduceIte] at hcond
      by_cases h10 : j.val = 0 ∧ iw.val = 1
      · rw [ite_eq_left h10] at hcond
        dsimp only [tBit]; rw [ite_eq_right hnot01, ite_eq_left h10]
        cases hfl : flip (t, ⟨rw_rem / 2, by omega⟩)
        · dsimp only [rw_rem, t] at hfl hw_mod ⊢
          rw [hfl] at hcond
          simp only [BEq.beq, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
          cases hb_eq : decide ((u.val % (2 * m)) % 2 = (v.val % (2 * m)) % 2)
          · have hne_m : (u.val % (2 * m)) % 2 ≠ (v.val % (2 * m)) % 2 := of_decide_eq_false hb_eq
            omega
          · rw [hb_eq] at hcond; cases hcond
        · dsimp only [rw_rem, t] at hfl hw_mod ⊢
          rw [hfl] at hcond
          simp only [BEq.beq, ↓reduceIte] at hcond ⊢
          cases hb_eq : decide ((u.val % (2 * m)) % 2 = (v.val % (2 * m)) % 2)
          · rw [hb_eq] at hcond; cases hcond
          · exact (of_decide_eq_true hb_eq).symm
      · rw [ite_eq_right h10, decide_eq_true_eq] at hcond
        dsimp only [tBit]; rw [ite_eq_right hnot01, ite_eq_right h10]
        exact hcond.symm

private lemma regular_deg2SwitchPairs {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (posAlpha : Bool) (flip : Fin m × Fin m → Bool) (w : Fin (k * (2 * m))) :
    #((deg2SwitchPairs k m posAlpha flip).toFinset.filter fun p ↦ p.1 = w ∨ p.2 = w) =
      if posAlpha then (k - 1) * m else (k * (2 * m) - 1) - (k - 1) * m := by
  cases posAlpha with
  | true => simp [regular_deg2SwitchPairs_true hk hm flip w]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let N := k * (2 * m)
    let allInc : Finset (Fin N × Fin N) :=
      ((Finset.univ : Finset (Fin N)) ×ˢ Finset.univ).filter
        fun p ↦ p.1.val < p.2.val ∧ (p.1 = w ∨ p.2 = w)
    have hall_card : allInc.card = N - 1 := by
      have hbij : allInc.card = ((Finset.univ : Finset (Fin N)).erase w).card := by
        refine Finset.card_bij
          (fun p _ ↦ if p.1 = w then p.2 else p.1) ?_ ?_ ?_
        · rintro ⟨u, v⟩ hp
          obtain ⟨_, hlt, hinc⟩ := Finset.mem_filter.mp hp
          rcases hinc with rfl | rfl
          · rw [ite_eq_left rfl]
            exact Finset.mem_erase.mpr ⟨fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h.symm),
              Finset.mem_univ _⟩
          · have hne : u ≠ v := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
            rw [ite_eq_right hne]
            exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
          obtain ⟨_, hlt₁, hinc₁⟩ := Finset.mem_filter.mp h₁
          obtain ⟨_, hlt₂, hinc₂⟩ := Finset.mem_filter.mp h₂
          dsimp only at hlt₁ hlt₂ hinc₁ hinc₂ hEq
          rcases hinc₁ with rfl | rfl <;> rcases hinc₂ with rfl | rfl
          · rw [ite_eq_left rfl, ite_eq_left rfl] at hEq; exact Prod.ext rfl hEq
          · rw [ite_eq_left rfl, ite_eq_right (fun h ↦ Nat.ne_of_lt hlt₂ (congrArg Fin.val h))]
              at hEq
            have hv := congrArg Fin.val hEq; omega
          · rw [ite_eq_right (fun h ↦ Nat.ne_of_lt hlt₁ (congrArg Fin.val h)), ite_eq_left rfl]
              at hEq
            have hv := congrArg Fin.val hEq; omega
          · rw [ite_eq_right (fun h ↦ Nat.ne_of_lt hlt₁ (congrArg Fin.val h)),
                ite_eq_right (fun h ↦ Nat.ne_of_lt hlt₂ (congrArg Fin.val h))] at hEq
            exact Prod.ext hEq rfl
        · intro u hu
          have huw : u ≠ w := (Finset.mem_erase.mp hu).1
          rcases lt_trichotomy u.val w.val with hlt | hv | hgt
          · exact ⟨(u, w), Finset.mem_filter.mpr ⟨by simp, hlt, Or.inr rfl⟩, ite_eq_right huw⟩
          · exact absurd (Fin.ext hv) huw
          · exact ⟨(w, u), Finset.mem_filter.mpr ⟨by simp, hgt, Or.inl rfl⟩, ite_eq_left rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
    let posF := (deg2SwitchPairs k m true flip).toFinset.filter fun p ↦ p.1 = w ∨ p.2 = w
    let negF := (deg2SwitchPairs k m false flip).toFinset.filter fun p ↦ p.1 = w ∨ p.2 = w
    have hunion : allInc = posF ∪ negF := by
      ext ⟨u, v⟩
      simp only [allInc, posF, negF, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, List.mem_toFinset,
        mem_deg2SwitchPairs_iff hk hm true flip u v,
        mem_deg2SwitchPairs_iff hk hm false flip u v, ↓reduceIte, Bool.false_eq_true,
        Bool.not_eq_true']
      constructor
      · rintro ⟨hlt, hinc⟩
        cases hb : (if u.val / (2 * m) = v.val / (2 * m) then false else _)
        · exact Or.inr ⟨⟨hlt, rfl⟩, hinc⟩
        · exact Or.inl ⟨⟨hlt, rfl⟩, hinc⟩
      · rintro (⟨⟨hlt, _⟩, hinc⟩ | ⟨⟨hlt, _⟩, hinc⟩) <;> exact ⟨hlt, hinc⟩
    have hdisj : Disjoint posF negF := Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ by
      have m1 := ((mem_deg2SwitchPairs_iff hk hm true flip u v).mp
        (List.mem_toFinset.mp (Finset.mem_filter.mp h1).1)).2
      have m2 := ((mem_deg2SwitchPairs_iff hk hm false flip u v).mp
        (List.mem_toFinset.mp (Finset.mem_filter.mp h2).1)).2
      dsimp only at m1 m2
      simp only [↓reduceIte, Bool.false_eq_true] at m1 m2
      rw [m1] at m2; exact Bool.false_ne_true m2
    have hsum : allInc.card = posF.card + negF.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hpos_c : posF.card = (k - 1) * m := regular_deg2SwitchPairs_true hk hm flip w
    rw [hall_card, hpos_c] at hsum
    dsimp only [negF, N] at hsum ⊢
    omega

private lemma not_exists_clique_deg2SwitchPairs_false {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    ¬∃ S : Finset (Fin (k * (2 * m))), S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u.val < v.val →
        (u, v) ∈ (deg2SwitchPairs k m true (fun _ ↦ false)).toFinset := by
  have h2m : 0 < 2 * m := by omega
  rintro ⟨S, hScard, hSclq⟩
  let partOf (u : Fin (k * (2 * m))) : Fin k :=
    ⟨u.val / (2 * m), Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩
  have hinj : Set.InjOn partOf (S : Set _) := fun u hu v hv hEq ↦ by
    by_contra hne
    have hv_eq := congrArg Fin.val hEq
    dsimp only [partOf] at hv_eq
    rcases lt_trichotomy u.val v.val with hlt | hev | hgt
    · have hm := ((mem_deg2SwitchPairs_iff hk hm true (fun _ ↦ false) u v).mp
        (List.mem_toFinset.mp (hSclq u hu v hv hlt))).2
      simp [hv_eq] at hm
    · exact hne (Fin.ext hev)
    · have hm := ((mem_deg2SwitchPairs_iff hk hm true (fun _ ↦ false) v u).mp
        (List.mem_toFinset.mp (hSclq v hv u hu hgt))).2
      simp [hv_eq] at hm
  have himg : S.image partOf = Finset.univ :=
    Finset.eq_univ_of_card _
      ((Finset.card_image_of_injOn hinj).trans (hScard.trans (Fintype.card_fin k).symm))
  obtain ⟨u₀, hu₀S, hu₀_p⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ (⟨0, by omega⟩ : Fin k))
  obtain ⟨u₁, hu₁S, hu₁_p⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ (⟨1, by omega⟩ : Fin k))
  obtain ⟨u₂, hu₂S, hu₂_p⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ (⟨2, by omega⟩ : Fin k))
  have hd0 : u₀.val / (2 * m) = 0 := congrArg Fin.val hu₀_p
  have hd1 : u₁.val / (2 * m) = 1 := congrArg Fin.val hu₁_p
  have hd2 : u₂.val / (2 * m) = 2 := congrArg Fin.val hu₂_p
  have hlt01 : u₀.val < u₁.val := by
    have h0_eq := Nat.div_add_mod u₀.val (2 * m); rw [hd0] at h0_eq
    have h1_eq := Nat.div_add_mod u₁.val (2 * m); rw [hd1] at h1_eq
    have := Nat.mod_lt u₀.val h2m; omega
  have hlt12 : u₁.val < u₂.val := by
    have h1_eq := Nat.div_add_mod u₁.val (2 * m); rw [hd1] at h1_eq
    have h2_eq := Nat.div_add_mod u₂.val (2 * m); rw [hd2] at h2_eq
    have := Nat.mod_lt u₁.val h2m; omega
  have m02 := ((mem_deg2SwitchPairs_iff hk hm true (fun _ ↦ false) u₀ u₂).mp
    (List.mem_toFinset.mp (hSclq u₀ hu₀S u₂ hu₂S (hlt01.trans hlt12)))).2
  have m12 := ((mem_deg2SwitchPairs_iff hk hm true (fun _ ↦ false) u₁ u₂).mp
    (List.mem_toFinset.mp (hSclq u₁ hu₁S u₂ hu₂S hlt12))).2
  have m01 := ((mem_deg2SwitchPairs_iff hk hm true (fun _ ↦ false) u₀ u₁).mp
    (List.mem_toFinset.mp (hSclq u₀ hu₀S u₁ hu₁S hlt01))).2
  have e02 : (u₀.val % (2 * m)) % 2 = (u₂.val % (2 * m)) % 2 := by simpa [hd0, hd2] using m02
  have e12 : (u₁.val % (2 * m)) % 2 = (u₂.val % (2 * m)) % 2 := by simpa [hd1, hd2] using m12
  have m01' : ¬((u₀.val % (2 * m)) % 2 = (u₁.val % (2 * m)) % 2) := by
    simpa [hd0, hd1, BEq.beq] using m01
  exact m01' (e02.trans e12.symm)

private lemma exists_clique_deg2SwitchPairs_single {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (xy : Fin m × Fin m) :
    ∃ S : Finset (Fin (k * (2 * m))), S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u.val < v.val →
        (u, v) ∈ (deg2SwitchPairs k m true (fun p ↦ decide (p = xy))).toFinset := by
  have h2m : 0 < 2 * m := by omega
  let f (i : Fin k) : Fin (k * (2 * m)) :=
    let r := if i.val = 0 then 2 * xy.1.val else if i.val = 1 then 2 * xy.2.val else 0
    ⟨i.val * (2 * m) + r, by
      have hx := xy.1.isLt; have hy := xy.2.isLt
      have hr : r < 2 * m := by dsimp [r]; split_ifs <;> omega
      calc i.val * (2 * m) + r < i.val * (2 * m) + 2 * m := Nat.add_lt_add_left hr _
        _ = (i.val + 1) * (2 * m) := by ring
        _ ≤ k * (2 * m) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)⟩
  have hf_div : ∀ i, (f i).val / (2 * m) = i.val := fun i ↦ by
    dsimp only [f]
    have hx := xy.1.isLt; have hy := xy.2.isLt
    rw [Nat.mul_comm i.val (2 * m), Nat.mul_add_div h2m,
      Nat.div_eq_of_lt (by split_ifs <;> omega), Nat.add_zero]
  have hf_mod : ∀ i, (f i).val % (2 * m) =
      if i.val = 0 then 2 * xy.1.val else if i.val = 1 then 2 * xy.2.val else 0 := fun i ↦ by
    dsimp only [f]
    have hx := xy.1.isLt; have hy := xy.2.isLt
    rw [Nat.mul_comm i.val (2 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by split_ifs <;> omega)]
  have hf_inj : Function.Injective f := fun i j h ↦
    Fin.ext (by have := congrArg (fun u ↦ u.val / (2 * m)) h; rwa [hf_div, hf_div] at this)
  refine ⟨Finset.univ.image f,
    (Finset.card_image_of_injective _ hf_inj).trans (by simp),
    fun u hu v hv huv ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  have hij_le : i.val ≤ j.val := by
    have := Nat.div_le_div_right (c := 2 * m) huv.le; rwa [hf_div, hf_div] at this
  have hij_ne : i.val ≠ j.val := fun h ↦ Nat.ne_of_lt huv (congrArg (fun t ↦ (f t).val) (Fin.ext h))
  refine List.mem_toFinset.mpr
    ((mem_deg2SwitchPairs_iff hk hm true (fun p ↦ decide (p = xy)) _ _).mpr ⟨huv, ?_⟩)
  simp only [↓reduceIte, hf_div, hij_ne]
  by_cases h01 : i.val = 0 ∧ j.val = 1
  · rw [ite_eq_left h01]
    have hm_i : (f i).val % (2 * m) = 2 * xy.1.val := by rw [hf_mod, ite_eq_left h01.1]
    have hm_j : (f j).val % (2 * m) = 2 * xy.2.val := by
      rw [hf_mod, ite_eq_right (by omega), ite_eq_left h01.2]
    have hxy_eq : ((⟨(f i).val % (2 * m) / 2, by have := Nat.mod_lt (f i).val h2m; omega⟩ : Fin m),
        (⟨(f j).val % (2 * m) / 2, by have := Nat.mod_lt (f j).val h2m; omega⟩ : Fin m)) = xy :=
      Prod.ext (Fin.ext (by dsimp; rw [hm_i]; omega)) (Fin.ext (by dsimp; rw [hm_j]; omega))
    rw [hxy_eq]; simp [hm_i, hm_j]
  · rw [ite_eq_right h01, decide_eq_true_eq, hf_mod, hf_mod]
    split_ifs <;> simp

private lemma flatMap_fixed_chunk_getElem? {α : Type*} (l₁ l₂ : List α)
    (f₁ f₂ : α → List ℕ) (W : ℕ) (hW : 0 < W) (hlen : l₁.length = l₂.length)
    (hf₁ : ∀ a ∈ l₁, (f₁ a).length = W) (hf₂ : ∀ a ∈ l₂, (f₂ a).length = W)
    (idx : ℕ) (hidx : idx < l₁.length * W)
    (hagree : f₁ (l₁[idx / W]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))) =
      f₂ (l₂[idx / W]'(Nat.div_lt_of_lt_mul (by rw [← hlen, Nat.mul_comm]; exact hidx)))) :
    (l₁.flatMap f₁)[idx]? = (l₂.flatMap f₂)[idx]? := by
  have hget : ∀ (l : List α) (f : α → List ℕ), (∀ a ∈ l, (f a).length = W) →
      ∀ (q : ℕ) (hq : q < l.length) (r : ℕ) (_ : r < W),
      (l.flatMap f)[q * W + r]? = (f (l[q]'hq))[r]? := by
    intro l f hf q hq r hr
    have hsp : l = l.take q ++ (l[q]'hq) :: l.drop (q + 1) := by
      conv_lhs => rw [← List.take_append_drop q l]
      rw [List.drop_eq_getElem_cons hq]
    have htl : ((l.take q).flatMap f).length = q * W := by
      rw [List.length_flatMap,
        List.map_congr_left (g := fun _ ↦ W) (fun a ha ↦ hf a (List.mem_of_mem_take ha)),
        List.map_const', List.sum_replicate, List.length_take, Nat.min_eq_left hq.le, smul_eq_mul]
    conv_lhs => rw [hsp]
    rw [List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [htl]; omega), htl, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hf _ (List.getElem_mem hq)]; exact hr)]
  let q := idx / W
  let r := idx % W
  have hq₁ : q < l₁.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hq₂ : q < l₂.length := hlen ▸ hq₁
  have hr : r < W := Nat.mod_lt idx hW
  have hidx_eq : q * W + r = idx := by dsimp [q, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx W
  rw [← hidx_eq, hget l₁ f₁ hf₁ q hq₁ r hr, hget l₂ f₂ hf₂ q hq₂ r hr, hagree]

private lemma deg2Switch_init_mem_agree {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) {k m R : ℕ} (hk3 : 3 ≤ k) (hm1 : 1 ≤ m)
    (posAlpha : Bool) (xy : Fin m × Fin m) (a : ℕ)
    (ha_not : a ∉ Finset.Ico (3 + (xy.1.val * m + xy.2.val) * (4 * ((F[idx₀]).arity + 1)))
      (3 + (xy.1.val * m + xy.2.val + 1) * (4 * ((F[idx₀]).arity + 1)))) :
    let N := k * (2 * m)
    (Data.init (encodeCSPInstance
      { n := N
        constraints := binSymConstraints idx₀ σ
          (deg2SwitchPairs k m posAlpha (fun p ↦ decide (p = xy))) }) : Data R).mem a =
    (Data.init (encodeCSPInstance
      { n := N
        constraints := binSymConstraints idx₀ σ
          (deg2SwitchPairs k m posAlpha (fun _ ↦ false)) }) : Data R).mem a := by
  intro N
  let r₀ := (F[idx₀]).arity
  let W_c := 4 * (r₀ + 1)
  have hWc_pos : 0 < W_c := by dsimp [W_c]; omega
  have hflat_comp : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ),
      (l.flatMap f).flatMap g = l.flatMap (fun x ↦ (f x).flatMap g) := fun l f g ↦ by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]
  let encC (c : CSPConstraint F N) : List ℕ :=
    c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx]).arity ↦ (c.vars j).val)
  let pairWords (p : Fin N × Fin N) : List ℕ :=
    encC (mkBinConstraint idx₀ σ p.1 p.2) ++ encC (mkBinConstraint idx₀ σ p.2 p.1)
  have hpw_len : ∀ p, (pairWords p).length = 2 * (r₀ + 1) := fun p ↦ by
    dsimp only [pairWords, encC, mkBinConstraint, r₀]
    simp [List.length_ofFn]; omega
  let xyList : List (Fin m × Fin m) :=
    (List.finRange m).flatMap fun x ↦ (List.finRange m).map fun y ↦ (x, y)
  have hxy_len : xyList.length = m * m := by
    dsimp only [xyList]; rw [List.length_flatMap]; simp
  have hxy_get : ∀ (q : ℕ) (hq : q < xyList.length),
      xyList[q]'hq =
        (⟨q / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; rwa [hxy_len] at hq)⟩,
         ⟨q % m, Nat.mod_lt q hm1⟩) := fun q hq ↦ by
    let xq : Fin m := ⟨q / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; rwa [hxy_len] at hq)⟩
    let yq : Fin m := ⟨q % m, Nat.mod_lt q hm1⟩
    have hsp : List.finRange m =
        (List.finRange m).take xq.val ++ xq :: (List.finRange m).drop (xq.val + 1) := by
      conv_lhs => rw [← List.take_append_drop xq.val (List.finRange m)]
      rw [List.drop_eq_getElem_cons (by simp)]; simp
    have htl : (((List.finRange m).take xq.val).flatMap fun x ↦
        (List.finRange m).map fun y ↦ (x, y)).length = xq.val * m := by
      rw [List.length_flatMap]; simp
    have hq_eq : xq.val * m + yq.val = q := by
      dsimp [xq, yq]; rw [Nat.mul_comm]; exact Nat.div_add_mod q m
    have hxy_sp : xyList =
        (((List.finRange m).take xq.val).flatMap fun x ↦ (List.finRange m).map (x, ·)) ++
        ((List.finRange m).map (xq, ·) ++
          (((List.finRange m).drop (xq.val + 1)).flatMap fun x ↦
            (List.finRange m).map (x, ·))) := by
      dsimp only [xyList]
      conv_lhs => arg 2; rw [hsp]
      rw [List.flatMap_append, List.flatMap_cons]
    have hsome : xyList[q]? = some (xq, yq) := by
      rw [hxy_sp, ← hq_eq,
        List.getElem?_append_right (by rw [htl]; exact Nat.le_add_right _ _), htl,
        Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [yq.isLt]), List.getElem?_map,
        List.getElem?_eq_getElem (by simp)]
      simp
    exact Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans hsome)
  let slotChunk (fl : Fin m × Fin m → Bool) (ab : Fin m × Fin m) : List ℕ :=
    let matchBit : Bool := if posAlpha then fl ab else !(fl ab)
    let b₀ : ℕ := if matchBit then 0 else 1
    let b₁ : ℕ := if matchBit then 1 else 0
    have hb₀ : b₀ < 2 := by dsimp [b₀]; split_ifs <;> decide
    have hb₁ : b₁ < 2 := by dsimp [b₁]; split_ifs <;> decide
    pairWords (⟨2 * ab.1.val, by dsimp [N]; have := ab.1.isLt; nlinarith⟩,
      ⟨2 * m + (2 * ab.2.val + b₀), by dsimp [N]; have := ab.2.isLt; nlinarith⟩) ++
    pairWords (⟨2 * ab.1.val + 1, by dsimp [N]; have := ab.1.isLt; nlinarith⟩,
      ⟨2 * m + (2 * ab.2.val + b₁), by dsimp [N]; have := ab.2.isLt; nlinarith⟩)
  have hchunk_len : ∀ fl ab, (slotChunk fl ab).length = W_c := fun fl ab ↦ by
    dsimp only [slotChunk, W_c]; rw [List.length_append, hpw_len, hpw_len]; ring
  let restPairs : List (Fin N × Fin N) := (List.finRange N).flatMap fun u ↦
    ((List.finRange N).filter fun v ↦ isNonSlotEdge k m posAlpha u v).map fun v ↦ (u, v)
  let mkI (fl : Fin m × Fin m → Bool) : CSPInstance F :=
    { n := N, constraints := binSymConstraints idx₀ σ (deg2SwitchPairs k m posAlpha fl) }
  have henc_eq : ∀ fl, encodeCSPInstance (mkI fl) =
      [N, 2 * (deg2SwitchPairs k m posAlpha (fun _ ↦ false)).length] ++
        (xyList.flatMap (slotChunk fl) ++ restPairs.flatMap pairWords) := fun fl ↦ by
    dsimp only [mkI]
    rw [encodeCSPInstance_eq, binSymConstraints_eq]
    have hlen_c : ((deg2SwitchPairs k m posAlpha fl).flatMap fun p ↦
        [mkBinConstraint idx₀ σ p.1 p.2, mkBinConstraint idx₀ σ p.2 p.1]).length =
        2 * (deg2SwitchPairs k m posAlpha (fun _ ↦ false)).length := by
      rw [List.length_flatMap]
      simp [Nat.mul_comm, length_deg2SwitchPairs_eq posAlpha fl (fun _ ↦ false)]
    rw [hlen_c]; congr 1
    have hpw_eq : (fun p : Fin N × Fin N ↦
        ([mkBinConstraint idx₀ σ p.1 p.2, mkBinConstraint idx₀ σ p.2 p.1]).flatMap encC) =
        pairWords := by funext p; simp [pairWords, encC]
    rw [hflat_comp]
    change ((deg2SwitchPairs k m posAlpha fl).flatMap
      (fun p ↦ ([mkBinConstraint idx₀ σ p.1 p.2, mkBinConstraint idx₀ σ p.2 p.1]).flatMap encC)) = _
    rw [hpw_eq]; dsimp only [deg2SwitchPairs]
    change ((deg2SlotPairs k m posAlpha fl ++ restPairs).flatMap pairWords) = _
    rw [List.flatMap_append]; congr 1
    dsimp only [deg2SlotPairs, xyList, slotChunk]
    rw [dite_eq_left (by omega : 2 ≤ k)]
    simp only [hflat_comp, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hlen_slot : ∀ fl, (xyList.flatMap (slotChunk fl)).length = (m * m) * W_c := fun fl ↦ by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ W_c)
      (fun ab _ ↦ hchunk_len fl ab), List.map_const', List.sum_replicate, hxy_len, smul_eq_mul]
  let flSw : Fin m × Fin m → Bool := fun p ↦ decide (p = xy)
  let fl0 : Fin m × Fin m → Bool := fun _ ↦ false
  have htot_len : (encodeCSPInstance (mkI flSw)).length =
      (encodeCSPInstance (mkI fl0)).length := by rw [henc_eq, henc_eq]; simp [hlen_slot]
  cases a with
  | zero => rw [Data.init_mem_zero, Data.init_mem_zero]; exact htot_len
  | succ a' =>
    simp only [Data.init_mem_succ, List.getD_eq_getElem?_getD]; congr 1
    change (encodeCSPInstance (mkI flSw))[a']? = (encodeCSPInstance (mkI fl0))[a']?
    rw [henc_eq flSw, henc_eq fl0]
    cases a' with
    | zero => simp only [List.cons_append, List.getElem?_cons_zero]
    | succ b' =>
      cases b' with
      | zero => simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
      | succ idx =>
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
        by_cases hlt_s : idx < (m * m) * W_c
        · rw [List.getElem?_append_left (by rwa [hlen_slot]),
            List.getElem?_append_left (by rwa [hlen_slot])]
          refine flatMap_fixed_chunk_getElem? xyList xyList (slotChunk flSw) (slotChunk fl0)
            W_c hWc_pos rfl (fun ab _ ↦ hchunk_len flSw ab) (fun ab _ ↦ hchunk_len fl0 ab) idx
            (by rwa [hxy_len]) ?_
          have hq_mm : idx / W_c < m * m :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt_s)
          have hget_q := hxy_get (idx / W_c) (by rwa [hxy_len])
          rw [hget_q]
          have hne_xy : ((⟨idx / W_c / m, Nat.div_lt_of_lt_mul hq_mm⟩ : Fin m),
              (⟨idx / W_c % m, Nat.mod_lt _ hm1⟩ : Fin m)) ≠ xy :=
            fun hEq ↦ ha_not (Finset.mem_Ico.mpr ⟨by
              have hq_eq : (idx / W_c / m) * m + (idx / W_c % m) = idx / W_c := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod _ m
              have h1 := congrArg (fun p : Fin m × Fin m ↦ p.1.val * m + p.2.val) hEq
              dsimp only at h1; rw [hq_eq] at h1
              have hmul_eq : (xy.1.val * m + xy.2.val) * W_c = (idx / W_c) * W_c :=
                congrArg (· * W_c) h1.symm
              have hd := Nat.div_add_mod idx W_c; rw [Nat.mul_comm] at hd
              change 3 + (xy.1.val * m + xy.2.val) * W_c ≤ idx + 3; omega,
              by
              have hq_eq : (idx / W_c / m) * m + (idx / W_c % m) = idx / W_c := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod _ m
              have h1 := congrArg (fun p : Fin m × Fin m ↦ p.1.val * m + p.2.val) hEq
              dsimp only at h1; rw [hq_eq] at h1
              have hmul_succ : (xy.1.val * m + xy.2.val + 1) * W_c = (idx / W_c) * W_c + W_c := by
                rw [← h1, Nat.succ_mul]
              have hd := Nat.div_add_mod idx W_c; rw [Nat.mul_comm] at hd
              have hr := Nat.mod_lt idx hWc_pos
              change idx + 3 < 3 + (xy.1.val * m + xy.2.val + 1) * W_c; omega⟩)
          let ab₀ : Fin m × Fin m :=
            (⟨idx / W_c / m, Nat.div_lt_of_lt_mul hq_mm⟩, ⟨idx / W_c % m, Nat.mod_lt _ hm1⟩)
          exact congrArg (fun bit : Bool ↦
            let b₀ : ℕ := if (if posAlpha then bit else !bit) then 0 else 1
            let b₁ : ℕ := if (if posAlpha then bit else !bit) then 1 else 0
            pairWords (⟨2 * ab₀.1.val, by dsimp [N]; have := ab₀.1.isLt; nlinarith⟩,
              ⟨2 * m + (2 * ab₀.2.val + b₀),
                by dsimp [N, b₀]; have := ab₀.2.isLt; split_ifs <;> nlinarith⟩) ++
            pairWords (⟨2 * ab₀.1.val + 1, by dsimp [N]; have := ab₀.1.isLt; nlinarith⟩,
              ⟨2 * m + (2 * ab₀.2.val + b₁),
                by dsimp [N, b₁]; have := ab₀.2.isLt; split_ifs <;> nlinarith⟩))
            (decide_eq_false hne_xy)
        · rw [List.getElem?_append_right (by rw [hlen_slot]; omega),
            List.getElem?_append_right (by rw [hlen_slot]; omega), hlen_slot, hlen_slot]

/-- Unconditional `Ω(n^2)` Word-RAM lower bound for `MaxCSPSetAtRate F k γ` when
`familyDegree F = 2`, `2 < k`, and `γ < 2`. -/
theorem not_maxCSPSetAtRate_deg2_of_lt_two {F : ConstraintFamily} {k : ℕ} {γ : ℝ}
    (hdeg : familyDegree F = 2) (hk : 2 < k) (hγ : γ < 2) :
    ¬ MaxCSPSetAtRate F k γ := by
  intro hsolv
  set γ' : ℝ := max γ 0
  have hγ'_lt2 : γ' < 2 := max_lt hγ (by norm_num)
  have hγ'_nn : 0 ≤ γ' := le_max_right _ _
  have hsolv' : MaxCSPSetAtRate F k γ' := hsolv.mono (le_max_left _ _)
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := hsolv'
  obtain ⟨idx₀, hidx₀⟩ := exists_charDeg_eq_familyDegree (by omega : 0 < familyDegree F)
  rw [hdeg] at hidx₀
  obtain ⟨σ, hσ_deg⟩ := exists_twoVarId_of_charDeg_eq_two hidx₀
  let ψ : (Fin 2 → Bool) → Bool := fun y ↦ (F[idx₀]).pred (y ∘ σ)
  have hα : symAlpha2 ψ ≠ 0 := (symAlpha2_ne_zero_iff ψ).mpr hσ_deg
  let posAlpha : Bool := decide (0 < symAlpha2 ψ)
  -- Pick `m ≥ 2` with `(K : ℝ) * ((2 * k : ℝ) * (m : ℝ)) ^ γ' < (m * m : ℝ)`:
  obtain ⟨C_2k, hC2k⟩ := exists_nat_gt ((2 * k : ℝ) ^ γ')
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (((K * max C_2k 1 + 4 : ℕ) : ℝ) ^ (1 / (2 - γ')))
  let m := max M₀ 2
  have hm1 : 1 ≤ m := by omega
  have hm_gt : (((K * max C_2k 1 + 4 : ℕ) : ℝ) ^ (1 / (2 - γ'))) < (m : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 2)
  have htime_lt_m2 : ∀ t_nat : ℕ, (t_nat : ℝ) ≤ (K : ℝ) * ((k * (2 * m) : ℕ) : ℝ) ^ γ' →
      t_nat < m * m := fun t_nat ht ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsub_pos : (0 : ℝ) < 2 - γ' := by linarith
    have hp1 := Real.rpow_lt_rpow (by positivity) hm_gt hsub_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hsub_pos.ne', Real.rpow_one] at hp1
    have hprod_eq : (m : ℝ) ^ (2 - γ') * (m : ℝ) ^ γ' = ((m * m : ℕ) : ℝ) := by
      rw [← Real.rpow_add hm_pos, sub_add_cancel, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      push_cast; ring
    have hmul_lt : ((K * max C_2k 1 + 4 : ℕ) : ℝ) * (m : ℝ) ^ γ' < ((m * m : ℕ) : ℝ) := by
      have hmγ_pos : (0 : ℝ) < (m : ℝ) ^ γ' := Real.rpow_pos_of_pos hm_pos γ'
      exact (mul_lt_mul_of_pos_right hp1 hmγ_pos).trans_eq hprod_eq
    have hkn_eq : ((k * (2 * m) : ℕ) : ℝ) = (2 * k : ℝ) * (m : ℝ) := by push_cast; ring
    have hkn_rpow : ((k * (2 * m) : ℕ) : ℝ) ^ γ' ≤
        ((max C_2k 1 : ℕ) : ℝ) * (m : ℝ) ^ γ' := by
      rw [hkn_eq, Real.mul_rpow (by positivity) hm_pos.le]
      refine mul_le_mul_of_nonneg_right
        (hC2k.le.trans (by exact_mod_cast le_max_left C_2k 1)) (Real.rpow_nonneg hm_pos.le γ')
    have ht_lt : (t_nat : ℝ) < ((m * m : ℕ) : ℝ) := by
      have h1 : (t_nat : ℝ) ≤ (K : ℝ) * (((max C_2k 1 : ℕ) : ℝ) * (m : ℝ) ^ γ') :=
        ht.trans (mul_le_mul_of_nonneg_left hkn_rpow (Nat.cast_nonneg K))
      have hmγ_nn : (0 : ℝ) ≤ (m : ℝ) ^ γ' := Real.rpow_nonneg hm_pos.le γ'
      push_cast at hmul_lt h1 ⊢
      nlinarith
    exact_mod_cast ht_lt
  let N := k * (2 * m)
  have hk3 : 3 ≤ k := by omega
  have hkN : k ≤ N := by dsimp [N]; nlinarith
  let mkInst (fl : Fin m × Fin m → Bool) : CSPSetInstance F :=
    { inst := { n := N, constraints := binSymConstraints idx₀ σ (deg2SwitchPairs k m posAlpha fl) }
      nodup := nodup_binSymConstraints hσ_deg (nodup_deg2SwitchPairs hk3 hm1 posAlpha fl)
        (ord_deg2SwitchPairs hk3 hm1 posAlpha fl) }
  let xBase := mkInst (fun _ ↦ false)
  let xSw (xy : Fin m × Fin m) := mkInst (fun p ↦ decide (p = xy))
  have hscale_eq : ∀ xy, (xSw xy).inst.scale = xBase.inst.scale := fun xy ↦ by
    dsimp only [xSw, xBase, mkInst]
    rw [CSPInstance.scale_eq, CSPInstance.scale_eq, binSymConstraints_eq, binSymConstraints_eq]
    have hl : ∀ fl, ((deg2SwitchPairs k m posAlpha fl).flatMap fun p ↦
        [mkBinConstraint idx₀ σ p.1 p.2, mkBinConstraint idx₀ σ p.2 p.1]).length =
        2 * (deg2SwitchPairs k m posAlpha fl).length := fun fl ↦ by
      rw [List.length_flatMap]; simp [Nat.mul_comm]
    rw [hl, hl, length_deg2SwitchPairs_eq posAlpha _ (fun _ ↦ false)]
  let w := logWidth (max kW 3) xBase.inst.scale
  have hw_kW : logWidth kW xBase.inst.scale ≤ w := logWidth_mono (le_max_left _ _) le_rfl
  have hw_3 : logWidth 3 xBase.inst.scale ≤ w := logWidth_mono (le_max_right _ _) le_rfl
  obtain ⟨steps, hexec_base, hsteps_le⟩ :=
    hp xBase w hw_kW ((inputFits_encodeCSPInstance xBase.inst).mono hw_3)
  have hsteps_lt : steps < Fintype.card (Fin m × Fin m) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hsteps_le.trans_lt (htime_lt_m2 _ (hb xBase w (by dsimp [xBase, mkInst, N]; nlinarith)
      hw_kW))
  let r₀ := (F[idx₀]).arity; let W_c := 4 * (r₀ + 1)
  have hWc_pos : 0 < W_c := by dsimp [W_c]; omega
  let blocks (xy : Fin m × Fin m) : Finset ℕ :=
    Finset.Ico (3 + (xy.1.val * m + xy.2.val) * W_c) (3 + (xy.1.val * m + xy.2.val + 1) * W_c)
  have hdisj : Pairwise fun a b : Fin m × Fin m ↦ Disjoint (blocks a) (blocks b) :=
    fun a b hab ↦ Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hidx_ne : a.1.val * m + a.2.val ≠ b.1.val * m + b.2.val := fun hEq ↦ by
        have h1 : a.1.val = b.1.val := by
          have hd := congrArg (· / m) hEq
          rw [Nat.mul_comm a.1.val m, Nat.mul_add_div hm1, Nat.div_eq_of_lt a.2.isLt,
            Nat.mul_comm b.1.val m, Nat.mul_add_div hm1, Nat.div_eq_of_lt b.2.isLt] at hd
          omega
        exact hab (Prod.ext (Fin.ext h1) (Fin.ext (Nat.add_left_cancel (h1 ▸ hEq))))
      rw [Finset.mem_Ico] at hz1 hz2
      rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
      · have := Nat.mul_le_mul_right W_c (Nat.add_one_le_iff.mpr hlt); omega
      · have := Nat.mul_le_mul_right W_c (Nat.add_one_le_iff.mpr hgt); omega
  have hmem_agree : ∀ (xy : Fin m × Fin m) (a : ℕ), a ∉ blocks xy →
      (Data.init (encodeCSPInstance (xSw xy).inst) : Data R).mem a =
        (Data.init (encodeCSPInstance xBase.inst) : Data R).mem a := fun xy a ha_not ↦
    deg2Switch_init_mem_agree idx₀ σ hk3 hm1 posAlpha xy a ha_not
  obtain ⟨xy, hexec_sw⟩ := executes_eq_of_disjoint_mem_blocks
    (alt := fun xy ↦ encodeCSPInstance (xSw xy).inst)
    hexec_base blocks hdisj hsteps_lt hmem_agree
  have hw_kW_sw : logWidth kW (xSw xy).inst.scale ≤ w := by rw [hscale_eq xy]; exact hw_kW
  have hw_3_sw : logWidth 3 (xSw xy).inst.scale ≤ w := by rw [hscale_eq xy]; exact hw_3
  obtain ⟨_, hexec_sw_true, _⟩ :=
    hp (xSw xy) w hw_kW_sw ((inputFits_encodeCSPInstance (xSw xy).inst).mono hw_3_sw)
  obtain ⟨t1, m1, hr1, hh1, _⟩ := hexec_sw; obtain ⟨t2, m2, hr2, hh2, _⟩ := hexec_sw_true
  have hval_eq : maxCSPVal k xBase.inst = maxCSPVal k (xSw xy).inst :=
    (runs_halt_unique hr1 hh1 hr2 hh2).2.1
  -- Yet `maxCSPVal k xBase.inst < τ` while `τ ≤ maxCSPVal k (xSw xy).inst`!
  let r_deg := if posAlpha then (k - 1) * m else (N - 1) - (k - 1) * m
  have hiff_base := maxCSPVal_binSymPairs_iff idx₀ σ hσ_deg (r_deg := r_deg) hkN
    (nodup_deg2SwitchPairs hk3 hm1 posAlpha (fun _ ↦ false))
    (ord_deg2SwitchPairs hk3 hm1 posAlpha (fun _ ↦ false))
    (regular_deg2SwitchPairs hk3 hm1 posAlpha (fun _ ↦ false))
  have hiff_sw := maxCSPVal_binSymPairs_iff idx₀ σ hσ_deg (r_deg := r_deg) hkN
    (nodup_deg2SwitchPairs hk3 hm1 posAlpha (fun p ↦ decide (p = xy)))
    (ord_deg2SwitchPairs hk3 hm1 posAlpha (fun p ↦ decide (p = xy)))
    (regular_deg2SwitchPairs hk3 hm1 posAlpha (fun p ↦ decide (p = xy)))
  dsimp only [ψ] at hiff_base hiff_sw
  let τ : ℤ := (if 0 < symAlpha2 ψ then (k.choose 2 : ℤ) * symAlpha2 ψ else 0) +
    symBeta2 ψ * (k : ℤ) * (r_deg : ℤ) +
    symGamma2 ψ * ((deg2SwitchPairs k m posAlpha (fun _ ↦ false)).length : ℤ)
  have hτ_sw_eq : (if 0 < symAlpha2 ψ then (k.choose 2 : ℤ) * symAlpha2 ψ else 0) +
      symBeta2 ψ * (k : ℤ) * (r_deg : ℤ) +
      symGamma2 ψ * ((deg2SwitchPairs k m posAlpha (fun p ↦ decide (p = xy))).length : ℤ) = τ := by
    rw [length_deg2SwitchPairs_eq posAlpha _ (fun _ ↦ false)]
  change (maxCSPVal k xBase.inst : ℤ) ≤ τ ∧ _ at hiff_base
  rw [hτ_sw_eq] at hiff_sw
  change (maxCSPVal k (xSw xy).inst : ℤ) ≤ τ ∧ _ at hiff_sw
  have hsw_ge : τ ≤ (maxCSPVal k (xSw xy).inst : ℤ) := by
    refine hiff_sw.2.mpr ?_
    obtain ⟨S, hScard, hS⟩ := exists_clique_deg2SwitchPairs_single hk3 hm1 xy
    by_cases hpos : 0 < symAlpha2 ψ
    · rw [ite_eq_left hpos, show posAlpha = true from decide_eq_true hpos]; exact ⟨S, hScard, hS⟩
    · rw [ite_eq_right hpos, show posAlpha = false from decide_eq_false hpos]
      refine ⟨S, hScard, fun u hu v hv huv hmem ↦ ?_⟩
      have hm_t := ((mem_deg2SwitchPairs_iff hk3 hm1 true _ u v).mp
        (List.mem_toFinset.mp (hS u hu v hv huv))).2
      have hm_f := ((mem_deg2SwitchPairs_iff hk3 hm1 false _ u v).mp
        (List.mem_toFinset.mp hmem)).2
      simp only [↓reduceIte, Bool.false_eq_true] at hm_t hm_f
      rw [hm_t] at hm_f; exact Bool.false_ne_true hm_f
  have hbase_not : ¬(τ ≤ (maxCSPVal k xBase.inst : ℤ)) := by
    rw [hiff_base.2]
    by_cases hpos : 0 < symAlpha2 ψ
    · rw [ite_eq_left hpos, show posAlpha = true from decide_eq_true hpos]
      exact not_exists_clique_deg2SwitchPairs_false hk3 hm1
    · rw [ite_eq_right hpos, show posAlpha = false from decide_eq_false hpos]
      rintro ⟨S, hScard, hS⟩
      refine not_exists_clique_deg2SwitchPairs_false hk3 hm1 ⟨S, hScard, fun u hu v hv huv ↦ ?_⟩
      refine List.mem_toFinset.mpr ((mem_deg2SwitchPairs_iff hk3 hm1 true _ u v).mpr ⟨huv, ?_⟩)
      simp only [↓reduceIte]
      cases hinG : (if u.val / (2 * m) = v.val / (2 * m) then false
        else if u.val / (2 * m) = 0 ∧ v.val / (2 * m) = 1 then
          decide ((u.val % (2 * m)) % 2 = (v.val % (2 * m)) % 2) == false
        else decide ((u.val % (2 * m)) % 2 = (v.val % (2 * m)) % 2))
      · exact (hS u hu v hv huv (List.mem_toFinset.mpr
          ((mem_deg2SwitchPairs_iff hk3 hm1 false _ u v).mpr ⟨huv, by
            dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, hinG]; rfl⟩))).elim
      · rfl
  exact (hval_eq ▸ hbase_not) hsw_ge

end Papers.arxiv_2505_17314

end
