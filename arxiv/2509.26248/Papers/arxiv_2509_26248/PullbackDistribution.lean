module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.BiasedFourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pull-Back Distribution and Pair-Gluing Lemmas (§4.2–§4.3)

This module proves the core influence-preservation theorem of `arXiv:2509.26248` (§4.2–§4.3,
`s.influence.tex:92-314`):

- **Lemma 4.6** (`lemma:influence:density_larger_in_pullback`, `s.influence.tex:98-122`):
  there is a universal constant `C > 0` such that `ν_p(z) ≥ C · μ_p(z)` for every even-weight
  vector `z ∈ {0, 1}^{2n}` and every `p ∈ (0, 1)`.
- **Lemma 4.7** (`lemma:influence:gluing_first_pair`, `s.influence.tex:130-178`):
  identifying two coordinates preserves influence up to `min(p, 1 - p)` minus the influence of
  the partner coordinate divided by `min(p, 1 - p)`.
- **Lemma 4.8** (`lemma:influence:l2_norm_remains_large_in_pull_back`, `s.influence.tex:184-218`):
  Boolean functions with bounded total influence and large `p`-biased expectation also have
  large expectation under the pull-back distribution `ν_p`.
- **Proposition 1.22** (`proposition:influence:our_main_result`, `s.introduction.tex:293-299`,
  `s.influence.tex:222-314`): for `p ∈ (λ, 1 - λ)`, bounded total influence `I^{(p)}[f] ≤ γ · n`
  implies that any coordinate of influence at least `δ` retains influence at least `τ` under a
  uniformly random 2-to-1 minor with probability at least `τ`.
- Basic API lemmas exported for `InfluencePreservation`: `bernoulliWeight_nonneg`,
  `glueLastPair_of_lt`, `glueLastPair_last`, and `glueLastPair_of_ge`.
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function Cslib.BitString
open scoped BigOperators

/-! ### Combinatorial helpers on Hamming weights, permutations, and `twoToOneMaps` -/

/-- Nonnegativity of `bernoulliWeight` for `p ∈ [0, 1]`. -/
theorem bernoulliWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ι → Bool) :
    0 ≤ bernoulliWeight p x :=
  Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith

/-- Exact weight formula for `bernoulliWeight p x`. -/
theorem bernoulliWeight_eq_pow_weight {m : ℕ} (p : ℝ) (x : Fin m → Bool) :
    bernoulliWeight p x = p ^ weight x * (1 - p) ^ (m - weight x) := by
  unfold bernoulliWeight
  have hpart := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i ↦ x i = true) (f := fun i ↦ if x i then p else 1 - p)).symm
  rw [hpart]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ x i = true),
      (if x i then p else 1 - p) = p ^ weight x := by
    rw [Finset.prod_congr rfl (fun i hi ↦ ite_eq_left (Finset.mem_filter.1 hi).2),
      Finset.prod_const]
    rfl
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ x i = true),
      (if x i then p else 1 - p) = (1 - p) ^ (m - weight x) := by
    rw [Finset.prod_congr rfl (fun i hi ↦ ite_eq_right (Finset.mem_filter.1 hi).2),
      Finset.prod_const]
    congr 1
    have hadd := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i ↦ x i = true) (f := fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hadd
    change (Finset.univ.filter (fun i : Fin m ↦ ¬ x i = true)).card =
      m - (Finset.univ.filter (fun i : Fin m ↦ x i = true)).card
    omega
  rw [h1, h2]

/-- The number of vectors in `{0, 1}^m` of Hamming weight `k` is `m.choose k`. -/
theorem card_filter_weight_eq (m k : ℕ) :
    (Finset.univ.filter (fun x : Fin m → Bool ↦ weight x = k)).card = Nat.choose m k := by
  have hbij : (Finset.univ.filter (fun x : Fin m → Bool ↦ weight x = k)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
    refine Finset.card_bij
      (fun (x : Fin m → Bool) _ ↦ Finset.univ.filter (fun i : Fin m ↦ x i = true))
      ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hx).2⟩
    · intro x _ y _ hxy
      funext i
      have hiff : x i = true ↔ y i = true := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          Finset.ext_iff.1 hxy i
      cases hx : x i <;> cases hy : y i <;> simp_all
    · intro S hS
      refine ⟨fun i ↦ decide (i ∈ S), ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hEq : Finset.univ.filter (fun i : Fin m ↦ decide (i ∈ S) = true) = S := by
          ext i; simp
        change (Finset.univ.filter (fun i : Fin m ↦ decide (i ∈ S) = true)).card = k
        rw [hEq]
        exact (Finset.mem_powersetCard.1 hS).2
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Every 2-to-1 map is surjective. -/
theorem IsTwoToOne.surjective {n : ℕ} {π : Fin (2 * n) → Fin n} (hπ : IsTwoToOne π) :
    Function.Surjective π := by
  intro y
  have hcard : (Finset.univ.filter (fun x ↦ π x = y)).card = 2 := hπ y
  have hne : (Finset.univ.filter (fun x ↦ π x = y)).Nonempty :=
    Finset.card_pos.1 (by omega)
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (Finset.mem_filter.1 hx).2⟩

/-- Pulling back `x : Fin n → Bool` along a 2-to-1 map doubles its Hamming weight. -/
theorem weight_comp_twoToOne {n : ℕ} {π : Fin (2 * n) → Fin n} (hπ : IsTwoToOne π)
    (x : Fin n → Bool) :
    weight (x ∘ π) = 2 * weight x := by
  have hEq : Finset.univ.filter (fun a : Fin (2 * n) ↦ (x ∘ π) a = true) =
      (Finset.univ.filter (fun y : Fin n ↦ x y = true)).biUnion
        (fun y ↦ Finset.univ.filter (fun a : Fin (2 * n) ↦ π a = y)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Function.comp]
    exact ⟨fun h ↦ ⟨π a, h, rfl⟩, fun ⟨y, hy, hay⟩ ↦ hay ▸ hy⟩
  change (Finset.univ.filter (fun a : Fin (2 * n) ↦ (x ∘ π) a = true)).card =
    2 * (Finset.univ.filter (fun y : Fin n ↦ x y = true)).card
  rw [hEq, Finset.card_biUnion]
  · have hfib : ∀ y : Fin n, (Finset.univ.filter (fun a : Fin (2 * n) ↦ π a = y)).card = 2 := hπ
    simp only [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.2 fun a ha₁ ha₂ ↦ hne ?_
    exact ((Finset.mem_filter.1 ha₁).2.symm.trans (Finset.mem_filter.1 ha₂).2)

/-- Pre-composing a 2-to-1 map with a permutation of `Fin (2 * n)` remains 2-to-1. -/
theorem IsTwoToOne.comp_perm {n : ℕ} {π : Fin (2 * n) → Fin n} (hπ : IsTwoToOne π)
    (σ : Equiv.Perm (Fin (2 * n))) :
    IsTwoToOne (π ∘ σ) := by
  intro y
  have hcard : (Finset.univ.filter (fun a : Fin (2 * n) ↦ π (σ a) = y)).card =
      (Finset.univ.filter (fun b : Fin (2 * n) ↦ π b = y)).card := by
    refine Finset.card_bij (fun a _ ↦ σ a) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2⟩
    · intro a₁ _ a₂ _ h; exact σ.injective h
    · intro b hb
      exact ⟨σ.symm b, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.1 hb).2⟩, σ.apply_symm_apply b⟩
  exact hcard.trans (hπ y)

/-- Post-composing a 2-to-1 map with a permutation of `Fin n` remains 2-to-1. -/
theorem IsTwoToOne.perm_comp {n : ℕ} {π : Fin (2 * n) → Fin n} (hπ : IsTwoToOne π)
    (τ : Equiv.Perm (Fin n)) :
    IsTwoToOne (τ ∘ π) := by
  intro y
  have hEq : Finset.univ.filter (fun a : Fin (2 * n) ↦ (τ ∘ π) a = y) =
      Finset.univ.filter (fun a : Fin (2 * n) ↦ π a = τ.symm y) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp,
      Equiv.eq_symm_apply]
  rw [hEq]
  exact hπ (τ.symm y)

/-- Any two Boolean vectors of equal Hamming weight are related by a coordinate permutation. -/
private theorem exists_perm_of_weight_eq {m : ℕ} {z₁ z₂ : Fin m → Bool}
    (hw : weight z₁ = weight z₂) :
    ∃ σ : Equiv.Perm (Fin m), z₁ ∘ σ = z₂ := by
  classical
  let S₁ := Finset.univ.filter (fun i : Fin m ↦ z₁ i = true)
  let S₂ := Finset.univ.filter (fun i : Fin m ↦ z₂ i = true)
  have hS : S₂.card = S₁.card := hw.symm
  have hSc : S₂ᶜ.card = S₁ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hS]
  let eT : ↥S₂ ≃ ↥S₁ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hS)
  let eF : ↥(S₂ᶜ) ≃ ↥(S₁ᶜ) := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hSc)
  let fwd : Fin m → Fin m := fun i ↦
    if hi : i ∈ S₂ then (eT ⟨i, hi⟩).1 else (eF ⟨i, Finset.mem_compl.2 hi⟩).1
  let bwd : Fin m → Fin m := fun j ↦
    if hj : j ∈ S₁ then (eT.symm ⟨j, hj⟩).1 else (eF.symm ⟨j, Finset.mem_compl.2 hj⟩).1
  have hleft : Function.LeftInverse bwd fwd := by
    intro i
    by_cases hi : i ∈ S₂
    · have hmem : (eT ⟨i, hi⟩).1 ∈ S₁ := (eT ⟨i, hi⟩).2
      simp only [fwd, bwd, dite_eq_left hi, dite_eq_left hmem, Subtype.coe_eta,
        Equiv.symm_apply_apply]
    · have hmem : (eF ⟨i, Finset.mem_compl.2 hi⟩).1 ∉ S₁ :=
        Finset.mem_compl.1 (eF ⟨i, Finset.mem_compl.2 hi⟩).2
      simp only [fwd, bwd, dite_eq_right hi, dite_eq_right hmem, Subtype.coe_eta,
        Equiv.symm_apply_apply]
  have hright : Function.RightInverse bwd fwd := by
    intro j
    by_cases hj : j ∈ S₁
    · have hmem : (eT.symm ⟨j, hj⟩).1 ∈ S₂ := (eT.symm ⟨j, hj⟩).2
      simp only [fwd, bwd, dite_eq_left hj, dite_eq_left hmem, Subtype.coe_eta,
        Equiv.apply_symm_apply]
    · have hmem : (eF.symm ⟨j, Finset.mem_compl.2 hj⟩).1 ∉ S₂ :=
        Finset.mem_compl.1 (eF.symm ⟨j, Finset.mem_compl.2 hj⟩).2
      simp only [fwd, bwd, dite_eq_right hj, dite_eq_right hmem, Subtype.coe_eta,
        Equiv.apply_symm_apply]
  refine ⟨⟨fwd, bwd, hleft, hright⟩, ?_⟩
  funext i
  change z₁ (fwd i) = z₂ i
  by_cases hi : i ∈ S₂
  · have h2 : z₂ i = true := (Finset.mem_filter.1 hi).2
    have h1 : z₁ (eT ⟨i, hi⟩).1 = true := (Finset.mem_filter.1 (eT ⟨i, hi⟩).2).2
    simp [fwd, hi, h1, h2]
  · have h2 : z₂ i = false := by
      cases hz : z₂ i
      · rfl
      · exact (hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)).elim
    have h1' : (eF ⟨i, Finset.mem_compl.2 hi⟩).1 ∉ S₁ :=
      Finset.mem_compl.1 (eF ⟨i, Finset.mem_compl.2 hi⟩).2
    have h1 : z₁ (eF ⟨i, Finset.mem_compl.2 hi⟩).1 = false := by
      cases hz : z₁ (eF ⟨i, Finset.mem_compl.2 hi⟩).1
      · rfl
      · exact (h1' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)).elim
    simp [fwd, hi, h1, h2]

/-! ### Lemma 4.6: Pull-back density lower bound (`s.influence.tex:98-122`) -/

/-- Exact formula for `pullbackWeight p z` when `weight z = 2 * k`. -/
theorem pullbackWeight_eq_binom_ratio {n k : ℕ} (p : ℝ) {z : Fin (2 * n) → Bool}
    (hw : weight z = 2 * k) :
    pullbackWeight p z =
      p ^ k * (1 - p) ^ (n - k) *
        ((Nat.choose n k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) := by
  classical
  have hk_le : k ≤ n := by
    have hle : weight z ≤ 2 * n := by
      change (Finset.univ.filter (fun i : Fin (2 * n) ↦ z i = true)).card ≤ 2 * n
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin (2 * n) ↦ z i = true))
    omega
  -- For each `π ∈ twoToOneMaps n`, the inner sum over `x` is either `p^k (1-p)^(n-k)` or `0`.
  have hinner : ∀ π ∈ twoToOneMaps n,
      (∑ x : Fin n → Bool, if x ∘ π = z then bernoulliWeight p x else 0) =
        if (∃ x : Fin n → Bool, x ∘ π = z) then p ^ k * (1 - p) ^ (n - k) else 0 := by
    intro π hπ
    have hπ2 : IsTwoToOne π := mem_twoToOneMaps_iff.1 hπ
    by_cases hex : ∃ x : Fin n → Bool, x ∘ π = z
    · obtain ⟨x₀, hx₀⟩ := hex
      rw [ite_eq_left ⟨x₀, hx₀⟩]
      have huniq : ∀ x : Fin n → Bool, x ∘ π = z → x = x₀ := fun x hx ↦ by
        funext y
        obtain ⟨a, ha⟩ := hπ2.surjective y
        have h1 := congrFun hx a
        have h2 := congrFun hx₀ a
        simpa [Function.comp, ha] using h1.trans h2.symm
      rw [Finset.sum_eq_single x₀]
      · rw [ite_eq_left hx₀, bernoulliWeight_eq_pow_weight]
        have hwx : weight x₀ = k := by
          have := weight_comp_twoToOne hπ2 x₀
          rw [hx₀, hw] at this
          omega
        rw [hwx]
      · intro x _ hne
        rw [ite_eq_right fun h ↦ hne (huniq x h)]
      · intro h; exact (h (Finset.mem_univ x₀)).elim
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [ite_eq_right fun h ↦ hex ⟨x, h⟩]
  -- Count of 2-to-1 maps consistent with a given vector `z'` depends only on `weight z'`.
  let consistentCount (z' : Fin (2 * n) → Bool) : ℕ :=
    ((twoToOneMaps n).filter (fun π ↦ ∃ x : Fin n → Bool, x ∘ π = z')).card
  have hcount_eq : ∀ z₁ z₂ : Fin (2 * n) → Bool,
      weight z₁ = weight z₂ → consistentCount z₁ = consistentCount z₂ := by
    intro z₁ z₂ hw12
    obtain ⟨σ, hσ⟩ := exists_perm_of_weight_eq hw12
    refine Finset.card_bij (fun π _ ↦ π ∘ σ) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨mem_twoToOneMaps_iff.2 ((mem_twoToOneMaps_iff.1 hπ.1).comp_perm σ), ?_⟩
      obtain ⟨x, hx⟩ := hπ.2
      exact ⟨x, by ext a; simpa [Function.comp] using (congrFun hx (σ a)).trans (congrFun hσ a)⟩
    · intro π₁ _ π₂ _ h
      funext a
      have := congrFun h (σ.symm a)
      simpa [Function.comp] using this
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨π ∘ σ.symm, Finset.mem_filter.2
        ⟨mem_twoToOneMaps_iff.2 ((mem_twoToOneMaps_iff.1 hπ.1).comp_perm σ.symm), ?_⟩, ?_⟩
      · obtain ⟨x, hx⟩ := hπ.2
        refine ⟨x, ?_⟩
        funext a
        have h1 := congrFun hx (σ.symm a)
        have h2 := congrFun hσ (σ.symm a)
        simpa [Function.comp] using h1.trans h2.symm
      · funext a; simp [Function.comp]
  -- Double counting pairs `(π, z')` with `weight z' = 2 * k` and `∃ x, x ∘ π = z'`.
  have hdouble : Nat.choose (2 * n) (2 * k) * consistentCount z =
      (twoToOneMaps n).card * Nat.choose n k := by
    have hL : ∑ z' ∈ Finset.univ.filter (fun z' : Fin (2 * n) → Bool ↦ weight z' = 2 * k),
        consistentCount z' = Nat.choose (2 * n) (2 * k) * consistentCount z := by
      rw [Finset.sum_congr rfl fun z' hz' ↦
        hcount_eq z' z ((Finset.mem_filter.1 hz').2.trans hw.symm),
        Finset.sum_const, smul_eq_mul, card_filter_weight_eq]
    have hR : ∑ z' ∈ Finset.univ.filter (fun z' : Fin (2 * n) → Bool ↦ weight z' = 2 * k),
        consistentCount z' = (twoToOneMaps n).card * Nat.choose n k := by
      calc ∑ z' ∈ Finset.univ.filter (fun z' : Fin (2 * n) → Bool ↦ weight z' = 2 * k),
            consistentCount z'
          = ∑ z' ∈ Finset.univ.filter (fun z' : Fin (2 * n) → Bool ↦ weight z' = 2 * k),
              ∑ π ∈ twoToOneMaps n, if (∃ x : Fin n → Bool, x ∘ π = z') then 1 else 0 := by
                refine Finset.sum_congr rfl fun z' _ ↦ ?_
                simp only [consistentCount, Finset.card_filter]
        _ = ∑ π ∈ twoToOneMaps n,
              ∑ z' ∈ Finset.univ.filter (fun z' : Fin (2 * n) → Bool ↦ weight z' = 2 * k),
                if (∃ x : Fin n → Bool, x ∘ π = z') then 1 else 0 := Finset.sum_comm
        _ = ∑ π ∈ twoToOneMaps n, Nat.choose n k := by
              refine Finset.sum_congr rfl fun π hπ ↦ ?_
              have hπ2 : IsTwoToOne π := mem_twoToOneMaps_iff.1 hπ
              rw [← Finset.card_filter, ← card_filter_weight_eq n k]
              refine (Finset.card_bij (fun (x : Fin n → Bool) _ ↦ x ∘ π) ?_ ?_ ?_).symm
              · intro x hx
                refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ⟨x, rfl⟩⟩
                rw [weight_comp_twoToOne hπ2, (Finset.mem_filter.1 hx).2]
              · intro x₁ _ x₂ _ h
                funext y
                obtain ⟨a, ha⟩ := hπ2.surjective y
                simpa [Function.comp, ha] using congrFun h a
              · intro z' hz'
                rw [Finset.mem_filter, Finset.mem_filter] at hz'
                obtain ⟨x, hx⟩ := hz'.2
                refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hx⟩
                have := weight_comp_twoToOne hπ2 x
                rw [hx, hz'.1.2] at this
                omega
        _ = (twoToOneMaps n).card * Nat.choose n k := by
              rw [Finset.sum_const, smul_eq_mul]
    exact hL.symm.trans hR
  have h2to1_pos : (0 : ℝ) < ((twoToOneMaps n).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (twoToOneMaps_nonempty n))
  have hch_pos : (0 : ℝ) < (Nat.choose (2 * n) (2 * k) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hratio : (consistentCount z : ℝ) / ((twoToOneMaps n).card : ℝ) =
      (Nat.choose n k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) := by
    have hcast : (Nat.choose (2 * n) (2 * k) : ℝ) * (consistentCount z : ℝ) =
        ((twoToOneMaps n).card : ℝ) * (Nat.choose n k : ℝ) := by
      exact_mod_cast hdouble
    rw [div_eq_div_iff h2to1_pos.ne' hch_pos.ne']
    linarith
  rw [pullbackWeight_eq, Finset.sum_congr rfl hinner, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm (consistentCount z : ℝ),
    mul_div_assoc, hratio]

/-- Gibbs / AM-GM inequality: `p^k (1 - p)^(n - k) ≤ k^k (n - k)^(n - k) / n^n` for `0 < k < n`. -/
private theorem bernoulli_pow_le_entropy_max {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p ^ k * (1 - p) ^ (n - k) ≤
      (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hq0 : 0 < (k : ℝ) / (n : ℝ) := div_pos hk_pos hn_pos
  have hq1 : 0 < ((n - k : ℕ) : ℝ) / (n : ℝ) := div_pos hnk_pos hn_pos
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hsum_q : (k : ℝ) / (n : ℝ) + ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hkn.le, div_self hn_pos.ne']
  have hrhs_eq : (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n =
      ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) := by
    rw [div_pow, div_pow, ← mul_div_mul_comm, ← pow_add, Nat.add_sub_of_le hkn.le]
  rw [hrhs_eq]
  have hlog1 : Real.log (p / ((k : ℝ) / (n : ℝ))) ≤ p / ((k : ℝ) / (n : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  have hlog2 : Real.log ((1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ))) ≤
      (1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1p hq1)
  have hkl : (k : ℝ) * Real.log (p / ((k : ℝ) / (n : ℝ))) +
      ((n - k : ℕ) : ℝ) * Real.log ((1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ))) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hlog1 hk_pos.le
    have h2 := mul_le_mul_of_nonneg_left hlog2 hnk_pos.le
    have hcalc : (k : ℝ) * (p / ((k : ℝ) / (n : ℝ)) - 1) +
        ((n - k : ℕ) : ℝ) * ((1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ)) - 1) = 0 := by
      have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
      field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne']
      rw [hsub]
      ring
    linarith
  have hLHS_pos : 0 < p ^ k * (1 - p) ^ (n - k) := mul_pos (pow_pos hp0 k) (pow_pos h1p (n - k))
  have hRHS_pos : 0 < ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) :=
    mul_pos (pow_pos hq0 k) (pow_pos hq1 (n - k))
  rw [← Real.log_le_log_iff hLHS_pos hRHS_pos]
  have hlog_sub : Real.log (p ^ k * (1 - p) ^ (n - k)) -
      Real.log (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) =
      (k : ℝ) * Real.log (p / ((k : ℝ) / (n : ℝ))) +
        ((n - k : ℕ) : ℝ) * Real.log ((1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ))) := by
    rw [Real.log_mul (pow_pos hp0 k).ne' (pow_pos h1p (n - k)).ne',
      Real.log_mul (pow_pos hq0 k).ne' (pow_pos hq1 (n - k)).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div hp0.ne' hq0.ne', Real.log_div h1p.ne' hq1.ne']
    ring
  linarith

/-- Explicit Stirling lower bound on the binomial ratio `C(n, k) / C(2n, 2k)` for `0 < k < n`. -/
private theorem choose_ratio_ge_stirling {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (Real.sqrt Real.pi / (Real.exp 1 / Real.sqrt 2)) ^ 3 *
      ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n) ≤
      (Nat.choose n k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) := by
  have hfac_eq : ∀ m : ℕ, 0 < m →
      (m.factorial : ℝ) =
        Stirling.stirlingSeq m * (Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hden_pos : 0 < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
    unfold Stirling.stirlingSeq
    exact (div_mul_cancel₀ _ hden_pos.ne').symm
  have hseq_lo : ∀ m : ℕ, 0 < m → Real.sqrt Real.pi ≤ Stirling.stirlingSeq m :=
    fun m hm ↦ Stirling.sqrt_pi_le_stirlingSeq (Nat.pos_iff_ne_zero.1 hm)
  have hseq_hi : ∀ m : ℕ, 0 < m → Stirling.stirlingSeq m ≤ Real.exp 1 / Real.sqrt 2 := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hm) with ⟨m', rfl⟩
    rw [← Stirling.stirlingSeq_one]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m')
  have hseq_pos : ∀ m : ℕ, 0 < m → 0 < Stirling.stirlingSeq m := by
    intro m hm
    exact lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos) (hseq_lo m hm)
  have hn0 : 0 < n := by omega
  have hnk0 : 0 < n - k := by omega
  have h2k0 : 0 < 2 * k := by omega
  have h2nk0 : 0 < 2 * (n - k) := by omega
  have h2n0 : 0 < 2 * n := by omega
  have hch_eq : (Nat.choose n k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) =
      ((n.factorial : ℝ) * ((2 * k).factorial : ℝ) * ((2 * (n - k)).factorial : ℝ)) /
        ((k.factorial : ℝ) * ((n - k).factorial : ℝ) * ((2 * n).factorial : ℝ)) := by
    have h1 : (Nat.choose n k : ℝ) =
        (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      have := Nat.choose_mul_factorial_mul_factorial hkn.le
      have hcast : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast this
      have hden : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hden, ← mul_assoc]; exact hcast
    have h2 : (Nat.choose (2 * n) (2 * k) : ℝ) =
        ((2 * n).factorial : ℝ) / (((2 * k).factorial : ℝ) * ((2 * (n - k)).factorial : ℝ)) := by
      have hle : 2 * k ≤ 2 * n := by omega
      have hsub : 2 * n - 2 * k = 2 * (n - k) := by omega
      have := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at this
      have hcast : (Nat.choose (2 * n) (2 * k) : ℝ) * ((2 * k).factorial : ℝ) *
          ((2 * (n - k)).factorial : ℝ) = ((2 * n).factorial : ℝ) := by exact_mod_cast this
      have hden : ((2 * k).factorial : ℝ) * ((2 * (n - k)).factorial : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hden, ← mul_assoc]; exact hcast
    rw [h1, h2, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
    ring
  rw [hch_eq, hfac_eq n hn0, hfac_eq (2 * k) h2k0, hfac_eq (2 * (n - k)) h2nk0,
    hfac_eq k hk0, hfac_eq (n - k) hnk0, hfac_eq (2 * n) h2n0]
  -- Split into Stirling-sequence factor × √2 × (k^k (n-k)^(n-k) / n^n).
  have hsqrt : (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) *
      Real.sqrt (2 * ((2 * (n - k) : ℕ) : ℝ))) /
      (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) *
        Real.sqrt (2 * ((2 * n : ℕ) : ℝ))) = Real.sqrt 2 := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk0
    have hnkR : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.2 hnk0
    have h2n_eq : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * (n : ℝ)) := by
      push_cast; rw [← Real.sqrt_mul (by positivity)]
    have h2k_eq : Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * (k : ℝ)) := by
      push_cast; rw [← Real.sqrt_mul (by positivity)]
    have h2nk_eq : Real.sqrt (2 * ((2 * (n - k) : ℕ) : ℝ)) =
        Real.sqrt 2 * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) := by
      push_cast; rw [← Real.sqrt_mul (by positivity)]
    rw [h2n_eq, h2k_eq, h2nk_eq]
    have hne1 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hne2 : Real.sqrt (2 * (k : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hne3 : Real.sqrt (2 * ((n - k : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hne4 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp [hne1, hne2, hne3, hne4]
  have hpow : (((n : ℝ) / Real.exp 1) ^ n * (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) *
      (((2 * (n - k) : ℕ) : ℝ) / Real.exp 1) ^ (2 * (n - k))) /
      (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
        (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) =
      (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n := by
    have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn0).ne'
    have hkR : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk0).ne'
    have hnkR : ((n - k : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.2 hnk0).ne'
    have heR : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hexp_sum : 2 * k + 2 * (n - k) = 2 * n := by omega
    have hexp_sum1 : k + (n - k) = n := by omega
    simp only [Nat.cast_mul, Nat.cast_ofNat, div_pow, mul_pow]
    have h2pow : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * (n - k)) = (2 : ℝ) ^ (2 * n) := by
      rw [← pow_add, hexp_sum]
    have hepow1 : Real.exp 1 ^ (2 * k) * Real.exp 1 ^ (2 * (n - k)) = Real.exp 1 ^ (2 * n) := by
      rw [← pow_add, hexp_sum]
    have hepow2 : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := by
      rw [← pow_add, hexp_sum1]
    have hk2 : (k : ℝ) ^ (2 * k) = (k : ℝ) ^ k * (k : ℝ) ^ k := by rw [← pow_add, two_mul]
    have hnk2 : ((n - k : ℕ) : ℝ) ^ (2 * (n - k)) =
        ((n - k : ℕ) : ℝ) ^ (n - k) * ((n - k : ℕ) : ℝ) ^ (n - k) := by rw [← pow_add, two_mul]
    have hn2 : (n : ℝ) ^ (2 * n) = (n : ℝ) ^ n * (n : ℝ) ^ n := by rw [← pow_add, two_mul]
    field_simp [hnR, hkR, hnkR, heR]
    rw [hk2, hnk2, hn2]
    have h1 : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * (n - k)) = (2 : ℝ) ^ (2 * n) := h2pow
    have h2 : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := hepow2
    have h3 : Real.exp 1 ^ (2 * k) * Real.exp 1 ^ (2 * (n - k)) = Real.exp 1 ^ (2 * n) := hepow1
    linear_combination
      (n : ℝ) ^ n * (n : ℝ) ^ n * (k : ℝ) ^ k * (k : ℝ) ^ k *
        ((n - k : ℕ) : ℝ) ^ (n - k) * ((n - k : ℕ) : ℝ) ^ (n - k) *
        Real.exp 1 ^ (2 * n) * (Real.exp 1 ^ k * Real.exp 1 ^ (n - k)) * h1 +
      (n : ℝ) ^ n * (n : ℝ) ^ n * (k : ℝ) ^ k * (k : ℝ) ^ k *
        ((n - k : ℕ) : ℝ) ^ (n - k) * ((n - k : ℕ) : ℝ) ^ (n - k) *
        (2 : ℝ) ^ (2 * n) * Real.exp 1 ^ (2 * n) * h2 -
      (n : ℝ) ^ n * (n : ℝ) ^ n * (k : ℝ) ^ k * (k : ℝ) ^ k *
        ((n - k : ℕ) : ℝ) ^ (n - k) * ((n - k : ℕ) : ℝ) ^ (n - k) *
        (2 : ℝ) ^ (2 * n) * Real.exp 1 ^ n * h3
  have hfactor :
      (Stirling.stirlingSeq n * (Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n) *
        (Stirling.stirlingSeq (2 * k) *
          (Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) * (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k))) *
        (Stirling.stirlingSeq (2 * (n - k)) *
          (Real.sqrt (2 * ((2 * (n - k) : ℕ) : ℝ)) *
            (((2 * (n - k) : ℕ) : ℝ) / Real.exp 1) ^ (2 * (n - k))))) /
      (Stirling.stirlingSeq k * (Real.sqrt (2 * k) * ((k : ℝ) / Real.exp 1) ^ k) *
        (Stirling.stirlingSeq (n - k) *
          (Real.sqrt (2 * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) *
        (Stirling.stirlingSeq (2 * n) *
          (Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) * (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)))) =
      ((Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
          Stirling.stirlingSeq (2 * (n - k))) /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (2 * n))) *
      Real.sqrt 2 * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n) := by
    rw [← hsqrt, ← hpow]
    ring
  rw [hfactor]
  have hstirl : (Real.sqrt Real.pi / (Real.exp 1 / Real.sqrt 2)) ^ 3 ≤
      (Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
        Stirling.stirlingSeq (2 * (n - k))) /
      (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (2 * n)) := by
    have hnum : (Real.sqrt Real.pi) ^ 3 ≤
        Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
          Stirling.stirlingSeq (2 * (n - k)) := by
      have h1 := hseq_lo n hn0
      have h2 := hseq_lo (2 * k) h2k0
      have h3 := hseq_lo (2 * (n - k)) h2nk0
      have hpi : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
      have h12 : Real.sqrt Real.pi * Real.sqrt Real.pi ≤
          Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) :=
        mul_le_mul h1 h2 hpi (hseq_pos n hn0).le
      calc (Real.sqrt Real.pi) ^ 3
          = Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi := by ring
        _ ≤ Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
            Stirling.stirlingSeq (2 * (n - k)) :=
              mul_le_mul h12 h3 hpi (mul_nonneg (hseq_pos n hn0).le (hseq_pos (2 * k) h2k0).le)
    have hden : Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) *
          Stirling.stirlingSeq (2 * n) ≤ (Real.exp 1 / Real.sqrt 2) ^ 3 := by
      have h1 := hseq_hi k hk0
      have h2 := hseq_hi (n - k) hnk0
      have h3 := hseq_hi (2 * n) h2n0
      have he : 0 ≤ Real.exp 1 / Real.sqrt 2 := by positivity
      have h12 : Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) ≤
          (Real.exp 1 / Real.sqrt 2) * (Real.exp 1 / Real.sqrt 2) :=
        mul_le_mul h1 h2 (hseq_pos (n - k) hnk0).le he
      calc Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (2 * n)
          ≤ (Real.exp 1 / Real.sqrt 2) * (Real.exp 1 / Real.sqrt 2) *
              (Real.exp 1 / Real.sqrt 2) :=
                mul_le_mul h12 h3 (hseq_pos (2 * n) h2n0).le (mul_nonneg he he)
        _ = (Real.exp 1 / Real.sqrt 2) ^ 3 := by ring
    rw [div_pow]
    exact div_le_div₀
      (mul_nonneg (mul_nonneg (hseq_pos n hn0).le (hseq_pos (2 * k) h2k0).le)
        (hseq_pos (2 * (n - k)) h2nk0).le) hnum
      (mul_pos (mul_pos (hseq_pos k hk0) (hseq_pos (n - k) hnk0)) (hseq_pos (2 * n) h2n0)) hden
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hbase_nn : 0 ≤ (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n := by positivity
  calc (Real.sqrt Real.pi / (Real.exp 1 / Real.sqrt 2)) ^ 3 *
        ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n)
      ≤ ((Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
          Stirling.stirlingSeq (2 * (n - k))) /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (2 * n))) *
        1 * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hstirl hbase_nn
    _ ≤ ((Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
          Stirling.stirlingSeq (2 * (n - k))) /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (2 * n))) *
        Real.sqrt 2 * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ hbase_nn
          exact mul_le_mul_of_nonneg_left hsqrt2_ge (div_nonneg
            (mul_nonneg (mul_nonneg (hseq_pos n hn0).le (hseq_pos (2 * k) h2k0).le)
              (hseq_pos (2 * (n - k)) h2nk0).le)
            (mul_nonneg (mul_nonneg (hseq_pos k hk0).le (hseq_pos (n - k) hnk0).le)
              (hseq_pos (2 * n) h2n0).le))

/-- **Lemma 4.6** (`lemma:influence:density_larger_in_pullback`, `s.influence.tex:98-122`):
there exists a universal constant `C > 0` such that `ν_p(z) ≥ C · μ_p(z)` for every `p ∈ (0, 1)`,
every `n ≥ 1`, and every even-weight vector `z : Fin (2 * n) → Bool`. -/
theorem pullbackWeight_ge_const_mul_bernoulliWeight :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (p : ℝ), 0 < p → p < 1 →
      ∀ (z : Fin (2 * n) → Bool), Even (weight z) →
        C * bernoulliWeight p z ≤ pullbackWeight p z := by
  let C : ℝ := min 1 ((Real.sqrt Real.pi / (Real.exp 1 / Real.sqrt 2)) ^ 3)
  have hC_pos : 0 < C := lt_min zero_lt_one (by positivity)
  refine ⟨C, hC_pos, fun n _ p hp0 hp1 z heven ↦ ?_⟩
  obtain ⟨k, hk⟩ := heven
  have hw : weight z = 2 * k := by omega
  have hk_le : k ≤ n := by
    have hle : weight z ≤ 2 * n := by
      change (Finset.univ.filter (fun i : Fin (2 * n) ↦ z i = true)).card ≤ 2 * n
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin (2 * n) ↦ z i = true))
    omega
  rw [pullbackWeight_eq_binom_ratio p hw, bernoulliWeight_eq_pow_weight, hw]
  have h2sub : 2 * n - 2 * k = 2 * (n - k) := by omega
  rw [h2sub]
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hpow2 : p ^ (2 * k) * (1 - p) ^ (2 * (n - k)) =
      (p ^ k * (1 - p) ^ (n - k)) * (p ^ k * (1 - p) ^ (n - k)) := by
    rw [two_mul, pow_add, two_mul, pow_add]; ring
  rw [hpow2]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right,
      Nat.cast_one, div_one, mul_one]
    have hC1 : C ≤ 1 := min_le_left _ _
    have hle1 : (1 - p) ^ n ≤ 1 := pow_le_one₀ h1p.le (by linarith)
    calc C * ((1 - p) ^ n * (1 - p) ^ n)
        ≤ 1 * ((1 - p) ^ n * 1) := by
          refine mul_le_mul hC1 (mul_le_mul_of_nonneg_left hle1 (pow_nonneg h1p.le n))
            (by positivity) zero_le_one
      _ = (1 - p) ^ n := by ring
  · by_cases hkn : k = n
    · subst hkn
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, div_one]
      have hC1 : C ≤ 1 := min_le_left _ _
      have hle1 : p ^ k ≤ 1 := pow_le_one₀ hp0.le hp1.le
      calc C * (p ^ k * p ^ k)
          ≤ 1 * (p ^ k * 1) := by
            refine mul_le_mul hC1 (mul_le_mul_of_nonneg_left hle1 (pow_nonneg hp0.le k))
              (by positivity) zero_le_one
        _ = p ^ k := by ring
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
      have hC2 : C ≤ (Real.sqrt Real.pi / (Real.exp 1 / Real.sqrt 2)) ^ 3 := min_le_right _ _
      have h1 := bernoulli_pow_le_entropy_max hk_pos hk_lt hp0 hp1
      have h2 := choose_ratio_ge_stirling hk_pos hk_lt
      have hbase_nn : 0 ≤ (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n := by
        positivity
      have hstep : C * (p ^ k * (1 - p) ^ (n - k)) ≤
          (Nat.choose n k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) :=
        calc C * (p ^ k * (1 - p) ^ (n - k))
            ≤ (Real.sqrt Real.pi / (Real.exp 1 / Real.sqrt 2)) ^ 3 *
                ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n) :=
              mul_le_mul hC2 h1 (by positivity) (by positivity)
          _ ≤ (Nat.choose n k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) := h2
      have hfac_nn : 0 ≤ p ^ k * (1 - p) ^ (n - k) := by positivity
      calc C * ((p ^ k * (1 - p) ^ (n - k)) * (p ^ k * (1 - p) ^ (n - k)))
          = (p ^ k * (1 - p) ^ (n - k)) * (C * (p ^ k * (1 - p) ^ (n - k))) := by ring
        _ ≤ (p ^ k * (1 - p) ^ (n - k)) *
            ((Nat.choose n k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep hfac_nn

/-! ### Symmetry of `biasedInfluence` and Lemma 4.7 (`s.influence.tex:130-178`) -/

/-- Permuting coordinates permutes `biasedInfluence` identically. -/
theorem biasedInfluence_minor_perm {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    biasedInfluence p (minor f σ) (σ i) = biasedInfluence p f i := by
  rw [biasedInfluence_eq_mul_expect_sq_flip, biasedInfluence_eq_mul_expect_sq_flip]
  congr 1
  unfold bernoulliAverage
  refine Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl Bool))
    (fun x ↦ bernoulliWeight p x *
      (minor f σ x - minor f σ (update x (σ i) (!x (σ i)))) ^ 2) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hwt : bernoulliWeight p (fun j ↦ x (σ.symm j)) = bernoulliWeight p x := by
    unfold bernoulliWeight
    exact Fintype.prod_equiv σ.symm (fun j ↦ if x (σ.symm j) then p else 1 - p)
      (fun j ↦ if x j then p else 1 - p) (fun _ ↦ rfl)
  have hcomp : (fun j ↦ x (σ.symm j)) ∘ σ = x := by funext j; simp [Function.comp]
  have hupd : (update (fun j ↦ x (σ.symm j)) (σ i) (!x (σ.symm (σ i)))) ∘ σ =
      update x i (!x i) := by
    funext j
    simp only [Function.comp, Equiv.symm_apply_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [update_of_ne hji, update_of_ne (σ.injective.ne hji)]
  have hfun : (Equiv.arrowCongr σ (Equiv.refl Bool)) x = fun j ↦ x (σ.symm j) := by
    funext j; simp [Equiv.arrowCongr]
  rw [hfun]
  simp only [minor, hwt, hcomp, hupd]

/-- Total influence is invariant under coordinate permutations. -/
theorem biasedTotalInfluence_minor_perm {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    biasedTotalInfluence p (minor f σ) = biasedTotalInfluence p f := by
  rw [biasedTotalInfluence_eq_sum, biasedTotalInfluence_eq_sum]
  exact (Fintype.sum_equiv σ (fun i ↦ biasedInfluence p f i)
    (fun j ↦ biasedInfluence p (minor f σ) j)
    (fun i ↦ (biasedInfluence_minor_perm p f σ i).symm)).symm

/-- Complementing all input bits swaps `p` with `1 - p` and preserves `biasedInfluence`. -/
theorem biasedInfluence_comp_not {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    biasedInfluence (1 - p) (fun x ↦ f (fun j ↦ !x j)) i = biasedInfluence p f i := by
  rw [biasedInfluence_eq_mul_expect_sq_flip, biasedInfluence_eq_mul_expect_sq_flip]
  have hp : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
  rw [hp]
  congr 1
  unfold bernoulliAverage
  let eNot : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x j ↦ !x j
      invFun := fun x j ↦ !x j
      left_inv := fun x ↦ by funext j; simp
      right_inv := fun x ↦ by funext j; simp }
  refine (Equiv.sum_comp eNot (fun x ↦ bernoulliWeight (1 - p) x *
    (f (fun j ↦ !x j) - f (fun j ↦ !update x i (!x i) j)) ^ 2)).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hwt : bernoulliWeight (1 - p) (eNot x) = bernoulliWeight p x := by
    unfold bernoulliWeight
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases hx : x j <;> simp [eNot, hx]
  have he1 : (fun j ↦ !(eNot x) j) = x := by funext j; simp [eNot]
  have he2 : (fun j ↦ !update (eNot x) i (!(eNot x) i) j) = update x i (!x i) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [eNot]
    · simp [eNot, update_of_ne hji]
  rw [hwt, he1, he2]

/-- The canonical gluing map `Fin (m + 2) → Fin (m + 1)` identifying the last two coordinates
`m` and `m + 1` to `m` while fixing `0, …, m - 1`. -/
@[expose] def glueLastPair (m : ℕ) : Fin (m + 2) → Fin (m + 1) :=
  fun i ↦ if h : i.1 < m + 1 then ⟨i.1, h⟩ else Fin.last m

/-- `glueLastPair m` fixes coordinates strictly below `m + 1` in value. -/
theorem glueLastPair_of_lt {m : ℕ} {i : Fin (m + 2)} (hi : i.1 < m + 1) :
    glueLastPair m i = ⟨i.1, hi⟩ :=
  dite_eq_left hi

/-- `glueLastPair m` maps `Fin.last (m + 1)` to `Fin.last m`. -/
theorem glueLastPair_last (m : ℕ) :
    glueLastPair m (Fin.last (m + 1)) = Fin.last m := by
  simp [glueLastPair]

/-- `glueLastPair m` maps every coordinate `i` with `m ≤ i.1` to `Fin.last m`. -/
theorem glueLastPair_of_ge {m : ℕ} {i : Fin (m + 2)} (hi : m ≤ i.1) :
    glueLastPair m i = Fin.last m := by
  ext
  by_cases hlt : i.1 < m + 1
  · rw [glueLastPair_of_lt hlt]; simp; omega
  · simp [glueLastPair, hlt]

/-- **Lemma 4.7** (case `p ≤ 1/2`): gluing the last two coordinates preserves influence. -/
private theorem biasedInfluence_glueLastPair_le_half {m : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (f : (Fin (m + 2) → Bool) → Bool) :
    p * biasedInfluence p (fun x ↦ bitVal ℝ (f x)) ⟨m, by omega⟩ -
      (1 / p) * biasedInfluence p (fun x ↦ bitVal ℝ (f x)) (Fin.last (m + 1)) ≤
      biasedInfluence p (fun x ↦ bitVal ℝ (minor f (glueLastPair m) x)) (Fin.last m) := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hpp1 : p ≤ 1 - p := by linarith
  let i₁ : Fin (m + 2) := ⟨m, by omega⟩
  let i₂ : Fin (m + 2) := Fin.last (m + 1)
  have hi12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₁, i₂] at this
  let Piv1 : Finset (Fin (m + 2) → Bool) :=
    Finset.univ.filter (fun x ↦ f x ≠ f (update x i₁ (!x i₁)))
  let Piv2 : Finset (Fin (m + 2) → Bool) :=
    Finset.univ.filter (fun x ↦ f x ≠ f (update x i₂ (!x i₂)))
  let Same : Finset (Fin (m + 2) → Bool) :=
    Finset.univ.filter (fun x ↦ x i₁ = x i₂)
  let Diff : Finset (Fin (m + 2) → Bool) :=
    Finset.univ.filter (fun x ↦ x i₁ ≠ x i₂)
  -- Express `Inf_i[f]` via `μ_p(Piv(i))`.
  have hInf1 : biasedInfluence p (fun x ↦ bitVal ℝ (f x)) i₁ =
      p * (1 - p) * ∑ x ∈ Piv1, bernoulliWeight p x := by
    rw [biasedInfluence_bool_eq_mul_prob_flip]
    congr 1
    unfold bernoulliAverage
    simp [Piv1, Finset.sum_filter]
  have hInf2 : biasedInfluence p (fun x ↦ bitVal ℝ (f x)) i₂ =
      p * (1 - p) * ∑ x ∈ Piv2, bernoulliWeight p x := by
    rw [biasedInfluence_bool_eq_mul_prob_flip]
    congr 1
    unfold bernoulliAverage
    simp [Piv2, Finset.sum_filter]
  -- Flipping `i₁` bijects `Piv1 ∩ Diff` onto `Piv1 ∩ Same` with weight ratio `≥ p / (1 - p)`.
  have hweight_flip : ∀ x : Fin (m + 2) → Bool,
      (p / (1 - p)) * bernoulliWeight p x ≤ bernoulliWeight p (update x i₁ (!x i₁)) := by
    intro x
    rw [bernoulliWeight_split p i₁ x, bernoulliWeight_split p i₁ (update x i₁ (!x i₁))]
    have hrest : ∏ j ∈ Finset.univ.erase i₁, (if update x i₁ (!x i₁) j then p else 1 - p) =
        ∏ j ∈ Finset.univ.erase i₁, (if x j then p else 1 - p) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i₁, (if x j then p else 1 - p) :=
      Finset.prod_nonneg fun j _ ↦ by split_ifs <;> linarith
    rw [hrest, update_self, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hrest_nn
    cases x i₁
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      rw [div_mul_cancel₀ p h1p.ne']
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      rw [div_mul_eq_mul_div, div_le_iff₀ h1p]
      nlinarith
  have hSame_ge_Diff : (p / (1 - p)) * ∑ x ∈ Piv1 ∩ Diff, bernoulliWeight p x ≤
      ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x := by
    rw [Finset.mul_sum]
    have hbij : ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x =
        ∑ x ∈ Piv1 ∩ Diff, bernoulliWeight p (update x i₁ (!x i₁)) := by
      refine (Finset.sum_nbij (fun x ↦ update x i₁ (!x i₁)) ?_ ?_ ?_ ?_).symm
      · intro x hx
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx ⊢
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
        · have hff : update (update x i₁ (!x i₁)) i₁ (!(update x i₁ (!x i₁) i₁)) = x := by
            funext j
            by_cases hji : j = i₁
            · subst hji; simp
            · simp [update_of_ne hji]
          rw [hff]
          exact hx.1.2.symm
        · rw [update_self, update_of_ne hi12.symm]
          cases h1 : x i₁ <;> cases h2 : x i₂ <;> simp_all
      · intro x _ y _ hxy
        funext j
        by_cases hji : j = i₁
        · subst hji
          have := congrFun hxy i₁
          simp only [update_self, Bool.not_inj_iff] at this
          exact this
        · have := congrFun hxy j
          simpa [update_of_ne hji] using this
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hy
        refine ⟨update y i₁ (!y i₁), Finset.mem_inter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
        · have hff : update (update y i₁ (!y i₁)) i₁ (!(update y i₁ (!y i₁) i₁)) = y := by
            funext j
            by_cases hji : j = i₁
            · subst hji; simp
            · simp [update_of_ne hji]
          rw [hff]
          exact hy.1.2.symm
        · rw [update_self, update_of_ne hi12.symm]
          cases h1 : y i₁ <;> cases h2 : y i₂ <;> simp_all
        · funext j
          by_cases hji : j = i₁
          · subst hji; simp
          · simp [update_of_ne hji]
      · intro x _; rfl
    rw [hbij]
    exact Finset.sum_le_sum fun x _ ↦ hweight_flip x
  have hPiv1_split : ∑ x ∈ Piv1, bernoulliWeight p x =
      (∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x) + (∑ x ∈ Piv1 ∩ Diff, bernoulliWeight p x) := by
    have hdisj : Disjoint (Piv1 ∩ Same) (Piv1 ∩ Diff) :=
      Finset.disjoint_left.2 fun x hx1 hx2 ↦
        (Finset.mem_filter.1 (Finset.mem_inter.1 hx2).2).2
          (Finset.mem_filter.1 (Finset.mem_inter.1 hx1).2).2
    have hunion : (Piv1 ∩ Same) ∪ (Piv1 ∩ Diff) = Piv1 := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Same, Diff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hSame_lb : biasedInfluence p (fun x ↦ bitVal ℝ (f x)) i₁ ≤
      ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x := by
    rw [hInf1, hPiv1_split]
    have hDiff_le : ∑ x ∈ Piv1 ∩ Diff, bernoulliWeight p x ≤
        ((1 - p) / p) * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x := by
      have h := mul_le_mul_of_nonneg_left hSame_ge_Diff (div_nonneg h1p.le hp0.le)
      have hcancel : (1 - p) / p * (p / (1 - p)) = 1 := by field_simp [hp0.ne', h1p.ne']
      linarith [show (1 - p) / p * (p / (1 - p) * ∑ x ∈ Piv1 ∩ Diff, bernoulliWeight p x) =
        ∑ x ∈ Piv1 ∩ Diff, bernoulliWeight p x by rw [← mul_assoc, hcancel, one_mul]]
    have hsum_le : (∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x) +
        (∑ x ∈ Piv1 ∩ Diff, bernoulliWeight p x) ≤
        (1 / p) * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x := by
      have h1 : (1 : ℝ) + (1 - p) / p = 1 / p := by field_simp [hp0.ne']; ring
      have h2 : (1 + (1 - p) / p) * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x =
          (1 / p) * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x := by rw [h1]
      linarith
    have h1 : p * (1 - p) * ((1 / p) * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x) =
        (1 - p) * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x := by field_simp [hp0.ne']
    have hnn : 0 ≤ ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x :=
      Finset.sum_nonneg fun x _ ↦ bernoulliWeight_nonneg hp0.le hp1.le x
    nlinarith [mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hp0.le h1p.le)]
  -- Express `Inf_{last m}[f^π]` directly as a sum over `y : Fin (m + 1) → Bool`.
  have hglue_apply : ∀ (y : Fin (m + 1) → Bool),
      (update y (Fin.last m) (!y (Fin.last m))) ∘ glueLastPair m =
        update (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
          i₂ (!(y ∘ glueLastPair m) i₂) := by
    intro y
    funext j
    simp only [Function.comp]
    by_cases h2 : j = i₂
    · subst h2
      have hg : glueLastPair m i₂ = Fin.last m := by
        simp [glueLastPair, i₂]
      simp [hg]
    · by_cases h1 : j = i₁
      · subst h1
        have hg : glueLastPair m i₁ = Fin.last m := by
          ext; simp [glueLastPair, i₁]
        simp [hg, update_of_ne hi12]
      · have hg : glueLastPair m j ≠ Fin.last m := by
          intro heq
          have hj1 : j.1 ≠ m := fun h ↦ h1 (Fin.ext h)
          have hj2 : j.1 ≠ m + 1 := fun h ↦ h2 (Fin.ext h)
          have hlt : j.1 < m + 1 := by omega
          have := congrArg Fin.val heq
          simp [glueLastPair, hlt] at this
          omega
        simp [update_of_ne hg, update_of_ne h1, update_of_ne h2]
  -- Pointwise bound: `[f(z) ≠ f(z⊕i₁⊕i₂)] ≥ [f(z) ≠ f(z⊕i₁)] - [f(z⊕i₁) ≠ f(z⊕i₁⊕i₂)]`.
  have hpt : ∀ y : Fin (m + 1) → Bool,
      let z := y ∘ glueLastPair m
      (if f z ≠ f (update z i₁ (!z i₁)) then (1 : ℝ) else 0) -
        (if f (update z i₁ (!z i₁)) ≠
            f (update (update z i₁ (!z i₁)) i₂ (!(update z i₁ (!z i₁)) i₂)) then (1 : ℝ) else 0) ≤
        if minor f (glueLastPair m) y ≠
            minor f (glueLastPair m) (update y (Fin.last m) (!y (Fin.last m))) then (1 : ℝ)
        else 0 := by
    intro y
    have hsame_i2 : update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁) i₂ =
        (y ∘ glueLastPair m) i₂ := update_of_ne hi12.symm _ _
    simp only [minor, hglue_apply y, hsame_i2]
    set a := f (y ∘ glueLastPair m)
    set b := f (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
    set c := f (update (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
      i₂ (!(y ∘ glueLastPair m) i₂))
    by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;> simp_all
  -- Relate `bernoulliWeight p y` to `bernoulliWeight p (y ∘ glueLastPair m)` and its `i₁`-flip.
  have hwt_pull : ∀ y : Fin (m + 1) → Bool,
      bernoulliWeight p (y ∘ glueLastPair m) =
        (if y (Fin.last m) then p else 1 - p) * bernoulliWeight p y := by
    intro y
    rw [bernoulliWeight_split p i₂ (y ∘ glueLastPair m)]
    have hg2 : (y ∘ glueLastPair m) i₂ = y (Fin.last m) := by simp [glueLastPair, i₂]
    rw [hg2]
    congr 1
    unfold bernoulliWeight
    refine Finset.prod_bij (fun (j : Fin (m + 2)) hj ↦
        ⟨j.1, by
          have hne : j ≠ i₂ := Finset.ne_of_mem_erase hj
          have : j.1 ≠ m + 1 := fun h ↦ hne (Fin.ext h)
          omega⟩)
      ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h)
    · intro k _
      refine ⟨⟨k.1, by omega⟩, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, Fin.ext rfl⟩
      intro h; have := congrArg Fin.val h; simp [i₂] at this; omega
    · intro j hj
      have hne : j ≠ i₂ := Finset.ne_of_mem_erase hj
      have hlt : j.1 < m + 1 := by
        have : j.1 ≠ m + 1 := fun h ↦ hne (Fin.ext h); omega
      simp [glueLastPair, hlt]
  -- Bijection between `y : Fin (m + 1) → Bool` and `Same`.
  have hterm1 : (1 / (1 - p)) * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x ≤
      ∑ y : Fin (m + 1) → Bool,
        bernoulliWeight p y *
          (if f (y ∘ glueLastPair m) ≠
              f (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
           then (1 : ℝ) else 0) := by
    have hbij : ∑ y : Fin (m + 1) → Bool,
        bernoulliWeight p y *
          (if f (y ∘ glueLastPair m) ≠
              f (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
           then (1 : ℝ) else 0) =
        ∑ x ∈ Same,
          bernoulliWeight p (fun k : Fin (m + 1) ↦ x ⟨k.1, by omega⟩) *
            (if f x ≠ f (update x i₁ (!x i₁)) then (1 : ℝ) else 0) := by
      refine Finset.sum_nbij (fun y ↦ y ∘ glueLastPair m) ?_ ?_ ?_ ?_
      · intro y _
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have h1 : glueLastPair m i₁ = Fin.last m := by ext; simp [glueLastPair, i₁]
        have h2 : glueLastPair m i₂ = Fin.last m := by simp [glueLastPair, i₂]
        simp [h1, h2]
      · intro y₁ _ y₂ _ h
        funext k
        have := congrFun h ⟨k.1, by omega⟩
        simpa [glueLastPair, k.2] using this
      · intro x hx
        refine ⟨fun k : Fin (m + 1) ↦ x ⟨k.1, by omega⟩, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hlt : j.1 < m + 1
        · simp [glueLastPair, hlt]
        · have hj : j = i₂ := Fin.ext (by simp [i₂]; omega)
          subst hj
          have hsame : x i₁ = x i₂ := (Finset.mem_filter.1 hx).2
          have hg2_fin : (⟨(glueLastPair m i₂).1, by omega⟩ : Fin (m + 2)) = i₁ :=
            Fin.ext (by simp [glueLastPair, i₁, i₂])
          change x ⟨(glueLastPair m i₂).1, by omega⟩ = x i₂
          rw [hg2_fin]
          exact hsame
      · intro y _
        congr 2
        funext k
        simp [glueLastPair, k.2]
    rw [hbij, Finset.mul_sum]
    have hsub : Piv1 ∩ Same = Same.filter (fun x ↦ f x ≠ f (update x i₁ (!x i₁))) := by
      ext x; simp [Piv1, Same, and_comm]
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    by_cases hfx : f x ≠ f (update x i₁ (!x i₁))
    · rw [ite_eq_left hfx, ite_eq_left hfx, mul_one]
      let y : Fin (m + 1) → Bool := fun k ↦ x ⟨k.1, by omega⟩
      have hy_eq : y ∘ glueLastPair m = x := by
        funext j
        by_cases hlt : j.1 < m + 1
        · simp [y, glueLastPair, hlt]
        · have hj : j = i₂ := Fin.ext (by simp [i₂]; omega)
          subst hj
          have hsame : x i₁ = x i₂ := (Finset.mem_filter.1 hx).2
          have hg2_fin : (⟨(glueLastPair m i₂).1, by omega⟩ : Fin (m + 2)) = i₁ :=
            Fin.ext (by simp [glueLastPair, i₁, i₂])
          change x ⟨(glueLastPair m i₂).1, by omega⟩ = x i₂
          rw [hg2_fin]
          exact hsame
      have hwt_x := hwt_pull y
      rw [hy_eq] at hwt_x
      rw [hwt_x, one_div, inv_mul_le_iff₀ h1p]
      have hy_nn : 0 ≤ bernoulliWeight p y := bernoulliWeight_nonneg hp0.le hp1.le y
      have hfac : (if y (Fin.last m) then p else 1 - p) ≤ 1 - p := by split_ifs <;> linarith
      nlinarith
    · simp only [hfx, ite_false, mul_zero, le_refl]
  -- Bijection between `y : Fin (m + 1) → Bool` and `Diff` via `i₁`-flip.
  have hterm2 : ∑ y : Fin (m + 1) → Bool,
        bernoulliWeight p y *
          (if f (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁)) ≠
              f (update (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
                i₂ (!(update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁)) i₂))
           then (1 : ℝ) else 0) ≤
      (1 / p) * ∑ x ∈ Piv2, bernoulliWeight p x := by
    have hbij : ∑ y : Fin (m + 1) → Bool,
        bernoulliWeight p y *
          (if f (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁)) ≠
              f (update (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
                i₂ (!(update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁)) i₂))
           then (1 : ℝ) else 0) =
        ∑ x ∈ Diff,
          bernoulliWeight p (fun k : Fin (m + 1) ↦ (update x i₁ (!x i₁)) ⟨k.1, by omega⟩) *
            (if f x ≠ f (update x i₂ (!x i₂)) then (1 : ℝ) else 0) := by
      refine Finset.sum_nbij
        (fun y ↦ update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁)) ?_ ?_ ?_ ?_
      · intro y _
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have h1 : glueLastPair m i₁ = Fin.last m := by ext; simp [glueLastPair, i₁]
        have h2 : glueLastPair m i₂ = Fin.last m := by simp [glueLastPair, i₂]
        simp [update_of_ne hi12.symm, h1, h2]
      · intro y₁ _ y₂ _ h
        funext k
        by_cases hk : k.1 < m
        · have hne : (⟨k.1, by omega⟩ : Fin (m + 2)) ≠ i₁ := by
            intro heq; have := congrArg Fin.val heq; simp [i₁] at this; omega
          have := congrFun h ⟨k.1, by omega⟩
          simpa [update_of_ne hne, glueLastPair, k.2] using this
        · have hk' : k = Fin.last m := Fin.ext (by simp; omega)
          subst hk'
          have := congrFun h i₂
          have h2 : glueLastPair m i₂ = Fin.last m := by simp [glueLastPair, i₂]
          simpa [update_of_ne hi12.symm, h2] using this
      · intro x hx
        let x' := update x i₁ (!x i₁)
        let y : Fin (m + 1) → Bool := fun k ↦ x' ⟨k.1, by omega⟩
        refine ⟨y, Finset.mem_univ _, ?_⟩
        have hy_pull : y ∘ glueLastPair m = x' := by
          funext j
          by_cases hlt : j.1 < m + 1
          · simp [y, glueLastPair, hlt]
          · have hj : j = i₂ := Fin.ext (by simp [i₂]; omega)
            subst hj
            have hdiff : x i₁ ≠ x i₂ := (Finset.mem_filter.1 hx).2
            have hg2_fin : (⟨(glueLastPair m i₂).1, by omega⟩ : Fin (m + 2)) = i₁ :=
              Fin.ext (by simp [glueLastPair, i₁, i₂])
            change x' ⟨(glueLastPair m i₂).1, by omega⟩ = x' i₂
            rw [hg2_fin]
            simp only [x', update_self, update_of_ne hi12.symm]
            cases hx1 : x i₁ <;> cases hx2 : x i₂ <;> simp_all
        dsimp only
        rw [hy_pull]
        funext j
        by_cases hji : j = i₁
        · subst hji; simp [x']
        · simp [x', update_of_ne hji]
      · intro y _
        congr 2
        funext k
        have hback : update (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
            i₁ (!(update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁) i₁)) =
            y ∘ glueLastPair m := by
          funext j
          by_cases hji : j = i₁
          · subst hji; simp
          · simp [update_of_ne hji]
        rw [hback]
        simp [glueLastPair, k.2]
    rw [hbij]
    have hle_diff : ∑ x ∈ Diff,
          bernoulliWeight p (fun k : Fin (m + 1) ↦ (update x i₁ (!x i₁)) ⟨k.1, by omega⟩) *
            (if f x ≠ f (update x i₂ (!x i₂)) then (1 : ℝ) else 0) ≤
        ∑ x ∈ Diff,
          (1 / p) * bernoulliWeight p x *
            (if f x ≠ f (update x i₂ (!x i₂)) then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
      let x' := update x i₁ (!x i₁)
      let y : Fin (m + 1) → Bool := fun k ↦ x' ⟨k.1, by omega⟩
      have hy_pull : y ∘ glueLastPair m = x' := by
        funext j
        by_cases hlt : j.1 < m + 1
        · simp [y, glueLastPair, hlt]
        · have hj : j = i₂ := Fin.ext (by simp [i₂]; omega)
          subst hj
          have hdiff : x i₁ ≠ x i₂ := (Finset.mem_filter.1 hx).2
          have hg2_fin : (⟨(glueLastPair m i₂).1, by omega⟩ : Fin (m + 2)) = i₁ :=
            Fin.ext (by simp [glueLastPair, i₁, i₂])
          change x' ⟨(glueLastPair m i₂).1, by omega⟩ = x' i₂
          rw [hg2_fin]
          simp only [x', update_self, update_of_ne hi12.symm]
          cases hx1 : x i₁ <;> cases hx2 : x i₂ <;> simp_all
      -- Compare `bernoulliWeight p y` and `bernoulliWeight p x` directly coordinate-by-coordinate.
      have hwt_x : bernoulliWeight p x =
          (if x i₁ then p else 1 - p) * bernoulliWeight p y := by
        have h1 := hwt_pull y
        rw [hy_pull] at h1
        rw [bernoulliWeight_split p i₁ x'] at h1
        rw [bernoulliWeight_split p i₁ x]
        have hrest : ∏ j ∈ Finset.univ.erase i₁, (if x' j then p else 1 - p) =
            ∏ j ∈ Finset.univ.erase i₁, (if x j then p else 1 - p) :=
          Finset.prod_congr rfl fun j hj ↦ by simp [x', update_of_ne (Finset.ne_of_mem_erase hj)]
        have hy_last : y (Fin.last m) = x' i₁ := rfl
        have hden_pos : 0 < if x' i₁ then p else 1 - p := by split_ifs <;> linarith
        rw [hrest, hy_last] at h1
        have hby : bernoulliWeight p y =
            ∏ j ∈ Finset.univ.erase i₁, (if x j then p else 1 - p) :=
          mul_left_cancel₀ hden_pos.ne' h1.symm
        rw [hby]
      rw [hwt_x, one_div, le_inv_mul_iff₀ hp0]
      have hy_nn : 0 ≤ bernoulliWeight p y := bernoulliWeight_nonneg hp0.le hp1.le y
      have hfac : p ≤ if x i₁ then p else 1 - p := by split_ifs <;> linarith
      nlinarith
    calc ∑ x ∈ Diff,
            bernoulliWeight p (fun k : Fin (m + 1) ↦ (update x i₁ (!x i₁)) ⟨k.1, by omega⟩) *
              (if f x ≠ f (update x i₂ (!x i₂)) then (1 : ℝ) else 0)
        ≤ ∑ x ∈ Diff, (1 / p) * bernoulliWeight p x *
            (if f x ≠ f (update x i₂ (!x i₂)) then (1 : ℝ) else 0) := hle_diff
      _ ≤ ∑ x : Fin (m + 2) → Bool, (1 / p) * bernoulliWeight p x *
            (if f x ≠ f (update x i₂ (!x i₂)) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ by
            have := bernoulliWeight_nonneg hp0.le hp1.le x
            split_ifs <;> positivity
      _ = (1 / p) * ∑ x ∈ Piv2, bernoulliWeight p x := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hfx : f x ≠ f (update x i₂ (!x i₂)) <;> simp [hfx]
  -- Combine everything.
  conv_rhs => rw [biasedInfluence_bool_eq_mul_prob_flip]
  have hsum_pt :
      (∑ y : Fin (m + 1) → Bool,
        bernoulliWeight p y *
          (if f (y ∘ glueLastPair m) ≠
              f (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
           then (1 : ℝ) else 0)) -
      (∑ y : Fin (m + 1) → Bool,
        bernoulliWeight p y *
          (if f (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁)) ≠
              f (update (update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁))
                i₂ (!(update (y ∘ glueLastPair m) i₁ (!(y ∘ glueLastPair m) i₁)) i₂))
           then (1 : ℝ) else 0)) ≤
      bernoulliAverage p (fun y ↦
        if minor f (glueLastPair m) y ≠
            minor f (glueLastPair m) (update y (Fin.last m) (!y (Fin.last m)))
        then (1 : ℝ) else 0) := by
    unfold bernoulliAverage
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hpt y) (bernoulliWeight_nonneg hp0.le hp1.le y)
  have hp1p_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0.le h1p.le
  have hcomb :
      p * (1 - p) * ((1 / (1 - p)) * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x -
        (1 / p) * ∑ x ∈ Piv2, bernoulliWeight p x) ≤
      p * (1 - p) * bernoulliAverage p (fun y ↦
        if minor f (glueLastPair m) y ≠
            minor f (glueLastPair m) (update y (Fin.last m) (!y (Fin.last m)))
        then (1 : ℝ) else 0) :=
    mul_le_mul_of_nonneg_left (by linarith) hp1p_nn
  have h1 : p * (1 - p) * ((1 / (1 - p)) * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x -
      (1 / p) * ∑ x ∈ Piv2, bernoulliWeight p x) =
      p * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x - (1 - p) * ∑ x ∈ Piv2, bernoulliWeight p x := by
    field_simp [hp0.ne', h1p.ne']
  have h2 : (1 - p) * ∑ x ∈ Piv2, bernoulliWeight p x =
      (1 / p) * biasedInfluence p (fun x ↦ bitVal ℝ (f x)) (Fin.last (m + 1)) := by
    dsimp only [i₂] at hInf2
    rw [hInf2]
    field_simp [hp0.ne']
  have h3 : p * biasedInfluence p (fun x ↦ bitVal ℝ (f x)) ⟨m, by omega⟩ ≤
      p * ∑ x ∈ Piv1 ∩ Same, bernoulliWeight p x :=
    mul_le_mul_of_nonneg_left hSame_lb hp0.le
  linarith

/-- **Lemma 4.7** (`lemma:influence:gluing_first_pair`, `s.influence.tex:130-135`):
identifying the last two coordinates `m` and `m + 1` of a Boolean function
`f : (Fin (m + 2) → Bool) → Bool` satisfies
`Inf^{(p)}_{m}[f^π] ≥ min(p, 1 - p) · Inf^{(p)}_m[f] - (1 / min(p, 1 - p)) · Inf^{(p)}_{m+1}[f]`. -/
theorem biasedInfluence_glueLastPair {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (Fin (m + 2) → Bool) → Bool) :
    min p (1 - p) * biasedInfluence p (fun x ↦ bitVal ℝ (f x)) ⟨m, by omega⟩ -
      (1 / min p (1 - p)) * biasedInfluence p (fun x ↦ bitVal ℝ (f x)) (Fin.last (m + 1)) ≤
      biasedInfluence p (fun x ↦ bitVal ℝ (minor f (glueLastPair m) x)) (Fin.last m) := by
  by_cases hhalf : p ≤ 1 / 2
  · rw [min_eq_left (by linarith : p ≤ 1 - p)]
    exact biasedInfluence_glueLastPair_le_half hp0 hhalf f
  · rw [min_eq_right (by linarith : 1 - p ≤ p)]
    let f' : (Fin (m + 2) → Bool) → Bool := fun x ↦ f (fun j ↦ !x j)
    have hmain := biasedInfluence_glueLastPair_le_half (p := 1 - p) (by linarith) (by linarith) f'
    have h1 : biasedInfluence (1 - p) (fun x ↦ bitVal ℝ (f' x)) ⟨m, by omega⟩ =
        biasedInfluence p (fun x ↦ bitVal ℝ (f x)) ⟨m, by omega⟩ :=
      biasedInfluence_comp_not p (fun x ↦ bitVal ℝ (f x)) ⟨m, by omega⟩
    have h2 : biasedInfluence (1 - p) (fun x ↦ bitVal ℝ (f' x)) (Fin.last (m + 1)) =
        biasedInfluence p (fun x ↦ bitVal ℝ (f x)) (Fin.last (m + 1)) :=
      biasedInfluence_comp_not p (fun x ↦ bitVal ℝ (f x)) (Fin.last (m + 1))
    have h3 : biasedInfluence (1 - p)
        (fun x ↦ bitVal ℝ (minor f' (glueLastPair m) x)) (Fin.last m) =
        biasedInfluence p (fun x ↦ bitVal ℝ (minor f (glueLastPair m) x)) (Fin.last m) := by
      have heq : (fun x : Fin (m + 1) → Bool ↦ bitVal ℝ (minor f' (glueLastPair m) x)) =
          fun x ↦ bitVal ℝ (minor f (glueLastPair m) (fun j ↦ !x j)) := by
        funext x; rfl
      rw [heq]
      exact biasedInfluence_comp_not p (fun x ↦ bitVal ℝ (minor f (glueLastPair m) x)) (Fin.last m)
    rw [h1, h2, h3] at hmain
    exact hmain

/-! ### Lemma 4.8: Pull-back expectation lower bound (`s.influence.tex:184-218`) -/

/-- **Lemma 4.8** (`lemma:influence:l2_norm_remains_large_in_pull_back`,
`s.influence.tex:184-218`): if `p ∈ (λ, 1 - λ)` and `h : {0, 1}^{2n} → {0, 1}` has
`E_p[h] ≥ δ` and `I^{(p)}[h] ≤ γ · n`, then `E_{ν_p}[h] ≥ β`. -/
theorem pullbackAverage_ge_of_totalInfluence_le {lam δ : ℝ} (hlam0 : 0 < lam)
    (hlam_half : lam < 1 / 2) (hδ0 : 0 < δ) :
    ∃ (γ β : ℝ), 0 < γ ∧ 0 < β ∧
      ∀ (n : ℕ), 0 < n → ∀ (p : ℝ), lam < p → p < 1 - lam →
        ∀ (h : (Fin (2 * n) → Bool) → Bool),
          δ ≤ bernoulliAverage p (fun z ↦ bitVal ℝ (h z)) →
          biasedTotalInfluence p (fun z ↦ bitVal ℝ (h z)) ≤ γ * n →
          β ≤ pullbackAverage p (fun z ↦ bitVal ℝ (h z)) := by
  obtain ⟨C, hC_pos, hC⟩ := pullbackWeight_ge_const_mul_bernoulliWeight
  let γ : ℝ := lam * (1 - lam) * δ / 2
  let β : ℝ := min (C / 2) (C * lam / (4 * (1 - lam))) * δ
  have h1lam : 0 < 1 - lam := by linarith
  have hγ_pos : 0 < γ := by positivity
  have hβ_pos : 0 < β := mul_pos (lt_min (by positivity) (by positivity)) hδ0
  refine ⟨γ, β, hγ_pos, hβ_pos, fun n hn p hp_lo hp_hi h hE hI ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hpp_ge : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith
  let A : Finset (Fin (2 * n) → Bool) := Finset.univ.filter (fun z ↦ h z = true)
  let EvenS : Finset (Fin (2 * n) → Bool) := Finset.univ.filter (fun z ↦ Even (weight z))
  let OddS : Finset (Fin (2 * n) → Bool) := Finset.univ.filter (fun z ↦ ¬ Even (weight z))
  have hE_eq : bernoulliAverage p (fun z ↦ bitVal ℝ (h z)) = ∑ z ∈ A, bernoulliWeight p z := by
    unfold bernoulliAverage
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    cases hhz : h z <;> simp [bitVal, hhz]
  have hpull_ge_even : C * ∑ z ∈ A ∩ EvenS, bernoulliWeight p z ≤
      pullbackAverage p (fun z ↦ bitVal ℝ (h z)) := by
    rw [pullbackAverage_eq, Finset.mul_sum]
    calc ∑ z ∈ A ∩ EvenS, C * bernoulliWeight p z
        ≤ ∑ z ∈ A ∩ EvenS, pullbackWeight p z * bitVal ℝ (h z) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hhz : h z = true := (Finset.mem_filter.1 (Finset.mem_inter.1 hz).1).2
          have hev : Even (weight z) := (Finset.mem_filter.1 (Finset.mem_inter.1 hz).2).2
          rw [hhz, bitVal_true, mul_one]
          exact hC n hn p hp0 hp1 z hev
      _ ≤ ∑ z : Fin (2 * n) → Bool, pullbackWeight p z * bitVal ℝ (h z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦ ?_
          have hpw_nn : 0 ≤ pullbackWeight p z := by
            rw [pullbackWeight_eq]
            refine div_nonneg (Finset.sum_nonneg fun π _ ↦ Finset.sum_nonneg fun x _ ↦ ?_)
              (Nat.cast_nonneg _)
            split_ifs
            · exact bernoulliWeight_nonneg hp0.le hp1.le x
            · exact le_rfl
          have hbit_nn : 0 ≤ bitVal ℝ (h z) := by cases h z <;> simp [bitVal]
          exact mul_nonneg hpw_nn hbit_nn
  by_cases hcase : δ / 2 ≤ ∑ z ∈ A ∩ EvenS, bernoulliWeight p z
  · calc β ≤ (C / 2) * δ := mul_le_mul_of_nonneg_right (min_le_left _ _) hδ0.le
      _ = C * (δ / 2) := by ring
      _ ≤ C * ∑ z ∈ A ∩ EvenS, bernoulliWeight p z := mul_le_mul_of_nonneg_left hcase hC_pos.le
      _ ≤ pullbackAverage p (fun z ↦ bitVal ℝ (h z)) := hpull_ge_even
  · push Not at hcase
    have hAsplit : ∑ z ∈ A, bernoulliWeight p z =
        (∑ z ∈ A ∩ EvenS, bernoulliWeight p z) + (∑ z ∈ A ∩ OddS, bernoulliWeight p z) := by
      have hdisj : Disjoint (A ∩ EvenS) (A ∩ OddS) :=
        Finset.disjoint_left.2 fun z h1 h2 ↦
          (Finset.mem_filter.1 (Finset.mem_inter.1 h2).2).2
            (Finset.mem_filter.1 (Finset.mem_inter.1 h1).2).2
      have hunion : (A ∩ EvenS) ∪ (A ∩ OddS) = A := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, EvenS, OddS, Finset.mem_filter,
          Finset.mem_univ, true_and]; tauto
      rw [← Finset.sum_union hdisj, hunion]
    have hOdd_ge : δ / 2 ≤ ∑ z ∈ A ∩ OddS, bernoulliWeight p z := by linarith
    -- Pick a coordinate `i` with `Inf_i[h] ≤ γ / 2`.
    have hex_i : ∃ i : Fin (2 * n), biasedInfluence p (fun z ↦ bitVal ℝ (h z)) i ≤ γ / 2 := by
      by_contra hall
      push Not at hall
      have hsum_gt : (2 * n : ℝ) * (γ / 2) <
          ∑ i : Fin (2 * n), biasedInfluence p (fun z ↦ bitVal ℝ (h z)) i := by
        have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hlt := Finset.sum_lt_sum_of_nonempty hne (fun i _ ↦ hall i)
        simpa [Finset.sum_const, nsmul_eq_mul] using hlt
      rw [← biasedTotalInfluence_eq_sum] at hsum_gt
      linarith
    obtain ⟨i, hi_le⟩ := hex_i
    let Piv : Finset (Fin (2 * n) → Bool) :=
      Finset.univ.filter (fun z ↦ h z ≠ h (update z i (!z i)))
    have hPiv_le : ∑ z ∈ Piv, bernoulliWeight p z ≤ γ / (2 * lam * (1 - lam)) := by
      have hInf : biasedInfluence p (fun z ↦ bitVal ℝ (h z)) i =
          p * (1 - p) * ∑ z ∈ Piv, bernoulliWeight p z := by
        rw [biasedInfluence_bool_eq_mul_prob_flip]
        congr 1; unfold bernoulliAverage; simp [Piv, Finset.sum_filter]
      have hnn : 0 ≤ ∑ z ∈ Piv, bernoulliWeight p z :=
        Finset.sum_nonneg fun z _ ↦ bernoulliWeight_nonneg hp0.le hp1.le z
      have h1 : lam * (1 - lam) * ∑ z ∈ Piv, bernoulliWeight p z ≤ γ / 2 := by
        calc lam * (1 - lam) * ∑ z ∈ Piv, bernoulliWeight p z
            ≤ p * (1 - p) * ∑ z ∈ Piv, bernoulliWeight p z :=
              mul_le_mul_of_nonneg_right hpp_ge hnn
          _ = biasedInfluence p (fun z ↦ bitVal ℝ (h z)) i := hInf.symm
          _ ≤ γ / 2 := hi_le
      rw [le_div_iff₀ (by positivity)]
      linarith
    -- Flipping `i` injects `(A ∩ OddS) \ Piv` into `A ∩ EvenS` with weight ratio `≥ λ/(1-λ)`.
    have hflip_parity : ∀ z : Fin (2 * n) → Bool,
        Even (weight (update z i (!z i))) ↔ ¬ Even (weight z) := by
      intro z
      have hcard : weight (update z i (!z i)) =
          if z i = true then weight z - 1 else weight z + 1 := by
        cases hzi : z i
        · simp only [Bool.false_eq_true, ite_false, Bool.not_false]
          have hEq : Finset.univ.filter (fun j : Fin (2 * n) ↦ update z i true j = true) =
              insert i (Finset.univ.filter (fun j : Fin (2 * n) ↦ z j = true)) := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hzi]
            · simp [hji]
          have hni : i ∉ Finset.univ.filter (fun j : Fin (2 * n) ↦ z j = true) := by simp [hzi]
          change (Finset.univ.filter (fun j : Fin (2 * n) ↦ update z i true j = true)).card =
            (Finset.univ.filter (fun j : Fin (2 * n) ↦ z j = true)).card + 1
          rw [hEq, Finset.card_insert_of_notMem hni]
        · simp only [ite_true, Bool.not_true]
          have hEq : Finset.univ.filter (fun j : Fin (2 * n) ↦ update z i false j = true) =
              (Finset.univ.filter (fun j : Fin (2 * n) ↦ z j = true)).erase i := by
            ext j
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          have hmi : i ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ z j = true) := by simp [hzi]
          change (Finset.univ.filter (fun j : Fin (2 * n) ↦ update z i false j = true)).card =
            (Finset.univ.filter (fun j : Fin (2 * n) ↦ z j = true)).card - 1
          rw [hEq, Finset.card_erase_of_mem hmi]
      rw [hcard]
      cases hzi : z i
      · simp [Nat.even_add_one]
      · have hpos : 0 < weight z :=
          Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hzi⟩⟩
        simp only [ite_true]
        rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨w, hw⟩
        rw [hw, Nat.succ_sub_one, Nat.even_add_one, not_not]
    have hweight_ratio : ∀ z : Fin (2 * n) → Bool,
        (lam / (1 - lam)) * bernoulliWeight p z ≤ bernoulliWeight p (update z i (!z i)) := by
      intro z
      rw [bernoulliWeight_split p i z, bernoulliWeight_split p i (update z i (!z i))]
      have hrest : ∏ j ∈ Finset.univ.erase i, (if update z i (!z i) j then p else 1 - p) =
          ∏ j ∈ Finset.univ.erase i, (if z j then p else 1 - p) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
      have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, (if z j then p else 1 - p) :=
        Finset.prod_nonneg fun j _ ↦ by split_ifs <;> linarith
      rw [hrest, update_self, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hrest_nn
      cases z i
      · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1lam]; nlinarith
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1lam]; nlinarith
    have hEven_ge : (lam / (1 - lam)) * (δ / 4) ≤ ∑ z ∈ A ∩ EvenS, bernoulliWeight p z := by
      have hsub_ge : δ / 4 ≤ ∑ z ∈ (A ∩ OddS) \ Piv, bernoulliWeight p z := by
        have hsdiff : ∑ z ∈ A ∩ OddS, bernoulliWeight p z =
            (∑ z ∈ (A ∩ OddS) \ Piv, bernoulliWeight p z) +
              (∑ z ∈ (A ∩ OddS) ∩ Piv, bernoulliWeight p z) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (A ∩ OddS) Piv),
            Finset.sdiff_union_inter]
        have hinter_le : ∑ z ∈ (A ∩ OddS) ∩ Piv, bernoulliWeight p z ≤
            ∑ z ∈ Piv, bernoulliWeight p z :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun z _ _ ↦ bernoulliWeight_nonneg hp0.le hp1.le z
        have hγ_eq : γ / (2 * lam * (1 - lam)) = δ / 4 := by
          dsimp only [γ]; field_simp [hlam0.ne', h1lam.ne']; ring
        linarith
      have hinj : ∑ z ∈ (A ∩ OddS) \ Piv, bernoulliWeight p (update z i (!z i)) ≤
          ∑ z ∈ A ∩ EvenS, bernoulliWeight p z := by
        have hmap : ∑ z ∈ (A ∩ OddS) \ Piv, bernoulliWeight p (update z i (!z i)) =
            ∑ w ∈ ((A ∩ OddS) \ Piv).image (fun z ↦ update z i (!z i)),
              bernoulliWeight p w := by
          rw [Finset.sum_image]
          intro z₁ _ z₂ _ h12
          funext j
          by_cases hji : j = i
          · rw [hji]
            have hval := congrFun h12 i
            simp only [update_self, Bool.not_inj_iff] at hval
            exact hval
          · have hval := congrFun h12 j
            simpa [update_of_ne hji] using hval
        rw [hmap]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ ↦
          bernoulliWeight_nonneg hp0.le hp1.le z
        intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
        rw [Finset.mem_sdiff, Finset.mem_inter] at hz
        have hhz : h z = true := (Finset.mem_filter.1 hz.1.1).2
        have hodd : ¬ Even (weight z) := (Finset.mem_filter.1 hz.1.2).2
        have hnpiv : h z = h (update z i (!z i)) := by
          by_contra hne
          exact hz.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
        refine Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hnpiv.symm.trans hhz⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (hflip_parity z).2 hodd⟩⟩
      calc (lam / (1 - lam)) * (δ / 4)
          ≤ (lam / (1 - lam)) * ∑ z ∈ (A ∩ OddS) \ Piv, bernoulliWeight p z :=
            mul_le_mul_of_nonneg_left hsub_ge (div_nonneg hlam0.le h1lam.le)
        _ = ∑ z ∈ (A ∩ OddS) \ Piv, (lam / (1 - lam)) * bernoulliWeight p z := Finset.mul_sum ..
        _ ≤ ∑ z ∈ (A ∩ OddS) \ Piv, bernoulliWeight p (update z i (!z i)) :=
            Finset.sum_le_sum fun z _ ↦ hweight_ratio z
        _ ≤ ∑ z ∈ A ∩ EvenS, bernoulliWeight p z := hinj
    calc β ≤ (C * lam / (4 * (1 - lam))) * δ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hδ0.le
      _ = C * ((lam / (1 - lam)) * (δ / 4)) := by field_simp [h1lam.ne']
      _ ≤ C * ∑ z ∈ A ∩ EvenS, bernoulliWeight p z :=
          mul_le_mul_of_nonneg_left hEven_ge hC_pos.le
      _ ≤ pullbackAverage p (fun z ↦ bitVal ℝ (h z)) := hpull_ge_even


end Papers.arxiv_2509_26248
