module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Xia, Yihong Zhou, Iacopo Savelli,
   Thomas Morstyn, "Bilevel Transmission Expansion Planning with Joint Chance-Constrained
   Dispatch", arXiv:2505.11273, https://arxiv.org/abs/2505.11273. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11273.WDRJCCDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theoretical Properties of the Strengthened Linear Approximation (SLA)

Formalizes the theoretical properties of the Strengthened Linear Approximation (SLA) for
right-hand-side Wasserstein distributionally robust joint chance constraints (RHS-WDRJCC) from
Xia, Zhou, Savelli, and Morstyn (`arXiv:2505.11273`, Section 3.3, Appendix C.2, Appendix E, and
Figure `fig:flowchart`), under standard Lean axioms only.

## Main results

* `Papers.arxiv_2505_11273.lemma2_la_orderStatistic`: Order-statistic characterization of
  feasible `(s, r)` pairs for the Linear Approximation (Lemma `lemma:2`).
* `Papers.arxiv_2505_11273.laFeasibleSet_subset_exactFeasibleSet` and
  `Papers.arxiv_2505_11273.theorem2_slaFeasibleSet_subset_exactFeasibleSet`: Inner-approximation
  inclusion `X_SLA(κ) ⊆ X_Exact` for every `κ ∈ [0, 1]^N` (Theorem `theorem:1`).
* `Papers.arxiv_2505_11273.prop1_laFeasibleSet_eq_slaFeasibleSet`: Equivalence
  `X_LA(κ) = X_SLA(κ)` for `θ > 0` and `κ ∈ [0, 1]^N` (Proposition `prop:2`).
* `Papers.arxiv_2505_11273.cor1_la_eq_sla_subset_sfla` and constraint-count bounds
  `card_reducedIndexSet_le`, `card_reducedIndexSet_eq_of_injective`,
  `sla_extra_constraints_count_ge`, `sla_extra_constraints_count_eq_of_injective`
  (Corollary `cor:1`).
* `Papers.arxiv_2505_11273.cor2_la_eq_sla_eq_sfla_of_kappa_one`: Equivalence
  `X_LA(1) = X_SLA(1) = X_SFLA(1)` (Corollary `cor:2`).
* `Papers.arxiv_2505_11273.laFeasibleSet_one_eq_wcvarFeasibleSet_optimal` and
  `Papers.arxiv_2505_11273.cor3_slaFeasibleSet_one_eq_wcvarFeasibleSet`: Equivalence
  `X_SLA(1) = X_W-CVaR(w^*)` for the optimal weight vector `w^*` (Corollary `cor:wcvar`).
* `Papers.arxiv_2505_11273.cor4_slaFeasibleSet_one_eq_exact_of_all_safe`,
  `Papers.arxiv_2505_11273.cor4_slaFeasibleSet_one_eq_exact_of_eps_le_inv`, and
  `Papers.arxiv_2505_11273.cor4_slaFeasibleSet_one_eq_exact`: Exactness conditions
  `X_SLA(1) = X_Exact` (Corollary `cor:5`).
* `Papers.arxiv_2505_11273.wcvarFeasibleSet_optimal_subset_exactFeasibleSet`,
  `Papers.arxiv_2505_11273.sla_strict_subset_exact_witness`, and
  `Papers.arxiv_2505_11273.sla_strict_subset_sfla_witness`: Flowchart inclusion and concrete
  strict-separation witnesses (`fig:flowchart`).
-/

public section

namespace Papers.arxiv_2505_11273

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L N P : ℕ}

/-- The `(⌊ε N⌋₊ + 1)`-th order statistic of `val` maximizes the CVaR-like slack functional
`ε N s - ∑ r_i` over all `(s, r)` with `r_i ≥ 0` and `s - r_i ≤ val i`. -/
private theorem orderStatistic_maximizes_slack {ε : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (val : Fin N → ℝ) {s : ℝ} {r : Fin N → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hrv : ∀ i, s - r i ≤ val i) :
    ε * (N : ℝ) * s - ∑ i : Fin N, r i ≤
      ε * (N : ℝ) * TauCeti.orderStatistic (rankIdx hN hε) val -
        ∑ i : Fin N, max 0 (TauCeti.orderStatistic (rankIdx hN hε) val - val i) := by
  classical
  set sStar : ℝ := TauCeti.orderStatistic (rankIdx hN hε) val
  set rStar : Fin N → ℝ := fun i ↦ max 0 (sStar - val i)
  have hmax_le_r : ∀ i, max 0 (s - val i) ≤ r i := fun i ↦
    max_le (hr0 i) (by linarith [hrv i])
  have hsum_max_le : ∑ i : Fin N, max 0 (s - val i) ≤ ∑ i : Fin N, r i :=
    Finset.sum_le_sum fun i _ ↦ hmax_le_r i
  suffices h : ε * (N : ℝ) * s - ∑ i : Fin N, max 0 (s - val i) ≤
      ε * (N : ℝ) * sStar - ∑ i : Fin N, rStar i by
    linarith
  have hεN_nonneg : 0 ≤ ε * (N : ℝ) := mul_nonneg hε.1.le (Nat.cast_nonneg N)
  rcases le_total sStar s with hss | hss
  · set A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ val i ≤ sStar
    have hA_card : (rankIdx hN hε : ℕ) < A.card :=
      (TauCeti.orderStatistic_le_iff (rankIdx hN hε) val sStar).mp le_rfl
    have hεN_le_A : ε * (N : ℝ) ≤ (A.card : ℝ) := by
      have h1 : ε * (N : ℝ) < (⌊ε * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (ε * (N : ℝ))
      have h2 : (⌊ε * (N : ℝ)⌋₊ : ℕ) + 1 ≤ A.card := by
        simpa [rankIdx_val] using Nat.succ_le_of_lt hA_card
      have h3 : ((⌊ε * (N : ℝ)⌋₊ : ℕ) : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast h2
      linarith
    have hterm_nonneg : ∀ i : Fin N, 0 ≤ max 0 (s - val i) - rStar i := by
      intro i
      have : rStar i ≤ max 0 (s - val i) := max_le_max_left 0 (by linarith)
      linarith
    have hterm_eq : ∀ i ∈ A, max 0 (s - val i) - rStar i = s - sStar := by
      intro i hi
      have hvi : val i ≤ sStar := (Finset.mem_filter.mp hi).2
      have h1 : max 0 (s - val i) = s - val i := max_eq_right (by linarith)
      have h2 : rStar i = sStar - val i := max_eq_right (by linarith)
      linarith
    have hsum_ge : (A.card : ℝ) * (s - sStar) ≤
        ∑ i : Fin N, (max 0 (s - val i) - rStar i) := by
      calc (A.card : ℝ) * (s - sStar)
          = ∑ _i ∈ A, (s - sStar) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ A, (max 0 (s - val i) - rStar i) :=
            Finset.sum_congr rfl fun i hi ↦ (hterm_eq i hi).symm
        _ ≤ ∑ i : Fin N, (max 0 (s - val i) - rStar i) :=
            Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
    have hdiff : ε * (N : ℝ) * (s - sStar) ≤
        ∑ i : Fin N, (max 0 (s - val i) - rStar i) :=
      le_trans (mul_le_mul_of_nonneg_right hεN_le_A (sub_nonneg.mpr hss)) hsum_ge
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  · set B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ val i < sStar
    have hB_card : B.card ≤ (rankIdx hN hε : ℕ) := by
      by_contra hlt
      push Not at hlt
      have hlt' : sStar < sStar :=
        (TauCeti.orderStatistic_lt_iff (rankIdx hN hε) val sStar).mpr hlt
      exact lt_irrefl sStar hlt'
    have hB_le_εN : (B.card : ℝ) ≤ ε * (N : ℝ) := by
      have h1 : ((⌊ε * (N : ℝ)⌋₊ : ℕ) : ℝ) ≤ ε * (N : ℝ) := Nat.floor_le hεN_nonneg
      have h2 : (B.card : ℝ) ≤ ((⌊ε * (N : ℝ)⌋₊ : ℕ) : ℝ) := by
        simpa [rankIdx_val] using (Nat.cast_le (α := ℝ).mpr hB_card)
      linarith
    have hterm_le : ∀ i : Fin N,
        rStar i - max 0 (s - val i) ≤ if i ∈ B then sStar - s else 0 := by
      intro i
      split_ifs with hi
      · have hvi : val i < sStar := (Finset.mem_filter.mp hi).2
        have h1 : rStar i = sStar - val i := max_eq_right (by linarith)
        have h2 : s - val i ≤ max 0 (s - val i) := le_max_right 0 (s - val i)
        linarith
      · have hvi : sStar ≤ val i := by
          simpa [B] using hi
        have h1 : rStar i = 0 := max_eq_left (by linarith)
        have h2 : max 0 (s - val i) = 0 := max_eq_left (by linarith)
        linarith
    have hsum_le : ∑ i : Fin N, (rStar i - max 0 (s - val i)) ≤
        (B.card : ℝ) * (sStar - s) := by
      calc ∑ i : Fin N, (rStar i - max 0 (s - val i))
          ≤ ∑ i : Fin N, if i ∈ B then sStar - s else 0 :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ∑ _i ∈ B, (sStar - s) := by simp
        _ = (B.card : ℝ) * (sStar - s) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdiff : ∑ i : Fin N, (rStar i - max 0 (s - val i)) ≤
        ε * (N : ℝ) * (sStar - s) :=
      le_trans hsum_le (mul_le_mul_of_nonneg_right hB_le_εN (sub_nonneg.mpr hss))
    rw [Finset.sum_sub_distrib] at hdiff
    linarith

/-- For any slope `κ ∈ [0, 1]` and margin `m : ℝ`, `κ * m ≤ max 0 m`. -/
private theorem mul_le_max_zero_of_mem_Icc {κ m : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    κ * m ≤ max 0 m := by
  rcases le_total m 0 with hm | hm
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hκ.1 hm) (le_max_left 0 m)
  · exact le_trans (by simpa using mul_le_mul_of_nonneg_right hκ.2 hm) (le_max_right 0 m)

/-- The quantile margin `f_p^*(x)` equals the `(⌊ε N⌋₊ + 1)`-th order statistic of the
normalized margins `{f_{i,p}(x)}_{i ∈ [N]}` whenever `b p ≠ 0`. -/
private theorem quantileMargin_eq_orderStatistic {ε : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (ξ : Fin N → E)
    (x : EuclideanSpace ℝ (Fin L)) {p : Fin P} (hbp : b p ≠ 0) :
    quantileMargin hN hε a b d ξ x p =
      TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ margin a b d ξ x i p) := by
  have hbpos : 0 < ‖b p‖ := norm_pos_iff.mpr hbp
  let f : ℝ → ℝ := fun t ↦ (t + d p - inner ℝ (a p) x) / ‖b p‖
  have hf : Monotone f := fun t₁ t₂ ht ↦
    div_le_div_of_nonneg_right (by linarith) hbpos.le
  have hcomp := TauCeti.orderStatistic_comp_of_monotone f hf (rankIdx hN hε) (fun i ↦ b p (ξ i))
  simpa [quantileMargin_def, quantile_def, margin_def, f, Function.comp_def] using hcomp.symm

end Helpers

section MainResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L N P : ℕ}

/-- **Lemma 2** (`manuscript.tex`, Lemma `lemma:2`): For any `x ∈ X_LA(κ)` with `κ ≥ 0` and
`θ ≥ 0`, setting `s` to the `(⌊ε N⌋₊ + 1)`-th smallest value of `{dist_hat(ξ_i, S(x))}_{i ∈ [N]}`
and `r_i = max 0 (s - dist_hat(ξ_i, S(x)))` yields a valid witness for `X_LA(κ)`. -/
theorem lemma2_la_orderStatistic [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 ≤ θ)
    {X : Set (EuclideanSpace ℝ (Fin L))} {a : Fin P → EuclideanSpace ℝ (Fin L)}
    {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ} {ξ : Fin N → E} {κ : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin L)} (hκ : ∀ i, 0 ≤ κ i)
    (hx : x ∈ laFeasibleSet X a b d ξ ε θ κ) :
    ∃ (s : ℝ) (r : Fin N → ℝ),
      s = TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ approxDist a b d ξ κ x i) ∧
      r = (fun i ↦ max 0 (s - approxDist a b d ξ κ x i)) ∧
      0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧ θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
      ∀ i p, s - r i ≤ κ i * margin a b d ξ x i p := by
  rcases (mem_laFeasibleSet_iff.mp hx).2 with ⟨s₀, r₀, _, hr₀0, hobj₀, hmarg₀⟩
  set val : Fin N → ℝ := fun i ↦ approxDist a b d ξ κ x i
  set sStar : ℝ := TauCeti.orderStatistic (rankIdx hN hε) val
  set rStar : Fin N → ℝ := fun i ↦ max 0 (sStar - val i)
  have hrv₀ : ∀ i, s₀ - r₀ i ≤ val i := by
    intro i
    obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : Fin P ↦ margin a b d ξ x i p)
    have hval : val i = κ i * margin a b d ξ x i p₀ := by
      change approxDist a b d ξ κ x i = κ i * margin a b d ξ x i p₀
      rw [approxDist_def, hp₀]
    rw [hval]
    exact hmarg₀ i p₀
  have hmax := orderStatistic_maximizes_slack hN hε val hr₀0 hrv₀
  have hobjStar : θ * (N : ℝ) ≤ ε * (N : ℝ) * sStar - ∑ i, rStar i := le_trans hobj₀ hmax
  have hrStar0 : ∀ i, 0 ≤ rStar i := fun i ↦ le_max_left 0 (sStar - val i)
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, rStar i := Finset.sum_nonneg fun i _ ↦ hrStar0 i
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsStar0 : 0 ≤ sStar := by
    have hprod : 0 ≤ ε * (N : ℝ) * sStar := by
      have hθN : 0 ≤ θ * (N : ℝ) := mul_nonneg hθ hNpos.le
      linarith
    exact nonneg_of_mul_nonneg_right hprod (mul_pos hε.1 hNpos)
  have hmargStar : ∀ i p, sStar - rStar i ≤ κ i * margin a b d ξ x i p := by
    intro i p
    have h1 : sStar - rStar i ≤ val i := by
      have : sStar - val i ≤ rStar i := le_max_right 0 (sStar - val i)
      linarith
    have h2 : val i ≤ κ i * margin a b d ξ x i p := by
      change approxDist a b d ξ κ x i ≤ κ i * margin a b d ξ x i p
      rw [approxDist_def]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ p)) (hκ i)
    exact le_trans h1 h2
  exact ⟨sStar, rStar, rfl, rfl, hsStar0, hrStar0, hobjStar, hmargStar⟩

/-- The Linear Approximation feasible set `X_LA(κ)` is an inner approximation of the exact
RHS-WDRJCC feasible set `X_Exact` for every `κ ∈ [0, 1]^N`. -/
theorem laFeasibleSet_subset_exactFeasibleSet {ε θ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin L))} {a : Fin P → EuclideanSpace ℝ (Fin L)}
    {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ} {ξ : Fin N → E} {κ : Fin N → ℝ}
    (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1) :
    laFeasibleSet X a b d ξ ε θ κ ⊆ exactFeasibleSet X a b d ξ ε θ := by
  intro x hx
  rcases mem_laFeasibleSet_iff.mp hx with ⟨hxX, s, r, hs, hr, hobj, hmarg⟩
  refine mem_exactFeasibleSet_iff.mpr ⟨hxX, s, r, hs, hr, hobj, fun i p ↦ ?_⟩
  exact le_trans (hmarg i p) (mul_le_max_zero_of_mem_Icc (hκ i))

/-- **Theorem 2** (`manuscript.tex`, Theorem `theorem:1`): The Strengthened Linear Approximation
feasible set `X_SLA(κ)` is an inner approximation of `X_Exact` for every `κ ∈ [0, 1]^N`. -/
theorem theorem2_slaFeasibleSet_subset_exactFeasibleSet {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} {κ : Fin N → ℝ} (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1) :
    slaFeasibleSet hN hε X a b d ξ θ κ ⊆ exactFeasibleSet X a b d ξ ε θ := by
  intro x hx
  rcases mem_slaFeasibleSet_iff.mp hx with ⟨hxX, s, r, hs, hr, hobj, hmarg, _⟩
  exact laFeasibleSet_subset_exactFeasibleSet hκ
    (mem_laFeasibleSet_iff.mpr ⟨hxX, s, r, hs, hr, hobj, hmarg⟩)

/-- **Proposition 1** (`manuscript.tex`, Proposition `prop:2`): Adding the quantile inequalities
`s ≤ f_p^*(x)` strengthens the Linear Approximation without altering its `x`-feasible region:
`X_LA(κ) = X_SLA(κ)` whenever `θ > 0`, `b p ≠ 0`, and `κ ∈ [0, 1]^N`. -/
theorem prop1_laFeasibleSet_eq_slaFeasibleSet [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} {κ : Fin N → ℝ} (hb : ∀ p, b p ≠ 0)
    (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1) :
    laFeasibleSet X a b d ξ ε θ κ = slaFeasibleSet hN hε X a b d ξ θ κ := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    have hxX : x ∈ X := (mem_laFeasibleSet_iff.mp hx).1
    obtain ⟨s, r, hs_eq, _, hs0, hr0, hobj, hmarg⟩ :=
      lemma2_la_orderStatistic hN hε hθ.le (fun i ↦ (hκ i).1) hx
    refine mem_slaFeasibleSet_iff.mpr ⟨hxX, s, r, hs0, hr0, hobj, hmarg, fun p ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, r i := Finset.sum_nonneg fun i _ ↦ hr0 i
    have hs_pos : 0 < s := by
      have hθN : 0 < θ * (N : ℝ) := mul_pos hθ hNpos
      have hprod : 0 < ε * (N : ℝ) * s := by linarith
      exact pos_of_mul_pos_right hprod (mul_pos hε.1 hNpos).le
    rw [quantileMargin_eq_orderStatistic hN hε a b d ξ x (hb p)]
    by_contra hlt
    push Not at hlt
    have hcard_lt : (rankIdx hN hε : ℕ) <
        (Finset.univ.filter fun i : Fin N ↦ margin a b d ξ x i p < s).card :=
      (TauCeti.orderStatistic_lt_iff (rankIdx hN hε)
        (fun i ↦ margin a b d ξ x i p) s).mp hlt
    have hsub : (Finset.univ.filter fun i : Fin N ↦ margin a b d ξ x i p < s) ⊆
        (Finset.univ.filter fun i : Fin N ↦ approxDist a b d ξ κ x i < s) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      push Not at hge
      have happ_pos : 0 < approxDist a b d ξ κ x i := lt_of_lt_of_le hs_pos hge
      rw [approxDist_def] at hge happ_pos
      have hκi_pos : 0 < κ i := by
        rcases eq_or_lt_of_le (hκ i).1 with h0 | hpos
        · rw [← h0, zero_mul] at happ_pos
          exact absurd happ_pos (lt_irrefl 0)
        · exact hpos
      have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
          (fun q : Fin P ↦ margin a b d ξ x i q) :=
        pos_of_mul_pos_right happ_pos hκi_pos.le
      have hmarg_ge : Finset.univ.inf' Finset.univ_nonempty
          (fun q : Fin P ↦ margin a b d ξ x i q) ≤ margin a b d ξ x i p :=
        Finset.inf'_le _ (Finset.mem_univ p)
      have hmarg_pos : 0 < margin a b d ξ x i p := lt_of_lt_of_le hinf_pos hmarg_ge
      have hle_marg : s ≤ margin a b d ξ x i p := by
        calc s ≤ κ i * Finset.univ.inf' Finset.univ_nonempty
              (fun q : Fin P ↦ margin a b d ξ x i q) := hge
          _ ≤ κ i * margin a b d ξ x i p := mul_le_mul_of_nonneg_left hmarg_ge hκi_pos.le
          _ ≤ 1 * margin a b d ξ x i p := mul_le_mul_of_nonneg_right (hκ i).2 hmarg_pos.le
          _ = margin a b d ξ x i p := one_mul _
      linarith
    have hcard_app : (rankIdx hN hε : ℕ) <
        (Finset.univ.filter fun i : Fin N ↦ approxDist a b d ξ κ x i < s).card :=
      lt_of_lt_of_le hcard_lt (Finset.card_le_card hsub)
    have hs_lt : TauCeti.orderStatistic (rankIdx hN hε)
        (fun i ↦ approxDist a b d ξ κ x i) < s :=
      (TauCeti.orderStatistic_lt_iff (rankIdx hN hε)
        (fun i ↦ approxDist a b d ξ κ x i) s).mpr hcard_app
    rw [← hs_eq] at hs_lt
    exact lt_irrefl s hs_lt
  · intro x hx
    rcases mem_slaFeasibleSet_iff.mp hx with ⟨hxX, s, r, hs, hr, hobj, hmarg, _⟩
    exact mem_laFeasibleSet_iff.mpr ⟨hxX, s, r, hs, hr, hobj, hmarg⟩

/-- Dropping the constraints for indices outside `[N]_p` enlarges the feasible region:
`X_SLA(κ) ⊆ X_SFLA(κ)`. -/
theorem slaFeasibleSet_subset_sflaFeasibleSet {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} {κ : Fin N → ℝ} :
    slaFeasibleSet hN hε X a b d ξ θ κ ⊆ sflaFeasibleSet hN hε X a b d ξ θ κ := by
  intro x hx
  rcases mem_slaFeasibleSet_iff.mp hx with ⟨hxX, s, r, hs, hr, hobj, hmarg, hq⟩
  exact mem_sflaFeasibleSet_iff.mpr ⟨hxX, s, r, hs, hr, hobj, fun p i _ ↦ hmarg i p, hq⟩

/-- **Corollary 1** (`manuscript.tex`, Corollary `cor:1`): Under `θ > 0`, `b p ≠ 0`, and
`κ ∈ [0, 1]^N`, the feasible regions satisfy `X_LA(κ) = X_SLA(κ) ⊆ X_SFLA(κ)`. -/
theorem cor1_la_eq_sla_subset_sfla [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} {κ : Fin N → ℝ} (hb : ∀ p, b p ≠ 0)
    (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1) :
    laFeasibleSet X a b d ξ ε θ κ = slaFeasibleSet hN hε X a b d ξ θ κ ∧
      slaFeasibleSet hN hε X a b d ξ θ κ ⊆ sflaFeasibleSet hN hε X a b d ξ θ κ :=
  ⟨prop1_laFeasibleSet_eq_slaFeasibleSet hN hε hθ hb hκ,
    slaFeasibleSet_subset_sflaFeasibleSet hN hε⟩

/-- The reduced index set `[N]_p = {i ∈ [N] | b_p(ξ_i) < q_p}` has cardinality at most `⌊ε N⌋₊`
(proof of Corollary `cor:1`). -/
theorem card_reducedIndexSet_le {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (b : Fin P → StrongDual ℝ E) (ξ : Fin N → E) (p : Fin P) :
    (reducedIndexSet hN hε b ξ p).card ≤ ⌊ε * (N : ℝ)⌋₊ := by
  classical
  have hfilt : reducedIndexSet hN hε b ξ p =
      Finset.univ.filter (fun i : Fin N ↦ b p (ξ i) < quantile hN hε b ξ p) := by
    ext i
    simp [mem_reducedIndexSet_iff]
  rw [hfilt]
  by_contra hgt
  push Not at hgt
  have hlt : quantile hN hε b ξ p < quantile hN hε b ξ p := by
    rw [quantile_def]
    exact (TauCeti.orderStatistic_lt_iff (rankIdx hN hε) (fun i ↦ b p (ξ i))
      (TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ b p (ξ i)))).mpr
      (by simpa [rankIdx_val, quantile_def] using hgt)
  exact lt_irrefl _ hlt

/-- When the projected samples `{b_p(ξ_i)}_{i ∈ [N]}` are pairwise distinct, the reduced index
set `[N]_p` has exact cardinality `⌊ε N⌋₊`. -/
theorem card_reducedIndexSet_eq_of_injective {ε : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (b : Fin P → StrongDual ℝ E) (ξ : Fin N → E) (p : Fin P)
    (hinj : Function.Injective (fun i : Fin N ↦ b p (ξ i))) :
    (reducedIndexSet hN hε b ξ p).card = ⌊ε * (N : ℝ)⌋₊ := by
  classical
  apply le_antisymm (card_reducedIndexSet_le hN hε b ξ p)
  set q : ℝ := quantile hN hε b ξ p
  have hle_card : ⌊ε * (N : ℝ)⌋₊ <
      (Finset.univ.filter fun i : Fin N ↦ b p (ξ i) ≤ q).card := by
    have h := (TauCeti.orderStatistic_le_iff (rankIdx hN hε) (fun i ↦ b p (ξ i)) q).mp
      (by rw [← quantile_def])
    simpa [rankIdx_val] using h
  have hsub : (Finset.univ.filter fun i : Fin N ↦ b p (ξ i) ≤ q) ⊆
      reducedIndexSet hN hε b ξ p ∪ (Finset.univ.filter fun i : Fin N ↦ b p (ξ i) = q) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_reducedIndexSet_iff] at hi ⊢
    exact lt_or_eq_of_le hi
  have heq_card : (Finset.univ.filter fun i : Fin N ↦ b p (ξ i) = q).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hinj (hi.trans hj.symm)
  have hbound : (Finset.univ.filter fun i : Fin N ↦ b p (ξ i) ≤ q).card ≤
      (reducedIndexSet hN hε b ξ p).card + 1 :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left heq_card _))
  omega

/-- SLA includes at least `N * P - ⌊ε N⌋₊ * P` additional margin inequalities compared to SFLA
(proof of Corollary `cor:1`). -/
theorem sla_extra_constraints_count_ge {ε : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (b : Fin P → StrongDual ℝ E) (ξ : Fin N → E) :
    N * P - ⌊ε * (N : ℝ)⌋₊ * P ≤
      ∑ p : Fin P, (N - (reducedIndexSet hN hε b ξ p).card) := by
  calc N * P - ⌊ε * (N : ℝ)⌋₊ * P
      = (N - ⌊ε * (N : ℝ)⌋₊) * P := (Nat.sub_mul N ⌊ε * (N : ℝ)⌋₊ P).symm
    _ = ∑ _p : Fin P, (N - ⌊ε * (N : ℝ)⌋₊) := by simp [Nat.mul_comm]
    _ ≤ ∑ p : Fin P, (N - (reducedIndexSet hN hε b ξ p).card) :=
        Finset.sum_le_sum fun p _ ↦ Nat.sub_le_sub_left (card_reducedIndexSet_le hN hε b ξ p) N

/-- When `{b_p(ξ_i)}_{i ∈ [N]}` is injective for every `p`, SLA has exactly
`N * P - ⌊ε N⌋₊ * P` additional margin inequalities compared to SFLA. -/
theorem sla_extra_constraints_count_eq_of_injective {ε : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (b : Fin P → StrongDual ℝ E) (ξ : Fin N → E)
    (hinj : ∀ p : Fin P, Function.Injective (fun i : Fin N ↦ b p (ξ i))) :
    ∑ p : Fin P, (N - (reducedIndexSet hN hε b ξ p).card) =
      N * P - ⌊ε * (N : ℝ)⌋₊ * P := by
  calc ∑ p : Fin P, (N - (reducedIndexSet hN hε b ξ p).card)
      = ∑ _p : Fin P, (N - ⌊ε * (N : ℝ)⌋₊) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [card_reducedIndexSet_eq_of_injective hN hε b ξ p (hinj p)]
    _ = (N - ⌊ε * (N : ℝ)⌋₊) * P := by simp [Nat.mul_comm]
    _ = N * P - ⌊ε * (N : ℝ)⌋₊ * P := Nat.sub_mul N ⌊ε * (N : ℝ)⌋₊ P

/-- **Corollary 2** (`manuscript.tex`, Corollary `cor:2`): When `κ = 1`, the feasible regions of
LA, SLA, and SFLA coincide: `X_LA(1) = X_SLA(1) = X_SFLA(1)`. -/
theorem cor2_la_eq_sla_eq_sfla_of_kappa_one [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} (hb : ∀ p, b p ≠ 0) :
    laFeasibleSet X a b d ξ ε θ (fun _ ↦ 1) =
        slaFeasibleSet hN hε X a b d ξ θ (fun _ ↦ 1) ∧
      slaFeasibleSet hN hε X a b d ξ θ (fun _ ↦ 1) =
        sflaFeasibleSet hN hε X a b d ξ θ (fun _ ↦ 1) := by
  refine ⟨prop1_laFeasibleSet_eq_slaFeasibleSet hN hε hθ hb (fun _ ↦ ⟨zero_le_one, le_rfl⟩), ?_⟩
  apply Set.Subset.antisymm (slaFeasibleSet_subset_sflaFeasibleSet hN hε)
  intro x hx
  rcases mem_sflaFeasibleSet_iff.mp hx with ⟨hxX, s, r, hs, hr, hobj, hsfla, hq⟩
  refine mem_slaFeasibleSet_iff.mpr ⟨hxX, s, r, hs, hr, hobj, fun i p ↦ ?_, hq⟩
  by_cases hi : i ∈ reducedIndexSet hN hε b ξ p
  · exact hsfla p i hi
  · have hge : quantile hN hε b ξ p ≤ b p (ξ i) := by
      simpa [mem_reducedIndexSet_iff] using hi
    have hbpos : 0 < ‖b p‖ := norm_pos_iff.mpr (hb p)
    have hqm : quantileMargin hN hε a b d ξ x p ≤ margin a b d ξ x i p := by
      rw [quantileMargin_def, margin_def]
      exact div_le_div_of_nonneg_right (by linarith) hbpos.le
    have hri : 0 ≤ r i := hr i
    have hsp : s ≤ quantileMargin hN hε a b d ξ x p := hq p
    linarith

/-- Equivalence of the Linear Approximation at `κ = 1` and Worst-case CVaR at the optimal
weight vector `w^*_p = ‖b_p‖⁻¹ / ∑_l ‖b_l‖⁻¹` (used in Corollary `cor:wcvar`). -/
theorem laFeasibleSet_one_eq_wcvarFeasibleSet_optimal [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 ≤ θ) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} (hb : ∀ p, b p ≠ 0) :
    laFeasibleSet X a b d ξ ε θ (fun _ ↦ 1) =
      wcvarFeasibleSet X a b d ξ ε θ (optimalWcvarWeight b) := by
  set C : ℝ := ∑ l : Fin P, ‖b l‖⁻¹
  have hCpos : 0 < C :=
    Finset.sum_pos (fun l _ ↦ inv_pos.mpr (norm_pos_iff.mpr (hb l))) Finset.univ_nonempty
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hεpos : 0 < ε := hε.1
  have hw_norm : ∀ p : Fin P, optimalWcvarWeight b p * ‖b p‖ = C⁻¹ := by
    intro p
    have hbp : ‖b p‖ ≠ 0 := norm_ne_zero_iff.mpr (hb p)
    rw [optimalWcvarWeight_apply]
    change ‖b p‖⁻¹ / C * ‖b p‖ = C⁻¹
    field_simp [hbp, hCpos.ne']
  have hw_expr : ∀ (x : EuclideanSpace ℝ (Fin L)) (i : Fin N) (p : Fin P),
      optimalWcvarWeight b p * (inner ℝ (a p) x - b p (ξ i) - d p) =
        -C⁻¹ * margin a b d ξ x i p := by
    intro x i p
    have hbp : ‖b p‖ ≠ 0 := norm_ne_zero_iff.mpr (hb p)
    rw [optimalWcvarWeight_apply, margin_apply]
    change ‖b p‖⁻¹ / C * (inner ℝ (a p) x - b p (ξ i) - d p) =
      -C⁻¹ * ((b p (ξ i) + d p - inner ℝ (a p) x) / ‖b p‖)
    field_simp [hbp, hCpos.ne']
    ring
  apply Set.Subset.antisymm
  · intro x hx
    rcases mem_laFeasibleSet_iff.mp hx with ⟨hxX, s, r, _, hr, hobj, hmarg⟩
    refine mem_wcvarFeasibleSet_iff.mpr ⟨hxX, fun i ↦ C⁻¹ * r i, C⁻¹, -C⁻¹ * s,
      fun i ↦ mul_nonneg (inv_nonneg.mpr hCpos.le) (hr i), ?_, ?_, fun p ↦ (hw_norm p).le⟩
    · have hsum : ∑ i : Fin N, C⁻¹ * r i = C⁻¹ * ∑ i : Fin N, r i := (Finset.mul_sum ..).symm
      rw [hsum]
      have hscaled : 0 ≤ ε * (N : ℝ) * s - ∑ i : Fin N, r i - θ * (N : ℝ) := by linarith
      have hfac : 0 < (ε * (N : ℝ) * C)⁻¹ := by positivity
      have hmul : 0 ≤ (ε * (N : ℝ) * C)⁻¹ *
          (ε * (N : ℝ) * s - ∑ i : Fin N, r i - θ * (N : ℝ)) :=
        mul_nonneg hfac.le hscaled
      have hid : -C⁻¹ * s + ε⁻¹ * (θ * C⁻¹ + (N : ℝ)⁻¹ * (C⁻¹ * ∑ i : Fin N, r i)) =
          -((ε * (N : ℝ) * C)⁻¹ * (ε * (N : ℝ) * s - ∑ i : Fin N, r i - θ * (N : ℝ))) := by
        field_simp [hεpos.ne', hNpos.ne', hCpos.ne']
        ring
      linarith
    · intro i p
      rw [hw_expr]
      have h1 : s - margin a b d ξ x i p ≤ r i := by linarith [hmarg i p]
      have h2 : C⁻¹ * (s - margin a b d ξ x i p) ≤ C⁻¹ * r i :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hCpos.le)
      linarith
  · intro x hx
    rcases mem_wcvarFeasibleSet_iff.mp hx with ⟨hxX, α, β, τ, hα, hobj, hmarg, hβ⟩
    have hCinv_le_β : C⁻¹ ≤ β := by
      have h0 := hβ 0
      rwa [hw_norm 0] at h0
    have hβ_pos : 0 < β := lt_of_lt_of_le (inv_pos.mpr hCpos) hCinv_le_β
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, α i := Finset.sum_nonneg fun i _ ↦ hα i
    have hτ_nonpos : τ ≤ 0 := by
      have hinner : 0 ≤ ε⁻¹ * (θ * β + (N : ℝ)⁻¹ * ∑ i : Fin N, α i) := by positivity
      linarith
    refine mem_laFeasibleSet_iff.mpr ⟨hxX, -C * τ, fun i ↦ C * α i,
      by nlinarith, fun i ↦ mul_nonneg hCpos.le (hα i), ?_, ?_⟩
    · have hsum : ∑ i : Fin N, C * α i = C * ∑ i : Fin N, α i := (Finset.mul_sum ..).symm
      rw [hsum]
      have hobj' : τ + ε⁻¹ * (θ * C⁻¹ + (N : ℝ)⁻¹ * ∑ i : Fin N, α i) ≤ 0 := by
        have hθβ : θ * C⁻¹ ≤ θ * β := mul_le_mul_of_nonneg_left hCinv_le_β hθ
        have hinv : ε⁻¹ * (θ * C⁻¹ + (N : ℝ)⁻¹ * ∑ i : Fin N, α i) ≤
            ε⁻¹ * (θ * β + (N : ℝ)⁻¹ * ∑ i : Fin N, α i) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hεpos.le)
        linarith
      have hmul : (ε * (N : ℝ) * C) *
          (τ + ε⁻¹ * (θ * C⁻¹ + (N : ℝ)⁻¹ * ∑ i : Fin N, α i)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hobj'
      have hid : (ε * (N : ℝ) * C) *
          (τ + ε⁻¹ * (θ * C⁻¹ + (N : ℝ)⁻¹ * ∑ i : Fin N, α i)) =
          θ * (N : ℝ) - (ε * (N : ℝ) * (-C * τ) - C * ∑ i : Fin N, α i) := by
        field_simp [hεpos.ne', hNpos.ne', hCpos.ne']
        ring
      linarith
    · intro i p
      have h1 := hmarg i p
      rw [hw_expr] at h1
      have h2 : C * (-C⁻¹ * margin a b d ξ x i p - τ) ≤ C * α i :=
        mul_le_mul_of_nonneg_left h1 hCpos.le
      have h3 : C * (-C⁻¹ * margin a b d ξ x i p - τ) = -margin a b d ξ x i p - C * τ := by
        field_simp [hCpos.ne']
      linarith

/-- **Corollary 3** (`manuscript.tex`, Corollary `cor:wcvar`): Under `θ > 0` and `b p ≠ 0`,
the Strengthened Linear Approximation at `κ = 1` coincides with Worst-case CVaR at the optimal
weight vector `w^*`: `X_SLA(1) = X_W-CVaR(w^*)`. -/
theorem cor3_slaFeasibleSet_one_eq_wcvarFeasibleSet [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} (hb : ∀ p, b p ≠ 0) :
    slaFeasibleSet hN hε X a b d ξ θ (fun _ ↦ 1) =
      wcvarFeasibleSet X a b d ξ ε θ (optimalWcvarWeight b) :=
  (prop1_laFeasibleSet_eq_slaFeasibleSet hN hε hθ hb (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).symm.trans
    (laFeasibleSet_one_eq_wcvarFeasibleSet_optimal hN hε hθ.le hb)

/-- **Corollary 4, Part (1)** (`manuscript.tex`, Corollary `cor:5`): If every exact-feasible
decision keeps all empirical samples inside the safety set `S(x)`, then `X_SLA(1) = X_Exact`. -/
theorem cor4_slaFeasibleSet_one_eq_exact_of_all_safe [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} (hb : ∀ p, b p ≠ 0)
    (hsafe : ∀ x ∈ exactFeasibleSet X a b d ξ ε θ, ∀ i : Fin N, ξ i ∈ safetySet a b d x) :
    slaFeasibleSet hN hε X a b d ξ θ (fun _ ↦ 1) = exactFeasibleSet X a b d ξ ε θ := by
  apply Set.Subset.antisymm
    (theorem2_slaFeasibleSet_subset_exactFeasibleSet hN hε (fun _ ↦ ⟨zero_le_one, le_rfl⟩))
  rw [← prop1_laFeasibleSet_eq_slaFeasibleSet hN hε hθ hb (fun _ ↦ ⟨zero_le_one, le_rfl⟩)]
  intro x hx
  rcases mem_exactFeasibleSet_iff.mp hx with ⟨hxX, s, r, hs, hr, hobj, hmarg⟩
  refine mem_laFeasibleSet_iff.mpr ⟨hxX, s, r, hs, hr, hobj, fun i p ↦ ?_⟩
  have hnonneg : 0 ≤ margin a b d ξ x i p := by
    rw [margin_apply]
    exact div_nonneg (mem_safetySet_iff.mp (hsafe x hx i) p) (norm_nonneg (b p))
  have hmax : max 0 (margin a b d ξ x i p) = margin a b d ξ x i p := max_eq_right hnonneg
  linarith [hmarg i p]

/-- When `ε ≤ 1 / N` and `θ > 0`, every decision in `X_Exact` keeps all empirical samples
inside `S(x)`. -/
private theorem all_samples_safe_of_eps_le_inv {ε θ : ℝ} (hN : 0 < N) (hθ : 0 < θ)
    {X : Set (EuclideanSpace ℝ (Fin L))} {a : Fin P → EuclideanSpace ℝ (Fin L)}
    {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ} {ξ : Fin N → E}
    (hb : ∀ p, b p ≠ 0) (hεN : ε ≤ (N : ℝ)⁻¹)
    {x : EuclideanSpace ℝ (Fin L)} (hx : x ∈ exactFeasibleSet X a b d ξ ε θ) :
    ∀ i : Fin N, ξ i ∈ safetySet a b d x := by
  rcases mem_exactFeasibleSet_iff.mp hx with ⟨_, s, r, hs, hr, hobj, hmarg⟩
  intro i
  rw [mem_safetySet_iff]
  intro p
  by_contra hneg
  push Not at hneg
  have hmp_neg : margin a b d ξ x i p < 0 := by
    rw [margin_apply]
    exact div_neg_of_neg_of_pos hneg (norm_pos_iff.mpr (hb p))
  have hsr : s - r i ≤ 0 := by
    have h := hmarg i p
    rw [max_eq_left hmp_neg.le] at h
    exact h
  have hr_le_sum : r i ≤ ∑ j : Fin N, r j :=
    Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hεN_le_one : ε * (N : ℝ) ≤ 1 := by
    calc ε * (N : ℝ) ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_right hεN hNpos.le
      _ = 1 := inv_mul_cancel₀ hNpos.ne'
  have hεNs_le_s : ε * (N : ℝ) * s ≤ s := by
    simpa using mul_le_mul_of_nonneg_right hεN_le_one hs
  have hθN_pos : 0 < θ * (N : ℝ) := mul_pos hθ hNpos
  linarith

/-- **Corollary 4, Part (2)** (`manuscript.tex`, Corollary `cor:5`): Whenever `ε ≤ 1 / N`,
the Strengthened Linear Approximation at `κ = 1` is exact: `X_SLA(1) = X_Exact`. -/
theorem cor4_slaFeasibleSet_one_eq_exact_of_eps_le_inv [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} (hb : ∀ p, b p ≠ 0) (hεN : ε ≤ (N : ℝ)⁻¹) :
    slaFeasibleSet hN hε X a b d ξ θ (fun _ ↦ 1) = exactFeasibleSet X a b d ξ ε θ :=
  cor4_slaFeasibleSet_one_eq_exact_of_all_safe hN hε hθ hb fun _ hx ↦
    all_samples_safe_of_eps_le_inv hN hθ hb hεN hx

/-- **Corollary 4** (`manuscript.tex`, Corollary `cor:5`): `X_SLA(1) = X_Exact` holds if either
all samples lie in `S(x)` for every `x ∈ X_Exact`, or `ε ≤ 1 / N`. -/
theorem cor4_slaFeasibleSet_one_eq_exact [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} (hb : ∀ p, b p ≠ 0)
    (hcond : (∀ x ∈ exactFeasibleSet X a b d ξ ε θ, ∀ i : Fin N, ξ i ∈ safetySet a b d x) ∨
      ε ≤ (N : ℝ)⁻¹) :
    slaFeasibleSet hN hε X a b d ξ θ (fun _ ↦ 1) = exactFeasibleSet X a b d ξ ε θ :=
  hcond.elim (cor4_slaFeasibleSet_one_eq_exact_of_all_safe hN hε hθ hb)
    (cor4_slaFeasibleSet_one_eq_exact_of_eps_le_inv hN hε hθ hb)

/-- Flowchart inclusion (`fig:flowchart`): Worst-case CVaR at the optimal weight vector `w^*`
is an inner approximation of `X_Exact`. -/
theorem wcvarFeasibleSet_optimal_subset_exactFeasibleSet [NeZero P] {ε θ : ℝ} (hN : 0 < N)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 ≤ θ) {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ}
    {ξ : Fin N → E} (hb : ∀ p, b p ≠ 0) :
    wcvarFeasibleSet X a b d ξ ε θ (optimalWcvarWeight b) ⊆
      exactFeasibleSet X a b d ξ ε θ := by
  rw [← laFeasibleSet_one_eq_wcvarFeasibleSet_optimal hN hε hθ hb]
  exact laFeasibleSet_subset_exactFeasibleSet (fun _ ↦ ⟨zero_le_one, le_rfl⟩)

/-- Concrete separation witness showing that `X_SLA(1)` can be a strict subset of `X_Exact`
when `ε > 1 / N` and some samples lie outside `S(x)` (confirming the sharpness of Corollary
`cor:5` and the strict inclusion in `fig:flowchart`). -/
theorem sla_strict_subset_exact_witness :
    let hN : (0 : ℕ) < 2 := by decide
    let hε : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let b : Fin 1 → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let d : Fin 1 → ℝ := fun _ ↦ 0
    let ξ : Fin 2 → ℝ := ![-10, 2]
    slaFeasibleSet hN hε X a b d ξ (1 / 4) (fun _ ↦ 1) ⊂
      exactFeasibleSet X a b d ξ (3 / 4) (1 / 4) := by
  intro hN hε X a b d ξ
  rw [Set.ssubset_iff_of_subset
    (theorem2_slaFeasibleSet_subset_exactFeasibleSet hN hε (fun _ ↦ ⟨zero_le_one, le_rfl⟩))]
  refine ⟨0, ?_, ?_⟩
  · refine mem_exactFeasibleSet_iff.mpr ⟨Set.mem_univ _, 2, ![2, 0], by norm_num, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
    · intro i p
      fin_cases p
      fin_cases i <;> simp [margin_apply, a, b, d, ξ]
  · intro hx
    rcases mem_slaFeasibleSet_iff.mp hx with ⟨_, s, r, hs, _, hobj, hmarg, _⟩
    have h0 : s - r 0 ≤ -10 := by
      simpa [margin_apply, a, b, d, ξ] using hmarg 0 0
    have h1 : s - r 1 ≤ 2 := by
      simpa [margin_apply, a, b, d, ξ] using hmarg 1 0
    rw [Fin.sum_univ_two] at hobj
    norm_num at hobj
    linarith

/-- Concrete separation witness with `κ ∈ [0, 1]^N`, `κ ≠ 1`, showing that `X_SLA(κ)` can be a
strict subset of `X_SFLA(κ)` (confirming that `κ = 1` is genuinely required in Corollary `cor:2`
and explaining the strict inclusion `X_SLA(κ) ⊆ X_SFLA(κ)` in Corollary `cor:1`). -/
theorem sla_strict_subset_sfla_witness :
    let hN : (0 : ℕ) < 2 := by decide
    let hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let b : Fin 1 → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let d : Fin 1 → ℝ := fun _ ↦ 0
    let ξ : Fin 2 → ℝ := ![1, 2]
    let κ : Fin 2 → ℝ := ![1, 0]
    slaFeasibleSet hN hε X a b d ξ (1 / 4) κ ⊂
      sflaFeasibleSet hN hε X a b d ξ (1 / 4) κ := by
  intro hN hε X a b d ξ κ
  rw [Set.ssubset_iff_of_subset (slaFeasibleSet_subset_sflaFeasibleSet hN hε)]
  have hrank : rankIdx hN hε = Fin.last 1 := by
    apply Fin.ext
    rw [rankIdx_val, Fin.val_last]
    have h1 : (1 / 2 : ℝ) * (2 : ℕ) = (1 : ℕ) := by norm_num
    rw [h1, Nat.floor_natCast]
  have hq0 : quantile hN hε b ξ 0 = 2 := by
    rw [quantile_def, hrank, TauCeti.orderStatistic_last]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ b 0 (ξ i)) =
        max (b 0 (ξ 0)) (b 0 (ξ 1)) := by
      simp [Fin.univ_succ, Finset.sup'_insert]
    rw [hsup]
    simp [b, ξ]
  refine ⟨0, ?_, ?_⟩
  · refine mem_sflaFeasibleSet_iff.mpr ⟨Set.mem_univ _, 2, ![1, 0], by norm_num, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
    · intro p i hi
      obtain rfl : p = 0 := Subsingleton.elim p 0
      rw [mem_reducedIndexSet_iff, hq0] at hi
      fin_cases i
      · simp [margin_apply, a, b, d, ξ, κ]
        norm_num
      · simp [b, ξ] at hi
    · intro p
      obtain rfl : p = 0 := Subsingleton.elim p 0
      rw [quantileMargin_def, hq0]
      simp [a, b, d]
  · intro hx
    rcases mem_slaFeasibleSet_iff.mp hx with ⟨_, s, r, _, hr, hobj, hmarg, _⟩
    have h1 : s - r 1 ≤ 0 := by
      simpa [margin_apply, a, b, d, ξ, κ] using hmarg 1 0
    have hr0 : 0 ≤ r 0 := hr 0
    rw [Fin.sum_univ_two] at hobj
    norm_num at hobj
    linarith

end MainResults

end Papers.arxiv_2505_11273

end
