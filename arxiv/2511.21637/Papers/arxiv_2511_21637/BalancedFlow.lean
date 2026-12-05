module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21637.Network
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Compact

/-!
# Balanced Flows, Property 1, and Potential-Drop Lemmas

Formalizes Definition 5 (`def.balanced`), Property 1, Lemma 3 (`lem.Inv-partial`), Lemma 4
(`lem.surplus-decrease`), and Lemma 5 (`lem.DPSV`) of Vazirani (arXiv:2511.21637):

* **Definition 5** (`def.balanced`) and **Property 1**: balanced flows (`IsBalancedFlow`),
  existence (`exists_isBalancedFlow`), variational inequality (`IsBalancedFlow.inner_sub_nonneg`),
  uniqueness of surplus vectors (`IsBalancedFlow.surplus_eq`, [DPSV] Corollary 8.7), and full
  characterization via max-flow + Property 1 (`isBalancedFlow_iff_isMaxFlow_and_property1`,
  [DPSV] Theorem 8.4).
* **Lemma 3** (`lem.Inv-partial`, `inv_partial_return`): partial return restores the Invariant
  and makes `S` tight.
* **Lemma 4** (`lem.surplus-decrease`, `surplus_decrease_potential_le`): if buyer `i`'s surplus
  decreases by `σ`, then `‖γ(f*)‖₂² ≤ ‖γ(f)‖₂² - σ²`.
* **Lemma 5** (`lem.DPSV`): public counterexample `lem_DPSV_literal_counterexample` refuting the
  reversed inequality printed in `main.tex:952`, together with the repaired [DPSV] Lemma 8.3
  (`lem_DPSV`).
* `partial_return_potential_le`: partial money return reduces the potential by at least
  `(surplus capB f i₀) ^ 2`.

## Main results

* `Papers.«arxiv-2511.21637».exists_isBalancedFlow`
* `Papers.«arxiv-2511.21637».IsBalancedFlow.surplus_eq`
* `Papers.«arxiv-2511.21637».isBalancedFlow_iff_isMaxFlow_and_property1`
* `Papers.«arxiv-2511.21637».inv_partial_return` (Lemma 3)
* `Papers.«arxiv-2511.21637».surplus_decrease_potential_le` (Lemma 4)
* `Papers.«arxiv-2511.21637».lem_DPSV_literal_counterexample` & `lem_DPSV` (Lemma 5)
* `Papers.«arxiv-2511.21637».partial_return_potential_le`
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.WeightedCut Finset

/-! ### Definition 5 (`def.balanced`), Property 1, and DPSV Characterization -/

section BalancedFlow

variable {B G : Type*} [Fintype B] [Fintype G]

/-- **Definition 5** (`def.balanced`): a feasible flow `f` in `(p, capB, E)` is *balanced* if it
minimizes the squared `ℓ₂` norm `Φ(f) = ∑ i, γ_i(f)²` over all feasible flows. -/
@[expose] def IsBalancedFlow (p : G → ℝ) (capB : B → ℝ) (E : B → G → Prop)
    (f : G → B → ℝ) : Prop :=
  IsFeasibleBipFlow p capB E f ∧ ∀ g, IsFeasibleBipFlow p capB E g →
    potential capB f ≤ potential capB g

/-- Existence of a balanced flow in every nonnegative network `(p, capB, E)` (via compactness). -/
theorem exists_isBalancedFlow {p : G → ℝ} {capB : B → ℝ} (E : B → G → Prop)
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i) :
    ∃ f : G → B → ℝ, IsBalancedFlow p capB E f := by
  let K : Set (G → B → ℝ) := {f | IsFeasibleBipFlow p capB E f}
  have h0 : (0 : G → B → ℝ) ∈ K :=
    ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun j => by simp [goodFlow_eq_sum, hp j],
      fun i => by simp [buyerFlow_eq_sum, hcap i]⟩
  have hK_closed : IsClosed K := by
    have hK_eq : K = {f : G → B → ℝ | (∀ j i, 0 ≤ f j i) ∧ (∀ j i, ¬ E i j → f j i = 0) ∧
        (∀ j : G, goodFlow f j ≤ p j) ∧ (∀ i : B, buyerFlow f i ≤ capB i)} := by
      ext f; exact isFeasibleBipFlow_iff
    rw [hK_eq]
    simp only [Set.ofPred_and, Set.ofPred_forall, goodFlow_eq_sum, buyerFlow_eq_sum]
    refine (isClosed_iInter fun j => isClosed_iInter fun i =>
      isClosed_le continuous_const (by fun_prop)).inter ?_
    refine (isClosed_iInter fun j => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const).inter ?_
    refine (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const).inter ?_
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hK_compact : IsCompact K := by
    let Box : Set (G → B → ℝ) :=
      Set.univ.pi fun j : G => Set.univ.pi fun _ : B => Set.Icc (0 : ℝ) (p j)
    have hBox : IsCompact Box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hBox.of_isClosed_subset hK_closed fun f hf => ?_
    intro j _ i _
    have hgj := hf.2.2.1 j
    rw [goodFlow_eq_sum] at hgj
    exact ⟨hf.1 j i, (Finset.single_le_sum (fun b _ => hf.1 j b) (Finset.mem_univ i)).trans hgj⟩
  have hcont : ContinuousOn (potential capB) K := by
    have hfun : potential capB = fun f => ∑ i : B, (capB i - ∑ j : G, f j i) ^ 2 :=
      funext fun f => by simp [potential_eq_sum, surplus_eq]
    rw [hfun]
    exact Continuous.continuousOn (by fun_prop)
  obtain ⟨f, hfK, hfmin⟩ := hK_compact.exists_isMinOn ⟨0, h0⟩ hcont
  exact ⟨f, hfK, fun g hg => hfmin hg⟩

/-- Convex combination of two feasible bipartite flows is feasible. -/
theorem IsFeasibleBipFlow.convex_comb {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f g : G → B → ℝ} (hf : IsFeasibleBipFlow p capB E f) (hg : IsFeasibleBipFlow p capB E g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsFeasibleBipFlow p capB E (fun j i => (1 - t) * f j i + t * g j i) := by
  refine ⟨fun j i => add_nonneg (mul_nonneg (by linarith) (hf.1 j i)) (mul_nonneg ht0 (hg.1 j i)),
    fun j i hE => by simp [hf.2.1 j i hE, hg.2.1 j i hE], fun j => ?_, fun i => ?_⟩
  · simp only [goodFlow_eq_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hf.2.2.1 j
    have h2 := hg.2.2.1 j
    rw [goodFlow_eq_sum] at h1 h2
    nlinarith
  · simp only [buyerFlow_eq_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hf.2.2.2 i
    have h2 := hg.2.2.2 i
    rw [buyerFlow_eq_sum] at h1 h2
    nlinarith

/-- **First-order variational inequality** for balanced flows: for any feasible flow `g`,
`⟨γ(f), γ(g) - γ(f)⟩ ≥ 0`. -/
theorem IsBalancedFlow.inner_sub_nonneg {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f g : G → B → ℝ} (hf : IsBalancedFlow p capB E f) (hg : IsFeasibleBipFlow p capB E g) :
    0 ≤ ∑ i : B, surplus capB f i * (surplus capB g i - surplus capB f i) := by
  by_contra hlt
  push Not at hlt
  set S₁ : ℝ := ∑ i : B, surplus capB f i * (surplus capB g i - surplus capB f i)
  set S₂ : ℝ := ∑ i : B, (surplus capB g i - surplus capB f i) ^ 2
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun i _ => sq_nonneg (surplus capB g i - surplus capB f i)
  set t : ℝ := min 1 (-S₁ / (S₂ + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ -S₁ / (S₂ + 1) := min_le_right _ _
  let h : G → B → ℝ := fun j i => (1 - t) * f j i + t * g j i
  have hh : IsFeasibleBipFlow p capB E h := hf.1.convex_comb hg ht0.le ht1
  have hsurp : ∀ i : B, surplus capB h i =
      surplus capB f i + t * (surplus capB g i - surplus capB f i) := by
    intro i
    simp only [surplus_eq, h, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hdiff : potential capB h - potential capB f = 2 * t * S₁ + t ^ 2 * S₂ := by
    simp only [potential_eq_sum, hsurp, ← Finset.sum_sub_distrib, S₁, S₂, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hge : 0 ≤ potential capB h - potential capB f := sub_nonneg.mpr (hf.2 h hh)
  have hmul : t * (S₂ + 1) ≤ -S₁ := (le_div_iff₀ (by linarith : 0 < S₂ + 1)).mp ht2
  nlinarith

/-- **Strong convexity / Pythagorean inequality** for balanced flows: for every feasible flow `g`,
`Φ(f) + ‖γ(g) - γ(f)‖₂² ≤ Φ(g)`. -/
theorem IsBalancedFlow.potential_add_sq_le {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f g : G → B → ℝ} (hf : IsBalancedFlow p capB E f) (hg : IsFeasibleBipFlow p capB E g) :
    potential capB f + ∑ i : B, (surplus capB g i - surplus capB f i) ^ 2 ≤ potential capB g := by
  have hident : potential capB g - potential capB f =
      (∑ i : B, (surplus capB g i - surplus capB f i) ^ 2) +
        2 * ∑ i : B, surplus capB f i * (surplus capB g i - surplus capB f i) := by
    simp only [potential_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith [hf.inner_sub_nonneg hg]

/-- **Corollary 8.7 of [DPSV]**: all balanced flows in `N(p, r)` have the exact same surplus
vector. -/
theorem IsBalancedFlow.surplus_eq {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f₁ f₂ : G → B → ℝ} (hf₁ : IsBalancedFlow p capB E f₁) (hf₂ : IsBalancedFlow p capB E f₂) :
    surplus capB f₁ = surplus capB f₂ := by
  have h1 := hf₁.potential_add_sq_le hf₂.1
  have h2 := hf₂.2 f₁ hf₁.1
  have hsum0 : ∑ i : B, (surplus capB f₂ i - surplus capB f₁ i) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  ext i
  have hterm0 : (surplus capB f₂ i - surplus capB f₁ i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp hterm0]

/-- Bipartite residual adjacency relation on `G ⊕ B` for flow `f` in `N(p, r)`:
forward edges `(.inl j) → (.inr i)` whenever `E i j`, and backward edges
`(.inr i) → (.inl j)` whenever `0 < f j i`. -/
@[expose] def BipResAdj (E : B → G → Prop) (f : G → B → ℝ) : G ⊕ B → G ⊕ B → Prop
  | .inl j, .inr i => E i j
  | .inr i, .inl j => 0 < f j i
  | _, _ => False

omit [Fintype B] [Fintype G] in
theorem bipResAdj_inl_inr {E : B → G → Prop} {f : G → B → ℝ} (j : G) (i : B) :
    BipResAdj E f (.inl j) (.inr i) ↔ E i j := Iff.rfl

omit [Fintype B] [Fintype G] in
theorem bipResAdj_inr_inl {E : B → G → Prop} {f : G → B → ℝ} (i : B) (j : G) :
    BipResAdj E f (.inr i) (.inl j) ↔ 0 < f j i := Iff.rfl

omit [Fintype B] [Fintype G] in
theorem bipResAdj_inl_inl {E : B → G → Prop} {f : G → B → ℝ} (j₁ j₂ : G) :
    BipResAdj E f (.inl j₁) (.inl j₂) ↔ False := Iff.rfl

omit [Fintype B] [Fintype G] in
theorem bipResAdj_inr_inr {E : B → G → Prop} {f : G → B → ℝ} (i₁ i₂ : B) :
    BipResAdj E f (.inr i₁) (.inr i₂) ↔ False := Iff.rfl

/-- **Property 1** (Section 4.1, [DPSV] Theorem 8.4): if `γ(i') < γ(i)` then there is no
residual path from `i'` to `i` in `R(f)|_{B ∪ G}`. -/
@[expose] def SatisfiesProperty1 (capB : B → ℝ) (E : B → G → Prop) (f : G → B → ℝ) : Prop :=
  ∀ i' i : B, surplus capB f i' < surplus capB f i →
    ¬ Relation.ReflTransGen (BipResAdj E f) (.inr i') (.inr i)

/-- Residual-path direction lemma in the bipartite graph `G ⊕ B`: if `u →* v` in `BipResAdj E f`,
there exists a direction `d : G → B → ℝ` supported on `E` and a positive step `μ > 0` such that
`f + μ • d ≥ 0`, and `d` moves one unit of flow from `u` to `v`. -/
private theorem exists_bip_res_dir [DecidableEq B] [DecidableEq G]
    {E : B → G → Prop} {f : G → B → ℝ} (hf_nn : ∀ j i, 0 ≤ f j i)
    (hf_supp : ∀ j i, ¬ E i j → f j i = 0)
    {u v : G ⊕ B} (huv : Relation.ReflTransGen (BipResAdj E f) u v) :
    ∃ (d : G → B → ℝ) (μ : ℝ), 0 < μ ∧
      (∀ j i, ¬ E i j → d j i = 0) ∧
      (∀ j : G, goodFlow d j = (if .inl j = u then 1 else 0) - (if .inl j = v then 1 else 0)) ∧
      (∀ i : B, buyerFlow d i = (if .inr i = v then 1 else 0) - (if .inr i = u then 1 else 0)) ∧
      (∀ j i, 0 ≤ f j i + μ * d j i) := by
  induction huv with
  | refl =>
    refine ⟨0, 1, one_pos, fun _ _ _ => rfl, fun j => by simp [goodFlow_eq_sum],
      fun i => by simp [buyerFlow_eq_sum], fun j i => by simpa using hf_nn j i⟩
  | @tail w z _ hwz ih =>
    obtain ⟨d, μ, hμ, hsupp, hgood, hbuy, hnn⟩ := ih
    cases w with
    | inl j₀ =>
      cases z with
      | inl _ => exact False.elim hwz
      | inr i₀ =>
        have hE : E i₀ j₀ := hwz
        let d' : G → B → ℝ := fun j i => d j i + if j = j₀ ∧ i = i₀ then 1 else 0
        refine ⟨d', μ, hμ, ?_, ?_, ?_, ?_⟩
        · intro j i hnotE
          have hne : ¬ (j = j₀ ∧ i = i₀) := fun ⟨hj, hi⟩ => hnotE (hi ▸ hj ▸ hE)
          simp [d', hsupp j i hnotE, hne]
        · intro j
          have hsum : goodFlow d' j = goodFlow d j + if j = j₀ then 1 else 0 := by
            simp only [goodFlow_eq_sum, d', Finset.sum_add_distrib]
            congr 1
            by_cases hj : j = j₀
            · subst hj
              rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (by simp)]
              simp
            · simp [hj]
          rw [hsum, hgood j]
          by_cases hj : j = j₀ <;> simp [hj]
        · intro i
          have hsum : buyerFlow d' i = buyerFlow d i + if i = i₀ then 1 else 0 := by
            simp only [buyerFlow_eq_sum, d', Finset.sum_add_distrib]
            congr 1
            by_cases hi : i = i₀
            · subst hi
              rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
              simp
            · simp [hi]
          rw [hsum, hbuy i]
          by_cases hi : i = i₀ <;> simp [hi]; ring
        · intro j i
          dsimp only [d']
          split_ifs
          · linarith [hnn j i]
          · simpa using hnn j i
    | inr i₀ =>
      cases z with
      | inr _ => exact False.elim hwz
      | inl j₀ =>
        have hpos : 0 < f j₀ i₀ := hwz
        have hE : E i₀ j₀ := by
          by_contra hnotE
          linarith [hf_supp j₀ i₀ hnotE]
        let d' : G → B → ℝ := fun j i => d j i - if j = j₀ ∧ i = i₀ then 1 else 0
        set μ' : ℝ := min μ (f j₀ i₀ / (|d j₀ i₀| + 1))
        have hden : 0 < |d j₀ i₀| + 1 := by positivity
        have hμ' : 0 < μ' := lt_min hμ (div_pos hpos hden)
        have hμ'_le : μ' ≤ μ := min_le_left _ _
        refine ⟨d', μ', hμ', ?_, ?_, ?_, ?_⟩
        · intro j i hnotE
          have hne : ¬ (j = j₀ ∧ i = i₀) := fun ⟨hj, hi⟩ => hnotE (hi ▸ hj ▸ hE)
          simp [d', hsupp j i hnotE, hne]
        · intro j
          have hsum : goodFlow d' j = goodFlow d j - if j = j₀ then 1 else 0 := by
            simp only [goodFlow_eq_sum, d', Finset.sum_sub_distrib]
            congr 1
            by_cases hj : j = j₀
            · subst hj
              rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (by simp)]
              simp
            · simp [hj]
          rw [hsum, hgood j]
          by_cases hj : j = j₀ <;> simp [hj]
        · intro i
          have hsum : buyerFlow d' i = buyerFlow d i - if i = i₀ then 1 else 0 := by
            simp only [buyerFlow_eq_sum, d', Finset.sum_sub_distrib]
            congr 1
            by_cases hi : i = i₀
            · subst hi
              rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
              simp
            · simp [hi]
          rw [hsum, hbuy i]
          by_cases hi : i = i₀ <;> simp [hi]
        · intro j i
          dsimp only [d']
          split_ifs with hji
          · obtain ⟨rfl, rfl⟩ := hji
            have h1 : μ' * (|d j i| + 1) ≤ f j i :=
              (le_div_iff₀ hden).mp (min_le_right _ _)
            have h2 : -(|d j i| + 1) ≤ d j i - 1 := by linarith [neg_abs_le (d j i)]
            nlinarith [mul_le_mul_of_nonneg_left h2 hμ'.le]
          · rw [sub_zero]
            rcases le_total 0 (d j i) with hd | hd
            · linarith [hf_nn j i, mul_nonneg hμ'.le hd]
            · have := mul_le_mul_of_nonpos_right hμ'_le hd
              linarith [hnn j i]

/-- Every balanced flow satisfies Property 1. -/
theorem IsBalancedFlow.property1 {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f : G → B → ℝ} (hf : IsBalancedFlow p capB E f) :
    SatisfiesProperty1 capB E f := by
  classical
  intro i' i hlt hpath
  have hne : i' ≠ i := fun h => lt_irrefl _ (h ▸ hlt)
  obtain ⟨d, μ, hμ, hsupp, hgood, hbuy, hnn⟩ :=
    exists_bip_res_dir hf.1.1 hf.1.2.1 hpath
  set ε : ℝ := min μ ((surplus capB f i - surplus capB f i') / 2)
  have hε : 0 < ε := lt_min hμ (half_pos (sub_pos.mpr hlt))
  have hε_μ : ε ≤ μ := min_le_left _ _
  have hε_gap : ε ≤ (surplus capB f i - surplus capB f i') / 2 := min_le_right _ _
  let g : G → B → ℝ := fun j b => f j b + ε * d j b
  have hg : IsFeasibleBipFlow p capB E g := by
    refine ⟨fun j b => ?_, fun j b hE => by simp [g, hf.1.2.1 j b hE, hsupp j b hE],
      fun j => ?_, fun b => ?_⟩
    · dsimp only [g]
      rcases le_total 0 (d j b) with hd | hd
      · linarith [hf.1.1 j b, mul_nonneg hε.le hd]
      · linarith [hnn j b, mul_le_mul_of_nonpos_right hε_μ hd]
    · have h0 : goodFlow d j = 0 := by simpa using hgood j
      have hgf : goodFlow g j = goodFlow f j + ε * goodFlow d j := by
        simp only [goodFlow_eq_sum, g, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hgf, h0, mul_zero, add_zero]
      exact hf.1.2.2.1 j
    · have hbf : buyerFlow g b = buyerFlow f b + ε * buyerFlow d b := by
        simp only [buyerFlow_eq_sum, g, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hbf, hbuy b]
      by_cases hb1 : b = i
      · subst hb1
        simp only [↓reduceIte, Sum.inr.injEq, hne.symm, sub_zero, mul_one]
        have := surplus_nonneg hf.1 i'
        simp only [surplus_eq_sub_buyerFlow] at hε_gap this
        linarith
      · by_cases hb2 : b = i'
        · subst hb2
          simp only [Sum.inr.injEq, hb1, ↓reduceIte, zero_sub, mul_neg, mul_one]
          linarith [hf.1.2.2.2 b]
        · simp only [Sum.inr.injEq, hb1, hb2, ↓reduceIte, sub_self, mul_zero, add_zero]
          exact hf.1.2.2.2 b
  have hsurp : ∀ b : B, surplus capB g b =
      surplus capB f b - ε * ((if b = i then 1 else 0) - (if b = i' then 1 else 0)) := by
    intro b
    have hbf : buyerFlow g b = buyerFlow f b + ε * buyerFlow d b := by
      simp only [buyerFlow_eq_sum, g, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [surplus_eq_sub_buyerFlow, hbf, hbuy b, surplus_eq_sub_buyerFlow]
    simp only [Sum.inr.injEq]
    ring
  have hpot_diff : potential capB g - potential capB f =
      2 * ε * (surplus capB f i' - surplus capB f i + ε) := by
    simp only [potential_eq_sum, ← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add i i' hne.symm (fun b ⟨hb1, hb2⟩ => by simp [hsurp b, hb1, hb2])]
    simp only [hsurp i, hsurp i', ↓reduceIte, hne, hne.symm]
    ring
  have hge := hf.2 g hg
  nlinarith

/-- Augmenting along a residual path from an unsaturated good `j₀` to a positive-surplus buyer `i`
produces a feasible flow of strictly larger value and strictly smaller squared-surplus potential. -/
private theorem exists_augment_of_resPath
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop} {f : G → B → ℝ}
    (hf : IsFeasibleBipFlow p capB E f) {j₀ : G} {i : B}
    (hj₀ : goodFlow f j₀ < p j₀) (hi : 0 < surplus capB f i)
    (hpath : Relation.ReflTransGen (BipResAdj E f) (.inl j₀) (.inr i)) :
    ∃ h : G → B → ℝ, IsFeasibleBipFlow p capB E h ∧
      flowValue f < flowValue h ∧ potential capB h < potential capB f := by
  classical
  obtain ⟨d, μ, hμ, hsupp, hgood, hbuy, hnn⟩ := exists_bip_res_dir hf.1 hf.2.1 hpath
  set ε : ℝ := min μ (min (p j₀ - goodFlow f j₀) (surplus capB f i))
  have hε : 0 < ε := lt_min hμ (lt_min (sub_pos.mpr hj₀) hi)
  have hε_μ : ε ≤ μ := min_le_left _ _
  have hε_p : ε ≤ p j₀ - goodFlow f j₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_s : ε ≤ surplus capB f i := (min_le_right _ _).trans (min_le_right _ _)
  let h : G → B → ℝ := fun j b => f j b + ε * d j b
  have hh : IsFeasibleBipFlow p capB E h := by
    refine ⟨fun j b => ?_, fun j b hE => by simp [h, hf.2.1 j b hE, hsupp j b hE],
      fun j => ?_, fun b => ?_⟩
    · dsimp only [h]
      rcases le_total 0 (d j b) with hd | hd
      · linarith [hf.1 j b, mul_nonneg hε.le hd]
      · linarith [hnn j b, mul_le_mul_of_nonpos_right hε_μ hd]
    · have hgf : goodFlow h j = goodFlow f j + ε * goodFlow d j := by
        simp only [goodFlow_eq_sum, h, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hgf, hgood j]
      by_cases hj : j = j₀
      · subst hj; simp only [reduceCtorEq, ↓reduceIte, sub_zero, mul_one]; linarith
      · simp only [Sum.inl.injEq, reduceCtorEq, hj, ↓reduceIte, sub_self, mul_zero, add_zero]
        exact hf.2.2.1 j
    · have hbf : buyerFlow h b = buyerFlow f b + ε * buyerFlow d b := by
        simp only [buyerFlow_eq_sum, h, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hbf, hbuy b]
      by_cases hb : b = i
      · subst hb
        rw [surplus_eq_sub_buyerFlow] at hε_s
        simp only [reduceCtorEq, ↓reduceIte, sub_zero, mul_one]; linarith
      · simp only [Sum.inr.injEq, reduceCtorEq, hb, ↓reduceIte, sub_self, mul_zero, add_zero]
        exact hf.2.2.2 b
  have hval_gt : flowValue f < flowValue h := by
    have hsum : flowValue h = flowValue f + ε := by
      rw [flowValue_eq_sum_goodFlow, flowValue_eq_sum_goodFlow]
      have hterm : ∀ k : G, goodFlow h k = goodFlow f k + if k = j₀ then ε else 0 := by
        intro k
        have hgf : goodFlow h k = goodFlow f k + ε * goodFlow d k := by
          simp only [goodFlow_eq_sum, h, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hgf, hgood k]
        by_cases hk : k = j₀ <;> simp [hk]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hsurp_h : ∀ b : B, surplus capB h b = surplus capB f b - if b = i then ε else 0 := by
    intro b
    have hbf : buyerFlow h b = buyerFlow f b + ε * buyerFlow d b := by
      simp only [buyerFlow_eq_sum, h, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [surplus_eq_sub_buyerFlow, hbf, hbuy b, surplus_eq_sub_buyerFlow]
    by_cases hb : b = i <;> simp [hb]; ring
  have hpot_lt : potential capB h < potential capB f := by
    simp only [potential_eq_sum]
    refine Finset.sum_lt_sum (fun b _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [hsurp_h b]
      by_cases hb : b = i
      · subst hb; simp only [↓reduceIte]; nlinarith
      · simp [hb]
    · rw [hsurp_h i, ite_eq_left rfl]; nlinarith
  exact ⟨h, hh, hval_gt, hpot_lt⟩

/-- Every balanced flow is a maximum flow in `(p, capB, E)`. -/
theorem IsBalancedFlow.isMaxFlow {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f : G → B → ℝ} (hf : IsBalancedFlow p capB E f) :
    IsMaxBipFlow p capB E f := by
  classical
  refine ⟨hf.1, fun g hg => ?_⟩
  let R : G ⊕ B → Prop := fun v =>
    ∃ j₀ : G, goodFlow f j₀ < p j₀ ∧ Relation.ReflTransGen (BipResAdj E f) (.inl j₀) v
  have hR_sat : ∀ i : B, R (.inr i) → surplus capB f i = 0 := by
    intro i ⟨j₀, hj₀_lt, hpath⟩
    by_contra hne
    have hsurp_pos : 0 < surplus capB f i := lt_of_le_of_ne (surplus_nonneg hf.1 i) (Ne.symm hne)
    obtain ⟨h, hh, _, hpot_lt⟩ := exists_augment_of_resPath hf.1 hj₀_lt hsurp_pos hpath
    linarith [hf.2 h hh]
  let S : Finset G := Finset.univ.filter fun j => R (.inl j)
  let T : Finset B := Finset.univ.filter fun i => R (.inr i)
  have hclosed : neighborG E S ⊆ T := by
    intro i hi
    obtain ⟨j, hjS, hEij⟩ := mem_neighborG.mp hi
    obtain ⟨j₀, hj₀, hpath⟩ := (Finset.mem_filter.mp hjS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀, hj₀, hpath.tail hEij⟩
  have hf_val : flowValue f = worthG p (Finset.univ \ S) + worthB capB T := by
    have h1 : ∀ j ∈ Finset.univ \ S, goodFlow f j = p j := by
      intro j hj
      have hjS : ¬ R (.inl j) := fun h => (Finset.mem_sdiff.mp hj).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_contra hne
      exact hjS ⟨j, lt_of_le_of_ne (hf.1.2.2.1 j) hne, Relation.ReflTransGen.refl⟩
    have h2 : ∀ j ∈ Finset.univ \ S, ∀ i ∈ T, f j i = 0 := by
      intro j hj i hi
      by_contra hne
      have hpos : 0 < f j i := lt_of_le_of_ne (hf.1.1 j i) (Ne.symm hne)
      obtain ⟨j₀, hj₀, hpath⟩ := (Finset.mem_filter.mp hi).2
      exact (Finset.mem_sdiff.mp hj).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀, hj₀, hpath.tail hpos⟩)
    have h3 : ∀ j ∈ S, ∀ i ∈ Finset.univ \ T, f j i = 0 := by
      intro j hj i hi
      exact hf.1.2.1 j i fun hE =>
        (Finset.mem_sdiff.mp hi).2 (hclosed (mem_neighborG.mpr ⟨j, hj, hE⟩))
    have h4 : ∀ i ∈ T, buyerFlow f i = capB i := by
      intro i hi
      have := hR_sat i (Finset.mem_filter.mp hi).2
      rw [surplus_eq_sub_buyerFlow] at this; linarith
    have hpartG : flowValue f = (∑ j ∈ Finset.univ \ S, goodFlow f j) + ∑ j ∈ S, goodFlow f j := by
      rw [flowValue_eq_sum_goodFlow, Finset.sum_sdiff (Finset.subset_univ S)]
    have hS_eq : ∑ j ∈ S, goodFlow f j = worthB capB T := by
      calc ∑ j ∈ S, goodFlow f j
          = ∑ j ∈ S, ∑ i ∈ T, f j i := by
            refine Finset.sum_congr rfl fun j hj => by
              rw [goodFlow_eq_sum]
              exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hiT =>
                h3 j hj i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT⟩)).symm
        _ = ∑ i ∈ T, ∑ j ∈ S, f j i := Finset.sum_comm
        _ = ∑ i ∈ T, buyerFlow f i := by
            refine Finset.sum_congr rfl fun i hi => by
              rw [buyerFlow_eq_sum]
              exact Finset.sum_subset (Finset.subset_univ _) fun j _ hjS =>
                h2 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩) i hi
        _ = worthB capB T := by
            rw [worthB_eq_sum]; exact Finset.sum_congr rfl fun i hi => h4 i hi
    rw [hpartG, hS_eq, worthG_eq_sum, Finset.sum_congr rfl fun j hj => h1 j hj]
  have hg_le : flowValue g ≤ worthG p (Finset.univ \ S) + worthB capB T :=
    flowValue_le_closed_cut hg hclosed
  linarith

/-- **Max-flow min-cut theorem** for the bipartite network `N(p, r)`: the value of any balanced
(hence maximum) flow equals `minRealCutBetween (netCap p capB E (bigCap p capB)) .source .sink`. -/
theorem IsBalancedFlow.flowValue_eq_minCut [DecidableEq B] [DecidableEq G]
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop} {f : G → B → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i) (hf : IsBalancedFlow p capB E f) :
    flowValue f = minRealCutBetween (netCap p capB E (bigCap p capB)) .source .sink := by
  classical
  have hmax := hf.isMaxFlow
  apply le_antisymm
  · obtain ⟨X, hs, ht, hX⟩ := exists_cutWeight_eq_minRealCutBetween
      (netCap p capB E (bigCap p capB)) (by simp : (NetVertex.source : NetVertex B G) ≠ .sink)
    obtain ⟨hclosed, hcw⟩ := minCut_closed hp hcap hs ht hX
    rw [← hX, hcw]
    exact flowValue_le_closed_cut hf.1 hclosed
  · let R : G ⊕ B → Prop := fun v =>
      ∃ j₀ : G, goodFlow f j₀ < p j₀ ∧ Relation.ReflTransGen (BipResAdj E f) (.inl j₀) v
    let S : Finset G := Finset.univ.filter fun j => R (.inl j)
    let T : Finset B := Finset.univ.filter fun i => R (.inr i)
    have hclosed : neighborG E S ⊆ T := by
      intro i hi
      obtain ⟨j, hjS, hEij⟩ := mem_neighborG.mp hi
      obtain ⟨j₀, hj₀, hpath⟩ := (Finset.mem_filter.mp hjS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀, hj₀, hpath.tail hEij⟩
    have hR_sat : ∀ i : B, R (.inr i) → surplus capB f i = 0 := by
      intro i ⟨j₀, hj₀_lt, hpath⟩
      by_contra hne
      have hsurp_pos : 0 < surplus capB f i := lt_of_le_of_ne (surplus_nonneg hf.1 i) (Ne.symm hne)
      obtain ⟨h, hh, hval_gt, _⟩ := exists_augment_of_resPath hf.1 hj₀_lt hsurp_pos hpath
      linarith [hmax.2 h hh]
    have h1 : ∀ j ∈ Finset.univ \ S, goodFlow f j = p j := by
      intro j hj
      have hjS : ¬ R (.inl j) := fun h => (Finset.mem_sdiff.mp hj).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_contra hne
      exact hjS ⟨j, lt_of_le_of_ne (hf.1.2.2.1 j) hne, Relation.ReflTransGen.refl⟩
    have h2 : ∀ j ∈ Finset.univ \ S, ∀ i ∈ T, f j i = 0 := by
      intro j hj i hi
      by_contra hne
      have hpos : 0 < f j i := lt_of_le_of_ne (hf.1.1 j i) (Ne.symm hne)
      obtain ⟨j₀, hj₀, hpath⟩ := (Finset.mem_filter.mp hi).2
      exact (Finset.mem_sdiff.mp hj).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀, hj₀, hpath.tail hpos⟩)
    have h3 : ∀ j ∈ S, ∀ i ∈ Finset.univ \ T, f j i = 0 := by
      intro j hj i hi
      exact hf.1.2.1 j i fun hE =>
        (Finset.mem_sdiff.mp hi).2 (hclosed (mem_neighborG.mpr ⟨j, hj, hE⟩))
    have h4 : ∀ i ∈ T, buyerFlow f i = capB i := by
      intro i hi
      have := hR_sat i (Finset.mem_filter.mp hi).2
      rw [surplus_eq_sub_buyerFlow] at this; linarith
    have hf_val : flowValue f = worthG p (Finset.univ \ S) + worthB capB T := by
      have hpartG : flowValue f =
          (∑ j ∈ Finset.univ \ S, goodFlow f j) + ∑ j ∈ S, goodFlow f j := by
        rw [flowValue_eq_sum_goodFlow, Finset.sum_sdiff (Finset.subset_univ S)]
      have hS_eq : ∑ j ∈ S, goodFlow f j = worthB capB T := by
        calc ∑ j ∈ S, goodFlow f j
            = ∑ j ∈ S, ∑ i ∈ T, f j i := by
              refine Finset.sum_congr rfl fun j hj => by
                rw [goodFlow_eq_sum]
                exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hiT =>
                  h3 j hj i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT⟩)).symm
          _ = ∑ i ∈ T, ∑ j ∈ S, f j i := Finset.sum_comm
          _ = ∑ i ∈ T, buyerFlow f i := by
              refine Finset.sum_congr rfl fun i hi => by
                rw [buyerFlow_eq_sum]
                exact Finset.sum_subset (Finset.subset_univ _) fun j _ hjS =>
                  h2 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩) i hi
          _ = worthB capB T := by
            rw [worthB_eq_sum]; exact Finset.sum_congr rfl fun i hi => h4 i hi
      rw [hpartG, hS_eq, worthG_eq_sum, Finset.sum_congr rfl fun j hj => h1 j hj]
    rw [hf_val, ← cutWeight_cutOfSets p capB E (bigCap p capB) hclosed]
    exact minRealCutBetween_le_cutWeight _ (source_mem_cutOfSets S T) (sink_notMem_cutOfSets S T)

/-- Existence of a maximum bipartite flow attaining `minRealCutBetween`. -/
theorem exists_isMaxBipFlow [DecidableEq B] [DecidableEq G]
    {p : G → ℝ} {capB : B → ℝ} (E : B → G → Prop)
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i) :
    ∃ f : G → B → ℝ, IsMaxBipFlow p capB E f ∧
      flowValue f = minRealCutBetween (netCap p capB E (bigCap p capB)) .source .sink := by
  obtain ⟨f, hf⟩ := exists_isBalancedFlow E hp hcap
  exact ⟨f, hf.isMaxFlow, hf.flowValue_eq_minCut hp hcap⟩

/-- Equivalence between `SatisfiesInvariant` and existence of a feasible flow saturating every
`(s, j)` edge (`goodFlow f j = p j`). -/
theorem satisfiesInvariant_iff_exists_saturating_flow
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i) :
    SatisfiesInvariant p capB E ↔
      ∃ f : G → B → ℝ, IsFeasibleBipFlow p capB E f ∧ ∀ j : G, goodFlow f j = p j := by
  classical
  constructor
  · intro hinv
    obtain ⟨f, hfmax, hfval⟩ := exists_isMaxBipFlow E hp hcap
    rw [(satisfiesInvariant_iff_source_minCut hp hcap).mp hinv] at hfval
    refine ⟨f, hfmax.1, fun j => ?_⟩
    by_contra hne
    have hlt : goodFlow f j < p j := lt_of_le_of_ne (hfmax.1.2.2.1 j) hne
    have hsum_lt := Finset.sum_lt_sum (s := Finset.univ)
      (fun k _ => hfmax.1.2.2.1 k) ⟨j, Finset.mem_univ j, hlt⟩
    rw [← flowValue_eq_sum_goodFlow] at hsum_lt
    linarith
  · rintro ⟨f, hf, hsat⟩
    intro S
    rw [worthG_eq_sum, worthB_eq_sum]
    calc ∑ j ∈ S, p j
        = ∑ j ∈ S, goodFlow f j := Finset.sum_congr rfl fun j _ => (hsat j).symm
      _ = ∑ j ∈ S, ∑ i ∈ neighborG E S, f j i := by
          refine Finset.sum_congr rfl fun j hj => by
            rw [goodFlow_eq_sum]
            exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
              hf.2.1 j i fun hE => hi (mem_neighborG.mpr ⟨j, hj, hE⟩)).symm
      _ = ∑ i ∈ neighborG E S, ∑ j ∈ S, f j i := Finset.sum_comm
      _ ≤ ∑ i ∈ neighborG E S, buyerFlow f i := Finset.sum_le_sum fun i _ => by
          rw [buyerFlow_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => hf.1 j i
      _ ≤ ∑ i ∈ neighborG E S, capB i := Finset.sum_le_sum fun i _ => hf.2.2.2 i

/-- Every max-flow saturates all `(s, j)` edges whenever the Invariant holds. -/
theorem IsMaxBipFlow.goodFlow_eq {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f : G → B → ℝ} (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i)
    (hinv : SatisfiesInvariant p capB E) (hf : IsMaxBipFlow p capB E f) (j : G) :
    goodFlow f j = p j := by
  obtain ⟨g, hg, hgsat⟩ := (satisfiesInvariant_iff_exists_saturating_flow hp hcap).mp hinv
  have hge : ∑ k : G, p k ≤ flowValue f := by
    have := hf.2 g hg
    rwa [flowValue_eq_sum_goodFlow, Finset.sum_congr rfl fun k _ => hgsat k] at this
  by_contra hne
  have hlt : goodFlow f j < p j := lt_of_le_of_ne (hf.1.2.2.1 j) hne
  have hsum_lt := Finset.sum_lt_sum (s := Finset.univ)
    (fun k _ => hf.1.2.2.1 k) ⟨j, Finset.mem_univ j, hlt⟩
  rw [← flowValue_eq_sum_goodFlow] at hsum_lt
  linarith

/-- Discrete Abel summation: if `a i ≥ 0` for all `i` and every positive superlevel set
`{i | a i ≥ c}` has nonnegative sum of `d i`, then `∑ i, a i * d i ≥ 0`. -/
private theorem abel_sum_nonneg_of_superlevel {ι : Type*} [Fintype ι]
    {a d : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsuper : ∀ c : ℝ, 0 < c → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => c ≤ a i), d i) :
    0 ≤ ∑ i : ι, a i * d i := by
  classical
  suffices ∀ k : ℕ, ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) →
      ((Finset.univ.filter fun i => 0 < a i).image a).card ≤ k →
      (∀ c : ℝ, 0 < c → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => c ≤ a i), d i) →
      0 ≤ ∑ i : ι, a i * d i by
    exact this _ a ha le_rfl hsuper
  intro k
  induction k with
  | zero =>
    intro a ha hcard _
    have hempty : (Finset.univ.filter fun i => 0 < a i) = ∅ := by
      have h0 : ((Finset.univ.filter fun i => 0 < a i).image a).card = 0 := Nat.le_zero.mp hcard
      rw [Finset.card_eq_zero, Finset.image_eq_empty] at h0; exact h0
    have ha0 : ∀ i, a i = 0 := fun i => le_antisymm (by
      by_contra hpos
      push Not at hpos
      have : i ∈ (∅ : Finset ι) := hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      simp at this) (ha i)
    simp [ha0]
  | succ k ih =>
    intro a ha hcard hsup
    set posVals : Finset ℝ := (Finset.univ.filter fun i => 0 < a i).image a
    rcases posVals.eq_empty_or_nonempty with hempty | hne
    · exact ih a ha (by change posVals.card ≤ k; rw [hempty]; simp) hsup
    · set c₀ : ℝ := posVals.min' hne
      have hc₀_mem : c₀ ∈ posVals := Finset.min'_mem posVals hne
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp hc₀_mem
      have hc₀_pos : 0 < c₀ := hi₀_eq ▸ (Finset.mem_filter.mp hi₀).2
      have hpos_iff : ∀ i : ι, 0 < a i ↔ c₀ ≤ a i := by
        intro i
        constructor
        · intro hi
          exact Finset.min'_le posVals (a i)
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)
        · intro hle; exact lt_of_lt_of_le hc₀_pos hle
      let a' : ι → ℝ := fun i => if 0 < a i then a i - c₀ else 0
      have ha'_nn : ∀ i, 0 ≤ a' i := fun i => by
        dsimp only [a']
        split_ifs with hi
        · exact sub_nonneg.mpr ((hpos_iff i).mp hi)
        · exact le_rfl
      have hcard' : ((Finset.univ.filter fun i => 0 < a' i).image a').card ≤ k := by
        have hsub : (Finset.univ.filter fun i => 0 < a' i).image a' ⊆
            (posVals.erase c₀).image (fun x => x - c₀) := by
          intro y hy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          have hi' : 0 < a' i := (Finset.mem_filter.mp hi).2
          have hai : 0 < a i := by
            by_contra hle; simp [a', hle] at hi'
          have ha'i : a' i = a i - c₀ := ite_eq_left hai
          have hne_c₀ : a i ≠ c₀ := by linarith
          refine Finset.mem_image.mpr ⟨a i, Finset.mem_erase.mpr ⟨hne_c₀,
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩, rfl⟩⟩,
            ha'i.symm⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_image_le (s := posVals.erase c₀) (f := fun x => x - c₀)
        have h3 := Finset.card_erase_of_mem hc₀_mem
        omega
      have hsup' : ∀ c : ℝ, 0 < c →
          0 ≤ ∑ i ∈ Finset.univ.filter (fun i => c ≤ a' i), d i := by
        intro c hc
        have hfilt : (Finset.univ.filter fun i => c ≤ a' i) =
            Finset.univ.filter fun i => c + c₀ ≤ a i := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, a']
          by_cases hi : 0 < a i
          · simp only [hi, ↓reduceIte]; constructor <;> intro h <;> linarith
          · simp only [hi, ↓reduceIte]
            have h0 : a i = 0 := le_antisymm (not_lt.mp hi) (ha i)
            constructor <;> intro h <;> linarith
        rw [hfilt]
        exact hsup (c + c₀) (by linarith)
      have hdecomp : ∑ i : ι, a i * d i =
          (∑ i : ι, a' i * d i) + c₀ * ∑ i ∈ Finset.univ.filter (fun i => c₀ ≤ a i), d i := by
        rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [a']
        by_cases hi : 0 < a i
        · have hge : c₀ ≤ a i := (hpos_iff i).mp hi
          simp only [hi, hge, ↓reduceIte]; ring
        · have h0 : a i = 0 := le_antisymm (not_lt.mp hi) (ha i)
          simp [h0, hc₀_pos.not_ge]
      rw [hdecomp]
      exact add_nonneg (ih a' ha'_nn hcard' hsup') (mul_nonneg hc₀_pos.le (hsup c₀ hc₀_pos))

/-- **Theorem 8.4 of [DPSV]**: a feasible flow in `N(p, r)` is balanced if and only if it is a
maximum flow and satisfies Property 1. -/
theorem isBalancedFlow_iff_isMaxFlow_and_property1 {p : G → ℝ} {capB : B → ℝ}
    {E : B → G → Prop} {f : G → B → ℝ} :
    IsBalancedFlow p capB E f ↔
      IsMaxBipFlow p capB E f ∧ SatisfiesProperty1 capB E f := by
  classical
  constructor
  · exact fun hf => ⟨hf.isMaxFlow, hf.property1⟩
  · rintro ⟨hfmax, hprop1⟩
    refine ⟨hfmax.1, fun g hg => ?_⟩
    have hsuper : ∀ c : ℝ, 0 < c →
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i => c ≤ surplus capB f i),
          (surplus capB g i - surplus capB f i) := by
      intro c hc
      let Ac : Finset B := Finset.univ.filter fun i => c ≤ surplus capB f i
      let Rc : G ⊕ B → Prop := fun v =>
        ∃ i ∈ Ac, Relation.ReflTransGen (BipResAdj E f) v (.inr i)
      let Sc : Finset G := Finset.univ.filter fun j => Rc (.inl j)
      have hRc_B : ∀ b : B, Rc (.inr b) ↔ b ∈ Ac := by
        intro b
        constructor
        · rintro ⟨i, hiAc, hpath⟩
          have hci : c ≤ surplus capB f i := (Finset.mem_filter.mp hiAc).2
          have hge : surplus capB f i ≤ surplus capB f b := by
            by_contra hlt
            push Not at hlt
            exact hprop1 b i hlt hpath
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci.trans hge⟩
        · intro hb; exact ⟨b, hb, Relation.ReflTransGen.refl⟩
      have hf_out : ∀ j ∈ Sc, ∀ b ∉ Ac, f j b = 0 := by
        intro j hj b hb
        by_contra hne
        have hpos : 0 < f j b := lt_of_le_of_ne (hfmax.1.1 j b) (Ne.symm hne)
        obtain ⟨i, hiAc, hpath⟩ := (Finset.mem_filter.mp hj).2
        have hstep : BipResAdj E f (.inr b) (.inl j) := hpos
        exact hb ((hRc_B b).mp ⟨i, hiAc, Relation.ReflTransGen.head hstep hpath⟩)
      have hnoE_in : ∀ j ∉ Sc, ∀ b ∈ Ac, ¬ E b j := by
        intro j hj b hb hE
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb,
          Relation.ReflTransGen.single hE⟩)
      have hSc_sat : ∀ j ∈ Sc, goodFlow f j = p j := by
        intro j hj
        by_contra hne
        have hj_lt : goodFlow f j < p j := lt_of_le_of_ne (hfmax.1.2.2.1 j) hne
        obtain ⟨i, hiAc, hpath⟩ := (Finset.mem_filter.mp hj).2
        have hsurp_pos : 0 < surplus capB f i := lt_of_lt_of_le hc (Finset.mem_filter.mp hiAc).2
        obtain ⟨h, hh, hval_gt, _⟩ := exists_augment_of_resPath hfmax.1 hj_lt hsurp_pos hpath
        linarith [hfmax.2 h hh]
      have hf_sum : ∑ b ∈ Ac, buyerFlow f b = worthG p Sc := by
        calc ∑ b ∈ Ac, buyerFlow f b
            = ∑ b ∈ Ac, ∑ j ∈ Sc, f j b := by
              refine Finset.sum_congr rfl fun b hb => by
                rw [buyerFlow_eq_sum]
                exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hjSc =>
                  hfmax.1.2.1 j b (hnoE_in j hjSc b hb)).symm
          _ = ∑ j ∈ Sc, ∑ b ∈ Ac, f j b := Finset.sum_comm
          _ = ∑ j ∈ Sc, goodFlow f j := by
              refine Finset.sum_congr rfl fun j hj => by
                rw [goodFlow_eq_sum]
                exact Finset.sum_subset (Finset.subset_univ _) fun b _ hbAc =>
                  hf_out j hj b hbAc
          _ = worthG p Sc := by
              rw [worthG_eq_sum]; exact Finset.sum_congr rfl fun j hj => hSc_sat j hj
      have hg_sum : ∑ b ∈ Ac, buyerFlow g b ≤ worthG p Sc := by
        calc ∑ b ∈ Ac, buyerFlow g b
            = ∑ b ∈ Ac, ∑ j ∈ Sc, g j b := by
              refine Finset.sum_congr rfl fun b hb => by
                rw [buyerFlow_eq_sum]
                exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hjSc =>
                  hg.2.1 j b (hnoE_in j hjSc b hb)).symm
          _ = ∑ j ∈ Sc, ∑ b ∈ Ac, g j b := Finset.sum_comm
          _ ≤ ∑ j ∈ Sc, goodFlow g j := Finset.sum_le_sum fun j _ => by
              rw [goodFlow_eq_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ac)
                fun b _ _ => hg.1 j b
          _ ≤ worthG p Sc := by
              rw [worthG_eq_sum]; exact Finset.sum_le_sum fun j _ => hg.2.2.1 j
      have hdiff : ∑ b ∈ Ac, (surplus capB g b - surplus capB f b) =
          (∑ b ∈ Ac, buyerFlow f b) - ∑ b ∈ Ac, buyerFlow g b := by
        simp only [surplus_eq_sub_buyerFlow, Finset.sum_sub_distrib]; ring
      linarith
    have hinner : 0 ≤ ∑ i : B, surplus capB f i * (surplus capB g i - surplus capB f i) :=
      abel_sum_nonneg_of_superlevel (surplus_nonneg hfmax.1) hsuper
    have hident : potential capB g - potential capB f =
        (∑ i : B, (surplus capB g i - surplus capB f i) ^ 2) +
          2 * ∑ i : B, surplus capB f i * (surplus capB g i - surplus capB f i) := by
      simp only [potential_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hsq_nn : 0 ≤ ∑ i : B, (surplus capB g i - surplus capB f i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

/-- Key decoupling property used in Step 6 of Algorithm 1: if no buyer outside `I` has a residual
path to any buyer in `I`, then `f` sends zero flow from `Γ(I)` to `B \ I`. -/
theorem flow_zero_from_neighborB_of_no_resPath {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f : G → B → ℝ} (hf : IsFeasibleBipFlow p capB E f) (I : Finset B)
    (hno : ∀ b ∉ I, ∀ i ∈ I, ¬ Relation.ReflTransGen (BipResAdj E f) (.inr b) (.inr i))
    {j : G} (hj : j ∈ neighborB E I) {b : B} (hb : b ∉ I) :
    f j b = 0 := by
  by_contra hne
  have hpos : 0 < f j b := lt_of_le_of_ne (hf.1 j b) (Ne.symm hne)
  obtain ⟨i, hiI, hEij⟩ := mem_neighborB.mp hj
  have hstep1 : BipResAdj E f (.inr b) (.inl j) := hpos
  have hstep2 : BipResAdj E f (.inl j) (.inr i) := hEij
  have hpath : Relation.ReflTransGen (BipResAdj E f) (.inr b) (.inr i) :=
    Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2)
  exact hno b hb i hiI hpath

end BalancedFlow

/-! ### Lemma 5 (`lem.DPSV`), Lemma 4 (`lem.surplus-decrease`), Lemma 3 (`lem.Inv-partial`),
and Partial-Return Potential Drop -/

section CoreLemmas

/-- **Counterexample to the literal reversed inequality printed in Lemma 5 (`lem.DPSV`,
`main.tex:952`)**: for `n = 1, a = 1, b₁ = 0, σ = 1, σ₁ = 0`, all hypotheses hold (`a ≥ b₁ ≥ 0`,
`∑ σ_l ≤ σ`, `σ, σ_l ≥ 0`), yet `(a + σ)² + (b₁ - σ₁)² = 4 > 0 = a² + b₁² - σ²`. -/
theorem lem_DPSV_literal_counterexample :
    ∃ (a σ : ℝ) (b σ_vec : Fin 1 → ℝ),
      (∀ i, 0 ≤ b i ∧ b i ≤ a) ∧ 0 ≤ σ ∧ (∀ i, 0 ≤ σ_vec i) ∧
      (∑ i : Fin 1, σ_vec i ≤ σ) ∧
      ¬ ((a + σ) ^ 2 + ∑ i : Fin 1, (b i - σ_vec i) ^ 2 ≤
          a ^ 2 + (∑ i : Fin 1, (b i) ^ 2) - σ ^ 2) := by
  refine ⟨1, 1, fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, zero_le_one,
    fun _ => le_rfl, by simp, ?_⟩
  norm_num

/-- **Lemma 5** (`lem.DPSV`, repaired to actual Lemma 8.3 of [DPSV]): if `0 ≤ a`, `0 ≤ b_i ≤ a`
for all `i`, `σ ≥ 0`, `σ_i ≥ 0`, and `∑ σ_i ≤ σ`, then
`‖(a, b₁, ..., b_n)‖² ≤ ‖(a + σ, b₁ - σ₁, ..., b_n - σ_n)‖² - σ²`. -/
theorem lem_DPSV {ι : Type*} [Fintype ι] {a σ : ℝ} {b σ_vec : ι → ℝ}
    (ha : 0 ≤ a) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ a) (_hσ : 0 ≤ σ) (hσ_vec : ∀ i, 0 ≤ σ_vec i)
    (hsum : ∑ i : ι, σ_vec i ≤ σ) :
    a ^ 2 + ∑ i : ι, (b i) ^ 2 ≤
      (a + σ) ^ 2 + (∑ i : ι, (b i - σ_vec i) ^ 2) - σ ^ 2 := by
  have hdiff : ((a + σ) ^ 2 + (∑ i : ι, (b i - σ_vec i) ^ 2) - σ ^ 2) -
      (a ^ 2 + ∑ i : ι, (b i) ^ 2) =
      2 * (a * σ - ∑ i : ι, b i * σ_vec i) + ∑ i : ι, (σ_vec i) ^ 2 := by
    have h1 : (∑ i : ι, (b i - σ_vec i) ^ 2) - ∑ i : ι, (b i) ^ 2 =
        (∑ i : ι, (σ_vec i) ^ 2) - 2 * ∑ i : ι, b i * σ_vec i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    linarith
  have hle : ∑ i : ι, b i * σ_vec i ≤ a * σ := by
    calc ∑ i : ι, b i * σ_vec i
        ≤ ∑ i : ι, a * σ_vec i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i).2 (hσ_vec i)
      _ = a * ∑ i : ι, σ_vec i := (Finset.mul_sum _ _ _).symm
      _ ≤ a * σ := mul_le_mul_of_nonneg_left hsum ha
  have hsq : 0 ≤ ∑ i : ι, (σ_vec i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

variable {B G : Type*} [Fintype B] [Fintype G]

/-- **Lemma 4** (`lem.surplus-decrease`): if `f` is feasible in `(p*, capB, E*)`, `f*` is a
balanced flow in `(p*, capB, E*)`, and for some buyer `i` we have
`surplus capB f* i = surplus capB f i - σ`, then `Φ(f*) ≤ Φ(f) - σ²`. -/
theorem surplus_decrease_potential_le {pStar : G → ℝ} {capB : B → ℝ} {EStar : B → G → Prop}
    {f fStar : G → B → ℝ} (hf_feas : IsFeasibleBipFlow pStar capB EStar f)
    (hfStar : IsBalancedFlow pStar capB EStar fStar) {i : B} {σ : ℝ}
    (hdrop : surplus capB fStar i = surplus capB f i - σ) :
    potential capB fStar ≤ potential capB f - σ ^ 2 := by
  have hpyth := hfStar.potential_add_sq_le hf_feas
  have hsingle : σ ^ 2 ≤ ∑ b : B, (surplus capB f b - surplus capB fStar b) ^ 2 := by
    have heq : (surplus capB f i - surplus capB fStar i) ^ 2 = σ ^ 2 := by
      rw [hdrop]; ring
    rw [← heq]
    exact Finset.single_le_sum (f := fun b => (surplus capB f b - surplus capB fStar b) ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

/-- **Lemma 3** (`lem.Inv-partial`): in Step 9(c)(iii)(C), if `(p, capB, E)` satisfies the
Invariant, setting `capB' = update capB i₀ 0` breaks the Invariant with min-cut `X`, then setting
`capB'' = update capB i₀ β` (where `β = worth(S) - worth_{capB'}(T)`) satisfies `0 < β ≤ capB i₀`,
restores `SatisfiesInvariant p capB'' E`, and makes `S` tight with `i₀ ∈ T`. -/
theorem inv_partial_return [DecidableEq B] [DecidableEq G]
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i)
    (hinv : SatisfiesInvariant p capB E) (i₀ : B)
    (hbreak : minRealCutBetween (netCap p (Function.update capB i₀ 0) E
      (bigCap p (Function.update capB i₀ 0))) .source .sink < ∑ j : G, p j)
    {X : Finset (NetVertex B G)} (hs : .source ∈ X) (ht : .sink ∉ X)
    (hXmin : cutWeight (netCap p (Function.update capB i₀ 0) E
      (bigCap p (Function.update capB i₀ 0))) X =
      minRealCutBetween (netCap p (Function.update capB i₀ 0) E
        (bigCap p (Function.update capB i₀ 0))) .source .sink) :
    let capB' := Function.update capB i₀ 0
    let S := Finset.univ.filter fun j : G => .good j ∈ X
    let T := Finset.univ.filter fun i : B => .buyer i ∈ X
    let β := worthG p S - worthB capB' T
    let capB'' := Function.update capB i₀ β
    0 < β ∧ β ≤ capB i₀ ∧ i₀ ∈ T ∧ S.Nonempty ∧
    SatisfiesInvariant p capB'' E ∧
    IsTightSet p capB'' E S ∧
    worthG p S = worthB capB'' T := by
  classical
  intro capB' S T β capB''
  have hcap' : ∀ i, 0 ≤ capB' i := fun i => by
    dsimp only [capB']
    by_cases h : i = i₀ <;> simp [h, hcap i]
  obtain ⟨hclosed, hcw⟩ := minCut_closed hp hcap' hs ht hXmin
  have hsplit : worthG p (Finset.univ \ S) + worthG p S = ∑ j : G, p j := by
    simp only [worthG_eq_sum]
    exact Finset.sum_sdiff (Finset.subset_univ S)
  have hβ_pos : 0 < β := by
    dsimp only [β]; linarith
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hwS : worthG p S = 0 := by simp [worthG_eq_sum, h]
    have hwT : 0 ≤ worthB capB' T := by
      rw [worthB_eq_sum]; exact Finset.sum_nonneg fun i _ => hcap' i
    dsimp only [β] at hβ_pos
    linarith
  have hi₀T : i₀ ∈ T := by
    by_contra hi₀
    have hT_eq : worthB capB' T = worthB capB T := by
      simp only [worthB_eq_sum]
      exact Finset.sum_congr rfl fun i hi => by
        have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
        simp [capB', hne]
    have hinvS : worthG p S ≤ worthB capB T := by
      refine (hinv S).trans ?_
      simp only [worthB_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hclosed fun i _ _ => hcap i
    dsimp only [β] at hβ_pos
    linarith
  have hworth_diff : ∀ (val : ℝ) (U : Finset B),
      worthB (Function.update capB i₀ val) U =
        worthB capB' U + if i₀ ∈ U then val else 0 := by
    intro val U
    simp only [worthB_eq_sum]
    by_cases hi : i₀ ∈ U
    · rw [ite_eq_left hi, ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
      have hrest : ∑ i ∈ U.erase i₀, Function.update capB i₀ val i =
          ∑ i ∈ U.erase i₀, capB' i :=
        Finset.sum_congr rfl fun i hi' => by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi').1
          simp [capB', hne]
      simp [capB', hrest]; ring
    · rw [ite_eq_right hi, add_zero]
      exact Finset.sum_congr rfl fun i hi' => by
        have hne : i ≠ i₀ := fun h => hi (h ▸ hi')
        simp [capB', hne]
  have hcapB_eq : Function.update capB i₀ (capB i₀) = capB := Function.update_eq_self i₀ capB
  have hβ_le : β ≤ capB i₀ := by
    have h1 := hworth_diff (capB i₀) T
    rw [hcapB_eq, ite_eq_left hi₀T] at h1
    have hinvS : worthG p S ≤ worthB capB T := by
      refine (hinv S).trans ?_
      simp only [worthB_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hclosed fun i _ _ => hcap i
    dsimp only [β]; linarith
  have hinv'' : SatisfiesInvariant p capB'' E := by
    intro S'
    by_cases hi₀' : i₀ ∈ neighborG E S'
    · have hcw' : worthG p (Finset.univ \ S) + worthB capB' T ≤
          worthG p (Finset.univ \ S') + worthB capB' (neighborG E S') := by
        rw [← hcw, hXmin,
          ← cutWeight_cutOfSets p capB' E (bigCap p capB') (S := S') (T := neighborG E S')
            subset_rfl]
        exact minRealCutBetween_le_cutWeight _ (source_mem_cutOfSets _ _)
          (sink_notMem_cutOfSets _ _)
      have hsplit' : worthG p (Finset.univ \ S') + worthG p S' = ∑ j : G, p j := by
        simp only [worthG_eq_sum]
        exact Finset.sum_sdiff (Finset.subset_univ S')
      have hw'' := hworth_diff β (neighborG E S')
      rw [ite_eq_left hi₀'] at hw''
      dsimp only [capB'', β] at hw'' ⊢
      linarith
    · have hw'' : worthB capB'' (neighborG E S') = worthB capB (neighborG E S') := by
        simp only [worthB_eq_sum]
        exact Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ i₀ := fun h => hi₀' (h ▸ hi)
          simp [capB'', hne]
      rw [hw'']
      exact hinv S'
  have hT_tight : worthG p S = worthB capB'' T := by
    have hw'' := hworth_diff β T
    rw [ite_eq_left hi₀T] at hw''
    dsimp only [capB'', β] at hw'' ⊢
    linarith
  have hcap'' : ∀ i, 0 ≤ capB'' i := fun i => by
    dsimp only [capB'']
    by_cases h : i = i₀
    · subst h; simp [hβ_pos.le]
    · simp [h, hcap i]
  have hS_tight : worthG p S = worthB capB'' (neighborG E S) := by
    have h1 := hinv'' S
    have h2 : worthB capB'' (neighborG E S) ≤ worthB capB'' T := by
      simp only [worthB_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hclosed fun i _ _ => hcap'' i
    linarith
  exact ⟨hβ_pos, hβ_le, hi₀T, hS_ne, hinv'', ⟨hS_ne, hS_tight⟩, hT_tight⟩

/-- **Partial-return potential drop** (for Lemma 8 Case 2): after Step 9(c)(iii)(C) lowers
`capB i₀` to `β ∈ (0, capB i₀]` so that `(p, capB'', E)` satisfies the Invariant and `i₀` lies
in a tight set `(S, T)`, any balanced flow `f''` in `(p, capB'', E)` satisfies
`Φ''(f'') ≤ Φ(f) - γ_{i₀}(f)²`. -/
theorem partial_return_potential_le [DecidableEq B]
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ i, 0 ≤ capB i)
    {i₀ : B} {β : ℝ} (hβ_pos : 0 < β) (_hβ_le : β ≤ capB i₀)
    (hinv'' : SatisfiesInvariant p (Function.update capB i₀ β) E)
    {S : Finset G} {T : Finset B} (hclosed : neighborG E S ⊆ T) (hi₀T : i₀ ∈ T)
    (hT_tight : worthG p S = worthB (Function.update capB i₀ β) T)
    {f f'' : G → B → ℝ} (hf : IsFeasibleBipFlow p capB E f)
    (hf'' : IsBalancedFlow p (Function.update capB i₀ β) E f'') :
    potential (Function.update capB i₀ β) f'' ≤ potential capB f - (surplus capB f i₀) ^ 2 := by
  classical
  set capB'' := Function.update capB i₀ β
  have hcap'' : ∀ i, 0 ≤ capB'' i := fun i => by
    dsimp only [capB'']
    by_cases h : i = i₀
    · subst h; simp [hβ_pos.le]
    · simp [h, hcap i]
  have hsat'' : ∀ j : G, goodFlow f'' j = p j := fun j =>
    hf''.isMaxFlow.goodFlow_eq hp hcap'' hinv'' j
  have hsurp''_i₀ : surplus capB'' f'' i₀ = 0 := by
    have h1 : worthG p S ≤ ∑ i ∈ T, buyerFlow f'' i := by
      rw [worthG_eq_sum]
      calc ∑ j ∈ S, p j
          = ∑ j ∈ S, goodFlow f'' j := Finset.sum_congr rfl fun j _ => (hsat'' j).symm
        _ = ∑ j ∈ S, ∑ i ∈ T, f'' j i := by
            refine Finset.sum_congr rfl fun j hj => by
              rw [goodFlow_eq_sum]
              exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hiT =>
                hf''.1.2.1 j i fun hE => hiT (hclosed (mem_neighborG.mpr ⟨j, hj, hE⟩))).symm
        _ = ∑ i ∈ T, ∑ j ∈ S, f'' j i := Finset.sum_comm
        _ ≤ ∑ i ∈ T, buyerFlow f'' i := Finset.sum_le_sum fun i _ => by
            rw [buyerFlow_eq_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun j _ _ => hf''.1.1 j i
    by_contra hne
    have hlt : buyerFlow f'' i₀ < capB'' i₀ := lt_of_le_of_ne (hf''.1.2.2.2 i₀) fun h =>
      hne (by rw [surplus_eq_sub_buyerFlow, h, sub_self])
    have hsum_lt := Finset.sum_lt_sum (s := T) (fun i _ => hf''.1.2.2.2 i) ⟨i₀, hi₀T, hlt⟩
    rw [worthB_eq_sum] at hT_tight
    linarith
  rcases le_or_gt (buyerFlow f i₀) β with hle | hgt
  · have hf_feas'' : IsFeasibleBipFlow p capB'' E f := by
      refine ⟨hf.1, hf.2.1, hf.2.2.1, fun i => ?_⟩
      dsimp only [capB'']
      by_cases hi : i = i₀
      · subst hi; simp [hle]
      · simp [hi, hf.2.2.2 i]
    have hpyth := hf''.potential_add_sq_le hf_feas''
    have hsingle : (surplus capB'' f i₀ - surplus capB'' f'' i₀) ^ 2 ≤
        ∑ i : B, (surplus capB'' f i - surplus capB'' f'' i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (surplus capB'' f i - surplus capB'' f'' i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    have hpot_rel : potential capB'' f =
        potential capB f - (surplus capB f i₀) ^ 2 + (surplus capB'' f i₀) ^ 2 := by
      simp only [potential_eq_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (surplus capB'' f i) ^ 2 =
          ∑ i ∈ Finset.univ.erase i₀, (surplus capB f i) ^ 2 :=
        Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [surplus_eq_sub_buyerFlow, capB'', hne]
      rw [hrest]; ring
    rw [hsurp''_i₀, sub_zero] at hsingle
    linarith
  · have hbf_pos : 0 < buyerFlow f i₀ := hβ_pos.trans hgt
    set ρ : ℝ := β / buyerFlow f i₀
    have hρ0 : 0 ≤ ρ := div_nonneg hβ_pos.le hbf_pos.le
    have hρ1 : ρ ≤ 1 := (div_le_one hbf_pos).mpr hgt.le
    let h : G → B → ℝ := fun j i => if i = i₀ then ρ * f j i else f j i
    have hh_le : ∀ j i, h j i ≤ f j i := fun j i => by
      dsimp only [h]
      split_ifs
      · nlinarith [hf.1 j i]
      · exact le_rfl
    have hh_feas : IsFeasibleBipFlow p capB'' E h := by
      refine ⟨fun j i => by dsimp only [h]; split_ifs; exacts [mul_nonneg hρ0 (hf.1 j i), hf.1 j i],
        fun j i hE => by dsimp only [h]; split_ifs <;> simp [hf.2.1 j i hE],
        fun j => by
          have hfj := hf.2.2.1 j
          rw [goodFlow_eq_sum] at hfj ⊢
          exact (Finset.sum_le_sum fun i _ => hh_le j i).trans hfj,
        fun i => ?_⟩
      by_cases hi : i = i₀
      · subst hi
        have hbf : buyerFlow h i = β := by
          simp only [buyerFlow_eq_sum, h, ↓reduceIte, ← Finset.mul_sum]
          rw [← buyerFlow_eq_sum]
          exact div_mul_cancel₀ β hbf_pos.ne'
        simp [capB'', hbf]
      · have hbf : buyerFlow h i = buyerFlow f i := by
          simp only [buyerFlow_eq_sum, h, hi, ↓reduceIte]
        simp [capB'', hi, hbf, hf.2.2.2 i]
    have hpot_h : potential capB'' h = potential capB f - (surplus capB f i₀) ^ 2 := by
      simp only [potential_eq_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hi₀_zero : surplus capB'' h i₀ = 0 := by
        have hbf : buyerFlow h i₀ = β := by
          simp only [buyerFlow_eq_sum, h, ↓reduceIte, ← Finset.mul_sum]
          rw [← buyerFlow_eq_sum]
          exact div_mul_cancel₀ β hbf_pos.ne'
        simp [surplus_eq_sub_buyerFlow, capB'', hbf]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (surplus capB'' h i) ^ 2 =
          ∑ i ∈ Finset.univ.erase i₀, (surplus capB f i) ^ 2 :=
        Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [surplus_eq_sub_buyerFlow, buyerFlow_eq_sum, h, capB'', hne]
      rw [hi₀_zero, hrest]; ring
    linarith [hf''.2 h hh_feas]

end CoreLemmas

end Papers.arxiv_2511_21637
