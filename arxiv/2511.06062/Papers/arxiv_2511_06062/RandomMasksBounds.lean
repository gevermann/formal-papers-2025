module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06062.Propagation
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Random Bernoulli Observation Masks: Repaired High-Probability Recovery Bounds

This module proves repaired high-probability guarantees for i.i.d. Bernoulli observation masks
`Ω ~ ProbabilityTheory.setBernoulli Set.univ p`, addressing the gaps in Section 3.3 and Appendix
A.2 of Cifuentes and Li
(`arXiv:2511.06062v1`).

* For $d = 2$, bipartite cut counting gives unique recovery with probability at least
  $1 - 2(n_1 + n_2)^{1 - C/2}$ whenever $3 \le n_1 \le n_2$, $C \ge 4$, and
  $p \ge C \log(n_1 + n_2) / n_1$.
* For general $d \ge 2$, combining the 2D slice bound with pairwise disjoint cross-slice pairs
  yields axes propagation (and hence all propagation conditions and unique recovery) with high
  probability under the site-percolation scaling $p \ge C \log(n_0 + \dots + n_{d-1}) / n_0$.

## Main declarations

* `Papers.arxiv_2511_06062.matrix_uniqueRecovery_prob_ge_of_setBernoulli`,
  `Papers.arxiv_2511_06062.matrix_uniqueRecovery_prob_ge_of_log_threshold`: repaired $d = 2$
  high-probability unique recovery bounds on `ProbabilityTheory.setBernoulli`.
* `Papers.arxiv_2511_06062.tensor_satisfiesAProp_prob_ge_of_setBernoulli`: repaired general-$d$
  high-probability axes-propagation bound on `ProbabilityTheory.setBernoulli`.

## Source correspondence

* Section 3.3 and Appendix A.2.

## Formalization notes

* The literal claims in Lemma `\label{lem_nonsym_mat}` and Theorem `\label{general_hp}` are
  disproved in `Papers.arxiv_2511_06062.RandomMasksDisproof`. This module establishes valid
  high-probability bounds under corrected bipartite-cut and site-percolation scalings on
  `ProbabilityTheory.setBernoulli`.
-/

public section

namespace Papers.arxiv_2511_06062

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace (Set α)]
    [MeasurableSingletonClass (Set α)] (E : Set (Set α)) : MeasurableSet E :=
  E.toFinite.measurableSet

/-! ### 1. Repaired high-probability unique recovery bound for $d = 2$ -/

private lemma two_mul_bipartite_cut_ge {n₁ n₂ a b : ℕ} (hle : n₁ ≤ n₂) (ha : a ≤ n₁) (hb : b ≤ n₂)
    (hsum : 2 * (a + b) ≤ n₁ + n₂) :
    (a + b) * n₁ ≤ 2 * (a * (n₂ - b) + (n₁ - a) * b) := by
  zify [ha, hb, hle] at hsum ⊢
  set k : ℤ := (a : ℤ) + b
  set t : ℤ := 2 * k - ((n₂ : ℤ) - n₁)
  have hid : 4 * (2 * ((a : ℤ) * ((n₂ : ℤ) - b) + ((n₁ : ℤ) - a) * b) - k * n₁) =
      (4 * a - t) ^ 2 + (4 * k * n₁ - t ^ 2) := by dsimp [k, t]; ring
  have hnonneg : 0 ≤ (4 * a - t) ^ 2 + (4 * k * n₁ - t ^ 2) := by
    by_cases ht : 0 ≤ t
    · have ht1 : t ≤ 2 * n₁ := by dsimp [k, t]; omega
      have ht2 : t ≤ 2 * k := by dsimp [k, t]; omega
      nlinarith [sq_nonneg (4 * (a : ℤ) - t)]
    · have hlt : t < 0 := not_le.mp ht
      have h1 : (4 * (a : ℤ) - t) ^ 2 + (4 * k * n₁ - t ^ 2) =
          16 * a ^ 2 + 8 * a * (-t) + 4 * k * n₁ := by ring
      rw [h1]
      have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
      have hk0 : (0 : ℤ) ≤ k := by dsimp [k]; positivity
      have hn10 : (0 : ℤ) ≤ n₁ := Nat.cast_nonneg n₁
      nlinarith
  linarith

private lemma exists_small_disconnecting_cut {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (_hn₂ : 0 < n₂)
    {Ω : Finset (TensorGrid ![n₁, n₂])} (hnot : ¬ (maskBipartiteGraph Ω).Connected) :
    ∃ A : Finset (Fin n₁ ⊕ Fin n₂), 1 ≤ A.card ∧ 2 * A.card ≤ n₁ + n₂ ∧
      ∀ (i : Fin n₁) (j : Fin n₂),
        ((.inl i ∈ A ∧ .inr j ∉ A) ∨ (.inl i ∉ A ∧ .inr j ∈ A)) →
        matrixPair (n := ![n₁, n₂]) i j ∉ Ω := by
  classical
  let G := maskBipartiteGraph Ω
  let v₀ : Fin n₁ ⊕ Fin n₂ := .inl ⟨0, hn₁⟩
  let C : Finset (Fin n₁ ⊕ Fin n₂) := Finset.univ.filter fun w ↦ G.Reachable v₀ w
  have hv₀_mem : v₀ ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v₀⟩
  have hC_ne : ∃ w, w ∉ C := by
    let : Nonempty (Fin (![n₁, n₂] 0) ⊕ Fin (![n₁, n₂] 1)) := ⟨v₀⟩
    by_contra hall; push Not at hall
    exact hnot (SimpleGraph.Connected.mk fun u w ↦
      ((Finset.mem_filter.mp (hall u)).2).symm.trans (Finset.mem_filter.mp (hall w)).2)
  obtain ⟨w₀, hw₀⟩ := hC_ne
  have hcard_tot : Fintype.card (Fin n₁ ⊕ Fin n₂) = n₁ + n₂ := by simp
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v₀, hv₀_mem⟩
  have hCc_pos : 1 ≤ Cᶜ.card := Finset.card_pos.mpr ⟨w₀, Finset.mem_compl.mpr hw₀⟩
  have hsum_card : C.card + Cᶜ.card = n₁ + n₂ := by
    rw [Finset.card_add_card_compl, hcard_tot]
  have hno_cross : ∀ (i : Fin n₁) (j : Fin n₂),
      ((.inl i ∈ C ∧ .inr j ∉ C) ∨ (.inl i ∉ C ∧ .inr j ∈ C)) →
      matrixPair (n := ![n₁, n₂]) i j ∉ Ω := by
    intro i j hcross hmem
    have hadj : G.Adj (.inl i) (.inr j) := (maskBipartiteGraph_adj_inl_inr Ω i j).mpr hmem
    rcases hcross with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact hj <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2.trans hadj.reachable⟩
    · exact hi <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hj).2.trans hadj.symm.reachable⟩
  by_cases hle : 2 * C.card ≤ n₁ + n₂
  · exact ⟨C, hC_pos, hle, hno_cross⟩
  · refine ⟨Cᶜ, hCc_pos, by omega, fun i j hcross ↦ hno_cross i j ?_⟩
    simp only [Finset.mem_compl, not_not] at hcross
    exact hcross.elim Or.inr Or.inl

private lemma card_cutEdges {n₁ n₂ : ℕ} (A : Finset (Fin n₁ ⊕ Fin n₂)) :
    let E : Finset (TensorGrid ![n₁, n₂]) :=
      Finset.univ.filter fun α ↦
        (.inl (α 0) ∈ A ∧ .inr (α 1) ∉ A) ∨ (.inl (α 0) ∉ A ∧ .inr (α 1) ∈ A)
    let a := (Finset.univ.filter fun i : Fin n₁ ↦ Sum.inl i ∈ A).card
    let b := (Finset.univ.filter fun j : Fin n₂ ↦ Sum.inr j ∈ A).card
    a + b = A.card ∧ a ≤ n₁ ∧ b ≤ n₂ ∧ E.card = a * (n₂ - b) + (n₁ - a) * b := by
  intro E a b
  let A₁ : Finset (Fin n₁) := Finset.univ.filter fun i : Fin n₁ ↦ Sum.inl i ∈ A
  let A₂ : Finset (Fin n₂) := Finset.univ.filter fun j : Fin n₂ ↦ Sum.inr j ∈ A
  have ha_le : a ≤ n₁ := (Finset.card_le_univ A₁).trans_eq (Fintype.card_fin n₁)
  have hb_le : b ≤ n₂ := (Finset.card_le_univ A₂).trans_eq (Fintype.card_fin n₂)
  have hab : a + b = A.card := by
    have hdisj : Disjoint (A₁.image Sum.inl) (A₂.image Sum.inr) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx₂
        exact Sum.inr_ne_inl h
    have hunion : A₁.image Sum.inl ∪ A₂.image Sum.inr = A := by
      ext (i | j) <;> simp [A₁, A₂]
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hE_card : E.card = a * (n₂ - b) + (n₁ - a) * b := by
    let e : TensorGrid ![n₁, n₂] ≃ Fin n₁ × Fin n₂ :=
      { toFun := fun α ↦ (α 0, α 1)
        invFun := fun p ↦ matrixPair (n := ![n₁, n₂]) p.1 p.2
        left_inv := fun α ↦ matrixPair_eta α
        right_inv := fun ⟨i, j⟩ ↦ Prod.ext
          (by dsimp; exact matrixPair_zero (n := ![n₁, n₂]) i j)
          (by dsimp; exact matrixPair_one (n := ![n₁, n₂]) i j) }
    have h1 : E.card = (Finset.univ.filter fun p : Fin n₁ × Fin n₂ ↦
        (p.1 ∈ A₁ ∧ p.2 ∉ A₂) ∨ (p.1 ∉ A₁ ∧ p.2 ∈ A₂)).card := by
      refine Finset.card_bij (fun α _ ↦ e α) (fun α hα ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun p hp ↦ ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
      · simp only [E, A₁, A₂, e, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        exact hα
      · simp only [E, A₁, A₂, e, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_fn_symm_mk] at hp ⊢
        have hz : matrixPair (n := ![n₁, n₂]) p.1 p.2 0 = p.1 :=
          matrixPair_zero (n := ![n₁, n₂]) p.1 p.2
        have ho : matrixPair (n := ![n₁, n₂]) p.1 p.2 1 = p.2 :=
          matrixPair_one (n := ![n₁, n₂]) p.1 p.2
        simpa only [hz, ho] using hp
    rw [h1]
    have hsplit : (Finset.univ.filter fun p : Fin n₁ × Fin n₂ ↦
        (p.1 ∈ A₁ ∧ p.2 ∉ A₂) ∨ (p.1 ∉ A₁ ∧ p.2 ∈ A₂)) =
        (A₁ ×ˢ A₂ᶜ) ∪ (A₁ᶜ ×ˢ A₂) := by
      ext ⟨i, j⟩; simp
    have hdisj : Disjoint (A₁ ×ˢ A₂ᶜ) (A₁ᶜ ×ˢ A₂) :=
      Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
        simp only [Finset.mem_product, Finset.mem_compl] at h1 h2
        exact h2.1 h1.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]
  exact ⟨hab, ha_le, hb_le, hE_card⟩

private lemma geom_partial_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, r ^ k) ≤ r / (1 - r) := by
  induction m with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
    exact div_nonneg hr0 (sub_pos.mpr hr1).le
  | succ m ih =>
    have hsum : (∑ k ∈ Finset.Icc 1 (m + 1), r ^ k) =
        r * (1 - r ^ (m + 1)) / (1 - r) := by
      have hgeom : (∑ k ∈ Finset.range (m + 1), r ^ k) * (1 - r) = 1 - r ^ (m + 1) := by
        simpa [mul_comm] using geom_sum_mul_neg r (m + 1)
      have hshift : (∑ k ∈ Finset.Icc 1 (m + 1), r ^ k) =
          r * ∑ k ∈ Finset.range (m + 1), r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hj; omega⟩, by omega⟩) (fun k hk ↦ ?_)
        · simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
        · simp only [Finset.mem_Icc] at ha hb; omega
        · simp only [Finset.mem_Icc] at hk
          rw [← pow_succ', show k - 1 + 1 = k by omega]
      rw [hshift, eq_div_iff (sub_pos.mpr hr1).ne', mul_assoc, hgeom]
    rw [hsum]
    have hpow_nn : 0 ≤ r ^ (m + 1) := pow_nonneg hr0 _
    exact div_le_div_of_nonneg_right (by nlinarith) (sub_pos.mpr hr1).le

/-- Repaired $d = 2$ high-probability unique recovery bound on `ProbabilityTheory.setBernoulli`:
for $1 \le n_1 \le n_2$ and $p \in [0, 1]$ with $r := (n_1 + n_2) e^{-p n_1 / 2} < 1$, the random
mask $\Omega \sim \mathrm{setBer}(\mathrm{univ}, p)$ satisfies unique recovery (and all four
propagation conditions) with probability at least $1 - r / (1 - r)$. -/
theorem matrix_uniqueRecovery_prob_ge_of_setBernoulli {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₂)
    (p : unitInterval)
    (hr : ((n₁ + n₂ : ℕ) : ℝ) * Real.exp (-(p : ℝ) * n₁ / 2) < 1) :
    1 - (((n₁ + n₂ : ℕ) : ℝ) * Real.exp (-(p : ℝ) * n₁ / 2)) /
        (1 - ((n₁ + n₂ : ℕ) : ℝ) * Real.exp (-(p : ℝ) * n₁ / 2)) ≤
      (setBer((Set.univ : Set (TensorGrid ![n₁, n₂])), p)).real
        {S : Set (TensorGrid ![n₁, n₂]) |
          SatisfiesUniqueRecovery (Set.toFinite S).toFinset} := by
  classical
  have hn₂ : 0 < n₂ := lt_of_lt_of_le hn₁ hle
  have hn : ∀ k : Fin 2, 0 < (![n₁, n₂] : Fin 2 → ℕ) k := fun k ↦ by
    fin_cases k <;> assumption
  let r : ℝ := ((n₁ + n₂ : ℕ) : ℝ) * Real.exp (-(p : ℝ) * n₁ / 2)
  have hr_nn : 0 ≤ r := by positivity
  let μ := setBer((Set.univ : Set (TensorGrid ![n₁, n₂])), p)
  let Good : Set (Set (TensorGrid ![n₁, n₂])) :=
    {S | SatisfiesUniqueRecovery (Set.toFinite S).toFinset}
  let cutE (A : Finset (Fin n₁ ⊕ Fin n₂)) : Finset (TensorGrid ![n₁, n₂]) :=
    Finset.univ.filter fun α ↦
      (.inl (α 0) ∈ A ∧ .inr (α 1) ∉ A) ∨ (.inl (α 0) ∉ A ∧ .inr (α 1) ∈ A)
  let smallCuts (k : ℕ) : Finset (Finset (Fin n₁ ⊕ Fin n₂)) :=
    Finset.powersetCard k (Finset.univ : Finset (Fin n₁ ⊕ Fin n₂))
  have hbad_sub : Goodᶜ ⊆ ⋃ k ∈ Finset.Icc 1 ((n₁ + n₂) / 2),
      ⋃ A ∈ smallCuts k, {S : Set (TensorGrid ![n₁, n₂]) | Disjoint (cutE A : Set _) S} := by
    intro S hnotG
    have hnotConn : ¬ (maskBipartiteGraph (Set.toFinite S).toFinset).Connected := fun hc ↦
      hnotG ((satisfiesUniqueRecovery_iff_connected_maskBipartiteGraph hn _).mpr hc)
    obtain ⟨A, hA1, hA2, hno⟩ := exists_small_disconnecting_cut hn₁ hn₂ hnotConn
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hA1, by omega⟩) ?_
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, rfl⟩) ?_
    refine Set.disjoint_left.mpr fun α hαE hαS ↦ ?_
    have hαc := (Finset.mem_filter.mp hαE).2
    have hαmem : matrixPair (n := ![n₁, n₂]) (α 0) (α 1) ∈ (Set.toFinite S).toFinset := by
      rw [matrixPair_eta]; exact (Set.Finite.mem_toFinset _).mpr hαS
    exact hno (α 0) (α 1) hαc hαmem
  have hterm_le : ∀ k ∈ Finset.Icc 1 ((n₁ + n₂) / 2), ∀ A ∈ smallCuts k,
      μ.real {S : Set (TensorGrid ![n₁, n₂]) | Disjoint (cutE A : Set _) S} ≤
        Real.exp (-(p : ℝ) * n₁ / 2) ^ k := by
    intro k hk A hA
    have hAk : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hk_le : 2 * A.card ≤ n₁ + n₂ := by
      have := (Finset.mem_Icc.mp hk).2; omega
    obtain ⟨hab, ha_le, hb_le, hE_card⟩ := card_cutEdges A
    have hcut_ge : A.card * n₁ ≤ 2 * (cutE A).card := by
      rw [hE_card, ← hab]
      exact two_mul_bipartite_cut_ge hle ha_le hb_le (by omega)
    rw [setBernoulli_real_disjoint_finset p (Set.subset_univ _)]
    have h1 : (1 - (p : ℝ)) ≤ Real.exp (-(p : ℝ)) := by
      linarith [Real.add_one_le_exp (-(p : ℝ))]
    have h2 : (1 - (p : ℝ)) ^ (cutE A).card ≤ (Real.exp (-(p : ℝ))) ^ (cutE A).card :=
      pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) h1 _
    rw [← Real.exp_nat_mul] at h2
    rw [← Real.exp_nat_mul]
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hcut_r : (k : ℝ) * n₁ ≤ 2 * ((cutE A).card : ℝ) := by
      rw [← hAk]; exact_mod_cast hcut_ge
    nlinarith [p.2.1]
  have hbad_le : μ.real Goodᶜ ≤ r / (1 - r) := by
    calc μ.real Goodᶜ
        ≤ μ.real (⋃ k ∈ Finset.Icc 1 ((n₁ + n₂) / 2),
            ⋃ A ∈ smallCuts k, {S | Disjoint (cutE A : Set _) S}) :=
          measureReal_mono hbad_sub (measure_ne_top μ _)
      _ ≤ ∑ k ∈ Finset.Icc 1 ((n₁ + n₂) / 2),
            μ.real (⋃ A ∈ smallCuts k, {S | Disjoint (cutE A : Set _) S}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 ((n₁ + n₂) / 2),
            ∑ A ∈ smallCuts k, μ.real {S | Disjoint (cutE A : Set _) S} :=
          Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 ((n₁ + n₂) / 2),
            ∑ _A ∈ smallCuts k, Real.exp (-(p : ℝ) * n₁ / 2) ^ k :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun A hA ↦ hterm_le k hk A hA
      _ ≤ ∑ k ∈ Finset.Icc 1 ((n₁ + n₂) / 2), r ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
          have hcard_le : ((smallCuts k).card : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) ^ k := by
            have hc : (smallCuts k).card = (n₁ + n₂).choose k := by
              simp [smallCuts, Finset.card_powersetCard, Fintype.card_sum]
            rw [hc]
            have hdiv : ((n₁ + n₂ : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤
                ((n₁ + n₂ : ℕ) : ℝ) ^ k :=
              div_le_self (pow_nonneg (by positivity) k)
                (by exact_mod_cast Nat.factorial_pos k)
            exact (Nat.choose_le_pow_div k (n₁ + n₂)).trans hdiv
          exact mul_le_mul_of_nonneg_right hcard_le (pow_nonneg (Real.exp_pos _).le k)
      _ ≤ r / (1 - r) := geom_partial_sum_le hr_nn hr _
  have hmeasG : MeasurableSet Good := measurableSet_of_finite Good
  have hcomp := probReal_compl_eq_one_sub (μ := μ) hmeasG
  linarith

/-- Corollary of the repaired $d = 2$ bound under the sharp logarithmic threshold: for
$3 \le n_1 \le n_2$, $C \ge 4$, and $p \ge C \log(n_1 + n_2) / n_1$, unique recovery holds with
probability at least $1 - 2 (n_1 + n_2)^{1 - C / 2}$. -/
theorem matrix_uniqueRecovery_prob_ge_of_log_threshold {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hle : n₁ ≤ n₂)
    {C : ℝ} (hC : 4 ≤ C) (p : unitInterval)
    (hp : C * Real.log ((n₁ + n₂ : ℕ) : ℝ) / n₁ ≤ (p : ℝ)) :
    1 - 2 * ((n₁ + n₂ : ℕ) : ℝ) ^ (1 - C / 2) ≤
      (setBer((Set.univ : Set (TensorGrid ![n₁, n₂])), p)).real
        {S : Set (TensorGrid ![n₁, n₂]) |
          SatisfiesUniqueRecovery (Set.toFinite S).toFinset} := by
  classical
  have hn1_pos : 0 < n₁ := by omega
  have hsum_ge6 : (6 : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ n₁ + n₂ by omega)
  have hsum_pos : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := by linarith
  have hpn1 : C * Real.log ((n₁ + n₂ : ℕ) : ℝ) ≤ (p : ℝ) * n₁ := by
    rwa [div_le_iff₀ (by positivity : (0 : ℝ) < n₁)] at hp
  set r : ℝ := ((n₁ + n₂ : ℕ) : ℝ) * Real.exp (-(p : ℝ) * n₁ / 2)
  have hr_le : r ≤ ((n₁ + n₂ : ℕ) : ℝ) ^ (1 - C / 2) := by
    have hexp : -(p : ℝ) * n₁ / 2 ≤ -(C / 2) * Real.log ((n₁ + n₂ : ℕ) : ℝ) := by linarith
    calc r = ((n₁ + n₂ : ℕ) : ℝ) * Real.exp (-(p : ℝ) * n₁ / 2) := rfl
      _ ≤ ((n₁ + n₂ : ℕ) : ℝ) * Real.exp (-(C / 2) * Real.log ((n₁ + n₂ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hsum_pos.le
      _ = ((n₁ + n₂ : ℕ) : ℝ) ^ (1 : ℝ) * ((n₁ + n₂ : ℕ) : ℝ) ^ (-(C / 2)) := by
          rw [Real.rpow_one, Real.rpow_def_of_pos hsum_pos, mul_comm (Real.log _)]
      _ = ((n₁ + n₂ : ℕ) : ℝ) ^ (1 - C / 2) := by
          rw [← Real.rpow_add hsum_pos]; ring_nf
  have hr_le_half : r ≤ 1 / 2 := by
    refine hr_le.trans ?_
    have h1 : ((n₁ + n₂ : ℕ) : ℝ) ^ (1 - C / 2) ≤ ((n₁ + n₂ : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : ((n₁ + n₂ : ℕ) : ℝ) ^ (-1 : ℝ) = 1 / ((n₁ + n₂ : ℕ) : ℝ) := by
      rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [h2] at h1
    exact h1.trans (by rw [div_le_div_iff₀ hsum_pos (by norm_num)]; linarith)
  have hmain := matrix_uniqueRecovery_prob_ge_of_setBernoulli hn1_pos hle p (by linarith)
  have hfrac : r / (1 - r) ≤ 2 * ((n₁ + n₂ : ℕ) : ℝ) ^ (1 - C / 2) := by
    have h1mr : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    rw [div_le_iff₀ (by linarith)]
    have hrpow_nn : 0 ≤ ((n₁ + n₂ : ℕ) : ℝ) ^ (1 - C / 2) := Real.rpow_nonneg hsum_pos.le _
    nlinarith
  linarith

/-! ### 2. Repaired high-probability axes-propagation bound for general $d \ge 2$ -/

private lemma setBernoulli_real_forall_not_subset_pairwise_disjoint {α ι : Type*} [Finite α]
    (p : unitInterval) (F : Finset ι) (pair : ι → Finset α)
    (hcard : ∀ x ∈ F, (pair x).card = 2)
    (hdisj : Set.Pairwise (F : Set ι) fun x y ↦ Disjoint (pair x) (pair y)) :
    (setBer((Set.univ : Set α), p)).real {S : Set α | ∀ x ∈ F, ¬ (pair x : Set α) ⊆ S} =
      (1 - (p : ℝ) ^ 2) ^ F.card := by
  classical
  let : Fintype α := Fintype.ofFinite α
  induction F using Finset.induction with
  | empty =>
    simp
  | @insert x F hx ih =>
    have hcardF : ∀ y ∈ F, (pair y).card = 2 := fun y hy ↦ hcard y (Finset.mem_insert_of_mem hy)
    have hdisjF : Set.Pairwise (F : Set ι) fun y z ↦ Disjoint (pair y) (pair z) :=
      hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert x F))
    let v₁ : Set α := (pair x : Set α)
    let v₂ : Set α := ⋃ y ∈ F, (pair y : Set α)
    have hv : Disjoint v₁ v₂ := Set.disjoint_iUnion₂_right.mpr fun y hy ↦ by
      have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
      exact Finset.disjoint_coe.mpr (hdisj (Finset.mem_insert_self x F)
        (Finset.mem_insert_of_mem hy) hne)
    let A : Set (Set α) := {S : Set α | ¬ (pair x : Set α) ⊆ S}
    let B : Set (Set α) := {S : Set α | ∀ y ∈ F, ¬ (pair y : Set α) ⊆ S}
    have hAB : {S : Set α | ∀ y ∈ insert x F, ¬ (pair y : Set α) ⊆ S} = A ∩ B := by
      ext S; simp [A, B]
    have hA_pre : A = (fun S : Set α ↦ S ∩ v₁) ⁻¹' {T : Set α | ¬ (pair x : Set α) ⊆ T} := by
      ext S; simp [A, v₁]
    have hB_pre : B = (fun S : Set α ↦ S ∩ v₂) ⁻¹'
        {T : Set α | ∀ y ∈ F, ¬ (pair y : Set α) ⊆ T} := by
      ext S
      simp only [B, Set.mem_preimage, Set.mem_ofPred_eq]
      refine forall₂_congr fun y hy ↦ not_congr ?_
      have hsub : (pair y : Set α) ⊆ v₂ :=
        Set.subset_biUnion_of_mem (u := fun y ↦ (pair y : Set α)) hy
      exact ⟨fun h ↦ Set.subset_inter h hsub, fun h ↦ h.trans Set.inter_subset_left⟩
    have hindep := indepFun_inter_setBernoulli (Set.univ : Set α) p hv
    have hm1 : MeasurableSet {T : Set α | ¬ (pair x : Set α) ⊆ T} := measurableSet_of_finite _
    have hm2 : MeasurableSet {T : Set α | ∀ y ∈ F, ¬ (pair y : Set α) ⊆ T} :=
      measurableSet_of_finite _
    have hmul : (setBer((Set.univ : Set α), p)).real (A ∩ B) =
        (setBer((Set.univ : Set α), p)).real A * (setBer((Set.univ : Set α), p)).real B := by
      rw [hA_pre, hB_pre, measureReal_def, measureReal_def, measureReal_def,
        hindep.measure_inter_preimage_eq_mul _ _ hm1 hm2, ENNReal.toReal_mul]
    have hA_val : (setBer((Set.univ : Set α), p)).real A = 1 - (p : ℝ) ^ 2 := by
      have hcompl : A = {S : Set α | (pair x : Set α) ⊆ S}ᶜ := rfl
      rw [hcompl, probReal_compl_eq_one_sub (measurableSet_of_finite _),
        setBernoulli_real_subset_finset p (Set.subset_univ _), hcard x (Finset.mem_insert_self x F)]
    rw [hAB, hmul, hA_val, ih hcardF hdisjF, Finset.card_insert_of_notMem hx]
    ring

private def embedSlice2 {d : ℕ} (_hd : 2 ≤ d) {n : Fin d → ℕ} (hn : ∀ k : Fin d, 0 < n k)
    (α : TensorGrid ![n ⟨0, by omega⟩, n ⟨1, by omega⟩]) : TensorGrid n :=
  fun k ↦
    if h0 : k.1 = 0 then (show Fin (n ⟨0,
      by omega⟩) from α 0).cast (by congr 1; exact Fin.ext h0.symm)
    else if h1 : k.1 = 1 then
      (show Fin (n ⟨1, by omega⟩) from α 1).cast (by congr 1; exact Fin.ext h1.symm)
    else ⟨0, hn k⟩

private lemma embedSlice2_zero {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ} (hn : ∀ k : Fin d, 0 < n k)
    (α : TensorGrid ![n ⟨0, by omega⟩, n ⟨1, by omega⟩]) :
    embedSlice2 hd hn α ⟨0, by omega⟩ = α 0 := by
  simp [embedSlice2]; rfl

private lemma embedSlice2_one {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ} (hn : ∀ k : Fin d, 0 < n k)
    (α : TensorGrid ![n ⟨0, by omega⟩, n ⟨1, by omega⟩]) :
    embedSlice2 hd hn α ⟨1, by omega⟩ = α 1 := by
  simp [embedSlice2]; rfl

private lemma embedSlice2_of_ge_two {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ} (hn : ∀ k : Fin d, 0 < n k)
    (α : TensorGrid ![n ⟨0, by omega⟩, n ⟨1, by omega⟩]) {k : Fin d} (hk : 2 ≤ k.1) :
    embedSlice2 hd hn α k = ⟨0, hn k⟩ := by
  have h0 : k.1 ≠ 0 := by omega
  have h1 : k.1 ≠ 1 := by omega
  simp [embedSlice2, h0, h1]

private lemma embedSlice2_injective {d : ℕ} (hd : 2 ≤ d) {n : Fin d →
    ℕ} (hn : ∀ k : Fin d, 0 < n k) :
    Function.Injective (embedSlice2 hd hn) := by
  intro α β h
  funext j; fin_cases j
  · have := congrFun h ⟨0, by omega⟩; simpa [embedSlice2_zero] using this
  · have := congrFun h ⟨1, by omega⟩; simpa [embedSlice2_one] using this

private lemma sharesAllButOneCoord_embedSlice2 {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ k : Fin d, 0 < n k) {α β : TensorGrid ![n ⟨0, by omega⟩, n ⟨1, by omega⟩]}
    (hsh : SharesAllButOneCoord α β) :
    SharesAllButOneCoord (embedSlice2 hd hn α) (embedSlice2 hd hn β) := by
  classical
  rw [sharesAllButOneCoord_iff] at hsh ⊢
  norm_num at hsh
  have hdiff : (Finset.univ.filter fun m : Fin d ↦
      embedSlice2 hd hn α m ≠ embedSlice2 hd hn β m).card = 1 := by
    have h2 : (Finset.univ.filter fun m : Fin 2 ↦ α m ≠ β m).card = 1 := by
      have htot := (Finset.univ : Finset (Fin 2)).card_filter_add_card_filter_not
        (fun m : Fin 2 ↦ α m = β m)
      have hne_eq : (Finset.univ.filter fun m : Fin 2 ↦ α m ≠ β m) =
          Finset.univ.filter fun m : Fin 2 ↦ ¬ α m = β m := by
        ext m; simp
      rw [hne_eq]
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      rw [hsh] at htot
      exact Nat.add_left_cancel htot
    have hbij : (Finset.univ.filter fun m : Fin d ↦
        embedSlice2 hd hn α m ≠ embedSlice2 hd hn β m).card =
        (Finset.univ.filter fun m : Fin 2 ↦ α m ≠ β m).card := by
      refine Finset.card_bij (fun m _ ↦ if m.1 = 0 then (0 : Fin 2) else 1) ?_ ?_ ?_
      · intro m hm
        have hne := (Finset.mem_filter.mp hm).2
        by_cases h0 : m.1 = 0
        · have hm0 : m = ⟨0, by omega⟩ := Fin.ext h0
          rw [hm0, embedSlice2_zero, embedSlice2_zero] at hne
          simpa [h0] using hne
        · have h1 : m.1 = 1 := by
            by_contra h1; have hge : 2 ≤ m.1 := by omega
            exact hne (by rw [embedSlice2_of_ge_two hd hn α hge, embedSlice2_of_ge_two hd hn β hge])
          have hm1 : m = ⟨1, by omega⟩ := Fin.ext h1
          rw [hm1, embedSlice2_one, embedSlice2_one] at hne
          simpa [h0] using hne
      · intro m₁ hm₁ m₂ hm₂ heq
        have hlt : ∀ m, m ∈ Finset.univ.filter (fun m : Fin d ↦
            embedSlice2 hd hn α m ≠ embedSlice2 hd hn β m) → m.1 = 0 ∨ m.1 = 1 := fun m hm ↦ by
          by_contra h; push Not at h
          exact (Finset.mem_filter.mp hm).2 (by
            rw [embedSlice2_of_ge_two hd hn α (by omega), embedSlice2_of_ge_two hd hn β (by omega)])
        rcases hlt m₁ hm₁ with h1 | h1 <;> rcases hlt m₂ hm₂ with h2 | h2
        · exact Fin.ext (by omega)
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq
        · exact Fin.ext (by omega)
      · intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        fin_cases j
        · refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simpa [embedSlice2_zero] using hne
        · refine ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simpa [embedSlice2_one] using hne
    omega
  have htot := (Finset.univ : Finset (Fin d)).card_filter_add_card_filter_not
    (fun m : Fin d ↦ embedSlice2 hd hn α m = embedSlice2 hd hn β m)
  have hne_eq : (Finset.univ.filter fun m : Fin d ↦
      embedSlice2 hd hn α m ≠ embedSlice2 hd hn β m) =
      Finset.univ.filter fun m : Fin d ↦ ¬ embedSlice2 hd hn α m = embedSlice2 hd hn β m := by
    ext m; simp
  rw [hne_eq] at hdiff
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  rw [hdiff] at htot
  exact eq_tsub_of_add_eq htot

private lemma sharesAllButOneCoord_update_self {d : ℕ} {n : Fin d → ℕ} (α : TensorGrid n)
    (k : Fin d) (v : Fin (n k)) (hne : v ≠ α k) :
    SharesAllButOneCoord (Function.update α k v) α := by
  classical
  rw [sharesAllButOneCoord_iff]
  have hfilt : (Finset.univ.filter fun m : Fin d ↦ Function.update α k v m = α m) =
      Finset.univ.erase k := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    by_cases hm : m = k
    · subst hm; simp [hne]
    · simp [hm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

private lemma satisfiesAProp_of_slice2_and_extensions {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ k : Fin d, 0 < n k) {Ω : Finset (TensorGrid n)}
    (h2 : SatisfiesAProp (Finset.univ.filter fun α : TensorGrid ![n ⟨0, by omega⟩, n ⟨1,
      by omega⟩] ↦
      embedSlice2 hd hn α ∈ Ω))
    (hext : ∀ (k : Fin d), 2 ≤ k.1 → ∀ (v : Fin (n k)), v ≠ ⟨0, hn k⟩ →
      ∃ α : TensorGrid ![n ⟨0, by omega⟩, n ⟨1, by omega⟩],
        embedSlice2 hd hn α ∈ Ω ∧ Function.update (embedSlice2 hd hn α) k v ∈ Ω) :
    SatisfiesAProp Ω := by
  classical
  obtain ⟨p₀, seq₀, hseq₀_mem, hseq₀_str, hseq₀_cov⟩ := satisfiesAProp_iff.mp h2
  let baseSeq : Fin p₀ → TensorGrid n := fun r ↦ embedSlice2 hd hn (seq₀ r)
  have hbase_mem : ∀ r, baseSeq r ∈ Ω := fun r ↦ (Finset.mem_filter.mp (hseq₀_mem r)).2
  have hbase_str : IsStronglyConnectedSeq baseSeq := isStronglyConnectedSeq_iff.mpr fun r hr ↦ by
    obtain ⟨i, hir, hsh⟩ := (isStronglyConnectedSeq_iff.mp hseq₀_str) r hr
    exact ⟨i, hir, sharesAllButOneCoord_embedSlice2 hd hn hsh⟩
  have hbase_cov01 : (∀ v : Fin (n ⟨0, by omega⟩), ∃ r, baseSeq r ⟨0, by omega⟩ = v) ∧
      (∀ v : Fin (n ⟨1, by omega⟩), ∃ r, baseSeq r ⟨1, by omega⟩ = v) := by
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨r, hr⟩ := (coversCoordinates_iff.mp hseq₀_cov) 0 v
      exact ⟨r, by simpa [baseSeq, embedSlice2_zero] using hr⟩
    · obtain ⟨r, hr⟩ := (coversCoordinates_iff.mp hseq₀_cov) 1 v
      exact ⟨r, by simpa [baseSeq, embedSlice2_one] using hr⟩
  have hbase_pos : 0 < p₀ := by
    obtain ⟨r, _⟩ := hbase_cov01.1 ⟨0, hn ⟨0, by omega⟩⟩
    exact Nat.pos_of_ne_zero (fun h ↦ by subst h; exact r.elim0)
  let targets : Finset ((k : Fin d) × Fin (n k)) :=
    Finset.univ.filter fun kv ↦ 2 ≤ kv.1.1 ∧ kv.2 ≠ ⟨0, hn kv.1⟩
  have hstep : ∀ (T : Finset ((k : Fin d) × Fin (n k))), T ⊆ targets →
      ∃ (p : ℕ) (seq : Fin p → TensorGrid n),
        0 < p ∧ (∀ r, seq r ∈ Ω) ∧ IsStronglyConnectedSeq seq ∧
        (∀ v : Fin (n ⟨0, by omega⟩), ∃ r, seq r ⟨0, by omega⟩ = v) ∧
        (∀ v : Fin (n ⟨1, by omega⟩), ∃ r, seq r ⟨1, by omega⟩ = v) ∧
        (∀ k : Fin d, 2 ≤ k.1 → ∃ r, seq r k = ⟨0, hn k⟩) ∧
        (∀ r : Fin p₀, ∃ r' : Fin p, seq r' = baseSeq r) ∧
        (∀ kv ∈ T, ∃ r, seq r kv.1 = kv.2) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      refine ⟨p₀, baseSeq, hbase_pos, hbase_mem, hbase_str, hbase_cov01.1, hbase_cov01.2,
        fun k hk ↦ ⟨⟨0, hbase_pos⟩, embedSlice2_of_ge_two hd hn _ hk⟩,
        fun r ↦ ⟨r, rfl⟩, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert kv T hkv ih =>
      intro hsub
      obtain ⟨p, seq, hp, hmem, hstr, hcov0, hcov1, hcovZ, hbase_in, hcovT⟩ :=
        ih ((Finset.subset_insert kv T).trans hsub)
      have hkv_t := Finset.mem_filter.mp (hsub (Finset.mem_insert_self kv T))
      obtain ⟨α, hαΩ, hβΩ⟩ := hext kv.1 hkv_t.2.1 kv.2 hkv_t.2.2
      let eα : TensorGrid n := embedSlice2 hd hn α
      let eβ : TensorGrid n := Function.update eα kv.1 kv.2
      obtain ⟨r₀, hr₀⟩ := (coversCoordinates_iff.mp hseq₀_cov) 0 (α 0)
      obtain ⟨r₁, hr₁⟩ := hbase_in r₀
      have hβ_sh : SharesAllButOneCoord eβ eα :=
        sharesAllButOneCoord_update_self eα kv.1 kv.2 (by
          dsimp [eα]; rw [embedSlice2_of_ge_two hd hn α hkv_t.2.1]; exact hkv_t.2.2)
      by_cases h1eq : seq₀ r₀ 1 = α 1
      · have heq : seq r₁ = eα := by
          rw [hr₁]; dsimp [baseSeq, eα]; congr 1
          funext j; fin_cases j
          · exact hr₀
          · exact h1eq
        let seq' : Fin (p + 1) → TensorGrid n := Fin.snoc seq eβ
        refine ⟨p + 1, seq', Nat.succ_pos p,
          Fin.lastCases (by simpa [seq'] using hβΩ) (fun r ↦ by simpa [seq'] using hmem r),
          isStronglyConnectedSeq_iff.mpr <| Fin.lastCases
            (fun _ ↦ ⟨r₁.castSucc, Fin.castSucc_lt_last r₁, by simpa [seq', heq] using hβ_sh⟩)
            (fun r hr ↦ let ⟨i, hir, hsh⟩ := (isStronglyConnectedSeq_iff.mp hstr) r hr
              ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hir, by simpa [seq'] using hsh⟩),
          fun v ↦ let ⟨r, hr⟩ := hcov0 v; ⟨r.castSucc, by simpa [seq'] using hr⟩,
          fun v ↦ let ⟨r, hr⟩ := hcov1 v; ⟨r.castSucc, by simpa [seq'] using hr⟩,
          fun k hk ↦ let ⟨r, hr⟩ := hcovZ k hk; ⟨r.castSucc, by simpa [seq'] using hr⟩,
          fun r ↦ let ⟨r', hr'⟩ := hbase_in r; ⟨r'.castSucc, by simpa [seq'] using hr'⟩,
          fun kv' hkv' ↦ (Finset.mem_insert.mp hkv').elim
            (fun h ↦ h ▸ ⟨Fin.last p, by simp [seq', eβ]⟩)
            (fun h ↦ let ⟨r, hr⟩ := hcovT kv' h; ⟨r.castSucc, by simpa [seq'] using hr⟩)⟩
      · have hα_sh : SharesAllButOneCoord eα (seq r₁) := by
          rw [hr₁]; dsimp [baseSeq, eα]
          refine sharesAllButOneCoord_embedSlice2 hd hn ?_
          rw [sharesAllButOneCoord_iff, Finset.card_filter, Fin.sum_univ_two]
          rw [hr₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm h1eq))]
        let seq₁ : Fin (p + 1) → TensorGrid n := Fin.snoc seq eα
        let seq₂ : Fin (p + 2) → TensorGrid n := Fin.snoc seq₁ eβ
        have hstr₁ : IsStronglyConnectedSeq seq₁ := isStronglyConnectedSeq_iff.mpr <|
          Fin.lastCases
            (fun _ ↦ ⟨r₁.castSucc, Fin.castSucc_lt_last r₁, by simpa [seq₁] using hα_sh⟩)
            (fun r hr ↦ let ⟨i, hir, hsh⟩ := (isStronglyConnectedSeq_iff.mp hstr) r hr
              ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hir, by simpa [seq₁] using hsh⟩)
        refine ⟨p + 2, seq₂, Nat.succ_pos _,
          Fin.lastCases (by simpa [seq₂] using hβΩ) (Fin.lastCases (by simpa [seq₂, seq₁] using hαΩ)
            fun r ↦ by simpa [seq₂, seq₁] using hmem r),
          isStronglyConnectedSeq_iff.mpr <| Fin.lastCases
            (fun _ ↦ ⟨(Fin.last p).castSucc, Fin.castSucc_lt_last _, by
              simpa [seq₂, seq₁] using hβ_sh⟩)
            (fun r hr ↦ let ⟨i, hir, hsh⟩ := (isStronglyConnectedSeq_iff.mp hstr₁) r hr
              ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hir, by simpa [seq₂] using hsh⟩),
          fun v ↦ let ⟨r, hr⟩ := hcov0 v; ⟨r.castSucc.castSucc, by simpa [seq₂, seq₁] using hr⟩,
          fun v ↦ let ⟨r, hr⟩ := hcov1 v; ⟨r.castSucc.castSucc, by simpa [seq₂, seq₁] using hr⟩,
          fun k hk ↦
            let ⟨r, hr⟩ := hcovZ k hk
            ⟨r.castSucc.castSucc, by simpa [seq₂, seq₁] using hr⟩,
          fun r ↦
            let ⟨r', hr'⟩ := hbase_in r
            ⟨r'.castSucc.castSucc, by simpa [seq₂, seq₁] using hr'⟩,
          fun kv' hkv' ↦ (Finset.mem_insert.mp hkv').elim
            (fun h ↦ h ▸ ⟨Fin.last (p + 1), by simp [seq₂, eβ]⟩)
            (fun h ↦
              let ⟨r, hr⟩ := hcovT kv' h
              ⟨r.castSucc.castSucc, by simpa [seq₂, seq₁] using hr⟩)⟩
  obtain ⟨p, seq, _, hmem, hstr, hcov0, hcov1, hcovZ, _, hcovT⟩ := hstep targets Finset.Subset.rfl
  refine satisfiesAProp_iff.mpr ⟨p, seq, hmem, hstr, coversCoordinates_iff.mpr fun k v ↦ ?_⟩
  by_cases h0 : k.1 = 0
  · have hcast : ∀ (k' : Fin d) (_ : k' = ⟨0, by omega⟩) (v' : Fin (n k')),
        ∃ r, seq r k' = v' := by
      rintro _ rfl v'; exact hcov0 v'
    exact hcast k (Fin.ext h0) v
  · by_cases h1 : k.1 = 1
    · have hcast : ∀ (k' : Fin d) (_ : k' = ⟨1, by omega⟩) (v' : Fin (n k')),
          ∃ r, seq r k' = v' := by
        rintro _ rfl v'; exact hcov1 v'
      exact hcast k (Fin.ext h1) v
    · have hge2 : 2 ≤ k.1 := by omega
      by_cases hv : v = ⟨0, hn k⟩
      · exact hv ▸ hcovZ k hge2
      · exact hcovT ⟨k, v⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2, hv⟩)

/-- Repaired general-$d$ high-probability axes-propagation bound on
`ProbabilityTheory.setBernoulli`: for any $d \ge 2$, positive dimensions $n$ with $n_0 \le n_1$,
and $p \in [0, 1]$ with $r_2 := (n_0 + n_1) e^{-p n_0 / 2} < 1$, a random i.i.d. Bernoulli mask
$\Omega \sim \mathrm{setBer}(\mathrm{univ}, p)$ satisfies axes propagation (and hence all
propagation conditions and unique recovery) with probability at least
$1 - \frac{r_2}{1 - r_2} - \left(\sum_{k \ge 2} (n_k - 1)\right) (1 - p^2)^{n_0 n_1}$. -/
theorem tensor_satisfiesAProp_prob_ge_of_setBernoulli {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ k : Fin d, 0 < n k) (h01 : n ⟨0, by omega⟩ ≤ n ⟨1, by omega⟩) (p : unitInterval)
    (hr : ((n ⟨0, by omega⟩ + n ⟨1, by omega⟩ : ℕ) : ℝ) *
      Real.exp (-(p : ℝ) * n ⟨0, by omega⟩ / 2) < 1) :
    let n₀ := n ⟨0, by omega⟩
    let n₁ := n ⟨1, by omega⟩
    let r₂ := ((n₀ + n₁ : ℕ) : ℝ) * Real.exp (-(p : ℝ) * n₀ / 2)
    1 - r₂ / (1 - r₂) -
        ((∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.1), (n k - 1) : ℕ) : ℝ) *
          (1 - (p : ℝ) ^ 2) ^ (n₀ * n₁) ≤
      (setBer((Set.univ : Set (TensorGrid n)), p)).real
        {S : Set (TensorGrid n) | SatisfiesAProp (Set.toFinite S).toFinset} := by
  classical
  intro n₀ n₁ r₂
  let μ := setBer((Set.univ : Set (TensorGrid n)), p)
  let G2 := TensorGrid ![n₀, n₁]
  let φ : Set (TensorGrid n) → Set G2 := fun S ↦ embedSlice2 hd hn ⁻¹' S
  have hmap : μ.map φ = setBer((Set.univ : Set G2), p) := by
    simpa [μ, φ] using
      ProbabilityTheory.map_preimage_setBernoulli_of_injective (embedSlice2_injective hd hn)
        Set.univ p
  let targets : Finset ((k : Fin d) × Fin (n k)) :=
    Finset.univ.filter fun kv ↦ 2 ≤ kv.1.1 ∧ kv.2 ≠ ⟨0, hn kv.1⟩
  let Bad0 : Set (Set (TensorGrid n)) :=
    {S | ¬ SatisfiesAProp
      (Finset.univ.filter fun α : G2 ↦ embedSlice2 hd hn α ∈ (Set.toFinite S).toFinset)}
  let BadKV (kv : (k : Fin d) × Fin (n k)) : Set (Set (TensorGrid n)) :=
    {S | ∀ α : G2,
      ¬ (({embedSlice2 hd hn α, Function.update (embedSlice2 hd hn α) kv.1 kv.2} :
        Finset (TensorGrid n)) : Set (TensorGrid n)) ⊆ S}
  have hbad_sub : {S : Set (TensorGrid n) | SatisfiesAProp (Set.toFinite S).toFinset}ᶜ ⊆
      Bad0 ∪ ⋃ kv ∈ targets, BadKV kv := by
    intro S hnotA
    by_cases h0 : S ∈ Bad0
    · exact Or.inl h0
    · right
      by_contra hnone
      simp only [Set.mem_iUnion, not_exists] at hnone
      refine hnotA
        (satisfiesAProp_of_slice2_and_extensions hd hn (not_not.mp h0) fun k hk v hv ↦ ?_)
      have hkv : (⟨k, v⟩ : (k : Fin d) × Fin (n k)) ∈ targets :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hv⟩
      have hnotB := hnone ⟨k, v⟩ hkv
      simp only [BadKV, Set.mem_ofPred_eq, not_forall, not_not] at hnotB
      obtain ⟨α, hsub⟩ := hnotB
      exact ⟨α, (Set.Finite.mem_toFinset _).mpr (hsub (by simp)),
        (Set.Finite.mem_toFinset _).mpr (hsub (by simp))⟩
  have hBad0_le : μ.real Bad0 ≤ r₂ / (1 - r₂) := by
    have hBad0_eq : Bad0 =
        φ ⁻¹' {T : Set G2 | ¬ SatisfiesUniqueRecovery (Set.toFinite T).toFinset} := by
      ext S
      have hn2 : ∀ j : Fin 2, 0 < (![n₀, n₁] : Fin 2 → ℕ) j := fun j ↦ by
        fin_cases j <;> [exact hn ⟨0, by omega⟩; exact hn ⟨1, by omega⟩]
      have hset :
          (Finset.univ.filter fun α : G2 ↦ embedSlice2 hd hn α ∈ (Set.toFinite S).toFinset) =
            (Set.toFinite (φ S)).toFinset := by
        ext α; simp [φ]
      simp only [Bad0, Set.mem_ofPred_eq, Set.mem_preimage, hset]
      exact not_congr (satisfiesAProp_iff_satisfiesUniqueRecovery_of_two hn2 _)
    rw [hBad0_eq]
    have hmap_real : μ.real (φ ⁻¹' {T : Set G2 |
        ¬ SatisfiesUniqueRecovery (Set.toFinite T).toFinset}) =
        (setBer((Set.univ : Set G2), p)).real
          {T : Set G2 | ¬ SatisfiesUniqueRecovery (Set.toFinite T).toFinset} := by
      simp only [measureReal_def]
      rw [← Measure.map_apply (ProbabilityTheory.measurable_preimage_set _)
        (measurableSet_of_finite _), hmap]
    rw [hmap_real]
    have hcompl : {T : Set G2 | ¬ SatisfiesUniqueRecovery (Set.toFinite T).toFinset} =
        {T : Set G2 | SatisfiesUniqueRecovery (Set.toFinite T).toFinset}ᶜ := rfl
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_of_finite _)]
    have h2 := matrix_uniqueRecovery_prob_ge_of_setBernoulli (hn ⟨0, by omega⟩) h01 p hr
    linarith
  have hBadKV_eq : ∀ kv ∈ targets, μ.real (BadKV kv) = (1 - (p : ℝ) ^ 2) ^ (n₀ * n₁) := by
    intro kv hkv
    have hk2 : 2 ≤ kv.1.1 := (Finset.mem_filter.mp hkv).2.1
    have hv0 : kv.2 ≠ ⟨0, hn kv.1⟩ := (Finset.mem_filter.mp hkv).2.2
    let pair : G2 → Finset (TensorGrid n) := fun α ↦
      {embedSlice2 hd hn α, Function.update (embedSlice2 hd hn α) kv.1 kv.2}
    have hcard2 : ∀ α ∈ (Finset.univ : Finset G2), (pair α).card = 2 := fun α _ ↦ by
      refine Finset.card_pair ?_
      intro heq
      have hk := congrFun heq kv.1
      rw [embedSlice2_of_ge_two hd hn α hk2, Function.update_self] at hk
      exact hv0 hk.symm
    have hdisj : Set.Pairwise ((Finset.univ : Finset G2) : Set G2) fun α β ↦
        Disjoint (pair α) (pair β) := by
      intro α _ β _ hne
      refine Finset.disjoint_left.mpr fun x hxα hxβ ↦ ?_
      have h01_eq : ∀ y ∈ pair α, y ⟨0, by omega⟩ = α 0 ∧ y ⟨1, by omega⟩ = α 1 := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ⟨embedSlice2_zero hd hn α, embedSlice2_one hd hn α⟩
        · rw [Finset.mem_singleton.mp hy']
          have hne0 : (⟨0, by omega⟩ : Fin d) ≠ kv.1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne1 : (⟨1, by omega⟩ : Fin d) ≠ kv.1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          exact ⟨by rw [Function.update_of_ne hne0, embedSlice2_zero],
            by rw [Function.update_of_ne hne1, embedSlice2_one]⟩
      have h01_eq' : ∀ y ∈ pair β, y ⟨0, by omega⟩ = β 0 ∧ y ⟨1, by omega⟩ = β 1 := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ⟨embedSlice2_zero hd hn β, embedSlice2_one hd hn β⟩
        · rw [Finset.mem_singleton.mp hy']
          have hne0 : (⟨0, by omega⟩ : Fin d) ≠ kv.1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne1 : (⟨1, by omega⟩ : Fin d) ≠ kv.1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          exact ⟨by rw [Function.update_of_ne hne0, embedSlice2_zero],
            by rw [Function.update_of_ne hne1, embedSlice2_one]⟩
      have ha := h01_eq x hxα
      have hb := h01_eq' x hxβ
      exact hne <| funext fun j ↦ by
        fin_cases j <;> dsimp only
        · exact ha.1.symm.trans hb.1
        · exact ha.2.symm.trans hb.2
    have hEq := setBernoulli_real_forall_not_subset_pairwise_disjoint p
      (Finset.univ : Finset G2) pair hcard2 hdisj
    have hcardG2 : (Finset.univ : Finset G2).card = n₀ * n₁ := by
      rw [Finset.card_univ, card_tensorGrid, gridSize_def, Fin.prod_univ_two]; rfl
    rw [hcardG2] at hEq
    simpa only [BadKV, pair, Finset.mem_univ, true_implies] using hEq
  have hcard_targets : targets.card =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.1), (n k - 1) := by
    have hbi : targets = (Finset.univ.filter fun k : Fin d ↦ 2 ≤ k.1).sigma
        (fun k ↦ Finset.univ.erase ⟨0, hn k⟩) := by
      ext ⟨k, v⟩; simp [targets]
    rw [hbi, Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have htot_bad : μ.real {S : Set (TensorGrid n) | SatisfiesAProp (Set.toFinite S).toFinset}ᶜ ≤
      r₂ / (1 - r₂) +
        ((∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.1), (n k - 1) : ℕ) : ℝ) *
          (1 - (p : ℝ) ^ 2) ^ (n₀ * n₁) := by
    calc μ.real {S : Set (TensorGrid n) | SatisfiesAProp (Set.toFinite S).toFinset}ᶜ
        ≤ μ.real (Bad0 ∪ ⋃ kv ∈ targets, BadKV kv) :=
          measureReal_mono hbad_sub (measure_ne_top μ _)
      _ ≤ μ.real Bad0 + μ.real (⋃ kv ∈ targets, BadKV kv) := measureReal_union_le _ _
      _ ≤ r₂ / (1 - r₂) + ∑ kv ∈ targets, μ.real (BadKV kv) :=
          add_le_add hBad0_le (measureReal_biUnion_finset_le _ _)
      _ = r₂ / (1 - r₂) +
            ((∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.1), (n k - 1) : ℕ) : ℝ) *
              (1 - (p : ℝ) ^ 2) ^ (n₀ * n₁) := by
          rw [Finset.sum_congr rfl hBadKV_eq, Finset.sum_const, nsmul_eq_mul, hcard_targets]
  have hcompl := probReal_compl_eq_one_sub (μ := μ)
    (measurableSet_of_finite {S : Set (TensorGrid n) | SatisfiesAProp (Set.toFinite S).toFinset})
  linarith

end Papers.arxiv_2511_06062
