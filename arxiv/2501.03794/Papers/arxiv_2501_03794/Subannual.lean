module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Eglė Matulevičiūtė,
   Mindaugas Venckevičius, "Several facts about Theodor Wittstein, Gaetano Balducci, and some
   expressions of the net single premiums under their mortality assumption", arXiv:2501.03794
   (v1), https://arxiv.org/abs/2501.03794, DOI: https://doi.org/10.1007/s13385-025-00433-8.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03794.Interpolation
public import Papers.arxiv_2501_03794.Lemmas

import Mathlib.MeasureTheory.Function.Floor

/-!
# Sub-Annual Actuarial Expectations and Balducci Interpolation Moments

Formalization of sub-annual fractional-age net single premium moments under Balducci's harmonic
mortality assumption from Section 2 of Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas
Venckevičius, *Several facts about Theodor Wittstein, Gaetano Balducci, and some expressions of the
net single premiums under their mortality assumption* (`arXiv:2501.03794v1`).

We establish:
- the exact sub-annual partition of the deferred window
  $[l + n_1 / j,\, n + l + n_1 / j)$ into $1/j$-year intervals $[k + d / j,\, k + (d + 1) / j)$
  across the initial partial year $k = l$ ($n_1 \le d < j$), intermediate full years
  $l + 1 \le k < n + l$ ($0 \le d < j$), and final partial year $k = n + l$ ($0 \le d < n_1$);
- the $m$-th moment of the $j$-thly payable discount factor
  $\nu^{(\lfloor T_x j \rfloor + 1) / j}$ over $[l + n_1 / j,\, n + l + n_1 / j)$, together with
  its exact specializations at $n_1 = 0$ and $n = 1$ and the companion $m$-th moment of
  $(\lfloor T_x j \rfloor + 1) / j$;
- the $m$-th moment of the $j$-thly increasing insurance payoff
  $\lfloor j T_x + 1 \rfloor \nu^{T_x}$ over $[l + n_1 / j,\, n + l + n_1 / j)$ in terms of
  `balducciSubEiDiff`, together with its $n_1 = 0$ and $n = 1$ specializations;
- infinite-horizon convergence ($n \to \infty$) for both sub-annual moments and exponential-integral
  tail asymptotics as $q_{x+k} \to 0^+$.

## Main declarations

- `Papers.arxiv_2501_03794.set_Ico_subannual_eq_union`,
  `Papers.arxiv_2501_03794.indicator_subannual_Ico_eq_sum`: exact sub-annual interval and indicator
  decompositions on $[l + n_1 / j,\, n + l + n_1 / j)$.
- `Papers.arxiv_2501_03794.expectation_subannual_discountFactor_pow_balducci`,
  `Papers.arxiv_2501_03794.expectation_subannual_discountFactor_pow_balducci_of_zero`,
  `Papers.arxiv_2501_03794.expectation_subannual_discountFactor_pow_balducci_of_one`,
  `Papers.arxiv_2501_03794.expectation_subannual_time_pow_balducci`: sub-annual $j$-thly discounted
  and time-power moment identities under `IsBalducciInterpolated`.
- `Papers.arxiv_2501_03794.expectation_subannual_increasing_discountFactor_pow_balducci`,
  `Papers.arxiv_2501_03794.expectation_subannual_increasing_discountFactor_pow_balducci_of_zero`,
  `Papers.arxiv_2501_03794.expectation_subannual_increasing_discountFactor_pow_balducci_of_one`:
  $j$-thly increasing insurance moments under `IsBalducciInterpolated`.
- `Papers.arxiv_2501_03794.tendsto_integral_condAtAge_indicator_subannual`,
  `Papers.arxiv_2501_03794.integrable_condAtAge_indicator_Ici_subannual_discountFactor_pow`,
`Papers.arxiv_2501_03794.integrable_condAtAge_indicator_Ici_subannual_increasing_discountFactor_pow`
  (tail integrability),
  `Papers.arxiv_2501_03794.tendsto_expectation_subannual_discountFactor_pow_balducci`,
  `Papers.arxiv_2501_03794.tendsto_expectation_subannual_increasing_discountFactor_pow_balducci`:
  infinite-horizon $n \to \infty$ convergence and tail integrability.
- `Papers.arxiv_2501_03794.tendsto_balducciSubEiDiff_limit`: small-mortality limit of the sub-annual
  exponential-integral difference as $q_{x+k} \to 0^+$.

## Source correspondence

Cited from `sn-article.tex` (`arXiv:2501.03794v1`, Section 2):
- Eq. (23) (`sn-article.tex:357-370`): `set_Ico_subannual_eq_union`,
  `indicator_subannual_Ico_eq_sum`.
- Proposition 5, Eq. (24) (`sn-article.tex:374-386, 822-837`):
  `expectation_subannual_discountFactor_pow_balducci`,
  `expectation_subannual_discountFactor_pow_balducci_of_zero`,
  `expectation_subannual_discountFactor_pow_balducci_of_one`,
  `tendsto_expectation_subannual_discountFactor_pow_balducci`.
- Companion modification (`sn-article.tex:425-429`): `expectation_subannual_time_pow_balducci`.
- Proposition 6 (`sn-article.tex:392-415, 839-855`):
  `expectation_subannual_increasing_discountFactor_pow_balducci`,
  `expectation_subannual_increasing_discountFactor_pow_balducci_of_zero`,
  `expectation_subannual_increasing_discountFactor_pow_balducci_of_one`,
  `tendsto_expectation_subannual_increasing_discountFactor_pow_balducci`.
- Remark 6 (`sn-article.tex:419-423`): `tendsto_balducciSubEiDiff_limit`.
-/

public section

open Filter Function MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2501_03794

/-! ### Sub-annual interval decomposition and floor identities -/

section SubannualDecomposition

private noncomputable abbrev subIco (k d j : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) + (d : ℝ) / (j : ℝ)) ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ))

private lemma subannual_Ico_inner_union {k a b j : ℕ} (hj : 1 ≤ j) :
    (⋃ d ∈ Finset.Ico a b, subIco k d j) =
      Set.Ico ((k : ℝ) + (a : ℝ) / (j : ℝ)) ((k : ℝ) + (b : ℝ) / (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  ext t
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, exists_prop]
  constructor
  · rintro ⟨d, ⟨had, hdb⟩, ht1, ht2⟩
    have h1 : (a : ℝ) / (j : ℝ) ≤ (d : ℝ) / (j : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr had) hj_pos.le
    have h2 : ((d : ℝ) + 1) / (j : ℝ) ≤ (b : ℝ) / (j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hdb) hj_pos.le
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ht1, ht2⟩
    have hle_u : (a : ℝ) ≤ (t - (k : ℝ)) * (j : ℝ) := (div_le_iff₀ hj_pos).mp (by linarith)
    have hlt_u : (t - (k : ℝ)) * (j : ℝ) < (b : ℝ) := (lt_div_iff₀ hj_pos).mp (by linarith)
    have hu0 : 0 ≤ (t - (k : ℝ)) * (j : ℝ) := (Nat.cast_nonneg a).trans hle_u
    refine ⟨⌊(t - (k : ℝ)) * (j : ℝ)⌋₊, ⟨Nat.le_floor hle_u, ?_⟩, ?_, ?_⟩
    · exact_mod_cast (Nat.floor_le hu0).trans_lt hlt_u
    · have hfl := (div_le_iff₀ hj_pos).mpr (Nat.floor_le hu0); linarith
    · have hlt := (lt_div_iff₀ hj_pos).mpr (Nat.lt_floor_add_one ((t - (k : ℝ)) * (j : ℝ)))
      linarith

private lemma subannual_Ico_left {l n₁ j : ℕ} (hj : 1 ≤ j) :
    (⋃ d ∈ Finset.Ico n₁ j, subIco l d j) =
      Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ)) ((l + 1 : ℕ) : ℝ) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [subannual_Ico_inner_union hj]
  simp [div_self hj0, Nat.cast_add, Nat.cast_one]

private lemma subannual_Ico_mid {l n j : ℕ} (hj : 1 ≤ j) :
    (⋃ k ∈ Finset.Ico (l + 1) (n + l), ⋃ d ∈ Finset.range j, subIco k d j) =
      Set.Ico ((l + 1 : ℕ) : ℝ) ((n + l : ℕ) : ℝ) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : ∀ k : ℕ, (⋃ d ∈ Finset.range j, subIco k d j) = Set.Ico (k : ℝ) ((k : ℝ) + 1) :=
    fun k ↦ by rw [← Nat.Ico_zero_eq_range, subannual_Ico_inner_union hj]; simp [div_self hj0]
  simp_rw [hinner]
  ext t
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, exists_prop]
  constructor
  · rintro ⟨k, ⟨hlk, hkn⟩, hk1, hk2⟩
    exact ⟨le_trans (by exact_mod_cast hlk) hk1,
      hk2.trans_le (by exact_mod_cast Nat.succ_le_of_lt hkn)⟩
  · rintro ⟨ht1, ht2⟩
    have ht0 : 0 ≤ t := (Nat.cast_nonneg (l + 1)).trans ht1
    refine ⟨⌊t⌋₊, ⟨Nat.le_floor ht1, ?_⟩, Nat.floor_le ht0, Nat.lt_floor_add_one t⟩
    exact_mod_cast (Nat.floor_le ht0).trans_lt ht2

private lemma subannual_Ico_right {l n n₁ j : ℕ} (hj : 1 ≤ j) :
    (⋃ d ∈ Finset.range n₁, subIco (n + l) d j) =
      Set.Ico ((n + l : ℕ) : ℝ) ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ)) := by
  rw [← Nat.Ico_zero_eq_range, subannual_Ico_inner_union hj]
  simp [Nat.cast_add, add_assoc]

private lemma pairwiseDisjoint_subannual_Ico_same_year (k j : ℕ) (hj : 1 ≤ j) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) fun d ↦ subIco k d j := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro t ht1 ht2
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hlt
  · have h1 : ((d₁ : ℝ) + 1) / (j : ℝ) ≤ (d₂ : ℝ) / (j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hj_pos.le
    linarith [ht1.2, ht2.1]
  · exact hne rfl
  · have h1 : ((d₂ : ℝ) + 1) / (j : ℝ) ≤ (d₁ : ℝ) / (j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hj_pos.le
    linarith [ht2.2, ht1.1]

private lemma floor_mul_nat_of_mem_subannual_Ico {k d j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ subIco k d j) : ⌊t * (j : ℝ)⌋₊ = k * j + d := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hlo : ((k * j + d : ℕ) : ℝ) ≤ t * (j : ℝ) := by
    push_cast
    have h1 := (div_le_iff₀ hj_pos).mp (show (d : ℝ) / (j : ℝ) ≤ t - (k : ℝ) by linarith [ht.1])
    linarith
  have hhi : t * (j : ℝ) < ((k * j + d : ℕ) : ℝ) + 1 := by
    push_cast
    have h2 := (lt_div_iff₀ hj_pos).mp
      (show t - (k : ℝ) < ((d : ℝ) + 1) / (j : ℝ) by linarith [ht.2])
    linarith
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg (k * j + d)).trans hlo)).mpr ⟨hlo, hhi⟩

private lemma floor_nat_mul_add_one_of_mem_subannual_Ico {k d j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ subIco k d j) : ⌊(j : ℝ) * t + 1⌋₊ = d + j * k + 1 := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hlo : ((d + j * k + 1 : ℕ) : ℝ) ≤ (j : ℝ) * t + 1 := by
    push_cast
    have h1 := (div_le_iff₀ hj_pos).mp (show (d : ℝ) / (j : ℝ) ≤ t - (k : ℝ) by linarith [ht.1])
    linarith
  have hhi : (j : ℝ) * t + 1 < ((d + j * k + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    have h2 := (lt_div_iff₀ hj_pos).mp
      (show t - (k : ℝ) < ((d : ℝ) + 1) / (j : ℝ) by linarith [ht.2])
    linarith
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg (d + j * k + 1)).trans hlo)).mpr ⟨hlo, hhi⟩

/-- Exact sub-annual interval decomposition of the deferred horizon
$[l + n_1 / j,\, n + l + n_1 / j)$ into $1/j$-year half-open intervals across the initial partial
year $k = l$, intermediate full years $l + 1 \le k < n + l$, and final partial year $k = n + l$. -/
theorem set_Ico_subannual_eq_union {j l n n₁ : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) (hn₁ : n₁ < j) :
    Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ)) ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ)) =
      (⋃ d ∈ Finset.Ico n₁ j,
          Set.Ico ((l : ℝ) + (d : ℝ) / (j : ℝ)) ((l : ℝ) + ((d : ℝ) + 1) / (j : ℝ))) ∪
        (⋃ k ∈ Finset.Ico (l + 1) (n + l), ⋃ d ∈ Finset.range j,
          Set.Ico ((k : ℝ) + (d : ℝ) / (j : ℝ)) ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ))) ∪
        (⋃ d ∈ Finset.range n₁,
          Set.Ico (((n + l : ℕ) : ℝ) + (d : ℝ) / (j : ℝ))
            (((n + l : ℕ) : ℝ) + ((d : ℝ) + 1) / (j : ℝ))) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  change _ = (⋃ d ∈ Finset.Ico n₁ j, subIco l d j) ∪
    (⋃ k ∈ Finset.Ico (l + 1) (n + l), ⋃ d ∈ Finset.range j, subIco k d j) ∪
    (⋃ d ∈ Finset.range n₁, subIco (n + l) d j)
  rw [subannual_Ico_left hj, subannual_Ico_mid hj, subannual_Ico_right hj]
  have ha : (l : ℝ) + (n₁ : ℝ) / (j : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
    push_cast; linarith [(div_lt_one hj_pos).mpr (Nat.cast_lt.mpr hn₁)]
  have hb : ((l + 1 : ℕ) : ℝ) ≤ ((n + l : ℕ) : ℝ) := by exact_mod_cast (by omega : l + 1 ≤ n + l)
  have hc : ((n + l : ℕ) : ℝ) ≤ (n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ) := by
    push_cast; exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg n₁) hj_pos.le)
  rw [Set.Ico_union_Ico_eq_Ico ha hb, Set.Ico_union_Ico_eq_Ico (ha.trans hb) hc]

/-- Exact indicator decomposition of any payoff $g$ over the sub-annual intervals partitioning
$[l + n_1 / j,\, n + l + n_1 / j)$. -/
theorem indicator_subannual_Ico_eq_sum {j l n n₁ : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n)
    (hn₁ : n₁ < j) (g : ℝ → ℝ) (t : ℝ) :
    (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
        ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator g t =
      (∑ d ∈ Finset.Ico n₁ j,
        (Set.Ico ((l : ℝ) + (d : ℝ) / (j : ℝ))
          ((l : ℝ) + ((d : ℝ) + 1) / (j : ℝ))).indicator g t) +
      (∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
        (Set.Ico ((k : ℝ) + (d : ℝ) / (j : ℝ))
          ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ))).indicator g t) +
      (∑ d ∈ Finset.range n₁,
        (Set.Ico (((n + l : ℕ) : ℝ) + (d : ℝ) / (j : ℝ))
          (((n + l : ℕ) : ℝ) + ((d : ℝ) + 1) / (j : ℝ))).indicator g t) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hd12 : Disjoint (⋃ d ∈ Finset.Ico n₁ j, subIco l d j)
      (⋃ k ∈ Finset.Ico (l + 1) (n + l), ⋃ d ∈ Finset.range j, subIco k d j) := by
    rw [subannual_Ico_left hj, subannual_Ico_mid hj, Set.disjoint_left]
    exact fun u hu1 hu2 ↦ hu1.2.not_ge hu2.1
  have hd123 : Disjoint ((⋃ d ∈ Finset.Ico n₁ j, subIco l d j) ∪
        (⋃ k ∈ Finset.Ico (l + 1) (n + l), ⋃ d ∈ Finset.range j, subIco k d j))
      (⋃ d ∈ Finset.range n₁, subIco (n + l) d j) := by
    rw [subannual_Ico_left hj, subannual_Ico_mid hj, subannual_Ico_right hj, Set.disjoint_left]
    rintro u (hu1 | hu2) hu3
    · have hle : ((l + 1 : ℕ) : ℝ) ≤ ((n + l : ℕ) : ℝ) := by
        exact_mod_cast (by omega : l + 1 ≤ n + l)
      exact (hu1.2.trans_le hle).not_ge hu3.1
    · exact hu2.2.not_ge hu3.1
  have hdisj_k : (Finset.Ico (l + 1) (n + l) : Set ℕ).PairwiseDisjoint
      fun k ↦ ⋃ d ∈ Finset.range j, subIco k d j := by
    intro k₁ _ k₂ _ hne
    have hsub : ∀ k : ℕ, (⋃ d ∈ Finset.range j, subIco k d j) ⊆ Set.Ico (k : ℝ) ((k : ℝ) + 1) :=
      fun k ↦ Set.iUnion₂_subset fun d hd u hu ↦ by
        have hd0 : 0 ≤ (d : ℝ) / (j : ℝ) := div_nonneg (Nat.cast_nonneg d) hj_pos.le
        have hd1 : ((d : ℝ) + 1) / (j : ℝ) ≤ 1 :=
          (div_le_one hj_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hd))
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [Function.onFun, Set.disjoint_left]
    intro u hu1 hu2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
    · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact ((hsub k₁ hu1).2.trans_le hle).not_ge (hsub k₂ hu2).1
    · exact hne rfl
    · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact ((hsub k₂ hu2).2.trans_le hle).not_ge (hsub k₁ hu1).1
  rw [set_Ico_subannual_eq_union hj hn hn₁]
  change (((⋃ d ∈ Finset.Ico n₁ j, subIco l d j) ∪
      (⋃ k ∈ Finset.Ico (l + 1) (n + l), ⋃ d ∈ Finset.range j, subIco k d j)) ∪
      (⋃ d ∈ Finset.range n₁, subIco (n + l) d j)).indicator g t = _
  rw [Set.indicator_union_of_disjoint hd123, Set.indicator_union_of_disjoint hd12]
  dsimp only
  rw [Finset.indicator_biUnion_apply]
  · rw [Finset.indicator_biUnion_apply]
    · rw [Finset.indicator_biUnion_apply]
      · congr 1
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.indicator_biUnion_apply]
        exact fun _ _ _ _ h ↦ pairwiseDisjoint_subannual_Ico_same_year k j hj trivial trivial h
      · exact fun _ _ _ _ h ↦
          pairwiseDisjoint_subannual_Ico_same_year (n + l) j hj trivial trivial h
    · exact hdisj_k
  · exact fun _ _ _ _ h ↦ pairwiseDisjoint_subannual_Ico_same_year l j hj trivial trivial h

end SubannualDecomposition

/-! ### Sub-annual discounted and time-power moments under Balducci interpolation -/

section SubannualMoments

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_condAtAge_indicator_subannual_split {P : Measure Ω}
    {X : Ω → ℝ} {x j l n n₁ : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) (hn₁ : n₁ < j) {g : ℝ → ℝ}
    (hint1 : ∀ d ∈ Finset.Ico n₁ j,
      Integrable (fun ω ↦ (subIco l d j).indicator g (futureLifetime X x ω)) (condAtAge P X x))
    (hint2 : ∀ k ∈ Finset.Ico (l + 1) (n + l), ∀ d ∈ Finset.range j,
      Integrable (fun ω ↦ (subIco k d j).indicator g (futureLifetime X x ω)) (condAtAge P X x))
    (hint3 : ∀ d ∈ Finset.range n₁,
      Integrable (fun ω ↦ (subIco (n + l) d j).indicator g (futureLifetime X x ω))
        (condAtAge P X x)) :
    ∫ ω, (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
        ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator g (futureLifetime X x ω)
        ∂(condAtAge P X x) =
      (∑ d ∈ Finset.Ico n₁ j,
        ∫ ω, (subIco l d j).indicator g (futureLifetime X x ω) ∂(condAtAge P X x)) +
      (∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
        ∫ ω, (subIco k d j).indicator g (futureLifetime X x ω) ∂(condAtAge P X x)) +
      (∑ d ∈ Finset.range n₁,
        ∫ ω, (subIco (n + l) d j).indicator g (futureLifetime X x ω) ∂(condAtAge P X x)) := by
  have hs1 := integrable_finsetSum _ hint1
  have hs2 := integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ (hint2 k hk)
  have hs3 := integrable_finsetSum _ hint3
  have hs12 : Integrable (fun ω ↦
      (∑ d ∈ Finset.Ico n₁ j, (subIco l d j).indicator g (futureLifetime X x ω)) +
      ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
        (subIco k d j).indicator g (futureLifetime X x ω)) (condAtAge P X x) := hs1.add hs2
  have heq : (fun ω ↦ (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
      ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator g (futureLifetime X x ω)) =
      fun ω ↦
        ((∑ d ∈ Finset.Ico n₁ j, (subIco l d j).indicator g (futureLifetime X x ω)) +
        ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
          (subIco k d j).indicator g (futureLifetime X x ω)) +
        ∑ d ∈ Finset.range n₁,
          (subIco (n + l) d j).indicator g (futureLifetime X x ω) := by
    funext ω; simpa only [subIco, Nat.cast_add] using
      indicator_subannual_Ico_eq_sum hj hn hn₁ g (futureLifetime X x ω)
  rw [heq, integral_add hs12 hs3, integral_add hs1 hs2, integral_finsetSum _ hint1,
    integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ (hint2 k hk),
    integral_finsetSum _ hint3]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ integral_finsetSum _ (hint2 k hk)

private lemma integrable_indicator_subannual_piece {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] {x : ℕ} (hx : 0 < lifetimeSurvival P X x) (k d j : ℕ)
    {g : ℝ → ℝ} (c : ℝ) (hconst : ∀ t ∈ subIco k d j, g t = c) :
    Integrable (fun ω ↦ (subIco k d j).indicator g (futureLifetime X x ω)) (condAtAge P X x) := by
  have : IsProbabilityMeasure (condAtAge P X x) := isProbabilityMeasure_condAtAge hx
  have hnm : NullMeasurableSet (futureLifetime X x ⁻¹' subIco k d j) (condAtAge P X x) :=
    (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ico
  refine ((integrable_const c).indicator₀ hnm).congr (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : futureLifetime X x ω ∈ subIco k d j
  · change (futureLifetime X x ⁻¹' subIco k d j).indicator (fun _ ↦ c) ω =
      (subIco k d j).indicator g (futureLifetime X x ω)
    rw [Set.indicator_of_mem (Set.mem_preimage.mpr hω), Set.indicator_of_mem hω, hconst _ hω]
  · change (futureLifetime X x ⁻¹' subIco k d j).indicator (fun _ ↦ c) ω =
      (subIco k d j).indicator g (futureLifetime X x ω)
    rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp hω), Set.indicator_of_notMem hω]

private lemma integral_indicator_subannual_balducci_piece {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x k d j : ℕ}
    (hj : 1 ≤ j) (hd : d < j) (hp : 0 < oneYrSurv P X (x + k)) {g : ℝ → ℝ} (c : ℝ)
    (hconst : ∀ t ∈ subIco k d j, g t = c) :
    ∫ ω, (subIco k d j).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ((1 : ℝ) / (j : ℝ)) * c *
        (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
          ((oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k)) *
            (oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k)))) := by
  let T := futureLifetime X x
  have hnm : NullMeasurableSet (T ⁻¹' subIco k d j) (condAtAge P X x) :=
    (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ico
  have heq : (fun ω ↦ (subIco k d j).indicator g (T ω)) =
      (T ⁻¹' subIco k d j).indicator (fun _ ↦ c) := by
    funext ω
    by_cases hω : T ω ∈ subIco k d j
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (Set.mem_preimage.mpr hω), hconst _ hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt Set.mem_preimage.mp hω)]
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have ha : 0 ≤ (k : ℝ) + (d : ℝ) / (j : ℝ) :=
    add_nonneg (Nat.cast_nonneg k) (div_nonneg (Nat.cast_nonneg d) hj_pos.le)
  have hab : (k : ℝ) + (d : ℝ) / (j : ℝ) ≤ (k : ℝ) + ((d : ℝ) + 1) / (j : ℝ) := by
    gcongr; linarith
  have hprob : (condAtAge P X x).real (T ⁻¹' subIco k d j) =
      condSurvival P X x ((k : ℝ) + (d : ℝ) / (j : ℝ)) -
        condSurvival P X x ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) := by
    rw [← prob_futureLifetime_Ico_eq_sub x ha hab]; rfl
  rw [heq, integral_indicator₀ hnm, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm _ c,
    ← Measure.real_def, hprob, condSurvival_sub_add_div_of_isBalducciInterpolated hBal hp hj hd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma integral_condAtAge_indicator_subannual_piecewise_const {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x j l n n₁ : ℕ} (hx : 0 < lifetimeSurvival P X x) (hj : 1 ≤ j) (hn : 1 ≤ n)
    (hn₁ : n₁ < j) (hp : ∀ k ∈ Finset.Ico l (n + l), 0 < oneYrSurv P X (x + k))
    (hp_end : n₁ ≠ 0 → 0 < oneYrSurv P X (x + (n + l))) {g : ℝ → ℝ} (c : ℕ → ℕ → ℝ)
    (hconst : ∀ k d : ℕ, ∀ t ∈ subIco k d j, g t = c k d) :
    ∫ ω, (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
        ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator g (futureLifetime X x ω)
        ∂(condAtAge P X x) =
      ((1 : ℝ) / (j : ℝ)) * ∑ d ∈ Finset.Ico n₁ j, c l d *
          (condSurvival P X x ((l : ℝ) + 1) * oneYrMort P X (x + l) /
            ((oneYrSurv P X (x + l) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + l)) *
              (oneYrSurv P X (x + l) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + l)))) +
      ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j, c k d *
          (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
            ((oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k)) *
              (oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k)))) +
      ((1 : ℝ) / (j : ℝ)) * ∑ d ∈ Finset.range n₁, c (n + l) d *
          (condSurvival P X x (((n + l : ℕ) : ℝ) + 1) * oneYrMort P X (x + (n + l)) /
            ((oneYrSurv P X (x + (n + l)) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + (n + l))) *
              (oneYrSurv P X (x + (n + l)) +
                ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + (n + l))))) := by
  have hint_piece : ∀ k d : ℕ,
      Integrable (fun ω ↦ (subIco k d j).indicator g (futureLifetime X x ω)) (condAtAge P X x) :=
    fun k d ↦ integrable_indicator_subannual_piece hx k d j (c k d) (hconst k d)
  rw [integral_condAtAge_indicator_subannual_split hj hn hn₁
    (fun d _ ↦ hint_piece l d) (fun k _ d _ ↦ hint_piece k d) (fun d _ ↦ hint_piece (n + l) d)]
  have hp_l : 0 < oneYrSurv P X (x + l) := hp l (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [integral_indicator_subannual_balducci_piece hBal hj (Finset.mem_Ico.mp hd).2 hp_l
        (c l d) (hconst l d)]; ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum]
      have hpk : 0 < oneYrSurv P X (x + k) := hp k (Finset.mem_Ico.mpr
        ⟨by have := (Finset.mem_Ico.mp hk).1; omega, (Finset.mem_Ico.mp hk).2⟩)
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [integral_indicator_subannual_balducci_piece hBal hj (Finset.mem_range.mp hd) hpk
        (c k d) (hconst k d)]; ring
  · by_cases hn10 : n₁ = 0
    · subst hn10; simp
    · have hpend : 0 < oneYrSurv P X (x + ((n + l : ℕ) : ℝ)) := by
        simpa [Nat.cast_add] using hp_end hn10
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [integral_indicator_subannual_balducci_piece hBal hj
        ((Finset.mem_range.mp hd).trans hn₁) hpend (c (n + l) d) (hconst (n + l) d)]
      simp only [Nat.cast_add, add_assoc]; ring

/-- General $m$-th moment of the $j$-thly payable discount factor
$\nu^{(\lfloor T_x j \rfloor + 1) / j}$ over the deferred window
$[l + n_1 / j,\, n + l + n_1 / j)$ under Balducci's harmonic mortality assumption. -/
theorem expectation_subannual_discountFactor_pow_balducci {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x : ℕ}
    (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i) {j l n n₁ : ℕ}
    (hj : 1 ≤ j) (hn : 1 ≤ n) (hn₁ : n₁ < j)
    (hp : ∀ k ∈ Finset.Ico l (n + l), 0 < oneYrSurv P X (x + k))
    (hp_end : n₁ ≠ 0 → 0 < oneYrSurv P X (x + (n + l))) (m : ℕ) :
    ∫ ω, (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
        ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
          (fun t ↦ discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ)))
          (futureLifetime X x ω) ∂(condAtAge P X x) =
      ((1 : ℝ) / (j : ℝ)) * ∑ d ∈ Finset.Ico n₁ j,
        discountFactor i ^ (((l : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) *
          (condSurvival P X x ((l : ℝ) + 1) * oneYrMort P X (x + l) /
            ((oneYrSurv P X (x + l) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + l)) *
              (oneYrSurv P X (x + l) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + l)))) +
      ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
        discountFactor i ^ (((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) *
          (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
            ((oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k)) *
              (oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k)))) +
      (discountFactor i ^ ((n + l) * m) / (j : ℝ)) * condSurvival P X x ((n + l : ℕ) + 1) *
        oneYrMort P X (x + (n + l)) *
        ∑ d ∈ Finset.range n₁,
          discountFactor i ^ ((((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) /
            ((oneYrSurv P X (x + (n + l)) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + (n + l))) *
              (oneYrSurv P X (x + (n + l)) +
                ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + (n + l)))) := by
  let c : ℕ → ℕ → ℝ := fun k d ↦
    discountFactor i ^ (((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ))
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconst : ∀ k d : ℕ, ∀ t ∈ Set.Ico ((k : ℝ) + (d : ℝ) / (j : ℝ))
      ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)),
      discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ)) = c k d := by
    intro k d t ht
    rw [floor_mul_nat_of_mem_subannual_Ico hj ht]
    dsimp [c]
    congr 2
    push_cast
    field_simp [hj0]
    ring
  rw [integral_condAtAge_indicator_subannual_piecewise_const hBal hx hj hn hn₁ hp hp_end c
    hconst]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hrpow : c (n + l) d = discountFactor i ^ ((n + l) * m) *
      discountFactor i ^ ((((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) := by
    dsimp [c]
    rw [← Real.rpow_natCast (discountFactor i), ← Real.rpow_add (discountFactor_pos hi)]
    congr 1
    push_cast
    ring
  rw [hrpow, show ((n + l : ℕ) + 1 : ℝ) = ((n + l : ℕ) : ℝ) + 1 by push_cast; ring]
  ring

/-- Specialization of `expectation_subannual_discountFactor_pow_balducci` with zero fractional
deferment ($n_1 = 0$). -/
theorem expectation_subannual_discountFactor_pow_balducci_of_zero {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i) {j l n : ℕ}
    (hj : 1 ≤ j) (hn : 1 ≤ n) (hp : ∀ k ∈ Finset.Ico l (n + l), 0 < oneYrSurv P X (x + k))
    (m : ℕ) :
    ∫ ω, (Set.Ico (l : ℝ) ((n : ℝ) + (l : ℝ))).indicator
          (fun t ↦ discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ)))
          (futureLifetime X x ω) ∂(condAtAge P X x) =
      ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.range j,
        discountFactor i ^ (((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) *
          (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
            ((oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k)) *
              (oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k)))) := by
  have h := expectation_subannual_discountFactor_pow_balducci hBal hx hi hj hn hj hp
    (fun h0 ↦ (h0 rfl).elim) m
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.Ico_zero_eq_range, Finset.range_zero,
    Finset.sum_empty, mul_zero] at h
  rw [h, ← mul_add]
  conv_rhs => rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : l < n + l)]

/-- Specialization of `expectation_subannual_discountFactor_pow_balducci` to a one-year horizon
($n = 1$). -/
theorem expectation_subannual_discountFactor_pow_balducci_of_one {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i) {j l n₁ : ℕ}
    (hj : 1 ≤ j) (hn₁ : n₁ < j) (hp : 0 < oneYrSurv P X (x + l))
    (hp_end : n₁ ≠ 0 → 0 < oneYrSurv P X (x + (1 + l))) (m : ℕ) :
    ∫ ω, (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
        (1 + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
          (fun t ↦ discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ)))
          (futureLifetime X x ω) ∂(condAtAge P X x) =
      ((1 : ℝ) / (j : ℝ)) * ∑ d ∈ Finset.Ico n₁ j,
        discountFactor i ^ (((l : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) *
          (condSurvival P X x ((l : ℝ) + 1) * oneYrMort P X (x + l) /
            ((oneYrSurv P X (x + l) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + l)) *
              (oneYrSurv P X (x + l) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + l)))) +
      (discountFactor i ^ ((1 + l) * m) / (j : ℝ)) * condSurvival P X x ((1 + l : ℕ) + 1) *
        oneYrMort P X (x + (1 + l)) *
        ∑ d ∈ Finset.range n₁,
          discountFactor i ^ ((((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) /
            ((oneYrSurv P X (x + (1 + l)) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + (1 + l))) *
              (oneYrSurv P X (x + (1 + l)) +
                ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + (1 + l)))) := by
  have hp' : ∀ k ∈ Finset.Ico l (1 + l), 0 < oneYrSurv P X (x + k) := by
    intro k hk
    have hk_eq : k = l := by have hmem := Finset.mem_Ico.mp hk; omega
    rwa [hk_eq]
  have hp_end' : n₁ ≠ 0 → 0 < oneYrSurv P X (x + ((1 : ℕ) + l)) := fun h ↦ by
    simpa using hp_end h
  have h := expectation_subannual_discountFactor_pow_balducci hBal hx hi hj le_rfl hn₁ hp' hp_end' m
  simp only [Finset.Ico_eq_empty (by omega : ¬ l + 1 < 1 + l), Finset.sum_empty, mul_zero,
    add_zero] at h
  simpa using h

/-- Companion $m$-th moment of the $j$-thly rounded future lifetime
$(\lfloor T_x j \rfloor + 1) / j$ over $[l,\, n + l)$ under Balducci's harmonic mortality
assumption. -/
theorem expectation_subannual_time_pow_balducci {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x : ℕ}
    (hx : 0 < lifetimeSurvival P X x) {j l n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n)
    (hp : ∀ k ∈ Finset.Ico l (n + l), 0 < oneYrSurv P X (x + k)) (m : ℕ) :
    ∫ ω, (Set.Ico (l : ℝ) ((n : ℝ) + (l : ℝ))).indicator
          (fun t ↦ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ)) ^ m)
          (futureLifetime X x ω) ∂(condAtAge P X x) =
      ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.range j,
        ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) ^ m *
          (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
            ((oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k)) *
              (oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k)))) := by
  let c : ℕ → ℕ → ℝ := fun k d ↦ ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) ^ m
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconst : ∀ k d : ℕ, ∀ t ∈ Set.Ico ((k : ℝ) + (d : ℝ) / (j : ℝ))
      ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)),
      (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ)) ^ m = c k d := by
    intro k d t ht
    rw [floor_mul_nat_of_mem_subannual_Ico hj ht]
    dsimp [c]
    congr 1
    push_cast
    field_simp [hj0]
    ring
  have h := integral_condAtAge_indicator_subannual_piecewise_const hBal hx hj hn hj hp
    (fun h0 ↦ (h0 rfl).elim) c hconst
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.Ico_zero_eq_range, Finset.range_zero,
    Finset.sum_empty, mul_zero] at h
  dsimp [c] at h
  rw [h, ← mul_add]
  conv_rhs => rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : l < n + l)]

end SubannualMoments

/-! ### Sub-annual increasing insurance moments under Balducci interpolation -/

section SubannualIncreasingMoments

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma indicator_subannual_increasing_eq {X : Ω → ℝ} {x k d j : ℕ} {i : ℝ}
    (hi : -1 < i) (hj : 1 ≤ j) (m : ℕ) :
    (fun ω ↦ (subIco k d j).indicator
      (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m) (futureLifetime X x ω)) =
      fun ω ↦ (futureLifetime X x ⁻¹' subIco k d j).indicator
        (fun ω ↦ ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m *
          discountFactor i ^ ((m : ℝ) * futureLifetime X x ω)) ω := by
  funext ω
  by_cases hω : futureLifetime X x ω ∈ subIco k d j
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (Set.mem_preimage.mpr hω),
      floor_nat_mul_add_one_of_mem_subannual_Ico hj hω, mul_pow,
      ← Real.rpow_natCast (discountFactor i ^ futureLifetime X x ω),
      ← Real.rpow_mul (discountFactor_pos hi).le]
    push_cast; rw [mul_comm (futureLifetime X x ω) (m : ℝ)]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt Set.mem_preimage.mp hω)]

private lemma integrable_indicator_subannual_increasing_piece {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {i : ℝ}
    (hi : -1 < i) {k d j : ℕ} (hj : 1 ≤ j) (hd : d < j) (m : ℕ) :
    Integrable
      (fun ω ↦ (subIco k d j).indicator
        (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
        (futureLifetime X x ω))
      (condAtAge P X x) := by
  have : IsProbabilityMeasure (condAtAge P X x) := isProbabilityMeasure_condAtAge hx
  let T := futureLifetime X x
  let c : ℝ := ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m
  have hnm : NullMeasurableSet (T ⁻¹' subIco k d j) (condAtAge P X x) :=
    (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ico
  have hmeas_g : AEStronglyMeasurable
      (fun ω ↦ (T ⁻¹' subIco k d j).indicator
        (fun ω ↦ c * discountFactor i ^ ((m : ℝ) * T ω)) ω) (condAtAge P X x) := by
    refine AEMeasurable.aestronglyMeasurable (AEMeasurable.indicator₀ ?_ hnm)
    have hcont : Continuous (fun t : ℝ ↦ c * discountFactor i ^ ((m : ℝ) * t)) :=
      continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ ↦ Or.inl (discountFactor_pos hi).ne'))
    exact hcont.measurable.comp_aemeasurable (aemeasurable_futureLifetime_condAtAge P X x)
  rw [indicator_subannual_increasing_eq hi hj m]
  let C : ℝ := |c| * Real.exp (|(m : ℝ) * forceOfInterest i| * ((k : ℝ) + 1))
  refine (integrable_const C).mono' hmeas_g (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : T ω ∈ subIco k d j
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hω), Real.norm_eq_abs, abs_mul,
      discountFactor_rpow_eq_exp_neg hi, abs_of_pos (Real.exp_pos _)]
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hd1 : ((d : ℝ) + 1) / (j : ℝ) ≤ 1 :=
      (div_le_one hj_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hd)
    have ht0 : 0 ≤ T ω := (Nat.cast_nonneg k).trans
      (by linarith [hω.1, div_nonneg (Nat.cast_nonneg d) hj_pos.le])
    have ht1 : T ω ≤ (k : ℝ) + 1 := by linarith [hω.2]
    have hle : -(forceOfInterest i) * ((m : ℝ) * T ω) ≤
        |(m : ℝ) * forceOfInterest i| * ((k : ℝ) + 1) := by
      have h1 : -(forceOfInterest i) * ((m : ℝ) * T ω) ≤
          |-(forceOfInterest i) * ((m : ℝ) * T ω)| := le_abs_self _
      have h2 : |-(forceOfInterest i) * ((m : ℝ) * T ω)| =
          |(m : ℝ) * forceOfInterest i| * T ω := by
        rw [show -(forceOfInterest i) * ((m : ℝ) * T ω) = -((m : ℝ) * forceOfInterest i) * T ω by
          ring, abs_mul, abs_neg, abs_of_nonneg ht0]
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (abs_nonneg c)
  · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp hω), norm_zero]
    exact mul_nonneg (abs_nonneg c) (Real.exp_pos _).le

private lemma integral_indicator_subannual_increasing_piece {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x : ℕ}
    (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i) {k d j : ℕ} (hj : 1 ≤ j)
    (hd : d < j) (hp : 0 < oneYrSurv P X (x + k)) (hq : 0 < oneYrMort P X (x + k)) (m : ℕ) :
    ∫ ω, (subIco k d j).indicator
          (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
          (futureLifetime X x ω) ∂(condAtAge P X x) =
      ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
        discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) *
          (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
            discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
              (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k))) -
      forceOfInterest i * (m : ℝ) *
        (((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
            oneYrMort P X (x + k) *
            balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j)) := by
  let T := futureLifetime X x
  let c : ℝ := ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m
  have hnm : NullMeasurableSet (T ⁻¹' subIco k d j) (condAtAge P X x) :=
    (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ico
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hku : (k : ℝ) ≤ (k : ℝ) + (d : ℝ) / (j : ℝ) :=
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg d) hj_pos.le)
  have hvk : (k : ℝ) + ((d : ℝ) + 1) / (j : ℝ) ≤ (k : ℝ) + 1 := by
    have h1 : ((d : ℝ) + 1) / (j : ℝ) ≤ 1 :=
      (div_le_one hj_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hd)
    linarith
  have hle_ab : (k : ℝ) + (d : ℝ) / (j : ℝ) ≤ (k : ℝ) + ((d : ℝ) + 1) / (j : ℝ) := by
    gcongr; linarith
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ c * discountFactor i ^ ((m : ℝ) * t))
      (volume.restrict (subIco k d j)) :=
    (continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
      (fun _ ↦ Or.inl (discountFactor_pos hi).ne'))).aestronglyMeasurable
  rw [indicator_subannual_increasing_eq hi hj m, integral_indicator₀ hnm]
  have hpre : (T ⁻¹' subIco k d j) = {ω | (k : ℝ) + (d : ℝ) / (j : ℝ) ≤ T ω ∧
      T ω < (k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)} := by ext ω; simp [subIco, Set.mem_Ico]
  change ∫ ω in T ⁻¹' subIco k d j, c * discountFactor i ^ ((m : ℝ) * T ω) ∂(condAtAge P X x) = _
  rw [hpre, integral_condAtAge_Ico_eq_balducci hBal hx hp hku hvk hmeas]
  have hfact : ∫ t in subIco k d j, c * discountFactor i ^ ((m : ℝ) * t) *
        (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
          (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2) =
      c * condSurvival P X x ((k : ℝ) + 1) *
        (oneYrMort P X (x + k) * ∫ t in ((k : ℝ) + (d : ℝ) / (j : ℝ))..
            ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)),
          discountFactor i ^ ((m : ℝ) * t) /
            (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2) := by
    rw [intervalIntegral.integral_of_le hle_ab, ← setIntegral_congr_set Ico_ae_eq_Ioc,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
    rw [add_comm (k : ℝ) 1]; ring
  rw [hfact, oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq hi hj hd hp hq]
  have hrpow : discountFactor i ^ ((m : ℝ) * ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ))) =
      discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) *
        discountFactor i ^ ((m : ℝ) / (j : ℝ)) := by
    rw [← Real.rpow_add (discountFactor_pos hi)]; congr 1; ring
  rw [hrpow]; dsimp [c]; ring

private lemma sum_indicator_subannual_increasing_year {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x : ℕ}
    (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i) {k j : ℕ} (hj : 1 ≤ j)
    (s : Finset ℕ) (hs : ∀ d ∈ s, d < j) (hp : 0 < oneYrSurv P X (x + k))
    (hq : 0 < oneYrMort P X (x + k)) (m : ℕ) :
    ∑ d ∈ s, ∫ ω, (subIco k d j).indicator
          (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
          (futureLifetime X x ω) ∂(condAtAge P X x) =
      (∑ d ∈ s,
        ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
          discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) *
          (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
            discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
              (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k)))) -
      forceOfInterest i * (m : ℝ) * ∑ d ∈ s,
        ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
            oneYrMort P X (x + k) *
            balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j) := by
  rw [Finset.sum_congr rfl fun d hd ↦
      integral_indicator_subannual_increasing_piece hBal hx hi hj (hs d hd) hp hq m,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- General $m$-th moment of the $j$-thly increasing insurance payoff
$\lfloor j T_x + 1 \rfloor \nu^{T_x}$ over the deferred window
$[l + n_1 / j,\, n + l + n_1 / j)$ under Balducci's harmonic mortality assumption. -/
theorem expectation_subannual_increasing_discountFactor_pow_balducci {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i)
    {j l n n₁ : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) (hn₁ : n₁ < j)
    (hp : ∀ k ∈ Finset.Ico l (n + l), 0 < oneYrSurv P X (x + k))
    (hq : ∀ k ∈ Finset.Ico l (n + l), 0 < oneYrMort P X (x + k))
    (hp_end : n₁ ≠ 0 → 0 < oneYrSurv P X (x + (n + l)))
    (hq_end : n₁ ≠ 0 → 0 < oneYrMort P X (x + (n + l))) (m : ℕ) :
    ∫ ω, (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
        ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
          (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
          (futureLifetime X x ω) ∂(condAtAge P X x) =
      (∑ d ∈ Finset.Ico n₁ j,
        ((d : ℝ) + (j : ℝ) * (l : ℝ) + 1) ^ m * condSurvival P X x ((l : ℝ) + 1) *
          discountFactor i ^ ((m : ℝ) * ((l : ℝ) + (d : ℝ) / (j : ℝ))) *
          (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + l)) -
            discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
              (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + l)))) +
      (∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
        ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
          discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) *
          (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
            discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
              (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k)))) +
      condSurvival P X x ((n + l : ℕ) + 1) * discountFactor i ^ (m * (n + l)) *
        (∑ d ∈ Finset.range n₁,
          ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
            discountFactor i ^ ((m : ℝ) * ((d : ℝ) / (j : ℝ))) *
            (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + (n + l))) -
              discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
                (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + (n + l))))) -
      forceOfInterest i * (m : ℝ) * ∑ d ∈ Finset.Ico n₁ j,
        ((d : ℝ) + (j : ℝ) * (l : ℝ) + 1) ^ m * condSurvival P X x ((l : ℝ) + 1) *
          (discountFactor i ^ ((m : ℝ) * (1 + (l : ℝ) - 1 / oneYrMort P X (x + l))) /
            oneYrMort P X (x + l) * balducciSubEiDiff P X x l ((m : ℝ) * forceOfInterest i) d j) -
      forceOfInterest i * (m : ℝ) * ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
        ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
            oneYrMort P X (x + k) * balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j) -
      forceOfInterest i * (m : ℝ) * condSurvival P X x ((n + l : ℕ) + 1) *
        (discountFactor i ^ ((m : ℝ) * (1 + ((n + l : ℕ) : ℝ) - 1 / oneYrMort P X (x + (n + l)))) /
          oneYrMort P X (x + (n + l))) *
        ∑ d ∈ Finset.range n₁,
          ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
            balducciSubEiDiff P X x (n + l) ((m : ℝ) * forceOfInterest i) d j := by
  have hint_piece : ∀ k d : ℕ, d < j → Integrable
      (fun ω ↦ (subIco k d j).indicator
        (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m) (futureLifetime X x ω))
      (condAtAge P X x) := fun k d hd ↦
    integrable_indicator_subannual_increasing_piece hx hi hj hd m
  rw [integral_condAtAge_indicator_subannual_split hj hn hn₁
    (fun d hd ↦ hint_piece l d (Finset.mem_Ico.mp hd).2)
    (fun k _ d hd ↦ hint_piece k d (Finset.mem_range.mp hd))
    (fun d hd ↦ hint_piece (n + l) d ((Finset.mem_range.mp hd).trans hn₁))]
  have hp_l : 0 < oneYrSurv P X (x + l) := hp l (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have hq_l : 0 < oneYrMort P X (x + l) := hq l (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  rw [sum_indicator_subannual_increasing_year hBal hx hi hj (Finset.Ico n₁ j)
    (fun _ hd ↦ (Finset.mem_Ico.mp hd).2) hp_l hq_l m]
  have hsum_k : ∀ k ∈ Finset.Ico (l + 1) (n + l),
      (∑ d ∈ Finset.range j, ∫ ω, (subIco k d j).indicator
          (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
          (futureLifetime X x ω) ∂(condAtAge P X x)) = _ := fun k hk ↦
    have hk' : k ∈ Finset.Ico l (n + l) := Finset.mem_Ico.mpr
      ⟨by have := (Finset.mem_Ico.mp hk).1; omega, (Finset.mem_Ico.mp hk).2⟩
    sum_indicator_subannual_increasing_year hBal hx hi hj (Finset.range j)
      (fun _ hd ↦ Finset.mem_range.mp hd) (hp k hk') (hq k hk') m
  rw [Finset.sum_congr rfl hsum_k, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hn10 : n₁ = 0
  · subst hn10; simp; ring
  · have hpend : 0 < oneYrSurv P X (x + ((n + l : ℕ) : ℝ)) := by
      simpa [Nat.cast_add] using hp_end hn10
    have hqend : 0 < oneYrMort P X (x + ((n + l : ℕ) : ℝ)) := by
      simpa [Nat.cast_add] using hq_end hn10
    rw [sum_indicator_subannual_increasing_year hBal hx hi hj (Finset.range n₁)
      (fun _ hd ↦ (Finset.mem_range.mp hd).trans hn₁) hpend hqend m]
    have h3a : ∑ d ∈ Finset.range n₁,
        ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
          condSurvival P X x (((n + l : ℕ) : ℝ) + 1) *
          discountFactor i ^ ((m : ℝ) * (((n + l : ℕ) : ℝ) + (d : ℝ) / (j : ℝ))) *
          (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + ((n + l : ℕ) : ℝ))) -
            discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
              (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + ((n + l : ℕ) : ℝ)))) =
        condSurvival P X x ((n + l : ℕ) + 1) * discountFactor i ^ (m * (n + l)) *
          ∑ d ∈ Finset.range n₁,
            ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
              discountFactor i ^ ((m : ℝ) * ((d : ℝ) / (j : ℝ))) *
              (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + (n + l))) -
                discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
                  (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + (n + l)))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hrpow : discountFactor i ^ ((m : ℝ) * (((n + l : ℕ) : ℝ) + (d : ℝ) / (j : ℝ))) =
          discountFactor i ^ (m * (n + l)) *
            discountFactor i ^ ((m : ℝ) * ((d : ℝ) / (j : ℝ))) := by
        rw [← Real.rpow_natCast (discountFactor i), ← Real.rpow_add (discountFactor_pos hi)]
        congr 1; push_cast; ring
      rw [hrpow]; simp only [Nat.cast_add, add_assoc]; ring
    have h3b : forceOfInterest i * (m : ℝ) * ∑ d ∈ Finset.range n₁,
          ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
            condSurvival P X x (((n + l : ℕ) : ℝ) + 1) *
            (discountFactor i ^
                ((m : ℝ) * (1 + ((n + l : ℕ) : ℝ) - 1 / oneYrMort P X (x + ((n + l : ℕ) : ℝ)))) /
              oneYrMort P X (x + ((n + l : ℕ) : ℝ)) *
              balducciSubEiDiff P X x (n + l) ((m : ℝ) * forceOfInterest i) d j) =
        forceOfInterest i * (m : ℝ) * condSurvival P X x ((n + l : ℕ) + 1) *
          (discountFactor i ^
              ((m : ℝ) * (1 + ((n + l : ℕ) : ℝ) - 1 / oneYrMort P X (x + (n + l)))) /
            oneYrMort P X (x + (n + l))) *
          ∑ d ∈ Finset.range n₁, ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
            balducciSubEiDiff P X x (n + l) ((m : ℝ) * forceOfInterest i) d j := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [Nat.cast_add, add_assoc]; ring
    rw [h3a, h3b]; ring

/-- Specialization of `expectation_subannual_increasing_discountFactor_pow_balducci` with zero
fractional deferment ($n_1 = 0$). -/
theorem expectation_subannual_increasing_discountFactor_pow_balducci_of_zero {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i)
    {j l n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n)
    (hp : ∀ k ∈ Finset.Ico l (n + l), 0 < oneYrSurv P X (x + k))
    (hq : ∀ k ∈ Finset.Ico l (n + l), 0 < oneYrMort P X (x + k)) (m : ℕ) :
    ∫ ω, (Set.Ico (l : ℝ) ((n : ℝ) + (l : ℝ))).indicator
          (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
          (futureLifetime X x ω) ∂(condAtAge P X x) =
      (∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.range j,
        ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
          discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) *
          (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
            discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
              (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k)))) -
      forceOfInterest i * (m : ℝ) * ∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.range j,
        ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
            oneYrMort P X (x + k) *
            balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j) := by
  have h := expectation_subannual_increasing_discountFactor_pow_balducci hBal hx hi hj hn hj
    hp hq (fun h0 ↦ (h0 rfl).elim) (fun h0 ↦ (h0 rfl).elim) m
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.Ico_zero_eq_range, Finset.range_zero,
    Finset.sum_empty, mul_zero] at h
  rw [h, sub_zero, sub_sub, ← mul_add (forceOfInterest i * (m : ℝ))]
  conv_rhs =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : l < n + l),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : l < n + l)]

/-- Specialization of `expectation_subannual_increasing_discountFactor_pow_balducci` to a one-year
horizon ($n = 1$). -/
theorem expectation_subannual_increasing_discountFactor_pow_balducci_of_one {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i)
    {j l n₁ : ℕ} (hj : 1 ≤ j) (hn₁ : n₁ < j)
    (hp : 0 < oneYrSurv P X (x + l)) (hq : 0 < oneYrMort P X (x + l))
    (hp_end : n₁ ≠ 0 → 0 < oneYrSurv P X (x + (1 + l)))
    (hq_end : n₁ ≠ 0 → 0 < oneYrMort P X (x + (1 + l))) (m : ℕ) :
    ∫ ω, (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
        (1 + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
          (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
          (futureLifetime X x ω) ∂(condAtAge P X x) =
      (∑ d ∈ Finset.Ico n₁ j,
        ((d : ℝ) + (j : ℝ) * (l : ℝ) + 1) ^ m * condSurvival P X x ((l : ℝ) + 1) *
          discountFactor i ^ ((m : ℝ) * ((l : ℝ) + (d : ℝ) / (j : ℝ))) *
          (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + l)) -
            discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
              (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + l)))) +
      condSurvival P X x ((1 + l : ℕ) + 1) * discountFactor i ^ (m * (1 + l)) *
        (∑ d ∈ Finset.range n₁,
          ((d : ℝ) + (j : ℝ) * ((1 + l : ℕ) : ℝ) + 1) ^ m *
            discountFactor i ^ ((m : ℝ) * ((d : ℝ) / (j : ℝ))) *
            (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + (1 + l))) -
              discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
                (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + (1 + l))))) -
      forceOfInterest i * (m : ℝ) * ∑ d ∈ Finset.Ico n₁ j,
        ((d : ℝ) + (j : ℝ) * (l : ℝ) + 1) ^ m * condSurvival P X x ((l : ℝ) + 1) *
          (discountFactor i ^ ((m : ℝ) * (1 + (l : ℝ) - 1 / oneYrMort P X (x + l))) /
            oneYrMort P X (x + l) *
            balducciSubEiDiff P X x l ((m : ℝ) * forceOfInterest i) d j) -
      forceOfInterest i * (m : ℝ) * condSurvival P X x ((1 + l : ℕ) + 1) *
        (discountFactor i ^ ((m : ℝ) * (1 + ((1 + l : ℕ) : ℝ) - 1 / oneYrMort P X (x + (1 + l)))) /
          oneYrMort P X (x + (1 + l))) *
        ∑ d ∈ Finset.range n₁,
          ((d : ℝ) + (j : ℝ) * ((1 + l : ℕ) : ℝ) + 1) ^ m *
            balducciSubEiDiff P X x (1 + l) ((m : ℝ) * forceOfInterest i) d j := by
  have hp' : ∀ k ∈ Finset.Ico l (1 + l), 0 < oneYrSurv P X (x + k) := fun k hk ↦ by
    have := Finset.mem_Ico.mp hk; rw [show k = l by omega]; exact hp
  have hq' : ∀ k ∈ Finset.Ico l (1 + l), 0 < oneYrMort P X (x + k) := fun k hk ↦ by
    have := Finset.mem_Ico.mp hk; rw [show k = l by omega]; exact hq
  have h := expectation_subannual_increasing_discountFactor_pow_balducci hBal hx hi hj le_rfl
    hn₁ hp' hq' (fun h ↦ by simpa using hp_end h) (fun h ↦ by simpa using hq_end h) m
  simp only [Finset.Ico_eq_empty (by omega : ¬ l + 1 < 1 + l), Finset.sum_empty, add_zero,
    mul_zero, sub_zero] at h
  simpa using h

end SubannualIncreasingMoments

/-! ### Infinite-horizon sub-annual convergence and tail integrability -/

section SubannualInfiniteHorizon

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Passage to the infinite horizon $n \to \infty$ for conditional expectations over the deferred
sub-annual window $[l + n_1 / j,\, n + l + n_1 / j)$. -/
theorem tendsto_integral_condAtAge_indicator_subannual (P : Measure Ω) (X : Ω → ℝ)
    [HasPDF X P volume] (x j l n₁ : ℕ) {g : ℝ → ℝ}
    (hint : Integrable
      (fun ω ↦ (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator g (futureLifetime X x ω))
      (condAtAge P X x)) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
            ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator g
          (futureLifetime X x ω) ∂(condAtAge P X x))
      atTop
      (𝓝 (∫ ω, (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator g
        (futureLifetime X x ω) ∂(condAtAge P X x))) := by
  let a : ℝ := (l : ℝ) + (n₁ : ℝ) / (j : ℝ)
  have hpre_eq : ∀ n : ℕ,
      (fun ω ↦ (Set.Ico a ((n : ℝ) + a)).indicator g (futureLifetime X x ω)) =
        (futureLifetime X x ⁻¹' Set.Iio ((n : ℝ) + a)).indicator
          (fun ω ↦ (Set.Ici a).indicator g (futureLifetime X x ω)) := fun n ↦ by
    funext ω
    by_cases h1 : a ≤ futureLifetime X x ω <;>
      by_cases h2 : futureLifetime X x ω < (n : ℝ) + a
    · rw [Set.indicator_of_mem (Set.mem_Ico.mpr ⟨h1, h2⟩),
        Set.indicator_of_mem (Set.mem_preimage.mpr h2), Set.indicator_of_mem (Set.mem_Ici.mpr h1)]
    · rw [Set.indicator_of_notMem (show futureLifetime X x ω ∉ Set.Ico a ((n : ℝ) + a)
          from fun h ↦ h2 h.2), Set.indicator_of_notMem (mt Set.mem_preimage.mp h2)]
    · rw [Set.indicator_of_notMem (show futureLifetime X x ω ∉ Set.Ico a ((n : ℝ) + a)
          from fun h ↦ h1 h.1), Set.indicator_of_mem (Set.mem_preimage.mpr h2),
        Set.indicator_of_notMem (mt Set.mem_Ici.mp h1)]
    · rw [Set.indicator_of_notMem (show futureLifetime X x ω ∉ Set.Ico a ((n : ℝ) + a)
          from fun h ↦ h1 h.1), Set.indicator_of_notMem (mt Set.mem_preimage.mp h2)]
  have heq_Ico : ∀ n : ℕ,
      (fun ω ↦ (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
          ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator g (futureLifetime X x ω)) =
        fun ω ↦ (Set.Ico a ((n : ℝ) + a)).indicator g (futureLifetime X x ω) := fun n ↦ by
    simp only [a, add_assoc]
  refine (tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖(Set.Ici a).indicator g (futureLifetime X x ω)‖)
    (fun n ↦ hpre_eq n ▸ hint.aestronglyMeasurable.indicator₀
      ((aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Iio))
    hint.norm
    (fun n ↦ ae_of_all _ fun ω ↦ by
      rw [congrFun (hpre_eq n) ω]; exact norm_indicator_le_norm_self _ _)
    (ae_of_all _ fun ω ↦ ?_)).congr (fun n ↦ by rw [heq_Ico n])
  by_cases h1 : a ≤ futureLifetime X x ω
  · obtain ⟨N, hN⟩ := exists_nat_gt (futureLifetime X x ω - a)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [Set.indicator_of_mem (Set.mem_Ici.mpr h1), Set.indicator_of_mem (Set.mem_Ico.mpr
      ⟨h1, by linarith [hN.trans_le (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]⟩)]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp h1),
      Set.indicator_of_notMem (show futureLifetime X x ω ∉ Set.Ico a ((n : ℝ) + a)
        from fun h ↦ h1 h.1)]

/-- Tail integrability of the sub-annual discounted factor
$\nu^{(\lfloor T_x j \rfloor + 1) / j \cdot m}$ on $[l + n_1 / j, \infty)$ under `condAtAge`
for any nonnegative interest rate $i \ge 0$. -/
theorem integrable_condAtAge_indicator_Ici_subannual_discountFactor_pow {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] {x : ℕ}
    (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : 0 ≤ i) (j l n₁ m : ℕ) :
    Integrable
      (fun ω ↦ (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
        (fun t ↦ discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ)))
        (futureLifetime X x ω))
      (condAtAge P X x) := by
  have : IsProbabilityMeasure (condAtAge P X x) := isProbabilityMeasure_condAtAge hx
  have hmeas_g : Measurable
      (fun t : ℝ ↦ discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ))) :=
    measurable_const.pow (((((Measurable.of_discrete.comp
      (Measurable.nat_floor (measurable_id.mul_const (j : ℝ)))).add_const 1).div_const
      (j : ℝ)).mul_const (m : ℝ)))
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
        (fun t ↦ discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ)))
        (futureLifetime X x ω))
      (condAtAge P X x) :=
    ((hmeas_g.indicator measurableSet_Ici).comp_aemeasurable
      (aemeasurable_futureLifetime_condAtAge P X x)).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : (l : ℝ) + (n₁ : ℝ) / (j : ℝ) ≤ futureLifetime X x ω
  · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg
      (Real.rpow_nonneg (discountFactor_nonneg (by linarith)) _)]
    have hν1 : discountFactor i ≤ 1 := by
      rw [discountFactor_def]; exact inv_le_one_of_one_le₀ (by linarith)
    exact Real.rpow_le_one (discountFactor_nonneg (by linarith)) hν1
      (mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg j)) (Nat.cast_nonneg m))
  · rw [Set.indicator_of_notMem hω, norm_zero]; exact zero_le_one

/-- Tail integrability of the sub-annual increasing insurance payoff
$(\lfloor j T_x + 1 \rfloor \nu^{T_x})^m$ on $[l + n_1 / j, \infty)$ under `condAtAge` for any
strictly positive interest rate $i > 0$. -/
theorem integrable_condAtAge_indicator_Ici_subannual_increasing_discountFactor_pow {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] {x : ℕ}
    (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : 0 < i) (j l n₁ m : ℕ) :
    Integrable
      (fun ω ↦ (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
        (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
        (futureLifetime X x ω))
      (condAtAge P X x) := by
  have : IsProbabilityMeasure (condAtAge P X x) := isProbabilityMeasure_condAtAge hx
  have hi' : -1 < i := by linarith
  have hδ : 0 < forceOfInterest i := (forceOfInterest_pos_iff hi').mpr hi
  have hmeas_g : Measurable
      (fun t : ℝ ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m) :=
    ((Measurable.of_discrete.comp (Measurable.nat_floor
      ((measurable_const.mul measurable_id).add_const 1))).mul
      (measurable_const.pow measurable_id)).pow_const m
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
        (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
        (futureLifetime X x ω))
      (condAtAge P X x) :=
    ((hmeas_g.indicator measurableSet_Ici).comp_aemeasurable
      (aemeasurable_futureLifetime_condAtAge P X x)).aestronglyMeasurable
  refine (integrable_const (((j : ℝ) / forceOfInterest i + 1) ^ m)).mono' hmeas
    (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : (l : ℝ) + (n₁ : ℝ) / (j : ℝ) ≤ futureLifetime X x ω
  · have ht0 : 0 ≤ futureLifetime X x ω :=
      (add_nonneg (Nat.cast_nonneg l) (div_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg j))).trans
        hω
    rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (pow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (discountFactor_nonneg (by linarith)) _))
      m)]
    have hfl : (⌊(j : ℝ) * futureLifetime X x ω + 1⌋₊ : ℝ) ≤
        (j : ℝ) * futureLifetime X x ω + 1 := Nat.floor_le (by positivity)
    have hden_pos : 0 < 1 + forceOfInterest i * futureLifetime X x ω := by positivity
    have hte : futureLifetime X x ω *
        Real.exp (-forceOfInterest i * futureLifetime X x ω) ≤ 1 / forceOfInterest i := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      have h1 : futureLifetime X x ω / Real.exp (forceOfInterest i * futureLifetime X x ω) ≤
          futureLifetime X x ω / (1 + forceOfInterest i * futureLifetime X x ω) :=
        div_le_div_of_nonneg_left ht0 hden_pos
          (by linarith [Real.add_one_le_exp (forceOfInterest i * futureLifetime X x ω)])
      exact h1.trans ((div_le_div_iff₀ hden_pos hδ).mpr (by linarith))
    have hexp_le : Real.exp (-forceOfInterest i * futureLifetime X x ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hδ.le, ht0])
    have hbase : (⌊(j : ℝ) * futureLifetime X x ω + 1⌋₊ : ℝ) *
        discountFactor i ^ futureLifetime X x ω ≤ (j : ℝ) / forceOfInterest i + 1 := by
      calc (⌊(j : ℝ) * futureLifetime X x ω + 1⌋₊ : ℝ) *
            discountFactor i ^ futureLifetime X x ω
          ≤ ((j : ℝ) * futureLifetime X x ω + 1) * discountFactor i ^ futureLifetime X x ω :=
            mul_le_mul_of_nonneg_right hfl
              (Real.rpow_nonneg (discountFactor_nonneg (by linarith)) _)
        _ = (j : ℝ) * (futureLifetime X x ω *
                Real.exp (-forceOfInterest i * futureLifetime X x ω)) +
              Real.exp (-forceOfInterest i * futureLifetime X x ω) := by
            rw [discountFactor_rpow_eq_exp_neg hi']; ring
        _ ≤ (j : ℝ) * (1 / forceOfInterest i) + 1 := by gcongr
        _ = (j : ℝ) / forceOfInterest i + 1 := by ring
    exact pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (discountFactor_nonneg (by linarith)) _))
      hbase m
  · rw [Set.indicator_of_notMem hω, norm_zero]; positivity

/-- Infinite-horizon convergence ($n \to \infty$) of the finite-horizon Balducci formula for the
$m$-th moment of $\nu^{(\lfloor T_x j \rfloor + 1) / j}$. -/
theorem tendsto_expectation_subannual_discountFactor_pow_balducci {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i) {j l n₁ : ℕ}
    (hj : 1 ≤ j) (hn₁ : n₁ < j) (hp : ∀ k : ℕ, l ≤ k → 0 < oneYrSurv P X (x + k)) (m : ℕ)
    (hint : Integrable
      (fun ω ↦ (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
        (fun t ↦ discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ)))
        (futureLifetime X x ω))
      (condAtAge P X x)) :
    Tendsto
      (fun n : ℕ ↦
        ((1 : ℝ) / (j : ℝ)) * ∑ d ∈ Finset.Ico n₁ j,
          discountFactor i ^ (((l : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) *
            (condSurvival P X x ((l : ℝ) + 1) * oneYrMort P X (x + l) /
              ((oneYrSurv P X (x + l) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + l)) *
                (oneYrSurv P X (x + l) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + l)))) +
        ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
          discountFactor i ^ (((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) *
            (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
              ((oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k)) *
                (oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k)))) +
        (discountFactor i ^ ((n + l) * m) / (j : ℝ)) * condSurvival P X x ((n + l : ℕ) + 1) *
          oneYrMort P X (x + (n + l)) *
          ∑ d ∈ Finset.range n₁,
            discountFactor i ^ ((((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) /
              ((oneYrSurv P X (x + (n + l)) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + (n + l))) *
                (oneYrSurv P X (x + (n + l)) +
                  ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + (n + l)))))
      atTop
      (𝓝 (∫ ω, (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
        (fun t ↦ discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ)))
        (futureLifetime X x ω) ∂(condAtAge P X x))) := by
  refine (tendsto_integral_condAtAge_indicator_subannual P X x j l n₁ hint).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact expectation_subannual_discountFactor_pow_balducci hBal hx hi hj hn hn₁
    (fun k hk ↦ hp k (Finset.mem_Ico.mp hk).1)
    (fun _ ↦ by simpa [Nat.cast_add] using hp (n + l) (Nat.le_add_left l n)) m

/-- Infinite-horizon convergence ($n \to \infty$) of the finite-horizon Balducci formula for the
$m$-th moment of $\lfloor j T_x + 1 \rfloor \nu^{T_x}$. -/
theorem tendsto_expectation_subannual_increasing_discountFactor_pow_balducci {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i)
    {j l n₁ : ℕ} (hj : 1 ≤ j) (hn₁ : n₁ < j)
    (hp : ∀ k : ℕ, l ≤ k → 0 < oneYrSurv P X (x + k))
    (hq : ∀ k : ℕ, l ≤ k → 0 < oneYrMort P X (x + k)) (m : ℕ)
    (hint : Integrable
      (fun ω ↦ (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
        (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
        (futureLifetime X x ω))
      (condAtAge P X x)) :
    Tendsto
      (fun n : ℕ ↦
        (∑ d ∈ Finset.Ico n₁ j,
          ((d : ℝ) + (j : ℝ) * (l : ℝ) + 1) ^ m * condSurvival P X x ((l : ℝ) + 1) *
            discountFactor i ^ ((m : ℝ) * ((l : ℝ) + (d : ℝ) / (j : ℝ))) *
            (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + l)) -
              discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
                (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + l)))) +
        (∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
          ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
            discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) *
            (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
              discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
                (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k)))) +
        condSurvival P X x ((n + l : ℕ) + 1) * discountFactor i ^ (m * (n + l)) *
          (∑ d ∈ Finset.range n₁,
            ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
              discountFactor i ^ ((m : ℝ) * ((d : ℝ) / (j : ℝ))) *
              (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + (n + l))) -
                discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
                  (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + (n + l))))) -
        forceOfInterest i * (m : ℝ) * ∑ d ∈ Finset.Ico n₁ j,
          ((d : ℝ) + (j : ℝ) * (l : ℝ) + 1) ^ m * condSurvival P X x ((l : ℝ) + 1) *
            (discountFactor i ^ ((m : ℝ) * (1 + (l : ℝ) - 1 / oneYrMort P X (x + l))) /
              oneYrMort P X (x + l) *
              balducciSubEiDiff P X x l ((m : ℝ) * forceOfInterest i) d j) -
        forceOfInterest i * (m : ℝ) * ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j,
          ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
            (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
              oneYrMort P X (x + k) *
              balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j) -
        forceOfInterest i * (m : ℝ) * condSurvival P X x ((n + l : ℕ) + 1) *
          (discountFactor i ^
              ((m : ℝ) * (1 + ((n + l : ℕ) : ℝ) - 1 / oneYrMort P X (x + (n + l)))) /
            oneYrMort P X (x + (n + l))) *
          ∑ d ∈ Finset.range n₁,
            ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
              balducciSubEiDiff P X x (n + l) ((m : ℝ) * forceOfInterest i) d j)
      atTop
      (𝓝 (∫ ω, (Set.Ici ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
        (fun t ↦ ((⌊(j : ℝ) * t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
        (futureLifetime X x ω) ∂(condAtAge P X x))) := by
  refine (tendsto_integral_condAtAge_indicator_subannual P X x j l n₁ hint).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact expectation_subannual_increasing_discountFactor_pow_balducci hBal hx hi hj hn hn₁
    (fun k hk ↦ hp k (Finset.mem_Ico.mp hk).1) (fun k hk ↦ hq k (Finset.mem_Ico.mp hk).1)
    (fun _ ↦ by simpa [Nat.cast_add] using hp (n + l) (Nat.le_add_left l n))
    (fun _ ↦ by simpa [Nat.cast_add] using hq (n + l) (Nat.le_add_left l n)) m

end SubannualInfiniteHorizon

/-! ### Small-mortality limit of the sub-annual exponential-integral difference -/

section Remark6

/-- Small-mortality limit $\Delta \to 0^+$ of the rescaled sub-annual exponential-integral
difference:
$\lim_{\Delta \to 0^+} \frac{m\delta}{\Delta} e^{m\delta / \Delta}
(\mathrm{Ei}(-m\delta(\frac{1 - \Delta}{\Delta} + \frac{d + 1}{j})) -
\mathrm{Ei}(-m\delta(\frac{1 - \Delta}{\Delta} + \frac{d}{j}))) =
\nu^{m(d / j - 1)}(1 - \nu^{m / j})$. -/
theorem tendsto_balducciSubEiDiff_limit {i : ℝ} (hi : -1 < i) {m d j : ℕ}
    (hj : 1 ≤ j) (hd : d < j) :
    Tendsto
      (fun q : ℝ ↦
        ((m : ℝ) * forceOfInterest i / q) * Real.exp ((m : ℝ) * forceOfInterest i / q) *
          (Real.cauchyExpIntegral
              (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + ((d : ℝ) + 1) / (j : ℝ))) -
            Real.cauchyExpIntegral
              (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + (d : ℝ) / (j : ℝ)))))
      (𝓝[>] 0)
      (𝓝 (discountFactor i ^ ((m : ℝ) * ((d : ℝ) / (j : ℝ) - 1)) *
        (1 - discountFactor i ^ ((m : ℝ) / (j : ℝ))))) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hi0 : i = 0
  · subst hi0; simp
  let α : ℝ := (m : ℝ) * forceOfInterest i
  let a : ℝ := (d : ℝ) / (j : ℝ)
  let b : ℝ := ((d : ℝ) + 1) / (j : ℝ)
  have hα0 : α ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm0)
    ((forceOfInterest_eq_zero_iff hi).not.mpr hi0)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg d) hj_pos.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hj_pos.le
  have hb1 : b ≤ 1 := (div_le_one hj_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hd)
  let L : ℝ := discountFactor i ^ ((m : ℝ) * ((d : ℝ) / (j : ℝ) - 1)) *
    (1 - discountFactor i ^ ((m : ℝ) / (j : ℝ)))
  have hlim_val : ∫ s in a..b, α * Real.exp (-α * (s - 1)) = L := by
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-α * (t - 1))) (α * Real.exp (-α * (s - 1))) s :=
      fun s _ ↦ (((hasDerivAt_id' s).sub_const 1).const_mul (-α)).exp.neg.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ α * Real.exp (-α * (s - 1))) volume a b :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hb_eq : Real.exp (-α * (b - 1)) = Real.exp (-α * (a - 1)) * Real.exp (-α / (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp [a, b]; ring
    rw [show -Real.exp (-α * (b - 1)) - -Real.exp (-α * (a - 1)) =
        Real.exp (-α * (a - 1)) * (1 - Real.exp (-α / (j : ℝ))) by rw [hb_eq]; ring]
    dsimp [L]
    rw [discountFactor_rpow_eq_exp_neg hi, discountFactor_rpow_eq_exp_neg hi,
      show -α * (a - 1) = -forceOfInterest i * ((m : ℝ) * ((d : ℝ) / (j : ℝ) - 1)) by
        dsimp [α, a]; ring,
      show -α / (j : ℝ) = -forceOfInterest i * ((m : ℝ) / (j : ℝ)) by dsimp [α]; ring]
  let C : ℝ := 2 * |α| * Real.exp |α| * |b - a|
  have hbound : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      ‖((m : ℝ) * forceOfInterest i / q) * Real.exp ((m : ℝ) * forceOfInterest i / q) *
          (Real.cauchyExpIntegral
              (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + ((d : ℝ) + 1) / (j : ℝ))) -
            Real.cauchyExpIntegral
              (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + (d : ℝ) / (j : ℝ)))) - L‖ ≤
        C * q := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    have hq0 : 0 < q := hq.1
    have hq1 : q < 1 := hq.2.trans (by norm_num)
    let u : ℝ → ℝ := fun s ↦ -α * ((1 - q) / q + s)
    have hpos_den : ∀ s ∈ Set.Icc a b, 0 < 1 - (1 - s) * q := fun s hs ↦ by
      have := ha0.trans hs.1; have := hs.2.trans hb1; nlinarith
    have hu_ne : ∀ s ∈ Set.uIcc a b, u s ≠ 0 := fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs
      exact mul_ne_zero (neg_ne_zero.mpr hα0) (add_pos_of_pos_of_nonneg
        (div_pos (sub_pos.mpr hq1) hq0) (ha0.trans hs.1)).ne'
    have hderiv_u : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ Real.cauchyExpIntegral (u t)) (Real.exp (u s) / u s * (-α)) s :=
      fun s hs ↦ (Real.hasDerivAt_cauchyExpIntegral (hu_ne s hs)).comp s
        (((hasDerivAt_const s (-α)).mul ((hasDerivAt_const s ((1 - q) / q)).add
          (hasDerivAt_id s))).congr_deriv (by ring))
    have hint_u : IntervalIntegrable (fun s : ℝ ↦ Real.exp (u s) / u s * (-α)) volume a b :=
      (ContinuousOn.mul (ContinuousOn.div (Real.continuous_exp.comp
        (by fun_prop : Continuous u)).continuousOn (by fun_prop : Continuous u).continuousOn
        fun s hs ↦ hu_ne s hs) continuousOn_const).intervalIntegrable
    have hlhs_int :
        ((m : ℝ) * forceOfInterest i / q) * Real.exp ((m : ℝ) * forceOfInterest i / q) *
            (Real.cauchyExpIntegral
                (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + ((d : ℝ) + 1) / (j : ℝ))) -
              Real.cauchyExpIntegral
                (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + (d : ℝ) / (j : ℝ)))) =
          ∫ s in a..b, α * Real.exp (-α * (s - 1)) / (1 - (1 - s) * q) := by
      have hEi : Real.cauchyExpIntegral (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + b)) -
            Real.cauchyExpIntegral (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + a)) =
          ∫ s in a..b, Real.exp (u s) / u s * (-α) := by
        rw [show -(m : ℝ) * forceOfInterest i * ((1 - q) / q + b) = u b by dsimp [u, α]; ring,
          show -(m : ℝ) * forceOfInterest i * ((1 - q) / q + a) = u a by dsimp [u, α]; ring]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_u).symm
      change (α / q) * Real.exp (α / q) *
        (Real.cauchyExpIntegral (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + b)) -
          Real.cauchyExpIntegral (-(m : ℝ) * forceOfInterest i * ((1 - q) / q + a))) = _
      rw [hEi, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab] at hs
      have hden_ne : 1 - (1 - s) * q ≠ 0 := (hpos_den s hs).ne'
      have hus_ne : u s ≠ 0 := hu_ne s (Set.uIcc_of_le hab ▸ hs)
      have hus_eq : u s = -α * (1 - (1 - s) * q) / q := by dsimp [u]; field_simp [hq0.ne']; ring
      have hexp_eq : Real.exp (α / q) * Real.exp (u s) = Real.exp (-α * (s - 1)) := by
        rw [← Real.exp_add]; congr 1; dsimp [u]; field_simp [hq0.ne']; ring
      calc (α / q) * Real.exp (α / q) * (Real.exp (u s) / u s * (-α))
          = α * (Real.exp (α / q) * Real.exp (u s)) * ((-α) / (q * u s)) := by
            field_simp [hq0.ne', hus_ne]
        _ = α * Real.exp (-α * (s - 1)) / (1 - (1 - s) * q) := by
            rw [hexp_eq, hus_eq]; field_simp [hq0.ne', hα0, hden_ne]
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ α * Real.exp (-α * (s - 1)) / (1 - (1 - s) * q)) volume a b :=
      (ContinuousOn.div
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
        (continuous_const.sub
          ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
        fun s hs ↦ (hpos_den s (Set.uIcc_of_le hab ▸ hs)).ne').intervalIntegrable
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ α * Real.exp (-α * (s - 1))) volume a b :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
    rw [hlhs_int, ← hlim_val, ← intervalIntegral.integral_sub hint1 hint2]
    have hnorm_le : ∀ s ∈ Set.uIoc a b,
        ‖α * Real.exp (-α * (s - 1)) / (1 - (1 - s) * q) - α * Real.exp (-α * (s - 1))‖ ≤
          2 * |α| * Real.exp |α| * q := fun s hs ↦ by
      have hs' := Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hs
      have hs0 : 0 ≤ s := ha0.trans hs'.1
      have hs1 : s ≤ 1 := hs'.2.trans hb1
      have hden_ge : 1 / 2 ≤ 1 - (1 - s) * q := by nlinarith [hq.2]
      have hden_pos : 0 < 1 - (1 - s) * q := by linarith
      have hexp_le : Real.exp (-α * (s - 1)) ≤ Real.exp |α| := Real.exp_le_exp.mpr <| by
        have h1 : -α * (s - 1) ≤ |-α * (s - 1)| := le_abs_self _
        have h2 : |-α * (s - 1)| = |α| * |s - 1| := by rw [abs_mul, abs_neg]
        have h3 : |s - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg α]
      have hdiff_eq :
          α * Real.exp (-α * (s - 1)) / (1 - (1 - s) * q) - α * Real.exp (-α * (s - 1)) =
            α * Real.exp (-α * (s - 1)) * ((1 - s) * q / (1 - (1 - s) * q)) := by
        field_simp [hden_pos.ne']; ring
      have h1s : |(1 - s) * q| = (1 - s) * q :=
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hq0.le)
      rw [hdiff_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
        abs_of_pos (Real.exp_pos _), h1s, abs_of_pos hden_pos]
      have hfrac : (1 - s) * q / (1 - (1 - s) * q) ≤ 2 * q :=
        (div_le_iff₀ hden_pos).mpr (by nlinarith [hden_ge, hq0])
      calc |α| * Real.exp (-α * (s - 1)) * ((1 - s) * q / (1 - (1 - s) * q))
          ≤ |α| * Real.exp |α| * (2 * q) := by gcongr
        _ = 2 * |α| * Real.exp |α| * q := by ring
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le).trans_eq
      (by dsimp [C]; ring)
  have hlim_rhs : Tendsto (fun q : ℝ ↦ C * q) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun q : ℝ ↦ C * q) (𝓝 0) (𝓝 (C * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim_rhs)

end Remark6

end Papers.arxiv_2501_03794
