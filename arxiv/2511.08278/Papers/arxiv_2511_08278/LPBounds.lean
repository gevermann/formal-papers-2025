module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Haobo Jia, Zhuqing Jia, "Robust
   Dynamic Coded Distributed Storage with Partially Storage Constrained Servers",
   arXiv:2511.08278 (v1), https://arxiv.org/abs/2511.08278v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_08278/README.md.
-/

public import Papers.arxiv_2511_08278.Model

/-!
# Closed-Form Linear-Programming Bounds for Partially Storage-Constrained RDCDS

Exact closed-form evaluation of the download and upload linear programs `minDownloadLP` and
`minUploadLP` for Robust Dynamic Coded Distributed Storage (RDCDS) with partially
storage-constrained servers under standard Lean axioms, combining binomial-averaging lower
bounds with explicit feasible primal constructions across both the heterogeneous (`S < K_c`)
and homogeneous (`K_c ≤ S`) parameter regimes.

## Main declarations

- Heterogeneous download LP (`S < K_c`):
  `minDownloadLP_ge_case1_of_lt`, `minDownloadLP_le_case1_of_lt`, `minDownloadLP_eq_case1_of_lt`,
  `minDownloadLP_ge_case2_of_lt`, `minDownloadLP_le_case2_of_lt`, `minDownloadLP_eq_case2_of_lt`.
- Heterogeneous upload LP (`S < K_c`):
  `minUploadLP_ge_case1_of_lt`, `minUploadLP_le_case1_of_lt`, `minUploadLP_eq_case1_of_lt`,
  `minUploadLP_ge_case2_of_lt`, `minUploadLP_le_case2_of_lt`, `minUploadLP_eq_case2_of_lt`.
- Homogeneous regime (`K_c ≤ S`):
  `minDownloadLP_ge_of_ge`, `minDownloadLP_le_of_ge`, `minDownloadLP_eq_of_ge`,
  `minUploadLP_ge_of_ge`, `minUploadLP_le_of_ge`, `minUploadLP_eq_of_ge`.
- Source erratum counterexamples:
  `erratum_uploadLP_case2_counterexample`, `erratum_downloadLP_case2_sign_counterexample`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section III: `minDownloadLP_ge_of_ge`,
  `minDownloadLP_le_of_ge`, `minDownloadLP_eq_of_ge`, `minUploadLP_ge_of_ge`,
  `minUploadLP_le_of_ge`, `minUploadLP_eq_of_ge`.
- Section V-B (`Execution of the Read Operation`, Case 1 & Case 2 LP optimality,
  `\label{lp-d1}`–`\label{lp-d2}`): `minDownloadLP_ge_case1_of_lt`,
  `minDownloadLP_le_case1_of_lt`, `minDownloadLP_eq_case1_of_lt`,
  `minDownloadLP_ge_case2_of_lt`, `minDownloadLP_le_case2_of_lt`,
  `minDownloadLP_eq_case2_of_lt`.
- Section V-B (`Execution of the Update Operation`, Case 1 & Case 2 LP optimality,
  `\label{lp-u}`–`\label{lp-u-bound2}`): `minUploadLP_ge_case1_of_lt`,
  `minUploadLP_le_case1_of_lt`, `minUploadLP_eq_case1_of_lt`,
  `minUploadLP_ge_case2_of_lt`, `minUploadLP_le_case2_of_lt`,
  `minUploadLP_eq_case2_of_lt`, `erratum_uploadLP_case2_counterexample`.

## Formalization Notes

1. **Case 2 upload LP numerator discrepancy in Section V-B (`\label{lp-d2}`–`\label{lp-u-bound2}`,
   lines 974–979, `arXiv:2511.08278v1`)**: Under $S < K_c$ and
   $|\mathcal{D}^{(t)}| + X^{(t)} > R_r - K_c$, subtracting
   $\sum_{n \in [S] \setminus \mathcal{D}^{(t)}} U_n$ from
   $\sum_{n \in [S+1:N] \setminus \mathcal{D}^{(t)}} U_n +
   \frac{N - S - |\mathcal{D}_1^{(t)}|}{R_r - S - |\mathcal{D}_1^{(t)}| - X^{(t)}}
   \sum_{n \in [S] \setminus \mathcal{D}^{(t)}} U_n \ge
   \frac{N - S - |\mathcal{D}_1^{(t)}|}{R_r - S - |\mathcal{D}_1^{(t)}| - X^{(t)}}$
   yields coefficient $\frac{N - R_r + X^{(t)}}{R_r - S - |\mathcal{D}_1^{(t)}| - X^{(t)}}$ on
   $\sum_{n \in [S] \setminus \mathcal{D}^{(t)}} U_n$, rather than $\frac{X^{(t)}}{R_r - S -
   |\mathcal{D}_1^{(t)}| - X^{(t)}}$. Consequently, the printed lower bound
   $\frac{N - S - |\mathcal{D}_1^{(t)}|}{R_r - S - |\mathcal{D}_1^{(t)}| - X^{(t)}} -
   \frac{(S - |\mathcal{D}_2^{(t)}|) X^{(t)}}{K_c (R_r - S - |\mathcal{D}_1^{(t)}| - X^{(t)})}$
   can strictly exceed the true LP minimum whenever $S - |\mathcal{D}_2^{(t)}| > 0$ and $N > R_r$
   (witnessed by `erratum_uploadLP_case2_counterexample` for $(N, K_c, R_r, S) = (4, 3, 3, 1)$,
   $\mathcal{D}^{(t)} = \emptyset$, $X^{(t)} = 1$, where $\mathrm{minUploadLP} \le 7/3 < 8/3$).
   Replacing $X^{(t)}$ by $N - R_r + X^{(t)}$ in the subtracted numerator recovers the sharp bound
   matching the achievability construction (`minUploadLP_eq_case2_of_lt`).
2. **Case 2 download LP sign slip in Section V-B (line 864, `arXiv:2511.08278v1`)**:
   Under $S < K_c$ and $|\mathcal{D}^{(t)}| > N - \Omega - K_c$, the intermediate simplification
   equating the $|\mathcal{X}| = R_r - S - 1$ expression to
   $\frac{N - S - |\mathcal{D}_1^{(t)}|}{N - |\mathcal{D}_1^{(t)}| - R_r + 1} -
   \frac{(S - |\mathcal{D}_2^{(t)}|)(R_r - S + 1)}{K_c(N - |\mathcal{D}_1^{(t)}| - R_r + 1)}$
   carries a sign slip in $(R_r - S + 1)$ versus $(R_r - S - 1)$. As a lower bound this weaker
   expression remains valid, while the sharp LP minimum uses $(R_r - S - 1)$
   (`minDownloadLP_eq_case2_of_lt`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2511_08278

/-! ### Combinatorial and affine averaging helpers -/

section Helpers

private lemma Kc_pos_real (p : RDCDSParams) : (0 : ℝ) < p.K_c := by
  exact_mod_cast p.Kc_pos

private lemma mul_choose_pred_eq :
    ∀ a k : ℕ, 1 ≤ k → k ≤ a → a * (a - 1).choose (k - 1) = a.choose k * k
  | 0, _, _, _ => by omega
  | _ + 1, 0, _, _ => by omega
  | _ + 1, 1, _, _ => by simp
  | a + 1, k + 2, _, hka => by
    have ih1 := mul_choose_pred_eq a (k + 1) (by omega) (by omega)
    rcases eq_or_lt_of_le (show k + 2 ≤ a + 1 from hka) with heq | hlt
    · have : k + 1 = a := by omega
      subst this; simp [Nat.choose_self]
    · have ih2 := mul_choose_pred_eq a (k + 2) (by omega) (by omega)
      have ha1 : a = (a - 1) + 1 := by omega
      have hsucc : a.choose (k + 1) = (a - 1).choose k + (a - 1).choose (k + 1) := by
        conv_lhs => rw [ha1]
        exact Nat.choose_succ_succ (a - 1) k
      rw [show k + 2 - 1 = k + 1 by rfl, Nat.add_sub_cancel]
      rw [show k + 1 - 1 = k by rfl] at ih1
      rw [show k + 2 - 1 = k + 1 by rfl] at ih2
      calc (a + 1) * a.choose (k + 1)
          = a * a.choose (k + 1) + a.choose (k + 1) := by rw [add_mul, one_mul]
        _ = a * (a - 1).choose k + a * (a - 1).choose (k + 1) + a.choose (k + 1) := by
              conv_lhs => arg 1; rw [hsucc, mul_add]
        _ = a.choose (k + 1) * (k + 1) + a.choose (k + 2) * (k + 2) + a.choose (k + 1) := by
              rw [ih1, ih2]
        _ = (a + 1).choose (k + 2) * (k + 2) := by rw [Nat.choose_succ_succ a (k + 1)]; ring

private lemma averaging_powersetCard {α : Type*} (A : Finset α)
    {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ A.card) (c : ℝ) (f : α → ℝ)
    (hbound : ∀ K ∈ A.powersetCard k, c ≤ ∑ n ∈ K, f n) :
    c * (A.card : ℝ) / (k : ℝ) ≤ ∑ n ∈ A, f n := by
  classical
  have hsum_le : (A.card.choose k : ℝ) * c ≤ ∑ K ∈ A.powersetCard k, ∑ n ∈ K, f n := by
    calc (A.card.choose k : ℝ) * c
        = ∑ _K ∈ A.powersetCard k, c := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ∑ K ∈ A.powersetCard k, ∑ n ∈ K, f n := Finset.sum_le_sum hbound
  have hdouble : (∑ K ∈ A.powersetCard k, ∑ n ∈ K, f n) =
      ((A.card - 1).choose (k - 1) : ℝ) * ∑ n ∈ A, f n := by
    have hite : ∀ K ∈ A.powersetCard k,
        (∑ n ∈ K, f n) = ∑ n ∈ A, (if n ∈ K then f n else 0) := fun K hK ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (Finset.mem_powersetCard.1 hK).1]
    rw [Finset.sum_congr rfl hite, Finset.sum_comm]
    have hinner : ∀ n ∈ A,
        (∑ K ∈ A.powersetCard k, (if n ∈ K then f n else 0)) =
          ((A.card - 1).choose (k - 1) : ℝ) * f n := fun n hnA ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_eq : ((A.powersetCard k).filter (fun K ↦ n ∈ K)).card =
          ((A.erase n).powersetCard (k - 1)).card := by
        refine Finset.card_bij (fun K _ ↦ K.erase n) ?_ ?_ ?_
        · intro K hK
          obtain ⟨hKsub, hKcard⟩ := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hK).1
          have hnK : n ∈ K := (Finset.mem_filter.1 hK).2
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase n hKsub, by rw [Finset.card_erase_of_mem hnK, hKcard]⟩
        · intro K₁ hK₁ K₂ hK₂ heq
          have hn₁ : n ∈ K₁ := (Finset.mem_filter.1 hK₁).2
          have hn₂ : n ∈ K₂ := (Finset.mem_filter.1 hK₂).2
          rw [← Finset.insert_erase hn₁, ← Finset.insert_erase hn₂, heq]
        · intro K' hK'
          obtain ⟨hK'sub, hK'card⟩ := Finset.mem_powersetCard.1 hK'
          have hnK' : n ∉ K' := fun hmem ↦ Finset.notMem_erase n A (hK'sub hmem)
          refine ⟨insert n K', Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
            Finset.mem_insert_self n K'⟩, Finset.erase_insert hnK'⟩
          · exact Finset.insert_subset_iff.2 ⟨hnA, hK'sub.trans (Finset.erase_subset n A)⟩
          · rw [Finset.card_insert_of_notMem hnK', hK'card, Nat.sub_add_cancel hk1]
      rw [hcard_eq, Finset.card_powersetCard, Finset.card_erase_of_mem hnA]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hbinom : (A.card : ℝ) * ((A.card - 1).choose (k - 1) : ℝ) =
      (A.card.choose k : ℝ) * (k : ℝ) := by
    exact_mod_cast mul_choose_pred_eq A.card k hk1 hka
  have hpos_ch : (0 : ℝ) < ((A.card - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hka 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hmul : ((A.card - 1).choose (k - 1) : ℝ) * (c * (A.card : ℝ)) ≤
      ((A.card - 1).choose (k - 1) : ℝ) * ((k : ℝ) * ∑ n ∈ A, f n) := by
    calc ((A.card - 1).choose (k - 1) : ℝ) * (c * (A.card : ℝ))
        = c * ((A.card : ℝ) * ((A.card - 1).choose (k - 1) : ℝ)) := by ring
      _ = (k : ℝ) * ((A.card.choose k : ℝ) * c) := by rw [hbinom]; ring
      _ ≤ (k : ℝ) * (((A.card - 1).choose (k - 1) : ℝ) * ∑ n ∈ A, f n) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans_eq hdouble) hk_pos.le
      _ = ((A.card - 1).choose (k - 1) : ℝ) * ((k : ℝ) * ∑ n ∈ A, f n) := by ring
  have hck : c * (A.card : ℝ) ≤ (∑ n ∈ A, f n) * (k : ℝ) := by
    rw [mul_comm (∑ n ∈ A, f n) (k : ℝ)]
    exact le_of_mul_le_mul_left hmul hpos_ch
  exact (div_le_iff₀ hk_pos).2 hck

private lemma affine_avg_comb {a k b Kc sumB total : ℝ} (hk_pos : 0 < k) (hKc_pos : 0 < Kc)
    (hka : k ≤ a) (hsumB_le : sumB ≤ b / Kc) (havg : (1 - sumB) * a / k + sumB ≤ total) :
    a / k - b * (a - k) / (Kc * k) ≤ total := by
  have hcoef_nonneg : 0 ≤ (a - k) / k := div_nonneg (sub_nonneg.2 hka) hk_pos.le
  have hdiff : a / k - ((a - k) / k) * sumB ≤ total := by
    have halg : a / k - ((a - k) / k) * sumB = (1 - sumB) * a / k + sumB := by field_simp; ring
    linarith
  have hmul : ((a - k) / k) * sumB ≤ ((a - k) / k) * (b / Kc) :=
    mul_le_mul_of_nonneg_left hsumB_le hcoef_nonneg
  have heq : ((a - k) / k) * (b / Kc) = b * (a - k) / (Kc * k) := by field_simp
  linarith

private lemma constrainedSet_card (p : RDCDSParams) :
    (Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S)).card = p.S := by
  let e : { n : Fin p.N // n.val < p.S } ≃ Fin p.S :=
    { toFun := fun n ↦ ⟨n.1.val, n.2⟩
      invFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt p.hS_le⟩, k.isLt⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [← Fintype.card_subtype]
  simpa [Fintype.card_fin] using Fintype.card_congr e

private lemma unconstrainedSet_card (p : RDCDSParams) :
    (Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val)).card = p.N - p.S := by
  let C := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S)
  let U := Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val)
  have hdisj : Disjoint C U :=
    Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ not_lt_of_ge h₂ h₁
  have hunion : C ∪ U = Finset.univ := by ext n; simp [C, U, lt_or_ge]
  have hsum : C.card + U.card = p.N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hC : C.card = p.S := constrainedSet_card p
  change (Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val)).card = p.N - p.S
  change C.card + (Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val)).card = p.N at hsum
  omega

private lemma filter_drop_card_add {p : RDCDSParams} (D_drop : Finset (Fin p.N)) :
    (D_drop.filter (fun n ↦ p.S ≤ n.val)).card +
      (D_drop.filter (fun n ↦ n.val < p.S)).card = D_drop.card := by
  simpa [not_le] using D_drop.card_filter_add_card_filter_not (fun n : Fin p.N ↦ p.S ≤ n.val)

private lemma filter_drop_unconstrained_le {p : RDCDSParams} (D_drop : Finset (Fin p.N)) :
    (D_drop.filter (fun n ↦ p.S ≤ n.val)).card ≤ p.N - p.S := by
  calc (D_drop.filter (fun n ↦ p.S ≤ n.val)).card
      ≤ (Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ D_drop))
    _ = p.N - p.S := unconstrainedSet_card p

private lemma filter_drop_constrained_le {p : RDCDSParams} (D_drop : Finset (Fin p.N)) :
    (D_drop.filter (fun n ↦ n.val < p.S)).card ≤ p.S := by
  calc (D_drop.filter (fun n ↦ n.val < p.S)).card
      ≤ (Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ D_drop))
    _ = p.S := constrainedSet_card p

private lemma drop_filter_partition {p : RDCDSParams} (D_drop : Finset (Fin p.N)) :
    let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
    let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
    let A := Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val) \ D₁
    let B := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S) \ D₂
    A.card = p.N - p.S - D₁.card ∧ B.card = p.S - D₂.card ∧
      Disjoint A B ∧ A ∪ B = Finset.univ \ D_drop := by
  intro D₁ D₂ A B
  have hD₁_sub : D₁ ⊆ Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val) :=
    Finset.filter_subset_filter _ (Finset.subset_univ D_drop)
  have hD₂_sub : D₂ ⊆ Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S) :=
    Finset.filter_subset_filter _ (Finset.subset_univ D_drop)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hD₁_sub, unconstrainedSet_card]
  · rw [Finset.card_sdiff_of_subset hD₂_sub, constrainedSet_card]
  · rw [Finset.disjoint_left]
    intro n hnA hnB
    have h1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hnA).1).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hnB).1).2
    omega
  · ext n
    simp only [A, B, D₁, D₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hnD : n ∈ D_drop <;> by_cases hnS : n.val < p.S <;>
      simp [hnD, hnS, le_of_not_gt, not_le_of_gt]

private lemma sumB_le_of_constrained {p : RDCDSParams} (D_drop : Finset (Fin p.N))
    (f : Fin p.N → ℝ) (hf : ∀ n, n.val < p.S → n ∉ D_drop → f n ≤ 1 / (p.K_c : ℝ)) :
    let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
    let B := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S) \ D₂
    ∑ n ∈ B, f n ≤ ((p.S : ℝ) - D₂.card) / p.K_c := by
  intro D₂ B
  have hBcard : B.card = p.S - D₂.card := (drop_filter_partition D_drop).2.1
  have hD₂_le_S : D₂.card ≤ p.S := filter_drop_constrained_le D_drop
  calc ∑ n ∈ B, f n ≤ ∑ _n ∈ B, (1 / (p.K_c : ℝ)) := Finset.sum_le_sum fun n hnB ↦ by
        have hnS : n.val < p.S := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hnB).1).2
        exact hf n hnS fun hmem ↦ (Finset.mem_sdiff.1 hnB).2 (Finset.mem_filter.2 ⟨hmem, hnS⟩)
    _ = ((p.S : ℝ) - D₂.card) / p.K_c := by
        rw [Finset.sum_const, nsmul_eq_mul, hBcard, Nat.cast_sub hD₂_le_S, mul_one_div]

private lemma minDownloadLP_ge_uniform_avg {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hdrop : D_drop.card ≤ p.N - p.R_r) (hp : p.S < p.R_r ∨ p.K_c ≤ p.R_r) :
    ((p.N : ℝ) - D_drop.card) / ((p.N : ℝ) - D_drop.card - p.omega) ≤ minDownloadLP p D_drop := by
  refine le_minDownloadLP hdrop hp fun d hd ↦ ?_
  rw [mem_feasibleDSet_iff] at hd
  let A := Finset.univ \ D_drop
  have hAcard : A.card = p.N - D_drop.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D_drop), Finset.card_univ, Fintype.card_fin]
  have hω_lt_Rr := p.omega_lt_Rr
  have hk1 : 1 ≤ A.card - p.omega := by rw [hAcard]; have := p.hRr_le; omega
  have hbound : ∀ K ∈ A.powersetCard (A.card - p.omega), 1 ≤ ∑ n ∈ K, d n := fun K hK ↦ by
    obtain ⟨hKsub, hKcard⟩ := Finset.mem_powersetCard.1 hK
    let 𝒳 := A \ K
    have hdisj : Disjoint 𝒳 D_drop := Finset.disjoint_of_subset_left Finset.sdiff_subset
      disjoint_sdiff_self_left
    have h𝒳card : 𝒳.card = p.omega := by rw [Finset.card_sdiff_of_subset hKsub, hKcard]; omega
    rw [← Finset.sdiff_sdiff_eq_self hKsub]
    exact hd.2.1 𝒳 hdisj h𝒳card
  have havg := averaging_powersetCard A hk1 (Nat.sub_le _ _) 1 d hbound
  rw [one_mul, hAcard] at havg
  have hcast1 : ((p.N - D_drop.card : ℕ) : ℝ) = (p.N : ℝ) - D_drop.card :=
    Nat.cast_sub (hdrop.trans (Nat.sub_le _ _))
  have hcast2 : ((p.N - D_drop.card - p.omega : ℕ) : ℝ) =
      (p.N : ℝ) - D_drop.card - p.omega := by
    have h1 : p.omega ≤ p.N - D_drop.card := by have := p.hRr_le; omega
    rw [Nat.cast_sub h1, hcast1]
  rwa [hcast1, hcast2] at havg

private lemma minUploadLP_ge_uniform_avg {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hDX : D_drop.card + X ≤ p.omega) (hlt : D_drop.card + X < p.R_r)
    (hp : p.S < p.R_r ∨ p.K_c ≤ p.R_r) :
    ((p.N : ℝ) - D_drop.card) / ((p.R_r : ℝ) - D_drop.card - X) ≤ minUploadLP p D_drop X := by
  refine le_minUploadLP hDX hp fun u hu ↦ ?_
  rw [mem_feasibleUSet_iff] at hu
  let A := Finset.univ \ D_drop
  have hAcard : A.card = p.N - D_drop.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D_drop), Finset.card_univ, Fintype.card_fin]
  let k := p.R_r - D_drop.card - X
  have hk1 : 1 ≤ k := by omega
  have hka : k ≤ A.card := by rw [hAcard]; have := p.hRr_le; omega
  have hbound : ∀ K ∈ A.powersetCard k, 1 ≤ ∑ n ∈ K, u n := fun K hK ↦ by
    obtain ⟨hKsub, hKcard⟩ := Finset.mem_powersetCard.1 hK
    have hAK : X ≤ (A \ K).card := by
      rw [Finset.card_sdiff_of_subset hKsub, hAcard, hKcard]
      have := p.hRr_le; omega
    obtain ⟨𝒳, h𝒳sub, h𝒳card⟩ := Finset.exists_subset_card_eq hAK
    let ℛ := K ∪ 𝒳
    have hdisjK𝒳 : Disjoint K 𝒳 := Finset.disjoint_of_subset_right h𝒳sub disjoint_sdiff_self_right
    have hℛsub : ℛ ⊆ A := Finset.union_subset hKsub (h𝒳sub.trans Finset.sdiff_subset)
    have hdisjℛ : Disjoint ℛ D_drop := Finset.disjoint_of_subset_left hℛsub
      disjoint_sdiff_self_left
    have hℛcard : ℛ.card = p.R_r - D_drop.card := by
      rw [Finset.card_union_of_disjoint hdisjK𝒳, hKcard, h𝒳card]; omega
    rw [← Finset.union_sdiff_cancel_right hdisjK𝒳]
    exact hu.2.1 ℛ 𝒳 hdisjℛ hℛcard Finset.subset_union_right h𝒳card
  have havg := averaging_powersetCard A hk1 hka 1 u hbound
  rw [one_mul, hAcard] at havg
  have hcast1 : ((p.N - D_drop.card : ℕ) : ℝ) = (p.N : ℝ) - D_drop.card :=
    Nat.cast_sub (by have := p.hRr_le; omega)
  have hcast2 : ((k : ℕ) : ℝ) = (p.R_r : ℝ) - D_drop.card - X := by
    have h1 : D_drop.card ≤ p.R_r := by omega
    rw [Nat.cast_sub (by omega : X ≤ p.R_r - D_drop.card), Nat.cast_sub h1]
  rwa [hcast1, hcast2] at havg

private lemma drop_filter_props {p : RDCDSParams} (D_drop D₁ D₂ : Finset (Fin p.N))
    (hD₁ : D₁ = D_drop.filter (fun n ↦ p.S ≤ n.val))
    (hD₂ : D₂ = D_drop.filter (fun n ↦ n.val < p.S)) :
    let A := Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val) \ D₁
    let B := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S) \ D₂
    A.card = p.N - p.S - D₁.card ∧ B.card = p.S - D₂.card ∧
      Disjoint A B ∧ A ∪ B = Finset.univ \ D_drop ∧
      D₁.card + D₂.card = D_drop.card ∧ D₁.card ≤ p.N - p.S ∧ D₂.card ≤ p.S ∧
      D₁.card ≤ D_drop.card := by
  subst hD₁ hD₂
  intro A B
  obtain ⟨h1, h2, h3, h4⟩ := drop_filter_partition D_drop
  exact ⟨h1, h2, h3, h4, filter_drop_card_add D_drop, filter_drop_unconstrained_le D_drop,
    filter_drop_constrained_le D_drop, Finset.card_le_card (Finset.filter_subset _ _)⟩

private lemma sum_unconstrained_const {p : RDCDSParams} (D_drop : Finset (Fin p.N))
    (f : Fin p.N → ℝ) (v : ℝ) (hf : ∀ n, n ∉ D_drop → ¬ n.val < p.S → f n = v) :
    let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
    let A := Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val) \ D₁
    ∑ n ∈ A, f n = ((p.N : ℝ) - p.S - D₁.card) * v := by
  intro D₁ A
  have hAcard : A.card = p.N - p.S - D₁.card := (drop_filter_partition D_drop).1
  have hD₁_le_NS : D₁.card ≤ p.N - p.S := filter_drop_unconstrained_le D_drop
  have hcongr : ∑ n ∈ A, f n = ∑ _n ∈ A, v := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnA := Finset.mem_sdiff.1 hn
    have hnotD : n ∉ D_drop := fun hmem ↦
      hnA.2 (Finset.mem_filter.2 ⟨hmem, (Finset.mem_filter.1 hnA.1).2⟩)
    exact hf n hnotD (not_lt_of_ge (Finset.mem_filter.1 hnA.1).2)
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hAcard, Nat.cast_sub hD₁_le_NS, Nat.cast_sub p.hS_le]

private lemma sum_constrained_const {p : RDCDSParams} (D_drop : Finset (Fin p.N))
    (f : Fin p.N → ℝ) (v : ℝ) (hf : ∀ n, n ∉ D_drop → n.val < p.S → f n = v) :
    let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
    let B := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S) \ D₂
    ∑ n ∈ B, f n = ((p.S : ℝ) - D₂.card) * v := by
  intro D₂ B
  have hBcard : B.card = p.S - D₂.card := (drop_filter_partition D_drop).2.1
  have hD₂_le_S : D₂.card ≤ p.S := filter_drop_constrained_le D_drop
  have hcongr : ∑ n ∈ B, f n = ∑ _n ∈ B, v := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnB := Finset.mem_sdiff.1 hn
    have hnS : n.val < p.S := (Finset.mem_filter.1 hnB.1).2
    have hnotD : n ∉ D_drop := fun hmem ↦ hnB.2 (Finset.mem_filter.2 ⟨hmem, hnS⟩)
    exact hf n hnotD hnS
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hBcard, Nat.cast_sub hD₂_le_S]

private lemma minDownloadLP_le_uniform {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hKc : p.K_c ≤ p.N - D_drop.card - p.omega) :
    minDownloadLP p D_drop ≤
      ((p.N : ℝ) - D_drop.card) / ((p.N : ℝ) - D_drop.card - p.omega) := by
  have hKc_pos_nat := p.Kc_pos
  have hN_sub : D_drop.card ≤ p.N := by omega
  have hω_sub : p.omega ≤ p.N - D_drop.card := by omega
  let den : ℝ := (p.N : ℝ) - D_drop.card - p.omega
  have hden_cast : ((p.N - D_drop.card - p.omega : ℕ) : ℝ) = den := by
    rw [Nat.cast_sub hω_sub, Nat.cast_sub hN_sub]
  have hden_pos : 0 < den := by
    rw [← hden_cast]
    exact_mod_cast (show 1 ≤ p.N - D_drop.card - p.omega by omega)
  let d : Fin p.N → ℝ := fun n ↦ if n ∈ D_drop then 0 else 1 / den
  have hd : d ∈ feasibleDSet p D_drop := by
    rw [mem_feasibleDSet_iff]
    refine ⟨fun n ↦ ?_, ?_, ?_⟩
    · dsimp [d]; split_ifs
      · exact le_rfl
      · exact div_nonneg zero_le_one hden_pos.le
    · intro 𝒳 hdisj h𝒳card
      have h𝒳sub : 𝒳 ⊆ Finset.univ \ D_drop :=
        Finset.subset_sdiff.2 ⟨Finset.subset_univ 𝒳, hdisj⟩
      have hKcard : ((Finset.univ \ D_drop) \ 𝒳).card = p.N - D_drop.card - p.omega := by
        rw [Finset.card_sdiff_of_subset h𝒳sub,
          Finset.card_sdiff_of_subset (Finset.subset_univ D_drop), Finset.card_univ,
          Fintype.card_fin, h𝒳card]
      have hsum : ∑ n ∈ (Finset.univ \ D_drop) \ 𝒳, d n =
          ∑ _n ∈ (Finset.univ \ D_drop) \ 𝒳, (1 / den) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnot : n ∉ D_drop := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hn).1).2
        simp [d, hnot]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, hKcard, hden_cast, mul_one_div_cancel hden_pos.ne']
    · intro n _ hndrop
      have hKc_le : (p.K_c : ℝ) ≤ den := by
        rw [← hden_cast]; exact_mod_cast hKc
      simpa [d, hndrop] using one_div_le_one_div_of_le (Kc_pos_real p) hKc_le
  have hle := minDownloadLP_le_of_mem hd
  have hsum : ∑ n ∈ Finset.univ \ D_drop, d n = ((p.N : ℝ) - D_drop.card) / den := by
    have hcongr : ∑ n ∈ Finset.univ \ D_drop, d n = ∑ _n ∈ Finset.univ \ D_drop, (1 / den) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnot : n ∉ D_drop := (Finset.mem_sdiff.1 hn).2
      simp [d, hnot]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ D_drop), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hN_sub, mul_one_div]
  exact hle.trans_eq hsum

private lemma minUploadLP_le_uniform {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hDX : D_drop.card + X ≤ p.omega) (hKc : D_drop.card + X + p.K_c ≤ p.R_r) :
    minUploadLP p D_drop X ≤ ((p.N : ℝ) - D_drop.card) / ((p.R_r : ℝ) - D_drop.card - X) := by
  have hKc_pos_nat := p.Kc_pos
  have hRrN := p.hRr_le
  have hω_lt := p.omega_lt_Rr
  have hD_le_Rr : D_drop.card ≤ p.R_r := by omega
  have hD_le_N : D_drop.card ≤ p.N := hD_le_Rr.trans hRrN
  have hX_sub : X ≤ p.R_r - D_drop.card := by omega
  let den : ℝ := (p.R_r : ℝ) - D_drop.card - X
  have hden_cast : ((p.R_r - D_drop.card - X : ℕ) : ℝ) = den := by
    rw [Nat.cast_sub hX_sub, Nat.cast_sub hD_le_Rr]
  have hden_pos : 0 < den := by
    rw [← hden_cast]
    exact_mod_cast (show 1 ≤ p.R_r - D_drop.card - X by omega)
  let u : Fin p.N → ℝ := fun n ↦ if n ∈ D_drop then 0 else 1 / den
  have hu : u ∈ feasibleUSet p D_drop X := by
    rw [mem_feasibleUSet_iff]
    refine ⟨fun n ↦ ?_, ?_, ?_⟩
    · dsimp [u]; split_ifs
      · exact le_rfl
      · exact div_nonneg zero_le_one hden_pos.le
    · intro ℛ 𝒳 hdisj hℛcard h𝒳sub h𝒳card
      have hKcard : (ℛ \ 𝒳).card = p.R_r - D_drop.card - X := by
        rw [Finset.card_sdiff_of_subset h𝒳sub, hℛcard, h𝒳card]
      have hsum : ∑ n ∈ ℛ \ 𝒳, u n = ∑ _n ∈ ℛ \ 𝒳, (1 / den) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnot : n ∉ D_drop := Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.1 hn).1
        simp [u, hnot]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, hKcard, hden_cast, mul_one_div_cancel hden_pos.ne']
    · intro n _ hndrop
      have hKc_le : (p.K_c : ℝ) ≤ den := by
        rw [← hden_cast]; exact_mod_cast (show p.K_c ≤ p.R_r - D_drop.card - X by omega)
      simpa [u, hndrop] using one_div_le_one_div_of_le (Kc_pos_real p) hKc_le
  have hle := minUploadLP_le_of_mem hu
  have hsum : ∑ n ∈ Finset.univ \ D_drop, u n = ((p.N : ℝ) - D_drop.card) / den := by
    have hcongr : ∑ n ∈ Finset.univ \ D_drop, u n = ∑ _n ∈ Finset.univ \ D_drop, (1 / den) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnot : n ∉ D_drop := (Finset.mem_sdiff.1 hn).2
      simp [u, hnot]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ D_drop), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hD_le_N, mul_one_div]
  exact hle.trans_eq hsum

end Helpers

/-! ### Heterogeneous download LP bounds (`S < K_c`) -/

section HeterogeneousDownloadLP

/-- **Download LP lower bound (Case 1, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`, and
`D_drop.card + p.omega + p.K_c ≤ p.N`, averaging over all `p.omega`-subsets of available servers
gives `(p.N - D_drop.card) / (p.N - D_drop.card - p.R_r + p.S + 1) ≤ minDownloadLP p D_drop`. -/
theorem minDownloadLP_ge_case1_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r)
    (hle : D_drop.card + p.omega + p.K_c ≤ p.N) :
    ((p.N : ℝ) - D_drop.card) / ((p.N : ℝ) - D_drop.card - p.R_r + p.S + 1) ≤
      minDownloadLP p D_drop := by
  have hω := p.omega_eq_of_lt hSKc
  have hdrop : D_drop.card ≤ p.N - p.R_r := by omega
  have h := minDownloadLP_ge_uniform_avg hdrop (Or.inl hSRr)
  have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.S - 1 := by
    rw [hω, Nat.cast_sub (by omega), Nat.cast_sub hSRr.le]; ring
  rw [hω_real] at h
  convert h using 2
  ring

/-- **Download LP achievability (Case 1, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`, and
`D_drop.card + p.omega + p.K_c ≤ p.N`, allocating `1 / (p.N - D_drop.card - p.R_r + p.S + 1)`
uniformly across available servers is feasible and achieves the Case 1 lower bound. -/
theorem minDownloadLP_le_case1_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r)
    (hle : D_drop.card + p.omega + p.K_c ≤ p.N) :
    minDownloadLP p D_drop ≤
      ((p.N : ℝ) - D_drop.card) / ((p.N : ℝ) - D_drop.card - p.R_r + p.S + 1) := by
  have hω := p.omega_eq_of_lt hSKc
  have hKc : p.K_c ≤ p.N - D_drop.card - p.omega := by omega
  have h := minDownloadLP_le_uniform hKc
  have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.S - 1 := by
    rw [hω, Nat.cast_sub (by omega), Nat.cast_sub hSRr.le]; ring
  rw [hω_real] at h
  convert h using 2
  ring

/-- **Exact download LP value (Case 1, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`, and
`D_drop.card + p.omega + p.K_c ≤ p.N`, `minDownloadLP p D_drop` equals
`(p.N - D_drop.card) / (p.N - D_drop.card - p.R_r + p.S + 1)`. -/
theorem minDownloadLP_eq_case1_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r)
    (hle : D_drop.card + p.omega + p.K_c ≤ p.N) :
    minDownloadLP p D_drop =
      ((p.N : ℝ) - D_drop.card) / ((p.N : ℝ) - D_drop.card - p.R_r + p.S + 1) :=
  le_antisymm (minDownloadLP_le_case1_of_lt hSKc hSRr hle)
    (minDownloadLP_ge_case1_of_lt hSKc hSRr hle)

/-- **Download LP lower bound (Case 2, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`,
`p.N < D_drop.card + p.omega + p.K_c`, and `D_drop.card ≤ p.N - p.R_r`, averaging over
unconstrained `p.omega`-subsets and bounding constrained servers by `1 / p.K_c` yields the sharp
lower bound matching the achievable download cost. -/
theorem minDownloadLP_ge_case2_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r)
    (hgt : p.N < D_drop.card + p.omega + p.K_c) (hle : D_drop.card ≤ p.N - p.R_r) :
    let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
    let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
    ((p.N : ℝ) - p.S - D₁.card) / ((p.N : ℝ) - D₁.card - p.R_r + 1) -
      ((p.S : ℝ) - D₂.card) * ((p.R_r : ℝ) - p.S - 1) /
        ((p.K_c : ℝ) * ((p.N : ℝ) - D₁.card - p.R_r + 1)) ≤ minDownloadLP p D_drop := by
  intro D₁ D₂
  have hω := p.omega_eq_of_lt hSKc
  refine le_minDownloadLP hle (Or.inl hSRr) fun d hd ↦ ?_
  rw [mem_feasibleDSet_iff] at hd
  let A := Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val) \ D₁
  let B := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S) \ D₂
  obtain ⟨hAcard, _, hdisjAB, hunionAB, hD_add, hD₁_le_NS, _, hD₁_le_drop⟩ :=
    drop_filter_props D_drop D₁ D₂ rfl rfl
  have hk1 : 1 ≤ A.card - p.omega := by rw [hAcard, hω]; have := p.hRr_le; omega
  let sumB := ∑ n ∈ B, d n
  have hbound : ∀ K ∈ A.powersetCard (A.card - p.omega), 1 - sumB ≤ ∑ n ∈ K, d n := fun K hK ↦ by
    obtain ⟨hKsub, hKcard⟩ := Finset.mem_powersetCard.1 hK
    let 𝒳 := A \ K
    have h𝒳sub_avail : 𝒳 ⊆ Finset.univ \ D_drop :=
      Finset.sdiff_subset.trans (hunionAB ▸ Finset.subset_union_left)
    have hdisj𝒳 : Disjoint 𝒳 D_drop := Finset.disjoint_of_subset_left h𝒳sub_avail
      disjoint_sdiff_self_left
    have h𝒳card : 𝒳.card = p.omega := by rw [Finset.card_sdiff_of_subset hKsub, hKcard]; omega
    have h1 := hd.2.1 𝒳 hdisj𝒳 h𝒳card
    have hsdiff : (Finset.univ \ D_drop) \ 𝒳 = K ∪ B := by
      rw [← hunionAB, Finset.union_sdiff_distrib, Finset.sdiff_sdiff_eq_self hKsub,
        Finset.sdiff_eq_self_iff_disjoint.2
          (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjAB).symm]
    rw [hsdiff, Finset.sum_union (Finset.disjoint_of_subset_left hKsub hdisjAB)] at h1
    linarith
  have havg := averaging_powersetCard A hk1 (Nat.sub_le _ _) (1 - sumB) d hbound
  have hcastA : (A.card : ℝ) = (p.N : ℝ) - p.S - D₁.card := by
    rw [hAcard, Nat.cast_sub hD₁_le_NS, Nat.cast_sub p.hS_le]
  have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.S - 1 := by
    rw [hω, Nat.cast_sub (by omega), Nat.cast_sub hSRr.le]; ring
  have hcastk : ((A.card - p.omega : ℕ) : ℝ) = (p.N : ℝ) - D₁.card - p.R_r + 1 := by
    have hsub : p.omega ≤ A.card := by rw [hAcard, hω]; have := p.hRr_le; omega
    rw [Nat.cast_sub hsub, hcastA, hω_real]; ring
  rw [hcastA, hcastk] at havg
  have hk_pos : (0 : ℝ) < (p.N : ℝ) - D₁.card - p.R_r + 1 := by
    rw [← hcastk]; exact_mod_cast hk1
  have hsumB_le : sumB ≤ ((p.S : ℝ) - D₂.card) / p.K_c :=
    sumB_le_of_constrained D_drop d hd.2.2
  have htot : (1 - sumB) * ((p.N : ℝ) - p.S - D₁.card) / ((p.N : ℝ) - D₁.card - p.R_r + 1) +
      sumB ≤ ∑ n ∈ Finset.univ \ D_drop, d n := by
    rw [← hunionAB, Finset.sum_union hdisjAB]; linarith
  have hka : (p.N : ℝ) - D₁.card - p.R_r + 1 ≤ (p.N : ℝ) - p.S - D₁.card := by
    have hSRr_real : (p.S : ℝ) + 1 ≤ p.R_r := by exact_mod_cast hSRr
    linarith
  have hcomb := affine_avg_comb hk_pos (Kc_pos_real p) hka hsumB_le htot
  let J₁ : ℕ := D_drop.card + p.omega + p.K_c - p.N
  have hJ₁_real : (J₁ : ℝ) = (D_drop.card : ℝ) + p.omega + p.K_c - p.N := by
    dsimp [J₁]; rw [Nat.cast_sub hgt.le]; push_cast; rfl
  have hD_real : (D_drop.card : ℝ) = (D₁.card : ℝ) + D₂.card := by exact_mod_cast hD_add.symm
  have hKc_ne : (p.K_c : ℝ) ≠ 0 := (Kc_pos_real p).ne'
  have hk_ne : (p.N : ℝ) - D₁.card - p.R_r + 1 ≠ 0 := hk_pos.ne'
  have hJ₁_step : ((p.S : ℝ) - D₂.card) / p.K_c +
      ((p.N : ℝ) - p.S - D₁.card) *
        (1 / p.K_c + (J₁ : ℝ) / ((p.K_c : ℝ) * ((p.N : ℝ) - D₁.card - p.R_r + 1))) ≤
      ∑ n ∈ Finset.univ \ D_drop, d n := by
    have heq : ((p.S : ℝ) - D₂.card) / p.K_c +
        ((p.N : ℝ) - p.S - D₁.card) *
          (1 / p.K_c + (J₁ : ℝ) / ((p.K_c : ℝ) * ((p.N : ℝ) - D₁.card - p.R_r + 1))) =
        ((p.N : ℝ) - p.S - D₁.card) / ((p.N : ℝ) - D₁.card - p.R_r + 1) -
          ((p.S : ℝ) - D₂.card) * (((p.N : ℝ) - p.S - D₁.card) -
            ((p.N : ℝ) - D₁.card - p.R_r + 1)) /
            ((p.K_c : ℝ) * ((p.N : ℝ) - D₁.card - p.R_r + 1)) := by
      rw [hJ₁_real, hD_real, hω_real]; field_simp; ring
    exact heq.trans_le hcomb
  convert hJ₁_step using 1
  rw [hJ₁_real, hD_real, hω_real]; field_simp; ring

/-- **Download LP achievability (Case 2, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`,
`p.N < D_drop.card + p.omega + p.K_c`, and `D_drop.card ≤ p.N - p.R_r`, assigning `1 / p.K_c` to
constrained available servers and `1 / p.K_c + J₁ / (p.K_c * (p.N - D₁.card - p.R_r + 1))`
(where `J₁ = D_drop.card + p.omega + p.K_c - p.N`) to unconstrained available servers is feasible
and achieves the Case 2 lower bound. -/
theorem minDownloadLP_le_case2_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r)
    (hgt : p.N < D_drop.card + p.omega + p.K_c) (hle : D_drop.card ≤ p.N - p.R_r) :
    let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
    let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
    minDownloadLP p D_drop ≤
      ((p.N : ℝ) - p.S - D₁.card) / ((p.N : ℝ) - D₁.card - p.R_r + 1) -
        ((p.S : ℝ) - D₂.card) * ((p.R_r : ℝ) - p.S - 1) /
          ((p.K_c : ℝ) * ((p.N : ℝ) - D₁.card - p.R_r + 1)) := by
  intro D₁ D₂
  have hω := p.omega_eq_of_lt hSKc
  obtain ⟨_, hBcard, hdisjAB, hunionAB, hD_add, _, hD₂_le_S, hD₁_le_drop⟩ :=
    drop_filter_props D_drop D₁ D₂ rfl rfl
  have hRrN := p.hRr_le
  have hD_le_N : D_drop.card ≤ p.N := by omega
  let k : ℕ := p.N - D₁.card - p.R_r + 1
  have hk_def : k = p.N - D₁.card - p.R_r + 1 := rfl
  have hk1 : 1 ≤ k := by omega
  have hk_real : (k : ℝ) = (p.N : ℝ) - D₁.card - p.R_r + 1 := by
    have h1 : D₁.card ≤ p.N := by omega
    have h2 : p.R_r ≤ p.N - D₁.card := by omega
    rw [hk_def, Nat.cast_add, Nat.cast_sub h2, Nat.cast_sub h1]; norm_num
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let J₁ : ℕ := D_drop.card + p.omega + p.K_c - p.N
  have hJ₁_real : (J₁ : ℝ) = (D_drop.card : ℝ) + p.omega + p.K_c - p.N := by
    dsimp [J₁]; rw [Nat.cast_sub hgt.le]; push_cast; rfl
  have hKc_pos : (0 : ℝ) < p.K_c := Kc_pos_real p
  let v_con : ℝ := 1 / (p.K_c : ℝ)
  let v_unc : ℝ := 1 / (p.K_c : ℝ) + (J₁ : ℝ) / ((p.K_c : ℝ) * (k : ℝ))
  let d : Fin p.N → ℝ := fun n ↦ if n ∈ D_drop then 0 else if n.val < p.S then v_con else v_unc
  have hd : d ∈ feasibleDSet p D_drop := by
    rw [mem_feasibleDSet_iff]
    refine ⟨fun n ↦ ?_, ?_, ?_⟩
    · dsimp [d, v_con, v_unc]; split_ifs <;> positivity
    · intro 𝒳 hdisj h𝒳card
      let A' := (Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val) \ D₁) \ 𝒳
      let B' := (Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S) \ D₂) \ 𝒳
      have hdisjA'B' : Disjoint A' B' :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisjAB)
      have hunionA'B' : (Finset.univ \ D_drop) \ 𝒳 = A' ∪ B' := by
        rw [← hunionAB, Finset.union_sdiff_distrib]
      have h𝒳sub : 𝒳 ⊆ Finset.univ \ D_drop :=
        Finset.subset_sdiff.2 ⟨Finset.subset_univ 𝒳, hdisj⟩
      have hAB'_card : A'.card + B'.card = p.N - D_drop.card - p.omega := by
        rw [← Finset.card_union_of_disjoint hdisjA'B', ← hunionA'B',
          Finset.card_sdiff_of_subset h𝒳sub,
          Finset.card_sdiff_of_subset (Finset.subset_univ D_drop), Finset.card_univ,
          Fintype.card_fin, h𝒳card]
      have hB'_le : B'.card ≤ p.S - D₂.card :=
        (Finset.card_le_card Finset.sdiff_subset).trans_eq hBcard
      have hk_le_A' : (k : ℝ) ≤ (A'.card : ℝ) := by
        exact_mod_cast (show k ≤ A'.card by omega)
      have hAB'_real : (A'.card : ℝ) + (B'.card : ℝ) = (p.N : ℝ) - D_drop.card - p.omega := by
        have hsub : p.omega ≤ p.N - D_drop.card := by omega
        have hcast : ((A'.card + B'.card : ℕ) : ℝ) =
            ((p.N - D_drop.card - p.omega : ℕ) : ℝ) := by exact_mod_cast hAB'_card
        rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_sub hD_le_N] at hcast
        exact hcast
      have hsumA' : ∑ n ∈ A', d n = (A'.card : ℝ) * v_unc := by
        have hcongr : ∑ n ∈ A', d n = ∑ _n ∈ A', v_unc := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnA := Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hn).1
          have hnotD : n ∉ D_drop := fun hmem ↦
            hnA.2 (Finset.mem_filter.2 ⟨hmem, (Finset.mem_filter.1 hnA.1).2⟩)
          have hnotS : ¬ n.val < p.S := not_lt_of_ge (Finset.mem_filter.1 hnA.1).2
          simp [d, hnotD, hnotS]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hsumB' : ∑ n ∈ B', d n = (B'.card : ℝ) * v_con := by
        have hcongr : ∑ n ∈ B', d n = ∑ _n ∈ B', v_con := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnB := Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hn).1
          have hnS : n.val < p.S := (Finset.mem_filter.1 hnB.1).2
          have hnotD : n ∉ D_drop := fun hmem ↦ hnB.2 (Finset.mem_filter.2 ⟨hmem, hnS⟩)
          simp [d, hnotD, hnS]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hunionA'B', Finset.sum_union hdisjA'B', hsumA', hsumB']
      have hJ₁_div_nonneg : 0 ≤ (J₁ : ℝ) / ((p.K_c : ℝ) * (k : ℝ)) := by positivity
      calc (1 : ℝ)
          = (((p.N : ℝ) - D_drop.card - p.omega) + (J₁ : ℝ)) / (p.K_c : ℝ) := by
              rw [hJ₁_real]; field_simp; ring
        _ = ((A'.card : ℝ) + (B'.card : ℝ)) * (1 / (p.K_c : ℝ)) +
              (k : ℝ) * ((J₁ : ℝ) / ((p.K_c : ℝ) * (k : ℝ))) := by
              rw [hAB'_real]; field_simp
        _ ≤ ((A'.card : ℝ) + (B'.card : ℝ)) * (1 / (p.K_c : ℝ)) +
              (A'.card : ℝ) * ((J₁ : ℝ) / ((p.K_c : ℝ) * (k : ℝ))) := by
              gcongr
        _ = (A'.card : ℝ) * v_unc + (B'.card : ℝ) * v_con := by
              dsimp [v_unc, v_con]; ring
    · intro n hnS hndrop
      simp [d, hndrop, hnS, v_con]
  have hle_sum := minDownloadLP_le_of_mem hd
  have hsumA := sum_unconstrained_const D_drop d v_unc fun n hnotD hnotS ↦ by simp [d, hnotD, hnotS]
  have hsumB := sum_constrained_const D_drop d v_con fun n hnotD hnS ↦ by simp [d, hnotD, hnS]
  have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.S - 1 := by
    rw [hω, Nat.cast_sub (by omega), Nat.cast_sub hSRr.le]; ring
  have hD_real : (D_drop.card : ℝ) = (D₁.card : ℝ) + D₂.card := by exact_mod_cast hD_add.symm
  have htot_eq : ∑ n ∈ Finset.univ \ D_drop, d n =
      ((p.N : ℝ) - p.S - D₁.card) / ((p.N : ℝ) - D₁.card - p.R_r + 1) -
        ((p.S : ℝ) - D₂.card) * ((p.R_r : ℝ) - p.S - 1) /
          ((p.K_c : ℝ) * ((p.N : ℝ) - D₁.card - p.R_r + 1)) := by
    rw [← hunionAB, Finset.sum_union hdisjAB, hsumA, hsumB]
    dsimp [v_unc, v_con]
    rw [hJ₁_real, hD_real, hω_real, hk_real]
    have hKc_ne : (p.K_c : ℝ) ≠ 0 := hKc_pos.ne'
    have hden_ne : (p.N : ℝ) - D₁.card - p.R_r + 1 ≠ 0 := by rw [← hk_real]; exact hk_pos.ne'
    field_simp
    ring
  exact hle_sum.trans_eq htot_eq

/-- **Exact download LP value (Case 2, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`,
`p.N < D_drop.card + p.omega + p.K_c`, and `D_drop.card ≤ p.N - p.R_r`, `minDownloadLP p D_drop`
equals the Case 2 closed-form expression. -/
theorem minDownloadLP_eq_case2_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r)
    (hgt : p.N < D_drop.card + p.omega + p.K_c) (hle : D_drop.card ≤ p.N - p.R_r) :
    let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
    let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
    minDownloadLP p D_drop =
      ((p.N : ℝ) - p.S - D₁.card) / ((p.N : ℝ) - D₁.card - p.R_r + 1) -
        ((p.S : ℝ) - D₂.card) * ((p.R_r : ℝ) - p.S - 1) /
          ((p.K_c : ℝ) * ((p.N : ℝ) - D₁.card - p.R_r + 1)) :=
  le_antisymm (minDownloadLP_le_case2_of_lt hSKc hSRr hgt hle)
    (minDownloadLP_ge_case2_of_lt hSKc hSRr hgt hle)

end HeterogeneousDownloadLP

/-! ### Heterogeneous upload LP bounds (`S < K_c`) -/

section HeterogeneousUploadLP

/-- **Upload LP lower bound (Case 1, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`, and
`D_drop.card + X + p.K_c ≤ p.R_r`, averaging over all `(p.R_r - D_drop.card - X)`-subsets of
available servers yields `(p.N - D_drop.card) / (p.R_r - D_drop.card - X) ≤ minUploadLP p D_drop X`.
-/
theorem minUploadLP_ge_case1_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r) (hle : D_drop.card + X + p.K_c ≤ p.R_r) :
    ((p.N : ℝ) - D_drop.card) / ((p.R_r : ℝ) - D_drop.card - X) ≤ minUploadLP p D_drop X := by
  have hω := p.omega_eq_of_lt hSKc
  have hKc := p.hKc
  exact minUploadLP_ge_uniform_avg (by omega) (by omega) (Or.inl hSRr)

/-- **Upload LP achievability (Case 1, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`, and
`D_drop.card + X + p.K_c ≤ p.R_r`, allocating `1 / (p.R_r - D_drop.card - X)` uniformly across
available servers is feasible and achieves the Case 1 lower bound. -/
theorem minUploadLP_le_case1_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r) (hle : D_drop.card + X + p.K_c ≤ p.R_r) :
    minUploadLP p D_drop X ≤ ((p.N : ℝ) - D_drop.card) / ((p.R_r : ℝ) - D_drop.card - X) := by
  have hω := p.omega_eq_of_lt hSKc
  exact minUploadLP_le_uniform (by omega) hle

/-- **Exact upload LP value (Case 1, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`, and
`D_drop.card + X + p.K_c ≤ p.R_r`, `minUploadLP p D_drop X` equals
`(p.N - D_drop.card) / (p.R_r - D_drop.card - X)`. -/
theorem minUploadLP_eq_case1_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r) (hle : D_drop.card + X + p.K_c ≤ p.R_r) :
    minUploadLP p D_drop X = ((p.N : ℝ) - D_drop.card) / ((p.R_r : ℝ) - D_drop.card - X) :=
  le_antisymm (minUploadLP_le_case1_of_lt hSKc hSRr hle)
    (minUploadLP_ge_case1_of_lt hSKc hSRr hle)

/-- **Upload LP lower bound (Case 2, `S < K_c`, repaired numerator)**: when `p.S < p.K_c`,
`p.S < p.R_r`, `p.R_r < D_drop.card + X + p.K_c`, and `D_drop.card + X ≤ p.omega`, averaging over
unconstrained subsets and bounding constrained servers by `1 / p.K_c` gives the sharp bound with
numerator `(p.S - D₂.card) * (p.N - p.R_r + X)` matching the achievable upload cost. -/
theorem minUploadLP_ge_case2_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r)
    (hgt : p.R_r < D_drop.card + X + p.K_c) (hle : D_drop.card + X ≤ p.omega) :
    let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
    let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
    ((p.N : ℝ) - p.S - D₁.card) / ((p.R_r : ℝ) - p.S - D₁.card - X) -
      ((p.S : ℝ) - D₂.card) * ((p.N : ℝ) - p.R_r + X) /
        ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - D₁.card - X)) ≤ minUploadLP p D_drop X := by
  intro D₁ D₂
  have hω := p.omega_eq_of_lt hSKc
  refine le_minUploadLP hle (Or.inl hSRr) fun u hu ↦ ?_
  rw [mem_feasibleUSet_iff] at hu
  let A := Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.val) \ D₁
  let B := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S) \ D₂
  obtain ⟨hAcard, hBcard, hdisjAB, hunionAB, hD_add, hD₁_le_NS, hD₂_le_S, _⟩ :=
    drop_filter_props D_drop D₁ D₂ rfl rfl
  have hRrN := p.hRr_le
  have hSN := p.hS_le
  let k := p.R_r - p.S - D₁.card - X
  have hk_def : k = p.R_r - p.S - D₁.card - X := rfl
  have hk1 : 1 ≤ k := by omega
  have hka : k ≤ A.card := by rw [hAcard]; omega
  let sumB := ∑ n ∈ B, u n
  have hbound : ∀ K ∈ A.powersetCard k, 1 - sumB ≤ ∑ n ∈ K, u n := fun K hK ↦ by
    obtain ⟨hKsub, hKcard⟩ := Finset.mem_powersetCard.1 hK
    have hAK : X ≤ (A \ K).card := by
      rw [Finset.card_sdiff_of_subset hKsub, hAcard, hKcard]
      omega
    obtain ⟨𝒳, h𝒳sub, h𝒳card⟩ := Finset.exists_subset_card_eq hAK
    let ℛ := B ∪ K ∪ 𝒳
    have hdisjBK : Disjoint B K := Finset.disjoint_of_subset_right hKsub hdisjAB.symm
    have hdisjB𝒳 : Disjoint B 𝒳 :=
      Finset.disjoint_of_subset_right (h𝒳sub.trans Finset.sdiff_subset) hdisjAB.symm
    have hdisjK𝒳 : Disjoint K 𝒳 := Finset.disjoint_of_subset_right h𝒳sub disjoint_sdiff_self_right
    have hdisjBK_𝒳 : Disjoint (B ∪ K) 𝒳 := Finset.disjoint_union_left.2 ⟨hdisjB𝒳, hdisjK𝒳⟩
    have hℛsub : ℛ ⊆ Finset.univ \ D_drop := by
      rw [← hunionAB]
      exact Finset.union_subset (Finset.union_subset Finset.subset_union_right
        (hKsub.trans Finset.subset_union_left))
        (h𝒳sub.trans (Finset.sdiff_subset.trans Finset.subset_union_left))
    have hdisjℛ : Disjoint ℛ D_drop := Finset.disjoint_of_subset_left hℛsub
      disjoint_sdiff_self_left
    have hℛcard : ℛ.card = p.R_r - D_drop.card := by
      rw [Finset.card_union_of_disjoint hdisjBK_𝒳, Finset.card_union_of_disjoint hdisjBK,
        hBcard, hKcard, h𝒳card]
      omega
    have h1 := hu.2.1 ℛ 𝒳 hdisjℛ hℛcard Finset.subset_union_right h𝒳card
    rw [Finset.union_sdiff_cancel_right hdisjBK_𝒳, Finset.sum_union hdisjBK] at h1
    linarith
  have havg := averaging_powersetCard A hk1 hka (1 - sumB) u hbound
  have hcastA : (A.card : ℝ) = (p.N : ℝ) - p.S - D₁.card := by
    rw [hAcard, Nat.cast_sub hD₁_le_NS, Nat.cast_sub p.hS_le]
  have hcastk : (k : ℝ) = (p.R_r : ℝ) - p.S - D₁.card - X := by
    have h1 : p.S ≤ p.R_r := hSRr.le
    have h2 : D₁.card ≤ p.R_r - p.S := by omega
    have h3 : X ≤ p.R_r - p.S - D₁.card := by omega
    rw [hk_def, Nat.cast_sub h3, Nat.cast_sub h2, Nat.cast_sub h1]
  rw [hcastA, hcastk] at havg
  have hk_pos : (0 : ℝ) < (p.R_r : ℝ) - p.S - D₁.card - X := by
    rw [← hcastk]; exact_mod_cast hk1
  have hsumB_le : sumB ≤ ((p.S : ℝ) - D₂.card) / p.K_c :=
    sumB_le_of_constrained D_drop u hu.2.2
  have htot : (1 - sumB) * ((p.N : ℝ) - p.S - D₁.card) / ((p.R_r : ℝ) - p.S - D₁.card - X) +
      sumB ≤ ∑ n ∈ Finset.univ \ D_drop, u n := by
    rw [← hunionAB, Finset.sum_union hdisjAB]; linarith
  have hka_real : (p.R_r : ℝ) - p.S - D₁.card - X ≤ (p.N : ℝ) - p.S - D₁.card := by
    have hRrN_real : (p.R_r : ℝ) ≤ p.N := by exact_mod_cast p.hRr_le
    linarith [show (0 : ℝ) ≤ X from Nat.cast_nonneg X]
  have hcomb := affine_avg_comb hk_pos (Kc_pos_real p) hka_real hsumB_le htot
  let P_act : ℕ := D_drop.card + X + p.K_c - p.R_r
  have hP_real : (P_act : ℝ) = (D_drop.card : ℝ) + X + p.K_c - p.R_r := by
    dsimp [P_act]; rw [Nat.cast_sub hgt.le]; push_cast; rfl
  have hD_real : (D_drop.card : ℝ) = (D₁.card : ℝ) + D₂.card := by exact_mod_cast hD_add.symm
  have hKc_ne : (p.K_c : ℝ) ≠ 0 := (Kc_pos_real p).ne'
  have hk_ne : (p.R_r : ℝ) - p.S - D₁.card - X ≠ 0 := hk_pos.ne'
  have hP_step : ((p.S : ℝ) - D₂.card) / p.K_c +
      ((p.N : ℝ) - p.S - D₁.card) *
        (1 / p.K_c + (P_act : ℝ) / ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - D₁.card - X))) ≤
      ∑ n ∈ Finset.univ \ D_drop, u n := by
    have heq : ((p.S : ℝ) - D₂.card) / p.K_c +
        ((p.N : ℝ) - p.S - D₁.card) *
          (1 / p.K_c + (P_act : ℝ) / ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - D₁.card - X))) =
        ((p.N : ℝ) - p.S - D₁.card) / ((p.R_r : ℝ) - p.S - D₁.card - X) -
          ((p.S : ℝ) - D₂.card) * (((p.N : ℝ) - p.S - D₁.card) -
            ((p.R_r : ℝ) - p.S - D₁.card - X)) /
            ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - D₁.card - X)) := by
      rw [hP_real, hD_real]; field_simp; ring
    exact heq.trans_le hcomb
  convert hP_step using 1
  rw [hP_real, hD_real]; field_simp; ring

/-- **Upload LP achievability (Case 2, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`,
`p.R_r < D_drop.card + X + p.K_c`, and `D_drop.card + X ≤ p.omega`, assigning `1 / p.K_c` to
constrained available servers and `1 / p.K_c + P_act / (p.K_c * (p.R_r - p.S - D₁.card - X))`
(where `P_act = D_drop.card + X + p.K_c - p.R_r`) to unconstrained available servers is feasible
and achieves the repaired Case 2 lower bound. -/
theorem minUploadLP_le_case2_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r)
    (hgt : p.R_r < D_drop.card + X + p.K_c) (hle : D_drop.card + X ≤ p.omega) :
    let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
    let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
    minUploadLP p D_drop X ≤
      ((p.N : ℝ) - p.S - D₁.card) / ((p.R_r : ℝ) - p.S - D₁.card - X) -
        ((p.S : ℝ) - D₂.card) * ((p.N : ℝ) - p.R_r + X) /
          ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - D₁.card - X)) := by
  intro D₁ D₂
  have hω := p.omega_eq_of_lt hSKc
  let B := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S) \ D₂
  obtain ⟨_, hBcard, hdisjAB, hunionAB, hD_add, _, hD₂_le_S, _⟩ :=
    drop_filter_props D_drop D₁ D₂ rfl rfl
  let k : ℕ := p.R_r - p.S - D₁.card - X
  have hk_def : k = p.R_r - p.S - D₁.card - X := rfl
  have hk1 : 1 ≤ k := by omega
  have hk_real : (k : ℝ) = (p.R_r : ℝ) - p.S - D₁.card - X := by
    have h1 : p.S ≤ p.R_r := hSRr.le
    have h2 : D₁.card ≤ p.R_r - p.S := by omega
    have h3 : X ≤ p.R_r - p.S - D₁.card := by omega
    rw [hk_def, Nat.cast_sub h3, Nat.cast_sub h2, Nat.cast_sub h1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let P_act : ℕ := D_drop.card + X + p.K_c - p.R_r
  have hP_real : (P_act : ℝ) = (D_drop.card : ℝ) + X + p.K_c - p.R_r := by
    dsimp [P_act]; rw [Nat.cast_sub hgt.le]; push_cast; rfl
  have hKc_pos : (0 : ℝ) < p.K_c := Kc_pos_real p
  let v_con : ℝ := 1 / (p.K_c : ℝ)
  let v_unc : ℝ := 1 / (p.K_c : ℝ) + (P_act : ℝ) / ((p.K_c : ℝ) * (k : ℝ))
  let u : Fin p.N → ℝ := fun n ↦ if n ∈ D_drop then 0 else if n.val < p.S then v_con else v_unc
  have hu : u ∈ feasibleUSet p D_drop X := by
    rw [mem_feasibleUSet_iff]
    refine ⟨fun n ↦ ?_, ?_, ?_⟩
    · dsimp [u, v_con, v_unc]; split_ifs <;> positivity
    · intro ℛ 𝒳 hdisj hℛcard h𝒳sub h𝒳card
      let S_rem := ℛ \ 𝒳
      let S_unc := S_rem.filter (fun n ↦ ¬ n.val < p.S)
      let S_con := S_rem.filter (fun n ↦ n.val < p.S)
      have hdisj_sc : Disjoint S_unc S_con :=
        Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ h₁ h₂
      have hunion_sc : S_unc ∪ S_con = S_rem := by
        ext n; simp only [S_unc, S_con, Finset.mem_union, Finset.mem_filter]; tauto
      have hrem_card : S_rem.card = p.R_r - D_drop.card - X := by
        rw [Finset.card_sdiff_of_subset h𝒳sub, hℛcard, h𝒳card]
      have hsc_add : S_unc.card + S_con.card = p.R_r - D_drop.card - X := by
        rw [← Finset.card_union_of_disjoint hdisj_sc, hunion_sc, hrem_card]
      have hS_con_sub : S_con ⊆ B := fun n hn ↦ by
        have hn_rem := (Finset.mem_filter.1 hn).1
        have hnS := (Finset.mem_filter.1 hn).2
        have hnotD : n ∉ D_drop := Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.1 hn_rem).1
        exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ n, hnS⟩,
          fun hmem ↦ hnotD (Finset.mem_filter.1 hmem).1⟩
      have hS_con_le : S_con.card ≤ p.S - D₂.card :=
        (Finset.card_le_card hS_con_sub).trans_eq hBcard
      have hk_le_unc : (k : ℝ) ≤ (S_unc.card : ℝ) := by
        exact_mod_cast (show k ≤ S_unc.card by omega)
      have hsc_real : (S_unc.card : ℝ) + (S_con.card : ℝ) = (p.R_r : ℝ) - D_drop.card - X := by
        have h1 : D_drop.card ≤ p.R_r := by omega
        have h2 : X ≤ p.R_r - D_drop.card := by omega
        have hcast : ((S_unc.card + S_con.card : ℕ) : ℝ) =
            ((p.R_r - D_drop.card - X : ℕ) : ℝ) := by exact_mod_cast hsc_add
        rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_sub h1] at hcast
        exact hcast
      have hsum_unc : ∑ n ∈ S_unc, u n = (S_unc.card : ℝ) * v_unc := by
        have hcongr : ∑ n ∈ S_unc, u n = ∑ _n ∈ S_unc, v_unc := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn_rem := (Finset.mem_filter.1 hn).1
          have hnotS := (Finset.mem_filter.1 hn).2
          have hnotD : n ∉ D_drop := Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.1 hn_rem).1
          simp [u, hnotD, hnotS]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hsum_con : ∑ n ∈ S_con, u n = (S_con.card : ℝ) * v_con := by
        have hcongr : ∑ n ∈ S_con, u n = ∑ _n ∈ S_con, v_con := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn_rem := (Finset.mem_filter.1 hn).1
          have hnS := (Finset.mem_filter.1 hn).2
          have hnotD : n ∉ D_drop := Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.1 hn_rem).1
          simp [u, hnotD, hnS]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      change 1 ≤ ∑ n ∈ S_rem, u n
      rw [← hunion_sc, Finset.sum_union hdisj_sc, hsum_unc, hsum_con]
      have hP_div_nonneg : 0 ≤ (P_act : ℝ) / ((p.K_c : ℝ) * (k : ℝ)) := by positivity
      calc (1 : ℝ)
          = (((p.R_r : ℝ) - D_drop.card - X) + (P_act : ℝ)) / (p.K_c : ℝ) := by
              rw [hP_real]; field_simp; ring
        _ = ((S_unc.card : ℝ) + (S_con.card : ℝ)) * (1 / (p.K_c : ℝ)) +
              (k : ℝ) * ((P_act : ℝ) / ((p.K_c : ℝ) * (k : ℝ))) := by
              rw [hsc_real]; field_simp
        _ ≤ ((S_unc.card : ℝ) + (S_con.card : ℝ)) * (1 / (p.K_c : ℝ)) +
              (S_unc.card : ℝ) * ((P_act : ℝ) / ((p.K_c : ℝ) * (k : ℝ))) := by
              gcongr
        _ = (S_unc.card : ℝ) * v_unc + (S_con.card : ℝ) * v_con := by
              dsimp [v_unc, v_con]; ring
    · intro n hnS hndrop
      simp [u, hndrop, hnS, v_con]
  have hle_sum := minUploadLP_le_of_mem hu
  have hsumA := sum_unconstrained_const D_drop u v_unc fun n hnotD hnotS ↦ by simp [u, hnotD, hnotS]
  have hsumB := sum_constrained_const D_drop u v_con fun n hnotD hnS ↦ by simp [u, hnotD, hnS]
  have hD_real : (D_drop.card : ℝ) = (D₁.card : ℝ) + D₂.card := by exact_mod_cast hD_add.symm
  have htot_eq : ∑ n ∈ Finset.univ \ D_drop, u n =
      ((p.N : ℝ) - p.S - D₁.card) / ((p.R_r : ℝ) - p.S - D₁.card - X) -
        ((p.S : ℝ) - D₂.card) * ((p.N : ℝ) - p.R_r + X) /
          ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - D₁.card - X)) := by
    rw [← hunionAB, Finset.sum_union hdisjAB, hsumA, hsumB]
    dsimp [v_unc, v_con]
    rw [hP_real, hD_real, hk_real]
    have hKc_ne : (p.K_c : ℝ) ≠ 0 := hKc_pos.ne'
    have hden_ne : (p.R_r : ℝ) - p.S - D₁.card - X ≠ 0 := by rw [← hk_real]; exact hk_pos.ne'
    field_simp
    ring
  exact hle_sum.trans_eq htot_eq

/-- **Exact upload LP value (Case 2, `S < K_c`)**: when `p.S < p.K_c`, `p.S < p.R_r`,
`p.R_r < D_drop.card + X + p.K_c`, and `D_drop.card + X ≤ p.omega`, `minUploadLP p D_drop X`
equals the repaired Case 2 closed-form expression. -/
theorem minUploadLP_eq_case2_of_lt {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hSKc : p.S < p.K_c) (hSRr : p.S < p.R_r)
    (hgt : p.R_r < D_drop.card + X + p.K_c) (hle : D_drop.card + X ≤ p.omega) :
    let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
    let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
    minUploadLP p D_drop X =
      ((p.N : ℝ) - p.S - D₁.card) / ((p.R_r : ℝ) - p.S - D₁.card - X) -
        ((p.S : ℝ) - D₂.card) * ((p.N : ℝ) - p.R_r + X) /
          ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - D₁.card - X)) :=
  le_antisymm (minUploadLP_le_case2_of_lt hSKc hSRr hgt hle)
    (minUploadLP_ge_case2_of_lt hSKc hSRr hgt hle)

end HeterogeneousUploadLP

/-! ### Homogeneous regime LP bounds (`K_c ≤ S`) -/

section HomogeneousLP

/-- **Homogeneous download LP lower bound (`K_c ≤ S`)**: when `p.K_c ≤ p.S`, `p.K_c ≤ p.R_r`, and
`D_drop.card ≤ p.N - p.R_r`, averaging gives
`(p.N - D_drop.card) / (p.N - p.R_r + p.K_c - D_drop.card) ≤ minDownloadLP p D_drop`. -/
theorem minDownloadLP_ge_of_ge {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hKcS : p.K_c ≤ p.S) (hKcRr : p.K_c ≤ p.R_r) (hdrop : D_drop.card ≤ p.N - p.R_r) :
    ((p.N : ℝ) - D_drop.card) / ((p.N : ℝ) - p.R_r + p.K_c - D_drop.card) ≤
      minDownloadLP p D_drop := by
  have hω := p.omega_eq_of_ge hKcS
  have h := minDownloadLP_ge_uniform_avg hdrop (Or.inr hKcRr)
  have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.K_c := by rw [hω, Nat.cast_sub hKcRr]
  rw [hω_real] at h
  convert h using 2
  ring

/-- **Homogeneous download LP achievability (`K_c ≤ S`)**: when `p.K_c ≤ p.S`, `p.K_c ≤ p.R_r`,
and `D_drop.card ≤ p.N - p.R_r`, uniform allocation `1 / (p.N - p.R_r + p.K_c - D_drop.card)`
across available servers is feasible and achieves the homogeneous lower bound. -/
theorem minDownloadLP_le_of_ge {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hKcS : p.K_c ≤ p.S) (hKcRr : p.K_c ≤ p.R_r) (hdrop : D_drop.card ≤ p.N - p.R_r) :
    minDownloadLP p D_drop ≤
      ((p.N : ℝ) - D_drop.card) / ((p.N : ℝ) - p.R_r + p.K_c - D_drop.card) := by
  have hω := p.omega_eq_of_ge hKcS
  have hRrN := p.hRr_le
  have hKc : p.K_c ≤ p.N - D_drop.card - p.omega := by omega
  have h := minDownloadLP_le_uniform hKc
  have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.K_c := by rw [hω, Nat.cast_sub hKcRr]
  rw [hω_real] at h
  convert h using 2
  ring

/-- **Exact homogeneous download LP value (`K_c ≤ S`)**: when `p.K_c ≤ p.S`, `p.K_c ≤ p.R_r`, and
`D_drop.card ≤ p.N - p.R_r`, `minDownloadLP p D_drop` equals
`(p.N - D_drop.card) / (p.N - p.R_r + p.K_c - D_drop.card)`. -/
theorem minDownloadLP_eq_of_ge {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hKcS : p.K_c ≤ p.S) (hKcRr : p.K_c ≤ p.R_r) (hdrop : D_drop.card ≤ p.N - p.R_r) :
    minDownloadLP p D_drop =
      ((p.N : ℝ) - D_drop.card) / ((p.N : ℝ) - p.R_r + p.K_c - D_drop.card) :=
  le_antisymm (minDownloadLP_le_of_ge hKcS hKcRr hdrop)
    (minDownloadLP_ge_of_ge hKcS hKcRr hdrop)

/-- **Homogeneous upload LP lower bound (`K_c ≤ S`)**: when `p.K_c ≤ p.S`, `p.K_c ≤ p.R_r`, and
`D_drop.card + X ≤ p.omega`, averaging gives
`(p.N - D_drop.card) / (p.R_r - D_drop.card - X) ≤ minUploadLP p D_drop X`. -/
theorem minUploadLP_ge_of_ge {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hKcS : p.K_c ≤ p.S) (hKcRr : p.K_c ≤ p.R_r) (hDX : D_drop.card + X ≤ p.omega) :
    ((p.N : ℝ) - D_drop.card) / ((p.R_r : ℝ) - D_drop.card - X) ≤ minUploadLP p D_drop X := by
  have hω := p.omega_eq_of_ge hKcS
  have hKc := p.hKc
  exact minUploadLP_ge_uniform_avg hDX (by omega) (Or.inr hKcRr)

/-- **Homogeneous upload LP achievability (`K_c ≤ S`)**: when `p.K_c ≤ p.S`, `p.K_c ≤ p.R_r`,
and `D_drop.card + X ≤ p.omega`, uniform allocation `1 / (p.R_r - D_drop.card - X)` across
available servers is feasible and achieves the homogeneous lower bound. -/
theorem minUploadLP_le_of_ge {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hKcS : p.K_c ≤ p.S) (hKcRr : p.K_c ≤ p.R_r) (hDX : D_drop.card + X ≤ p.omega) :
    minUploadLP p D_drop X ≤ ((p.N : ℝ) - D_drop.card) / ((p.R_r : ℝ) - D_drop.card - X) := by
  have hω := p.omega_eq_of_ge hKcS
  exact minUploadLP_le_uniform hDX (by omega)

/-- **Exact homogeneous upload LP value (`K_c ≤ S`)**: when `p.K_c ≤ p.S`, `p.K_c ≤ p.R_r`, and
`D_drop.card + X ≤ p.omega`, `minUploadLP p D_drop X` equals
`(p.N - D_drop.card) / (p.R_r - D_drop.card - X)`. -/
theorem minUploadLP_eq_of_ge {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hKcS : p.K_c ≤ p.S) (hKcRr : p.K_c ≤ p.R_r) (hDX : D_drop.card + X ≤ p.omega) :
    minUploadLP p D_drop X = ((p.N : ℝ) - D_drop.card) / ((p.R_r : ℝ) - D_drop.card - X) :=
  le_antisymm (minUploadLP_le_of_ge hKcS hKcRr hDX)
    (minUploadLP_ge_of_ge hKcS hKcRr hDX)

end HomogeneousLP

/-! ### Source erratum counterexample -/

section ErratumWitness

/-- **Counterexample to the un-repaired Case 2 upload LP formula**: for parameters
`(N, K_c, R_r, S, L) = (4, 3, 3, 1, 1)` with `D_drop = ∅` and `X = 1` (satisfying `S < K_c`,
`S < R_r`, and `R_r - K_c < |D_drop| + X ≤ Ω`), there is a feasible upload vector achieving
objective `7 / 3`, so `minUploadLP p ∅ 1 ≤ 7 / 3 < 8 / 3`, whereas the un-repaired expression
using `X` instead of `N - R_r + X` evaluates to `8 / 3`. -/
theorem erratum_uploadLP_case2_counterexample :
    ∃ (p : RDCDSParams) (D_drop : Finset (Fin p.N)) (X : ℕ),
      p.S < p.K_c ∧ p.S < p.R_r ∧ p.R_r - p.K_c < D_drop.card + X ∧
      D_drop.card + X ≤ p.omega ∧
      let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
      let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
      minUploadLP p D_drop X <
        ((p.N : ℝ) - p.S - D₁.card) / ((p.R_r : ℝ) - p.S - D₁.card - X) -
          ((p.S : ℝ) - D₂.card) * (X : ℝ) /
            ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - D₁.card - X)) := by
  let p : RDCDSParams := ⟨4, 3, 3, 1, 1, by omega, by omega, by omega, by omega, by omega⟩
  have hω : (∅ : Finset (Fin p.N)).card + 1 ≤ p.omega := by
    rw [RDCDSParams.omega_def]; decide
  refine ⟨p, ∅, 1, by decide, by decide, by decide, hω, ?_⟩
  dsimp only
  have hle := minUploadLP_le_case2_of_lt (p := p) (D_drop := ∅) (X := 1)
    (by decide) (by decide) (by decide) hω
  dsimp only at hle
  have hD₁ : ((∅ : Finset (Fin p.N)).filter (fun n ↦ p.S ≤ n.val)).card = 0 := by simp
  have hD₂ : ((∅ : Finset (Fin p.N)).filter (fun n ↦ n.val < p.S)).card = 0 := by simp
  rw [hD₁, hD₂] at hle ⊢
  have hlhs : ((p.N : ℝ) - p.S - (0 : ℕ)) / ((p.R_r : ℝ) - p.S - (0 : ℕ) - (1 : ℕ)) -
      ((p.S : ℝ) - (0 : ℕ)) * ((p.N : ℝ) - p.R_r + (1 : ℕ)) /
        ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - (0 : ℕ) - (1 : ℕ))) = 7 / 3 := by
    simp [p]; norm_num
  have hrhs : ((p.N : ℝ) - p.S - (0 : ℕ)) / ((p.R_r : ℝ) - p.S - (0 : ℕ) - (1 : ℕ)) -
      ((p.S : ℝ) - (0 : ℕ)) * ((1 : ℕ) : ℝ) /
        ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - (0 : ℕ) - (1 : ℕ))) = 8 / 3 := by
    simp [p]; norm_num
  rw [hlhs] at hle
  rw [hrhs]
  linarith

/-- **Counterexample to the Case 2 download LP sign slip**: for
`(N, K_c, R_r, S, L) = (7, 6, 5, 2, 36)` with `D_drop = {2}` (motivating example), substituting
`R_r - S + 1` in place of `R_r - S - 1` evaluates to `4 / 3`, strictly below the exact LP value
`minDownloadLP p D_drop = 5 / 3`. -/
theorem erratum_downloadLP_case2_sign_counterexample :
    ∃ (p : RDCDSParams) (D_drop : Finset (Fin p.N)),
      p.S < p.K_c ∧ p.S < p.R_r ∧ p.N < D_drop.card + p.omega + p.K_c ∧
      D_drop.card ≤ p.N - p.R_r ∧
      let D₁ := D_drop.filter (fun n ↦ p.S ≤ n.val)
      let D₂ := D_drop.filter (fun n ↦ n.val < p.S)
      ((p.N : ℝ) - p.S - D₁.card) / ((p.N : ℝ) - D₁.card - p.R_r + 1) -
          ((p.S : ℝ) - D₂.card) * ((p.R_r : ℝ) - p.S + 1) /
            ((p.K_c : ℝ) * ((p.N : ℝ) - D₁.card - p.R_r + 1)) <
        minDownloadLP p D_drop := by
  let p : RDCDSParams := ⟨7, 6, 5, 2, 36, by decide, by decide, by decide, by decide, by decide⟩
  let D_drop : Finset (Fin p.N) := {⟨2, by decide⟩}
  have hω : p.omega = 2 := by rw [RDCDSParams.omega_def]; decide
  have hgt : p.N < D_drop.card + p.omega + p.K_c := by rw [hω]; decide
  have hdrop : D_drop.card ≤ p.N - p.R_r := by decide
  refine ⟨p, D_drop, by decide, by decide, hgt, hdrop, ?_⟩
  dsimp only
  rw [minDownloadLP_eq_case2_of_lt (by decide) (by decide) hgt hdrop]
  have hD₁ : (D_drop.filter (fun n ↦ p.S ≤ n.val)).card = 1 := by decide
  have hD₂ : (D_drop.filter (fun n ↦ n.val < p.S)).card = 0 := by decide
  rw [hD₁, hD₂]
  simp only [p]
  norm_num

end ErratumWitness

end Papers.arxiv_2511_08278

end
