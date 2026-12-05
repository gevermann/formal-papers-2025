module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleams Barra, "A Unified Approach to Total
   Vertex Irregularity Strength", arXiv:2506.17922, https://arxiv.org/abs/2506.17922. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17922.Defs

import Mathlib.Tactic.FinCases

/-!
# Total Vertex Irregularity Strength of Helm Graphs

Formalizes Theorem 3.5 of Aleams Barra, *A Unified Approach to Total Vertex Irregularity Strength*
(`arXiv:2506.17922`), establishing $\mathrm{tvs}(H_n) = \lceil (n + 1) / 2 \rceil$ for all
$n \ge 3$ in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_helmGraph_three`:
  $\mathrm{tvs}(H_3) = 2$.
- `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_helmGraph_four`:
  $\mathrm{tvs}(H_4) = 3$.
- `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_helmGraph`:
  $\mathrm{tvs}(H_n) = \lceil (n + 1) / 2 \rceil$ for all `3 ≤ n`.
- `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_helmGraph_nat`:
  natural-number ceiling division form $\mathrm{tvs}(H_n) = (n + 2) / 2$ for all `3 ≤ n`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex`, Section 3.3
(lines 473–515):
- Lower bound $\mathrm{tvs}(H_n) \ge \lceil (n + 1) / 2 \rceil$ from the $n$ pendant vertices of
  degree $1$ (`ceil_card_add_div_le_of_degree_eq`).
- Explicit $\{1, 2\}$-irregular total labeling of $H_3$.
- Unified $\{1, s\}$-edge labeling with $s = (n + 2) / 2$ for $n \ge 4$, assigning $1$ to $s$
  pendant edges and $s$ to all remaining $3n - s$ edges, extended via
  `exists_labeling_of_bucket_cover_erase_center` over the four non-central weight buckets
  $V_1, V_s, V_{3s+1}, V_{4s}$ together with center label $s$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2506_17922

/-! ### 1. Pendant Lower Bound and `{1, s}`-Edge Labeling of `helmGraph n` -/

private lemma helmGraph_lower_bound (n : ℕ) :
    ⌈((n + 1 : ℚ) / 2)⌉₊ ≤ totalVertexIrregularityStrength (helmGraph n) := by
  let S : Finset (HelmVertex n) := Finset.univ.image Sum.inr
  have hcard : #S = n := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ v ∈ S, (helmGraph n).degree v = 1 := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact degree_helmGraph_pendant n i
  have hlb := ceil_card_add_div_le_of_degree_eq hdeg
  rwa [hcard, show ((n : ℚ) + (1 : ℕ) : ℚ) / ((1 : ℕ) + 1) = (n + 1 : ℚ) / 2 by push_cast; ring]
    at hlb

private lemma helmGraph_lower_bound_nat (n : ℕ) :
    (n + 2) / 2 ≤ totalVertexIrregularityStrength (helmGraph n) := by
  have hlb := helmGraph_lower_bound n
  have hcast : ((n + 1 : ℕ) : ℚ) / (2 : ℕ) = (n + 1 : ℚ) / 2 := by push_cast; rfl
  rw [← hcast, ceil_div_nat_eq (n + 1) 2 (by decide)] at hlb
  rwa [show n + 1 + 2 - 1 = n + 2 from rfl] at hlb

private def helmEdge (n s : ℕ) : HelmVertex n → HelmVertex n → ℕ
  | .inl (some i), .inr _ => if i.val < s then 1 else s
  | .inr i, .inl (some _) => if i.val < s then 1 else s
  | _, _ => s

private lemma helmEdge_symm (n s : ℕ) (u v : HelmVertex n) (huv : (helmGraph n).Adj u v) :
    helmEdge n s u v = helmEdge n s v u := by
  rcases u with (_ | i) | i <;> rcases v with (_ | j) | j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [helmGraph_adj_inl_some_inr] at huv
    subst huv
    rfl
  · rfl
  · rw [helmGraph_adj_inr_inl_some] at huv
    subst huv
    rfl
  · rfl

private lemma isOneSEdgeLabeling_helmEdge (n s : ℕ) :
    IsOneSEdgeLabeling s (mkEdgeLabeling (helmEdge n s) (helmEdge_symm n s)) := by
  rw [isOneSEdgeLabeling_mkEdgeLabeling_iff]
  intro u v _
  rcases u with (_ | i) | i <;> rcases v with (_ | j) | j <;> dsimp [helmEdge] <;>
    (try split_ifs) <;> simp

private lemma weightedDegree_helmEdge_center (n s : ℕ) :
    (mkEdgeLabeling (helmEdge n s) (helmEdge_symm n s)).weightedDegree (Sum.inl none) = n * s := by
  rw [weightedDegree_mkEdgeLabeling, neighborFinset_helmGraph_center,
    Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj (Sum.inl.inj h))]
  simp [helmEdge]

private lemma weightedDegree_helmEdge_inr (n s : ℕ) (i : Fin n) :
    (mkEdgeLabeling (helmEdge n s) (helmEdge_symm n s)).weightedDegree (Sum.inr i) =
      if i.val < s then 1 else s := by
  rw [weightedDegree_mkEdgeLabeling, neighborFinset_helmGraph_pendant, Finset.sum_singleton]
  rfl

private lemma weightedDegree_helmEdge_rim {n : ℕ} (hn : 3 ≤ n) (s : ℕ) (i : Fin n) :
    (mkEdgeLabeling (helmEdge n s) (helmEdge_symm n s)).weightedDegree (Sum.inl (some i)) =
      if i.val < s then 3 * s + 1 else 4 * s := by
  have _ : NeZero n := ⟨by omega⟩
  rw [weightedDegree_mkEdgeLabeling, sum_neighborFinset_helmGraph_rim hn i]
  dsimp [helmEdge]
  split_ifs <;> omega

/-! ### 2. Explicit Labeling for `H_3` -/

private def helm3Vert : HelmVertex 3 → ℕ
  | .inl none => 1
  | .inl (some 0) => 1
  | .inl (some 1) => 2
  | .inl (some 2) => 2
  | .inr 0 => 1
  | .inr 1 => 2
  | .inr 2 => 2

private def helm3Labeling : TotalLabeling (helmGraph 3) ℕ :=
  mkTotalLabeling helm3Vert (helmEdge 3 2) (helmEdge_symm 3 2)

private lemma isTotalKLabeling_helm3Labeling : IsTotalKLabeling 2 helm3Labeling := by
  dsimp [helm3Labeling]
  rw [isTotalKLabeling_mkTotalLabeling_iff]
  refine ⟨by decide, fun v ↦ ?_, fun u v _ ↦ ?_⟩
  · rcases v with (_ | i) | i
    · decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
  · rcases u with (_ | i) | i <;> rcases v with (_ | j) | j <;> dsimp [helmEdge] <;>
      (try split_ifs) <;> decide

private lemma vertexWeight_helm3Labeling_center :
    vertexWeight helm3Labeling (Sum.inl none) = 7 := by
  rw [helm3Labeling, vertexWeight_apply, edgeVertexSum_def, mkTotalLabeling_edgeLabel,
    mkTotalLabeling_vertLabel, weightedDegree_helmEdge_center]
  decide

private lemma vertexWeight_helm3Labeling_rim (i : Fin 3) :
    vertexWeight helm3Labeling (Sum.inl (some i)) = 8 + i.val := by
  rw [helm3Labeling, vertexWeight_apply, edgeVertexSum_def, mkTotalLabeling_edgeLabel,
    mkTotalLabeling_vertLabel, weightedDegree_helmEdge_rim (by decide : 3 ≤ 3) 2 i]
  fin_cases i <;> decide

private lemma vertexWeight_helm3Labeling_inr (i : Fin 3) :
    vertexWeight helm3Labeling (Sum.inr i) = 2 + i.val := by
  rw [helm3Labeling, vertexWeight_apply, edgeVertexSum_def, mkTotalLabeling_edgeLabel,
    mkTotalLabeling_vertLabel, weightedDegree_helmEdge_inr]
  fin_cases i <;> decide

private lemma isTotalVertexIrregularLabeling_helm3Labeling :
    IsTotalVertexIrregularLabeling 2 helm3Labeling := by
  refine ⟨isTotalKLabeling_helm3Labeling, fun u v huv ↦ ?_⟩
  rcases u with (_ | i) | i <;> rcases v with (_ | j) | j <;>
    simp only [vertexWeight_helm3Labeling_center, vertexWeight_helm3Labeling_rim,
      vertexWeight_helm3Labeling_inr] at huv
  · rfl
  · omega
  · omega
  · omega
  · exact congrArg (fun k ↦ Sum.inl (some k)) (Fin.ext (by omega))
  · have := j.isLt; omega
  · omega
  · have := i.isLt; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- Exact total vertex irregularity strength of the helm graph $H_3$: $\mathrm{tvs}(H_3) = 2$. -/
theorem totalVertexIrregularityStrength_helmGraph_three :
    totalVertexIrregularityStrength (helmGraph 3) = 2 :=
  totalVertexIrregularityStrength_eq_of_le_of_labeling
    (helmGraph_lower_bound_nat 3) isTotalVertexIrregularLabeling_helm3Labeling

/-! ### 3. Unified Four-Bucket Upper Bound (`4 ≤ n`) and Theorem 3.5 -/

private lemma card_filter_lt_fin (n s : ℕ) (hs : s ≤ n) :
    #(Finset.univ.filter (fun i : Fin n ↦ i.val < s)) = s := by
  refine (Finset.card_bij
    (fun (x : Fin s) _ ↦ (⟨x.val, lt_of_lt_of_le x.isLt hs⟩ : Fin n))
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩)
    (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab))
    (fun j hj ↦ by
      have hj' : j.val < s := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, hj'⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans
    (by simp)

private lemma card_filter_ge_fin (n s : ℕ) (hs : s ≤ n) :
    #(Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val)) = n - s := by
  have heq : Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val) =
      Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < s) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n ↦ i.val < s)
  rw [Finset.card_univ, Fintype.card_fin, card_filter_lt_fin n s hs, ← heq] at hpart
  omega

private lemma helmGraph_upper_bound_four_le {n : ℕ} (hn : 4 ≤ n) :
    totalVertexIrregularityStrength (helmGraph n) ≤ (n + 2) / 2 := by
  set s := (n + 2) / 2
  have hs3 : 3 ≤ s := by dsimp [s]; omega
  have hs_le : 2 * s ≤ n + 2 := Nat.mul_div_le (n + 2) 2
  have hs_ge : n + 1 ≤ 2 * s := by
    have hdiv := Nat.div_add_mod (n + 2) 2
    have hmod : (n + 2) % 2 < 2 := Nat.mod_lt _ (by decide)
    change 2 * s + (n + 2) % 2 = n + 2 at hdiv
    omega
  have hsn : s ≤ n := by omega
  let ω := mkEdgeLabeling (helmEdge n s) (helmEdge_symm n s)
  have hω : IsOneSEdgeLabeling s ω := isOneSEdgeLabeling_helmEdge n s
  let B : Fin 4 → Finset (HelmVertex n)
    | 0 => (Finset.univ.filter fun i : Fin n ↦ i.val < s).image Sum.inr
    | 1 => (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val).image Sum.inr
    | 2 => (Finset.univ.filter fun i : Fin n ↦ i.val < s).image (fun i ↦ Sum.inl (some i))
    | 3 => (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val).image (fun i ↦ Sum.inl (some i))
  let c : Fin 4 → ℕ
    | 0 => 1
    | 1 => s
    | 2 => 3 * s + 1
    | 3 => 4 * s
  let a : Fin 4 → ℕ
    | 0 => 1
    | 1 => 2
    | 2 => 1
    | 3 => 2
  have hinj_rim : Function.Injective (fun i : Fin n ↦ (Sum.inl (some i) : HelmVertex n)) :=
    fun _ _ h ↦ Option.some.inj (Sum.inl.inj h)
  have hB0 : #(B 0) = s := by
    dsimp [B]
    rw [Finset.card_image_of_injective _ Sum.inr_injective, card_filter_lt_fin n s hsn]
  have hB1 : #(B 1) = n - s := by
    dsimp [B]
    rw [Finset.card_image_of_injective _ Sum.inr_injective, card_filter_ge_fin n s hsn]
  have hB2 : #(B 2) = s := by
    dsimp [B]
    rw [Finset.card_image_of_injective _ hinj_rim, card_filter_lt_fin n s hsn]
  have hB3 : #(B 3) = n - s := by
    dsimp [B]
    rw [Finset.card_image_of_injective _ hinj_rim, card_filter_ge_fin n s hsn]
  have hx_notMem : ∀ k : Fin 4, Sum.inl none ∉ B k := by
    intro k hk
    fin_cases k <;> simp [B] at hk
  have hcover : ∀ v : HelmVertex n, v ≠ Sum.inl none → ∃ k : Fin 4, v ∈ B k := by
    intro v hv
    rcases v with (_ | i) | i
    · exact False.elim (hv rfl)
    · by_cases hi : i.val < s
      · exact ⟨2, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
      · exact ⟨3, Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩⟩
    · by_cases hi : i.val < s
      · exact ⟨0, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
      · exact ⟨1, Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩⟩
  have hdisj : ∀ j k : Fin 4, j ≠ k → Disjoint (B j) (B k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro v hvj hvk
    fin_cases j <;> fin_cases k <;> (try exact absurd rfl hjk) <;>
      (simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hvj hvk;
       obtain ⟨i, hi, rfl⟩ := hvj; obtain ⟨i', hi', h⟩ := hvk;
       first
       | exact absurd h Sum.inr_ne_inl
       | exact absurd h Sum.inl_ne_inr
       | (have hii' : i' = i := by first | exact Sum.inr.inj h | exact hinj_rim h
          subst hii'; omega))
  have hsum : ∀ k : Fin 4, ∀ v ∈ B k, ω.weightedDegree v = c k := by
    intro k v hv
    fin_cases k <;>
      (simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv;
       obtain ⟨i, hi, rfl⟩ := hv)
    · rw [weightedDegree_helmEdge_inr]; simp [hi, c]
    · rw [weightedDegree_helmEdge_inr]
      have hnot : ¬ i.val < s := by omega
      simp [hnot, c]
    · rw [weightedDegree_helmEdge_rim (by omega)]; simp [hi, c]
    · rw [weightedDegree_helmEdge_rim (by omega)]
      have hnot : ¬ i.val < s := by omega
      simp [hnot, c]
  have hbounds : ∀ k : Fin 4, (B k).Nonempty → 1 ≤ a k ∧ a k + #(B k) - 1 ≤ s := by
    intro k _
    fin_cases k <;> dsimp [a]
    · rw [hB0]; omega
    · rw [hB1]; omega
    · rw [hB2]; omega
    · rw [hB3]; omega
  have hchain : ∀ j k : Fin 4, j < k → (B j).Nonempty → (B k).Nonempty →
      c j + a j + #(B j) ≤ c k + a k := by
    intro j k hjk _ _
    fin_cases j <;> fin_cases k <;> simp at hjk <;> dsimp [c, a] <;>
      (try rw [hB0]) <;> (try rw [hB1]) <;> (try rw [hB2]) <;> omega
  have hlt_center : 3 * s + n + 1 < n * s + s := by
    rcases eq_or_lt_of_le hn with rfl | hn5
    · norm_num [s]
    · have h6s : 6 * s ≤ n * s + s := by
        calc 6 * s = 5 * s + s := by omega
          _ ≤ n * s + s := Nat.add_le_add_right (Nat.mul_le_mul_right s hn5) s
      omega
  have hx_gt : ∀ k : Fin 4, (B k).Nonempty →
      c k + a k + #(B k) - 1 < ω.weightedDegree (Sum.inl none) + s := by
    intro k _
    rw [weightedDegree_helmEdge_center]
    fin_cases k <;> dsimp [c, a]
    · rw [hB0]; omega
    · rw [hB1]; omega
    · rw [hB2]; omega
    · rw [hB3]; omega
  obtain ⟨lam, _, hlam⟩ := exists_labeling_of_bucket_cover_erase_center
    (G := helmGraph n) (by omega) ω hω B c a (Sum.inl none) s ⟨by omega, le_rfl⟩
    hx_notMem hcover hdisj hsum hbounds (disjoint_bucket_Icc_of_lt_chain B c a hchain) hx_gt
  exact totalVertexIrregularityStrength_le_of_labeling hlam

/-- Natural-number ceiling division form of the total vertex irregularity strength of the helm
graph $H_n$ for `3 ≤ n`: $\mathrm{tvs}(H_n) = (n + 2) / 2$. -/
theorem totalVertexIrregularityStrength_helmGraph_nat {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (helmGraph n) = (n + 2) / 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact totalVertexIrregularityStrength_helmGraph_three
  · exact le_antisymm (helmGraph_upper_bound_four_le hn4) (helmGraph_lower_bound_nat n)

/-- Exact total vertex irregularity strength of the helm graph $H_4$: $\mathrm{tvs}(H_4) = 3$. -/
theorem totalVertexIrregularityStrength_helmGraph_four :
    totalVertexIrregularityStrength (helmGraph 4) = 3 :=
  totalVertexIrregularityStrength_helmGraph_nat (n := 4) (by decide)

/-- Exact total vertex irregularity strength of the helm graph $H_n$ for `3 ≤ n`:
$\mathrm{tvs}(H_n) = \lceil (n + 1) / 2 \rceil$. -/
theorem totalVertexIrregularityStrength_helmGraph {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (helmGraph n) = ⌈((n + 1 : ℚ) / 2)⌉₊ := by
  rw [totalVertexIrregularityStrength_helmGraph_nat hn]
  have hcast : ((n + 1 : ℕ) : ℚ) / (2 : ℕ) = (n + 1 : ℚ) / 2 := by push_cast; rfl
  rw [← hcast, ceil_div_nat_eq (n + 1) 2 (by decide)]
  rfl

end Papers.arxiv_2506_17922
