module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_07923.Basic
public import Papers.arxiv_2507_07923.RealQuantization
public import Papers.arxiv_2507_07923.HarmonicInfinite
public import Papers.arxiv_2507_07923.HarmonicInfiniteTail
public import Papers.arxiv_2507_07923.HarmonicInfiniteCluster
public import Papers.arxiv_2507_07923.HarmonicInfiniteOpt

/-!
# Dyadic Harmonic Distribution: Universal Constrained `n`-Means Core (`§5.2`)

This module formalizes the universal constrained `n`-point classification and exact error formula
for Section 5.2 of Tamrakar, Bimpong, Katiyar, Pandit, and Roychowdhury
(`arXiv:2507.07923v2`) on `harmTriSet`:

1. **Canonical constrained optimal sets (`n ≥ 1`)**: `harmTriSet1`, `harmTriSet2`, their membership,
   exact cardinalities (`harmTriSet1_card`, `harmTriSet2_card`), distinctness for `n ≥ 3`, and
   canonical pullback images (`canonRealSet`).
2. **Exact constrained quantization error (`n ≥ 1`)**: `harmTriErr`, `harmTri_error_eq_base_add`,
   `harmTri_error_all`, `harmTri_error_strictAnti`, and `harmTriErr_eq_base_add`.
3. **Universal classification (`n ≥ 2`)**: `isConstrainedOptimalSet_harmTri_iff_of_ge2`.

User-facing propositions and errata counterexamples live in
`Papers.arxiv_2507_07923.HarmonicInfiniteResults`.
-/

open MeasureTheory Filter Topology Set

@[expose] public section

namespace Papers.arxiv_2507_07923

/-- Lower bound `1 / 2 < log 2`. -/
theorem harmTri_half_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
  have h := harmTailAv_pos_opt (k := 3) (by omega)
  rw [harmTailAv_three] at h
  linarith

/-- Upper bound `2 * log 2 < 3 / 2`. -/
theorem harmTri_two_mul_log2_lt : 2 * Real.log 2 < 3 / 2 := by
  have h := harmTailAv_lt_one_div_opt (k := 2) (by omega)
  rw [harmTailAv_two] at h
  norm_num at h
  linarith


private theorem eq_of_le_of_tsum_eq {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hle : ∀ k, f k ≤ g k) (heq : (∑' k, f k) = ∑' k, g k) (k : ℕ) : f k = g k := by
  have hsub : Summable (fun j ↦ g j - f j) := hg.sub hf
  have h0 : (∑' j, (g j - f j)) = 0 := by rw [hg.tsum_sub hf, heq, sub_self]
  have hle_sum : g k - f k ≤ ∑' j, (g j - f j) :=
    hsub.le_tsum k fun j _ ↦ sub_nonneg.2 (hle j)
  linarith [hle k]

private theorem harmClusterAv_pair_eq_sub {n : ℕ} (hn : 6 ≤ n) :
    harmClusterAv (n - 1) n = (3 * (n : ℝ) - 1) / (3 * ((n : ℝ) - 1) * (n : ℝ)) ∧
      (0 : ℝ) < 3 * ((n : ℝ) - 1) * (n : ℝ) := by
  have h1 : n - 1 + 1 = n := by omega
  have h := harmClusterAv_pair (k := n - 1) (by omega)
  rw [h1] at h
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hden : 0 < 3 * ((n : ℝ) - 1) * (n : ℝ) :=
    mul_pos (mul_pos (by norm_num) hn1) (by linarith)
  refine ⟨?_, hden⟩
  rw [h, hm]
  ring_nf

private theorem harmClusterAv_pair_bounds {n : ℕ} (hn : 6 ≤ n) :
    0 < harmClusterAv (n - 1) n ∧ harmClusterAv (n - 1) n < 1 / 2 := by
  obtain ⟨h, hden⟩ := harmClusterAv_pair_eq_sub hn
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [h]
  constructor
  · exact div_pos (by linarith) hden
  · rw [div_lt_div_iff₀ hden (by norm_num)]
    nlinarith

/-! ### 1. Canonical constrained optimal sets & error formula -/

/-- Primary canonical constrained optimal `n`-point set on `harmTriSet` (`1` point on `R₁`, `n - 1`
points on `R₂`):
- `n = 1`: `{U₁(log 2)}`
- `2 ≤ n ≤ 5`: `{U₁(1), U₂(1/2), ..., U₂(1/(n - 1)), U₂(Av[n, ∞))}`
- `6 ≤ n`: `{U₁(1), U₂(1/2), ..., U₂(1/(n - 2)), U₂(Av[n - 1, n]), U₂(Av[n + 1, ∞))}`. -/
noncomputable def harmTriSet1 (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  if n ≤ 1 then {triRightPt 1 (harmTailAv 1)}
  else if n ≤ 5 then
    insert (triRightPt 1 1)
      (((Finset.Icc 2 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))) ∪
        {triLeftPt 0 (harmTailAv n)})
  else
    insert (triRightPt 1 1)
      (((Finset.Icc 2 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))) ∪
        {triLeftPt 0 (harmClusterAv (n - 1) n), triLeftPt 0 (harmTailAv (n + 1))})

/-- Definitional equation for `harmTriSet1`. -/
theorem harmTriSet1_def (n : ℕ) :
    harmTriSet1 n =
      if n ≤ 1 then {triRightPt 1 (harmTailAv 1)}
      else if n ≤ 5 then
        insert (triRightPt 1 1)
          (((Finset.Icc 2 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))) ∪
            {triLeftPt 0 (harmTailAv n)})
      else
        insert (triRightPt 1 1)
          (((Finset.Icc 2 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))) ∪
            {triLeftPt 0 (harmClusterAv (n - 1) n), triLeftPt 0 (harmTailAv (n + 1))}) :=
  rfl

/-- Secondary canonical constrained optimal `n`-point set on `harmTriSet` for `n ≥ 3` (`2` points
`{U₁(1), U₁(1/2)}` on `R₁` and `n - 2` points on `R₂`). -/
noncomputable def harmTriSet2 (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  if n ≤ 5 then
    insert (triRightPt 1 1) (insert (triRightPt 1 (1 / 2))
      (((Finset.Icc 3 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))) ∪
        {triLeftPt 0 (harmTailAv n)}))
  else
    insert (triRightPt 1 1) (insert (triRightPt 1 (1 / 2))
      (((Finset.Icc 3 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))) ∪
        {triLeftPt 0 (harmClusterAv (n - 1) n), triLeftPt 0 (harmTailAv (n + 1))}))

/-- Definitional equation for `harmTriSet2`. -/
theorem harmTriSet2_def (n : ℕ) :
    harmTriSet2 n =
      if n ≤ 5 then
        insert (triRightPt 1 1) (insert (triRightPt 1 (1 / 2))
          (((Finset.Icc 3 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))) ∪
            {triLeftPt 0 (harmTailAv n)}))
      else
        insert (triRightPt 1 1) (insert (triRightPt 1 (1 / 2))
          (((Finset.Icc 3 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))) ∪
            {triLeftPt 0 (harmClusterAv (n - 1) n), triLeftPt 0 (harmTailAv (n + 1))})) :=
  rfl

/-- Exact formula for the `n`th constrained quantization error `Q_n^{(c)}` on `harmTriSet`:
- `n = 1`: `Er[1, ∞) + (3 / 4) * (1 - Av[1, ∞)) ^ 2`
- `2 ≤ n ≤ 5`: `Er[n, ∞) + (3 / 4) * (∑_{j=2}^{n-1} 2^{-j} (1/j)^2 + W[n, ∞) (Av[n, ∞))^2)`
- `6 ≤ n`: `Er[n-1, n] + Er[n+1, ∞) + (3 / 4) * (∑_{j=2}^{n-2} 2^{-j} (1/j)^2 +`
  `(2^{-(n-1)} + 2^{-n}) (Av[n-1, n])^2 + W[n+1, ∞) (Av[n+1, ∞))^2)`. -/
noncomputable def harmTriErr (n : ℕ) : ℝ :=
  if n ≤ 1 then
    harmTailEr 1 + (3 / 4 : ℝ) * (1 - harmTailAv 1) ^ 2
  else if n ≤ 5 then
    harmTailEr n + (3 / 4 : ℝ) *
      ((∑ j ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) +
        harmTailWeight n * (harmTailAv n) ^ 2)
  else
    harmClusterEr (n - 1) n + harmTailEr (n + 1) + (3 / 4 : ℝ) *
      ((∑ j ∈ Finset.Icc 2 (n - 2), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) +
        ((1 / 2 : ℝ) ^ (n - 1) + (1 / 2 : ℝ) ^ n) * (harmClusterAv (n - 1) n) ^ 2 +
        harmTailWeight (n + 1) * (harmTailAv (n + 1)) ^ 2)

/-- Definitional equation for `harmTriErr`. -/
theorem harmTriErr_def (n : ℕ) :
    harmTriErr n =
      if n ≤ 1 then
        harmTailEr 1 + (3 / 4 : ℝ) * (1 - harmTailAv 1) ^ 2
      else if n ≤ 5 then
        harmTailEr n + (3 / 4 : ℝ) *
          ((∑ j ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) +
            harmTailWeight n * (harmTailAv n) ^ 2)
      else
        harmClusterEr (n - 1) n + harmTailEr (n + 1) + (3 / 4 : ℝ) *
          ((∑ j ∈ Finset.Icc 2 (n - 2), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) +
            ((1 / 2 : ℝ) ^ (n - 1) + (1 / 2 : ℝ) ^ n) * (harmClusterAv (n - 1) n) ^ 2 +
            harmTailWeight (n + 1) * (harmTailAv (n + 1)) ^ 2) :=
  rfl

/-- `harmTriSet1 n` lies on the equilateral-triangle constraint `harmTriSet` (`n ≥ 1`). -/
theorem harmTriSet1_subset {n : ℕ} (hn : 1 ≤ n) :
    (harmTriSet1 n : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriSet := by
  intro p hp
  rw [Finset.mem_coe, harmTriSet1_def] at hp
  by_cases hn1 : n ≤ 1
  · rw [ite_eq_left hn1, Finset.mem_singleton] at hp
    subst hp
    exact triRightPt_mem_harmTriSet (by linarith [harmTailAv_pos_opt le_rfl])
      (by linarith [harmTailAv_lt_one_div_opt le_rfl])
  · rw [ite_eq_right hn1] at hp
    by_cases hn5 : n ≤ 5
    · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton] at hp
      rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl
      · exact triRightPt_mem_harmTriSet (by norm_num) le_rfl
      · obtain ⟨hj2, _⟩ := Finset.mem_Icc.1 hj
        have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
        exact triLeftPt_mem_harmTriSet (by positivity)
          (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR])
      · have hpos := harmTailAv_pos_opt hn
        have hlt := harmTailAv_lt_one_div_opt hn
        have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        exact triLeftPt_mem_harmTriSet hpos.le
          (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hnR])
    · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
      · exact triRightPt_mem_harmTriSet (by norm_num) le_rfl
      · obtain ⟨hj2, _⟩ := Finset.mem_Icc.1 hj
        have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
        exact triLeftPt_mem_harmTriSet (by positivity)
          (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR])
      · obtain ⟨hav_nn, hav_lt⟩ := harmClusterAv_pair_bounds (by omega : 6 ≤ n)
        exact triLeftPt_mem_harmTriSet hav_nn.le (by linarith)
      · have hpos := harmTailAv_pos_opt (by omega : 1 ≤ n + 1)
        have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n + 1)
        have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        exact triLeftPt_mem_harmTriSet hpos.le
          (by push_cast at hlt; linarith [one_div_le_one_div_of_le zero_lt_one hnR])

/-- `harmTriSet2 n` lies on the equilateral-triangle constraint `harmTriSet` (`n ≥ 3`). -/
theorem harmTriSet2_subset {n : ℕ} (hn : 3 ≤ n) :
    (harmTriSet2 n : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriSet := by
  intro p hp
  rw [Finset.mem_coe, harmTriSet2_def] at hp
  by_cases hn5 : n ≤ 5
  · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl
    · exact triRightPt_mem_harmTriSet (by norm_num) le_rfl
    · exact triRightPt_mem_harmTriSet (by norm_num) (by norm_num)
    · obtain ⟨hj3, _⟩ := Finset.mem_Icc.1 hj
      have hjR : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
      exact triLeftPt_mem_harmTriSet (by positivity)
        (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR])
    · have hpos := harmTailAv_pos_opt (by omega : 1 ≤ n)
      have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      exact triLeftPt_mem_harmTriSet hpos.le
        (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hnR])
  · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · exact triRightPt_mem_harmTriSet (by norm_num) le_rfl
    · exact triRightPt_mem_harmTriSet (by norm_num) (by norm_num)
    · obtain ⟨hj3, _⟩ := Finset.mem_Icc.1 hj
      have hjR : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
      exact triLeftPt_mem_harmTriSet (by positivity)
        (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR])
    · obtain ⟨hav_nn, hav_lt⟩ := harmClusterAv_pair_bounds (by omega : 6 ≤ n)
      exact triLeftPt_mem_harmTriSet hav_nn.le (by linarith)
    · have hpos := harmTailAv_pos_opt (by omega : 1 ≤ n + 1)
      have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n + 1)
      have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      exact triLeftPt_mem_harmTriSet hpos.le
        (by push_cast at hlt; linarith [one_div_le_one_div_of_le zero_lt_one hnR])

private theorem harmTriSet1_card_le {n : ℕ} (hn : 1 ≤ n) : (harmTriSet1 n).card ≤ n := by
  rw [harmTriSet1_def]
  by_cases hn1 : n ≤ 1
  · rw [ite_eq_left hn1]; simp; omega
  · rw [ite_eq_right hn1]
    by_cases hn5 : n ≤ 5
    · rw [ite_eq_left hn5]
      have h0 := Finset.card_insert_le (triRightPt 1 1)
        ((Finset.Icc 2 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))) ∪
          {triLeftPt 0 (harmTailAv n)})
      have hu := Finset.card_union_le
        ((Finset.Icc 2 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))))
        {triLeftPt 0 (harmTailAv n)}
      have h1 : ((Finset.Icc 2 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))).card ≤
          n - 2 :=
        Finset.card_image_le.trans (by simp; omega)
      have h2 : ({triLeftPt 0 (harmTailAv n)} :
          Finset (EuclideanSpace ℝ (Fin 2))).card = 1 := Finset.card_singleton _
      omega
    · rw [ite_eq_right hn5]
      have h0 := Finset.card_insert_le (triRightPt 1 1)
        ((Finset.Icc 2 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))) ∪
          {triLeftPt 0 (harmClusterAv (n - 1) n), triLeftPt 0 (harmTailAv (n + 1))})
      have hu := Finset.card_union_le
        ((Finset.Icc 2 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))))
        {triLeftPt 0 (harmClusterAv (n - 1) n), triLeftPt 0 (harmTailAv (n + 1))}
      have h1 : ((Finset.Icc 2 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))).card ≤
          n - 3 :=
        Finset.card_image_le.trans (by simp; omega)
      have h2 : ({triLeftPt 0 (harmClusterAv (n - 1) n),
          triLeftPt 0 (harmTailAv (n + 1))} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 2 :=
        Finset.card_le_two
      omega

private theorem harmTriSet2_card_le {n : ℕ} (hn : 3 ≤ n) : (harmTriSet2 n).card ≤ n := by
  rw [harmTriSet2_def]
  by_cases hn5 : n ≤ 5
  · rw [ite_eq_left hn5]
    have h0 := Finset.card_insert_le (triRightPt 1 1)
      (insert (triRightPt 1 (1 / 2))
        ((Finset.Icc 3 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))) ∪
          {triLeftPt 0 (harmTailAv n)}))
    have h0' := Finset.card_insert_le (triRightPt 1 (1 / 2))
      ((Finset.Icc 3 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))) ∪
        {triLeftPt 0 (harmTailAv n)})
    have hu := Finset.card_union_le
      ((Finset.Icc 3 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))))
      {triLeftPt 0 (harmTailAv n)}
    have h1 : ((Finset.Icc 3 (n - 1)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))).card ≤
        n - 3 :=
      Finset.card_image_le.trans (by simp; omega)
    have h2 : ({triLeftPt 0 (harmTailAv n)} :
        Finset (EuclideanSpace ℝ (Fin 2))).card = 1 := Finset.card_singleton _
    omega
  · rw [ite_eq_right hn5]
    have h0 := Finset.card_insert_le (triRightPt 1 1)
      (insert (triRightPt 1 (1 / 2))
        ((Finset.Icc 3 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))) ∪
          {triLeftPt 0 (harmClusterAv (n - 1) n), triLeftPt 0 (harmTailAv (n + 1))}))
    have h0' := Finset.card_insert_le (triRightPt 1 (1 / 2))
      ((Finset.Icc 3 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))) ∪
        {triLeftPt 0 (harmClusterAv (n - 1) n), triLeftPt 0 (harmTailAv (n + 1))})
    have hu := Finset.card_union_le
      ((Finset.Icc 3 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ))))
      {triLeftPt 0 (harmClusterAv (n - 1) n), triLeftPt 0 (harmTailAv (n + 1))}
    have h1 : ((Finset.Icc 3 (n - 2)).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))).card ≤
        n - 4 :=
      Finset.card_image_le.trans (by simp; omega)
    have h2 : ({triLeftPt 0 (harmClusterAv (n - 1) n),
        triLeftPt 0 (harmTailAv (n + 1))} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 2 :=
      Finset.card_le_two
    omega

private theorem harmTriPullback_image_Icc (a b : ℕ) (ha : 2 ≤ a) :
    ((Finset.Icc a b).image (fun j : ℕ ↦ triLeftPt 0 (1 / (j : ℝ)))).image harmTriPullback =
      (Finset.Icc a b).image (fun j : ℕ ↦ 1 / (j : ℝ)) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun j hj ↦ ?_
  have hj2 : 2 ≤ j := ha.trans (Finset.mem_Icc.1 hj).1
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  exact harmTriPullback_triLeftPt
    (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR])

/-- Pullback image `(harmTriSet1 n).image harmTriPullback = canonRealSet n` (`n ≥ 2`). -/
theorem harmTriSet1_image_pullback {n : ℕ} (hn : 2 ≤ n) :
    (harmTriSet1 n).image harmTriPullback = canonRealSet n := by
  have hnot1 : ¬ n ≤ 1 := by omega
  rw [harmTriSet1_def, canonRealSet_def, ite_eq_right hnot1]
  conv_rhs => rw [ite_eq_right hnot1]
  by_cases hn5 : n ≤ 5
  · rw [ite_eq_left hn5]
    conv_rhs => rw [ite_eq_left hn5]
    have hIcc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext j; simp; omega
    have ht_lt2 : harmTailAv n < 2 := by
      have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hnR]
    rw [hIcc, Finset.image_insert, Finset.image_insert, Finset.image_union, Finset.image_singleton,
      harmTriPullback_triRightPt (by norm_num), harmTriPullback_triLeftPt ht_lt2,
      harmTriPullback_image_Icc 2 (n - 1) le_rfl, Finset.insert_union]
    simp
  · rw [ite_eq_right hn5]
    conv_rhs => rw [ite_eq_right hn5]
    have hIcc : Finset.Icc 1 (n - 2) = insert 1 (Finset.Icc 2 (n - 2)) := by
      ext j; simp; omega
    have hp_lt2 : harmClusterAv (n - 1) n < 2 := by
      linarith [(harmClusterAv_pair_bounds (by omega : 6 ≤ n)).2]
    have ht_lt2 : harmTailAv (n + 1) < 2 := by
      have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
      have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      push_cast at hlt
      linarith [one_div_le_one_div_of_le zero_lt_one hnR]
    rw [hIcc, Finset.image_insert, Finset.image_insert, Finset.image_union,
      Finset.image_insert, Finset.image_singleton,
      harmTriPullback_triRightPt (by norm_num), harmTriPullback_triLeftPt hp_lt2,
      harmTriPullback_triLeftPt ht_lt2, harmTriPullback_image_Icc 2 (n - 2) le_rfl,
      Finset.insert_union]
    simp

/-- Pullback image `(harmTriSet2 n).image harmTriPullback = canonRealSet n` (`n ≥ 3`). -/
theorem harmTriSet2_image_pullback {n : ℕ} (hn : 3 ≤ n) :
    (harmTriSet2 n).image harmTriPullback = canonRealSet n := by
  have hnot1 : ¬ n ≤ 1 := by omega
  rw [harmTriSet2_def, canonRealSet_def]
  conv_rhs => rw [ite_eq_right hnot1]
  by_cases hn5 : n ≤ 5
  · rw [ite_eq_left hn5]
    conv_rhs => rw [ite_eq_left hn5]
    have hIcc : Finset.Icc 1 (n - 1) = insert 1 (insert 2 (Finset.Icc 3 (n - 1))) := by
      ext j; simp; omega
    have ht_lt2 : harmTailAv n < 2 := by
      have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hnR]
    rw [hIcc, Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_union, Finset.image_singleton,
      harmTriPullback_triRightPt (by norm_num), harmTriPullback_triRightPt (by norm_num),
      harmTriPullback_triLeftPt ht_lt2, harmTriPullback_image_Icc 3 (n - 1) (by omega),
      Finset.insert_union, Finset.insert_union]
    simp
  · rw [ite_eq_right hn5]
    conv_rhs => rw [ite_eq_right hn5]
    have hIcc : Finset.Icc 1 (n - 2) = insert 1 (insert 2 (Finset.Icc 3 (n - 2))) := by
      ext j; simp; omega
    have hp_lt2 : harmClusterAv (n - 1) n < 2 := by
      linarith [(harmClusterAv_pair_bounds (by omega : 6 ≤ n)).2]
    have ht_lt2 : harmTailAv (n + 1) < 2 := by
      have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
      have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      push_cast at hlt
      linarith [one_div_le_one_div_of_le zero_lt_one hnR]
    rw [hIcc, Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_union, Finset.image_insert, Finset.image_singleton,
      harmTriPullback_triRightPt (by norm_num), harmTriPullback_triRightPt (by norm_num),
      harmTriPullback_triLeftPt hp_lt2, harmTriPullback_triLeftPt ht_lt2,
      harmTriPullback_image_Icc 3 (n - 2) (by omega),
      Finset.insert_union, Finset.insert_union]
    simp

private theorem harmTri_distortion_of_canon_pullback {n : ℕ} (hn : 2 ≤ n)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriSet)
    (himg : γ.image harmTriPullback = canonRealSet n)
    (hr1 : triRightPt 1 1 ∈ γ)
    (hleft : ∀ b ∈ canonRealSet n, b < 1 / 2 → triLeftPt 0 b ∈ γ)
    (hhalf : n = 2 ∨ triLeftPt 0 (1 / 2) ∈ γ ∨ triRightPt 1 (1 / 2) ∈ γ) :
    distortionError harmMeasure (γ : Set (EuclideanSpace ℝ (Fin 2))) =
      harmTriBaseConst + (1 / 4 : ℝ) * canonRealErr n := by
  have hγ : γ.Nonempty := ⟨triRightPt 1 1, hr1⟩
  have hchoose : ∃ p : ℕ → EuclideanSpace ℝ (Fin 2), ∀ k : ℕ, p k ∈ γ ∧
      (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2 =
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) ∧
      (k = 0 → 1 / 2 ≤ (p k).ofLp 0) ∧
      (2 ≤ k → ¬ (1 / 2 ≤ (p k).ofLp 0)) := by
    have h0 : ∃ q ∈ γ,
        (1 / (((0 : ℕ) : ℝ) + 1) - harmTriPullback q) ^ 2 =
          realPointSqDistToSet (1 / (((0 : ℕ) : ℝ) + 1)) (canonRealSet n : Set ℝ) ∧
        1 / 2 ≤ q.ofLp 0 := by
      refine ⟨triRightPt 1 1, hr1, ?_, by rw [triRightPt_ofLp_zero]; norm_num⟩
      rw [realPointSqDistToSet_canonRealSet (by omega), ite_eq_right (by omega : ¬ n ≤ 1)]
      by_cases hn5 : n ≤ 5
      · rw [ite_eq_left hn5, ite_eq_left (by omega : 0 + 1 ≤ n - 1)]; simp
      · rw [ite_eq_right hn5, ite_eq_left (by omega : 0 + 1 ≤ n - 2)]; simp
    have h1 : ∃ q ∈ γ,
        (1 / (((1 : ℕ) : ℝ) + 1) - harmTriPullback q) ^ 2 =
          realPointSqDistToSet (1 / (((1 : ℕ) : ℝ) + 1)) (canonRealSet n : Set ℝ) := by
      rcases eq_or_lt_of_le hn with rfl | hn3
      · have hlt2 : harmTailAv 2 < 1 / 2 := by
          rw [harmTailAv_two]; linarith [harmTri_two_mul_log2_lt]
        have hmem2 : harmTailAv 2 ∈ canonRealSet 2 := by
          rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left (by omega)]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        refine ⟨triLeftPt 0 (harmTailAv 2), hleft _ hmem2 hlt2, ?_⟩
        rw [harmTriPullback_triLeftPt (by linarith), realPointSqDistToSet_canonRealSet (by omega)]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      · have hn3' : 3 ≤ n := hn3
        rcases hhalf with h2 | hl | hr
        · omega
        · refine ⟨triLeftPt 0 (1 / 2), hl, ?_⟩
          rw [harmTriPullback_triLeftPt (by norm_num),
            realPointSqDistToSet_canonRealSet (by omega)]
          rw [ite_eq_right (by omega)]
          by_cases hn5 : n ≤ 5
          · rw [ite_eq_left hn5, ite_eq_left (by omega)]; norm_num
          · rw [ite_eq_right hn5, ite_eq_left (by omega)]; norm_num
        · refine ⟨triRightPt 1 (1 / 2), hr, ?_⟩
          rw [harmTriPullback_triRightPt (by norm_num),
            realPointSqDistToSet_canonRealSet (by omega)]
          rw [ite_eq_right (by omega)]
          by_cases hn5 : n ≤ 5
          · rw [ite_eq_left hn5, ite_eq_left (by omega)]; norm_num
          · rw [ite_eq_right hn5, ite_eq_left (by omega)]; norm_num
    have hk2 : ∀ k : ℕ, 2 ≤ k → ∃ q ∈ γ,
        (1 / ((k : ℝ) + 1) - harmTriPullback q) ^ 2 =
          realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) ∧
        ¬ (1 / 2 ≤ q.ofLp 0) := by
      intro k hk
      by_cases hn5 : n ≤ 5
      · by_cases hkn : k + 1 ≤ n - 1
        · have hlt_half : 1 / ((k : ℝ) + 1) < 1 / 2 := by
            have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ k + 1)
            exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
          have hmem : 1 / ((k : ℝ) + 1) ∈ canonRealSet n := by
            rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left hn5]
            exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, hkn⟩, by push_cast; rfl⟩)
          refine ⟨triLeftPt 0 (1 / ((k : ℝ) + 1)), hleft _ hmem hlt_half, ?_, ?_⟩
          · rw [harmTriPullback_triLeftPt (by linarith),
              realPointSqDistToSet_canonRealSet (by omega),
              ite_eq_right (by omega), ite_eq_left hn5, ite_eq_left hkn, sub_self, sq, mul_zero]
          · rw [triLeftPt_ofLp_zero]; linarith
        · have hlt_half : harmTailAv n < 1 / 2 := by
            have h1 := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
            rcases eq_or_lt_of_le hn with rfl | hn3
            · rw [harmTailAv_two]; linarith [harmTri_two_mul_log2_lt]
            · have h2 : 1 / (n : ℝ) < 1 / 2 :=
                one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hn3)
              linarith
          have hmem : harmTailAv n ∈ canonRealSet n := by
            rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left hn5]
            exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          refine ⟨triLeftPt 0 (harmTailAv n), hleft _ hmem hlt_half, ?_, ?_⟩
          · rw [harmTriPullback_triLeftPt (by linarith),
              realPointSqDistToSet_canonRealSet (by omega),
              ite_eq_right (by omega), ite_eq_left hn5, ite_eq_right hkn]
          · rw [triLeftPt_ofLp_zero]; linarith
      · have hn6 : 6 ≤ n := by omega
        by_cases hk1 : k + 1 ≤ n - 2
        · have hlt_half : 1 / ((k : ℝ) + 1) < 1 / 2 := by
            have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ k + 1)
            exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
          have hmem : 1 / ((k : ℝ) + 1) ∈ canonRealSet n := by
            rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
            exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, hk1⟩, by push_cast; rfl⟩)
          refine ⟨triLeftPt 0 (1 / ((k : ℝ) + 1)), hleft _ hmem hlt_half, ?_, ?_⟩
          · rw [harmTriPullback_triLeftPt (by linarith),
              realPointSqDistToSet_canonRealSet (by omega),
              ite_eq_right (by omega), ite_eq_right hn5, ite_eq_left hk1, sub_self, sq, mul_zero]
          · rw [triLeftPt_ofLp_zero]; linarith
        · by_cases hk2' : k + 1 ≤ n
          · have hlt_half : harmClusterAv (n - 1) n < 1 / 2 :=
              (harmClusterAv_pair_bounds hn6).2
            have hmem : harmClusterAv (n - 1) n ∈ canonRealSet n := by
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
              exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            refine ⟨triLeftPt 0 (harmClusterAv (n - 1) n), hleft _ hmem hlt_half, ?_, ?_⟩
            · rw [harmTriPullback_triLeftPt (by linarith),
                realPointSqDistToSet_canonRealSet (by omega),
                ite_eq_right (by omega), ite_eq_right hn5, ite_eq_right hk1, ite_eq_left hk2']
            · rw [triLeftPt_ofLp_zero]; linarith
          · have hlt_half : harmTailAv (n + 1) < 1 / 2 := by
              have h1 := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
              have h2 : 1 / ((n : ℝ) + 1) < 1 / 2 := by
                have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
                exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
              push_cast at h1; linarith
            have hmem : harmTailAv (n + 1) ∈ canonRealSet n := by
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
              exact Finset.mem_union_right _
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            refine ⟨triLeftPt 0 (harmTailAv (n + 1)), hleft _ hmem hlt_half, ?_, ?_⟩
            · rw [harmTriPullback_triLeftPt (by linarith),
                realPointSqDistToSet_canonRealSet (by omega),
                ite_eq_right (by omega), ite_eq_right hn5, ite_eq_right hk1, ite_eq_right hk2']
            · rw [triLeftPt_ofLp_zero]; linarith
    refine ⟨fun k ↦ match k with
      | 0 => Classical.choose h0
      | 1 => Classical.choose h1
      | k + 2 => Classical.choose (hk2 (k + 2) (by omega)), fun k ↦ ?_⟩
    rcases k with _ | _ | k
    · exact ⟨(Classical.choose_spec h0).1, by simpa using (Classical.choose_spec h0).2.1,
        fun _ ↦ (Classical.choose_spec h0).2.2, fun h ↦ absurd h (by omega)⟩
    · exact ⟨(Classical.choose_spec h1).1, by simpa using (Classical.choose_spec h1).2,
        fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
    · exact ⟨(Classical.choose_spec (hk2 (k + 2) (by omega))).1,
        (Classical.choose_spec (hk2 (k + 2) (by omega))).2.1,
        fun h ↦ absurd h (by omega),
        fun _ ↦ (Classical.choose_spec (hk2 (k + 2) (by omega))).2.2⟩
  obtain ⟨p, hp⟩ := hchoose
  have hp_min : ∀ k : ℕ, p k ∈ γ ∧
      pointSqDistToSet (toPlane (1 / ((k : ℝ) + 1))) (γ : Set (EuclideanSpace ℝ (Fin 2))) =
        sqDistReal (1 / ((k : ℝ) + 1)) (p k) := by
    intro k
    refine ⟨(hp k).1, le_antisymm (pointSqDistToSet_le_of_mem (hp k).1)
      (le_pointSqDistToSet hγ fun q hq ↦ ?_)⟩
    rw [← sqDistReal_def]
    have hq_pull : harmTriPullback q ∈ canonRealSet n := himg ▸ Finset.mem_image_of_mem _ hq
    have hu_le : (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2 ≤
        (1 / ((k : ℝ) + 1) - harmTriPullback q) ^ 2 := by
      rw [(hp k).2.1, realPointSqDistToSet_def]
      exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩ ⟨harmTriPullback q, hq_pull, rfl⟩
    have hshift_le : (if 1 / 2 ≤ (p k).ofLp 0 then (3 / 4 : ℝ) * (1 - 2 / ((k : ℝ) + 1)) else 0) ≤
        (if 1 / 2 ≤ q.ofLp 0 then (3 / 4 : ℝ) * (1 - 2 / ((k : ℝ) + 1)) else 0) := by
      rcases k with _ | _ | k
      · rw [ite_eq_left ((hp 0).2.2.1 rfl)]
        split_ifs
        · exact le_rfl
        · norm_num
      · split_ifs <;> norm_num
      · rw [ite_eq_right ((hp (k + 2)).2.2.2 (by omega))]
        split_ifs
        · have hk3 : (3 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ k + 3)
          have hdiv : 2 / (((k + 2 : ℕ) : ℝ) + 1) < 1 :=
            (div_lt_one (by positivity)).2 (by linarith)
          linarith
        · exact le_rfl
    have hpk_eq : sqDistReal (1 / ((k : ℝ) + 1)) (p k) =
        (3 / 4 : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 +
          (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2 +
          (if 1 / 2 ≤ (p k).ofLp 0 then (3 / 4 : ℝ) * (1 - 2 / ((k : ℝ) + 1)) else 0) := by
      by_cases hside : 1 / 2 ≤ (p k).ofLp 0
      · conv_lhs => rw [eq_triRightPt_of_mem_harmTriSet (hsub (hp k).1) hside, sqDistReal_harmU1]
        rw [ite_eq_left hside]; ring
      · conv_lhs => rw [eq_triLeftPt_of_mem_harmTriSet (hsub (hp k).1) (not_le.1 hside),
          sqDistReal_harmU2]
        rw [ite_eq_right hside, add_zero]
    have hq_eq : sqDistReal (1 / ((k : ℝ) + 1)) q =
        (3 / 4 : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 +
          (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - harmTriPullback q) ^ 2 +
          (if 1 / 2 ≤ q.ofLp 0 then (3 / 4 : ℝ) * (1 - 2 / ((k : ℝ) + 1)) else 0) := by
      by_cases hside : 1 / 2 ≤ q.ofLp 0
      · conv_lhs => rw [eq_triRightPt_of_mem_harmTriSet (hsub hq) hside, sqDistReal_harmU1]
        rw [ite_eq_left hside]; ring
      · conv_lhs => rw [eq_triLeftPt_of_mem_harmTriSet (hsub hq) (not_le.1 hside),
          sqDistReal_harmU2]
        rw [ite_eq_right hside, add_zero]
    linarith
  obtain ⟨hsu, hsP, hdec⟩ := harmTri_distortion_decomp hsub hp_min
  have hsu_val : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
      (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2) = canonRealErr n := by
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) *
        (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2) =
        fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) *
          realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) := by
      ext k; rw [(hp k).2.1]
    rw [heq, ← realDistortionError_harmMeasureℝ (canonRealSet_nonempty n),
      realDistortionError_canonRealSet (by omega)]
  have hsP_val : (∑' k : ℕ, if 1 / 2 ≤ (p k).ofLp 0 then
      (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1)) else 0) = -(1 / 2 : ℝ) := by
    have hs1 := (summable_nat_add_iff 1).2 hsP
    rw [hsP.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    have h0' : (if 1 / 2 ≤ (p 0).ofLp 0 then
        (1 / 2 : ℝ) ^ (0 + 1) * (1 - 2 / (((0 : ℕ) : ℝ) + 1)) else 0) = -(1 / 2 : ℝ) := by
      rw [ite_eq_left ((hp 0).2.2.1 rfl)]; norm_num
    have h1' : (if 1 / 2 ≤ (p (0 + 1)).ofLp 0 then
        (1 / 2 : ℝ) ^ (0 + 1 + 1) * (1 - 2 / (((0 + 1 : ℕ) : ℝ) + 1)) else 0) = 0 := by
      split_ifs <;> norm_num
    have htail' : (∑' m : ℕ, if 1 / 2 ≤ (p (m + 1 + 1)).ofLp 0 then
        (1 / 2 : ℝ) ^ (m + 1 + 1 + 1) * (1 - 2 / (((m + 1 + 1 : ℕ) : ℝ) + 1)) else 0) = 0 := by
      have hz : (fun m : ℕ ↦ if 1 / 2 ≤ (p (m + 1 + 1)).ofLp 0 then
          (1 / 2 : ℝ) ^ (m + 1 + 1 + 1) * (1 - 2 / (((m + 1 + 1 : ℕ) : ℝ) + 1)) else 0) =
          fun _ ↦ (0 : ℝ) := funext fun m ↦ ite_eq_right ((hp (m + 2)).2.2.2 (by omega))
      rw [hz, tsum_zero]
    rw [h0', h1', htail']
    norm_num
  rw [hdec, hsu_val, hsP_val, harmTriBaseConst_def]
  ring

/-- Distortion error of `harmTriSet1 n` equals `harmTriBaseConst + (1 / 4) * canonRealErr n` for
`n ≥ 2`. -/
theorem harmTriSet1_distortion {n : ℕ} (hn : 2 ≤ n) :
    distortionError harmMeasure (harmTriSet1 n : Set (EuclideanSpace ℝ (Fin 2))) =
      harmTriBaseConst + (1 / 4 : ℝ) * canonRealErr n := by
  refine harmTri_distortion_of_canon_pullback hn (harmTriSet1_subset (by omega))
    (harmTriSet1_image_pullback hn) ?_ ?_ ?_
  · rw [harmTriSet1_def, ite_eq_right (by omega)]
    split_ifs <;> exact Finset.mem_insert_self _ _
  · intro b hb hlt
    rw [canonRealSet_def, ite_eq_right (by omega)] at hb
    rw [harmTriSet1_def, ite_eq_right (by omega)]
    by_cases hn5 : n ≤ 5
    · rw [ite_eq_left hn5] at hb ⊢
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hb
      rcases hb with ⟨j, hj, rfl⟩ | rfl
      · obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
        have hj2 : 2 ≤ j := by
          by_contra hlt2
          obtain rfl : j = 1 := by omega
          norm_num at hlt
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj2, hjn⟩, rfl⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · rw [ite_eq_right hn5] at hb ⊢
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with ⟨j, hj, rfl⟩ | rfl | rfl
      · obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
        have hj2 : 2 ≤ j := by
          by_contra hlt2
          obtain rfl : j = 1 := by omega
          norm_num at hlt
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj2, hjn⟩, rfl⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  · rcases eq_or_lt_of_le hn with rfl | hn3
    · exact Or.inl rfl
    · right; left
      rw [harmTriSet1_def, ite_eq_right (by omega)]
      by_cases hn5 : n ≤ 5
      · rw [ite_eq_left hn5]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by norm_num⟩))
      · rw [ite_eq_right hn5]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by norm_num⟩))

/-- Distortion error of `harmTriSet2 n` equals `harmTriBaseConst + (1 / 4) * canonRealErr n` for
`n ≥ 3`. -/
theorem harmTriSet2_distortion {n : ℕ} (hn : 3 ≤ n) :
    distortionError harmMeasure (harmTriSet2 n : Set (EuclideanSpace ℝ (Fin 2))) =
      harmTriBaseConst + (1 / 4 : ℝ) * canonRealErr n := by
  refine harmTri_distortion_of_canon_pullback (by omega) (harmTriSet2_subset hn)
    (harmTriSet2_image_pullback hn) ?_ ?_ (Or.inr (Or.inr ?_))
  · rw [harmTriSet2_def]
    split_ifs <;> exact Finset.mem_insert_self _ _
  · intro b hb hlt
    rw [canonRealSet_def, ite_eq_right (by omega)] at hb
    rw [harmTriSet2_def]
    by_cases hn5 : n ≤ 5
    · rw [ite_eq_left hn5] at hb ⊢
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hb
      rcases hb with ⟨j, hj, rfl⟩ | rfl
      · obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
        have hj3 : 3 ≤ j := by
          by_contra hlt3
          have hj12 : j = 1 ∨ j = 2 := by omega
          rcases hj12 with rfl | rfl <;> norm_num at hlt
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj3, hjn⟩, rfl⟩)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    · rw [ite_eq_right hn5] at hb ⊢
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with ⟨j, hj, rfl⟩ | rfl | rfl
      · obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
        have hj3 : 3 ≤ j := by
          by_contra hlt3
          have hj12 : j = 1 ∨ j = 2 := by omega
          rcases hj12 with rfl | rfl <;> norm_num at hlt
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj3, hjn⟩, rfl⟩)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  · rw [harmTriSet2_def]
    split_ifs <;> exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- Exact cardinality `(harmTriSet1 n).card = n` for `n ≥ 1`. -/
theorem harmTriSet1_card {n : ℕ} (hn : 1 ≤ n) : (harmTriSet1 n).card = n := by
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    simp [harmTriSet1_def]
  · have hn2 : 2 ≤ n := by omega
    have hcard := canonRealSet_card hn
    have hge : (canonRealSet n).card ≤ (harmTriSet1 n).card := by
      rw [← harmTriSet1_image_pullback hn2]
      exact Finset.card_image_le
    exact le_antisymm (harmTriSet1_card_le hn) (by omega)

/-- Exact cardinality `(harmTriSet2 n).card = n` for `n ≥ 3`. -/
theorem harmTriSet2_card {n : ℕ} (hn : 3 ≤ n) : (harmTriSet2 n).card = n := by
  have hcard := canonRealSet_card (by omega : 1 ≤ n)
  have hge : (canonRealSet n).card ≤ (harmTriSet2 n).card := by
    rw [← harmTriSet2_image_pullback hn]
    exact Finset.card_image_le
  exact le_antisymm (harmTriSet2_card_le hn) (by omega)

/-- Distinctness `harmTriSet1 n ≠ harmTriSet2 n` for `n ≥ 3`. -/
theorem harmTriSet1_ne_harmTriSet2 {n : ℕ} (hn : 3 ≤ n) : harmTriSet1 n ≠ harmTriSet2 n := by
  have hmem2 : triRightPt 1 (1 / 2) ∈ harmTriSet2 n := by
    rw [harmTriSet2_def]
    split_ifs <;> exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hnot1 : triRightPt 1 (1 / 2) ∉ harmTriSet1 n := by
    rw [harmTriSet1_def, ite_eq_right (by omega)]
    intro hp
    have hx : (triRightPt 1 (1 / 2)).ofLp 0 = 7 / 8 := by rw [triRightPt_ofLp_zero]; norm_num
    by_cases hn5 : n ≤ 5
    · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton] at hp
      rcases hp with h | ⟨j, hj, h⟩ | h
      · have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h
        rw [triRightPt_ofLp_zero, triRightPt_ofLp_zero] at this; norm_num at this
      · have hj2 := (Finset.mem_Icc.1 hj).1
        have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
        have h1j : 1 / (j : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hjR
        have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h
        rw [triRightPt_ofLp_zero, triLeftPt_ofLp_zero] at this; linarith
      · have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have h1n : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hnR (by positivity)
        have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h
        rw [triRightPt_ofLp_zero, triLeftPt_ofLp_zero] at this; linarith
    · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with h | ⟨j, hj, h⟩ | h | h
      · have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h
        rw [triRightPt_ofLp_zero, triRightPt_ofLp_zero] at this; norm_num at this
      · have hj2 := (Finset.mem_Icc.1 hj).1
        have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
        have h1j : 1 / (j : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hjR
        have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h
        rw [triRightPt_ofLp_zero, triLeftPt_ofLp_zero] at this; linarith
      · have hbd := harmClusterAv_pair_bounds (by omega : 6 ≤ n)
        have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h
        rw [triRightPt_ofLp_zero, triLeftPt_ofLp_zero] at this; linarith
      · have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n + 1)
        have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have h1n : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hnR (by positivity)
        have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h
        push_cast at hlt
        rw [triRightPt_ofLp_zero, triLeftPt_ofLp_zero] at this; linarith
  intro heq
  exact hnot1 (heq ▸ hmem2)

/-- For `n ≥ 2`, `Q_n^{(c)} = harmTriBaseConst + (1 / 4) * Q_n^{(u)}`. -/
theorem harmTri_error_eq_base_add {n : ℕ} (hn : 2 ≤ n) :
    constrainedQuantizationError harmMeasure harmTriSet n =
      harmTriBaseConst + (1 / 4 : ℝ) * canonRealErr n := by
  refine le_antisymm ?_ ?_
  · rw [← harmTriSet1_distortion hn]
    exact constrainedQuantizationError_le (harmTriSet1_subset (by omega))
      (Finset.card_pos.2 ⟨triRightPt 1 1, by
        rw [harmTriSet1_def, ite_eq_right (by omega)]
        split_ifs <;> exact Finset.mem_insert_self _ _⟩)
      (harmTriSet1_card_le (by omega))
  · rw [← harmUnconstrained_error_all (by omega : 1 ≤ n)]
    exact harmTriBaseConst_add_quarter_unconstrained_le (by omega)

/-- Strict antitonicity `Q_n^{(c)} < Q_m^{(c)}` for all `1 ≤ m < n`. -/
theorem harmTri_error_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    constrainedQuantizationError harmMeasure harmTriSet n <
      constrainedQuantizationError harmMeasure harmTriSet m := by
  have hm_eq : constrainedQuantizationError harmMeasure harmTriSet m =
      harmTriBaseConst + (1 / 4 : ℝ) * canonRealErr m +
        (if m = 1 then (3 / 4 : ℝ) * (3 / 2 - 2 * Real.log 2) else 0) := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [harmTri_error_one, canonRealErr_def, ite_eq_left (by omega), harmTailEr_one,
        harmTriBaseConst_def, ite_eq_left rfl]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [hlog4]; ring
    · rw [harmTri_error_eq_base_add hm2, ite_eq_right (by omega)]; ring
  have hn_eq : constrainedQuantizationError harmMeasure harmTriSet n =
      harmTriBaseConst + (1 / 4 : ℝ) * canonRealErr n :=
    harmTri_error_eq_base_add (by omega)
  have hlt := canonRealErr_strictAnti hm hmn
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [hm_eq, ite_eq_left rfl, hn_eq]
    linarith [harmTri_two_mul_log2_lt]
  · rw [hm_eq, ite_eq_right (by omega), add_zero, hn_eq]
    linarith

private theorem harm_dilog_split {m : ℕ} (hm : 1 ≤ m) :
    Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2 =
      (∑ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) +
        harmTailEr (m + 1) + harmTailWeight (m + 1) * (harmTailAv (m + 1)) ^ 2 := by
  have hsplit := summable_harm_dilog.sum_add_tsum_nat_add m
  rw [hasSum_harm_dilog.tsum_eq] at hsplit
  have hpref : (∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) ^ 2) =
      ∑ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2 := by
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.1 hj
      exact ⟨j - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro i _
      have hi : (i : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hi]
  have htail : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + m + 1) / (((i + m : ℕ) : ℝ) + 1) ^ 2) =
      harmTailEr (m + 1) + harmTailWeight (m + 1) * (harmTailAv (m + 1)) ^ 2 := by
    have h0 := tsum_harm_tail_sq_sub (k := m + 1) (by omega) 0
    simp only [sub_zero] at h0
    refine (tsum_congr fun i ↦ ?_).trans h0
    have him : (i : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show i + m + 1 = i + (m + 1) by omega]
    field_simp [him]; ring
  linarith

/-- Expresses `harmTriErr n` in terms of `harmTriBaseConst` and `canonRealErr n` for all `n ≥ 1`. -/
theorem harmTriErr_eq_base_add {n : ℕ} (hn : 1 ≤ n) :
    harmTriErr n =
      harmTriBaseConst + (1 / 4 : ℝ) * canonRealErr n +
        (if n = 1 then (3 / 4 : ℝ) * (3 / 2 - 2 * Real.log 2) else 0) := by
  rw [harmTriErr_def, canonRealErr_def, harmTriBaseConst_def]
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    rw [ite_eq_left hn1, ite_eq_left (by omega : 1 ≤ 5), ite_eq_left rfl,
      harmTailEr_one, harmTailAv_one]
    ring
  · rw [ite_eq_right hn1, ite_eq_right (by omega : ¬ n = 1)]
    by_cases hn5 : n ≤ 5
    · rw [ite_eq_left hn5, ite_eq_left hn5]
      have hsp := harm_dilog_split (m := n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at hsp
      have hsum : (∑ j ∈ Finset.Icc 1 (n - 1), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) =
          (1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2 := by
        rw [show Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) by ext j; simp; omega,
          Finset.sum_insert (by simp)]
        norm_num
      rw [hsum] at hsp
      linarith
    · rw [ite_eq_right hn5, ite_eq_right hn5]
      have hsp := harm_dilog_split (m := n) (by omega)
      have hdisj : Disjoint (Finset.Icc 1 (n - 2)) (Finset.Icc (n - 1) n) :=
        Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
          rw [Finset.mem_Icc] at hj1 hj2; omega
      have hunion : Finset.Icc 1 n = Finset.Icc 1 (n - 2) ∪ Finset.Icc (n - 1) n := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hsum1 : (∑ j ∈ Finset.Icc 1 (n - 2), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) =
          (1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 2 (n - 2), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2 := by
        rw [show Finset.Icc 1 (n - 2) = insert 1 (Finset.Icc 2 (n - 2)) by ext j; simp; omega,
          Finset.sum_insert (by simp)]
        norm_num
      have hcl := sum_harm_cluster_sq_sub (lo := n - 1) (hi := n) (by omega) 0
      simp only [sub_zero] at hcl
      have hcl_sum : (∑ j ∈ Finset.Icc (n - 1) n, (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) =
          harmClusterEr (n - 1) n +
            ((1 / 2 : ℝ) ^ (n - 1) + (1 / 2 : ℝ) ^ n) * (harmClusterAv (n - 1) n) ^ 2 := by
        rw [hcl, harmClusterWeight_def,
          show Finset.Icc (n - 1) n = {n - 1, n} by ext j; simp; omega,
          Finset.sum_pair (by omega)]
      rw [hunion, Finset.sum_union hdisj, hsum1, hcl_sum] at hsp
      linarith

/-- Universal exact constrained quantization error `Q_n^{(c)} = harmTriErr n` on `harmTriSet`
for all `n ≥ 1`. -/
theorem harmTri_error_all {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantizationError harmMeasure harmTriSet n = harmTriErr n := by
  rw [harmTriErr_eq_base_add hn]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [harmTri_error_one, canonRealErr_def, ite_eq_left (by omega), harmTailEr_one,
      harmTriBaseConst_def, ite_eq_left rfl]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog4]; ring
  · rw [harmTri_error_eq_base_add hn2, ite_eq_right (by omega), add_zero]

private theorem harmClusterAv_pair_lt_one_div_sub {n : ℕ} (hn : 6 ≤ n) :
    harmClusterAv (n - 1) n < 1 / ((n : ℝ) - 1) := by
  obtain ⟨h, hden⟩ := harmClusterAv_pair_eq_sub hn
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [h, div_lt_div_iff₀ hden (by linarith)]
  nlinarith

private theorem one_div_lt_harmClusterAv_pair {n : ℕ} (hn : 6 ≤ n) :
    1 / (n : ℝ) < harmClusterAv (n - 1) n := by
  obtain ⟨h, hden⟩ := harmClusterAv_pair_eq_sub hn
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [h, div_lt_div_iff₀ (by linarith) hden]
  nlinarith

private theorem harmTailAv_gt_one_div_succ {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) + 1) < harmTailAv m := by
  have h := one_div_sub_harmTailAv_succ_lt_opt (k := m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at h
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
  rw [hsub] at h
  have hid : 1 / ((m : ℝ) - 1) - 2 / (((m : ℝ) - 1) * (((m : ℝ) - 1) + 2)) =
      1 / ((m : ℝ) + 1) := by
    have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (m : ℝ) + 1 ≠ 0 := by linarith
    rw [show ((m : ℝ) - 1) + 2 = (m : ℝ) + 1 by ring]
    field_simp [h1, h2]; ring
  linarith

private theorem unique_nearest_canonRealSet_of_ge {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (k + 1 ≤ n - 1 ∧ n ≤ 5 →
      ∀ b ∈ canonRealSet n, (1 / ((k : ℝ) + 1) - b) ^ 2 =
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) →
        b = 1 / ((k : ℝ) + 1)) ∧
    (n ≤ k + 1 ∧ n ≤ 5 →
      ∀ b ∈ canonRealSet n, (1 / ((k : ℝ) + 1) - b) ^ 2 =
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) →
        b = harmTailAv n) ∧
    (k + 1 ≤ n - 2 ∧ 6 ≤ n →
      ∀ b ∈ canonRealSet n, (1 / ((k : ℝ) + 1) - b) ^ 2 =
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) →
        b = 1 / ((k : ℝ) + 1)) ∧
    ((k + 1 = n - 1 ∨ k + 1 = n) ∧ 6 ≤ n →
      ∀ b ∈ canonRealSet n, (1 / ((k : ℝ) + 1) - b) ^ 2 =
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) →
        b = harmClusterAv (n - 1) n) ∧
    (n + 1 ≤ k + 1 ∧ 6 ≤ n →
      ∀ b ∈ canonRealSet n, (1 / ((k : ℝ) + 1) - b) ^ 2 =
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) →
        b = harmTailAv (n + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hkn, hn5⟩ b _ hsq
    rw [realPointSqDistToSet_canonRealSet (by omega), ite_eq_right (by omega), ite_eq_left hn5,
      ite_eq_left hkn] at hsq
    linarith [sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)]
  · rintro ⟨hnk, hn5⟩ b hb hsq
    rw [realPointSqDistToSet_canonRealSet (by omega), ite_eq_right (by omega), ite_eq_left hn5,
      ite_eq_right (by omega : ¬ k + 1 ≤ n - 1)] at hsq
    have hsq' : (b - harmTailAv n) * (b + harmTailAv n - 2 / ((k : ℝ) + 1)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hsq' with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left hn5,
        Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hb
      rcases hb with ⟨j, hj, rfl⟩ | rfl
      · have hj_le := (Finset.mem_Icc.1 hj).2
        have hb_ge : 1 / ((n : ℝ) - 1) ≤ 1 / (j : ℝ) := by
          have hj_pos : (0 : ℝ) < j := by
            have := (Finset.mem_Icc.1 hj).1; positivity
          have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
          have hj_leR : (j : ℝ) ≤ (n : ℝ) - 1 := by
            rw [← hn1R]; exact_mod_cast hj_le
          exact one_div_le_one_div_of_le hj_pos hj_leR
        have hav_gt := harmTailAv_gt_one_div_succ hn
        have hk_le : 2 / ((k : ℝ) + 1) ≤ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_left zero_le_two (by exact_mod_cast (by omega : 0 < n))
            (by exact_mod_cast hnk)
        have hconv : 2 / (n : ℝ) < 1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) + 1) := by
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          rw [← sub_pos]
          have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
          have h2 : (n : ℝ) ≠ 0 := by linarith
          have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
          have hn1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          have hid : 1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) + 1) - 2 / (n : ℝ) =
              2 / (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1)) := by
            field_simp [h1, h2, h3]; ring
          rw [hid]
          exact div_pos zero_lt_two (mul_pos (mul_pos hn1p (by linarith)) (by linarith))
        linarith
      · have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
        have hgt := harmTailAv_gt_one_div_succ hn
        rcases eq_or_lt_of_le hnk with h_eq | h_lt
        · have hkR : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h_eq.symm
          rw [hkR] at h
          have hid : (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
          linarith
        · have hkR : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast h_lt
          have h1 : (2 : ℝ) / ((k : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hkR
          have hid : (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
          linarith
  · rintro ⟨hkn, hn6⟩ b _ hsq
    rw [realPointSqDistToSet_canonRealSet (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega : ¬ n ≤ 5), ite_eq_left hkn] at hsq
    linarith [sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)]
  · rintro ⟨hcases, hn6⟩ b hb hsq
    rw [realPointSqDistToSet_canonRealSet (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega : ¬ n ≤ 5), ite_eq_right (by omega : ¬ k + 1 ≤ n - 2),
      ite_eq_left (by omega : k + 1 ≤ n)] at hsq
    have hsq' : (b - harmClusterAv (n - 1) n) *
        (b + harmClusterAv (n - 1) n - 2 / ((k : ℝ) + 1)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hsq' with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right (by omega : ¬ n ≤ 5),
        Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hb
      have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast hn6
      have hcl_gt := one_div_lt_harmClusterAv_pair hn6
      have hcl_lt := harmClusterAv_pair_lt_one_div_sub hn6
      have hcl_eq : harmClusterAv (n - 1) n =
          (3 * (n : ℝ) - 1) / (3 * ((n : ℝ) - 1) * (n : ℝ)) :=
        (harmClusterAv_pair_eq_sub hn6).1
      rcases hb with ⟨j, hj, rfl⟩ | rfl | rfl
      · have hj_le := (Finset.mem_Icc.1 hj).2
        have hj_pos : (0 : ℝ) < j := by have := (Finset.mem_Icc.1 hj).1; positivity
        have hn2R : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
        have hj_leR : (j : ℝ) ≤ (n : ℝ) - 2 := by
          rw [← hn2R]; exact_mod_cast hj_le
        have hb_ge : 1 / ((n : ℝ) - 2) ≤ 1 / (j : ℝ) := one_div_le_one_div_of_le hj_pos hj_leR
        have hk_le : 2 / ((k : ℝ) + 1) ≤ 2 / ((n : ℝ) - 1) := by
          have : (n : ℝ) - 1 ≤ (k : ℝ) + 1 := by
            have : n - 1 ≤ k + 1 := by omega
            have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
            rw [← hsub]; exact_mod_cast this
          exact div_le_div_of_nonneg_left zero_le_two (by linarith) this
        have hpos_gap : 2 / ((n : ℝ) - 1) < 1 / ((n : ℝ) - 2) + harmClusterAv (n - 1) n := by
          rw [hcl_eq, ← sub_pos]
          have h1 : (n : ℝ) - 2 ≠ 0 := by linarith
          have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
          have h3 : (n : ℝ) ≠ 0 := by linarith
          have hn2p : (0 : ℝ) < (n : ℝ) - 2 := by linarith
          have hn1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          have hid : 1 / ((n : ℝ) - 2) + (3 * (n : ℝ) - 1) / (3 * ((n : ℝ) - 1) * (n : ℝ)) -
              2 / ((n : ℝ) - 1) =
              (2 * (n : ℝ) + 2) / (3 * ((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp [h1, h2, h3]; ring
          rw [hid]; exact div_pos (by linarith) (by positivity)
        linarith
      · rcases hcases with hcm | hcn
        · have hkR : (k : ℝ) + 1 = (n : ℝ) - 1 := by
            have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              exact_mod_cast Nat.cast_sub (by omega)
            rw [← hsub]; exact_mod_cast hcm
          rw [hkR] at h
          have hid : (2 : ℝ) / ((n : ℝ) - 1) = 2 * (1 / ((n : ℝ) - 1)) := by ring
          linarith
        · have hkR : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hcn
          rw [hkR] at h
          have hid : (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
          linarith
      · have htail_lt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n + 1)
        push_cast at htail_lt
        have hk_ge : 2 / (n : ℝ) ≤ 2 / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_left zero_le_two (by positivity)
            (by exact_mod_cast (by omega : k + 1 ≤ n))
        have hpos_gap : harmClusterAv (n - 1) n + 1 / ((n : ℝ) + 1) < 2 / (n : ℝ) := by
          rw [hcl_eq, ← sub_pos]
          have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
          have h2 : (n : ℝ) ≠ 0 := by linarith
          have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
          have hn1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          have hid : 2 / (n : ℝ) -
              ((3 * (n : ℝ) - 1) / (3 * ((n : ℝ) - 1) * (n : ℝ)) + 1 / ((n : ℝ) + 1)) =
              ((n : ℝ) - 5) / (3 * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1)) := by
            field_simp [h1, h2, h3]; ring
          rw [hid]
          exact div_pos (by linarith)
            (mul_pos (mul_pos (mul_pos (by norm_num) hn1p) (by linarith)) (by linarith))
        linarith
  · rintro ⟨hnk, hn6⟩ b hb hsq
    rw [realPointSqDistToSet_canonRealSet (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega : ¬ n ≤ 5), ite_eq_right (by omega : ¬ k + 1 ≤ n - 2),
      ite_eq_right (by omega : ¬ k + 1 ≤ n)] at hsq
    have hsq' : (b - harmTailAv (n + 1)) *
        (b + harmTailAv (n + 1) - 2 / ((k : ℝ) + 1)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hsq' with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast hn6
      have hcl_gt := one_div_lt_harmClusterAv_pair hn6
      have hav_gt : 1 / ((n : ℝ) + 2) < harmTailAv (n + 1) := by
        have h' := harmTailAv_gt_one_div_succ (m := n + 1) (by omega)
        have hcast : 1 / ((n : ℝ) + 2) = 1 / (((n + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
        linarith
      have hk_le : 2 / ((k : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) := by
        have : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast hnk
        exact div_le_div_of_nonneg_left zero_le_two (by positivity) this
      rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right (by omega : ¬ n ≤ 5),
        Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hb
      have hb_gt : 1 / (n : ℝ) < b ∨ b = harmTailAv (n + 1) := by
        rcases hb with ⟨j, hj, rfl⟩ | rfl | rfl
        · left
          have hj_le := (Finset.mem_Icc.1 hj).2
          have hj_pos : (0 : ℝ) < j := by have := (Finset.mem_Icc.1 hj).1; positivity
          have hn2R : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
          have hj_leR : (j : ℝ) ≤ (n : ℝ) - 2 := by
            rw [← hn2R]; exact_mod_cast hj_le
          have h1 : 1 / ((n : ℝ) - 2) ≤ 1 / (j : ℝ) := one_div_le_one_div_of_le hj_pos hj_leR
          have h2 : 1 / (n : ℝ) < 1 / ((n : ℝ) - 2) :=
            one_div_lt_one_div_of_lt (by linarith) (by linarith)
          linarith
        · exact Or.inl hcl_gt
        · exact Or.inr rfl
      rcases hb_gt with hb1 | rfl
      · have hconv : 2 / ((n : ℝ) + 1) < 1 / (n : ℝ) + 1 / ((n : ℝ) + 2) := by
          rw [← sub_pos]
          have h1 : (n : ℝ) ≠ 0 := by linarith
          have h2 : (n : ℝ) + 1 ≠ 0 := by linarith
          have h3 : (n : ℝ) + 2 ≠ 0 := by linarith
          have hid : 1 / (n : ℝ) + 1 / ((n : ℝ) + 2) - 2 / ((n : ℝ) + 1) =
              2 / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
            field_simp [h1, h2, h3]; ring
          rw [hid]; positivity
        linarith
      · have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n + 1)
        push_cast at hlt
        rcases eq_or_lt_of_le hnk with h_eq | h_lt
        · have hkR : (k : ℝ) + 1 = (n : ℝ) + 1 := by exact_mod_cast h_eq.symm
          rw [hkR] at h
          have hid : (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
          linarith
        · have hkR : (n : ℝ) + 2 ≤ (k : ℝ) + 1 := by exact_mod_cast h_lt
          have h1 : (2 : ℝ) / ((k : ℝ) + 1) ≤ 2 / ((n : ℝ) + 2) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hkR
          have hid : (2 : ℝ) / ((n : ℝ) + 2) = 2 * (1 / ((n : ℝ) + 2)) := by ring
          linarith

private theorem harmTri_leftTail_mem_of_pt_eq {n : ℕ} (hn : 2 ≤ n)
    {β : Finset (EuclideanSpace ℝ (Fin 2))} {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hp_mem : ∀ k : ℕ, p k ∈ β)
    (hpk_left : ∀ k ≥ 2, p k = triLeftPt 0 (harmTriPullback (p k)))
    (hp_pull : ∀ k : ℕ, harmTriPullback (p k) ∈ canonRealSet n)
    (hpt_eq : ∀ k : ℕ, (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2 =
      realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ)) :
    (n ≤ 5 →
      (∀ j ∈ Finset.Icc 3 (n - 1), triLeftPt 0 (1 / (j : ℝ)) ∈ β) ∧
      triLeftPt 0 (harmTailAv n) ∈ β) ∧
    (6 ≤ n →
      (∀ j ∈ Finset.Icc 3 (n - 2), triLeftPt 0 (1 / (j : ℝ)) ∈ β) ∧
      triLeftPt 0 (harmClusterAv (n - 1) n) ∈ β ∧
      triLeftPt 0 (harmTailAv (n + 1)) ∈ β) := by
  refine ⟨fun hn5 ↦ ⟨fun j hj ↦ ?_, ?_⟩, fun hn6 ↦ ⟨fun j hj ↦ ?_, ?_, ?_⟩⟩
  · obtain ⟨hj3, hjn⟩ := Finset.mem_Icc.1 hj
    have hu := (unique_nearest_canonRealSet_of_ge hn (k := j - 1) (by omega)).1
      ⟨by omega, hn5⟩ (harmTriPullback (p (j - 1))) (hp_pull (j - 1)) (hpt_eq (j - 1))
    have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      exact_mod_cast (by omega : j - 1 + 1 = j)
    rw [hcast] at hu
    exact ((hpk_left (j - 1) (by omega)).trans (congrArg (triLeftPt 0) hu)) ▸ hp_mem (j - 1)
  · have hu := (unique_nearest_canonRealSet_of_ge hn (k := n) (by omega)).2.1
      ⟨by omega, hn5⟩ (harmTriPullback (p n)) (hp_pull n) (hpt_eq n)
    exact ((hpk_left n (by omega)).trans (congrArg (triLeftPt 0) hu)) ▸ hp_mem n
  · obtain ⟨hj3, hjn⟩ := Finset.mem_Icc.1 hj
    have hu := (unique_nearest_canonRealSet_of_ge hn (k := j - 1) (by omega)).2.2.1
      ⟨by omega, hn6⟩ (harmTriPullback (p (j - 1))) (hp_pull (j - 1)) (hpt_eq (j - 1))
    have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      exact_mod_cast (by omega : j - 1 + 1 = j)
    rw [hcast] at hu
    exact ((hpk_left (j - 1) (by omega)).trans (congrArg (triLeftPt 0) hu)) ▸ hp_mem (j - 1)
  · have hu := (unique_nearest_canonRealSet_of_ge hn (k := n - 1) (by omega)).2.2.2.1
      ⟨Or.inr (by omega), hn6⟩ (harmTriPullback (p (n - 1)))
      (hp_pull (n - 1)) (hpt_eq (n - 1))
    exact ((hpk_left (n - 1) (by omega)).trans (congrArg (triLeftPt 0) hu)) ▸ hp_mem (n - 1)
  · have hu := (unique_nearest_canonRealSet_of_ge hn (k := n) (by omega)).2.2.2.2
      ⟨le_rfl, hn6⟩ (harmTriPullback (p n)) (hp_pull n) (hpt_eq n)
    exact ((hpk_left n (by omega)).trans (congrArg (triLeftPt 0) hu)) ▸ hp_mem n

/-- Universal characterization of all constrained optimal `n`-point sets for `harmMeasure` on
`harmTriSet` when `n ≥ 2`:
- `n = 2`: unique optimal set `harmTriSet1 2`;
- `n ≥ 3`: exactly two optimal sets `harmTriSet1 n` (`1` point on `R₁`, `n - 1` on `R₂`) and
  `harmTriSet2 n` (`2` points on `R₁`, `n - 2` on `R₂`). -/
theorem isConstrainedOptimalSet_harmTri_iff_of_ge2 {n : ℕ} (hn : 2 ≤ n)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet harmMeasure harmTriSet n β ↔
      β = harmTriSet1 n ∨ (3 ≤ n ∧ β = harmTriSet2 n) := by
  constructor
  · rintro ⟨hsub, _, hcard, hdist, _⟩
    have hβ : β.Nonempty := Finset.card_pos.1 (by omega)
    rw [harmTri_error_eq_base_add hn] at hdist
    let α := β.image harmTriPullback
    have hα1 : 1 ≤ α.card := Finset.card_pos.2 (hβ.image harmTriPullback)
    have hαle : α.card ≤ n := Finset.card_image_le.trans hcard.le
    have hge_real : canonRealErr n ≤ realDistortionError harmMeasureℝ (α : Set ℝ) := by
      rw [← harmUnconstrained_error_all (by omega : 1 ≤ n)]
      exact unconstrainedQuantizationError_le hα1 hαle
    have hge_tri := harmTri_distortion_ge hβ hsub
    have hreal_eq : realDistortionError harmMeasureℝ (α : Set ℝ) = canonRealErr n := by linarith
    have hα_canon : α = canonRealSet n :=
      harmUnconstrained_eq_canonRealSet_of_error_eq (by omega) hα1 hαle hreal_eq
    obtain ⟨p, hp⟩ := harmTri_choose_min hβ
    obtain ⟨hsu, hsP, hdec⟩ := harmTri_distortion_decomp hsub hp
    have hs_real : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) *
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ)) := by
      refine .of_norm_bounded hsu fun k ↦ ?_
      have hnonneg : 0 ≤ realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) :=
        Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩
        ⟨harmTriPullback (p k), hα_canon ▸ Finset.mem_image_of_mem _ (hp k).1, rfl⟩
    have hle_pt : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) ≤
        (1 / 2 : ℝ) ^ (k + 1) * (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2 := fun k ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩
        ⟨harmTriPullback (p k), hα_canon ▸ Finset.mem_image_of_mem _ (hp k).1, rfl⟩
    have htsum_real : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ)) = canonRealErr n := by
      rw [← realDistortionError_harmMeasureℝ (canonRealSet_nonempty n),
        realDistortionError_canonRealSet (by omega)]
    have hreal_tsum_le : canonRealErr n ≤ ∑' k : ℕ,
        (1 / 2 : ℝ) ^ (k + 1) * (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2 := by
      rw [← htsum_real]
      exact hs_real.tsum_le_tsum hle_pt hsu
    have hshift := triSideShift_tsum_ge (fun k ↦ 1 / 2 ≤ (p k).ofLp 0)
    have hshift_eq : (∑' k : ℕ, if 1 / 2 ≤ (p k).ofLp 0 then
        (1 / 2 : ℝ) ^ (k + 1) * (1 - 2 / ((k : ℝ) + 1)) else 0) = -(1 / 2 : ℝ) := by
      rw [hdec, harmTriBaseConst_def] at hdist
      linarith [hshift.1]
    have hsu_eq : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
        (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2) = canonRealErr n := by
      rw [hdec, harmTriBaseConst_def, hshift_eq] at hdist
      linarith
    have ⟨hp0_side, hpk_side⟩ := hshift.2.1 hshift_eq
    have hpt_eq : ∀ k : ℕ, (1 / ((k : ℝ) + 1) - harmTriPullback (p k)) ^ 2 =
        realPointSqDistToSet (1 / ((k : ℝ) + 1)) (canonRealSet n : Set ℝ) := fun k ↦ by
      have heq := eq_of_le_of_tsum_eq hs_real hsu hle_pt (htsum_real.trans hsu_eq.symm) k
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      exact (mul_left_cancel₀ hpos.ne' heq).symm
    have hp0_eq : p 0 = triRightPt 1 1 := by
      have h0 := hpt_eq 0
      have hzero : realPointSqDistToSet (1 / (((0 : ℕ) : ℝ) + 1)) (canonRealSet n : Set ℝ) = 0 := by
        rw [realPointSqDistToSet_canonRealSet (by omega), ite_eq_right (by omega)]
        by_cases hn5 : n ≤ 5
        · rw [ite_eq_left hn5, ite_eq_left (by omega : 0 + 1 ≤ n - 1)]
        · rw [ite_eq_right hn5, ite_eq_left (by omega : 0 + 1 ≤ n - 2)]
      rw [hzero] at h0
      have hpull : harmTriPullback (p 0) = 1 := by
        have h1 : 1 / (((0 : ℕ) : ℝ) + 1) - harmTriPullback (p 0) = 0 := sq_eq_zero_iff.1 h0
        norm_num at h1; linarith
      rw [eq_triRightPt_of_mem_harmTriSet (hsub (hp 0).1) hp0_side, hpull]
    have hpk_left : ∀ k ≥ 2, p k = triLeftPt 0 (harmTriPullback (p k)) := fun k hk ↦
      eq_triLeftPt_of_mem_harmTriSet (hsub (hp k).1) (not_le.1 (hpk_side k hk))
    have hp_pull : ∀ k : ℕ, harmTriPullback (p k) ∈ canonRealSet n := fun k ↦
      hα_canon ▸ Finset.mem_image_of_mem _ (hp k).1
    have hltail := harmTri_leftTail_mem_of_pt_eq hn (fun k ↦ (hp k).1) hpk_left hp_pull hpt_eq
    rcases eq_or_lt_of_le hn with rfl | hn3
    · left
      have hsub1 : harmTriSet1 2 ⊆ β := by
        intro q hq
        rw [harmTriSet1_def, ite_eq_right (by omega), ite_eq_left (by omega)] at hq
        rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hq
        rcases hq with rfl | ⟨j, hj, rfl⟩ | rfl
        · exact hp0_eq ▸ (hp 0).1
        · exfalso; rw [Finset.mem_Icc] at hj; omega
        · exact (hltail.1 (by omega)).2
      exact (Finset.eq_of_subset_of_card_le hsub1
        (hcard.trans (harmTriSet1_card (by omega : 1 ≤ 2)).symm).le).symm
    · have hp1_pull : harmTriPullback (p 1) = 1 / 2 := by
        have h1 := hpt_eq 1
        rw [realPointSqDistToSet_canonRealSet (by omega), ite_eq_right (by omega)] at h1
        by_cases hn5 : n ≤ 5
        · rw [ite_eq_left hn5, ite_eq_left (by omega : 1 + 1 ≤ n - 1)] at h1
          norm_num at h1; linarith
        · rw [ite_eq_right hn5, ite_eq_left (by omega : 1 + 1 ≤ n - 2)] at h1
          norm_num at h1; linarith
      by_cases h1side : 1 / 2 ≤ (p 1).ofLp 0
      · right
        refine ⟨hn3, ?_⟩
        have hp1_eq : p 1 = triRightPt 1 (1 / 2) := by
          rw [eq_triRightPt_of_mem_harmTriSet (hsub (hp 1).1) h1side, hp1_pull]
        have hsub2 : harmTriSet2 n ⊆ β := by
          intro q hq
          rw [harmTriSet2_def] at hq
          by_cases hn5 : n ≤ 5
          · obtain ⟨hIcc, hT⟩ := hltail.1 hn5
            rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | ⟨j, hj, rfl⟩ | rfl
            · exact hp0_eq ▸ (hp 0).1
            · exact hp1_eq ▸ (hp 1).1
            · exact hIcc j hj
            · exact hT
          · obtain ⟨hIcc, hC, hT⟩ := hltail.2 (by omega)
            rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
            · exact hp0_eq ▸ (hp 0).1
            · exact hp1_eq ▸ (hp 1).1
            · exact hIcc j hj
            · exact hC
            · exact hT
        exact (Finset.eq_of_subset_of_card_le hsub2
          (hcard.trans (harmTriSet2_card hn3).symm).le).symm
      · left
        have hp1_eq : p 1 = triLeftPt 0 (1 / 2) := by
          rw [eq_triLeftPt_of_mem_harmTriSet (hsub (hp 1).1) (not_le.1 h1side), hp1_pull]
        have hsub1 : harmTriSet1 n ⊆ β := by
          intro q hq
          rw [harmTriSet1_def, ite_eq_right (by omega)] at hq
          by_cases hn5 : n ≤ 5
          · obtain ⟨hIcc, hT⟩ := hltail.1 hn5
            rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
              Finset.mem_singleton] at hq
            rcases hq with rfl | ⟨j, hj, rfl⟩ | rfl
            · exact hp0_eq ▸ (hp 0).1
            · rcases eq_or_lt_of_le (Finset.mem_Icc.1 hj).1 with rfl | hj3
              · norm_num; exact hp1_eq ▸ (hp 1).1
              · exact hIcc j (Finset.mem_Icc.2 ⟨hj3, (Finset.mem_Icc.1 hj).2⟩)
            · exact hT
          · obtain ⟨hIcc, hC, hT⟩ := hltail.2 (by omega)
            rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
              Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
            · exact hp0_eq ▸ (hp 0).1
            · rcases eq_or_lt_of_le (Finset.mem_Icc.1 hj).1 with rfl | hj3
              · norm_num; exact hp1_eq ▸ (hp 1).1
              · exact hIcc j (Finset.mem_Icc.2 ⟨hj3, (Finset.mem_Icc.1 hj).2⟩)
            · exact hC
            · exact hT
        exact (Finset.eq_of_subset_of_card_le hsub1
          (hcard.trans (harmTriSet1_card (by omega)).symm).le).symm
  · rintro (rfl | ⟨hn3, rfl⟩)
    · refine isConstrainedOptimalSet_of_lt_prev hn
        (harmTri_error_strictAnti (by omega) (by omega)) (harmTriSet1_subset (by omega))
        (by rw [harmTriSet1_card (by omega)]; omega) (harmTriSet1_card_le (by omega)) ?_
      rw [harmTriSet1_distortion hn, harmTri_error_eq_base_add hn]
    · refine isConstrainedOptimalSet_of_lt_prev hn
        (harmTri_error_strictAnti (by omega) (by omega)) (harmTriSet2_subset hn3)
        (by rw [harmTriSet2_card hn3]; omega) (harmTriSet2_card_le hn3) ?_
      rw [harmTriSet2_distortion hn3, harmTri_error_eq_base_add hn]

end Papers.arxiv_2507_07923
