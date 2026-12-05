module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yolanda Cabrera Casado, Manuel Ladra,
   Andrés Pérez-Rodríguez, "Gonosomal algebras and operators associated to genetic systems with
   a single male genotype", arXiv:2502.06299, https://arxiv.org/abs/2502.06299. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06299.WolbachiaAlgebra
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ZW Sex-Determination System with Male Feminization (*Wolbachia*)

Dynamical analysis of Section 3 of Cabrera Casado, Ladra, and Pérez-Rodríguez
(`arXiv:2502.06299v1`) on the normalized gonosomal evolution operator `\widetilde{V}_η`
(algebraic definitions, Proposition 3.1, and simplex invariance live in
`Papers.arxiv_2502_06299.WolbachiaAlgebra`):

1. **Proposition 3.2**: `wolbachia_trajectory_inequalities`.
2. **Remark 3.3**: `wolbachia_limit_u_ne_zero`.
3. **Theorems 3.4 & 3.5**: `wolbachia_tendsto_interior` (`1/2 < η < 1`) and
   `wolbachia_tendsto_half` (`η = 1/2`).
4. **Lemma 3.6 & Theorem 3.7**: `wolbachia_largest_invariant_one` and `wolbachia_tendsto_one`
   (`η = 1`).
-/

public section

namespace Papers.arxiv_2502_06299

open Filter NonAssocAlgebra Topology

section Proposition3_2

/-- Proposition 3.2: trajectory inequalities for `\widetilde{V}_η` when
`1 / 2 < η < 1` and `s ∈ S^{3,1}`. -/
theorem wolbachia_trajectory_inequalities {η : ℝ} (hη1 : 1 / 2 < η) (hη2 : η < 1)
    {s : (Fin 3 → ℝ) × ℝ} (hs : s ∈ singleMaleGonosomalSimplex 3) :
    let s_k := fun k : ℕ ↦ (normWolbachiaOp η)^[k] s
    (∀ k ≥ 1, 1 / 2 ≤ (s_k k).1 0 + (s_k k).1 1 ∧ (s_k k).1 0 + (s_k k).1 1 ≤ η) ∧
    (∀ k ≥ 1, (s_k k).1 2 ≤ η ∧ (s_k (k + 1)).1 2 ≤ (s_k k).1 2) ∧
    (∃ n₀ : ℕ, ∀ k ≥ n₀,
      (s_k k).1 1 + (1 + η) * (s_k k).1 2 ≤ 2 * η * ((s_k k).1 1 + (s_k k).1 2)) ∧
    (∃ m₀ : ℕ, ∀ k ≥ m₀, (s_k (k + 1)).1 0 ≥ (s_k k).1 0) := by
  intro s_k
  have hmem (k : ℕ) : s_k k ∈ singleMaleGonosomalSimplex 3 :=
    wolbachia_iter_mem_simplex (le_of_lt hη1) hη2 hs k
  have hx_nn (k : ℕ) (i : Fin 3) : 0 ≤ (s_k k).1 i :=
    (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 i
  have hu_ne (k : ℕ) : (s_k k).2 ≠ 0 :=
    ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).2.1
  let α : ℕ → ℝ := fun k ↦ (s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2
  have hα_pos (k : ℕ) : 0 < α k := wolbachia_alpha_pos (hmem k)
  have hstep0 (k : ℕ) : (s_k (k + 1)).1 0 = (η * (2 * (s_k k).1 0 + (s_k k).1 2)) / (2 * α k) := by
    dsimp only [s_k]; rw [Function.iterate_succ_apply']
    exact normWolbachiaOp_fst_zero_of_u_ne_zero η (hu_ne k)
  have hstep1 (k : ℕ) : (s_k (k + 1)).1 1 = ((s_k k).1 1 + (1 - η) * (s_k k).1 2) / (2 * α k) := by
    dsimp only [s_k]; rw [Function.iterate_succ_apply']
    exact normWolbachiaOp_fst_one_of_u_ne_zero η (hu_ne k)
  have hstep2 (k : ℕ) : (s_k (k + 1)).1 2 = (η * (s_k k).1 2) / (2 * α k) := by
    dsimp only [s_k]; rw [Function.iterate_succ_apply']
    exact normWolbachiaOp_fst_two_of_u_ne_zero η (hu_ne k)
  have hi : ∀ k ≥ 1, 1 / 2 ≤ (s_k k).1 0 + (s_k k).1 1 ∧ (s_k k).1 0 + (s_k k).1 1 ≤ η := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h2α : 0 < 2 * α m := by linarith [hα_pos m]
    have hsum12 : (s_k (m + 1)).1 0 + (s_k (m + 1)).1 1 =
        (α m + (2 * η - 1) * (s_k m).1 0) / (2 * α m) := by
      rw [hstep0, hstep1, ← add_div]; congr 1; dsimp [α]; ring
    rw [hsum12, le_div_iff₀ h2α, div_le_iff₀ h2α]
    have hleα : (s_k m).1 0 ≤ α m := by dsimp [α]; linarith [hx_nn m 1, hx_nn m 2]
    refine ⟨?_, ?_⟩
    · nlinarith [hx_nn m 0]
    · nlinarith
  have hii : ∀ k ≥ 1, (s_k k).1 2 ≤ η ∧ (s_k (k + 1)).1 2 ≤ (s_k k).1 2 := by
    intro k hk
    have h2α_ge : 1 ≤ 2 * α k := by have := (hi k hk).1; dsimp [α]; linarith [hx_nn k 2]
    refine ⟨?_, ?_⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h2α : 0 < 2 * α m := by linarith [hα_pos m]
      rw [hstep2, div_le_iff₀ h2α]
      have hleα : (s_k m).1 2 ≤ α m := by dsimp [α]; linarith [hx_nn m 0, hx_nn m 1]
      nlinarith [hα_pos m]
    · have h2α : 0 < 2 * α k := by linarith [hα_pos k]
      rw [hstep2, div_le_iff₀ h2α]
      nlinarith [hx_nn k 2]
  have hiii : ∃ n₀ : ℕ, ∀ k ≥ n₀,
      (s_k k).1 1 + (1 + η) * (s_k k).1 2 ≤ 2 * η * ((s_k k).1 1 + (s_k k).1 2) := by
    have hex0 : ∃ n₀ : ℕ, (1 - η) * (s_k n₀).1 2 ≤ (2 * η - 1) * (s_k n₀).1 1 := by
      by_contra! hall
      have hind : ∀ (l k : ℕ),
          (2 * η - 1) * (s_k k).1 1 <
            (1 - η) * (1 - ∑ j ∈ Finset.range l, η ^ (j + 1)) * (s_k k).1 2 := by
        intro l
        induction l with
        | zero => intro k; simpa using hall k
        | succ l ih =>
          intro k
          have hnext := ih (k + 1)
          rw [hstep1 k, hstep2 k, ← mul_div_assoc, ← mul_div_assoc] at hnext
          have h2α : 0 < 2 * α k := by linarith [hα_pos k]
          have hmul : (2 * η - 1) * ((s_k k).1 1 + (1 - η) * (s_k k).1 2) <
              (1 - η) * (1 - ∑ j ∈ Finset.range l, η ^ (j + 1)) * (η * (s_k k).1 2) := by
            have := (div_lt_div_iff₀ h2α h2α).mp hnext; nlinarith
          have hsum_id : η * (1 - ∑ j ∈ Finset.range l, η ^ (j + 1)) - (2 * η - 1) =
              1 - ∑ j ∈ Finset.range (l + 1), η ^ (j + 1) := by
            rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
            simp only [pow_succ', zero_add]; ring
          have hrew : (1 - η) * (1 - ∑ j ∈ Finset.range l, η ^ (j + 1)) * (η * (s_k k).1 2) -
              (2 * η - 1) * ((1 - η) * (s_k k).1 2) =
              (1 - η) * (η * (1 - ∑ j ∈ Finset.range l, η ^ (j + 1)) - (2 * η - 1)) *
                (s_k k).1 2 := by ring
          rw [hsum_id] at hrew; linarith
      have htend : Tendsto (fun l : ℕ ↦ η ^ l) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) hη2
      obtain ⟨l, hl⟩ := ((tendsto_order.mp htend).2 (2 * η - 1) (by linarith)).exists
      have hgeom : (∑ j ∈ Finset.range l, η ^ (j + 1)) * (1 - η) = η * (1 - η ^ l) := by
        simp_rw [pow_succ']; rw [← Finset.mul_sum]
        linear_combination -η * geom_sum_mul η l
      have hsum_gt : 1 < ∑ j ∈ Finset.range l, η ^ (j + 1) := by
        rw [← mul_lt_mul_iff_left₀ (by linarith : 0 < 1 - η)]; nlinarith
      have hcontra := hind l 0
      have hrhs_le :
          (1 - η) * (1 - ∑ j ∈ Finset.range l, η ^ (j + 1)) * (s_k 0).1 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (hx_nn 0 2)
      have hlhs_ge : 0 ≤ (2 * η - 1) * (s_k 0).1 1 := mul_nonneg (by linarith) (hx_nn 0 1)
      linarith
    obtain ⟨n₀, hn₀⟩ := hex0
    refine ⟨n₀, fun k hk ↦ ?_⟩
    suffices hstep_ineq : (1 - η) * (s_k k).1 2 ≤ (2 * η - 1) * (s_k k).1 1 by linarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simpa using hn₀
    | succ d ih =>
      have ih' := ih (Nat.le_add_right n₀ d)
      rw [← add_assoc, hstep1, hstep2, ← mul_div_assoc, ← mul_div_assoc]
      have h2α : 0 < 2 * α (n₀ + d) := by linarith [hα_pos (n₀ + d)]
      rw [div_le_div_iff₀ h2α h2α]
      have hsq : (1 - η) * (1 - η) * (s_k (n₀ + d)).1 2 ≤ (1 - η) * (s_k (n₀ + d)).1 2 := by
        have := mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ 1) (hx_nn (n₀ + d) 2)
        nlinarith
      nlinarith
  obtain ⟨n₀, hn₀⟩ := hiii
  refine ⟨hi, hii, ⟨n₀, hn₀⟩, ⟨n₀ + 1, fun k hk ↦ ?_⟩⟩
  have hprev := hn₀ (k - 1) (by omega)
  have hkm1 : k - 1 + 1 = k := by omega
  have hα_le_η : α k ≤ η := by
    rw [← hkm1]
    have h2α : 0 < 2 * α (k - 1) := by linarith [hα_pos (k - 1)]
    have hα_eq : α (k - 1 + 1) =
        (2 * η * (s_k (k - 1)).1 0 + (s_k (k - 1)).1 1 + (1 + η) * (s_k (k - 1)).1 2) /
          (2 * α (k - 1)) := by
      dsimp [α]; rw [hstep0, hstep1, hstep2, ← add_div, ← add_div]; congr 1; ring
    rw [hα_eq, div_le_iff₀ h2α]
    dsimp [α] at h2α ⊢; linarith
  have h2α : 0 < 2 * α k := by linarith [hα_pos k]
  rw [ge_iff_le, hstep0, le_div_iff₀ h2α]
  nlinarith [hx_nn k 0, hx_nn k 2]

end Proposition3_2

section Remark3_3

/-- Remark 3.3: for `1 / 2 ≤ η < 1` and `s ∈ S^{3,1}`, whenever the
three female genotype sequences `x_1^{(k)}, x_2^{(k)}, x_3^{(k)}` converge, the male frequency
`u^{(k)}` converges to a non-zero limit. -/
theorem wolbachia_limit_u_ne_zero {η : ℝ} (hη1 : 1 / 2 ≤ η) (hη2 : η < 1)
    {s : (Fin 3 → ℝ) × ℝ} (hs : s ∈ singleMaleGonosomalSimplex 3)
    {L₁ L₂ L₃ : ℝ}
    (hL₁ : Tendsto (fun k ↦ ((normWolbachiaOp η)^[k] s).1 0) atTop (nhds L₁))
    (hL₂ : Tendsto (fun k ↦ ((normWolbachiaOp η)^[k] s).1 1) atTop (nhds L₂))
    (hL₃ : Tendsto (fun k ↦ ((normWolbachiaOp η)^[k] s).1 2) atTop (nhds L₃)) :
    ∃ L_u : ℝ, Tendsto (fun k ↦ ((normWolbachiaOp η)^[k] s).2) atTop (nhds L_u) ∧ L_u ≠ 0 := by
  let s_k := fun k : ℕ ↦ (normWolbachiaOp η)^[k] s
  have hmem (k : ℕ) : s_k k ∈ singleMaleGonosomalSimplex 3 :=
    wolbachia_iter_mem_simplex hη1 hη2 hs k
  have hu_eq (k : ℕ) : (s_k k).2 = 1 - ((s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2) := by
    linarith [wolbachia_sum_eq_one_of_mem (hmem k)]
  have hu_tendsto : Tendsto (fun k ↦ (s_k k).2) atTop (nhds (1 - (L₁ + L₂ + L₃))) := by
    simp_rw [hu_eq]
    exact tendsto_const_nhds.sub ((hL₁.add hL₂).add hL₃)
  refine ⟨1 - (L₁ + L₂ + L₃), hu_tendsto, fun hLu0 ↦ ?_⟩
  have hsumL : L₁ + L₂ + L₃ = 1 := by linarith
  have hL₁_nn : 0 ≤ L₁ := ge_of_tendsto hL₁
    (Eventually.of_forall fun k ↦ (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 0)
  have hL₂_nn : 0 ≤ L₂ := ge_of_tendsto hL₂
    (Eventually.of_forall fun k ↦ (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 1)
  have hL₃_nn : 0 ≤ L₃ := ge_of_tendsto hL₃
    (Eventually.of_forall fun k ↦ (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 2)
  have hstep_u (k : ℕ) : (s_k (k + 1)).2 =
      ((1 - η) * (2 * (s_k k).1 0 + (s_k k).1 2) + (s_k k).1 1) /
        (2 * ((s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2)) := by
    dsimp only [s_k]; rw [Function.iterate_succ_apply']
    exact normWolbachiaOp_snd_of_u_ne_zero η
      (ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).2.1)
  have hrhs_tendsto : Tendsto (fun k ↦
        ((1 - η) * (2 * (s_k k).1 0 + (s_k k).1 2) + (s_k k).1 1) /
          (2 * ((s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2)))
      atTop (nhds (((1 - η) * (2 * L₁ + L₃) + L₂) / (2 * (L₁ + L₂ + L₃)))) :=
    ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hL₁).add hL₃)).add hL₂).div
      (tendsto_const_nhds.mul ((hL₁.add hL₂).add hL₃)) (by linarith)
  have hlhs_tendsto : Tendsto (fun k ↦ (s_k (k + 1)).2) atTop (nhds 0) :=
    hLu0 ▸ (tendsto_add_atTop_iff_nat 1).mpr hu_tendsto
  simp_rw [hstep_u] at hlhs_tendsto
  have heq0 : ((1 - η) * (2 * L₁ + L₃) + L₂) / (2 * (L₁ + L₂ + L₃)) = 0 :=
    tendsto_nhds_unique hrhs_tendsto hlhs_tendsto
  rw [hsumL, mul_one, div_eq_zero_iff] at heq0
  rcases heq0 with hnum0 | h20
  · nlinarith
  · norm_num at h20

end Remark3_3

section LimitTheorems

private lemma tendsto_state {f : ℕ → (Fin 3 → ℝ) × ℝ} {l₀ l₁ l₂ lu : ℝ}
    (h0 : Tendsto (fun k ↦ (f k).1 0) atTop (nhds l₀))
    (h1 : Tendsto (fun k ↦ (f k).1 1) atTop (nhds l₁))
    (h2 : Tendsto (fun k ↦ (f k).1 2) atTop (nhds l₂))
    (hu : Tendsto (fun k ↦ (f k).2) atTop (nhds lu)) :
    Tendsto f atTop (nhds (![l₀, l₁, l₂], lu)) := by
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i ↦ ?_) hu
  fin_cases i <;> assumption

private lemma wolbachia_branch_zero_two (η : ℝ) {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) (hx0 : s.1 0 = 0) (hx2 : s.1 2 = 0) :
    ∀ k ≥ 1, (normWolbachiaOp η)^[k] s = (![0, 1 / 2, 0], 1 / 2) := by
  have hu_ne : s.2 ≠ 0 := ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp hs).2.1
  have hx1_ne : s.1 1 ≠ 0 := ne_of_gt (by linarith [wolbachia_alpha_pos hs])
  have h1 : normWolbachiaOp η s = (![0, 1 / 2, 0], 1 / 2) := by
    rw [prod_fin3_eq_iff, normWolbachiaOp_fst_zero_of_u_ne_zero η hu_ne,
      normWolbachiaOp_fst_one_of_u_ne_zero η hu_ne,
      normWolbachiaOp_fst_two_of_u_ne_zero η hu_ne,
      normWolbachiaOp_snd_of_u_ne_zero η hu_ne]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hx0, hx2] <;> field_simp [hx1_ne]
  have hfix : normWolbachiaOp η (![0, 1 / 2, 0], 1 / 2) = (![0, 1 / 2, 0], 1 / 2) := by
    rw [prod_fin3_eq_iff, normWolbachiaOp_fst_zero_of_u_ne_zero η (by norm_num),
      normWolbachiaOp_fst_one_of_u_ne_zero η (by norm_num),
      normWolbachiaOp_fst_two_of_u_ne_zero η (by norm_num),
      normWolbachiaOp_snd_of_u_ne_zero η (by norm_num)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [Function.iterate_succ_apply', ih (by omega), hfix]

/-- Theorem 3.4: for `1 / 2 < η < 1` and `s ∈ S^{3,1}`, `\widetilde{V}_η^k(s)` converges to
`(0, 1/2, 0, 1/2)` if `x_1^{(0)} = x_3^{(0)} = 0`, and to `(η, 0, 0, 1 - η)` otherwise. -/
theorem wolbachia_tendsto_interior {η : ℝ} (hη1 : 1 / 2 < η) (hη2 : η < 1)
    {s : (Fin 3 → ℝ) × ℝ} (hs : s ∈ singleMaleGonosomalSimplex 3) :
    Tendsto (fun k ↦ (normWolbachiaOp η)^[k] s) atTop
      (nhds (if s.1 0 = 0 ∧ s.1 2 = 0 then (![0, 1 / 2, 0], 1 / 2) else (![η, 0, 0], 1 - η))) := by
  split_ifs with h02
  · exact tendsto_atTop_of_eventually_const (i₀ := 1)
      (wolbachia_branch_zero_two η hs h02.1 h02.2)
  · let s_k := fun k : ℕ ↦ (normWolbachiaOp η)^[k] s
    have hmem (k : ℕ) : s_k k ∈ singleMaleGonosomalSimplex 3 :=
      wolbachia_iter_mem_simplex (le_of_lt hη1) hη2 hs k
    have hx_nn (k : ℕ) (i : Fin 3) : 0 ≤ (s_k k).1 i :=
      (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 i
    have hu_pos (k : ℕ) : 0 < (s_k k).2 :=
      (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).2.1
    have hα_pos (k : ℕ) : 0 < (s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2 :=
      wolbachia_alpha_pos (hmem k)
    have hstep0 (k : ℕ) : (s_k (k + 1)).1 0 =
        (η * (2 * (s_k k).1 0 + (s_k k).1 2)) /
          (2 * ((s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2)) := by
      dsimp only [s_k]; rw [Function.iterate_succ_apply']
      exact normWolbachiaOp_fst_zero_of_u_ne_zero η (ne_of_gt (hu_pos k))
    have hx0_pos : ∀ k ≥ 1, 0 < (s_k k).1 0 := by
      have hx0_1 : 0 < (s_k 1).1 0 := by
        rw [hstep0 0]
        have h20 : 0 < 2 * s.1 0 + s.1 2 := by
          have h0_nn : 0 ≤ s.1 0 := hx_nn 0 0
          have h2_nn : 0 ≤ s.1 2 := hx_nn 0 2
          by_contra! hle; exact h02 ⟨by linarith, by linarith⟩
        exact div_pos (mul_pos (by linarith) h20) (mul_pos (by norm_num) (hα_pos 0))
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      induction m with
      | zero => exact hx0_1
      | succ m ih =>
        rw [hstep0 (m + 1)]
        exact div_pos (mul_pos (by linarith) (by linarith [ih (by omega), hx_nn (m + 1) 2]))
          (mul_pos (by norm_num) (hα_pos (m + 1)))
    obtain ⟨_, hii, _, ⟨m₀, hm₀⟩⟩ := wolbachia_trajectory_inequalities hη1 hη2 hs
    let N := max m₀ 1
    have hmono0 : Monotone (fun j : ℕ ↦ (s_k (j + N)).1 0) :=
      monotone_nat_of_le_succ fun j ↦ by
        rw [Nat.succ_add]; exact hm₀ (j + N) (le_trans (le_max_left m₀ 1) (Nat.le_add_left N j))
    have hbdd0 : BddAbove (Set.range (fun j : ℕ ↦ (s_k (j + N)).1 0)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨j, rfl⟩
      linarith [wolbachia_sum_eq_one_of_mem (hmem (j + N)), hx_nn (j + N) 1,
        hx_nn (j + N) 2, hu_pos (j + N)]
    let L₁ := ⨆ j : ℕ, (s_k (j + N)).1 0
    have hL₁ : Tendsto (fun k : ℕ ↦ (s_k k).1 0) atTop (nhds L₁) :=
      (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup hmono0 hbdd0)
    have hL₁_pos : 0 < L₁ := by
      have hle : (s_k (0 + N)).1 0 ≤ L₁ := le_ciSup hbdd0 0
      rw [Nat.zero_add] at hle
      exact lt_of_lt_of_le (hx0_pos N (le_max_right m₀ 1)) hle
    have hanti2 : Antitone (fun j : ℕ ↦ (s_k (j + 1)).1 2) :=
      antitone_nat_of_succ_le fun j ↦ by
        rw [Nat.succ_add]; exact (hii (j + 1) (by omega)).2
    have hbdd2 : BddBelow (Set.range (fun j : ℕ ↦ (s_k (j + 1)).1 2)) :=
      ⟨0, by rintro _ ⟨j, rfl⟩; exact hx_nn (j + 1) 2⟩
    let L₃ := ⨅ j : ℕ, (s_k (j + 1)).1 2
    have hL₃ : Tendsto (fun k : ℕ ↦ (s_k k).1 2) atTop (nhds L₃) :=
      (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf hanti2 hbdd2)
    have hx1_formula : ∀ k ≥ 1,
        (s_k k).1 1 =
          (η * (2 * (s_k k).1 0 + (s_k k).1 2)) / (2 * (s_k (k + 1)).1 0) -
            (s_k k).1 0 - (s_k k).1 2 := by
      intro k hk
      have h0_ne : (s_k (k + 1)).1 0 ≠ 0 := ne_of_gt (hx0_pos (k + 1) (by omega))
      have hα_ne : (s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2 ≠ 0 := ne_of_gt (hα_pos k)
      have heq := hstep0 k
      field_simp [h0_ne, hα_ne] at heq ⊢; linarith
    let L₂ := (η * (2 * L₁ + L₃)) / (2 * L₁) - L₁ - L₃
    have hL₁_next : Tendsto (fun k : ℕ ↦ (s_k (k + 1)).1 0) atTop (nhds L₁) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL₁
    have hL₂ : Tendsto (fun k : ℕ ↦ (s_k k).1 1) atTop (nhds L₂) := by
      have hlim_rhs : Tendsto
          (fun k : ℕ ↦ (η * (2 * (s_k k).1 0 + (s_k k).1 2)) / (2 * (s_k (k + 1)).1 0) -
            (s_k k).1 0 - (s_k k).1 2) atTop (nhds L₂) :=
        ((Tendsto.div (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hL₁).add hL₃))
          (tendsto_const_nhds.mul hL₁_next) (by linarith)).sub hL₁).sub hL₃
      exact hlim_rhs.congr' (by
        filter_upwards [eventually_ge_atTop 1] with k hk; exact (hx1_formula k hk).symm)
    obtain ⟨L_u, hLu, hLu_ne⟩ :=
      wolbachia_limit_u_ne_zero (le_of_lt hη1) hη2 hs hL₁ hL₂ hL₃
    let L : (Fin 3 → ℝ) × ℝ := (![L₁, L₂, L₃], L_u)
    have hL_tendsto : Tendsto s_k atTop (nhds L) := tendsto_state hL₁ hL₂ hL₃ hLu
    have hL_mem : L ∈ singleMaleGonosomalSimplex 3 := by
      rw [mem_singleMaleGonosomalSimplex_iff]
      have hL1_nn : 0 ≤ L₁ := ge_of_tendsto hL₁ (Eventually.of_forall fun k ↦ hx_nn k 0)
      have hL2_nn : 0 ≤ L₂ := ge_of_tendsto hL₂ (Eventually.of_forall fun k ↦ hx_nn k 1)
      have hL3_nn : 0 ≤ L₃ := ge_of_tendsto hL₃ (Eventually.of_forall fun k ↦ hx_nn k 2)
      have hLu_nn : 0 ≤ L_u :=
        ge_of_tendsto hLu (Eventually.of_forall fun k ↦ le_of_lt (hu_pos k))
      have hsum_one : L₁ + L₂ + L₃ + L_u = 1 := tendsto_nhds_unique
        (((hL₁.add hL₂).add hL₃).add hLu)
        (tendsto_const_nhds.congr fun k ↦ (wolbachia_sum_eq_one_of_mem (hmem k)).symm)
      refine ⟨fun i ↦ by fin_cases i <;> simp [L, hL1_nn, hL2_nn, hL3_nn],
        lt_of_le_of_ne hLu_nn (Ne.symm hLu_ne), ?_, ?_⟩ <;>
        · simp [Fin.sum_univ_three, L]; linarith
    have hcont : ContinuousAt (normWolbachiaOp η) L := by
      have hden_ne : 2 * L.2 * (L.1 0 + L.1 1 + L.1 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp
          hL_mem).2.1)) (ne_of_gt (wolbachia_alpha_pos hL_mem))
      refine ContinuousAt.prodMk (continuousAt_pi.mpr fun i ↦ ?_) ?_
      · fin_cases i
        · change ContinuousAt (fun z : (Fin 3 → ℝ) × ℝ ↦ (normWolbachiaOp η z).1 0) L
          simp only [normWolbachiaOp_fst_zero]; fun_prop (disch := exact hden_ne)
        · change ContinuousAt (fun z : (Fin 3 → ℝ) × ℝ ↦ (normWolbachiaOp η z).1 1) L
          simp only [normWolbachiaOp_fst_one]; fun_prop (disch := exact hden_ne)
        · change ContinuousAt (fun z : (Fin 3 → ℝ) × ℝ ↦ (normWolbachiaOp η z).1 2) L
          simp only [normWolbachiaOp_fst_two]; fun_prop (disch := exact hden_ne)
      · change ContinuousAt (fun z : (Fin 3 → ℝ) × ℝ ↦ (normWolbachiaOp η z).2) L
        simp only [normWolbachiaOp_snd]; fun_prop (disch := exact hden_ne)
    have hL_fix : Function.IsFixedPt (normWolbachiaOp η) L := by
      have h1 := hcont.tendsto.comp hL_tendsto
      have h2 : Tendsto (fun k ↦ normWolbachiaOp η (s_k k)) atTop (nhds L) := by
        simpa only [s_k, Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr
          hL_tendsto
      exact tendsto_nhds_unique h1 h2
    rcases (normWolbachiaOp_fixedPoints_simplex hη1 hη2 hL_mem).mp hL_fix with hbad | hgood
    · exfalso; have : L.1 0 = 0 := by rw [hbad]; rfl
      dsimp [L] at this; linarith
    · rwa [hgood] at hL_tendsto

/-- Theorem 3.5: for `η = 1 / 2` and `s ∈ S^{3,1}`, `\widetilde{V}_{1/2}^k(s)` converges to
`\widetilde{V}_{1/2}(s)` if `x_3^{(0)} = 0`, and to
`((x_1^{(1)} + x_3^{(1)}) / (1 + 4 x_3^{(1)}),`
`(1 + 2(x_3^{(1)} - x_1^{(1)})) / (2(1 + 4 x_3^{(1)})), 0, 1 / 2)` otherwise. -/
theorem wolbachia_tendsto_half {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) :
    let s₁ := normWolbachiaOp (1 / 2) s
    Tendsto (fun k ↦ (normWolbachiaOp (1 / 2))^[k] s) atTop
      (nhds (if s.1 2 = 0 then s₁
        else (![(s₁.1 0 + s₁.1 2) / (1 + 4 * s₁.1 2),
                (1 + 2 * (s₁.1 2 - s₁.1 0)) / (2 * (1 + 4 * s₁.1 2)), 0], 1 / 2))) := by
  intro s₁
  let s_k := fun k : ℕ ↦ (normWolbachiaOp (1 / 2))^[k] s
  have hmem (k : ℕ) : s_k k ∈ singleMaleGonosomalSimplex 3 :=
    wolbachia_iter_mem_simplex (le_refl (1 / 2)) (by norm_num) hs k
  have hu_ne (k : ℕ) : (s_k k).2 ≠ 0 :=
    ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).2.1
  have hα_pos (k : ℕ) : 0 < (s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2 :=
    wolbachia_alpha_pos (hmem k)
  have hsum01 : ∀ k ≥ 1, (s_k k).1 0 + (s_k k).1 1 = 1 / 2 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hα_ne : (s_k m).1 0 + (s_k m).1 1 + (s_k m).1 2 ≠ 0 := ne_of_gt (hα_pos m)
    dsimp only [s_k]
    rw [Function.iterate_succ_apply', normWolbachiaOp_fst_zero_of_u_ne_zero (1 / 2) (hu_ne m),
      normWolbachiaOp_fst_one_of_u_ne_zero (1 / 2) (hu_ne m), ← add_div]
    field_simp [hα_ne]; ring
  have hrec0 : ∀ k ≥ 1,
      (s_k (k + 1)).1 0 = ((s_k k).1 0 + (1 / 2) * (s_k k).1 2) / (1 + 2 * (s_k k).1 2) := by
    intro k hk
    have hα_eq : (s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2 = 1 / 2 + (s_k k).1 2 := by
      linarith [hsum01 k hk]
    have hden_ne : 1 + 2 * (s_k k).1 2 ≠ 0 := by
      linarith [(mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 2]
    dsimp only [s_k] at hα_eq hden_ne ⊢
    rw [Function.iterate_succ_apply', normWolbachiaOp_fst_zero_of_u_ne_zero (1 / 2) (hu_ne k),
      hα_eq]
    field_simp [hden_ne]; ring
  have hrec2 : ∀ k ≥ 1,
      (s_k (k + 1)).1 2 = ((1 / 2) * (s_k k).1 2) / (1 + 2 * (s_k k).1 2) := by
    intro k hk
    have hα_eq : (s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2 = 1 / 2 + (s_k k).1 2 := by
      linarith [hsum01 k hk]
    have hden_ne : 1 + 2 * (s_k k).1 2 ≠ 0 := by
      linarith [(mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 2]
    dsimp only [s_k] at hα_eq hden_ne ⊢
    rw [Function.iterate_succ_apply', normWolbachiaOp_fst_two_of_u_ne_zero (1 / 2) (hu_ne k),
      hα_eq]
    field_simp [hden_ne]; ring
  split_ifs with hx2_0
  · have hu0 : s.2 ≠ 0 := hu_ne 0
    have hs1_2 : s₁.1 2 = 0 := by
      dsimp only [s₁]
      rw [normWolbachiaOp_fst_two_of_u_ne_zero (1 / 2) hu0, hx2_0]; simp
    have hconst : ∀ k ≥ 1, s_k k = s₁ := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      induction m with
      | zero => rfl
      | succ m ih =>
        have ih' : s_k (m + 1) = s₁ := ih (by omega)
        rw [Nat.succ_eq_add_one]
        have hprev2 : (s_k (m + 1)).1 2 = 0 := ih' ▸ hs1_2
        have hnext2 : (s_k (m + 1 + 1)).1 2 = 0 := by
          rw [hrec2 (m + 1) (by omega), hprev2]; simp
        have hnext0 : (s_k (m + 1 + 1)).1 0 = s₁.1 0 := by
          rw [hrec0 (m + 1) (by omega), hprev2, ih']; simp
        have hsum1 : s₁.1 0 + s₁.1 1 = 1 / 2 := hsum01 1 (le_refl 1)
        have hnext1 : (s_k (m + 1 + 1)).1 1 = s₁.1 1 := by
          linarith [hsum01 (m + 1 + 1) (by omega), hsum1, hnext0]
        have hsum_s1 : s₁.1 0 + s₁.1 1 + s₁.1 2 + s₁.2 = 1 :=
          wolbachia_sum_eq_one_of_mem (hmem 1)
        have hnext_u : (s_k (m + 1 + 1)).2 = s₁.2 := by
          linarith [wolbachia_sum_eq_one_of_mem (hmem (m + 1 + 1)),
            hsum_s1, hnext0, hnext1, hnext2, hs1_2]
        rw [prod_fin3_eq_iff]
        exact ⟨hnext0, hnext1, hnext2.trans hs1_2.symm, hnext_u⟩
    exact tendsto_atTop_of_eventually_const (i₀ := 1) hconst
  · have hs1_x2_nn : 0 ≤ s₁.1 2 := (mem_singleMaleGonosomalSimplex_iff.mp (hmem 1)).1 2
    have hclosed : ∀ m : ℕ,
        (s_k (m + 1)).1 0 =
          (s₁.1 0 + s₁.1 2 * (1 - (1 / 2 : ℝ) ^ m)) /
            (1 + 4 * s₁.1 2 * (1 - (1 / 2 : ℝ) ^ m)) ∧
        (s_k (m + 1)).1 2 =
          ((1 / 2 : ℝ) ^ m * s₁.1 2) /
            (1 + 4 * s₁.1 2 * (1 - (1 / 2 : ℝ) ^ m)) := by
      intro m
      induction m with
      | zero => simp [s_k, s₁]
      | succ m ih =>
        obtain ⟨ih0, ih2⟩ := ih
        have h1m : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hDm_ne : 1 + 4 * s₁.1 2 * (1 - (1 / 2 : ℝ) ^ m) ≠ 0 := by nlinarith
        have h1m1 : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hDm1_ne : 1 + 4 * s₁.1 2 * (1 - (1 / 2 : ℝ) ^ (m + 1)) ≠ 0 := by nlinarith
        have hstep_den : 1 + 2 * (s_k (m + 1)).1 2 =
            (1 + 4 * s₁.1 2 * (1 - (1 / 2 : ℝ) ^ (m + 1))) /
              (1 + 4 * s₁.1 2 * (1 - (1 / 2 : ℝ) ^ m)) := by
          rw [ih2]; field_simp [hDm_ne]; ring
        refine ⟨?_, ?_⟩
        · rw [hrec0 (m + 1) (by omega), hstep_den, ih0, ih2]
          field_simp [hDm_ne, hDm1_ne]; ring
        · rw [hrec2 (m + 1) (by omega), hstep_den, ih2]
          field_simp [hDm_ne, hDm1_ne]; ring
    have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hden_lim : Tendsto (fun m : ℕ ↦ 1 + 4 * s₁.1 2 * (1 - (1 / 2 : ℝ) ^ m)) atTop
        (nhds (1 + 4 * s₁.1 2)) := by
      convert tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)) using 2
      ring
    have hden_ne : 1 + 4 * s₁.1 2 ≠ 0 := by linarith
    have hL0_shift : Tendsto (fun m : ℕ ↦ (s_k (m + 1)).1 0) atTop
        (nhds ((s₁.1 0 + s₁.1 2) / (1 + 4 * s₁.1 2))) := by
      simp_rw [fun m ↦ (hclosed m).1]
      have hnum : Tendsto (fun m : ℕ ↦ s₁.1 0 + s₁.1 2 * (1 - (1 / 2 : ℝ) ^ m)) atTop
          (nhds (s₁.1 0 + s₁.1 2)) := by
        convert tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)) using 2
        ring
      exact hnum.div hden_lim hden_ne
    have hL2_shift : Tendsto (fun m : ℕ ↦ (s_k (m + 1)).1 2) atTop (nhds 0) := by
      simp_rw [fun m ↦ (hclosed m).2]
      have hnum : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * s₁.1 2) atTop (nhds 0) := by
        convert hpow.mul tendsto_const_nhds using 2; ring
      convert hnum.div hden_lim hden_ne using 2; ring
    have hL0 : Tendsto (fun k : ℕ ↦ (s_k k).1 0) atTop
        (nhds ((s₁.1 0 + s₁.1 2) / (1 + 4 * s₁.1 2))) :=
      (tendsto_add_atTop_iff_nat 1).mp hL0_shift
    have hL2 : Tendsto (fun k : ℕ ↦ (s_k k).1 2) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hL2_shift
    have hL1_shift : Tendsto (fun m : ℕ ↦ (s_k (m + 1)).1 1) atTop
        (nhds ((1 + 2 * (s₁.1 2 - s₁.1 0)) / (2 * (1 + 4 * s₁.1 2)))) := by
      simp_rw [show ∀ m : ℕ, (s_k (m + 1)).1 1 = 1 / 2 - (s_k (m + 1)).1 0 from
        fun m ↦ by linarith [hsum01 (m + 1) (by omega)]]
      have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hL0_shift
      rwa [show (1 / 2 : ℝ) - (s₁.1 0 + s₁.1 2) / (1 + 4 * s₁.1 2) =
        (1 + 2 * (s₁.1 2 - s₁.1 0)) / (2 * (1 + 4 * s₁.1 2)) by field_simp [hden_ne]; ring] at hlim
    have hL1 : Tendsto (fun k : ℕ ↦ (s_k k).1 1) atTop
        (nhds ((1 + 2 * (s₁.1 2 - s₁.1 0)) / (2 * (1 + 4 * s₁.1 2)))) :=
      (tendsto_add_atTop_iff_nat 1).mp hL1_shift
    have hLu : Tendsto (fun k : ℕ ↦ (s_k k).2) atTop (nhds (1 / 2)) := by
      simp_rw [show ∀ k : ℕ, (s_k k).2 = 1 - ((s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2) from
        fun k ↦ by linarith [wolbachia_sum_eq_one_of_mem (hmem k)]]
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hL0.add hL1).add hL2)
      rwa [show (1 : ℝ) - ((s₁.1 0 + s₁.1 2) / (1 + 4 * s₁.1 2) +
          (1 + 2 * (s₁.1 2 - s₁.1 0)) / (2 * (1 + 4 * s₁.1 2)) + 0) = 1 / 2 by
        field_simp [hden_ne]; ring] at hlim
    exact tendsto_state hL0 hL1 hL2 hLu

/-- Lemma 3.6: for `η = 1`, `{s ∈ S^{3,1} | 0 < s.1 1}` is invariant under `\widetilde{V}_1` and
contains every invariant subset `T ⊆ S^{3,1}`. -/
theorem wolbachia_largest_invariant_one :
    Set.MapsTo (normWolbachiaOp 1)
      {s ∈ singleMaleGonosomalSimplex 3 | 0 < s.1 1}
      {s ∈ singleMaleGonosomalSimplex 3 | 0 < s.1 1} ∧
    ∀ T : Set ((Fin 3 → ℝ) × ℝ),
      T ⊆ singleMaleGonosomalSimplex 3 →
      Set.MapsTo (normWolbachiaOp 1) T T →
      T ⊆ {s ∈ singleMaleGonosomalSimplex 3 | 0 < s.1 1} := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨hs, hx1_pos⟩
    have hu_ne : s.2 ≠ 0 := ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp hs).2.1
    have hα_pos : 0 < s.1 0 + s.1 1 + s.1 2 := wolbachia_alpha_pos hs
    have hx0_nn : 0 ≤ s.1 0 := (mem_singleMaleGonosomalSimplex_iff.mp hs).1 0
    have hx2_nn : 0 ≤ s.1 2 := (mem_singleMaleGonosomalSimplex_iff.mp hs).1 2
    have h0 : (normWolbachiaOp 1 s).1 0 =
        (2 * s.1 0 + s.1 2) / (2 * (s.1 0 + s.1 1 + s.1 2)) := by
      rw [normWolbachiaOp_fst_zero_of_u_ne_zero 1 hu_ne]; ring
    have h1 : (normWolbachiaOp 1 s).1 1 = s.1 1 / (2 * (s.1 0 + s.1 1 + s.1 2)) := by
      rw [normWolbachiaOp_fst_one_of_u_ne_zero 1 hu_ne]; ring
    have h2 : (normWolbachiaOp 1 s).1 2 = s.1 2 / (2 * (s.1 0 + s.1 1 + s.1 2)) := by
      rw [normWolbachiaOp_fst_two_of_u_ne_zero 1 hu_ne]; ring
    have hu : (normWolbachiaOp 1 s).2 = s.1 1 / (2 * (s.1 0 + s.1 1 + s.1 2)) := by
      rw [normWolbachiaOp_snd_of_u_ne_zero 1 hu_ne]; ring
    have hx1'_pos : 0 < (normWolbachiaOp 1 s).1 1 :=
      h1 ▸ div_pos hx1_pos (mul_pos (by norm_num) hα_pos)
    refine ⟨?_, hx1'_pos⟩
    rw [mem_singleMaleGonosomalSimplex_iff]
    refine ⟨fun i ↦ ?_, by rw [hu, ← h1]; exact hx1'_pos, ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ (normWolbachiaOp 1 s).1 0; rw [h0]; positivity
      · exact le_of_lt hx1'_pos
      · change 0 ≤ (normWolbachiaOp 1 s).1 2; rw [h2]; positivity
    · simp only [Fin.sum_univ_three]
      linarith [show 0 ≤ (normWolbachiaOp 1 s).1 0 by rw [h0]; positivity,
        show 0 ≤ (normWolbachiaOp 1 s).1 2 by rw [h2]; positivity]
    · simp only [Fin.sum_univ_three]
      rw [h0, h1, h2, hu, ← add_div, ← add_div, ← add_div]
      have hα_ne : s.1 0 + s.1 1 + s.1 2 ≠ 0 := ne_of_gt hα_pos
      field_simp [hα_ne]; ring
  · intro T hT hmaps s hsT
    have hs : s ∈ singleMaleGonosomalSimplex 3 := hT hsT
    refine ⟨hs, lt_of_le_of_ne ((mem_singleMaleGonosomalSimplex_iff.mp hs).1 1) fun hx1_0 ↦ ?_⟩
    have hu1_pos : 0 < (normWolbachiaOp 1 s).2 :=
      (mem_singleMaleGonosomalSimplex_iff.mp (hT (hmaps hsT))).2.1
    rw [normWolbachiaOp_snd_of_u_ne_zero 1
      (ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp hs).2.1), ← hx1_0] at hu1_pos
    simp at hu1_pos

/-- Theorem 3.7: for `η = 1` and `s ∈ S^{3,1}` with `x_2^{(0)} > 0`, `\widetilde{V}_1^k(s)`
converges to `(0, 1/2, 0, 1/2)` if `x_1^{(0)} = x_3^{(0)} = 0`, and to `(1, 0, 0, 0)`
otherwise. -/
theorem wolbachia_tendsto_one {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) (hx1 : 0 < s.1 1) :
    Tendsto (fun k ↦ (normWolbachiaOp 1)^[k] s) atTop
      (nhds (if s.1 0 = 0 ∧ s.1 2 = 0 then (![0, 1 / 2, 0], 1 / 2) else (![1, 0, 0], 0))) := by
  split_ifs with h02
  · exact tendsto_atTop_of_eventually_const (i₀ := 1)
      (wolbachia_branch_zero_two 1 hs h02.1 h02.2)
  · let s_k := fun k : ℕ ↦ (normWolbachiaOp 1)^[k] s
    have hinv (k : ℕ) : s_k k ∈ {z ∈ singleMaleGonosomalSimplex 3 | 0 < z.1 1} :=
      iterate_mem_of_mapsTo wolbachia_largest_invariant_one.1 ⟨hs, hx1⟩ k
    have hmem (k : ℕ) : s_k k ∈ singleMaleGonosomalSimplex 3 := (hinv k).1
    have hu_ne (k : ℕ) : (s_k k).2 ≠ 0 :=
      ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).2.1
    have hα_pos (k : ℕ) : 0 < (s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2 :=
      wolbachia_alpha_pos (hmem k)
    have hstep0 (k : ℕ) : (s_k (k + 1)).1 0 =
        (2 * (s_k k).1 0 + (s_k k).1 2) / (2 * ((s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2)) := by
      dsimp only [s_k]; rw [Function.iterate_succ_apply', normWolbachiaOp_fst_zero_of_u_ne_zero 1
        (hu_ne k)]; ring
    have hstep1 (k : ℕ) : (s_k (k + 1)).1 1 =
        (s_k k).1 1 / (2 * ((s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2)) := by
      dsimp only [s_k]; rw [Function.iterate_succ_apply', normWolbachiaOp_fst_one_of_u_ne_zero 1
        (hu_ne k)]; ring
    have hstep2 (k : ℕ) : (s_k (k + 1)).1 2 =
        (s_k k).1 2 / (2 * ((s_k k).1 0 + (s_k k).1 1 + (s_k k).1 2)) := by
      dsimp only [s_k]; rw [Function.iterate_succ_apply', normWolbachiaOp_fst_two_of_u_ne_zero 1
        (hu_ne k)]; ring
    have heq_u : ∀ k ≥ 1, (s_k k).2 = (s_k k).1 1 := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      dsimp only [s_k]
      rw [Function.iterate_succ_apply', normWolbachiaOp_snd_of_u_ne_zero 1 (hu_ne m),
        normWolbachiaOp_fst_one_of_u_ne_zero 1 (hu_ne m)]; ring
    have hx1_1_pos : 0 < (s_k 1).1 1 := (hinv 1).2
    have hx1_2_nn : 0 ≤ (s_k 1).1 2 := (mem_singleMaleGonosomalSimplex_iff.mp (hmem 1)).1 2
    have hx1_0_pos : 0 < (s_k 1).1 0 := by
      rw [hstep0 0]
      have h0_nn := (mem_singleMaleGonosomalSimplex_iff.mp hs).1 0
      have h2_nn := (mem_singleMaleGonosomalSimplex_iff.mp hs).1 2
      have h20 : 0 < 2 * s.1 0 + s.1 2 := by
        by_contra! hle; exact h02 ⟨by linarith, by linarith⟩
      exact div_pos h20 (mul_pos (by norm_num) (hα_pos 0))
    let A := (s_k 1).1 0 + (s_k 1).1 2
    let B := (s_k 1).1 1
    have hA_pos : 0 < A := by dsimp [A]; linarith
    have hB_pos : 0 < B := hx1_1_pos
    let D : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ m * A + 2 * B
    have hD_pos (m : ℕ) : 0 < D m := by
      dsimp [D]; have : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) m; nlinarith
    have hclosed : ∀ m ≥ 1,
        (s_k (m + 1)).1 1 = B / D m ∧
        (s_k (m + 1)).1 2 = (s_k 1).1 2 / D m ∧
        (s_k (m + 1)).1 0 = ((2 : ℝ) ^ m * A - (s_k 1).1 2) / D m := by
      intro m hm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      induction r with
      | zero =>
        have hD1_ne : D 1 ≠ 0 := ne_of_gt (hD_pos 1)
        have hα1_ne : (s_k 1).1 0 + (s_k 1).1 1 + (s_k 1).1 2 ≠ 0 := ne_of_gt (hα_pos 1)
        refine ⟨?_, ?_, ?_⟩
        · rw [hstep1 1]; dsimp [D, A, B]; field_simp [hD1_ne, hα1_ne]; ring
        · rw [hstep2 1]; dsimp [D, A, B]; field_simp [hD1_ne, hα1_ne]; ring
        · rw [hstep0 1]; dsimp [D, A, B]; field_simp [hD1_ne, hα1_ne]; ring
      | succ r ih =>
        obtain ⟨ih1, ih2, ih0⟩ := ih (by omega)
        have hDm_ne : D (r + 1) ≠ 0 := ne_of_gt (hD_pos (r + 1))
        have hDm1_ne : D (r + 2) ≠ 0 := ne_of_gt (hD_pos (r + 2))
        have hstep_den : 2 * ((s_k (r + 2)).1 0 + (s_k (r + 2)).1 1 + (s_k (r + 2)).1 2) =
            D (r + 2) / D (r + 1) := by
          rw [ih0, ih1, ih2]; dsimp [D, B]; field_simp [hDm_ne]; ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hstep1 (r + 2), hstep_den, ih1]; field_simp [hDm_ne, hDm1_ne]
        · rw [hstep2 (r + 2), hstep_den, ih2]; field_simp [hDm_ne, hDm1_ne]
        · rw [hstep0 (r + 2), hstep_den, ih0, ih2]; dsimp [D]
          field_simp [hDm_ne, hDm1_ne]; ring
    have hD_tendsto : Tendsto D atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num) : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m)
        atTop atTop).atTop_mul_const hA_pos).atTop_add tendsto_const_nhds
    have hL1 : Tendsto (fun k : ℕ ↦ (s_k k).1 1) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).mp ((tendsto_const_nhds.div_atTop hD_tendsto).congr' (by
        filter_upwards [eventually_ge_atTop 1] with m hm; exact (hclosed m hm).1.symm))
    have hL2 : Tendsto (fun k : ℕ ↦ (s_k k).1 2) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).mp ((tendsto_const_nhds.div_atTop hD_tendsto).congr' (by
        filter_upwards [eventually_ge_atTop 1] with m hm; exact (hclosed m hm).2.1.symm))
    have hLu : Tendsto (fun k : ℕ ↦ (s_k k).2) atTop (nhds 0) :=
      hL1.congr' (by filter_upwards [eventually_ge_atTop 1] with k hk; exact (heq_u k hk).symm)
    have hL0 : Tendsto (fun k : ℕ ↦ (s_k k).1 0) atTop (nhds 1) := by
      simp_rw [show ∀ k : ℕ, (s_k k).1 0 = 1 - ((s_k k).1 1 + (s_k k).1 2 + (s_k k).2) from
        fun k ↦ by linarith [wolbachia_sum_eq_one_of_mem (hmem k)]]
      simpa using tendsto_const_nhds.sub ((hL1.add hL2).add hLu)
    exact tendsto_state hL0 hL1 hL2 hLu

end LimitTheorems

end Papers.arxiv_2502_06299
