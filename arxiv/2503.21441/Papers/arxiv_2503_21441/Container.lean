module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Seth, "A Tolerant Independent Set
   Tester", arXiv:2503.21441, https://arxiv.org/abs/2503.21441. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21441.Revision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Container Lemma for Sparse Subgraphs

This module formalizes Section 4.5 (`sect:proofGCL`, `main.tex:728-802`) of Cameron Seth,
*A Tolerant Independent Set Tester* (`arXiv:2503.21441`):

* `Papers.arxiv_2503_21441.graph_container_lemma`: Lemma `lem:GCL` (`main.tex:222-233`,
  restated `main.tex:733`), the Graph Container Lemma for Sparse Subgraphs.
-/

public section

namespace Papers.arxiv_2503_21441

open SimpleGraph Finset

section GCL

variable {V : Type*} [Fintype V]

/-- Positivity of `|J|`, `n = |V|`, and `ρ n` for a nonempty vertex subset `J`. -/
private lemma gcl_pos_scales {ρ n : ℝ} (hρ0 : 0 < ρ) {J : Finset V} (hJ : J.Nonempty)
    (hn : n = (Fintype.card V : ℝ)) :
    (0 : ℝ) < (J.card : ℝ) ∧ 0 < n ∧ 0 < ρ * n := by
  subst hn
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨hJ.choose⟩
  exact ⟨hJpos, hn_pos, mul_pos hρ0 hn_pos⟩

/-- Final-container cardinality bound (`main.tex:741`): when `G` is `ε`-far from `HasRhoIndepSet`
and `|E(C_{|F|})| ≤ ε n² / 4`, the final container satisfies
`|C_{|F|}| ≤ (1 - ε / (2 ρ²)) ρ n` and `1 ≤ |F|`. -/
private theorem gcl_final_card_bound {G : SimpleGraph V} {ρ ε ℓ : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    {J : Finset V} (hJ : J.Nonempty)
    (hfinal_edge :
      (inducedEdgeCount G
        (containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ)
          (fingerprintGen G ρ ε ℓ J hJ).length) : ℝ) ≤
        ε * (Fintype.card V : ℝ) ^ 2 / 4) :
    let F := fingerprintGen G ρ ε ℓ J hJ
    let C := containerAt G Finset.univ F
    ((C F.length).card : ℝ) ≤ (1 - ε / (2 * ρ ^ 2)) * (ρ * (Fintype.card V : ℝ)) ∧
      1 ≤ F.length := by
  classical
  intro F C
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos_nat : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨hJ.choose⟩
  have hn_pos : 0 < n := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast hn_pos_nat
  have hρn_pos : 0 < ρ * n := mul_pos hρ0 hn_pos
  set k : ℕ := ⌊ρ * n⌋₊
  have hk2 : 2 ≤ k := two_le_floor_rho_mul_card_of_isEpsFar hfar hε hρ1 hn_pos_nat
  have hk_le_ρn : (k : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
  have hCend_lt_k : (C F.length).card < k := by
    by_contra hge
    push Not at hge
    obtain ⟨U, hUC, hUk⟩ := Finset.exists_subset_card_eq hge
    have hfar_U := (isEpsFar_hasRhoIndepSet_iff G ρ ε).mp hfar U hUk
    have hmono : (inducedEdgeCount G U : ℝ) ≤ (inducedEdgeCount G (C F.length) : ℝ) := by
      exact_mod_cast inducedEdgeCount_mono G hUC
    have : 0 < ε * n ^ 2 := by positivity
    linarith
  have hCend_bound : ((C F.length).card : ℝ) ≤ (1 - ε / (2 * ρ ^ 2)) * (ρ * n) := by
    by_contra hgt
    push Not at hgt
    have hdiff_le : k - (C F.length).card ≤ (Finset.univ \ C F.length).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hk_le_n : k ≤ Fintype.card V :=
        Nat.floor_le_of_le (by nlinarith only [hρ1, hn_pos])
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff_le
    have hdisj : Disjoint (C F.length) B :=
      Disjoint.mono_right hBsub Finset.disjoint_sdiff
    have hUcard : (C F.length ∪ B).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
    have hfar_U := (isEpsFar_hasRhoIndepSet_iff G ρ ε).mp hfar (C F.length ∪ B) hUcard
    have hUle : (inducedEdgeCount G (C F.length ∪ B) : ℝ) ≤
        (inducedEdgeCount G (C F.length) : ℝ) + (B.card : ℝ) * (k : ℝ) := by
      have h := inducedEdgeCount_union_le G hdisj
      rw [hUcard] at h
      exact_mod_cast h
    have hB_lt : (B.card : ℝ) < (ε / (2 * ρ ^ 2)) * (ρ * n) := by
      have hBc : (B.card : ℝ) = (k : ℝ) - ((C F.length).card : ℝ) := by
        rw [hBcard, Nat.cast_sub hCend_lt_k.le]
      linarith
    have hBk : (B.card : ℝ) * (k : ℝ) ≤ ε * n ^ 2 / 2 := by
      have h1 : (B.card : ℝ) * (k : ℝ) ≤ ((ε / (2 * ρ ^ 2)) * (ρ * n)) * (ρ * n) :=
        mul_le_mul hB_lt.le hk_le_ρn (Nat.cast_nonneg _) (by positivity)
      have h2 : ((ε / (2 * ρ ^ 2)) * (ρ * n)) * (ρ * n) = ε * n ^ 2 / 2 := by
        field_simp [hρ0.ne']
      linarith
    have : 0 < ε * n ^ 2 := by positivity
    linarith
  have hF_pos : 1 ≤ F.length := by
    by_contra h0
    have hnil : F.length = 0 := by omega
    have hC0 : (C F.length).card = Fintype.card V := by
      rw [hnil]
      simp only [C, containerAt_zero, Finset.card_univ]
    have h1 : n ≤ (1 - ε / (2 * ρ ^ 2)) * (ρ * n) := by
      have := hCend_bound
      rwa [hC0] at this
    have h2 : (1 - ε / (2 * ρ ^ 2)) * (ρ * n) < ρ * n := by
      have : 0 < (ε / (2 * ρ ^ 2)) * (ρ * n) := by positivity
      linarith
    have h3 : ρ * n ≤ n := by nlinarith only [hρ1, hn_pos]
    linarith
  exact ⟨hCend_bound, hF_pos⟩

/-- Pre-threshold contraction (`main.tex:750-775`): for `tStar ≥ 1` where `|C_t| > ρ n` for all
`t < tStar`, choosing `k₀ < tStar` minimizing `rOf k = mrr(C_k) |J| / (|C_k| - (1 - 2α) ρ n)`
gives `r = rOf k₀ > √ℓ / (16 L)`, plus the pre-threshold loss and length bounds. -/
private theorem gcl_pre_threshold_bounds [DecidableEq V] {G : SimpleGraph V} {ρ ε ℓ : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε < ρ ^ 2 / 2) (hℓ : 16 ≤ ℓ)
    {J : Finset V} (hJ : J.Nonempty)
    {tStar : ℕ} (ht0 : tStar ≠ 0)
    (htStar_le : tStar ≤ (fingerprintGen G ρ ε ℓ J hJ).length)
    (htStar_min : ∀ t < tStar,
      ρ * (Fintype.card V : ℝ) <
        ((containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ) t).card : ℝ))
    (hmrr_weak : ∀ k < (fingerprintGen G ρ ε ℓ J hJ).length,
      Real.sqrt ℓ *
          max ((containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ) k).card : ℝ)
            (ρ * (Fintype.card V : ℝ)) /
          (16 * Real.logb 2 (8 * ρ / ε) * (J.card : ℝ)) ≤
        mrr G ρ ε ℓ J (containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ) k))
    (hα_ge : ε / (2 * ρ ^ 2) ≤
      1 - ((containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ)
            (fingerprintGen G ρ ε ℓ J hJ).length).card : ℝ) / (ρ * (Fintype.card V : ℝ)))
    (hα_half :
      1 - ((containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ)
            (fingerprintGen G ρ ε ℓ J hJ).length).card : ℝ) / (ρ * (Fintype.card V : ℝ)) <
        1 / 2) :
    let F := fingerprintGen G ρ ε ℓ J hJ
    let C := containerAt G Finset.univ F
    let n : ℝ := (Fintype.card V : ℝ)
    let L : ℝ := Real.logb 2 (8 * ρ / ε)
    let α : ℝ := 1 - ((C F.length).card : ℝ) / (ρ * n)
    ∃ k₀ < tStar,
      let r : ℝ :=
        (mrr G ρ ε ℓ J (C k₀) * (J.card : ℝ)) / (((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n))
      Real.sqrt ℓ / (16 * L) < r ∧
        (((J.card - (C tStar ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)) ≤
          Real.logb 2 (2 * ρ / ε) / r ∧
        (tStar : ℝ) ≤ (Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε)) / (r * ε) := by
  intro F C n L α
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ.le
  have hLpos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hJpos, hn_pos, hρn_pos⟩ := gcl_pos_scales (n := n) hρ0 hJ rfl
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hCend_eq_α : ((C F.length).card : ℝ) = (1 - α) * (ρ * n) := by
    simp only [α]
    field_simp [hρn_pos.ne']
    ring
  have h1sub2α_pos : 0 < (1 - 2 * α) * (ρ * n) := mul_pos (by linarith) hρn_pos
  let rOf : ℕ → ℝ := fun k ↦
    (mrr G ρ ε ℓ J (C k) * (J.card : ℝ)) / (((C k).card : ℝ) - (1 - 2 * α) * (ρ * n))
  have hr_range_ne : (Finset.range tStar).Nonempty := Finset.nonempty_range_iff.mpr ht0
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
    Finset.exists_min_image (Finset.range tStar) rOf hr_range_ne
  have hk₀_lt : k₀ < tStar := Finset.mem_range.mp hk₀_mem
  set r : ℝ := rOf k₀
  have hr_gt : Real.sqrt ℓ / (16 * L) < r := by
    have hk₀_F : k₀ < F.length := lt_of_lt_of_le hk₀_lt htStar_le
    have hmrr_k0 := hmrr_weak k₀ hk₀_F
    have hCk0_gt : ρ * n < ((C k₀).card : ℝ) := htStar_min k₀ hk₀_lt
    have hmaxC : max ((C k₀).card : ℝ) (ρ * n) = ((C k₀).card : ℝ) := max_eq_left hCk0_gt.le
    rw [hmaxC] at hmrr_k0
    have hden_pos : 0 < ((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n) := by
      have : (1 - 2 * α) * (ρ * n) < ρ * n := by nlinarith only [hα_pos, hρn_pos]
      linarith
    have hden_lt : ((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n) < ((C k₀).card : ℝ) := by linarith
    have hnum_ge : (Real.sqrt ℓ / (16 * L)) * ((C k₀).card : ℝ) ≤
        mrr G ρ ε ℓ J (C k₀) * (J.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hmrr_k0 hJpos.le
      have heq : Real.sqrt ℓ * ((C k₀).card : ℝ) / (16 * L * (J.card : ℝ)) * (J.card : ℝ) =
          (Real.sqrt ℓ / (16 * L)) * ((C k₀).card : ℝ) := by
        rw [← div_div, div_mul_cancel₀ _ hJpos.ne', mul_div_right_comm]
      linarith
    simp only [r, rOf]
    rw [lt_div_iff₀ hden_pos]
    have hlt1 : (Real.sqrt ℓ / (16 * L)) * (((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n)) <
        (Real.sqrt ℓ / (16 * L)) * ((C k₀).card : ℝ) :=
      mul_lt_mul_of_pos_left hden_lt (by positivity)
    linarith
  have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
  let β : ℕ → ℝ := fun k ↦
    (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)
  let δ : ℕ → ℝ := fun k ↦ r * max (β k) (ε / (Real.sqrt ℓ * ρ ^ 2))
  have hstep_mult : ∀ k < tStar,
      ((C (k + 1)).card : ℝ) - (1 - 2 * α) * (ρ * n) ≤
        (1 - δ k) * (((C k).card : ℝ) - (1 - 2 * α) * (ρ * n)) := by
    intro k hk
    have hk_F : k < F.length := lt_of_lt_of_le hk htStar_le
    have hspec := fingerprintGen_step_spec G ρ ε ℓ hJ k hk_F
    have hprog := step_progress_of_chooseBestStep G ρ ε ℓ hJ (C k) hε hρ0 (by linarith)
    have hsucc : C (k + 1) = applyOp G (C k) (chooseBestStep G ρ ε ℓ J (C k) hJ) := by
      change containerAt G Finset.univ F (k + 1) = _
      rw [containerAt_succ G Finset.univ F hk_F, hspec.2]
    rw [← hsucc] at hprog
    have hle_sub : (C (k + 1)).card ≤ (C k).card :=
      Finset.card_le_card (containerAt_antitone G Finset.univ F (Nat.le_succ k))
    rw [Nat.cast_sub hle_sub] at hprog
    have hden_pos : 0 < ((C k).card : ℝ) - (1 - 2 * α) * (ρ * n) := by
      have hCk_gt : ρ * n < ((C k).card : ℝ) := htStar_min k hk
      nlinarith only [hCk_gt, hα_pos, hρn_pos]
    have hr_le : r ≤ rOf k := hk₀_min k (Finset.mem_range.mpr hk)
    have hmrr_ge : r * (((C k).card : ℝ) - (1 - 2 * α) * (ρ * n)) / (J.card : ℝ) ≤
        mrr G ρ ε ℓ J (C k) := by
      simp only [rOf] at hr_le
      exact (div_le_iff₀ hJpos).mpr ((le_div_iff₀ hden_pos).mp hr_le)
    have hmax_eq :
        max (β k) (ε / (Real.sqrt ℓ * ρ ^ 2)) * (J.card : ℝ) =
          max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ)
            (stepThreshold ρ ε ℓ J) := by
      simp only [β]
      rw [max_mul_of_nonneg _ _ hJpos.le, div_mul_cancel₀ _ hJpos.ne', stepThreshold_eq]
    have hnn : 0 ≤ max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ)
        (stepThreshold ρ ε ℓ J) :=
      le_trans (stepThreshold_nonneg hε.le J) (le_max_right _ _)
    have hdiff_ge : δ k * (((C k).card : ℝ) - (1 - 2 * α) * (ρ * n)) ≤
        ((C k).card : ℝ) - ((C (k + 1)).card : ℝ) := by
      calc
        δ k * (((C k).card : ℝ) - (1 - 2 * α) * (ρ * n))
            = (r * (((C k).card : ℝ) - (1 - 2 * α) * (ρ * n)) / (J.card : ℝ)) *
                (max (β k) (ε / (Real.sqrt ℓ * ρ ^ 2)) * (J.card : ℝ)) := by
              symm
              rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hJpos.ne']
              dsimp only [δ]
              ring
        _ = (r * (((C k).card : ℝ) - (1 - 2 * α) * (ρ * n)) / (J.card : ℝ)) *
              max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ)
                (stepThreshold ρ ε ℓ J) := by rw [hmax_eq]
        _ ≤ mrr G ρ ε ℓ J (C k) *
              max (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ)
                (stepThreshold ρ ε ℓ J) := mul_le_mul_of_nonneg_right hmrr_ge hnn
        _ ≤ ((C k).card : ℝ) - ((C (k + 1)).card : ℝ) := hprog
    linarith
  have hprod_le : ∀ m ≤ tStar,
      ((C m).card : ℝ) - (1 - 2 * α) * (ρ * n) ≤
        Real.exp (-(∑ k ∈ Finset.range m, δ k)) * (n - (1 - 2 * α) * (ρ * n)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [C, containerAt_zero, Finset.card_univ, Finset.range_zero, Finset.sum_empty,
        neg_zero, Real.exp_zero, one_mul, n]
      exact le_rfl
    | succ m ih =>
      have hm_lt : m < tStar := by omega
      have h1 := hstep_mult m hm_lt
      have hCm1_ge : α * (ρ * n) ≤ ((C (m + 1)).card : ℝ) - (1 - 2 * α) * (ρ * n) := by
        have hsub : (C F.length).card ≤ (C (m + 1)).card :=
          Finset.card_le_card (containerAt_antitone G Finset.univ F
            (Nat.le_trans (Nat.succ_le_of_lt hm_lt) htStar_le))
        have hcast : ((C F.length).card : ℝ) ≤ ((C (m + 1)).card : ℝ) := by exact_mod_cast hsub
        linarith [hCend_eq_α]
      have hCm_pos : 0 < ((C m).card : ℝ) - (1 - 2 * α) * (ρ * n) := by
        have hCk_gt : ρ * n < ((C m).card : ℝ) := htStar_min m hm_lt
        nlinarith only [hCk_gt, hα_pos, hρn_pos]
      have h1sub_nn : 0 ≤ 1 - δ m := by
        nlinarith only [h1, hCm1_ge, hCm_pos, mul_pos hα_pos hρn_pos]
      have hexp1 : 1 - δ m ≤ Real.exp (-(δ m)) := by linarith [Real.add_one_le_exp (-(δ m))]
      have hrec := ih (by omega)
      rw [Finset.sum_range_succ, neg_add, Real.exp_add]
      calc
        ((C (m + 1)).card : ℝ) - (1 - 2 * α) * (ρ * n)
            ≤ (1 - δ m) * (((C m).card : ℝ) - (1 - 2 * α) * (ρ * n)) := h1
        _ ≤ Real.exp (-(δ m)) * (((C m).card : ℝ) - (1 - 2 * α) * (ρ * n)) :=
              mul_le_mul_of_nonneg_right hexp1 hCm_pos.le
        _ ≤ Real.exp (-(δ m)) *
              (Real.exp (-(∑ k ∈ Finset.range m, δ k)) * (n - (1 - 2 * α) * (ρ * n))) :=
              mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le
        _ = Real.exp (-(∑ k ∈ Finset.range m, δ k)) * Real.exp (-(δ m)) *
              (n - (1 - 2 * α) * (ρ * n)) := by ring
  have hsum_δ_le : ∑ k ∈ Finset.range tStar, δ k ≤ Real.logb 2 (2 * ρ / ε) := by
    have hbot : (ε / (2 * ρ)) * n ≤ ((C tStar).card : ℝ) - (1 - 2 * α) * (ρ * n) := by
      have hsub : (C F.length).card ≤ (C tStar).card :=
        Finset.card_le_card (containerAt_antitone G Finset.univ F htStar_le)
      have hcast : ((C F.length).card : ℝ) ≤ ((C tStar).card : ℝ) := by exact_mod_cast hsub
      have heq : (ε / (2 * ρ ^ 2)) * (ρ * n) = (ε / (2 * ρ)) * n := by field_simp [hρ0.ne']
      have hα_mul : (ε / (2 * ρ)) * n ≤ α * (ρ * n) := by
        rw [← heq]
        exact mul_le_mul_of_nonneg_right hα_ge hρn_pos.le
      linarith [hCend_eq_α]
    have htop : n - (1 - 2 * α) * (ρ * n) ≤ n := by linarith
    have hexp_ge : ε / (2 * ρ) ≤ Real.exp (-(∑ k ∈ Finset.range tStar, δ k)) := by
      have h1 := hbot.trans (hprod_le tStar le_rfl)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left htop (Real.exp_pos _).le)
      exact le_of_mul_le_mul_right h2 hn_pos
    have hln := Real.log_le_log (by positivity) hexp_ge
    rw [Real.log_exp] at hln
    have hln_inv : Real.log (2 * ρ / ε) = -Real.log (ε / (2 * ρ)) := by
      rw [Real.log_div (by positivity) hε.ne', Real.log_div hε.ne' (by positivity)]; ring
    have hsum_ln : ∑ k ∈ Finset.range tStar, δ k ≤ Real.log (2 * ρ / ε) := by linarith
    have harg_ge1 : 1 ≤ 2 * ρ / ε := by
      rw [one_le_div hε]; nlinarith only [hρ0, hρ1, hερ]
    have hln_le_logb : Real.log (2 * ρ / ε) ≤ Real.logb 2 (2 * ρ / ε) := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      have hlog2_le1 : Real.log 2 ≤ 1 := le_trans log_two_lt_three_fourths.le (by norm_num)
      have hnn : 0 ≤ Real.log (2 * ρ / ε) := Real.log_nonneg harg_ge1
      nlinarith only [hlog2_le1, hnn]
    exact hsum_ln.trans hln_le_logb
  have hpre_J :
      (((J.card - (C tStar ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)) ≤
        Real.logb 2 (2 * ρ / ε) / r := by
    have hteles :
        (((J.card - (C tStar ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)) =
          ∑ k ∈ Finset.range tStar, β k := by
      have hC0 : C 0 ∩ J = J := by simp only [C, containerAt_zero, Finset.univ_inter]
      have hsub : (C tStar ∩ J).card ≤ J.card :=
        Finset.card_le_card Finset.inter_subset_right
      have ht : ∑ k ∈ Finset.range tStar,
          (((C k ∩ J).card - (C (k + 1) ∩ J).card : ℕ) : ℝ) =
          (J.card : ℝ) - ((C tStar ∩ J).card : ℝ) := by
        have h := Finset.sum_range_sub (fun k ↦ -((C k ∩ J).card : ℝ)) tStar
        simp only [sub_neg_eq_add, neg_add_eq_sub, hC0] at h
        rw [← h]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact Nat.cast_sub (Finset.card_le_card (Finset.inter_subset_inter_right
          (containerAt_antitone G Finset.univ F (Nat.le_succ k))))
      simp only [β, ← Finset.sum_div, ht, Nat.cast_sub hsub]
    rw [hteles, le_div_iff₀ hr_pos, mul_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hsum_δ_le
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hr_pos.le
  have hpre_len : (tStar : ℝ) ≤
      (Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε)) / (r * ε) := by
    have h1 : (tStar : ℝ) * (r * (ε / (Real.sqrt ℓ * ρ ^ 2))) ≤ Real.logb 2 (2 * ρ / ε) := by
      have hconst : (tStar : ℝ) * (r * (ε / (Real.sqrt ℓ * ρ ^ 2))) =
          ∑ _k ∈ Finset.range tStar, r * (ε / (Real.sqrt ℓ * ρ ^ 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hsum_δ_le
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr_pos.le
    rw [le_div_iff₀ (by positivity)]
    have h2 : (tStar : ℝ) * (r * ε) / (Real.sqrt ℓ * ρ ^ 2) ≤ Real.logb 2 (2 * ρ / ε) := by
      have hrew : (tStar : ℝ) * (r * (ε / (Real.sqrt ℓ * ρ ^ 2))) =
          (tStar : ℝ) * (r * ε) / (Real.sqrt ℓ * ρ ^ 2) := by ring
      linarith
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt ℓ * ρ ^ 2)).mp h2
    linarith
  exact ⟨k₀, hk₀_lt, hr_gt, hpre_J, hpre_len⟩

/-- Revision branch of `lem:GCL` (`main.tex:789-798`): when `α ≤ √ℓ / (32 r L)`, applying
`revision_lemma` on `C = C_{|F|}` and `D = C_{k₀}` yields a revised fingerprint
`fp = ⟨F, some (k₀, v)⟩` satisfying all three container guarantees. -/
private theorem gcl_revision_case [DecidableEq V] {G : SimpleGraph V} {ρ ε ℓ : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε < ρ ^ 2 / 2) (hℓ16 : 16 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    {J : Finset V} (hJ : J.Nonempty)
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2)
    (hfinal_edge :
      (inducedEdgeCount G
        (containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ)
          (fingerprintGen G ρ ε ℓ J hJ).length) : ℝ) ≤
        ε * (Fintype.card V : ℝ) ^ 2 / 4)
    (hF_pos : 1 ≤ (fingerprintGen G ρ ε ℓ J hJ).length)
    {k₀ : ℕ} (hk₀_F : k₀ < (fingerprintGen G ρ ε ℓ J hJ).length)
    (hCk0_ge : ρ * (Fintype.card V : ℝ) ≤
      ((containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ) k₀).card : ℝ))
    (hα_ge : ε / (2 * ρ ^ 2) ≤
      1 - ((containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ)
            (fingerprintGen G ρ ε ℓ J hJ).length).card : ℝ) / (ρ * (Fintype.card V : ℝ)))
    (hα_half :
      1 - ((containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ)
            (fingerprintGen G ρ ε ℓ J hJ).length).card : ℝ) / (ρ * (Fintype.card V : ℝ)) <
        1 / 2)
    (hr_gt :
      let F := fingerprintGen G ρ ε ℓ J hJ
      let C := containerAt G Finset.univ F
      let n : ℝ := (Fintype.card V : ℝ)
      let L : ℝ := Real.logb 2 (8 * ρ / ε)
      let α : ℝ := 1 - ((C F.length).card : ℝ) / (ρ * n)
      Real.sqrt ℓ / (16 * L) <
        (mrr G ρ ε ℓ J (C k₀) * (J.card : ℝ)) / (((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n)))
    (hα_le :
      let F := fingerprintGen G ρ ε ℓ J hJ
      let C := containerAt G Finset.univ F
      let n : ℝ := (Fintype.card V : ℝ)
      let L : ℝ := Real.logb 2 (8 * ρ / ε)
      let α : ℝ := 1 - ((C F.length).card : ℝ) / (ρ * n)
      let r : ℝ :=
        (mrr G ρ ε ℓ J (C k₀) * (J.card : ℝ)) / (((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n))
      α ≤ Real.sqrt ℓ / (32 * r * L))
    (htot_J :
      let F := fingerprintGen G ρ ε ℓ J hJ
      let C := containerAt G Finset.univ F
      let n : ℝ := (Fintype.card V : ℝ)
      let L : ℝ := Real.logb 2 (8 * ρ / ε)
      let α : ℝ := 1 - ((C F.length).card : ℝ) / (ρ * n)
      let r : ℝ :=
        (mrr G ρ ε ℓ J (C k₀) * (J.card : ℝ)) / (((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n))
      ((J.card : ℝ) - ((C F.length ∩ J).card : ℝ)) / (J.card : ℝ) ≤
        Real.logb 2 (2 * ρ / ε) / r + 16 * α * L / Real.sqrt ℓ)
    (htot_len :
      let F := fingerprintGen G ρ ε ℓ J hJ
      let C := containerAt G Finset.univ F
      let n : ℝ := (Fintype.card V : ℝ)
      let L : ℝ := Real.logb 2 (8 * ρ / ε)
      let α : ℝ := 1 - ((C F.length).card : ℝ) / (ρ * n)
      let r : ℝ :=
        (mrr G ρ ε ℓ J (C k₀) * (J.card : ℝ)) / (((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n))
      (F.length : ℝ) ≤
        (Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε)) / (r * ε) +
          16 * α * ρ ^ 2 * L / ε) :
    let n : ℝ := (Fintype.card V : ℝ)
    let L : ℝ := Real.logb 2 (8 * ρ / ε)
    ∃ fp : Fingerprint V,
      fp.IsOn J ∧ 1 ≤ fp.seq.length ∧
      let α' : ℝ := 1 - ((containerGen G fp).card : ℝ) / (ρ * n)
      ε / (2 * ρ ^ 2) ≤ α' ∧ α' ≤ 1 ∧
      ((containerGen G fp).card : ℝ) = (1 - α') * (ρ * n) ∧
      (fp.seq.length : ℝ) ≤ (32 * α' * ρ ^ 2 * L ^ 2) / ε ∧
      (1 - (32 * α' * L ^ 2) / Real.sqrt ℓ) * (J.card : ℝ) ≤
        ((J ∩ containerGen G fp).card : ℝ) := by
  intro n L
  let F := fingerprintGen G ρ ε ℓ J hJ
  let C := containerAt G Finset.univ F
  have hFmem : ∀ p ∈ F, p.1 ∈ J := fingerprintGen_mem_J G ρ ε ℓ hJ
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ.le
  have hLpos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hJpos, hn_pos, hρn_pos⟩ := gcl_pos_scales (n := n) hρ0 hJ rfl
  set α : ℝ := 1 - ((C F.length).card : ℝ) / (ρ * n)
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hCend_eq_α : ((C F.length).card : ℝ) = (1 - α) * (ρ * n) := by
    simp only [α]
    field_simp [hρn_pos.ne']
    ring
  set r : ℝ := (mrr G ρ ε ℓ J (C k₀) * (J.card : ℝ)) / (((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n))
  change Real.sqrt ℓ / (16 * L) < r at hr_gt
  change α ≤ Real.sqrt ℓ / (32 * r * L) at hα_le
  change ((J.card : ℝ) - ((C F.length ∩ J).card : ℝ)) / (J.card : ℝ) ≤
    Real.logb 2 (2 * ρ / ε) / r + 16 * α * L / Real.sqrt ℓ at htot_J
  change (F.length : ℝ) ≤
    (Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε)) / (r * ε) +
      16 * α * ρ ^ 2 * L / ε at htot_len
  have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
  have hlog_sub2 : Real.logb 2 (2 * ρ / ε) = L - 2 := by
    have hrew : 8 * ρ / ε = (2 : ℝ) ^ (2 : ℕ) * (2 * ρ / ε) := by ring
    simp only [L]
    rw [hrew, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  have hCD : C F.length ⊆ C k₀ := containerAt_antitone G Finset.univ F hk₀_F.le
  have h2α_le_eta : 2 * α ≤ Real.sqrt ℓ / (16 * r * L) := by
    have hrew : Real.sqrt ℓ / (16 * r * L) = 2 * (Real.sqrt ℓ / (32 * r * L)) := by ring
    linarith [hα_le]
  have hCcard_rev : (1 - Real.sqrt ℓ / (16 * r * L)) * (ρ * n) ≤ ((C F.length).card : ℝ) := by
    rw [hCend_eq_α]
    have hα_le_eta : α ≤ Real.sqrt ℓ / (16 * r * L) := by linarith
    nlinarith only [hα_le_eta, hρn_pos]
  have hmrr_rev : mrr G ρ ε ℓ J (C k₀) ≤
      (r * (((C k₀).card : ℝ) - (1 - Real.sqrt ℓ / (16 * r * L)) * (ρ * n))) / (J.card : ℝ) := by
    have hden_pos : 0 < ((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n) := by
      nlinarith only [hCk0_ge, hα_pos, hρn_pos]
    have heq_r : mrr G ρ ε ℓ J (C k₀) =
        r * (((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n)) / (J.card : ℝ) := by
      simp only [r]
      rw [div_mul_cancel₀ _ hden_pos.ne', mul_div_cancel_right₀ _ hJpos.ne']
    rw [heq_r]
    apply div_le_div_of_nonneg_right _ hJpos.le
    apply mul_le_mul_of_nonneg_left _ hr_pos.le
    nlinarith only [h2α_le_eta, hρn_pos]
  obtain ⟨v, hvJ, γ, hγ_ge, hCrev_le, hJrev_le⟩ :=
    revision_lemma hε hρ0 hρ1 hερ.le hℓ16 hfar hJ hJsparse hCD hfinal_edge hCk0_ge
      hr_gt hCcard_rev hmrr_rev
  let fp : Fingerprint V := ⟨F, some (k₀, v)⟩
  have hfp_on : fp.IsOn J := Fingerprint.isOn_some_iff.mpr ⟨hFmem, hk₀_F, hvJ⟩
  have hCgen : containerGen G fp = C F.length \ higherDegSet G (C k₀) v :=
    containerGen_some G F k₀ v
  set α' : ℝ := 1 - ((containerGen G fp).card : ℝ) / (ρ * n)
  have hγ_le_α' : γ ≤ α' := by
    simp only [α', hCgen]
    have h1 : ((C F.length \ higherDegSet G (C k₀) v).card : ℝ) / (ρ * n) ≤ 1 - γ :=
      (div_le_iff₀ hρn_pos).mpr hCrev_le
    linarith
  have h2α_le_γ : 2 * α ≤ γ := h2α_le_eta.trans hγ_ge
  have hα'_ge : ε / (2 * ρ ^ 2) ≤ α' := by linarith
  have hα'_le1 : α' ≤ 1 := by
    simp only [α']
    have : 0 ≤ ((containerGen G fp).card : ℝ) / (ρ * n) :=
      div_nonneg (Nat.cast_nonneg _) hρn_pos.le
    linarith
  have hCgen_eq : ((containerGen G fp).card : ℝ) = (1 - α') * (ρ * n) := by
    simp only [α']
    field_simp [hρn_pos.ne']
    ring
  have hinv_r : 1 / r ≤ 16 * γ * L / Real.sqrt ℓ := by
    have h1 : Real.sqrt ℓ ≤ γ * (16 * r * L) := (div_le_iff₀ (by positivity)).mp hγ_ge
    rw [div_le_div_iff₀ hr_pos hsqrt_pos]
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 (2 * ρ / ε) := by linarith [hlog_sub2, hL4]
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  refine ⟨fp, hfp_on, hF_pos, hα'_ge, hα'_le1, hCgen_eq, ?_, ?_⟩
  · -- Fingerprint length bound `|F| ≤ 32 α' ρ² L² / ε`
    refine htot_len.trans ?_
    have hterm1 : (Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε)) / (r * ε) ≤
        (16 * γ * ρ ^ 2 * L * (L - 2)) / ε := by
      have h1 := mul_le_mul_of_nonneg_left hinv_r
        (by positivity : (0 : ℝ) ≤ Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε) / ε)
      have hlhs : Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε) / ε * (1 / r) =
          (Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε)) / (r * ε) := by ring
      have hrhs : Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε) / ε *
          (16 * γ * L / Real.sqrt ℓ) = (16 * γ * ρ ^ 2 * L * (L - 2)) / ε := by
        rw [hlog_sub2]
        field_simp [hsqrt_pos.ne', hε.ne']
      linarith
    have hterm2 : 16 * α * ρ ^ 2 * L / ε ≤ 8 * γ * ρ ^ 2 * L / ε := by
      apply div_le_div_of_nonneg_right _ hε.le
      have hfac : 0 ≤ ρ ^ 2 * L := by positivity
      calc
        16 * α * ρ ^ 2 * L = (16 * α) * (ρ ^ 2 * L) := by ring
        _ ≤ (8 * γ) * (ρ ^ 2 * L) := mul_le_mul_of_nonneg_right (by linarith) hfac
        _ = 8 * γ * ρ ^ 2 * L := by ring
    have hcomb : (16 * γ * ρ ^ 2 * L * (L - 2)) / ε + 8 * γ * ρ ^ 2 * L / ε ≤
        (32 * α' * ρ ^ 2 * L ^ 2) / ε := by
      have h1 : (16 * γ * ρ ^ 2 * L * (L - 2)) / ε + 8 * γ * ρ ^ 2 * L / ε ≤
          (16 * γ * ρ ^ 2 * L ^ 2) / ε := by
        have hdiff : (16 * γ * ρ ^ 2 * L ^ 2) / ε -
            ((16 * γ * ρ ^ 2 * L * (L - 2)) / ε + 8 * γ * ρ ^ 2 * L / ε) =
            (24 * γ * ρ ^ 2 * L) / ε := by ring
        have hnn : 0 ≤ (24 * γ * ρ ^ 2 * L) / ε := by positivity
        linarith
      refine h1.trans ?_
      apply div_le_div_of_nonneg_right _ hε.le
      have hfac : 0 ≤ ρ ^ 2 * L ^ 2 := by positivity
      calc
        16 * γ * ρ ^ 2 * L ^ 2 = (16 * γ) * (ρ ^ 2 * L ^ 2) := by ring
        _ ≤ (32 * α') * (ρ ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hfac
        _ = 32 * α' * ρ ^ 2 * L ^ 2 := by ring
    linarith
  · -- Containment bound `|J ∩ C'| ≥ (1 - 32 α' L² / √ℓ) |J|`
    have hterm1 : Real.logb 2 (2 * ρ / ε) / r ≤ 16 * γ * L * (L - 2) / Real.sqrt ℓ := by
      have h1 := mul_le_mul_of_nonneg_left hinv_r hlog_nn
      rw [hlog_sub2] at h1
      have hlhs : (L - 2) * (1 / r) = Real.logb 2 (2 * ρ / ε) / r := by rw [hlog_sub2]; ring
      have hrhs : (L - 2) * (16 * γ * L / Real.sqrt ℓ) = 16 * γ * L * (L - 2) / Real.sqrt ℓ := by
        ring
      linarith
    have hterm2 : 16 * α * L / Real.sqrt ℓ ≤ 8 * γ * L / Real.sqrt ℓ := by
      apply div_le_div_of_nonneg_right _ hsqrt_pos.le
      nlinarith only [h2α_le_γ, hLpos]
    have hbase : ((J.card : ℝ) - ((C F.length ∩ J).card : ℝ)) ≤
        (16 * γ * L ^ 2 / Real.sqrt ℓ) * (J.card : ℝ) := by
      have hfrac : ((J.card : ℝ) - ((C F.length ∩ J).card : ℝ)) / (J.card : ℝ) ≤
          16 * γ * L ^ 2 / Real.sqrt ℓ := by
        have hdiff : 16 * γ * L ^ 2 / Real.sqrt ℓ -
            (16 * γ * L * (L - 2) / Real.sqrt ℓ + 8 * γ * L / Real.sqrt ℓ) =
            24 * γ * L / Real.sqrt ℓ := by ring
        have hnn : 0 ≤ 24 * γ * L / Real.sqrt ℓ := by positivity
        linarith [htot_J, hterm1, hterm2]
      have := mul_le_mul_of_nonneg_right hfrac hJpos.le
      rwa [div_mul_cancel₀ _ hJpos.ne'] at this
    have hcard_split :
        ((C F.length ∩ J).card : ℝ) - ((higherDegSet G (C k₀) v ∩ J).card : ℝ) ≤
          ((J ∩ containerGen G fp).card : ℝ) := by
      rw [hCgen]
      have hsub : (C F.length ∩ J) \ (higherDegSet G (C k₀) v ∩ J) ⊆
          J ∩ (C F.length \ higherDegSet G (C k₀) v) := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hu ⊢
        exact ⟨hu.1.2, hu.1.1, fun hH ↦ hu.2 ⟨hH, hu.1.2⟩⟩
      have hle_nat : (C F.length ∩ J).card - (higherDegSet G (C k₀) v ∩ J).card ≤
          (J ∩ (C F.length \ higherDegSet G (C k₀) v)).card :=
        (Finset.le_card_sdiff _ _).trans (Finset.card_le_card hsub)
      by_cases hcmp : (higherDegSet G (C k₀) v ∩ J).card ≤ (C F.length ∩ J).card
      · have := (Nat.cast_le (α := ℝ)).mpr hle_nat
        rwa [Nat.cast_sub hcmp] at this
      · push Not at hcmp
        have : ((C F.length ∩ J).card : ℝ) - ((higherDegSet G (C k₀) v ∩ J).card : ℝ) ≤ 0 := by
          have : ((C F.length ∩ J).card : ℝ) < ((higherDegSet G (C k₀) v ∩ J).card : ℝ) := by
            exact_mod_cast hcmp
          linarith
        exact this.trans (Nat.cast_nonneg _)
    have hγ_α' : 32 * γ * L ^ 2 / Real.sqrt ℓ ≤ 32 * α' * L ^ 2 / Real.sqrt ℓ := by
      apply div_le_div_of_nonneg_right _ hsqrt_pos.le
      have hfac : 0 ≤ L ^ 2 := sq_nonneg L
      calc
        32 * γ * L ^ 2 = (32 * γ) * L ^ 2 := by ring
        _ ≤ (32 * α') * L ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hfac
        _ = 32 * α' * L ^ 2 := by ring
    have hloss : (32 * γ * L ^ 2 / Real.sqrt ℓ) * (J.card : ℝ) ≤
        (32 * α' * L ^ 2 / Real.sqrt ℓ) * (J.card : ℝ) :=
      mul_le_mul_of_nonneg_right hγ_α' hJpos.le
    have hsum16 : (16 * γ * L ^ 2 / Real.sqrt ℓ) * (J.card : ℝ) +
        (16 * γ * L ^ 2 / Real.sqrt ℓ) * (J.card : ℝ) =
        (32 * γ * L ^ 2 / Real.sqrt ℓ) * (J.card : ℝ) := by ring
    linarith [hcard_split, hbase, hJrev_le, hloss, hsum16]

/-- Per-sparse-subset core of `lem:GCL`: every sparse subset `J ⊆ V` admits a fingerprint `fp` on
`J` whose generated container `containerGen G fp` satisfies all size, length, and containment
bounds. -/
private theorem gcl_per_J [DecidableEq V] {G : SimpleGraph V} {ρ ε ℓ : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε < ρ ^ 2 / 2)
    (hℓ : 1024 * (Real.logb 2 (1 / ε)) ^ 4 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    (J : Finset V)
    (hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2) :
    let n : ℝ := (Fintype.card V : ℝ)
    let L : ℝ := Real.logb 2 (8 * ρ / ε)
    ∃ fp : Fingerprint V,
      fp.IsOn J ∧ 1 ≤ fp.seq.length ∧
      let α : ℝ := 1 - ((containerGen G fp).card : ℝ) / (ρ * n)
      ε / (2 * ρ ^ 2) ≤ α ∧ α ≤ 1 ∧
      ((containerGen G fp).card : ℝ) = (1 - α) * (ρ * n) ∧
      (fp.seq.length : ℝ) ≤ (32 * α * ρ ^ 2 * L ^ 2) / ε ∧
      (1 - (32 * α * L ^ 2) / Real.sqrt ℓ) * (J.card : ℝ) ≤
        ((J ∩ containerGen G fp).card : ℝ) := by
  classical
  intro n L
  have hL4 : 4 ≤ L := four_le_logb_eight_rho_div_eps hε hρ0 hρ1 hερ.le
  have hLpos : 0 < L := by linarith
  have hlog1_gt : 1 < Real.logb 2 (1 / ε) := by
    have hlt : (2 : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ hε]
      nlinarith only [hρ0, hρ1, hερ]
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ < Real.logb 2 (1 / ε) := Real.logb_lt_logb (by norm_num) (by norm_num) hlt
  have hℓ256 : 256 ≤ ℓ := by
    have hpow : (1 : ℝ) ≤ (Real.logb 2 (1 / ε)) ^ 4 := one_le_pow₀ hlog1_gt.le
    linarith
  have hℓ16 : 16 ≤ ℓ := by linarith
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by linarith)
  have hJ : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hJe
    subst hJe
    simp at hJsparse
  obtain ⟨hJpos, hn_pos, hρn_pos⟩ := gcl_pos_scales (n := n) hρ0 hJ rfl
  let F := fingerprintGen G ρ ε ℓ J hJ
  let C := containerAt G Finset.univ F
  have hFmem : ∀ p ∈ F, p.1 ∈ J := fingerprintGen_mem_J G ρ ε ℓ hJ
  have hweak := weak_containment hε hρ0 hρ1 hερ.le hℓ256 hfar hJ hJsparse
  have hfinal_edge := fingerprintGen_final_edgeCount_le hε hρ0 hρ1 hερ.le hℓ256 hfar hJ hJsparse
  obtain ⟨hCend_bound, hF_pos⟩ := gcl_final_card_bound hε hρ0 hρ1 hfar hJ hfinal_edge
  set α : ℝ := 1 - ((C F.length).card : ℝ) / (ρ * n)
  have hα_ge : ε / (2 * ρ ^ 2) ≤ α := by
    simp only [α]
    have h1 : ((C F.length).card : ℝ) / (ρ * n) ≤ 1 - ε / (2 * ρ ^ 2) :=
      (div_le_iff₀ hρn_pos).mpr hCend_bound
    linarith
  have hα_le1 : α ≤ 1 := by
    simp only [α]
    have : 0 ≤ ((C F.length).card : ℝ) / (ρ * n) := by positivity
    linarith
  have hCend_eq_α : ((C F.length).card : ℝ) = (1 - α) * (ρ * n) := by
    simp only [α]
    field_simp [hρn_pos.ne']
    ring
  by_cases hα_half : (1 / 2 : ℝ) ≤ α
  · refine ⟨⟨F, none⟩, Fingerprint.isOn_none_iff.mpr hFmem, hF_pos, ?_⟩
    simp only [containerGen_none]
    refine ⟨hα_ge, hα_le1, hCend_eq_α, ?_, ?_⟩
    · refine hweak.2.2.trans ?_
      apply div_le_div_of_nonneg_right _ hε.le
      have hfac : 0 ≤ ρ ^ 2 * L ^ 2 := by positivity
      calc
        16 * ρ ^ 2 * L ^ 2 = 16 * (ρ ^ 2 * L ^ 2) := by ring
        _ ≤ (32 * α) * (ρ ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hfac
        _ = 32 * α * ρ ^ 2 * L ^ 2 := by ring
    · rw [Finset.inter_comm J (C F.length)]
      refine le_trans ?_ hweak.2.1
      apply mul_le_mul_of_nonneg_right _ hJpos.le
      have : 16 * L ^ 2 / Real.sqrt ℓ ≤ 32 * α * L ^ 2 / Real.sqrt ℓ := by
        apply div_le_div_of_nonneg_right _ hsqrt_pos.le
        have hfac : 0 ≤ L ^ 2 := sq_nonneg L
        calc
          16 * L ^ 2 = 16 * L ^ 2 := rfl
          _ ≤ (32 * α) * L ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hfac
          _ = 32 * α * L ^ 2 := by ring
      linarith
  · push Not at hα_half
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
    have hex : ∃ t : ℕ, t ≤ F.length ∧ ((C t).card : ℝ) ≤ ρ * n :=
      ⟨F.length, le_rfl, by nlinarith only [hCend_eq_α, hα_pos, hρn_pos]⟩
    let tStar : ℕ := Nat.find hex
    have htStar_le : tStar ≤ F.length := (Nat.find_spec hex).1
    have htStar_card : ((C tStar).card : ℝ) ≤ ρ * n := (Nat.find_spec hex).2
    have htStar_min : ∀ t < tStar, ρ * n < ((C t).card : ℝ) := by
      intro t ht
      have hnot := Nat.find_min hex ht
      push Not at hnot
      exact hnot (lt_of_lt_of_le ht htStar_le).le
    have hpost := post_threshold_bounds hε hρ0 hρ1 hερ.le hℓ256 hfar hJ hJsparse tStar htStar_le
    have hgap_le : ((C tStar).card : ℝ) - ((C F.length).card : ℝ) ≤ α * (ρ * n) := by
      linarith [htStar_card, hCend_eq_α]
    have hpost_J :
        (((C tStar ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ) / (J.card : ℝ) ≤
          16 * α * L / Real.sqrt ℓ := by
      set d : ℝ := (((C tStar ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ)
      have h1 : (Real.sqrt ℓ / (16 * L)) * d / (J.card : ℝ) * (ρ * n) ≤ α * (ρ * n) :=
        hpost.1.trans hgap_le
      have h2 : (Real.sqrt ℓ / (16 * L)) * d / (J.card : ℝ) ≤ α :=
        le_of_mul_le_mul_right h1 hρn_pos
      have h2a : (Real.sqrt ℓ / (16 * L)) * d ≤ α * (J.card : ℝ) := (div_le_iff₀ hJpos).mp h2
      have h2b : Real.sqrt ℓ * d / (16 * L) ≤ α * (J.card : ℝ) := by
        rwa [div_mul_eq_mul_div] at h2a
      have h2c : Real.sqrt ℓ * d ≤ α * (J.card : ℝ) * (16 * L) :=
        (div_le_iff₀ (mul_pos (by norm_num) hLpos)).mp h2b
      rw [div_le_div_iff₀ hJpos hsqrt_pos]
      linarith
    have hpost_len : ((F.length - tStar : ℕ) : ℝ) ≤ 16 * α * ρ ^ 2 * L / ε := by
      have h1 : ((F.length - tStar : ℕ) : ℝ) * (ε / (16 * L * ρ ^ 2)) * (ρ * n) ≤
          α * (ρ * n) := hpost.2.trans hgap_le
      have h2 : ((F.length - tStar : ℕ) : ℝ) * (ε / (16 * L * ρ ^ 2)) ≤ α :=
        le_of_mul_le_mul_right h1 hρn_pos
      have h2a : ((F.length - tStar : ℕ) : ℝ) * ε / (16 * L * ρ ^ 2) ≤ α := by
        rwa [mul_div_assoc'] at h2
      have h2b : ((F.length - tStar : ℕ) : ℝ) * ε ≤ α * (16 * L * ρ ^ 2) :=
        (div_le_iff₀ (by positivity)).mp h2a
      rw [le_div_iff₀ hε]
      linarith
    by_cases ht0 : tStar = 0
    · refine ⟨⟨F, none⟩, Fingerprint.isOn_none_iff.mpr hFmem, hF_pos, ?_⟩
      simp only [containerGen_none]
      have hC0 : C 0 ∩ J = J := by simp only [C, containerAt_zero, Finset.univ_inter]
      rw [ht0, hC0] at hpost_J
      rw [ht0, Nat.sub_zero] at hpost_len
      refine ⟨hα_ge, hα_le1, hCend_eq_α, ?_, ?_⟩
      · refine hpost_len.trans ?_
        apply div_le_div_of_nonneg_right _ hε.le
        have hfac : 0 ≤ α * ρ ^ 2 := by positivity
        have hLle : 16 * L ≤ 32 * L ^ 2 := by nlinarith only [hL4]
        calc
          16 * α * ρ ^ 2 * L = (16 * L) * (α * ρ ^ 2) := by ring
          _ ≤ (32 * L ^ 2) * (α * ρ ^ 2) := mul_le_mul_of_nonneg_right hLle hfac
          _ = 32 * α * ρ ^ 2 * L ^ 2 := by ring
      · have hsub : (C F.length ∩ J).card ≤ J.card :=
          Finset.card_le_card Finset.inter_subset_right
        rw [Nat.cast_sub hsub] at hpost_J
        have hmul := mul_le_mul_of_nonneg_right hpost_J hJpos.le
        rw [div_mul_cancel₀ _ hJpos.ne'] at hmul
        have hLle : 16 * L ≤ 32 * L ^ 2 := by nlinarith only [hL4]
        have h1 : 16 * α * L / Real.sqrt ℓ ≤ 32 * α * L ^ 2 / Real.sqrt ℓ := by
          apply div_le_div_of_nonneg_right _ hsqrt_pos.le
          calc
            16 * α * L = α * (16 * L) := by ring
            _ ≤ α * (32 * L ^ 2) := mul_le_mul_of_nonneg_left hLle hα_pos.le
            _ = 32 * α * L ^ 2 := by ring
        have h2 := mul_le_mul_of_nonneg_right h1 hJpos.le
        rw [Finset.inter_comm J (C F.length)]
        linarith
    · obtain ⟨k₀, hk₀_lt, hr_gt, hpre_J, hpre_len⟩ :=
        gcl_pre_threshold_bounds hε hρ0 hρ1 hερ hℓ16 hJ ht0 htStar_le htStar_min
          hweak.1 hα_ge hα_half
      set r : ℝ :=
        (mrr G ρ ε ℓ J (C k₀) * (J.card : ℝ)) / (((C k₀).card : ℝ) - (1 - 2 * α) * (ρ * n))
      have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
      have hlog_sub2 : Real.logb 2 (2 * ρ / ε) = L - 2 := by
        have hrew : 8 * ρ / ε = (2 : ℝ) ^ (2 : ℕ) * (2 * ρ / ε) := by ring
        simp only [L]
        rw [hrew, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        ring
      have htot_J :
          ((J.card : ℝ) - ((C F.length ∩ J).card : ℝ)) / (J.card : ℝ) ≤
            Real.logb 2 (2 * ρ / ε) / r + 16 * α * L / Real.sqrt ℓ := by
        have hJsub1 : (C tStar ∩ J).card ≤ J.card :=
          Finset.card_le_card Finset.inter_subset_right
        have hJsub2 : (C F.length ∩ J).card ≤ (C tStar ∩ J).card :=
          Finset.card_le_card (Finset.inter_subset_inter_right
            (containerAt_antitone G Finset.univ F htStar_le))
        have hsplitJ :
            ((J.card : ℝ) - ((C F.length ∩ J).card : ℝ)) / (J.card : ℝ) =
              (((J.card - (C tStar ∩ J).card : ℕ) : ℝ) / (J.card : ℝ)) +
                (((C tStar ∩ J).card - (C F.length ∩ J).card : ℕ) : ℝ) / (J.card : ℝ) := by
          rw [Nat.cast_sub hJsub1, Nat.cast_sub hJsub2]; ring
        linarith
      have htot_len :
          (F.length : ℝ) ≤
            (Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε)) / (r * ε) +
              16 * α * ρ ^ 2 * L / ε := by
        have hFsplit : (F.length : ℝ) = (tStar : ℝ) + ((F.length - tStar : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le htStar_le).symm
        linarith
      by_cases hα_big : Real.sqrt ℓ / (32 * r * L) < α
      · refine ⟨⟨F, none⟩, Fingerprint.isOn_none_iff.mpr hFmem, hF_pos, ?_⟩
        simp only [containerGen_none]
        have hinv_r : 1 / r ≤ 32 * α * L / Real.sqrt ℓ := by
          have h1 := (div_lt_iff₀ (by positivity)).mp hα_big
          rw [div_le_div_iff₀ hr_pos hsqrt_pos]
          linarith
        have hlog_nn : 0 ≤ Real.logb 2 (2 * ρ / ε) := by linarith [hlog_sub2, hL4]
        refine ⟨hα_ge, hα_le1, hCend_eq_α, ?_, ?_⟩
        · refine htot_len.trans ?_
          have hterm1 : (Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε)) / (r * ε) ≤
              (32 * α * ρ ^ 2 * L * (L - 2)) / ε := by
            have h1 := mul_le_mul_of_nonneg_left hinv_r
              (by positivity : (0 : ℝ) ≤ Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε) / ε)
            have hlhs : Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε) / ε * (1 / r) =
                (Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε)) / (r * ε) := by ring
            have hrhs : Real.sqrt ℓ * ρ ^ 2 * Real.logb 2 (2 * ρ / ε) / ε *
                (32 * α * L / Real.sqrt ℓ) = (32 * α * ρ ^ 2 * L * (L - 2)) / ε := by
              rw [hlog_sub2]
              field_simp [hsqrt_pos.ne', hε.ne']
            linarith
          have hcomb : (32 * α * ρ ^ 2 * L * (L - 2)) / ε + 16 * α * ρ ^ 2 * L / ε ≤
              (32 * α * ρ ^ 2 * L ^ 2) / ε := by
            have hdiff : (32 * α * ρ ^ 2 * L ^ 2) / ε -
                ((32 * α * ρ ^ 2 * L * (L - 2)) / ε + 16 * α * ρ ^ 2 * L / ε) =
                (48 * α * ρ ^ 2 * L) / ε := by ring
            have hnn : 0 ≤ (48 * α * ρ ^ 2 * L) / ε := by positivity
            linarith
          linarith
        · have hterm1 : Real.logb 2 (2 * ρ / ε) / r ≤ 32 * α * L * (L - 2) / Real.sqrt ℓ := by
            have h1 := mul_le_mul_of_nonneg_left hinv_r hlog_nn
            rw [hlog_sub2] at h1
            have hlhs : (L - 2) * (1 / r) = Real.logb 2 (2 * ρ / ε) / r := by rw [hlog_sub2]; ring
            have hrhs : (L - 2) * (32 * α * L / Real.sqrt ℓ) =
                32 * α * L * (L - 2) / Real.sqrt ℓ := by ring
            linarith
          have hcomb : 32 * α * L * (L - 2) / Real.sqrt ℓ + 16 * α * L / Real.sqrt ℓ ≤
              32 * α * L ^ 2 / Real.sqrt ℓ := by
            have hdiff : 32 * α * L ^ 2 / Real.sqrt ℓ -
                (32 * α * L * (L - 2) / Real.sqrt ℓ + 16 * α * L / Real.sqrt ℓ) =
                48 * α * L / Real.sqrt ℓ := by ring
            have hnn : 0 ≤ 48 * α * L / Real.sqrt ℓ := by positivity
            linarith
          have hrem : ((J.card : ℝ) - ((C F.length ∩ J).card : ℝ)) / (J.card : ℝ) ≤
              32 * α * L ^ 2 / Real.sqrt ℓ := by linarith
          have hmul := mul_le_mul_of_nonneg_right hrem hJpos.le
          rw [div_mul_cancel₀ _ hJpos.ne'] at hmul
          rw [Finset.inter_comm J (C F.length)]
          linarith
      · push Not at hα_big
        exact gcl_revision_case hε hρ0 hρ1 hερ hℓ16 hfar hJ hJsparse hfinal_edge hF_pos
          (lt_of_lt_of_le hk₀_lt htStar_le) (htStar_min k₀ hk₀_lt).le hα_ge hα_half
          hr_gt hα_big htot_J htot_len

/-- **Lemma `lem:GCL` (Graph Container Lemma for Sparse Subgraphs, `main.tex:222-233`, `733`)**:
Let `0 < ε < ρ² / 2` (`0 < ρ ≤ 1`) and `ℓ ≥ 1024 log₂⁴(1 / ε)`. If `G = (V, E)` is `ε`-far
from having a `ρ n` independent set, then there exists a set of fingerprints `ℱ ⊆ ℱ(V)` and
a container function `C : Fingerprint V → Finset V` (specifically `containerGen G`) such that:
1. For every `fp ∈ ℱ`, `|C fp| ≤ (1 - ε / (2 ρ²)) ρ n`, so
   `α := 1 - |C fp| / (ρ n) ∈ [ε / (2 ρ²), 1]` satisfies `|C fp| = (1 - α) ρ n`;
2. For every `fp ∈ ℱ`, `1 ≤ fp.seq.length` and `fp.seq.length ≤ 32 α ρ² log₂²(8 ρ / ε) / ε`;
3. For every `J ⊆ V` with `|E(J)| < (ε / (ℓ ρ²)) |J|²`, there exists `fp ∈ ℱ` with `fp.IsOn J`
   such that `|J ∩ C fp| ≥ (1 - 32 α log₂²(8 ρ / ε) / √ℓ) |J|`. -/
theorem graph_container_lemma [DecidableEq V] {G : SimpleGraph V} {ρ ε ℓ : ℝ}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hερ : ε < ρ ^ 2 / 2)
    (hℓ : 1024 * (Real.logb 2 (1 / ε)) ^ 4 ≤ ℓ)
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε) :
    ∃ (ℱ : Finset (Fingerprint V)),
      (∀ fp ∈ ℱ, fp.IsOn Finset.univ ∧ 1 ≤ fp.seq.length) ∧
      (∀ fp ∈ ℱ,
        let α : ℝ := 1 - ((containerGen G fp).card : ℝ) / (ρ * (Fintype.card V : ℝ))
        ε / (2 * ρ ^ 2) ≤ α ∧ α ≤ 1 ∧
        ((containerGen G fp).card : ℝ) = (1 - α) * (ρ * (Fintype.card V : ℝ)) ∧
        (fp.seq.length : ℝ) ≤ (32 * α * ρ ^ 2 * (Real.logb 2 (8 * ρ / ε)) ^ 2) / ε) ∧
      (∀ J : Finset V,
        (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2 →
        ∃ fp ∈ ℱ, fp.IsOn J ∧
          let α : ℝ := 1 - ((containerGen G fp).card : ℝ) / (ρ * (Fintype.card V : ℝ))
          (1 - (32 * α * (Real.logb 2 (8 * ρ / ε)) ^ 2) / Real.sqrt ℓ) * (J.card : ℝ) ≤
            ((J ∩ containerGen G fp).card : ℝ)) := by
  classical
  have hperJ := gcl_per_J hε hρ0 hρ1 hερ hℓ hfar
  let sparseSets : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter fun J ↦
      (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2
  let fpOf : Finset V → Fingerprint V := fun J ↦
    if hJ : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2 then
      Classical.choose (hperJ J hJ)
    else ⟨[], none⟩
  refine ⟨sparseSets.image fpOf, ?_, ?_, ?_⟩
  · intro fp hfp
    rcases Finset.mem_image.mp hfp with ⟨J, hJmem, rfl⟩
    have hJsp : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2 :=
      (Finset.mem_filter.mp hJmem).2
    simp only [fpOf, hJsp, ↓reduceDIte]
    have hspec := Classical.choose_spec (hperJ J hJsp)
    exact ⟨hspec.1.mono (Finset.subset_univ J), hspec.2.1⟩
  · intro fp hfp
    rcases Finset.mem_image.mp hfp with ⟨J, hJmem, rfl⟩
    have hJsp : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2 :=
      (Finset.mem_filter.mp hJmem).2
    simp only [fpOf, hJsp, ↓reduceDIte]
    have hspec := Classical.choose_spec (hperJ J hJsp)
    exact ⟨hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩
  · intro J hJsp
    refine ⟨fpOf J, Finset.mem_image_of_mem fpOf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJsp⟩),
      ?_⟩
    simp only [fpOf, hJsp, ↓reduceDIte]
    have hspec := Classical.choose_spec (hperJ J hJsp)
    exact ⟨hspec.1, hspec.2.2.2.2.2.2⟩

end GCL

end Papers.arxiv_2503_21441
