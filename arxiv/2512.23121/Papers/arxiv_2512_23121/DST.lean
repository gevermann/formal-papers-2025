module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23121.DSTColorful

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Spanning Tree Lower Bound (Section 6 of `arXiv:2512.23121`)

This module proves Claim 6.2 (`dst_rect_bound`) and Lemma 6.1 (`lem_tc_dst`, `lem_tc_dst_min`) for
`DST_{H_{n, k}}`, building on `Papers.arxiv_2512_23121.DSTColorful`.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat Cslib.Algorithms.Lean.Arborescence

/-! ### Auxiliary arithmetic and double-factorial lemmas -/

private lemma four_le_of_dst_cond {n k : ℕ} (hk : 2 ≤ k)
    (hn : 12 * (k : ℝ) ^ 2 * Real.log k + 3 < (n : ℝ)) : 4 ≤ n := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) hk2)
  have hgt : (3 : ℝ) < (n : ℝ) := by nlinarith
  have hlt : 3 < n := by exact_mod_cast hgt
  omega

lemma two_le_of_dst_cond {n k : ℕ} (hk : 2 ≤ k)
    (hn : 12 * (k : ℝ) ^ 2 * Real.log k + 3 < (n : ℝ)) : 2 ≤ n :=
  le_trans (by decide) (four_le_of_dst_cond hk hn)

private lemma doubleFactorial_succ_mul_doubleFactorial :
    ∀ m : ℕ, (m + 1)‼ * m‼ = (m + 1)!
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := doubleFactorial_succ_mul_doubleFactorial (m + 1)
    rw [show m + 2 + 1 = (m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      Nat.factorial_succ]
    calc ((m + 1) + 2) * (m + 1)‼ * (m + 2)‼
        = (m + 3) * ((m + 2)‼ * (m + 1)‼) := by ring
      _ = (m + 3) * (m + 2)! := by rw [ih]
      _ = (m + 1 + 2) * (m + 2)! := by ring

private lemma card_conj_fiber_matching {k : ℕ} (hk : 1 ≤ k)
    {ρ₁ ρ₂ : Perm (Fin (2 * k))} (h1 : ρ₁ ∈ matchingPerms k) (h2 : ρ₂ ∈ matchingPerms k) :
    (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ * ρ₁ * σ⁻¹ = ρ₂).card = (2 * k)‼ := by
  classical
  have hbij : (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ * ρ₁ * σ⁻¹ = ρ₂).card =
      (Finset.univ.filter fun π : Perm (Fin (2 * k)) => π⁻¹ * ρ₁ * π = ρ₂).card := by
    refine Finset.card_bij (fun σ _ => σ⁻¹) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_inv] at hσ ⊢
      exact hσ
    · intro a _ b _ h; exact inv_injective h
    · intro π hπ; exact ⟨π⁻¹, by simpa using hπ, inv_inv π⟩
  rw [hbij]
  have hmem : ρ₂ ∈ cycleClass ρ₁ := by rw [cycleClass_eq_matchingPerms h1]; exact h2
  have hcc := card_cycleClass_mul_conj_fiber hmem
  rw [cycleClass_eq_matchingPerms h1, card_matchingPerms hk] at hcc
  have hfact_df : (2 * k - 1)‼ * (2 * k)‼ = (2 * k)! := by
    have h1' := doubleFactorial_succ_mul_doubleFactorial (2 * k - 1)
    have h2' : 2 * k - 1 + 1 = 2 * k := by omega
    rw [h2', mul_comm] at h1'
    exact h1'
  exact Nat.eq_of_mul_eq_mul_left (Nat.doubleFactorial_pos _) (hcc.trans hfact_df.symm)

/-! ### Case 1 and Case 2 helpers for Claim 6.2 (`clm:dst_rect_bound`) -/

private lemma half_le_log_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
  (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hk))

private lemma dst_rect_bound_many_nonmono {n k : ℕ} (hk : 2 ≤ k) (hn4 : 4 ≤ n)
    {g h : TropicalPoly (DSTVertex n k × DSTVertex n k)}
    (hsub : TropicalPoly.mul g h ⊆ dstPoly (dstGraph n k))
    (hcase : 4 * (k : ℝ) ^ 2 * Real.log k <
      ((Finset.univ.filter fun i : Fin (n - 1) =>
        ¬ Disjoint (dstLayerEdges n k i) g.support ∧
        ¬ Disjoint (dstLayerEdges n k i) h.support).card : ℝ)) :
    let hn2 : 2 ≤ n := by omega
    (Nat.card {d : NiceCycleData n k // CoversNiceCycle hn2 g h d} : ℝ) ≤
      (((2 * k)!) ^ n : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hlogk : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := half_le_log_of_two_le hk
  have hC_pos : (0 : ℝ) < (matchingCoverNumberNat k : ℝ) :=
    Nat.cast_pos.mpr (matchingCoverNumberNat_pos hk1)
  let Cov : Finset (NiceCycleData n k) := Finset.univ.filter fun d => CoversNiceCycle hn2 g h d
  have hcard_eq : Nat.card {d : NiceCycleData n k // CoversNiceCycle hn2 g h d} = Cov.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  dsimp only
  rw [hcard_eq]
  let NonMono : Finset (Fin (n - 1)) := Finset.univ.filter fun i =>
    ¬ Disjoint (dstLayerEdges n k i) g.support ∧ ¬ Disjoint (dstLayerEdges n k i) h.support
  obtain ⟨I, hI_sub, hI_pos, hI_sep, hI_card⟩ := exists_nonadj_subset_pos NonMono
  let good (i : Fin (n - 1)) (Hi : Finset (Fin (2 * k))) (σ : Perm (Fin (2 * k))) : Prop :=
    let c₁ : Fin n := ⟨i.val, by omega⟩
    let c₂ : Fin n := ⟨i.val + 1, by omega⟩
    ∀ u : Fin (2 * k),
      (u ∈ Hi → ((c₁, u), (c₂, σ u)) ∈ g.support ∨ ((c₁, u), (c₂, σ u)) ∈ h.support) ∧
      (u ∉ Hi → ((c₂, σ u), (c₁, u)) ∈ g.support ∨ ((c₂, σ u), (c₁, u)) ∈ h.support)
  have hgood_bound : ∀ i ∈ I, ∀ S : Finset (Fin (2 * k)), S.card = k →
      4 * (Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
        good i (S.image p.1) p.2).card ≤ 3 * ((2 * k)! * (2 * k)!) := by
    intro i hi S hS
    have hnm := (Finset.mem_filter.mp (hI_sub hi)).2
    have hcol := dst_rect_colorful_strong hk1 hsub i hnm.1 hnm.2
    let c₁ : Fin n := ⟨i.val, by omega⟩
    let c₂ : Fin n := ⟨i.val + 1, by omega⟩
    rcases hcol with ⟨u, hu⟩ | ⟨w, hw⟩
    · let F_fwd := Finset.univ.filter fun w' : Fin (2 * k) =>
        ((c₁, u), (c₂, w')) ∉ g.support ∧ ((c₁, u), (c₂, w')) ∉ h.support
      let F_bwd := Finset.univ.filter fun w' : Fin (2 * k) =>
        ((c₂, w'), (c₁, u)) ∉ g.support ∧ ((c₂, w'), (c₁, u)) ∉ h.support
      have hsub_f : (Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
          good i (S.image p.1) p.2) ⊆
          (Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
            ¬ (p.1⁻¹ u ∈ S ∧ p.2 u ∈ F_fwd) ∧ ¬ (p.1⁻¹ u ∉ S ∧ p.2 u ∈ F_bwd)) := by
        intro ⟨σ, τ⟩ hp
        have hg := (Finset.mem_filter.mp hp).2 u
        have hmemS : u ∈ S.image σ ↔ σ⁻¹ u ∈ S := by
          simp only [Finset.mem_image]
          exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun h => ⟨σ⁻¹ u, h, perm_apply_inv σ u⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rintro ⟨h1, h2⟩
          have hf := (Finset.mem_filter.mp h2).2
          rcases hg.1 (hmemS.mpr h1) with h' | h'
          · exact hf.1 h'
          · exact hf.2 h'
        · rintro ⟨h1, h2⟩
          have hf := (Finset.mem_filter.mp h2).2
          rcases hg.2 (mt hmemS.mp h1) with h' | h'
          · exact hf.1 h'
          · exact hf.2 h'
      exact (Nat.mul_le_mul_left 4 (Finset.card_le_card hsub_f)).trans
        ((card_surviving_layer_pair_le hk1 S hS F_fwd F_bwd hu).1 u)
    · let F_fwd := Finset.univ.filter fun u' : Fin (2 * k) =>
        ((c₁, u'), (c₂, w)) ∉ g.support ∧ ((c₁, u'), (c₂, w)) ∉ h.support
      let F_bwd := Finset.univ.filter fun u' : Fin (2 * k) =>
        ((c₂, w), (c₁, u')) ∉ g.support ∧ ((c₂, w), (c₁, u')) ∉ h.support
      have hsub_f : (Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
          good i (S.image p.1) p.2) ⊆
          (Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
            ¬ (p.1⁻¹ (p.2⁻¹ w) ∈ S ∧ p.2⁻¹ w ∈ F_fwd) ∧
            ¬ (p.1⁻¹ (p.2⁻¹ w) ∉ S ∧ p.2⁻¹ w ∈ F_bwd)) := by
        intro ⟨σ, τ⟩ hp
        have hg := (Finset.mem_filter.mp hp).2 (τ⁻¹ w)
        rw [perm_apply_inv] at hg
        have hmemS : τ⁻¹ w ∈ S.image σ ↔ σ⁻¹ (τ⁻¹ w) ∈ S := by
          simp only [Finset.mem_image]
          refine ⟨?_, fun h => ⟨_, h, perm_apply_inv σ _⟩⟩
          rintro ⟨x, hx, hxe⟩
          rw [← hxe, perm_inv_apply]
          exact hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rintro ⟨h1, h2⟩
          have hf := (Finset.mem_filter.mp h2).2
          rcases hg.1 (hmemS.mpr h1) with h' | h'
          · exact hf.1 h'
          · exact hf.2 h'
        · rintro ⟨h1, h2⟩
          have hf := (Finset.mem_filter.mp h2).2
          rcases hg.2 (mt hmemS.mp h1) with h' | h'
          · exact hf.1 h'
          · exact hf.2 h'
      exact (Nat.mul_le_mul_left 4 (Finset.card_le_card hsub_f)).trans
        ((card_surviving_layer_pair_le hk1 S hS F_fwd F_bwd hw).2 w)
  have hCov_good : ∀ d ∈ Cov, ∀ i ∈ I,
      good i (d.H₀.image (prefixProd d.ρ i.val (by have := i.isLt; omega))) (d.ρ i) := by
    intro d hd i _ u
    obtain ⟨r, _, hm⟩ := (Finset.mem_filter.mp hd).2
    obtain ⟨a, ha, b, hb, hab⟩ := TropicalPoly.mem_mul.mp hm
    have hsup : a.support ∪ b.support =
        (permEdgeSet (niceCyclePerm hn2 d)).erase ((⟨0, by omega⟩, r), (⟨0, by omega⟩,
          d.ρL r)) := by
      have h1 : (a + b).support = a.support ∪ b.support := by
        ext e; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]; omega
      rw [← h1, hab, support_finsetMonomial]
    have hlt : i.val + 1 < n := by omega
    have hpos : 0 < i.val + 1 := by omega
    let c₁ : Fin n := ⟨i.val, by omega⟩
    let c₂ : Fin n := ⟨i.val + 1, by omega⟩
    constructor
    · intro hu
      have he : ((c₁, u), (c₂, d.ρ i u)) ∈ a.support ∪ b.support := by
        rw [hsup, Finset.mem_erase, mem_permEdgeSet]
        refine ⟨fun h => by
          have := congrArg (fun p : DSTVertex n k × DSTVertex n k => (p.1.1.val, p.2.1.val)) h
          simp [c₁, c₂] at this, ?_⟩
        rw [niceCyclePerm_apply]
        have hu' : u ∈ d.H₀.image (prefixProd d.ρ c₁.val (by omega)) := hu
        simp [hu', hlt, c₁, c₂]
      rcases Finset.mem_union.mp he with hea | heb
      · exact Or.inl (TropicalPoly.support_subset_support ha hea)
      · exact Or.inr (TropicalPoly.support_subset_support hb heb)
    · intro hnu
      have hnot_w : d.ρ i u ∉ d.H₀.image (prefixProd d.ρ c₂.val (by omega)) := by
        intro hin
        rw [Finset.mem_image] at hin
        obtain ⟨x, hx, hux⟩ := hin
        apply hnu
        rw [Finset.mem_image]
        refine ⟨x, hx, (d.ρ i).injective ?_⟩
        simpa [prefixProd_succ, Fin.eta, c₂] using hux
      have he : ((c₂, d.ρ i u), (c₁, u)) ∈ a.support ∪ b.support := by
        rw [hsup, Finset.mem_erase, mem_permEdgeSet]
        refine ⟨fun h => by
          have := congrArg (fun p : DSTVertex n k × DSTVertex n k => (p.1.1.val, p.2.1.val)) h
          simp [c₁, c₂] at this, ?_⟩
        rw [niceCyclePerm_apply]
        dsimp only
        simp only [hnot_w, ↓reduceIte, hpos, ↓reduceDIte, c₁, c₂]
        have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin (n - 1)) = i :=
          Fin.ext (Nat.add_sub_cancel _ 1)
        rw [hfin, perm_inv_apply]
        exact Prod.ext (Fin.ext (Nat.add_sub_cancel _ 1)) rfl
      rcases Finset.mem_union.mp he with hea | heb
      · exact Or.inl (TropicalPoly.support_subset_support ha hea)
      · exact Or.inr (TropicalPoly.support_subset_support hb heb)
  have hCov_bound : 4 ^ I.card * Cov.card ≤
      3 ^ I.card * (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)!) := by
    let T1 := {ρL : Perm (Fin (2 * k)) // ρL ∈ matchingPerms k}
    let T2 (a : T1) := {H₀ : Finset (Fin (2 * k)) // IsMatchingTransversal a.1 H₀}
    let GoodRho (a : T1) (b : T2 a) :=
      Finset.univ.filter fun ρ : Fin (n - 1) → Perm (Fin (2 * k)) =>
      ∀ i ∈ I, good i (b.1.image (prefixProd ρ i.val (by have := i.isLt; omega))) (ρ i)
    let T4 (a : T1) (b : T2 a) (ρ : Fin (n - 1) → Perm (Fin (2 * k))) :=
      Finset.univ.filter fun ρR : Perm (Fin (2 * k)) =>
        ρR ∈ matchingPerms k ∧
        IsMatchingTransversal ((layerProd ρ)⁻¹ * ρR * layerProd ρ) b.1 ∧
        ∀ r₁ ∈ b.1, ∀ r₂ ∈ b.1, (a.1 * ((layerProd ρ)⁻¹ * ρR * layerProd ρ)).SameCycle r₁ r₂
    let Big := (Finset.univ : Finset T1).sigma fun a =>
      (Finset.univ : Finset (T2 a)).sigma fun b =>
      (GoodRho a b).sigma fun ρ => T4 a b ρ
    have hCov_le_Big : Cov.card ≤ Big.card := by
      let emb : NiceCycleData n k → Σ (a : T1) (b : T2 a) (_ρ : Fin (n - 1) →
        Perm (Fin (2 * k))), Perm (Fin (2 * k)) := fun d =>
        ⟨⟨d.ρL, d.hρL⟩, ⟨d.H₀, d.hH₀⟩, d.ρ, d.ρR⟩
      have hinj : Function.Injective emb := by
        rintro ⟨ρL₁, H₀₁, ρ₁, ρR₁, _, _, _, _, _⟩ ⟨ρL₂, H₀₂, ρ₂, ρR₂, _, _, _, _, _⟩ h
        have h1 : ρL₁ = ρL₂ := congrArg (fun x => x.1.1) h
        have h2 : H₀₁ = H₀₂ := congrArg (fun x => x.2.1.1) h
        have h3 : ρ₁ = ρ₂ := congrArg (fun x => x.2.2.1) h
        have h4 : ρR₁ = ρR₂ := congrArg (fun x => x.2.2.2) h
        subst h1; subst h2; subst h3; subst h4; rfl
      have hsubB : Cov.image emb ⊆ Big := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨d, hd, rfl⟩ := hx
        simp only [Big, emb, Finset.mem_sigma, Finset.mem_univ, true_and, GoodRho, T4,
          Finset.mem_filter]
        exact ⟨hCov_good d hd, d.hρR, d.hR_trans, d.hcyc⟩
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card hsubB
    have hBig_eq : Big.card =
        ∑ a : T1, ∑ b : T2 a, (GoodRho a b).card * (k - 1)! := by
      simp only [Big, Finset.card_sigma]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have h4 : ∀ ρ ∈ GoodRho a b, (T4 a b ρ).card = (k - 1)! := fun ρ _ => by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        convert card_valid_rhoR hk1 a.1 a.2 b.1 b.2 ρ using 1
        exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by
          simp only [T4, Finset.mem_filter, Finset.mem_univ, true_and])
      rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul]
    have h4Big : 4 ^ I.card * Big.card ≤
        3 ^ I.card * (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)!) := by
      rw [hBig_eq, Finset.mul_sum]
      have hsum_step : ∑ a : T1, 4 ^ I.card * ∑ b : T2 a, (GoodRho a b).card * (k - 1)! ≤
          ∑ a : T1, ∑ _b : T2 a, (3 ^ I.card * ((2 * k)!) ^ (n - 1)) * (k - 1)! := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have hbound := card_tuples_avoiding_nonadj hk1 b.1 (card_transversal_eq b.2) I
          hI_pos hI_sep good hgood_bound
        calc 4 ^ I.card * ((GoodRho a b).card * (k - 1)!)
            = (4 ^ I.card * (GoodRho a b).card) * (k - 1)! := by ring
          _ ≤ (3 ^ I.card * ((2 * k)!) ^ (n - 1)) * (k - 1)! :=
              Nat.mul_le_mul_right _ hbound
      refine hsum_step.trans_eq ?_
      have h1 : Fintype.card T1 = (2 * k - 1)‼ := by
        rw [Fintype.card_coe]; exact card_matchingPerms hk1
      have h2 : ∀ a : T1, Fintype.card (T2 a) = 2 ^ k := fun a => by
        rw [Fintype.card_subtype]; exact card_transversals a.2
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, h2, h1]
      have h2k_even : 2 ^ (k - 1) * (k - 1)! = (2 * (k - 1))‼ := by
        set m := k - 1
        induction m with
        | zero => simp
        | succ m ih =>
          have h1' : 2 * (m + 1) = (2 * m) + 2 := by omega
          rw [h1', Nat.doubleFactorial_add_two, pow_succ, Nat.factorial_succ]
          calc 2 ^ m * 2 * ((m + 1) * m !) = (2 * m + 2) * (2 ^ m * m !) := by ring
            _ = (2 * m + 2) * (2 * m)‼ := by rw [ih]
      have hprod_df : (2 * k - 1)‼ * (2 * (k - 1))‼ = (2 * k - 1)! := by
        have h1' : 2 * k - 1 = (2 * (k - 1)) + 1 := by omega
        rw [h1']
        exact doubleFactorial_succ_mul_doubleFactorial (2 * (k - 1))
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, _root_.pow_succ']
      calc (2 * k - 1)‼ * (2 ^ k * (3 ^ I.card * ((2 * k)!) ^ (n - 1) * (k - 1)!))
          = 3 ^ I.card * (2 * ((2 * k)!) ^ (n - 1) *
              ((2 * k - 1)‼ * (2 ^ (k - 1) * (k - 1)!))) := by rw [h2k]; ring
        _ = 3 ^ I.card * (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)!) := by
              rw [h2k_even, hprod_df]
    exact (Nat.mul_le_mul_left _ hCov_le_Big).trans h4Big
  have h34_le : ((3 : ℝ) / 4) ^ I.card ≤ (matchingCoverNumberNat k : ℝ)⁻¹ := by
    have hCk_le : (matchingCoverNumberNat k : ℝ) ≤ (k : ℝ) ^ k := by
      exact_mod_cast (matchingCoverNumberNat_le_factorial k).trans (Nat.factorial_le_pow k)
    have hkk_eq : (k : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log k) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have h34_exp : ((3 : ℝ) / 4) ^ I.card ≤ Real.exp (-(I.card : ℝ) / 4) := by
      have h1 : (3 : ℝ) / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
      calc ((3 : ℝ) / 4) ^ I.card ≤ (Real.exp (-(1 / 4 : ℝ))) ^ I.card :=
            pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp (-(I.card : ℝ) / 4) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    by_cases hk2_eq : k = 2
    · have hNM12 : 12 ≤ NonMono.card := by
        have h1 : (11 : ℝ) < (NonMono.card : ℝ) := by
          have hcase' : 4 * (k : ℝ) ^ 2 * Real.log k < (NonMono.card : ℝ) := hcase
          rw [hk2_eq] at hcase'; push_cast at hcase'
          have hln : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith
        have : 11 < NonMono.card := by exact_mod_cast h1
        omega
      have hI6 : 6 ≤ I.card := by omega
      have hC2 : (matchingCoverNumberNat k : ℝ) ≤ 2 := by
        rw [hk2_eq]; exact_mod_cast matchingCoverNumberNat_le_factorial 2
      have hpow : ((3 : ℝ) / 4) ^ I.card ≤ ((3 : ℝ) / 4) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hI6
      have hnum : ((3 : ℝ) / 4) ^ 6 ≤ 1 / 2 := by norm_num
      have hinv : (1 / 2 : ℝ) ≤ (matchingCoverNumberNat k : ℝ)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by norm_num) hC_pos]; exact hC2
      exact hpow.trans (hnum.trans hinv)
    · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      have hI_ge : 4 * (k : ℝ) * Real.log k ≤ (I.card : ℝ) := by
        have hI_R : (NonMono.card : ℝ) - 1 ≤ 2 * (I.card : ℝ) := by
          have h1 : NonMono.card ≤ 2 * I.card + 1 := by omega
          have h2 : (NonMono.card : ℝ) ≤ 2 * (I.card : ℝ) + 1 := by exact_mod_cast h1
          linarith
        have hcase' : 4 * (k : ℝ) ^ 2 * Real.log k < (NonMono.card : ℝ) := hcase
        have h1 : 4 * (k : ℝ) ^ 2 * Real.log k - 1 < 2 * (I.card : ℝ) := by linarith
        have hk_sub : (1 : ℝ) ≤ (k : ℝ) - 2 := by linarith
        have h4kl : (6 : ℝ) ≤ 4 * (k : ℝ) * Real.log k := by nlinarith
        have h2 : (1 : ℝ) ≤ 4 * (k : ℝ) * ((k : ℝ) - 2) * Real.log k := by nlinarith
        nlinarith
      have hexp_le : Real.exp (-(I.card : ℝ) / 4) ≤ Real.exp (-((k : ℝ) * Real.log k)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, ← hkk_eq] at hexp_le
      have hinv : ((k : ℝ) ^ k)⁻¹ ≤ (matchingCoverNumberNat k : ℝ)⁻¹ :=
        inv_anti₀ hC_pos hCk_le
      exact h34_exp.trans (hexp_le.trans hinv)
  have hfac_n : (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) * (k : ℝ) =
      (((2 * k)!) ^ n : ℝ) := by
    have h1 : (2 * k) * (2 * k - 1)! = (2 * k)! := by
      conv_rhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    have h2 : 2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! * k = ((2 * k)!) ^ n := by
      calc 2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! * k
          = ((2 * k)!) ^ (n - 1) * ((2 * k) * (2 * k - 1)!) := by ring
        _ = ((2 * k)!) ^ (n - 1) * (2 * k)! := by rw [h1]
        _ = ((2 * k)!) ^ n := by rw [← pow_succ, show n - 1 + 1 = n by omega]
    exact_mod_cast h2
  have hCov_R : (Cov.card : ℝ) ≤ ((3 : ℝ) / 4) ^ I.card *
      (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) := by
    have h4 : (4 : ℝ) ^ I.card * (Cov.card : ℝ) ≤
        (3 : ℝ) ^ I.card * (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) := by
      exact_mod_cast hCov_bound
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc (Cov.card : ℝ)
      ≤ ((3 : ℝ) / 4) ^ I.card * (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) := hCov_R
    _ ≤ (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) :=
        mul_le_mul_of_nonneg_right h34_le (by positivity)
    _ ≤ (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) *
          (2 * (k : ℝ) ^ 2 * Real.log k) :=
        le_mul_of_one_le_right (by positivity) (by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith)
    _ = ((2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) * (k : ℝ)) *
          (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by ring
    _ = (((2 * k)!) ^ n : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
          (2 * (k : ℝ) * Real.log k) := by rw [hfac_n]

private lemma dst_rect_bound_ordered_mono {n k : ℕ} (hk : 2 ≤ k) (hn4 : 4 ≤ n)
    {g' h' : TropicalPoly (DSTVertex n k × DSTVertex n k)}
    (ig ih : Fin (n - 1)) (hlt : ig < ih)
    (hsub' : TropicalPoly.mul g' h' ⊆ dstPoly (dstGraph n k))
    (hig_disj : Disjoint (dstLayerEdges n k ig) h'.support)
    (hih_disj : Disjoint (dstLayerEdges n k ih) g'.support) :
    let hn2 : 2 ≤ n := by omega
    (Nat.card {d : NiceCycleData n k // CoversNiceCycle hn2 g' h' d} : ℝ) ≤
      (((2 * k)!) ^ n : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  let Cov' : Finset (NiceCycleData n k) :=
    Finset.univ.filter fun d => CoversNiceCycle hn2 g' h' d
  have hcard_eq : Nat.card {d : NiceCycleData n k // CoversNiceCycle hn2 g' h' d} = Cov'.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  dsimp only
  rw [hcard_eq]
  let OtherIdx := {i : Fin (n - 1) // i ≠ ig ∧ i ≠ ih}
  let OtherTuple := OtherIdx → Perm (Fin (2 * k))
  let MSet := {σ : Perm (Fin (2 * k)) // σ ∈ matchingPerms k}
  let DelPair (a : MSet) := {r : Fin (2 * k) // r < a.1 r}
  let TypeKey := Σ (a : MSet), MSet × OtherTuple × DelPair a
  have hDelPair_card : ∀ a : MSet, Fintype.card (DelPair a) = k := by
    intro a
    rw [Fintype.card_subtype]
    let Reps := Finset.univ.filter fun r : Fin (2 * k) => r < a.1 r
    have hinv := matchingPerms_sq_eq_one a.2
    have hbij : Reps.image a.1 = Repsᶜ := by
      ext x
      simp only [Reps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl, not_lt]
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hrr : a.1 (a.1 r) = r := by change (a.1 * a.1) r = r; rw [hinv]; rfl
        rw [hrr]; exact le_of_lt hr
      · intro hx
        have hxx : a.1 (a.1 x) = x := by change (a.1 * a.1) x = x; rw [hinv]; rfl
        exact ⟨a.1 x, by rw [hxx]; exact lt_of_le_of_ne hx (matchingPerms_ne_self a.2 x), hxx⟩
    have hc := Finset.card_add_card_compl Reps
    rw [← hbij, Finset.card_image_of_injective _ a.1.injective, Fintype.card_fin] at hc
    change Reps.card = k
    omega
  have hTypeKey_card : Fintype.card TypeKey = k * (2 * k - 1)‼ ^ 2 * ((2 * k)!) ^ (n - 3) := by
    simp only [TypeKey, Fintype.card_sigma, Fintype.card_prod, hDelPair_card]
    have hM : Fintype.card MSet = (2 * k - 1)‼ := by
      rw [Fintype.card_coe]; exact card_matchingPerms hk1
    have hO : Fintype.card OtherTuple = ((2 * k)!) ^ (n - 3) := by
      simp only [OtherTuple, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
      congr 1; rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun i : Fin (n - 1) => i ≠ ig ∧ i ≠ ih) =
          (Finset.univ.erase ig).erase ih := by ext i; simp [and_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(_root_.ne_of_lt hlt).symm,
        Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    simp only [hM, hO, Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
    ring
  let delOf (d : NiceCycleData n k) (hd : d ∈ Cov') : Fin (2 * k) :=
    ((Finset.mem_filter.mp hd).2).choose
  have hdel_spec : ∀ (d : NiceCycleData n k) (hd : d ∈ Cov'),
      delOf d hd ∉ d.H₀ ∧
      finsetMonomial ((permEdgeSet (niceCyclePerm hn2 d)).erase
        ((⟨0, by omega⟩, delOf d hd), (⟨0, by omega⟩, d.ρL (delOf d hd)))) ∈
        TropicalPoly.mul g' h' :=
    fun d hd => ((Finset.mem_filter.mp hd).2).choose_spec
  let minRep (a : MSet) (r : Fin (2 * k)) : DelPair a :=
    if h : r < a.1 r then ⟨r, h⟩
    else ⟨a.1 r, by
      have hinv := matchingPerms_sq_eq_one a.2
      have hrr : a.1 (a.1 r) = r := by change (a.1 * a.1) r = r; rw [hinv]; rfl
      rw [hrr]
      exact lt_of_le_of_ne (not_lt.mp h) (matchingPerms_ne_self a.2 r)⟩
  let keyOf (d : NiceCycleData n k) (hd : d ∈ Cov') : TypeKey :=
    ⟨⟨d.ρL, d.hρL⟩, ⟨d.ρR, d.hρR⟩, (fun i => d.ρ i.1), minRep ⟨d.ρL, d.hρL⟩ (delOf d hd)⟩
  have hpart : Cov'.card =
      ∑ κ : TypeKey, (Cov'.attach.filter fun d => keyOf d.1 d.2 = κ).card := by
    rw [← Finset.card_attach, ← Finset.card_biUnion]
    · congr 1; ext d; simp
    · intro κ₁ _ κ₂ _ hne
      change _root_.Disjoint _ _; rw [Finset.disjoint_left]
      intro d h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfiber : ∀ κ : TypeKey,
      ((Cov'.attach.filter fun d => keyOf d.1 d.2 = κ).card : ℝ) ≤
        (2 * ((2 * k)‼ : ℝ) ^ 2 * ((2 * k - 1)! : ℝ)) *
          (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by
    rintro ⟨⟨ρL, hρL⟩, ⟨ρR, hρR⟩, τ, ⟨rdel, hrdel⟩⟩
    let κ : TypeKey := ⟨⟨ρL, hρL⟩, ⟨ρR, hρR⟩, τ, ⟨rdel, hrdel⟩⟩
    let F := Cov'.attach.filter fun d => keyOf d.1 d.2 = κ
    let Pg : Finset (Perm (Fin (2 * k))) := F.image fun d => d.1.ρ ig
    let Ph : Finset (Perm (Fin (2 * k))) := F.image fun d => d.1.ρ ih
    have hF_le : F.card ≤ 2 * (Pg.card * Ph.card) := by
      let tag (d : {x // x ∈ Cov'}) : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) × Bool :=
        (d.1.ρ ig, d.1.ρ ih, decide (⟨0, by omega⟩ ∈ d.1.H₀))
      have hinj : Set.InjOn tag F := by
        intro d₁ h₁ d₂ h₂ heq
        have hk1' := (Finset.mem_filter.mp h₁).2
        have hk2' := (Finset.mem_filter.mp h₂).2
        have hL1 : d₁.1.ρL = ρL := congrArg (fun x : TypeKey => x.1.1) hk1'
        have hL2 : d₂.1.ρL = ρL := congrArg (fun x : TypeKey => x.1.1) hk2'
        have hR1 : d₁.1.ρR = ρR := congrArg (fun x : TypeKey => x.2.1.1) hk1'
        have hR2 : d₂.1.ρR = ρR := congrArg (fun x : TypeKey => x.2.1.1) hk2'
        have hρ_eq : d₁.1.ρ = d₂.1.ρ := by
          funext i
          by_cases hig' : i = ig
          · subst hig'; exact (Prod.mk.inj heq).1
          · by_cases hih' : i = ih
            · subst hih'; exact (Prod.mk.inj (Prod.mk.inj heq).2).1
            · have h1' : d₁.1.ρ i = τ ⟨i, hig', hih'⟩ :=
                congrArg (fun x : TypeKey => x.2.2.1 ⟨i, hig', hih'⟩) hk1'
              have h2' : d₂.1.ρ i = τ ⟨i, hig', hih'⟩ :=
                congrArg (fun x : TypeKey => x.2.2.1 ⟨i, hig', hih'⟩) hk2'
              exact h1'.trans h2'.symm
        have hH_eq : d₁.1.H₀ = d₂.1.H₀ := by
          have h0_iff : (⟨0, by omega⟩ : Fin (2 * k)) ∈ d₁.1.H₀ ↔
              (⟨0, by omega⟩ : Fin (2 * k)) ∈ d₂.1.H₀ := by
            have hb := (Prod.mk.inj (Prod.mk.inj heq).2).2
            simpa [decide_eq_decide] using hb
          set σR := (layerProd d₁.1.ρ)⁻¹ * ρR * layerProd d₁.1.ρ
          set g_orb := ρL * σR
          have hinv_H : ∀ (d : NiceCycleData n k), d.ρL = ρL → d.ρR = ρR → d.ρ = d₁.1.ρ →
              ∀ x ∈ d.H₀, ∀ y : Fin (2 * k), g_orb.SameCycle x y → y ∈ d.H₀ := by
            intro d hL hR hρ x hx y ⟨z, hy⟩
            subst hy
            have hstep1 : ∀ u ∈ d.H₀, g_orb u ∈ d.H₀ := by
              intro u hu
              have h1' : σR u ∉ d.H₀ := by
                have := (d.hR_trans u).mp hu; rwa [hR, hρ] at this
              by_contra h2'
              exact h1' ((d.hH₀ (σR u)).mpr (by simpa [g_orb, hL] using h2'))
            have hstep2 : ∀ u ∈ d.H₀, g_orb⁻¹ u ∈ d.H₀ := by
              intro u hu
              have hLi : ρL⁻¹ = ρL := inv_eq_of_mul_eq_one_right (matchingPerms_sq_eq_one hρL)
              have hσsq : σR * σR = 1 := by
                dsimp only [σR]
                calc ((layerProd d₁.1.ρ)⁻¹ * ρR * layerProd d₁.1.ρ) *
                        ((layerProd d₁.1.ρ)⁻¹ * ρR * layerProd d₁.1.ρ)
                    = (layerProd d₁.1.ρ)⁻¹ * (ρR * ρR) * layerProd d₁.1.ρ := by group
                  _ = 1 := by rw [matchingPerms_sq_eq_one hρR]; group
              have hσi : σR⁻¹ = σR := inv_eq_of_mul_eq_one_right hσsq
              rw [show g_orb⁻¹ = σR * ρL by simp [g_orb, mul_inv_rev, hLi, hσi],
                Equiv.Perm.mul_apply]
              have h1' : ρL u ∉ d.H₀ := by have := (d.hH₀ u).mp hu; rwa [hL] at this
              by_contra h2'
              exact h1' ((d.hR_trans (ρL u)).mpr (by simpa [σR, hR, hρ] using h2'))
            induction z using Int.induction_on with
            | zero => simpa using hx
            | succ m ih =>
              rw [add_comm (m : ℤ) 1, zpow_one_add]; exact hstep1 _ ih
            | pred m ih =>
              rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
              exact hstep2 _ ih
          obtain ⟨x₀, hx1, hx2⟩ : ∃ x₀ : Fin (2 * k), x₀ ∈ d₁.1.H₀ ∧ x₀ ∈ d₂.1.H₀ := by
            by_cases h0 : (⟨0, by omega⟩ : Fin (2 * k)) ∈ d₁.1.H₀
            · exact ⟨⟨0, by omega⟩, h0, h0_iff.mp h0⟩
            · refine ⟨ρL ⟨0, by omega⟩, ?_, ?_⟩
              · by_contra hnr
                exact h0 ((d₁.1.hH₀ _).mpr (by rwa [hL1]))
              · by_contra hnr
                exact (mt h0_iff.mpr h0) ((d₂.1.hH₀ _).mpr (by rwa [hL2]))
          ext y
          constructor
          · intro hy
            have hsc := d₁.1.hcyc x₀ hx1 y hy
            rw [hL1, hR1] at hsc
            exact hinv_H d₂.1 hL2 hR2 hρ_eq.symm x₀ hx2 y hsc
          · intro hy
            have hsc := d₂.1.hcyc x₀ hx2 y hy
            rw [hL2, hR2, hρ_eq.symm] at hsc
            exact hinv_H d₁.1 hL1 hR1 rfl x₀ hx1 y hsc
        apply Subtype.ext
        cases d₁ with | mk x₁ hx₁ =>
        cases d₂ with | mk x₂ hx₂ =>
        cases x₁; cases x₂
        simp only [NiceCycleData.mk.injEq] at *
        exact ⟨hL1.trans hL2.symm, hH_eq, hρ_eq, hR1.trans hR2.symm⟩
      have hsub_t : F.image tag ⊆ Pg ×ˢ (Ph ×ˢ (Finset.univ : Finset Bool)) := by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨d, hd, rfl⟩ := hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hd,
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hd, Finset.mem_univ _⟩⟩
      calc F.card = (F.image tag).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Pg ×ˢ (Ph ×ˢ (Finset.univ : Finset Bool))).card := Finset.card_le_card hsub_t
        _ = 2 * (Pg.card * Ph.card) := by
            simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring
    let ρ_base : Fin (n - 1) → Perm (Fin (2 * k)) := fun i =>
      if hi : i ≠ ig ∧ i ≠ ih then τ ⟨i, hi⟩ else 1
    let ρl := prefixProd ρ_base ig.val (le_of_lt ig.isLt)
    let ρm := segProd ρ_base (ig.val + 1) ih.val (le_of_lt ih.isLt)
    let ρr := segProd ρ_base (ih.val + 1) (n - 1) le_rfl
    let toPgStar (σ : Perm (Fin (2 * k))) : Perm (Fin (2 * k)) :=
      σ * (ρl * ρL * ρl⁻¹) * σ⁻¹
    let toPhStar (σ : Perm (Fin (2 * k))) : Perm (Fin (2 * k)) :=
      ρm⁻¹ * σ⁻¹ * (ρr⁻¹ * ρR * ρr) * σ * ρm
    let PgStar := Pg.image toPgStar
    let PhStar := Ph.image toPhStar
    have hPg_le : Pg.card ≤ (2 * k)‼ * PgStar.card := by
      have hcov : Pg ⊆ PgStar.biUnion fun c =>
          Finset.univ.filter fun σ : Perm (Fin (2 * k)) => toPgStar σ = c := by
        intro σ hσ
        rw [Finset.mem_biUnion]
        exact ⟨toPgStar σ, Finset.mem_image_of_mem _ hσ,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hfib_c : ∀ c ∈ PgStar,
          (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => toPgStar σ = c).card =
            (2 * k)‼ := by
        intro c hc
        rw [Finset.mem_image] at hc
        obtain ⟨σ₀, _, rfl⟩ := hc
        have h1m : ρl * ρL * ρl⁻¹ ∈ matchingPerms k := matchingPerms_conj ρl hρL
        have h2m : toPgStar σ₀ ∈ matchingPerms k := matchingPerms_conj σ₀ h1m
        exact card_conj_fiber_matching hk1 h1m h2m
      calc Pg.card ≤ (PgStar.biUnion fun c =>
            Finset.univ.filter fun σ => toPgStar σ = c).card := Finset.card_le_card hcov
        _ ≤ ∑ c ∈ PgStar, (Finset.univ.filter fun σ => toPgStar σ = c).card :=
            Finset.card_biUnion_le
        _ = (2 * k)‼ * PgStar.card := by
            rw [Finset.sum_congr rfl hfib_c, Finset.sum_const, smul_eq_mul, mul_comm]
    have hPh_le : Ph.card ≤ (2 * k)‼ * PhStar.card := by
      have hcov : Ph ⊆ PhStar.biUnion fun c =>
          Finset.univ.filter fun σ : Perm (Fin (2 * k)) => toPhStar σ = c := by
        intro σ hσ
        rw [Finset.mem_biUnion]
        exact ⟨toPhStar σ, Finset.mem_image_of_mem _ hσ,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hfib_c : ∀ c ∈ PhStar,
          (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => toPhStar σ = c).card =
            (2 * k)‼ := by
        intro c hc
        rw [Finset.mem_image] at hc
        obtain ⟨σ₀, _, rfl⟩ := hc
        have hbij : (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => toPhStar σ =
            toPhStar σ₀).card =
            (Finset.univ.filter fun π : Perm (Fin (2 * k)) =>
              π * (ρr⁻¹ * ρR * ρr) * π⁻¹ = toPhStar σ₀).card := by
          refine Finset.card_bij (fun σ _ => (σ * ρm)⁻¹) ?_ ?_ ?_
          · intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, toPhStar] at hσ ⊢
            rw [← hσ]; group
          · intro σ₁ _ σ₂ _ h; exact mul_right_cancel (inv_injective h)
          · intro π hπ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, toPhStar] at hπ ⊢
            refine ⟨π⁻¹ * ρm⁻¹, ?_, by group⟩
            rw [← hπ]; group
        rw [hbij]
        have h1m : ρr⁻¹ * ρR * ρr ∈ matchingPerms k := by
          simpa [inv_inv] using matchingPerms_conj ρr⁻¹ hρR
        have h2m : toPhStar σ₀ ∈ matchingPerms k := by
          have : toPhStar σ₀ = (σ₀ * ρm)⁻¹ * (ρr⁻¹ * ρR * ρr) * ((σ₀ * ρm)⁻¹)⁻¹ := by
            dsimp only [toPhStar]; group
          rw [this]; exact matchingPerms_conj _ h1m
        exact card_conj_fiber_matching hk1 h1m h2m
      calc Ph.card ≤ (PhStar.biUnion fun c =>
            Finset.univ.filter fun σ => toPhStar σ = c).card := Finset.card_le_card hcov
        _ ≤ ∑ c ∈ PhStar, (Finset.univ.filter fun σ => toPhStar σ = c).card :=
            Finset.card_biUnion_le
        _ = (2 * k)‼ * PhStar.card := by
            rw [Finset.sum_congr rfl hfib_c, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrect : IsCliqueMatchingRect PgStar PhStar := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨σ, _, rfl⟩ := hx
        exact matchingPerms_conj σ (matchingPerms_conj ρl hρL)
      · intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨σ, _, rfl⟩ := hy
        have : toPhStar σ = (σ * ρm)⁻¹ * (ρr⁻¹ * ρR * ρr) * ((σ * ρm)⁻¹)⁻¹ := by
          dsimp only [toPhStar]; group
        rw [this]
        exact matchingPerms_conj _ (by simpa [inv_inv] using matchingPerms_conj ρr⁻¹ hρR)
      · intro x hx y hy
        rw [Finset.mem_image] at hx hy
        obtain ⟨σg, hσg, rfl⟩ := hx
        obtain ⟨σh, hσh, rfl⟩ := hy
        rw [Finset.mem_image] at hσg hσh
        obtain ⟨⟨d₁, hd₁⟩, hF1, rfl⟩ := hσg
        obtain ⟨⟨d₂, hd₂⟩, hF2, rfl⟩ := hσh
        have hk1' := (Finset.mem_filter.mp hF1).2
        have hk2' := (Finset.mem_filter.mp hF2).2
        have hL1 : d₁.ρL = ρL := congrArg (fun z : TypeKey => z.1.1) hk1'
        have hL2 : d₂.ρL = ρL := congrArg (fun z : TypeKey => z.1.1) hk2'
        have hR1 : d₁.ρR = ρR := congrArg (fun z : TypeKey => z.2.1.1) hk1'
        have hR2 : d₂.ρR = ρR := congrArg (fun z : TypeKey => z.2.1.1) hk2'
        have hτ1 : ∀ i : OtherIdx, d₁.ρ i.1 = τ i := fun i =>
          congrArg (fun z : TypeKey => z.2.2.1 i) hk1'
        have hτ2 : ∀ i : OtherIdx, d₂.ρ i.1 = τ i := fun i =>
          congrArg (fun z : TypeKey => z.2.2.1 i) hk2'
        obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := TropicalPoly.mem_mul.mp (hdel_spec d₁ hd₁).2
        obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := TropicalPoly.mem_mul.mp (hdel_spec d₂ hd₂).2
        obtain ⟨root, par, hpar, htree_eq⟩ :=
          mem_dstPoly.mp (hsub' (TropicalPoly.add_mem_mul ha₁ hb₂))
        let ρ_comb : Fin (n - 1) → Perm (Fin (2 * k)) := fun i =>
          if i = ig then d₁.ρ ig else if i = ih then d₂.ρ ih else ρ_base i
        have hcomb_edge : ∀ u v : DSTVertex n k, (u, v) ∈ outTreeEdgeSet root par →
            (u.1.val = 0 ∧ v.1.val = 0 ∧ v.2 = ρL u.2) ∨
            (u.1.val = n - 1 ∧ v.1.val = n - 1 ∧ v.2 = ρR u.2) ∨
            (∃ i : Fin (n - 1),
              (u.1.val = i.val ∧ v.1.val = i.val + 1 ∧ v.2 = ρ_comb i u.2) ∨
              (u.1.val = i.val + 1 ∧ v.1.val = i.val ∧ u.2 = ρ_comb i v.2)) := by
          intro u v huv
          have hmem_ab : (u, v) ∈ a₁.support ∪ b₂.support := by
            have h1 : (a₁ + b₂).support = a₁.support ∪ b₂.support := by
              ext e; simp only [Finsupp.mem_support_iff, Finsupp.add_apply,
                Finset.mem_union]; omega
            rw [← h1, htree_eq, support_finsetMonomial]; exact huv
          have hnice_edge : ∀ (d : NiceCycleData n k), (u,
            v) ∈ permEdgeSet (niceCyclePerm hn2 d) →
              (u.1.val = 0 ∧ v.1.val = 0 ∧ v.2 = d.ρL u.2) ∨
              (u.1.val = n - 1 ∧ v.1.val = n - 1 ∧ v.2 = d.ρR u.2) ∨
              (∃ i : Fin (n - 1),
                (u.1.val = i.val ∧ v.1.val = i.val + 1 ∧ v.2 = d.ρ i u.2) ∨
                (u.1.val = i.val + 1 ∧ v.1.val = i.val ∧ u.2 = d.ρ i v.2)) := by
            intro d he
            have hπ := mem_permEdgeSet.mp he
            dsimp only at hπ
            rw [niceCyclePerm_apply] at hπ
            split_ifs at hπ with hr hc hc
            · right; right
              refine ⟨⟨u.1.val, by omega⟩, Or.inl ⟨rfl, ?_, ?_⟩⟩
              · exact (congrArg (fun p : DSTVertex n k => p.1.val) hπ).symm
              · exact (congrArg Prod.snd hπ).symm
            · right; left
              have hcl : u.1.val = n - 1 := by have := u.1.isLt; omega
              exact ⟨hcl, (congrArg (fun p : DSTVertex n k => p.1.val) hπ).symm.trans hcl,
                (congrArg Prod.snd hπ).symm⟩
            · right; right
              refine ⟨⟨u.1.val - 1, by have := u.1.isLt; omega⟩,
                Or.inr ⟨by dsimp; omega, ?_, ?_⟩⟩
              · exact (congrArg (fun p : DSTVertex n k => p.1.val) hπ).symm
              · have h2 := congrArg Prod.snd hπ
                dsimp only at h2; rw [← h2, perm_apply_inv]
            · left
              have hc0 : u.1.val = 0 := by omega
              exact ⟨hc0, (congrArg (fun p : DSTVertex n k => p.1.val) hπ).symm.trans hc0,
                (congrArg Prod.snd hπ).symm⟩
          rcases Finset.mem_union.mp hmem_ab with ha | hb
          · have he1 : (u, v) ∈ permEdgeSet (niceCyclePerm hn2 d₁) := by
              have h1 : (a₁ + b₁).support = a₁.support ∪ b₁.support := by
                ext e; simp only [Finsupp.mem_support_iff, Finsupp.add_apply,
                  Finset.mem_union]; omega
              have hm := Finset.mem_union_left b₁.support ha
              rw [← h1, hab₁, support_finsetMonomial] at hm
              exact Finset.mem_of_mem_erase hm
            rcases hnice_edge d₁ he1 with h | h | ⟨i, h⟩
            · left; rwa [← hL1]
            · right; left; rwa [← hR1]
            · right; right; refine ⟨i, ?_⟩
              have hnot_ih : i ≠ ih := by
                intro heq
                have hmemL : (u, v) ∈ dstLayerEdges n k ih := by
                  rw [mem_dstLayerEdges_iff, ← heq]; rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩
                  · exact Or.inl ⟨a, b⟩
                  · exact Or.inr ⟨a, b⟩
                exact Finset.disjoint_left.mp hih_disj hmemL
                  (TropicalPoly.support_subset_support ha₁ ha)
              have hρeq : d₁.ρ i = ρ_comb i := by
                by_cases hig' : i = ig
                · rw [hig']; simp [ρ_comb]
                · simp [ρ_comb, hig', hnot_ih, ρ_base, hτ1 ⟨i, hig', hnot_ih⟩]
              rwa [← hρeq]
          · have he2 : (u, v) ∈ permEdgeSet (niceCyclePerm hn2 d₂) := by
              have h1 : (a₂ + b₂).support = a₂.support ∪ b₂.support := by
                ext e; simp only [Finsupp.mem_support_iff, Finsupp.add_apply,
                  Finset.mem_union]; omega
              have hm := Finset.mem_union_right a₂.support hb
              rw [← h1, hab₂, support_finsetMonomial] at hm
              exact Finset.mem_of_mem_erase hm
            rcases hnice_edge d₂ he2 with h | h | ⟨i, h⟩
            · left; rwa [← hL2]
            · right; left; rwa [← hR2]
            · right; right; refine ⟨i, ?_⟩
              have hnot_ig : i ≠ ig := by
                intro heq
                have hmemL : (u, v) ∈ dstLayerEdges n k ig := by
                  rw [mem_dstLayerEdges_iff, ← heq]; rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩
                  · exact Or.inl ⟨a, b⟩
                  · exact Or.inr ⟨a, b⟩
                exact Finset.disjoint_left.mp hig_disj hmemL
                  (TropicalPoly.support_subset_support hb₂ hb)
              have hρeq : d₂.ρ i = ρ_comb i := by
                by_cases hih' : i = ih
                · rw [hih']; simp [ρ_comb, (_root_.ne_of_lt hlt).symm]
                · simp [ρ_comb, hnot_ig, hih', ρ_base, hτ2 ⟨i, hnot_ig, hih'⟩]
              rwa [← hρeq]
        set σR_comb := (layerProd ρ_comb)⁻¹ * ρR * layerProd ρ_comb
        let proj0 (v : DSTVertex n k) : Fin (2 * k) :=
          (prefixProd ρ_comb v.1.val (by have := v.1.isLt; omega))⁻¹ v.2
        let Rel (a b : Fin (2 * k)) : Prop := b = ρL a ∨ b = σR_comb a
        have hRel_symm : ∀ a b, Rel a b → Rel b a := by
          intro a b hab
          have hLsq := matchingPerms_sq_eq_one hρL
          have hRsq := matchingPerms_sq_eq_one hρR
          rcases hab with rfl | rfl
          · left; symm; change (ρL * ρL) a = a; rw [hLsq]; rfl
          · right
            have hσsq : σR_comb * σR_comb = 1 := by
              dsimp only [σR_comb]
              calc ((layerProd ρ_comb)⁻¹ * ρR * layerProd ρ_comb) *
                      ((layerProd ρ_comb)⁻¹ * ρR * layerProd ρ_comb)
                  = (layerProd ρ_comb)⁻¹ * (ρR * ρR) * layerProd ρ_comb := by group
                _ = 1 := by rw [hRsq]; group
            symm; change (σR_comb * σR_comb) a = a; rw [hσsq]; rfl
        have hpf_eq : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ n - 1) (h2 : m₂ ≤ n - 1), m₁ = m₂ →
            prefixProd ρ_comb m₁ h1 = prefixProd ρ_comb m₂ h2 := fun _ _ _ _ heq => by
          subst heq; rfl
        have hstep_proj : ∀ u v : DSTVertex n k, (u, v) ∈ outTreeEdgeSet root par →
            Relation.ReflTransGen Rel (proj0 u) (proj0 v) := by
          intro u v huv
          rcases hcomb_edge u v huv with ⟨hu0, hv0, hL⟩ | ⟨hun, hvn, hR⟩ | ⟨i, h⟩
          · apply Relation.ReflTransGen.single; left
            have hpu : proj0 u = u.2 := by
              dsimp only [proj0]; rw [hpf_eq _ 0 _ (Nat.zero_le _) hu0]; rfl
            have hpv : proj0 v = v.2 := by
              dsimp only [proj0]; rw [hpf_eq _ 0 _ (Nat.zero_le _) hv0]; rfl
            rw [hpu, hpv, hL]
          · apply Relation.ReflTransGen.single; right
            have hpu : proj0 u = (layerProd ρ_comb)⁻¹ u.2 := by
              dsimp only [proj0]; rw [hpf_eq _ (n - 1) _ le_rfl hun]; rfl
            have hpv : proj0 v = (layerProd ρ_comb)⁻¹ v.2 := by
              dsimp only [proj0]; rw [hpf_eq _ (n - 1) _ le_rfl hvn]; rfl
            rw [hpu, hpv, hR]
            simp [σR_comb, Equiv.Perm.mul_apply]
          · suffices heq : proj0 u = proj0 v by rw [heq]
            have hstep_pf : ∀ (a b : ℕ) (ha : a ≤ n - 1) (hb : b ≤ n - 1) (hab : a = b + 1),
                prefixProd ρ_comb a ha = ρ_comb ⟨b, by omega⟩ * prefixProd ρ_comb b hb := by
              rintro _ b ha hb rfl; rfl
            rcases h with ⟨hu, hv, hρ⟩ | ⟨hu, hv, hρ⟩
            · dsimp only [proj0]
              have hpf : prefixProd ρ_comb v.1.val (by have := v.1.isLt; omega) =
                  ρ_comb i * prefixProd ρ_comb u.1.val (by have := u.1.isLt; omega) := by
                have h1 := hstep_pf v.1.val u.1.val (by have := v.1.isLt; omega)
                  (by have := u.1.isLt; omega) (by omega)
                have hfi : (⟨u.1.val, by omega⟩ : Fin (n - 1)) = i := Fin.ext hu
                rwa [hfi] at h1
              rw [hpf, mul_inv_rev, Equiv.Perm.mul_apply, hρ, perm_inv_apply]
            · dsimp only [proj0]
              have hpf : prefixProd ρ_comb u.1.val (by have := u.1.isLt; omega) =
                  ρ_comb i * prefixProd ρ_comb v.1.val (by have := v.1.isLt; omega) := by
                have h1 := hstep_pf u.1.val v.1.val (by have := u.1.isLt; omega)
                  (by have := v.1.isLt; omega) (by omega)
                have hfi : (⟨v.1.val, by omega⟩ : Fin (n - 1)) = i := Fin.ext hv
                rwa [hfi] at h1
              rw [hpf, mul_inv_rev, Equiv.Perm.mul_apply, hρ, perm_inv_apply]
        have hreach_root : ∀ v : DSTVertex n k,
            Relation.ReflTransGen Rel (proj0 root) (proj0 v) := by
          intro v
          obtain ⟨m, hm⟩ := hpar.reach v
          induction m generalizing v with
          | zero => simp only [Function.iterate_zero, id_eq] at hm; rw [hm]
          | succ m ih =>
            by_cases hvr : v = root
            · rw [hvr]
            · have hmem : (par v, v) ∈ outTreeEdgeSet root par :=
                mem_outTreeEdgeSet.mpr ⟨hvr, rfl⟩
              have hnext : par^[m] (par v) = root := by
                rwa [← Function.iterate_succ_apply]
              exact (ih (par v) hnext).trans (hstep_proj (par v) v hmem)
        have hconn : ∀ x y : Fin (2 * k), Relation.ReflTransGen Rel x y := by
          intro x y
          have hproj_zero : ∀ z : Fin (2 * k), proj0 (⟨0, by omega⟩, z) = z := fun z => by
            dsimp only [proj0]; rw [prefixProd_zero]; rfl
          have hx : Relation.ReflTransGen Rel (proj0 root) x := by
            simpa only [hproj_zero] using hreach_root (⟨0, by omega⟩, x)
          have hy : Relation.ReflTransGen Rel (proj0 root) y := by
            simpa only [hproj_zero] using hreach_root (⟨0, by omega⟩, y)
          have hx_sym : Relation.ReflTransGen Rel x (proj0 root) := by
            induction hx with
            | refl => exact .refl
            | tail _ hstep ih =>
              exact (Relation.ReflTransGen.single (hRel_symm _ _ hstep)).trans ih
          exact hx_sym.trans hy
        have hσR_m : σR_comb ∈ matchingPerms k := by
          simpa [inv_inv] using matchingPerms_conj (layerProd ρ_comb)⁻¹ hρR
        have h2cyc : ρL * σR_comb ∈ twoCyclePerms k :=
          mul_mem_twoCyclePerms_of_connected hk1 hρL hσR_m hconn
        have hsplit : layerProd ρ_comb = ρr * d₂.ρ ih * ρm * d₁.ρ ig * ρl := by
          rw [layerProd_eq_segProd]
          have h1 := (segProd_mul_segProd ρ_comb (Nat.zero_le _) ih.isLt le_rfl).symm
          have h2 := (segProd_mul_segProd ρ_comb (Nat.zero_le _) (Nat.le_succ _) ih.isLt).symm
          have h3 := (segProd_mul_segProd ρ_comb (Nat.zero_le _) (by omega : ig.val + 1 ≤
            ih.val) (le_of_lt ih.isLt)).symm
          have h4 := (segProd_mul_segProd ρ_comb (Nat.zero_le _) (Nat.le_succ _)
            (by omega : ig.val + 1 ≤ n - 1)).symm
          rw [h1, h2, h3, h4, segProd_succ_eq, segProd_succ_eq, segProd_zero_eq_prefixProd]
          have hSr : segProd ρ_comb (ih.val + 1) (n - 1) le_rfl = ρr :=
            segProd_congr le_rfl fun i hi1 _ => by
              have h1' : i ≠ ih := fun h => by rw [h] at hi1; omega
              have h2' : i ≠ ig := fun h => by
                rw [h] at hi1; have : ig.val < ih.val := hlt; omega
              simp [ρ_comb, h1', h2']
          have hSm : segProd ρ_comb (ig.val + 1) ih.val (le_of_lt ih.isLt) = ρm :=
            segProd_congr (le_of_lt ih.isLt) fun i hi1 hi2 => by
              have h1' : i ≠ ig := fun h => by rw [h] at hi1; omega
              have h2' : i ≠ ih := fun h => by rw [h] at hi2; omega
              simp [ρ_comb, h1', h2']
          have hSl : prefixProd ρ_comb ig.val (le_of_lt ig.isLt) = ρl := by
            dsimp only [ρl]
            rw [← segProd_zero_eq_prefixProd, ← segProd_zero_eq_prefixProd]
            exact segProd_congr (le_of_lt ig.isLt) fun i _ hi2 => by
              have h1' : i ≠ ig := fun h => by rw [h] at hi2; omega
              have h2' : i ≠ ih := fun h => by
                rw [h] at hi2; have : ig.val < ih.val := hlt; omega
              simp [ρ_comb, h1', h2']
          have hih_val : ρ_comb ⟨ih.val, ih.isLt⟩ = d₂.ρ ih := by
            have hne : ih ≠ ig := (_root_.ne_of_lt hlt).symm
            simp [ρ_comb, Fin.eta, hne]
          have hig_val : ρ_comb ⟨ig.val, by omega⟩ = d₁.ρ ig := by
            simp [ρ_comb, Fin.eta]
          rw [hSr, hSm, hSl, hih_val, hig_val]; group
        have hconj_eq : (d₁.ρ ig * ρl) * (ρL * σR_comb) * (d₁.ρ ig * ρl)⁻¹ =
            toPgStar (d₁.ρ ig) * toPhStar (d₂.ρ ih) := by
          dsimp only [σR_comb, toPgStar, toPhStar]
          rw [hsplit]
          group
        have hprod_2cyc : toPgStar (d₁.ρ ig) * toPhStar (d₂.ρ ih) ∈ twoCyclePerms k := by
          rw [← hconj_eq]
          exact twoCyclePerms_conj (d₁.ρ ig * ρl) h2cyc
        have hswap : toPhStar (d₂.ρ ih) * toPgStar (d₁.ρ ig) =
            toPhStar (d₂.ρ ih) * (toPgStar (d₁.ρ ig) * toPhStar (d₂.ρ ih)) *
              (toPhStar (d₂.ρ ih))⁻¹ := by group
        rw [hswap]
        exact twoCyclePerms_conj _ hprod_2cyc
    have hmm := mm_star_size_bound hk hrect
    have hF_nat : F.card ≤ 2 * ((2 * k)‼ ^ 2 * (PgStar.card * PhStar.card)) := by
      calc F.card ≤ 2 * (Pg.card * Ph.card) := hF_le
        _ ≤ 2 * (((2 * k)‼ * PgStar.card) * ((2 * k)‼ * PhStar.card)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hPg_le hPh_le)
        _ = 2 * ((2 * k)‼ ^ 2 * (PgStar.card * PhStar.card)) := by ring
    calc (F.card : ℝ)
        ≤ 2 * (((2 * k)‼ : ℝ) ^ 2 * ((PgStar.card * PhStar.card : ℕ) : ℝ)) := by
          exact_mod_cast hF_nat
      _ ≤ 2 * (((2 * k)‼ : ℝ) ^ 2 * (((2 * k - 1)! : ℝ) *
            (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by norm_num)
          simpa [Nat.cast_mul] using hmm
      _ = (2 * ((2 * k)‼ : ℝ) ^ 2 * ((2 * k - 1)! : ℝ)) *
            (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by ring
  have hid : (k * (2 * k - 1)‼ ^ 2 * ((2 * k)!) ^ (n - 3)) *
      (2 * (2 * k)‼ ^ 2 * (2 * k - 1)!) = ((2 * k)!) ^ n := by
    have h1 : (2 * k - 1)‼ * (2 * k)‼ = (2 * k)! := by
      have h := doubleFactorial_succ_mul_doubleFactorial (2 * k - 1)
      have h2 : 2 * k - 1 + 1 = 2 * k := by omega
      rw [h2, mul_comm] at h; exact h
    have h2 : (2 * k) * (2 * k - 1)! = (2 * k)! := by
      conv_rhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    calc (k * (2 * k - 1)‼ ^ 2 * ((2 * k)!) ^ (n - 3)) * (2 * (2 * k)‼ ^ 2 * (2 * k - 1)!)
        = ((2 * k)!) ^ (n - 3) * (((2 * k - 1)‼ * (2 * k)‼) ^ 2 * ((2 * k) * (2 * k - 1)!)) := by
          ring
      _ = ((2 * k)!) ^ (n - 3) * (((2 * k)!) ^ 2 * (2 * k)!) := by rw [h1, h2]
      _ = ((2 * k)!) ^ n := by
          rw [← pow_succ, ← pow_add, show n - 3 + (2 + 1) = n by omega]
  calc (Cov'.card : ℝ)
      = ∑ κ : TypeKey, ((Cov'.attach.filter fun d => keyOf d.1 d.2 = κ).card : ℝ) := by
        rw [hpart]; push_cast; rfl
    _ ≤ ∑ _κ : TypeKey, ((2 * ((2 * k)‼ : ℝ) ^ 2 * ((2 * k - 1)! : ℝ)) *
          (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k)) :=
        Finset.sum_le_sum fun κ _ => hfiber κ
    _ = (Fintype.card TypeKey : ℝ) * ((2 * ((2 * k)‼ : ℝ) ^ 2 * ((2 * k - 1)! : ℝ)) *
          (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (((k * (2 * k - 1)‼ ^ 2 * ((2 * k)!) ^ (n - 3)) *
          (2 * (2 * k)‼ ^ 2 * (2 * k - 1)!) : ℕ) : ℝ) *
          (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by
        rw [hTypeKey_card]; push_cast; ring
    _ = (((2 * k)!) ^ n : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
          (2 * (k : ℝ) * Real.log k) := by rw [hid]; push_cast; rfl

/-! ### Claim 6.2 (`clm:dst_rect_bound`) and Lemma 6.1 (`lem:tc_dst`) -/

/-- Claim 6.2 (`clm:dst_rect_bound`): for every $k \ge 2$ and $n > 12 k^2 \ln k + 3$, any
degree-balanced rectangle $g \cdot h \subseteq DST_{H_{n, k}}$ covers at most
`((2k)!)^n * C_k⁻¹ * (2 * k * ln k)` nice Hamiltonian cycles. -/
theorem dst_rect_bound {n k dg dh : ℕ} (hk : 2 ≤ k)
    (hn : 12 * (k : ℝ) ^ 2 * Real.log k + 3 < (n : ℝ))
    {g h : TropicalPoly (DSTVertex n k × DSTVertex n k)}
    (hsub : TropicalPoly.mul g h ⊆ dstPoly (dstGraph n k))
    (hdg : 3 * dg ≤ 2 * (2 * k * n - 1)) (hdh : 3 * dh ≤ 2 * (2 * k * n - 1))
    (hghom : g.IsHomogeneous dg) (hhhom : h.IsHomogeneous dh) :
    (Nat.card {d : NiceCycleData n k // CoversNiceCycle (two_le_of_dst_cond hk hn) g h d} : ℝ) ≤
      (((2 * k)!) ^ n : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by
  classical
  have hn4 : 4 ≤ n := four_le_of_dst_cond hk hn
  have hn2 : 2 ≤ n := two_le_of_dst_cond hk hn
  have hk1 : 1 ≤ k := by omega
  have hlogk : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := half_le_log_of_two_le hk
  let Cov : Finset (NiceCycleData n k) := Finset.univ.filter fun d => CoversNiceCycle hn2 g h d
  by_cases hCov_ne : Cov.Nonempty
  · obtain ⟨d₀, hd₀⟩ := hCov_ne
    obtain ⟨r₀, _, hm₀⟩ := (Finset.mem_filter.mp hd₀).2
    obtain ⟨g₀, hg₀, h₀, hh₀, hgh₀⟩ := TropicalPoly.mem_mul.mp hm₀
    let Mg : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i => Disjoint (dstLayerEdges n k i) h.support
    let Mh : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i => Disjoint (dstLayerEdges n k i) g.support
    let NonMono : Finset (Fin (n - 1)) := Finset.univ.filter fun i =>
      ¬ Disjoint (dstLayerEdges n k i) g.support ∧ ¬ Disjoint (dstLayerEdges n k i) h.support
    have hlayer_card_d : ∀ (d : NiceCycleData n k) (r : Fin (2 * k)) (i : Fin (n - 1)),
        (((permEdgeSet (niceCyclePerm hn2 d)).erase
          ((⟨0, by omega⟩, r), (⟨0, by omega⟩, d.ρL r))) ∩ dstLayerEdges n k i).card = 2 * k := by
      intro d r i
      let c₁ : Fin n := ⟨i.val, by omega⟩
      let c₂ : Fin n := ⟨i.val + 1, by omega⟩
      let Hi := d.H₀.image (prefixProd d.ρ i.val (by have := i.isLt; omega))
      let edgeOf : Fin (2 * k) → DSTVertex n k × DSTVertex n k := fun u =>
        if u ∈ Hi then ((c₁, u), (c₂, d.ρ i u)) else ((c₂, d.ρ i u), (c₁, u))
      have heq_set : (((permEdgeSet (niceCyclePerm hn2 d)).erase
          ((⟨0, by omega⟩, r), (⟨0, by omega⟩, d.ρL r))) ∩ dstLayerEdges n k i) =
          Finset.univ.image edgeOf := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_erase, mem_permEdgeSet, mem_dstLayerEdges_iff,
          Finset.mem_image, Finset.mem_univ, true_and]
        have hlt : i.val + 1 < n := by omega
        have hpos : 0 < i.val + 1 := by omega
        have hH_step : ∀ u : Fin (2 * k),
            d.ρ i u ∈ d.H₀.image (prefixProd d.ρ (i.val + 1) (by omega)) ↔ u ∈ Hi := by
          intro u
          simp only [Hi, Finset.mem_image]
          constructor
          · rintro ⟨x, hx, hux⟩
            refine ⟨x, hx, (d.ρ i).injective ?_⟩
            simpa [prefixProd_succ, Fin.eta] using hux
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, hx, by simp [prefixProd_succ, Fin.eta]⟩
        constructor
        · rintro ⟨⟨_, hπ⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hc1 : e.1.1 = c₁ := Fin.ext h1
            have hc2 : e.2.1 = c₂ := Fin.ext h2
            refine ⟨e.1.2, ?_⟩
            have hu : e.1.2 ∈ Hi := by
              by_contra hnu
              rw [niceCyclePerm_apply] at hπ
              simp only [hc1] at hπ
              have hnu' : e.1.2 ∉ d.H₀.image (prefixProd d.ρ c₁.val (by omega)) := hnu
              simp only [hnu', ↓reduceIte] at hπ
              split_ifs at hπ with hpos1
              · have := congrArg (fun p : DSTVertex n k => p.1.val) hπ; dsimp at this; omega
              · have := congrArg (fun p : DSTVertex n k => p.1.val) hπ; dsimp [c₁] at this; omega
            have hval : niceCyclePerm hn2 d (c₁, e.1.2) = (c₂, d.ρ i e.1.2) := by
              rw [niceCyclePerm_apply]
              have hu' : e.1.2 ∈ d.H₀.image (prefixProd d.ρ c₁.val (by omega)) := hu
              simp [hu', hlt, c₁, c₂]
            have he1 : e.1 = (c₁, e.1.2) := Prod.ext hc1 rfl
            have he2 : e.2 = (c₂, d.ρ i e.1.2) := by rw [← hπ, he1, hval]
            simp only [edgeOf, hu, ↓reduceIte]
            exact Prod.ext he1.symm he2.symm
          · have hc1 : e.1.1 = c₂ := Fin.ext h1
            have hc2 : e.2.1 = c₁ := Fin.ext h2
            refine ⟨e.2.2, ?_⟩
            have hnu : e.2.2 ∉ Hi := by
              intro hu
              have hnot_in : e.1.2 ∉ d.H₀.image (prefixProd d.ρ (i.val + 1) (by omega)) := by
                by_contra hin
                rw [niceCyclePerm_apply] at hπ
                simp only [hc1] at hπ
                have hin' : e.1.2 ∈ d.H₀.image (prefixProd d.ρ c₂.val (by omega)) := hin
                simp only [hin', ↓reduceIte] at hπ
                split_ifs at hπ with hlt2
                · have := congrArg (fun p : DSTVertex n k => p.1.val) hπ; dsimp [c₂] at this; omega
                · have := congrArg (fun p : DSTVertex n k => p.1.val) hπ; dsimp [c₂] at this; omega
              have hstep_b : niceCyclePerm hn2 d (c₂, e.1.2) = (c₁, (d.ρ i)⁻¹ e.1.2) := by
                rw [niceCyclePerm_apply]
                dsimp only
                have hnot' : e.1.2 ∉ d.H₀.image (prefixProd d.ρ c₂.val (by omega)) := hnot_in
                simp only [hnot', ↓reduceIte, hpos, ↓reduceDIte, c₁, c₂]
                have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin (n - 1)) = i :=
                  Fin.ext (Nat.add_sub_cancel _ 1)
                rw [hfin]
                exact Prod.ext (Fin.ext (Nat.add_sub_cancel _ 1)) rfl
              have he1 : e.1 = (c₂, e.1.2) := Prod.ext hc1 rfl
              have he2 : e.2.2 = (d.ρ i)⁻¹ e.1.2 := by
                have := congrArg Prod.snd (hstep_b.symm.trans (he1 ▸ hπ))
                exact this.symm
              rw [he2] at hu
              exact hnot_in (by simpa [perm_apply_inv] using (hH_step ((d.ρ i)⁻¹ e.1.2)).mpr hu)
            have hnot_w : d.ρ i e.2.2 ∉ d.H₀.image (prefixProd d.ρ (i.val + 1) (by omega)) :=
              fun h => hnu ((hH_step e.2.2).mp h)
            have hstep_b : niceCyclePerm hn2 d (c₂, d.ρ i e.2.2) = (c₁, e.2.2) := by
              rw [niceCyclePerm_apply]
              dsimp only
              have hnot' : d.ρ i e.2.2 ∉ d.H₀.image (prefixProd d.ρ c₂.val (by omega)) := hnot_w
              simp only [hnot', ↓reduceIte, hpos, ↓reduceDIte, c₁, c₂]
              have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin (n - 1)) = i :=
                Fin.ext (Nat.add_sub_cancel _ 1)
              rw [hfin, perm_inv_apply]
              exact Prod.ext (Fin.ext (Nat.add_sub_cancel _ 1)) rfl
            have he2 : e.2 = (c₁, e.2.2) := Prod.ext hc2 rfl
            have he1 : e.1 = (c₂, d.ρ i e.2.2) :=
              (niceCyclePerm hn2 d).injective ((hπ.trans he2).trans hstep_b.symm)
            simp only [edgeOf, hnu, ↓reduceIte]
            exact Prod.ext he1.symm he2.symm
        · rintro ⟨u, rfl⟩
          dsimp only [edgeOf]
          split_ifs with hu
          · refine ⟨⟨fun h => by
                have := congrArg (fun p : DSTVertex n k × DSTVertex n k => (p.1.1.val, p.2.1.val)) h
                simp [c₁, c₂] at this, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
            rw [niceCyclePerm_apply]
            have hu' : u ∈ d.H₀.image (prefixProd d.ρ c₁.val (by omega)) := hu
            simp [hu', hlt, c₁, c₂]
          · refine ⟨⟨fun h => by
                have := congrArg (fun p : DSTVertex n k × DSTVertex n k => (p.1.1.val, p.2.1.val)) h
                simp [c₁, c₂] at this, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
            have hnot' : d.ρ i u ∉ d.H₀.image (prefixProd d.ρ c₂.val (by omega)) :=
              fun h => hu ((hH_step u).mp h)
            rw [niceCyclePerm_apply]
            dsimp only
            simp only [hnot', ↓reduceIte, hpos, ↓reduceDIte, c₁, c₂]
            have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin (n - 1)) = i :=
              Fin.ext (Nat.add_sub_cancel _ 1)
            rw [hfin, perm_inv_apply]
            exact Prod.ext (Fin.ext (Nat.add_sub_cancel _ 1)) rfl
      rw [heq_set, Finset.card_image_of_injective _ (fun u₁ u₂ heq => by
        dsimp only [edgeOf] at heq
        split_ifs at heq with h1 h2 h2
        · exact (Prod.mk.inj (Prod.mk.inj heq).1).2
        · exfalso
          have := congrArg (fun p : DSTVertex n k × DSTVertex n k => p.1.1.val) heq
          dsimp [c₁, c₂] at this; omega
        · exfalso
          have := congrArg (fun p : DSTVertex n k × DSTVertex n k => p.1.1.val) heq
          dsimp [c₁, c₂] at this; omega
        · exact (Prod.mk.inj (Prod.mk.inj heq).2).2), Finset.card_univ, Fintype.card_fin]
    have hsup₀ : g₀.support ∪ h₀.support =
        (permEdgeSet (niceCyclePerm hn2 d₀)).erase ((⟨0, by omega⟩, r₀), (⟨0, by omega⟩,
          d₀.ρL r₀)) := by
      have h1 : (g₀ + h₀).support = g₀.support ∪ h₀.support := by
        ext e; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]; omega
      rw [← h1, hgh₀, support_finsetMonomial]
    have hMg_Mh_disj : Disjoint Mg Mh := by
      rw [Finset.disjoint_left]
      intro i hig hih
      have hcard := hlayer_card_d d₀ r₀ i
      have hempty : ((permEdgeSet (niceCyclePerm hn2 d₀)).erase
          ((⟨0, by omega⟩, r₀), (⟨0, by omega⟩, d₀.ρL r₀))) ∩ dstLayerEdges n k i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [Finset.mem_inter, ← hsup₀, Finset.mem_union] at he
        rcases he.1 with ha | hb
        · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hih).2 he.2
            (TropicalPoly.support_subset_support hg₀ ha)
        · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hig).2 he.2
            (TropicalPoly.support_subset_support hh₀ hb)
      rw [hempty, Finset.card_empty] at hcard; omega
    have hlayer_sum : Mg.card + Mh.card + NonMono.card = n - 1 := by
      have hun : Mg ∪ Mh ∪ NonMono = Finset.univ := by
        ext i; simp only [Mg, Mh, NonMono, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; tauto
      have hdisj2 : Disjoint (Mg ∪ Mh) NonMono := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Mg, Mh, NonMono, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h' | h'
        · exact h2.2.2 h'.2
        · exact h2.2.1 h'.2
      rw [← Finset.card_union_of_disjoint hMg_Mh_disj, ← Finset.card_union_of_disjoint hdisj2,
        hun, Finset.card_univ, Fintype.card_fin]
    have hMg_deg : Mg.card * (2 * k) ≤ dg := by
      let S₀ := (permEdgeSet (niceCyclePerm hn2 d₀)).erase
        ((⟨0, by omega⟩, r₀), (⟨0, by omega⟩, d₀.ρL r₀))
      have hsub_g0 : Mg.biUnion (fun i => S₀ ∩ dstLayerEdges n k i) ⊆ g₀.support := by
        intro e he
        rw [Finset.mem_biUnion] at he
        obtain ⟨i, hi, he_i⟩ := he
        rw [Finset.mem_inter] at he_i
        have hm : e ∈ g₀.support ∪ h₀.support := by rw [hsup₀]; exact he_i.1
        exact (Finset.mem_union.mp hm).resolve_right fun hh' =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 he_i.2
            (TropicalPoly.support_subset_support hh₀ hh')
      have hpw : Set.PairwiseDisjoint (Mg : Set (Fin (n - 1)))
          (fun i => S₀ ∩ dstLayerEdges n k i) :=
        fun _ _ _ _ hij =>
          (disjoint_dstLayerEdges hij).mono Finset.inter_subset_right Finset.inter_subset_right
      have hbi : (Mg.biUnion fun i => S₀ ∩ dstLayerEdges n k i).card = Mg.card * (2 * k) := by
        rw [Finset.card_biUnion hpw, Finset.sum_congr rfl (fun i _ => hlayer_card_d d₀ r₀ i),
          Finset.sum_const, smul_eq_mul]
      have hml_g0 : IsMultilinearMonomial g₀ := by
        rw [isMultilinearMonomial_iff]; intro e
        have hml := isMultilinearMonomial_iff.mp
          (TropicalPoly.isMultilinear_iff.mp (dstPoly_isMultilinear _) _
            (hsub (TropicalPoly.add_mem_mul hg₀ hh₀))) e
        simp only [Finsupp.add_apply] at hml; omega
      have hdeg_g0 : g₀.support.card = dg := by
        rw [← monomialDeg_finsetMonomial, ← eq_finsetMonomial_support hml_g0]
        exact TropicalPoly.isHomogeneous_iff.mp hghom g₀ hg₀
      rw [← hdeg_g0, ← hbi]; exact Finset.card_le_card hsub_g0
    have hMh_deg : Mh.card * (2 * k) ≤ dh := by
      let S₀ := (permEdgeSet (niceCyclePerm hn2 d₀)).erase
        ((⟨0, by omega⟩, r₀), (⟨0, by omega⟩, d₀.ρL r₀))
      have hsub_h0 : Mh.biUnion (fun i => S₀ ∩ dstLayerEdges n k i) ⊆ h₀.support := by
        intro e he
        rw [Finset.mem_biUnion] at he
        obtain ⟨i, hi, he_i⟩ := he
        rw [Finset.mem_inter] at he_i
        have hm : e ∈ g₀.support ∪ h₀.support := by rw [hsup₀]; exact he_i.1
        exact (Finset.mem_union.mp hm).resolve_left fun hg' =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 he_i.2
            (TropicalPoly.support_subset_support hg₀ hg')
      have hpw : Set.PairwiseDisjoint (Mh : Set (Fin (n - 1)))
          (fun i => S₀ ∩ dstLayerEdges n k i) :=
        fun _ _ _ _ hij =>
          (disjoint_dstLayerEdges hij).mono Finset.inter_subset_right Finset.inter_subset_right
      have hbi : (Mh.biUnion fun i => S₀ ∩ dstLayerEdges n k i).card = Mh.card * (2 * k) := by
        rw [Finset.card_biUnion hpw, Finset.sum_congr rfl (fun i _ => hlayer_card_d d₀ r₀ i),
          Finset.sum_const, smul_eq_mul]
      have hml_h0 : IsMultilinearMonomial h₀ := by
        rw [isMultilinearMonomial_iff]; intro e
        have hml := isMultilinearMonomial_iff.mp
          (TropicalPoly.isMultilinear_iff.mp (dstPoly_isMultilinear _) _
            (hsub (TropicalPoly.add_mem_mul hg₀ hh₀))) e
        simp only [Finsupp.add_apply] at hml; omega
      have hdeg_h0 : h₀.support.card = dh := by
        rw [← monomialDeg_finsetMonomial, ← eq_finsetMonomial_support hml_h0]
        exact TropicalPoly.isHomogeneous_iff.mp hhhom h₀ hh₀
      rw [← hdeg_h0, ← hbi]; exact Finset.card_le_card hsub_h0
    by_cases hcase : 4 * (k : ℝ) ^ 2 * Real.log k < (NonMono.card : ℝ)
    · exact dst_rect_bound_many_nonmono hk hn4 hsub hcase
    · push Not at hcase
      have hMg_3 : 3 * Mg.card < 2 * n := by
        have hsub1 : 2 * k * n - 1 < 2 * k * n := Nat.sub_lt (by positivity) (by norm_num)
        have h1 : 3 * Mg.card * (2 * k) < 2 * n * (2 * k) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_right h1
      have hMh_3 : 3 * Mh.card < 2 * n := by
        have hsub1 : 2 * k * n - 1 < 2 * k * n := Nat.sub_lt (by positivity) (by norm_num)
        have h1 : 3 * Mh.card * (2 * k) < 2 * n * (2 * k) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_right h1
      have hsum_big : 2 * n < 3 * (Mg.card + Mh.card) := by
        have hsumR : (Mg.card : ℝ) + (Mh.card : ℝ) + (NonMono.card : ℝ) = (n : ℝ) - 1 := by
          have h1 : (Mg.card + Mh.card + NonMono.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
            exact_mod_cast hlayer_sum
          rw [Nat.cast_sub (by omega)] at h1; push_cast at h1 ⊢; linarith
        have hR : 2 * (n : ℝ) < 3 * ((Mg.card : ℝ) + (Mh.card : ℝ)) := by linarith
        exact_mod_cast hR
      have hMg_pos : 0 < Mg.card := by omega
      have hMh_pos : 0 < Mh.card := by omega
      obtain ⟨ig₀, hig₀⟩ := Finset.card_pos.mp hMg_pos
      obtain ⟨ih₀, hih₀⟩ := Finset.card_pos.mp hMh_pos
      have hne_gh : ig₀ ≠ ih₀ := fun heq => Finset.disjoint_left.mp hMg_Mh_disj hig₀ (heq ▸ hih₀)
      rcases lt_or_gt_of_ne hne_gh with hlt | hgt
      · exact dst_rect_bound_ordered_mono hk hn4 ig₀ ih₀ hlt hsub (Finset.mem_filter.mp hig₀).2
          (Finset.mem_filter.mp hih₀).2
      · have hcomm : TropicalPoly.mul h g = TropicalPoly.mul g h := TropicalPoly.mul_comm h g
        have hsub' : TropicalPoly.mul h g ⊆ dstPoly (dstGraph n k) := hcomm.symm ▸ hsub
        have hcov_eq : (fun d : NiceCycleData n k => CoversNiceCycle hn2 h g d) =
            (fun d : NiceCycleData n k => CoversNiceCycle hn2 g h d) := by
          funext d; exact propext (coversNiceCycle_comm hn2 g h d)
        simpa [hcov_eq] using dst_rect_bound_ordered_mono hk hn4 ih₀ ig₀ hgt hsub'
          (Finset.mem_filter.mp hih₀).2 (Finset.mem_filter.mp hig₀).2
  · have h0 : Cov.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hCov_ne)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change (Cov.card : ℝ) ≤ _
    rw [h0, Nat.cast_zero]
    have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
    positivity

lemma dstPoly_nonempty {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (dstPoly (dstGraph n k)).Nonempty := by
  classical
  have hcard : 0 < Fintype.card (NiceCycleData n k) := by
    rw [card_niceCycleData hk]; positivity
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp hcard
  have hH₀_compl : d.H₀ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, card_transversal_eq d.hH₀]; omega
  obtain ⟨r, _⟩ := hH₀_compl
  have hcyc := niceCyclePerm_isDirHamCycle hn d
  have htree := hamCycle_erase_isOutArborescence hcyc (⟨0, by omega⟩, r)
  exact ⟨_, mem_dstPoly.mpr ⟨_, _, htree.1, rfl⟩⟩

/-- Lemma 6.1 (`lem:tc_dst`): for every $k \ge 2$ and $n > 12 k^2 \ln k + 3$, any `(max, +)`
tropical circuit calculating $DST_{H_{n, k}}$ satisfies $C_k \le \tau \cdot 2 k^2 \ln k$. -/
theorem lem_tc_dst {n k : ℕ} (hk : 2 ≤ k)
    (hn : 12 * (k : ℝ) ^ 2 * Real.log k + 3 < (n : ℝ))
    (Γ : TropicalCircuit (DSTVertex n k × DSTVertex n k))
    (hcalc : Γ.Calculates (dstPoly (dstGraph n k))
      (dstPoly_nonempty (two_le_of_dst_cond hk hn) (by omega))) :
    (matchingCoverNumberNat k : ℝ) ≤ (Γ.size : ℝ) * (2 * (k : ℝ) ^ 2 * Real.log k) := by
  classical
  have hn2 : 2 ≤ n := two_le_of_dst_cond hk hn
  have hk1 : 1 ≤ k := by omega
  have hlogk : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := half_le_log_of_two_le hk
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hcardV : Fintype.card (DSTVertex n k) = 2 * k * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have hd : 2 ≤ Fintype.card (DSTVertex n k) - 1 := by
    rw [hcardV]
    have : 4 ≤ 2 * k * n := by nlinarith
    omega
  obtain ⟨W, g, h, hWcard, hsub, hbal, hcov⟩ :=
    Γ.balanced_decomposition hd (dstPoly_isMultilinear _) (dstPoly_isHomogeneous _) hcalc
  have hall_cov : (Finset.univ : Finset (NiceCycleData n k)) ⊆
      W.biUnion fun w => Finset.univ.filter fun d => CoversNiceCycle hn2 (g w) (h w) d := by
    intro d _
    have hH₀_compl : d.H₀ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, card_transversal_eq d.hH₀]; omega
    obtain ⟨r, hr⟩ := hH₀_compl
    have hr_not : r ∉ d.H₀ := Finset.mem_compl.mp hr
    have hcyc := niceCyclePerm_isDirHamCycle hn2 d
    have hstep_r : niceCyclePerm hn2 d (⟨0, by omega⟩, r) = (⟨0, by omega⟩, d.ρL r) := by
      rw [niceCyclePerm_apply]
      have hm : r ∉ d.H₀.image (prefixProd d.ρ 0 (by omega)) := by
        simpa [prefixProd_zero] using hr_not
      simp [hm]
    have htree := hamCycle_erase_isOutArborescence hcyc (⟨0, by omega⟩, r)
    have hmem_dst : finsetMonomial ((permEdgeSet (niceCyclePerm hn2 d)).erase
        ((⟨0, by omega⟩, r), (⟨0, by omega⟩, d.ρL r))) ∈ dstPoly (dstGraph n k) := by
      rw [← hstep_r, ← htree.2]
      exact mem_dstPoly.mpr ⟨_, _, htree.1, rfl⟩
    obtain ⟨w, hw, hmw⟩ := hcov _ hmem_dst
    rw [Finset.mem_biUnion]
    exact ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr_not, hmw⟩⟩
  have hcard_le : Fintype.card (NiceCycleData n k) ≤
      ∑ w ∈ W, (Finset.univ.filter fun d : NiceCycleData n k => CoversNiceCycle hn2 (g w)
        (h w) d).card :=
    (Finset.card_le_card hall_cov).trans Finset.card_biUnion_le
  have hsum_le : (Fintype.card (NiceCycleData n k) : ℝ) ≤
      (W.card : ℝ) * ((((2 * k)!) ^ n : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
        (2 * (k : ℝ) * Real.log k)) := by
    calc (Fintype.card (NiceCycleData n k) : ℝ)
        ≤ ∑ w ∈ W, ((Finset.univ.filter fun d : NiceCycleData n k =>
            CoversNiceCycle hn2 (g w) (h w) d).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ∑ _w ∈ W, ((((2 * k)!) ^ n : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
            (2 * (k : ℝ) * Real.log k)) := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨dg, dh, hdg, hdh, hgh, hhh⟩ := hbal w hw
          rw [hcardV] at hdg hdh
          have hnc : (Finset.univ.filter fun d : NiceCycleData n k =>
              CoversNiceCycle hn2 (g w) (h w) d).card =
              Nat.card {d : NiceCycleData n k //
                CoversNiceCycle (two_le_of_dst_cond hk hn) (g w) (h w) d} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hnc]
          exact dst_rect_bound hk hn (hsub w hw) hdg hdh hgh hhh
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [card_niceCycleData hk1] at hsum_le
  have hfac_n : (((2 * k)!) ^ n : ℝ) =
      (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) * (k : ℝ) := by
    have h1 : (2 * k) * (2 * k - 1)! = (2 * k)! := by
      conv_rhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    have h2 : ((2 * k)!) ^ n = 2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! * k := by
      calc ((2 * k)!) ^ n = ((2 * k)!) ^ (n - 1) * (2 * k)! := by
            rw [← pow_succ, show n - 1 + 1 = n by omega]
        _ = ((2 * k)!) ^ (n - 1) * ((2 * k) * (2 * k - 1)!) := by rw [h1]
        _ = 2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! * k := by ring
    exact_mod_cast h2
  have hN_pos : (0 : ℝ) < (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) := by positivity
  have hC_pos : (0 : ℝ) < (matchingCoverNumberNat k : ℝ) :=
    Nat.cast_pos.mpr (matchingCoverNumberNat_pos hk1)
  have hW_le_Γ : (W.card : ℝ) ≤ (Γ.size : ℝ) := by exact_mod_cast hWcard
  have h1 : (1 : ℝ) ≤ (Γ.size : ℝ) * ((matchingCoverNumberNat k : ℝ)⁻¹ *
      (2 * (k : ℝ) ^ 2 * Real.log k)) := by
    have hle1 : (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) ≤
        (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ) *
          ((Γ.size : ℝ) * ((matchingCoverNumberNat k : ℝ)⁻¹ *
            (2 * (k : ℝ) ^ 2 * Real.log k))) := by
      calc (2 * ((2 * k)!) ^ (n - 1) * (2 * k - 1)! : ℝ)
          ≤ (W.card : ℝ) * ((((2 * k)!) ^ n : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
              (2 * (k : ℝ) * Real.log k)) := by exact_mod_cast hsum_le
        _ ≤ (Γ.size : ℝ) * ((((2 * k)!) ^ n : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
              (2 * (k : ℝ) * Real.log k)) :=
            mul_le_mul_of_nonneg_right hW_le_Γ (by positivity)
        _ = _ := by rw [hfac_n]; ring
    nlinarith
  calc (matchingCoverNumberNat k : ℝ)
      = (matchingCoverNumberNat k : ℝ) * 1 := (mul_one _).symm
    _ ≤ (matchingCoverNumberNat k : ℝ) * ((Γ.size : ℝ) * ((matchingCoverNumberNat k : ℝ)⁻¹ *
          (2 * (k : ℝ) ^ 2 * Real.log k))) := mul_le_mul_of_nonneg_left h1 hC_pos.le
    _ = (Γ.size : ℝ) * ((matchingCoverNumberNat k : ℝ)⁻¹ * (matchingCoverNumberNat k : ℝ)) *
          (2 * (k : ℝ) ^ 2 * Real.log k) := by ring
    _ = (Γ.size : ℝ) * (2 * (k : ℝ) ^ 2 * Real.log k) := by
        rw [inv_mul_cancel₀ hC_pos.ne', mul_one]

/-- Lemma 6.1 (`lem:tc_dst`) for `(min, +)` tropical circuits calculating $DST_{H_{n, k}}$. -/
theorem lem_tc_dst_min {n k : ℕ} (hk : 2 ≤ k)
    (hn : 12 * (k : ℝ) ^ 2 * Real.log k + 3 < (n : ℝ))
    (Γ : MinTropicalCircuit (DSTVertex n k × DSTVertex n k))
    (hcalc : Γ.Calculates (dstPoly (dstGraph n k))
      (dstPoly_nonempty (two_le_of_dst_cond hk hn) (by omega))) :
    (matchingCoverNumberNat k : ℝ) ≤ (Γ.size : ℝ) * (2 * (k : ℝ) ^ 2 * Real.log k) :=
  lem_tc_dst hk hn Γ.toMax (MinTropicalCircuit.calculates_iff_toMax_calculates.mp hcalc)

end Papers.arxiv_2512_23121
