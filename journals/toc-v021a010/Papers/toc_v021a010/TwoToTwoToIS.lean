module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.TwoToTwoToISCore

import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 2b): Correctness of Unweighted Kneser Blow-Up and Theorem 1.7

This module proves completeness and soundness (`twoToTwoToISGraph_correctness`) of the unweighted
Kneser blow-up reduction `twoToTwoToISGraph` from `GapTransitiveTwoToTwo` to `GapIS`
(Appendix A.3–A.4) and deduces Theorem 1.7 (`TransitiveTwoToTwoConjecture` implies NP-hardness of
`GapIS (1 - 1 / √2 - ε) ε`) of Khot–Minzer–Safra (Theory of Computing 2025, `toc-v021a010`).

## Main results

* `Papers.«toc-v021a010».twoToTwoToISGraph_correctness` (Completeness & Soundness, §A.3–A.4).
* `Papers.«toc-v021a010».transitiveTwoToTwoConjecture_implies_gapIS_npHard` (**Theorem 1.7**).
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.BitString Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-! ### Completeness, Soundness, and Theorem 1.7 -/

private theorem twoToTwoToISGraph_coloring_of_family {L j : ℕ} {p δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hp_lo : 1 / 4 ≤ p) (hp_hi : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hj_ge :
      let C_u := max 4 (Real.exp 5 * ((1 / 3 : ℝ) * ((3 / 16 : ℝ) ^ ((1 : ℝ) / 4)))⁻¹ ^ (12 : ℕ))
      let k_m := Nat.ceil (C_u ^ ((2 / δ) / (ε / 30)))
      k_m + Nat.ceil (2 * (2 : ℝ) ^ (10 * k_m) / δ) ≤ j)
    (hjL : j ≤ L)
    (g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool))
    (hg : IsTransitiveTwoToTwo g) (hgV : 0 < g.vertices)
    (ℱ : Fin g.vertices → (Fin L → Bool) → Bool)
    (hℱ_edge : ∀ e ∈ g.edges, ∀ (hu : e.src < g.vertices) (hv : e.dst < g.vertices) A₁ A₂,
      ℱ ⟨e.src, hu⟩ A₁ = true → ℱ ⟨e.dst, hv⟩ A₂ = true →
        ∃ σ₁ σ₂ : Fin L, A₁ σ₁ = true ∧ A₂ σ₂ = true ∧ e.constraint σ₁ σ₂ = true)
    (hℱ_mono : ∀ x, Monotone (ℱ x))
    (hℱ_one_to_one : ∀ {e : Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool)}, e ∈ g.edges →
      ∀ (hu : e.src < g.vertices) (hv : e.dst < g.vertices) {π : Fin L ≃ Fin L},
        (∀ a b, e.constraint a b = true ↔ π a = b) →
        ∀ A : Fin L → Bool, ℱ ⟨e.dst, hv⟩ (A ∘ π.symm) = ℱ ⟨e.src, hu⟩ A)
    (hℱ_mass : (2 / 3 : ℝ) * ε * (g.vertices : ℝ) ≤
      ∑ x : Fin g.vertices, biasedMeasure p (ℱ x)) :
    HasJDColoring g j (min δ (ε / 6)) := by
  classical
  have havgSens_nn (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : (Fin L → Bool) → Bool) :
      0 ≤ biasedAvgSens q f :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun A _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith)
        (by dsimp only; split_ifs <;> norm_num)
  -- Heavy vertices `X = {x | μ_p(ℱ x) ≥ ε / 3}` has `|X| ≥ (ε / 3) * |V|`.
  let X : Finset (Fin g.vertices) := Finset.univ.filter fun x => ε / 3 ≤ biasedMeasure p (ℱ x)
  have hX_card : (ε / 3) * (g.vertices : ℝ) ≤ (X.card : ℝ) := by
    have h1 : ∑ x : Fin g.vertices, biasedMeasure p (ℱ x) ≤
      (X.card : ℝ) + (g.vertices : ℝ) * (ε / 3) := by
      rw [← Finset.union_compl X, Finset.sum_union disjoint_compl_right]
      refine add_le_add ?_ ?_
      · calc ∑ x ∈ X, biasedMeasure p (ℱ x)
            ≤ ∑ _x ∈ X, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
                rw [biasedMeasure_eq_bernoulliAverage]
                simpa only [bernoulliAverage_const] using
                  bernoulliAverage_mono (by linarith)
                    (by linarith [show 0 < 1 / Real.sqrt 2 by positivity])
                    (g := fun _ => (1 : ℝ)) fun A => by cases ℱ x A <;> norm_num
          _ = (X.card : ℝ) := by simp
      · calc ∑ x ∈ Xᶜ, biasedMeasure p (ℱ x)
            ≤ ∑ _x ∈ Xᶜ, (ε / 3) := Finset.sum_le_sum fun x hx => by
                have hlt : ¬(ε / 3 ≤ biasedMeasure p (ℱ x)) := fun h =>
                  (Finset.mem_compl.1 hx) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
                linarith
          _ = (Xᶜ.card : ℝ) * (ε / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (g.vertices : ℝ) * (ε / 3) :=
                mul_le_mul_of_nonneg_right
                  (by simpa only [Fintype.card_fin] using
                    (Nat.cast_le (α := ℝ)).2 (Finset.card_le_univ Xᶜ))
                  (by positivity)
    linarith [hℱ_mass, h1]
  have hX_ne : X.Nonempty := Finset.card_pos.1 (by
    have : (0 : ℝ) < X.card := lt_of_lt_of_le (by positivity) hX_card
    exact_mod_cast this)
  -- Apply **Claim A.7** to find `p' ∈ (p, p + δ)` with `𝔼_{x ∈ X}[as_{p'}(ℱ x)] ≤ 1 / δ`.
  have hpδ1 : p + δ ≤ 1 := by
    have : 0 < 1 / Real.sqrt 2 := by positivity
    linarith
  obtain ⟨p', hp'_gt, hp'_lt, havg_as⟩ :=
    exists_bias_avgSens_le hX_ne ℱ (fun x _ => hℱ_mono x) (by linarith) hδ hpδ1
  -- `X' = {x ∈ X | as_{p'}(ℱ x) ≤ 2 / δ}` has `|X'| ≥ |X| / 2 ≥ (ε / 6) * |V|`.
  let X' : Finset (Fin g.vertices) := X.filter fun x => biasedAvgSens p' (ℱ x) ≤ 2 / δ
  have hX'_card : (ε / 6) * (g.vertices : ℝ) ≤ (X'.card : ℝ) := by
    have hbad : ((X \ X').card : ℝ) * (2 / δ) ≤ ∑ x ∈ X, biasedAvgSens p' (ℱ x) := by
      calc ((X \ X').card : ℝ) * (2 / δ)
          = ∑ _x ∈ X \ X', (2 / δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X \ X', biasedAvgSens p' (ℱ x) := Finset.sum_le_sum fun x hx => by
              have hxX : x ∈ X := (Finset.mem_sdiff.1 hx).1
              have hxnot : x ∉ X' := (Finset.mem_sdiff.1 hx).2
              have hgt : ¬(biasedAvgSens p' (ℱ x) ≤ 2 / δ) := fun h =>
                hxnot (Finset.mem_filter.2 ⟨hxX, h⟩)
              linarith
        _ ≤ ∑ x ∈ X, biasedAvgSens p' (ℱ x) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ =>
                havgSens_nn p' (by linarith) (by linarith) (ℱ x)
    have hXpos : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.2 hX_ne
    have hsum_le : ∑ x ∈ X, biasedAvgSens p' (ℱ x) ≤ (1 / δ) * (X.card : ℝ) := by
      rwa [div_le_iff₀ hXpos] at havg_as
    have hcompl_le : ((X \ X').card : ℝ) ≤ (X.card : ℝ) / 2 := by
      have hpos2 : (0 : ℝ) < 2 / δ := by positivity
      have h1 : ((X \ X').card : ℝ) * (2 / δ) ≤ (1 / δ) * (X.card : ℝ) := hbad.trans hsum_le
      have h2 : (1 / δ) * (X.card : ℝ) = ((X.card : ℝ) / 2) * (2 / δ) := by
        field_simp [hδ.ne']
      exact le_of_mul_le_mul_right (h1.trans_eq h2) hpos2
    have hsplit : (X'.card : ℝ) + ((X \ X').card : ℝ) = (X.card : ℝ) := by
      have hsplit_nat : X'.card + (X \ X').card = X.card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset (fun x => biasedAvgSens p' (ℱ x) ≤ 2 / δ) X)
      exact_mod_cast hsplit_nat
    linarith [hX_card, hcompl_le, hsplit]
  -- Uniform bound on `biasedFriedgutConst p'` for `p' ∈ [1/4, 1 - 1/√2]`:
  set C_u : ℝ := max 4 (Real.exp 5 * ((1 / 3 : ℝ) * ((3 / 16 : ℝ) ^ ((1 : ℝ) / 4)))⁻¹ ^ (12 : ℕ))
  set k_m : ℕ := Nat.ceil (C_u ^ ((2 / δ) / (ε / 30)))
  have hp'_lo : 1 / 4 ≤ p' := le_trans hp_lo hp'_gt.le
  have hp'_hi : p' ≤ 1 - 1 / Real.sqrt 2 := le_trans hp'_lt.le hp_hi
  have hp'_lt1 : p' < 1 := by
    have : 0 < 1 / Real.sqrt 2 := by positivity
    linarith
  have hCu_ge : biasedFriedgutConst p' ≤ C_u := by
    rw [biasedFriedgutConst_eq]
    refine max_le_max_left 4
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.2 (biasedHyperParam_pos (by linarith) hp'_lt1).le) ?_ 12)
        (Real.exp_nonneg 5))
    have hprod_ge : (3 / 16 : ℝ) ≤ p' * (1 - p') := by
      have hp'34 : p' ≤ 3 / 4 := by
        have : 0 < 1 / Real.sqrt 2 := by positivity
        have h1 : (1 / 4 : ℝ) < 1 / Real.sqrt 2 := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          have : Real.sqrt 2 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith
        linarith
      nlinarith
    have hhyp_ge : (1 / 3 : ℝ) * (3 / 16 : ℝ) ^ ((1 : ℝ) / 4) ≤ biasedHyperParam p' := by
      rw [biasedHyperParam_eq]
      have hrpow := Real.rpow_le_rpow (by norm_num) hprod_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    exact inv_anti₀ (by positivity) hhyp_ge
  have hbuild_junta (x : Fin g.vertices) (hx : x ∈ X') :
      ∃ J : Finset (Fin L), J.card ≤ k_m ∧
        (∃ A : Fin L → Bool, 3 / 4 < condBiasedMeasure p' (ℱ x) J A) ∧
        (extendedJunta p' (ℱ x) J k_m).card ≤ j := by
    have hxX : x ∈ X := (Finset.mem_filter.1 hx).1
    have has_le : biasedAvgSens p' (ℱ x) ≤ 2 / δ := (Finset.mem_filter.1 hx).2
    obtain ⟨J, gJ, hJ_card, hdep, hclose⟩ :=
      biasedFriedgut_junta_explicit (by linarith) hp'_lt1 (ℱ x) (show 0 < ε / 30 by positivity)
    have hC1 : 1 ≤ C_u := le_trans (by norm_num) (le_max_left 4 _)
    have hJ_km : J.card ≤ k_m := by
      have h1 : (J.card : ℝ) ≤ C_u ^ ((2 / δ) / (ε / 30)) := by
        have has_nn : 0 ≤ biasedAvgSens p' (ℱ x) :=
          havgSens_nn p' (by linarith) hp'_lt1.le (ℱ x)
        calc (J.card : ℝ) ≤ biasedFriedgutConst p' ^ (biasedAvgSens p' (ℱ x) / (ε / 30)) :=
          hJ_card
          _ ≤ C_u ^ (biasedAvgSens p' (ℱ x) / (ε / 30)) :=
              Real.rpow_le_rpow
                (le_trans (by norm_num) (four_le_biasedFriedgutConst p'))
                hCu_ge (by positivity)
          _ ≤ C_u ^ ((2 / δ) / (ε / 30)) :=
              Real.rpow_le_rpow_of_exponent_le hC1
                (div_le_div_of_nonneg_right has_le (by positivity))
      have h2 : (J.card : ℝ) ≤ (k_m : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hmeas_p' : (2 * ε / 3) / 2 ≤ biasedMeasure p' (ℱ x) := by
      have hmono_m : biasedMeasure p (ℱ x) ≤ biasedMeasure p' (ℱ x) := by
        have hd : ∀ q : ℝ,
          HasDerivAt (fun r => biasedMeasure r (ℱ x)) (biasedAvgSens q (ℱ x)) q :=
          fun q => hasDerivAt_biasedMeasure_of_monotone (hℱ_mono x) q
        exact monotoneOn_of_deriv_nonneg (convex_Icc p p')
          (fun q _ => (hd q).continuousAt.continuousWithinAt)
          (fun q _ => (hd q).differentiableAt.differentiableWithinAt)
          (fun q hq => by
            rw [(hd q).deriv]
            have hq' := interior_subset hq
            exact havgSens_nn q (by linarith [hq'.1]) (by linarith [hq'.2]) (ℱ x))
          (Set.left_mem_Icc.2 hp'_gt.le) (Set.right_mem_Icc.2 hp'_gt.le) hp'_gt.le
      have hx_m : ε / 3 ≤ biasedMeasure p (ℱ x) := (Finset.mem_filter.1 hxX).2
      linarith
    have h34_close :=
      juntaThreshold_three_fourths_close (by linarith) hp'_lt1.le (ℱ x) gJ J hdep hclose
    have h34_ne := juntaThreshold_three_fourths_nonempty (by linarith) hp'_lt1.le (ℱ x) J
      hmeas_p' (by linarith) h34_close
    have hEJ_card : (extendedJunta p' (ℱ x) J k_m).card ≤ j := by
      have hc := card_extendedJunta_le (by linarith) hp'_lt1.le (ℱ x) J k_m
      have h1 : ((extendedJunta p' (ℱ x) J k_m).card : ℝ) ≤
        (k_m : ℝ) + (2 / δ) * (2 : ℝ) ^ (10 * k_m) := by
        have hJ_r : (J.card : ℝ) ≤ (k_m : ℝ) := by exact_mod_cast hJ_km
        have h2 : biasedAvgSens p' (ℱ x) * (2 : ℝ) ^ (10 * k_m) ≤
          (2 / δ) * (2 : ℝ) ^ (10 * k_m) :=
          mul_le_mul_of_nonneg_right has_le (by positivity)
        linarith
      have h2 : (2 / δ) * (2 : ℝ) ^ (10 * k_m) ≤
        (Nat.ceil (2 * (2 : ℝ) ^ (10 * k_m) / δ) : ℝ) := by
        have : (2 / δ) * (2 : ℝ) ^ (10 * k_m) = 2 * (2 : ℝ) ^ (10 * k_m) / δ := by ring
        rw [this]; exact Nat.le_ceil _
      have h3 : ((extendedJunta p' (ℱ x) J k_m).card : ℝ) ≤ (j : ℝ) := by
        have hj_r : ((k_m + Nat.ceil (2 * (2 : ℝ) ^ (10 * k_m) / δ) : ℕ) : ℝ) ≤ (j : ℝ) := by
          dsimp only [k_m, C_u]; exact_mod_cast hj_ge
        push_cast at hj_r
        linarith
      exact_mod_cast h3
    exact ⟨J, hJ_km, h34_ne, hEJ_card⟩
  let rel (u v : Fin g.vertices) : Prop :=
    u = v ∨ ∃ e ∈ g.edges, e.src = u.1 ∧ e.dst = v.1 ∧ IsDToDRel 1 e.constraint
  have hrefl : ∀ u, rel u u := fun u => Or.inl rfl
  have hsymm : ∀ u v, rel u v → rel v u := by
    intro u v h
    rcases h with rfl | ⟨e, he, hs, hd, h1⟩
    · exact Or.inl rfl
    · obtain ⟨e', he', hs', hd', hcon'⟩ := hg.symm_edges e he
      have h1' : IsDToDRel 1 e'.constraint := by
        have : e'.constraint = fun a b => e.constraint b a := funext fun a => funext (hcon' a)
        rw [this]; exact h1.symm
      exact Or.inr ⟨e', he', hs'.trans hd, hd'.trans hs, h1'⟩
  have htrans : ∀ u v w, rel u v → rel v w → rel u w := by
    intro u v w huv hvw
    rcases huv with rfl | ⟨e₁, he₁, hs₁, hd₁, h1₁⟩
    · exact hvw
    · rcases hvw with rfl | ⟨e₂, he₂, hs₂, hd₂, h1₂⟩
      · exact Or.inr ⟨e₁, he₁, hs₁, hd₁, h1₁⟩
      · obtain ⟨e₃, he₃, hs₃, hd₃, h1₃, _, _⟩ :=
          hg.trans_edges e₁ he₁ e₂ he₂ (hd₁.trans hs₂.symm) h1₁
        exact Or.inr ⟨e₃, he₃, hs₃.trans hs₁, hd₃.trans hd₂, h1₃.2 h1₂⟩
  have hex_bij (u v : Fin g.vertices) (huv : rel u v) :
      ∃ π : Fin L ≃ Fin L,
        (∀ e ∈ g.edges, e.src = u.1 → e.dst = v.1 → IsDToDRel 1 e.constraint →
          ∀ a b, e.constraint a b = true ↔ π a = b) ∧
        (∀ A : Fin L → Bool, ℱ v (A ∘ π.symm) = ℱ u A) := by
    rcases huv with rfl | ⟨e, he, hs, hd, h1⟩
    · refine ⟨Equiv.refl (Fin L), fun e' he' hs' hd' h1' a b => ?_, fun A => rfl⟩
      obtain ⟨e'', he'', hs'', hd'', hcon''⟩ := hg.symm_edges e' he'
      have h1'' : IsDToDRel 1 e''.constraint := by
        have : e''.constraint = fun x y => e'.constraint y x := funext fun x => funext (hcon'' x)
        rw [this]; exact h1'.symm
      obtain ⟨e₀, he₀, hs₀, hd₀, _, _, htr₀⟩ :=
        hg.trans_edges e' he' e'' he'' hs''.symm h1'
      have heq := hg.unique_constraint e₀ he₀ e' he' (hs₀.trans hs' |>.trans hs'.symm)
        (hd₀.trans hd'' |>.trans hs' |>.trans hd'.symm)
      obtain ⟨bij, hbij⟩ := isDToDRel_one_iff.1 h1'
      have hid : ∀ z, e'.constraint z z = true := fun z => by
        rw [← heq]
        exact htr₀ z (bij z) z ((hbij z _).2 rfl) (by rw [hcon'']; exact (hbij z _).2 rfl)
      have hbij_id : ∀ z, bij z = z := fun z => (hbij z z).1 (hid z)
      rw [hbij a b, hbij_id a]; rfl
    · obtain ⟨π, hπ⟩ := isDToDRel_one_iff.1 h1
      refine ⟨π, fun e' he' hs' hd' _ a b => ?_, fun A => ?_⟩
      · rw [hg.unique_constraint e' he' e he (hs'.trans hs.symm) (hd'.trans hd.symm), hπ]
      · have h1' := hℱ_one_to_one he (hs ▸ u.2) (hd ▸ v.2) hπ A
        have hu' : (⟨e.src, hs ▸ u.2⟩ : Fin g.vertices) = u := Fin.ext hs
        have hv' : (⟨e.dst, hd ▸ v.2⟩ : Fin g.vertices) = v := Fin.ext hd
        rwa [hu', hv'] at h1'
  let cls (u : Fin g.vertices) : Finset (Fin g.vertices) := Finset.univ.filter fun v => rel u v
  have hcls_eq {u v : Fin g.vertices} (huv : rel u v) : cls u = cls v := by
    ext w; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => htrans v u w (hsymm u v huv) h, fun h => htrans u v w huv h⟩
  let rep (u : Fin g.vertices) : Fin g.vertices :=
    (cls u).min' ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hrefl u⟩⟩
  have hrep_eq {u v : Fin g.vertices} (huv : rel u v) : rep u = rep v := by
    simp only [rep, hcls_eq huv]
  have hrep_rel (u : Fin g.vertices) : rel (rep u) u :=
    hsymm u (rep u) (Finset.mem_filter.1 (Finset.min'_mem (cls u) _)).2
  have hrel_mem_X' {u v : Fin g.vertices} (huv : rel u v) (hu : u ∈ X') : v ∈ X' := by
    obtain ⟨π, -, hℱeq⟩ := hex_bij u v huv
    let perm : (Fin L → Bool) ≃ (Fin L → Bool) :=
      { toFun := fun A => A ∘ π.symm, invFun := fun A => A ∘ π,
        left_inv := fun A => funext fun σ => by simp, right_inv :=
          fun A => funext fun σ => by simp }
    have hwt_perm (q : ℝ) (A : Fin L →
      Bool) : bernoulliWeight q (perm A) = bernoulliWeight q A := by
      unfold bernoulliWeight perm
      exact Equiv.prod_comp π.symm (fun σ => if A σ = true then q else 1 - q)
    have hmeas_eq (q : ℝ) : biasedMeasure q (ℱ v) = biasedMeasure q (ℱ u) := by
      rw [biasedMeasure_eq_bernoulliAverage, biasedMeasure_eq_bernoulliAverage]
      unfold bernoulliAverage
      rw [← Equiv.sum_comp perm]
      refine Finset.sum_congr rfl fun A _ => by
        rw [hwt_perm]; change bernoulliWeight q A * bitVal ℝ (ℱ v (A ∘ π.symm)) = _; rw [hℱeq A]
    have hinfl_eq (q : ℝ) (σ : Fin L) : biasedInfluence q (π σ) (ℱ v) =
      biasedInfluence q σ (ℱ u) := by
      rw [biasedInfluence_eq_bernoulliAverage, biasedInfluence_eq_bernoulliAverage]
      unfold bernoulliAverage
      rw [← Equiv.sum_comp perm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [hwt_perm]
      congr 1
      have hupd (t : Bool) : Function.update (perm A) (π σ) t = perm (Function.update A σ t) := by
        funext τ
        by_cases hτ : τ = π σ
        · subst hτ; simp [perm]
        · have hne : π.symm τ ≠ σ := fun h => hτ (by rw [← h]; simp)
          simp [perm, hτ, hne]
      dsimp only
      rw [hupd true, hupd false]
      change (if ℱ v ((Function.update A σ true) ∘ π.symm) ≠
          ℱ v ((Function.update A σ false) ∘ π.symm) then 1 else 0) = _
      rw [hℱeq, hℱeq]
    have has_eq : biasedAvgSens p' (ℱ v) = biasedAvgSens p' (ℱ u) := by
      rw [biasedAvgSens_eq_sum, biasedAvgSens_eq_sum]
      rw [← Equiv.sum_comp π]
      exact Finset.sum_congr rfl fun σ _ => hinfl_eq p' σ
    have huX : u ∈ X := (Finset.mem_filter.1 hu).1
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [hmeas_eq p]; exact (Finset.mem_filter.1 huX).2⟩,
        by rw [has_eq]; exact (Finset.mem_filter.1 hu).2⟩
  have hbase (r : Fin g.vertices) :
      ∃ (J : Finset (Fin L)) (B : Finset (Fin L)), B.card = j ∧
        (r ∈ X' → J.card ≤ k_m ∧ (∃ A : Fin L → Bool, 3 / 4 < condBiasedMeasure p' (ℱ r) J A) ∧
          extendedJunta p' (ℱ r) J k_m ⊆ B) := by
    by_cases hr : r ∈ X'
    · obtain ⟨J, hJk, hA, hEJ⟩ := hbuild_junta r hr
      have hcard_diff : j - (extendedJunta p' (ℱ r) J k_m).card ≤
          ((Finset.univ : Finset (Fin L)) \ extendedJunta p' (ℱ r) J k_m).card := by
        have hsd := Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ (extendedJunta p' (ℱ r) J k_m))
        rw [Finset.card_univ, Fintype.card_fin] at hsd
        omega
      obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hcard_diff
      have hdisj : Disjoint (extendedJunta p' (ℱ r) J k_m) D :=
        Finset.disjoint_left.2 fun a ha hDa => (Finset.mem_sdiff.1 (hDsub hDa)).2 ha
      refine ⟨J, extendedJunta p' (ℱ r) J k_m ∪ D, ?_, fun _ => ⟨hJk, hA, Finset.subset_union_left⟩⟩
      rw [Finset.card_union_of_disjoint hdisj, hDcard]; omega
    · obtain ⟨B, _, hBcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin L)))
        (by simpa using hjL)
      exact ⟨∅, B, hBcard, fun h => absurd h hr⟩
  let baseJ (r : Fin g.vertices) := (hbase r).choose
  let baseB (r : Fin g.vertices) := (hbase r).choose_spec.choose
  have hbase_spec (r : Fin g.vertices) := (hbase r).choose_spec.choose_spec
  let bij (u : Fin g.vertices) : Fin L ≃ Fin L := (hex_bij (rep u) u (hrep_rel u)).choose
  have hbij_spec (u : Fin g.vertices) := (hex_bij (rep u) u (hrep_rel u)).choose_spec
  let Bcol (u : Fin g.vertices) : Finset (Fin L) := (baseB (rep u)).image (bij u)
  refine ⟨X', Bcol, ?_, ?_, ?_⟩
  · have hmin : min δ (ε / 6) ≤ ε / 6 := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg _)).trans hX'_card
  · intro u _
    rw [Finset.card_image_of_injective _ (bij u).injective, (hbase_spec (rep u)).1]
  · intro e he hu hv huX' hvX'
    let u : Fin g.vertices := ⟨e.src, hu⟩
    let v : Fin g.vertices := ⟨e.dst, hv⟩
    constructor
    · intro h2
      have htrans_junta (w : Fin g.vertices) (hw : w ∈ X') :
          let Jw := (baseJ (rep w)).image (bij w)
          Jw.card ≤ k_m ∧
          (∃ A : Fin L → Bool, 3 / 4 < condBiasedMeasure p' (ℱ w) Jw A) ∧
          extendedJunta p' (ℱ w) Jw k_m ⊆ Bcol w := by
        have hrw : rep w ∈ X' := hrel_mem_X' (hsymm _ _ (hrep_rel w)) hw
        obtain ⟨hJk, ⟨A₀, hA₀⟩, hEJsub⟩ := (hbase_spec (rep w)).2 hrw
        let π := bij w
        have hℱw : ∀ A, ℱ w (A ∘ π.symm) = ℱ (rep w) A := (hbij_spec w).2
        let perm : (Fin L → Bool) ≃ (Fin L → Bool) :=
          { toFun := fun A => A ∘ π.symm, invFun := fun A => A ∘ π,
            left_inv := fun A => funext fun σ => by simp, right_inv :=
              fun A => funext fun σ => by simp }
        have hwt_perm (A : Fin L →
          Bool) : bernoulliWeight p' (perm A) = bernoulliWeight p' A := by
          unfold bernoulliWeight perm
          exact Equiv.prod_comp π.symm (fun σ => if A σ = true then p' else 1 - p')
        refine ⟨(Finset.card_image_le).trans hJk, ⟨perm A₀, ?_⟩, ?_⟩
        · -- `condBiasedMeasure p' (ℱ w) (π(J₀)) (perm A₀)` equals `rep w`'s value.
          have hcond_eq :
              condBiasedMeasure p' (ℱ w) ((baseJ (rep w)).image π) (perm A₀) =
                condBiasedMeasure p' (ℱ (rep w)) (baseJ (rep w)) A₀ := by
            rw [condBiasedMeasure_eq_bernoulliAverage, condBiasedMeasure_eq_bernoulliAverage]
            unfold bernoulliAverage
            rw [← Equiv.sum_comp perm]
            refine Finset.sum_congr rfl fun R _ => ?_
            rw [hwt_perm]
            have hmerge :
                (fun i => if i ∈ (baseJ (rep w)).image π then perm A₀ i else perm R i) =
                  perm (fun i => if i ∈ baseJ (rep w) then A₀ i else R i) := by
              funext i
              by_cases h : π.symm i ∈ baseJ (rep w)
              · have hi : i ∈ (baseJ (rep w)).image π := Finset.mem_image.2 ⟨π.symm i, h, by simp⟩
                simp [hi, h, perm]
              · have hi : i ∉ (baseJ (rep w)).image π := by
                  intro hm; obtain ⟨a, ha, rfl⟩ :=
                    Finset.mem_image.1 hm; exact h (by simpa using ha)
                simp [hi, h, perm]
            dsimp only
            rw [hmerge]
            change bernoulliWeight p' R *
                bitVal ℝ (ℱ w ((fun i => if i ∈ baseJ (rep w) then A₀ i else R i) ∘ π.symm)) = _
            rw [hℱw]
          rwa [hcond_eq]
        · intro σ hσ
          have hinfl_eq (τ : Fin L) : biasedInfluence p' (π τ) (ℱ w) =
            biasedInfluence p' τ (ℱ (rep w)) := by
            rw [biasedInfluence_eq_bernoulliAverage, biasedInfluence_eq_bernoulliAverage]
            unfold bernoulliAverage
            rw [← Equiv.sum_comp perm]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [hwt_perm]; congr 1
            have hupd (t : Bool) : Function.update (perm A) (π τ) t =
              perm (Function.update A τ t) := by
              funext s
              by_cases hs : s = π τ
              · subst hs; simp [perm]
              · have hne : π.symm s ≠ τ := fun h => hs (by rw [← h]; simp)
                simp [perm, hs, hne]
            dsimp only
            rw [hupd true, hupd false]
            change (if ℱ w ((Function.update A τ true) ∘ π.symm) ≠
                ℱ w ((Function.update A τ false) ∘ π.symm) then 1 else 0) = _
            rw [hℱw, hℱw]
          have hpre : π.symm σ ∈ extendedJunta p' (ℱ (rep w)) (baseJ (rep w)) k_m := by
            rcases Finset.mem_union.1 hσ with hJ | hinf
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hJ
              exact Finset.mem_union_left _ (by dsimp only [π]; simpa using ha)
            · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
              have h1 := (Finset.mem_filter.1 hinf).2
              rw [← hinfl_eq (π.symm σ), Equiv.apply_symm_apply]
              exact h1
          exact Finset.mem_image.2 ⟨π.symm σ, hEJsub hpre, Equiv.apply_symm_apply π σ⟩
      obtain ⟨hJu, hAu, hSubu⟩ := htrans_junta u huX'
      obtain ⟨hJv, hAv, hSubv⟩ := htrans_junta v hvX'
      obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hsat⟩ :=
        extendedJunta_satisfies_twoToTwo hp'_lo hp'_hi h2 (ℱ u) (ℱ v) (hℱ_mono u) (hℱ_mono v)
          (fun A₁ A₂ h1 h2 => hℱ_edge e he hu hv A₁ A₂ h1 h2)
          ((baseJ (rep u)).image (bij u)) ((baseJ (rep v)).image (bij v)) hJu hJv hAu hAv
      exact ⟨σ₁, hSubu hσ₁, σ₂, hSubv hσ₂, hsat⟩
    · intro h1 a b hab
      have huv : rel u v := Or.inr ⟨e, he, rfl, rfl, h1⟩
      have hreq : rep u = rep v := hrep_eq huv
      obtain ⟨e_bij, he_bij⟩ := isDToDRel_one_iff.1 h1
      have hcomp : ∀ x : Fin L, e.constraint (bij u x) (bij v x) = true := by
        intro x
        by_cases hru_eq : rep u = u
        · have hbu : bij u x = x := by
            obtain ⟨e', he', hs', hd', hcon'⟩ := hg.symm_edges e he
            have h1e' : IsDToDRel 1 e'.constraint := by
              have : e'.constraint = fun p q => e.constraint q p :=
                funext fun p => funext (hcon' p)
              rw [this]; exact h1.symm
            obtain ⟨e₀, he₀, hs₀, hd₀, h1₀, _, htr₀⟩ := hg.trans_edges e he e' he' (by omega) h1
            have hloop_id : e₀.constraint x x = true :=
              htr₀ x (e_bij x) x ((he_bij x _).2 rfl) (by rw [hcon']; exact (he_bij x _).2 rfl)
            exact ((hbij_spec u).1 e₀ he₀ (by rw [hru_eq,
              hs₀]) (hd₀.trans hd') (h1₀.2 h1e') x x).1 hloop_id
          rw [hbu]
          exact ((hbij_spec v).1 e he (by rw [← hreq, hru_eq]) rfl h1 x (bij v x)).2 rfl
        · rcases hrep_rel u with hEq | ⟨e₁, he₁, hs₁, hd₁, h1₁⟩
          · exact absurd hEq hru_eq
          · have he₁x : e₁.constraint x (bij u x) = true :=
              ((hbij_spec u).1 e₁ he₁ hs₁ hd₁ h1₁ x (bij u x)).2 rfl
            obtain ⟨e₃, he₃, hs₃, hd₃, h1₃, _, htr₃⟩ := hg.trans_edges e₁ he₁ e he hd₁ h1₁
            have he₃_1 : IsDToDRel 1 e₃.constraint := h1₃.2 h1
            have he₃x : e₃.constraint x (bij v x) = true :=
              ((hbij_spec v).1 e₃ he₃ (by rw [← hreq, hs₃, hs₁]) hd₃ he₃_1 x (bij v x)).2 rfl
            have htr_eb : e₃.constraint x (e_bij (bij u x)) = true :=
              htr₃ x (bij u x) (e_bij (bij u x)) he₁x ((he_bij _ _).2 rfl)
            obtain ⟨e₃_bij, he₃_bij⟩ := isDToDRel_one_iff.1 he₃_1
            have hbv : bij v x = e_bij (bij u x) := by
              rw [← (he₃_bij x (bij v x)).1 he₃x, (he₃_bij x _).1 htr_eb]
            rw [hbv]; exact (he_bij _ _).2 rfl
      have hba : e_bij a = b := (he_bij a b).1 hab
      have hbij_eq : ∀ x, e_bij (bij u x) = bij v x := fun x => (he_bij _ _).1 (hcomp x)
      change a ∈ Bcol u ↔ b ∈ Bcol v
      simp only [Bcol, Finset.mem_image, hreq]
      exact ⟨fun ⟨x, hx, hxa⟩ => ⟨x, hx, by rw [← hba, ← hxa, hbij_eq]⟩,
        fun ⟨x, hx, hxb⟩ => ⟨x, hx, e_bij.injective (by rw [hbij_eq, hxb, hba])⟩⟩

/-- Soundness & completeness of the unweighted Kneser reduction `twoToTwoToISGraph`:
- Completeness: if `g` has a `(1, 1 - δ)`-coloring, `indepNum (twoToTwoToISGraph L a b g) ≥
  (1 - δ) * (a / b) * |V(g)| * b ^ L ≥ (1 - δ) * (a / b) * |V(G')|`.
- Soundness: if `indepNum (twoToTwoToISGraph L a b g) ≥ ε * |V(G')|` (with `(1 - a/b)^L ≤ 1/4`,
  `1/4 ≤ a/b`, `a/b + δ ≤ 1 - 1/√2`, and `j` large enough from `biasedFriedgutConst`), then `g`
  admits a `(j, δ')`-coloring! -/
theorem twoToTwoToISGraph_correctness {L a b j : ℕ} {δ ε : ℝ}
    (hL : 1 ≤ L) (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) (hε : 0 < ε)
    (hp_lo : 1 / 4 ≤ (a : ℝ) / (b : ℝ))
    (hp_hi : (a : ℝ) / (b : ℝ) + δ ≤ 1 - 1 / Real.sqrt 2)
    (hL_tail : (1 - (a : ℝ) / (b : ℝ)) ^ L ≤ 1 / 4)
    (hb_scale : (2 : ℝ) ^ L ≤ (ε / 12) * ((b : ℝ) ^ L))
    (hj_ge :
      let C_u := max 4 (Real.exp 5 * ((1 / 3 : ℝ) * ((3 / 16 : ℝ) ^ ((1 : ℝ) / 4)))⁻¹ ^ (12 : ℕ))
      let k_m := Nat.ceil (C_u ^ ((2 / δ) / (ε / 30)))
      k_m + Nat.ceil (2 * (2 : ℝ) ^ (10 * k_m) / δ) ≤ j)
    (hjL : j ≤ L) (_hj1 : 1 ≤ j)
    (g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool))
    (hg : IsTransitiveTwoToTwo g) (hgV : 0 < g.vertices) :
    (HasJDColoring g 1 (1 - δ) →
      (1 - δ) * ((a : ℝ) / (b : ℝ)) * ((twoToTwoToISGraph L a b g).vertices.toFinset.card : ℝ) ≤
        ((twoToTwoToISGraph L a b g).indepNum : ℝ)) ∧
    (ε * ((twoToTwoToISGraph L a b g).vertices.toFinset.card : ℝ) ≤
        ((twoToTwoToISGraph L a b g).indepNum : ℝ) →
      HasJDColoring g j (min δ (ε / 6))) := by
  classical
  set p : ℝ := (a : ℝ) / (b : ℝ)
  set M : ℕ := cloudSize L a b
  have hb_pos : 0 < b := lt_trans ha hab
  have hM_eq : M = b ^ L - (b - a) ^ L := cloudSize_eq hab.le
  have hM_pos : 0 < M := by
    rw [hM_eq]
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  set G' := twoToTwoToISGraph L a b g
  have hV_card : G'.vertices.toFinset.card = g.vertices * M := by
    change (List.range (g.vertices * M)).toFinset.card = g.vertices * M
    rw [List.toFinset_range, Finset.card_range]
  -- Decode any vertex `v < g.vertices * M` as `(x = v / M, idx = v % M)` with subset `subsetOf
  -- idx`.
  let subsetOf (idx : Fin M) : Fin L → Bool := ((cloudElements L a b)[idx.1]'(idx.2)).1
  have hsubsetOf_ne (idx : Fin M) : subsetOf idx ≠ fun _ => false := by
    have hmem : (cloudElements L a b)[idx.1]'(idx.2) ∈ cloudElements L a b :=
      List.getElem_mem idx.2
    simp only [cloudElements_eq, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
    obtain ⟨A, _, t, ht, heq⟩ := hmem
    intro h0
    have hA0 : A = fun _ => false := by
      have : A = ((cloudElements L a b)[idx.1]'(idx.2)).1 := congrArg Prod.fst heq
      exact this.trans h0
    simp [hA0, subsetWeight_eq] at ht
  have hcard_fiber_A (A : Fin L → Bool) :
      (Finset.univ.filter fun idx : Fin M => subsetOf idx = A).card = subsetWeight L a b A := by
    -- Count occurrences of `A` as first component in `cloudElements L a b`!
    have hcountP : ∀ (l : List ((Fin L → Bool) × ℕ)) (p : (Fin L → Bool) × ℕ → Bool),
        (Finset.univ.filter fun idx : Fin l.length => p l[idx.1] = true).card = l.countP p := by
      intro l p
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.countP_cons, Finset.card_filter]
        change (∑ i : Fin (xs.length + 1), if p (x :: xs)[i.1] = true then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
          ← Finset.card_filter, ih]
        exact Nat.add_comm _ _
    have h1 : (Finset.univ.filter fun idx : Fin M => subsetOf idx = A).card =
        (cloudElements L a b).countP (fun q => decide (q.1 = A)) := by
      rw [← hcountP (cloudElements L a b) (fun q => decide (q.1 = A))]
      refine Finset.card_bij (fun idx _ => ⟨idx.1, idx.2⟩)
        (fun idx hidx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hidx ⊢
          exact hidx)
        (fun _ _ _ _ h => Fin.ext (congrArg Fin.val h))
        (fun idx hidx => ⟨⟨idx.1, idx.2⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hidx ⊢
          exact hidx, rfl⟩)
    rw [h1, cloudElements_eq, List.countP_flatMap]
    have hpt (A' : Fin L → Bool) :
        ((List.range (subsetWeight L a b A')).map fun t => (A', t)).countP (fun q => decide (q.1 =
          A)) =
          if A' = A then subsetWeight L a b A' else 0 := by
      rw [List.countP_map]
      by_cases h : A' = A
      · subst h
        rw [List.countP_eq_length.2 (fun _ _ => by simp), List.length_range, ite_eq_left rfl]
      · simp [h]
    have hmap : ((Finset.univ : Finset (Fin L → Bool)).val.toList.map fun A' =>
        ((List.range (subsetWeight L a b A')).map fun t => (A', t)).countP (fun q => decide (q.1 =
          A))) =
        (Finset.univ : Finset (Fin L →
          Bool)).val.toList.map (fun A' => if A' = A then subsetWeight L a b A' else 0) :=
      List.map_congr_left fun A' _ => hpt A'
    simp_rw [Function.comp_def]
    rw [hmap, ← Multiset.sum_coe]
    have hcoe : ((((Finset.univ : Finset (Fin L → Bool)).val.toList.map fun A' =>
        if A' = A then subsetWeight L a b A' else 0) : List ℕ) : Multiset ℕ) =
        ((Finset.univ : Finset (Fin L → Bool)).val).map
          (fun A' => if A' = A then subsetWeight L a b A' else 0) := by
      rw [← Multiset.map_coe, Multiset.coe_toList]
    rw [hcoe]
    change ∑ A' : Fin L → Bool, (if A' = A then subsetWeight L a b A' else 0) = _
    simp
  -- Edge characterization in `G'.toSimpleGraph` on distinct vertices `u = x * M + i`, `v = y * M +
  -- j`:
  have hadj_iff (x y : Fin g.vertices) (i j : Fin M) :
      G'.toSimpleGraph.Adj (x.1 * M + i.1) (y.1 * M + j.1) ↔
        (x ≠ y ∨ i ≠ j) ∧
        ((x = y ∧ ∀ σ : Fin L, !(subsetOf i σ && subsetOf j σ)) ∨
        (∃ e ∈ g.edges, e.src = x.1 ∧ e.dst = y.1 ∧
          ∀ σ₁ σ₂ : Fin L, subsetOf i σ₁ = true → subsetOf j σ₂ = true →
            e.constraint σ₁ σ₂ = false)) := by
    -- Helper: `(x * M + i, y * M + j) ∈ G'.edges` characterization!
    have hmem_intra (a₁ a₂ : ℕ) :
        (a₁, a₂) ∈ (List.range g.vertices).flatMap (fun z =>
          (intraCloudPairs L a b).map fun p => (z * M + p.1, z * M + p.2)) ↔
        ∃ (z : Fin g.vertices) (p₁ p₂ : Fin M),
          a₁ = z.1 * M + p₁.1 ∧ a₂ = z.1 * M + p₂.1 ∧
          ∀ σ : Fin L, !(subsetOf p₁ σ && subsetOf p₂ σ) := by
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
        intraCloudPairs_eq]
      constructor
      · rintro ⟨z, hz, ⟨r₁, r₂⟩, hr, h1, h2⟩
        simp only [List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at hr
        obtain ⟨⟨e₁, idx₁⟩, he₁, ⟨e₂, idx₂⟩, ⟨he₂, hdisj⟩, hr1, hr2⟩ := hr
        obtain ⟨hidx₁, he₁_eq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he₁)
        obtain ⟨hidx₂, he₂_eq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he₂)
        dsimp only at hidx₁ he₁_eq hidx₂ he₂_eq hr1 hr2 hdisj
        have hidx₁M : idx₁ < M := hidx₁
        have hidx₂M : idx₂ < M := hidx₂
        refine ⟨⟨z, hz⟩, ⟨idx₁, hidx₁M⟩, ⟨idx₂, hidx₂M⟩, ?_, ?_, ?_⟩
        · rw [← h1, ← hr1]
        · rw [← h2, ← hr2]
        · intro σ
          change (!(((cloudElements L a b)[idx₁]'hidx₁).1 σ &&
            ((cloudElements L a b)[idx₂]'hidx₂).1 σ)) = true
          rw [he₁_eq, he₂_eq]; exact hdisj σ
      · rintro ⟨z, p₁, p₂, rfl, rfl, hdisj⟩
        refine ⟨z.1, z.2, (p₁.1, p₂.1), ?_, rfl, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
        refine ⟨((cloudElements L a b)[p₁.1]'(p₁.2), p₁.1),
          List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem p₁.2),
          ((cloudElements L a b)[p₂.1]'(p₂.2), p₂.1),
          ⟨List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem p₂.2),
            hdisj⟩, rfl, rfl⟩
    have hmem_cross (a₁ a₂ : ℕ) :
        (a₁, a₂) ∈ g.edges.flatMap (fun e =>
          (crossCloudPairs L a b e.constraint).map fun p => (e.src * M + p.1, e.dst * M + p.2)) ↔
        ∃ e ∈ g.edges, ∃ (p₁ p₂ : Fin M),
          a₁ = e.src * M + p₁.1 ∧ a₂ = e.dst * M + p₂.1 ∧
          ∀ σ₁ σ₂ : Fin L, subsetOf p₁ σ₁ = true → subsetOf p₂ σ₂ = true →
            e.constraint σ₁ σ₂ = false := by
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, crossCloudPairs_eq]
      constructor
      · rintro ⟨e, he, ⟨r₁, r₂⟩, hr, h1, h2⟩
        simp only [List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at hr
        obtain ⟨⟨e₁, idx₁⟩, he₁, ⟨e₂, idx₂⟩, ⟨he₂, hcon⟩, hr1, hr2⟩ := hr
        obtain ⟨hidx₁, he₁_eq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he₁)
        obtain ⟨hidx₂, he₂_eq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he₂)
        dsimp only at hidx₁ he₁_eq hidx₂ he₂_eq hr1 hr2 hcon
        have hidx₁M : idx₁ < M := hidx₁
        have hidx₂M : idx₂ < M := hidx₂
        refine ⟨e, he, ⟨idx₁, hidx₁M⟩, ⟨idx₂, hidx₂M⟩, by rw [← h1, ← hr1], by rw [← h2, ← hr2], ?_⟩
        intro σ₁ σ₂
        change ((cloudElements L a b)[idx₁]'hidx₁).1 σ₁ = true →
          ((cloudElements L a b)[idx₂]'hidx₂).1 σ₂ = true → e.constraint σ₁ σ₂ = false
        rw [he₁_eq, he₂_eq]; exact hcon σ₁ σ₂
      · rintro ⟨e, he, p₁, p₂, rfl, rfl, hcon⟩
        refine ⟨e, he, (p₁.1, p₂.1), ?_, rfl, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
        refine ⟨((cloudElements L a b)[p₁.1]'(p₁.2), p₁.1),
          List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem p₁.2),
          ((cloudElements L a b)[p₂.1]'(p₂.2), p₂.1),
          ⟨List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem p₂.2),
            hcon⟩, rfl, rfl⟩
    have hdivmod (u₁ u₂ : ℕ) (r₁ r₂ : Fin M) (h : u₁ * M + r₁.1 = u₂ * M + r₂.1) : u₁ = u₂ ∧
      r₁ = r₂ := by
      have h1 : (u₁ * M + r₁.1) / M = u₁ := by
        rw [mul_comm u₁ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt r₁.2, add_zero]
      have h2 : (u₂ * M + r₂.1) / M = u₂ := by
        rw [mul_comm u₂ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt r₂.2, add_zero]
      have hu : u₁ = u₂ := by rw [← h1, h, h2]
      subst hu
      exact ⟨rfl, Fin.ext (by omega)⟩
    have hM_def : cloudSize L a b = M := rfl
    simp only [Graph.toSimpleGraph_adj, G', twoToTwoToISGraph_edges, hM_def, List.mem_append,
      hmem_intra, hmem_cross]
    constructor
    · rintro ⟨hne, hmem⟩
      have hne_pair : x ≠ y ∨ i ≠ j := by
        by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; exact hne rfl
      refine ⟨hne_pair, ?_⟩
      rcases hmem with (⟨z, p₁, p₂, h1, h2, hdisj⟩ | ⟨e, he, p₁, p₂, h1, h2, hcon⟩) |
        (⟨z, p₁, p₂, h1, h2, hdisj⟩ | ⟨e, he, p₁, p₂, h1, h2, hcon⟩)
      · obtain ⟨hx, hi⟩ := hdivmod x.1 z.1 i p₁ h1
        obtain ⟨hy, hj⟩ := hdivmod y.1 z.1 j p₂ h2
        left; exact ⟨Fin.ext (hx.trans hy.symm), by subst hi; subst hj; exact hdisj⟩
      · obtain ⟨hx, hi⟩ := hdivmod x.1 e.src i p₁ h1
        obtain ⟨hy, hj⟩ := hdivmod y.1 e.dst j p₂ h2
        right; exact ⟨e, he, hx.symm, hy.symm, by subst hi; subst hj; exact hcon⟩
      · obtain ⟨hy, hj⟩ := hdivmod y.1 z.1 j p₁ h1
        obtain ⟨hx, hi⟩ := hdivmod x.1 z.1 i p₂ h2
        left; refine ⟨Fin.ext (hx.trans hy.symm), fun σ => ?_⟩
        subst hi; subst hj; have := hdisj σ
        cases h1 : subsetOf i σ <;> cases h2 : subsetOf j σ <;> simp [h1, h2] at this ⊢
      · obtain ⟨hy, hj⟩ := hdivmod y.1 e.src j p₁ h1
        obtain ⟨hx, hi⟩ := hdivmod x.1 e.dst i p₂ h2
        obtain ⟨e', he', hs', hd', hcon'⟩ := hg.symm_edges e he
        right; refine ⟨e', he', hs'.trans hx.symm, hd'.trans hy.symm, fun σ₁ σ₂ h1' h2' => ?_⟩
        rw [hcon']; subst hi; subst hj; exact hcon σ₂ σ₁ h2' h1'
    · rintro ⟨hne_pair, ⟨rfl, hdisj⟩ | ⟨e, he, hs, hd, hcon⟩⟩
      · refine ⟨fun heq => ?_, Or.inl (Or.inl ⟨x, i, j, rfl, rfl, hdisj⟩)⟩
        obtain ⟨hx, hij⟩ := hdivmod x.1 x.1 i j heq
        exact hne_pair.elim (fun h => h rfl) (fun h => h hij)
      · refine ⟨fun heq => ?_, Or.inl (Or.inr ⟨e, he, i, j, by rw [hs], by rw [hd], hcon⟩)⟩
        obtain ⟨hxy, hij⟩ := hdivmod x.1 y.1 i j heq
        exact hne_pair.elim (fun h => h (Fin.ext hxy)) (fun h => h hij)
  constructor
  · -- Completeness: `(1, 1 - δ)`-coloring `(X, C)` yields `I = {(x, A, t) | x ∈ X, C(x) ∈ A}`.
    rintro ⟨X, A_col, hXcard, hAcard, hAsat⟩
    let c (x : Fin g.vertices) : Fin L :=
      if h : (A_col x).Nonempty then h.choose else ⟨0, hL⟩
    have hc_mem {x : Fin g.vertices} (hx : x ∈ X) : c x ∈ A_col x := by
      have hne : (A_col x).Nonempty := Finset.card_pos.1 (by rw [hAcard x hx]; norm_num)
      simp only [c, dite_eq_left hne]; exact hne.choose_spec
    have hc_sat {e : Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool)} (he : e ∈ g.edges)
        (hu : e.src < g.vertices) (hv : e.dst < g.vertices)
        (huX : (⟨e.src, hu⟩ : Fin g.vertices) ∈ X) (hvX : (⟨e.dst, hv⟩ : Fin g.vertices) ∈ X) :
        e.constraint (c ⟨e.src, hu⟩) (c ⟨e.dst, hv⟩) = true := by
      rcases hg.one_or_two e he with h1 | h2
      · have h1' := (hAsat e he hu hv huX hvX).2 h1
        obtain ⟨bij, hbij⟩ := isDToDRel_one_iff.1 h1
        have hmem := (h1' (c ⟨e.src, hu⟩) (bij (c ⟨e.src, hu⟩)) ((hbij _ _).2 rfl)).1 (hc_mem huX)
        have hcard1 := hAcard ⟨e.dst, hv⟩ hvX
        obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hcard1
        have h1eq : bij (c ⟨e.src, hu⟩) = y := Finset.mem_singleton.1 (hy ▸ hmem)
        have h2eq : c ⟨e.dst, hv⟩ = y := Finset.mem_singleton.1 (hy ▸ hc_mem hvX)
        rw [h2eq, ← h1eq]; exact (hbij _ _).2 rfl
      · obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ := (hAsat e he hu hv huX hvX).1 h2
        obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.1 (hAcard ⟨e.src, hu⟩ huX)
        obtain ⟨y₂, hy₂⟩ := Finset.card_eq_one.1 (hAcard ⟨e.dst, hv⟩ hvX)
        have heq₁ : a₁ = c ⟨e.src, hu⟩ := (Finset.mem_singleton.1 (hy₁ ▸ ha₁)).trans
          (Finset.mem_singleton.1 (hy₁ ▸ hc_mem huX)).symm
        have heq₂ : a₂ = c ⟨e.dst, hv⟩ := (Finset.mem_singleton.1 (hy₂ ▸ ha₂)).trans
          (Finset.mem_singleton.1 (hy₂ ▸ hc_mem hvX)).symm
        rw [← heq₁, ← heq₂]; exact h12
    -- Build the independent set `I : Finset ℕ` in `G'`.
    let I_pair : Finset (Fin g.vertices × Fin M) :=
      Finset.univ.filter fun q => q.1 ∈ X ∧ subsetOf q.2 (c q.1) = true
    let encPairM : Fin g.vertices × Fin M ↪ ℕ :=
      ⟨fun q => q.1.1 * M + q.2.1, fun q₁ q₂ h => by
        dsimp only at h
        have h1 : (q₁.1.1 * M + q₁.2.1) / M = q₁.1.1 := by
          rw [mul_comm q₁.1.1 M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt q₁.2.2, add_zero]
        have h2 : (q₂.1.1 * M + q₂.2.1) / M = q₂.1.1 := by
          rw [mul_comm q₂.1.1 M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt q₂.2.2, add_zero]
        have hx : q₁.1 = q₂.1 := Fin.ext (by rw [← h1, h, h2])
        exact Prod.ext hx (Fin.ext (by rw [congrArg Fin.val hx] at h; omega))⟩
    let I : Finset ℕ := I_pair.map encPairM
    have hI_mem : (⟨G', I.card⟩ : IndependentSetInstance) ∈ IndependentSet := by
      rw [mem_IndependentSet_iff_mk]
      refine ⟨I, fun v hv => ?_, ⟨?_, rfl⟩⟩
      · obtain ⟨⟨x, idx⟩, _, rfl⟩ := Finset.mem_map.1 hv
        change x.1 * M + idx.1 ∈ List.range (g.vertices * M)
        rw [List.mem_range]
        calc x.1 * M + idx.1 < x.1 * M + M := Nat.add_lt_add_left idx.2 _
          _ = (x.1 + 1) * M := by ring
          _ ≤ g.vertices * M := Nat.mul_le_mul_right M x.2
      · intro u hu v hv huv hadj
        obtain ⟨⟨x, i⟩, hxi, rfl⟩ := Finset.mem_map.1 hu
        obtain ⟨⟨y, j⟩, hyj, rfl⟩ := Finset.mem_map.1 hv
        obtain ⟨hxX, hci⟩ := (Finset.mem_filter.1 hxi).2
        obtain ⟨hyX, hcj⟩ := (Finset.mem_filter.1 hyj).2
        rcases ((hadj_iff x y i j).1 hadj).2 with ⟨rfl, hdisj⟩ | ⟨e, he, hs, hd, hcon⟩
        · have := hdisj (c x); simp [hci, hcj] at this
        · have hsat := hc_sat he (hs ▸ x.2) (hd ▸ y.2)
            (by convert hxX using 1; exact Fin.ext hs)
            (by convert hyX using 1; exact Fin.ext hd)
          have hfalse := hcon (c x) (c y) hci hcj
          have hx' : (⟨e.src, hs ▸ x.2⟩ : Fin g.vertices) = x := Fin.ext hs
          have hy' : (⟨e.dst, hd ▸ y.2⟩ : Fin g.vertices) = y := Fin.ext hd
          rw [hx', hy'] at hsat
          rw [hsat] at hfalse; cases hfalse
    have hle_indep : (I.card : ℝ) ≤ (G'.indepNum : ℝ) := by
      exact_mod_cast Graph.le_indepNum_iff.2 hI_mem
    -- Compute `I.card = X.card * (a * b ^ (L - 1))`!
    have hI_card : (I.card : ℝ) = (X.card : ℝ) * (p * (b : ℝ) ^ L) := by
      rw [Finset.card_map]
      have hfib (x : Fin g.vertices) (hx : x ∈ X) :
          ((Finset.univ.filter fun idx : Fin M => subsetOf idx (c x) = true).card : ℝ) =
            p * (b : ℝ) ^ L := by
        have hsum :
            (Finset.univ.filter fun idx : Fin M => subsetOf idx (c x) = true).card =
            ∑ A ∈ Finset.univ.filter (fun A : Fin L →
              Bool => A (c x) = true), subsetWeight L a b A := by
          rw [Finset.card_eq_sum_card_fiberwise (f := subsetOf)
            (t := Finset.univ.filter fun A : Fin L → Bool => A (c x) = true)
            (fun idx hidx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hidx).2⟩)]
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [← hcard_fiber_A A]
          congr 1; ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hA).2, h⟩⟩
        rw [hsum, Nat.cast_sum]
        have hpt (A : Fin L → Bool) (hA : A ∈ Finset.univ.filter fun A : Fin L →
          Bool => A (c x) = true) :
            (subsetWeight L a b A : ℝ) = (b : ℝ) ^ L * bernoulliWeight p A := by
          have hne : A ≠ fun _ => false := fun h0 => by
            have := (Finset.mem_filter.1 hA).2; simp [h0] at this
          exact subsetWeight_eq_bernoulliWeight hab.le hb_pos hne
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
        have hprob : ∑ A ∈ Finset.univ.filter (fun A : Fin L → Bool => A (c x) = true),
            bernoulliWeight p A = p := by
          rw [Finset.sum_filter]
          have h1 : ∀ A : Fin L → Bool,
              (if A (c x) = true then bernoulliWeight p A else 0) =
              bernoulliWeight p A * bitVal ℝ (A (c x)) := fun A => by cases A (c x) <;> simp
          simp_rw [h1]
          change bernoulliAverage p (fun A => bitVal ℝ (A (c x))) = p
          -- Expectation of a single coordinate `A (c x)` under `bernoulliAverage p` is `p`!
          unfold bernoulliAverage bernoulliWeight
          have h2 (A : Fin L → Bool) :
              (∏ σ : Fin L, if A σ = true then p else 1 - p) * bitVal ℝ (A (c x)) =
              ∏ σ : Fin L, if σ = c x then (if A σ = true then p else 0)
                else (if A σ = true then p else 1 - p) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (c x)),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (c x))]
            have herase :
                ∏ σ ∈ Finset.univ.erase (c x), (if σ = c x then (if A σ = true then p else 0)
                  else (if A σ = true then p else 1 - p)) =
                ∏ σ ∈ Finset.univ.erase (c x), (if A σ = true then p else 1 - p) :=
              Finset.prod_congr rfl fun σ hσ => by rw [ite_eq_right (Finset.mem_erase.1 hσ).1]
            rw [herase, ite_eq_left rfl]
            cases A (c x) <;> simp [mul_comm]
          simp_rw [h2]
          rw [(Fintype.prod_sum (fun σ t => if σ = c x then (if t = true then p else 0)
            else (if t = true then p else 1 - p))).symm]
          have hfac (σ : Fin L) :
              ∑ t : Bool, (if σ = c x then (if t = true then p else 0) else (if t =
                true then p else 1 - p)) =
              if σ = c x then p else 1 := by by_cases h : σ = c x <;> simp [h]
          simp_rw [hfac]
          rw [Finset.prod_ite_eq' Finset.univ (c x) (fun _ => p), ite_eq_left (Finset.mem_univ _)]
        rw [hprob, mul_comm]
      have htot : (I_pair.card : ℝ) = ∑ x ∈ X,
          ((Finset.univ.filter fun idx : Fin M => subsetOf idx (c x) = true).card : ℝ) := by
        have hnat : I_pair.card = ∑ x ∈ X,
            (Finset.univ.filter fun idx : Fin M => subsetOf idx (c x) = true).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := X)
            (fun q hq => (Finset.mem_filter.1 hq).2.1)]
          refine Finset.sum_congr rfl fun x hx => ?_
          refine Finset.card_bij (fun q _ => q.2)
            (fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              have h1 := (Finset.mem_filter.1 hq).1
              have h2 := (Finset.mem_filter.1 hq).2
              exact h2 ▸ (Finset.mem_filter.1 h1).2.2⟩)
            (fun q₁ hq₁ q₂ hq₂ h => Prod.ext
              ((Finset.mem_filter.1 hq₁).2.trans (Finset.mem_filter.1 hq₂).2.symm) h)
            (fun idx hidx => ⟨(x, idx), Finset.mem_filter.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, (Finset.mem_filter.1 hidx).2⟩, rfl⟩,
                rfl⟩)
        exact_mod_cast hnat
      rw [htot, Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
    have hM_le : (M : ℝ) ≤ (b : ℝ) ^ L := by
      rw [hM_eq]; exact_mod_cast Nat.sub_le (b ^ L) ((b - a) ^ L)
    rw [hV_card, Nat.cast_mul]
    have h1 : (1 - δ) * p * ((g.vertices : ℝ) * (M : ℝ)) ≤ (X.card : ℝ) * (p * (b : ℝ) ^ L) := by
      have hp_nn : 0 ≤ p := by positivity
      have hX_ge : (1 - δ) * (g.vertices : ℝ) ≤ (X.card : ℝ) := hXcard
      have hb_nn : 0 ≤ (b : ℝ) ^ L := by positivity
      have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
      have h1d : 0 ≤ 1 - δ := by
        have : p < 1 := by
          have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
          exact (div_lt_one (by exact_mod_cast hb_pos)).2 this
        have : (1 / Real.sqrt 2 : ℝ) > 0 := by positivity
        linarith
      calc (1 - δ) * p * ((g.vertices : ℝ) * (M : ℝ))
          = ((1 - δ) * (g.vertices : ℝ)) * (p * (M : ℝ)) := by ring
        _ ≤ (X.card : ℝ) * (p * (b : ℝ) ^ L) :=
            mul_le_mul hX_ge (mul_le_mul_of_nonneg_left hM_le hp_nn)
              (mul_nonneg hp_nn hM_nn) (Nat.cast_nonneg _)
    linarith [hI_card, hle_indep]
  · -- Soundness: an independent set of size `≥ ε * |V(G')|` yields a `(j, min δ (ε / 6))`-coloring.
    intro hindep_ge
    obtain ⟨I_set, hI_V, hI_indep, hI_card⟩ :=
      mem_IndependentSet_iff_mk.1 (Graph.indepNum_mem_IndependentSet G')
    -- Define valid set-family predicate `ValidFam`: nonempty sets, no intra-cloud disjoint pair,
    -- and every edge `e` satisfied by at least one color pair on all `(A₁, A₂) ∈ ℱ(src) × ℱ(dst)`.
    let ValidFam (ℱ : Fin g.vertices → (Fin L → Bool) → Bool) : Prop :=
      (∀ x, ℱ x (fun _ => false) = false) ∧
      (∀ x A₁ A₂, ℱ x A₁ = true → ℱ x A₂ = true → ∃ σ : Fin L, A₁ σ = true ∧ A₂ σ = true) ∧
      (∀ e ∈ g.edges, ∀ (hu : e.src < g.vertices) (hv : e.dst < g.vertices) A₁ A₂,
        ℱ ⟨e.src, hu⟩ A₁ = true → ℱ ⟨e.dst, hv⟩ A₂ = true →
          ∃ σ₁ σ₂ : Fin L, A₁ σ₁ = true ∧ A₂ σ₂ = true ∧ e.constraint σ₁ σ₂ = true)
    -- Initial family `ℱ₀ x A := decide (2 ≤ |{i : Fin M | subsetOf i = A ∧ x * M + i ∈ I_set}|)`.
    let blockHits (x : Fin g.vertices) (A : Fin L → Bool) : Finset (Fin M) :=
      Finset.univ.filter fun idx => subsetOf idx = A ∧ x.1 * M + idx.1 ∈ I_set
    let ℱ₀ : Fin g.vertices → (Fin L → Bool) → Bool := fun x A => decide (2 ≤ (blockHits x A).card)
    have hℱ₀_valid : ValidFam ℱ₀ := by
      refine ⟨fun x => decide_eq_false (by
        have hempty : blockHits x (fun _ => false) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro idx _ h; exact hsubsetOf_ne idx h.1
        rw [hempty, Finset.card_empty]; omega),
      fun x A₁ A₂ h1 h2 => ?_, fun e he hu hv A₁ A₂ h1 h2 => ?_⟩
      · have hne₁ : (blockHits x A₁).Nonempty :=
          Finset.card_pos.1 (by have := of_decide_eq_true h1; omega)
        have hne₂ : (blockHits x A₂).Nonempty :=
          Finset.card_pos.1 (by have := of_decide_eq_true h2; omega)
        obtain ⟨i, hi⟩ := hne₁
        obtain ⟨k, hk⟩ := hne₂
        have hi' := (Finset.mem_filter.1 hi).2
        have hk' := (Finset.mem_filter.1 hk).2
        by_contra hdisj
        push Not at hdisj
        have hdisj_b : ∀ σ : Fin L, !(subsetOf i σ && subsetOf k σ) := fun σ => by
          rw [hi'.1, hk'.1]
          cases hA1 : A₁ σ <;> cases hA2 : A₂ σ <;> simp_all
        have hne_ik : i ≠ k := by
          intro heq; subst heq
          obtain ⟨σ, hσ⟩ : ∃ σ : Fin L, subsetOf i σ = true := by
            by_contra hall; push Not at hall
            exact hsubsetOf_ne i (funext fun σ => Bool.eq_false_iff.2 (hall σ))
          have := hdisj_b σ; simp [hσ] at this
        have hadj : G'.toSimpleGraph.Adj (x.1 * M + i.1) (x.1 * M + k.1) :=
          (hadj_iff x x i k).2 ⟨Or.inr hne_ik, Or.inl ⟨rfl, hdisj_b⟩⟩
        exact hI_indep hi'.2 hk'.2 (by intro h; exact hne_ik (Fin.ext (by omega))) hadj
      · have hc₁ : 2 ≤ (blockHits ⟨e.src, hu⟩ A₁).card := of_decide_eq_true h1
        have hc₂ : 2 ≤ (blockHits ⟨e.dst, hv⟩ A₂).card := of_decide_eq_true h2
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (blockHits ⟨e.src, hu⟩ A₁).card)
        -- Pick `k ∈ blockHits ⟨e.dst, hv⟩ A₂` with `k ≠ i` (possible since card ≥ 2)!
        have hexk : ∃ k ∈ blockHits ⟨e.dst, hv⟩ A₂, k ≠ i := by
          by_contra hall; push Not at hall
          have hsub : blockHits ⟨e.dst, hv⟩ A₂ ⊆ {i} :=
            fun k hk => Finset.mem_singleton.2 (hall k hk)
          have := Finset.card_le_card hsub; simp at this; omega
        obtain ⟨k, hk, hki⟩ := hexk
        have hi' := (Finset.mem_filter.1 hi).2
        have hk' := (Finset.mem_filter.1 hk).2
        by_contra hcon
        push Not at hcon
        have hcon_b : ∀ σ₁ σ₂ : Fin L, subsetOf i σ₁ = true → subsetOf k σ₂ = true →
            e.constraint σ₁ σ₂ = false := fun σ₁ σ₂ hσ₁ hσ₂ =>
          Bool.eq_false_iff.2 (hcon σ₁ σ₂ (hi'.1 ▸ hσ₁) (hk'.1 ▸ hσ₂))
        have hadj : G'.toSimpleGraph.Adj (e.src * M + i.1) (e.dst * M + k.1) :=
          (hadj_iff ⟨e.src, hu⟩ ⟨e.dst, hv⟩ i k).2 ⟨Or.inr hki.symm, Or.inr ⟨e, he, rfl, rfl,
            hcon_b⟩⟩
        exact hI_indep hi'.2 hk'.2 hadj.ne hadj
    -- Lower-bound `𝔼_x[biasedMeasure p (ℱ₀ x)] ≥ (2 / 3) * ε`!
    have hℱ₀_mass : (2 / 3 : ℝ) * ε * (g.vertices : ℝ) ≤
      ∑ x : Fin g.vertices, biasedMeasure p (ℱ₀ x) := by
      have hcard_le : (I_set.card : ℝ) ≤
          ∑ x : Fin g.vertices, ∑ A : Fin L → Bool, ((blockHits x A).card : ℝ) := by
        have hnat : I_set.card ≤ ∑ x : Fin g.vertices, ∑ A : Fin L →
          Bool, (blockHits x A).card := by
          have h1 : I_set.card ≤ (Finset.univ.filter fun q : Fin g.vertices × Fin M =>
              q.1.1 * M + q.2.1 ∈ I_set).card := by
            refine Finset.card_le_card_of_injOn (fun v =>
                if h : v < g.vertices * M then
                  (⟨v / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, ⟨v % M, Nat.mod_lt v hM_pos⟩)
                else (⟨0, hgV⟩, ⟨0, hM_pos⟩))
              (fun v hv => by
                have hlt : v < g.vertices * M := List.mem_range.1 (hI_V v hv)
                simp only [dite_eq_left hlt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                  true_and]
                have hdm : v / M * M + v % M = v := by
                  rw [mul_comm]; exact Nat.div_add_mod v M
                rwa [hdm])
              (fun v₁ hv₁ v₂ hv₂ heq => by
                have hlt₁ : v₁ < g.vertices * M := List.mem_range.1 (hI_V v₁ hv₁)
                have hlt₂ : v₂ < g.vertices * M := List.mem_range.1 (hI_V v₂ hv₂)
                simp only [dite_eq_left hlt₁, dite_eq_left hlt₂, Prod.mk.injEq, Fin.ext_iff] at heq
                have h1 := Nat.div_add_mod v₁ M
                have h2 := Nat.div_add_mod v₂ M
                rw [heq.1, heq.2] at h1
                exact h1.symm.trans h2)
          refine h1.trans_eq ?_
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.card_filter]
          rw [Finset.card_eq_sum_card_fiberwise (f := subsetOf) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun A _ => ?_
          congr 1; ext idx; simp [blockHits, and_comm]
        exact_mod_cast hnat
      have hterm (x : Fin g.vertices) (A : Fin L → Bool) :
          ((blockHits x A).card : ℝ) ≤
            (if ℱ₀ x A = true then (b : ℝ) ^ L * bernoulliWeight p A else 0) + 1 := by
        by_cases h2 : 2 ≤ (blockHits x A).card
        · rw [ite_eq_left (decide_eq_true h2)]
          have hle : (blockHits x A).card ≤ subsetWeight L a b A := by
            rw [← hcard_fiber_A A]
            exact Finset.card_le_card fun idx hidx => Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 hidx).2.1⟩
          have hne : A ≠ fun _ => false := by
            rintro rfl
            have hempty : blockHits x (fun _ => false) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro idx _ h; exact hsubsetOf_ne idx h.1
            rw [hempty, Finset.card_empty] at h2; omega
          have hwt := subsetWeight_eq_bernoulliWeight hab.le hb_pos hne
          have hle_r : ((blockHits x A).card : ℝ) ≤ (subsetWeight L a b A : ℝ) := by
            exact_mod_cast hle
          linarith
        · rw [show ℱ₀ x A = false from decide_eq_false h2]
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          have : (blockHits x A).card ≤ 1 := by omega
          exact_mod_cast this
      have hsum_le : (I_set.card : ℝ) ≤
          (b : ℝ) ^ L * (∑ x : Fin g.vertices, biasedMeasure p (ℱ₀ x)) +
            (g.vertices : ℝ) * (2 : ℝ) ^ L := by
        calc (I_set.card : ℝ)
            ≤ ∑ x : Fin g.vertices, ∑ A : Fin L → Bool,
                ((if ℱ₀ x A = true then (b : ℝ) ^ L * bernoulliWeight p A else 0) + 1) :=
                hcard_le.trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun A _ => hterm x A)
          _ = (b : ℝ) ^ L * (∑ x : Fin g.vertices, biasedMeasure p (ℱ₀ x)) +
                (g.vertices : ℝ) * (2 : ℝ) ^ L := by
                simp_rw [Finset.sum_add_distrib]
                congr 1
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [biasedMeasure_eq_bernoulliAverage]
                  unfold bernoulliAverage
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun A _ => by
                    cases hA : ℱ₀ x A <;> simp [hA, bitVal, mul_comm]
                · simp [Fintype.card_fin]
      -- Use `M ≥ (3 / 4) * b ^ L` (from `(1 - a/b)^L ≤ 1/4`) and `2^L ≤ (ε / 12) * b^L`!
      have hM_ge : (3 / 4 : ℝ) * (b : ℝ) ^ L ≤ (M : ℝ) := by
        rw [hM_eq, Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le b a) L), Nat.cast_pow,
          Nat.cast_pow, Nat.cast_sub hab.le]
        have hba : ((b : ℝ) - (a : ℝ)) ^ L = (1 - p) ^ L * (b : ℝ) ^ L := by
          have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
          rw [← mul_pow]; congr 1; dsimp only [p]; field_simp [hbne]
        rw [hba]
        have hbL : (0 : ℝ) < (b : ℝ) ^ L := by positivity
        nlinarith [hL_tail]
      have hI_ge : ε * ((g.vertices : ℝ) * (M : ℝ)) ≤ (I_set.card : ℝ) := by
        rw [hI_card]; rw [hV_card, Nat.cast_mul] at hindep_ge; exact hindep_ge
      have hbL_pos : (0 : ℝ) < (b : ℝ) ^ L := by positivity
      have hgV_nn : (0 : ℝ) ≤ g.vertices := Nat.cast_nonneg _
      have h1 : (3 / 4 : ℝ) * ε * (g.vertices : ℝ) * (b : ℝ) ^ L ≤
          (b : ℝ) ^ L * (∑ x : Fin g.vertices, biasedMeasure p (ℱ₀ x)) +
            (ε / 12) * (g.vertices : ℝ) * (b : ℝ) ^ L := by
        have ha1 : (3 / 4 : ℝ) * ε * (g.vertices : ℝ) * (b : ℝ) ^ L ≤
          ε * ((g.vertices : ℝ) * (M : ℝ)) := by
          nlinarith [mul_nonneg hε.le hgV_nn]
        have ha2 : (g.vertices : ℝ) * (2 : ℝ) ^ L ≤ (ε / 12) * (g.vertices : ℝ) * (b : ℝ) ^ L := by
          nlinarith [hb_scale]
        linarith [ha1, hI_ge, hsum_le, ha2]
      nlinarith [hbL_pos]
    -- Maximize `score ℱ = ∑ x, #{A | ℱ x A}` over all valid extensions `ℱ ≥ ℱ₀`!
    let validSet := Finset.univ.filter fun ℱ : Fin g.vertices → (Fin L → Bool) → Bool =>
      ValidFam ℱ ∧ ∀ x A, ℱ₀ x A = true → ℱ x A = true
    have hvalid_ne : validSet.Nonempty :=
      ⟨ℱ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hℱ₀_valid, fun _ _ h => h⟩⟩
    let score (ℱ : Fin g.vertices → (Fin L → Bool) → Bool) : ℕ :=
      ∑ x : Fin g.vertices, (Finset.univ.filter fun A : Fin L → Bool => ℱ x A = true).card
    obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_max_image validSet score hvalid_ne
    obtain ⟨hℱ_valid, hℱ_ext⟩ := (Finset.mem_filter.1 hℱ_mem).2
    -- Helper: if adding `(x, B)` to `ℱ` preserves `ValidFam`, then `ℱ x B = true`!
    have hℱ_add {x : Fin g.vertices} {B : Fin L → Bool} (hB_ne : B ≠ fun _ => false)
        (hB_intra : ∀ A, ℱ x A = true → ∃ σ : Fin L, B σ = true ∧ A σ = true)
        (hB_edges : ∀ e ∈ g.edges, ∀ (hu : e.src < g.vertices) (hv : e.dst < g.vertices),
          (⟨e.src, hu⟩ = x → ∀ A, ℱ ⟨e.dst, hv⟩ A = true →
            ∃ σ₁ σ₂, B σ₁ = true ∧ A σ₂ = true ∧ e.constraint σ₁ σ₂ = true) ∧
          (⟨e.dst, hv⟩ = x → ∀ A, ℱ ⟨e.src, hu⟩ A = true →
            ∃ σ₁ σ₂, A σ₁ = true ∧ B σ₂ = true ∧ e.constraint σ₁ σ₂ = true) ∧
          (⟨e.src, hu⟩ = x → ⟨e.dst, hv⟩ = x →
            ∃ σ₁ σ₂, B σ₁ = true ∧ B σ₂ = true ∧ e.constraint σ₁ σ₂ = true)) :
        ℱ x B = true := by
      by_contra hfalse
      have hℱxB : ℱ x B = false := Bool.eq_false_iff.2 hfalse
      let ℱ' : Fin g.vertices → (Fin L → Bool) → Bool := fun y A =>
        if y = x ∧ A = B then true else ℱ y A
      have hℱ'_valid : ValidFam ℱ' := by
        refine ⟨fun y => by
            simp only [ℱ']; split_ifs with h
            · exact absurd h.2.symm hB_ne
            · exact hℱ_valid.1 y,
          fun y A₁ A₂ h1 h2 => ?_, fun e he hu hv A₁ A₂ h1 h2 => ?_⟩
        · simp only [ℱ'] at h1 h2
          by_cases h1' : y = x ∧ A₁ = B
          · obtain ⟨rfl, hA1⟩ := h1'
            by_cases h2' : y = y ∧ A₂ = B
            · obtain ⟨_, hA2⟩ := h2'
              obtain ⟨σ, hσ⟩ : ∃ σ, B σ = true := by
                by_contra hall; push Not at hall
                exact hB_ne (funext fun σ => Bool.eq_false_iff.2 (hall σ))
              exact ⟨σ, hA1.symm ▸ hσ, hA2.symm ▸ hσ⟩
            · rw [ite_eq_right h2'] at h2
              obtain ⟨σ, hBσ, hA2σ⟩ := hB_intra A₂ h2
              exact ⟨σ, hA1.symm ▸ hBσ, hA2σ⟩
          · rw [ite_eq_right h1'] at h1
            by_cases h2' : y = x ∧ A₂ = B
            · obtain ⟨rfl, hA2⟩ := h2'
              obtain ⟨σ, hBσ, hAσ⟩ := hB_intra A₁ h1
              exact ⟨σ, hAσ, hA2.symm ▸ hBσ⟩
            · rw [ite_eq_right h2'] at h2; exact hℱ_valid.2.1 y A₁ A₂ h1 h2
        · simp only [ℱ'] at h1 h2
          by_cases h1' : (⟨e.src, hu⟩ : Fin g.vertices) = x ∧ A₁ = B
          · obtain ⟨hsrc, hA1⟩ := h1'
            by_cases h2' : (⟨e.dst, hv⟩ : Fin g.vertices) = x ∧ A₂ = B
            · obtain ⟨hdst, hA2⟩ := h2'
              rw [hA1, hA2]; exact (hB_edges e he hu hv).2.2 hsrc hdst
            · rw [ite_eq_right h2'] at h2
              rw [hA1]; exact (hB_edges e he hu hv).1 hsrc A₂ h2
          · rw [ite_eq_right h1'] at h1
            by_cases h2' : (⟨e.dst, hv⟩ : Fin g.vertices) = x ∧ A₂ = B
            · obtain ⟨hdst, hA2⟩ := h2'
              rw [hA2]; exact (hB_edges e he hu hv).2.1 hdst A₁ h1
            · rw [ite_eq_right h2'] at h2; exact hℱ_valid.2.2 e he hu hv A₁ A₂ h1 h2
      have hℱ'_mem : ℱ' ∈ validSet :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hℱ'_valid, fun y A h => by
          dsimp only [ℱ']
          split_ifs
          · rfl
          · exact hℱ_ext y A h⟩
      have hlt : score ℱ < score ℱ' := by
        refine Finset.sum_lt_sum (fun y _ => Finset.card_le_card fun A hA => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℱ'] at hA ⊢
            split_ifs
            · rfl
            · exact hA)
          ⟨x, Finset.mem_univ x, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨fun A hA => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℱ'] at hA ⊢
              split_ifs
              · rfl
              · exact hA,
             fun heq => by
              have hB_in : B ∈ Finset.univ.filter (fun A => ℱ' x A = true) := by simp [ℱ']
              rw [← heq] at hB_in
              simp [hℱxB] at hB_in⟩)⟩
      exact absurd (hℱ_max ℱ' hℱ'_mem) (not_le_of_gt hlt)
    -- **Claim A.5**: for every `x`, `ℱ x` is monotone!
    have hℱ_mono (x : Fin g.vertices) : Monotone (ℱ x) := by
      intro A B hAB
      cases hA : ℱ x A
      · exact Bool.false_le _
      · have hB_true (σ : Fin L) (hAσ : A σ = true) : B σ = true := by
          have h := hAB σ; rw [hAσ] at h
          cases hBσ : B σ
          · rw [hBσ] at h; exact absurd (le_antisymm h (Bool.false_le true)) Bool.false_ne_true.symm
          · rfl
        have hB_ne : B ≠ fun _ => false := by
          intro h0
          have hA0 : A = fun _ => false := funext fun σ => by
            have h := hAB σ; rw [h0] at h
            cases hAσ : A σ
            · rfl
            · rw [hAσ] at h
              exact absurd (le_antisymm h (Bool.false_le true)) Bool.false_ne_true.symm
          rw [hA0, hℱ_valid.1 x] at hA; exact Bool.false_ne_true hA
        have hB_eq : ℱ x B = true := hℱ_add hB_ne
          (fun D hD => let ⟨σ, hAσ, hDσ⟩ := hℱ_valid.2.1 x A D hA hD
            ⟨σ, hB_true σ hAσ, hDσ⟩)
          (fun e he hu hv =>
            ⟨fun hsrc D hD => let ⟨σ₁, σ₂, h1, h2, hc⟩ := hℱ_valid.2.2 e he hu hv A D (hsrc ▸ hA) hD
              ⟨σ₁, σ₂, hB_true σ₁ h1, h2, hc⟩,
             fun hdst D hD => let ⟨σ₁, σ₂, h1, h2, hc⟩ := hℱ_valid.2.2 e he hu hv D A hD (hdst ▸ hA)
              ⟨σ₁, σ₂, h1, hB_true σ₂ h2, hc⟩,
             fun hsrc hdst => by
               obtain ⟨σ₁, σ₂, h1, h2, hc⟩ := hℱ_valid.2.2 e he hu hv A A (hsrc ▸ hA) (hdst ▸ hA)
               exact ⟨σ₁, σ₂, hB_true σ₁ h1, hB_true σ₂ h2, hc⟩⟩)
        rw [hB_eq]
    -- **Exact 1-to-1 transport**: across every 1-to-1 edge `(x, y)` with bijection `π`,
    -- `ℱ y (A ∘ π⁻¹) = ℱ x A`!
    have hℱ_one_to_one {e : Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool)} (he : e ∈ g.edges)
        (hu : e.src < g.vertices) (hv : e.dst < g.vertices)
        {π : Fin L ≃ Fin L} (hπ : ∀ a b, e.constraint a b = true ↔ π a = b) (A : Fin L → Bool) :
        ℱ ⟨e.dst, hv⟩ (A ∘ π.symm) = ℱ ⟨e.src, hu⟩ A := by
      have hfwd : ∀ (e₀ : Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool)) (he₀ : e₀ ∈ g.edges)
          (hu₀ : e₀.src < g.vertices) (hv₀ : e₀.dst < g.vertices)
          (π₀ : Fin L ≃ Fin L) (hπ₀ : ∀ a b, e₀.constraint a b = true ↔ π₀ a = b) (B₀ : Fin L →
            Bool),
          ℱ ⟨e₀.src, hu₀⟩ B₀ = true → ℱ ⟨e₀.dst, hv₀⟩ (B₀ ∘ π₀.symm) = true := by
        intro e₀ he₀ hu₀ hv₀ π₀ hπ₀ B₀ hB₀
        have h1₀ : IsDToDRel 1 e₀.constraint := isDToDRel_one_iff.2 ⟨π₀, hπ₀⟩
        obtain ⟨e₀', he₀', hs₀', hd₀', hcon₀'⟩ := hg.symm_edges e₀ he₀
        have h1₀' : IsDToDRel 1 e₀'.constraint :=
          isDToDRel_one_iff.2 ⟨π₀.symm, fun a b => by
            rw [hcon₀', hπ₀]; exact eq_comm.trans (Equiv.symm_apply_eq π₀).symm⟩
        have hB_ne : (B₀ ∘ π₀.symm) ≠ fun _ => false := fun h0 => by
          have : B₀ = fun _ => false := funext fun σ => by
            have := congrFun h0 (π₀ σ); simpa using this
          rw [this, hℱ_valid.1] at hB₀; exact Bool.false_ne_true hB₀
        refine hℱ_add hB_ne ?_ ?_
        · intro D hD
          obtain ⟨σ₁, σ₂, h1, h2, hc⟩ := hℱ_valid.2.2 e₀ he₀ hu₀ hv₀ B₀ D hB₀ hD
          have hσ₂ : σ₂ = π₀ σ₁ := ((hπ₀ σ₁ σ₂).1 hc).symm
          exact ⟨σ₂, by simp [hσ₂, h1], h2⟩
        · intro e₂ he₂ hu₂ hv₂
          refine ⟨fun hsrc D hD => ?_, fun hdst D hD => ?_, fun hsrc hdst => ?_⟩
          · -- `(e₀.src, e₀.dst)` (1-to-1) ∘ `(e₀.dst, e₂.dst)` gives edge `e₃` (`e₀.src → e₂.dst`).
            obtain ⟨e₃, he₃, hs₃, hd₃, _, _, htr⟩ :=
              hg.trans_edges e₀ he₀ e₂ he₂ (congrArg Fin.val hsrc.symm) h1₀
            have h3s : (⟨e₃.src, hs₃ ▸ hu₀⟩ : Fin g.vertices) = ⟨e₀.src, hu₀⟩ := Fin.ext hs₃
            have h3d : (⟨e₃.dst, hd₃ ▸ hv₂⟩ : Fin g.vertices) = ⟨e₂.dst, hv₂⟩ := Fin.ext hd₃
            obtain ⟨σ₁, σ₃, h1, h3, hc₃⟩ := hℱ_valid.2.2 e₃ he₃ (hs₃ ▸ hu₀) (hd₃ ▸ hv₂) B₀ D
              (h3s.symm ▸ hB₀) (h3d.symm ▸ hD)
            obtain ⟨e₂', he₂', hs₂', hd₂', _, _, htr'⟩ :=
              hg.trans_edges e₀' he₀' e₃ he₃ (hd₀'.trans hs₃.symm) h1₀'
            have heq₂ := hg.unique_constraint e₂' he₂' e₂ he₂
              (hs₂'.trans (hs₀'.trans (congrArg Fin.val hsrc.symm))) (hd₂'.trans hd₃)
            have hc₂ : e₂.constraint (π₀ σ₁) σ₃ = true := by
              rw [← heq₂]; exact htr' (π₀ σ₁) σ₁ σ₃ (by rw [hcon₀', hπ₀]) hc₃
            exact ⟨π₀ σ₁, σ₃, by simp [h1], h3, hc₂⟩
          · obtain ⟨e₂', he₂', hs₂', hd₂', hcon₂'⟩ := hg.symm_edges e₂ he₂
            obtain ⟨e₃, he₃, hs₃, hd₃, _, _, htr⟩ :=
              hg.trans_edges e₀ he₀ e₂' he₂' (by rw [hs₂']; exact congrArg Fin.val hdst.symm) h1₀
            have h3s : (⟨e₃.src, hs₃ ▸ hu₀⟩ : Fin g.vertices) = ⟨e₀.src, hu₀⟩ := Fin.ext hs₃
            have h3d : (⟨e₃.dst, hd₃ ▸ (hd₂' ▸ hu₂)⟩ : Fin g.vertices) = ⟨e₂.src, hu₂⟩ :=
              Fin.ext (hd₃.trans hd₂')
            obtain ⟨σ₁, σ₃, h1, h3, hc₃⟩ :=
              hℱ_valid.2.2 e₃ he₃ (hs₃ ▸ hu₀) (hd₃ ▸ (hd₂' ▸ hu₂)) B₀ D
              (h3s.symm ▸ hB₀) (h3d.symm ▸ hD)
            obtain ⟨e₂'', he₂'', hs₂'', hd₂'', _, _, htr'⟩ :=
              hg.trans_edges e₀' he₀' e₃ he₃ (hd₀'.trans hs₃.symm) h1₀'
            have heq₂' := hg.unique_constraint e₂'' he₂'' e₂' he₂'
              (hs₂''.trans (hs₀'.trans (by rw [hs₂']; exact congrArg Fin.val hdst.symm)))
                (hd₂''.trans hd₃)
            have hc₂' : e₂'.constraint (π₀ σ₁) σ₃ = true := by
              rw [← heq₂']; exact htr' (π₀ σ₁) σ₁ σ₃ (by rw [hcon₀', hπ₀]) hc₃
            exact ⟨σ₃, π₀ σ₁, h3, by simp [h1], by rw [← hcon₂']; exact hc₂'⟩
          · -- Self-loop `e₂` at `e₀.dst`: conjugate by `e₀` and `e₀'` to get edge `e₄` at `e₀.src`!
            obtain ⟨e₃, he₃, hs₃, hd₃, _, _, htr⟩ :=
              hg.trans_edges e₀ he₀ e₂ he₂ (congrArg Fin.val hsrc.symm) h1₀
            obtain ⟨e₃', he₃', hs₃', hd₃', hcon₃'⟩ := hg.symm_edges e₃ he₃
            have hjoin3 : e₀.dst = e₃'.src :=
              (hs₃'.trans (hd₃.trans (congrArg Fin.val hdst))).symm
            obtain ⟨e₄, he₄, hs₄, hd₄, _, _, htr₄⟩ :=
              hg.trans_edges e₀ he₀ e₃' he₃' hjoin3 h1₀
            have h4s : (⟨e₄.src, hs₄ ▸ hu₀⟩ : Fin g.vertices) = ⟨e₀.src, hu₀⟩ := Fin.ext hs₄
            have h4d : (⟨e₄.dst, hd₄ ▸ (hd₃' ▸ (hs₃ ▸ hu₀))⟩ : Fin g.vertices) = ⟨e₀.src, hu₀⟩ :=
              Fin.ext (hd₄.trans (hd₃'.trans hs₃))
            obtain ⟨σ₁, σ₂, h1, h2, hc₄⟩ :=
              hℱ_valid.2.2 e₄ he₄ (hs₄ ▸ hu₀) (hd₄ ▸ (hd₃' ▸ (hs₃ ▸ hu₀))) B₀ B₀
              (h4s.symm ▸ hB₀) (h4d.symm ▸ hB₀)
            -- Undo both conjugations via `e₀'`!
            obtain ⟨e₃'', he₃'', hs₃'', hd₃'', _, _, htr''⟩ :=
              hg.trans_edges e₀' he₀' e₄ he₄ (hd₀'.trans hs₄.symm) h1₀'
            have heq₃' := hg.unique_constraint e₃'' he₃'' e₃' he₃'
              (hs₃''.trans (hs₀'.trans hjoin3)) (hd₃''.trans hd₄)
            have hc₃' : e₃.constraint σ₂ (π₀ σ₁) = true := by
              rw [← hcon₃', ← heq₃']; exact htr'' (π₀ σ₁) σ₁ σ₂ (by rw [hcon₀', hπ₀]) hc₄
            obtain ⟨e₂'', he₂'', hs₂'', hd₂'', _, _, htr₂⟩ :=
              hg.trans_edges e₀' he₀' e₃ he₃ (hd₀'.trans hs₃.symm) h1₀'
            have heq₂ := hg.unique_constraint e₂'' he₂'' e₂ he₂
              (hs₂''.trans (hs₀'.trans (congrArg Fin.val hsrc.symm))) (hd₂''.trans hd₃)
            have hc₂ : e₂.constraint (π₀ σ₂) (π₀ σ₁) = true := by
              rw [← heq₂]; exact htr₂ (π₀ σ₂) σ₂ (π₀ σ₁) (by rw [hcon₀', hπ₀]) hc₃'
            exact ⟨π₀ σ₂, π₀ σ₁, by simp [h2], by simp [h1], hc₂⟩
      obtain ⟨e', he', hs', hd', hcon'⟩ := hg.symm_edges e he
      apply Bool.eq_iff_iff.2
      refine ⟨fun h => ?_, fun h => hfwd e he hu hv π hπ A h⟩
      have hsrc' : (⟨e'.src, hs' ▸ hv⟩ : Fin g.vertices) = ⟨e.dst, hv⟩ := Fin.ext hs'
      have hdst' : (⟨e'.dst, hd' ▸ hu⟩ : Fin g.vertices) = ⟨e.src, hu⟩ := Fin.ext hd'
      have hback := hfwd e' he' (hs' ▸ hv) (hd' ▸ hu) π.symm
        (fun a b => by rw [hcon', hπ]; exact eq_comm.trans (Equiv.symm_apply_eq π).symm)
        (A ∘ π.symm) (hsrc'.symm ▸ h)
      have hcomp : (A ∘ π.symm) ∘ π.symm.symm = A := funext fun σ => by simp
      rw [hcomp, hdst'] at hback
      exact hback
    have hℱ_mass : (2 / 3 : ℝ) * ε * (g.vertices : ℝ) ≤
      ∑ x : Fin g.vertices, biasedMeasure p (ℱ x) := by
      refine hℱ₀_mass.trans (Finset.sum_le_sum fun x _ => ?_)
      rw [biasedMeasure_eq_bernoulliAverage, biasedMeasure_eq_bernoulliAverage]
      have hp_le1 : p ≤ 1 := by
        have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
        linarith
      refine bernoulliAverage_mono (by positivity) hp_le1 fun A => ?_
      cases h0 : ℱ₀ x A
      · cases ℱ x A <;> norm_num
      · rw [hℱ_ext x A h0]
    exact twoToTwoToISGraph_coloring_of_family hδ hε hp_lo hp_hi hj_ge hjL g hg hgV ℱ
      hℱ_valid.2.2 hℱ_mono hℱ_one_to_one hℱ_mass

/-- **Theorem 1.7**: assuming the Transitive 2-to-2 Games Conjecture (Conjecture 1.6), for every
`ε > 0` with `ε < 1 - 1 / √2 - ε`, `GapIS (1 - 1 / √2 - ε) ε` is NP-hard. -/
theorem transitiveTwoToTwoConjecture_implies_gapIS_npHard
    (hConj : TransitiveTwoToTwoConjecture) {ε : ℝ} (hε : 0 < ε)
    (hgap : ε < 1 - 1 / Real.sqrt 2 - ε) :
    PromiseProblem.NPHard encGraph (GapIS (1 - 1 / Real.sqrt 2 - ε) ε) := by
  -- Work with `ε' = min ε (1 / 100)` so `1 / 4 < 1 - 1 / √2 - 3δ/2` holds cleanly, then widen via
  -- `.mono`!
  set ε' : ℝ := min ε (1 / 100)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_small : ε' ≤ 1 / 100 := min_le_right _ _
  set δ : ℝ := ε' / 4
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 400 := by dsimp only [δ]; linarith
  -- Pick rational `q = a₀ / b₀` strictly between `1 - 1/√2 - 3δ/2` and `1 - 1/√2 - δ`.
  have hlt_q : 1 - 1 / Real.sqrt 2 - 3 * δ / 2 < 1 - 1 / Real.sqrt 2 - δ := by linarith
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt_q
  have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1s2_lt : 1 / Real.sqrt 2 < 5 / 7 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq_gt_quarter : (1 / 4 : ℝ) < (q : ℝ) := by linarith [hδ_le]
  have hq_lt_half : (q : ℝ) < 1 / 2 := by
    have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  -- Write `q = a₀ / b₀` (`0 < a₀ < b₀`) and scale by `K` so `b = K * b₀ ≥ max 4 (24 / ε')`!
  set a₀ : ℕ := q.num.toNat
  set b₀ : ℕ := q.den
  have hb₀_pos : 0 < b₀ := q.den_pos
  have ha₀_eq : (a₀ : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 (by
    have : (0 : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast this.le))
  have hq_eq : (q : ℝ) = (a₀ : ℝ) / (b₀ : ℝ) := by
    rw [Rat.cast_def, ← ha₀_eq, Int.cast_natCast]
  have ha₀_pos : 0 < a₀ := by
    have : (0 : ℝ) < (a₀ : ℝ) / (b₀ : ℝ) := hq_eq ▸ (by linarith : (0 : ℝ) < (q : ℝ))
    have : (0 : ℝ) < (a₀ : ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast hb₀_pos)).1 this
    exact_mod_cast this
  have ha₀_lt_b₀ : a₀ < b₀ := by
    have : (a₀ : ℝ) / (b₀ : ℝ) < 1 := hq_eq ▸ (by linarith : (q : ℝ) < 1)
    have : (a₀ : ℝ) < (b₀ : ℝ) := (div_lt_one (by exact_mod_cast hb₀_pos)).1 this
    exact_mod_cast this
  set K : ℕ := max 1 (Nat.ceil (24 / ε'))
  set a : ℕ := K * a₀
  set b : ℕ := K * b₀
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have ha_pos : 0 < a := Nat.mul_pos hK_pos ha₀_pos
  have hab : a < b := Nat.mul_lt_mul_of_pos_left ha₀_lt_b₀ hK_pos
  have hab_eq : (a : ℝ) / (b : ℝ) = (q : ℝ) := by
    rw [hq_eq]; dsimp only [a, b]; push_cast
    have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
    field_simp [hK_ne]
  -- Choose `j`, `δ_g = min δ (ε' / 6)`, and `L` large enough!
  set C_u : ℝ := max 4 (Real.exp 5 * ((1 / 3 : ℝ) * ((3 / 16 : ℝ) ^ ((1 : ℝ) / 4)))⁻¹ ^ (12 : ℕ))
  set k_m : ℕ := Nat.ceil (C_u ^ ((2 / δ) / (ε' / 30)))
  set j : ℕ := max 1 (k_m + Nat.ceil (2 * (2 : ℝ) ^ (10 * k_m) / δ))
  set δ_g : ℝ := min δ (ε' / 6)
  have hδg_pos : 0 < δ_g := lt_min hδ_pos (by positivity)
  have hδg_half : δ_g ≤ 1 / 2 := (min_le_left _ _).trans (by linarith [hδ_le])
  obtain ⟨L₁, hL₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
    (show 1 - (q : ℝ) < 1 by linarith)
  set L₀ : ℕ := max j (max 1 L₁)
  obtain ⟨L, hL_ge_L₀, hL_hard⟩ := hConj δ_g hδg_pos hδg_half j (le_max_left _ _) L₀
  have hL_ge_j : j ≤ L := le_trans (le_max_left _ _) hL_ge_L₀
  have hL_ge_1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge_L₀
  have hL_ge_L₁ : L₁ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge_L₀
  have hL_tail : (1 - (a : ℝ) / (b : ℝ)) ^ L ≤ 1 / 4 := by
    rw [hab_eq]
    exact (pow_le_pow_of_le_one (by linarith) (by linarith) hL_ge_L₁).trans hL₁.le
  have hb_scale : (2 : ℝ) ^ L ≤ (ε' / 12) * ((b : ℝ) ^ L) := by
    have hb_ge : 24 / ε' ≤ (b : ℝ) := by
      have hK_ge : 24 / ε' ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hb₀_ge1 : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀_pos
      dsimp only [b]; push_cast; nlinarith
    have h2b : (2 : ℝ) / (b : ℝ) ≤ ε' / 12 := by
      have hb_pos' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans ha_pos hab
      rw [div_le_div_iff₀ hb_pos' (by norm_num)]
      have := (div_le_iff₀ hε'_pos).1 hb_ge
      linarith
    have hpow : ((2 : ℝ) / (b : ℝ)) ^ L ≤ (2 : ℝ) / (b : ℝ) := by
      have hle1 : (2 : ℝ) / (b : ℝ) ≤ 1 := by linarith
      calc ((2 : ℝ) / (b : ℝ)) ^ L ≤ ((2 : ℝ) / (b : ℝ)) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) hle1 hL_ge_1
        _ = (2 : ℝ) / (b : ℝ) := pow_one _
    rw [div_pow] at hpow
    have hbL_pos : (0 : ℝ) < (b : ℝ) ^ L := by
      have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans ha_pos hab
      positivity
    have h1 := (div_le_iff₀ hbL_pos).1 (hpow.trans h2b)
    linarith
  -- Reduce `GapTransitiveTwoToTwo L j δ_g` to `GapIS (1 - 1/√2 - ε) ε`!
  refine hL_hard.trans
    ⟨twoToTwoToISGraph L a b, computableInPolyTime_twoToTwoToISGraph L a b, fun g hg => ?_,
      fun g hg => ?_⟩
  · -- Yes case: `HasJDColoring g 1 (1 - δ_g)` implies `HasJDColoring g 1 (1 - δ)` since `δ_g ≤ δ`.
    obtain ⟨htr, hgV, hcol⟩ := hg
    have hcol' : HasJDColoring g 1 (1 - δ) := by
      obtain ⟨X, A, hX, hAc, hAs⟩ := hcol
      have hδle : 1 - δ ≤ 1 - δ_g := by linarith [min_le_left δ (ε' / 6)]
      exact ⟨X, A, (mul_le_mul_of_nonneg_right hδle (Nat.cast_nonneg _)).trans hX, hAc, hAs⟩
    have hcorr := (twoToTwoToISGraph_correctness hL_ge_1 ha_pos hab hδ_pos hε'_pos
      (by rw [hab_eq]; linarith) (by rw [hab_eq]; linarith) hL_tail hb_scale
      (le_max_right 1 _) hL_ge_j (le_max_left 1 _) g htr hgV).1 hcol'
    have hM_pos : 0 < cloudSize L a b := by
      rw [cloudSize_eq hab.le]
      exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
    have hVpos : 0 < (twoToTwoToISGraph L a b g).vertices.toFinset.card := by
      change 0 < (List.range (g.vertices * cloudSize L a b)).toFinset.card
      rw [List.toFinset_range, Finset.card_range]
      exact Nat.mul_pos hgV hM_pos
    refine ⟨hVpos, ?_⟩
    have hcoef : 1 - 1 / Real.sqrt 2 - ε ≤ (1 - δ) * ((a : ℝ) / (b : ℝ)) := by
      rw [hab_eq]
      have hq1 : (q : ℝ) ≤ 1 := by linarith
      have h1d : 0 ≤ 1 - δ := by linarith
      have hmul : (1 - δ) * (1 - 1 / Real.sqrt 2 - 3 * δ / 2) ≤ (1 - δ) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hq_lo.le h1d
      have h2 : 1 - 1 / Real.sqrt 2 - 5 * δ / 2 ≤ (1 - δ) * (1 - 1 / Real.sqrt 2 - 3 * δ / 2) := by
        have h3 : 1 - 1 / Real.sqrt 2 ≤ 1 := by
          have : 0 < 1 / Real.sqrt 2 := by positivity
          linarith
        nlinarith [sq_nonneg δ]
      have hδ_def : δ = ε' / 4 := rfl
      linarith [hε'_le, hδ_def]
    exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hcorr
  · -- No case: contrapositive of soundness!
    obtain ⟨htr, hgV, _, _, _, _, hno⟩ := hg
    have hM_pos : 0 < cloudSize L a b := by
      rw [cloudSize_eq hab.le]
      exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
    have hVpos : 0 < (twoToTwoToISGraph L a b g).vertices.toFinset.card := by
      change 0 < (List.range (g.vertices * cloudSize L a b)).toFinset.card
      rw [List.toFinset_range, Finset.card_range]
      exact Nat.mul_pos hgV hM_pos
    refine ⟨hgap, hVpos, ?_⟩
    by_contra hgt; push Not at hgt
    have hgt' : ε' * ((twoToTwoToISGraph L a b g).vertices.toFinset.card : ℝ) ≤
        ((twoToTwoToISGraph L a b g).indepNum : ℝ) := by
      have h1 : ε' * ((twoToTwoToISGraph L a b g).vertices.toFinset.card : ℝ) ≤
          ε * ((twoToTwoToISGraph L a b g).vertices.toFinset.card : ℝ) :=
        mul_le_mul_of_nonneg_right hε'_le (Nat.cast_nonneg _)
      linarith
    have hcol := (twoToTwoToISGraph_correctness hL_ge_1 ha_pos hab hδ_pos hε'_pos
      (by rw [hab_eq]; linarith) (by rw [hab_eq]; linarith) hL_tail hb_scale
      (le_max_right 1 _) hL_ge_j (le_max_left 1 _) g htr hgV).2 hgt'
    exact hno hcol


end Papers.toc_v021a010
