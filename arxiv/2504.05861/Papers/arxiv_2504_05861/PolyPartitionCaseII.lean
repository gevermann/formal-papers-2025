module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.BorsukUlam
public import Papers.arxiv_2504_05861.Defs
public import Papers.arxiv_2504_05861.MilnorThom
public import Papers.arxiv_2504_05861.SolymosiTao
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2504_05861.OpenBallPartition
import Papers.arxiv_2504_05861.PolyPartitionCaseI

/-!
# Connected Polynomial Partitioning: Case II (Open-Ball Thickened Heavy Components)

This helper module provides Case II (`caseII_step`) of the inductive proof of **Corollary 2.3**
(`cor:polypartition`, `main.tex:388-395`) in `PolyPartitionConnected.lean`, factoring the
Solymosi–Tao algebra and IVT crossing decomposition into standalone lemmas so elaboration stays
fast and modular.
-/

namespace Papers.arxiv_2504_05861

public section

section CaseII

/-- Pure real-exponent algebra converting the Solymosi–Tao integer bound into the
`C_ST * k'^(1-1/d)` real bound for Case II (`d ≥ 2`). -/
private lemma caseII_ST_algebra {d Δ_0 r_f k' : ℕ} (hd2 : 2 ≤ d) (hk'1 : 1 < k')
    {A_deg : ℝ} (_hA_pos : 0 < A_deg)
    (hrf_le : (r_f : ℝ) ≤ A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :
    (3 * (2 * d * Δ_0 * (2 * Δ_0 * r_f + 2 * Δ_0 ^ 2 + 1) ^ (d - 1)) : ℝ) ≤
      (6 * (d : ℝ) * (Δ_0 : ℝ) *
        (2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1)) *
        (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk'_rpow_ge1 : (1 : ℝ) ≤ (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hk'1.le) (by positivity)
  have hbase : 2 * (Δ_0 : ℝ) * (r_f : ℝ) + 2 * (Δ_0 : ℝ) ^ 2 + 1 ≤
      (2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have h1 : 2 * (Δ_0 : ℝ) * (r_f : ℝ) ≤
        2 * (Δ_0 : ℝ) * A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hrf_le (show (0 : ℝ) ≤ 2 * (Δ_0 : ℝ) by positivity)
      linarith
    have h2 : 2 * (Δ_0 : ℝ) ^ 2 + 1 ≤ (2 * (Δ_0 : ℝ) ^ 2 + 1) * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hk'_rpow_ge1
    linarith
  have hpow : (2 * (Δ_0 : ℝ) * (r_f : ℝ) + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1) ≤
      (2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1) *
        (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
    have hexp : ((1 : ℝ) / (d : ℝ)) * ((d - 1 : ℕ) : ℝ) = (1 : ℝ) - (1 : ℝ) / (d : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
      field_simp [hd_pos.ne']
    calc (2 * (Δ_0 : ℝ) * (r_f : ℝ) + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1)
        ≤ ((2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) *
            (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) hbase (d - 1)
      _ = (2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1) *
            ((k' : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ (d - 1) := mul_pow _ _ _
      _ = (2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1) *
            (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_natCast ((k' : ℝ) ^ _), ← Real.rpow_mul (by positivity), hexp]
  have hmul := mul_le_mul_of_nonneg_left hpow
    (show (0 : ℝ) ≤ 6 * (d : ℝ) * (Δ_0 : ℝ) by positivity)
  linarith

/-- Crossing bound for a single polynomial `h` (`h.totalDegree ≤ Δ_0`) on thickened heavy
components `cells c = C_c ∪ ⋃ i ∈ pts_c, closedSeg (P i) (q i)` in Case II. -/
private lemma caseII_cross_bound {d Δ_0 m r_f k' T N_MT q_cnt : ℕ} (hd2 : 2 ≤ d) (hk'1 : 1 < k')
    {A_deg δ₀ L ε κ C_MT : ℝ} (hA_pos : 0 < A_deg) (hδ₀_pos : 0 < δ₀) (hL_pos : 0 < L)
    (hε_pos : 0 < ε) (hε_lt1 : ε < 1) (hLε_le : L * ε ≤ δ₀ / 4) (hκ_ge1 : 1 ≤ κ)
    (hk'_le_2κ : (k' : ℝ) ≤ 2 * κ) (hCMT_nn : 0 ≤ C_MT) (hNMT_le_CMT : (N_MT : ℝ) ≤ C_MT * (k' : ℝ))
    (hrf_le : (r_f : ℝ) ≤ A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    {P : Fin m → (Fin d → ℝ)} {Q Q_rem : Finset (Fin m)} (hQrem_ne : Q_rem.Nonempty)
    (hQrem_big : Q.card < 2 * Q_rem.card)
    (hT_le : (T : ℝ) ≤ (Q.card : ℝ) / (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    {f : MvPolynomial (Fin d) ℝ} (hf_deg_nat : f.totalDegree ≤ r_f)
    {q : Q_rem → (Fin d → ℝ)}
    (hq_ball : ∀ i : Q_rem, q i ∈ Metric.ball (P i.1) ε)
    (hq_nz : ∀ i : Q_rem, q i ∈ (polyZeroSet f)ᶜ)
    {compOf : Fin q_cnt → Set (Fin d → ℝ)} (hcomp_inj : Function.Injective compOf)
    {ptsOf : Fin q_cnt → Finset Q_rem}
    (hpts_ne : ∀ c : Fin q_cnt, (ptsOf c).Nonempty)
    (hpts_mem : ∀ c : Fin q_cnt, ∀ i ∈ ptsOf c, q i ∈ compOf c)
    (hpts_disj : ∀ c₁ c₂ : Fin q_cnt, c₁ ≠ c₂ → Disjoint (ptsOf c₁) (ptsOf c₂))
    (hcomp_eq : ∀ c : Fin q_cnt, ∀ i ∈ ptsOf c,
      compOf c = connectedComponentIn (polyZeroSet f)ᶜ (q i))
    (hheavy : ∀ c : Fin q_cnt, Q_rem.card ≤ 2 * N_MT * (ptsOf c).card)
    {h : MvPolynomial (Fin d) ℝ} (hh_deg : h.totalDegree ≤ Δ_0)
    (hcomp_lip : h ≠ 0 → ∃ c : ℝ, 0 < c ∧
      (Q_rem.filter fun i ↦ |MvPolynomial.eval (P i) (c • h)| ≤ δ₀).card ≤ T ∧
      ∀ i ∈ Q_rem, ∀ x ∈ Metric.closedBall (P i) 1, ∀ y ∈ Metric.closedBall (P i) 1,
        |MvPolynomial.eval x (c • h) - MvPolynomial.eval y (c • h)| ≤ L * dist x y) :
    let cells (c : Fin q_cnt) : Set (Fin d → ℝ) :=
      compOf c ∪ ⋃ i ∈ ptsOf c, closedSeg (P i.1) (q i)
    let C_ST : ℝ := 6 * (d : ℝ) * (Δ_0 : ℝ) *
      (2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1)
    (({c : Fin q_cnt | Crosses (polyZeroSet h) (cells c)}).ncard : ℝ) ≤
      (2 * (C_ST + 4 * C_MT)) * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
  classical
  dsimp only
  let cells (c : Fin q_cnt) : Set (Fin d → ℝ) :=
    compOf c ∪ ⋃ i ∈ ptsOf c, closedSeg (P i.1) (q i)
  let C_ST : ℝ := 6 * (d : ℝ) * (Δ_0 : ℝ) *
    (2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1)
  by_cases hh0 : h = 0
  · subst hh0
    have hemp : {c : Fin q_cnt | Crosses (polyZeroSet (0 : MvPolynomial (Fin d) ℝ)) (cells c)} =
        ∅ := Set.eq_empty_of_forall_notMem fun c ⟨_, ⟨b, _, hb⟩⟩ ↦
      hb (by simp [mem_polyZeroSet_iff])
    rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
  obtain ⟨c_sc, hc_pos, hsmall_card, hlip⟩ := hcomp_lip hh0
  let h' : MvPolynomial (Fin d) ℝ := c_sc • h
  have hh'_zero : polyZeroSet h' = polyZeroSet h := by
    ext x
    change MvPolynomial.eval x (c_sc • h) = 0 ↔ MvPolynomial.eval x h = 0
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_eq_zero,
      or_iff_right hc_pos.ne']
  have hh'_deg : h'.totalDegree ≤ Δ_0 := (MvPolynomial.totalDegree_smul_le _ _).trans hh_deg
  let hp : MvPolynomial (Fin d) ℝ := h' - MvPolynomial.C (δ₀ / 2)
  let hm : MvPolynomial (Fin d) ℝ := h' + MvPolynomial.C (δ₀ / 2)
  have hhp_deg : hp.totalDegree ≤ Δ_0 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hh'_deg (by simp))
  have hhm_deg : hm.totalDegree ≤ Δ_0 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hh'_deg (by simp))
  have hST_on_comp : ∀ (g : MvPolynomial (Fin d) ℝ), g.totalDegree ≤ Δ_0 →
      (Finset.univ.filter fun c : Fin q_cnt ↦ Crosses (polyZeroSet g) (compOf c)).card ≤
        2 * d * Δ_0 * (2 * Δ_0 * r_f + 2 * Δ_0 ^ 2 + 1) ^ (d - 1) := by
    intro g hg_deg
    let Fg := Finset.univ.filter fun c : Fin q_cnt ↦ Crosses (polyZeroSet g) (compOf c)
    let rep : Fin q_cnt → (Fin d → ℝ) := fun c ↦ q (hpts_ne c).choose
    have hrep_nz : ∀ c : Fin q_cnt, rep c ∈ (polyZeroSet f)ᶜ := fun c ↦ hq_nz (hpts_ne c).choose
    have hrep_cc : ∀ c : Fin q_cnt,
        connectedComponentIn (polyZeroSet f)ᶜ (rep c) = compOf c := fun c ↦
      (hcomp_eq c _ (hpts_ne c).choose_spec).symm
    have hrep_inj : Function.Injective rep := fun c₁ c₂ hEq ↦
      hcomp_inj (by rw [← hrep_cc c₁, ← hrep_cc c₂, hEq])
    let Xg : Finset (Fin d → ℝ) := Fg.image rep
    have hXg_card : Xg.card = Fg.card := Finset.card_image_of_injective _ hrep_inj
    rw [← hXg_card]
    refine card_crossed_components_by_polyZeroSet_le (by omega) f hf_deg_nat g hg_deg Xg ?_ ?_ ?_
    · intro x hx; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact hrep_nz c
    · intro x hx y hy hne
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hrep_cc c₁, hrep_cc c₂]
      exact fun hEq ↦ hne (congrArg rep (hcomp_inj hEq))
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      rw [hrep_cc c]; exact (Finset.mem_filter.mp hc).2
  let Xall : Finset (Fin q_cnt) := Finset.univ.filter fun c ↦ Crosses (polyZeroSet h) (cells c)
  let Xa : Finset (Fin q_cnt) := Finset.univ.filter fun c ↦ Crosses (polyZeroSet h') (compOf c)
  let Xbp : Finset (Fin q_cnt) := Finset.univ.filter fun c ↦ Crosses (polyZeroSet hp) (compOf c)
  let Xbm : Finset (Fin q_cnt) := Finset.univ.filter fun c ↦ Crosses (polyZeroSet hm) (compOf c)
  let Xc : Finset (Fin q_cnt) := Finset.univ.filter fun c ↦
    ∀ j ∈ ptsOf c, |MvPolynomial.eval (P j.1) h'| ≤ δ₀
  have hcover : Xall ⊆ Xa ∪ Xbp ∪ Xbm ∪ Xc := by
    intro c hc
    have hcr : Crosses (polyZeroSet h') (cells c) := hh'_zero.symm ▸ (Finset.mem_filter.mp hc).2
    by_cases ha : c ∈ Xa
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
    by_cases hcs : c ∈ Xc
    · exact Finset.mem_union_right _ hcs
    have hnot_crC : ¬ Crosses (polyZeroSet h') (compOf c) := fun hcrC ↦
      ha (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcrC⟩)
    have hex_big : ∃ j ∈ ptsOf c, δ₀ < |MvPolynomial.eval (P j.1) h'| := by
      by_contra hall; push Not at hall
      exact hcs (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hall⟩)
    obtain ⟨j, hj_pts, hj_big⟩ := hex_big
    have hqj_C : q j ∈ compOf c := hpts_mem c j hj_pts
    have hqj_ball1 : q j ∈ Metric.closedBall (P j.1) 1 :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hq_ball j)).le.trans hε_lt1.le)
    have hPj_ball1 : P j.1 ∈ Metric.closedBall (P j.1) 1 := Metric.mem_closedBall_self zero_le_one
    have hj_lip : |MvPolynomial.eval (q j) h' - MvPolynomial.eval (P j.1) h'| ≤ δ₀ / 4 := by
      calc |MvPolynomial.eval (q j) h' - MvPolynomial.eval (P j.1) h'|
          ≤ L * dist (q j) (P j.1) := hlip j.1 j.2 (q j) hqj_ball1 (P j.1) hPj_ball1
        _ ≤ L * ε := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp (hq_ball j)).le hL_pos.le
        _ ≤ δ₀ / 4 := hLε_le
    have hqj_big : 3 * δ₀ / 4 < |MvPolynomial.eval (q j) h'| := by
      have htri : |MvPolynomial.eval (P j.1) h'| ≤
          |MvPolynomial.eval (q j) h' - MvPolynomial.eval (P j.1) h'| +
          |MvPolynomial.eval (q j) h'| := by
        have := abs_add_le (MvPolynomial.eval (P j.1) h' - MvPolynomial.eval (q j) h')
          (MvPolynomial.eval (q j) h')
        rw [abs_sub_comm] at this; simpa using this
      linarith
    have hqj_nz : q j ∉ polyZeroSet h' := fun h0 ↦ by
      have h0' : MvPolynomial.eval (q j) h' = 0 := h0
      rw [h0', abs_zero] at hqj_big; linarith
    have hno_zero_C : ∀ x ∈ compOf c, MvPolynomial.eval x h' ≠ 0 := fun x hx h0 ↦
      hnot_crC ⟨⟨x, hx, h0⟩, ⟨q j, hqj_C, hqj_nz⟩⟩
    obtain ⟨⟨z, hz_cell, hz0⟩, _⟩ := hcr
    have hz_seg : ∃ i ∈ ptsOf c, z ∈ closedSeg (P i.1) (q i) := by
      rcases hz_cell with hzC | hzU
      · exact (hno_zero_C z hzC hz0).elim
      · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hzU
        exact ⟨i, hi, hzi⟩
    obtain ⟨i, hi_pts, hzi⟩ := hz_seg
    have hqi_C : q i ∈ compOf c := hpts_mem c i hi_pts
    have hz_ball1 : z ∈ Metric.closedBall (P i.1) 1 :=
      Metric.mem_closedBall.mpr
        ((Metric.mem_ball.mp (closedSeg_subset_ball hε_pos (hq_ball i) hzi)).le.trans hε_lt1.le)
    have hqi_ball1 : q i ∈ Metric.closedBall (P i.1) 1 :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hq_ball i)).le.trans hε_lt1.le)
    have hqi_small : |MvPolynomial.eval (q i) h'| < δ₀ / 2 := by
      have hdz : dist (q i) z ≤ ε := by
        rw [dist_comm]
        exact (dist_right_le_of_mem_closedSeg hzi).trans
          (by rw [dist_comm]; exact (Metric.mem_ball.mp (hq_ball i)).le)
      have hz0' : MvPolynomial.eval z h' = 0 := hz0
      calc |MvPolynomial.eval (q i) h'|
          = |MvPolynomial.eval (q i) h' - MvPolynomial.eval z h'| := by rw [hz0', sub_zero]
        _ ≤ L * dist (q i) z := hlip i.1 i.2 (q i) hqi_ball1 z hz_ball1
        _ ≤ L * ε := mul_le_mul_of_nonneg_left hdz hL_pos.le
        _ ≤ δ₀ / 4 := hLε_le
        _ < δ₀ / 2 := by linarith
    have hC_conn : IsConnected (compOf c) := by
      rw [hcomp_eq c j hj_pts]
      exact isConnected_connectedComponentIn_iff.mpr (hq_nz j)
    have himg : IsPreconnected ((fun y ↦ MvPolynomial.eval y h') '' compOf c) :=
      hC_conn.isPreconnected.image _ (MvPolynomial.continuous_eval h').continuousOn
    rcases lt_or_gt_of_ne (show MvPolynomial.eval (q j) h' ≠ 0 from hqj_nz) with hneg | hpos
    · rw [abs_of_neg hneg] at hqj_big
      have hlo : MvPolynomial.eval (q j) h' < -(δ₀ / 2) := by linarith
      have hhi : -(δ₀ / 2) < MvPolynomial.eval (q i) h' := by linarith [(abs_lt.mp hqi_small).1]
      obtain ⟨w, hwC, hw_eq⟩ := himg.Icc_subset ⟨q j, hqj_C, rfl⟩ ⟨q i, hqi_C, rfl⟩
        ⟨hlo.le, hhi.le⟩
      have hcr_m : Crosses (polyZeroSet hm) (compOf c) := by
        refine ⟨⟨w, hwC, ?_⟩, ⟨q i, hqi_C, ?_⟩⟩
        · change MvPolynomial.eval w (h' + MvPolynomial.C (δ₀ / 2)) = 0
          simp only [map_add, MvPolynomial.eval_C]; linarith
        · change MvPolynomial.eval (q i) (h' + MvPolynomial.C (δ₀ / 2)) ≠ 0
          simp only [map_add, MvPolynomial.eval_C]; linarith
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcr_m⟩))
    · rw [abs_of_pos hpos] at hqj_big
      have hlo : MvPolynomial.eval (q i) h' < δ₀ / 2 := (abs_lt.mp hqi_small).2
      have hhi : δ₀ / 2 < MvPolynomial.eval (q j) h' := by linarith
      obtain ⟨w, hwC, hw_eq⟩ := himg.Icc_subset ⟨q i, hqi_C, rfl⟩ ⟨q j, hqj_C, rfl⟩
        ⟨hlo.le, hhi.le⟩
      have hcr_p : Crosses (polyZeroSet hp) (compOf c) := by
        refine ⟨⟨w, hwC, ?_⟩, ⟨q j, hqj_C, ?_⟩⟩
        · change MvPolynomial.eval w (h' - MvPolynomial.C (δ₀ / 2)) = 0
          simp only [map_sub, MvPolynomial.eval_C]; linarith
        · change MvPolynomial.eval (q j) (h' - MvPolynomial.C (δ₀ / 2)) ≠ 0
          simp only [map_sub, MvPolynomial.eval_C]; linarith
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcr_p⟩)))
  have hXc_le : (Xc.card : ℝ) ≤ (4 * C_MT) * (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
    let S_small : Finset (Fin m) := Q_rem.filter fun i ↦ |MvPolynomial.eval (P i) h'| ≤ δ₀
    have hsum_Xc : ∑ c ∈ Xc, (ptsOf c).card ≤ T := by
      have hdisj : Set.PairwiseDisjoint (Xc : Set (Fin q_cnt))
          (fun c ↦ (ptsOf c).image Subtype.val) := by
        intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j₂, hj₂, hj12⟩ := Finset.mem_image.mp hx2
        have heq : j₁ = j₂ := Subtype.ext hj12.symm
        subst heq
        exact Finset.disjoint_left.mp (hpts_disj c₁ c₂ hne) hj₁ hj₂
      have hsub : Xc.biUnion (fun c ↦ (ptsOf c).image Subtype.val) ⊆ S_small := by
        intro x hx
        obtain ⟨c, hcXc, hxc⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxc
        exact Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hcXc).2 j hj⟩
      calc ∑ c ∈ Xc, (ptsOf c).card
          = ∑ c ∈ Xc, ((ptsOf c).image Subtype.val).card :=
            Finset.sum_congr rfl fun c _ ↦
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ = (Xc.biUnion fun c ↦ (ptsOf c).image Subtype.val).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ S_small.card := Finset.card_le_card hsub
        _ ≤ T := hsmall_card
    have hmul_nat : Xc.card * Q_rem.card ≤ 2 * N_MT * T := by
      calc Xc.card * Q_rem.card = ∑ _c ∈ Xc, Q_rem.card := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ Xc, 2 * N_MT * (ptsOf c).card := Finset.sum_le_sum fun c _ ↦ hheavy c
        _ = 2 * N_MT * ∑ c ∈ Xc, (ptsOf c).card := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * N_MT * T := Nat.mul_le_mul_left _ hsum_Xc
    have hQrem_posR : (0 : ℝ) < (Q_rem.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hQrem_ne)
    have hQ_lt_2rem : (Q.card : ℝ) ≤ 2 * (Q_rem.card : ℝ) := by exact_mod_cast hQrem_big.le
    have hmul_R : (Xc.card : ℝ) * (Q_rem.card : ℝ) ≤
        ((4 * C_MT) * (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))) * (Q_rem.card : ℝ) := by
      have hdiv_pow : (k' : ℝ) / (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
          (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
        rw [Real.rpow_sub (by positivity : (0 : ℝ) < (k' : ℝ)), Real.rpow_one]
      calc (Xc.card : ℝ) * (Q_rem.card : ℝ)
          ≤ 2 * (N_MT : ℝ) * (T : ℝ) := by exact_mod_cast hmul_nat
        _ ≤ 2 * (C_MT * (k' : ℝ)) *
              ((2 * (Q_rem.card : ℝ)) / (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hNMT_le_CMT zero_le_two)
              (hT_le.trans (div_le_div_of_nonneg_right hQ_lt_2rem (by positivity)))
              (Nat.cast_nonneg _) (by positivity)
        _ = 4 * C_MT * ((k' : ℝ) / (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ))) * (Q_rem.card : ℝ) := by ring
        _ = ((4 * C_MT) * (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))) * (Q_rem.card : ℝ) := by
            rw [hdiv_pow]
    exact le_of_mul_le_mul_right hmul_R hQrem_posR
  have hnc : ({c : Fin q_cnt | Crosses (polyZeroSet h) (cells c)}).ncard = Xall.card := by
    have : {c : Fin q_cnt | Crosses (polyZeroSet h) (cells c)} = (Xall : Set (Fin q_cnt)) := by
      ext c; simp [Xall]
    rw [this, Set.ncard_coe_finset]
  rw [hnc]
  have hcard_union : Xall.card ≤ Xa.card + Xbp.card + Xbm.card + Xc.card := by
    calc Xall.card ≤ (Xa ∪ Xbp ∪ Xbm ∪ Xc).card := Finset.card_le_card hcover
      _ ≤ (Xa ∪ Xbp ∪ Xbm).card + Xc.card := Finset.card_union_le _ _
      _ ≤ (Xa ∪ Xbp).card + Xbm.card + Xc.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ Xa.card + Xbp.card + Xbm.card + Xc.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hST_sum : ((Xa.card + Xbp.card + Xbm.card : ℕ) : ℝ) ≤
      C_ST * (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
    have hnat : Xa.card + Xbp.card + Xbm.card ≤
        3 * (2 * d * Δ_0 * (2 * Δ_0 * r_f + 2 * Δ_0 ^ 2 + 1) ^ (d - 1)) := by
      have ha : Xa.card ≤ 2 * d * Δ_0 * (2 * Δ_0 * r_f + 2 * Δ_0 ^ 2 + 1) ^ (d - 1) :=
        hST_on_comp h' hh'_deg
      have hp : Xbp.card ≤ 2 * d * Δ_0 * (2 * Δ_0 * r_f + 2 * Δ_0 ^ 2 + 1) ^ (d - 1) :=
        hST_on_comp hp hhp_deg
      have hm : Xbm.card ≤ 2 * d * Δ_0 * (2 * Δ_0 * r_f + 2 * Δ_0 ^ 2 + 1) ^ (d - 1) :=
        hST_on_comp hm hhm_deg
      omega
    have hR : ((Xa.card + Xbp.card + Xbm.card : ℕ) : ℝ) ≤
        (3 * (2 * d * Δ_0 * (2 * Δ_0 * r_f + 2 * Δ_0 ^ 2 + 1) ^ (d - 1)) : ℝ) := by
      exact_mod_cast hnat
    exact hR.trans (caseII_ST_algebra hd2 hk'1 hA_pos hrf_le)
  have hexp_nn : 0 ≤ (1 : ℝ) - (1 : ℝ) / (d : ℝ) := by
    have : (1 : ℝ) / (d : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (d : ℝ))).mpr
        (by exact_mod_cast (show 1 ≤ d by omega))
    linarith
  have hk'_pow_le : (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) ≤
      2 * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
    have h1 : (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) ≤
        (2 * κ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hk'_le_2κ hexp_nn
    rw [Real.mul_rpow zero_le_two (by linarith)] at h1
    have h2 : (2 : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity])
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hXallR : (Xall.card : ℝ) ≤ ((Xa.card + Xbp.card + Xbm.card : ℕ) : ℝ) + (Xc.card : ℝ) := by
    exact_mod_cast hcard_union
  calc (Xall.card : ℝ)
      ≤ ((Xa.card + Xbp.card + Xbm.card : ℕ) : ℝ) + (Xc.card : ℝ) := hXallR
    _ ≤ C_ST * (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) +
          (4 * C_MT) * (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := add_le_add hST_sum hXc_le
    _ = (C_ST + 4 * C_MT) * (k' : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by ring
    _ ≤ (C_ST + 4 * C_MT) * (2 * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hk'_pow_le (by positivity)
    _ = (2 * (C_ST + 4 * C_MT)) * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by ring

/-- **Case II single step** (`d ≥ 2`): when `Q_rem ⊆ Q` has `|Q_rem| > |Q| / 2` and every nonzero
degree-`≤ Δ_0` polynomial vanishes on `≤ T := ⌊|Q| / (k')^(1/d)⌋` points of `Q_rem`, partition a
subset `Q* ⊆ Q_rem` of size `≥ |Q| / 4` using heavy components of `ℝ^d \ Z(f)` thickened by line
segments `[P i, q i] ⊆ Metric.ball (P i) ε ⊆ U`. -/
lemma caseII_step {d s_U Δ_U Δ_0 : ℕ} (hd2 : 2 ≤ d)
    {A_deg : ℝ} (hA_pos : 0 < A_deg)
    (hBallPart : ∀ (U : Set (Fin d → ℝ)), HasBoundedDescriptionComplexity s_U Δ_U U →
      ∀ {m k' : ℕ} (P : Fin m → (Fin d → ℝ)) (Q : Finset (Fin m)) {ε : ℝ},
        0 < ε → (∀ i ∈ Q, Metric.ball (P i) ε ⊆ U) → 1 < k' →
        ∃ (f : MvPolynomial (Fin d) ℝ) (q : Q → (Fin d → ℝ)),
          (f.totalDegree : ℝ) ≤ A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ∧
          (∀ i : Q, q i ∈ Metric.ball (P i.1) ε) ∧
          (∀ i : Q, q i ∈ (polyZeroSet f)ᶜ) ∧
          (∀ i : Q, connectedComponentIn (polyZeroSet f)ᶜ (q i) ⊆ U) ∧
          (∀ x ∈ (polyZeroSet f)ᶜ,
            ({i : Q | q i ∈ connectedComponentIn (polyZeroSet f)ᶜ x}).ncard ≤
              max 1 (Q.card / k')))
    {U : Set (Fin d → ℝ)} (hU_open : IsOpen U) (hU_comp : HasBoundedDescriptionComplexity s_U Δ_U U)
    {m M : ℕ} (hM : 1 ≤ M) (P : Fin m → (Fin d → ℝ)) (Q Q_rem : Finset (Fin m))
    (hQrem_sub : Q_rem ⊆ Q) (hQU : ∀ i ∈ Q, P i ∈ U) (hQM : M < Q.card)
    (hQrem_big : Q.card < 2 * Q_rem.card)
    (hrem_bound : ∀ h : MvPolynomial (Fin d) ℝ, h ≠ 0 → h.totalDegree ≤ Δ_0 →
      (Q_rem.filter fun i ↦ MvPolynomial.eval (P i) h = 0).card ≤
        Nat.floor ((Q.card : ℝ) / ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) :
    let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
    let C_MT : ℝ := (2 * A_deg + 1) ^ d
    let C_ST : ℝ := 6 * (d : ℝ) * (Δ_0 : ℝ) *
      (2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1)
    ∃ (Qstar : Finset (Fin m)) (_ : Qstar ⊆ Q) (_ : 4 * (Q \ Qstar).card ≤ 3 * Q.card)
      (q : ℕ) (partOf : Qstar → Fin q) (cells : Fin q → Set (Fin d → ℝ)),
      (q : ℝ) ≤ (2 * C_MT) * κ ∧
      (∀ c : Fin q, ({i : Qstar | partOf i = c}).ncard ≤ M) ∧
      (∀ c : Fin q, IsConnected (cells c)) ∧
      (∀ c : Fin q, cells c ⊆ U) ∧
      (∀ i : Qstar, P i.1 ∈ cells (partOf i)) ∧
      (∀ h : MvPolynomial (Fin d) ℝ, h.totalDegree ≤ Δ_0 →
        (({c : Fin q | Crosses (polyZeroSet h) (cells c)}).ncard : ℝ) ≤
          (2 * (C_ST + 4 * C_MT)) * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))) := by
  classical
  dsimp only
  let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
  let k' : ℕ := Q.card / M + 1
  have hk'1 : 1 < k' := by
    have : 1 ≤ Q.card / M := Nat.div_pos hQM.le (by omega)
    dsimp only [k']; omega
  have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
  have hκ_eq : κ = (Q.card : ℝ) / (M : ℝ) :=
    max_eq_right ((one_le_div hM_posR).mpr (by exact_mod_cast hQM.le))
  have hκ_ge1 : (1 : ℝ) ≤ κ := le_max_left _ _
  have hk'_le_2κ : (k' : ℝ) ≤ 2 * κ := by
    have hdiv : ((Q.card / M : ℕ) : ℝ) ≤ κ := by
      rw [hκ_eq, le_div_iff₀ hM_posR]
      exact_mod_cast Nat.div_mul_le_self Q.card M
    dsimp only [k']; push_cast; linarith
  have hk'_rpow_ge1 : (1 : ℝ) ≤ (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hk'1.le) (by positivity)
  have hQrem_ne : Q_rem.Nonempty := Finset.card_pos.mp (by omega)
  let T : ℕ := Nat.floor ((Q.card : ℝ) / (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
  obtain ⟨δ₀, L, hδ₀_pos, hL_pos, hcomp_lip⟩ :=
    exists_delta_of_forall_zeroSet_card_le P Q_rem T hrem_bound
  have hr_ex : ∀ i : Q_rem, ∃ r : ℝ, 0 < r ∧ Metric.ball (P i.1) r ⊆ U := fun i ↦
    Metric.isOpen_iff.mp hU_open (P i.1) (hQU i.1 (hQrem_sub i.2))
  choose r_of hr_pos hr_ball using hr_ex
  let r_min : ℝ := (Finset.univ : Finset Q_rem).inf'
    ⟨⟨hQrem_ne.choose, hQrem_ne.choose_spec⟩, Finset.mem_univ _⟩ r_of
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hr_pos i
  let ε : ℝ := min (1 / 2) (min (δ₀ / (4 * L)) r_min)
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) hr_min_pos)
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hLε_le : L * ε ≤ δ₀ / 4 := by
    have h1 : ε ≤ δ₀ / (4 * L) := (min_le_right _ _).trans (min_le_left _ _)
    calc L * ε ≤ L * (δ₀ / (4 * L)) := mul_le_mul_of_nonneg_left h1 hL_pos.le
      _ = δ₀ / 4 := by field_simp [hL_pos.ne']
  have hballU : ∀ i ∈ Q_rem, Metric.ball (P i) ε ⊆ U := fun i hi ↦
    (Metric.ball_subset_ball ((min_le_right _ _).trans
      ((min_le_right _ _).trans (Finset.inf'_le r_of (Finset.mem_univ ⟨i, hi⟩))))).trans
      (hr_ball ⟨i, hi⟩)
  obtain ⟨f, q, hf_deg, hq_ball, hq_nz, hq_subU, hq_cap⟩ :=
    hBallPart U hU_comp P Q_rem hε_pos hballU hk'1
  let r_f : ℕ := Nat.floor (A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
  have hf_deg_nat : f.totalDegree ≤ r_f := Nat.le_floor hf_deg
  have hrf_le : (r_f : ℝ) ≤ A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Nat.floor_le (by positivity)
  have hcomp_fin := (ncard_components_compl_polyZeroSet_le f hf_deg_nat).1
  have hcomp_card := (ncard_components_compl_polyZeroSet_le f hf_deg_nat).2
  let comps : Finset (Set (Fin d → ℝ)) := hcomp_fin.toFinset
  let N_MT : ℕ := (2 * r_f + 1) ^ d
  have hcomps_le_NMT : comps.card ≤ N_MT := by
    rw [← Set.ncard_eq_toFinset_card _ hcomp_fin]; exact hcomp_card
  have hNMT_pos : 0 < N_MT := pow_pos (by omega) d
  let C_MT : ℝ := (2 * A_deg + 1) ^ d
  have hNMT_le_CMT : (N_MT : ℝ) ≤ C_MT * (k' : ℝ) := by
    have hbase : (2 * (r_f : ℝ) + 1) ≤ (2 * A_deg + 1) * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      have : 1 ≤ (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := hk'_rpow_ge1
      nlinarith
    have hpow : (2 * (r_f : ℝ) + 1) ^ d ≤
        ((2 * A_deg + 1) * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (by positivity) hbase d
    have hrhs : ((2 * A_deg + 1) * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = C_MT * (k' : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((k' : ℝ) ^ _), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (d : ℝ)).ne', Real.rpow_one]
    calc (N_MT : ℝ) = (2 * (r_f : ℝ) + 1) ^ d := by dsimp only [N_MT]; push_cast; rfl
      _ ≤ C_MT * (k' : ℝ) := hrhs ▸ hpow
  let pts (C : Set (Fin d → ℝ)) : Finset Q_rem := Finset.univ.filter fun i : Q_rem ↦ q i ∈ C
  have hpts_disj : Set.PairwiseDisjoint (comps : Set (Set (Fin d → ℝ))) pts := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    obtain ⟨x₁, _, hx₁⟩ := hcomp_fin.mem_toFinset.mp hC₁
    obtain ⟨x₂, _, hx₂⟩ := hcomp_fin.mem_toFinset.mp hC₂
    dsimp only at hx₁ hx₂
    have h1 := connectedComponentIn_eq (hx₁ ▸ (Finset.mem_filter.mp hi1).2)
    have h2 := connectedComponentIn_eq (hx₂ ▸ (Finset.mem_filter.mp hi2).2)
    exact hne (hx₁.symm.trans ((h1.trans h2.symm).trans hx₂))
  have hpts_union : comps.biUnion pts = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    let C₀ := connectedComponentIn (polyZeroSet f)ᶜ (q i)
    refine ⟨C₀, hcomp_fin.mem_toFinset.mpr ⟨q i, hq_nz i, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, mem_connectedComponentIn (hq_nz i)⟩⟩
  have hsum_pts : ∑ C ∈ comps, (pts C).card = Q_rem.card := by
    rw [← Finset.card_biUnion hpts_disj, hpts_union, Finset.card_univ, Fintype.card_coe]
  let heavy : Finset (Set (Fin d → ℝ)) :=
    comps.filter fun C ↦ Q_rem.card ≤ 2 * N_MT * (pts C).card
  let light : Finset (Set (Fin d → ℝ)) :=
    comps.filter fun C ↦ ¬ Q_rem.card ≤ 2 * N_MT * (pts C).card
  have hlight_sum : 2 * (∑ C ∈ light, (pts C).card) ≤ Q_rem.card := by
    have h1 : 2 * N_MT * (∑ C ∈ light, (pts C).card) ≤ light.card * Q_rem.card := by
      rw [Finset.mul_sum]
      calc ∑ C ∈ light, 2 * N_MT * (pts C).card
          ≤ ∑ _C ∈ light, Q_rem.card := Finset.sum_le_sum fun C hC ↦
              le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hC).2)
        _ = light.card * Q_rem.card := by simp
    have h2 : light.card * Q_rem.card ≤ N_MT * Q_rem.card :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hcomps_le_NMT)
    have h3 : N_MT * (2 * ∑ C ∈ light, (pts C).card) ≤ N_MT * Q_rem.card := by linarith
    exact Nat.le_of_mul_le_mul_left h3 hNMT_pos
  have hheavy_sum : Q_rem.card ≤ 2 * (∑ C ∈ heavy, (pts C).card) := by
    have hdisj : Disjoint heavy light := by
      rw [Finset.disjoint_left]; intro C h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : heavy ∪ light = comps := by
      ext C; simp only [heavy, light, Finset.mem_union, Finset.mem_filter]; tauto
    have htot := hsum_pts
    rw [← hunion, Finset.sum_union hdisj] at htot
    omega
  let Qstar : Finset (Fin m) := (heavy.biUnion pts).image Subtype.val
  have hQstar_sub_rem : Qstar ⊆ Q_rem := fun i hi ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact j.2
  have hQstar_sub : Qstar ⊆ Q := hQstar_sub_rem.trans hQrem_sub
  have hQstar_card : Qstar.card = ∑ C ∈ heavy, (pts C).card := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_biUnion (hpts_disj.subset (Finset.filter_subset _ _))
  have hrem_34 : 4 * (Q \ Qstar).card ≤ 3 * Q.card := by
    have h1 : (Q \ Qstar).card + Qstar.card = Q.card :=
      Finset.card_sdiff_add_card_eq_card hQstar_sub
    omega
  let q_cnt : ℕ := heavy.card
  let eH : Fin q_cnt ≃ heavy := heavy.equivFin.symm
  have hheavy_ne_pts : ∀ c : Fin q_cnt, (pts (eH c).1).Nonempty := fun c ↦ by
    have hbig := (Finset.mem_filter.mp (eH c).2).2
    have hQrem_pos : 0 < Q_rem.card := Finset.card_pos.mpr hQrem_ne
    exact Finset.card_pos.mp (by nlinarith)
  have hC_eq_cc : ∀ c : Fin q_cnt, ∀ i ∈ pts (eH c).1,
      (eH c).1 = connectedComponentIn (polyZeroSet f)ᶜ (q i) := fun c i hi ↦ by
    have hC_comps : (eH c).1 ∈ comps := (Finset.mem_filter.mp (eH c).2).1
    obtain ⟨x₀, _, hx₀⟩ := hcomp_fin.mem_toFinset.mp hC_comps
    dsimp only at hx₀
    rw [← hx₀] at hi ⊢
    exact connectedComponentIn_eq (Finset.mem_filter.mp hi).2
  have hQstar_ex : ∀ i : Qstar, ∃ c : Fin q_cnt, ⟨i.1, hQstar_sub_rem i.2⟩ ∈ pts (eH c).1 := by
    intro i
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp i.2
    obtain ⟨C, hCH, hjC⟩ := Finset.mem_biUnion.mp hj
    have hj_eq : j = ⟨i.1, hQstar_sub_rem i.2⟩ := Subtype.ext hij
    refine ⟨eH.symm ⟨C, hCH⟩, ?_⟩
    simpa [← hj_eq] using hjC
  choose partOf hpart_mem using hQstar_ex
  let cells (c : Fin q_cnt) : Set (Fin d → ℝ) :=
    (eH c).1 ∪ ⋃ i ∈ pts (eH c).1, closedSeg (P i.1) (q i)
  have hq_le : (q_cnt : ℝ) ≤ (2 * C_MT) * κ := by
    have h1 : (q_cnt : ℝ) ≤ (N_MT : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans hcomps_le_NMT
    calc (q_cnt : ℝ) ≤ (N_MT : ℝ) := h1
      _ ≤ C_MT * (k' : ℝ) := hNMT_le_CMT
      _ ≤ C_MT * (2 * κ) := mul_le_mul_of_nonneg_left hk'_le_2κ (by positivity)
      _ = (2 * C_MT) * κ := by ring
  have hfib_le : ∀ c : Fin q_cnt, ({i : Qstar | partOf i = c}).ncard ≤ M := fun c ↦ by
    obtain ⟨i₀, hi₀⟩ := hheavy_ne_pts c
    have hC_eq := hC_eq_cc c i₀ hi₀
    have hsub : {i : Qstar | partOf i = c} ⊆
        (fun j : Q_rem ↦ if h : j.1 ∈ Qstar then (⟨j.1, h⟩ : Qstar) else
          ⟨i₀.1, Finset.mem_image.mpr
            ⟨i₀, Finset.mem_biUnion.mpr ⟨(eH c).1, (eH c).2, hi₀⟩, rfl⟩⟩) ''
          {j : Q_rem | q j ∈ connectedComponentIn (polyZeroSet f)ᶜ (q i₀)} := by
      intro i hi
      let j : Q_rem := ⟨i.1, hQstar_sub_rem i.2⟩
      have hjC : j ∈ pts (eH c).1 := hi ▸ hpart_mem i
      have hjq : q j ∈ connectedComponentIn (polyZeroSet f)ᶜ (q i₀) :=
        hC_eq ▸ (Finset.mem_filter.mp hjC).2
      refine ⟨j, hjq, ?_⟩
      simp [j, i.2]
    have hcap_le : max 1 (Q_rem.card / k') ≤ M := by
      refine max_le hM ?_
      have hQlt : Q_rem.card < M * k' := by
        have h1 : Q_rem.card ≤ Q.card := Finset.card_le_card hQrem_sub
        have h2 : Q.card < (Q.card / M + 1) * M := by
          have := Nat.div_add_mod Q.card M
          have := Nat.mod_lt Q.card (by omega : 0 < M)
          nlinarith
        dsimp only [k']; nlinarith
      have hlt : Q_rem.card / k' < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
      exact hlt.le
    exact (((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))).trans (hq_cap (q i₀) (hq_nz i₀))).trans hcap_le
  have hcells_conn : ∀ c : Fin q_cnt, IsConnected (cells c) := fun c ↦ by
    obtain ⟨i₀, hi₀⟩ := hheavy_ne_pts c
    have hC_conn : IsConnected (eH c).1 := by
      rw [hC_eq_cc c i₀ hi₀]
      exact isConnected_connectedComponentIn_iff.mpr (hq_nz i₀)
    exact isConnected_union_finset_biUnion hC_conn (pts (eH c).1)
      (fun i ↦ closedSeg (P i.1) (q i))
      (fun i _ ↦ (isConnected_closedSeg _ _).isPreconnected)
      (fun i hi ↦ ⟨q i, (Finset.mem_filter.mp hi).2, right_mem_closedSeg _ _⟩)
  have hcells_sub : ∀ c : Fin q_cnt, cells c ⊆ U := fun c x hx ↦ by
    rcases hx with hC | hseg
    · obtain ⟨i₀, hi₀⟩ := hheavy_ne_pts c
      rw [hC_eq_cc c i₀ hi₀] at hC
      exact hq_subU i₀ hC
    · obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hseg
      exact hballU i.1 i.2 (closedSeg_subset_ball hε_pos (hq_ball i) hi)
  have hmem_cell : ∀ i : Qstar, P i.1 ∈ cells (partOf i) := fun i ↦
    Or.inr (Set.mem_iUnion₂.mpr ⟨⟨i.1, hQstar_sub_rem i.2⟩, hpart_mem i, left_mem_closedSeg _ _⟩)
  refine ⟨Qstar, hQstar_sub, hrem_34, q_cnt, partOf, cells, hq_le, hfib_le, hcells_conn,
    hcells_sub, hmem_cell, fun h hh_deg ↦ ?_⟩
  exact caseII_cross_bound hd2 hk'1 hA_pos hδ₀_pos hL_pos hε_pos hε_lt1 hLε_le hκ_ge1 hk'_le_2κ
    (by positivity) hNMT_le_CMT hrf_le hQrem_ne hQrem_big (Nat.floor_le (by positivity))
    hf_deg_nat hq_ball hq_nz (fun c₁ c₂ hEq ↦ eH.injective (Subtype.ext hEq)) hheavy_ne_pts
    (fun c i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun c₁ c₂ hne ↦ hpts_disj (Finset.mem_filter.mp (eH c₁).2).1
      (Finset.mem_filter.mp (eH c₂).2).1 (fun hEq ↦ hne (eH.injective (Subtype.ext hEq))))
    hC_eq_cc (fun c ↦ (Finset.mem_filter.mp (eH c).2).2) hh_deg
    (fun hh0 ↦ hcomp_lip h hh0 hh_deg)

end CaseII

end

end Papers.arxiv_2504_05861
