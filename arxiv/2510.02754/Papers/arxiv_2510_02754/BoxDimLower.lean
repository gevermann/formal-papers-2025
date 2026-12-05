module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02754.BoxDimUpper

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.UniformSpace.Compact

/-!
# Lower Box Dimension Bounds on SCC Basic Sets

Formalizes Section 5.3 (`L1577-L1682`) of `RFIF-JLLR-1002.tex`: propagation of infinite total
variation across all restricted grid intervals (`lem:var-infty`) and the sharp spectral lower
bound on $\underline{\dim}_B(\Gamma f|_{B_{r, 1}})$ (`thm:box-low-con-1`).

## Main declarations

- `Papers.arxiv_2510_02754.GenAffineRFIF.eVariationOn_gridInterval_eq_top_of_ne_zero`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.eVariationOn_gridInterval_eq_top_of_pos`
  (`lem:var-infty`)
- `Papers.arxiv_2510_02754.GenAffineRFIF.le_lowerBoxDim_graph_basicSet_one_of_ne_zero`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.le_lowerBoxDim_graph_basicSet_one_of_pos`
  (`thm:box-low-con-1`)

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 5.3 (`L1579-L1682`): `lem:var-infty`, `thm:box-low-con-1`
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Metric Set
open scoped ENNReal Matrix NNReal Topology

namespace GenAffineRFIF

section InfiniteVariation

private lemma boundedVariationOn_gridDomain_of_gridInterval (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) (i : Fin (g.gridCount r m)) {s : ℝ} (hs : 0 < s)
    (hS : ∀ x ∈ g.gridDomain r m i, s ≤ |g.S (g.gridOwner r m i) x|)
    (hbv : eVariationOn g.toRFIFData.rfifFun (g.gridInterval r m i) ≠ ⊤) :
    eVariationOn g.toRFIFData.rfifFun (g.gridDomain r m i) ≠ ⊤ := by
  let f := g.toRFIFData.rfifFun
  let n := g.gridOwner r m i
  let a := g.gridDomainLeft r m i
  let b := g.gridDomainRight r m i
  have hab : a < b := g.gridDomainLeft_lt_gridDomainRight r m i
  have hD_eq : g.gridDomain r m i = Icc a b := g.gridDomain_eq_Icc r m i
  have hD_sub : Icc a b ⊆ g.domainInterval n := hD_eq ▸ g.gridDomain_subset_domainInterval r m i
  have hs_hi : ∀ x ∈ Icc a b, |g.S n x| ≤ absSupOn (g.S n) (Icc a b) :=
    fun x hx ↦ abs_le_absSupOn isCompact_Icc ((g.hA2 n).1.mono hD_sub) hx
  obtain ⟨hmin, hmax⟩ := g.min_max_L_gridDomain_eq r m i
  let ξ : ℝ := 2 * absSupOn f (Icc a b) * (eVariationOn (g.S n) (Icc a b)).toReal +
    (eVariationOn (g.q n) (Icc a b)).toReal
  let B : ℝ := (ξ + (eVariationOn f (g.gridInterval r m i)).toReal) / s
  have hosc_bd : ∀ p : ℕ, oscSum (g.period r) p f a b ≤ B := fun p ↦ by
    have hbd := (g.oscSum_image_L_bounds (g.period_pos r) p n hab hD_sub
      (fun x hx ↦ hS x (hD_eq ▸ hx)) hs_hi).1
    rw [hmin, hmax] at hbd
    have hI_bv : BoundedVariationOn f (Icc (g.gridLeft r m i) (g.gridRight r m i)) := by
      rw [← g.gridInterval_eq_Icc r m i]; exact hbv
    have hosc_ev := oscSum_le_eVariationOn (g.period r) p f
      (g.gridLeft_lt_gridRight r m i).le hI_bv
    rw [← g.gridInterval_eq_Icc r m i] at hosc_ev
    have hs_mul : s * oscSum (g.period r) p f a b ≤
        ξ + (eVariationOn f (g.gridInterval r m i)).toReal := by
      dsimp only [ξ]; linarith
    exact (le_div_iff₀ hs).mpr (by linarith)
  have hosc_enn : ∀ p : ℕ, ENNReal.ofReal (oscSum (g.period r) p f a b) ≤ ENNReal.ofReal B :=
    fun p ↦ ENNReal.ofReal_le_ofReal (hosc_bd p)
  have htend := tendsto_oscSum_eq_eVariationOn (g.two_le_period r) hab
    (g.toRFIFData.continuousOn_rfifFun.mono (hD_sub.trans (g.domainInterval_subset_total n)))
  have hlim_le : eVariationOn f (Icc a b) ≤ ENNReal.ofReal B :=
    le_of_tendsto htend (Eventually.of_forall hosc_enn)
  rw [hD_eq]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim_le

private lemma exists_gridDomain_succ_eq_gridInterval (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) {j : Fin (g.gridCount r m)} (hj : j ∈ g.thetaSet r m) :
    ∃ i' ∈ g.thetaSet r (m + 1), g.gridDomain r (m + 1) i' = g.gridInterval r m j := by
  let n := g.gridOwner r m j
  have hn : n ∈ g.toRFIFData.scc r := g.gridOwner_mem_scc r m j
  obtain ⟨n', hn', hsub_nn'⟩ := g.exists_mem_scc_subinterval_subset_domainInterval r hn
  have hjD : g.gridInterval r m j ⊆ g.domainInterval n' :=
    (g.gridInterval_subset_subinterval r m j).trans hsub_nn'
  have hE' : g.L n' '' g.gridInterval r m j ∈ g.basicIntervalSet r (m + 2) :=
    (g.mem_basicIntervalSet_succ r (m + 1) _).mpr
      ⟨n', hn', g.gridInterval r m j, (g.mem_thetaSet_iff r m j).mp hj, hjD, rfl⟩
  obtain ⟨i', hi'_eq⟩ := g.exists_gridInterval_of_mem_basicIntervalSet r (m + 1) hE'
  have hi'_th : i' ∈ g.thetaSet r (m + 1) :=
    (g.mem_thetaSet_iff r (m + 1) i').mpr (hi'_eq ▸ hE')
  have hi'_sub : g.gridInterval r (m + 1) i' ⊆ g.subinterval n' :=
    hi'_eq ▸ ((image_mono hjD).trans (g.hL_bij n').image_eq.subset)
  have hown : n' = g.gridOwner r (m + 1) i' :=
    g.eq_gridOwner_of_gridInterval_subset r (m + 1) i' hi'_sub
  refine ⟨i', hi'_th, ?_⟩
  rw [gridDomain_def, ← hown, ← hi'_eq, g.image_domainMapInv_image_L n' hjD]

private lemma boundedVariationOn_Icc_of_forall_thetaSet (g : GenAffineRFIF) (r : Fin g.sccCount)
    (k₁ : ℕ) {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ g.basicSet r (k₁ + 1))
    (hbv : ∀ j ∈ g.thetaSet r k₁, eVariationOn g.toRFIFData.rfifFun (g.gridInterval r k₁ j) ≠ ⊤) :
    eVariationOn g.toRFIFData.rfifFun (Icc a b) ≠ ⊤ := by
  classical
  let f := g.toRFIFData.rfifFun
  let F_diff := g.basicSet r (k₁ + 1) \ ⋃₀ g.basicIntervalSet r (k₁ + 1)
  have hF_fin : F_diff.Finite := g.finite_basicSet_diff_sUnion_basicIntervalSet r (k₁ + 1)
  let ends : Finset ℝ :=
    (g.thetaSet r k₁).biUnion fun j ↦ {g.gridLeft r k₁ j, g.gridRight r k₁ j}
  let Pset : Set ℝ := (Icc a b ∩ F_diff) ∪ (Icc a b ∩ (ends : Set ℝ)) ∪ {a, b}
  have hP_fin : Pset.Finite :=
    ((hF_fin.subset inter_subset_right).union (ends.finite_toSet.subset inter_subset_right)).union
      ((finite_singleton b).insert a)
  let P : Finset ℝ := hP_fin.toFinset
  have hP_mem_Icc : ∀ x ∈ P, x ∈ Icc a b := fun x hx ↦ by
    rw [Finite.mem_toFinset] at hx
    rcases hx with (⟨hx, _⟩ | ⟨hx, _⟩) | (rfl | rfl)
    · exact hx
    · exact hx
    · exact left_mem_Icc.mpr hab.le
    · exact right_mem_Icc.mpr hab.le
  have ha_P : a ∈ P := hP_fin.mem_toFinset.mpr (Or.inr (Or.inl rfl))
  have hb_P : b ∈ P := hP_fin.mem_toFinset.mpr (Or.inr (Or.inr rfl))
  let n : ℕ := P.card
  have hn_pos : 0 < n := Finset.card_pos.mpr ⟨a, ha_P⟩
  let z : Fin n ↪o ℝ := P.orderEmbOfFin rfl
  have hz_zero : z ⟨0, hn_pos⟩ = a := by
    rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le _ _ ha_P)
      ((Finset.le_min'_iff _ _).mpr fun x hx ↦ (hP_mem_Icc x hx).1)
  have hz_last : z ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩ = b := by
    rw [Finset.orderEmbOfFin_last (hz := hn_pos)]
    exact le_antisymm ((Finset.max'_le_iff _ _).mpr fun x hx ↦ (hP_mem_Icc x hx).2)
      (Finset.le_max' _ _ hb_P)
  let pt : ℕ → ℝ := fun k ↦ if hk : k < n then z ⟨k, hk⟩ else b
  have hpt_mono : Monotone pt := fun s t hst ↦ by
    dsimp only [pt]
    split_ifs with hs ht ht
    · exact z.monotone (Fin.mk_le_mk.mpr hst)
    · exact (hP_mem_Icc _ (Finset.orderEmbOfFin_mem P rfl ⟨s, hs⟩)).2
    · omega
    · exact le_rfl
  have hpt_zero : pt 0 = a := by dsimp only [pt]; split_ifs; exact hz_zero
  have hpt_last : pt (n - 1) = b := by
    dsimp only [pt]
    split_ifs
    · exact hz_last
    · rfl
  have hseg_bv : ∀ t ∈ Finset.range (n - 1),
      eVariationOn f (Icc (pt t) (pt (t + 1))) ≠ ⊤ := fun t ht ↦ by
    have ht1 : t + 1 < n := by have := Finset.mem_range.mp ht; omega
    have ht0 : t < n := by omega
    have hu_eq : pt t = z ⟨t, ht0⟩ := by dsimp only [pt]; split_ifs; rfl
    have hv_eq : pt (t + 1) = z ⟨t + 1, ht1⟩ := by dsimp only [pt]; split_ifs; rfl
    let u := z ⟨t, ht0⟩
    let v := z ⟨t + 1, ht1⟩
    have huv : u < v := z.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))
    have huI : u ∈ Icc a b := hP_mem_Icc _ (Finset.orderEmbOfFin_mem P rfl _)
    have hvI : v ∈ Icc a b := hP_mem_Icc _ (Finset.orderEmbOfFin_mem P rfl _)
    have hnot_in_Ioo : ∀ w ∈ P, ¬ (u < w ∧ w < v) := fun w hw ⟨huw, hwv⟩ ↦ by
      have hw_range : w ∈ Set.range z := by rw [Finset.range_orderEmbOfFin]; exact hw
      obtain ⟨k, rfl⟩ := hw_range
      have hk1 : t < k.1 := Fin.mk_lt_mk.mp (z.strictMono.lt_iff_lt.mp huw)
      have hk2 : k.1 < t + 1 := Fin.mk_lt_mk.mp (z.strictMono.lt_iff_lt.mp hwv)
      omega
    let mid := (u + v) / 2
    have hmid_uv : u < mid ∧ mid < v := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hmid_I : mid ∈ Icc a b := ⟨by linarith [huI.1], by linarith [hvI.2]⟩
    have hmid_notF : mid ∉ F_diff := fun hm ↦
      hnot_in_Ioo mid (hP_fin.mem_toFinset.mpr (Or.inl (Or.inl ⟨hmid_I, hm⟩))) hmid_uv
    have hmid_U : mid ∈ ⋃₀ g.basicIntervalSet r (k₁ + 1) := by
      by_contra hnu; exact hmid_notF ⟨hJ hmid_I, hnu⟩
    rw [g.sUnion_basicIntervalSet_succ r k₁] at hmid_U
    obtain ⟨j, hj, hmid_j⟩ := mem_iUnion₂.mp hmid_U
    rw [g.gridInterval_eq_Icc] at hmid_j
    have hj_l : g.gridLeft r k₁ j ≤ u := by
      by_contra! hlt
      have hl_mem : g.gridLeft r k₁ j ∈ P :=
        hP_fin.mem_toFinset.mpr (Or.inl (Or.inr
          ⟨⟨huI.1.trans hlt.le, hmid_j.1.trans (hmid_uv.2.le.trans hvI.2)⟩,
           Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)⟩))
      exact hnot_in_Ioo (g.gridLeft r k₁ j) hl_mem ⟨hlt, hmid_j.1.trans_lt hmid_uv.2⟩
    have hj_r : v ≤ g.gridRight r k₁ j := by
      by_contra! hlt
      have hr_mem : g.gridRight r k₁ j ∈ P :=
        hP_fin.mem_toFinset.mpr (Or.inl (Or.inr
          ⟨⟨(huI.1.trans (hmid_uv.1.le.trans hmid_j.2)), hlt.le.trans hvI.2⟩,
           Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)⟩))
      exact hnot_in_Ioo (g.gridRight r k₁ j) hr_mem ⟨hmid_uv.1.trans_le hmid_j.2, hlt⟩
    have hsub_seg : Icc (pt t) (pt (t + 1)) ⊆ g.gridInterval r k₁ j := by
      rw [hu_eq, hv_eq, g.gridInterval_eq_Icc]
      exact Icc_subset_Icc hj_l hj_r
    exact ne_top_of_le_ne_top (hbv j hj) (eVariationOn.mono f hsub_seg)
  have hsum_ev := eVariationOn.sum' f hpt_mono (n := n - 1)
  rw [hpt_zero, hpt_last] at hsum_ev
  rw [← hsum_ev]
  exact ENNReal.sum_ne_top.mpr hseg_bv

/-- **Lemma `lem:var-infty`** (sharp nonvanishing form, `L1579-L1622`):
if $S_n(x) \ne 0$ on $D_n \cap B_{r, k_1+1}$ for all $n \in \Lambda_r$ and there exists a
nondegenerate closed interval $[a, b] \subseteq B_{r, k_1+1}$ with
$\mathrm{Var}(f, [a, b]) = \infty$, then $\mathrm{Var}(f, I_{r, i}^{m+1}) = \infty$ for all
$m : \mathbb{N}$ and $i \in \Theta_{r, m+1}$. -/
theorem eVariationOn_gridInterval_eq_top_of_ne_zero (g : GenAffineRFIF) (r : Fin g.sccCount)
    (k₁ : ℕ)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.basicSet r (k₁ + 1), g.S n x ≠ 0)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ g.basicSet r (k₁ + 1))
    (hvar : eVariationOn g.toRFIFData.rfifFun (Icc a b) = ⊤) :
    ∀ (m : ℕ) (i : Fin (g.gridCount r m)), i ∈ g.thetaSet r m →
      eVariationOn g.toRFIFData.rfifFun (g.gridInterval r m i) = ⊤ := by
  classical
  let f := g.toRFIFData.rfifFun
  have hmin_n : ∀ n : Fin g.N, ∃ s : ℝ, 0 < s ∧
      (n ∈ g.toRFIFData.scc r → ∀ x ∈ g.domainInterval n ∩ g.basicSet r (k₁ + 1), s ≤ |g.S n x|) :=
    fun n ↦ by
      by_cases hn : n ∈ g.toRFIFData.scc r
      · by_cases hne : (g.domainInterval n ∩ g.basicSet r (k₁ + 1)).Nonempty
        · have hcomp := (g.isCompact_domainInterval n).inter_right (g.isClosed_basicSet r (k₁ + 1))
          obtain ⟨x₀, hx₀, hmin⟩ :=
            hcomp.exists_isMinOn hne ((g.hA2 n).1.mono inter_subset_left).abs
          exact ⟨|g.S n x₀|, abs_pos.mpr (hS n hn x₀ hx₀), fun _ x hx ↦ hmin hx⟩
        · exact ⟨1, one_pos, fun _ x hx ↦ absurd ⟨x, hx⟩ hne⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hn⟩
  choose sfn hsfn_pos hsfn_le using hmin_n
  have hscc_ne : (g.toRFIFData.scc r).Nonempty := by
    have hscc := g.toRFIFData.isSCC_scc r
    rw [isSCC_def, isStronglyConnectedSet_def] at hscc
    exact Finset.coe_nonempty.mp hscc.1.1
  let s_r : ℝ := (g.toRFIFData.scc r).inf' hscc_ne sfn
  have hs_r_pos : 0 < s_r := (Finset.lt_inf'_iff _).mpr fun n _ ↦ hsfn_pos n
  have hs_r_le : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.basicSet r (k₁ + 1), s_r ≤ |g.S n x| :=
    fun n hn x hx ↦ (Finset.inf'_le sfn hn).trans (hsfn_le n hn x hx)
  have h_above : ∀ (m : ℕ), k₁ < m → ∀ (i : Fin (g.gridCount r m)),
      i ∈ g.thetaSet r m → eVariationOn f (g.gridInterval r m i) = ⊤ := by
    intro m hm i hi
    by_contra hne_top
    have hlayer : ∀ (m₀ : ℕ), k₁ < m₀ →
        (∃ i₀ ∈ g.thetaSet r m₀, eVariationOn f (g.gridInterval r m₀ i₀) ≠ ⊤) →
        ∀ j ∈ g.thetaSet r m₀, eVariationOn f (g.gridInterval r m₀ j) ≠ ⊤ := by
      rintro m₀ hm₀ ⟨i₀, hi₀, hbv_i₀⟩ j hj
      obtain ⟨t, seq, _, h0, ht_eq, hmem, hsub⟩ := g.exists_chain_thetaSet r m₀ hi₀ hj
      have hdesc : ∀ d : ℕ, d ≤ t → eVariationOn f (g.gridInterval r m₀ (seq (t - d))) ≠ ⊤ := by
        intro d
        induction d with
        | zero => intro _; rw [Nat.sub_zero, ht_eq]; exact hbv_i₀
        | succ d ih =>
          intro hdt
          have hbv_cur := ih (by omega)
          have hcur_mem := hmem (t - d) (by omega)
          have hD_sub_B : g.gridDomain r m₀ (seq (t - d)) ⊆ g.basicSet r (k₁ + 1) :=
            (g.gridDomain_subset_basicSet r m₀ hcur_mem).trans
              (g.basicSet_antitone r (by omega : k₁ + 1 ≤ m₀))
          have hS_dom : ∀ x ∈ g.gridDomain r m₀ (seq (t - d)),
              s_r ≤ |g.S (g.gridOwner r m₀ (seq (t - d))) x| := fun x hx ↦
            hs_r_le _ (g.gridOwner_mem_scc r m₀ _) x
              ⟨g.gridDomain_subset_domainInterval r m₀ _ hx, hD_sub_B hx⟩
          have hD_bv := g.boundedVariationOn_gridDomain_of_gridInterval r m₀ (seq (t - d))
            hs_r_pos hS_dom hbv_cur
          have hstep_sub : g.gridInterval r m₀ (seq (t - (d + 1))) ⊆
              g.gridDomain r m₀ (seq (t - d)) := by
            have heq_idx : t - (d + 1) = (t - d) - 1 := by omega
            rw [heq_idx]
            exact hsub (t - d) (by omega) (Nat.sub_le t d)
          exact ne_top_of_le_ne_top hD_bv (eVariationOn.mono f hstep_sub)
      simpa only [Nat.sub_self, h0] using hdesc t le_rfl
    have h_transport : ∀ {a b : ℕ}, a = b →
        (∀ x ∈ g.thetaSet r a, eVariationOn f (g.gridInterval r a x) ≠ ⊤) →
        (∀ y ∈ g.thetaSet r b, eVariationOn f (g.gridInterval r b y) ≠ ⊤) := by
      rintro a b rfl h; exact h
    have hdown : ∀ d : ℕ, k₁ + 1 ≤ m - d →
        ∀ j ∈ g.thetaSet r (m - d), eVariationOn f (g.gridInterval r (m - d) j) ≠ ⊤ := by
      intro d
      induction d with
      | zero =>
        intro _ j hj
        exact hlayer m hm ⟨i, hi, hne_top⟩ j hj
      | succ d ih =>
        intro hle j hj
        have hprev : ∀ i' ∈ g.thetaSet r (m - d),
            eVariationOn f (g.gridInterval r (m - d) i') ≠ ⊤ := ih (by omega)
        have hm_eq : m - d = (m - (d + 1)) + 1 := by omega
        have hprev' := h_transport hm_eq hprev
        obtain ⟨i', hi', hdom_eq⟩ := g.exists_gridDomain_succ_eq_gridInterval r (m - (d + 1)) hj
        have hbv_i' := hprev' i' hi'
        have hD_sub_B : g.gridDomain r (m - (d + 1) + 1) i' ⊆ g.basicSet r (k₁ + 1) :=
          (g.gridDomain_subset_basicSet r (m - (d + 1) + 1) hi').trans
            (g.basicSet_antitone r (by omega))
        have hS_dom : ∀ x ∈ g.gridDomain r (m - (d + 1) + 1) i',
            s_r ≤ |g.S (g.gridOwner r (m - (d + 1) + 1) i') x| := fun x hx ↦
          hs_r_le _ (g.gridOwner_mem_scc r (m - (d + 1) + 1) _) x
            ⟨g.gridDomain_subset_domainInterval r (m - (d + 1) + 1) _ hx, hD_sub_B hx⟩
        have hD_bv := g.boundedVariationOn_gridDomain_of_gridInterval r (m - (d + 1) + 1) i'
          hs_r_pos hS_dom hbv_i'
        rwa [hdom_eq] at hD_bv
    have hk1_all : ∀ j ∈ g.thetaSet r (k₁ + 1),
        eVariationOn f (g.gridInterval r (k₁ + 1) j) ≠ ⊤ := by
      have heq_sub : m - (m - (k₁ + 1)) = k₁ + 1 := by omega
      exact h_transport heq_sub (hdown (m - (k₁ + 1)) (by omega))
    have hk0_all : ∀ j ∈ g.thetaSet r k₁, eVariationOn f (g.gridInterval r k₁ j) ≠ ⊤ := by
      intro j hj
      obtain ⟨i', hi', hdom_eq⟩ := g.exists_gridDomain_succ_eq_gridInterval r k₁ hj
      have hD_sub_B : g.gridDomain r (k₁ + 1) i' ⊆ g.basicSet r (k₁ + 1) :=
        g.gridDomain_subset_basicSet r (k₁ + 1) hi'
      have hS_dom : ∀ x ∈ g.gridDomain r (k₁ + 1) i',
          s_r ≤ |g.S (g.gridOwner r (k₁ + 1) i') x| := fun x hx ↦
        hs_r_le _ (g.gridOwner_mem_scc r (k₁ + 1) _) x
          ⟨g.gridDomain_subset_domainInterval r (k₁ + 1) _ hx, hD_sub_B hx⟩
      have hD_bv := g.boundedVariationOn_gridDomain_of_gridInterval r (k₁ + 1) i'
        hs_r_pos hS_dom (hk1_all i' hi')
      rwa [hdom_eq] at hD_bv
    exact g.boundedVariationOn_Icc_of_forall_thetaSet r k₁ hab hJ hk0_all hvar
  intro m i hi
  let m' := max m (k₁ + 1)
  obtain ⟨i', hi', hsub⟩ := g.exists_mem_thetaSet_subset_of_le r (le_max_left m (k₁ + 1)) hi
  have htop := h_above m' (by omega : k₁ < m') i' hi'
  exact top_unique (htop ▸ eVariationOn.mono f hsub)

/-- **Lemma `lem:var-infty`** (literal positivity corollary, `L1579`). -/
theorem eVariationOn_gridInterval_eq_top_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount) (k₁ : ℕ)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.basicSet r (k₁ + 1), 0 < g.S n x)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ g.basicSet r (k₁ + 1))
    (hvar : eVariationOn g.toRFIFData.rfifFun (Icc a b) = ⊤) :
    ∀ (m : ℕ) (i : Fin (g.gridCount r m)), i ∈ g.thetaSet r m →
      eVariationOn g.toRFIFData.rfifFun (g.gridInterval r m i) = ⊤ :=
  g.eVariationOn_gridInterval_eq_top_of_ne_zero r k₁ (fun n hn x hx ↦ (hS n hn x hx).ne')
    hab hJ hvar

end InfiniteVariation

section LowerBoxDimProof

private lemma one_le_lowerBoxDim_graph_basicSet_one (g : GenAffineRFIF) (r : Fin g.sccCount) :
    1 ≤ Metric.lowerBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r 1)) := by
  let n := g.sccElem r ⟨0, g.sccCard_pos r⟩
  have hsub : g.subinterval n ⊆ g.basicSet r 1 := by
    rw [basicSet_one]; exact subset_biUnion_of_mem (g.sccElem_mem_scc r _)
  exact (one_le_lowerBoxDim_graph g.toRFIFData.rfifFun (g.x_castSucc_lt_succ n)).trans
    (Metric.lowerBoxDim_mono (graph_mono _ hsub))

private lemma lowerBoxDim_graph_basicSet_one_ge_of_tau (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) (hIrr : (g.restrictedLowerMatrix r m).IsIrreducible)
    (hvar_all : ∀ i ∈ g.thetaSet r m,
      eVariationOn g.toRFIFData.rfifFun (g.gridInterval r m i) = ⊤)
    {τ : ℝ} (hτ1 : 1 < τ) (hτ_lt : τ < Matrix.perronRoot (g.restrictedLowerMatrix r m)) :
    ENNReal.ofReal (1 + Real.log τ / Real.log (g.period r)) ≤
      Metric.lowerBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r 1)) := by
  classical
  let f := g.toRFIFData.rfifFun
  let Θ := ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))
  have hΘ_ne : Nonempty Θ :=
    ⟨⟨(g.thetaSet_nonempty r m).choose, (g.thetaSet_nonempty r m).choose_spec⟩⟩
  let M := g.restrictedLowerMatrix r m
  let ρm := Matrix.perronRoot M
  obtain ⟨_, v, hv_pos, hv_eig⟩ := perronFrobenius_irreducible hIrr
  let v_min : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  have hv_min_pos : 0 < v_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hv_pos i
  let ξ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (g.errorVec r m)
  have hξ_max_nn : 0 ≤ ξ_max := le_trans (g.errorVec_nonneg r m hΘ_ne.some)
    (Finset.le_sup' (g.errorVec r m) (Finset.mem_univ hΘ_ne.some))
  have hρτ_pos : 0 < ρm - τ := sub_pos.mpr hτ_lt
  let c : ℝ := (ξ_max + 1) / ((ρm - τ) * v_min)
  have hc_pos : 0 < c := by positivity
  let w : Θ → ℝ := fun i ↦ c * v i
  have hw_pos : ∀ i : Θ, 0 < w i := fun i ↦ mul_pos hc_pos (hv_pos i)
  have hw_eig : M *ᵥ w = ρm • w := by
    have h1 : w = c • v := rfl
    rw [h1, Matrix.mulVec_smul, hv_eig, smul_comm]
  have hw_err : ∀ i : Θ, g.errorVec r m i ≤ (ρm - τ) * w i := fun i ↦ by
    have hvi : v_min ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
    have hξi : g.errorVec r m i ≤ ξ_max := Finset.le_sup' (g.errorVec r m) (Finset.mem_univ i)
    have hmul : (ρm - τ) * w i = (ξ_max + 1) * (v i / v_min) := by
      dsimp only [w, c]; field_simp [hρτ_pos.ne', hv_min_pos.ne']
    have hdiv : 1 ≤ v i / v_min := (one_le_div hv_min_pos).mpr hvi
    nlinarith
  have hp₀_ex : ∀ i : Θ, ∃ p_i : ℕ, ∀ p ≥ p_i, w i ≤ g.gridOscVec r m p i := fun i ↦ by
    have hI_top : eVariationOn f (Icc (g.gridLeft r m i.1) (g.gridRight r m i.1)) = ⊤ := by
      rw [← g.gridInterval_eq_Icc]; exact hvar_all i.1 i.2
    have htend := tendsto_oscSum_eq_eVariationOn (g.two_le_period r)
      (g.gridLeft_lt_gridRight r m i.1) (g.toRFIFData.continuousOn_rfifFun.mono
        (g.gridInterval_eq_Icc r m i.1 ▸ ((g.gridInterval_subset_subinterval r m i.1).trans
          (g.subinterval_subset_total _))))
    rw [hI_top] at htend
    obtain ⟨P, hP⟩ := eventually_atTop.mp
      ((tendsto_order.1 htend).1 (ENNReal.ofReal (w i)) ENNReal.ofReal_lt_top)
    refine ⟨P, fun p hp ↦ ?_⟩
    have hlt := hP p hp
    rw [gridOscVec_apply, gridOscSum_def]
    by_contra! hlt_os
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hlt_os.le)
  choose pfn hpfn using hp₀_ex
  let p₀ : ℕ := Finset.univ.sup pfn
  have hp₀_bd : ∀ i : Θ, w i ≤ g.gridOscVec r m p₀ i := fun i ↦
    hpfn i p₀ (Finset.le_sup (Finset.mem_univ i))
  have hpow_bd : ∀ (p : ℕ) (i : Θ), τ ^ p * w i ≤ g.gridOscVec r m (p₀ + p) i := fun p ↦ by
    induction p with
    | zero => intro i; simpa only [pow_zero, one_mul, add_zero] using hp₀_bd i
    | succ p ih =>
      intro i
      have hrec := g.restrictedLowerMatrix_mulVec_le_gridOscVec_succ r m (p₀ + p) i
      have hcomp := g.complementOscVec_nonneg r m (p₀ + p) i
      have hmul_le : (M *ᵥ (fun j ↦ τ ^ p * w j)) i ≤ (M *ᵥ g.gridOscVec r m (p₀ + p)) i :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (ih j)
            ((g.isEntrywiseNonneg_restrictedLowerMatrix r m).apply i j)
      have hmul_eq : (M *ᵥ (fun j ↦ τ ^ p * w j)) i = τ ^ p * (ρm * w i) := by
        have h1 : (fun j ↦ τ ^ p * w j) = τ ^ p • w := rfl
        rw [h1, Matrix.mulVec_smul, hw_eig, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hτp1 : 1 ≤ τ ^ p := one_le_pow₀ hτ1.le
      have hnonneg : 0 ≤ (τ ^ p - 1) * (ρm - τ) * w i :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hτp1) hρτ_pos.le) (hw_pos i).le
      have hmul_le' : τ ^ p * (ρm * w i) ≤
          (g.restrictedLowerMatrix r m *ᵥ g.gridOscVec r m (p₀ + p)) i := by
        rw [← hmul_eq]; exact hmul_le
      have hid : τ ^ (p + 1) * w i ≤ τ ^ p * (ρm * w i) - g.errorVec r m i := by
        have hdiff : τ ^ p * (ρm * w i) - g.errorVec r m i - τ ^ (p + 1) * w i =
            (τ ^ p - 1) * (ρm - τ) * w i + ((ρm - τ) * w i - g.errorVec r m i) := by
          rw [pow_succ]; ring
        linarith [hw_err i]
      rw [← add_assoc]
      linarith [hrec, hcomp, hmul_le', hid]
  let W : ℝ := ∑ i : Θ, w i
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
  have hTpos : (0 : ℝ) < (g.period r : ℝ) := by positivity [g.period_pos r]
  have hT1 : (1 : ℝ) < (g.period r : ℝ) := by exact_mod_cast g.two_le_period r
  have hlogT : 0 < Real.log (g.period r : ℝ) := Real.log_pos hT1
  have hlogτ : 0 < Real.log τ := Real.log_pos hτ1
  let L : ℝ := Real.log τ / Real.log (g.period r)
  have hL_nn : 0 ≤ L := div_nonneg hlogτ.le hlogT.le
  let g_lo : ℕ → ℝ := fun q ↦
    (((q - p₀ : ℕ) : ℝ) * Real.log τ + Real.log W) / ((q : ℝ) * Real.log (g.period r))
  have hg_lo_le : ∀ᶠ q in atTop,
      ENNReal.ofReal (g_lo q) ≤ ENNReal.ofReal
        (Real.log ((∑ i : Θ, g.gridOscVec r m q i) + 1) / ((q : ℝ) * Real.log (g.period r))) := by
    filter_upwards [eventually_ge_atTop (max p₀ 1)] with q hq
    have hqp₀ : p₀ ≤ q := (le_max_left _ _).trans hq
    have hq1 : 1 ≤ q := (le_max_right _ _).trans hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hsum_ge : τ ^ (q - p₀) * W ≤ ∑ i : Θ, g.gridOscVec r m q i := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpow_bd (q - p₀) i
      rw [← Finset.mul_sum, Nat.add_sub_cancel' hqp₀] at hsum
      exact hsum
    have hpow_pos : 0 < τ ^ (q - p₀) * W := mul_pos (pow_pos (zero_lt_one.trans hτ1) _) hW_pos
    have hlog_le : ((q - p₀ : ℕ) : ℝ) * Real.log τ + Real.log W ≤
        Real.log ((∑ i : Θ, g.gridOscVec r m q i) + 1) := by
      calc ((q - p₀ : ℕ) : ℝ) * Real.log τ + Real.log W
          = Real.log (τ ^ (q - p₀) * W) := by
            rw [Real.log_mul (pow_pos (zero_lt_one.trans hτ1) _).ne' hW_pos.ne', Real.log_pow]
        _ ≤ Real.log ((∑ i : Θ, g.gridOscVec r m q i) + 1) :=
            Real.log_le_log hpow_pos (by linarith)
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hlog_le (mul_pos hq_pos hlogT).le)
  have hg_lo_tend : Tendsto (fun q ↦ ENNReal.ofReal (g_lo q)) atTop (𝓝 (ENNReal.ofReal L)) := by
    have hsub_div : Tendsto (fun q : ℕ ↦ ((q - p₀ : ℕ) : ℝ) / (q : ℝ)) atTop (𝓝 1) := by
      have hev : ∀ᶠ q in atTop, ((q - p₀ : ℕ) : ℝ) / (q : ℝ) = 1 - (p₀ : ℝ) / (q : ℝ) := by
        filter_upwards [eventually_ge_atTop (max p₀ 1)] with q hq
        rw [Nat.cast_sub ((le_max_left _ _).trans hq)]
        field_simp [(Nat.cast_pos.mpr ((le_max_right _ _).trans hq)).ne']
      have hdiv_tend : Tendsto (fun q : ℕ ↦ (p₀ : ℝ) / (q : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact (tendsto_congr' hev).mpr
        (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_tend)
    have hlogW_tend : Tendsto (fun q : ℕ ↦ Real.log W / ((q : ℝ) * Real.log (g.period r)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const hlogT tendsto_natCast_atTop_atTop)
    have hreal_tend : Tendsto g_lo atTop (𝓝 L) := by
      have hrewrite : g_lo = fun q : ℕ ↦
          (((q - p₀ : ℕ) : ℝ) / (q : ℝ)) * (Real.log τ / Real.log (g.period r)) +
            Real.log W / ((q : ℝ) * Real.log (g.period r)) := by
        ext q; dsimp only [g_lo]; ring
      rw [hrewrite]
      simpa only [one_mul, add_zero] using (hsub_div.mul_const L).add hlogW_tend
    exact (ENNReal.continuous_ofReal.tendsto L).comp hreal_tend
  have hlim_le : ENNReal.ofReal L ≤ liminf (fun q : ℕ ↦ ENNReal.ofReal
      (Real.log ((∑ i : Θ, g.gridOscVec r m q i) + 1) / ((q : ℝ) * Real.log (g.period r))))
      atTop := by
    rw [← hg_lo_tend.liminf_eq]
    exact liminf_le_liminf hg_lo_le
  have hbasic_m : ENNReal.ofReal (1 + L) ≤
      Metric.lowerBoxDim (graph f (g.basicSet r (m + 1))) := by
    rw [g.lowerBoxDim_graph_basicSet_eq r m, ← ENNReal.ofReal_one,
      ENNReal.ofReal_add zero_le_one hL_nn, ENNReal.ofReal_one]
    exact add_le_add le_rfl hlim_le
  exact hbasic_m.trans (Metric.lowerBoxDim_mono
    (graph_mono f (g.basicSet_antitone r (by omega : 1 ≤ m + 1))))

/-- **Theorem `thm:box-low-con-1`** (sharp nonvanishing form, `L1628-L1682`):
if $S_n(x) \ne 0$ on $D_n \cap B_{r, k_1 + 1}$ for all $n \in \Lambda_r$ and there exists
$E \in \mathcal{B}_{r, k_1 + 1}$ with $\mathrm{Var}(f, E) = \infty$, then
$\underline{\dim}_B(\Gamma f|_{B_{r, 1}}) \ge 1 + \log(\overline{\rho}_r) / \log(T_r)$. -/
theorem le_lowerBoxDim_graph_basicSet_one_of_ne_zero (g : GenAffineRFIF) (r : Fin g.sccCount)
    (k₁ : ℕ)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.basicSet r (k₁ + 1), g.S n x ≠ 0)
    {E : Set ℝ} (hE : E ∈ g.basicIntervalSet r (k₁ + 1))
    (hvar : eVariationOn g.toRFIFData.rfifFun E = ⊤) :
    ENNReal.ofReal (1 + Real.log (g.upperRho r) / Real.log (g.period r)) ≤
      Metric.lowerBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r 1)) := by
  have hT1 : (1 : ℝ) < (g.period r : ℝ) := by exact_mod_cast g.two_le_period r
  have hlogT : 0 < Real.log (g.period r : ℝ) := Real.log_pos hT1
  by_cases hρ_le1 : g.upperRho r ≤ 1
  · have hlog_le : Real.log (g.upperRho r) ≤ 0 := by
      rcases eq_or_lt_of_le (g.upperRho_nonneg r) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le hρ_le1
    have hdim_le : 1 + Real.log (g.upperRho r) / Real.log (g.period r) ≤ 1 := by
      linarith [div_nonpos_of_nonpos_of_nonneg hlog_le hlogT.le]
    exact (ENNReal.ofReal_le_ofReal hdim_le).trans
      (by simpa only [ENNReal.ofReal_one] using g.one_le_lowerBoxDim_graph_basicSet_one r)
  · rw [not_le] at hρ_le1
    obtain ⟨i₀, rfl⟩ := g.exists_gridInterval_of_mem_basicIntervalSet r k₁ hE
    have hvar_all := g.eVariationOn_gridInterval_eq_top_of_ne_zero r k₁ hS
      (g.gridLeft_lt_gridRight r k₁ i₀)
      (g.gridInterval_eq_Icc r k₁ i₀ ▸ g.subset_basicSet_of_mem_basicIntervalSet r (k₁ + 1) _ hE)
      (g.gridInterval_eq_Icc r k₁ i₀ ▸ hvar)
    have hS_lim : ∀ n ∈ g.toRFIFData.scc r,
        ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0 :=
      fun n hn x hx ↦ hS n hn x ⟨hx.1, g.limitBasicSet_subset_basicSet r (k₁ + 1) hx.2⟩
    obtain ⟨m₀, hm₀⟩ := g.isIrreducible_restrictedMatrix_eventually_of_ne_zero r hS_lim
    have htend := g.tendsto_perronRoot_restrictedLowerMatrix_of_ne_zero r hS_lim
    obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp ((tendsto_order.1 htend).1 1 hρ_le1)
    let m₂ := max m₀ m₁
    have hm_bd : ∀ m : ℕ, m₂ ≤ m →
        ENNReal.ofReal (1 + Real.log (Matrix.perronRoot (g.restrictedLowerMatrix r m)) /
          Real.log (g.period r)) ≤
          Metric.lowerBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r 1)) := fun m hm ↦ by
      have hIrr : (g.restrictedLowerMatrix r m).IsIrreducible :=
        (hm₀ m ((le_max_left _ _).trans hm)).1
      have hρm1 : 1 < Matrix.perronRoot (g.restrictedLowerMatrix r m) :=
        hm₁ m ((le_max_right _ _).trans hm)
      let τ : ℕ → ℝ := fun n ↦
        Matrix.perronRoot (g.restrictedLowerMatrix r m) -
          (Matrix.perronRoot (g.restrictedLowerMatrix r m) - 1) / ((n : ℝ) + 2)
      have hτ_tend : Tendsto τ atTop (𝓝 (Matrix.perronRoot (g.restrictedLowerMatrix r m))) := by
        have h0 : Tendsto (fun n : ℕ ↦
            (Matrix.perronRoot (g.restrictedLowerMatrix r m) - 1) / ((n : ℝ) + 2))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [τ, sub_zero] using tendsto_const_nhds.sub h0
      have hdim_tend : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (1 + Real.log (τ n) / Real.log (g.period r))) atTop
          (𝓝 (ENNReal.ofReal (1 + Real.log (Matrix.perronRoot (g.restrictedLowerMatrix r m)) /
            Real.log (g.period r)))) := by
        have h1 := ((Real.continuousAt_log (zero_lt_one.trans hρm1).ne').tendsto.comp
          hτ_tend).div_const (Real.log (g.period r))
        exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add h1)
      refine le_of_tendsto_of_tendsto' hdim_tend tendsto_const_nhds fun n ↦ ?_
      have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_lt : (Matrix.perronRoot (g.restrictedLowerMatrix r m) - 1) / ((n : ℝ) + 2) <
          Matrix.perronRoot (g.restrictedLowerMatrix r m) - 1 :=
        div_lt_self (sub_pos.mpr hρm1) hn2
      have hdiv_pos : 0 < (Matrix.perronRoot (g.restrictedLowerMatrix r m) - 1) / ((n : ℝ) + 2) :=
        div_pos (sub_pos.mpr hρm1) (by positivity)
      exact g.lowerBoxDim_graph_basicSet_one_ge_of_tau r m hIrr (hvar_all m)
        (by dsimp [τ]; linarith) (by dsimp [τ]; linarith)
    have hlim_bd : Tendsto (fun m : ℕ ↦
        ENNReal.ofReal (1 + Real.log (Matrix.perronRoot (g.restrictedLowerMatrix r (m + m₂))) /
          Real.log (g.period r))) atTop
        (𝓝 (ENNReal.ofReal (1 + Real.log (g.upperRho r) / Real.log (g.period r)))) := by
      have htend_shift : Tendsto (fun m : ℕ ↦
          Matrix.perronRoot (g.restrictedLowerMatrix r (m + m₂))) atTop (𝓝 (g.upperRho r)) :=
        htend.comp (tendsto_add_atTop_nat m₂)
      have h1 := ((Real.continuousAt_log (zero_lt_one.trans hρ_le1).ne').tendsto.comp
        htend_shift).div_const (Real.log (g.period r))
      exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add h1)
    exact le_of_tendsto_of_tendsto' hlim_bd tendsto_const_nhds fun m ↦ hm_bd (m + m₂) (by omega)

/-- **Theorem `thm:box-low-con-1`** (literal positivity corollary, `L1628`). -/
theorem le_lowerBoxDim_graph_basicSet_one_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount)
    (k₁ : ℕ)
    (hS : ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.basicSet r (k₁ + 1), 0 < g.S n x)
    {E : Set ℝ} (hE : E ∈ g.basicIntervalSet r (k₁ + 1))
    (hvar : eVariationOn g.toRFIFData.rfifFun E = ⊤) :
    ENNReal.ofReal (1 + Real.log (g.upperRho r) / Real.log (g.period r)) ≤
      Metric.lowerBoxDim (graph g.toRFIFData.rfifFun (g.basicSet r 1)) :=
  g.le_lowerBoxDim_graph_basicSet_one_of_ne_zero r k₁ (fun n hn x hx ↦ (hS n hn x hx).ne') hE
    hvar

end LowerBoxDimProof

end GenAffineRFIF

end Papers.arxiv_2510_02754
