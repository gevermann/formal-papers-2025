module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Information Theory for
   Expectation Measures", arXiv:2501.17554 (v1), https://arxiv.org/abs/2501.17554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17554.InfoDivergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Equality with Mathlib's `klDiv` and Measure Decomposition (Proposition 3)

Formalizes the remaining Section 2 results from Peter Harremoës,
*Information Theory for Expectation Measures* (`arXiv:2501.17554v1`):

* `infoDiv_eq_klDiv`: for finite measures `μ` and `ν`, `infoDiv μ ν` equals Mathlib's
  `InformationTheory.klDiv μ ν`.
* `infoDiv_eq_iSup_restrict_of_monotone`: monotone exhaustion of `infoDiv μ ν`.
* `prop_decomp`: Proposition 3 (`prop:Decomp`) — decomposition into a `σ`-finite support `B`
  and an equality region `Bᶜ`, with Radon–Nikodym density `ρ` and integral divergence formulas.
* `infoDiv_eq_lintegral_klFun_of_sigmaFinite`, `infoDiv_eq_lintegral_klFun_of_ac`,
  `infoDiv_toReal_eq_integral_klFun`, `infoDiv_withDensity_of_sigmaFinite`, and
  `infoDiv_eq_add_of_disjoint`: integral and additivity formulas for `σ`-finite measures.
-/

public section

open MeasureTheory InformationTheory Real Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17554

section AnalyticBounds

private lemma monotoneOn_klFun_Ici_one : MonotoneOn klFun (Ici (1 : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) continuous_klFun.continuousOn ?_ ?_
  · intro x hx; rw [interior_Ici] at hx
    exact (hasDerivAt_klFun (by linarith [mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Ici] at hx; rw [deriv_klFun]
    exact Real.log_nonneg (mem_Ioi.mp hx).le

private lemma klFun_mul_le_of_one_le {δ u : ℝ} (hδ : 0 < δ) (hu : 1 ≤ u) :
    klFun ((1 + δ) * u) ≤ (1 + δ) * klFun u + (1 + δ) * δ * u := by
  have hu0 : 0 < u := by linarith
  have h1δ : 0 < 1 + δ := by linarith
  have hlog : Real.log (1 + δ) ≤ δ := by linarith [Real.log_le_sub_one_of_pos h1δ]
  have hmul : (1 + δ) * u * Real.log (1 + δ) ≤ (1 + δ) * u * δ :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  rw [klFun_apply, klFun_apply, Real.log_mul h1δ.ne' hu0.ne']; nlinarith

private lemma pairwise_disjoint_halfOpen {α : Type*} {n : ℕ} (r : α → ℝ≥0∞)
    {c : ℕ → ℝ} (hc : Monotone c) :
    Pairwise (Disjoint on fun i : Fin n ↦
      {x | ENNReal.ofReal (c i) ≤ r x ∧ r x < ENNReal.ofReal (c ((i : ℕ) + 1))}) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · exact absurd (hxi.2.trans_le (ENNReal.ofReal_le_ofReal (hc h))) (not_lt.mpr hxj.1)
  · exact absurd (hxj.2.trans_le (ENNReal.ofReal_le_ofReal (hc h))) (not_lt.mpr hxi.1)

private lemma toReal_mem_Icc_of_halfOpen {r : ℝ≥0∞} {a b : ℝ}
    (h : ENNReal.ofReal a ≤ r ∧ r < ENNReal.ofReal b) : r < ⊤ ∧ r.toReal ∈ Icc a b := by
  have hlt : r < ⊤ := h.2.trans ENNReal.ofReal_lt_top
  refine ⟨hlt, (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp h.1, by_contra fun hgt ↦ ?_⟩
  have h2 := h.2; rw [← ENNReal.ofReal_toReal hlt.ne] at h2
  exact absurd (ENNReal.ofReal_le_ofReal (not_le.mp hgt).le) (not_le.mpr h2)

private lemma geom_interval_split {ε : ℝ} (hε : 0 < ε) :
    ∀ (J : ℕ) {y : ℝ}, 1 ≤ y → y < (1 + ε) ^ J →
      ∃ j : Fin J, (1 + ε) ^ (j : ℕ) ≤ y ∧ y < (1 + ε) ^ ((j : ℕ) + 1)
  | 0, _, hy1, hy0 => by simp only [pow_zero] at hy0; linarith
  | J' + 1, y, hy1, hyS => by
    by_cases hlt : y < (1 + ε) ^ J'
    · obtain ⟨j, hj1, hj2⟩ := geom_interval_split hε J' hy1 hlt
      exact ⟨⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, hj1, hj2⟩
    · push Not at hlt; exact ⟨⟨J', Nat.lt_succ_self J'⟩, hlt, hyS⟩

private lemma setLIntegral_klFun_le_of_Icc {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {s : Set α} (hs : MeasurableSet s) {a b C D ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hbound : ∀ x ∈ s, μ.rnDeriv ν x < ⊤ ∧ (μ.rnDeriv ν x).toReal ∈ Icc a b)
    (hkl : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, klFun u ≤ C * klFun v + D * v + ε) :
    ∫⁻ x in s, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν ≤
      ENNReal.ofReal C * pointKL (μ s) (ν s) + ENNReal.ofReal D * μ s +
        ENNReal.ofReal ε * ν s := by
  by_cases hν0 : ν s = 0
  · simp [Measure.restrict_eq_zero.mpr hν0]
  have hνtop : ν s ≠ ⊤ := measure_ne_top ν s
  have hμtop : μ s ≠ ⊤ := measure_ne_top μ s
  have hνpos : 0 < (ν s).toReal := ENNReal.toReal_pos hν0 hνtop
  have hμ_int : μ s = ∫⁻ x in s, μ.rnDeriv ν x ∂ν := (Measure.setLIntegral_rnDeriv' hμν hs).symm
  have hlo : ENNReal.ofReal a * ν s ≤ μ s := by
    rw [← setLIntegral_const s (ENNReal.ofReal a), hμ_int]
    exact setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_of_le_toReal (hbound x hx).2.1
  have hhi : μ s ≤ ENNReal.ofReal b * ν s := by
    rw [hμ_int, ← setLIntegral_const s (ENNReal.ofReal b)]
    exact setLIntegral_mono' hs fun x hx ↦ (ENNReal.ofReal_toReal (hbound x hx).1.ne) ▸
      ENNReal.ofReal_le_ofReal (hbound x hx).2.2
  have ha_le : a ≤ (μ s).toReal / (ν s).toReal := by
    rw [le_div_iff₀ hνpos]
    have h := ENNReal.toReal_mono hμtop hlo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at h
  have hb_le : (μ s).toReal / (ν s).toReal ≤ b := by
    rw [div_le_iff₀ hνpos]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hνtop) hhi
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha.trans hab)] at h
  set m : ℝ := (μ s).toReal / (ν s).toReal
  have hm_nn : 0 ≤ m := ha.trans ha_le
  have hp : ENNReal.ofReal (C * klFun m) * ν s = ENNReal.ofReal C * pointKL (μ s) (ν s) := by
    rw [ENNReal.ofReal_mul hC, mul_assoc, pointKL_of_finite hν0 hνtop hμtop,
      mul_comm (ν s).toReal (klFun m), ENNReal.ofReal_mul (klFun_nonneg hm_nn),
      ENNReal.ofReal_toReal hνtop]
  have hd : ENNReal.ofReal (D * m) * ν s = ENNReal.ofReal D * μ s := by
    rw [ENNReal.ofReal_mul hD, mul_assoc, ← ENNReal.ofReal_toReal hνtop,
      ← ENNReal.ofReal_mul hm_nn, div_mul_cancel₀ _ hνpos.ne', ENNReal.ofReal_toReal hμtop]
  calc ∫⁻ x in s, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν
      ≤ ENNReal.ofReal (C * klFun m + D * m + ε) * ν s :=
        (setLIntegral_mono' hs fun x hx ↦
          ENNReal.ofReal_le_ofReal (hkl _ (hbound x hx).2 _ ⟨ha_le, hb_le⟩)).trans_eq
          (setLIntegral_const _ _)
    _ = (ENNReal.ofReal (C * klFun m) + ENNReal.ofReal (D * m) + ENNReal.ofReal ε) * ν s := by
        rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hC (klFun_nonneg hm_nn))
            (mul_nonneg hD hm_nn)) hε,
          ENNReal.ofReal_add (mul_nonneg hC (klFun_nonneg hm_nn)) (mul_nonneg hD hm_nn)]
    _ = ENNReal.ofReal C * pointKL (μ s) (ν s) + ENNReal.ofReal D * μ s +
          ENNReal.ofReal ε * ν s := by rw [← hp, ← hd]; ring

end AnalyticBounds

section InfoDivEqKlDiv

private lemma klDiv_map_le_sum_partition {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {n : ℕ} {E : Fin n → Set α} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Disjoint on E)) (hE_cov : ⋃ i, E i = Set.univ) :
    ∑ i : Fin n, pointKL (μ (E i)) (ν (E i)) ≤ klDiv μ ν := by
  classical
  by_cases hn : n = 0
  · subst hn; simp
  by_cases h_ac : ∀ i : Fin n, ν (E i) = 0 → μ (E i) = 0
  · let g : α → Fin n := fun x ↦ (Set.mem_iUnion.mp (hE_cov ▸ Set.mem_univ x)).choose
    have hg_pre : ∀ i : Fin n, g ⁻¹' {i} = E i := fun i ↦ by
      ext x; have hx : x ∈ E (g x) := (Set.mem_iUnion.mp (hE_cov ▸ Set.mem_univ x)).choose_spec
      exact ⟨fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hx, fun hxi ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (hE_disj hne) hx hxi⟩
    have hpre_s : ∀ s : Set (Fin n),
        g ⁻¹' s = ⋃ i ∈ Finset.univ.filter (· ∈ s), E i := fun s ↦ by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_prop]
      exact ⟨fun h ↦ ⟨g x, h, (hg_pre (g x)).subset rfl⟩,
        fun ⟨i, his, hxi⟩ ↦ ((hg_pre i).symm.subset hxi) ▸ his⟩
    have hg_meas : Measurable g := fun s _ ↦ by
      rw [hpre_s s]; exact Finset.measurableSet_biUnion _ fun i _ ↦ hE_meas i
    have hmap_ac : μ.map g ≪ ν.map g := Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ by
      rw [Measure.map_apply hg_meas hs, hpre_s s,
        measure_biUnion_finset (fun i _ j _ hij ↦ hE_disj hij) (fun i _ ↦ hE_meas i)]
        at hνs ⊢
      exact Finset.sum_eq_zero fun i hi ↦ h_ac i ((Finset.sum_eq_zero_iff.mp hνs) i hi)
    let f : Fin n → ℝ≥0∞ := fun i ↦ μ (E i) / ν (E i)
    have hwd : (ν.map g).withDensity f = μ.map g := by
      ext s _
      have hs_eq : s = ⋃ i ∈ Finset.univ.filter (· ∈ s), ({i} : Set (Fin n)) := by ext i; simp
      rw [hs_eq,
        measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
          (fun _ _ ↦ .of_discrete),
        measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
          (fun _ _ ↦ .of_discrete)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [withDensity_apply _ .of_discrete, lintegral_singleton,
        Measure.map_apply hg_meas .of_discrete, Measure.map_apply hg_meas .of_discrete, hg_pre i]
      by_cases hνi : ν (E i) = 0
      · simp [hνi, h_ac i hνi]
      · simp [f, ENNReal.div_mul_cancel hνi (measure_ne_top ν (E i))]
    have hrn : (μ.map g).rnDeriv (ν.map g) =ᵐ[ν.map g] f :=
      hwd ▸ Measure.rnDeriv_withDensity (ν.map g) Measurable.of_discrete
    have hcon : (fun i ↦ ENNReal.ofReal (klFun ((μ.map g).rnDeriv (ν.map g) i).toReal))
        =ᵐ[ν.map g] fun i ↦ ENNReal.ofReal (klFun (f i).toReal) :=
      hrn.mono fun i hi ↦ congrArg (fun t ↦ ENNReal.ofReal (klFun t.toReal)) hi
    have hkl_map : klDiv (μ.map g) (ν.map g) = ∑ i : Fin n, pointKL (μ (E i)) (ν (E i)) := by
      rw [klDiv_eq_lintegral_klFun_of_ac hmap_ac, lintegral_congr_ae hcon, lintegral_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.map_apply hg_meas .of_discrete, hg_pre i]
      by_cases hνi : ν (E i) = 0
      · simp [hνi, h_ac i hνi]
      · have hνt : ν (E i) ≠ ⊤ := measure_ne_top ν (E i)
        have hft : (f i).toReal = (μ (E i)).toReal / (ν (E i)).toReal := ENNReal.toReal_div _ _
        rw [pointKL_of_finite hνi hνt (measure_ne_top μ (E i)),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hνt,
          mul_comm (ν (E i)), hft]
    exact hkl_map ▸ klDiv_map_le μ ν hg_meas
  · push Not at h_ac; obtain ⟨_, hνi, hμi⟩ := h_ac
    rw [klDiv_of_not_ac (fun h ↦ hμi (h hνi))]; exact le_top

private lemma lintegral_klFun_le_infoDiv_of_ac {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν ≤ infoDiv μ ν := by
  by_cases htop : infoDiv μ ν = ⊤
  · simp [htop]
  set r := μ.rnDeriv ν
  have hr_meas : Measurable r := Measure.measurable_rnDeriv μ ν
  have huc : UniformContinuousOn klFun (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_klFun.continuousOn
  have h_eps_delta : ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal (klFun (r x).toReal) ∂ν ≤
        ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) * infoDiv μ ν +
          ENNReal.ofReal (1 / ((k : ℝ) + 1)) * ν Set.univ +
          ENNReal.ofReal ((1 + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1))) * μ Set.univ := by
    intro k; set ε : ℝ := 1 / ((k : ℝ) + 1); have hε : 0 < ε := by positivity
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    set M : ℕ := N + 1; have hM_pos : (0 : ℝ) < M := by positivity
    have hM_inv : 1 / (M : ℝ) < η := by simpa [M, Nat.cast_add, Nat.cast_one] using hN
    let cA : ℕ → ℝ := fun i ↦ (i : ℝ) / M
    let A : Fin M → Set α := fun i ↦
      {x | ENNReal.ofReal (cA i) ≤ r x ∧ r x < ENNReal.ofReal (cA ((i : ℕ) + 1))}
    have hA_meas : ∀ i : Fin M, MeasurableSet (A i) := fun i ↦
      (hr_meas measurableSet_Ici).inter (hr_meas measurableSet_Iio)
    have hA_disj : Pairwise (Disjoint on A) := pairwise_disjoint_halfOpen r fun a b hab ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hM_pos.le
    have hA_bound : ∀ i : Fin M, ∫⁻ x in A i, ENNReal.ofReal (klFun (r x).toReal) ∂ν ≤
        pointKL (μ (A i)) (ν (A i)) + ENNReal.ofReal ε * ν (A i) := fun i ↦ by
      have ha : 0 ≤ cA i := by positivity
      have hab : cA i ≤ cA ((i : ℕ) + 1) := div_le_div_of_nonneg_right (by simp) hM_pos.le
      have h_sub : Icc (cA i) (cA ((i : ℕ) + 1)) ⊆ Icc 0 1 := fun u hu ↦
        ⟨ha.trans hu.1, hu.2.trans (by
          dsimp [cA]; rw [div_le_one hM_pos]; exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩
      have h_kl : ∀ u ∈ Icc (cA i) (cA ((i : ℕ) + 1)),
          ∀ v ∈ Icc (cA i) (cA ((i : ℕ) + 1)), klFun u ≤ 1 * klFun v + 0 * v + ε := by
        intro u hu v hv
        have hgap : cA ((i : ℕ) + 1) - cA i = 1 / (M : ℝ) := by dsimp [cA]; push_cast; ring
        have hdist : dist u v < η := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hu.1, hv.2, hgap, hM_inv], by linarith [hu.2, hv.1, hgap, hM_inv]⟩
        have h_abs := hη_uc u (h_sub hu) v (h_sub hv) hdist
        rw [Real.dist_eq, abs_lt] at h_abs; linarith
      simpa using setLIntegral_klFun_le_of_Icc hμν (hA_meas i) ha hab zero_le_one
        le_rfl hε.le (fun x hx ↦ toReal_mem_Icc_of_halfOpen hx) h_kl
    have hA_union : (⋃ i : Fin M, A i) = {x | r x < 1} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A, cA]
      refine ⟨fun ⟨i, _, hi⟩ ↦ hi.trans_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        ((div_le_one hM_pos).mpr (by exact_mod_cast i.isLt))), fun hx1 ↦ ?_⟩
      have hlt_top : r x < ⊤ := hx1.trans ENNReal.one_lt_top
      have hrx_lt : (r x).toReal < 1 := by_contra fun hle ↦ absurd (lt_of_lt_of_le hx1
        (ENNReal.ofReal_one ▸ ENNReal.ofReal_toReal hlt_top.ne ▸
          ENNReal.ofReal_le_ofReal (not_lt.mp hle))) (lt_irrefl _)
      have hk_lt : Nat.floor ((r x).toReal * M) < M :=
        (Nat.floor_lt (mul_nonneg ENNReal.toReal_nonneg hM_pos.le)).mpr (by nlinarith)
      refine ⟨⟨Nat.floor ((r x).toReal * M), hk_lt⟩, ?_, ?_⟩
      · rw [ENNReal.ofReal_le_iff_le_toReal hlt_top.ne, div_le_iff₀ hM_pos]
        exact Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg hM_pos.le)
      · nth_rw 1 [← ENNReal.ofReal_toReal hlt_top.ne]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ((lt_div_iff₀ hM_pos).mpr ?_)
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((r x).toReal * M)
    let cB : ℕ → ℝ := fun j ↦ (1 + ε) ^ j
    let B : ℕ → Set α := fun j ↦
      {x | ENNReal.ofReal (cB j) ≤ r x ∧ r x < ENNReal.ofReal (cB (j + 1))}
    have hB_meas : ∀ j : ℕ, MeasurableSet (B j) := fun j ↦
      (hr_meas measurableSet_Ici).inter (hr_meas measurableSet_Iio)
    have hB_ge_one : ∀ j : ℕ, ∀ x ∈ B j, 1 ≤ r x := fun j x hx ↦
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))).trans hx.1
    have hB_bound : ∀ j : ℕ, ∫⁻ x in B j, ENNReal.ofReal (klFun (r x).toReal) ∂ν ≤
        ENNReal.ofReal (1 + ε) * pointKL (μ (B j)) (ν (B j)) +
          ENNReal.ofReal ((1 + ε) * ε) * μ (B j) := fun j ↦ by
      have ha : 1 ≤ cB j := one_le_pow₀ (by linarith)
      have hab : cB j ≤ cB (j + 1) := by
        dsimp [cB]; rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith)
      have h_kl : ∀ u ∈ Icc (cB j) (cB (j + 1)), ∀ v ∈ Icc (cB j) (cB (j + 1)),
          klFun u ≤ (1 + ε) * klFun v + ((1 + ε) * ε) * v + 0 := fun u hu v hv ↦ by
        have huv : u ≤ (1 + ε) * v := hu.2.trans (by
          dsimp [cB]; rw [pow_succ']; exact mul_le_mul_of_nonneg_left hv.1 (by linarith))
        have h1v : 1 ≤ (1 + ε) * v := by nlinarith [ha.trans hv.1, hε]
        have hmono := monotoneOn_klFun_Ici_one (ha.trans hu.1) h1v huv
        linarith [klFun_mul_le_of_one_le hε (ha.trans hv.1)]
      simpa using setLIntegral_klFun_le_of_Icc hμν (hB_meas j) (by linarith) hab
        (by linarith) (by positivity) le_rfl (fun x hx ↦ toReal_mem_Icc_of_halfOpen hx) h_kl
    let U : ℕ → Set α := fun J ↦ (⋃ i : Fin M, A i) ∪ (⋃ j : Fin J, B j.1)
    have hJ_bound : ∀ J : ℕ, ∫⁻ x in U J, ENNReal.ofReal (klFun (r x).toReal) ∂ν ≤
        ENNReal.ofReal (1 + ε) * infoDiv μ ν + ENNReal.ofReal ε * ν Set.univ +
          ENNReal.ofReal ((1 + ε) * ε) * μ Set.univ := fun J ↦ by
      let BJ : Fin J → Set α := fun j ↦ B j.1
      have hBJ_meas : ∀ j : Fin J, MeasurableSet (BJ j) := fun j ↦ hB_meas j.1
      have hB_disj : Pairwise (Disjoint on BJ) :=
        pairwise_disjoint_halfOpen r fun a b hab ↦ pow_le_pow_right₀ (by linarith) hab
      have hEall_disj :
          ((Finset.univ : Finset (Fin M ⊕ Fin J)) : Set (Fin M ⊕ Fin J)).PairwiseDisjoint
            (Sum.elim A BJ) := by
        rintro (i₁ | j₁) _ (i₂ | j₂) _ hne
        · exact hA_disj (fun h ↦ hne (congrArg Sum.inl h))
        · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ absurd ((hA_union.subset
            (Set.mem_iUnion.mpr ⟨i₁, hx1⟩)).trans_le (hB_ge_one j₂ x hx2)) (lt_irrefl _)
        · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ absurd ((hA_union.subset
            (Set.mem_iUnion.mpr ⟨i₂, hx2⟩)).trans_le (hB_ge_one j₁ x hx1)) (lt_irrefl _)
        · exact hB_disj (fun h ↦ hne (congrArg Sum.inr h))
      have h_sum_pkl : (∑ i : Fin M, pointKL (μ (A i)) (ν (A i))) +
            ∑ j : Fin J, pointKL (μ (BJ j)) (ν (BJ j)) ≤ infoDiv μ ν := by
        simpa [Fintype.sum_sum_type] using sum_pointKL_le_infoDiv Finset.univ
          (fun m _ ↦ Sum.rec hA_meas hBJ_meas m) hEall_disj μ ν
      have h_union_le : ∫⁻ x in U J, ENNReal.ofReal (klFun (r x).toReal) ∂ν ≤
            (∑ i : Fin M, ∫⁻ x in A i, ENNReal.ofReal (klFun (r x).toReal) ∂ν) +
              ∑ j : Fin J, ∫⁻ x in BJ j, ENNReal.ofReal (klFun (r x).toReal) ∂ν :=
        (lintegral_union_le _ _ _).trans_eq (by rw [lintegral_iUnion hA_meas hA_disj,
          lintegral_iUnion hBJ_meas hB_disj, tsum_fintype, tsum_fintype])
      have h_sum_A_ν : ∑ i : Fin M, ν (A i) ≤ ν Set.univ :=
        (measure_biUnion_finset (fun _ _ _ _ h ↦ hA_disj h) (fun i _ ↦ hA_meas i)).symm.trans_le
          (measure_mono (Set.subset_univ _))
      have h_sum_B_μ : ∑ j : Fin J, μ (BJ j) ≤ μ Set.univ :=
        (measure_biUnion_finset (fun _ _ _ _ h ↦ hB_disj h) (fun j _ ↦ hBJ_meas j)).symm.trans_le
          (measure_mono (Set.subset_univ _))
      have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ε) :=
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
      calc ∫⁻ x in U J, ENNReal.ofReal (klFun (r x).toReal) ∂ν
          ≤ (∑ i : Fin M, (pointKL (μ (A i)) (ν (A i)) + ENNReal.ofReal ε * ν (A i))) +
              ∑ j : Fin J, (ENNReal.ofReal (1 + ε) * pointKL (μ (BJ j)) (ν (BJ j)) +
                ENNReal.ofReal ((1 + ε) * ε) * μ (BJ j)) :=
            h_union_le.trans (add_le_add (Finset.sum_le_sum fun i _ ↦ hA_bound i)
              (Finset.sum_le_sum fun j _ ↦ hB_bound j.1))
        _ = (1 * ∑ i : Fin M, pointKL (μ (A i)) (ν (A i)) +
              ENNReal.ofReal (1 + ε) * ∑ j : Fin J, pointKL (μ (BJ j)) (ν (BJ j))) +
              ENNReal.ofReal ε * ∑ i : Fin M, ν (A i) +
              ENNReal.ofReal ((1 + ε) * ε) * ∑ j : Fin J, μ (BJ j) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, one_mul]; ring
        _ ≤ ENNReal.ofReal (1 + ε) * ((∑ i : Fin M, pointKL (μ (A i)) (ν (A i))) +
              ∑ j : Fin J, pointKL (μ (BJ j)) (ν (BJ j))) +
              ENNReal.ofReal ε * ν Set.univ + ENNReal.ofReal ((1 + ε) * ε) * μ Set.univ := by
            rw [mul_add]; gcongr
        _ ≤ ENNReal.ofReal (1 + ε) * infoDiv μ ν + ENNReal.ofReal ε * ν Set.univ +
              ENNReal.ofReal ((1 + ε) * ε) * μ Set.univ := by gcongr
    have h_union_lt_top : (⋃ J : ℕ, U J) = {x | r x < ⊤} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, U]
      refine ⟨fun ⟨J, hx⟩ ↦ hx.elim (fun hxA ↦ (hA_union.subset (Set.mem_iUnion.mpr hxA)).trans
        ENNReal.one_lt_top) fun ⟨_, hj⟩ ↦ hj.2.trans ENNReal.ofReal_lt_top, fun hx ↦ ?_⟩
      rcases lt_or_ge (r x) 1 with hx1 | hx1
      · exact ⟨0, Or.inl (Set.mem_iUnion.mp (hA_union.symm.subset hx1))⟩
      · have hrx_ge : 1 ≤ (r x).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (ENNReal.ofReal_one ▸ hx1)
        obtain ⟨J, hJ⟩ :=
          ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + ε)).eventually
            (eventually_gt_atTop (r x).toReal)).exists
        obtain ⟨j, hj1, hj2⟩ := geom_interval_split hε J hrx_ge hJ
        refine ⟨J, Or.inr ⟨j, (ENNReal.ofReal_le_iff_le_toReal hx.ne).mpr hj1, ?_⟩⟩
        nth_rw 1 [← ENNReal.ofReal_toReal hx.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hj2
    have h_eq_lt : ∫⁻ x, ENNReal.ofReal (klFun (r x).toReal) ∂ν =
        ∫⁻ x in {x | r x < ⊤}, ENNReal.ofReal (klFun (r x).toReal) ∂ν := by
      rw [← lintegral_indicator (measurableSet_lt hr_meas measurable_const)]
      exact lintegral_congr_ae (Measure.rnDeriv_lt_top μ ν |>.mono fun x hx ↦
        (Set.indicator_of_mem (show x ∈ {x | r x < ⊤} from hx)
          (fun x ↦ ENNReal.ofReal (klFun (r x).toReal))).symm)
    have hU_mono : Monotone U := fun _ _ hJ _ hy ↦ hy.elim Or.inl fun hyB ↦
      let ⟨j, hj⟩ := Set.mem_iUnion.mp hyB
      Or.inr (Set.mem_iUnion.mpr ⟨⟨j.1, j.2.trans_le hJ⟩, hj⟩)
    rw [h_eq_lt, ← h_union_lt_top, setLIntegral_iUnion_of_directed _ hU_mono.directed_le]
    exact iSup_le hJ_bound
  have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1))) atTop (𝓝 1) :=
    ENNReal.ofReal_one ▸ (ENNReal.continuous_ofReal.tendsto 1).comp
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add ht0)
  have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp ht0
  have h3 : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((1 + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp (by
      simpa only [add_zero, mul_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add ht0).mul ht0)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (by
    simpa only [one_mul, zero_mul, add_zero] using
      ((ENNReal.Tendsto.mul_const h1 (Or.inr htop)).add
        (ENNReal.Tendsto.mul_const h2 (Or.inr (measure_ne_top ν _)))).add
        (ENNReal.Tendsto.mul_const h3 (Or.inr (measure_ne_top μ _))))
    (Eventually.of_forall h_eps_delta)

theorem infoDiv_eq_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    infoDiv μ ν = klDiv μ ν := by
  refine le_antisymm ?_ ?_
  · rw [infoDiv_eq_iSup_partition]
    exact iSup₂_le fun _ _ ↦ iSup₂_le fun hm hd ↦ iSup_le fun hc ↦
      klDiv_map_le_sum_partition μ ν hm hd hc
  · by_cases hμν : μ ≪ ν
    · rw [klDiv_eq_lintegral_klFun_of_ac hμν]; exact lintegral_klFun_le_infoDiv_of_ac μ ν hμν
    · exact (by_contra fun hne ↦ hμν (infoDiv_absolutelyContinuous_of_ne_top hne) :
        infoDiv μ ν = ⊤) ▸ le_top

end InfoDivEqKlDiv

section MonotoneExhaustion

private lemma tendsto_pointKL_of_monotone {u v : ℕ → ℝ≥0∞} (hu : Monotone u) (hv : Monotone v)
    {U V : ℝ≥0∞} (hu_t : Tendsto u atTop (𝓝 U)) (hv_t : Tendsto v atTop (𝓝 V))
    (hne : pointKL U V ≠ 0) :
    Tendsto (fun n ↦ pointKL (u n) (v n)) atTop (𝓝 (pointKL U V)) := by
  have hu_le : ∀ n, u n ≤ U := fun n ↦
    le_of_tendsto_of_tendsto tendsto_const_nhds hu_t (eventually_atTop.mpr ⟨n, fun _ hk ↦ hu hk⟩)
  have hv_le : ∀ n, v n ≤ V := fun n ↦
    le_of_tendsto_of_tendsto tendsto_const_nhds hv_t (eventually_atTop.mpr ⟨n, fun _ hk ↦ hv hk⟩)
  by_cases hVtop : V = ⊤
  · subst hVtop; have hUtop : U ≠ ⊤ := fun h ↦ by simp [h] at hne
    rw [pointKL_top_right hUtop, ENNReal.tendsto_nhds_top_iff_nnreal]; intro M
    have hK : 4 * U + 3 * (M : ℝ≥0∞) < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) (Ne.lt_top hUtop),
       ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top⟩
    filter_upwards [hv_t.eventually (Ioi_mem_nhds hK)] with n hn
    have h2 : 3 * (M : ℝ≥0∞) < 3 * pointKL (u n) (v n) :=
      (ENNReal.add_lt_add_iff_left (ENNReal.mul_ne_top (by norm_num) hUtop)).mp
        (lt_of_lt_of_le hn ((right_le_four_mul_add_three_mul_pointKL (u n) (v n)).trans
          (add_le_add (by gcongr; exact hu_le n) le_rfl)))
    exact by_contra fun hle ↦ absurd (mul_le_mul_right (not_lt.mp hle) 3) (not_le.mpr h2)
  · by_cases hUtop : U = ⊤
    · subst hUtop; rw [pointKL_top_left hVtop, ENNReal.tendsto_nhds_top_iff_nnreal]; intro M
      have hK : 9 * V + (M : ℝ≥0∞) < ⊤ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) (Ne.lt_top hVtop), ENNReal.coe_lt_top⟩
      filter_upwards [hu_t.eventually (Ioi_mem_nhds hK)] with n hn
      exact (ENNReal.add_lt_add_iff_left (ENNReal.mul_ne_top (by norm_num) hVtop)).mp
        (lt_of_lt_of_le hn ((le_nine_mul_add_pointKL (u n) (v n)).trans
          (add_le_add (by gcongr; exact hv_le n) le_rfl)))
    · have hun_top : ∀ n, u n ≠ ⊤ := fun n ↦ (lt_of_le_of_lt (hu_le n) (Ne.lt_top hUtop)).ne
      have hvn_top : ∀ n, v n ≠ ⊤ := fun n ↦ (lt_of_le_of_lt (hv_le n) (Ne.lt_top hVtop)).ne
      by_cases hV0 : V = 0
      · subst hV0; have hU0 : U ≠ 0 := fun h ↦ by simp [h] at hne
        rw [pointKL_zero_right hU0]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_t.eventually (Ioi_mem_nhds (pos_iff_ne_zero.mpr hU0))] with n hn
        rw [le_zero_iff.mp (hv_le n), pointKL_zero_right hn.ne']
      · have hVpos : 0 < V.toReal := ENNReal.toReal_pos hV0 hVtop
        have hreal : Tendsto (fun n ↦ ENNReal.ofReal ((v n).toReal *
            klFun ((u n).toReal / (v n).toReal))) atTop
            (𝓝 (ENNReal.ofReal (V.toReal * klFun (U.toReal / V.toReal)))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((ENNReal.tendsto_toReal hVtop).comp hv_t).mul
              (continuous_klFun.continuousAt.tendsto.comp
                (((ENNReal.tendsto_toReal hUtop).comp hu_t).div
                  ((ENNReal.tendsto_toReal hVtop).comp hv_t) hVpos.ne')))
        rw [pointKL_of_finite hV0 hVtop hUtop]; refine hreal.congr' ?_
        filter_upwards [hv_t.eventually (Ioi_mem_nhds (pos_iff_ne_zero.mpr hV0))] with n hvn0
        exact (pointKL_of_finite hvn0.ne' (hvn_top n) (hun_top n)).symm

theorem infoDiv_eq_iSup_restrict_of_monotone {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) {S : ℕ → Set α} (hS_meas : ∀ n, MeasurableSet (S n))
    (hS_mono : Monotone S) (hS_cov : ⋃ n, S n = Set.univ) :
    infoDiv μ ν = ⨆ n, infoDiv (μ.restrict (S n)) (ν.restrict (S n)) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ infoDiv_restrict_le μ ν (hS_meas n))
  rw [infoDiv_eq_iSup_partition]
  refine iSup₂_le fun k E ↦ iSup₂_le fun hEm hEd ↦ iSup_le fun _ ↦ ?_
  let u : Fin k → ℕ → ℝ≥0∞ := fun i n ↦ (μ.restrict (S n)) (E i)
  let v : Fin k → ℕ → ℝ≥0∞ := fun i n ↦ (ν.restrict (S n)) (E i)
  let L : Fin k → ℕ → ℝ≥0∞ := fun i n ↦
    if pointKL (μ (E i)) (ν (E i)) = 0 then 0 else pointKL (u i n) (v i n)
  have hL_tend : ∀ i : Fin k, Tendsto (L i) atTop (𝓝 (pointKL (μ (E i)) (ν (E i)))) := fun i ↦ by
    by_cases h0 : pointKL (μ (E i)) (ν (E i)) = 0
    · simp [L, h0]
    · have hmono (ρ : Measure α) : Monotone (fun n ↦ (ρ.restrict (S n)) (E i)) := fun _ _ h ↦ by
        simp only [Measure.restrict_apply (hEm i)]
        exact measure_mono (Set.inter_subset_inter_right _ (hS_mono h))
      have htend (ρ : Measure α) :
          Tendsto (fun n ↦ (ρ.restrict (S n)) (E i)) atTop (𝓝 (ρ (E i))) := by
        have h := tendsto_measure_iUnion_atTop (μ := ρ) (s := fun n ↦ E i ∩ S n)
          fun _ _ h ↦ Set.inter_subset_inter_right _ (hS_mono h)
        rw [← Set.inter_iUnion, hS_cov, Set.inter_univ] at h
        exact h.congr fun n ↦ (Measure.restrict_apply (hEm i)).symm
      simpa only [L, h0, ↓reduceIte] using
        tendsto_pointKL_of_monotone (hmono μ) (hmono ν) (htend μ) (htend ν) h0
  have hbound : ∀ n, ∑ i : Fin k, L i n ≤ ⨆ m, infoDiv (μ.restrict (S m)) (ν.restrict (S m)) :=
    fun n ↦ (Finset.sum_le_sum fun i _ ↦ show L i n ≤ pointKL (u i n) (v i n) by
        dsimp [L]; split_ifs <;> simp).trans
      ((sum_pointKL_le_infoDiv Finset.univ (fun i _ ↦ hEm i) (fun _ _ _ _ h ↦ hEd h) _ _).trans
        (le_iSup (fun m ↦ infoDiv (μ.restrict (S m)) (ν.restrict (S m))) n))
  exact le_of_tendsto_of_tendsto (tendsto_finsetSum Finset.univ fun i _ ↦ hL_tend i)
    tendsto_const_nhds (Eventually.of_forall hbound)

end MonotoneExhaustion

section PropDecomp

@[instance_reducible]
private def seqSigma {α : Type*} (m₀ : ℕ → MeasurableSpace α) : ℕ → MeasurableSpace α
  | 0 => m₀ 0
  | n + 1 => seqSigma m₀ n ⊔ m₀ (n + 1)

private lemma seqSigma_le {α : Type*} {mα : MeasurableSpace α} {m₀ : ℕ → MeasurableSpace α}
    (hm₀ : ∀ n, m₀ n ≤ mα) : ∀ n, seqSigma m₀ n ≤ mα
  | 0 => hm₀ 0
  | n + 1 => sup_le (seqSigma_le hm₀ n) (hm₀ (n + 1))

private lemma seqSigma_finite {α : Type*} {m₀ : ℕ → MeasurableSpace α}
    (hm₀ : ∀ n, Finite {s : Set α // @MeasurableSet α (m₀ n) s}) :
    ∀ n, Finite {s : Set α // @MeasurableSet α (seqSigma m₀ n) s}
  | 0 => hm₀ 0
  | n + 1 => @finite_measurableSet_sup α (seqSigma m₀ n) (m₀ (n + 1))
      (seqSigma_finite hm₀ n) (hm₀ (n + 1))

private lemma seqSigma_mono {α : Type*} (m₀ : ℕ → MeasurableSpace α) : Monotone (seqSigma m₀) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

private lemma le_seqSigma {α : Type*} (m₀ : ℕ → MeasurableSpace α) :
    ∀ n, m₀ n ≤ seqSigma m₀ n
  | 0 => le_rfl
  | _ + 1 => le_sup_right

private lemma infoDiv_restrict_eq_setLIntegral {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {T : Set α} (hμT : μ T < ⊤) (hνT : ν T < ⊤)
    (h_ac : μ.restrict T ≪ ν.restrict T) {ρ : α → ℝ≥0∞} (hρ : Measurable ρ)
    (hwd : μ.restrict T = (ν.restrict T).withDensity ρ) :
    infoDiv (μ.restrict T) (ν.restrict T) =
      ∫⁻ x in T, ENNReal.ofReal (klFun (ρ x).toReal) ∂ν := by
  let _ : IsFiniteMeasure (μ.restrict T) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let _ : IsFiniteMeasure (ν.restrict T) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hrn : (μ.restrict T).rnDeriv (ν.restrict T) =ᵐ[ν.restrict T] ρ :=
    hwd ▸ Measure.rnDeriv_withDensity (ν.restrict T) hρ
  rw [infoDiv_eq_klDiv, klDiv_eq_lintegral_klFun_of_ac h_ac]
  exact lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp; rw [hx])

theorem prop_decomp {α : Type*} [mα : MeasurableSpace α]
    {μ ν : Measure α} (hfin : infoDiv μ ν ≠ ⊤) :
    ∃ B : Set α, MeasurableSet B ∧
      SigmaFinite (μ.restrict B) ∧ SigmaFinite (ν.restrict B) ∧
      μ.restrict Bᶜ = ν.restrict Bᶜ ∧
      ∃ ρ : α → ℝ≥0∞, Measurable ρ ∧ μ = ν.withDensity ρ ∧
        Integrable (fun x ↦ klFun (ρ x).toReal) ν ∧
        infoDiv μ ν = ∫⁻ x, ENNReal.ofReal (klFun (ρ x).toReal) ∂ν ∧
        (infoDiv μ ν).toReal = ∫ x, klFun (ρ x).toReal ∂ν := by
  classical
  by_cases hzero : infoDiv μ ν = 0
  · obtain rfl : μ = ν := infoDiv_eq_zero_iff.mp hzero
    refine ⟨∅, MeasurableSet.empty, ?_, ?_, rfl, fun _ ↦ 1, measurable_const, by simp,
      by simp [klFun_one], by simp [klFun_one], by simp [klFun_one]⟩ <;>
      · rw [Measure.restrict_empty]; infer_instance
  have hrpos : 0 < (infoDiv μ ν).toReal := ENNReal.toReal_pos hzero hfin
  let t : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((infoDiv μ ν).toReal * ((n : ℝ) / (n + 1)))
  have ht_lt : ∀ n : ℕ, t n < infoDiv μ ν := fun n ↦ by
    conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr (mul_lt_of_lt_one_right hrpos
      ((div_lt_one (by positivity)).mpr (by linarith)))
  have ht_tend : Tendsto t atTop (𝓝 (infoDiv μ ν)) := by
    have hfrac : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1)) atTop (𝓝 1) := by
      rw [show (fun n : ℕ ↦ (n : ℝ) / (n + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) from
        funext fun n ↦ by field_simp; ring]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (by simpa using tendsto_const_nhds.mul hfrac)
  have hex : ∀ n : ℕ, ∃ m₀ : MeasurableSpace α, ∃ _ : m₀ ≤ mα,
      ∃ h : Finite {s : Set α // @MeasurableSet α m₀ s}, t n < @finSigmaDiv α mα m₀ h μ ν :=
    fun n ↦ by
      have hlt := ht_lt n; rw [infoDiv_def] at hlt
      obtain ⟨m₀, h1⟩ := lt_iSup_iff.mp hlt; obtain ⟨hm₀, h2⟩ := lt_iSup_iff.mp h1
      obtain ⟨hfin₀, hdiv⟩ := lt_iSup_iff.mp h2; exact ⟨m₀, hm₀, hfin₀, hdiv⟩
  let m₀ : ℕ → MeasurableSpace α := fun n ↦ (hex n).choose
  have hm₀_le : ∀ n, m₀ n ≤ mα := fun n ↦ (hex n).choose_spec.choose
  have hm₀_fin : ∀ n, Finite {s : Set α // @MeasurableSet α (m₀ n) s} :=
    fun n ↦ (hex n).choose_spec.choose_spec.choose
  have hm₀_lt : ∀ n, t n < @finSigmaDiv α mα (m₀ n) (hm₀_fin n) μ ν :=
    fun n ↦ (hex n).choose_spec.choose_spec.choose_spec
  let m : ℕ → MeasurableSpace α := seqSigma m₀
  have hm_le : ∀ n, m n ≤ mα := seqSigma_le hm₀_le
  have hm_fin : ∀ n, Finite {s : Set α // @MeasurableSet α (m n) s} := seqSigma_finite hm₀_fin
  have hm_mono : Monotone m := seqSigma_mono m₀
  have hm_tend : Tendsto (fun n ↦ @finSigmaDiv α mα (m n) (hm_fin n) μ ν)
      atTop (𝓝 (infoDiv μ ν)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_tend tendsto_const_nhds
      (Eventually.of_forall fun n ↦ (hm₀_lt n).le.trans (@finSigmaDiv_le_of_le α mα (m₀ n)
        (m n) (le_seqSigma m₀ n) (hm_le n) (hm₀_fin n) (hm_fin n) μ ν))
      (Eventually.of_forall fun n ↦ @finSigmaDiv_le_infoDiv α mα (m n) (hm_le n) (hm_fin n) μ ν)
  let F : ℕ → Finset (Set α) :=
    fun n ↦ (@finite_range_subSigmaAtom α (m n) (hm_fin n)).toFinset
  let U : ℕ → Set α := fun n ↦ ⋃ A ∈ (F n).filter (fun A ↦ μ A = ⊤), A
  have hF_meas : ∀ n, ∀ A ∈ F n, MeasurableSet A := fun n A hA ↦
    let ⟨x, hx⟩ := (Set.Finite.mem_toFinset _).mp hA
    hx ▸ hm_le n _ (measurableSet_subSigmaAtom (m n) x)
  have hF_disj : ∀ n, (F n : Set (Set α)).PairwiseDisjoint id := fun n A hA B hB hne ↦ by
    obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).mp hA
    obtain ⟨y, rfl⟩ := (Set.Finite.mem_toFinset _).mp hB
    exact (subSigmaAtom_eq_or_disjoint (m n) x y).resolve_left hne
  have hU_meas : ∀ n, MeasurableSet (U n) := fun n ↦
    Finset.measurableSet_biUnion _ fun A hA ↦ hF_meas n A (Finset.mem_filter.mp hA).1
  have hA_top_iff : ∀ n, ∀ A ∈ F n, μ A = ⊤ ↔ ν A = ⊤ := fun n A hA ↦ by
    have hne : pointKL (μ A) (ν A) ≠ ⊤ := ne_top_of_le_ne_top hfin <|
      (Finset.single_le_sum (f := fun A' ↦ pointKL (μ A') (ν A')) (fun _ _ ↦ bot_le) hA).trans
        ((@finSigmaDiv_def α mα (m n) (hm_fin n) μ ν).symm.trans_le
          (@finSigmaDiv_le_infoDiv α mα (m n) (hm_le n) (hm_fin n) μ ν))
    exact ⟨fun h ↦ by_contra fun hn ↦ hne (h ▸ pointKL_top_left hn),
      fun h ↦ by_contra fun hm ↦ hne (h ▸ pointKL_top_right hm)⟩
  have hmem_atom : ∀ n (x : α) (A : Set α), A ∈ F n → x ∈ A → A = subSigmaAtom (m n) x :=
    fun n x A hA hxA ↦ by
      obtain ⟨y, rfl⟩ := (Set.Finite.mem_toFinset _).mp hA
      exact (subSigmaAtom_eq_or_disjoint (m n) y x).resolve_right
        fun hdisj ↦ Set.disjoint_left.mp hdisj hxA (mem_subSigmaAtom_self (m n) x)
  have hU_mem_iff : ∀ n x, x ∈ U n ↔ μ (subSigmaAtom (m n) x) = ⊤ := fun n x ↦ by
    simp only [U, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun ⟨A, ⟨hA, htop⟩, hxA⟩ ↦ hmem_atom n x A hA hxA ▸ htop, fun htop ↦
      ⟨subSigmaAtom (m n) x, ⟨(Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩, htop⟩,
        mem_subSigmaAtom_self (m n) x⟩⟩
  have hU_compl_eq : ∀ n, (U n)ᶜ = ⋃ A ∈ (F n).filter (fun A ↦ μ A ≠ ⊤), A := fun n ↦ by
    ext x; simp only [Set.mem_compl_iff, hU_mem_iff n x, Set.mem_iUnion, Finset.mem_filter,
      exists_prop]
    exact ⟨fun hne ↦ ⟨subSigmaAtom (m n) x,
        ⟨(Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩, hne⟩, mem_subSigmaAtom_self (m n) x⟩,
      fun ⟨A, ⟨hA, hne⟩, hxA⟩ ↦ hmem_atom n x A hA hxA ▸ hne⟩
  have hμ_compl_lt : ∀ n, μ (U n)ᶜ < ⊤ := fun n ↦ hU_compl_eq n ▸
    (measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun A hA ↦ (Finset.mem_filter.mp hA).2.lt_top)
  have hν_compl_lt : ∀ n, ν (U n)ᶜ < ⊤ := fun n ↦ hU_compl_eq n ▸
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun A hA ↦
      Ne.lt_top (mt (hA_top_iff n A (Finset.mem_filter.mp hA).1).mpr
        (Finset.mem_filter.mp hA).2))
  have hU_anti : Antitone U := antitone_nat_of_succ_le fun n x hx ↦ by
    rw [hU_mem_iff] at hx ⊢
    exact top_le_iff.mp (hx ▸ measure_mono fun z hz ↦ (mem_subSigmaAtom_iff (m n) x z).mpr
      fun s hxs ↦ (mem_subSigmaAtom_iff (m (n + 1)) x z).mp hz
        ⟨s.1, hm_mono (Nat.le_succ n) _ s.2⟩ hxs)
  have hfin_le_compl : ∀ n, @finSigmaDiv α mα (m n) (hm_fin n) μ ν ≤
      infoDiv (μ.restrict (U n)ᶜ) (ν.restrict (U n)ᶜ) := fun n ↦ by
    rw [@finSigmaDiv_def α mα (m n) (hm_fin n) μ ν,
      ← Finset.sum_filter_add_sum_filter_not (F n) (fun A ↦ μ A = ⊤)]
    have h0 : ∑ A ∈ (F n).filter (fun A ↦ μ A = ⊤), pointKL (μ A) (ν A) = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by
        obtain ⟨hAF, ht⟩ := Finset.mem_filter.mp hA
        rw [ht, (hA_top_iff n A hAF).mp ht, pointKL_top_top]
    have hcon : ∑ A ∈ (F n).filter (fun A ↦ ¬μ A = ⊤), pointKL (μ A) (ν A) =
        ∑ A ∈ (F n).filter (fun A ↦ ¬μ A = ⊤),
          pointKL ((μ.restrict (U n)ᶜ) A) ((ν.restrict (U n)ᶜ) A) :=
      Finset.sum_congr rfl fun A hA ↦ by
        have hmA : MeasurableSet A := hF_meas n A (Finset.mem_filter.mp hA).1
        rw [Measure.restrict_apply hmA, Measure.restrict_apply hmA,
          Set.inter_eq_left.mpr fun _ hx ↦ (hU_compl_eq n).symm ▸ Set.mem_biUnion hA hx]
    rw [h0, zero_add, hcon]
    exact sum_pointKL_le_infoDiv _ (fun A hA ↦ hF_meas n A (Finset.mem_filter.mp hA).1)
      ((hF_disj n).subset (Finset.filter_subset _ _)) _ _
  have hcompl_tend : Tendsto (fun n ↦ infoDiv (μ.restrict (U n)ᶜ) (ν.restrict (U n)ᶜ))
      atTop (𝓝 (infoDiv μ ν)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hm_tend tendsto_const_nhds
      (Eventually.of_forall hfin_le_compl)
      (Eventually.of_forall fun n ↦ infoDiv_restrict_le μ ν (hU_meas n).compl)
  have hU_tend : Tendsto (fun n ↦ infoDiv (μ.restrict (U n)) (ν.restrict (U n))) atTop (𝓝 0) := by
    have hle_top : ∀ n, infoDiv (μ.restrict (U n)) (ν.restrict (U n)) ≠ ⊤ ∧
        infoDiv (μ.restrict (U n)ᶜ) (ν.restrict (U n)ᶜ) ≠ ⊤ := fun n ↦
      ⟨ne_top_of_le_ne_top hfin (infoDiv_restrict_le μ ν (hU_meas n)),
       ne_top_of_le_ne_top hfin (infoDiv_restrict_le μ ν (hU_meas n).compl)⟩
    have hsub : (fun n ↦ (infoDiv (μ.restrict (U n)) (ν.restrict (U n))).toReal) = fun n ↦
        (infoDiv μ ν).toReal - (infoDiv (μ.restrict (U n)ᶜ) (ν.restrict (U n)ᶜ)).toReal :=
      funext fun n ↦ by
        have h := congrArg ENNReal.toReal (infoDiv_eq_add_restrict_compl μ ν (hU_meas n)).symm
        rw [ENNReal.toReal_add (hle_top n).1 (hle_top n).2] at h; linarith
    rw [show (fun n ↦ infoDiv (μ.restrict (U n)) (ν.restrict (U n))) = fun n ↦
        ENNReal.ofReal ((infoDiv (μ.restrict (U n)) (ν.restrict (U n))).toReal) from
      funext fun n ↦ (ENNReal.ofReal_toReal (hle_top n).1).symm, ← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    rw [hsub]; simpa using (tendsto_const_nhds (x := (infoDiv μ ν).toReal)).sub
      ((ENNReal.tendsto_toReal hfin).comp hcompl_tend)
  let B : Set α := (⋂ n, U n)ᶜ
  have hB_meas : MeasurableSet B := (MeasurableSet.iInter hU_meas).compl
  have hB_eq : B = ⋃ n, (U n)ᶜ := by simp [B, Set.compl_iInter]
  have hσ_fin : ∀ (ρ : Measure α), (∀ n, ρ (U n)ᶜ < ⊤) → SigmaFinite (ρ.restrict B) :=
    fun ρ hρ_lt ↦ ⟨⟨{
      set := fun n ↦ Bᶜ ∪ (U n)ᶜ, set_mem := fun _ ↦ Set.mem_univ _
      spanning := by rw [← Set.union_iUnion, ← hB_eq, Set.compl_union_self]
      finite := fun n ↦ by
        rw [Measure.restrict_apply (hB_meas.compl.union (hU_meas n).compl),
          Set.union_inter_distrib_right, Set.compl_inter_self, Set.empty_union]
        exact (measure_mono Set.inter_subset_left).trans_lt (hρ_lt n) }⟩⟩
  have hσ_μ : SigmaFinite (μ.restrict B) := hσ_fin μ hμ_compl_lt
  have hσ_ν : SigmaFinite (ν.restrict B) := hσ_fin ν hν_compl_lt
  have hBc_eq : μ.restrict Bᶜ = ν.restrict Bᶜ := by
    rw [← infoDiv_eq_zero_iff]
    refine le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hU_tend
      (Eventually.of_forall fun n ↦ ?_))
    have hsub : Bᶜ ⊆ U n := (compl_compl (⋂ k, U k)).symm ▸ Set.iInter_subset U n
    have hle := infoDiv_restrict_le (μ.restrict (U n)) (ν.restrict (U n)) hB_meas.compl
    rwa [Measure.restrict_restrict hB_meas.compl, Measure.restrict_restrict hB_meas.compl,
      Set.inter_eq_left.mpr hsub] at hle
  have h_ac_B : μ.restrict B ≪ ν.restrict B := infoDiv_absolutelyContinuous_of_ne_top
    (ne_top_of_le_ne_top hfin (infoDiv_restrict_le μ ν hB_meas))
  let ρ : α → ℝ≥0∞ := fun x ↦ if x ∈ B then (μ.restrict B).rnDeriv (ν.restrict B) x else 1
  have hρ_meas : Measurable ρ :=
    Measurable.ite hB_meas (Measure.measurable_rnDeriv _ _) measurable_const
  have hwd : μ = ν.withDensity ρ := by
    have hwd_B : (ν.withDensity ρ).restrict B = μ.restrict B := by
      rw [restrict_withDensity hB_meas, withDensity_congr_ae (ae_restrict_of_forall_mem hB_meas
        fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h),
        Measure.withDensity_rnDeriv_eq _ _ h_ac_B]
    have hwd_Bc : (ν.withDensity ρ).restrict Bᶜ = μ.restrict Bᶜ := by
      have h1 : (fun _ : α ↦ (1 : ℝ≥0∞)) = 1 := rfl
      rw [restrict_withDensity hB_meas.compl, withDensity_congr_ae
        (ae_restrict_of_forall_mem hB_meas.compl fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h hx), h1, withDensity_one, hBc_eq]
    ext s hs
    rw [← measure_inter_add_sdiff s hB_meas,
      ← measure_inter_add_sdiff s hB_meas (μ := ν.withDensity ρ)]
    simp only [Set.sdiff_eq, ← Measure.restrict_apply hs, hwd_B, hwd_Bc]
  have h_n_eq : ∀ n, infoDiv (μ.restrict (U n)ᶜ) (ν.restrict (U n)ᶜ) =
      ∫⁻ x in (U n)ᶜ, ENNReal.ofReal (klFun (ρ x).toReal) ∂ν := fun n ↦
    infoDiv_restrict_eq_setLIntegral (hμ_compl_lt n) (hν_compl_lt n)
      (infoDiv_absolutelyContinuous_of_ne_top
        (ne_top_of_le_ne_top hfin (infoDiv_restrict_le μ ν (hU_meas n).compl)))
      hρ_meas (by rw [hwd, restrict_withDensity (hU_meas n).compl])
  have h_div_B : infoDiv μ ν = ∫⁻ x in B, ENNReal.ofReal (klFun (ρ x).toReal) ∂ν := by
    have ht : Tendsto (fun n ↦ ∫⁻ x in (U n)ᶜ, ENNReal.ofReal (klFun (ρ x).toReal) ∂ν) atTop
        (𝓝 (∫⁻ x in B, ENNReal.ofReal (klFun (ρ x).toReal) ∂ν)) := by
      rw [hB_eq, setLIntegral_iUnion_of_directed _
        (Monotone.directed_le fun _ _ hab ↦ Set.compl_subset_compl.mpr (hU_anti hab))]
      exact tendsto_atTop_iSup fun _ _ hab ↦
        lintegral_mono_set (Set.compl_subset_compl.mpr (hU_anti hab))
    exact tendsto_nhds_unique hcompl_tend (ht.congr fun n ↦ (h_n_eq n).symm)
  have h_eq_all : infoDiv μ ν = ∫⁻ x, ENNReal.ofReal (klFun (ρ x).toReal) ∂ν := by
    have hcon : Set.EqOn (fun x ↦ ENNReal.ofReal (klFun (ρ x).toReal)) (fun _ ↦ 0) Bᶜ :=
      fun x hx ↦ by simp [ρ, show x ∉ B from hx, klFun_one]
    rw [← lintegral_add_compl _ hB_meas, setLIntegral_congr_fun hB_meas.compl hcon,
      lintegral_zero, add_zero, h_div_B]
  have hint : Integrable (fun x ↦ klFun (ρ x).toReal) ν :=
    (lintegral_ofReal_ne_top_iff_integrable (f := fun x ↦ klFun (ρ x).toReal)
      (continuous_klFun.measurable.comp hρ_meas.ennreal_toReal).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)).mp (h_eq_all ▸ hfin)
  have htoReal : (infoDiv μ ν).toReal = ∫ x, klFun (ρ x).toReal ∂ν := by
    have h_of : ENNReal.ofReal (∫ x, klFun (ρ x).toReal ∂ν) = infoDiv μ ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg), h_eq_all]
    rw [← h_of,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
  exact ⟨B, hB_meas, hσ_μ, hσ_ν, hBc_eq, ρ, hρ_meas, hwd, hint, h_eq_all, htoReal⟩

theorem infoDiv_eq_lintegral_klFun_of_sigmaFinite {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] [Decidable (μ ≪ ν)] :
    infoDiv μ ν =
      if μ ≪ ν then ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν else ⊤ := by
  by_cases hμν : μ ≪ ν
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hμν h]
    let S : ℕ → Set α := fun n ↦ spanningSets μ n ∩ spanningSets ν n
    have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
      (measurableSet_spanningSets μ n).inter (measurableSet_spanningSets ν n)
    have hS_mono : Monotone S := fun _ _ hab ↦
      Set.inter_subset_inter (monotone_spanningSets μ hab) (monotone_spanningSets ν hab)
    have hS_cov : ⋃ n, S n = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ, iff_true, S]
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ Set.mem_univ x)
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets ν).symm ▸ Set.mem_univ x)
      exact ⟨max n₁ n₂, monotone_spanningSets μ (le_max_left n₁ n₂) hn₁,
        monotone_spanningSets ν (le_max_right n₁ n₂) hn₂⟩
    have h_n : ∀ n, infoDiv (μ.restrict (S n)) (ν.restrict (S n)) =
        ∫⁻ x in S n, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν := fun n ↦
      infoDiv_restrict_eq_setLIntegral
        ((measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n))
        ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n))
        (hμν.restrict (S n)) (Measure.measurable_rnDeriv μ ν)
        (by rw [← restrict_withDensity (hS_meas n), Measure.withDensity_rnDeriv_eq μ ν hμν])
    rw [infoDiv_eq_iSup_restrict_of_monotone μ ν hS_meas hS_mono hS_cov]; simp_rw [h_n]
    rw [← setLIntegral_iUnion_of_directed _ hS_mono.directed_le, hS_cov, setLIntegral_univ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμν]
    exact by_contra fun hne ↦ hμν (infoDiv_absolutelyContinuous_of_ne_top hne)

theorem infoDiv_eq_lintegral_klFun_of_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    infoDiv μ ν = ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν := by
  classical
  simpa [hμν] using infoDiv_eq_lintegral_klFun_of_sigmaFinite μ ν

theorem infoDiv_toReal_eq_integral_klFun {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν) :
    (infoDiv μ ν).toReal = ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν := by
  rw [infoDiv_eq_lintegral_klFun_of_ac hμν,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]

theorem infoDiv_withDensity_of_sigmaFinite {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {f : α → ℝ≥0∞} (hf : Measurable f)
    (hftop : ∀ᵐ x ∂ν, f x ≠ ⊤) :
    infoDiv (ν.withDensity f) ν = ∫⁻ x, ENNReal.ofReal (klFun (f x).toReal) ∂ν := by
  have : SigmaFinite (ν.withDensity f) := SigmaFinite.withDensity_of_ne_top hftop
  rw [infoDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous ν f)]
  exact lintegral_congr_ae ((Measure.rnDeriv_withDensity ν hf).mono fun x hx ↦ by dsimp; rw [hx])

theorem infoDiv_eq_add_of_disjoint {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) {s t : Set α} (hs : MeasurableSet s) (_ : MeasurableSet t)
    (hst : Disjoint s t) :
    infoDiv (μ.restrict (s ∪ t)) (ν.restrict (s ∪ t)) =
      infoDiv (μ.restrict s) (ν.restrict s) + infoDiv (μ.restrict t) (ν.restrict t) := by
  have h1 : s ∩ (s ∪ t) = s := Set.inter_eq_left.mpr Set.subset_union_left
  have h2 : sᶜ ∩ (s ∪ t) = t := by
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union,
      Set.inter_eq_right.mpr hst.subset_compl_left]
  rw [infoDiv_eq_add_restrict_compl (μ.restrict (s ∪ t)) (ν.restrict (s ∪ t)) hs,
    Measure.restrict_restrict hs, Measure.restrict_restrict hs,
    Measure.restrict_restrict hs.compl, Measure.restrict_restrict hs.compl, h1, h2]

end PropDecomp

end Papers.arxiv_2501_17554
