module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.ImplosionTheorem
public import PaperLib.Probability.SkorokhodSpace.HalfLine

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Compactified State Space, Non-Accumulation of Jumps, and Càdlàg Joined Paths

First half of the Skorokhod-convergence formalization for Remark L483–486 of Pilipenko and
Tkachenko (`arXiv:2511.11076`):

* `CompactNat`: compactification `ℕ_0 ∪ {∞}` equipped with the metric
  `d(i, j) = |arctan(i) - arctan(j)|` (`compactNatDist`).
* `ae_altCtrwFamily_jumpTime_unbdd`: under recurrence (`¬ Summable (scaleStep p)`), jump epochs
  of every coordinate process `Y_m` diverge almost surely.
* `ctrwPath_isCadlag` and `joinedCtrwPath_isCadlag`: càdlàg property (`IsCadlag`) in
  `CompactNat` for `ctrwPath` and every joined trajectory `Z_n`.

## Main declarations

* `CompactNat`, `compactNat_dist_eq`, `compactNatDist_le_two_mul`.
* `ae_altCtrwFamily_jumpTime_unbdd`.
* `ctrwPath_isCadlag`, `joinedCtrwPath_isCadlag`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex`:
* Section 5.1, Remark L483–486: compactified state space `ℕ_0 ∪ {∞}` with metric
  `d(i, j) = |arctan(i) - arctan(j)|` and càdlàg paths `Z_n ∈ D([0, ∞), ℕ_0 ∪ {∞})`.

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Compactified State Space `ℕ_0 ∪ {∞}` with `|arctan i - arctan j|` -/

/-- One-point compactification `ℕ_0 ∪ {∞}` equipped with the metric
`d(i, j) = |arctan(i) - arctan(j)|` (Remark L483–486). -/
@[ext]
structure CompactNat where
  /-- Underlying state in `WithTop ℕ = ℕ_0 ∪ {∞}`. -/
  val : WithTop ℕ
  deriving DecidableEq

noncomputable instance : MetricSpace CompactNat :=
  MetricSpace.induced (fun x : CompactNat ↦ compactNatEmbed x.val)
    (fun a b hab ↦ CompactNat.ext ((compactNatDist_eq_zero_iff a.val b.val).mp (by
      dsimp only at hab; rw [compactNatDist_def, hab, sub_self, abs_zero])))
    inferInstance

instance : Inhabited CompactNat := ⟨⟨⊤⟩⟩

instance : Nontrivial CompactNat := ⟨⟨⟨0⟩, ⟨⊤⟩, by simp [CompactNat.ext_iff]⟩⟩

/-- The metric on `CompactNat` agrees with `compactNatDist`. -/
lemma compactNat_dist_eq (a b : CompactNat) : dist a b = compactNatDist a.val b.val := by
  rw [show dist a b = dist (compactNatEmbed a.val) (compactNatEmbed b.val) from rfl]
  rw [Real.dist_eq, compactNatDist_def]

/-- Upper bound on `compactNatDist x y` when `N ≤ x` and `N ≤ y` in `WithTop ℕ`. -/
lemma compactNatDist_le_two_mul {N : ℕ} {x y : WithTop ℕ}
    (hx : (N : WithTop ℕ) ≤ x) (hy : (N : WithTop ℕ) ≤ y) :
    compactNatDist x y ≤ 2 * (Real.pi / 2 - Real.arctan (N : ℝ)) := by
  have hbound : ∀ z : WithTop ℕ, (N : WithTop ℕ) ≤ z →
      compactNatDist z ⊤ ≤ Real.pi / 2 - Real.arctan (N : ℝ) := fun z hz ↦ by
    cases z with
    | top =>
      rw [compactNatDist_self]
      exact sub_nonneg.mpr (Real.arctan_lt_pi_div_two (N : ℝ)).le
    | coe m =>
      have hct : compactNatDist (WithTop.some m) ⊤ = Real.pi / 2 - Real.arctan (m : ℝ) := by
        simpa [WithTop.coe_natCast] using compactNatDist_coe_top m
      change compactNatDist (WithTop.some m) ⊤ ≤ _
      rw [hct]
      have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (WithTop.coe_le_coe.mp hz)
      linarith [Real.arctan_strictMono.monotone hNm]
  calc compactNatDist x y ≤ compactNatDist x ⊤ + compactNatDist ⊤ y :=
        compactNatDist_triangle x ⊤ y
    _ = compactNatDist x ⊤ + compactNatDist y ⊤ := by rw [compactNatDist_symm ⊤ y]
    _ ≤ (Real.pi / 2 - Real.arctan (N : ℝ)) + (Real.pi / 2 - Real.arctan (N : ℝ)) :=
        add_le_add (hbound x hx) (hbound y hy)
    _ = 2 * (Real.pi / 2 - Real.arctan (N : ℝ)) := by ring

/-! ### 2. Non-Accumulation of Jump Times Under Recurrence -/

private noncomputable def skVisitZeroStep : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, x => (hittingAfter (fun k u ↦ u k) {0} (skVisitZeroStep m x + 1) x).untopD 0

private lemma measurable_skVisitZeroStep : ∀ m : ℕ, Measurable (skVisitZeroStep m)
  | 0 => measurable_const
  | m + 1 => by
    have hhit_prod : Measurable fun q : ℕ × (ℕ → ℕ) ↦
        hittingAfter (fun k u ↦ u k) {0} q.1 q.2 :=
      measurable_from_prod_countable_right (α := ℕ) (β := ℕ → ℕ) fun n ↦
        (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := n)
          MeasurableSet.of_discrete).measurable'
    exact Measurable.of_discrete.comp
      (hhit_prod.comp (((measurable_skVisitZeroStep m).add_const 1).prodMk measurable_id))

private lemma skVisitZeroStep_strictMono (x : ℕ → ℕ)
    (hvis : ∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤) :
    StrictMono fun m : ℕ ↦ skVisitZeroStep (m + 1) x := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hdef : skVisitZeroStep (m + 1 + 1) x =
      (hittingAfter (fun k u ↦ u k) {0} (skVisitZeroStep (m + 1) x + 1) x).untopD 0 := rfl
  rw [hdef]
  cases h : hittingAfter (fun k u ↦ u k) {0} (skVisitZeroStep (m + 1) x + 1) x with
  | top => exact absurd h (hvis _)
  | coe k =>
    obtain ⟨j, ⟨hj1, hjk⟩, _⟩ :=
      (hittingAfter_le_iff (u := fun k (u : ℕ → ℕ) ↦ u k) (ω := x) (s := {0})
        (n := skVisitZeroStep (m + 1) x + 1) (i := k)).mp (by rw [h])
    simp only [WithTop.untopD_coe]; omega

private lemma ae_canonical_jumpTime_unbdd_of_not_summable
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (hsum : ¬Summable (scaleStep p)) (m : ℕ) :
    ∀ᵐ w ∂canonicalCtrwMeasure (Measure.dirac m) p μPlus μMinus,
      ∀ B : ℝ, ∃ K : ℕ, B < ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus K w := by
  classical
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  let κ := birthDeathKernel p
  let PX := markovChainLaw (Measure.dirac m) κ
  let Pplus : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1
  let Pminus : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1
  let Pm := canonicalCtrwMeasure (Measure.dirac m) p μPlus μMinus
  have hae_visit0 : ∀ᵐ x ∂PX, ∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤ := by
    rw [ae_all_iff]; intro k
    have hshift : PX {x | hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤} = 1 := by
      have heq : {x : ℕ → ℕ | hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤} =
          ((shift ℕ)^[k]) ⁻¹' {u : ℕ → ℕ | hittingAfter (fun j w ↦ w j) {0} 0 u ≠ ⊤} := by
        ext x; simp only [mem_ofPred_eq, mem_preimage, ne_eq]
        refine not_iff_not.mpr ?_
        simp only [hittingAfter_def]; simp_rw [shift_iterate_apply]
        by_cases h1 : ∃ j, k ≤ j ∧ x j ∈ ({0} : Set ℕ)
        · have ⟨j, hkj, hj⟩ := h1
          have h2 : ∃ j, 0 ≤ j ∧ x (j + k) ∈ ({0} : Set ℕ) :=
            ⟨j - k, Nat.zero_le _, by rwa [Nat.sub_add_cancel hkj]⟩
          simp only [h1, h2, ↓reduceIte, WithTop.coe_ne_top]
        · have h2 : ¬∃ j, 0 ≤ j ∧ x (j + k) ∈ ({0} : Set ℕ) :=
            fun ⟨j, _, hj⟩ ↦ h1 ⟨j + k, Nat.le_add_left k j, hj⟩
          simp only [h1, h2, ↓reduceIte]
      rw [heq, ← Measure.map_apply (measurable_shift_iterate k)
        (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0),
        Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
        Measure.bind_apply (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)
          (Kernel.aemeasurable _)]
      have hone : ∀ y : ℕ, κ.markovChainKernel y
          {u | hittingAfter (fun j w ↦ w j) {0} 0 u ≠ ⊤} = 1 := fun y ↦ by
        rw [Kernel.markovChainKernel_apply]
        exact birthDeathKernel_recurrent_of_not_summable hp hsum 0 y
      simp_rw [hone, lintegral_const, measure_univ, one_mul]
    have hcompl : ({x : ℕ → ℕ | hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤})ᶜ =
        {a | ¬hittingAfter (fun j u ↦ u j) {0} k a ≠ ⊤} := rfl
    rw [ae_iff, ← hcompl,
      prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete k)]
    exact hshift
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ 0 < μPlus 0 (Ioi ε) := by
    have hpos1 : (0 : ℝ≥0∞) < μPlus 0 (Ioi 0) := by rw [hμ.2.2.1 0]; exact zero_lt_one
    have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi (1 / (n + 1 : ℝ)) := by
      ext r; simp only [mem_Ioi, mem_iUnion]
      refine ⟨fun hr ↦ ?_, fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
      refine ⟨n, ?_⟩; rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn; nlinarith
    rw [hunion] at hpos1; by_contra hall
    exact hpos1.ne' (measure_iUnion_null fun n ↦
      by_contra fun hn ↦ hall ⟨1 / (n + 1 : ℝ), by positivity, pos_iff_ne_zero.mpr hn⟩)
  obtain ⟨ε, hε_pos, hε_meas⟩ := hex_eps
  have hbc : ∀ x : ℕ → ℕ, (∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤) →
      Pplus (limsup
        (fun r : ℕ ↦ {τp : (ℕ × ℕ) → ℝ | ε < τp (0, skVisitZeroStep (r + 1) x)}) atTop) = 1 := by
    intro x hvis
    let E (r : ℕ) : Set ((ℕ × ℕ) → ℝ) := {τp | ε < τp (0, skVisitZeroStep (r + 1) x)}
    have hE_meas (r : ℕ) : MeasurableSet (E r) := measurableSet_Ioi.preimage (measurable_pi_apply _)
    have hE_ind : iIndepSet E Pplus :=
      (iIndepSet_iff_meas_biInter hE_meas).mpr fun s ↦
        ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun ik : ℕ × ℕ ↦ μPlus ik.1)).precomp
          (g := fun r : ℕ ↦ (0, skVisitZeroStep (r + 1) x))
          (fun a b hab ↦
            (skVisitZeroStep_strictMono x hvis).injective
              (Prod.mk.inj hab).2)).measure_inter_preimage_eq_mul
          s (fun _ _ ↦ measurableSet_Ioi)
    have hE_prob (r : ℕ) : Pplus (E r) = μPlus 0 (Ioi ε) := by
      have hm := (measurePreserving_eval_infinitePi (fun ik : ℕ × ℕ ↦ μPlus ik.1)
        (0, skVisitZeroStep (r + 1) x)).map_eq
      change Pplus ((fun τp : (ℕ × ℕ) → ℝ ↦ τp (0, skVisitZeroStep (r + 1) x)) ⁻¹' Ioi ε) = _
      rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioi, hm]
    change Pplus (limsup E atTop) = 1
    refine ProbabilityTheory.measure_limsup_eq_one hE_meas hE_ind ?_
    rw [funext hE_prob]; exact ENNReal.tsum_const_eq_top_of_ne_zero hε_meas.ne'
  let Good : Set CanonicalCtrwSpace :=
    {w | (∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k w.1 ≠ ⊤) ∧
      w.2.1 ∈ limsup
        (fun r : ℕ ↦ {τp : (ℕ × ℕ) → ℝ | ε < τp (0, skVisitZeroStep (r + 1) w.1)}) atTop}
  have hGood_meas : MeasurableSet Good := by
    let fst1 : CanonicalCtrwSpace → (ℕ → ℕ) := Prod.fst
    have hfst1 : Measurable fst1 := measurable_fst
    have h4 : MeasurableSet
        {w : CanonicalCtrwSpace | ∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k w.1 ≠ ⊤} := by
      have h4' : MeasurableSet
          (⋂ k : ℕ, fst1 ⁻¹' {x : ℕ → ℕ | hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤}) :=
        MeasurableSet.iInter fun k ↦
          (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete k).preimage hfst1
      convert h4' using 1; ext w; simp [fst1]
    have h5 : MeasurableSet {w : CanonicalCtrwSpace |
        w.2.1 ∈ limsup
          (fun r : ℕ ↦ {τp : (ℕ × ℕ) → ℝ | ε < τp (0, skVisitZeroStep (r + 1) w.1)}) atTop} := by
      have h5_eq : {w : CanonicalCtrwSpace |
          w.2.1 ∈ limsup
            (fun r : ℕ ↦ {τp : (ℕ × ℕ) → ℝ | ε < τp (0, skVisitZeroStep (r + 1) w.1)}) atTop} =
          ⋂ N : ℕ, ⋃ r : ℕ, ⋃ (_ : N ≤ r),
            {w : CanonicalCtrwSpace | ε < w.2.1 (0, skVisitZeroStep (r + 1) w.1)} := by
        ext w; simp only [mem_ofPred_eq, Filter.limsup_eq_iInf_iSup_of_nat,
          iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop]
      rw [h5_eq]
      refine MeasurableSet.iInter fun N ↦
        MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ ?_
      have h1' : Measurable fun q : ℕ × ((ℕ × ℕ) → ℝ) ↦ q.2 (0, q.1) :=
        measurable_from_prod_countable_right (α := ℕ) (β := (ℕ × ℕ) → ℝ) fun n ↦
          measurable_pi_apply (0, n)
      have hmeas_eval : Measurable fun w : CanonicalCtrwSpace ↦
          w.2.1 (0, skVisitZeroStep (r + 1) w.1) :=
        h1'.comp (((measurable_skVisitZeroStep (r + 1)).comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))
      exact measurableSet_Ioi.preimage hmeas_eval
    exact h4.inter h5
  have hGood_one : Pm Good = 1 := by
    dsimp only [Pm]; rw [canonicalCtrwMeasure_def, Measure.prod_apply hGood_meas]
    have hae_int : (fun x : ℕ → ℕ ↦ ((Pplus.prod Pminus) (Prod.mk x ⁻¹' Good))) =ᵐ[PX]
        fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hae_visit0] with x hx0
      have hslice : Prod.mk x ⁻¹' Good =
          (limsup (fun r : ℕ ↦
            {τp : (ℕ × ℕ) → ℝ | ε < τp (0, skVisitZeroStep (r + 1) x)}) atTop) ×ˢ univ := by
        ext v; simp [Good, hx0]
      rw [hslice, Measure.prod_prod, measure_univ, mul_one]; exact hbc x hx0
    rw [lintegral_congr_ae hae_int, lintegral_const, measure_univ, one_mul]
  have hae_g : ∀ᵐ w ∂Pm, w ∈ Good := by
    have hcompl : Goodᶜ = {a | ¬a ∈ Good} := rfl
    rw [ae_iff, ← hcompl, prob_compl_eq_zero_iff hGood_meas]; exact hGood_one
  filter_upwards [ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac m), hae_g] with
    w ⟨hnn, hpos⟩ hg B
  obtain ⟨hvis, hio⟩ := hg
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hio
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, mem_ofPred_eq,
    exists_prop] at hio
  have hat0 : ∀ r : ℕ, w.1 (skVisitZeroStep (r + 1) w.1) = 0 := fun r ↦ by
    have hne := hvis (skVisitZeroStep r w.1 + 1)
    unfold skVisitZeroStep
    cases h : hittingAfter (fun k u ↦ u k) {0} (skVisitZeroStep r w.1 + 1) w.1 with
    | top => exact absurd h hne
    | coe k =>
      obtain ⟨j, ⟨hj1, hjk⟩, hj0⟩ :=
        (hittingAfter_le_iff (u := fun k u ↦ u k) (ω := w.1) (s := {0})
          (n := skVisitZeroStep r w.1 + 1) (i := k)).mp (by rw [h])
      have hle :=
        (hittingAfter_le_iff (u := fun j' u ↦ u j') (ω := w.1) (s := {0})
          (n := skVisitZeroStep r w.1 + 1) (i := j)).mpr ⟨j, ⟨hj1, le_rfl⟩, hj0⟩
      rw [h] at hle
      have hkj : k ≤ j := Nat.cast_le.mp hle
      have : j = k := by omega
      subst this; rw [WithTop.untopD_coe]; exact hj0
  have hstep_eps : ∀ r : ℕ, ε < w.2.1 (0, skVisitZeroStep (r + 1) w.1) →
      ε ≤ ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus
        (skVisitZeroStep (r + 1) w.1) w := fun r hr ↦ by
    have h0 := hat0 r
    have h1 : w.1 (skVisitZeroStep (r + 1) w.1 + 1) = 1 := by
      have := hnn (skVisitZeroStep (r + 1) w.1)
      change w.1 (skVisitZeroStep (r + 1) w.1 + 1) = w.1 (skVisitZeroStep (r + 1) w.1) + 1 ∨
        w.1 (skVisitZeroStep (r + 1) w.1 + 1) + 1 = w.1 (skVisitZeroStep (r + 1) w.1) at this
      omega
    rw [ctrwStepDuration_def]
    rw [ite_eq_left_iff.mpr (by simp only [canonicalChain_def]; omega)]
    simp only [canonicalChain_def, canonicalTauPlus_def, h0]; exact hr.le
  have hjump_unbdd : ∀ M : ℕ, ∃ K : ℕ, (M : ℝ) * ε ≤
      ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus K w := fun M ↦ by
    induction M with
    | zero => exact ⟨0, by simp⟩
    | succ M ih =>
      obtain ⟨K₀, hK₀⟩ := ih
      obtain ⟨r, hr_ge, hr_eps⟩ := hio K₀
      have hvisit_gt : K₀ ≤ skVisitZeroStep (r + 1) w.1 := by
        have hmono : ∀ s : ℕ, s ≤ skVisitZeroStep (s + 1) w.1 := fun s ↦ by
          induction s with
          | zero => exact Nat.zero_le _
          | succ s ihs =>
            have hlt := (skVisitZeroStep_strictMono w.1 hvis) (Nat.lt_succ_self s)
            change skVisitZeroStep (s + 1) w.1 < skVisitZeroStep (s + 1 + 1) w.1 at hlt
            omega
        exact hr_ge.trans (hmono r)
      refine ⟨skVisitZeroStep (r + 1) w.1 + 1, ?_⟩
      have h1 : ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus K₀ w ≤
          ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus
            (skVisitZeroStep (r + 1) w.1) w :=
        (ctrwJumpTime_strictMono (X := canonicalChain) hpos).monotone hvisit_gt
      have h2 := hstep_eps r hr_eps
      have h3 := ctrwJumpTime_succ canonicalChain canonicalTauPlus canonicalTauMinus
        (skVisitZeroStep (r + 1) w.1) w
      have h4 : ((M + 1 : ℕ) : ℝ) * ε = (M : ℝ) * ε + ε := by push_cast; ring
      linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (B / ε)
  obtain ⟨K, hK⟩ := hjump_unbdd M
  exact ⟨K, lt_of_lt_of_le ((div_lt_iff₀ hε_pos).mp hM) hK⟩

/-- Under recurrence (`¬ Summable (scaleStep p)`), jump epochs of every component process `Y_m`
in `AltCtrwFamilySpace` are unbounded almost surely. -/
theorem ae_altCtrwFamily_jumpTime_unbdd
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (hsum : ¬Summable (scaleStep p)) :
    ∀ᵐ ω ∂altCtrwFamilyMeasure p μPlus μMinus, ∀ m : ℕ, ∀ B : ℝ,
      ∃ K : ℕ, B < ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus K (ω m) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  rw [altCtrwFamilyMeasure_def, ae_all_iff]; intro m
  have hmp := (measurePreserving_eval_infinitePi
    (fun k : ℕ ↦ canonicalCtrwMeasure (Measure.dirac k) p μPlus μMinus)
      m).quasiMeasurePreserving
  exact hmp.ae (ae_canonical_jumpTime_unbdd_of_not_summable hp hμ hsum m)

/-! ### 3. Càdlàg Property of `ctrwPath` and `joinedCtrwPath n` -/

private lemma nhdsLT_zero_nnreal : (𝓝[<] (0 : ℝ≥0)) = ⊥ := by
  rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]

private lemma exists_jump_mem_Ico {Ω : Type*} {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    {ω : Ω} (hunb : ∀ B : ℝ, ∃ K : ℕ, B < ctrwJumpTime X τPlus τMinus K ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, ctrwJumpTime X τPlus τMinus k ω ≤ t ∧
      t < ctrwJumpTime X τPlus τMinus (k + 1) ω := by
  classical
  let K₀ := Nat.find (hunb t)
  have hK₀ : t < ctrwJumpTime X τPlus τMinus K₀ ω := Nat.find_spec (hunb t)
  have hK₀_pos : 0 < K₀ := by
    by_contra h0
    have hz : K₀ = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [hz, ctrwJumpTime_zero] at hK₀
    linarith
  refine ⟨K₀ - 1, ?_, ?_⟩
  · have hlt : K₀ - 1 < K₀ := Nat.sub_lt hK₀_pos zero_lt_one
    exact not_lt.mp (Nat.find_min (hunb t) hlt)
  · rwa [Nat.sub_add_cancel hK₀_pos]

/-- When waiting times are positive and jump epochs are unbounded, `ctrwPath` (valued in
`CompactNat`) is càdlàg on `ℝ≥0`. -/
lemma ctrwPath_isCadlag {Ω : Type*} {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    {ω : Ω} (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω)
    (hunb : ∀ B : ℝ, ∃ K : ℕ, B < ctrwJumpTime X τPlus τMinus K ω) :
    IsCadlag (fun t : ℝ≥0 ↦ CompactNat.mk (ctrwPath X τPlus τMinus (t : ℝ) ω)) := by
  let f : ℝ≥0 → CompactNat := fun t ↦ CompactNat.mk (ctrwPath X τPlus τMinus (t : ℝ) ω)
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨k, hk1, hk2⟩ := exists_jump_mem_Ico hunb a.2
    let b : ℝ≥0 := ⟨ctrwJumpTime X τPlus τMinus (k + 1) ω, ctrwJumpTime_nonneg hpos (k + 1)⟩
    have hab : a < b := NNReal.coe_lt_coe.mp hk2
    have ha_eq := ctrwPath_of_mem_Ico hpos hk1 hk2
    refine (tendsto_const_nhds (x := f a)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with u hu
    have hu_eq := ctrwPath_of_mem_Ico hpos (hk1.trans (NNReal.coe_le_coe.mpr hu.1.le))
      (NNReal.coe_lt_coe.mpr hu.2)
    exact congrArg CompactNat.mk (ha_eq.trans hu_eq.symm)
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with rfl | ha_pos
    · exact ⟨default, by rw [nhdsLT_zero_nnreal]; exact tendsto_bot⟩
    · obtain ⟨k, hk1, hk2⟩ := exists_jump_mem_Ico hunb a.2
      rcases eq_or_lt_of_le hk1 with hkeq | hklt
      · have hk0 : k ≠ 0 := by
          intro hz; rw [hz, ctrwJumpTime_zero] at hkeq
          exact ha_pos.ne' (Subtype.ext hkeq.symm)
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        let b : ℝ≥0 := ⟨ctrwJumpTime X τPlus τMinus r ω, ctrwJumpTime_nonneg hpos r⟩
        have hba : b < a := NNReal.coe_lt_coe.mp
          ((ctrwJumpTime_strictMono hpos (Nat.lt_succ_self r)).trans_eq
            (by simpa [Nat.succ_eq_add_one] using hkeq))
        refine ⟨⟨(X r ω : WithTop ℕ)⟩, (tendsto_const_nhds).congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hba] with u hu
        congr 1
        exact (ctrwPath_of_mem_Ico hpos (NNReal.coe_le_coe.mpr hu.1.le)
          ((NNReal.coe_lt_coe.mpr hu.2).trans_eq hkeq.symm)).symm
      · let b : ℝ≥0 := ⟨ctrwJumpTime X τPlus τMinus k ω, ctrwJumpTime_nonneg hpos k⟩
        have hba : b < a := NNReal.coe_lt_coe.mp hklt
        refine ⟨⟨(X k ω : WithTop ℕ)⟩, (tendsto_const_nhds).congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hba] with u hu
        congr 1
        exact (ctrwPath_of_mem_Ico hpos (NNReal.coe_le_coe.mpr hu.1.le)
          ((NNReal.coe_lt_coe.mpr hu.2).trans hk2)).symm

/-- Every joined trajectory `Z_n` (`joinedCtrwPath n`) has càdlàg paths in `CompactNat` when the
component processes `Y_m` have positive waiting times and unbounded jump epochs. -/
theorem joinedCtrwPath_isCadlag {ω : AltCtrwFamilySpace}
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m))
    (hunb : ∀ m : ℕ, ∀ B : ℝ,
      ∃ K : ℕ, B < ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus K (ω m)) :
    ∀ n : ℕ, IsCadlag (fun t : ℝ≥0 ↦ CompactNat.mk (joinedCtrwPath n (t : ℝ) ω))
  | 0 => by
    simpa only [joinedCtrwPath_zero, canonicalCtrwPath_def] using
      ctrwPath_isCadlag (hpos 0) (hunb 0)
  | n + 1 => by
    have ih := joinedCtrwPath_isCadlag hpos hunb n
    have hf := ctrwPath_isCadlag (hpos (n + 1)) (hunb (n + 1))
    let g₁ : ℝ≥0 → CompactNat := fun t ↦ CompactNat.mk (joinedCtrwPath (n + 1) (t : ℝ) ω)
    let g₀ : ℝ≥0 → CompactNat := fun t ↦ CompactNat.mk (joinedCtrwPath n (t : ℝ) ω)
    let f : ℝ≥0 → CompactNat := fun t ↦ CompactNat.mk (canonicalCtrwPath (t : ℝ) (ω (n + 1)))
    change IsCadlag g₀ at ih
    change IsCadlag g₁
    cases hθ : downwardHitTime (n + 1) ω with
    | top =>
      have hcongr : g₁ = f := funext fun t ↦ by
        dsimp only [g₁, f]; congr 1
        exact joinedCtrwPath_succ_of_lt (by rw [hθ]; exact ENNReal.ofReal_lt_top)
      rw [hcongr]; exact hf
    | coe θ =>
      have hlt_eq : ∀ {t : ℝ≥0}, t < θ → g₁ t = f t := fun {t} ht ↦ by
        dsimp only [g₁, f]; congr 1
        refine joinedCtrwPath_succ_of_lt ?_
        rw [hθ]; exact (ENNReal.ofReal_lt_coe_iff t.2).mpr (NNReal.coe_lt_coe.mpr ht)
      have hge_eq : ∀ {t : ℝ≥0}, θ ≤ t → g₁ t = g₀ (t - θ) := fun {t} ht ↦ by
        dsimp only [g₁, g₀]; congr 1
        have hle : downwardHitTime (n + 1) ω ≤ ENNReal.ofReal (t : ℝ) := by
          rw [hθ, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr ht)
        rw [joinedCtrwPath_succ_of_le hle]
        have hto : (downwardHitTime (n + 1) ω).toReal = (θ : ℝ) := by rw [hθ]; simp
        rw [hto, ← NNReal.coe_sub ht]
      refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
      · rcases lt_trichotomy a θ with ha | rfl | ha
        · have hev : g₁ =ᶠ[𝓝[>] a] f := by
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha)] with u hu
            exact hlt_eq hu
          exact (hf.isRightContinuous a).congr_of_eventuallyEq hev (hlt_eq ha)
        · have hev : g₁ =ᶠ[𝓝[>] a] fun u : ℝ≥0 ↦ g₀ (u - a) := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            exact hge_eq hu.le
          have hsub_lim : Tendsto (fun u : ℝ≥0 ↦ u - a) (𝓝 a) (𝓝 0) := by
            simpa using (continuous_sub_right a).tendsto a
          have hsub : Tendsto (fun u : ℝ≥0 ↦ u - a) (𝓝[>] a) (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (hsub_lim.mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun (u : ℝ≥0) (hu : a < u) ↦
                tsub_pos_iff_lt.mpr hu)
          change Tendsto g₁ (𝓝[>] a) (𝓝 (g₁ a))
          have hlim := ((ih.isRightContinuous 0).tendsto.comp hsub).congr'
            (hev.mono fun _ h ↦ h.symm)
          rwa [show g₀ 0 = g₁ a by rw [hge_eq le_rfl, tsub_self]] at hlim
        · have hev : g₁ =ᶠ[𝓝[>] a] fun u : ℝ≥0 ↦ g₀ (u - θ) := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with u hu
            exact hge_eq hu.le
          have hsub : Tendsto (fun u : ℝ≥0 ↦ u - θ) (𝓝[>] a) (𝓝[>] (a - θ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (((continuous_sub_right θ).tendsto a).mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun _ hu ↦ tsub_lt_tsub_right_of_le ha.le hu)
          change Tendsto g₁ (𝓝[>] a) (𝓝 (g₁ a))
          have hlim := ((ih.isRightContinuous (a - θ)).tendsto.comp hsub).congr'
            (hev.mono fun _ h ↦ h.symm)
          rwa [show g₀ (a - θ) = g₁ a by rw [hge_eq ha.le]] at hlim
      · rcases le_or_gt a θ with ha | ha
        · rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with rfl | ha_pos
          · exact ⟨default, by rw [nhdsLT_zero_nnreal]; exact tendsto_bot⟩
          · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT a
            refine ⟨l, hl.congr' ?_⟩
            filter_upwards [self_mem_nhdsWithin] with u hu
            exact (hlt_eq (hu.trans_le ha)).symm
        · obtain ⟨l, hl⟩ := ih.tendsto_nhdsLT (a - θ)
          have hsub : Tendsto (fun u : ℝ≥0 ↦ u - θ) (𝓝[<] a) (𝓝[<] (a - θ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (((continuous_sub_right θ).tendsto a).mono_left nhdsWithin_le_nhds)
              (by
                filter_upwards [Ioo_mem_nhdsLT ha] with u hu
                exact tsub_lt_tsub_right_of_le hu.1.le hu.2)
          refine ⟨l, (hl.comp hsub).congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT ha] with u hu
          exact (hge_eq hu.1.le).symm

end Papers.arxiv_2511_11076
