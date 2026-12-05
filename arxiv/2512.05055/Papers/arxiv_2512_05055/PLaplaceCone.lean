module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05055.NonlinearAlternative
public import Papers.arxiv_2512_05055.PLaplaceSpace

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 3.1: Symmetric Concave Harnack Cone and $p$-Laplace Inverse Representation

This module formalizes the cone $K \subseteq W_0^{1,p}(0, 1)$ and the positivity, symmetry,
integral representation, concavity, and Harnack lemmas for $J_p^{-1}$ in Section 3.1 of Radu
Precup and Andrei Stan, *A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055`),
proved under standard Lean axioms on canonical `Mathlib` and `TauCeti` carriers.

## Source correspondence

- `sn-article.tex`, lines 940–950 (`\eqref{phi}`): `harnackWeight`,
  `pLaplaceCone`, `pLaplaceCone_pointed`, `isNondegenerateCone_pLaplaceCone`.
- `sn-article.tex`, lines 1013–1020
  (Lemma `\ref{lema positiv si simetric}`): `contRepr_pLaplaceInv_nonneg`,
  `contRepr_pLaplaceInv_symm`.
- `sn-article.tex`, lines 1024–1070 (`\eqref{reprezentare J la -1}`,
  Lemma `\ref{lema reprezentare}`): `oddPower`, `oddPowerInv`, `oddPowerHomeo`,
  `pLaplaceHalfIntegral`, `contRepr_pLaplaceInv_eq_integral`, `concaveOn_contRepr_pLaplaceInv`.
- `sn-article.tex`, lines 1072–1114 (`\eqref{Harnack dem}`,
  Lemma `\ref{lema harnack}`): `harnack_ineq_pLaplaceInv`, `pLaplaceInv_mem_pLaplaceCone`.

-/

public section
noncomputable section

namespace Papers.arxiv_2512_05055

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

private instance instIsFiniteMeasureUnitIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := Real.isFiniteMeasure_restrict_Ioo 0 1

private instance instIsFiniteMeasureUnitOpen :
    IsFiniteMeasure (volume.restrict (unitOpenInterval : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### 1. The Harnack Weight $\phi$ and the Symmetric Concave Cone $K \subseteq W_0^{1,p}(0, 1)$ -/

/-- The Harnack weight $\phi(t) = \int_0^t (1 - 2s)^{1/(p - 1)}\,ds$ on $[0, 1/2]$
(`\eqref{phi}`). -/
def harnackWeight (p t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (1 - 2 * s) ^ (1 / (p - 1))

lemma harnackWeight_def (p t : ℝ) :
    harnackWeight p t = ∫ s in (0 : ℝ)..t, (1 - 2 * s) ^ (1 / (p - 1)) := by rfl

@[simp, grind =] lemma harnackWeight_zero (p : ℝ) : harnackWeight p 0 = 0 := by
  simp [harnackWeight]

private lemma continuousOn_harnackIntegrand (p : ℝ) (hp : 1 < p) :
    ContinuousOn (fun s : ℝ ↦ (1 - 2 * s) ^ (1 / (p - 1))) (Icc 0 (1 / 2)) := by
  have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  exact ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn).rpow_const
    fun _ _ ↦ Or.inr hp1.le

private lemma intervalIntegrable_harnackIntegrand (p : ℝ) (hp : 1 < p) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Icc (0 : ℝ) (1 / 2)) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - 2 * s) ^ (1 / (p - 1))) volume a b :=
  ((continuousOn_harnackIntegrand p hp).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma harnackWeight_nonneg {p : ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ harnackWeight p t := by
  rw [harnackWeight_def]
  exact intervalIntegral.integral_nonneg ht0 fun s hs ↦
    Real.rpow_nonneg (by linarith [hs.1, hs.2]) _

lemma strictMonoOn_harnackWeight {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (harnackWeight p) (Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have hsub : harnackWeight p b - harnackWeight p a =
      ∫ s in a..b, (1 - 2 * s) ^ (1 / (p - 1)) := by
    rw [harnackWeight_def, harnackWeight_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_harnackIntegrand p hp (left_mem_Icc.mpr (by norm_num)) ha)
        (intervalIntegrable_harnackIntegrand p hp ha hb), add_sub_cancel_left]
  suffices 0 < ∫ s in a..b, (1 - 2 * s) ^ (1 / (p - 1)) by linarith
  rw [intervalIntegral.integral_of_le hab.le]
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 - 2 * s) ^ (1 / (p - 1))) (Icc a b) :=
    (continuousOn_harnackIntegrand p hp).mono (Icc_subset_Icc ha.1 hb.2)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.rpow_nonneg (by linarith [ha.1, hs.1, hs.2, hb.2]) _
  · let m := (a + b) / 2
    have hm_mem : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_pos : 0 < (1 - 2 * m) ^ (1 / (p - 1)) :=
      Real.rpow_pos_of_pos (by linarith [ha.1, hm_mem.1, hm_mem.2, hb.2]) _
    have hopen : IsOpen ((Ioo a b) ∩ {s : ℝ | 0 < (1 - 2 * s) ^ (1 / (p - 1))}) := by
      have hc : ContinuousOn (fun s : ℝ ↦ (1 - 2 * s) ^ (1 / (p - 1))) (Ioo a b) :=
        (continuousOn_harnackIntegrand p hp).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2))
      exact hc.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    refine lt_of_lt_of_le (hopen.measure_pos volume ⟨m, hm_mem, hm_pos⟩) (measure_mono ?_)
    rintro s ⟨hsIoo, hspos : 0 < (1 - 2 * s) ^ (1 / (p - 1))⟩
    exact ⟨ne_of_gt hspos, ⟨hsIoo.1, hsIoo.2.le⟩⟩

lemma monotoneOn_harnackWeight {p : ℝ} (hp : 1 < p) :
    MonotoneOn (harnackWeight p) (Icc 0 (1 / 2)) :=
  (strictMonoOn_harnackWeight hp).monotoneOn

lemma harnackWeight_pos {p : ℝ} (hp : 1 < p) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    0 < harnackWeight p t := by
  rw [← harnackWeight_zero p]
  exact strictMonoOn_harnackWeight hp (left_mem_Icc.mpr (by norm_num)) ⟨ht0.le, ht1⟩ ht0

lemma harnackWeight_le_id {p : ℝ} (hp : 1 < p) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    harnackWeight p t ≤ t := by
  have hp1 : 0 ≤ 1 / (p - 1) := one_div_nonneg.mpr (sub_pos.mpr hp).le
  rw [harnackWeight_def]
  calc ∫ s in (0 : ℝ)..t, (1 - 2 * s) ^ (1 / (p - 1))
      ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht0
          (intervalIntegrable_harnackIntegrand p hp (left_mem_Icc.mpr (by norm_num)) ⟨ht0, ht1⟩)
          intervalIntegrable_const fun s hs ↦
            Real.rpow_le_one (by linarith [hs.1, hs.2]) (by linarith [hs.1]) hp1
    _ = t := by simp

/-- The cone $K \subseteq W_0^{1,p}(0, 1)$ of nonnegative, concave, symmetric functions satisfying
the Harnack lower bound $u(t) \ge \phi(t) \|u\|_{1,p}$ on $[0, 1/2]$. -/
def pLaplaceCone (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    Set (W1p0UnitInterval p) :=
  {u | (∀ t : Icc (0 : ℝ) 1, 0 ≤ contRepr p hp u t) ∧
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ contRepr p hp u (projIcc 0 1 zero_le_one t)) ∧
    (∀ t : Icc (0 : ℝ) 1,
      contRepr p hp u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = contRepr p hp u t) ∧
    (∀ t : Icc (0 : ℝ) (1 / 2),
      harnackWeight p t.1 * ‖u‖ ≤ contRepr p hp u ⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩)}

lemma pLaplaceCone_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    pLaplaceCone p hp = {u | (∀ t : Icc (0 : ℝ) 1, 0 ≤ contRepr p hp u t) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ contRepr p hp u (projIcc 0 1 zero_le_one t)) ∧
      (∀ t : Icc (0 : ℝ) 1,
        contRepr p hp u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = contRepr p hp u t) ∧
      (∀ t : Icc (0 : ℝ) (1 / 2),
        harnackWeight p t.1 * ‖u‖ ≤ contRepr p hp u ⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩)} := by
  rfl

lemma mem_pLaplaceCone_iff (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {u : W1p0UnitInterval p} :
    u ∈ pLaplaceCone p hp ↔ (∀ t : Icc (0 : ℝ) 1, 0 ≤ contRepr p hp u t) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ contRepr p hp u (projIcc 0 1 zero_le_one t)) ∧
      (∀ t : Icc (0 : ℝ) 1,
        contRepr p hp u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = contRepr p hp u t) ∧
      (∀ t : Icc (0 : ℝ) (1 / 2),
        harnackWeight p t.1 * ‖u‖ ≤ contRepr p hp u ⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩) :=
  Iff.rfl

/-- Symmetry and concavity of $u \in K$ imply $u$ is nondecreasing on $[0, 1/2]$. -/
theorem monotoneOn_contRepr_half_of_mem_pLaplaceCone (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {u : W1p0UnitInterval p} (hu : u ∈ pLaplaceCone p hp) :
    MonotoneOn (fun t : ℝ ↦ contRepr p hp u (projIcc 0 1 zero_le_one t)) (Icc 0 (1 / 2)) := by
  obtain ⟨_, hconc, hsymm, _⟩ := (mem_pLaplaceCone_iff p hp).mp hu
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
    have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.trans (by norm_num)⟩
    have h1a1 : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hdenom : 0 < 1 - 2 * a := by linarith [hb.2]
    let θ₁ : ℝ := (1 - a - b) / (1 - 2 * a)
    let θ₂ : ℝ := (b - a) / (1 - 2 * a)
    have hθ₁ : 0 ≤ θ₁ := div_nonneg (by linarith [hb.2]) hdenom.le
    have hθ₂ : 0 ≤ θ₂ := div_nonneg (by linarith) hdenom.le
    have hθ_sum : θ₁ + θ₂ = 1 := by
      dsimp [θ₁, θ₂]; rw [← add_div, div_eq_one_iff_eq hdenom.ne']; ring
    have hcomb : θ₁ * a + θ₂ * (1 - a) = b := by
      dsimp [θ₁, θ₂]
      calc (1 - a - b) / (1 - 2 * a) * a + (b - a) / (1 - 2 * a) * (1 - a)
          = ((1 - a - b) * a + (b - a) * (1 - a)) / (1 - 2 * a) := by ring
        _ = b * (1 - 2 * a) / (1 - 2 * a) := by ring
        _ = b := mul_div_cancel_right₀ b hdenom.ne'
    have hconc_ineq := hconc.2 ha1 h1a1 hθ₁ hθ₂ hθ_sum
    simp only [smul_eq_mul, hcomb, projIcc_of_mem zero_le_one ha1,
      projIcc_of_mem zero_le_one hb1, projIcc_of_mem zero_le_one h1a1] at hconc_ineq
    have hsym_a : contRepr p hp u ⟨1 - a, h1a1⟩ = contRepr p hp u ⟨a, ha1⟩ := hsymm ⟨a, ha1⟩
    rw [hsym_a, ← add_mul, hθ_sum, one_mul] at hconc_ineq
    dsimp only
    rw [projIcc_of_mem zero_le_one ha1, projIcc_of_mem zero_le_one hb1]
    exact hconc_ineq

/-- The cone $K$ is pointed: $K \cap (-K) = \{0\}$. -/
theorem pLaplaceCone_pointed (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∀ u ∈ pLaplaceCone p hp, -u ∈ pLaplaceCone p hp → u = 0 := by
  intro u hu hnu
  apply contRepr_injective p hp
  ext t
  have h1 := ((mem_pLaplaceCone_iff p hp).mp hu).1 t
  have h2 := ((mem_pLaplaceCone_iff p hp).mp hnu).1 t
  rw [map_neg, ContinuousMap.neg_apply, neg_nonneg] at h2
  rw [map_zero, ContinuousMap.zero_apply]
  exact le_antisymm h2 h1

private noncomputable def tentGrad (p : ℝ) :
    Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ((memLp_top_of_bound (Measurable.aestronglyMeasurable
    (Measurable.ite (measurableSet_Iic (a := (1 / 2 : ℝ))) measurable_const measurable_const))
    1 (Eventually.of_forall fun s ↦ by
      split_ifs <;> simp)).mono_exponent le_top).toLp
    (fun s : ℝ ↦ if s ≤ 1 / 2 then (1 : ℝ) else -1)

private lemma tentGrad_ae (p : ℝ) :
    (tentGrad p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s : ℝ ↦ if s ≤ 1 / 2 then (1 : ℝ) else -1 :=
  MemLp.coeFn_toLp _

private lemma intervalIntegral_tentGrad (p : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ s in (0 : ℝ)..t, (tentGrad p : ℝ → ℝ) s = min t (1 - t) := by
  have hcongr : ∫ s in (0 : ℝ)..t, (tentGrad p : ℝ → ℝ) s =
      ∫ s in (0 : ℝ)..t, (if s ≤ 1 / 2 then (1 : ℝ) else -1) := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp (tentGrad_ae p) |>.mono fun s hs hsIoo ↦
        hs (Ioo_subset_Ioo_right ht1 hsIoo))
  rw [hcongr]
  by_cases ht_half : t ≤ 1 / 2
  · have h1 : ∫ s in (0 : ℝ)..t, (if s ≤ 1 / 2 then (1 : ℝ) else -1) =
        ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht0] at hs
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hs.2.trans ht_half))
    rw [h1]; simp [min_eq_left (by linarith : t ≤ 1 - t)]
  · push Not at ht_half
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ if s ≤ 1 / 2 then (1 : ℝ) else -1)
        volume 0 (1 / 2) :=
      ((intervalIntegrable_const (c := (1 : ℝ))).congr fun s hs ↦ by
        rw [uIoc_of_le (by norm_num)] at hs
        exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs.2)).symm)
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ if s ≤ 1 / 2 then (1 : ℝ) else -1)
        volume (1 / 2) t :=
      ((intervalIntegrable_const (c := (-1 : ℝ))).congr fun s hs ↦ by
        rw [uIoc_of_le ht_half.le] at hs
        exact (ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le.mpr hs.1 hle)).symm)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h1 : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (if s ≤ 1 / 2 then (1 : ℝ) else -1) = 1 / 2 := by
      have hc : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (if s ≤ 1 / 2 then (1 : ℝ) else -1) =
          ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by norm_num)] at hs
          exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs.2)
      rw [hc]; norm_num
    have h2 : ∫ s in (1 / 2 : ℝ)..t, (if s ≤ 1 / 2 then (1 : ℝ) else -1) = -(t - 1 / 2) := by
      have hc : ∫ s in (1 / 2 : ℝ)..t, (if s ≤ 1 / 2 then (1 : ℝ) else -1) =
          ∫ _ in (1 / 2 : ℝ)..t, (-1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le ht_half.le] at hs
        exact ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le.mpr hs.1 hle)
      rw [hc]; simp
    rw [h1, h2, min_eq_right (by linarith : 1 - t ≤ t)]; ring

private noncomputable def tentWitness {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    W1p0UnitInterval p :=
  ⟨tentGrad p, (mem_d1p0Submodule_unitOpenInterval_iff p (tentGrad p)).mpr <| by
    rw [intervalIntegral_tentGrad p zero_le_one le_rfl]; norm_num⟩

private lemma norm_tentWitness {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ‖tentWitness (p := p)‖ = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hvol : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
  have hμ_ne : volume.restrict (Ioo (0 : ℝ) 1) ≠ 0 := by
    intro h0; rw [h0] at hvol; simp at hvol
  change ‖tentGrad p‖ = 1
  have he_norm : eLpNorm (tentGrad p : ℝ → ℝ) (ENNReal.ofReal p)
      (volume.restrict (Ioo (0 : ℝ) 1)) = 1 := by
    refine (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (aestronglyMeasurable_const (b := (1 : ℝ)))
      ((tentGrad_ae p).mono fun s hs ↦ ?_)).trans ?_
    · dsimp only at hs ⊢; rw [hs]; split_ifs <;> simp
    · rw [eLpNorm_const (c := (1 : ℝ)) (ENNReal.ofReal_pos.mpr hp0).ne' hμ_ne,
        hvol, ENNReal.one_rpow, mul_one, eNorm_one]
  rw [Lp.norm_def, he_norm, ENNReal.toReal_one]

private lemma tentWitness_mem_pLaplaceCone {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    tentWitness (p := p) ∈ pLaplaceCone p hp := by
  have hrepr : ∀ t : Icc (0 : ℝ) 1, contRepr p hp tentWitness t = min t.1 (1 - t.1) :=
    fun t ↦ (contRepr_apply_eq_intervalIntegral p hp tentWitness t).trans
      (intervalIntegral_tentGrad p t.2.1 t.2.2)
  refine ⟨fun t ↦ by rw [hrepr t]; exact le_min t.2.1 (sub_nonneg.mpr t.2.2),
    ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun t ↦ by rw [hrepr, hrepr]; simp [min_comm], fun t ↦ ?_⟩
  · have hxy : a * x + b * y ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
    dsimp only
    rw [projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hy]
    have hp_xy : projIcc 0 1 zero_le_one (a • x + b • y) = ⟨a * x + b * y, hxy⟩ := by
      simp only [smul_eq_mul]; exact projIcc_of_mem zero_le_one hxy
    rw [hp_xy, hrepr ⟨x, hx⟩, hrepr ⟨y, hy⟩, hrepr ⟨a * x + b * y, hxy⟩]
    simp only [smul_eq_mul]
    exact le_min (by nlinarith [min_le_left x (1 - x), min_le_left y (1 - y)])
      (by nlinarith [min_le_right x (1 - x), min_le_right y (1 - y)])
  · rw [norm_tentWitness hp, mul_one, hrepr]
    have hmin : min t.1 (1 - t.1) = t.1 := min_eq_left (by linarith [t.2.2])
    rw [hmin]
    exact harnackWeight_le_id hp t.2.1 t.2.2

/-- The cone $K \subseteq W_0^{1,p}(0, 1)$ is nondegenerate (closed, convex, positively
homogeneous, and $K \setminus \{0\} \neq \emptyset$). -/
theorem isNondegenerateCone_pLaplaceCone (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    IsNondegenerateCone (pLaplaceCone p hp) := by
  refine isNondegenerateCone_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro u u₀ hu_mem hu_tend
    have hcont_t : ∀ t : Icc (0 : ℝ) 1,
        Tendsto (fun k ↦ contRepr p hp (u k) t) atTop (𝓝 (contRepr p hp u₀ t)) := fun t ↦
      ((Continuous.eval_const continuous_id' t).tendsto _).comp
        (((contRepr p hp).continuous.tendsto u₀).comp hu_tend)
    refine ⟨fun t ↦ ge_of_tendsto (hcont_t t) (Eventually.of_forall fun k ↦ (hu_mem k).1 t),
      ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩,
      fun t ↦ tendsto_nhds_unique (hcont_t _) ((hcont_t t).congr fun k ↦ ((hu_mem k).2.2.1 t).symm),
      fun t ↦ ?_⟩
    · have hlim1 : Tendsto (fun k ↦ a * contRepr p hp (u k) (projIcc 0 1 zero_le_one x) +
          b * contRepr p hp (u k) (projIcc 0 1 zero_le_one y)) atTop
          (𝓝 (a * contRepr p hp u₀ (projIcc 0 1 zero_le_one x) +
            b * contRepr p hp u₀ (projIcc 0 1 zero_le_one y))) :=
        ((hcont_t _).const_mul a).add ((hcont_t _).const_mul b)
      exact le_of_tendsto_of_tendsto hlim1 (hcont_t _)
        (Eventually.of_forall fun k ↦ (hu_mem k).2.1.2 hx hy ha hb hab)
    · have hlim1 : Tendsto (fun k ↦ harnackWeight p t.1 * ‖u k‖) atTop
          (𝓝 (harnackWeight p t.1 * ‖u₀‖)) :=
        tendsto_const_nhds.mul (hu_tend.norm)
      exact le_of_tendsto_of_tendsto hlim1 (hcont_t _)
        (Eventually.of_forall fun k ↦ (hu_mem k).2.2.2 t)
  · intro u hu v hv a b ha hb hab
    refine ⟨fun t ↦ ?_, ⟨convex_Icc 0 1, fun x hx y hy c d hc hd hcd ↦ ?_⟩,
      fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hu.1 t)) (mul_nonneg hb (hv.1 t))
    · have hlin : ∀ z : ℝ,
          contRepr p hp (a • u + b • v) (projIcc 0 1 zero_le_one z) =
          a * contRepr p hp u (projIcc 0 1 zero_le_one z) +
            b * contRepr p hp v (projIcc 0 1 zero_le_one z) := fun z ↦ by
        simp [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      dsimp only
      rw [hlin, hlin, hlin]
      have h1 := mul_le_mul_of_nonneg_left (hu.2.1.2 hx hy hc hd hcd) ha
      have h2 := mul_le_mul_of_nonneg_left (hv.2.1.2 hx hy hc hd hcd) hb
      simp only [smul_eq_mul] at h1 h2 ⊢
      linarith
    · simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        hu.2.2.1 t, hv.2.2.1 t]
    · simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      calc harnackWeight p t.1 * ‖a • u + b • v‖
          ≤ harnackWeight p t.1 * (a * ‖u‖ + b * ‖v‖) :=
            mul_le_mul_of_nonneg_left htri (harnackWeight_nonneg t.2.1 t.2.2)
        _ = a * (harnackWeight p t.1 * ‖u‖) + b * (harnackWeight p t.1 * ‖v‖) := by ring
        _ ≤ a * contRepr p hp u ⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩ +
              b * contRepr p hp v ⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩ :=
            add_le_add (mul_le_mul_of_nonneg_left (hu.2.2.2 t) ha)
              (mul_le_mul_of_nonneg_left (hv.2.2.2 t) hb)
  · intro c hc u hu
    refine ⟨fun t ↦ ?_, ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩,
      fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      exact mul_nonneg hc (hu.1 t)
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hu.2.1.2 hx hy ha hb hab) hc
      simp only [smul_eq_mul] at h1 ⊢
      linarith
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hu.2.2.1 t]
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg hc]
      calc harnackWeight p t.1 * (c * ‖u‖) = c * (harnackWeight p t.1 * ‖u‖) := by ring
        _ ≤ c * contRepr p hp u ⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩ :=
            mul_le_mul_of_nonneg_left (hu.2.2.2 t) hc
  · refine ⟨tentWitness, tentWitness_mem_pLaplaceCone hp, fun h0 ↦ ?_⟩
    have hn := norm_tentWitness hp
    rw [h0, norm_zero] at hn
    norm_num at hn

/-! ### 2. Scalar Power Homeomorphism $\varphi(x) = |x|^{p - 2} x$ and Lemmas 3–5 -/

/-- The scalar odd power map $\varphi(x) = |x|^{p - 2} x$. -/
def oddPower (p x : ℝ) : ℝ := |x| ^ (p - 2) * x

/-- The inverse odd power map $\varphi^{-1}(y) = \mathrm{sign}(y) |y|^{1/(p - 1)}$. -/
def oddPowerInv (p y : ℝ) : ℝ := if 0 ≤ y then y ^ (1 / (p - 1)) else -((-y) ^ (1 / (p - 1)))

lemma oddPower_eq_pLaplaceVec (p x : ℝ) : oddPower p x = TauCeti.PDE.pLaplaceVec p x := by
  simp [oddPower, TauCeti.PDE.pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul]

@[simp, grind =] lemma oddPower_zero {p : ℝ} : oddPower p 0 = 0 := by
  simp [oddPower]

@[simp, grind =] lemma oddPowerInv_zero {p : ℝ} (hp : 1 < p) : oddPowerInv p 0 = 0 := by
  have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  rw [oddPowerInv, ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), Real.zero_rpow hp1.ne']

lemma oddPower_neg (p x : ℝ) : oddPower p (-x) = -oddPower p x := by
  simp [oddPower, abs_neg]

lemma oddPowerInv_neg {p : ℝ} (hp : 1 < p) (y : ℝ) : oddPowerInv p (-y) = -oddPowerInv p y := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · simp [oddPowerInv, not_le.mpr hneg, le_of_lt (neg_pos.mpr hneg)]
  · rw [neg_zero, oddPowerInv_zero hp, neg_zero]
  · simp [oddPowerInv, hpos.le, not_le.mpr (neg_lt_zero.mpr hpos)]

lemma oddPowerInv_nonneg {p y : ℝ} (hy : 0 ≤ y) : 0 ≤ oddPowerInv p y := by
  simp [oddPowerInv, hy, Real.rpow_nonneg hy]

lemma oddPowerInv_of_nonneg {p : ℝ} {y : ℝ} (hy : 0 ≤ y) :
    oddPowerInv p y = y ^ (1 / (p - 1)) := by
  simp [oddPowerInv, hy]

@[simp, grind =] lemma oddPower_oddPowerInv {p : ℝ} (hp : 1 < p) (y : ℝ) :
    oddPower p (oddPowerInv p y) = y := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · have hinv : oddPowerInv p y = -((-y) ^ (1 / (p - 1))) := by
      simp [oddPowerInv, not_le.mpr hneg]
    have habs : |oddPowerInv p y| = (-y) ^ (1 / (p - 1)) := by
      rw [hinv, abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc oddPower p (oddPowerInv p y)
        = ((-y) ^ (1 / (p - 1))) ^ (p - 2) * (-((-y) ^ (1 / (p - 1))) ^ (1 : ℝ)) := by
          rw [oddPower, habs, hinv, Real.rpow_one]
      _ = -(((-y) ^ (1 / (p - 1))) ^ (p - 2) * ((-y) ^ (1 / (p - 1))) ^ (1 : ℝ)) := by ring
      _ = -(((-y) ^ (1 / (p - 1))) ^ (p - 2 + 1)) := by
          rw [← Real.rpow_add (Real.rpow_pos_of_pos (by linarith) _)]
      _ = -(-y) := by
          rw [show p - 2 + 1 = p - 1 by ring, ← Real.rpow_mul (by linarith),
            one_div_mul_cancel hp1.ne', Real.rpow_one]
      _ = y := neg_neg y
  · rw [oddPowerInv_zero hp, oddPower_zero]
  · have hinv : oddPowerInv p y = y ^ (1 / (p - 1)) := oddPowerInv_of_nonneg hpos.le
    have habs : |oddPowerInv p y| = y ^ (1 / (p - 1)) := by
      rw [hinv, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    calc oddPower p (oddPowerInv p y)
        = (y ^ (1 / (p - 1))) ^ (p - 2) * (y ^ (1 / (p - 1))) ^ (1 : ℝ) := by
          rw [oddPower, habs, hinv, Real.rpow_one]
      _ = (y ^ (1 / (p - 1))) ^ (p - 2 + 1) := by
          rw [← Real.rpow_add (Real.rpow_pos_of_pos hpos _)]
      _ = y := by
          rw [show p - 2 + 1 = p - 1 by ring, ← Real.rpow_mul hpos.le,
            one_div_mul_cancel hp1.ne', Real.rpow_one]

@[simp, grind =] lemma oddPowerInv_oddPower {p : ℝ} (hp : 1 < p) (x : ℝ) :
    oddPowerInv p (oddPower p x) = x := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hval : oddPower p x = -((-x) ^ (p - 1)) := by
      calc oddPower p x = (-x) ^ (p - 2) * (-((-x) ^ (1 : ℝ))) := by
            simp [oddPower, abs_of_neg hneg]
        _ = -((-x) ^ (p - 2) * (-x) ^ (1 : ℝ)) := by ring
        _ = -((-x) ^ (p - 2 + 1)) := by
            rw [← Real.rpow_add (by linarith)]
        _ = -((-x) ^ (p - 1)) := by ring_nf
    have hval_neg : oddPower p x < 0 := by
      rw [hval]; exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (by linarith) _)
    rw [oddPowerInv, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hval_neg) h)), hval,
      neg_neg, ← Real.rpow_mul (by linarith), mul_one_div_cancel hp1.ne', Real.rpow_one, neg_neg]
  · rw [oddPower_zero, oddPowerInv_zero hp]
  · have hval : oddPower p x = x ^ (p - 1) := by
      calc oddPower p x = x ^ (p - 2) * x ^ (1 : ℝ) := by simp [oddPower, abs_of_pos hpos]
        _ = x ^ (p - 2 + 1) := by rw [← Real.rpow_add hpos]
        _ = x ^ (p - 1) := by ring_nf
    have hval_pos : 0 < oddPower p x := by rw [hval]; exact Real.rpow_pos_of_pos hpos _
    rw [oddPowerInv, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hval_pos.le)), hval,
      ← Real.rpow_mul hpos.le, mul_one_div_cancel hp1.ne', Real.rpow_one]

lemma strictMono_oddPowerInv {p : ℝ} (hp : 1 < p) : StrictMono (oddPowerInv p) := by
  have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have ha1 : oddPowerInv p a = -((-a) ^ (1 / (p - 1))) := by
        simp [oddPowerInv, not_le.mpr ha]
      have hb1 : oddPowerInv p b = -((-b) ^ (1 / (p - 1))) := by
        simp [oddPowerInv, not_le.mpr hb]
      rw [ha1, hb1, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (by linarith) (by linarith) hp1
    · have ha1 : oddPowerInv p a = -((-a) ^ (1 / (p - 1))) := by
        simp [oddPowerInv, not_le.mpr ha]
      rw [ha1, oddPowerInv_zero hp, neg_lt_zero]
      exact Real.rpow_pos_of_pos (by linarith) _
    · have ha1 : oddPowerInv p a < 0 := by
        simp only [oddPowerInv, not_le.mpr ha, ↓reduceIte, neg_lt_zero]
        exact Real.rpow_pos_of_pos (by linarith) _
      have hb1 : 0 < oddPowerInv p b := by
        rw [oddPowerInv_of_nonneg hb.le]; exact Real.rpow_pos_of_pos hb _
      exact ha1.trans hb1
  · rw [oddPowerInv_zero hp, oddPowerInv_of_nonneg hab.le]
    exact Real.rpow_pos_of_pos hab _
  · rw [oddPowerInv_of_nonneg ha.le, oddPowerInv_of_nonneg (ha.trans hab).le]
    exact Real.rpow_lt_rpow ha.le hab hp1

/-- The scalar homeomorphism $\varphi : \mathbb{R} \simeq_t \mathbb{R}$,
$\varphi(x) = |x|^{p - 2} x$. -/
def oddPowerHomeo {p : ℝ} (hp : 1 < p) : ℝ ≃ₜ ℝ where
  toFun := oddPower p
  invFun := oddPowerInv p
  left_inv := oddPowerInv_oddPower hp
  right_inv := oddPower_oddPowerInv hp
  continuous_toFun := by
    have heq : oddPower p = TauCeti.PDE.pLaplaceVec p := funext (oddPower_eq_pLaplaceVec p)
    rw [heq]; exact TauCeti.PDE.continuous_pLaplaceVec (E := ℝ) hp
  continuous_invFun := (strictMono_oddPowerInv hp).monotone.continuous_of_surjective
    (fun y ↦ ⟨oddPower p y, oddPowerInv_oddPower hp y⟩)

/-- The half-interval cumulative integral $\mu(t) = \int_t^{1/2} h(s)\,ds$. -/
def pLaplaceHalfIntegral (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in t..(1 / 2 : ℝ), h s

lemma pLaplaceHalfIntegral_def (h : ℝ → ℝ) (t : ℝ) :
    pLaplaceHalfIntegral h t = ∫ s in t..(1 / 2 : ℝ), h s := by rfl

private lemma integrableOn_lp_unitIoo {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (h : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
  (Lp.memLp h).integrable Fact.out

private lemma intervalIntegrable_lp_unitIcc {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1))) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (h : ℝ → ℝ) volume a b := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact (integrableOn_lp_unitIoo h).mono_set (Ioo_subset_Ioo ha.1 hb.2)
  · refine IntervalIntegrable.symm ?_
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hba]
    exact (integrableOn_lp_unitIoo h).mono_set (Ioo_subset_Ioo hb.1 ha.2)

private lemma continuousOn_pLaplaceHalfIntegral {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1))) :
    ContinuousOn (pLaplaceHalfIntegral (h : ℝ → ℝ)) (Icc 0 1) := by
  have hint : IntegrableOn (h : ℝ → ℝ) (uIcc (0 : ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact (integrableOn_lp_unitIoo h).congr_set_ae Ioo_ae_eq_Icc.symm
  have h1 : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (h : ℝ → ℝ) s) (Icc 0 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le zero_le_one] at hc
  refine ContinuousOn.congr
    ((continuousOn_const (c := ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (h : ℝ → ℝ) s)).sub h1)
    fun t ht ↦ ?_
  dsimp [pLaplaceHalfIntegral]
  have hi0 : IntervalIntegrable (h : ℝ → ℝ) volume 0 t :=
    intervalIntegrable_lp_unitIcc h (left_mem_Icc.mpr zero_le_one) ht
  have hit : IntervalIntegrable (h : ℝ → ℝ) volume t (1 / 2) :=
    intervalIntegrable_lp_unitIcc h ht ⟨by norm_num, by norm_num⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hit]
  ring

private lemma pLaplaceHalfIntegral_one_sub {q : ℝ}
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (h : ℝ → ℝ) (1 - t) = (h : ℝ → ℝ) t)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pLaplaceHalfIntegral (h : ℝ → ℝ) (1 - t) = -pLaplaceHalfIntegral (h : ℝ → ℝ) t := by
  dsimp [pLaplaceHalfIntegral]
  have hsub := intervalIntegral.integral_comp_sub_left (f := (h : ℝ → ℝ)) (a := t)
    (b := (1 / 2 : ℝ)) (1 : ℝ)
  have h1 : (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h1] at hsub
  have hcongr : ∫ x in t..(1 / 2 : ℝ), (h : ℝ → ℝ) (1 - x) =
      ∫ x in t..(1 / 2 : ℝ), (h : ℝ → ℝ) x := by
    rcases le_total t (1 / 2) with hle | hge
    · rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp hsymm |>.mono fun s hs hsIoo ↦
          hs ⟨ht0.trans_lt hsIoo.1, hsIoo.2.trans_le (by norm_num)⟩)
    · rw [intervalIntegral.integral_symm (1 / 2) t, intervalIntegral.integral_symm (1 / 2) t,
        intervalIntegral.integral_of_le hge, intervalIntegral.integral_of_le hge,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      congr 1
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp hsymm |>.mono fun s hs hsIoo ↦
          hs ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans_lt hsIoo.1, hsIoo.2.trans_le ht1⟩)
  rw [intervalIntegral.integral_symm (1 / 2) (1 - t), ← hsub, hcongr]

private lemma integral_Ioo_swap {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))) :
    (∫ s in Ioo a b, ∫ t in Ioo a b, f s t) = ∫ t in Ioo a b, ∫ s in Ioo a b, f s t :=
  MeasureTheory.integral_integral_swap hf

/-- **Lemma 4 (representation part, `\eqref{reprezentare J la -1}`)**: for any $h \in L^q(0, 1)$
symmetric with respect to $1/2$, the continuous representative of $J_p^{-1}(I h)$ is given by
$(J_p^{-1} h)(t) = \int_0^t \varphi^{-1}(\mu(s))\,ds$ where
$\mu(s) = \int_s^{1/2} h(\tau)\,d\tau$. -/
theorem contRepr_pLaplaceInv_eq_integral (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (h : ℝ → ℝ) (1 - t) = (h : ℝ → ℝ) t)
    (t : Icc (0 : ℝ) 1) :
    contRepr p hp ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h)) t =
      ∫ s in (0 : ℝ)..t.1, oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) s) := by
  let g : ℝ → ℝ := fun s ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) s)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((oddPowerHomeo hp).symm.continuous.comp_continuousOn
      (continuousOn_pLaplaceHalfIntegral h)).congr fun s _ ↦ rfl
  have hg_odd : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → g (1 - s) = -g s := fun s hs0 hs1 ↦ by
    dsimp [g]; rw [pLaplaceHalfIntegral_one_sub h hsymm hs0 hs1, oddPowerInv_neg hp]
  have hg_int_zero : ∫ s in (0 : ℝ)..1, g s = 0 := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := g) (a := (0 : ℝ)) (b := (1 : ℝ)) 1
    simp only [sub_zero, sub_self] at hsub
    have hcongr : ∫ s in (0 : ℝ)..1, g (1 - s) = ∫ s in (0 : ℝ)..1, -g s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs; exact hg_odd s hs.1 hs.2
    rw [hsub, intervalIntegral.integral_neg] at hcongr
    linarith
  have hg_memLp : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    refine (memLp_top_of_bound ((hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) M ?_).mono_exponent le_top
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hM s (Ioo_subset_Icc_self hs)
  let gLp : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := hg_memLp.toLp g
  have hgLp_int : ∫ s in (0 : ℝ)..1, (gLp : ℝ → ℝ) s = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_congr_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp hg_memLp.coeFn_toLp)).trans ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hg_int_zero]
  let w : W1p0UnitInterval p := ⟨gLp, (mem_d1p0Submodule_unitOpenInterval_iff p gLp).mpr hgLp_int⟩
  suffices hw_eq : (pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h) = w by
    rw [hw_eq, contRepr_apply_eq_intervalIntegral p hp w t,
      intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp hg_memLp.coeFn_toLp |>.mono fun s hs hsIoo ↦
        hs (Ioo_subset_Ioo_right t.2.2 hsIoo))
  apply (pLaplaceHomeomorph p hp).injective
  rw [(pLaplaceHomeomorph p hp).apply_symm_apply]
  ext v
  rw [lpDualEmbedding_apply_intervalIntegral, pLaplaceHomeomorph_apply,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let V : ℝ → ℝ := fun s ↦ contRepr p hp v (projIcc 0 1 zero_le_one s)
  have hLHS : ∫ s in (0 : ℝ)..1,
      |(w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) s| ^ (p - 2) *
        (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) s *
        (v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) s =
      ∫ s in (0 : ℝ)..1, pLaplaceHalfIntegral (h : ℝ → ℝ) s *
        (v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) s := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hg_memLp.coeFn_toLp] with s hs hsIoo
    have hgs : (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) s = g s :=
      hs hsIoo
    rw [hgs]
    have hphi : |g s| ^ (p - 2) * g s = pLaplaceHalfIntegral (h : ℝ → ℝ) s :=
      oddPower_oddPowerInv hp _
    rw [hphi]
  rw [hLHS]
  let vp : ℝ → ℝ := (v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)))
  have hV_eq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → V s = ∫ τ in (0 : ℝ)..s, vp τ := fun s hs0 hs1 ↦ by
    dsimp [V]; rw [projIcc_of_mem zero_le_one ⟨hs0, hs1⟩]
    exact contRepr_apply_eq_intervalIntegral p hp v ⟨s, hs0, hs1⟩
  have hV1 : ∫ τ in (0 : ℝ)..1, vp τ = 0 := intervalIntegral_coe_eq_zero p v
  have hV_right : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → V s = -∫ τ in s..1, vp τ := fun s hs0 hs1 ↦ by
    have hi1 : IntervalIntegrable vp volume 0 s :=
      intervalIntegrable_lp_unitIcc v.1 (left_mem_Icc.mpr zero_le_one) ⟨hs0, hs1⟩
    have hi2 : IntervalIntegrable vp volume s 1 :=
      intervalIntegrable_lp_unitIcc v.1 ⟨hs0, hs1⟩ (right_mem_Icc.mpr zero_le_one)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [hV1, ← hV_eq s hs0 hs1] at hadd
    linarith
  have h_prod_int : Integrable (fun z : ℝ × ℝ ↦ (h : ℝ → ℝ) z.2 * vp z.1)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    simpa only [mul_comm] using
      (integrableOn_lp_unitIoo v.1).mul_prod (integrableOn_lp_unitIoo h)
  have hhalf_left : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), pLaplaceHalfIntegral (h : ℝ → ℝ) s * vp s =
      ∫ τ in (0 : ℝ)..(1 / 2 : ℝ), (h : ℝ → ℝ) τ * V τ := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    let Φ : ℝ → ℝ → ℝ := fun s τ ↦ if s < τ then (h : ℝ → ℝ) τ * vp s else 0
    have h1 : ∫ s in Ioo (0 : ℝ) (1 / 2), pLaplaceHalfIntegral (h : ℝ → ℝ) s * vp s =
        ∫ s in Ioo (0 : ℝ) (1 / 2), ∫ τ in Ioo (0 : ℝ) (1 / 2), Φ s τ := by
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun s hs ↦ ?_)
      have hind : ∫ τ in Ioo (0 : ℝ) (1 / 2), Φ s τ =
          ∫ τ in Ioo (0 : ℝ) (1 / 2),
            (Ioo s (1 / 2)).indicator (fun τ ↦ (h : ℝ → ℝ) τ * vp s) τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        simp only [Φ, indicator, mem_Ioo]
        by_cases hst : s < τ
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hst)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hst, hτ.2⟩))]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hst h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hst h.1))]
      rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_left hs.1.le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
        intervalIntegral.integral_mul_const]
      rfl
    have h2 : ∫ τ in Ioo (0 : ℝ) (1 / 2), (h : ℝ → ℝ) τ * V τ =
        ∫ τ in Ioo (0 : ℝ) (1 / 2), ∫ s in Ioo (0 : ℝ) (1 / 2), Φ s τ := by
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ ↦ ?_)
      have hind : ∫ s in Ioo (0 : ℝ) (1 / 2), Φ s τ =
          ∫ s in Ioo (0 : ℝ) (1 / 2),
            (Ioo (0 : ℝ) τ).indicator (fun s ↦ (h : ℝ → ℝ) τ * vp s) s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        simp only [Φ, indicator, mem_Ioo]
        by_cases hst : s < τ
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hst)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hs.1, hst⟩))]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hst h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hst h.2))]
      rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hτ.2.le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.1.le,
        intervalIntegral.integral_const_mul, hV_eq τ hτ.1.le (hτ.2.le.trans (by norm_num))]
    rw [h1, h2]
    refine integral_Ioo_swap ?_
    refine (h_prod_int.abs.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl)
      (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl))).mono'
      ?_ (Eventually.of_forall fun z ↦ by
        dsimp [Φ, uncurry]; split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _)
    exact ((h_prod_int.aestronglyMeasurable.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl)
      (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl))).indicator
      (measurableSet_lt measurable_fst measurable_snd)).congr (Eventually.of_forall fun z ↦ by
        dsimp [Φ, uncurry]; simp [indicator])
  have hhalf_right : ∫ s in (1 / 2 : ℝ)..1, pLaplaceHalfIntegral (h : ℝ → ℝ) s * vp s =
      ∫ τ in (1 / 2 : ℝ)..1, (h : ℝ → ℝ) τ * V τ := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    let Ψ : ℝ → ℝ → ℝ := fun s τ ↦ if τ < s then -((h : ℝ → ℝ) τ * vp s) else 0
    have h1 : ∫ s in Ioo (1 / 2 : ℝ) 1, pLaplaceHalfIntegral (h : ℝ → ℝ) s * vp s =
        ∫ s in Ioo (1 / 2 : ℝ) 1, ∫ τ in Ioo (1 / 2 : ℝ) 1, Ψ s τ := by
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun s hs ↦ ?_)
      have hind : ∫ τ in Ioo (1 / 2 : ℝ) 1, Ψ s τ =
          ∫ τ in Ioo (1 / 2 : ℝ) 1,
            (Ioo (1 / 2 : ℝ) s).indicator (fun τ ↦ -((h : ℝ → ℝ) τ * vp s)) τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        simp only [Ψ, indicator, mem_Ioo]
        by_cases hτs : τ < s
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hτs)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hτ.1, hτs⟩))]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hτs h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hτs h.2))]
      rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hs.2.le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le,
        intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
      dsimp [pLaplaceHalfIntegral]
      rw [intervalIntegral.integral_symm s (1 / 2)]; ring
    have h2 : ∫ τ in Ioo (1 / 2 : ℝ) 1, (h : ℝ → ℝ) τ * V τ =
        ∫ τ in Ioo (1 / 2 : ℝ) 1, ∫ s in Ioo (1 / 2 : ℝ) 1, Ψ s τ := by
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ ↦ ?_)
      have hind : ∫ s in Ioo (1 / 2 : ℝ) 1, Ψ s τ =
          ∫ s in Ioo (1 / 2 : ℝ) 1, (Ioo τ 1).indicator (fun s ↦ -((h : ℝ → ℝ) τ * vp s)) s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        simp only [Ψ, indicator, mem_Ioo]
        by_cases hτs : τ < s
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hτs)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hτs, hs.2⟩))]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hτs h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hτs h.1))]
      rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_left hτ.1.le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.2.le,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        hV_right τ ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hτ.1.le) hτ.2.le]
      ring
    rw [h1, h2]
    refine integral_Ioo_swap ?_
    refine (h_prod_int.abs.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)
      (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl))).mono'
      ?_ (Eventually.of_forall fun z ↦ by
        dsimp [Ψ, uncurry]; split_ifs
        · rw [abs_neg]
        · rw [abs_zero]; exact abs_nonneg _)
    exact ((h_prod_int.neg.aestronglyMeasurable.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)
      (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl))).indicator
      (measurableSet_lt measurable_snd measurable_fst)).congr (Eventually.of_forall fun z ↦ by
        dsimp [Ψ, uncurry]; simp [indicator])
  have hi_l1 : IntervalIntegrable (fun s : ℝ ↦ pLaplaceHalfIntegral (h : ℝ → ℝ) s * vp s)
      volume 0 (1 / 2) :=
    (intervalIntegrable_lp_unitIcc v.1 (left_mem_Icc.mpr zero_le_one)
      ⟨by norm_num, by norm_num⟩).continuousOn_mul
      ((continuousOn_pLaplaceHalfIntegral h).mono (by
        rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num)))
  have hi_l2 : IntervalIntegrable (fun s : ℝ ↦ pLaplaceHalfIntegral (h : ℝ → ℝ) s * vp s)
      volume (1 / 2) 1 :=
    (intervalIntegrable_lp_unitIcc v.1 ⟨by norm_num, by norm_num⟩
      (right_mem_Icc.mpr zero_le_one)).continuousOn_mul
      ((continuousOn_pLaplaceHalfIntegral h).mono (by
        rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num)))
  have hi_r1 : IntervalIntegrable (fun τ : ℝ ↦ (h : ℝ → ℝ) τ * V τ) volume 0 (1 / 2) :=
    (intervalIntegrable_lp_unitIcc h (left_mem_Icc.mpr zero_le_one)
      ⟨by norm_num, by norm_num⟩).mul_continuousOn
      (((contRepr p hp v).continuous.comp
        (continuous_projIcc (a := (0 : ℝ)) (b := 1))).continuousOn)
  have hi_r2 : IntervalIntegrable (fun τ : ℝ ↦ (h : ℝ → ℝ) τ * V τ) volume (1 / 2) 1 :=
    (intervalIntegrable_lp_unitIcc h ⟨by norm_num, by norm_num⟩
      (right_mem_Icc.mpr zero_le_one)).mul_continuousOn
      (((contRepr p hp v).continuous.comp
        (continuous_projIcc (a := (0 : ℝ)) (b := 1))).continuousOn)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_l1 hi_l2,
    ← intervalIntegral.integral_add_adjacent_intervals hi_r1 hi_r2, hhalf_left, hhalf_right]

/-- **Lemma 3 (`\label{lema positiv si simetric}`)**: if $h \in L^q(0, 1)$ is nonnegative a.e. on
$(0, 1)$ and symmetric with respect to $1/2$, then $J_p^{-1} h$ is nonnegative and symmetric with
respect to $1/2$. -/
theorem contRepr_pLaplaceInv_nonneg (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hnonneg : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (h : ℝ → ℝ) t)
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (h : ℝ → ℝ) (1 - t) = (h : ℝ → ℝ) t)
    (t : Icc (0 : ℝ) 1) :
    0 ≤ contRepr p hp ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h)) t := by
  have hsym_u : ∀ s : Icc (0 : ℝ) 1,
      contRepr p hp ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h))
        ⟨1 - s.1, sub_nonneg.mpr s.2.2, sub_le_self 1 s.2.1⟩ =
      contRepr p hp ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h)) s := by
    intro s
    rw [contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm,
      contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm]
    change ∫ τ in (0 : ℝ)..(1 - s.1), oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ) =
      ∫ τ in (0 : ℝ)..s.1, oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ)
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun τ ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ))
      (a := (0 : ℝ)) (b := s.1) 1
    simp only [sub_zero] at hsub
    have hcongr : ∫ τ in (0 : ℝ)..s.1,
        oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) (1 - τ)) =
        ∫ τ in (0 : ℝ)..s.1, -oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le s.2.1] at hτ
        rw [pLaplaceHalfIntegral_one_sub h hsymm hτ.1 (hτ.2.trans s.2.2), oddPowerInv_neg hp]
    have hg_c : ContinuousOn (fun τ ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ))
        (Icc 0 1) :=
      ((oddPowerHomeo hp).symm.continuous.comp_continuousOn
        (continuousOn_pLaplaceHalfIntegral h)).congr fun _ _ ↦ rfl
    have hi1 : IntervalIntegrable
        (fun τ ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ)) volume 0 (1 - s.1) :=
      (hg_c.mono (Icc_subset_Icc_right (sub_le_self 1 s.2.1))).intervalIntegrable_of_Icc
        (sub_nonneg.mpr s.2.2)
    have hi2 : IntervalIntegrable
        (fun τ ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ)) volume (1 - s.1) 1 :=
      (hg_c.mono (Icc_subset_Icc_left (sub_nonneg.mpr s.2.2))).intervalIntegrable_of_Icc
        (sub_le_self 1 s.2.1)
    have htot : ∫ τ in (0 : ℝ)..1,
        oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ) = 0 := by
      have h0 := contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm 1
      rw [contRepr_one p hp _] at h0; exact h0.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at htot
    rw [← hsub, hcongr, intervalIntegral.integral_neg] at htot
    linarith
  suffices hhalf : ∀ s : Icc (0 : ℝ) (1 / 2),
      0 ≤ contRepr p hp ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h))
        ⟨s.1, s.2.1, s.2.2.trans (by norm_num)⟩ by
    by_cases ht_half : t.1 ≤ 1 / 2
    · exact hhalf ⟨t.1, t.2.1, ht_half⟩
    · push Not at ht_half
      rw [← hsym_u t]
      exact hhalf ⟨1 - t.1, sub_nonneg.mpr t.2.2, by linarith⟩
  intro s
  rw [contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm]
  refine intervalIntegral.integral_nonneg s.2.1 fun τ hτ ↦ oddPowerInv_nonneg ?_
  dsimp [pLaplaceHalfIntegral]
  rw [intervalIntegral.integral_of_le (hτ.2.trans s.2.2), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hnonneg] with x hx hxIoo
  exact hx ⟨lt_of_le_of_lt hτ.1 hxIoo.1, lt_of_lt_of_le hxIoo.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩

/-- Symmetry part of **Lemma 3 (`\label{lema positiv si simetric}`)**: $(J_p^{-1} h)(1 - t) =
(J_p^{-1} h)(t)$ on $[0, 1]$. -/
theorem contRepr_pLaplaceInv_symm (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (h : ℝ → ℝ) (1 - t) = (h : ℝ → ℝ) t)
    (t : Icc (0 : ℝ) 1) :
    contRepr p hp ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h))
      ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ =
    contRepr p hp ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h)) t := by
  rw [contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm,
    contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm]
  change ∫ τ in (0 : ℝ)..(1 - t.1), oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ) =
    ∫ τ in (0 : ℝ)..t.1, oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ)
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun τ ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ))
    (a := (0 : ℝ)) (b := t.1) 1
  simp only [sub_zero] at hsub
  have hcongr : ∫ τ in (0 : ℝ)..t.1,
      oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) (1 - τ)) =
      ∫ τ in (0 : ℝ)..t.1, -oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le t.2.1] at hτ
      rw [pLaplaceHalfIntegral_one_sub h hsymm hτ.1 (hτ.2.trans t.2.2), oddPowerInv_neg hp]
  have hg_c : ContinuousOn (fun τ ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ))
      (Icc 0 1) :=
    ((oddPowerHomeo hp).symm.continuous.comp_continuousOn
      (continuousOn_pLaplaceHalfIntegral h)).congr fun _ _ ↦ rfl
  have hi1 : IntervalIntegrable
      (fun τ ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ)) volume 0 (1 - t.1) :=
    (hg_c.mono (Icc_subset_Icc_right (sub_le_self 1 t.2.1))).intervalIntegrable_of_Icc
      (sub_nonneg.mpr t.2.2)
  have hi2 : IntervalIntegrable
      (fun τ ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ)) volume (1 - t.1) 1 :=
    (hg_c.mono (Icc_subset_Icc_left (sub_nonneg.mpr t.2.2))).intervalIntegrable_of_Icc
      (sub_le_self 1 t.2.1)
  have htot : ∫ τ in (0 : ℝ)..1,
      oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) τ) = 0 := by
    have h0 := contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm 1
    rw [contRepr_one p hp _] at h0; exact h0.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at htot
  rw [← hsub, hcongr, intervalIntegral.integral_neg] at htot
  linarith

/-- **Lemma 4 (concavity part, `\label{lema reprezentare}`)**: if $h \in L^q(0, 1)$ is
symmetric with respect to $1/2$ and nonnegative a.e. on $(0, 1)$, then $J_p^{-1} h$ is concave
on $[0, 1]$. (The monotonicity hypothesis on $(0, 1/2)$ listed in the paper's statement of
Lemma 4 is unused in its proof of concavity and is needed only for Lemma 5.) -/
theorem concaveOn_contRepr_pLaplaceInv (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hnonneg : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (h : ℝ → ℝ) t)
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (h : ℝ → ℝ) (1 - t) = (h : ℝ → ℝ) t) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ contRepr p hp ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h))
        (projIcc 0 1 zero_le_one t)) := by
  let g : ℝ → ℝ := fun s ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) s)
  let w : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((oddPowerHomeo hp).symm.continuous.comp_continuousOn
      (continuousOn_pLaplaceHalfIntegral h)).congr fun _ _ ↦ rfl
  have h_eq : EqOn (fun t ↦ contRepr p hp
      ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h))
        (projIcc 0 1 zero_le_one t))
      w (Icc 0 1) := fun t ht ↦ by
    dsimp only [w]
    rw [projIcc_of_mem zero_le_one ht]
    exact contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm ⟨t, ht⟩
  refine ConcaveOn.congr ?_ h_eq.symm
  have hw_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w (g t) t := fun t ht ↦ by
    have hsm : StronglyMeasurableAtFilter g (𝓝 t) volume := by
      have hsm_within := ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioo t (μ := volume))
      rwa [isOpen_Ioo.nhdsWithin_eq ht] at hsm_within
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      hsm (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hw_cont : ContinuousOn w (Icc 0 1) := by
    have hint : IntegrableOn g (uIcc (0 : ℝ) 1) volume := by
      rw [uIcc_of_le zero_le_one]; exact hg_cont.integrableOn_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le zero_le_one] at hc
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) hw_cont
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hw_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun a ha b hb hab ↦ ?_)
  rw [interior_Icc] at ha hb
  rw [(hw_deriv a ha).deriv, (hw_deriv b hb).deriv]
  refine (strictMono_oddPowerInv hp).monotone ?_
  dsimp [pLaplaceHalfIntegral]
  have hi_ab : IntervalIntegrable (h : ℝ → ℝ) volume a b :=
    intervalIntegrable_lp_unitIcc h (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
  have hi_b : IntervalIntegrable (h : ℝ → ℝ) volume b (1 / 2) :=
    intervalIntegrable_lp_unitIcc h (Ioo_subset_Icc_self hb) ⟨by norm_num, by norm_num⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_ab hi_b]
  suffices 0 ≤ ∫ s in a..b, (h : ℝ → ℝ) s by linarith
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hnonneg] with s hs hsIoo
  exact hs ⟨lt_trans ha.1 hsIoo.1, lt_trans hsIoo.2 hb.2⟩

/-- **Lemma 5 (`\label{lema harnack}`)**: if $h \in L^q(0, 1)$ is nonnegative a.e. on $(0, 1)$,
symmetric with respect to $1/2$, and nondecreasing a.e. on $(0, 1/2)$, then for every
$t \in [0, 1/2]$, $(J_p^{-1} h)(t) \ge \phi(t) \|J_p^{-1} h\|_{1,p}$. -/
theorem harnack_ineq_pLaplaceInv (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hnonneg : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (h : ℝ → ℝ) t)
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (h : ℝ → ℝ) (1 - t) = (h : ℝ → ℝ) t)
    (hmono : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)), s ≤ t → (h : ℝ → ℝ) s ≤ (h : ℝ → ℝ) t)
    (t : Icc (0 : ℝ) (1 / 2)) :
    harnackWeight p t.1 * ‖(pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h)‖ ≤
      contRepr p hp ((pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h))
        ⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  let μ₀ : ℝ := pLaplaceHalfIntegral (h : ℝ → ℝ) 0
  have hμ₀_nonneg : 0 ≤ μ₀ := by
    dsimp [μ₀, pLaplaceHalfIntegral]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hnonneg] with s hs hsIoo
    exact hs ⟨hsIoo.1, hsIoo.2.trans (by norm_num)⟩
  have hμ_bound : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      (1 - 2 * s) * μ₀ ≤ pLaplaceHalfIntegral (h : ℝ → ℝ) s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [μ₀]
    · rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · simp [pLaplaceHalfIntegral]
      · have hsplit : μ₀ = (∫ τ in (0 : ℝ)..s, (h : ℝ → ℝ) τ) +
            pLaplaceHalfIntegral (h : ℝ → ℝ) s := by
          dsimp [μ₀, pLaplaceHalfIntegral]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_lp_unitIcc h (left_mem_Icc.mpr zero_le_one)
              ⟨hs.1, hs.2.trans (by norm_num)⟩)
            (intervalIntegrable_lp_unitIcc h ⟨hs.1, hs.2.trans (by norm_num)⟩
              ⟨by norm_num, by norm_num⟩)).symm
        let A : ℝ := ∫ τ in (0 : ℝ)..s, (h : ℝ → ℝ) τ
        let B : ℝ := pLaplaceHalfIntegral (h : ℝ → ℝ) s
        have hcross : (1 / 2 - s) * A ≤ s * B := by
          have hA_eq : A = ∫ x in Ioo (0 : ℝ) s, (h : ℝ → ℝ) x := by
            dsimp [A]; rw [intervalIntegral.integral_of_le hs0.le, integral_Ioc_eq_integral_Ioo]
          have hB_eq : B = ∫ y in Ioo s (1 / 2), (h : ℝ → ℝ) y := by
            dsimp [B, pLaplaceHalfIntegral]
            rw [intervalIntegral.integral_of_le hs2.le, integral_Ioc_eq_integral_Ioo]
          have hintA : IntegrableOn (h : ℝ → ℝ) (Ioo (0 : ℝ) s) :=
            (integrableOn_lp_unitIoo h).mono_set
              (Ioo_subset_Ioo_right (hs2.le.trans (by norm_num)))
          have hintB : IntegrableOn (h : ℝ → ℝ) (Ioo s (1 / 2)) :=
            (integrableOn_lp_unitIoo h).mono_set (Ioo_subset_Ioo hs0.le (by norm_num))
          have hvol1 : (volume.restrict (Ioo (0 : ℝ) s)) univ = ENNReal.ofReal s := by
            rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
          have hvol2 : (volume.restrict (Ioo s (1 / 2))) univ = ENNReal.ofReal (1 / 2 - s) := by
            rw [Measure.restrict_apply_univ, Real.volume_Ioo]
          have hinner : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) s),
              (1 / 2 - s) * (h : ℝ → ℝ) x ≤ B := by
            have hae_x : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) s),
                ∀ᵐ y ∂volume.restrict (Ioo s (1 / 2)), (h : ℝ → ℝ) x ≤ (h : ℝ → ℝ) y := by
              have h1 := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hs2.le) le_rfl) hmono
              filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
              have h2 := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hs0.le) le_rfl) hx
              filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with y hy hyIoo
              exact hy (hxIoo.2.le.trans hyIoo.1.le)
            filter_upwards [hae_x] with x hx
            have hmono_int := integral_mono_ae (integrableOn_const (hs := by simp)) hintB hx
            rw [integral_const, Measure.real, hvol2, ENNReal.toReal_ofReal (by linarith),
              smul_eq_mul, ← hB_eq] at hmono_int
            exact hmono_int
          have houter := integral_mono_ae (hintA.const_mul (1 / 2 - s))
            (integrableOn_const (hs := by simp)) hinner
          rw [integral_const_mul, ← hA_eq, integral_const, Measure.real, hvol1,
            ENNReal.toReal_ofReal hs0.le, smul_eq_mul] at houter
          exact houter
        change (1 - 2 * s) * μ₀ ≤ B
        rw [hsplit]
        change (1 - 2 * s) * (A + B) ≤ B
        linarith
  let u_h : W1p0UnitInterval p := (pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h)
  have hpoint : harnackWeight p t.1 * (μ₀ ^ (1 / (p - 1))) ≤ contRepr p hp u_h
      ⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩ := by
    rw [contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm, harnackWeight_def,
      ← intervalIntegral.integral_mul_const]
    have hg_cont : ContinuousOn (fun s ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) s))
        (Icc 0 1) :=
      ((oddPowerHomeo hp).symm.continuous.comp_continuousOn
        (continuousOn_pLaplaceHalfIntegral h)).congr fun _ _ ↦ rfl
    refine intervalIntegral.integral_mono_on t.2.1
      ((intervalIntegrable_harnackIntegrand p hp (left_mem_Icc.mpr (by norm_num)) t.2).mul_const _)
      ((hg_cont.mono (Icc_subset_Icc_right
        (t.2.2.trans (by norm_num)))).intervalIntegrable_of_Icc t.2.1)
      fun s hs ↦ ?_
    have hs_half : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans t.2.2⟩
    rw [oddPowerInv_of_nonneg ((mul_nonneg (by linarith [hs_half.2]) hμ₀_nonneg).trans
      (hμ_bound s hs_half)), ← Real.mul_rpow (by linarith [hs_half.2]) hμ₀_nonneg]
    exact Real.rpow_le_rpow (mul_nonneg (by linarith [hs_half.2]) hμ₀_nonneg)
      (hμ_bound s hs_half) (one_div_nonneg.mpr hp1.le)
  have hnorm_le : ‖u_h‖ ≤ μ₀ ^ (1 / (p - 1)) := by
    let g : ℝ → ℝ := fun s ↦ oddPowerInv p (pLaplaceHalfIntegral (h : ℝ → ℝ) s)
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      ((oddPowerHomeo hp).symm.continuous.comp_continuousOn
        (continuousOn_pLaplaceHalfIntegral h)).congr fun _ _ ↦ rfl
    have hg_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ μ₀ ^ (1 / (p - 1)) := by
      have hhalf_b : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖g x‖ ≤ μ₀ ^ (1 / (p - 1)) := fun x hx ↦ by
        have hμx_nn : 0 ≤ pLaplaceHalfIntegral (h : ℝ → ℝ) x := by
          dsimp [pLaplaceHalfIntegral]
          rw [intervalIntegral.integral_of_le hx.2, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_nonneg_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hnonneg] with y hy hyIoo
          exact hy ⟨lt_of_le_of_lt hx.1 hyIoo.1, hyIoo.2.trans (by norm_num)⟩
        have hμx_le : pLaplaceHalfIntegral (h : ℝ → ℝ) x ≤ μ₀ := by
          dsimp [μ₀, pLaplaceHalfIntegral]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_lp_unitIcc h (left_mem_Icc.mpr zero_le_one)
              ⟨hx.1, hx.2.trans (by norm_num)⟩)
            (intervalIntegrable_lp_unitIcc h ⟨hx.1, hx.2.trans (by norm_num)⟩
              ⟨by norm_num, by norm_num⟩)]
          suffices 0 ≤ ∫ y in (0 : ℝ)..x, (h : ℝ → ℝ) y by linarith
          rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_nonneg_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hnonneg] with y hy hyIoo
          exact hy ⟨hyIoo.1, lt_of_lt_of_le hyIoo.2 (hx.2.trans (by norm_num))⟩
        rw [Real.norm_eq_abs]
        dsimp [g]
        rw [oddPowerInv_of_nonneg hμx_nn, abs_of_nonneg (Real.rpow_nonneg hμx_nn _)]
        exact Real.rpow_le_rpow hμx_nn hμx_le (one_div_nonneg.mpr hp1.le)
      intro s hs
      by_cases hs_half : s ≤ 1 / 2
      · exact hhalf_b s ⟨hs.1, hs_half⟩
      · push Not at hs_half
        have h1s : 1 - s ∈ Icc (0 : ℝ) (1 / 2) := ⟨sub_nonneg.mpr hs.2, by linarith⟩
        have hgs : g s = -g (1 - s) := by
          dsimp [g]
          rw [pLaplaceHalfIntegral_one_sub h hsymm hs.1 hs.2, oddPowerInv_neg hp, neg_neg]
        rw [hgs, norm_neg]
        exact hhalf_b (1 - s) h1s
    let u_grad : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := u_h.1
    have hae_grad : (u_grad : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      filter_upwards [ae_hasDerivAt_contRepr p hp u_h] with s hs_deriv hsIoo
      have hd1 := hs_deriv hsIoo
      have hsm : StronglyMeasurableAtFilter g (𝓝 s) volume := by
        have hsm_within := ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioo s (μ := volume))
        rwa [isOpen_Ioo.nhdsWithin_eq hsIoo] at hsm_within
      have hd2 : HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..τ, g x) (g s) s :=
        intervalIntegral.integral_hasDerivAt_right
          ((hg_cont.mono (Icc_subset_Icc_right hsIoo.2.le)).intervalIntegrable_of_Icc hsIoo.1.le)
          hsm (hg_cont.continuousAt (Icc_mem_nhds hsIoo.1 hsIoo.2))
      have hev : (fun τ ↦ contRepr p hp u_h (projIcc 0 1 zero_le_one τ)) =ᶠ[𝓝 s]
          fun τ ↦ ∫ x in (0 : ℝ)..τ, g x := by
        filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2] with τ hτ
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hτ)]
        exact contRepr_pLaplaceInv_eq_integral p q hp hq hpq h hsymm ⟨τ, Ioo_subset_Icc_self hτ⟩
      exact hd1.unique (hd2.congr_of_eventuallyEq hev)
    change ‖u_grad‖ ≤ μ₀ ^ (1 / (p - 1))
    have hvol : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
    have hle_e := eLpNorm_le_of_ae_bound (f := (u_grad : ℝ → ℝ)) (p := ENNReal.ofReal p)
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (C := μ₀ ^ (1 / (p - 1)))
      (Lp.aestronglyMeasurable u_grad) <| by
        refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_grad] with s hs hsIoo
        rw [hs hsIoo]
        exact hg_bound s (Ioo_subset_Icc_self hsIoo)
    rw [Lp.norm_def]
    calc (eLpNorm u_grad (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))).toReal
        ≤ (ENNReal.ofReal (μ₀ ^ (1 / (p - 1))) *
            (volume.restrict (Ioo (0 : ℝ) 1)) univ ^ (1 / p)).toReal := by
          refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_
          · rw [hvol]; simp
          · simpa [ENNReal.toReal_ofReal hp0.le, mul_comm] using hle_e
      _ = μ₀ ^ (1 / (p - 1)) := by
          rw [hvol, ENNReal.one_rpow, mul_one,
            ENNReal.toReal_ofReal (Real.rpow_nonneg hμ₀_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hnorm_le
    (harnackWeight_nonneg t.2.1 t.2.2)).trans hpoint

/-- **Cone invariance (`J_p^{-1} h ∈ K`)**: if $h \in L^q(0, 1)$ is nonnegative a.e. on
$(0, 1)$, symmetric with respect to $1/2$, and nondecreasing a.e. on $(0, 1/2)$, then
$J_p^{-1}(I h) \in K$. -/
theorem pLaplaceInv_mem_pLaplaceCone (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hnonneg : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (h : ℝ → ℝ) t)
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (h : ℝ → ℝ) (1 - t) = (h : ℝ → ℝ) t)
    (hmono : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)), s ≤ t → (h : ℝ → ℝ) s ≤ (h : ℝ → ℝ) t) :
    (pLaplaceHomeomorph p hp).symm (lpDualEmbedding p q hp hq hpq h) ∈ pLaplaceCone p hp :=
  ⟨contRepr_pLaplaceInv_nonneg p q hp hq hpq h hnonneg hsymm,
    concaveOn_contRepr_pLaplaceInv p q hp hq hpq h hnonneg hsymm,
    contRepr_pLaplaceInv_symm p q hp hq hpq h hsymm,
    harnack_ineq_pLaplaceInv p q hp hq hpq h hnonneg hsymm hmono⟩

end Papers.arxiv_2512_05055
