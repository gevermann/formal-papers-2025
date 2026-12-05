module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part B", arXiv:2501.14235v1, https://arxiv.org/abs/2501.14235. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2501_14235.MaximalOperators
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weak-Type (1, 1), Strong-Type (p, p), and Bellman Scaling Inequalities

This module formalizes the classical maximal-operator inequalities and scaling invariance stated
in Section 1 of Eleftherios N. Nikolidakis, "On a constant related to the Bellman function of
three integral variables of the dyadic maximal operator: Part B" (`arXiv:2501.14235v1`):

1. **Sharpened weak-type $(1, 1)$ inequality (`eq:0p2`)**: via maximal dyadic-cube selection,
   $\lambda |\{\mathcal{M}_d \varphi > \lambda\}| \le \int_{\{\mathcal{M}_d \varphi > \lambda\}}
   |\varphi|$ (`mul_volume_lt_dyadicMaximalOp_le`) and its real Lebesgue / Bochner $L^1$ form
   (`volume_real_lt_dyadicMaximalOp_le`).
2. **Strong-type $(p, p)$ inequality (`eq:0p3`)**: $\|\mathcal{M}_d \varphi\|_p \le
   \frac{p}{p - 1} \|\varphi\|_p$ for $p > 1$, proved via the layer-cake formula, Fubini's
   theorem, Hölder's inequality, and monotone truncation (`lintegral_rpow_dyadicMaximalOp_le`,
   `eLpNorm_dyadicMaximalOp_le`, `memLp_dyadicMaximalOp`, `eLpNorm_toReal_dyadicMaximalOp_le`,
   `memLp_toReal_dyadicMaximalOp`, and `norm_toLp_toReal_dyadicMaximalOp_le`).
3. **Scaling invariance of `bellmanLpCube` (`eq:0p4`)**: for every dyadic cube $Q$,
   $B_p^Q(f, F) = B_p^{[0, 1)^n}(f, F)$ (`bellmanLpCube_dyadicCube_eq_unitIcoCube`).

## Main declarations

* `Papers.arxiv_2501_14235.mul_volume_lt_dyadicMaximalOp_le`,
  `Papers.arxiv_2501_14235.volume_real_lt_dyadicMaximalOp_le`.
* `Papers.arxiv_2501_14235.lintegral_rpow_dyadicMaximalOp_le`,
  `Papers.arxiv_2501_14235.eLpNorm_dyadicMaximalOp_le`,
  `Papers.arxiv_2501_14235.memLp_dyadicMaximalOp`,
  `Papers.arxiv_2501_14235.eLpNorm_toReal_dyadicMaximalOp_le`,
  `Papers.arxiv_2501_14235.memLp_toReal_dyadicMaximalOp`,
  `Papers.arxiv_2501_14235.norm_toLp_toReal_dyadicMaximalOp_le`.
* `Papers.arxiv_2501_14235.bellmanLpCube_dyadicCube_eq_unitIcoCube`.

## Source correspondence

* `main.tex`, Section 1 (`sec:0`, lines 71–92):
  - `eq:0p2`: `mul_volume_lt_dyadicMaximalOp_le`, `volume_real_lt_dyadicMaximalOp_le`.
  - `eq:0p3`: `lintegral_rpow_dyadicMaximalOp_le`, `eLpNorm_dyadicMaximalOp_le`,
    `memLp_dyadicMaximalOp`, `eLpNorm_toReal_dyadicMaximalOp_le`,
    `memLp_toReal_dyadicMaximalOp`, `norm_toLp_toReal_dyadicMaximalOp_le`.
  - `eq:0p4` scaling remark (lines 91–92): `bellmanLpCube_dyadicCube_eq_unitIcoCube`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_14235

private lemma volume_dyadicCube_ne_zero (n N : ℕ) (k : Fin n → ℤ) :
    volume (MeasureTheory.dyadicCube n N k) ≠ 0 := by
  rw [MeasureTheory.volume_dyadicCube]
  exact (ENNReal.ofReal_pos.mpr (pow_pos (MeasureTheory.dyadicScale_pos N) n)).ne'

private lemma volume_dyadicCube_ne_top (n N : ℕ) (k : Fin n → ℤ) :
    volume (MeasureTheory.dyadicCube n N k) ≠ ⊤ := by
  rw [MeasureTheory.volume_dyadicCube]
  exact ENNReal.ofReal_ne_top

/-! ### 1. Weak-Type (1, 1) Inequality (`eq:0p2`) -/

section WeakType

/-- Sharpened weak-type `(1, 1)` inequality (`eq:0p2`) for `dyadicMaximalOp` in `ℝ≥0∞`. -/
theorem mul_volume_lt_dyadicMaximalOp_le (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (a : ℝ≥0∞) :
    a * volume {x | a < dyadicMaximalOp n φ x} ≤
      ∫⁻ u in {x | a < dyadicMaximalOp n φ x}, ENNReal.ofReal |φ u| ∂volume := by
  classical
  let P : ℕ → (Fin n → ℤ) → Prop := fun N k ↦
    a < ⨍⁻ u in MeasureTheory.dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume
  let maxPairs : Set (ℕ × (Fin n → ℤ)) :=
    {p | P p.1 p.2 ∧ ∀ N' < p.1, ∀ k',
      ¬ (MeasureTheory.dyadicCube n p.1 p.2 ⊆ MeasureTheory.dyadicCube n N' k' ∧ P N' k')}
  have hcov : {x | a < dyadicMaximalOp n φ x} =
      ⋃ p ∈ maxPairs, MeasureTheory.dyadicCube n p.1 p.2 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Prod.exists]
    constructor
    · intro hx
      obtain ⟨N, k, hxk, hP⟩ := lt_dyadicMaximalOp_iff.mp hx
      have hEx : ∃ M : ℕ, P M (MeasureTheory.dyadicIndex n M x) := by
        refine ⟨N, ?_⟩
        rwa [MeasureTheory.dyadicIndex_eq_of_mem hxk]
      let N₀ := Nat.find hEx
      let k₀ := MeasureTheory.dyadicIndex n N₀ x
      refine ⟨N₀, k₀, ⟨Nat.find_spec hEx, ?_⟩, MeasureTheory.mem_dyadicCube_dyadicIndex n N₀ x⟩
      rintro N' hN' k' ⟨hsub, hP'⟩
      have hx' : x ∈ MeasureTheory.dyadicCube n N' k' :=
        hsub (MeasureTheory.mem_dyadicCube_dyadicIndex n N₀ x)
      rw [← MeasureTheory.dyadicIndex_eq_of_mem hx'] at hP'
      exact Nat.find_min hEx hN' hP'
    · rintro ⟨N, k, ⟨hP, _⟩, hxk⟩
      exact lt_of_lt_of_le hP (setLAverage_le_dyadicMaximalOp n φ hxk)
  have hdisj : maxPairs.PairwiseDisjoint (fun p ↦ MeasureTheory.dyadicCube n p.1 p.2) := by
    rintro ⟨N₁, k₁⟩ hp₁ ⟨N₂, k₂⟩ hp₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    dsimp only at hx₁ hx₂
    rcases lt_trichotomy N₁ N₂ with hlt | rfl | hgt
    · rcases MeasureTheory.dyadicCube_subset_or_disjoint hlt.le
          (k₁ := k₁) (k₂ := k₂) with hsub | hdisj
      · exact hp₂.2 N₁ hlt k₁ ⟨hsub, hp₁.1⟩
      · exact Set.disjoint_left.mp hdisj hx₂ hx₁
    · have hk : k₁ = k₂ := by
        rw [← MeasureTheory.dyadicIndex_eq_of_mem hx₁, ← MeasureTheory.dyadicIndex_eq_of_mem hx₂]
      exact hne (Prod.ext rfl hk)
    · rcases MeasureTheory.dyadicCube_subset_or_disjoint hgt.le
          (k₁ := k₂) (k₂ := k₁) with hsub | hdisj
      · exact hp₁.2 N₂ hgt k₂ ⟨hsub, hp₂.1⟩
      · exact Set.disjoint_left.mp hdisj hx₁ hx₂
  have hmeas : ∀ p ∈ maxPairs, MeasurableSet (MeasureTheory.dyadicCube n p.1 p.2) :=
    fun p _ ↦ MeasureTheory.measurableSet_dyadicCube n p.1 p.2
  rw [hcov, measure_biUnion (Set.to_countable _) hdisj hmeas, ← ENNReal.tsum_mul_left,
    lintegral_biUnion (Set.to_countable _) hmeas hdisj]
  refine tsum_le_tsum fun p ↦ ?_
  have hle : a ≤ ⨍⁻ u in MeasureTheory.dyadicCube n p.1.1 p.1.2, ENNReal.ofReal |φ u| ∂volume :=
    p.2.1.le
  rw [setLAverage_eq] at hle
  calc a * volume (MeasureTheory.dyadicCube n p.1.1 p.1.2)
      ≤ ((∫⁻ u in MeasureTheory.dyadicCube n p.1.1 p.1.2, ENNReal.ofReal |φ u| ∂volume) /
          volume (MeasureTheory.dyadicCube n p.1.1 p.1.2)) *
            volume (MeasureTheory.dyadicCube n p.1.1 p.1.2) := by gcongr
    _ = ∫⁻ u in MeasureTheory.dyadicCube n p.1.1 p.1.2, ENNReal.ofReal |φ u| ∂volume :=
        ENNReal.div_mul_cancel (volume_dyadicCube_ne_zero n p.1.1 p.1.2)
          (volume_dyadicCube_ne_top n p.1.1 p.1.2)

/-- Weak-type `(1, 1)` inequality (`eq:0p2`) for `dyadicMaximalOp` in real Lebesgue measure and
Bochner integral for `φ ∈ L^1(ℝ^n)` and `0 < lam`. -/
theorem volume_real_lt_dyadicMaximalOp_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : Integrable φ volume) {lam : ℝ} (hlam : 0 < lam) :
    volume.real {x | ENNReal.ofReal lam < dyadicMaximalOp n φ x} ≤
      (1 / lam) * ∫ u in {x | ENNReal.ofReal lam < dyadicMaximalOp n φ x}, |φ u| ∂volume := by
  let E : Set (Fin n → ℝ) := {x | ENNReal.ofReal lam < dyadicMaximalOp n φ x}
  have hweak := mul_volume_lt_dyadicMaximalOp_le n φ (ENNReal.ofReal lam)
  have hlam_pos : 0 < ENNReal.ofReal lam := ENNReal.ofReal_pos.mpr hlam
  have h_top : ∫⁻ u in E, ENNReal.ofReal |φ u| ∂volume < ⊤ := by
    simp_rw [← Real.eNorm_eq_ofReal_abs]
    exact (setLIntegral_le_lintegral _ _).trans_lt hφ.hasFiniteIntegral
  have hE_lt_top : volume E < ⊤ := by
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    have hmul_top : ENNReal.ofReal lam * volume E = ⊤ := by
      rw [hge, ENNReal.mul_top hlam_pos.ne']
    rw [hmul_top, top_le_iff] at hweak
    exact h_top.ne hweak
  have hint_E : IntegrableOn (fun u ↦ |φ u|) E volume := hφ.abs.integrableOn
  have hnn : 0 ≤ᵐ[volume.restrict E] fun u ↦ |φ u| := ae_of_all _ fun u ↦ abs_nonneg (φ u)
  have heq_int : ∫⁻ u in E, ENNReal.ofReal |φ u| ∂volume =
      ENNReal.ofReal (∫ u in E, |φ u| ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hint_E hnn).symm
  have hvol_eq : volume E = ENNReal.ofReal (volume.real E) :=
    (ENNReal.ofReal_toReal hE_lt_top.ne).symm
  have hint_nonneg : 0 ≤ ∫ u in E, |φ u| ∂volume :=
    integral_nonneg fun u ↦ abs_nonneg (φ u)
  rw [heq_int, hvol_eq, ← ENNReal.ofReal_mul hlam.le,
    ENNReal.ofReal_le_ofReal_iff hint_nonneg] at hweak
  calc volume.real E ≤ (∫ u in E, |φ u| ∂volume) / lam := (le_div_iff₀' hlam).mpr hweak
    _ = (1 / lam) * ∫ u in E, |φ u| ∂volume := by ring

end WeakType

/-! ### 2. Strong-Type (p, p) Inequality (`eq:0p3`) -/

section StrongType

private lemma lintegral_rpow_dyadicMaximalOp_le_of_bdd {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : Measurable g) {m : ℕ} (hgm : ∀ u, |g u| ≤ m)
    (hg_l1 : ∫⁻ u, ENNReal.ofReal |g u| ∂volume < ⊤) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, (dyadicMaximalOp n g x) ^ p ∂volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ u, ENNReal.ofReal |g u| ^ p ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set u := dyadicMaximalOp n g
  have hu : Measurable u := measurable_dyadicMaximalOp n g
  have hu_le : ∀ x, u x ≤ ENNReal.ofReal m := by
    intro x
    refine dyadicMaximalOp_le fun N k _ ↦ ?_
    calc ⨍⁻ v in MeasureTheory.dyadicCube n N k, ENNReal.ofReal |g v| ∂volume
        ≤ ⨍⁻ _ in MeasureTheory.dyadicCube n N k, ENNReal.ofReal (m : ℝ) ∂volume :=
          setLAverage_mono_ae _ (ae_of_all _ fun v ↦ ENNReal.ofReal_le_ofReal (hgm v))
      _ = ENNReal.ofReal m :=
          setLAverage_const (volume_dyadicCube_ne_zero n N k) (volume_dyadicCube_ne_top n N k)
            (ENNReal.ofReal (m : ℝ))
  set I := ∫⁻ x, u x ^ p ∂volume
  have hg_abs : Measurable (fun v ↦ ENNReal.ofReal |g v|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg)
  have hI_top : I ≠ ⊤ := by
    have hslice_le : ∀ t ∈ Ioi (0 : ℝ),
        volume {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) ≤
          (Ioo (0 : ℝ) m).indicator
            (fun t ↦ (∫⁻ v, ENNReal.ofReal |g v| ∂volume) * ENNReal.ofReal (t ^ (p - 2))) t := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      by_cases htm : t < (m : ℝ)
      · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht, htm⟩)]
        have hweak := (mul_volume_lt_dyadicMaximalOp_le n g (ENNReal.ofReal t)).trans
          (setLIntegral_le_lintegral _ _)
        have hpow : t ^ (p - 1) = t * t ^ (p - 2) := by
          rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht, Real.rpow_one]
        calc volume {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1))
            = (ENNReal.ofReal t * volume {x | ENNReal.ofReal t < u x}) *
                ENNReal.ofReal (t ^ (p - 2)) := by
              rw [hpow, ENNReal.ofReal_mul ht.le]; ring
          _ ≤ (∫⁻ v, ENNReal.ofReal |g v| ∂volume) * ENNReal.ofReal (t ^ (p - 2)) := by gcongr
      · have hempty : {x | ENNReal.ofReal t < u x} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (hu_le x).trans (ENNReal.ofReal_le_ofReal (not_lt.mp htm))
        rw [hempty, measure_empty, zero_mul]
        positivity
    have hI_eq := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume hu.aemeasurable hp0
    have hbound :
        ∫⁻ t in Ioi (0 : ℝ),
            volume {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) ∂volume ≤
          (∫⁻ v, ENNReal.ofReal |g v| ∂volume) *
            ∫⁻ t in Ioo (0 : ℝ) m, ENNReal.ofReal (t ^ (p - 2)) ∂volume := by
      calc ∫⁻ t in Ioi (0 : ℝ),
              volume {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) ∂volume
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              (Ioo (0 : ℝ) m).indicator
                (fun t ↦ (∫⁻ v, ENNReal.ofReal |g v| ∂volume) *
                  ENNReal.ofReal (t ^ (p - 2))) t ∂volume :=
            setLIntegral_mono' measurableSet_Ioi hslice_le
        _ = ∫⁻ t in Ioo (0 : ℝ) m,
              (∫⁻ v, ENNReal.ofReal |g v| ∂volume) * ENNReal.ofReal (t ^ (p - 2)) ∂volume := by
            rw [lintegral_indicator measurableSet_Ioo,
              Measure.restrict_restrict measurableSet_Ioo,
              Set.inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        _ = (∫⁻ v, ENNReal.ofReal |g v| ∂volume) *
              ∫⁻ t in Ioo (0 : ℝ) m, ENNReal.ofReal (t ^ (p - 2)) ∂volume :=
            lintegral_const_mul _ (by fun_prop)
    have hint_t : ∫⁻ t in Ioo (0 : ℝ) m, ENNReal.ofReal (t ^ (p - 2)) ∂volume =
        ENNReal.ofReal ((m : ℝ) ^ (p - 1) / (p - 1)) := by
      have h := TauCeti.lintegral_ofReal_rpow_Ioo (s := p - 2) (by linarith) (Nat.cast_nonneg m)
      simpa [show p - 2 + 1 = p - 1 by ring] using h
    have hfin : I < ⊤ := by
      have hI_le : I ≤ ENNReal.ofReal p *
          ((∫⁻ v, ENNReal.ofReal |g v| ∂volume) *
            ENNReal.ofReal ((m : ℝ) ^ (p - 1) / (p - 1))) := by
        dsimp only [I]
        rw [hI_eq]
        gcongr
        exact hint_t ▸ hbound
      exact hI_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top hg_l1 ENNReal.ofReal_lt_top))
    exact hfin.ne
  let S : Set (ℝ × (Fin n → ℝ)) := {z | ENNReal.ofReal z.1 < u z.2}
  let G : ℝ × (Fin n → ℝ) → ℝ≥0∞ :=
    S.indicator fun z ↦ ENNReal.ofReal (z.1 ^ (p - 2)) * ENNReal.ofReal |g z.2|
  have hG_meas : Measurable G :=
    (((measurable_fst.pow measurable_const).ennreal_ofReal).mul
      (hg_abs.comp measurable_snd)).indicator
      (measurableSet_lt measurable_fst.ennreal_ofReal (hu.comp measurable_snd))
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      volume {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ∫⁻ x, G (t, x) ∂volume := fun t (ht : 0 < t) ↦ by
    have hweak := mul_volume_lt_dyadicMaximalOp_le n g (ENNReal.ofReal t)
    have hSt : MeasurableSet {x | ENNReal.ofReal t < u x} := measurableSet_lt measurable_const hu
    have hG_t : ∫⁻ x, G (t, x) ∂volume = ENNReal.ofReal (t ^ (p - 2)) *
        ∫⁻ x in {x | ENNReal.ofReal t < u x}, ENNReal.ofReal |g x| ∂volume := by
      rw [← lintegral_indicator hSt, ← lintegral_const_mul _ (hg_abs.indicator hSt)]
      exact lintegral_congr fun x ↦ by by_cases hx : ENNReal.ofReal t < u x <;> simp [G, S, hx]
    have hpow : t ^ (p - 1) = t * t ^ (p - 2) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht, Real.rpow_one]
    calc volume {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1))
        = (ENNReal.ofReal t * volume {x | ENNReal.ofReal t < u x}) *
            ENNReal.ofReal (t ^ (p - 2)) := by
          rw [hpow, ENNReal.ofReal_mul ht.le]; ring
      _ ≤ (∫⁻ x in {x | ENNReal.ofReal t < u x}, ENNReal.ofReal |g x| ∂volume) *
            ENNReal.ofReal (t ^ (p - 2)) := by gcongr
      _ = ∫⁻ x, G (t, x) ∂volume := by rw [hG_t, mul_comm]
  have hinner : ∀ x, ∫⁻ t in Ioi (0 : ℝ), G (t, x) ∂volume =
      ENNReal.ofReal (1 / (p - 1)) * u x ^ (p - 1) * ENNReal.ofReal |g x| := fun x ↦ by
    let cut : ℝ → ℝ≥0∞ := {t : ℝ | ENNReal.ofReal (1 * t) < u x}.indicator
      (fun t ↦ ENNReal.ofReal (t ^ (p - 2)))
    have hcut_m : Measurable cut := ((measurable_id.pow measurable_const).ennreal_ofReal).indicator
      (measurableSet_lt ((measurable_id.const_mul 1).ennreal_ofReal) measurable_const)
    simp_rw [fun t ↦ show G (t, x) = cut t * ENNReal.ofReal |g x| by
      by_cases ht : ENNReal.ofReal t < u x <;> simp [G, S, cut, ht]]
    rw [lintegral_mul_const _ hcut_m,
      TauCeti.lintegral_indicator_ofReal_rpow_Ioi (by linarith) one_pos (u x)]
    simp [show p - 2 + 1 = p - 1 by ring]
  have hcake : I ≤ ENNReal.ofReal (p / (p - 1)) *
      ∫⁻ x, ENNReal.ofReal |g x| * u x ^ (p - 1) ∂volume := by
    calc I = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          volume {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) ∂volume :=
        TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume hu.aemeasurable hp0
      _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, G (t, x) ∂volume ∂volume :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hslice) _
      _ = ENNReal.ofReal (p / (p - 1)) *
            ∫⁻ x, ENNReal.ofReal |g x| * u x ^ (p - 1) ∂volume := by
        rw [lintegral_lintegral_swap (f := fun t x ↦ G (t, x)) hG_meas.aemeasurable]
        simp_rw [hinner, mul_assoc, mul_comm (u _ ^ (p - 1))]
        rw [lintegral_const_mul _ (f := fun x ↦ ENNReal.ofReal |g x| * u x ^ (p - 1))
            (hg_abs.mul (hu.pow_const (p - 1))),
          ← mul_assoc, ← ENNReal.ofReal_mul hp0.le, show p * (1 / (p - 1)) = p / (p - 1) by ring]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl) hg_abs.aemeasurable
    (hu.pow_const (p - 1)).aemeasurable
  simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp1.ne'] at hhold
  have hI_mul : I ≤ (ENNReal.ofReal (p / (p - 1)) *
      (∫⁻ x, ENNReal.ofReal |g x| ^ p ∂volume) ^ (1 / p)) * I ^ ((p - 1) / p) := by
    calc I ≤ ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, ENNReal.ofReal |g x| * u x ^ (p - 1) ∂volume :=
          hcake
      _ ≤ ENNReal.ofReal (p / (p - 1)) *
            ((∫⁻ x, ENNReal.ofReal |g x| ^ p ∂volume) ^ (1 / p) *
              I ^ (1 / (p / (p - 1)))) := mul_le_mul_right hhold _
      _ = (ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, ENNReal.ofReal |g x| ^ p ∂volume) ^ (1 / p)) *
            I ^ ((p - 1) / p) := by
          rw [one_div_div, mul_assoc]
  have hp_lt1 : (p - 1) / p < 1 := (div_lt_one hp0).mpr (by linarith)
  have hI_root := ENNReal.rpow_one_sub_le_of_le_mul_rpow hp_lt1 hI_top hI_mul
  rw [show 1 - (p - 1) / p = 1 / p by field_simp; ring] at hI_root
  have hrpow := ENNReal.rpow_le_rpow hI_root hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (div_pos hp0 hp1)] at hrpow
  exact hrpow

/-- Strong-type `(p, p)` integral inequality (`eq:0p3`) for `dyadicMaximalOp` on `ℝ^n`. -/
theorem lintegral_rpow_dyadicMaximalOp_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : AEStronglyMeasurable φ volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, (dyadicMaximalOp n φ x) ^ p ∂volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ u, ENNReal.ofReal |φ u| ^ p ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let ψ : (Fin n → ℝ) → ℝ := hφ.mk φ
  have hψ : Measurable ψ := hφ.stronglyMeasurable_mk.measurable
  have hψ_ae : φ =ᵐ[volume] ψ := hφ.ae_eq_mk
  let gN : ℕ → (Fin n → ℝ) → ℝ := fun m u ↦
    (Metric.closedBall (0 : Fin n → ℝ) m).indicator (fun v ↦ min |ψ v| (m : ℝ)) u
  have hgN_meas : ∀ m, Measurable (gN m) := fun m ↦
    ((continuous_abs.measurable.comp hψ).min measurable_const).indicator measurableSet_closedBall
  have hgN_nonneg : ∀ m u, 0 ≤ gN m u := fun m u ↦ by
    dsimp only [gN]
    by_cases hu : u ∈ Metric.closedBall (0 : Fin n → ℝ) m
    · rw [Set.indicator_of_mem hu]
      exact le_min (abs_nonneg _) (Nat.cast_nonneg m)
    · rw [Set.indicator_of_notMem hu]
  have hgN_bdd : ∀ m u, |gN m u| ≤ m := fun m u ↦ by
    rw [abs_of_nonneg (hgN_nonneg m u)]
    dsimp only [gN]
    by_cases hu : u ∈ Metric.closedBall (0 : Fin n → ℝ) m
    · rw [Set.indicator_of_mem hu]
      exact min_le_right _ _
    · rw [Set.indicator_of_notMem hu]
      exact Nat.cast_nonneg m
  have hgN_l1 : ∀ m, ∫⁻ u, ENNReal.ofReal |gN m u| ∂volume < ⊤ := fun m ↦ by
    have hle : ∫⁻ u, ENNReal.ofReal |gN m u| ∂volume ≤
        ∫⁻ u, (Metric.closedBall (0 : Fin n → ℝ) m).indicator
          (fun _ ↦ ENNReal.ofReal (m : ℝ)) u ∂volume := by
      refine lintegral_mono fun u ↦ ?_
      by_cases hu : u ∈ Metric.closedBall (0 : Fin n → ℝ) m
      · rw [Set.indicator_of_mem hu]
        exact ENNReal.ofReal_le_ofReal (hgN_bdd m u)
      · rw [Set.indicator_of_notMem hu]
        dsimp only [gN]
        rw [Set.indicator_of_notMem hu, abs_zero, ENNReal.ofReal_zero]
    refine hle.trans_lt ?_
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  have hgN_mono : ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → ∀ u, |gN m₁ u| ≤ |gN m₂ u| := by
    intro m₁ m₂ hm u
    rw [abs_of_nonneg (hgN_nonneg m₁ u), abs_of_nonneg (hgN_nonneg m₂ u)]
    dsimp only [gN]
    by_cases hu₁ : u ∈ Metric.closedBall (0 : Fin n → ℝ) m₁
    · have hu₂ : u ∈ Metric.closedBall (0 : Fin n → ℝ) m₂ :=
        Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm) hu₁
      rw [Set.indicator_of_mem hu₁, Set.indicator_of_mem hu₂]
      exact min_le_min le_rfl (Nat.cast_le.mpr hm)
    · rw [Set.indicator_of_notMem hu₁]
      by_cases hu₂ : u ∈ Metric.closedBall (0 : Fin n → ℝ) m₂
      · rw [Set.indicator_of_mem hu₂]
        exact le_min (abs_nonneg _) (Nat.cast_nonneg m₂)
      · rw [Set.indicator_of_notMem hu₂]
  have hofReal_mono : Monotone (fun m u ↦ ENNReal.ofReal |gN m u|) := fun _ _ hm u ↦
    ENNReal.ofReal_le_ofReal (hgN_mono hm u)
  have hofReal_sup : ∀ u, (⨆ m : ℕ, ENNReal.ofReal |gN m u|) = ENNReal.ofReal |ψ u| := by
    intro u
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m ↦ ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (hgN_nonneg m u)]
      dsimp only [gN]
      by_cases hu : u ∈ Metric.closedBall (0 : Fin n → ℝ) m
      · rw [Set.indicator_of_mem hu]
        exact min_le_left _ _
      · rw [Set.indicator_of_notMem hu]
        exact abs_nonneg _
    · obtain ⟨m, hm⟩ := exists_nat_ge (max (dist u 0) |ψ u|)
      have hu : u ∈ Metric.closedBall (0 : Fin n → ℝ) m :=
        Metric.mem_closedBall.mpr ((le_max_left _ _).trans hm)
      have hψm : |ψ u| ≤ m := (le_max_right _ _).trans hm
      have heq : ENNReal.ofReal |gN m u| = ENNReal.ofReal |ψ u| := by
        dsimp only [gN]
        rw [Set.indicator_of_mem hu, min_eq_left hψm, abs_abs]
      exact heq ▸ le_iSup (fun m ↦ ENNReal.ofReal |gN m u|) m
  have hM_mono : Monotone (fun m x ↦ (dyadicMaximalOp n (gN m) x) ^ p) := fun _ _ hm x ↦
    ENNReal.rpow_le_rpow (dyadicMaximalOp_mono_of_abs_le (hgN_mono hm) x) hp0.le
  have hM_sup : ∀ x, (⨆ m : ℕ, (dyadicMaximalOp n (gN m) x) ^ p) =
      (dyadicMaximalOp n ψ x) ^ p := fun x ↦ by
    refine le_antisymm (iSup_le fun m ↦ ENNReal.rpow_le_rpow
      (dyadicMaximalOp_mono_of_abs_le (fun u ↦ ?_) x) hp0.le) ?_
    · rw [abs_of_nonneg (hgN_nonneg m u)]
      dsimp only [gN]
      by_cases hu : u ∈ Metric.closedBall (0 : Fin n → ℝ) m
      · rw [Set.indicator_of_mem hu]
        exact min_le_left _ _
      · rw [Set.indicator_of_notMem hu]
        exact abs_nonneg _
    rw [← ENNReal.rpow_le_rpow_iff (inv_pos.mpr hp0), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one]
    refine dyadicMaximalOp_le fun N k hx ↦ ?_
    have hint_sup : ⨍⁻ u in MeasureTheory.dyadicCube n N k, ENNReal.ofReal |ψ u| ∂volume =
        ⨆ m : ℕ,
          ⨍⁻ u in MeasureTheory.dyadicCube n N k, ENNReal.ofReal |gN m u| ∂volume := by
      have hsup_eq : ∫⁻ u in MeasureTheory.dyadicCube n N k, ENNReal.ofReal |ψ u| ∂volume =
          ⨆ m : ℕ,
            ∫⁻ u in MeasureTheory.dyadicCube n N k, ENNReal.ofReal |gN m u| ∂volume := by
        rw [← lintegral_iSup (f := fun m u ↦ ENNReal.ofReal |gN m u|)
            (fun m ↦ ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hgN_meas m)))
            hofReal_mono]
        exact lintegral_congr fun u ↦ (hofReal_sup u).symm
      simp_rw [setLAverage_eq]
      rw [hsup_eq, ENNReal.iSup_div]
    rw [hint_sup]
    refine iSup_le fun m ↦ ?_
    rw [← ENNReal.rpow_le_rpow_iff hp0, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one]
    exact (ENNReal.rpow_le_rpow (setLAverage_le_dyadicMaximalOp n (gN m) hx) hp0.le).trans
      (le_iSup (fun m ↦ (dyadicMaximalOp n (gN m) x) ^ p) m)
  have hM_eq : ∫⁻ x, (dyadicMaximalOp n φ x) ^ p ∂volume =
      ∫⁻ x, (dyadicMaximalOp n ψ x) ^ p ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    rw [dyadicMaximalOp_congr_ae hψ_ae x]
  have hφ_eq : ∫⁻ u, ENNReal.ofReal |φ u| ^ p ∂volume =
      ∫⁻ u, ENNReal.ofReal |ψ u| ^ p ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hψ_ae] with u hu
    rw [hu]
  rw [hM_eq, hφ_eq]
  calc ∫⁻ x, (dyadicMaximalOp n ψ x) ^ p ∂volume
      = ⨆ m : ℕ, ∫⁻ x, (dyadicMaximalOp n (gN m) x) ^ p ∂volume := by
        rw [← lintegral_iSup (fun m ↦ (measurable_dyadicMaximalOp n (gN m)).pow_const p) hM_mono]
        exact lintegral_congr fun x ↦ (hM_sup x).symm
    _ ≤ ⨆ m : ℕ, ENNReal.ofReal ((p / (p - 1)) ^ p) *
          ∫⁻ u, ENNReal.ofReal |gN m u| ^ p ∂volume :=
        iSup_mono fun m ↦ lintegral_rpow_dyadicMaximalOp_le_of_bdd (hgN_meas m)
          (hgN_bdd m) (hgN_l1 m) hp
    _ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ u, ENNReal.ofReal |ψ u| ^ p ∂volume := by
        refine iSup_le fun m ↦ mul_le_mul_right (lintegral_mono fun u ↦ ?_) _
        exact ENNReal.rpow_le_rpow (hofReal_sup u ▸ le_iSup (fun m ↦ ENNReal.ofReal |gN m u|) m)
          hp0.le

/-- Strong-type `(p, p)` inequality (`eq:0p3`) for `dyadicMaximalOp` in `eLpNorm`. -/
theorem eLpNorm_dyadicMaximalOp_le (n : ℕ) (φ : (Fin n → ℝ) → ℝ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (dyadicMaximalOp n φ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm φ (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  by_cases hφ : AEStronglyMeasurable φ volume
  · have hne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hnetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hM_meas : AEStronglyMeasurable (dyadicMaximalOp n φ) volume :=
      (measurable_dyadicMaximalOp n φ).aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' hne0 hnetop hM_meas, eLpNorm_eq_eLpNorm' hne0 hnetop hφ,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
    have he1 : ∀ x, ‖dyadicMaximalOp n φ x‖ₑ = dyadicMaximalOp n φ x := fun _ ↦ rfl
    have he2 : ∀ u, ‖φ u‖ₑ = ENNReal.ofReal |φ u| := fun u ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
    simp_rw [he1, he2]
    calc (∫⁻ x, (dyadicMaximalOp n φ x) ^ p ∂volume) ^ (1 / p)
        ≤ (ENNReal.ofReal ((p / (p - 1)) ^ p) *
            ∫⁻ u, ENNReal.ofReal |φ u| ^ p ∂volume) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (lintegral_rpow_dyadicMaximalOp_le hφ hp)
            (one_div_nonneg.mpr hp0.le)
      _ = (ENNReal.ofReal ((p / (p - 1)) ^ p)) ^ (1 / p) *
            (∫⁻ u, ENNReal.ofReal |φ u| ^ p ∂volume) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)
      _ = ENNReal.ofReal (p / (p - 1)) * (∫⁻ u, ENNReal.ofReal |φ u| ^ p ∂volume) ^ (1 / p) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (div_pos hp0 hp1) p),
            ← Real.rpow_mul (div_pos hp0 hp1).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  · rw [eLpNorm_of_not_aestronglyMeasurable hφ,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (div_pos hp0 hp1)).ne']
    exact le_top

/-- `L^p` membership preservation (`eq:0p3`) for `dyadicMaximalOp`. -/
theorem memLp_dyadicMaximalOp {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {p : ℝ} (hp : 1 < p)
    (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    MemLp (dyadicMaximalOp n φ) (ENNReal.ofReal p) volume :=
  (eLpNorm_dyadicMaximalOp_le n φ hp).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top)

/-- Strong-type `(p, p)` inequality (`eq:0p3`) for `(dyadicMaximalOp n φ ·).toReal` in
`eLpNorm`. -/
theorem eLpNorm_toReal_dyadicMaximalOp_le (n : ℕ) (φ : (Fin n → ℝ) → ℝ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun x ↦ (dyadicMaximalOp n φ x).toReal) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm φ (ENNReal.ofReal p) volume := by
  refine le_trans ?_ (eLpNorm_dyadicMaximalOp_le n φ hp)
  refine eLpNorm_mono_eNorm (measurable_dyadicMaximalOp n φ).ennreal_toReal.aestronglyMeasurable
    fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- `L^p` membership preservation (`eq:0p3`) for `(dyadicMaximalOp n φ ·).toReal`. -/
theorem memLp_toReal_dyadicMaximalOp {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {p : ℝ} (hp : 1 < p)
    (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    MemLp (fun x ↦ (dyadicMaximalOp n φ x).toReal) (ENNReal.ofReal p) volume :=
  (eLpNorm_toReal_dyadicMaximalOp_le n φ hp).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top)

/-- Strong-type `(p, p)` inequality (`eq:0p3`) in `L^p(ℝ^n)` norm. -/
theorem norm_toLp_toReal_dyadicMaximalOp_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {p : ℝ} (hp : 1 < p)
    (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    ‖(memLp_toReal_dyadicMaximalOp hp hφ).toLp _‖ ≤
      (p / (p - 1)) * ‖hφ.toLp φ‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_nonneg : 0 ≤ p / (p - 1) := (div_pos hp0 hp1).le
  rw [Lp.norm_toLp, Lp.norm_toLp]
  have hle := eLpNorm_toReal_dyadicMaximalOp_le n φ hp
  have hfin : ENNReal.ofReal (p / (p - 1)) * eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ.eLpNorm_lt_top.ne
  calc (eLpNorm (fun x ↦ (dyadicMaximalOp n φ x).toReal) (ENNReal.ofReal p) volume).toReal
      ≤ (ENNReal.ofReal (p / (p - 1)) * eLpNorm φ (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = (p / (p - 1)) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp_nonneg]

end StrongType

/-! ### 3. Scaling Invariance of `bellmanLpCube` (`eq:0p4`) -/

section BellmanScaling

private lemma dyadicScale_eq_inv_two_pow (j : ℕ) :
    MeasureTheory.dyadicScale j = ((2 : ℝ) ^ j)⁻¹ :=
  eq_inv_of_mul_eq_one_left (MeasureTheory.dyadicScale_mul_two_pow j)

private noncomputable def dyadicScaleHomeo (n j : ℕ) (k : Fin n → ℤ) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  let s : ℝ := MeasureTheory.dyadicScale j
  let c : Fin n → ℝ := fun m ↦ (k m : ℝ) * s
  { toFun := fun y ↦ s • y + c
    invFun := fun x ↦ s⁻¹ • (x - c)
    left_inv := fun y ↦ by
      have hs : s ≠ 0 := (MeasureTheory.dyadicScale_pos j).ne'
      ext m
      simp [s, c, hs]
    right_inv := fun x ↦ by
      have hs : s ≠ 0 := (MeasureTheory.dyadicScale_pos j).ne'
      ext m
      simp [s, c, hs]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma dyadicScaleHomeo_symm_apply (n j : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    (dyadicScaleHomeo n j k).symm x =
      (MeasureTheory.dyadicScale j)⁻¹ • (x - fun m ↦ (k m : ℝ) * MeasureTheory.dyadicScale j) :=
  rfl

private lemma dyadicScaleHomeo_image_dyadicCube (n j N : ℕ) (k r : Fin n → ℤ) :
    dyadicScaleHomeo n j k '' MeasureTheory.dyadicCube n N r =
      MeasureTheory.dyadicCube n (j + N) (fun m ↦ (2 : ℤ) ^ N * k m + r m) := by
  ext x
  rw [(dyadicScaleHomeo n j k).image_eq_preimage_symm, Set.mem_preimage,
    dyadicScaleHomeo_symm_apply, MeasureTheory.mem_dyadicCube_iff,
    MeasureTheory.mem_dyadicCube_iff]
  have hs_pos : 0 < MeasureTheory.dyadicScale j := MeasureTheory.dyadicScale_pos j
  have hs_mul : MeasureTheory.dyadicScale j * MeasureTheory.dyadicScale N =
      MeasureTheory.dyadicScale (j + N) := by
    simp only [dyadicScale_eq_inv_two_pow, pow_add, mul_inv]
  have h2N : ((2 : ℝ) ^ N) * MeasureTheory.dyadicScale (j + N) =
      MeasureTheory.dyadicScale j := by
    rw [← hs_mul, mul_left_comm, mul_comm ((2 : ℝ) ^ N),
      MeasureTheory.dyadicScale_mul_two_pow N, mul_one]
  refine forall_congr' fun m ↦ ?_
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Set.mem_Ico, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]
  rw [inv_mul_eq_div, le_div_iff₀ hs_pos, div_lt_iff₀ hs_pos]
  have h1 : (r m : ℝ) * MeasureTheory.dyadicScale N * MeasureTheory.dyadicScale j =
      (r m : ℝ) * MeasureTheory.dyadicScale (j + N) := by
    rw [mul_assoc, mul_comm (MeasureTheory.dyadicScale N), hs_mul]
  have h2 : ((r m : ℝ) + 1) * MeasureTheory.dyadicScale N * MeasureTheory.dyadicScale j =
      ((r m : ℝ) + 1) * MeasureTheory.dyadicScale (j + N) := by
    rw [mul_assoc, mul_comm (MeasureTheory.dyadicScale N), hs_mul]
  have hleft : (k m : ℝ) * MeasureTheory.dyadicScale j +
      (r m : ℝ) * MeasureTheory.dyadicScale N * MeasureTheory.dyadicScale j =
      ((2 : ℝ) ^ N * (k m : ℝ) + (r m : ℝ)) * MeasureTheory.dyadicScale (j + N) := by
    rw [h1]
    linear_combination (k m : ℝ) * h2N.symm
  have hright : (k m : ℝ) * MeasureTheory.dyadicScale j +
      ((r m : ℝ) + 1) * MeasureTheory.dyadicScale N * MeasureTheory.dyadicScale j =
      ((2 : ℝ) ^ N * (k m : ℝ) + (r m : ℝ) + 1) * MeasureTheory.dyadicScale (j + N) := by
    rw [h2]
    linear_combination (k m : ℝ) * h2N.symm
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

private lemma dyadicScaleHomeo_preimage_dyadicCube (n j N : ℕ) (k r' : Fin n → ℤ) :
    dyadicScaleHomeo n j k ⁻¹' MeasureTheory.dyadicCube n (j + N) r' =
      MeasureTheory.dyadicCube n N (fun m ↦ r' m - (2 : ℤ) ^ N * k m) := by
  have heq : r' = fun m ↦ (2 : ℤ) ^ N * k m + (r' m - (2 : ℤ) ^ N * k m) := by
    ext m
    ring
  conv_lhs => rw [heq, ← dyadicScaleHomeo_image_dyadicCube]
  exact (dyadicScaleHomeo n j k).toEquiv.preimage_image _

private lemma dyadicScaleHomeo_preimage_unit (n j : ℕ) (k : Fin n → ℤ) :
    dyadicScaleHomeo n j k ⁻¹' MeasureTheory.dyadicCube n j k =
      MeasureTheory.unitIcoCube n := by
  have h0 : MeasureTheory.dyadicCube n 0 0 = MeasureTheory.unitIcoCube n := by
    ext y
    rw [MeasureTheory.mem_dyadicCube_iff, MeasureTheory.mem_unitIcoCube_iff]
    simp [MeasureTheory.dyadicScale_zero_eq_one]
  have him : dyadicScaleHomeo n j k '' MeasureTheory.unitIcoCube n =
      MeasureTheory.dyadicCube n j k := by
    rw [← h0, dyadicScaleHomeo_image_dyadicCube]
    simp
  rw [← him]
  exact (dyadicScaleHomeo n j k).toEquiv.preimage_image _

private lemma dyadicScaleHomeo_map_volume (n j : ℕ) (k : Fin n → ℤ) :
    (volume : Measure (Fin n → ℝ)).map (dyadicScaleHomeo n j k) =
      ENNReal.ofReal ((2 : ℝ) ^ (j * n)) • volume := by
  let s : ℝ := MeasureTheory.dyadicScale j
  let c : Fin n → ℝ := fun m ↦ (k m : ℝ) * s
  have hs : s ≠ 0 := (MeasureTheory.dyadicScale_pos j).ne'
  have hcomp : (dyadicScaleHomeo n j k : (Fin n → ℝ) → Fin n → ℝ) =
      (fun z ↦ z + c) ∘ (fun y ↦ s • y) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop : Continuous fun z ↦ z + c).measurable
    (by fun_prop)]
  have hsmul : (volume : Measure (Fin n → ℝ)).map (fun y ↦ s • y) =
      ENNReal.ofReal |(s ^ n)⁻¹| • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) hs
    simpa [Module.finrank_fin_fun] using h
  rw [hsmul, Measure.map_smul _ (by fun_prop : Continuous fun z ↦ z + c).measurable.aemeasurable,
    (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) c).map_eq]
  have habs : |(s ^ n)⁻¹| = (2 : ℝ) ^ (j * n) := by
    simp only [s, dyadicScale_eq_inv_two_pow, inv_pow, inv_inv, pow_mul]
    exact abs_of_nonneg (by positivity)
  rw [habs]

private lemma dyadicCube_subset_dyadicCube_scale_le {n M j : ℕ} {r k : Fin n → ℤ} (hn : n ≠ 0)
    (hsub : MeasureTheory.dyadicCube n M r ⊆ MeasureTheory.dyadicCube n j k) : j ≤ M := by
  have hvol : (volume : Measure (Fin n → ℝ)) (MeasureTheory.dyadicCube n M r) ≤
      (volume : Measure (Fin n → ℝ)) (MeasureTheory.dyadicCube n j k) := measure_mono hsub
  rw [MeasureTheory.volume_dyadicCube, MeasureTheory.volume_dyadicCube,
    ENNReal.ofReal_le_ofReal_iff (pow_nonneg (MeasureTheory.dyadicScale_nonneg j) n)] at hvol
  by_contra hlt
  push Not at hlt
  have hlt_s : MeasureTheory.dyadicScale j < MeasureTheory.dyadicScale M := by
    simp only [dyadicScale_eq_inv_two_pow]
    exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) hlt)
  have hlt_pow : (MeasureTheory.dyadicScale j) ^ n < (MeasureTheory.dyadicScale M) ^ n :=
    pow_lt_pow_left₀ hlt_s (MeasureTheory.dyadicScale_nonneg j) hn
  exact hlt_pow.not_ge hvol

private lemma dyadicMaximalOpOn_dyadicCube_comp {n j : ℕ} (hn : n ≠ 0) (k : Fin n → ℤ)
    (φ : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    dyadicMaximalOpOn n (MeasureTheory.dyadicCube n j k) φ (dyadicScaleHomeo n j k y) =
      dyadicMaximalOpOn n (MeasureTheory.unitIcoCube n)
        (fun z ↦ φ (dyadicScaleHomeo n j k z)) y := by
  let e := (dyadicScaleHomeo n j k).toMeasurableEquiv
  have he_map : (volume : Measure (Fin n → ℝ)).map e =
      ENNReal.ofReal ((2 : ℝ) ^ (j * n)) • volume :=
    dyadicScaleHomeo_map_volume n j k
  have ha0 : ENNReal.ofReal ((2 : ℝ) ^ (j * n)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hatop : ENNReal.ofReal ((2 : ℝ) ^ (j * n)) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · refine dyadicMaximalOpOn_le fun M r' hmem hsub ↦ ?_
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (dyadicCube_subset_dyadicCube_scale_le hn hsub)
    let r : Fin n → ℤ := fun m ↦ r' m - (2 : ℤ) ^ N * k m
    have hpre : e ⁻¹' MeasureTheory.dyadicCube n (j + N) r' =
        MeasureTheory.dyadicCube n N r :=
      dyadicScaleHomeo_preimage_dyadicCube n j N k r'
    have hy_mem : y ∈ MeasureTheory.dyadicCube n N r := by
      rw [← hpre]
      exact hmem
    have hsub_unit : MeasureTheory.dyadicCube n N r ⊆ MeasureTheory.unitIcoCube n := by
      rw [← hpre, ← dyadicScaleHomeo_preimage_unit n j k]
      exact Set.preimage_mono hsub
    have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul he_map ha0 hatop
      (fun u ↦ ENNReal.ofReal |φ u|) (MeasureTheory.dyadicCube n (j + N) r')
    rw [hpre] at havg
    rw [← havg]
    exact setLAverage_le_dyadicMaximalOpOn n (MeasureTheory.unitIcoCube n)
      (fun z ↦ φ (dyadicScaleHomeo n j k z)) hy_mem hsub_unit
  · refine dyadicMaximalOpOn_le fun N r hy_mem hsub_unit ↦ ?_
    let r' : Fin n → ℤ := fun m ↦ (2 : ℤ) ^ N * k m + r m
    have hpre : e ⁻¹' MeasureTheory.dyadicCube n (j + N) r' =
        MeasureTheory.dyadicCube n N r := by
      rw [← dyadicScaleHomeo_image_dyadicCube]
      exact (dyadicScaleHomeo n j k).toEquiv.preimage_image _
    have hx_mem : dyadicScaleHomeo n j k y ∈ MeasureTheory.dyadicCube n (j + N) r' := by
      change y ∈ e ⁻¹' MeasureTheory.dyadicCube n (j + N) r'
      rw [hpre]
      exact hy_mem
    have hsub_cube : MeasureTheory.dyadicCube n (j + N) r' ⊆ MeasureTheory.dyadicCube n j k := by
      rw [← dyadicScaleHomeo_image_dyadicCube]
      intro x hx
      obtain ⟨z, hz, rfl⟩ := hx
      change z ∈ dyadicScaleHomeo n j k ⁻¹' MeasureTheory.dyadicCube n j k
      rw [dyadicScaleHomeo_preimage_unit n j k]
      exact hsub_unit hz
    have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul he_map ha0 hatop
      (fun u ↦ ENNReal.ofReal |φ u|) (MeasureTheory.dyadicCube n (j + N) r')
    rw [hpre] at havg
    change ⨍⁻ u in MeasureTheory.dyadicCube n N r, ENNReal.ofReal |φ (e u)| ∂volume ≤ _
    rw [havg]
    exact setLAverage_le_dyadicMaximalOpOn n (MeasureTheory.dyadicCube n j k) φ hx_mem hsub_cube

/-- Scaling invariance of the localized $L^p$ Bellman function `bellmanLpCube` (`eq:0p4`): for any
dyadic cube `Q = MeasureTheory.dyadicCube n j k`, `bellmanLpCube n Q p f F` equals its value on
the unit cube `MeasureTheory.unitIcoCube n`. -/
theorem bellmanLpCube_dyadicCube_eq_unitIcoCube (n j : ℕ) (k : Fin n → ℤ) (p f F : ℝ) :
    bellmanLpCube n (MeasureTheory.dyadicCube n j k) p f F =
      bellmanLpCube n (MeasureTheory.unitIcoCube n) p f F := by
  by_cases hn : n = 0
  · subst hn
    have hcube : MeasureTheory.dyadicCube 0 j k = MeasureTheory.unitIcoCube 0 := by
      ext x
      simp [MeasureTheory.mem_dyadicCube_iff, MeasureTheory.mem_unitIcoCube_iff]
    rw [hcube]
  · let e := (dyadicScaleHomeo n j k).toMeasurableEquiv
    have he_map : (volume : Measure (Fin n → ℝ)).map e =
        ENNReal.ofReal ((2 : ℝ) ^ (j * n)) • volume :=
      dyadicScaleHomeo_map_volume n j k
    have ha0 : ENNReal.ofReal ((2 : ℝ) ^ (j * n)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hatop : ENNReal.ofReal ((2 : ℝ) ^ (j * n)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpre_unit : e ⁻¹' MeasureTheory.dyadicCube n j k = MeasureTheory.unitIcoCube n :=
      dyadicScaleHomeo_preimage_unit n j k
    have hpre_cube : e.symm ⁻¹' MeasureTheory.unitIcoCube n = MeasureTheory.dyadicCube n j k := by
      rw [← hpre_unit]
      ext x
      simp
    have hq_map : Measure.map e (volume.restrict (MeasureTheory.unitIcoCube n)) =
        ENNReal.ofReal ((2 : ℝ) ^ (j * n)) • volume.restrict (MeasureTheory.dyadicCube n j k) := by
      rw [← hpre_unit, ← e.measurableEmbedding.restrict_map, he_map, Measure.restrict_smul]
    have hq_symm_map : Measure.map e.symm (volume.restrict (MeasureTheory.dyadicCube n j k)) =
        (ENNReal.ofReal ((2 : ℝ) ^ (j * n)))⁻¹ • volume.restrict (MeasureTheory.unitIcoCube n) := by
      have h1 := congrArg (Measure.map e.symm) hq_map
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
        Measure.map_smul _ e.symm.measurable.aemeasurable] at h1
      have h2 := congrArg ((ENNReal.ofReal ((2 : ℝ) ^ (j * n)))⁻¹ • ·) h1
      rw [smul_smul, ENNReal.inv_mul_cancel ha0 hatop, one_smul] at h2
      exact h2.symm
    have hqmp_fwd : QuasiMeasurePreserving e (volume.restrict (MeasureTheory.unitIcoCube n))
        (volume.restrict (MeasureTheory.dyadicCube n j k)) :=
      ⟨e.measurable.aemeasurable, hq_map.symm ▸ Measure.AbsolutelyContinuous.smul_left .rfl _⟩
    have hqmp_bwd : QuasiMeasurePreserving e.symm (volume.restrict (MeasureTheory.dyadicCube n j k))
        (volume.restrict (MeasureTheory.unitIcoCube n)) :=
      ⟨e.symm.measurable.aemeasurable,
        hq_symm_map.symm ▸ Measure.AbsolutelyContinuous.smul_left .rfl _⟩
    refine le_antisymm ?_ ?_
    · refine bellmanLpCube_le fun φ hmeas hnonneg hf hF ↦ ?_
      let ψ : (Fin n → ℝ) → ℝ := fun y ↦ φ (e y)
      have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (MeasureTheory.unitIcoCube n)) :=
        hmeas.comp_quasiMeasurePreserving hqmp_fwd
      have hψ_nonneg : ∀ y ∈ MeasureTheory.unitIcoCube n, 0 ≤ ψ y := fun y hy ↦ by
        refine hnonneg (e y) ?_
        change y ∈ e ⁻¹' MeasureTheory.dyadicCube n j k
        rw [hpre_unit]
        exact hy
      have hψ_f : ⨍⁻ y in MeasureTheory.unitIcoCube n, ENNReal.ofReal (ψ y) ∂volume =
          ENNReal.ofReal f := by
        have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul he_map ha0 hatop
          (fun u ↦ ENNReal.ofReal (φ u)) (MeasureTheory.dyadicCube n j k)
        rw [hpre_unit] at havg
        exact havg.trans hf
      have hψ_F : ⨍⁻ y in MeasureTheory.unitIcoCube n, ENNReal.ofReal (ψ y ^ p) ∂volume =
          ENNReal.ofReal F := by
        have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul he_map ha0 hatop
          (fun u ↦ ENNReal.ofReal (φ u ^ p)) (MeasureTheory.dyadicCube n j k)
        rw [hpre_unit] at havg
        exact havg.trans hF
      have hM_eq : ⨍⁻ u in MeasureTheory.dyadicCube n j k,
            (dyadicMaximalOpOn n (MeasureTheory.dyadicCube n j k) φ u) ^ p ∂volume =
          ⨍⁻ y in MeasureTheory.unitIcoCube n,
            (dyadicMaximalOpOn n (MeasureTheory.unitIcoCube n) ψ y) ^ p ∂volume := by
        have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul he_map ha0 hatop
          (fun u ↦ (dyadicMaximalOpOn n (MeasureTheory.dyadicCube n j k) φ u) ^ p)
          (MeasureTheory.dyadicCube n j k)
        rw [hpre_unit] at havg
        rw [← havg]
        refine setLAverage_congr_fun (MeasureTheory.measurableSet_unitIcoCube n) fun y _ ↦ ?_
        congr 1
        exact dyadicMaximalOpOn_dyadicCube_comp hn k φ y
      rw [hM_eq]
      exact setLAverage_rpow_dyadicMaximalOpOn_le_bellmanLpCube hψ_meas hψ_nonneg hψ_f hψ_F
    · refine bellmanLpCube_le fun ψ hmeas hnonneg hf hF ↦ ?_
      let φ : (Fin n → ℝ) → ℝ := fun u ↦ ψ (e.symm u)
      have hφ_meas : AEStronglyMeasurable φ (volume.restrict (MeasureTheory.dyadicCube n j k)) :=
        hmeas.comp_quasiMeasurePreserving hqmp_bwd
      have hφ_nonneg : ∀ u ∈ MeasureTheory.dyadicCube n j k, 0 ≤ φ u := fun u hu ↦ by
        refine hnonneg (e.symm u) ?_
        change u ∈ e.symm ⁻¹' MeasureTheory.unitIcoCube n
        rw [hpre_cube]
        exact hu
      have hφ_f : ⨍⁻ u in MeasureTheory.dyadicCube n j k, ENNReal.ofReal (φ u) ∂volume =
          ENNReal.ofReal f := by
        have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul he_map ha0 hatop
          (fun u ↦ ENNReal.ofReal (φ u)) (MeasureTheory.dyadicCube n j k)
        rw [hpre_unit] at havg
        simp only [φ, e.symm_apply_apply] at havg
        exact havg.symm.trans hf
      have hφ_F : ⨍⁻ u in MeasureTheory.dyadicCube n j k, ENNReal.ofReal (φ u ^ p) ∂volume =
          ENNReal.ofReal F := by
        have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul he_map ha0 hatop
          (fun u ↦ ENNReal.ofReal (φ u ^ p)) (MeasureTheory.dyadicCube n j k)
        rw [hpre_unit] at havg
        simp only [φ, e.symm_apply_apply] at havg
        exact havg.symm.trans hF
      have hM_eq : ⨍⁻ y in MeasureTheory.unitIcoCube n,
            (dyadicMaximalOpOn n (MeasureTheory.unitIcoCube n) ψ y) ^ p ∂volume =
          ⨍⁻ u in MeasureTheory.dyadicCube n j k,
            (dyadicMaximalOpOn n (MeasureTheory.dyadicCube n j k) φ u) ^ p ∂volume := by
        have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul he_map ha0 hatop
          (fun u ↦ (dyadicMaximalOpOn n (MeasureTheory.dyadicCube n j k) φ u) ^ p)
          (MeasureTheory.dyadicCube n j k)
        rw [hpre_unit] at havg
        rw [← havg]
        refine setLAverage_congr_fun (MeasureTheory.measurableSet_unitIcoCube n) fun y _ ↦ ?_
        congr 1
        symm
        calc dyadicMaximalOpOn n (MeasureTheory.dyadicCube n j k) φ (e y)
            = dyadicMaximalOpOn n (MeasureTheory.unitIcoCube n)
                (fun z ↦ φ (dyadicScaleHomeo n j k z)) y :=
              dyadicMaximalOpOn_dyadicCube_comp hn k φ y
          _ = dyadicMaximalOpOn n (MeasureTheory.unitIcoCube n) ψ y := by
              simp [φ, e]
      rw [hM_eq]
      exact setLAverage_rpow_dyadicMaximalOpOn_le_bellmanLpCube hφ_meas hφ_nonneg hφ_f hφ_F

end BellmanScaling

end Papers.arxiv_2501_14235

end
