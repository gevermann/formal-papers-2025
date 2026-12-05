module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Thinning to
   Improve Two‐Sample Discrepancy", arXiv:2506.20932v2, https://arxiv.org/abs/2506.20932v2, DOI:
   https://doi.org/10.1002/rsa.70049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20932.UniformReduction
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.HasLaw

/-!
# Online `ℓ¹`/`ℓ^∞` Vector Thinning via Symmetric Random Walk on the Cube

Formalizes Section 3 of Smirnov and Vershynin, *Thinning to improve two-sample discrepancy*
(`arXiv:2506.20932`), under standard Lean axioms: centered cube `[-T / 2, T / 2]^N`
(`inCenteredCube`, `cubeUniformMeasure`, `clampCenteredCube`), 1D shift exit and Lemma 4
(`prob_abs_add_gt_half_eq`, `prob_linf_add_gt_half_le`), retained-online cube walk and `ℓ^∞` bound
(`cubeThinningKeep`, `isRetainedOnlineStreamRule_cubeThinningKeep`,
`norm_toLp_runningSum_cubeThinningKeep_le`), measure-preserving Rademacher involution and walk
stationarity (`cubeStepInvolution`, `measurePreserving_cubeStepInvolution`, `hasLaw_cubeStep`,
`prob_cubeThinningKeep_false_le`), Proposition 3 (`exists_online_l1_vector_thinning`), Fubini bound
(`integral_discards_cubeThinningKeep_random_le`), and `exists_nontrivial_cubeThinning_witness`.

## Source correspondence
* `main.tex` (`arXiv:2506.20932`), Section 3 (`\label{l1}`,
  `\label{lem: outside cube}`, `\label{eq: infty norm union bound}`).
-/

public section
namespace Papers.arxiv_2506_20932
open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Centered cube `[-T / 2, T / 2]^N`, uniform measure, and clamping -/

/-- Membership predicate for the centered `ℓ^∞` cube `[-T / 2, T / 2]^N`. -/
def inCenteredCube {N : ℕ} (T : ℝ) (w : Fin N → ℝ) : Prop := ∀ r : Fin N, |w r| ≤ T / 2
theorem inCenteredCube_def {N : ℕ} (T : ℝ) (w : Fin N → ℝ) :
    inCenteredCube T w ↔ ∀ r : Fin N, |w r| ≤ T / 2 := by rfl
@[simp, grind =] theorem inCenteredCube_iff {N : ℕ} {T : ℝ} {w : Fin N → ℝ} :
    inCenteredCube T w ↔ ∀ r : Fin N, |w r| ≤ T / 2 := by rfl
noncomputable instance instDecidableInCenteredCube {N : ℕ} (T : ℝ) (w : Fin N → ℝ) :
    Decidable (inCenteredCube T w) := decidable_of_iff _ inCenteredCube_iff.symm
/-- The centered cube `{w : Fin N → ℝ | inCenteredCube T w}` is Borel measurable. -/
theorem measurableSet_inCenteredCube {N : ℕ} (T : ℝ) :
    MeasurableSet {w : Fin N → ℝ | inCenteredCube T w} := by
  have h : {w : Fin N → ℝ | inCenteredCube T w} =
      ⋂ r : Fin N, (fun w : Fin N → ℝ ↦ |w r|) ⁻¹' Set.Iic (T / 2) := by ext w; simp
  exact h ▸ MeasurableSet.iInter fun r ↦
    measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_pi_apply r))
/-- For `0 ≤ T`, membership in `[-T / 2, T / 2]^N` is equivalent to `‖WithLp.toLp ⊤ w‖ ≤ T / 2`. -/
theorem inCenteredCube_iff_norm_toLp_le {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (w : Fin N → ℝ) :
    inCenteredCube T w ↔ ‖WithLp.toLp ⊤ w‖ ≤ T / 2 := by
  refine ⟨fun hw ↦ ?_, fun hn r ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [show WithLp.toLp ⊤ w = 0 by ext r; exact Fin.elim0 r, norm_zero]; linarith
    · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun r ↦ by simpa [PiLp.toLp_apply, Real.norm_eq_abs] using hw r
  · simpa [PiLp.toLp_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (WithLp.toLp ⊤ w) r).trans hn
/-- For `0 ≤ T`, exiting `[-T / 2, T / 2]^N` is equivalent to `T / 2 < ‖WithLp.toLp ⊤ w‖`. -/
theorem not_inCenteredCube_iff_lt_norm_toLp {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (w : Fin N → ℝ) :
    ¬ inCenteredCube T w ↔ T / 2 < ‖WithLp.toLp ⊤ w‖ := by
  rw [inCenteredCube_iff_norm_toLp_le hT, not_le]
/-- Product uniform measure on the centered cube `[-T / 2, T / 2]^N`. -/
noncomputable def cubeUniformMeasure (N : ℕ) (T : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure (-T / 2) (T / 2)
theorem cubeUniformMeasure_def (N : ℕ) (T : ℝ) : cubeUniformMeasure N T =
    Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure (-T / 2) (T / 2) := by rfl
instance instIsFiniteMeasureCubeUniformMeasure (N : ℕ) (T : ℝ) :
    IsFiniteMeasure (cubeUniformMeasure N T) := by rw [cubeUniformMeasure_def]; infer_instance
/-- For `0 < T`, `cubeUniformMeasure N T` is a Borel probability measure on `Fin N → ℝ`. -/
theorem isProbabilityMeasure_cubeUniformMeasure {N : ℕ} {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (cubeUniformMeasure N T) := by
  rw [cubeUniformMeasure_def]
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := -T / 2) (b := T / 2)
    (by linarith); infer_instance
/-- For `0 < T`, `cubeUniformMeasure N T` is supported almost surely on `inCenteredCube T`. -/
theorem ae_inCenteredCube_cubeUniformMeasure {N : ℕ} {T : ℝ} (hT : 0 < T) :
    ∀ᵐ w ∂cubeUniformMeasure N T, inCenteredCube T w := by
  let μ₁ := TauCeti.Probability.uniformMeasure (-T / 2) (T / 2)
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := -T / 2) (b := T / 2)
    (by linarith)
  refine eventually_all.mpr fun r ↦ ?_; rw [cubeUniformMeasure_def]
  filter_upwards [(measurePreserving_eval (fun _ : Fin N ↦ μ₁) r).quasiMeasurePreserving.ae
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with w hw
  exact abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
private lemma cubeUniformMeasure_eq_smul_restrict_volume (N : ℕ) (T : ℝ) :
    cubeUniformMeasure N T = ((ENNReal.ofReal T)⁻¹ ^ N) •
      (volume : Measure (Fin N → ℝ)).restrict {w | inCenteredCube T w} := by
  rw [cubeUniformMeasure_def]; refine Measure.pi_eq fun s hs ↦ ?_
  have hcube_pi : {w : Fin N → ℝ | inCenteredCube T w} =
      Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-T / 2) (T / 2) := by
    ext w; simp only [Set.mem_ofPred_eq, inCenteredCube_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc, abs_le]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, h₂⟩⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs), hcube_pi,
    ← Set.pi_inter_distrib, volume_pi_pi,
    show ((ENNReal.ofReal T)⁻¹ ^ N) = ∏ _ : Fin N, (ENNReal.ofReal T)⁻¹ by simp,
    ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← Measure.restrict_apply (hs r), restrict_Ioc_eq_restrict_Icc.symm,
    Measure.restrict_apply (hs r), TauCeti.Probability.uniformMeasure_apply,
    show T / 2 - -T / 2 = T by ring]
/-- Coordinatewise clamping projection onto the centered cube `[-T / 2, T / 2]^N`. -/
noncomputable def clampCenteredCube {N : ℕ} (T : ℝ) (w : Fin N → ℝ) : Fin N → ℝ :=
  fun r ↦ max (-T / 2) (min (T / 2) (w r))
theorem clampCenteredCube_def {N : ℕ} (T : ℝ) :
    clampCenteredCube (N := N) T = fun w r ↦ max (-T / 2) (min (T / 2) (w r)) := by rfl
@[simp, grind =] theorem clampCenteredCube_apply {N : ℕ} (T : ℝ) (w : Fin N → ℝ) (r : Fin N) :
    clampCenteredCube T w r = max (-T / 2) (min (T / 2) (w r)) := by rfl
/-- `clampCenteredCube T` is Borel measurable. -/
@[fun_prop] theorem measurable_clampCenteredCube {N : ℕ} (T : ℝ) :
    Measurable (clampCenteredCube (N := N) T) :=
  Measurable.of_eval fun r ↦ measurable_const.max (measurable_const.min (measurable_pi_apply r))
/-- For `0 ≤ T`, `clampCenteredCube T w` deterministically lies in `[-T / 2, T / 2]^N`. -/
theorem inCenteredCube_clampCenteredCube {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (w : Fin N → ℝ) :
    inCenteredCube T (clampCenteredCube T w) := fun r ↦ by
  rw [clampCenteredCube_apply, abs_le]
  exact ⟨by linarith [le_max_left (-T / 2) (min (T / 2) (w r))],
    max_le (by linarith) (min_le_left _ _)⟩
/-- `clampCenteredCube T` fixes every vector already in `[-T / 2, T / 2]^N`. -/
theorem clampCenteredCube_eq_of_inCenteredCube {N : ℕ} {T : ℝ} {w : Fin N → ℝ}
    (hw : inCenteredCube T w) : clampCenteredCube T w = w := by
  ext r; obtain ⟨h₁, h₂⟩ := abs_le.mp (hw r)
  rw [clampCenteredCube_apply, min_eq_right h₂, max_eq_right (by linarith)]
/-- For `0 < T`, `clampCenteredCube T` agrees a.e. with `id` under `cubeUniformMeasure N T`. -/
theorem ae_clampCenteredCube_eq_id {N : ℕ} {T : ℝ} (hT : 0 < T) :
    clampCenteredCube T =ᵐ[cubeUniformMeasure N T] id :=
  (ae_inCenteredCube_cubeUniformMeasure hT).mono fun _ ↦ clampCenteredCube_eq_of_inCenteredCube
/-- For `0 < T`, clamping preserves `cubeUniformMeasure N T`. -/
theorem hasLaw_clampCenteredCube {N : ℕ} {T : ℝ} (hT : 0 < T) :
    HasLaw (clampCenteredCube T) (cubeUniformMeasure N T) (cubeUniformMeasure N T) :=
  HasLaw.id.congr (ae_clampCenteredCube_eq_id hT)

/-! ### Exact 1D shift exit probability and Lemma 4 `ℓ^∞`/`ℓ¹` cube exit bound -/

/-- Exact 1D exit probability from `[-T / 2, T / 2]` under shift by `t : ℝ`: if `w₁` has law
`uniformMeasure (-T / 2) (T / 2)` (`0 < T`), `P.real {ω | T / 2 < |w₁ ω + t|} = min (|t| / T) 1`. -/
theorem prob_abs_add_gt_half_eq {T : ℝ} (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w₁ : Ω → ℝ} (hw₁ : HasLaw w₁ (TauCeti.Probability.uniformMeasure (-T / 2) (T / 2)) P)
    (t : ℝ) : P.real {ω | T / 2 < |w₁ ω + t|} = min (|t| / T) 1 := by
  have hS : MeasurableSet {x : ℝ | T / 2 < |x + t|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.add_const t))
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  rw [hw₁.measureReal_eq hS, measureReal_def, TauCeti.Probability.uniformMeasure_apply,
    show T / 2 - -T / 2 = T by ring, ← ENNReal.ofReal_inv_of_pos hT]
  by_cases htT : |t| ≤ T
  · obtain ⟨ht₁, ht₂⟩ := abs_le.mp htT; rcases le_or_gt 0 t with ht | ht
    · have hinter : {x : ℝ | T / 2 < |x + t|} ∩ Ioc (-T / 2) (T / 2) = Ioc (T / 2 - t) (T / 2) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, lt_abs]
        exact ⟨fun ⟨h, _, hx₂⟩ ↦ ⟨h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith), hx₂⟩,
          fun ⟨hx₁, hx₂⟩ ↦ ⟨Or.inl (by linarith), by linarith, hx₂⟩⟩
      rw [hinter, Real.volume_Ioc, ← ENNReal.ofReal_mul hTi,
        ENNReal.toReal_ofReal (mul_nonneg hTi (by linarith)),
        min_eq_left ((div_le_one hT).mpr htT), abs_of_nonneg ht]; ring
    · have hinter : {x : ℝ | T / 2 < |x + t|} ∩ Ioc (-T / 2) (T / 2) =
          Ioo (-T / 2) (-T / 2 - t) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo, lt_abs]
        exact ⟨fun ⟨h, hx₁, _⟩ ↦ ⟨hx₁, h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩,
          fun ⟨hx₁, hx₂⟩ ↦ ⟨Or.inr (by linarith), hx₁, by linarith⟩⟩
      rw [hinter, Real.volume_Ioo, ← ENNReal.ofReal_mul hTi,
        ENNReal.toReal_ofReal (mul_nonneg hTi (by linarith)),
        min_eq_left ((div_le_one hT).mpr htT), abs_of_neg ht]; ring
  · have hinter : {x : ℝ | T / 2 < |x + t|} ∩ Ioc (-T / 2) (T / 2) = Ioc (-T / 2) (T / 2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
      refine ⟨fun h ↦ h.2, fun ⟨hx₁, hx₂⟩ ↦ ⟨?_, hx₁, hx₂⟩⟩
      have htri : |t| ≤ |x + t| + |(-x)| :=
        (congrArg abs (by ring : t = (x + t) + (-x))).trans_le (abs_add_le (x + t) (-x))
      have hx_abs : |x| ≤ T / 2 := abs_le.mpr ⟨by linarith, hx₂⟩
      rw [abs_neg] at htri; linarith [not_le.mp htT]
    rw [hinter, Real.volume_Ioc, ← ENNReal.ofReal_mul hTi,
      ENNReal.toReal_ofReal (mul_nonneg hTi (by linarith)),
      min_eq_right ((one_le_div hT).mpr (not_le.mp htT).le)]; field_simp; ring
/-- **Cube exit union bound (`inCenteredCube` form).** For `w` uniform in `[-T / 2, T / 2]^N`
(`0 < T`) and `v : Fin N → ℝ`, `P.real {ω | ¬ inCenteredCube T (w ω + v)} ≤ ‖v‖₁ / T`. -/
theorem prob_not_inCenteredCube_add_le {N : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {w : Ω → Fin N → ℝ} (hw : HasLaw w (cubeUniformMeasure N T) P)
    (v : Fin N → ℝ) : P.real {ω | ¬ inCenteredCube T (w ω + v)} ≤ ‖WithLp.toLp 1 v‖ / T := by
  let μ := cubeUniformMeasure N T; let μ₁ := TauCeti.Probability.uniformMeasure (-T / 2) (T / 2)
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := -T / 2) (b := T / 2)
    (by linarith)
  rw [hw.measureReal_eq (p := fun z ↦ ¬ inCenteredCube T (z + v))
    (((measurableSet_inCenteredCube T).preimage (measurable_id.add_const v)).compl)]
  have hunion : {z : Fin N → ℝ | ¬ inCenteredCube T (z + v)} =
      ⋃ r : Fin N, {z : Fin N → ℝ | T / 2 < |z r + v r|} := by ext z; simp
  have hle_sum : μ.real (⋃ r : Fin N, {z : Fin N → ℝ | T / 2 < |z r + v r|}) ≤
      ∑ r : Fin N, μ.real {z : Fin N → ℝ | T / 2 < |z r + v r|} := by
    simp_rw [measureReal_def]; rw [← ENNReal.toReal_sum fun r _ ↦ measure_ne_top μ _]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun r _ ↦ measure_ne_top μ _)
      (measure_iUnion_fintype_le μ _)
  rw [hunion]; refine hle_sum.trans
    ((Finset.sum_le_sum (g := fun r : Fin N ↦ |v r| / T) fun r _ ↦ ?_).trans_eq ?_)
  · have hlaw_r : HasLaw (fun z : Fin N → ℝ ↦ z r) μ₁ μ := by
      rw [show μ = Measure.pi fun _ : Fin N ↦ μ₁ from cubeUniformMeasure_def N T]
      exact (measurePreserving_eval (fun _ : Fin N ↦ μ₁) r).hasLaw
    exact (prob_abs_add_gt_half_eq hT hlaw_r (v r)).trans_le (min_le_left _ _)
  · rw [← Finset.sum_div, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]
/-- **Cube exit `ℓ^∞` tail bound (Lemma 4).** For `w` uniformly distributed in `[-T / 2, T / 2]^N`
(`0 < T`) and `v : Fin N → ℝ`, `P.real {ω | T / 2 < ‖WithLp.toLp ⊤ (w ω + v)‖} ≤ ‖v‖₁ / T`. -/
theorem prob_linf_add_gt_half_le {N : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {w : Ω → Fin N → ℝ} (hw : HasLaw w (cubeUniformMeasure N T) P)
    (v : Fin N → ℝ) : P.real {ω | T / 2 < ‖WithLp.toLp ⊤ (w ω + v)‖} ≤ ‖WithLp.toLp 1 v‖ / T := by
  have hset : {ω | T / 2 < ‖WithLp.toLp ⊤ (w ω + v)‖} = {ω | ¬ inCenteredCube T (w ω + v)} :=
    Set.ext fun ω ↦ (not_inCenteredCube_iff_lt_norm_toLp hT.le (w ω + v)).symm
  exact hset ▸ prob_not_inCenteredCube_add_le hT hw v

/-! ### Explicit retained-online cube-walk thinning rule and deterministic `ℓ^∞` bound -/

/-- Single step of the centered-cube walk: moves to `w + vs.2 • vs.1` if in `[-T / 2, T / 2]^N`. -/
noncomputable def cubeStep {N : ℕ} (T : ℝ) (w : Fin N → ℝ) (vs : (Fin N → ℝ) × ℝ) : Fin N → ℝ :=
  if inCenteredCube T (w + vs.2 • vs.1) then w + vs.2 • vs.1 else w
theorem cubeStep_def {N : ℕ} (T : ℝ) : cubeStep (N := N) T =
    fun w vs ↦ if inCenteredCube T (w + vs.2 • vs.1) then w + vs.2 • vs.1 else w := by rfl
@[simp, grind =] theorem cubeStep_apply {N : ℕ} (T : ℝ) (w : Fin N → ℝ) (vs : (Fin N → ℝ) × ℝ) :
    cubeStep T w vs = if inCenteredCube T (w + vs.2 • vs.1) then w + vs.2 • vs.1 else w := by rfl
/-- `cubeStep T` is jointly Borel measurable. -/
@[fun_prop] theorem measurable_cubeStep {N : ℕ} (T : ℝ) :
    Measurable (Function.uncurry (cubeStep (N := N) T)) := by
  have hsum : Measurable (fun p : (Fin N → ℝ) × ((Fin N → ℝ) × ℝ) ↦ p.1 + p.2.2 • p.2.1) :=
    measurable_fst.add ((measurable_snd.comp measurable_snd).smul
      (measurable_fst.comp measurable_snd))
  exact Measurable.ite ((measurableSet_inCenteredCube T).preimage hsum) hsum measurable_fst
/-- `cubeStep T` preserves `inCenteredCube T`. -/
theorem inCenteredCube_cubeStep {N : ℕ} {T : ℝ} {w : Fin N → ℝ} (hw : inCenteredCube T w)
    (vs : (Fin N → ℝ) × ℝ) : inCenteredCube T (cubeStep T w vs) := by
  rw [cubeStep_apply]; split_ifs with h; exacts [h, hw]
/-- State `w_k ∈ [-T / 2, T / 2]^N` of the online cube walk from `w_0 = clampCenteredCube T ξ`. -/
noncomputable def cubeWalkPrefixState {N : ℕ} (T : ℝ) (ξ : Fin N → ℝ) :
    {k : ℕ} → (Fin k → (Fin N → ℝ) × ℝ) → Fin N → ℝ
  | 0, _ => clampCenteredCube T ξ
  | k + 1, pref =>
    cubeStep T (cubeWalkPrefixState T ξ (fun j : Fin k ↦ pref j.castSucc)) (pref (Fin.last k))
@[simp, grind =] theorem cubeWalkPrefixState_zero {N : ℕ} (T : ℝ) (ξ : Fin N → ℝ)
    (p : Fin 0 → (Fin N → ℝ) × ℝ) : cubeWalkPrefixState T ξ p = clampCenteredCube T ξ := by rfl
@[simp, grind =] theorem cubeWalkPrefixState_succ {N : ℕ} (T : ℝ) (ξ : Fin N → ℝ) {k : ℕ}
    (pref : Fin (k + 1) → (Fin N → ℝ) × ℝ) : cubeWalkPrefixState T ξ pref =
      cubeStep T (cubeWalkPrefixState T ξ (fun j : Fin k ↦ pref j.castSucc))
        (pref (Fin.last k)) := by rfl
/-- `cubeWalkPrefixState T` is jointly Borel measurable in `(ξ, pref)` for every length `k`. -/
@[fun_prop] theorem measurable_cubeWalkPrefixState {N : ℕ} (T : ℝ) (k : ℕ) :
    Measurable (Function.uncurry
      (fun (ξ : Fin N → ℝ) (pref : Fin k → (Fin N → ℝ) × ℝ) ↦ cubeWalkPrefixState T ξ pref)) := by
  induction k with
  | zero => exact (measurable_clampCenteredCube T).comp measurable_fst
  | succ k ih =>
    exact (measurable_cubeStep T).comp ((ih.comp (measurable_fst.prodMk
      (Measurable.of_eval fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_snd))).prodMk
      ((measurable_pi_apply (Fin.last k)).comp measurable_snd))
/-- For `0 ≤ T`, every state `cubeWalkPrefixState T ξ pref` lies in `[-T / 2, T / 2]^N`. -/
theorem inCenteredCube_cubeWalkPrefixState {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (ξ : Fin N → ℝ) :
    ∀ {k : ℕ} (pref : Fin k → (Fin N → ℝ) × ℝ), inCenteredCube T (cubeWalkPrefixState T ξ pref)
  | 0, _ => inCenteredCube_clampCenteredCube hT ξ
  | _ + 1, pref => inCenteredCube_cubeStep (inCenteredCube_cubeWalkPrefixState hT ξ _) (pref _)
/-- Online keep/discard decision rule on stream items `(v_i, ε_i) : (Fin N → ℝ) × ℝ`. -/
noncomputable def cubeThinningKeep (N : ℕ) (T : ℝ) {m : ℕ} (i : Fin m)
    (ξ : Fin N → ℝ) (pref : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × ℝ) : Bool :=
  decide (inCenteredCube T (cubeWalkPrefixState T ξ (fun j : Fin (i : ℕ) ↦ pref j.castSucc) +
    (pref (Fin.last (i : ℕ))).2 • (pref (Fin.last (i : ℕ))).1))
theorem cubeThinningKeep_def (N : ℕ) (T : ℝ) {m : ℕ} : cubeThinningKeep (m := m) N T =
    fun (i : Fin m) (ξ : Fin N → ℝ) (pref : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × ℝ) ↦
      decide (inCenteredCube T (cubeWalkPrefixState T ξ (fun j : Fin (i : ℕ) ↦ pref j.castSucc) +
        (pref (Fin.last (i : ℕ))).2 • (pref (Fin.last (i : ℕ))).1)) := by rfl
@[simp, grind =] theorem cubeThinningKeep_apply (N : ℕ) (T : ℝ) {m : ℕ} (i : Fin m)
    (ξ : Fin N → ℝ) (pref : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × ℝ) :
    cubeThinningKeep N T i ξ pref = decide (inCenteredCube T
      (cubeWalkPrefixState T ξ (fun j : Fin (i : ℕ) ↦ pref j.castSucc) +
        (pref (Fin.last (i : ℕ))).2 • (pref (Fin.last (i : ℕ))).1)) := by rfl
private lemma evalOnlineKeep_cubeThinningKeep_eq {m N : ℕ} (T : ℝ) (ξ : Fin N → ℝ)
    (s : Fin m → (Fin N → ℝ) × ℝ) (i : Fin m) :
    evalOnlineKeep (cubeThinningKeep N T) ξ s i = decide (inCenteredCube T
      (cubeWalkPrefixState T ξ (fun j : Fin (i : ℕ) ↦ s ⟨j.1, j.2.trans i.isLt⟩) +
        (s i).2 • (s i).1)) := by
  rw [evalOnlineKeep_apply, cubeThinningKeep_apply]
  have hpref : (fun j : Fin (i : ℕ) ↦ streamPrefix s i j.castSucc) =
      fun j : Fin (i : ℕ) ↦ s ⟨j.1, j.2.trans i.isLt⟩ := by ext j <;> simp [streamPrefix_apply]
  rw [hpref, show streamPrefix s i (Fin.last (i : ℕ)) = s i by simp [streamPrefix_apply]]
private lemma cubeWalkPrefixState_congr_of_retained {m N : ℕ} (T : ℝ) (ξ : Fin N → ℝ)
    {s₁ s₂ : Fin m → (Fin N → ℝ) × ℝ} {k : ℕ} (hk : k ≤ m)
    (hprev : ∀ j : Fin m, (j : ℕ) < k →
      evalOnlineKeep (cubeThinningKeep N T) ξ s₁ j =
        evalOnlineKeep (cubeThinningKeep N T) ξ s₂ j ∧
      (evalOnlineKeep (cubeThinningKeep N T) ξ s₁ j = true → s₁ j = s₂ j)) :
    cubeWalkPrefixState T ξ (fun j : Fin k ↦ s₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) =
      cubeWalkPrefixState T ξ (fun j : Fin k ↦ s₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j₀ : Fin m := ⟨k, hk⟩; obtain ⟨hdec, hret⟩ := hprev j₀ (Nat.lt_succ_self k)
    have heq_w := ih (Nat.le_of_succ_le hk) fun j hj ↦ hprev j (Nat.lt_succ_of_lt hj)
    simp only [evalOnlineKeep_cubeThinningKeep_eq] at hdec hret
    simp only [cubeWalkPrefixState_succ, Fin.val_castSucc, Fin.val_last]
    change cubeStep T (cubeWalkPrefixState T ξ (fun j : Fin k ↦ s₁ ⟨j.1, _⟩)) (s₁ j₀) =
      cubeStep T (cubeWalkPrefixState T ξ (fun j : Fin k ↦ s₂ ⟨j.1, _⟩)) (s₂ j₀)
    rw [heq_w, cubeStep_apply, cubeStep_apply]; split_ifs with h₁ h₂ h₂
    · rw [hret (by rw [heq_w]; exact decide_eq_true h₁)]
    · exact absurd (of_decide_eq_true (by rw [← hdec, heq_w]; exact decide_eq_true h₁)) h₂
    · exact absurd h₂ (of_decide_eq_false (by rw [← hdec, heq_w]; exact decide_eq_false h₁))
    · rfl
/-- `cubeThinningKeep N T` is a causal retained-online stream thinning rule. -/
theorem isRetainedOnlineStreamRule_cubeThinningKeep (N : ℕ) (T : ℝ) {m : ℕ} :
    IsRetainedOnlineStreamRule (cubeThinningKeep (m := m) N T) := by
  rw [isRetainedOnlineStreamRule_iff]; refine ⟨fun i ↦ ?_, fun ξ s₁ s₂ i hsi hprev ↦ ?_⟩
  · have hprev_m : Measurable
        (fun p : (Fin N → ℝ) × (Fin ((i : ℕ) + 1) → (Fin N → ℝ) × ℝ) ↦
          cubeWalkPrefixState T p.1 (fun j : Fin (i : ℕ) ↦ p.2 j.castSucc)) :=
      (measurable_cubeWalkPrefixState T (i : ℕ)).comp (measurable_fst.prodMk
        (Measurable.of_eval fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_snd))
    have hlast_m : Measurable
        (fun p : (Fin N → ℝ) × (Fin ((i : ℕ) + 1) → (Fin N → ℝ) × ℝ) ↦ p.2 (Fin.last (i : ℕ))) :=
      (measurable_pi_apply (Fin.last (i : ℕ))).comp measurable_snd
    have hsum_m := hprev_m.add ((measurable_snd.comp hlast_m).smul (measurable_fst.comp hlast_m))
    have hfun : Function.uncurry (cubeThinningKeep N T i) = fun p ↦
        if inCenteredCube T (cubeWalkPrefixState T p.1 (fun j : Fin (i : ℕ) ↦ p.2 j.castSucc) +
          (p.2 (Fin.last (i : ℕ))).2 • (p.2 (Fin.last (i : ℕ))).1)
        then true else false := by ext p; simp [Function.uncurry, cubeThinningKeep_apply]
    exact hfun ▸ Measurable.ite ((measurableSet_inCenteredCube T).preimage hsum_m)
      measurable_const measurable_const
  · rw [evalOnlineKeep_cubeThinningKeep_eq, evalOnlineKeep_cubeThinningKeep_eq, hsi,
      cubeWalkPrefixState_congr_of_retained T ξ i.isLt.le hprev]
private lemma cubeWalkPrefixState_eq_add_runningSum {m N : ℕ} (T : ℝ) (ξ : Fin N → ℝ)
    (s : Fin m → (Fin N → ℝ) × ℝ) {k : ℕ} (hk : k ≤ m) :
    cubeWalkPrefixState T ξ (fun j : Fin k ↦ s ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) =
      clampCenteredCube T ξ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
        if evalOnlineKeep (cubeThinningKeep N T) ξ s i then (s i).2 • (s i).1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i₀ : Fin m := ⟨k, hk⟩
    have hfilter : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k + 1) =
        insert i₀ (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, i₀]; omega
    simp only [cubeWalkPrefixState_succ, Fin.val_castSucc, Fin.val_last]
    change cubeStep T (cubeWalkPrefixState T ξ (fun j : Fin k ↦ s ⟨j.1, _⟩)) (s i₀) = _
    rw [hfilter, Finset.sum_insert (by simp [i₀]), evalOnlineKeep_cubeThinningKeep_eq,
      cubeStep_apply]; split_ifs with h₁ h₂ h₂
    · rw [ih (Nat.le_of_succ_le hk)]; abel
    · exact absurd (decide_eq_true h₁) h₂
    · exact absurd (of_decide_eq_true h₂) h₁
    · rw [zero_add, ih (Nat.le_of_succ_le hk)]
/-- **Deterministic `ℓ^∞` running-sum bound for `cubeThinningKeep`.** For `0 ≤ T`, every seed `ξ`,
vectors `v`, signs `ε`, and `k : ℕ`, the accepted running sum up to `k` has `ℓ^∞` norm `≤ T`. -/
theorem norm_toLp_runningSum_cubeThinningKeep_le {m N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (ξ : Fin N → ℝ) (v : Fin m → Fin N → ℝ) (ε : Fin m → ℝ) (k : ℕ) :
    ‖WithLp.toLp ⊤ (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
      if evalOnlineKeep (cubeThinningKeep N T) ξ (fun j ↦ (v j, ε j)) i
      then ε i • v i else 0)‖ ≤ T := by
  let s : Fin m → (Fin N → ℝ) × ℝ := fun j ↦ (v j, ε j)
  have hk'_le : min k m ≤ m := Nat.min_le_right k m
  have hfilter : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k) =
      Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < min k m) := by ext i; simp [lt_min_iff]
  let w_k := cubeWalkPrefixState T ξ fun j : Fin (min k m) ↦ s ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'_le⟩
  have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
        if evalOnlineKeep (cubeThinningKeep N T) ξ s i then ε i • v i else 0) =
      w_k - clampCenteredCube T ξ := by
    dsimp only [w_k]; rw [hfilter, cubeWalkPrefixState_eq_add_runningSum T ξ s hk'_le]; abel
  have hw_norm := (inCenteredCube_iff_norm_toLp_le hT w_k).mp
    (inCenteredCube_cubeWalkPrefixState hT ξ _)
  have h0_norm := (inCenteredCube_iff_norm_toLp_le hT _).mp (inCenteredCube_clampCenteredCube hT ξ)
  have hsub : WithLp.toLp ⊤ (w_k - clampCenteredCube T ξ) =
      WithLp.toLp ⊤ w_k - WithLp.toLp ⊤ (clampCenteredCube T ξ) := rfl
  rw [hsum_eq, hsub]; exact (norm_sub_le _ _).trans (by linarith)

/-! ### Measure-preserving Rademacher cube-walk involution and stationarity -/

/-- Symmetric Rademacher cube-walk involution mapping `(w, s)` to `(w + s • v, -s)` when
`w + s • v ∈ [-T / 2, T / 2]^N` and fixing `(w, s)` otherwise. -/
noncomputable def cubeStepInvolution {N : ℕ} (T : ℝ) (v : Fin N → ℝ)
    (p : (Fin N → ℝ) × ℝ) : (Fin N → ℝ) × ℝ :=
  if inCenteredCube T (p.1 + p.2 • v) then (p.1 + p.2 • v, -p.2) else p
theorem cubeStepInvolution_def {N : ℕ} (T : ℝ) (v : Fin N → ℝ) : cubeStepInvolution T v =
    fun p ↦ if inCenteredCube T (p.1 + p.2 • v) then (p.1 + p.2 • v, -p.2) else p := by rfl
@[simp, grind =] theorem cubeStepInvolution_apply {N : ℕ} (T : ℝ) (v : Fin N → ℝ)
    (p : (Fin N → ℝ) × ℝ) : cubeStepInvolution T v p =
      if inCenteredCube T (p.1 + p.2 • v) then (p.1 + p.2 • v, -p.2) else p := by rfl
theorem fst_cubeStepInvolution {N : ℕ} (T : ℝ) (v : Fin N → ℝ)
    (p : (Fin N → ℝ) × ℝ) : (cubeStepInvolution T v p).1 = cubeStep T p.1 (v, p.2) := by
  rw [cubeStepInvolution_apply, cubeStep_apply]; split_ifs <;> rfl
/-- On `{p | inCenteredCube T p.1}`, `cubeStepInvolution T v` is an involution. -/
theorem cubeStepInvolution_involutive_of_inCenteredCube {N : ℕ} {T : ℝ} (v : Fin N → ℝ)
    {p : (Fin N → ℝ) × ℝ} (hw : inCenteredCube T p.1) :
    cubeStepInvolution T v (cubeStepInvolution T v p) = p := by
  by_cases h : inCenteredCube T (p.1 + p.2 • v)
  · have h1 : cubeStepInvolution T v p = (p.1 + p.2 • v, -p.2) := by
      rw [cubeStepInvolution_apply]; split_ifs; rfl
    rw [h1, cubeStepInvolution_apply, show p.1 + p.2 • v + (-p.2) • v = p.1 by module]
    split_ifs; exact Prod.ext rfl (neg_neg p.2)
  · have h1 : cubeStepInvolution T v p = p := by rw [cubeStepInvolution_apply]; split_ifs; rfl
    rw [h1, h1]
/-- `cubeStepInvolution T v` is Borel measurable. -/
@[fun_prop] theorem measurable_cubeStepInvolution {N : ℕ} (T : ℝ) (v : Fin N → ℝ) :
    Measurable (cubeStepInvolution T v) := by
  have hsum : Measurable (fun p : (Fin N → ℝ) × ℝ ↦ p.1 + p.2 • v) :=
    measurable_fst.add (measurable_snd.smul measurable_const)
  exact Measurable.ite ((measurableSet_inCenteredCube T).preimage hsum)
    (hsum.prodMk measurable_snd.neg) measurable_id
private lemma prod_rademacherMeasure_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S : Set (α × ℝ)} (hS : MeasurableSet S) :
    (μ.prod TauCeti.Probability.rademacherMeasure) S =
      (1 / 2 : ℝ≥0) • μ {w | (w, -1) ∈ S} + (1 / 2 : ℝ≥0) • μ {w | (w, 1) ∈ S} := by
  have hm (s : ℝ) : MeasurableSet {w : α | (w, s) ∈ S} :=
    hS.preimage (measurable_id.prodMk measurable_const)
  rw [Measure.prod_apply hS]
  have hpoint (w : α) : TauCeti.Probability.rademacherMeasure (Prod.mk w ⁻¹' S) =
      (1 / 2 : ℝ≥0) * ({w' : α | (w', (-1 : ℝ)) ∈ S}).indicator 1 w +
        (1 / 2 : ℝ≥0) * ({w' : α | (w', (1 : ℝ)) ∈ S}).indicator 1 w := by
    have hpre : MeasurableSet (Prod.mk w ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hpre]; rfl
  simp_rw [hpoint]; rw [lintegral_add_left ((measurable_one.indicator (hm (-1))).const_mul _),
    lintegral_const_mul _ (measurable_one.indicator (hm (-1))),
    lintegral_const_mul _ (measurable_one.indicator (hm 1)),
    lintegral_indicator_one (hm (-1)), lintegral_indicator_one (hm 1)]; rfl
private lemma volume_preimage_cubeStepInvolution_slice {N : ℕ} (T : ℝ) (v : Fin N → ℝ)
    (E : Set ((Fin N → ℝ) × ℝ)) (s₀ : ℝ) :
    (volume : Measure (Fin N → ℝ))
        ({w | (w, s₀) ∈ cubeStepInvolution T v ⁻¹' E} ∩ {w | inCenteredCube T w}) =
      volume {w | (w, -s₀) ∈ E ∧ inCenteredCube T (w - s₀ • v) ∧ inCenteredCube T w} +
        volume {w | (w, s₀) ∈ E ∧ ¬ inCenteredCube T (w + s₀ • v) ∧ inCenteredCube T w} := by
  have hm : MeasurableSet {w : Fin N → ℝ | inCenteredCube T (w + s₀ • v)} :=
    (measurableSet_inCenteredCube T).preimage (measurable_id.add_const (s₀ • v))
  rw [← measure_inter_add_sdiff
    ({w : Fin N → ℝ | (w, s₀) ∈ cubeStepInvolution T v ⁻¹' E} ∩ {w | inCenteredCube T w}) hm]
  have h₁ : ({w : Fin N → ℝ | (w, s₀) ∈ cubeStepInvolution T v ⁻¹' E} ∩
      {w | inCenteredCube T w}) ∩ {w | inCenteredCube T (w + s₀ • v)} =
      (fun w : Fin N → ℝ ↦ w + s₀ • v) ⁻¹'
        {w | (w, -s₀) ∈ E ∧ inCenteredCube T (w - s₀ • v) ∧ inCenteredCube T w} := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      cubeStepInvolution_apply, add_sub_cancel_right]; split_ifs <;> tauto
  have h₂ : ({w : Fin N → ℝ | (w, s₀) ∈ cubeStepInvolution T v ⁻¹' E} ∩
      {w | inCenteredCube T w}) \ {w | inCenteredCube T (w + s₀ • v)} =
      {w | (w, s₀) ∈ E ∧ ¬ inCenteredCube T (w + s₀ • v) ∧ inCenteredCube T w} := by
    ext w; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      cubeStepInvolution_apply]; split_ifs <;> tauto
  rw [h₁, h₂, measure_preimage_add_right]
private lemma volume_cube_slice_split {N : ℕ} (T : ℝ) (v : Fin N → ℝ)
    (E : Set ((Fin N → ℝ) × ℝ)) (s₀ : ℝ) :
    (volume : Measure (Fin N → ℝ)) ({w | (w, s₀) ∈ E} ∩ {w | inCenteredCube T w}) =
      volume {w | (w, s₀) ∈ E ∧ inCenteredCube T (w + s₀ • v) ∧ inCenteredCube T w} +
        volume {w | (w, s₀) ∈ E ∧ ¬ inCenteredCube T (w + s₀ • v) ∧ inCenteredCube T w} := by
  have hm : MeasurableSet {w : Fin N → ℝ | inCenteredCube T (w + s₀ • v)} :=
    (measurableSet_inCenteredCube T).preimage (measurable_id.add_const (s₀ • v))
  rw [← measure_inter_add_sdiff ({w : Fin N → ℝ | (w, s₀) ∈ E} ∩ {w | inCenteredCube T w}) hm]
  congr 1 <;>
    (congr 1; ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto)

/-- **Measure preservation of the Rademacher cube-walk involution.** `cubeStepInvolution T v`
preserves `(cubeUniformMeasure N T).prod TauCeti.Probability.rademacherMeasure`. -/
theorem measurePreserving_cubeStepInvolution {N : ℕ} (T : ℝ) (v : Fin N → ℝ) :
    MeasurePreserving (cubeStepInvolution T v)
      ((cubeUniformMeasure N T).prod TauCeti.Probability.rademacherMeasure)
      ((cubeUniformMeasure N T).prod TauCeti.Probability.rademacherMeasure) := by
  let Φ := cubeStepInvolution T v; have hΦ : Measurable Φ := measurable_cubeStepInvolution T v
  have hm (S : Set ((Fin N → ℝ) × ℝ)) (hS : MeasurableSet S) (s₀ : ℝ) :
      MeasurableSet {w : Fin N → ℝ | (w, s₀) ∈ S} :=
    hS.preimage (measurable_id.prodMk measurable_const)
  refine ⟨hΦ, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hΦ hE, prod_rademacherMeasure_apply _ (hE.preimage hΦ),
    prod_rademacherMeasure_apply _ hE, cubeUniformMeasure_eq_smul_restrict_volume N T,
    smul_apply, smul_apply, smul_apply, smul_apply,
    Measure.restrict_apply (hm _ (hE.preimage hΦ) (-1)),
    Measure.restrict_apply (hm _ (hE.preimage hΦ) 1),
    Measure.restrict_apply (hm _ hE (-1)), Measure.restrict_apply (hm _ hE 1),
    volume_preimage_cubeStepInvolution_slice T v E (-1),
    volume_preimage_cubeStepInvolution_slice T v E 1,
    volume_cube_slice_split T v E (-1), volume_cube_slice_split T v E 1]
  have heq₁ : {w : Fin N → ℝ | (w, -(-1 : ℝ)) ∈ E ∧ inCenteredCube T (w - (-1 : ℝ) • v) ∧
      inCenteredCube T w} = {w | (w, (1 : ℝ)) ∈ E ∧ inCenteredCube T (w + (1 : ℝ) • v) ∧
      inCenteredCube T w} := by ext w; simp [sub_neg_eq_add]
  have heq₂ : {w : Fin N → ℝ | (w, -(1 : ℝ)) ∈ E ∧ inCenteredCube T (w - (1 : ℝ) • v) ∧
      inCenteredCube T w} = {w | (w, (-1 : ℝ)) ∈ E ∧ inCenteredCube T (w + (-1 : ℝ) • v) ∧
      inCenteredCube T w} := by ext w; simp [sub_eq_add_neg]
  rw [heq₁, heq₂]; simp only [ENNReal.smul_def, smul_eq_mul, mul_add]; ac_rfl
/-- **Stationarity of `cubeUniformMeasure N T` under a Rademacher cube step.** -/
theorem hasLaw_cubeStep {N : ℕ} {T : ℝ} (hT : 0 < T) (v : Fin N → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w : Ω → Fin N → ℝ}
    (hw : HasLaw w (cubeUniformMeasure N T) P)
    {s : Ω → ℝ} (hs : HasLaw s TauCeti.Probability.rademacherMeasure P) (hindep : IndepFun w s P) :
    HasLaw (fun ω ↦ cubeStep T (w ω) (v, s ω)) (cubeUniformMeasure N T) P := by
  let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT; let _ := hw.isProbabilityMeasure
  have hcomp : (Prod.fst ∘ cubeStepInvolution T v) =
      fun p : (Fin N → ℝ) × ℝ ↦ cubeStep T p.1 (v, p.2) := funext (fst_cubeStepInvolution T v)
  exact (hcomp ▸ measurePreserving_fst.comp
    (measurePreserving_cubeStepInvolution T v)).fun_comp_hasLaw (hindep.hasLaw_prod hw hs)
/-- **Single-step Rademacher cube exit bound.** For `0 < T`, `w` uniform in `[-T / 2, T / 2]^N`,
and independent Rademacher `s`, `P.real {ω | ¬ inCenteredCube T (w ω + s ω • v)} ≤ ‖v‖₁ / T`. -/
theorem prob_not_inCenteredCube_add_rademacher_le {N : ℕ} {T : ℝ} (hT : 0 < T) (v : Fin N → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w : Ω → Fin N → ℝ}
    (hw : HasLaw w (cubeUniformMeasure N T) P)
    {s : Ω → ℝ} (hs : HasLaw s TauCeti.Probability.rademacherMeasure P) (hindep : IndepFun w s P) :
    P.real {ω | ¬ inCenteredCube T (w ω + s ω • v)} ≤ ‖WithLp.toLp 1 v‖ / T := by
  let μ := cubeUniformMeasure N T; let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT
  let _ : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hmeas : MeasurableSet {p : (Fin N → ℝ) × ℝ | ¬ inCenteredCube T (p.1 + p.2 • v)} :=
    ((measurableSet_inCenteredCube T).preimage
      (measurable_fst.add (measurable_snd.smul measurable_const))).compl
  rw [(hindep.hasLaw_prod hw hs).measureReal_eq hmeas, measureReal_def,
    prod_rademacherMeasure_apply μ hmeas]
  change (((1 / 2 : ℝ≥0) • μ {w | ¬ inCenteredCube T (w + (-1 : ℝ) • v)} +
    (1 / 2 : ℝ≥0) • μ {w | ¬ inCenteredCube T (w + (1 : ℝ) • v)})).toReal ≤ _
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hb₁ : μ.real {w | ¬ inCenteredCube T (w + (-1 : ℝ) • v)} ≤ ‖WithLp.toLp 1 v‖ / T := by
    simpa [neg_one_smul] using prob_not_inCenteredCube_add_le hT HasLaw.id (-v)
  have hb₂ : μ.real {w | ¬ inCenteredCube T (w + (1 : ℝ) • v)} ≤ ‖WithLp.toLp 1 v‖ / T := by
    simpa [one_smul] using prob_not_inCenteredCube_add_le hT HasLaw.id v
  simp only [← measureReal_def, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]; linarith

/-! ### Inductive walk stationarity, Proposition 3, and random-vector Fubini corollary -/

private lemma measurable_evalCubeKeep_pi {m N : ℕ} (T : ℝ) (v : Fin m → Fin N → ℝ) (i : Fin m) :
    Measurable (fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦
      evalOnlineKeep (cubeThinningKeep N T) p.1 (fun j ↦ (v j, p.2 j)) i) :=
  ((measurable_pi_apply i).comp
    (measurable_evalOnlineKeep (isRetainedOnlineStreamRule_cubeThinningKeep N T))).comp
    (measurable_fst.prodMk (Measurable.of_eval fun j ↦
      measurable_const.prodMk ((measurable_pi_apply j).comp measurable_snd)))
private lemma hasLaw_seed_rademacher {m : ℕ} (N : ℕ) {T : ℝ} (hT : 0 < T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ε : Fin m → Ω → ℝ}
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) : HasLaw (fun z : (Fin N → ℝ) × Ω ↦ (z.1, fun j ↦ ε j z.2))
      ((cubeUniformMeasure N T).prod
        (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure))
      ((cubeUniformMeasure N T).prod P) := by
  let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT
  exact (indepFun_prod₀ aemeasurable_id (hε_indep.hasLaw_pi hε_law).aemeasurable).hasLaw_prod
    measurePreserving_fst.hasLaw ((hε_indep.hasLaw_pi hε_law).fun_comp measurePreserving_snd.hasLaw)
private lemma indepFun_cubeWalkPrefixState_pi {m N : ℕ} {T : ℝ} (hT : 0 < T)
    (v : Fin m → Fin N → ℝ) (i : Fin m) :
    IndepFun (fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦ cubeWalkPrefixState T p.1
        (fun j : Fin (i : ℕ) ↦ (v ⟨j.1, j.2.trans i.isLt⟩, p.2 ⟨j.1, j.2.trans i.isLt⟩)))
      (fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦ p.2 i) ((cubeUniformMeasure N T).prod
        (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)) := by
  let Q := cubeUniformMeasure N T; let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT
  let μE := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure
  let π_pref : (Fin m → ℝ) → (Fin (i : ℕ) → ℝ) := fun e j ↦ e ⟨j.1, j.2.trans i.isLt⟩
  have hπ_pref : Measurable π_pref :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (⟨j.1, j.2.trans i.isLt⟩ : Fin m)
  let S : Set (Fin m) := {j : Fin m | (j : ℕ) < (i : ℕ)}
  have hind_E : IndepFun π_pref (fun e : Fin m → ℝ ↦ e i) μE :=
    ((iIndepFun_pi (X := fun _ : Fin m ↦ id) fun _ ↦ aemeasurable_id).indepFun_set
      S {i} (Set.disjoint_singleton_right.mpr (by simp [S])) fun j ↦ measurable_pi_apply j).comp
      (Measurable.of_eval fun j : Fin (i : ℕ) ↦
        measurable_pi_apply (Subtype.mk (⟨j.1, j.2.trans i.isLt⟩ : Fin m) j.2))
      (measurable_pi_apply (Subtype.mk i (Set.mem_singleton i)))
  have hpair_E := hind_E.hasLaw_prod (hasLaw_map hπ_pref.aemeasurable)
    (measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw
  have htriple := (indepFun_prod measurable_id (hπ_pref.prodMk (measurable_pi_apply i))).hasLaw_prod
    (measurePreserving_fst (μ := Q) (ν := μE)).hasLaw
    (hpair_E.fun_comp (measurePreserving_snd (μ := Q) (ν := μE)).hasLaw)
  have hassoc := (MeasureTheory.measurePreserving_prodAssoc Q (μE.map π_pref)
    TauCeti.Probability.rademacherMeasure).symm.fun_comp_hasLaw htriple
  have hind_base := (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.fun_comp_hasLaw hassoc)
    (measurePreserving_snd.fun_comp_hasLaw hassoc)).mpr hassoc
  exact hind_base.comp ((measurable_cubeWalkPrefixState T (i : ℕ)).comp (measurable_fst.prodMk
    (Measurable.of_eval fun j ↦
      measurable_const.prodMk ((measurable_pi_apply j).comp measurable_snd)))) measurable_id
private lemma hasLaw_cubeWalkPrefixState_pi {m N : ℕ} {T : ℝ} (hT : 0 < T)
    (v : Fin m → Fin N → ℝ) {k : ℕ} (hk : k ≤ m) :
    HasLaw (fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦ cubeWalkPrefixState T p.1
        (fun j : Fin k ↦ (v ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩,
          p.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)))
      (cubeUniformMeasure N T) ((cubeUniformMeasure N T).prod
        (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)) := by
  let Q := cubeUniformMeasure N T; let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT
  let μE := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure
  induction k with
  | zero => simpa [cubeWalkPrefixState_zero] using
      (hasLaw_clampCenteredCube hT).fun_comp (measurePreserving_fst (μ := Q) (ν := μE)).hasLaw
  | succ k ih =>
    let i₀ : Fin m := ⟨k, hk⟩
    simpa [cubeWalkPrefixState_succ, i₀] using hasLaw_cubeStep hT (v i₀) (ih (Nat.le_of_succ_le hk))
      ((measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) i₀
        ).fun_comp_hasLaw (measurePreserving_snd (μ := Q) (ν := μE)).hasLaw)
      (indepFun_cubeWalkPrefixState_pi hT v i₀)
/-- **Single-step discard probability bound for `cubeThinningKeep`.** At every step `i : Fin m`,
discarding item `i` under `(cubeUniformMeasure N T).prod P` has probability `≤ ‖v i‖₁ / T`. -/
theorem prob_cubeThinningKeep_false_le {m N : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : Fin m → Fin N → ℝ) {ε : Fin m → Ω → ℝ}
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) (i : Fin m) : ((cubeUniformMeasure N T).prod P).real
      {z | evalOnlineKeep (cubeThinningKeep N T) z.1 (fun j ↦ (v j, ε j z.2)) i = false} ≤
      ‖WithLp.toLp 1 (v i)‖ / T := by
  let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT
  rw [(hasLaw_seed_rademacher N hT P hε_law hε_indep).measureReal_eq
    (p := fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦
      evalOnlineKeep (cubeThinningKeep N T) p.1 (fun j ↦ (v j, p.2 j)) i = false)
    ((measurableSet_singleton false).preimage (measurable_evalCubeKeep_pi T v i))]
  have hset_eq : {p : (Fin N → ℝ) × (Fin m → ℝ) |
      evalOnlineKeep (cubeThinningKeep N T) p.1 (fun j ↦ (v j, p.2 j)) i = false} =
      {p : (Fin N → ℝ) × (Fin m → ℝ) | ¬ inCenteredCube T
        (cubeWalkPrefixState T p.1 (fun j : Fin (i : ℕ) ↦ (v ⟨j.1, j.2.trans i.isLt⟩,
          p.2 ⟨j.1, j.2.trans i.isLt⟩)) + p.2 i • v i)} := by
    ext p; rw [Set.mem_ofPred, Set.mem_ofPred, evalOnlineKeep_cubeThinningKeep_eq,
      decide_eq_false_iff_not]
  rw [hset_eq]; exact prob_not_inCenteredCube_add_rademacher_le hT (v i)
    (hasLaw_cubeWalkPrefixState_pi hT v i.isLt.le)
    ((measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) i
      ).fun_comp_hasLaw measurePreserving_snd.hasLaw)
    (indepFun_cubeWalkPrefixState_pi hT v i)
/-- **Expected discard bound for `cubeThinningKeep` on deterministic vectors.** -/
theorem integral_discards_cubeThinningKeep_le {m N : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : Fin m → Fin N → ℝ) {ε : Fin m → Ω → ℝ}
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) :
    ∫ z, (∑ i : Fin m, if evalOnlineKeep (cubeThinningKeep N T) z.1 (fun j ↦ (v j, ε j z.2)) i
      then (0 : ℝ) else 1) ∂((cubeUniformMeasure N T).prod P) ≤
      (1 / T) * ∑ i : Fin m, ‖WithLp.toLp 1 (v i)‖ := by
  let Q := cubeUniformMeasure N T; let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT
  let μE := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure
  let f : Fin m → (Fin N → ℝ) × (Fin m → ℝ) → ℝ := fun i p ↦
    if evalOnlineKeep (cubeThinningKeep N T) p.1 (fun j ↦ (v j, p.2 j)) i then 0 else 1
  have hf_meas (i : Fin m) : Measurable (f i) :=
    Measurable.ite ((measurableSet_singleton true).preimage (measurable_evalCubeKeep_pi T v i))
      measurable_const measurable_const
  have hf_int (i : Fin m) : Integrable (f i) (Q.prod μE) := Integrable.of_mem_Icc 0 1
    (hf_meas i).aemeasurable (ae_of_all _ fun p ↦ by dsimp [f]; split_ifs <;> norm_num)
  rw [show (∫ z, (∑ i : Fin m, if evalOnlineKeep (cubeThinningKeep N T) z.1
        (fun j ↦ (v j, ε j z.2)) i then (0 : ℝ) else 1) ∂(Q.prod P)) =
      ∫ p, (∑ i : Fin m, f i p) ∂(Q.prod μE) from
      (hasLaw_seed_rademacher N hT P hε_law hε_indep).integral_comp
        (Finset.measurable_sum Finset.univ fun i _ ↦ hf_meas i).aestronglyMeasurable,
    integral_finsetSum Finset.univ fun i _ ↦ hf_int i]
  have hterm (i : Fin m) : ∫ p, f i p ∂(Q.prod μE) ≤ ‖WithLp.toLp 1 (v i)‖ / T := by
    have hfi : f i = {p | evalOnlineKeep (cubeThinningKeep N T) p.1
        (fun j ↦ (v j, p.2 j)) i = false}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; dsimp only [f]
      cases h : evalOnlineKeep (cubeThinningKeep N T) p.1 (fun j ↦ (v j, p.2 j)) i
      · rw [Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (fun hm ↦ Bool.noConfusion (h.symm.trans hm))]; rfl
    rw [hfi]; exact (integral_indicator_one
      ((measurableSet_singleton false).preimage (measurable_evalCubeKeep_pi T v i))).trans_le
      (prob_cubeThinningKeep_false_le hT μE v (fun j ↦ (measurePreserving_eval
        (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) j).hasLaw)
        (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id) i)
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by rw [← Finset.sum_div]; ring)
/-- **Online `ℓ¹` Rademacher vector thinning (Proposition 3).** For `v : Fin m → Fin N → ℝ`,
`0 < T`, and independent Rademacher `ε`, there exists a randomized retained-online stream rule with
running `ℓ^∞` norm `≤ T` and expected discards `≤ (1 / T) * ∑ i, ‖WithLp.toLp 1 (v i)‖`. -/
theorem exists_online_l1_vector_thinning {m N : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : Fin m → Fin N → ℝ) {ε : Fin m → Ω → ℝ}
    (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin N → ℝ) × ℝ) → Bool,
        IsRetainedOnlineStreamRule keep ∧
        (∀ (ξ : Ξ) (ε' : Fin m → ℝ) (k : ℕ),
          ‖WithLp.toLp ⊤ (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
            if evalOnlineKeep keep ξ (fun j ↦ (v j, ε' j)) i then ε' i • v i else 0)‖ ≤ T) ∧
        (∫ z, (∑ i : Fin m, if evalOnlineKeep keep z.1 (fun j ↦ (v j, ε j z.2)) i
          then (0 : ℝ) else 1) ∂(Q.prod P) ≤ (1 / T) * ∑ i : Fin m, ‖WithLp.toLp 1 (v i)‖) :=
  ⟨Fin N → ℝ, inferInstance, cubeUniformMeasure N T, isProbabilityMeasure_cubeUniformMeasure hT,
    cubeThinningKeep N T, isRetainedOnlineStreamRule_cubeThinningKeep N T,
    fun ξ ε' k ↦ norm_toLp_runningSum_cubeThinningKeep_le hT.le ξ v ε' k,
    integral_discards_cubeThinningKeep_le hT P v hε_law hε_indep⟩
/-- **Random-vector Fubini discard bound for `cubeThinningKeep`.** If `V : Fin m → Ω → Fin N → ℝ`
is `AEMeasurable`, independent of i.i.d. Rademacher `ε` under `P`, and satisfies
`‖WithLp.toLp 1 (V i ω)‖ ≤ B i` `P`-a.e., expected discards are `≤ (1 / T) * ∑ i, B i`. -/
theorem integral_discards_cubeThinningKeep_random_le {m N : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {V : Fin m → Ω → Fin N → ℝ} (hV_meas : ∀ i, AEMeasurable (V i) P) {ε : Fin m → Ω → ℝ}
    (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) (hVε_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ ε i ω) P)
    {B : Fin m → ℝ} (hB : ∀ i, ∀ᵐ ω ∂P, ‖WithLp.toLp 1 (V i ω)‖ ≤ B i) :
    ∫ z, (∑ i : Fin m, if evalOnlineKeep (cubeThinningKeep N T) z.1 (fun j ↦ (V j z.2, ε j z.2)) i
      then (0 : ℝ) else 1) ∂((cubeUniformMeasure N T).prod P) ≤ (1 / T) * ∑ i : Fin m, B i := by
  let Q := cubeUniformMeasure N T; let _ := isProbabilityMeasure_cubeUniformMeasure (N := N) hT
  let Vvec : Ω → Fin m → Fin N → ℝ := fun ω i ↦ V i ω
  have hVvec_ae : AEMeasurable Vvec P := aemeasurable_pi_iff.mpr hV_meas
  let μV := P.map Vvec; let _ : IsProbabilityMeasure μV :=
    (Measure.isProbabilityMeasure_map_iff hVvec_ae).mpr ‹_›
  let μE : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure
  have hVE_law := hVε_indep.hasLaw_prod (hasLaw_map hVvec_ae) (hε_indep.hasLaw_pi hε_law)
  have htriple := (indepFun_prod₀ aemeasurable_id hVE_law.aemeasurable).hasLaw_prod
    (measurePreserving_fst (μ := Q) (ν := P)).hasLaw
    (hVE_law.fun_comp (measurePreserving_snd (μ := Q) (ν := P)).hasLaw)
  have hΨ_law : HasLaw (fun z : (Fin N → ℝ) × Ω ↦ (Vvec z.2, (z.1, fun i ↦ ε i z.2)))
      (μV.prod (Q.prod μE)) (Q.prod P) :=
    ((MeasureTheory.measurePreserving_prodAssoc μV Q μE).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μE)).comp
        (MeasureTheory.measurePreserving_prodAssoc Q μV μE).symm)).fun_comp_hasLaw htriple
  let G : (Fin m → Fin N → ℝ) × ((Fin N → ℝ) × (Fin m → ℝ)) → ℝ := fun q ↦ ∑ i : Fin m,
    if evalOnlineKeep (cubeThinningKeep N T) q.2.1 (fun j ↦ (q.1 j, q.2.2 j)) i then 0 else 1
  have hG_meas : Measurable G := Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite ((measurableSet_singleton true).preimage (((measurable_pi_apply i).comp
      (measurable_evalOnlineKeep (isRetainedOnlineStreamRule_cubeThinningKeep N T))).comp
      ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))))
      measurable_const measurable_const
  have hG_int : Integrable G (μV.prod (Q.prod μE)) := Integrable.of_mem_Icc 0 (m : ℝ)
    hG_meas.aemeasurable (ae_of_all _ fun q ↦ by
      dsimp only [G]; refine ⟨Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num, ?_⟩
      exact (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℝ)) fun i _ ↦ by
        split_ifs <;> norm_num).trans_eq (by simp))
  rw [show (∫ z, (∑ i : Fin m, if evalOnlineKeep (cubeThinningKeep N T) z.1
        (fun j ↦ (V j z.2, ε j z.2)) i then (0 : ℝ) else 1) ∂(Q.prod P)) =
      ∫ q, G q ∂(μV.prod (Q.prod μE)) from hΨ_law.integral_comp hG_meas.aestronglyMeasurable,
    integral_prod G hG_int]
  have hmeas_pred : Measurable fun v : Fin m → Fin N → ℝ ↦
      ∀ i : Fin m, ‖WithLp.toLp 1 (v i)‖ ≤ B i := by
    have heq : {v : Fin m → Fin N → ℝ | ∀ i : Fin m, ‖WithLp.toLp 1 (v i)‖ ≤ B i} =
        ⋂ i : Fin m, (fun v : Fin m → Fin N → ℝ ↦ ∑ r : Fin N, |v i r|) ⁻¹' Set.Iic (B i) := by
      ext v; simp [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
    exact measurableSet_setOfPred.mp (heq ▸ MeasurableSet.iInter fun i ↦
      measurableSet_Iic.preimage (Finset.measurable_sum Finset.univ fun r _ ↦
        continuous_abs.measurable.comp ((measurable_pi_apply r).comp (measurable_pi_apply i))))
  have hae_le : ∀ᵐ v ∂μV, ∫ p, G (v, p) ∂(Q.prod μE) ≤ (1 / T) * ∑ i : Fin m, B i := by
    filter_upwards [((hasLaw_map hVvec_ae).ae_iff hmeas_pred).mp (eventually_all.mpr hB)] with v hv
    exact (integral_discards_cubeThinningKeep_le hT μE v (fun j ↦ (measurePreserving_eval
      (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) j).hasLaw)
      (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hv i) (by positivity))
  exact (integral_mono_ae hG_int.integral_prod_left (integrable_const _) hae_le).trans_eq (by simp)
/-! ### Joint intended-domain non-vacuity witness (`N = 2, m = 2, T = 2`) -/
/-- **Joint intended-domain non-vacuity witness (`N = 2, m = 2, T = 2`).** Constructs non-parallel
vectors in `ℝ^2` and independent random vectors `V` and Rademacher signs `ε` with exit probability
strictly in `(0, 1)`, running `ℓ^∞` norm `≤ 2`, and expected discards `< 2`. -/
theorem exists_nontrivial_cubeThinning_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (v : Fin 2 → Fin 2 → ℝ) (V : Fin 2 → Ω → Fin 2 → ℝ) (ε : Fin 2 → Ω → ℝ),
        v 0 ≠ 0 ∧ v 1 ≠ 0 ∧
        0 < (cubeUniformMeasure 2 2).real {w | 1 < ‖WithLp.toLp ⊤ (w + v 0)‖} ∧
        (cubeUniformMeasure 2 2).real {w | 1 < ‖WithLp.toLp ⊤ (w + v 0)‖} ≤ 1 / 2 ∧
        (∀ i, AEMeasurable (V i) P) ∧ (∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) ∧
        iIndepFun ε P ∧ IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ ε i ω) P ∧
        (∀ (ξ : Fin 2 → ℝ) (ε' : Fin 2 → ℝ) (k : ℕ),
          ‖WithLp.toLp ⊤ (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < k),
            if evalOnlineKeep (cubeThinningKeep 2 2) ξ (fun j ↦ (v j, ε' j)) i
            then ε' i • v i else 0)‖ ≤ 2) ∧
        (∫ z, (∑ i : Fin 2, if evalOnlineKeep (cubeThinningKeep 2 2) z.1 (fun j ↦ (v j, ε j z.2)) i
          then (0 : ℝ) else 1) ∂((cubeUniformMeasure 2 2).prod P) ≤ 5 / 4) ∧
        (∫ z, (∑ i : Fin 2, if evalOnlineKeep (cubeThinningKeep 2 2) z.1
          (fun j ↦ (V j z.2, ε j z.2)) i then (0 : ℝ) else 1)
          ∂((cubeUniformMeasure 2 2).prod P) ≤ 1) := by
  let v : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1, -1 / 2]]
  have hv₀_l1 : ‖WithLp.toLp 1 (v 0)‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num [v, Real.norm_eq_abs]
  have hv₁_l1 : ‖WithLp.toLp 1 (v 1)‖ = 3 / 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num [v, Real.norm_eq_abs]
  have hT2 : (0 : ℝ) < 2 := by norm_num
  let μ₁ := TauCeti.Probability.uniformMeasure (-2 / 2) (2 / 2)
  let _ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hexit_pos : 0 < (cubeUniformMeasure 2 2).real {w | 1 < ‖WithLp.toLp ⊤ (w + v 0)‖} := by
    have hsub : {w : Fin 2 → ℝ | (2 : ℝ) / 2 < |w 0 + v 0 0|} ⊆
        {w : Fin 2 → ℝ | 1 < ‖WithLp.toLp ⊤ (w + v 0)‖} := fun w hw ↦ by
      have hle := PiLp.norm_apply_le (WithLp.toLp ⊤ (w + v 0)) 0
      simp only [Pi.add_apply, Real.norm_eq_abs] at hle
      exact (by linarith [Set.mem_ofPred.mp hw] : (1 : ℝ) < |w 0 + v 0 0|).trans_le hle
    have h1d := prob_abs_add_gt_half_eq hT2
      (cubeUniformMeasure_def 2 2 ▸ (measurePreserving_eval (fun _ : Fin 2 ↦ μ₁) 0).hasLaw) (v 0 0)
    rw [show min (|v 0 0| / 2) 1 = (1 / 4 : ℝ) by norm_num [v]] at h1d
    exact (by norm_num : (0 : ℝ) < 1 / 4).trans_le
      (h1d ▸ measureReal_mono hsub (measure_ne_top _ _))
  let μV₀ := cubeUniformMeasure 2 1; let _ := isProbabilityMeasure_cubeUniformMeasure (N := 2)
    (T := 1) (by norm_num)
  let P : Measure ((Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ)) := (Measure.pi fun _ : Fin 2 ↦ μV₀).prod
    (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
  have hV_law (i : Fin 2) : HasLaw (fun ω : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ω.1 i) μV₀ P :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μV₀) i).fun_comp_hasLaw measurePreserving_fst.hasLaw
  have hε_law (i : Fin 2) : HasLaw (fun ω : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ω.2 i)
      TauCeti.Probability.rademacherMeasure P := (measurePreserving_eval
    (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).fun_comp_hasLaw
    measurePreserving_snd.hasLaw
  have hε_indep := (iIndepFun_iff_hasLaw_pi_pi hε_law).mpr measurePreserving_snd.hasLaw
  have hV_l1 (i : Fin 2) : ∀ᵐ ω ∂P, ‖WithLp.toLp 1 (ω.1 i)‖ ≤ 1 := by
    filter_upwards [((hV_law i).ae_iff
      (measurableSet_setOfPred.mp (measurableSet_inCenteredCube 1))).mpr
      (ae_inCenteredCube_cubeUniformMeasure (by norm_num))] with ω hω
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]; linarith [hω 0, hω 1]
  have hexit_le : (cubeUniformMeasure 2 2).real {w | 1 < ‖WithLp.toLp ⊤ (w + v 0)‖} ≤ 1 / 2 := by
    have h := prob_linf_add_gt_half_le hT2 HasLaw.id (v 0); rw [hv₀_l1] at h; simpa using h
  exact ⟨_, inferInstance, P, inferInstance, v, fun i ω ↦ ω.1 i, fun i ω ↦ ω.2 i,
    fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0,
    fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0, hexit_pos, hexit_le,
    fun i ↦ (hV_law i).aemeasurable, hε_law, hε_indep, indepFun_prod measurable_id measurable_id,
    fun ξ ε' k ↦ norm_toLp_runningSum_cubeThinningKeep_le hT2.le ξ v ε' k,
    (integral_discards_cubeThinningKeep_le hT2 P v hε_law hε_indep).trans
      (by rw [Fin.sum_univ_two, hv₀_l1, hv₁_l1]; norm_num),
    (integral_discards_cubeThinningKeep_random_le hT2 P (fun i ↦ (hV_law i).aemeasurable)
      hε_law hε_indep (indepFun_prod measurable_id measurable_id) hV_l1).trans (by norm_num)⟩
end Papers.arxiv_2506_20932
