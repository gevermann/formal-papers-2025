module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, "Function recovery and optimal
   sampling in the presence of nonuniform evaluation costs", arXiv:2502.10613,
   https://arxiv.org/abs/2502.10613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10613.SubdomainRecovery

/-!
# Full-Domain Recovery via Remez Extrapolation and General Sampling Recipe

Formalizes Section 3.2 (`\eqref{Remez-const}` and Theorem 2) and
Section 3.3 (general sampling recipe for nonuniform evaluation costs) of Ben Adcock,
*Function recovery and optimal sampling in the presence of nonuniform evaluation costs*
(`arXiv:2502.10613`):

1. **Remez constant (`remezConst`, `\eqref{Remez-const}`)**: defined for `q, r : ℝ≥0∞` as
   `ℛ(𝒫, L^q_ϱ(Ω), L^r_ϱ(D)) = sup { ‖p‖_{L^q_ϱ(D)} : p ∈ 𝒫, 0 < ‖p‖_{L^r_ϱ(Ω)} ≤ 1 }`, with
   nonnegativity, upper-bound characterization, and the fundamental extrapolation inequality
   `‖p‖_{L^q_ϱ(D)} ≤ ℛ(𝒫, L^q_ϱ(Ω), L^2_ϱ(D)) * ‖p‖_{L^2_ϱ(Ω)}` for all `p ∈ 𝒫`.
2. **Full-domain accuracy via subdomain recovery and extrapolation (Theorem 2)**:
`accuracy_fullDomain`, combining
   `subdomainL2Norm_bestApprox_sub_le_of_goodEvent` and `prob_recoveryGoodEvent` with
   `remezConst P Ω 2 2` and `remezConst P Ω ⊤ 2` to obtain both `L²_ϱ(D)` and `L^∞_ϱ(D)`
   quasi-best recovery guarantees with probability at least `1 - ε`.
3. **General sampling recipe (Section 3.3)**: `general_recipe_expectedCost_le` and
   `general_recipe_recovery_and_cost`, bounding the expected evaluation budget `C_exp` when
   `m = ⌈8 κ_w(𝒫, L²_ϱ(Ω)) log(3n/ε)⌉` and `ℛ(𝒫, L²_ϱ(Ω), L²_ϱ(D)) ≤ C`.

## Main declarations

* `Papers.arxiv_2502_10613.remezSet`, `Papers.arxiv_2502_10613.remezConst`,
  `Papers.arxiv_2502_10613.remezConst_def`, `Papers.arxiv_2502_10613.remezConst_nonneg`,
  `Papers.arxiv_2502_10613.norm_le_remezConst_mul_subdomainL2Norm`.
* `Papers.arxiv_2502_10613.accuracy_fullDomain`.
* `Papers.arxiv_2502_10613.general_recipe_expectedCost_le`,
  `Papers.arxiv_2502_10613.general_recipe_recovery_and_cost`.

## Source correspondence

* `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`):
  - Section 3.2 (`\eqref{Remez-const}`):
    `remezConst`, `norm_le_remezConst_mul_subdomainL2Norm`, `accuracy_fullDomain`.
  - Section 3.3 (general recipe cost bound):
    `general_recipe_expectedCost_le`, `general_recipe_recovery_and_cost`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2502_10613

/-! ### 1. Remez Constant and Extrapolation Inequality -/

section RemezConstant

variable {D : Type*} [MeasurableSpace D]

/-- Defining set for `remezConst P Ω q r`:
`{ ‖p‖_{L^q_ϱ(D)} : p ∈ 𝒫, 0 < ‖p‖_{L^r_ϱ(Ω)} ≤ 1 }`. -/
def remezSet {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) (q r : ℝ≥0∞) : Set ℝ :=
  {s : ℝ | ∃ p : P.carrier,
    0 < (eLpNorm p.1 r (ϱ.restrict Ω)).toReal ∧
    (eLpNorm p.1 r (ϱ.restrict Ω)).toReal ≤ 1 ∧
    s = (eLpNorm p.1 q ϱ).toReal}

/-- Remez constant `\eqref{Remez-const}` for `q, r : ℝ≥0∞`:
`ℛ(𝒫, L^q_ϱ(Ω), L^r_ϱ(D)) = sup { ‖p‖_{L^q_ϱ(D)} : p ∈ 𝒫, 0 < ‖p‖_{L^r_ϱ(Ω)} ≤ 1 }`. -/
def remezConst {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) (q r : ℝ≥0∞) : ℝ :=
  sSup (remezSet P Ω q r)

/-- Definitional unfolding of `remezConst`. -/
lemma remezConst_def {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) (q r : ℝ≥0∞) :
    remezConst P Ω q r = sSup (remezSet P Ω q r) := rfl

/-- Nonnegativity of `remezConst`. -/
lemma remezConst_nonneg {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) (q r : ℝ≥0∞) :
    0 ≤ remezConst P Ω q r :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hs⟩ ↦ hs ▸ ENNReal.toReal_nonneg

/-- Boundedness above of `remezSet P Ω q r` when a linear `L^q_ϱ(D)`-to-`L^r_ϱ(Ω)` bound holds. -/
theorem bddAbove_remezSet_of_mul_le {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D)
    (q r : ℝ≥0∞) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ p : P.carrier,
      (eLpNorm p.1 q ϱ).toReal ≤ C * (eLpNorm p.1 r (ϱ.restrict Ω)).toReal) :
    BddAbove (remezSet P Ω q r) :=
  ⟨C, by
    rintro s ⟨p, _, hr1, rfl⟩
    exact (hle p).trans (mul_le_of_le_one_right hC hr1)⟩

/-- Upper bound criterion: if `0 ≤ C` and `‖p‖_{L^q_ϱ(D)} ≤ C * ‖p‖_{L^r_ϱ(Ω)}` for all `p ∈ 𝒫`,
then `remezConst P Ω q r ≤ C`. -/
theorem remezConst_le_of_mul_le {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) (q r : ℝ≥0∞)
    {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ p : P.carrier,
      (eLpNorm p.1 q ϱ).toReal ≤ C * (eLpNorm p.1 r (ϱ.restrict Ω)).toReal) :
    remezConst P Ω q r ≤ C := by
  rw [remezConst_def]
  by_cases hne : (remezSet P Ω q r).Nonempty
  · refine csSup_le hne ?_
    rintro s ⟨p, _, hr1, rfl⟩
    exact (hle p).trans (mul_le_of_le_one_right hC hr1)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]
    exact hC

/-- Extrapolation inequality for `r = 2` and `1 ≤ q`: when `ϱ.restrict Ω ≠ 0`, `remezSet P Ω q 2`
is bounded above, and every `p ∈ 𝒫` has finite `L^q_ϱ(D)` norm,
`(eLpNorm p.1 q ϱ).toReal ≤ remezConst P Ω q 2 * subdomainL2Norm p.1 Ω ϱ`. -/
theorem norm_le_remezConst_mul_subdomainL2Norm {ϱ : Measure D}
    (P : ApproxSpace D ϱ) {Ω : Set D} [hΩ : NeZero (ϱ.restrict Ω)] {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hq_top : ∀ p : P.carrier, eLpNorm p.1 q ϱ ≠ ⊤)
    (hRemez_bdd : BddAbove (remezSet P Ω q 2)) (p : P.carrier) :
    (eLpNorm p.1 q ϱ).toReal ≤ remezConst P Ω q 2 * subdomainL2Norm p.1 Ω ϱ := by
  let p₁ : P.carrier := ⟨fun _ : D ↦ (1 : ℂ), P.one_mem⟩
  have hc₁_pos : 0 < subdomainL2Norm p₁.1 Ω ϱ := by
    rw [← P.norm_toSubdomainLp Ω p₁]
    exact norm_pos_iff.mpr P.toSubdomainLp_one_ne_zero
  let c₁ : ℝ := subdomainL2Norm p₁.1 Ω ϱ
  let p₀ : P.carrier := ((c₁⁻¹ : ℝ) : ℂ) • p₁
  have hp₀_norm : subdomainL2Norm p₀.1 Ω ϱ = 1 := by
    rw [← P.norm_toSubdomainLp Ω p₀, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hc₁_pos.le), P.norm_toSubdomainLp]
    exact inv_mul_cancel₀ hc₁_pos.ne'
  set c : ℝ := subdomainL2Norm p.1 Ω ϱ
  rcases eq_or_lt_of_le (subdomainL2Norm_nonneg p.1 Ω ϱ) with hc0 | hc_pos
  · have hc_zero : subdomainL2Norm p.1 Ω ϱ = 0 := hc0.symm
    change 0 = c at hc0
    rw [← hc0, mul_zero]
    have hp_elp0 : eLpNorm p.1 2 (ϱ.restrict Ω) = 0 := by
      have hmem := (P.memLp_two p.1 p.2).restrict Ω
      rw [subdomainL2Norm_def, ENNReal.toReal_eq_zero_iff] at hc_zero
      exact hc_zero.resolve_right hmem.eLpNorm_ne_top
    have hae_p : p.1 =ᵐ[ϱ.restrict Ω] 0 :=
      (eLpNorm_eq_zero_iff two_ne_zero).mp hp_elp0
    by_contra hpos_q
    push Not at hpos_q
    set a : ℝ := (eLpNorm p.1 q ϱ).toReal
    obtain ⟨M, hM⟩ := hRemez_bdd
    obtain ⟨N, hN⟩ := exists_nat_gt ((M + (eLpNorm p₀.1 q ϱ).toReal) / a)
    have hNa : M + (eLpNorm p₀.1 q ϱ).toReal < (N : ℝ) * a :=
      (div_lt_iff₀ hpos_q).mp hN
    let u : P.carrier := p₀ + ((N : ℝ) : ℂ) • p
    have hu_ae : u.1 =ᵐ[ϱ.restrict Ω] p₀.1 := by
      filter_upwards [hae_p] with y hy
      simp [u, hy]
    have hu_norm : (eLpNorm u.1 2 (ϱ.restrict Ω)).toReal = 1 := by
      rw [← subdomainL2Norm_def, subdomainL2Norm_def, eLpNorm_congr_ae hu_ae]
      exact hp₀_norm
    have hu_le_M : (eLpNorm u.1 q ϱ).toReal ≤ M :=
      hM ⟨u, by linarith, by linarith, rfl⟩
    have hNp_eq : ((N : ℝ) : ℂ) • p.1 = u.1 + (-p₀.1) := by
      ext y; simp [u, add_comm]
    have hNp_norm : (eLpNorm (((N : ℝ) : ℂ) • p.1) q ϱ).toReal = (N : ℝ) * a := by
      rw [eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
        Real.nnNorm_of_nonneg (Nat.cast_nonneg N), ENNReal.toReal_mul, ENNReal.coe_toReal]
      rfl
    have htri_q : (eLpNorm (((N : ℝ) : ℂ) • p.1) q ϱ).toReal ≤
        (eLpNorm u.1 q ϱ).toReal + (eLpNorm p₀.1 q ϱ).toReal := by
      rw [hNp_eq]
      have hadd := eLpNorm_add_le (f := u.1) (g := -p₀.1) (μ := ϱ) hq
      rw [eLpNorm_neg p₀.1 q ϱ] at hadd
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hq_top u, hq_top p₀⟩) hadd).trans_eq
        (ENNReal.toReal_add (hq_top u) (hq_top p₀))
    linarith
  · let u : P.carrier := ((c⁻¹ : ℝ) : ℂ) • p
    have hu_norm : (eLpNorm u.1 2 (ϱ.restrict Ω)).toReal = 1 := by
      rw [← subdomainL2Norm_def, ← P.norm_toSubdomainLp Ω u, map_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
        P.norm_toSubdomainLp]
      exact inv_mul_cancel₀ hc_pos.ne'
    have hu_q : (eLpNorm u.1 q ϱ).toReal = c⁻¹ * (eLpNorm p.1 q ϱ).toReal := by
      change (eLpNorm (((c⁻¹ : ℝ) : ℂ) • p.1) q ϱ).toReal = _
      rw [eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
        Real.nnNorm_of_nonneg (inv_nonneg.mpr hc_pos.le), ENNReal.toReal_mul, ENNReal.coe_toReal]
      rfl
    have hle_sup : (eLpNorm u.1 q ϱ).toReal ≤ remezConst P Ω q 2 :=
      le_csSup hRemez_bdd ⟨u, by linarith, by linarith, rfl⟩
    rw [hu_q] at hle_sup
    have hmul := mul_le_mul_of_nonneg_left hle_sup hc_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_comm c] at hmul
    exact hmul

end RemezConstant

/-! ### 2. Full-Domain Recovery via Remez Extrapolation (Theorem 2) -/

section FullDomainTheorem

variable {D : Type*} [MeasurableSpace D]

/-- **Theorem 2**: Let `Ω ⊆ D` be `ϱ`-measurable with
`ϱ.restrict Ω ≠ 0`, and suppose `v = dμ/dϱ` is strictly positive almost everywhere on `Ω`.
Let `f ∈ L²_ϱ(D)`, `0 < ε < 1`, and `m ≥ 8 * κ_w(𝒫, L²_ϱ(Ω)) * log(3 n / ε)`. Then with
probability at least `1 - ε` under `x_1, ..., x_m ~_{i.i.d.} μ`, for every `e ∈ ℂ^m` and every
weighted least-squares minimizer `pHat ∈ 𝒫`,
1. `‖f - pHat‖_{L²_ϱ(D)} ≤ ‖f - f_n‖_{L²_ϱ(D)} +
     (8 ℛ(𝒫, L²_ϱ(Ω), L²_ϱ(D)) / √ε) (‖f - f_n‖_{L²_ϱ(D)} + ‖e‖₂)`, and
2. `‖f - pHat‖_{L^∞_ϱ(D)} ≤ ‖f - f_n‖_{L^∞_ϱ(D)} +
     (8 ℛ(𝒫, L^∞_ϱ(Ω), L²_ϱ(D)) / √ε) (‖f - f_n‖_{L²_ϱ(D)} + ‖e‖₂)`. -/
theorem accuracy_fullDomain {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    (P : ApproxSpace D ϱ) (hP_meas : ∀ p ∈ P.carrier, Measurable p)
    {Ω : Set D} (hΩ_meas : MeasurableSet Ω) [NeZero (ϱ.restrict Ω)]
    {v : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_int : ∫ y, v y ∂ϱ = 1)
    (hv_pos : ∀ᵐ y ∂(ϱ.restrict Ω), 0 < v y)
    (hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y))
      (ϱ.restrict Ω) ≠ ⊤)
    (hP_linf_top : ∀ p : P.carrier, eLpNorm p.1 ⊤ ϱ ≠ ⊤)
    (hRemez2_bdd : BddAbove (remezSet P Ω 2 2))
    (hRemezInf_bdd : BddAbove (remezSet P Ω ⊤ 2))
    {f : D → ℂ} (hf_meas : Measurable f) (hf : MemLp f 2 ϱ)
    (hf_ess : eLpNorm (f - (P.bestApprox hf).1) ⊤ ϱ ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ}
    (hm : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε) ≤ (m : ℝ)) :
    1 - ε ≤
      (Measure.pi (fun _ : Fin m ↦ samplingMeasure ϱ v)).real
        {x : Fin m → D | ∀ (e : Fin m → ℂ) (pHat : P.carrier),
          IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
          subdomainL2Norm (f - pHat.1) Set.univ ϱ ≤
            subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
              (8 * remezConst P Ω 2 2 / Real.sqrt ε) *
                (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
                  Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) ∧
          subdomainEssSupNorm (f - pHat.1) Set.univ ϱ ≤
            subdomainEssSupNorm (f - (P.bestApprox hf).1) Set.univ ϱ +
              (8 * remezConst P Ω ⊤ 2 / Real.sqrt ε) *
                (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
                  Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))} := by
  have : IsProbabilityMeasure (samplingMeasure ϱ v) :=
    isProbabilityMeasure_samplingMeasure hv_nonneg hv_int
  let fn := P.bestApprox hf
  exact (prob_recoveryGoodEvent P hP_meas hΩ_meas hv_meas hv_nonneg hv_int hv_pos
    hκw_fin hf_meas hf hε0 hε1 hm).trans (measureReal_mono fun x hx e pHat hmin ↦ by
      have hsub_l2 := subdomainL2Norm_bestApprox_sub_le_of_goodEvent P Ω hv_nonneg hf hε0 hx e hmin
      let pDiff : P.carrier := fn - pHat
      have hl2_tri := subdomainL2Norm_sub_le Set.univ
        ((hf.sub (P.memLp_two fn.1 fn.2)).restrict Set.univ)
        (((P.memLp_two fn.1 fn.2).sub (P.memLp_two pHat.1 pHat.2)).restrict Set.univ)
      have hrem2 := norm_le_remezConst_mul_subdomainL2Norm P (q := 2) one_le_two
        (fun p ↦ (P.memLp_two p.1 p.2).eLpNorm_ne_top) hRemez2_bdd pDiff
      rw [← subdomainL2Norm_univ] at hrem2
      change subdomainL2Norm (fn.1 - pHat.1) Set.univ ϱ ≤
        remezConst P Ω 2 2 * subdomainL2Norm (fn.1 - pHat.1) Ω ϱ at hrem2
      have hl2_bound : subdomainL2Norm (f - pHat.1) Set.univ ϱ ≤
          subdomainL2Norm (f - fn.1) Set.univ ϱ +
            (8 * remezConst P Ω 2 2 / Real.sqrt ε) *
              (subdomainL2Norm (f - fn.1) Set.univ ϱ +
                Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) := by
        have hmul : remezConst P Ω 2 2 * subdomainL2Norm (fn.1 - pHat.1) Ω ϱ ≤
            (8 * remezConst P Ω 2 2 / Real.sqrt ε) *
              (subdomainL2Norm (f - fn.1) Set.univ ϱ +
                Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) := by
          calc remezConst P Ω 2 2 * subdomainL2Norm (fn.1 - pHat.1) Ω ϱ
              ≤ remezConst P Ω 2 2 * ((8 / Real.sqrt ε) *
                  (subdomainL2Norm (f - fn.1) Set.univ ϱ +
                    Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))) :=
                mul_le_mul_of_nonneg_left hsub_l2 (remezConst_nonneg P Ω 2 2)
            _ = (8 * remezConst P Ω 2 2 / Real.sqrt ε) *
                  (subdomainL2Norm (f - fn.1) Set.univ ϱ +
                    Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) := by ring
        linarith [hl2_tri, hrem2, hmul]
      have hf_ess' : eLpNorm (f - fn.1) ⊤ (ϱ.restrict Set.univ) ≠ ⊤ := by
        rwa [Measure.restrict_univ]
      have hpDiff_ess' : eLpNorm (fn.1 - pHat.1) ⊤ (ϱ.restrict Set.univ) ≠ ⊤ := by
        rw [Measure.restrict_univ]; exact hP_linf_top pDiff
      have hlinf_tri := subdomainEssSupNorm_sub_le Set.univ hf_ess' hpDiff_ess'
      have hremInf := norm_le_remezConst_mul_subdomainL2Norm P (q := ⊤) le_top
        hP_linf_top hRemezInf_bdd pDiff
      rw [← subdomainEssSupNorm_univ] at hremInf
      change subdomainEssSupNorm (fn.1 - pHat.1) Set.univ ϱ ≤
        remezConst P Ω ⊤ 2 * subdomainL2Norm (fn.1 - pHat.1) Ω ϱ at hremInf
      have hlinf_bound : subdomainEssSupNorm (f - pHat.1) Set.univ ϱ ≤
          subdomainEssSupNorm (f - fn.1) Set.univ ϱ +
            (8 * remezConst P Ω ⊤ 2 / Real.sqrt ε) *
              (subdomainL2Norm (f - fn.1) Set.univ ϱ +
                Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) := by
        have hmul : remezConst P Ω ⊤ 2 * subdomainL2Norm (fn.1 - pHat.1) Ω ϱ ≤
            (8 * remezConst P Ω ⊤ 2 / Real.sqrt ε) *
              (subdomainL2Norm (f - fn.1) Set.univ ϱ +
                Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) := by
          calc remezConst P Ω ⊤ 2 * subdomainL2Norm (fn.1 - pHat.1) Ω ϱ
              ≤ remezConst P Ω ⊤ 2 * ((8 / Real.sqrt ε) *
                  (subdomainL2Norm (f - fn.1) Set.univ ϱ +
                    Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))) :=
                mul_le_mul_of_nonneg_left hsub_l2 (remezConst_nonneg P Ω ⊤ 2)
            _ = (8 * remezConst P Ω ⊤ 2 / Real.sqrt ε) *
                  (subdomainL2Norm (f - fn.1) Set.univ ϱ +
                    Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) := by ring
        linarith [hlinf_tri, hremInf, hmul]
      exact ⟨hl2_bound, hlinf_bound⟩)

end FullDomainTheorem

/-! ### 3. General Sampling Recipe Cost Bound (Section 3.3) -/

section GeneralRecipe

variable {D : Type*} [MeasurableSpace D]

/-- **General sampling recipe expected cost bound (Section 3.3)**:
Choosing `m = ⌈8 κ_w(𝒫, L²_ϱ(Ω)) log(3 n / ε)⌉` meets the sample complexity requirement
`m ≥ 8 κ_w(𝒫, L²_ϱ(Ω)) log(3 n / ε)` and yields expected evaluation cost
`C_exp ≤ (8 κ_w(𝒫, L²_ϱ(Ω)) log(3 n / ε) + 1) * ∫ x in {v > 0}, c(x) / w(x) dϱ(x)`. -/
theorem general_recipe_expectedCost_le {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    (P : ApproxSpace D ϱ) (Ω : Set D) {v c : D → ℝ}
    (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hc_nonneg : ∀ y, 0 ≤ c y)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let m : ℕ := Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε))
    8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
        Real.log (3 * (P.dim : ℝ) / ε) ≤ (m : ℝ) ∧
      expectedCost c (samplingMeasure ϱ v) m ≤
        (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
          Real.log (3 * (P.dim : ℝ) / ε) + 1) *
          ∫ x in {x | 0 < v x}, c x / weightFn v x ∂ϱ := by
  intro m
  refine ⟨Nat.le_ceil _, ?_⟩
  rw [expectedCost_eq_integral_div_weight hv_meas hv_nonneg m]
  have hn_ge1 : (1 : ℝ) ≤ (P.dim : ℝ) := Nat.one_le_cast.mpr P.one_le_dim
  have hlog_pos : 0 < Real.log (3 * (P.dim : ℝ) / ε) := by
    refine Real.log_pos ?_; rw [one_lt_div hε0]; linarith
  have hX_nn : 0 ≤ 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε) :=
    mul_nonneg (mul_nonneg (by norm_num) (subdomainWeightedChristoffelConst_nonneg P Ω _))
      hlog_pos.le
  have hm_le : (m : ℝ) ≤ 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε) + 1 := (Nat.ceil_lt_add_one hX_nn).le
  have hint_nn : 0 ≤ ∫ x in {x | 0 < v x}, c x / weightFn v x ∂ϱ :=
    setIntegral_nonneg (measurableSet_lt measurable_const hv_meas) fun x _ ↦
      div_nonneg (hc_nonneg x) (weightFn_nonneg hv_nonneg x)
  exact mul_le_mul_of_nonneg_right hm_le hint_nn

/-- **General sampling recipe joint recovery and cost guarantee (Section 3.3)**:
Given an accuracy parameter `C > 0` and a subdomain `Ω` with `ℛ(𝒫, L²_ϱ(Ω), L²_ϱ(D)) ≤ C`,
choosing `m = ⌈8 κ_w(𝒫, L²_ϱ(Ω)) log(3 n / ε)⌉` achieves the quasi-best `L²_ϱ(D)` recovery error
bound with constant `8 C / √ε` with probability at least `1 - ε` while bounding the expected
evaluation cost by `(8 κ_w(𝒫, L²_ϱ(Ω)) log(3 n / ε) + 1) * ∫ x in {v > 0}, c(x) / w(x) dϱ(x)`. -/
theorem general_recipe_recovery_and_cost {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    (P : ApproxSpace D ϱ) (hP_meas : ∀ p ∈ P.carrier, Measurable p)
    {Ω : Set D} (hΩ_meas : MeasurableSet Ω) [NeZero (ϱ.restrict Ω)]
    {v c : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y)
    (hv_int : ∫ y, v y ∂ϱ = 1) (hv_pos : ∀ᵐ y ∂(ϱ.restrict Ω), 0 < v y)
    (hc_nonneg : ∀ y, 0 ≤ c y)
    (hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y))
      (ϱ.restrict Ω) ≠ ⊤)
    (hP_linf_top : ∀ p : P.carrier, eLpNorm p.1 ⊤ ϱ ≠ ⊤)
    (hRemez2_bdd : BddAbove (remezSet P Ω 2 2))
    (hRemezInf_bdd : BddAbove (remezSet P Ω ⊤ 2))
    {C : ℝ} (hRemez : remezConst P Ω 2 2 ≤ C)
    {f : D → ℂ} (hf_meas : Measurable f) (hf : MemLp f 2 ϱ)
    (hf_ess : eLpNorm (f - (P.bestApprox hf).1) ⊤ ϱ ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let m : ℕ := Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε))
    1 - ε ≤
      (Measure.pi (fun _ : Fin m ↦ samplingMeasure ϱ v)).real
        {x : Fin m → D | ∀ (e : Fin m → ℂ) (pHat : P.carrier),
          IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
          subdomainL2Norm (f - pHat.1) Set.univ ϱ ≤
            subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
              (8 * C / Real.sqrt ε) *
                (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
                  Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))} ∧
      expectedCost c (samplingMeasure ϱ v) m ≤
        (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
          Real.log (3 * (P.dim : ℝ) / ε) + 1) *
          ∫ x in {x | 0 < v x}, c x / weightFn v x ∂ϱ := by
  intro m
  have : IsProbabilityMeasure (samplingMeasure ϱ v) :=
    isProbabilityMeasure_samplingMeasure hv_nonneg hv_int
  obtain ⟨hm, hcost⟩ := general_recipe_expectedCost_le P Ω hv_meas hv_nonneg hc_nonneg hε0 hε1
  refine ⟨?_, hcost⟩
  refine (accuracy_fullDomain P hP_meas hΩ_meas hv_meas hv_nonneg hv_int hv_pos hκw_fin
    hP_linf_top hRemez2_bdd hRemezInf_bdd hf_meas hf hf_ess hε0 hε1 hm).trans
    (measureReal_mono fun x hx e pHat hmin ↦ ?_)
  have h1 := (hx e pHat hmin).1
  have hcoeff : 8 * remezConst P Ω 2 2 / Real.sqrt ε ≤ 8 * C / Real.sqrt ε :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRemez (by norm_num))
      (Real.sqrt_nonneg _)
  have herr_nn : 0 ≤ subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
      Real.sqrt (∑ i : Fin m, Complex.normSq (e i)) :=
    add_nonneg (subdomainL2Norm_nonneg _ _ _) (Real.sqrt_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hcoeff herr_nn]

end GeneralRecipe

end Papers.arxiv_2502_10613
