module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangti Jin, Fengru Wang, Jun Zou, "A Stable
   Iterative Direct Sampling Method for Elliptic Inverse Problems with Partial Cauchy Data",
   arXiv:2511.08171, https://arxiv.org/abs/2511.08171. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08171.UnitDiskPartitions

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Auxiliary Index Construction, Positivity Counterexamples, and Repaired Safeguard

Formalizes the boundary-active auxiliary index candidate `η̃^{k+1}` (`eqn30`), the convex
combination `η̂^{k+1}` (`eqn24`), and the safeguard weight `υ_{k+1}` (`eqn25`) from Section 4.3 of
Jin, Wang, and Zou (`arXiv:2511.08171v1`), establishes concrete unit-disk counterexamples to the
positivity claim in `lemma3` and `[0, 1]` range claim in `eqn25`, and proves the sharp repaired
safeguard `auxEtaWeightRep` together with a genuine diffuse optical tomography (DOT) witness on
`unitDisk`.

## Main declarations

* `Papers.«arxiv-2511.08171».auxTildeEta`, `Papers.«arxiv-2511.08171».boxProj_auxTildeEta`,
  `Papers.«arxiv-2511.08171».auxEtaConvex`, `Papers.«arxiv-2511.08171».boxProj_auxEtaConvex`,
  `Papers.«arxiv-2511.08171».auxEtaWeight`, `Papers.«arxiv-2511.08171».auxEtaWeight_nonneg`,
  `Papers.«arxiv-2511.08171».auxEtaWeight_mem_Icc`: auxiliary index candidate (`eqn30`), convex
  combination (`eqn24`), box-projection consistency, and safeguard weight (`eqn25`).
* `Papers.«arxiv-2511.08171».unitDiskHalfPartition_numCells`,
  `Papers.«arxiv-2511.08171».erratum2_lemma3_dot_counterexample`,
  `Papers.«arxiv-2511.08171».erratum2_lemma3_sign_changing_counterexample`,
  `Papers.«arxiv-2511.08171».erratum2_lemma3_positive_cases_counterexample`: unit-disk
  counterexamples for DOT kernel degeneracy (`𝒢_D[u_c] = 0`), sign-changing duals under `ℛ⁰`, and
  Cases (b)–(c) of `lemma3` plus `υ_{k+1} ∉ [0, 1]` (`eqn25`) for strictly positive `ζ̂ ≥ 1` a.e.
* `Papers.«arxiv-2511.08171».auxEtaWeightRep`, `Papers.«arxiv-2511.08171».lemma3_repaired`,
  `Papers.«arxiv-2511.08171».lemma3_repaired_of_hrGramian_ne_zero`,
  `Papers.«arxiv-2511.08171».unitDisk_lemma3_repaired_dot_witness`: repaired safeguard weight
  restoring `υ ∈ [0, 1]`, `𝒫_{[a,b]}(η̂) = u`, and `0 < ⟨ζ̂, η̂⟩` whenever `0 < ⟨ζ̂, u⟩` (in
  particular when `𝒢_D[u] u ≠ 0`), instantiated on a concrete DOT problem on `unitDisk`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.08171v1`) Section 4.3
(`subsec:sroc`, equations `eqn30`, `eqn24`, `eqn25`, and Lemma 3 `lemma3`), and documents and
repairs the discrepancies in `eqn25` and `lemma3` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Auxiliary Index Construction (`eqn30`, `eqn24`, `eqn25`) -/

section AuxiliaryIndexConstruction

variable {d : ℕ} {Ω : Opens (Euclid d)}

private lemma abs_max_le_max_abs (a b : ℝ) : |max a b| ≤ max |a| |b| := by
  rcases le_total a b with h | h <;> simp [h]

private lemma abs_min_le_max_abs (a b : ℝ) : |min a b| ≤ max |a| |b| := by
  rcases le_total a b with h | h <;> simp [h]

/-- `L^∞` membership of the boundary-active auxiliary index candidate `η̃` (`eqn30`). -/
theorem memLp_auxTildeEta (a b : ℝ) (u r : LinftySpace Ω) :
    MemLp (fun x ↦ if u x = b then max b (r x) else if u x = a then min a (r x) else u x)
      ∞ (VolMeasure Ω) := by
  classical
  let u' := (Lp.aestronglyMeasurable u).mk u
  let r' := (Lp.aestronglyMeasurable r).mk r
  have hu_sm : Measurable u' := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hr_sm : Measurable r' := (Lp.aestronglyMeasurable r).stronglyMeasurable_mk.measurable
  have hmk_meas : Measurable
      (fun x ↦ if u' x = b then max b (r' x) else if u' x = a then min a (r' x) else u' x) :=
    Measurable.ite (hu_sm (MeasurableSet.singleton b)) (measurable_const.max hr_sm)
      (Measurable.ite (hu_sm (MeasurableSet.singleton a)) (measurable_const.min hr_sm) hu_sm)
  have hae : (fun x ↦ if u x = b then max b (r x) else if u x = a then min a (r x) else u x)
      =ᵐ[VolMeasure Ω]
      fun x ↦ if u' x = b then max b (r' x) else if u' x = a then min a (r' x) else u' x := by
    filter_upwards [(Lp.aestronglyMeasurable u).ae_eq_mk,
      (Lp.aestronglyMeasurable r).ae_eq_mk] with x hux hrx; rw [hux, hrx]
  refine memLp_top_of_bound (hmk_meas.stronglyMeasurable.aestronglyMeasurable.congr hae.symm)
    (max (max |a| |b|) (max ‖u‖ ‖r‖)) ?_
  filter_upwards [Lp.ae_norm_le_norm_top u, Lp.ae_norm_le_norm_top r] with x hux hrx
  have hux' : |u x| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using hux
  have hrx' : |r x| ≤ ‖r‖ := by simpa [Real.norm_eq_abs] using hrx
  rw [Real.norm_eq_abs]; split_ifs
  · exact (abs_max_le_max_abs _ _).trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
      (hrx'.trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (abs_min_le_max_abs _ _).trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
      (hrx'.trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact hux'.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Auxiliary index candidate `η̃` (`eqn30`) pushing boundary-active coordinates of `u` toward `r`
while preserving `𝒫_{[a,b]}(η̃) = u`. -/
def auxTildeEta (a b : ℝ) (u r : LinftySpace Ω) : LinftySpace Ω :=
  (memLp_auxTildeEta a b u r).toLp _

/-- Definitional unfolding of `auxTildeEta`. -/
theorem auxTildeEta_def (a b : ℝ) (u r : LinftySpace Ω) :
    auxTildeEta a b u r = (memLp_auxTildeEta a b u r).toLp _ := by rfl

/-- Almost-everywhere evaluation of `auxTildeEta`. -/
theorem coeFn_auxTildeEta (a b : ℝ) (u r : LinftySpace Ω) :
    (auxTildeEta a b u r : Euclid d → ℝ) =ᵐ[VolMeasure Ω]
      fun x ↦ if u x = b then max b (r x) else if u x = a then min a (r x) else u x := by
  rw [auxTildeEta_def]; exact MemLp.coeFn_toLp (memLp_auxTildeEta a b u r)

/-- Box-projection consistency `𝒫_{[a,b]}(auxTildeEta a b u r) = u` whenever `a ≤ b` and
`u ∈ admissibleSet Ω a b`. -/
theorem boxProj_auxTildeEta {a b : ℝ} (hab : a ≤ b) {u : LinftySpace Ω}
    (hu : u ∈ admissibleSet Ω a b) (r : LinftySpace Ω) :
    boxProj a b (auxTildeEta a b u r) = u := by
  refine Lp.ext ?_
  filter_upwards [boxProj_ae a b (auxTildeEta a b u r), coeFn_auxTildeEta a b u r,
    (mem_admissibleSet_iff_ae a b u).mp hu] with x hbox htil hux
  rw [hbox, htil]; split_ifs with h1 h2
  · rw [min_eq_right (le_max_left _ _), max_eq_right hab, h1]
  · rw [min_eq_left ((min_le_left _ _).trans hab), max_eq_left (min_le_left _ _), h2]
  · rw [min_eq_left hux.2, max_eq_right hux.1]

/-- Convex combination `η̂ = υ • η̃ + (1 - υ) • u` (`eqn24`) between the auxiliary candidate `η̃`
and the admissible iterate `u`. -/
def auxEtaConvex (υ : ℝ) (ηtilde u : LinftySpace Ω) : LinftySpace Ω :=
  υ • ηtilde + (1 - υ) • u

/-- Definitional unfolding of `auxEtaConvex`. -/
theorem auxEtaConvex_def (υ : ℝ) (ηtilde u : LinftySpace Ω) :
    auxEtaConvex υ ηtilde u = υ • ηtilde + (1 - υ) • u := by rfl

/-- Evaluation of `auxEtaConvex`. -/
@[simp, grind =]
theorem auxEtaConvex_apply (υ : ℝ) (ηtilde u : LinftySpace Ω) :
    auxEtaConvex υ ηtilde u = υ • ηtilde + (1 - υ) • u := by rfl

private lemma dual_auxEtaConvex (ζhat : StrongDual ℝ (LinftySpace Ω)) (υ : ℝ)
    (ηtilde u : LinftySpace Ω) :
    ζhat (auxEtaConvex υ ηtilde u) = υ * ζhat ηtilde + (1 - υ) * ζhat u := by
  rw [auxEtaConvex_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Box-projection consistency `𝒫_{[a,b]}(auxEtaConvex υ (auxTildeEta a b u r) u) = u` for any
`υ ∈ [0, 1]`. -/
theorem boxProj_auxEtaConvex {a b : ℝ} (hab : a ≤ b) {u : LinftySpace Ω}
    (hu : u ∈ admissibleSet Ω a b) (r : LinftySpace Ω) {υ : ℝ} (hυ : υ ∈ Icc 0 1) :
    boxProj a b (auxEtaConvex υ (auxTildeEta a b u r) u) = u := by
  refine Lp.ext ?_
  filter_upwards [boxProj_ae a b (auxEtaConvex υ (auxTildeEta a b u r) u),
    Lp.coeFn_add (υ • auxTildeEta a b u r) ((1 - υ) • u),
    Lp.coeFn_smul υ (auxTildeEta a b u r), Lp.coeFn_smul (1 - υ) u,
    coeFn_auxTildeEta a b u r, (mem_admissibleSet_iff_ae a b u).mp hu] with
    x hbox hadd hsm1 hsm2 htil hux
  rw [hbox, auxEtaConvex_apply, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, htil]; split_ifs with h1 h2
  · have hge : b ≤ υ * max b (r x) + (1 - υ) * u x := by
      nlinarith [le_max_left b (r x), hυ.1, hυ.2, h1]
    rw [min_eq_right hge, max_eq_right hab, h1]
  · have hle_a : υ * min a (r x) + (1 - υ) * u x ≤ a := by
      nlinarith [min_le_left a (r x), hυ.1, hυ.2, h2]
    rw [min_eq_left (hle_a.trans hab), max_eq_left hle_a, h2]
  · have heq : υ * u x + (1 - υ) * u x = u x := by ring
    rw [heq, min_eq_left hux.2, max_eq_right hux.1]

/-- Safeguard weight `υ_{k+1}` from `eqn25` of the preprint. -/
def auxEtaWeight (ζhat : StrongDual ℝ (LinftySpace Ω)) (u r ηtilde : LinftySpace Ω) : ℝ :=
  if ζhat u > ζhat r ∧ ζhat r > ζhat ηtilde then ζhat u / (2 * (ζhat u - ζhat r)) else 1

/-- Definitional unfolding of `auxEtaWeight`. -/
theorem auxEtaWeight_def (ζhat : StrongDual ℝ (LinftySpace Ω)) (u r ηtilde : LinftySpace Ω) :
    auxEtaWeight ζhat u r ηtilde =
      if ζhat u > ζhat r ∧ ζhat r > ζhat ηtilde then ζhat u / (2 * (ζhat u - ζhat r)) else 1 := by
  rfl

/-- Nonnegativity of `auxEtaWeight` when `0 ≤ ⟨ζ̂, u⟩`. -/
theorem auxEtaWeight_nonneg {ζhat : StrongDual ℝ (LinftySpace Ω)} {u : LinftySpace Ω}
    (hpos : 0 ≤ ζhat u) (r ηtilde : LinftySpace Ω) :
    0 ≤ auxEtaWeight ζhat u r ηtilde := by
  rw [auxEtaWeight_def]; split_ifs with hcond
  · exact div_nonneg hpos (by linarith [hcond.1])
  · exact zero_le_one

/-- Membership `auxEtaWeight ζhat u r ηtilde ∈ [0, 1]` when `0 ≤ ⟨ζ̂, u⟩` and `2⟨ζ̂, r⟩ ≤ ⟨ζ̂, u⟩`
whenever the interior branch triggers (when `2⟨ζ̂, r⟩ > ⟨ζ̂, u⟩`, `auxEtaWeight > 1`). -/
theorem auxEtaWeight_mem_Icc {ζhat : StrongDual ℝ (LinftySpace Ω)} {u r ηtilde : LinftySpace Ω}
    (hpos : 0 ≤ ζhat u) (hcond : ζhat u > ζhat r → ζhat r > ζhat ηtilde → 2 * ζhat r ≤ ζhat u) :
    auxEtaWeight ζhat u r ηtilde ∈ Icc 0 1 := by
  rw [auxEtaWeight_def]; split_ifs with h
  · have hhalf : 2 * ζhat r ≤ ζhat u := hcond h.1 h.2
    have hden : 0 < 2 * (ζhat u - ζhat r) := by linarith [h.1]
    exact ⟨div_nonneg hpos hden.le, (div_le_one hden).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

end AuxiliaryIndexConstruction

/-! ### Section 2: Erratum 2 Counterexamples (`lemma3` and `eqn25`) -/

section Erratum2Counterexamples

private lemma dot_cond_transpose_eq_zero_of_grad_zero {d : ℕ} {Ω : Opens (Euclid d)}
    {y : H1Space Ω} (hy : TauCeti.W1p.gradient y = 0) :
    dotConductivityTransposeOp Ω y = 0 := by
  refine ContinuousLinearMap.ext fun u' ↦ ContinuousLinearMap.ext fun v ↦ ?_
  change dotConductivityOp Ω u' y v = 0; rw [dotConductivityOp_apply]
  have hae : (fun x ↦ u' x * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient v x⟫_ℝ) =ᵐ[
      VolMeasure Ω] fun _ ↦ 0 := by
    filter_upwards [hy ▸ Lp.coeFn_zero (Euclid d) 2 (VolMeasure Ω)] with x hx
    rw [hx, Pi.zero_apply, inner_zero_left, mul_zero]
  exact (integral_congr_ae hae).trans (integral_zero (Euclid d) ℝ)

private lemma dot_sol_of_grad_zero {d : ℕ} {Ω : Opens (Euclid d)}
    (uc : LinftySpace Ω) {y : H1Space Ω} (hy : TauCeti.W1p.gradient y = 0) (v : H1Space Ω) :
    dotTotalOp Ω 1 1 uc 0 y v + dotConductivityTransposeOp Ω y uc v =
      domainSourceFunctional (TauCeti.W1p.value y) v := by
  have hBτ0 : dotConductivityTransposeOp Ω y = 0 := dot_cond_transpose_eq_zero_of_grad_zero hy
  have hdot_uc : dotConductivityOp Ω uc y v = 0 := by
    simpa [dotConductivityTransposeOp_apply] using DFunLike.congr_fun (DFunLike.congr_fun hBτ0 uc) v
  have hdot_up : dotPotentialOp Ω 0 y v = 0 := by
    rw [dotPotentialOp_apply]
    have hae : (fun x ↦ (0 : LinftySpace Ω) x *
        (TauCeti.W1p.value y x * TauCeti.W1p.value v x)) =ᵐ[VolMeasure Ω] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ ∞ (VolMeasure Ω)] with x h0; rw [h0, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  have hBτ_uc : dotConductivityTransposeOp Ω y uc v = 0 := by rw [hBτ0, zero_apply, zero_apply]
  have hbg : dotBackgroundOp Ω 1 1 y v = domainSourceFunctional (TauCeti.W1p.value y) v := by
    rw [dotBackgroundOp_apply, hy, inner_zero_left, mul_zero, zero_add, one_mul,
      domainSourceFunctional_apply]
  linarith [dotTotalOp_apply Ω 1 1 uc 0 y v]

private lemma hrGramian_of_Bτ_eq_zero {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d))) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    {Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hB : Bτ_y = 0) (u : LinftySpace Ω) :
    hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y u = 0 := by
  subst hB; ext q
  have hfwd : forwardOp hd hΩ hA 0 u = 0 := by
    rw [forwardOp_apply, zero_apply, hA.solutionOfFunctional.map_zero, (traceOp hd hΩ).map_zero]
  rw [hrGramian_apply, hfwd, (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA).map_zero]
  exact (inner_zero_left _).trans (zero_apply q).symm

/-- **Erratum 2 counterexample (DOT degeneracy)**: on `unitDisk`, the physical DOT problem with
background `c₀ = p₀ = 1`, nonzero admissible conductivity perturbation `u_c = -0.9 χ_{B(0, 1/2)}`,
`u_p = 0`, nonzero source `f = domainSourceFunctional 1`, and constant state `y ≡ 1` solves the
forward problem and has coercive total operator, yet `ℬ_τ[y] = 0`, so `𝒢_D[u_c] = 0` and strict
positivity `0 < ⟨𝒢_D[u_c] u_c, η̂⟩` fails for every `η̂`. -/
theorem erratum2_lemma3_dot_counterexample (ΓD : Set (Euclid 2)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (r : LinftySpace unitDisk) :
    let uc : LinftySpace unitDisk :=
      (-0.9 : ℝ) • TauCeti.linftyIndicator (VolMeasure unitDisk) (Metric.ball 0 (1 / 2))
        measurableSet_ball
    let y : H1Space unitDisk := TauCeti.PDE.constW1p unitDisk_volume_lt_top 1
    let f : StrongDual ℝ (H1Space unitDisk) := domainSourceFunctional (TauCeti.W1p.value y)
    uc ∈ admissibleSet unitDisk (-0.99) 0 ∧ uc ≠ 0 ∧ f ≠ 0 ∧
      IsCoercive (dotTotalOp unitDisk 1 1 uc 0) ∧
      IsForwardSolution (fun _ ↦ dotTotalOp unitDisk 1 1 uc 0)
        (fun w ↦ dotConductivityTransposeOp unitDisk w) f uc y ∧
      ∀ hA : IsCoercive (dotTotalOp unitDisk 1 1 uc 0),
        let ζhat := hrGramian zero_lt_two unitDisk_isBoundedLipschitzDomain ΓD hΓD hαd hαn hA
          (dotConductivityTransposeOp unitDisk y) uc
        let ηtilde := auxTildeEta (-0.99) 0 uc r
        let υ := auxEtaWeight ζhat uc r ηtilde
        let ηhat := auxEtaConvex υ ηtilde uc
        ζhat = 0 ∧ ¬ (0 < ζhat ηhat) := by
  intro uc y f
  have huc_ae : (uc : Euclid 2 → ℝ) =ᵐ[VolMeasure unitDisk]
      fun x ↦ (-0.9 : ℝ) * (Metric.ball (0 : Euclid 2) (1 / 2)).indicator 1 x := by
    filter_upwards [Lp.coeFn_smul (-0.9 : ℝ) (TauCeti.linftyIndicator (VolMeasure unitDisk)
        (Metric.ball 0 (1 / 2)) measurableSet_ball),
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure unitDisk) measurableSet_ball] with x hs hi
    rw [hs, Pi.smul_apply, hi, smul_eq_mul]
  have hA : IsCoercive (dotTotalOp unitDisk 1 1 uc 0) := by
    refine isCoercive_dotTotalOp unitDisk (cmin := 0.1) (pmin := 1) (by norm_num) one_pos uc 0 ?_ ?_
    · filter_upwards [huc_ae] with x hx
      rw [hx]; by_cases hxb : x ∈ Metric.ball (0 : Euclid 2) (1 / 2)
      · rw [indicator_of_mem hxb]; norm_num
      · rw [indicator_of_notMem hxb]; norm_num
    · filter_upwards [Lp.coeFn_zero ℝ ∞ (VolMeasure unitDisk)] with x h0
      rw [h0, Pi.zero_apply, add_zero]
  have huc_mem : uc ∈ admissibleSet unitDisk (-0.99) 0 := by
    rw [mem_admissibleSet_iff_ae]; filter_upwards [huc_ae] with x hx
    rw [hx]; by_cases hxb : x ∈ Metric.ball (0 : Euclid 2) (1 / 2)
    · rw [indicator_of_mem hxb]; norm_num
    · rw [indicator_of_notMem hxb]; norm_num
  have huc_ne : uc ≠ 0 := by
    intro h0
    have hae : (uc : Euclid 2 → ℝ) =ᵐ[VolMeasure unitDisk] 0 :=
      h0 ▸ Lp.coeFn_zero ℝ ∞ (VolMeasure unitDisk)
    have hball_pos : 0 < VolMeasure unitDisk (Metric.ball 0 (1 / 2)) := by
      rw [volMeasure_apply unitDisk measurableSet_ball, unitDisk_coe,
        inter_eq_left.mpr (Metric.ball_subset_ball (by norm_num)),
        EuclideanSpace.volume_ball_fin_two]
      exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
        (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
    have _inst : (ae ((VolMeasure unitDisk).restrict (Metric.ball 0 (1 / 2)))).NeBot :=
      ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact hball_pos.ne')
    have hconst : ∀ᵐ _x ∂(VolMeasure unitDisk).restrict (Metric.ball 0 (1 / 2)),
        (-0.9 : ℝ) = 0 := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_ae huc_ae,
        ae_restrict_mem measurableSet_ball] with x h0x hux hx
      rw [h0x, Pi.zero_apply, indicator_of_mem hx, Pi.one_apply, mul_one] at hux; exact hux.symm
    exact (by norm_num : (-0.9 : ℝ) ≠ 0) hconst.exists.choose_spec
  have hgrad0 : TauCeti.W1p.gradient y = 0 :=
    TauCeti.PDE.gradient_constW1p unitDisk_volume_lt_top 1
  have hBτ0 : dotConductivityTransposeOp unitDisk y = 0 :=
    dot_cond_transpose_eq_zero_of_grad_zero hgrad0
  have hf_ne : f ≠ 0 := by
    intro h0
    have hfy : f y = 0 := by rw [h0, zero_apply]
    rw [domainSourceFunctional_apply, real_inner_self_eq_norm_sq] at hfy
    have hnorm := TauCeti.PDE.norm_constW1p_sq unitDisk_volume_lt_top (1 : ℝ)
    have hv : (volume (unitDisk : Set (Euclid 2))).toReal = Real.pi := by
      rw [← volMeasure_univ unitDisk, unitDisk_volume_eq]
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hgrad0, norm_zero,
      zero_pow two_ne_zero, add_zero, one_pow, one_mul, hv] at hnorm
    change ‖TauCeti.W1p.value y‖ ^ 2 = 0 at hfy
    exact Real.pi_ne_zero (hnorm.symm.trans hfy)
  refine ⟨huc_mem, huc_ne, hf_ne, hA,
    (isForwardSolution_iff_forall _ _ _ _ _).mpr (dot_sol_of_grad_zero uc hgrad0), fun hA' ↦ ?_⟩
  intro ζhat ηtilde υ ηhat
  have hζ0 : ζhat = 0 := hrGramian_of_Bτ_eq_zero zero_lt_two
    unitDisk_isBoundedLipschitzDomain ΓD hΓD hαd hαn hA' hBτ0 uc
  exact ⟨hζ0, by rw [hζ0, zero_apply]; exact lt_irrefl 0⟩

private lemma numCells_mul_eq_pi {P : CoarsePartition unitDisk} {v : ℝ}
    (hv : ∀ j, P.cellVol j = v) : (P.numCells : ℝ) * v = Real.pi := by
  have h1 : linftyToDual unitDisk_volume_lt_top 1 (∑ j : Fin P.numCells, P.cellInd j) =
      linftyToDual unitDisk_volume_lt_top 1 1 :=
    congrArg (linftyToDual unitDisk_volume_lt_top 1) (sum_cellInd_eq_one P)
  rw [map_sum] at h1
  simp_rw [linftyToDual_one_cellInd P unitDisk_volume_lt_top, hv] at h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [h1, linftyToDual_apply]
  have hae : (fun x ↦ (1 : LinftySpace unitDisk) x * (1 : LinftySpace unitDisk) x) =ᵐ[
      VolMeasure unitDisk] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Lp.coeFn_one (E := ℝ) (μ := VolMeasure unitDisk)] with x hx
    rw [hx, Pi.one_apply, mul_one]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real_def,
    unitDisk_volume_eq]

private lemma unitDiskOneCellPartition_numCells : unitDiskOneCellPartition.numCells = 1 := by
  have h := numCells_mul_eq_pi unitDiskOneCellPartition_cellVol
  exact Nat.cast_injective (R := ℝ) (by push_cast; nlinarith [Real.pi_pos])

/-- Cell count of `unitDiskHalfPartition` equals `2`. -/
theorem unitDiskHalfPartition_numCells : unitDiskHalfPartition.numCells = 2 := by
  have h := numCells_mul_eq_pi unitDiskHalfPartition_cellVol
  exact Nat.cast_injective (R := ℝ) (by push_cast; nlinarith [Real.pi_pos])

private abbrev halfIdx0 : Fin unitDiskHalfPartition.numCells :=
  ⟨0, unitDiskHalfPartition.numCells_pos⟩

private abbrev halfIdx1 : Fin unitDiskHalfPartition.numCells :=
  ⟨1, by have h := unitDiskHalfPartition_numCells; omega⟩

private abbrev χposHalf : LinftySpace unitDisk := unitDiskHalfPartition.cellInd halfIdx0
private abbrev χnegHalf : LinftySpace unitDisk := unitDiskHalfPartition.cellInd halfIdx1

private lemma halfIdx_ne : halfIdx0 ≠ halfIdx1 :=
  fun h ↦ by simpa [halfIdx0, halfIdx1] using congrArg Fin.val h

private lemma unitDiskHalf_fin_cases (j : Fin unitDiskHalfPartition.numCells) :
    j = halfIdx0 ∨ j = halfIdx1 := by
  have hj : j.1 < 2 := by have h := unitDiskHalfPartition_numCells; omega
  exact (by omega : j.1 = 0 ∨ j.1 = 1).imp Fin.ext Fin.ext

private lemma unitDiskHalf_combo_ae (cneg cpos : ℝ) :
    ∀ᵐ x ∂VolMeasure unitDisk,
      ((cneg • χnegHalf + cpos • χposHalf : LinftySpace unitDisk) : Euclid 2 → ℝ) x =
        (unitDiskHalfPartition.cells halfIdx1).indicator (fun _ ↦ cneg) x +
          (unitDiskHalfPartition.cells halfIdx0).indicator (fun _ ↦ cpos) x := by
  filter_upwards [Lp.coeFn_add (cneg • χnegHalf) (cpos • χposHalf),
    Lp.coeFn_smul cneg χnegHalf, Lp.coeFn_smul cpos χposHalf,
    TauCeti.coeFn_linftyIndicator (μ := VolMeasure unitDisk)
      (unitDiskHalfPartition.measurableSet_cells halfIdx1),
    TauCeti.coeFn_linftyIndicator (μ := VolMeasure unitDisk)
      (unitDiskHalfPartition.measurableSet_cells halfIdx0)] with x hadd hs1 hs2 hin hip
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply]
  dsimp [χnegHalf, χposHalf]
  rw [CoarsePartition.cellInd_def, CoarsePartition.cellInd_def, hin, hip]
  by_cases hx1 : x ∈ unitDiskHalfPartition.cells halfIdx1 <;>
    by_cases hx0 : x ∈ unitDiskHalfPartition.cells halfIdx0 <;> simp [hx1, hx0]

private lemma unitDiskHalf_combo_cases_ae (cneg cpos : ℝ) :
    ∀ᵐ x ∂VolMeasure unitDisk,
      (x ∈ unitDiskHalfPartition.cells halfIdx0 ∧
        ((cneg • χnegHalf + cpos • χposHalf : LinftySpace unitDisk) : Euclid 2 → ℝ) x = cpos) ∨
      (x ∈ unitDiskHalfPartition.cells halfIdx1 ∧
        ((cneg • χnegHalf + cpos • χposHalf : LinftySpace unitDisk) : Euclid 2 → ℝ) x = cneg) := by
  have hdisj := unitDiskHalfPartition.pairwise_disjoint halfIdx_ne
  filter_upwards [unitDiskHalf_combo_ae cneg cpos, unitDiskHalfPartition.ae_mem_union] with
    x hx ⟨j, hxj⟩
  rcases unitDiskHalf_fin_cases j with rfl | rfl
  · exact Or.inl ⟨hxj, hx.trans (by
      rw [indicator_of_notMem (Set.disjoint_left.mp hdisj hxj), indicator_of_mem hxj, zero_add])⟩
  · exact Or.inr ⟨hxj, hx.trans (by
      rw [indicator_of_mem hxj, indicator_of_notMem (Set.disjoint_right.mp hdisj hxj), add_zero])⟩

private lemma unitDiskHalf_pair_basis (cneg cpos dneg dpos : ℝ) :
    linftyToDual unitDisk_volume_lt_top (cneg • χnegHalf + cpos • χposHalf)
        (dneg • χnegHalf + dpos • χposHalf) = (cneg * dneg + cpos * dpos) * (Real.pi / 2) := by
  have hdisj := unitDiskHalfPartition.pairwise_disjoint halfIdx_ne
  have hSpos_m := unitDiskHalfPartition.measurableSet_cells halfIdx0
  have hSneg_m := unitDiskHalfPartition.measurableSet_cells halfIdx1
  rw [linftyToDual_apply]
  have hae : (fun x ↦ (cneg • χnegHalf + cpos • χposHalf) x *
      (dneg • χnegHalf + dpos • χposHalf) x) =ᵐ[VolMeasure unitDisk]
      fun x ↦ (unitDiskHalfPartition.cells halfIdx1).indicator (fun _ ↦ cneg * dneg) x +
        (unitDiskHalfPartition.cells halfIdx0).indicator (fun _ ↦ cpos * dpos) x := by
    filter_upwards [unitDiskHalf_combo_ae cneg cpos, unitDiskHalf_combo_ae dneg dpos] with x hc hd
    rw [hc, hd]; by_cases hx0 : x ∈ unitDiskHalfPartition.cells halfIdx0
    · simp [hx0, Set.disjoint_left.mp hdisj hx0]
    · by_cases hx1 : x ∈ unitDiskHalfPartition.cells halfIdx1 <;> simp [hx0, hx1]
  have hi_neg : Integrable ((unitDiskHalfPartition.cells halfIdx1).indicator (fun _ ↦ cneg * dneg))
      (VolMeasure unitDisk) :=
    (integrableOn_const (unitDiskHalfPartition.vol_lt_top halfIdx1).ne).integrable_indicator hSneg_m
  have hi_pos : Integrable ((unitDiskHalfPartition.cells halfIdx0).indicator (fun _ ↦ cpos * dpos))
      (VolMeasure unitDisk) :=
    (integrableOn_const (unitDiskHalfPartition.vol_lt_top halfIdx0).ne).integrable_indicator hSpos_m
  rw [integral_congr_ae hae, integral_add hi_neg hi_pos, integral_indicator_const _ hSneg_m,
    integral_indicator_const _ hSpos_m, smul_eq_mul, smul_eq_mul, Measure.real_def,
    Measure.real_def, ← CoarsePartition.cellVol_def, ← CoarsePartition.cellVol_def,
    unitDiskHalfPartition_cellVol, unitDiskHalfPartition_cellVol]; ring

private lemma unitDiskHalf_mem_admissibleSet {cneg cpos : ℝ}
    (hcneg : cneg ∈ Icc (0 : ℝ) 1) (hcpos : cpos ∈ Icc (0 : ℝ) 1) :
    cneg • χnegHalf + cpos • χposHalf ∈ admissibleSet unitDisk 0 1 := by
  rw [mem_admissibleSet_iff_ae]; filter_upwards [unitDiskHalf_combo_cases_ae cneg cpos] with x hx
  rcases hx with ⟨_, hval⟩ | ⟨_, hval⟩
  · rw [hval]; exact hcpos
  · rw [hval]; exact hcneg

private lemma unitDiskHalf_sum_cellInd : χnegHalf + χposHalf = 1 := by
  rw [add_comm]
  have htot := sum_cellInd_eq_one unitDiskHalfPartition
  have huniv : (Finset.univ : Finset (Fin unitDiskHalfPartition.numCells)) =
      {halfIdx0, halfIdx1} := by ext j; simp [unitDiskHalf_fin_cases j]
  rwa [huniv, Finset.sum_pair halfIdx_ne] at htot

private def auxCellVal (uval rval : ℝ) : ℝ :=
  if uval = 1 then max 1 rval else if uval = 0 then min 0 rval else uval

private lemma unitDiskHalf_auxTildeEta (uneg upos rneg rpos : ℝ) :
    auxTildeEta 0 1 (uneg • χnegHalf + upos • χposHalf) (rneg • χnegHalf + rpos • χposHalf) =
      auxCellVal uneg rneg • χnegHalf + auxCellVal upos rpos • χposHalf := by
  have hdisj := unitDiskHalfPartition.pairwise_disjoint halfIdx_ne
  refine Lp.ext ?_
  filter_upwards [coeFn_auxTildeEta 0 1 _ _, unitDiskHalf_combo_cases_ae uneg upos,
    unitDiskHalf_combo_cases_ae rneg rpos,
    unitDiskHalf_combo_cases_ae (auxCellVal uneg rneg) (auxCellVal upos rpos)] with x htil hu hr ho
  rw [htil]; rcases hu with ⟨hx0, hu0⟩ | ⟨hx1, hu1⟩
  · have hnot1 : x ∉ unitDiskHalfPartition.cells halfIdx1 := Set.disjoint_left.mp hdisj hx0
    rw [hu0, (hr.resolve_right fun h ↦ hnot1 h.1).2, (ho.resolve_right fun h ↦ hnot1 h.1).2,
      auxCellVal]
  · have hnot0 : x ∉ unitDiskHalfPartition.cells halfIdx0 := Set.disjoint_right.mp hdisj hx1
    rw [hu1, (hr.resolve_left fun h ↦ hnot0 h.1).2, (ho.resolve_left fun h ↦ hnot0 h.1).2,
      auxCellVal]

/-- **Erratum 2 counterexample (sign-changing dual functional)**: on `unitDisk` with
`unitDiskOneCellPartition`, `[a, b] = [0, 1]`, `D = 1`, `u = (1/2) χ_{S₋} + χ_{S₊} ∈ S`, and
`ζ̂ = 10 χ_{S₋} - 4 χ_{S₊}`, we have `⟨ζ̂, u⟩ = π/2 > 0` and `⟨ζ̂, ℛ⁰ ζ̂⟩ = 9π > 0`, yet
`⟨ζ̂, η̃⟩ = -7π/2 < 0` and `υ = 1`, so `⟨ζ̂, η̂⟩ = -7π/2 < 0`. -/
theorem erratum2_lemma3_sign_changing_counterexample :
    let P := unitDiskOneCellPartition
    let χpos := unitDiskHalfPartition.cellInd ⟨0, unitDiskHalfPartition.numCells_pos⟩
    let χneg := unitDiskHalfPartition.cellInd ⟨1, by linarith [unitDiskHalfPartition_numCells]⟩
    let u : LinftySpace unitDisk := (1 / 2 : ℝ) • χneg + (1 : ℝ) • χpos
    let ζhat := linftyToDual unitDisk_volume_lt_top ((10 : ℝ) • χneg - (4 : ℝ) • χpos)
    let r : LinftySpace unitDisk := initialResolver P 1 ζhat
    let ηtilde := auxTildeEta 0 1 u r
    let υ := auxEtaWeight ζhat u r ηtilde
    let ηhat := auxEtaConvex υ ηtilde u
    u ∈ admissibleSet unitDisk 0 1 ∧ ζhat u = Real.pi / 2 ∧ 0 < ζhat u ∧
      ζhat r = 9 * Real.pi ∧ 0 < ζhat r ∧ ζhat ηtilde = -(7 / 2 : ℝ) * Real.pi ∧
      υ = 1 ∧ ζhat ηhat = -(7 / 2 : ℝ) * Real.pi ∧ ¬ (0 < ζhat ηhat) := by
  intro P χpos χneg u ζhat r ηtilde υ ηhat
  have hζ_sub : ((10 : ℝ) • χneg - (4 : ℝ) • χpos) =
      (10 : ℝ) • χnegHalf + (-4 : ℝ) • χposHalf := by rw [sub_eq_add_neg, neg_smul]
  have hu_mem : u ∈ admissibleSet unitDisk 0 1 :=
    unitDiskHalf_mem_admissibleSet ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
  have hζu : ζhat u = Real.pi / 2 := by
    dsimp [ζhat, u]; rw [hζ_sub, unitDiskHalf_pair_basis 10 (-4) (1 / 2) 1]; ring
  have h1eq : (1 : LinftySpace unitDisk) = (1 : ℝ) • χnegHalf + (1 : ℝ) • χposHalf := by
    rw [one_smul, one_smul, unitDiskHalf_sum_cellInd]
  have hζ1 : ζhat 1 = 3 * Real.pi := by
    dsimp [ζhat]; rw [hζ_sub, h1eq, unitDiskHalf_pair_basis 10 (-4) 1 1]; ring
  have hr_eq : r = (3 : ℝ) • 1 := by
    change initialResolver P 1 ζhat = (3 : ℝ) • 1; rw [initialResolver_one, stabilizer_apply]
    let j0 : Fin P.numCells := ⟨0, P.numCells_pos⟩
    have hsub : ∀ j : Fin P.numCells, j = j0 := fun j ↦ by
      have hj : j.1 < 1 := by dsimp [P] at j; linarith [unitDiskOneCellPartition_numCells, j.isLt]
      exact Fin.ext (Nat.lt_one_iff.mp hj)
    rw [Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (hsub j) hj) (by simp)]
    have hcell : P.cellInd j0 = 1 := by
      have htot := sum_cellInd_eq_one P
      rwa [Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (hsub j) hj) (by simp)] at htot
    rw [hcell, hζ1, unitDiskOneCellPartition_cellVol j0,
      (by field_simp [Real.pi_ne_zero] : Real.pi⁻¹ * (3 * Real.pi) = 3)]
  have hζr : ζhat r = 9 * Real.pi := by rw [hr_eq, map_smul, smul_eq_mul, hζ1]; ring
  have hηtil_eq : ηtilde = (1 / 2 : ℝ) • χnegHalf + (3 : ℝ) • χposHalf := by
    have hr_basis : r = (3 : ℝ) • χnegHalf + (3 : ℝ) • χposHalf := by
      rw [hr_eq, ← unitDiskHalf_sum_cellInd, smul_add]
    dsimp [ηtilde, u]; rw [hr_basis, unitDiskHalf_auxTildeEta,
      (by simp [auxCellVal] : auxCellVal (1 / 2) 3 = 1 / 2),
      (by simp [auxCellVal] : auxCellVal 1 3 = 3)]
  have hζηtil : ζhat ηtilde = -(7 / 2 : ℝ) * Real.pi := by
    dsimp [ζhat]; rw [hζ_sub, hηtil_eq, unitDiskHalf_pair_basis 10 (-4) (1 / 2) 3]; ring
  have hυ : υ = 1 := by
    dsimp [υ]; rw [auxEtaWeight_def]; split_ifs with hcond
    · exfalso; linarith [hcond.1, Real.pi_pos, hζu, hζr]
    · rfl
  have hζηhat : ζhat ηhat = -(7 / 2 : ℝ) * Real.pi := by
    dsimp [ηhat]; rw [dual_auxEtaConvex, hυ, hζηtil]; ring
  exact ⟨hu_mem, hζu, by linarith [Real.pi_pos], hζr, by linarith [Real.pi_pos], hζηtil, hυ,
    hζηhat, by linarith [Real.pi_pos]⟩

/-- **Erratum 2 counterexample (strictly positive dual density, Cases (b) & (c) and `[0, 1]` range
failure)**: on `unitDisk` with strictly positive dual density `χ_{S₋} + 4 χ_{S₊} ≥ 1` a.e. and
admissible `u = (1/2) χ_{S₊} ∈ admissibleSet unitDisk 0 1` (`⟨ζ̂, u⟩ = π > 0`):
* **(Case b)**: for `r_b = -10 χ_{S₋} + 4 χ_{S₊}`, `⟨ζ̂, r_b⟩ = 3π > 0`, `⟨ζ̂, u⟩ ≤ ⟨ζ̂, r_b⟩`, and
  `⟨ζ̂, η̃_b⟩ = -4π < ⟨ζ̂, r_b⟩`, refuting `⟨ζ̂, u⟩ ≤ ⟨ζ̂, η̃_b⟩` and yielding `υ_b = 1` and
  `⟨ζ̂, η̂_b⟩ = -4π < 0`.
* **(Case c & `eqn25` range failure)**: for `r_c = -10 χ_{S₋} + (23/8) χ_{S₊}`,
  `⟨ζ̂, r_c⟩ = 3π/4 > 0` and `⟨ζ̂, u⟩ > ⟨ζ̂, r_c⟩ > ⟨ζ̂, η̃_c⟩`, yet `υ_c = 2 ∉ [0, 1]` and
  `⟨ζ̂, η̂_c⟩ = -9π < 0`. -/
theorem erratum2_lemma3_positive_cases_counterexample :
    let χpos := unitDiskHalfPartition.cellInd ⟨0, unitDiskHalfPartition.numCells_pos⟩
    let χneg := unitDiskHalfPartition.cellInd ⟨1, by linarith [unitDiskHalfPartition_numCells]⟩
    let ζdensity : LinftySpace unitDisk := χneg + (4 : ℝ) • χpos
    let ζhat := linftyToDual unitDisk_volume_lt_top ζdensity
    let u : LinftySpace unitDisk := (1 / 2 : ℝ) • χpos
    let r_b : LinftySpace unitDisk := (-10 : ℝ) • χneg + (4 : ℝ) • χpos
    let ηtilde_b := auxTildeEta 0 1 u r_b
    let υ_b := auxEtaWeight ζhat u r_b ηtilde_b
    let ηhat_b := auxEtaConvex υ_b ηtilde_b u
    let r_c : LinftySpace unitDisk := (-10 : ℝ) • χneg + (23 / 8 : ℝ) • χpos
    let ηtilde_c := auxTildeEta 0 1 u r_c
    let υ_c := auxEtaWeight ζhat u r_c ηtilde_c
    let ηhat_c := auxEtaConvex υ_c ηtilde_c u
    (∀ᵐ x ∂VolMeasure unitDisk, 1 ≤ ζdensity x) ∧ u ∈ admissibleSet unitDisk 0 1 ∧
      ζhat u = Real.pi ∧ 0 < ζhat u ∧
      (0 < ζhat r_b ∧ ζhat r_b = 3 * Real.pi ∧ ζhat u ≤ ζhat r_b ∧
        ζhat ηtilde_b = -4 * Real.pi ∧ ζhat ηtilde_b < ζhat r_b ∧ ¬ (ζhat u ≤ ζhat ηtilde_b) ∧
        υ_b = 1 ∧ ζhat ηhat_b = -4 * Real.pi ∧ ζhat ηhat_b < 0) ∧
      (0 < ζhat r_c ∧ ζhat r_c = 3 * Real.pi / 4 ∧
        (ζhat u > ζhat r_c ∧ ζhat r_c > ζhat ηtilde_c) ∧
        υ_c = 2 ∧ υ_c ∉ Icc 0 1 ∧ ζhat ηhat_c = -9 * Real.pi ∧ ζhat ηhat_c < 0) := by
  intro χpos χneg ζdensity ζhat u r_b ηtilde_b υ_b ηhat_b r_c ηtilde_c υ_c ηhat_c
  have hζ_eq : ζdensity = (1 : ℝ) • χnegHalf + (4 : ℝ) • χposHalf := by
    dsimp [ζdensity, χneg, χpos]; rw [one_smul]
  have hζ_ge1 : ∀ᵐ x ∂VolMeasure unitDisk, 1 ≤ ζdensity x := by
    rw [hζ_eq]; filter_upwards [unitDiskHalf_combo_cases_ae 1 4] with x hx
    rcases hx with ⟨_, hval⟩ | ⟨_, hval⟩ <;> linarith
  have hu_eq : u = (0 : ℝ) • χnegHalf + (1 / 2 : ℝ) • χposHalf := by
    dsimp [u, χpos]; rw [zero_smul, zero_add]
  have hu_mem : u ∈ admissibleSet unitDisk 0 1 := by
    rw [hu_eq]
    exact unitDiskHalf_mem_admissibleSet ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  have hζu : ζhat u = Real.pi := by
    dsimp [ζhat]; rw [hζ_eq, hu_eq, unitDiskHalf_pair_basis 1 4 0 (1 / 2)]; ring
  have htil_formula : ∀ rpos : ℝ,
      auxTildeEta 0 1 u ((-10 : ℝ) • χnegHalf + rpos • χposHalf) =
        (-10 : ℝ) • χnegHalf + (1 / 2 : ℝ) • χposHalf := fun rpos ↦ by
    rw [hu_eq, unitDiskHalf_auxTildeEta, (by simp [auxCellVal] : auxCellVal 0 (-10) = -10),
      (by simp [auxCellVal] : auxCellVal (1 / 2) rpos = 1 / 2)]
  have hζrb : ζhat r_b = 3 * Real.pi := by
    dsimp [ζhat, r_b, χneg, χpos]; rw [hζ_eq, unitDiskHalf_pair_basis 1 4 (-10) 4]; ring
  have hζηtil_b : ζhat ηtilde_b = -4 * Real.pi := by
    dsimp [ζhat, ηtilde_b, r_b, χneg, χpos]
    rw [hζ_eq, htil_formula 4, unitDiskHalf_pair_basis 1 4 (-10) (1 / 2)]; ring
  have hυ_b : υ_b = 1 := by
    dsimp [υ_b]; rw [auxEtaWeight_def]; split_ifs with hcond
    · exfalso; linarith [hcond.1, hζu, hζrb, Real.pi_pos]
    · rfl
  have hζηhat_b : ζhat ηhat_b = -4 * Real.pi := by
    dsimp [ηhat_b]; rw [dual_auxEtaConvex, hυ_b, hζηtil_b]; ring
  have hζrc : ζhat r_c = 3 * Real.pi / 4 := by
    dsimp [ζhat, r_c, χneg, χpos]; rw [hζ_eq, unitDiskHalf_pair_basis 1 4 (-10) (23 / 8)]; ring
  have hζηtil_c : ζhat ηtilde_c = -4 * Real.pi := by
    dsimp [ζhat, ηtilde_c, r_c, χneg, χpos]
    rw [hζ_eq, htil_formula (23 / 8), unitDiskHalf_pair_basis 1 4 (-10) (1 / 2)]; ring
  have hcase_c : ζhat u > ζhat r_c ∧ ζhat r_c > ζhat ηtilde_c :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hυ_c : υ_c = 2 := by
    dsimp [υ_c]; rw [auxEtaWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hcase_c h, hζu, hζrc]
    field_simp [Real.pi_ne_zero]; ring
  have hζηhat_c : ζhat ηhat_c = -9 * Real.pi := by
    dsimp [ηhat_c]; rw [dual_auxEtaConvex, hυ_c, hζηtil_c, hζu]; ring
  exact ⟨hζ_ge1, hu_mem, hζu, by linarith [Real.pi_pos],
    ⟨by linarith [Real.pi_pos], hζrb, by linarith [Real.pi_pos], hζηtil_b,
      by linarith [Real.pi_pos], by linarith [Real.pi_pos], hυ_b, hζηhat_b,
      by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], hζrc, hcase_c, hυ_c,
      fun hmem ↦ by linarith [hυ_c, hmem.2], hζηhat_c, by linarith [Real.pi_pos]⟩⟩

end Erratum2Counterexamples

/-! ### Section 3: Repaired Safeguard, Repaired Positivity Lemma, and DOT Witness -/

section RepairedAuxiliaryIndex

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Repaired convex-combination weight `υ_{k+1}` testing `0 < ⟨ζ̂, η̃⟩` directly. -/
def auxEtaWeightRep (ζhat : StrongDual ℝ (LinftySpace Ω)) (u ηtilde : LinftySpace Ω) : ℝ :=
  if 0 < ζhat ηtilde then 1 else ζhat u / (2 * (ζhat u - ζhat ηtilde))

/-- Definitional unfolding of `auxEtaWeightRep`. -/
theorem auxEtaWeightRep_def (ζhat : StrongDual ℝ (LinftySpace Ω)) (u ηtilde : LinftySpace Ω) :
    auxEtaWeightRep ζhat u ηtilde =
      if 0 < ζhat ηtilde then 1 else ζhat u / (2 * (ζhat u - ζhat ηtilde)) := by rfl

/-- When `0 < ⟨ζ̂, u⟩`, the repaired weight `auxEtaWeightRep` always lies in `[0, 1]`. -/
theorem auxEtaWeightRep_mem_Icc {ζhat : StrongDual ℝ (LinftySpace Ω)} {u ηtilde : LinftySpace Ω}
    (hpos : 0 < ζhat u) : auxEtaWeightRep ζhat u ηtilde ∈ Icc 0 1 := by
  rw [auxEtaWeightRep_def]; split_ifs with htil
  · exact ⟨zero_le_one, le_rfl⟩
  · have hden : 0 < 2 * (ζhat u - ζhat ηtilde) := by linarith [le_of_not_gt htil]
    exact ⟨div_nonneg hpos.le hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- **Repaired auxiliary index positivity lemma**: whenever `a ≤ b`, `u ∈ admissibleSet Ω a b`,
and `0 < ⟨ζ̂, u⟩`, setting `η̃ = auxTildeEta a b u r`, `υ = auxEtaWeightRep ζ̂ u η̃`, and
`η̂ = auxEtaConvex υ η̃ u` guarantees `υ ∈ [0, 1]`, `𝒫_{[a,b]}(η̂) = u`, and `0 < ⟨ζ̂, η̂⟩`. -/
theorem lemma3_repaired {a b : ℝ} (hab : a ≤ b) {u : LinftySpace Ω} (hu : u ∈ admissibleSet Ω a b)
    {ζhat : StrongDual ℝ (LinftySpace Ω)} (hpos : 0 < ζhat u) (r : LinftySpace Ω) :
    let ηtilde := auxTildeEta a b u r
    let υ := auxEtaWeightRep ζhat u ηtilde
    let ηhat := auxEtaConvex υ ηtilde u
    υ ∈ Icc 0 1 ∧ boxProj a b ηhat = u ∧ 0 < ζhat ηhat := by
  intro ηtilde υ ηhat
  have hυ := auxEtaWeightRep_mem_Icc (ζhat := ζhat) (u := u) (ηtilde := ηtilde) hpos
  refine ⟨hυ, boxProj_auxEtaConvex hab hu r hυ, ?_⟩
  dsimp [ηhat, υ]; rw [dual_auxEtaConvex, auxEtaWeightRep_def]; split_ifs with htil
  · simpa using htil
  · have hden : ζhat u - ζhat ηtilde ≠ 0 := by linarith [le_of_not_gt htil]
    rw [(by field_simp [hden]; ring : (ζhat u / (2 * (ζhat u - ζhat ηtilde))) * ζhat ηtilde +
        (1 - ζhat u / (2 * (ζhat u - ζhat ηtilde))) * ζhat u = ζhat u / 2)]
    exact half_pos hpos

/-- For the HR-DtN Gramian functional `ζ̂ = 𝒢_D[u] u`, nonvanishing `ζ̂ ≠ 0` automatically implies
`0 < ⟨ζ̂, u⟩`, so the repaired positivity lemma applies unconditionally. -/
theorem lemma3_repaired_of_hrGramian_ne_zero (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d))) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) {a b : ℝ} (hab : a ≤ b)
    {u : LinftySpace Ω} (hu : u ∈ admissibleSet Ω a b)
    (hne : hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y u ≠ 0) (r : LinftySpace Ω) :
    let ζhat := hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y u
    let ηtilde := auxTildeEta a b u r
    let υ := auxEtaWeightRep ζhat u ηtilde
    let ηhat := auxEtaConvex υ ηtilde u
    0 < ζhat u ∧ υ ∈ Icc 0 1 ∧ boxProj a b ηhat = u ∧ 0 < ζhat ηhat := by
  intro ζhat ηtilde υ ηhat
  have hpos : 0 < ζhat u := by
    by_contra! hle
    have heq0 := le_antisymm hle (hrGramian_self_nonneg hd hΩ ΓD hΓD hαd hαn hA Bτ_y u)
    rw [hrGramian_self_eq_norm_sq] at heq0
    have hw0 := norm_eq_zero.mp (sq_eq_zero_iff.mp heq0)
    apply hne; ext q; rw [hrGramian_apply, hw0, inner_zero_left, zero_apply]
  obtain ⟨h1, h2, h3⟩ := lemma3_repaired hab hu hpos r
  exact ⟨hpos, h1, h2, h3⟩

/-- End-to-end non-vacuity witness on `unitDisk`: for the concrete DOT potential inclusion
`u_p = 1 ∈ admissibleSet unitDisk 0 19` with background `c₀ = p₀ = 1` and constant state `y ≡ 1`,
the background operator is coercive, `y` solves the forward problem, and for every coercivity
witness `hA` and arbitrary candidate `r ∈ L^∞(unitDisk)`, the repaired safeguard produces
`0 < ⟨ζ̂, u_p⟩`, `υ ∈ [0, 1]`, `𝒫_{[0,19]}(η̂) = u_p`, and `0 < ⟨ζ̂, η̂⟩`. -/
theorem unitDisk_lemma3_repaired_dot_witness (ΓD : Set (Euclid 2)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (r : LinftySpace unitDisk) :
    let up : LinftySpace unitDisk := 1
    let y : H1Space unitDisk := TauCeti.PDE.constW1p unitDisk_volume_lt_top 1
    let f : StrongDual ℝ (H1Space unitDisk) :=
      domainSourceFunctional ((2 : ℝ) • TauCeti.W1p.value y)
    IsCoercive (dotBackgroundOp unitDisk 1 1) ∧ up ∈ admissibleSet unitDisk 0 19 ∧
      IsForwardSolution (fun _ ↦ dotBackgroundOp unitDisk 1 1)
        (fun w ↦ dotPotentialTransposeOp unitDisk w) f up y ∧
      ∀ hA : IsCoercive (dotBackgroundOp unitDisk 1 1),
        let ζhat := hrGramian zero_lt_two unitDisk_isBoundedLipschitzDomain ΓD hΓD hαd hαn hA
          (dotPotentialTransposeOp unitDisk y) up
        let ηtilde := auxTildeEta 0 19 up r
        let υ := auxEtaWeightRep ζhat up ηtilde
        let ηhat := auxEtaConvex υ ηtilde up
        0 < ζhat up ∧ υ ∈ Icc 0 1 ∧ boxProj 0 19 ηhat = up ∧ 0 < ζhat ηhat := by
  intro up y f
  obtain ⟨hcoerc, hup_mem, hsol, hgram⟩ := unitDisk_dotPotential_hrGramian_ne_zero ΓD hΓD hαd hαn
  exact ⟨hcoerc, hup_mem, hsol, fun hA ↦
    lemma3_repaired_of_hrGramian_ne_zero zero_lt_two unitDisk_isBoundedLipschitzDomain
      ΓD hΓD hαd hαn hA (dotPotentialTransposeOp unitDisk y) (by norm_num : (0 : ℝ) ≤ 19)
      hup_mem (hgram hA).2 r⟩

end RepairedAuxiliaryIndex

end Papers.arxiv_2511_08171
