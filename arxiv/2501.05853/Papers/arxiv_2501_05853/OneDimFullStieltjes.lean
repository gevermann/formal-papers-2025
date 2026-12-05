module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05853.OneDimKacKreinAndMoments

import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness

/-!
# Full 1D Stieltjes Moment Problem: Determinate Case and Entire Resolvent Convergence

This module establishes the determinate uniqueness and Vitali convergence theorem of the 1D
Stieltjes moment problem together with the entire locally uniform convergence of the resolvent
matrix `W_{2N} → W_∞` (`arXiv:2501.05853v1`, Sections 1–2) under standard Lean axioms.

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `stieltjes_1D_measure_unique_of_not_summable`, `stieltjes_determinate_of_not_summable`:
  measure uniqueness and locally uniform Vitali convergence on `TauCeti.extNonnegReals` of
  `evenSFraction`, `oddSFraction`, and contracted `jFraction` to `stieltjesTransform1D σ`
  when `∑ m_{j+1}` or `∑ l_{j+1}` diverges.
* `resolventMatrixInf_differentiable_and_tendstoLocallyUniformly`,
  `resolventMatrix_even_add`, `mobiusAct_resolventMatrix_even_ofReal_add`,
  `resolventMatrixInf_den_ne_zero_of_mem_extNonnegReals`: entire locally uniform convergence
  `W_{2N} → W_∞` on `Set.univ`, resolvent tail factorization, parameter shift identity, and
  nonvanishing of `W_∞ τ` denominators on `TauCeti.extNonnegReals`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal OnePoint

/-! ### 1. Determinate Case: Uniqueness and Vitali Convergence -/

section DeterminateCase

private lemma stieltjesTransform1D_ofReal_neg_eq {σ : Measure ℝ≥0} [IsFiniteMeasure σ]
    {x : ℝ} (hx : 0 < x) :
    stieltjesTransform1D σ (-x : ℂ) = ((∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ : ℝ) : ℂ) := by
  have hrep :=
    representsKacKreinStieltjes_stieltjesTransform1D (TauCeti.integrable_stieltjesWeight σ)
  have hx_neg : (-x : ℝ) < 0 := neg_lt_zero.mpr hx
  have hre : (stieltjesTransform1D σ (-x : ℂ)).re = ∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ := by
    simpa [sub_neg_eq_add] using hrep.re_ofReal_eq hx_neg
  have him : (stieltjesTransform1D σ (-x : ℂ)).im = 0 := by
    simpa using hrep.im_ofReal_eq_zero hx_neg
  exact Complex.ext hre him

private lemma aeval_ofReal_div_eq {P Q : ℝ[X]} (x : ℝ) :
    Polynomial.aeval (x : ℂ) Q / Polynomial.aeval (x : ℂ) P =
      ((Q.eval x / P.eval x : ℝ) : ℂ) := by
  have hev : ∀ R : ℝ[X], Polynomial.aeval (x : ℂ) R = ((R.eval x : ℝ) : ℂ) := fun R ↦ by
    simpa [Polynomial.aeval_def] using Polynomial.aeval_algHom_apply Complex.ofRealAm x R
  rw [hev Q, hev P, ← Complex.ofReal_div]

/-- In the determinate case (`¬ (Summable m_{j+1} ∧ Summable l_{j+1})`), any two finite Borel
measures on `ℝ≥0` realizing the same `IsPosDefStieltjesSeq` moments coincide. -/
theorem stieltjes_1D_measure_unique_of_not_summable {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s)
    (hnot : ¬ (Summable (fun j ↦ posDefAtomM s (j + 1)) ∧
      Summable (fun j ↦ posDefAtomL s (j + 1)))) :
    ∃ σ : Measure ℝ≥0, IsFiniteMeasure σ ∧ HasFullMoments1D σ s ∧
      ∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → HasFullMoments1D μ s → μ = σ := by
  obtain ⟨σ, hfin, hmom⟩ := exists_measure_of_isPosDefStieltjesSeq hs
  refine ⟨σ, hfin, hmom, fun μ hfinμ hmomμ ↦ ?_⟩
  have hpos := posDefAtoms_pos hs
  have heq_neg : ∀ x : ℝ, 0 < x →
      ∫ t : ℝ≥0, (x + (t : ℝ))⁻¹ ∂μ = ∫ t : ℝ≥0, (x + (t : ℝ))⁻¹ ∂σ := by
    intro x hx
    have hgap_eq : evenConvergentInfNeg (posDefAtomM s) (posDefAtomL s) x =
        oddConvergentInfNeg (posDefAtomM s) (posDefAtomL s) x := by
      have hle := evenConvergentInfNeg_le_oddConvergentInfNeg hpos hx
      have hlt_iff := stieltjes_indeterminate_iff_series_summable hpos hx
      exact le_antisymm hle (not_lt.mp fun hlt ↦ hnot (hlt_iff.mp hlt))
    have h1 := evenConvergentInfNeg_le_integral_inv_add hs hmomμ hx
    have h2 := integral_inv_add_le_oddConvergentInfNeg hs hmomμ hx
    have h3 := evenConvergentInfNeg_le_integral_inv_add hs hmom hx
    have h4 := integral_inv_add_le_oddConvergentInfNeg hs hmom hx
    simp_rw [add_comm x]
    linarith
  have hev : (fun t : ℝ ↦ ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂σ :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds one_pos) fun t ht ↦ heq_neg t ht
  exact TauCeti.Measure.ext_of_integral_inv_add_eventuallyEq
    (TauCeti.integrable_stieltjesWeight μ) (TauCeti.integrable_stieltjesWeight σ) hev

private lemma accPt_neg_one_Iio : AccPt (-1 : ℂ) (𝓟 {z : ℂ | z.im = 0 ∧ z.re < 0}) := by
  rw [accPt_iff_frequently_nhdsNE]
  have htend :
      Tendsto (fun n : ℕ ↦ ((-1 - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (-1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (-1 - ((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 (-1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h1 : Tendsto (fun n : ℕ ↦ ((-1 - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop
          (𝓝 (((-1 : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.tendsto (-1)).comp h0
      simpa using h1
    · intro h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hmem : ∀ n : ℕ, ((-1 - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ∈ {z : ℂ | z.im = 0 ∧ z.re < 0} :=
    fun n ↦ ⟨by simp, by
      simp only [Complex.ofReal_re]
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith⟩
  exact htend.frequently (Eventually.of_forall hmem).frequently

private lemma tendstoLocallyUniformlyOn_shift_nat {β : Type*} [PseudoMetricSpace β]
    {F : ℕ → ℂ → β} {g : ℂ → β} {s : Set ℂ} (k : ℕ)
    (h : TendstoLocallyUniformlyOn (fun n ↦ F (n + k)) g atTop s) :
    TendstoLocallyUniformlyOn F g atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_filter] at h ⊢
  intro p hp u hu
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp ((h p hp) u hu)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ha
  refine mem_prod_iff.mpr
    ⟨Set.Ici (M + k), eventually_ge_atTop (M + k), b, hb, fun ⟨n, y⟩ ⟨hn, hy⟩ ↦ ?_⟩
  have hn' : M + k ≤ n := hn
  have hnk : n - k ∈ a := hM (n - k) (by omega)
  have hmem : (n - k, y) ∈ a ×ˢ b := ⟨hnk, hy⟩
  have hpt := hab hmem
  simpa [Nat.sub_add_cancel (by omega : k ≤ n)] using hpt

/-- **Determinate full Stieltjes theorem**: if `hs : IsPosDefStieltjesSeq s` and either
`∑ posDefAtomM s (j + 1)` or `∑ posDefAtomL s (j + 1)` diverges, then there exists a unique finite
Borel measure `σ` on `ℝ≥0` realizing `s`, its Stieltjes transform solves `SolvesFullMP1D s`, and
`evenSFraction ... ↑0`, `oddSFraction ... ∞`, and contracted `jFraction ... ∞` converge locally
uniformly on `TauCeti.extNonnegReals` to `stieltjesTransform1D σ`. -/
theorem stieltjes_determinate_of_not_summable {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s)
    (hnot : ¬ (Summable (fun j ↦ posDefAtomM s (j + 1)) ∧
      Summable (fun j ↦ posDefAtomL s (j + 1)))) :
    let m := fun r ↦ Polynomial.C (posDefAtomM s r)
    let l := fun r ↦ Polynomial.C (posDefAtomL s r)
    ∃ σ : Measure ℝ≥0, IsFiniteMeasure σ ∧ HasFullMoments1D σ s ∧
      (∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → HasFullMoments1D μ s → μ = σ) ∧
      TendstoLocallyUniformlyOn
        (fun N w ↦ (evenSFraction m l N w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)
        (stieltjesTransform1D σ) atTop TauCeti.extNonnegReals ∧
      TendstoLocallyUniformlyOn (fun N w ↦ (oddSFraction m l N w ∞).elim 0 id)
        (stieltjesTransform1D σ) atTop TauCeti.extNonnegReals ∧
      TendstoLocallyUniformlyOn
        (fun N w ↦ (jFraction (jAtomAOf (fun _ ↦ 1) s) (jAtomBOf (fun _ ↦ 1) s) N w ∞).elim 0
          id)
        (stieltjesTransform1D σ) atTop TauCeti.extNonnegReals ∧
      SolvesFullMP1D s (stieltjesTransform1D σ) := by
  intro m l
  obtain ⟨σ, hfin, hmom, huniq⟩ := stieltjes_1D_measure_unique_of_not_summable hs hnot
  have hpos := posDefAtoms_pos hs
  have hml : ∀ j ≥ 1, posDefAtomM s j ≠ 0 ∧ posDefAtomL s j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  have hσ_rep :=
    representsKacKreinStieltjes_stieltjesTransform1D (TauCeti.integrable_stieltjesWeight σ)
  have hσ_ana : AnalyticOnNhd ℂ (stieltjesTransform1D σ) TauCeti.extNonnegReals :=
    (TauCeti.isKacKreinStieltjes_iff.mp hσ_rep.isKacKreinStieltjes).2.1
  let A : Set ℂ := {z : ℂ | z.im = 0 ∧ z.re < 0}
  have hA_sub : A ⊆ TauCeti.extNonnegReals := fun _ hz ↦
    TauCeti.mem_extNonnegReals_iff.mpr (Or.inl hz.2)
  have hneg1_mem : (-1 : ℂ) ∈ TauCeti.extNonnegReals :=
    TauCeti.mem_extNonnegReals_iff.mpr (Or.inl (by norm_num))
  have hgap_eq : ∀ {x : ℝ}, 0 < x →
      evenConvergentInfNeg (posDefAtomM s) (posDefAtomL s) x =
        oddConvergentInfNeg (posDefAtomM s) (posDefAtomL s) x := fun hx ↦
    le_antisymm (evenConvergentInfNeg_le_oddConvergentInfNeg hpos hx)
      (not_lt.mp fun hlt ↦ hnot ((stieltjes_indeterminate_iff_series_summable hpos hx).mp hlt))
  have hint_eq_inf : ∀ {x : ℝ}, 0 < x →
      ∫ t : ℝ≥0, ((t : ℝ) + x)⁻¹ ∂σ =
        evenConvergentInfNeg (posDefAtomM s) (posDefAtomL s) x := fun hx ↦
    le_antisymm
      ((integral_inv_add_le_oddConvergentInfNeg hs hmom hx).trans_eq (hgap_eq hx).symm)
      (evenConvergentInfNeg_le_integral_inv_add hs hmom hx)
  let Fev : ℕ → ℂ → ℂ := fun N w ↦
    Polynomial.aeval w (stieltjesQPlus m l (2 * (N + 1))) /
      Polynomial.aeval w (stieltjesPPlus m l (2 * (N + 1)))
  let Fodd : ℕ → ℂ → ℂ := fun N w ↦
    Polynomial.aeval w (stieltjesQPlus m l (2 * (N + 1) - 1)) /
      Polynomial.aeval w (stieltjesPPlus m l (2 * (N + 1) - 1))
  have hFev_eq : ∀ N, Set.EqOn (Fev N)
      (fun w ↦ (evenSFraction m l (N + 1) w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)
      TauCeti.extNonnegReals := fun N w hw ↦ by
    have hP := (stieltjesPlus_const_extNonnegReals hpos (by omega : 1 ≤ N + 1)).1 w hw
    symm
    dsimp only
    rw [evenSFraction_eq_mobiusAct_resolventMatrix m l (by omega : 1 ≤ N + 1),
      resolventMatrix_even m l (by omega : 1 ≤ N + 1) w, mobiusAct_coe_eq_div (by simpa using hP)]
    simp [Fev, m, l]
  have hFodd_eq : ∀ N, Set.EqOn (Fodd N)
      (fun w ↦ (oddSFraction m l (N + 1) w (∞ : OnePoint ℂ)).elim 0 id)
      TauCeti.extNonnegReals := fun N w hw ↦ by
    have hP := (stieltjesPlus_const_extNonnegReals hpos (by omega : 1 ≤ N + 1)).2.1 w hw
    symm
    dsimp only
    rw [oddSFraction_eq_mobiusAct_resolventMatrix m l (by omega : 1 ≤ N + 1),
      resolventMatrix_odd m l (by omega : 1 ≤ N + 1) w, mobiusAct_infty_eq_div (by simpa using hP)]
    simp [Fodd, m, l]
  have hodd1_eq : oddConvergentNeg (posDefAtomM s) (posDefAtomL s) 1 1 = s 0 := by
    rw [oddConvergentNeg_def, show 2 * 1 - 1 = 1 by rfl, stieltjesQPlus_one, stieltjesPPlus_one]
    have hm1 : posDefAtomM s 1 = (s 0)⁻¹ := by simp
    have hs0 : s 0 ≠ 0 := by
      simpa [hankelDet_one] using (isPosDefStieltjesSeq_iff.mp hs 1 le_rfl).1.ne'
    simp
  have hconv_of : ∀ (G : ℕ → ℂ → ℂ)
      (hdiff : ∀ N, DifferentiableOn ℂ (G N) TauCeti.extNonnegReals)
      (hlb : TauCeti.IsLocallyBoundedOn G TauCeti.extNonnegReals)
      (hpt : ∀ z ∈ A, Tendsto (fun N ↦ G N z) atTop (𝓝 (stieltjesTransform1D σ z))),
      TendstoLocallyUniformlyOn G (stieltjesTransform1D σ) atTop TauCeti.extNonnegReals := by
    intro G hdiff hlb hpt
    obtain ⟨q, hq_diff, hqA, hq_conv⟩ := TauCeti.vitali_of_tendsto TauCeti.isOpen_extNonnegReals
      isPreconnected_extNonnegReals hdiff hlb hA_sub hneg1_mem accPt_neg_one_Iio hpt
    have hq_ana : AnalyticOnNhd ℂ q TauCeti.extNonnegReals :=
      hq_diff.analyticOnNhd TauCeti.isOpen_extNonnegReals
    have hfreq : ∃ᶠ z in nhdsWithin (-1 : ℂ) {(-1 : ℂ)}ᶜ,
        q z = stieltjesTransform1D σ z :=
      (accPt_iff_frequently_nhdsNE.mp accPt_neg_one_Iio).mono fun z hz ↦ hqA hz
    have hEqOn : Set.EqOn q (stieltjesTransform1D σ) TauCeti.extNonnegReals :=
      hq_ana.eqOn_of_preconnected_of_frequently_eq hσ_ana isPreconnected_extNonnegReals
        hneg1_mem hfreq
    exact hq_conv.congr_right hEqOn
  have hev_conv : TendstoLocallyUniformlyOn Fev (stieltjesTransform1D σ) atTop
      TauCeti.extNonnegReals := by
    have hrep_ev : ∀ N, ∃ ν : Measure ℝ≥0, TauCeti.RepresentsKacKreinStieltjes 0 ν (Fev N) :=
      fun N ↦ by
        obtain ⟨ν, _, hrep⟩ :=
          (stieltjesPlus_const_extNonnegReals hpos (Nat.succ_pos N)).2.2.2.2.2.2.2.2.1
        exact ⟨ν, hrep⟩
    choose νev hνev using hrep_ev
    have hB_ev : ∀ N, (Fev N (-1)).re ≤ s 0 := fun N ↦ by
      have hev_neg :
          (Fev N (-1)).re = evenConvergentNeg (posDefAtomM s) (posDefAtomL s) 1 (N + 1) := by
        have h1 : (-1 : ℂ) = (((-1 : ℝ) : ℂ)) := by norm_num
        dsimp only [Fev]
        rw [h1, aeval_ofReal_div_eq, Complex.ofReal_re, evenConvergentNeg_def]
      rw [hev_neg]
      have h1 := evenConvergentNeg_lt_oddConvergentNeg hpos one_pos (Nat.succ_pos N)
      have h2 := oddConvergentNeg_anti_of_one_le hpos one_pos le_rfl (Nat.succ_pos N)
      linarith
    refine hconv_of Fev
      (fun N ↦ (stieltjesPlus_const_extNonnegReals hpos (Nat.succ_pos N)).2.2.2.2.1)
      (isLocallyBoundedOn_of_representsKacKreinStieltjes_neg_one_le Fev νev hνev hB_ev)
      fun z hz ↦ ?_
    have hx : 0 < -z.re := neg_pos.mpr hz.2
    have hz_eq : z = ((-(-z.re) : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz.1])
    have hF_seq : ∀ N, Fev N z = ((evenConvergentNeg (posDefAtomM s) (posDefAtomL s) (-z.re)
        (N + 1) : ℝ) : ℂ) := fun N ↦ by
      dsimp only [Fev]
      conv_lhs => rw [hz_eq]
      rw [aeval_ofReal_div_eq, evenConvergentNeg_def]
    simp_rw [hF_seq]
    conv_rhs => rw [hz_eq]
    rw [Complex.ofReal_neg, stieltjesTransform1D_ofReal_neg_eq hx, hint_eq_inf hx]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_evenConvergentNeg hpos hx))
  have hodd_conv : TendstoLocallyUniformlyOn Fodd (stieltjesTransform1D σ) atTop
      TauCeti.extNonnegReals := by
    have hrep_odd : ∀ N, ∃ ν : Measure ℝ≥0, TauCeti.RepresentsKacKreinStieltjes 0 ν (Fodd N) :=
      fun N ↦ by
        obtain ⟨ν, _, hrep⟩ :=
          (stieltjesPlus_const_extNonnegReals hpos (Nat.succ_pos N)).2.2.2.2.2.2.2.2.2
        exact ⟨ν, hrep⟩
    choose νodd hνodd using hrep_odd
    have hB_odd : ∀ N, (Fodd N (-1)).re ≤ s 0 := fun N ↦ by
      have hodd_neg :
          (Fodd N (-1)).re = oddConvergentNeg (posDefAtomM s) (posDefAtomL s) 1 (N + 1) := by
        have h1 : (-1 : ℂ) = (((-1 : ℝ) : ℂ)) := by norm_num
        dsimp only [Fodd]
        rw [h1, aeval_ofReal_div_eq, Complex.ofReal_re, oddConvergentNeg_def]
      rw [hodd_neg]
      have h2 := oddConvergentNeg_anti_of_one_le hpos one_pos le_rfl (Nat.succ_pos N)
      linarith
    refine hconv_of Fodd
      (fun N ↦ (stieltjesPlus_const_extNonnegReals hpos (Nat.succ_pos N)).2.2.2.2.2.1)
      (isLocallyBoundedOn_of_representsKacKreinStieltjes_neg_one_le Fodd νodd hνodd hB_odd)
      fun z hz ↦ ?_
    have hx : 0 < -z.re := neg_pos.mpr hz.2
    have hz_eq : z = ((-(-z.re) : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz.1])
    have hF_seq : ∀ N, Fodd N z = ((oddConvergentNeg (posDefAtomM s) (posDefAtomL s) (-z.re)
        (N + 1) : ℝ) : ℂ) := fun N ↦ by
      dsimp only [Fodd]
      conv_lhs => rw [hz_eq]
      rw [aeval_ofReal_div_eq, oddConvergentNeg_def]
    simp_rw [hF_seq]
    conv_rhs => rw [hz_eq]
    rw [Complex.ofReal_neg, stieltjesTransform1D_ofReal_neg_eq hx, hint_eq_inf hx, hgap_eq hx]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_oddConvergentNeg hpos hx))
  have hev_sfrac : TendstoLocallyUniformlyOn
      (fun N w ↦ (evenSFraction m l N w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)
      (stieltjesTransform1D σ) atTop TauCeti.extNonnegReals :=
    tendstoLocallyUniformlyOn_shift_nat 1 (hev_conv.congr hFev_eq)
  have hodd_sfrac : TendstoLocallyUniformlyOn
      (fun N w ↦ (oddSFraction m l N w ∞).elim 0 id)
      (stieltjesTransform1D σ) atTop TauCeti.extNonnegReals :=
    tendstoLocallyUniformlyOn_shift_nat 1 (hodd_conv.congr hFodd_eq)
  have hJ_sfrac : TendstoLocallyUniformlyOn
      (fun N w ↦ (jFraction (jAtomAOf (fun _ ↦ 1) s) (jAtomBOf (fun _ ↦ 1) s) N w ∞).elim 0 id)
      (stieltjesTransform1D σ) atTop TauCeti.extNonnegReals := by
    have hA_eq : jAtomAOf (fun _ ↦ 1) s = contractedJA (posDefAtomM s) (posDefAtomL s) :=
      funext (jAtomAOf_posDef_eq_contractedJA hs)
    have hB_eq : jAtomBOf (fun _ ↦ 1) s = contractedJB (posDefAtomM s) (posDefAtomL s) :=
      funext (jAtomBOf_posDef_eq_contractedJB hs)
    refine tendstoLocallyUniformlyOn_shift_nat 1 ?_
    refine (hev_sfrac.congr fun N w _ ↦ ?_)
    rw [hA_eq, hB_eq, jFraction_convergent_eq_evenSFraction_convergent hml N w]
  refine ⟨σ, hfin, hmom, huniq, hev_sfrac, hodd_sfrac, hJ_sfrac, ?_⟩
  rw [solvesFullMP1D_def]
  intro ℓ
  exact solvesTruncatedMP1D_stieltjesTransform1D
    (hasMomentsUpTo1D_iff.mpr fun j _ ↦ hasFullMoments1D_iff.mp hmom j)

end DeterminateCase

/-! ### 2. Entire Convergence of `W_{2N}` to `W_∞` and Resolvent Factorization -/

section EntireConvergence

private lemma differentiable_resolventMatrix_entry (m l : ℕ → Polynomial ℝ) (k : ℕ)
    (r c : Fin 2) :
    Differentiable ℂ (fun w ↦ resolventMatrix m l k w r c) := by
  have hpoly : ∀ P : ℝ[X], Differentiable ℂ (fun w : ℂ ↦ Polynomial.aeval w P) := fun P ↦ by
    simp_rw [Polynomial.aeval_eq_sum_range, Algebra.smul_def, Complex.coe_algebraMap]
    fun_prop
  induction k generalizing r c with
  | zero =>
    simp_rw [resolventMatrix_zero]
    fun_prop
  | succ k ih =>
    have hstep : ∀ w, resolventMatrix m l (k + 1) w =
        if k % 2 = 0 then resolventMatrix m l k w * stepMatrixM (m (k / 2 + 1)) w
        else resolventMatrix m l k w * stepMatrixL (l (k / 2 + 1)) w := fun w ↦ by
      rw [resolventMatrix_def]
    simp_rw [hstep]
    split_ifs
    · have hm_eq : ∀ r c : Fin 2, (fun w ↦ (resolventMatrix m l k w *
          stepMatrixM (m (k / 2 + 1)) w) r c) =
          fun w ↦ resolventMatrix m l k w r 0 *
              stepMatrixM (m (k / 2 + 1)) w 0 c +
            resolventMatrix m l k w r 1 *
              stepMatrixM (m (k / 2 + 1)) w 1 c := fun r c ↦ by
        ext w; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hm_eq r c]
      refine ((ih r 0).mul ?_).add ((ih r 1).mul ?_)
      · fin_cases c <;> (simp_rw [stepMatrixM_def]; dsimp; exact differentiable_const _)
      · fin_cases c
        · simp_rw [stepMatrixM_def]; dsimp
          exact (show Differentiable ℂ (fun w : ℂ ↦ -w) from differentiable_neg).mul (hpoly _)
        · simp_rw [stepMatrixM_def]; dsimp; exact differentiable_const _
    · have hl_eq : ∀ r c : Fin 2, (fun w ↦ (resolventMatrix m l k w *
          stepMatrixL (l (k / 2 + 1)) w) r c) =
          fun w ↦ resolventMatrix m l k w r 0 *
              stepMatrixL (l (k / 2 + 1)) w 0 c +
            resolventMatrix m l k w r 1 *
              stepMatrixL (l (k / 2 + 1)) w 1 c := fun r c ↦ by
        ext w; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hl_eq r c]
      refine ((ih r 0).mul ?_).add ((ih r 1).mul ?_)
      · fin_cases c
        · simp_rw [stepMatrixL_def]; dsimp; exact differentiable_const _
        · simp_rw [stepMatrixL_def]; dsimp; exact hpoly _
      · fin_cases c <;> (simp_rw [stepMatrixL_def]; dsimp; exact differentiable_const _)

private lemma resolventMatrix_const_conj {mConst lConst : ℕ → ℝ} (k : ℕ) (w : ℂ) (r c : Fin 2) :
    resolventMatrix (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j))
        k (conj w) r c =
      conj (resolventMatrix (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j))
        k w r c) := by
  let m := fun j ↦ Polynomial.C (mConst j)
  let l := fun j ↦ Polynomial.C (lConst j)
  change resolventMatrix m l k (conj w) r c = conj (resolventMatrix m l k w r c)
  induction k generalizing r c with
  | zero => simp only [resolventMatrix_zero]; fin_cases r <;> fin_cases c <;> simp
  | succ k ih =>
    have hstep : ∀ z, resolventMatrix m l (k + 1) z =
        if k % 2 = 0 then resolventMatrix m l k z * stepMatrixM (m (k / 2 + 1)) z
        else resolventMatrix m l k z * stepMatrixL (l (k / 2 + 1)) z := fun z ↦ by
      rw [resolventMatrix_def]
    rw [hstep (conj w), hstep w]
    split_ifs
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, ih]
      fin_cases c
      · simp [m]
      · simp [m]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, ih]
      fin_cases c
      · simp [l]
      · simp [l]

/-- Entire locally uniform convergence of `resolventMatrix ... (2 * N)` to
`resolventMatrixInf` on `Set.univ`, differentiability of all entries of `resolventMatrixInf`, and
conjugation symmetry. -/
theorem resolventMatrixInf_differentiable_and_tendstoLocallyUniformly {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) :
    let m := fun j ↦ Polynomial.C (mConst j)
    let l := fun j ↦ Polynomial.C (lConst j)
    (∀ r c : Fin 2, Differentiable ℂ (fun w ↦ resolventMatrixInf mConst lConst w r c)) ∧
      (∀ r c : Fin 2, TendstoLocallyUniformlyOn
        (fun N w ↦ resolventMatrix m l (2 * N) w r c)
        (fun w ↦ resolventMatrixInf mConst lConst w r c) atTop Set.univ) ∧
      (∀ (w : ℂ) (r c : Fin 2),
        resolventMatrixInf mConst lConst (conj w) r c =
          conj (resolventMatrixInf mConst lConst w r c)) := by
  intro m l
  have hconv : ∀ r c : Fin 2, TendstoLocallyUniformlyOn
      (fun N w ↦ resolventMatrix m l (2 * N) w r c)
      (fun w ↦ resolventMatrixInf mConst lConst w r c) atTop Set.univ := by
    intro r c
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    rcases K.eq_empty_or_nonempty with rfl | _
    · simp [tendstoUniformlyOn_empty]
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    set R : ℝ := max R₀ 0
    have hR : 0 ≤ R := le_max_right _ _
    have hK_le : ∀ w ∈ K, ‖w‖ ≤ R := fun w hw ↦ (hR₀ w hw).trans (le_max_left _ _)
    have hrad := summable_resolventStepRadius hnonneg hm_sum hl_sum hR
    let C : ℝ := 2 * Real.exp (2 * ∑' j, resolventStepRadius mConst lConst R (j + 1))
    let term : ℕ → ℝ := fun k ↦ C * resolventStepRadius mConst lConst R (k + 1)
    have hterm_sum : Summable term := hrad.mul_left C
    have htend_tail :
        Tendsto (fun M ↦ ∑' k, term k - ∑ k ∈ Finset.range M, term k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' k, term k)).sub hterm_sum.hasSum.tendsto_sum_nat
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp htend_tail).2 ε hε] with M hM w hw
    have hdiff_le : ∀ N, M ≤ N →
        ‖resolventMatrix m l (2 * N) w r c - resolventMatrix m l (2 * M) w r c‖ ≤
          ∑' k, term k - ∑ k ∈ Finset.range M, term k := fun N hMN ↦ by
      have hsub_sum : resolventMatrix m l (2 * N) w r c - resolventMatrix m l (2 * M) w r c =
          ∑ k ∈ Finset.Ico M N,
            (resolventMatrix m l (2 * (k + 1)) w r c - resolventMatrix m l (2 * k) w r c) := by
        rw [Finset.sum_Ico_eq_sub
          (fun k ↦ resolventMatrix m l (2 * (k + 1)) w r c - resolventMatrix m l (2 * k) w r c) hMN,
          Finset.sum_range_sub (fun k ↦ resolventMatrix m l (2 * k) w r c),
          Finset.sum_range_sub (fun k ↦ resolventMatrix m l (2 * k) w r c)]
        ring
      calc
        ‖resolventMatrix m l (2 * N) w r c - resolventMatrix m l (2 * M) w r c‖ ≤
            ∑ k ∈ Finset.Ico M N,
              ‖resolventMatrix m l (2 * (k + 1)) w r c - resolventMatrix m l (2 * k) w r c‖ := by
          rw [hsub_sum]; exact norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico M N, term k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle := norm_resolventMatrix_even_sub_le_exp hnonneg hm_sum hl_sum hR
            (hK_le w hw) k r c
          dsimp only [term, C]
          linarith
        _ = ∑ k ∈ Finset.range N, term k - ∑ k ∈ Finset.range M, term k :=
          Finset.sum_Ico_eq_sub term hMN
        _ ≤ ∑' k, term k - ∑ k ∈ Finset.range M, term k := by
          gcongr
          exact hterm_sum.sum_le_tsum (Finset.range N) fun k _ ↦
            mul_nonneg (by positivity) (resolventStepRadius_nonneg hnonneg hR (by omega))
    have htend_norm : Tendsto (fun N ↦
        ‖resolventMatrix m l (2 * N) w r c - resolventMatrix m l (2 * M) w r c‖)
        atTop (𝓝 ‖resolventMatrixInf mConst lConst w r c - resolventMatrix m l (2 * M) w r c‖) := by
      have hW := tendsto_resolventMatrix_even_inf hnonneg hm_sum hl_sum w
      have hentry : Tendsto (fun N ↦ resolventMatrix m l (2 * N) w r c) atTop
          (𝓝 (resolventMatrixInf mConst lConst w r c)) :=
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW r)) c
      exact (hentry.sub tendsto_const_nhds).norm
    have hlim_le : ‖resolventMatrixInf mConst lConst w r c - resolventMatrix m l (2 * M) w r c‖ ≤
        ∑' k, term k - ∑ k ∈ Finset.range M, term k :=
      le_of_tendsto htend_norm (eventually_atTop.mpr ⟨M, hdiff_le⟩)
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hlim_le hM
  have hdiff :
      ∀ r c : Fin 2, Differentiable ℂ (fun w ↦ resolventMatrixInf mConst lConst w r c) := by
    intro r c
    rw [← differentiableOn_univ]
    exact (hconv r c).differentiableOn
      (Eventually.of_forall fun N ↦
        (differentiable_resolventMatrix_entry m l (2 * N) r c).differentiableOn)
      isOpen_univ
  have hconj : ∀ (w : ℂ) (r c : Fin 2),
      resolventMatrixInf mConst lConst (conj w) r c =
        conj (resolventMatrixInf mConst lConst w r c) := by
    intro w r c
    have h1 : Tendsto (fun N ↦ resolventMatrix m l (2 * N) (conj w) r c) atTop
        (𝓝 (resolventMatrixInf mConst lConst (conj w) r c)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
        (tendsto_resolventMatrix_even_inf hnonneg hm_sum hl_sum (conj w)) r)) c
    have h2 : Tendsto (fun N ↦ conj (resolventMatrix m l (2 * N) w r c)) atTop
        (𝓝 (conj (resolventMatrixInf mConst lConst w r c))) :=
      (Complex.continuous_conj.tendsto _).comp
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
          (tendsto_resolventMatrix_even_inf hnonneg hm_sum hl_sum w) r)) c)
    have h2' : Tendsto (fun N ↦ resolventMatrix m l (2 * N) (conj w) r c) atTop
        (𝓝 (conj (resolventMatrixInf mConst lConst w r c))) :=
      h2.congr fun N ↦ (resolventMatrix_const_conj (2 * N) w r c).symm
    exact tendsto_nhds_unique h1 h2'
  exact ⟨hdiff, hconv, hconj⟩

/-- Block factorization `W_{2(M+k)} = W_{2M} * W^{(M)}_{2k}` of even resolvent matrices. -/
theorem resolventMatrix_even_add (m l : ℕ → Polynomial ℝ) (M k : ℕ) (w : ℂ) :
    resolventMatrix m l (2 * (M + k)) w =
      resolventMatrix m l (2 * M) w *
        resolventMatrix (fun j ↦ m (M + j)) (fun j ↦ l (M + j)) (2 * k) w := by
  induction M generalizing m l with
  | zero => simp [resolventMatrix_zero]
  | succ M ih =>
    rw [show M + 1 + k = (M + k) + 1 by omega, resolventMatrix_even_succ_shift,
      resolventMatrix_even_succ_shift, ih (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1))]
    have hm_eq : (fun j ↦ m (M + j + 1)) = fun j ↦ m (M + 1 + j) :=
      funext fun j ↦ congrArg m (by omega)
    have hl_eq : (fun j ↦ l (M + j + 1)) = fun j ↦ l (M + 1 + j) :=
      funext fun j ↦ congrArg l (by omega)
    rw [hm_eq, hl_eq]
    simp only [Matrix.mul_assoc]

/-- Real boundary parameter shift: `mobiusAct (W_{2N}(m, l) w) ↑c` equals
`mobiusAct (W_{2N}(m, l') w) ↑0` where `l' N = l N + c` (`1 ≤ N`). -/
theorem mobiusAct_resolventMatrix_even_ofReal_add {mConst lConst : ℕ → ℝ}
    {N : ℕ} (hN : 1 ≤ N) (w : ℂ) (c : ℝ) :
    let l' : ℕ → Polynomial ℝ := fun j ↦ Polynomial.C (if j = N then lConst N + c else lConst j)
    let m := fun j ↦ Polynomial.C (mConst j)
    let l := fun j ↦ Polynomial.C (lConst j)
    mobiusAct (resolventMatrix m l (2 * N) w) ((c : ℂ) : OnePoint ℂ) =
      mobiusAct (resolventMatrix m l' (2 * N) w) ((0 : ℂ) : OnePoint ℂ) ∧
    resolventMatrix m l' (2 * N) w =
      resolventMatrix m l (2 * N) w * stepMatrixL (Polynomial.C c) w := by
  intro l' m l
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have heq_odd : resolventMatrix m l (2 * k + 1) w = resolventMatrix m l' (2 * k + 1) w := by
    have hsub : ∀ j ≤ 2 * k + 1, resolventMatrix m l j w = resolventMatrix m l' j w := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [resolventMatrix_def m l (j + 1) w, resolventMatrix_def m l' (j + 1) w]
        dsimp only
        rw [ihj (by omega)]
        split_ifs
        · rfl
        · have hj_ne : j / 2 ≠ k := by omega
          simp [l', l, hj_ne]
    exact hsub (2 * k + 1) le_rfl
  have hmat : resolventMatrix m l' (2 * (k + 1)) w =
      resolventMatrix m l (2 * (k + 1)) w * stepMatrixL (Polynomial.C c) w := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, resolventMatrix_two_mul_add_two,
      resolventMatrix_two_mul_add_two, ← heq_odd, Matrix.mul_assoc]
    congr 1
    ext r c'
    fin_cases r <;> fin_cases c' <;>
      simp [stepMatrixL_def, Matrix.mul_apply, Fin.sum_univ_two, l', l]; ring
  refine ⟨?_, hmat⟩
  rw [hmat, mobiusAct_mul (by simp), mobiusAct_stepMatrixL]
  simp

/-- Nonvanishing of the Möbius denominator of `resolventMatrixInf mConst lConst w` at any
constant boundary parameter `τ ∈ [0, ∞) ∪ {∞}` for `w ∈ TauCeti.extNonnegReals`. -/
theorem resolventMatrixInf_den_ne_zero_of_mem_extNonnegReals {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1)))
    {τ : OnePoint ℂ} (hτ : τ = (∞ : OnePoint ℂ) ∨ ∃ c : ℝ, 0 ≤ c ∧ τ = ((c : ℂ) : OnePoint ℂ))
    {w : ℂ} (hw : w ∈ TauCeti.extNonnegReals) :
    let WInf := resolventMatrixInf mConst lConst w
    τ.elim (WInf 1 0) (fun z ↦ WInf 1 0 * z + WInf 1 1) ≠ 0 := by
  intro WInf
  have hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j := fun j hj ↦
    ⟨(hpos j hj).1.le, (hpos j hj).2.le⟩
  let m := fun j ↦ Polynomial.C (mConst j)
  let l := fun j ↦ Polynomial.C (lConst j)
  have check_uhp : ∀ {u : ℂ}, 0 < u.im →
      τ.elim (resolventMatrixInf mConst lConst u 1 0)
        (fun z ↦ resolventMatrixInf mConst lConst u 1 0 * z +
          resolventMatrixInf mConst lConst u 1 1) ≠ 0 := by
    intro u hu hden0
    let WInf_u := resolventMatrixInf mConst lConst u
    have hdet_u := det_resolventMatrixInf hnonneg hm_sum hl_sum u
    have hmob_inf : mobiusAct WInf_u τ = (∞ : OnePoint ℂ) := by
      rcases hτ with rfl | ⟨c, _, rfl⟩
      · exact mobiusAct_infty_of_eq_zero hden0
      · exact mobiusAct_coe_of_eq_zero hden0
    have htend_inf : Tendsto (fun N ↦ mobiusAct (resolventMatrix m l (2 * N) u) τ)
        atTop (𝓝 (∞ : OnePoint ℂ)) := by
      rw [← hmob_inf]
      exact tendsto_mobiusAct_of_tendsto_det_ne_zero
        (tendsto_resolventMatrix_even_inf hnonneg hm_sum hl_sum u)
        (by rw [hdet_u]; exact one_ne_zero) τ
    let R : ℝ := (mConst 1 * u.im)⁻¹
    let K : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 R
    have hK_closed : IsClosed K :=
      ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed
    have hU_open : IsOpen Kᶜ := hK_closed.isOpen_compl
    have hinf_mem : (∞ : OnePoint ℂ) ∈ Kᶜ := by
      rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_inf (hU_open.mem_nhds hinf_mem))
    let N : ℕ := max N₀ 2
    have hu_closed : InClosedUHPOrInfty τ := by
      rcases hτ with rfl | ⟨c, _, rfl⟩
      · exact inClosedUHPOrInfty_infty
      · exact (inClosedUHPOrInfty_coe_iff (c : ℂ)).mpr (by simp)
    obtain ⟨ζ, hζ_eq, _, hζ_norm⟩ :=
      resolventMatrix_const_maps_to_openUHP_disc_of_three_le hpos hu (by omega : 3 ≤ 2 * N)
        hu_closed
    have hmem_K : mobiusAct (resolventMatrix m l (2 * N) u) τ ∈ K :=
      ⟨ζ, mem_closedBall_zero_iff.mpr hζ_norm, hζ_eq.symm⟩
    exact hN₀ N (le_max_left _ _) hmem_K
  rcases TauCeti.mem_extNonnegReals_iff.mp hw with hre | him
  · by_cases him0 : w.im = 0
    · have hx : 0 < -w.re := neg_pos.mpr hre
      have hw_eq : w = ((-(-w.re) : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him0])
      have hW_ge : (-w.re * mConst 1 : ℝ) ≤ (WInf 1 0).re ∧ (1 : ℝ) ≤ (WInf 1 1).re := by
        have hW_tend := tendsto_resolventMatrix_even_inf hnonneg hm_sum hl_sum w
        have h10 : Tendsto (fun N ↦ (resolventMatrix m l (2 * N) w 1 0).re) atTop
            (𝓝 (WInf 1 0).re) :=
          (Complex.continuous_re.tendsto _).comp
            ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW_tend 1)) 0)
        have h11 : Tendsto (fun N ↦ (resolventMatrix m l (2 * N) w 1 1).re) atTop
            (𝓝 (WInf 1 1).re) :=
          (Complex.continuous_re.tendsto _).comp
            ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW_tend 1)) 1)
        have haeval : ∀ (R : ℝ[X]) (y : ℝ),
            Polynomial.aeval (y : ℂ) R = ((R.eval y : ℝ) : ℂ) := fun R y ↦ by
          simpa [Polynomial.aeval_def] using Polynomial.aeval_algHom_apply Complex.ofRealAm y R
        refine ⟨?_, ?_⟩
        · have hbd : ∀ N ≥ 1, (-w.re) * mConst 1 ≤
              (resolventMatrix m l (2 * N) w 1 0).re := fun N hN ↦ by
            rw [resolventMatrix_even m l hN w]
            simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
              Matrix.cons_val_fin_one]
            conv_rhs => rw [hw_eq, haeval, Complex.ofReal_re]
            have hge : (-w.re) * ∑ r ∈ Finset.Icc 1 N, mConst r ≤
                (stieltjesPPlus m l (2 * N - 1)).eval (-(-w.re)) :=
              stieltjesPPlus_odd_eval_neg_ge hpos hx hN
            have hm1_le : mConst 1 ≤ ∑ r ∈ Finset.Icc 1 N, mConst r :=
              Finset.single_le_sum (fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).1.le)
                (by simp [hN])
            have hmul : (-w.re) * mConst 1 ≤ (-w.re) * ∑ r ∈ Finset.Icc 1 N, mConst r :=
              mul_le_mul_of_nonneg_left hm1_le hx.le
            exact hmul.trans hge
          exact ge_of_tendsto h10 (eventually_atTop.mpr ⟨1, hbd⟩)
        · have hbd : ∀ N ≥ 1, (1 : ℝ) ≤ (resolventMatrix m l (2 * N) w 1 1).re := fun N hN ↦ by
            rw [resolventMatrix_even m l hN w]
            simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            conv_rhs => rw [hw_eq, haeval, Complex.ofReal_re]
            have hge : 1 + (-w.re) * mConst 1 * ∑ r ∈ Finset.Icc 1 N, lConst r ≤
                (stieltjesPPlus m l (2 * N)).eval (-(-w.re)) :=
              stieltjesPPlus_even_eval_neg_ge hpos hx hN
            have hsum_nn : 0 ≤ (-w.re) * mConst 1 * ∑ r ∈ Finset.Icc 1 N, lConst r :=
              mul_nonneg (mul_nonneg hx.le (hpos 1 le_rfl).1.le)
                (Finset.sum_nonneg fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).2.le)
            linarith
          exact ge_of_tendsto h11 (eventually_atTop.mpr ⟨1, hbd⟩)
      rcases hτ with rfl | ⟨c, hc, rfl⟩
      · intro h0
        have hre0 := congrArg Complex.re h0
        simp only [OnePoint.elim_infty, Complex.zero_re] at hre0
        have hpos_x : 0 < (-w.re) * mConst 1 := mul_pos hx (hpos 1 le_rfl).1
        linarith [hW_ge.1]
      · intro h0
        have hre0 := congrArg Complex.re h0
        simp only [OnePoint.elim_some, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre0
        have hmul_nn : 0 ≤ (WInf 1 0).re * c :=
          mul_nonneg ((mul_pos hx (hpos 1 le_rfl).1).le.trans hW_ge.1) hc
        linarith [hW_ge.2]
    · rcases lt_or_gt_of_ne him0 with hneg | hpos_im
      · have hcw : 0 < (conj w).im := by simp [hneg]
        have hconj_eq := (resolventMatrixInf_differentiable_and_tendstoLocallyUniformly hnonneg
          hm_sum hl_sum).2.2 w
        have hne := check_uhp hcw
        rcases hτ with rfl | ⟨c, _, rfl⟩
        · simp only [OnePoint.elim_infty] at hne ⊢
          rw [hconj_eq 1 0, map_ne_zero] at hne
          exact hne
        · simp only [OnePoint.elim_some] at hne ⊢
          have hconj_den : resolventMatrixInf mConst lConst (conj w) 1 0 * (c : ℂ) +
              resolventMatrixInf mConst lConst (conj w) 1 1 =
              conj (WInf 1 0 * (c : ℂ) + WInf 1 1) := by
            rw [hconj_eq 1 0, hconj_eq 1 1, map_add, map_mul, Complex.conj_ofReal]
          rw [hconj_den, map_ne_zero] at hne
          exact hne
      · exact check_uhp hpos_im
  · rcases lt_or_gt_of_ne him with hneg | hpos_im
    · have hcw : 0 < (conj w).im := by simp [hneg]
      have hconj_eq := (resolventMatrixInf_differentiable_and_tendstoLocallyUniformly hnonneg
        hm_sum hl_sum).2.2 w
      have hne := check_uhp hcw
      rcases hτ with rfl | ⟨c, _, rfl⟩
      · simp only [OnePoint.elim_infty] at hne ⊢
        rw [hconj_eq 1 0, map_ne_zero] at hne
        exact hne
      · simp only [OnePoint.elim_some] at hne ⊢
        have hconj_den : resolventMatrixInf mConst lConst (conj w) 1 0 * (c : ℂ) +
            resolventMatrixInf mConst lConst (conj w) 1 1 =
            conj (WInf 1 0 * (c : ℂ) + WInf 1 1) := by
          rw [hconj_eq 1 0, hconj_eq 1 1, map_add, map_mul, Complex.conj_ofReal]
        rw [hconj_den, map_ne_zero] at hne
        exact hne
    · exact check_uhp hpos_im

end EntireConvergence

end Papers.arxiv_2501_05853

end
end
