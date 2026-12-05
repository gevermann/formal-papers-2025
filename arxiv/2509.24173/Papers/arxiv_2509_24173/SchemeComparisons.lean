module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24173.Achievability
public import Papers.arxiv_2509_24173.BlockDesignDefs
public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.ExtremalULDP
public import Papers.arxiv_2509_24173.SaddleClosedForm
public import Papers.arxiv_2509_24173.SaddlePointOpt
public import Papers.arxiv_2509_24173.UBDDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Scheme Comparisons: uRR Equivalence, Regime Thresholds, Remark 8, and uSS Suboptimality

Formalizes the scheme-comparison results of `arXiv:2509.24173v1` under standard Lean axioms:

## Main declarations & source correspondence

- **Section VI-C (`cor:uBDk2optimal`, `cor:comm_eff_uBD`, ll. 876, 891, 904)**: `uRRMech`,
  `uRREstimator1`, `uRREstimator`, `uRROutEmbed`, `uRRMech_eq_uBDMech_completeBD_one`,
  `isMechanism_uRRMech`, `isULDPMechanism_uRRMech`, `uRREstimator1_eq_simpleUBDEstimator1`,
  `isUnbiasedEstimator1_uRREstimator1`, `mseAt_uRR_eq_simpleUBD_one`,
  `worstCaseMSE_uRR_eq_simpleUBD_one`, `asymptoticError_uRR_eq_simpleUBD_one`,
  `mechCommCost_uRRMech`.
- **Section VI-C (`eq:epsLowDef`, `eq:epsHighDef`, ll. 907–914)**: `epsLow`, `epsHigh`,
  `epsLow_eq_bdThreshold_one`, `epsLow_le_epsHigh`.
- **Appendix F, Remark 8 (`rmk:freq2DistEst`, ll. 1556–1594)**: `expect_empiricalFreq`,
  `rmk_freq2DistEst`.
- **Appendix F (`app:compBwuSS`, ll. 1516–1554)**: `uSSL1`, `uSSL2`, `uSSL2Repaired`, `uSSL3`,
  `uSSMSEAt`, `uSSRepairedMSEAt`, `uSSMSEAt_distPAlpha_one_eq_bdError`,
  `not_uSSMSEAt_diff_eq_two_mul`, `uSSRepairedMSEAt_distPAlpha_one_sub_bdError`,
  `uSSMSEAt_distPAlpha_sub_bdError`, `bdError_lt_sSup_uSSMSEAt`,
  `bdError_lt_sSup_uSSRepairedMSEAt`.

## Formalization Notes

In Appendix F (`\label{app:compBwuSS}`, `arXiv:2509.24173v1`, lines 1526, 1542–1543):

- Line 1526 prints the leading numerator term of $L_2(k)$ as $k(1 - k)(e^\epsilon - 1)$ instead of
  $k(k - 1)(e^\epsilon - 1)$. Under the literal $L_2(k)$, evaluation at $P^{(1)}$ equals
  $R^{\mathrm{BD}}(v, k, \epsilon)$ identically (`uSSMSEAt_distPAlpha_one_eq_bdError`), disproving
  the gap $2(k - 1)/(v - k)$ at lines 1542–1543 for all $2 \le k < v$
  (`not_uSSMSEAt_diff_eq_two_mul`).
- Replacing $k(1 - k)$ by $k(k - 1)$ (`uSSL2Repaired`) restores the exact gap
  (`uSSRepairedMSEAt_distPAlpha_one_sub_bdError`) and strict suboptimality
  (`bdError_lt_sSup_uSSRepairedMSEAt`). Strict suboptimality above $R^{\mathrm{BD}}$ also holds
  under the literal $L_2(k)$ by perturbing $P^{(1)}$ to $P^{(1 - d)}$
  (`uSSMSEAt_distPAlpha_sub_bdError`, `bdError_lt_sSup_uSSMSEAt`).
-/

public section

open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2509_24173

/-! ### Section 1: Utility-Optimized Randomized Response (`uRR`) and Simple uBD Equivalence -/

/-- Utility-optimized randomized response (`uRR`, Murakami et al. 2019) transition kernel on
`Fin w` with `v` sensitive inputs and privacy parameter $\epsilon$. -/
noncomputable def uRRMech (w v : ℕ) (ε : ℝ) (x y : Fin w) : ℝ :=
  if x.1 < v then
    if y = x then Real.exp ε / (Real.exp ε + (v : ℝ) - 1)
    else if y.1 < v then 1 / (Real.exp ε + (v : ℝ) - 1) else 0
  else
    if y.1 < v then 1 / (Real.exp ε + (v : ℝ) - 1)
    else if y = x then (Real.exp ε - 1) / (Real.exp ε + (v : ℝ) - 1) else 0

/-- Definitional unfolding of `uRRMech`. -/
lemma uRRMech_def (w v : ℕ) (ε : ℝ) :
    uRRMech w v ε = fun x y ↦
      if x.1 < v then
        if y = x then Real.exp ε / (Real.exp ε + (v : ℝ) - 1)
        else if y.1 < v then 1 / (Real.exp ε + (v : ℝ) - 1) else 0
      else
        if y.1 < v then 1 / (Real.exp ε + (v : ℝ) - 1)
        else if y = x then (Real.exp ε - 1) / (Real.exp ε + (v : ℝ) - 1) else 0 := by rfl

/-- Pointwise evaluation of `uRRMech`. -/
@[simp, grind =]
lemma uRRMech_apply (w v : ℕ) (ε : ℝ) (x y : Fin w) :
    uRRMech w v ε x y =
      if x.1 < v then
        if y = x then Real.exp ε / (Real.exp ε + (v : ℝ) - 1)
        else if y.1 < v then 1 / (Real.exp ε + (v : ℝ) - 1) else 0
      else
        if y.1 < v then 1 / (Real.exp ε + (v : ℝ) - 1)
        else if y = x then (Real.exp ε - 1) / (Real.exp ε + (v : ℝ) - 1) else 0 := by rfl

/-- One-sample unbiased estimator associated with `uRRMech`. -/
noncomputable def uRREstimator1 (w v : ℕ) (ε : ℝ) (y x : Fin w) : ℝ :=
  if x.1 < v then
    if y = x then 1 + ((v : ℝ) - 1) / (Real.exp ε - 1) else -(1 / (Real.exp ε - 1))
  else
    if y = x then (Real.exp ε + (v : ℝ) - 1) / (Real.exp ε - 1) else 0

/-- Definitional unfolding of `uRREstimator1`. -/
lemma uRREstimator1_def (w v : ℕ) (ε : ℝ) :
    uRREstimator1 w v ε = fun y x ↦
      if x.1 < v then
        if y = x then 1 + ((v : ℝ) - 1) / (Real.exp ε - 1) else -(1 / (Real.exp ε - 1))
      else
        if y = x then (Real.exp ε + (v : ℝ) - 1) / (Real.exp ε - 1) else 0 := by rfl

/-- Pointwise evaluation of `uRREstimator1`. -/
@[simp, grind =]
lemma uRREstimator1_apply (w v : ℕ) (ε : ℝ) (y x : Fin w) :
    uRREstimator1 w v ε y x =
      if x.1 < v then
        if y = x then 1 + ((v : ℝ) - 1) / (Real.exp ε - 1) else -(1 / (Real.exp ε - 1))
      else
        if y = x then (Real.exp ε + (v : ℝ) - 1) / (Real.exp ε - 1) else 0 := by rfl

/-- $n$-sample empirical-average estimator for `uRR`. -/
noncomputable def uRREstimator (w v : ℕ) (ε : ℝ) (n : ℕ) : (Fin n → Fin w) → Fin w → ℝ :=
  empAvgEstimator (uRREstimator1 w v ε) n

/-- Definitional unfolding of `uRREstimator`. -/
lemma uRREstimator_def (w v : ℕ) (ε : ℝ) (n : ℕ) :
    uRREstimator w v ε n = empAvgEstimator (uRREstimator1 w v ε) n := by rfl

/-- Pointwise evaluation of `uRREstimator`. -/
@[simp, grind =]
lemma uRREstimator_apply (w v : ℕ) (ε : ℝ) (n : ℕ) (yn : Fin n → Fin w) (x : Fin w) :
    uRREstimator w v ε n yn x = empAvgEstimator (uRREstimator1 w v ε) n yn x := by rfl

/-- Canonical embedding of the `uRR` output alphabet `Fin w` into `ExtremalOut w v`, sending
sensitive outputs to singletons and non-sensitive outputs to invertible outputs. -/
def uRROutEmbed {w v : ℕ} (y : Fin w) : ExtremalOut w v :=
  if h : y.1 < v then Sum.inl ⟨{⟨y.1, h⟩}, Finset.singleton_nonempty _⟩
  else Sum.inr ⟨y, Nat.not_lt.mp h⟩

/-- Definitional unfolding of `uRROutEmbed`. -/
lemma uRROutEmbed_def {w v : ℕ} (y : Fin w) :
    uRROutEmbed (v := v) y =
      if h : y.1 < v then Sum.inl ⟨{⟨y.1, h⟩}, Finset.singleton_nonempty _⟩
      else Sum.inr ⟨y, Nat.not_lt.mp h⟩ := by rfl

/-- `uRROutEmbed` is injective. -/
lemma uRROutEmbed_injective {w v : ℕ} : Function.Injective (@uRROutEmbed w v) := by
  intro y₁ y₂ h
  by_cases h₁ : y₁.1 < v <;> by_cases h₂ : y₂.1 < v <;>
    simp only [uRROutEmbed_def, h₁, h₂, ↓reduceDIte] at h
  · have hsub : ({⟨y₁.1, h₁⟩} : Finset (Fin v)) = {⟨y₂.1, h₂⟩} :=
      Subtype.ext_iff.mp (Sum.inl.inj h)
    have heq : (⟨y₁.1, h₁⟩ : Fin v) = ⟨y₂.1, h₂⟩ := Finset.singleton_injective hsub
    exact Fin.ext (congrArg (fun z : Fin v ↦ z.1) heq)
  · cases h
  · cases h
  · exact Subtype.ext_iff.mp (Sum.inr.inj h)

private lemma uBDMech_completeBD_one_eq_zero_of_notMem_range {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w)
    (ε : ℝ) (x : Fin w) {yOut : ExtremalOut w v}
    (hyOut : yOut ∉ Set.range (@uRROutEmbed w v)) :
    uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
      (fun j ↦ completeBDBlocks v (j.1 + 1))
      (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩) x yOut = 0 := by
  cases yOut with
  | inr x₀ =>
    exfalso; apply hyOut
    exact ⟨x₀.1, by simp [uRROutEmbed_def, Nat.not_lt.mpr x₀.2]⟩
  | inl yp =>
    have hne : protOutLayerIdx yp ≠ ⟨0, hv⟩ := by
      intro heq; apply hyOut
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by simpa using protOutLayerIdx_eq_iff.mp heq)
      refine ⟨⟨a.1, lt_of_lt_of_le a.2 hvw⟩, ?_⟩
      simp only [uRROutEmbed_def, a.2, ↓reduceDIte]; congr 1; exact Subtype.ext ha.symm
    have hγ0 : uBDGamma v (fun j ↦ completeBlockDesign v (j.1 + 1))
        (fun j ↦ completeBDBlocks v (j.1 + 1))
        (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩) yp = 0 := by
      rw [uBDGamma_apply]; split_ifs <;> simp [simplexPointMass_apply, hne]
    rw [uBDMech_apply_inl, hγ0]; split_ifs <;> simp

private lemma sum_extremalOut_eq_sum_uRROutEmbed {w v : ℕ} (f : ExtremalOut w v → ℝ)
    (hf : ∀ yOut, yOut ∉ Set.range (@uRROutEmbed w v) → f yOut = 0) :
    ∑ yOut : ExtremalOut w v, f yOut = ∑ y : Fin w, f (uRROutEmbed y) := by
  classical
  have hsub : (Finset.univ : Finset (Fin w)).image (@uRROutEmbed w v) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_image (fun _ _ _ _ h ↦ uRROutEmbed_injective h)
  · intro yOut _ hnot
    exact hf yOut fun ⟨y, hy⟩ ↦ hnot (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩)

/-- Exact transition-kernel equivalence between `uRRMech` and the `(w, v, ε, 1)`-simple uBD
mechanism built from `completeBlockDesign v 1` (`main.tex` line 876). -/
theorem uRRMech_eq_uBDMech_completeBD_one {w v : ℕ} (hv : 1 ≤ v) (ε : ℝ) (x y : Fin w) :
    uRRMech w v ε x y =
      uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
        (fun j ↦ completeBDBlocks v (j.1 + 1))
        (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩) x (uRROutEmbed y) := by
  let E := fun j : Fin v ↦ completeBlockDesign v (j.1 + 1)
  let b := fun j : Fin v ↦ completeBDBlocks v (j.1 + 1)
  let r := fun j : Fin v ↦ completeBDRep v (j.1 + 1)
  let t := simplexPointMass v ⟨0, hv⟩
  by_cases hy : y.1 < v
  · let yp : ProtOut v := ⟨{⟨y.1, hy⟩}, Finset.singleton_nonempty _⟩
    have hembed : uRROutEmbed (v := v) y = Sum.inl yp := by simp [uRROutEmbed_def, hy, yp]
    have hidx : protOutLayerIdx yp = ⟨0, hv⟩ := by rw [protOutLayerIdx_eq_iff]; simp [yp]
    have hmem : yp.1 ∈ E (protOutLayerIdx yp) := by
      rw [hidx]; simp [E, completeBlockDesign_def, Finset.mem_powersetCard, yp]
    have hγ : uBDGamma v E b r ε t yp = 1 / (Real.exp ε + (v : ℝ) - 1) := by
      rw [uBDGamma_apply]; simp only [hmem, ↓reduceIte]
      simp only [hidx, t, simplexPointMass_apply, ↓reduceIte, r, b, completeBDRep_def,
        completeBDBlocks_def, Nat.zero_add, Nat.sub_self, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one]
      congr 1; ring
    rw [hembed, uBDMech_apply_inl, hγ, uRRMech_apply]
    by_cases hx : x.1 < v
    · simp only [hx, ↓reduceDIte, ↓reduceIte, hy]
      have hmem_iff : (⟨x.1, hx⟩ : Fin v) ∈ yp.1 ↔ y = x := by simp [yp, Fin.ext_iff, eq_comm]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, hmem_iff.mpr hyx]; ring
      · have hnot_x : (⟨x.1, hx⟩ : Fin v) ∉ yp.1 := fun h ↦ hyx (hmem_iff.mp h)
        simp only [hyx, ↓reduceIte, hnot_x]
    · simp only [hx, ↓reduceDIte, ↓reduceIte, hy]
  · have hembed : uRROutEmbed (v := v) y = Sum.inr ⟨y, Nat.not_lt.mp hy⟩ := by
      simp [uRROutEmbed_def, hy]
    have hinv : 1 - ∑ y' : ProtOut v, uBDGamma v E b r ε t y' =
        (Real.exp ε - 1) / (Real.exp ε + (v : ℝ) - 1) := by
      rw [one_sub_sum_uBDGamma_eq ε (simplexPointMass_mem_stdSimplex v ⟨0, hv⟩)
        (isUBDFamily_completeBlockDesign v t)]
      have hsum : ∑ j : Fin v, t j * ((j.1 + 1 : ℝ) * (Real.exp ε - 1)) /
          ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ)) =
          ∑ j : Fin v, t j * (((j.1 + 1 : ℝ) * (Real.exp ε - 1)) /
            ((j.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (j.1 + 1 : ℝ))) :=
        Finset.sum_congr rfl fun j _ ↦ mul_div_assoc _ _ _
      rw [hsum, sum_simplexPointMass_mul ⟨0, hv⟩]
      simp only [Nat.cast_zero, zero_add, one_mul]
    rw [hembed, uBDMech_apply_inr, hinv, uRRMech_apply]
    by_cases hx : x.1 < v
    · have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
      simp [hx, hy, hxy, hxy.symm]
    · simp only [hx, hy, ↓reduceIte, eq_comm]

/-- `uRRMech w v ε` is a valid row-stochastic privacy mechanism for $1 \le v < w$ and
$\epsilon > 0$. -/
theorem isMechanism_uRRMech {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε) :
    IsMechanism (uRRMech w v ε) := by
  let Qbd := uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
    (fun j ↦ completeBDBlocks v (j.1 + 1))
    (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩)
  have hQbd : IsMechanism Qbd := isMechanism_uBDMech hv hvw hε
    (simplexPointMass_mem_stdSimplex v ⟨0, hv⟩)
    (isUBDFamily_completeBlockDesign v (simplexPointMass v ⟨0, hv⟩))
  rw [isMechanism_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [uRRMech_eq_uBDMech_completeBD_one hv ε x y]; exact hQbd.nonneg x (uRROutEmbed y)
  · calc
      ∑ y : Fin w, uRRMech w v ε x y
        = ∑ y : Fin w, Qbd x (uRROutEmbed y) :=
          Finset.sum_congr rfl fun y _ ↦ uRRMech_eq_uBDMech_completeBD_one hv ε x y
      _ = ∑ yOut : ExtremalOut w v, Qbd x yOut :=
          (sum_extremalOut_eq_sum_uRROutEmbed (fun yOut ↦ Qbd x yOut) fun yOut hyOut ↦
            uBDMech_completeBD_one_eq_zero_of_notMem_range hv hvw.le ε x hyOut).symm
      _ = 1 := hQbd.sum_eq_one x

/-- `uRRMech w v ε` is a $(v, \epsilon)$-ULDP mechanism for $1 \le v < w$ and $\epsilon > 0$. -/
theorem isULDPMechanism_uRRMech {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε) :
    IsULDPMechanism w v ε (uRRMech w v ε) := by
  have hmech := isMechanism_uRRMech hv hvw hε
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hden_pos : 0 < Real.exp ε + (v : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    linarith
  rw [isULDPMechanism_def]
  refine ⟨{y : Fin w | y.1 < v}, {y : Fin w | v ≤ y.1}, ?_⟩
  rw [isULDPMechanismWith_def]
  refine ⟨hmech, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h1 (Nat.not_lt.mpr h2)
  · ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  · intro x x' y hy
    simp only [Set.mem_ofPred_eq] at hy
    have hle1 : uRRMech w v ε x y ≤ Real.exp ε / (Real.exp ε + (v : ℝ) - 1) := by
      rw [uRRMech_apply]; simp only [hy, ↓reduceIte]
      split_ifs <;>
        (first | exact le_rfl | exact div_le_div_of_nonneg_right hexp_gt.le hden_pos.le)
    have hge1 : 1 / (Real.exp ε + (v : ℝ) - 1) ≤ uRRMech w v ε x' y := by
      rw [uRRMech_apply]; simp only [hy, ↓reduceIte]
      split_ifs <;>
        (first | exact le_rfl | exact div_le_div_of_nonneg_right hexp_gt.le hden_pos.le)
    calc uRRMech w v ε x y
        ≤ Real.exp ε / (Real.exp ε + (v : ℝ) - 1) := hle1
      _ = Real.exp ε * (1 / (Real.exp ε + (v : ℝ) - 1)) := by ring
      _ ≤ Real.exp ε * uRRMech w v ε x' y := mul_le_mul_of_nonneg_left hge1 (Real.exp_pos ε).le
  · intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    refine ⟨y, Nat.not_lt.mpr hy, ?_, ?_⟩
    · rw [uRRMech_apply]; simp only [Nat.not_lt.mpr hy, ↓reduceIte]
      exact div_pos (sub_pos.mpr hexp_gt) hden_pos
    · intro x' hx'
      rw [uRRMech_apply]
      simp only [Nat.not_lt.mpr hy, hx'.symm, ↓reduceIte, ite_self]

/-- Exact pointwise equivalence between `uRREstimator1` and `simpleUBDEstimator1` for $k = 1$
along `uRROutEmbed`. -/
theorem uRREstimator1_eq_simpleUBDEstimator1 {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 < ε)
    (y x : Fin w) :
    uRREstimator1 w v ε y x = simpleUBDEstimator1 w v 1 ε (uRROutEmbed y) x := by
  have hexp_ne : Real.exp ε - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hε))
  by_cases hy : y.1 < v
  · have hembed : uRROutEmbed (v := v) y =
        Sum.inl ⟨{⟨y.1, hy⟩}, Finset.singleton_nonempty _⟩ := by simp [uRROutEmbed_def, hy]
    rw [hembed, simpleUBDEstimator1_apply_inl, uRREstimator1_apply]
    by_cases hx : x.1 < v
    · simp only [hx, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton]
      have hmem_iff : (⟨x.1, hx⟩ : Fin v) = ⟨y.1, hy⟩ ↔ y = x := by simp [Fin.ext_iff, eq_comm]
      simp only [hmem_iff]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, Nat.cast_one, one_mul]
      · have hv1_ne : (v : ℝ) - 1 ≠ 0 := by
          have : y.1 ≠ x.1 := fun h ↦ hyx (Fin.ext h)
          have : (1 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 1 < v)
          linarith
        simp only [hyx, ↓reduceIte, Nat.cast_one]
        field_simp [hv1_ne, hexp_ne]; ring
    · have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
      simp [hx, hyx]
  · have hembed : uRROutEmbed (v := v) y = Sum.inr ⟨y, Nat.not_lt.mp hy⟩ := by
      simp [uRROutEmbed_def, hy]
    rw [hembed, simpleUBDEstimator1_apply_inr, uRREstimator1_apply]
    by_cases hx : x.1 < v
    · have hyx : y ≠ x := fun h ↦ hy (h ▸ hx)
      simp [hx, hyx]
    · simp only [hx, ↓reduceIte, Nat.cast_one, one_mul, eq_comm]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte]; congr 1; ring
      · simp [hyx]

private lemma outputMarginal_uRRMech_eq {w v : ℕ} (hv : 1 ≤ v) (ε : ℝ) (P : Fin w → ℝ)
    (y : Fin w) :
    outputMarginal (uRRMech w v ε) P y =
      outputMarginal (uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
        (fun j ↦ completeBDBlocks v (j.1 + 1))
        (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩)) P
        (uRROutEmbed y) := by
  rw [outputMarginal_def, outputMarginal_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [uRRMech_eq_uBDMech_completeBD_one hv ε x y]

/-- `uRREstimator1` is an unbiased $1$-sample estimator for `uRRMech`. -/
theorem isUnbiasedEstimator1_uRREstimator1 {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 < ε) :
    IsUnbiasedEstimator1 (uRRMech w v ε) (uRREstimator1 w v ε) := by
  let Qbd := uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
    (fun j ↦ completeBDBlocks v (j.1 + 1))
    (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩)
  have hunb_bd : IsUnbiasedEstimator1 Qbd (simpleUBDEstimator1 w v 1 ε) :=
    isUnbiasedEstimator1_simpleUBDEstimator1 hv hvw hε le_rfl hv (fun hv2 ↦ hv2) rfl
      (isUBDFamily_completeBlockDesign v (simplexPointMass v ⟨0, hv⟩))
  rw [isUnbiasedEstimator1_iff]
  intro P hP x
  calc
    ∑ y : Fin w, outputMarginal (uRRMech w v ε) P y * uRREstimator1 w v ε y x
      = ∑ y : Fin w, outputMarginal Qbd P (uRROutEmbed y) *
          simpleUBDEstimator1 w v 1 ε (uRROutEmbed y) x :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [outputMarginal_uRRMech_eq hv ε P y, uRREstimator1_eq_simpleUBDEstimator1 hv hε y x]
    _ = ∑ yOut : ExtremalOut w v, outputMarginal Qbd P yOut *
          simpleUBDEstimator1 w v 1 ε yOut x := by
        refine (sum_extremalOut_eq_sum_uRROutEmbed
          (fun yOut ↦ outputMarginal Qbd P yOut * simpleUBDEstimator1 w v 1 ε yOut x) ?_).symm
        intro yOut hyOut
        have hmarg0 : outputMarginal Qbd P yOut = 0 := by
          rw [outputMarginal_def]; refine Finset.sum_eq_zero fun x' _ ↦ ?_
          dsimp only [Qbd]
          rw [uBDMech_completeBD_one_eq_zero_of_notMem_range hv hvw.le ε x' hyOut, mul_zero]
        rw [hmarg0, zero_mul]
    _ = P x := isUnbiasedEstimator1_iff.mp hunb_bd P hP x

/-- Exact pointwise MSE equality between `uRR` and the `(w, v, ε, 1)`-simple uBD scheme for every
sample size $n$ and every input vector $P : \mathrm{Fin}\,w \to \mathbb{R}$. -/
theorem mseAt_uRR_eq_simpleUBD_one {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (P : Fin w → ℝ) :
    mseAt (uRRMech w v ε) (uRREstimator w v ε n) P =
      mseAt (uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
        (fun j ↦ completeBDBlocks v (j.1 + 1))
        (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩))
        (simpleUBDEstimator w v 1 ε n) P := by
  classical
  let Qbd := uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
    (fun j ↦ completeBDBlocks v (j.1 + 1))
    (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩)
  let embN : (Fin n → Fin w) → (Fin n → ExtremalOut w v) := fun yn i ↦ uRROutEmbed (yn i)
  have hembN_inj : Function.Injective embN := fun _ _ h ↦
    funext fun i ↦ uRROutEmbed_injective (congrFun h i)
  let g : (Fin n → ExtremalOut w v) → ℝ := fun yOutN ↦
    sampleProb Qbd P n yOutN * ∑ x : Fin w, (simpleUBDEstimator w v 1 ε n yOutN x - P x) ^ 2
  have hterm : ∀ yn : Fin n → Fin w,
      sampleProb (uRRMech w v ε) P n yn * ∑ x : Fin w, (uRREstimator w v ε n yn x - P x) ^ 2 =
        g (embN yn) := fun yn ↦ by
    dsimp only [g]; congr 1
    · rw [sampleProb_def, sampleProb_def]
      exact Finset.prod_congr rfl fun i _ ↦ outputMarginal_uRRMech_eq hv ε P (yn i)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hest : uRREstimator w v ε n yn x = simpleUBDEstimator w v 1 ε n (embN yn) x := by
        rw [uRREstimator_apply, simpleUBDEstimator_apply, empAvgEstimator_apply,
          empAvgEstimator_apply]
        exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
          uRREstimator1_eq_simpleUBDEstimator1 hv hε (yn j) x)
      rw [hest]
  rw [mseAt_def, mseAt_def]
  calc
    ∑ yn : Fin n → Fin w,
        sampleProb (uRRMech w v ε) P n yn * ∑ x : Fin w, (uRREstimator w v ε n yn x - P x) ^ 2
      = ∑ yn : Fin n → Fin w, g (embN yn) := Finset.sum_congr rfl fun yn _ ↦ hterm yn
    _ = ∑ yOutN ∈ (Finset.univ : Finset (Fin n → Fin w)).image embN, g yOutN :=
        (Finset.sum_image (f := g) fun _ _ _ _ h ↦ hembN_inj h).symm
    _ = ∑ yOutN : Fin n → ExtremalOut w v, g yOutN := by
        refine Finset.sum_subset (Finset.subset_univ _) fun yOutN _ hnot ↦ ?_
        have hex : ∃ i : Fin n, yOutN i ∉ Set.range (@uRROutEmbed w v) := by
          by_contra hall; push Not at hall; choose yn hyn using hall
          exact hnot (Finset.mem_image.mpr ⟨yn, Finset.mem_univ yn, funext hyn⟩)
        rcases hex with ⟨i, hi⟩
        have hmarg0 : outputMarginal Qbd P (yOutN i) = 0 := by
          rw [outputMarginal_def]; refine Finset.sum_eq_zero fun x' _ ↦ ?_
          dsimp only [Qbd]
          rw [uBDMech_completeBD_one_eq_zero_of_notMem_range hv hvw.le ε x' hi, mul_zero]
        have hprob0 : sampleProb Qbd P n yOutN = 0 := by
          rw [sampleProb_def]; exact Finset.prod_eq_zero (Finset.mem_univ i) hmarg0
        dsimp only [g]; rw [hprob0, zero_mul]

/-- Exact worst-case MSE equality between `uRR` and the `(w, v, ε, 1)`-simple uBD scheme. -/
theorem worstCaseMSE_uRR_eq_simpleUBD_one {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) :
    worstCaseMSE (uRRMech w v ε) (uRREstimator w v ε n) =
      worstCaseMSE (uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
        (fun j ↦ completeBDBlocks v (j.1 + 1))
        (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩))
        (simpleUBDEstimator w v 1 ε n) := by
  rw [worstCaseMSE_def, worstCaseMSE_def]
  exact congrArg (fun f : (Fin w → ℝ) → ℝ ↦ sSup (f '' probSimplex w))
    (funext fun P ↦ mseAt_uRR_eq_simpleUBD_one hv hvw hε n P)

/-- Exact asymptotic estimation error equality between `uRR` and the `(w, v, ε, 1)`-simple uBD
scheme (`main.tex` lines 876, 891). -/
theorem asymptoticError_uRR_eq_simpleUBD_one {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 < ε) :
    asymptoticError (uRRMech w v ε) (uRREstimator w v ε) =
      asymptoticError (uBDMech w v (fun j ↦ completeBlockDesign v (j.1 + 1))
        (fun j ↦ completeBDBlocks v (j.1 + 1))
        (fun j ↦ completeBDRep v (j.1 + 1)) ε (simplexPointMass v ⟨0, hv⟩))
        (simpleUBDEstimator w v 1 ε) := by
  rw [asymptoticError_def, asymptoticError_def]
  simp_rw [worstCaseMSE_uRR_eq_simpleUBD_one hv hvw hε]

/-- Communication cost of `uRRMech`: `mechCommCost (uRRMech w v ε) = log₂ w`
(`main.tex` line 904). -/
theorem mechCommCost_uRRMech {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    mechCommCost (uRRMech w v ε) = Real.logb 2 (w : ℝ) := by
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hden_pos : 0 < Real.exp ε + (v : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    linarith
  have hfilter : Finset.univ.filter (fun y : Fin w ↦ ∃ x : Fin w, 0 < uRRMech w v ε x y) =
      Finset.univ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨y, ?_⟩; rw [uRRMech_apply]
    by_cases hy : y.1 < v
    · simp only [hy, ↓reduceIte]; exact div_pos (Real.exp_pos ε) hden_pos
    · simp only [hy, ↓reduceIte]; exact div_pos (sub_pos.mpr hexp_gt) hden_pos
  rw [mechCommCost_def, hfilter, Finset.card_univ, Fintype.card_fin]

/-! ### Section 2: Privacy-Regime Thresholds $\epsilon_L$ and $\epsilon_H$ -/

/-- Lower privacy-regime threshold $\epsilon_L$ separating the closed-form high-privacy regime
from the intermediate region (`eq:epsLowDef`, `main.tex` lines 909–912). -/
noncomputable def epsLow (w v : ℕ) : ℝ :=
  if v = 2 then Real.log (1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1)))
  else Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2))

/-- Definitional unfolding of `epsLow`. -/
lemma epsLow_def (w v : ℕ) :
    epsLow w v =
      if v = 2 then Real.log (1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1)))
      else Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2)) := by rfl

/-- For $v \neq 2$, `epsLow w v` coincides with `bdThreshold v 1`. -/
lemma epsLow_eq_bdThreshold_one {w v : ℕ} (hv : v ≠ 2) : epsLow w v = bdThreshold v 1 := by
  rw [epsLow_def, bdThreshold_one]; simp [hv]

/-- Upper privacy-regime threshold $\epsilon_H = \ln\bigl(w - v + \sqrt{(w - 1)(w - 2)/2}\bigr)$
(`eq:epsHighDef`, `main.tex` line 913). -/
noncomputable def epsHigh (w v : ℕ) : ℝ :=
  Real.log ((w : ℝ) - (v : ℝ) + Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2))

/-- Definitional unfolding of `epsHigh`. -/
lemma epsHigh_def (w v : ℕ) :
    epsHigh w v =
      Real.log ((w : ℝ) - (v : ℝ) + Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2)) := by rfl

/-- Ordering of the regime thresholds: $\epsilon_L \le \epsilon_H$ whenever $2 \le v < w$. -/
theorem epsLow_le_epsHigh {w v : ℕ} (hv : 2 ≤ v) (hvw : v < w) :
    epsLow w v ≤ epsHigh w v := by
  rw [epsLow_def, epsHigh_def]
  by_cases hv2 : v = 2
  · subst hv2; simp only [↓reduceIte, Nat.cast_ofNat]
    have hw3 : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 3 ≤ w)
    have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by linarith
    have hw2_pos : (0 : ℝ) < (w : ℝ) - 2 := by linarith
    have harg_pos : 0 < 1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1)) := by
      linarith [Real.sqrt_nonneg (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1))]
    have hrad_le : 2 * ((w : ℝ) - 2) / ((w : ℝ) - 1) ≤ ((w : ℝ) - 1) * ((w : ℝ) - 2) / 2 := by
      rw [div_le_div_iff₀ hw1_pos (by norm_num : (0 : ℝ) < 2)]
      have hsq : (4 : ℝ) ≤ ((w : ℝ) - 1) * ((w : ℝ) - 1) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hsq hw2_pos.le]
    exact Real.log_le_log harg_pos (by linarith [Real.sqrt_le_sqrt hrad_le])
  · simp only [hv2, ↓reduceIte]
    have hv3 : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 3 ≤ v)
    have hvw_r : (v : ℝ) < (w : ℝ) := by exact_mod_cast hvw
    have harg_pos : 0 < Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    have hsqrt_le : Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2) ≤
        Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2) := Real.sqrt_le_sqrt (by nlinarith)
    exact Real.log_le_log harg_pos (by linarith)

/-! ### Section 3: Remark 8 (`rmk:freq2DistEst`) and Appendix F uSS Analysis -/

private lemma sum_prod_probSimplex_eq_one {w n : ℕ} {P : Fin w → ℝ} (hP : P ∈ probSimplex w) :
    ∑ xn : Fin n → Fin w, ∏ i : Fin n, P (xn i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Fin w) ↦ P x)]
  simp_rw [hP.sum_eq_one, Finset.prod_const_one]

/-- Under $X^n \sim P^n$ with $P \in \Delta_w$ and $n \ge 1$, the expected empirical frequency
$\mathbb{E}[T^{(n)}_{x'}(X^n)]$ equals $P_{x'}$ (`main.tex` line 1587). -/
theorem expect_empiricalFreq {w n : ℕ} {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (hn : 1 ≤ n)
    (x' : Fin w) :
    ∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) * empiricalFreq xn x' = P x' := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep : ∀ xn : Fin n → Fin w,
      (∏ i : Fin n, P (xn i)) * empiricalFreq xn x' =
        (n : ℝ)⁻¹ * ∑ j : Fin n, (∏ i : Fin n, P (xn i)) * if xn j = x' then 1 else 0 := fun xn ↦ by
    rw [empiricalFreq_apply, ← mul_left_comm, Finset.mul_sum]
  simp_rw [hstep]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hcoord : ∀ j : Fin n,
      ∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) * (if xn j = x' then (1 : ℝ) else 0) =
        P x' := fun j ↦ by
    have hprod : ∀ xn : Fin n → Fin w,
        (∏ i : Fin n, P (xn i)) * (if xn j = x' then (1 : ℝ) else 0) =
          ∏ i : Fin n, (P (xn i) * if i = j then (if xn i = x' then 1 else 0) else 1) := fun xn ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (i : Fin n) (x : Fin w) ↦
      P x * if i = j then (if x = x' then 1 else 0) else 1), Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij, hP.sum_eq_one]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn0]

/-- **Remark 8 (`rmk:freq2DistEst`, `main.tex` lines 1556–1594)**: if an unbiased empirical-average
scheme has conditional frequency-estimation MSE linear in the sensitive and non-sensitive empirical
masses, its distribution-estimation MSE obeys the translated identity `\eqref{eq:uSSMSE}`. -/
theorem rmk_freq2DistEst {w v n : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {Phat1 : Y → Fin w → ℝ} (hunb : IsUnbiasedEstimator1 Q Phat1)
    {L₁ L₂ L₃ : ℝ} (hn : 1 ≤ n)
    (hfreq : ∀ xn : Fin n → Fin w,
      (n : ℝ) * freqMSEAt Q (empAvgEstimator Phat1 n) xn =
        L₁ + (∑ x' ∈ sensitiveSet w v, empiricalFreq xn x') * L₂ +
          (∑ x' ∈ nonSensitiveSet w v, empiricalFreq xn x') * L₃)
    {P : Fin w → ℝ} (hP : P ∈ probSimplex w) :
    (n : ℝ) * mseAt Q (empAvgEstimator Phat1 n) P =
      L₁ + sensitiveMass w v P * L₂ + nonSensitiveMass w v P * L₃ + 1 - ∑ x : Fin w, (P x) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * mseAt Q (empAvgEstimator Phat1 n) P =
      (∑ xn : Fin n → Fin w,
        (∏ i : Fin n, P (xn i)) * ((n : ℝ) * freqMSEAt Q (empAvgEstimator Phat1 n) xn)) +
        (1 - ∑ x : Fin w, (P x) ^ 2) := by
    rw [mseAt_empAvgEstimator_eq_expect_freqMSEAt_add hQ hunb hP hn, mul_add,
      mul_div_cancel₀ _ hn0, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hexp_sum : ∀ s : Finset (Fin w),
      ∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) * (∑ x' ∈ s, empiricalFreq xn x') =
        ∑ x' ∈ s, P x' := fun s ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x' _ ↦ expect_empiricalFreq hP hn x'
  rw [hmul]; simp_rw [hfreq, mul_add]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) * L₁ = L₁ := by
    rw [← Finset.sum_mul, sum_prod_probSimplex_eq_one hP, one_mul]
  have h2 : ∑ xn : Fin n → Fin w,
      (∏ i : Fin n, P (xn i)) * ((∑ x' ∈ sensitiveSet w v, empiricalFreq xn x') * L₂) =
        sensitiveMass w v P * L₂ := by
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hexp_sum, sensitiveMass_def]
  have h3 : ∑ xn : Fin n → Fin w,
      (∏ i : Fin n, P (xn i)) * ((∑ x' ∈ nonSensitiveSet w v, empiricalFreq xn x') * L₃) =
        nonSensitiveMass w v P * L₃ := by
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hexp_sum, nonSensitiveMass_def]
  rw [h1, h2, h3]; ring

/-- Constant coefficient $L_1(k)$ in the Appendix F uSS MSE formula (`main.tex` line 1525). -/
noncomputable def uSSL1 (v k : ℕ) (ε : ℝ) : ℝ :=
  (v : ℝ) * ((k : ℝ) * Real.exp ε - Real.exp ε + (v : ℝ) - (k : ℝ)) *
    ((k : ℝ) * Real.exp ε - (k : ℝ) + (v : ℝ) - 1) /
    ((k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1) ^ 2)

/-- Definitional unfolding of `uSSL1`. -/
lemma uSSL1_def (v k : ℕ) (ε : ℝ) :
    uSSL1 v k ε =
      (v : ℝ) * ((k : ℝ) * Real.exp ε - Real.exp ε + (v : ℝ) - (k : ℝ)) *
        ((k : ℝ) * Real.exp ε - (k : ℝ) + (v : ℝ) - 1) /
        ((k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1) ^ 2) := by rfl

/-- Sensitive-mass coefficient $L_2(k)$ as literally printed in Appendix F (`main.tex` line 1526),
with leading numerator term $k(1 - k)(e^\epsilon - 1)$. -/
noncomputable def uSSL2 (v k : ℕ) (ε : ℝ) : ℝ :=
  ((k : ℝ) * (1 - (k : ℝ)) * (Real.exp ε - 1) + ((v : ℝ) - 1) * ((v : ℝ) - 2 * (k : ℝ))) /
    ((k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1))

/-- Definitional unfolding of `uSSL2`. -/
lemma uSSL2_def (v k : ℕ) (ε : ℝ) :
    uSSL2 v k ε =
      ((k : ℝ) * (1 - (k : ℝ)) * (Real.exp ε - 1) + ((v : ℝ) - 1) * ((v : ℝ) - 2 * (k : ℝ))) /
        ((k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1)) := by rfl

/-- Repaired sensitive-mass coefficient $L_2^{\mathrm{rep}}(k)$ with leading numerator term
$k(k - 1)(e^\epsilon - 1)$, matching `main.tex` lines 1542–1543. -/
noncomputable def uSSL2Repaired (v k : ℕ) (ε : ℝ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) - 1) * (Real.exp ε - 1) + ((v : ℝ) - 1) * ((v : ℝ) - 2 * (k : ℝ))) /
    ((k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1))

/-- Definitional unfolding of `uSSL2Repaired`. -/
lemma uSSL2Repaired_def (v k : ℕ) (ε : ℝ) :
    uSSL2Repaired v k ε =
      ((k : ℝ) * ((k : ℝ) - 1) * (Real.exp ε - 1) + ((v : ℝ) - 1) * ((v : ℝ) - 2 * (k : ℝ))) /
        ((k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1)) := by rfl

/-- Non-sensitive-mass coefficient $L_3(k)$ in the Appendix F uSS MSE formula (`main.tex` line
1527). -/
noncomputable def uSSL3 (v k : ℕ) (ε : ℝ) : ℝ :=
  (v : ℝ) / ((k : ℝ) * (Real.exp ε - 1))

/-- Definitional unfolding of `uSSL3`. -/
lemma uSSL3_def (v k : ℕ) (ε : ℝ) :
    uSSL3 v k ε = (v : ℝ) / ((k : ℝ) * (Real.exp ε - 1)) := by rfl

/-- Normalized uSS distribution-estimation MSE using the literal Appendix F coefficient `uSSL2`
(`eq:uSSMSE`, `main.tex` lines 1519–1527). -/
noncomputable def uSSMSEAt (w v k : ℕ) (ε : ℝ) (P : Fin w → ℝ) : ℝ :=
  uSSL1 v k ε + sensitiveMass w v P * uSSL2 v k ε + nonSensitiveMass w v P * uSSL3 v k ε +
    1 - ∑ x : Fin w, (P x) ^ 2

/-- Definitional unfolding of `uSSMSEAt`. -/
lemma uSSMSEAt_def (w v k : ℕ) (ε : ℝ) (P : Fin w → ℝ) :
    uSSMSEAt w v k ε P =
      uSSL1 v k ε + sensitiveMass w v P * uSSL2 v k ε + nonSensitiveMass w v P * uSSL3 v k ε +
        1 - ∑ x : Fin w, (P x) ^ 2 := by rfl

/-- Normalized uSS distribution-estimation MSE using the repaired sensitive-mass coefficient
`uSSL2Repaired`. -/
noncomputable def uSSRepairedMSEAt (w v k : ℕ) (ε : ℝ) (P : Fin w → ℝ) : ℝ :=
  uSSL1 v k ε + sensitiveMass w v P * uSSL2Repaired v k ε +
    nonSensitiveMass w v P * uSSL3 v k ε + 1 - ∑ x : Fin w, (P x) ^ 2

/-- Definitional unfolding of `uSSRepairedMSEAt`. -/
lemma uSSRepairedMSEAt_def (w v k : ℕ) (ε : ℝ) (P : Fin w → ℝ) :
    uSSRepairedMSEAt w v k ε P =
      uSSL1 v k ε + sensitiveMass w v P * uSSL2Repaired v k ε +
        nonSensitiveMass w v P * uSSL3 v k ε + 1 - ∑ x : Fin w, (P x) ^ 2 := by rfl

private lemma sum_sq_distPAlpha {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) (α : ℝ) :
    ∑ x : Fin w, (distPAlpha w v α x) ^ 2 =
      α ^ 2 / (v : ℝ) + (1 - α) ^ 2 / ((w : ℝ) - (v : ℝ)) := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwv0 : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  rw [← sensitiveSet_union_nonSensitiveSet w v,
    Finset.sum_union (disjoint_sensitiveSet_nonSensitiveSet w v)]
  have hS : ∑ x ∈ sensitiveSet w v, (distPAlpha w v α x) ^ 2 = α ^ 2 / (v : ℝ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [distPAlpha_of_lt α (mem_sensitiveSet_iff.mp hx)],
      Finset.sum_const, card_sensitiveSet hvw.le, nsmul_eq_mul]
    field_simp [hv0]
  have hN : ∑ x ∈ nonSensitiveSet w v, (distPAlpha w v α x) ^ 2 =
      (1 - α) ^ 2 / ((w : ℝ) - (v : ℝ)) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [distPAlpha_of_le α (mem_nonSensitiveSet_iff.mp hx)],
      Finset.sum_const, card_nonSensitiveSet hvw.le, nsmul_eq_mul, Nat.cast_sub hvw.le]
    field_simp [hwv0]
  rw [hS, hN]

private lemma bddAbove_uSS_linear_image {w v : ℕ} (L₁ L₂ L₃ : ℝ) :
    BddAbove ((fun P : Fin w → ℝ ↦
      L₁ + sensitiveMass w v P * L₂ + nonSensitiveMass w v P * L₃ + 1 -
        ∑ x : Fin w, (P x) ^ 2) '' probSimplex w) := by
  refine ⟨|L₁| + |L₂| + |L₃| + 1, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have h1 : L₁ ≤ |L₁| := le_abs_self L₁
  have h2 : sensitiveMass w v P * L₂ ≤ |L₂| :=
    (mul_le_mul_of_nonneg_left (le_abs_self L₂) (sensitiveMass_nonneg hP)).trans
      (by simpa using mul_le_mul_of_nonneg_right (sensitiveMass_le_one hP) (abs_nonneg L₂))
  have hNS_le : nonSensitiveMass w v P ≤ 1 := by
    have hsum := sensitiveMass_add_nonSensitiveMass_eq_one (v := v) hP
    have hS0 := sensitiveMass_nonneg (v := v) hP
    linarith
  have h3 : nonSensitiveMass w v P * L₃ ≤ |L₃| :=
    (mul_le_mul_of_nonneg_left (le_abs_self L₃) (nonSensitiveMass_nonneg hP)).trans
      (by simpa using mul_le_mul_of_nonneg_right hNS_le (abs_nonneg L₃))
  have hsq : 0 ≤ ∑ x : Fin w, (P x) ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (P x)
  linarith

/-- Under the literal Appendix F coefficient `uSSL2`, evaluation at the sensitive uniform
distribution $P^{(1)}$ equals `bdError v k ε` identically (exact cancellation). -/
theorem uSSMSEAt_distPAlpha_one_eq_bdError {w v k : ℕ} (hv : 2 ≤ v) (hvw : v < w)
    (hk1 : 1 ≤ k) (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    uSSMSEAt w v k ε (distPAlpha w v 1) = bdError v k ε := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvk0 : (v : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hkv))
  have hexp0 : Real.exp ε - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hε))
  rw [uSSMSEAt_def, sensitiveMass_distPAlpha (by omega) hvw.le, nonSensitiveMass_distPAlpha hvw,
    sum_sq_distPAlpha (by omega) hvw, bdError_def, uSSL1_def, uSSL2_def]
  simp only [sub_self, zero_mul, add_zero, one_mul, one_pow, zero_pow (by norm_num : 2 ≠ 0),
    zero_div]
  field_simp [hv0, hk0, hvk0, hexp0]; ring

/-- **Case-1 source discrepancy disproof (`main.tex` lines 1526, 1542–1543)**: with the literal
printed $L_2(k)$ (`uSSL2`), the displayed identity
$(L_1(k) + L_2(k) + 1 - 1/v) - R^{\mathrm{BD}}(v, k, \epsilon) = 2(k - 1)/(v - k)$ fails for
every $2 \le v < w$, $2 \le k < v$, and $\epsilon > 0$. -/
theorem not_uSSMSEAt_diff_eq_two_mul {w v k : ℕ} (hv : 2 ≤ v) (hvw : v < w) (hk2 : 2 ≤ k)
    (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    uSSMSEAt w v k ε (distPAlpha w v 1) - bdError v k ε ≠
      2 * ((k : ℝ) - 1) / ((v : ℝ) - (k : ℝ)) := by
  rw [uSSMSEAt_distPAlpha_one_eq_bdError hv hvw (by omega) hkv hε, sub_self]
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  exact ne_of_lt (div_pos (by linarith) (sub_pos.mpr (Nat.cast_lt.mpr hkv)))

/-- **Sharp repair (`main.tex` lines 1526, 1542–1543)**: replacing $k(1 - k)$ by $k(k - 1)$ in
$L_2(k)$ (`uSSL2Repaired`) yields the exact gap $2(k - 1)/(v - k)$ at $P^{(1)}$. -/
theorem uSSRepairedMSEAt_distPAlpha_one_sub_bdError {w v k : ℕ} (hv : 2 ≤ v) (hvw : v < w)
    (hk1 : 1 ≤ k) (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    uSSRepairedMSEAt w v k ε (distPAlpha w v 1) - bdError v k ε =
      2 * ((k : ℝ) - 1) / ((v : ℝ) - (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvk0 : (v : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hkv))
  have hexp0 : Real.exp ε - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hε))
  rw [← uSSMSEAt_distPAlpha_one_eq_bdError hv hvw hk1 hkv hε, uSSRepairedMSEAt_def, uSSMSEAt_def,
    sensitiveMass_distPAlpha (by omega) hvw.le, uSSL2Repaired_def, uSSL2_def]
  field_simp [hk0, hvk0, hexp0]; ring

/-- Exact quadratic expansion of `uSSMSEAt w v k ε (distPAlpha w v (1 - d)) - bdError v k ε` in the
perturbation $d \in \mathbb{R}$ away from $P^{(1)}$. -/
theorem uSSMSEAt_distPAlpha_sub_bdError {w v k : ℕ} (hv : 2 ≤ v) (hvw : v < w) (hk1 : 1 ≤ k)
    (hkv : k < v) {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    uSSMSEAt w v k ε (distPAlpha w v (1 - d)) - bdError v k ε =
      d * (((k : ℝ) * (Real.exp ε - 1) + (v : ℝ)) *
          ((k : ℝ) * (v : ℝ) - 2 * (k : ℝ) + (v : ℝ)) /
          ((Real.exp ε - 1) * (k : ℝ) * (v : ℝ) * ((v : ℝ) - (k : ℝ)))) -
        d ^ 2 * ((w : ℝ) / ((v : ℝ) * ((w : ℝ) - (v : ℝ)))) := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvk0 : (v : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hkv))
  have hwv0 : (w : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hvw))
  have hexp0 : Real.exp ε - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hε))
  rw [← uSSMSEAt_distPAlpha_one_eq_bdError hv hvw hk1 hkv hε, uSSMSEAt_def, uSSMSEAt_def,
    sensitiveMass_distPAlpha (by omega) hvw.le, sensitiveMass_distPAlpha (by omega) hvw.le,
    nonSensitiveMass_distPAlpha hvw, nonSensitiveMass_distPAlpha hvw,
    sum_sq_distPAlpha (by omega) hvw, sum_sq_distPAlpha (by omega) hvw, uSSL2_def, uSSL3_def]
  field_simp [hv0, hk0, hvk0, hwv0, hexp0]; ring

/-- Strict suboptimality above `bdError v k ε` for the literal Appendix F uSS MSE formula,
witnessed by $P^{(1 - d)} \in \Delta_w$ for a small positive $d$. -/
theorem bdError_lt_sSup_uSSMSEAt {w v k : ℕ} (hv : 2 ≤ v) (hvw : v < w) (hk1 : 1 ≤ k)
    (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    bdError v k ε < sSup ((fun P ↦ uSSMSEAt w v k ε P) '' probSimplex w) := by
  have hv_r : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hvk_pos : (0 : ℝ) < (v : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkv)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - (v : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hvw)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  set A : ℝ := ((k : ℝ) * (Real.exp ε - 1) + (v : ℝ)) *
    ((k : ℝ) * (v : ℝ) - 2 * (k : ℝ) + (v : ℝ)) /
    ((Real.exp ε - 1) * (k : ℝ) * (v : ℝ) * ((v : ℝ) - (k : ℝ)))
  set B : ℝ := (w : ℝ) / ((v : ℝ) * ((w : ℝ) - (v : ℝ)))
  have hA_pos : 0 < A :=
    div_pos (mul_pos (by positivity) (by nlinarith)) (by positivity)
  have hB_pos : 0 < B := div_pos hw_pos (mul_pos hv_pos hwv_pos)
  set d : ℝ := min (1 / 2) ((1 / 2) * A / B)
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  have hP_mem : distPAlpha w v (1 - d) ∈ probSimplex w :=
    distPAlpha_mem_stdSimplex (by omega) hvw (by linarith [min_le_left (1 / 2) ((1 / 2) * A / B)])
      (by linarith)
  have hdB_le : d * B ≤ (1 / 2) * A := (le_div_iff₀ hB_pos).mp (min_le_right _ _)
  have hgap_pos : 0 < d * A - d ^ 2 * B := by
    have : d * A - d ^ 2 * B = d * (A - d * B) := by ring
    rw [this]; exact mul_pos hd_pos (by linarith)
  have hval_gt : bdError v k ε < uSSMSEAt w v k ε (distPAlpha w v (1 - d)) := by
    linarith [uSSMSEAt_distPAlpha_sub_bdError hv hvw hk1 hkv hε d]
  have hbdd : BddAbove ((fun P ↦ uSSMSEAt w v k ε P) '' probSimplex w) := by
    simpa only [uSSMSEAt_def] using
      bddAbove_uSS_linear_image (w := w) (v := v) (uSSL1 v k ε) (uSSL2 v k ε) (uSSL3 v k ε)
  exact lt_of_lt_of_le hval_gt (le_csSup hbdd ⟨distPAlpha w v (1 - d), hP_mem, rfl⟩)

/-- **Appendix F strict suboptimality (`app:compBwuSS`, `main.tex` lines 1549–1554)**: under the
repaired sensitive-mass coefficient `uSSL2Repaired`, for $4 \le v < w$, $0 < \epsilon <
\ln\sqrt{(v - 1)(v - 2)/2}$, any optimal $k^* \in K^*(v, \epsilon)$, and every $1 \le k < v$,
`bdError v kStar ε` is strictly smaller than the worst-case normalized uSS MSE. -/
theorem bdError_lt_sSup_uSSRepairedMSEAt {w v k kStar : ℕ} (hv : 4 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2)))
    (hkStar : kStar ∈ bdOptimalKSet v ε) (hk1 : 1 ≤ k) (hkv : k < v) :
    bdError v kStar ε < sSup ((fun P ↦ uSSRepairedMSEAt w v k ε P) '' probSimplex w) := by
  have hbdd : BddAbove ((fun P ↦ uSSRepairedMSEAt w v k ε P) '' probSimplex w) := by
    simpa only [uSSRepairedMSEAt_def] using
      bddAbove_uSS_linear_image (w := w) (v := v) (uSSL1 v k ε) (uSSL2Repaired v k ε) (uSSL3 v k ε)
  have hP1_mem : distPAlpha w v 1 ∈ probSimplex w :=
    distPAlpha_mem_stdSimplex (by omega) hvw (by norm_num) le_rfl
  have hsup_ge : uSSRepairedMSEAt w v k ε (distPAlpha w v 1) ≤
      sSup ((fun P ↦ uSSRepairedMSEAt w v k ε P) '' probSimplex w) :=
    le_csSup hbdd ⟨distPAlpha w v 1, hP1_mem, rfl⟩
  have hgap := uSSRepairedMSEAt_distPAlpha_one_sub_bdError (by omega) hvw hk1 hkv hε
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have h1_notMem : 1 ∉ bdOptimalKSet v ε :=
      one_notMem_bdOptimalKSet (by omega) hε (by simpa [bdThreshold_one] using hε_lt)
    have h1_icc : 1 ∈ Finset.Icc 1 (v - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hlt : bdError v kStar ε < bdError v 1 ε :=
      lt_of_le_of_ne (hkStar.2 1 h1_icc) fun heq ↦
        h1_notMem ⟨h1_icc, fun k' hk' ↦ heq ▸ hkStar.2 k' hk'⟩
    simp only [Nat.cast_one, sub_self, mul_zero, zero_div] at hgap
    linarith
  · have hle : bdError v kStar ε ≤ bdError v k ε := hkStar.2 k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hpos : 0 < 2 * ((k : ℝ) - 1) / ((v : ℝ) - (k : ℝ)) :=
      div_pos (by linarith) (sub_pos.mpr (Nat.cast_lt.mpr hkv))
    linarith

end Papers.arxiv_2509_24173
