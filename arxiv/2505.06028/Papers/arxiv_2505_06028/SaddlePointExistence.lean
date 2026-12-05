module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2505_06028.SaddlePointGIC

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Saddle-Point Existence, Tilted Cumulants, and Supercriticality Reduction (`arXiv:2505.06028`)

Differentiability, boundary coercivity, and existence/uniqueness of logarithmic and multiplicative
saddle points for General Independent Cultures and transformed characteristic polynomials, tilted
cumulant generating functions, saddle-point coordinate inversion, mixed-outcome coefficient
extraction, and finite supercriticality reduction from Sections 3.3 and 7.1 and Appendices B.1 and
B.3 of Caizergues, Durand, Noy, de Panafieu, and Ravelomanana (`arXiv:2505.06028v1`).

## Source correspondence
- `arxiv.tex`: Section 3.3 (`\label{def_K-tau-etc}`, lines 636–646 &
  679–723), Appendix B.1 (`\label{th_conditions-P-satisfied}`, lines 4403–4473), Section 7.1
  (`\label{th_supercritical-becomes-subcritical}`, lines 1328–1394), and Appendix B.3
  (`\label{sec_appendix-flip-flop}`, lines 4532–4557).

## Formalization notes
- In Appendix B.1 (Lemma `\label{th_conditions-P-satisfied}`, lines 4422–4423 and 4467–4472 of
  `arXiv:2505.06028v1`), the concluding sentence omits $-\bm{\lambda}^{\mathsf{T}} \bm{t}$ and
  states that $\nabla K$ vanishes at a unique $\bm{\tau} \in \mathbb{R}^d$. For $m \ge 2$,
  $\partial_j K(\bm{\tau}) > 0$ (`Culture.cumulantGrad_pos`) and $\nabla K(\bm{\tau}) \neq \bm{0}$
  (`Culture.cumulantGrad_ne_zero`), whereas $\nabla(K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t})$
  vanishes uniquely for every $\bm{\lambda} \in (0, 1)^d$ (`Culture.existsUnique_isLogSaddlePoint`).
-/

public section

namespace Papers.arxiv_2505_06028

open MvPowerSeries

/-! ### 1. Differentiability, Coercivity, and Saddle Points for Subset-Supported Polynomials -/

private theorem continuous_finsetSum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (s.mem_insert_self i)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem evalReal_expVec_coe_mvPolynomial_eq_sum_support {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (t : Fin d → ℝ) : (P : MvPowerSeries (Fin d) ℝ).evalReal (Real.expVec t) =
      ∑ n ∈ P.support, P.coeff n * Real.exp (∑ l : Fin d, (n l : ℝ) * t l) := by
  rw [← tsum_boltzmannWeight_eq_evalReal_expVec,
    tsum_eq_sum (fun n hn ↦ boltzmannWeight_coe_mvPolynomial_eq_zero_of_notMem_support t hn)]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [boltzmannWeight_def, MvPolynomial.coeff_coe]

/-- Continuity of $t \mapsto \log P(e^t)$ for a nonzero polynomial $P$ with nonneg coefficients. -/
theorem continuous_cumulantGF_coe_mvPolynomial {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs] (hP : P ≠ 0) :
    Continuous (P : MvPowerSeries (Fin d) ℝ).cumulantGF := by
  have heval : Continuous fun t ↦ (P : MvPowerSeries (Fin d) ℝ).evalReal (Real.expVec t) := by
    simp_rw [evalReal_expVec_coe_mvPolynomial_eq_sum_support]
    refine continuous_finsetSum _ fun n _ ↦ continuous_const.mul (Real.continuous_exp.comp ?_)
    exact continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l)
  have hfun : (P : MvPowerSeries (Fin d) ℝ).cumulantGF =
      fun t ↦ Real.log ((P : MvPowerSeries (Fin d) ℝ).evalReal (Real.expVec t)) :=
    funext (MvPowerSeries.cumulantGF_def _)
  rw [hfun]; exact heval.log fun t ↦ (evalReal_expVec_pos_of_ne_zero
    (coe_mvPolynomial_ne_zero_iff.mpr hP) (onClosedPolydisc_coe_mvPolynomial P _)).ne'

private theorem hasDerivAt_sum_mul_update {d : ℕ} (a t : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ ∑ l : Fin d, a l * Function.update t j s l) (a j) (t j) := by
  have hsplit : (fun s : ℝ ↦ ∑ l : Fin d, a l * Function.update t j s l) =
      fun s : ℝ ↦ a j * s + ∑ l ∈ Finset.univ.erase j, a l * t l := by
    ext s; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun l hl ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hl).1])
  rw [hsplit]; have hid := (hasDerivAt_id' (t j)).const_mul (a j)
  rw [mul_one] at hid; exact hid.add_const _

/-- Coordinate partial derivative of the cumulant generating function of a nonzero polynomial. -/
theorem hasDerivAt_cumulantGF_coe_mvPolynomial_update {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs] (hP : P ≠ 0) (t : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ (P : MvPowerSeries (Fin d) ℝ).cumulantGF (Function.update t j s))
      ((P : MvPowerSeries (Fin d) ℝ).cumulantGrad t j) (t j) := by
  have hZ_deriv : HasDerivAt
      (fun s : ℝ ↦ (P : MvPowerSeries (Fin d) ℝ).evalReal (Real.expVec (Function.update t j s)))
      (∑ n ∈ P.support, (P : MvPowerSeries (Fin d) ℝ).boltzmannWeight t n * (n j : ℝ)) (t j) := by
    simp_rw [evalReal_expVec_coe_mvPolynomial_eq_sum_support]
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hexp := ((hasDerivAt_sum_mul_update (fun l ↦ (n l : ℝ)) t j).exp).const_mul (P.coeff n)
    rw [Function.update_eq_self] at hexp
    convert hexp using 1; rw [boltzmannWeight_def, MvPolynomial.coeff_coe]; ring
  have hZ_pos := evalReal_expVec_pos_of_ne_zero (coe_mvPolynomial_ne_zero_iff.mpr hP)
    (onClosedPolydisc_coe_mvPolynomial P (Real.expVec t))
  have hZ_at : (P : MvPowerSeries (Fin d) ℝ).evalReal (Real.expVec (Function.update t j (t j))) =
      (P : MvPowerSeries (Fin d) ℝ).evalReal (Real.expVec t) := by rw [Function.update_eq_self]
  have hlog := (Real.hasDerivAt_log (hZ_at ▸ hZ_pos.ne')).comp (t j) hZ_deriv
  have hfun : (fun s : ℝ ↦ (P : MvPowerSeries (Fin d) ℝ).cumulantGF (Function.update t j s)) =
      Real.log ∘ fun s ↦ (P : MvPowerSeries (Fin d) ℝ).evalReal
        (Real.expVec (Function.update t j s)) := funext fun _ ↦ MvPowerSeries.cumulantGF_def _ _
  rw [hfun]; convert hlog using 1
  rw [hZ_at, cumulantGrad_coe_mvPolynomial, inv_mul_eq_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [boltzmannProb_def, mul_div_right_comm]

private theorem hasNonnegCoeffs_of_subsetSupportedPos {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hpos : ∀ X : Finset (Fin d), 0 < P.coeff (indicatorExponents X))
    (hzero : ∀ n : Fin d →₀ ℕ, n ∉ Set.range indicatorExponents → P.coeff n = 0) :
    (P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs where
  coeff_nonneg n := by
    rw [MvPolynomial.coeff_coe]; by_cases hn : n ∈ Set.range indicatorExponents
    · rcases hn with ⟨X, rfl⟩; exact (hpos X).le
    · rw [hzero n hn]

private theorem ne_zero_of_subsetSupportedPos {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hpos : ∀ X : Finset (Fin d), 0 < P.coeff (indicatorExponents X)) : P ≠ 0 := fun h ↦ by
  have h0 := hpos ∅; rw [h] at h0; simp at h0

/-- A polynomial with positive coefficients on all subset indicator exponents has full rank $d$. -/
theorem hasFullRank_of_subsetSupportedPos {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hpos : ∀ X : Finset (Fin d), 0 < P.coeff (indicatorExponents X)) :
    (P : MvPowerSeries (Fin d) ℝ).HasFullRank :=
  hasFullRank_of_zero_and_single_mem_coeffSupport
    (by rw [← indicatorExponents_empty, mem_coeffSupport_iff, MvPolynomial.coeff_coe]
        exact (hpos ∅).ne')
    fun j ↦ by rw [← indicatorExponents_singleton j, mem_coeffSupport_iff, MvPolynomial.coeff_coe]
               exact (hpos {j}).ne'

/-- A polynomial with positive coefficients on all subset indicator exponents is aperiodic. -/
theorem isAperiodic_of_subsetSupportedPos {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hpos : ∀ X : Finset (Fin d), 0 < P.coeff (indicatorExponents X)) :
    (P : MvPowerSeries (Fin d) ℝ).IsAperiodic :=
  isAperiodic_of_zero_and_single_mem_coeffSupport
    (by rw [← indicatorExponents_empty, mem_coeffSupport_iff, MvPolynomial.coeff_coe]
        exact (hpos ∅).ne')
    fun j ↦ by rw [← indicatorExponents_singleton j, mem_coeffSupport_iff, MvPolynomial.coeff_coe]
               exact (hpos {j}).ne'

/-- Coercive linear lower bound for $K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$. -/
theorem coercive_cumulantGF_sub_of_subsetSupportedPos {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hpos : ∀ X : Finset (Fin d), 0 < P.coeff (indicatorExponents X))
    (hzero : ∀ n : Fin d →₀ ℕ, n ∉ Set.range indicatorExponents → P.coeff n = 0)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, lam j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c η : ℝ, 0 < η ∧ ∀ t : Fin d → ℝ, c + η * (∑ j : Fin d, |t j|) ≤
      (P : MvPowerSeries (Fin d) ℝ).cumulantGF t - ∑ j : Fin d, lam j * t j := by
  classical
  have := hasNonnegCoeffs_of_subsetSupportedPos hpos hzero
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun X : Finset (Fin d) ↦ Real.log (P.coeff (indicatorExponents X))
  let S : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin d ↦ min (lam j) (1 - lam j))
  let η : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hη_pos : 0 < η := by
    rw [Finset.lt_min'_iff]; intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
    · norm_num
    · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩
      exact lt_min (hlam j).1 (sub_pos.mpr (hlam j).2)
  refine ⟨c, η, hη_pos, fun t ↦ ?_⟩
  let X : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ 0 ≤ t j
  have hc_le : c ≤ Real.log (P.coeff (indicatorExponents X)) :=
    Finset.inf'_le _ (Finset.mem_univ X)
  have hterm_le : P.coeff (indicatorExponents X) *
      Real.exp (∑ l : Fin d, (indicatorExponents X l : ℝ) * t l) ≤
      (P : MvPowerSeries (Fin d) ℝ).evalReal (Real.expVec t) := by
    rw [evalReal_expVec_coe_mvPolynomial_eq_sum_support]
    refine Finset.single_le_sum (f := fun n ↦ P.coeff n * Real.exp (∑ l : Fin d, (n l : ℝ) * t l))
      (fun n _ ↦ mul_nonneg ?_ (Real.exp_pos _).le) (MvPolynomial.mem_support_iff.mpr (hpos X).ne')
    simpa [MvPolynomial.coeff_coe] using
      coeff_nonneg_of_hasNonnegCoeffs (P : MvPowerSeries (Fin d) ℝ) n
  have hlog_le := Real.log_le_log (mul_pos (hpos X) (Real.exp_pos _)) hterm_le
  rw [Real.log_mul (hpos X).ne' (Real.exp_pos _).ne', Real.log_exp,
    ← MvPowerSeries.cumulantGF_def] at hlog_le
  have hη_le : η * (∑ j : Fin d, |t j|) ≤
      (∑ j : Fin d, (indicatorExponents X j : ℝ) * t j) - ∑ j : Fin d, lam j * t j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hη_min : η ≤ min (lam j) (1 - lam j) :=
      Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have h1 := hη_min.trans (min_le_left _ _); have h2 := hη_min.trans (min_le_right _ _)
    rw [indicatorExponents_apply]; by_cases htj : 0 ≤ t j
    · have hjX : j ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ j, htj⟩
      simp only [hjX, ↓reduceIte, Nat.cast_one, abs_of_nonneg htj]; nlinarith
    · have hjX : j ∉ X := fun h ↦ htj (Finset.mem_filter.mp h).2
      simp only [hjX, ↓reduceIte, Nat.cast_zero, abs_of_neg (not_le.mp htj)]; nlinarith
  linarith

private theorem tendsto_cocompact_atTop_of_l1_lower_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {c η : ℝ} (hη : 0 < η) (hbound : ∀ t : Fin d → ℝ, c + η * (∑ j : Fin d, |t j|) ≤ f t) :
    Filter.Tendsto f (Filter.cocompact (Fin d → ℝ)) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro b; let r : ℝ := max 0 ((b - c) / η)
  refine Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨Set.pi Set.univ fun _ ↦ Set.Icc (-r) r,
    isCompact_univ_pi fun _ ↦ isCompact_Icc, Set.Subset.rfl⟩) fun t ht ↦ ?_
  change b ≤ f t
  have hex : ∃ i : Fin d, r < |t i| := by
    by_contra hall; push Not at hall; exact ht fun i _ ↦ abs_le.mp (hall i)
  rcases hex with ⟨i, hi⟩
  have hsum := lt_of_lt_of_le hi
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j)) (Finset.mem_univ i))
  have hmul : η * r < η * ∑ j : Fin d, |t j| := mul_lt_mul_of_pos_left hsum hη
  have hbr : b - c ≤ r * η := (div_le_iff₀ hη).mp (le_max_right 0 ((b - c) / η))
  linarith [hbound t]

/-- Boundary coercivity $K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t} \to +\infty$. -/
theorem tendsto_cumulantGF_sub_cocompact_atTop_of_subsetSupportedPos {d : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hpos : ∀ X : Finset (Fin d), 0 < P.coeff (indicatorExponents X))
    (hzero : ∀ n : Fin d →₀ ℕ, n ∉ Set.range indicatorExponents → P.coeff n = 0)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, lam j ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun t : Fin d → ℝ ↦
      (P : MvPowerSeries (Fin d) ℝ).cumulantGF t - ∑ j : Fin d, lam j * t j)
      (Filter.cocompact (Fin d → ℝ)) Filter.atTop := by
  obtain ⟨c, η, hη, hbound⟩ := coercive_cumulantGF_sub_of_subsetSupportedPos hpos hzero hlam
  exact tendsto_cocompact_atTop_of_l1_lower_bound hη hbound

/-- Existence and uniqueness of $\bm{\tau} \in \mathbb{R}^d$ solving $\nabla K(\bm{\tau}) =
\bm{\lambda}$ for any subset-supported positive polynomial $P$ and $\bm{\lambda} \in (0, 1)^d$. -/
theorem existsUnique_cumulantGrad_eq_of_subsetSupportedPos {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hpos : ∀ X : Finset (Fin d), 0 < P.coeff (indicatorExponents X))
    (hzero : ∀ n : Fin d →₀ ℕ, n ∉ Set.range indicatorExponents → P.coeff n = 0)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, lam j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! τ : Fin d → ℝ, (P : MvPowerSeries (Fin d) ℝ).cumulantGrad τ = lam := by
  have := hasNonnegCoeffs_of_subsetSupportedPos hpos hzero
  have hP : P ≠ 0 := ne_zero_of_subsetSupportedPos hpos
  let f : (Fin d → ℝ) → ℝ :=
    fun t ↦ (P : MvPowerSeries (Fin d) ℝ).cumulantGF t - ∑ j : Fin d, lam j * t j
  have hf_cont : Continuous f := (continuous_cumulantGF_coe_mvPolynomial hP).sub
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
  obtain ⟨τ, hmin⟩ := hf_cont.exists_forall_le
    (tendsto_cumulantGF_sub_cocompact_atTop_of_subsetSupportedPos hpos hzero hlam)
  have hτ : (P : MvPowerSeries (Fin d) ℝ).cumulantGrad τ = lam := by
    ext j; have hg_min : IsLocalMin (fun s : ℝ ↦ f (Function.update τ j s)) (τ j) :=
      Filter.Eventually.of_forall fun s ↦ by
        change f (Function.update τ j (τ j)) ≤ f (Function.update τ j s)
        rw [Function.update_eq_self]; exact hmin (Function.update τ j s)
    linarith [hg_min.hasDerivAt_eq_zero ((hasDerivAt_cumulantGF_coe_mvPolynomial_update hP τ j).sub
      (hasDerivAt_sum_mul_update lam τ j))]
  exact ⟨τ, hτ, fun τ' hτ' ↦ cumulantGrad_injective_of_hasFullRank hP
    (hasFullRank_of_subsetSupportedPos hpos) (hτ'.trans hτ.symm)⟩

/-- Strict positivity of $\nabla K(\bm{\tau})_j$ for a subset-supported positive polynomial $P$. -/
theorem cumulantGrad_pos_of_subsetSupportedPos {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hpos : ∀ X : Finset (Fin d), 0 < P.coeff (indicatorExponents X))
    (hzero : ∀ n : Fin d →₀ ℕ, n ∉ Set.range indicatorExponents → P.coeff n = 0)
    (τ : Fin d → ℝ) (j : Fin d) : 0 < (P : MvPowerSeries (Fin d) ℝ).cumulantGrad τ j := by
  have := hasNonnegCoeffs_of_subsetSupportedPos hpos hzero
  have hP := coe_mvPolynomial_ne_zero_iff.mpr (ne_zero_of_subsetSupportedPos hpos)
  rw [cumulantGrad_coe_mvPolynomial]
  have hmem : indicatorExponents {j} ∈ P.support := MvPolynomial.mem_support_iff.mpr (hpos {j}).ne'
  have hb_pos : 0 < (P : MvPowerSeries (Fin d) ℝ).boltzmannProb τ (indicatorExponents {j}) := by
    rw [boltzmannProb_pos_iff hP (onClosedPolydisc_coe_mvPolynomial P _),
      coeffSupport_coe_mvPolynomial]; exact hmem
  exact lt_of_lt_of_le (by simpa [indicatorExponents_apply] using hb_pos)
    (Finset.single_le_sum (fun n _ ↦ mul_nonneg (boltzmannProb_nonneg τ n) (Nat.cast_nonneg _))
      hmem)

/-! ### 2. GIC Saddle Point Existence, Uniqueness, API, and Tilted Cumulants -/

namespace Culture

/-- Continuity of `C.cumulantGF` for any culture $C$. -/
theorem continuous_cumulantGF {m : ℕ} [NeZero m] (C : Culture m) : Continuous C.cumulantGF := by
  have : (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ).HasNonnegCoeffs :=
    charSeries_def C ▸ inferInstance
  have hfun : C.cumulantGF = (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ).cumulantGF := by
    ext t; rw [Culture.cumulantGF_def, charSeries_def]
  rw [hfun]; exact continuous_cumulantGF_coe_mvPolynomial C.charPoly_ne_zero

/-- Coordinate partial derivative of `C.cumulantGF`. -/
theorem hasDerivAt_cumulantGF_update {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) (j : Fin (m - 1)) :
    HasDerivAt (fun s : ℝ ↦ C.cumulantGF (Function.update t j s)) (C.cumulantGrad t j) (t j) := by
  have : (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ).HasNonnegCoeffs :=
    charSeries_def C ▸ inferInstance
  simpa only [Culture.cumulantGF_def, Culture.cumulantGrad_apply, charSeries_def] using
    hasDerivAt_cumulantGF_coe_mvPolynomial_update C.charPoly_ne_zero t j

/-- Boundary coercivity of $K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$ for generic $C$. -/
theorem tendsto_cumulantGF_sub_cocompact_atTop {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {lam : Fin (m - 1) → ℝ} (hlam : ∀ j : Fin (m - 1), lam j ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun t : Fin (m - 1) → ℝ ↦ C.cumulantGF t - ∑ j : Fin (m - 1), lam j * t j)
      (Filter.cocompact (Fin (m - 1) → ℝ)) Filter.atTop := by
  obtain ⟨c, η, hη, hbound⟩ := C.coercive_cumulantGF_sub hlam
  exact tendsto_cocompact_atTop_of_l1_lower_bound hη hbound

private theorem coeff_charPoly_eq_zero_of_notMem_range {m : ℕ} [NeZero m] (C : Culture m)
    {n : Fin (m - 1) →₀ ℕ} (hn : n ∉ Set.range indicatorExponents) : C.charPoly.coeff n = 0 := by
  rw [charPoly_def, MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun X _ ↦ ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]; exact fun heq ↦ False.elim (hn ⟨X, heq⟩)

/-- Existence and uniqueness of the log saddle $\bm{\tau}$ for generic $C$ and $\bm{\alpha}$. -/
theorem existsUnique_isLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! τ : Fin (m - 1) → ℝ, C.IsLogSaddlePoint α τ := by
  have hpos : ∀ X, 0 < C.charPoly.coeff (indicatorExponents X) := fun X ↦
    C.coeff_charPoly_indicatorExponents X ▸ C.subsetProb_pos_of_isGeneric X
  have hβ : ∀ j, complementThreshold α j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
    rw [complementThreshold_apply]; exact ⟨sub_pos.mpr (hα j).2, sub_lt_self 1 (hα j).1⟩
  simpa only [isLogSaddlePoint_iff, Culture.cumulantGrad_def, charSeries_def] using
    existsUnique_cumulantGrad_eq_of_subsetSupportedPos hpos
      (fun _ hn ↦ C.coeff_charPoly_eq_zero_of_notMem_range hn) hβ

/-- Logarithmic saddle point $\bm{\tau} \in \mathbb{R}^{m-1}$ of $C$ for threshold $\bm{\alpha}$. -/
noncomputable def logSaddlePoint {m : ℕ} [NeZero m] (C : Culture m) (α : Fin (m - 1) → ℝ) :
    Fin (m - 1) → ℝ :=
  @dite _ (∃ τ : Fin (m - 1) → ℝ, C.IsLogSaddlePoint α τ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Multiplicative saddle point $\bm{\zeta} = e^{\bm{\tau}} \in (0, \infty)^{m-1}$ of $C$. -/
noncomputable def saddlePoint {m : ℕ} [NeZero m] (C : Culture m) (α : Fin (m - 1) → ℝ) :
    Fin (m - 1) → ℝ := Real.expVec (C.logSaddlePoint α)

/-- Unfolding definition of `Culture.saddlePoint`. -/
theorem saddlePoint_def {m : ℕ} [NeZero m] (C : Culture m) (α : Fin (m - 1) → ℝ) :
    C.saddlePoint α = Real.expVec (C.logSaddlePoint α) := by rfl

@[simp, grind =] theorem saddlePoint_apply {m : ℕ} [NeZero m] (C : Culture m) (α : Fin (m - 1) → ℝ)
    (j : Fin (m - 1)) : C.saddlePoint α j = Real.exp (C.logSaddlePoint α j) := by
  rw [saddlePoint_def, Real.expVec_apply]

/-- For generic $C$ and $\bm{\alpha} \in (0, 1)^{m-1}$, `C.logSaddlePoint α` is a log saddle. -/
theorem isLogSaddlePoint_logSaddlePoint {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1) :
    C.IsLogSaddlePoint α (C.logSaddlePoint α) := by
  unfold logSaddlePoint; split_ifs with hex
  exacts [Classical.choose_spec hex, False.elim (hex (C.existsUnique_isLogSaddlePoint hα).exists)]

/-- `C.cumulantGrad (C.logSaddlePoint α) = complementThreshold α` for generic $C$. -/
theorem cumulantGrad_logSaddlePoint {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1) :
    C.cumulantGrad (C.logSaddlePoint α) = complementThreshold α :=
  isLogSaddlePoint_iff.mp (C.isLogSaddlePoint_logSaddlePoint hα)

/-- Any $\bm{\tau}$ satisfying `C.IsLogSaddlePoint α τ` equals `C.logSaddlePoint α`. -/
theorem eq_logSaddlePoint_of_isLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α τ : Fin (m - 1) → ℝ} (hτ : C.IsLogSaddlePoint α τ) : τ = C.logSaddlePoint α := by
  unfold logSaddlePoint; split_ifs with hex
  exacts [C.eq_of_isLogSaddlePoint hτ (Classical.choose_spec hex), False.elim (hex ⟨τ, hτ⟩)]

/-- Characterization `C.IsLogSaddlePoint α τ ↔ τ = C.logSaddlePoint α` on $(0, 1)^{m-1}$. -/
theorem isLogSaddlePoint_iff_eq_logSaddlePoint {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (τ : Fin (m - 1) → ℝ) : C.IsLogSaddlePoint α τ ↔ τ = C.logSaddlePoint α :=
  ⟨C.eq_logSaddlePoint_of_isLogSaddlePoint, fun h ↦ h ▸ C.isLogSaddlePoint_logSaddlePoint hα⟩

/-- Every coordinate of `C.saddlePoint α` is strictly positive. -/
theorem saddlePoint_pos {m : ℕ} [NeZero m] (C : Culture m) (α : Fin (m - 1) → ℝ)
    (j : Fin (m - 1)) : 0 < C.saddlePoint α j := by rw [saddlePoint_apply]; exact Real.exp_pos _

/-- Coordinatewise logarithm of `C.saddlePoint α` recovers `C.logSaddlePoint α`. -/
theorem log_saddlePoint {m : ℕ} [NeZero m] (C : Culture m) (α : Fin (m - 1) → ℝ)
    (j : Fin (m - 1)) : Real.log (C.saddlePoint α j) = C.logSaddlePoint α j := by
  rw [saddlePoint_apply]; exact Real.log_exp _

/-- For any generic culture $C$, every coordinate of $\nabla K(\bm{\tau})$ is strictly positive. -/
theorem cumulantGrad_pos {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    (τ : Fin (m - 1) → ℝ) (j : Fin (m - 1)) : 0 < C.cumulantGrad τ j := by
  have hpos : ∀ X, 0 < C.charPoly.coeff (indicatorExponents X) := fun X ↦
    C.coeff_charPoly_indicatorExponents X ▸ C.subsetProb_pos_of_isGeneric X
  rw [Culture.cumulantGrad_apply, charSeries_def]
  exact cumulantGrad_pos_of_subsetSupportedPos hpos
    (fun _ hn ↦ C.coeff_charPoly_eq_zero_of_notMem_range hn) τ j

/-- For $m \ge 2$ and generic $C$, $\nabla K(\bm{\tau})$ never vanishes on $\mathbb{R}^{m-1}$. -/
theorem cumulantGrad_ne_zero {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    (hm : 2 ≤ m) (τ : Fin (m - 1) → ℝ) : C.cumulantGrad τ ≠ 0 := fun hzero ↦ by
  have hpos := C.cumulantGrad_pos τ ⟨0, by omega⟩
  rw [hzero, Pi.zero_apply] at hpos; exact lt_irrefl 0 hpos

/-- Tilted cumulant generating function $K_{\bm{s}}(\bm{t})$ of $\bm{X}^{(\bm{s})}$ under $C$. -/
noncomputable def tiltedCumulantGF {m : ℕ} [NeZero m] (C : Culture m) (s t : Fin (m - 1) → ℝ) : ℝ :=
  Real.log (∑' n : Fin (m - 1) →₀ ℕ,
    C.charSeries.boltzmannProb s n * Real.exp (∑ j : Fin (m - 1), (n j : ℝ) * t j))

/-- Unfolding definition of `Culture.tiltedCumulantGF`. -/
theorem tiltedCumulantGF_def {m : ℕ} [NeZero m] (C : Culture m) (s t : Fin (m - 1) → ℝ) :
    C.tiltedCumulantGF s t = Real.log (∑' n : Fin (m - 1) →₀ ℕ,
      C.charSeries.boltzmannProb s n * Real.exp (∑ j : Fin (m - 1), (n j : ℝ) * t j)) := by rfl

/-- Shift identity $K_{\bm{s}}(\bm{t}) = K(\bm{s} + \bm{t}) - \log P(e^{\bm{s}})$. -/
theorem tiltedCumulantGF_eq {m : ℕ} [NeZero m] (C : Culture m) (s t : Fin (m - 1) → ℝ) :
    C.tiltedCumulantGF s t =
      C.cumulantGF (s + t) - Real.log (C.charSeries.evalReal (Real.expVec s)) := by
  rw [tiltedCumulantGF_def, ← cumulantGF_add_sub C.charSeries_ne_zero
    (C.onClosedPolydisc_charSeries _) (C.onClosedPolydisc_charSeries _),
    ← Culture.cumulantGF_def, MvPowerSeries.cumulantGF_def]

@[simp] theorem tiltedCumulantGF_zero_left {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) : C.tiltedCumulantGF 0 t = C.cumulantGF t := by
  rw [C.tiltedCumulantGF_eq, zero_add, Real.expVec_zero, C.evalReal_one_charSeries, Real.log_one,
    sub_zero]

/-- Coordinate derivative of $K_{\bm{s}}$ at $\bm{t} = \bm{0}$ recovers `C.cumulantGrad s j`. -/
theorem hasDerivAt_tiltedCumulantGF_zero_update {m : ℕ} [NeZero m] (C : Culture m)
    (s : Fin (m - 1) → ℝ) (j : Fin (m - 1)) :
    HasDerivAt (fun u : ℝ ↦ C.tiltedCumulantGF s (Function.update 0 j u))
      (C.cumulantGrad s j) 0 := by
  have hfun : (fun u : ℝ ↦ C.tiltedCumulantGF s (Function.update 0 j u)) = fun u ↦
      C.cumulantGF (Function.update s j (s j + u)) -
        Real.log (C.charSeries.evalReal (Real.expVec s)) := by
    ext u; rw [C.tiltedCumulantGF_eq]; congr 2; ext k; by_cases hkj : k = j <;> simp [hkj]
  rw [hfun]
  have hbase : HasDerivAt (fun x : ℝ ↦ C.cumulantGF (Function.update s j x))
      (C.cumulantGrad s j) (s j + 0) := by rw [add_zero]; exact C.hasDerivAt_cumulantGF_update s j
  have hcomp := hbase.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add (s j))
  rw [mul_one] at hcomp; exact hcomp.sub_const _

end Culture

export Culture (continuous_cumulantGF hasDerivAt_cumulantGF_update
  tendsto_cumulantGF_sub_cocompact_atTop existsUnique_isLogSaddlePoint logSaddlePoint saddlePoint
  saddlePoint_def saddlePoint_apply isLogSaddlePoint_logSaddlePoint cumulantGrad_logSaddlePoint
  eq_logSaddlePoint_of_isLogSaddlePoint isLogSaddlePoint_iff_eq_logSaddlePoint saddlePoint_pos
  log_saddlePoint cumulantGrad_pos cumulantGrad_ne_zero tiltedCumulantGF tiltedCumulantGF_def
  tiltedCumulantGF_eq tiltedCumulantGF_zero_left hasDerivAt_tiltedCumulantGF_zero_update)

/-! ### 3. Active Transformed Polynomials, Lemma 2, and Supercriticality Reduction -/

/-- Canonical order-preserving bijection between `Fin (X ∪ Y).card` and `↥(X ∪ Y)`. -/
noncomputable def activeCandOrderIso {d : ℕ} (X Y : Finset (Fin d)) :
    Fin (X ∪ Y).card ≃o ↥(X ∪ Y) := (X ∪ Y).orderIsoOfFin rfl

/-- Zero-padding a vector defined on `↥(X ∪ Y)` to all `Fin d`. -/
def padActiveZero {d : ℕ} (X Y : Finset (Fin d)) (τ : ↥(X ∪ Y) → ℝ) (j : Fin d) : ℝ :=
  if h : j ∈ X ∪ Y then τ ⟨j, h⟩ else 0

@[simp] theorem padActiveZero_of_mem {d : ℕ} (X Y : Finset (Fin d)) (τ : ↥(X ∪ Y) → ℝ)
    {j : Fin d} (hj : j ∈ X ∪ Y) : padActiveZero X Y τ j = τ ⟨j, hj⟩ := by simp [padActiveZero, hj]

@[simp] theorem padActiveZero_of_notMem {d : ℕ} (X Y : Finset (Fin d)) (τ : ↥(X ∪ Y) → ℝ)
    {j : Fin d} (hj : j ∉ X ∪ Y) : padActiveZero X Y τ j = 0 := by simp [padActiveZero, hj]

private noncomputable def activeTransformedSubset {d : ℕ} (X Y S : Finset (Fin d)) :
    Finset (Fin (X ∪ Y).card) :=
  Finset.univ.filter fun i ↦ transformedExponents X Y S (activeCandOrderIso X Y i).1 = 1

/-- Active-variable multi-index obtained by restricting `transformedExponents X Y S` to `X ∪ Y`. -/
noncomputable def activeTransformedExponents {d : ℕ} (X Y S : Finset (Fin d)) :
    Fin (X ∪ Y).card →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ transformedExponents X Y S (activeCandOrderIso X Y i).1

@[simp, grind =] theorem activeTransformedExponents_apply {d : ℕ} (X Y S : Finset (Fin d))
    (i : Fin (X ∪ Y).card) : activeTransformedExponents X Y S i =
      transformedExponents X Y S (activeCandOrderIso X Y i).1 := by rfl

private theorem activeTransformedExponents_eq_indicatorExponents {d : ℕ} (X Y S : Finset (Fin d)) :
    activeTransformedExponents X Y S = indicatorExponents (activeTransformedSubset X Y S) := by
  ext i; simp only [activeTransformedExponents_apply, indicatorExponents_apply,
    activeTransformedSubset, Finset.mem_filter, Finset.mem_univ, true_and,
    transformedExponents_apply]; split_ifs <;> simp_all

private theorem prod_activeTransformedExponents_eq {d : ℕ} (X Y S : Finset (Fin d))
    (τ : ↥(X ∪ Y) → ℝ) : (∏ l : Fin (X ∪ Y).card,
      Real.exp (τ (activeCandOrderIso X Y l)) ^ activeTransformedExponents X Y S l) =
    ∏ k : Fin d, Real.expVec (padActiveZero X Y τ) k ^ transformedExponents X Y S k := by
  have hsplit : (∏ k : Fin d, Real.expVec (padActiveZero X Y τ) k ^ transformedExponents X Y S k) =
      ∏ k ∈ X ∪ Y, Real.expVec (padActiveZero X Y τ) k ^ transformedExponents X Y S k := by
    symm; refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_union, not_or] at hk; simp [hk.1, hk.2]
  rw [hsplit, ← Finset.prod_coe_sort (X ∪ Y)]
  have hrhs : (∏ k : ↥(X ∪ Y),
        Real.expVec (padActiveZero X Y τ) k.1 ^ transformedExponents X Y S k.1) =
      ∏ k : ↥(X ∪ Y), Real.exp (τ k) ^ transformedExponents X Y S k.1 :=
    Finset.prod_congr rfl fun k _ ↦ by rw [Real.expVec_apply, padActiveZero_of_mem _ _ _ k.2]
  rw [hrhs]; simp_rw [activeTransformedExponents_apply]
  exact Equiv.prod_comp (activeCandOrderIso X Y).toEquiv fun k : ↥(X ∪ Y) ↦
    Real.exp (τ k) ^ transformedExponents X Y S k.1

/-- Multi-index threshold in `Fin (X ∪ Y).card →₀ ℕ` for mixed-outcome coefficient extraction. -/
noncomputable def activeMixedThresholdIndex {m : ℕ} (α : Fin (m - 1) → ℝ)
    (X Y : Finset (Fin (m - 1))) (n : ℕ) : Fin (X ∪ Y).card →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ if (activeCandOrderIso X Y i).1 ∈ X then
      Int.toNat (⌈complementThreshold α (activeCandOrderIso X Y i).1 * (n : ℝ)⌉ - 1)
    else Int.toNat ⌊α (activeCandOrderIso X Y i).1 * (n : ℝ)⌋

@[simp, grind =] theorem activeMixedThresholdIndex_apply {m : ℕ} (α : Fin (m - 1) → ℝ)
    (X Y : Finset (Fin (m - 1))) (n : ℕ) (i : Fin (X ∪ Y).card) :
    activeMixedThresholdIndex α X Y n i = if (activeCandOrderIso X Y i).1 ∈ X then
        Int.toNat (⌈complementThreshold α (activeCandOrderIso X Y i).1 * (n : ℝ)⌉ - 1)
      else Int.toNat ⌊α (activeCandOrderIso X Y i).1 * (n : ℝ)⌋ := by rfl

namespace Culture

/-- Active-variable transformed characteristic polynomial on $\mathcal{X} \cup \mathcal{Y}$. -/
noncomputable def activeTransformedCharPoly {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) : MvPolynomial (Fin (X ∪ Y).card) ℝ :=
  ∑ S, MvPolynomial.monomial (activeTransformedExponents X Y S) (C.subsetProb S)

/-- Unfolding definition of `Culture.activeTransformedCharPoly`. -/
theorem activeTransformedCharPoly_def {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) : C.activeTransformedCharPoly X Y =
      ∑ S, MvPolynomial.monomial (activeTransformedExponents X Y S) (C.subsetProb S) := by rfl

/-- Active-variable transformed characteristic formal power series in `(X ∪ Y).card` variables. -/
noncomputable def activeTransformedCharSeries {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) : MvPowerSeries (Fin (X ∪ Y).card) ℝ :=
  (C.activeTransformedCharPoly X Y : MvPowerSeries (Fin (X ∪ Y).card) ℝ)

/-- Unfolding definition of `Culture.activeTransformedCharSeries`. -/
theorem activeTransformedCharSeries_def {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) : C.activeTransformedCharSeries X Y =
      (C.activeTransformedCharPoly X Y : MvPowerSeries (Fin (X ∪ Y).card) ℝ) := by rfl

private theorem coeff_activeTransformedCharPoly_eq_zero_of_notMem_range {m : ℕ} [NeZero m]
    (C : Culture m) (X Y : Finset (Fin (m - 1))) {n : Fin (X ∪ Y).card →₀ ℕ}
    (hn : n ∉ Set.range indicatorExponents) : (C.activeTransformedCharPoly X Y).coeff n = 0 := by
  rw [activeTransformedCharPoly_def, MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [activeTransformedExponents_eq_indicatorExponents, MvPolynomial.coeff_monomial,
    ite_eq_right_iff]; exact fun heq ↦ False.elim (hn ⟨activeTransformedSubset X Y S, heq⟩)

/-- Every subset monomial of `C.activeTransformedCharPoly X Y` has positive coefficient. -/
theorem coeff_activeTransformedCharPoly_pos {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) (T : Finset (Fin (X ∪ Y).card)) :
    0 < (C.activeTransformedCharPoly X Y).coeff (indicatorExponents T) := by
  classical
  let S₀ : Finset (Fin (m - 1)) := (T.image fun i ↦ (activeCandOrderIso X Y i).1) ∩ X ∪
    ((Finset.univ \ T).image fun i ↦ (activeCandOrderIso X Y i).1) ∩ Y
  have hS₀ : activeTransformedSubset X Y S₀ = T := by
    ext i; simp only [activeTransformedSubset, Finset.mem_filter, Finset.mem_univ, true_and,
      transformedExponents_apply]; set k := activeCandOrderIso X Y i
    have hk_inj : ∀ i', (activeCandOrderIso X Y i').1 = k.1 ↔ i' = i := fun i' ↦
      ⟨fun h ↦ (activeCandOrderIso X Y).injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
    rcases Finset.mem_union.mp k.2 with hkX | hkY
    · have hmem : k.1 ∈ S₀ ↔ i ∈ T := by simp [S₀, hkX, Finset.disjoint_left.mp hXY hkX, hk_inj]
      simp only [hkX, hmem, ↓reduceIte]; by_cases hi : i ∈ T <;> simp [hi]
    · have hkX' : k.1 ∉ X := Finset.disjoint_right.mp hXY hkY
      have hmem : k.1 ∈ S₀ ↔ i ∉ T := by simp [S₀, hkX', hkY, hk_inj]
      simp only [hkX', hkY, hmem, ↓reduceIte]; by_cases hi : i ∈ T <;> simp [hi]
  rw [activeTransformedCharPoly_def, MvPolynomial.coeff_sum]
  have hterm : 0 < (MvPolynomial.monomial (activeTransformedExponents X Y S₀)
      (C.subsetProb S₀)).coeff (indicatorExponents T) := by
    rw [activeTransformedExponents_eq_indicatorExponents, hS₀, MvPolynomial.coeff_monomial]
    simpa using C.subsetProb_pos_of_isGeneric S₀
  refine lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun S ↦
    (MvPolynomial.monomial (activeTransformedExponents X Y S) (C.subsetProb S)).coeff
      (indicatorExponents T)) (fun S _ ↦ ?_) (Finset.mem_univ S₀))
  rw [MvPolynomial.coeff_monomial]; split_ifs <;> [exact C.subsetProb_nonneg S; exact le_rfl]

/-- `C.activeTransformedCharSeries X Y` has non-negative coefficients. -/
instance instHasNonnegCoeffsActiveTransformedCharSeries {m : ℕ} [NeZero m]
    (C : Culture m) (X Y : Finset (Fin (m - 1))) :
    (C.activeTransformedCharSeries X Y).HasNonnegCoeffs where
  coeff_nonneg n := by
    rw [activeTransformedCharSeries_def, MvPolynomial.coeff_coe, activeTransformedCharPoly_def,
      MvPolynomial.coeff_sum]; refine Finset.sum_nonneg fun S _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]; split_ifs <;> [exact C.subsetProb_nonneg S; exact le_rfl]

/-- `C.activeTransformedCharSeries X Y` has full rank for disjoint $X, Y$ and generic $C$. -/
theorem hasFullRank_activeTransformedCharSeries {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) :
    (C.activeTransformedCharSeries X Y).HasFullRank :=
  activeTransformedCharSeries_def C X Y ▸
    hasFullRank_of_subsetSupportedPos (C.coeff_activeTransformedCharPoly_pos hXY)

/-- `C.activeTransformedCharSeries X Y` is aperiodic for disjoint $X, Y$ and generic $C$. -/
theorem isAperiodic_activeTransformedCharSeries {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) :
    (C.activeTransformedCharSeries X Y).IsAperiodic :=
  activeTransformedCharSeries_def C X Y ▸
    isAperiodic_of_subsetSupportedPos (C.coeff_activeTransformedCharPoly_pos hXY)

/-- Exponential evaluations of `activeTransformedCharSeries` and `transformedCharSeries` agree. -/
theorem evalReal_activeTransformedCharSeries_expVec {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : ↥(X ∪ Y) → ℝ) :
    (C.activeTransformedCharSeries X Y).evalReal
        (Real.expVec fun i ↦ τ (activeCandOrderIso X Y i)) =
      (C.transformedCharSeries X Y).evalReal (Real.expVec (padActiveZero X Y τ)) := by
  rw [activeTransformedCharSeries_def, evalReal_coe_mvPolynomial, activeTransformedCharPoly_def,
    map_sum, C.evalReal_transformedCharSeries_expVec]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [MvPolynomial.eval_monomial]; congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    ← prod_activeTransformedExponents_eq]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Real.expVec_apply]

/-- Cumulant gradient compatibility between active and full transformed series. -/
theorem cumulantGrad_activeTransformedCharSeries_apply {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : ↥(X ∪ Y) → ℝ) (i : Fin (X ∪ Y).card) :
    (C.activeTransformedCharSeries X Y).cumulantGrad
        (fun i' ↦ τ (activeCandOrderIso X Y i')) i =
      (C.transformedCharSeries X Y).cumulantGrad (padActiveZero X Y τ)
        (activeCandOrderIso X Y i).1 := by
  classical
  let F : Finset (Fin (X ∪ Y).card →₀ ℕ) := Finset.univ.image (activeTransformedExponents X Y)
  rw [MvPowerSeries.cumulantGrad_apply, MvPowerSeries.cumulantGrad_apply,
    C.tsum_boltzmannProb_transformedCharSeries_mul]
  have hrew : (fun n ↦ (C.activeTransformedCharSeries X Y).boltzmannProb
        (fun i' ↦ τ (activeCandOrderIso X Y i')) n * (n i : ℝ)) = fun n ↦
      (MvPowerSeries.coeff n (C.activeTransformedCharSeries X Y) *
        ((∏ l, Real.exp (τ (activeCandOrderIso X Y l)) ^ n l) * (n i : ℝ))) /
        (C.activeTransformedCharSeries X Y).evalReal
          (Real.expVec fun i' ↦ τ (activeCandOrderIso X Y i')) := by
    ext n; rw [boltzmannProb_def, boltzmannWeight_eq_coeff_mul_prod_exp]; ring
  rw [hrew, tsum_div_const, C.evalReal_activeTransformedCharSeries_expVec]; congr 1
  rw [tsum_eq_sum (s := F)]
  · simp_rw [activeTransformedCharSeries_def, MvPolynomial.coeff_coe, activeTransformedCharPoly_def,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_eq_single (activeTransformedExponents X Y S)]
    · simp only [↓reduceIte]
      rw [prod_activeTransformedExponents_eq, activeTransformedExponents_apply]; ring
    · intro n _ hne; simp [hne.symm]
    · intro hn; exact False.elim (hn (Finset.mem_image_of_mem _ (Finset.mem_univ S)))
  · intro n hn
    have hz : MvPowerSeries.coeff n (C.activeTransformedCharSeries X Y) = 0 := by
      rw [activeTransformedCharSeries_def, MvPolynomial.coeff_coe, activeTransformedCharPoly_def,
        MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun S _ ↦ ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      exact fun heq ↦ False.elim (hn (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ S)))
    rw [hz, zero_mul]

/-- Outside `X ∪ Y`, the cumulant gradient of `C.transformedCharSeries X Y` vanishes. -/
theorem cumulantGrad_transformedCharSeries_of_notMem {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : Fin (m - 1) → ℝ) {j : Fin (m - 1)} (hj : j ∉ X ∪ Y) :
    (C.transformedCharSeries X Y).cumulantGrad τ j = 0 := by
  rw [MvPowerSeries.cumulantGrad_apply, C.tsum_boltzmannProb_transformedCharSeries_mul]
  have hzero : (∑ S : Finset (Fin (m - 1)), C.subsetProb S *
      (∏ k : Fin (m - 1), Real.expVec τ k ^ transformedExponents X Y S k) *
      (transformedExponents X Y S j : ℝ)) = 0 := Finset.sum_eq_zero fun S _ ↦ by
    have hj' := hj; rw [Finset.mem_union, not_or] at hj'; simp [hj'.1, hj'.2]
  rw [hzero, zero_div]

/-- Predicate that $\tilde{\bm{\tau}}$ is a log saddle point on $(\mathcal{X}, \mathcal{Y})$. -/
def IsTransformedLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (α : Fin (m - 1) → ℝ) (τ : ↥(X ∪ Y) → ℝ) : Prop :=
  (C.transformedCharSeries X Y).cumulantGrad (padActiveZero X Y τ) = transformedThreshold α X Y

@[simp, grind =] theorem isTransformedLogSaddlePoint_iff {m : ℕ} [NeZero m] {C : Culture m}
    {X Y : Finset (Fin (m - 1))} {α : Fin (m - 1) → ℝ} {τ : ↥(X ∪ Y) → ℝ} :
    C.IsTransformedLogSaddlePoint X Y α τ ↔
      (C.transformedCharSeries X Y).cumulantGrad (padActiveZero X Y τ) =
        transformedThreshold α X Y := by rfl

/-- Equivalence between `IsTransformedLogSaddlePoint` and the active cumulant gradient equation. -/
theorem isTransformedLogSaddlePoint_iff_active {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (α : Fin (m - 1) → ℝ) (τ : ↥(X ∪ Y) → ℝ) :
    C.IsTransformedLogSaddlePoint X Y α τ ↔
      (C.activeTransformedCharSeries X Y).cumulantGrad (fun i ↦ τ (activeCandOrderIso X Y i)) =
        fun i ↦ transformedThreshold α X Y (activeCandOrderIso X Y i).1 := by
  rw [isTransformedLogSaddlePoint_iff]
  refine ⟨fun h ↦ by ext i; rw [C.cumulantGrad_activeTransformedCharSeries_apply, h], fun h ↦ ?_⟩
  ext j; by_cases hj : j ∈ X ∪ Y
  · have hc := congr_fun h ((activeCandOrderIso X Y).symm ⟨j, hj⟩)
    rwa [C.cumulantGrad_activeTransformedCharSeries_apply, OrderIso.apply_symm_apply] at hc
  · rw [C.cumulantGrad_transformedCharSeries_of_notMem X Y _ hj, transformedThreshold_apply]
    rw [Finset.mem_union, not_or] at hj; simp [hj.1, hj.2]

/-- Existence and uniqueness of the transformed log saddle on $\mathcal{X} \cup \mathcal{Y}$. -/
theorem existsUnique_isTransformedLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y)
    {α : Fin (m - 1) → ℝ} (hα : ∀ k : Fin (m - 1), α k ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! τ : ↥(X ∪ Y) → ℝ, C.IsTransformedLogSaddlePoint X Y α τ := by
  have hlam : ∀ i : Fin (X ∪ Y).card,
      transformedThreshold α X Y (activeCandOrderIso X Y i).1 ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    rw [transformedThreshold_apply]; set k := activeCandOrderIso X Y i
    rcases Finset.mem_union.mp k.2 with hkX | hkY
    · simp only [hkX, ↓reduceIte, complementThreshold_apply, Set.mem_Ioo]
      exact ⟨sub_pos.mpr (hα k.1).2, sub_lt_self 1 (hα k.1).1⟩
    · simp only [Finset.disjoint_right.mp hXY hkY, hkY, ↓reduceIte]; exact hα k.1
  obtain ⟨u, hu, hunique⟩ := existsUnique_cumulantGrad_eq_of_subsetSupportedPos
    (C.coeff_activeTransformedCharPoly_pos hXY)
    (fun _ hn ↦ C.coeff_activeTransformedCharPoly_eq_zero_of_notMem_range X Y hn) hlam
  let τ₀ : ↥(X ∪ Y) → ℝ := fun k ↦ u ((activeCandOrderIso X Y).symm k)
  have hcomp : (fun i ↦ τ₀ (activeCandOrderIso X Y i)) = u := by ext i; simp [τ₀]
  refine ⟨τ₀, ?_, fun τ' hτ' ↦ ?_⟩
  · dsimp only
    rw [C.isTransformedLogSaddlePoint_iff_active, hcomp, activeTransformedCharSeries_def]; exact hu
  · dsimp only at hτ'
    rw [C.isTransformedLogSaddlePoint_iff_active, activeTransformedCharSeries_def] at hτ'
    ext k; simpa [τ₀] using congr_fun (hunique _ hτ') ((activeCandOrderIso X Y).symm k)

/-- Transformed log saddle point on $\mathcal{X} \cup \mathcal{Y}$. -/
noncomputable def transformedLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (α : Fin (m - 1) → ℝ) : ↥(X ∪ Y) → ℝ :=
  @dite _ (∃ τ : ↥(X ∪ Y) → ℝ, C.IsTransformedLogSaddlePoint X Y α τ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Transformed multiplicative saddle point $\tilde{\bm{\zeta}} = e^{\tilde{\bm{\tau}}}$. -/
noncomputable def transformedSaddlePoint {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (α : Fin (m - 1) → ℝ) : ↥(X ∪ Y) → ℝ :=
  fun k ↦ Real.exp (C.transformedLogSaddlePoint X Y α k)

/-- Unfolding definition of `Culture.transformedSaddlePoint`. -/
theorem transformedSaddlePoint_def {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (α : Fin (m - 1) → ℝ) :
    C.transformedSaddlePoint X Y α = fun k ↦ Real.exp (C.transformedLogSaddlePoint X Y α k) := by
  rfl

@[simp, grind =] theorem transformedSaddlePoint_apply {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (α : Fin (m - 1) → ℝ) (k : ↥(X ∪ Y)) :
    C.transformedSaddlePoint X Y α k = Real.exp (C.transformedLogSaddlePoint X Y α k) := by rfl

/-- Every coordinate of `C.transformedSaddlePoint X Y α` is strictly positive. -/
theorem transformedSaddlePoint_pos {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (α : Fin (m - 1) → ℝ) (k : ↥(X ∪ Y)) :
    0 < C.transformedSaddlePoint X Y α k := by
  rw [transformedSaddlePoint_apply]; exact Real.exp_pos _

/-- Coordinatewise logarithm of `C.transformedSaddlePoint X Y α` recovers
`C.transformedLogSaddlePoint X Y α`. -/
theorem log_transformedSaddlePoint {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (α : Fin (m - 1) → ℝ) (k : ↥(X ∪ Y)) :
    Real.log (C.transformedSaddlePoint X Y α k) = C.transformedLogSaddlePoint X Y α k := by
  rw [transformedSaddlePoint_apply]; exact Real.log_exp _

/-- `C.transformedLogSaddlePoint X Y α` satisfies `C.IsTransformedLogSaddlePoint X Y α`. -/
theorem isTransformedLogSaddlePoint_transformedLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y)
    {α : Fin (m - 1) → ℝ} (hα : ∀ k : Fin (m - 1), α k ∈ Set.Ioo (0 : ℝ) 1) :
    C.IsTransformedLogSaddlePoint X Y α (C.transformedLogSaddlePoint X Y α) := by
  unfold transformedLogSaddlePoint; split_ifs with hex
  exacts [Classical.choose_spec hex,
    False.elim (hex (C.existsUnique_isTransformedLogSaddlePoint hXY hα).exists)]

/-- Uniqueness characterization of `C.transformedLogSaddlePoint X Y α`. -/
theorem eq_transformedLogSaddlePoint_of_isTransformedLogSaddlePoint {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y)
    {α : Fin (m - 1) → ℝ} {τ : ↥(X ∪ Y) → ℝ}
    (hτ : C.IsTransformedLogSaddlePoint X Y α τ) : τ = C.transformedLogSaddlePoint X Y α := by
  unfold transformedLogSaddlePoint; split_ifs with hex
  · have hspec := Classical.choose_spec hex
    rw [C.isTransformedLogSaddlePoint_iff_active, activeTransformedCharSeries_def] at hτ hspec
    have := hasNonnegCoeffs_of_subsetSupportedPos (C.coeff_activeTransformedCharPoly_pos hXY)
      (fun _ hn ↦ C.coeff_activeTransformedCharPoly_eq_zero_of_notMem_range X Y hn)
    have hinj := cumulantGrad_injective_of_hasFullRank
      (ne_zero_of_subsetSupportedPos (C.coeff_activeTransformedCharPoly_pos hXY))
      (hasFullRank_of_subsetSupportedPos (C.coeff_activeTransformedCharPoly_pos hXY))
      (hτ.trans hspec.symm)
    ext k; simpa using congr_fun hinj ((activeCandOrderIso X Y).symm k)
  · exact False.elim (hex ⟨τ, hτ⟩)

/-- `IsTransformedLogSaddlePoint` iff equality with `transformedLogSaddlePoint`. -/
theorem isTransformedLogSaddlePoint_iff_eq_transformedLogSaddlePoint {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y)
    {α : Fin (m - 1) → ℝ} (hα : ∀ k : Fin (m - 1), α k ∈ Set.Ioo (0 : ℝ) 1) (τ : ↥(X ∪ Y) → ℝ) :
    C.IsTransformedLogSaddlePoint X Y α τ ↔ τ = C.transformedLogSaddlePoint X Y α :=
  ⟨C.eq_transformedLogSaddlePoint_of_isTransformedLogSaddlePoint hXY,
    fun h ↦ h ▸ C.isTransformedLogSaddlePoint_transformedLogSaddlePoint hXY hα⟩

/-- At $(\mathcal{A}, \emptyset)$, `transformedLogSaddlePoint` coincides with `C.logSaddlePoint`. -/
theorem transformedLogSaddlePoint_univ_empty {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α : Fin (m - 1) → ℝ} (hα : ∀ k : Fin (m - 1), α k ∈ Set.Ioo (0 : ℝ) 1)
    (k : ↥((Finset.univ : Finset (Fin (m - 1))) ∪ ∅)) :
    C.transformedLogSaddlePoint Finset.univ ∅ α k = C.logSaddlePoint α k.1 := by
  let τ₀ : ↥((Finset.univ : Finset (Fin (m - 1))) ∪ ∅) → ℝ := fun l ↦ C.logSaddlePoint α l.1
  have hpad : padActiveZero Finset.univ ∅ τ₀ = C.logSaddlePoint α := by
    ext j; rw [padActiveZero_of_mem _ _ _ (Finset.mem_union_left _ (Finset.mem_univ j))]
  have hτ₀ : C.IsTransformedLogSaddlePoint Finset.univ ∅ α τ₀ := by
    rw [isTransformedLogSaddlePoint_iff, hpad, transformedCharSeries_univ_empty,
      transformedThreshold_univ_empty, ← Culture.cumulantGrad_def]
    exact C.cumulantGrad_logSaddlePoint hα
  exact (congr_fun (C.eq_transformedLogSaddlePoint_of_isTransformedLogSaddlePoint
    (Finset.disjoint_empty_right _) hτ₀) k).symm

/-- At $(\mathcal{A}, \emptyset)$, `transformedSaddlePoint` coincides with `C.saddlePoint`. -/
theorem transformedSaddlePoint_univ_empty {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α : Fin (m - 1) → ℝ} (hα : ∀ k : Fin (m - 1), α k ∈ Set.Ioo (0 : ℝ) 1)
    (k : ↥((Finset.univ : Finset (Fin (m - 1))) ∪ ∅)) :
    C.transformedSaddlePoint Finset.univ ∅ α k = C.saddlePoint α k.1 := by
  rw [transformedSaddlePoint_apply, C.transformedLogSaddlePoint_univ_empty hα k, saddlePoint_apply]

/-- Membership equivalence $(X \setminus \{j\}) \cup (Y \cup \{j\}) = X \cup Y$ when $j \in X$. -/
theorem mem_erase_union_insert {d : ℕ} {X Y : Finset (Fin d)} {j l : Fin d} (hj : j ∈ X) :
    l ∈ X.erase j ∪ insert j Y ↔ l ∈ X ∪ Y := by
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
  by_cases hlj : l = j
  · subst hlj; simp [hj]
  · simp [hlj]

/-- Coordinate negation law for `transformedLogSaddlePoint` when moving $j \in X$ to $Y$. -/
theorem transformedLogSaddlePoint_erase_insert_apply {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) {j : Fin (m - 1)} (hj : j ∈ X)
    {α : Fin (m - 1) → ℝ} (hα : ∀ l : Fin (m - 1), α l ∈ Set.Ioo (0 : ℝ) 1)
    (k : ↥(X.erase j ∪ insert j Y)) :
    C.transformedLogSaddlePoint (X.erase j) (insert j Y) α k = if k.1 = j then
        -C.transformedLogSaddlePoint X Y α ⟨k.1, (mem_erase_union_insert hj).mp k.2⟩
      else C.transformedLogSaddlePoint X Y α ⟨k.1, (mem_erase_union_insert hj).mp k.2⟩ := by
  set τ := C.transformedLogSaddlePoint X Y α
  let τ' : ↥(X.erase j ∪ insert j Y) → ℝ := fun l ↦
    if l.1 = j then -τ ⟨l.1, (mem_erase_union_insert hj).mp l.2⟩
    else τ ⟨l.1, (mem_erase_union_insert hj).mp l.2⟩
  have hpad : padActiveZero (X.erase j) (insert j Y) τ' =
      Function.update (padActiveZero X Y τ) j (-padActiveZero X Y τ j) := by
    ext l; by_cases hlj : l = j
    · subst l; have hjU : j ∈ X ∪ Y := Finset.mem_union_left Y hj
      rw [Function.update_self, padActiveZero_of_mem _ _ _ ((mem_erase_union_insert hj).mpr hjU),
        padActiveZero_of_mem _ _ _ hjU]; simp [τ']
    · rw [Function.update_of_ne hlj]; by_cases hlU : l ∈ X ∪ Y
      · rw [padActiveZero_of_mem _ _ _ ((mem_erase_union_insert hj).mpr hlU),
          padActiveZero_of_mem _ _ _ hlU]; simp [τ', hlj]
      · rw [padActiveZero_of_notMem _ _ _ (fun h ↦ hlU ((mem_erase_union_insert hj).mp h)),
          padActiveZero_of_notMem _ _ _ hlU]
  have hdisj' := Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_erase j X, hXY.mono_left (Finset.erase_subset _ _)⟩
  have hτ' : C.IsTransformedLogSaddlePoint (X.erase j) (insert j Y) α τ' := by
    rw [isTransformedLogSaddlePoint_iff, hpad,
      C.cumulantGrad_transformedCharSeries_erase_insert_eq_iff α hj]
    exact C.isTransformedLogSaddlePoint_transformedLogSaddlePoint hXY hα
  exact (congr_fun
    (C.eq_transformedLogSaddlePoint_of_isTransformedLogSaddlePoint hdisj' hτ') k).symm

/-- Saddle-point coordinate inversion under transferring $j \in \mathcal{X}$ to $\mathcal{Y}$. -/
theorem transformedSaddlePoint_erase_insert_apply {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) {j : Fin (m - 1)} (hj : j ∈ X)
    {α : Fin (m - 1) → ℝ} (hα : ∀ l : Fin (m - 1), α l ∈ Set.Ioo (0 : ℝ) 1)
    (k : ↥(X.erase j ∪ insert j Y)) :
    C.transformedSaddlePoint (X.erase j) (insert j Y) α k =
      if k.1 ≠ j then C.transformedSaddlePoint X Y α ⟨k.1, (mem_erase_union_insert hj).mp k.2⟩
      else (C.transformedSaddlePoint X Y α ⟨k.1, (mem_erase_union_insert hj).mp k.2⟩)⁻¹ := by
  rw [transformedSaddlePoint_apply, C.transformedLogSaddlePoint_erase_insert_apply hXY hj hα k]
  by_cases hkj : k.1 = j <;> simp [hkj, Real.exp_neg]

private theorem transformedSaddlePoint_congr {m : ℕ} [NeZero m] (C : Culture m)
    {X₁ X₂ Y₁ Y₂ : Finset (Fin (m - 1))} (hX : X₁ = X₂) (hY : Y₂ = Y₁)
    (α : Fin (m - 1) → ℝ) (l : Fin (m - 1)) (hl₁ : l ∈ X₁ ∪ Y₁) :
    C.transformedSaddlePoint X₁ Y₁ α ⟨l, hl₁⟩ =
      C.transformedSaddlePoint X₂ Y₂ α ⟨l, hX ▸ hY.symm ▸ hl₁⟩ := by subst hX; subst hY; rfl

/-- Coefficient of `(C.activeTransformedCharPoly X Y ^ n)` at $l$ as a profile probability sum. -/
theorem coeff_activeTransformedCharPoly_pow_eq_profileProb {m : ℕ} [NeZero m] (C : Culture m)
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) (n : ℕ) (l : Fin (X ∪ Y).card →₀ ℕ) :
    ((C.activeTransformedCharPoly X Y) ^ n).coeff l =
      ∑ π ∈ Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦ ∀ i : Fin (X ∪ Y).card,
          (if (activeCandOrderIso X Y i).1 ∈ X then
            votersPreferringAdversary π (activeCandOrderIso X Y i).1
          else votersPreferringTarget π (activeCandOrderIso X Y i).1) = l i),
        C.profileProb n π := by
  have hrank_sum : C.activeTransformedCharPoly X Y = ∑ r : Equiv.Perm (Fin m),
      MvPolynomial.monomial (activeTransformedExponents X Y (adversariesAbove r)) (C.prob r) := by
    rw [activeTransformedCharPoly_def]; simp only [subsetProb_def, map_sum]
    rw [← Finset.sum_fiberwise Finset.univ adversariesAbove]
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun r hr ↦ by
      rw [(Finset.mem_filter.mp hr).2]
  have hpow : (C.activeTransformedCharPoly X Y) ^ n = ∑ π : Fin n → Equiv.Perm (Fin m),
      MvPolynomial.monomial (∑ v : Fin n, activeTransformedExponents X Y (adversariesAbove (π v)))
        (C.profileProb n π) := by
    have hc : (C.activeTransformedCharPoly X Y) ^ n =
        ∏ _v : Fin n, C.activeTransformedCharPoly X Y := by rw [Finset.prod_const, Finset.card_fin]
    rw [hc]; simp_rw [hrank_sum]; rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [profileProb_def]; induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih => rw [Finset.prod_insert hv, ih, MvPolynomial.monomial_mul_monomial,
        Finset.sum_insert hv, Finset.prod_insert hv]
  rw [hpow, MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
  have hexp : ∀ π : Fin n → Equiv.Perm (Fin m),
      (∑ v : Fin n, activeTransformedExponents X Y (adversariesAbove (π v))) = l ↔
      ∀ i : Fin (X ∪ Y).card, (if (activeCandOrderIso X Y i).1 ∈ X then
          votersPreferringAdversary π (activeCandOrderIso X Y i).1
        else votersPreferringTarget π (activeCandOrderIso X Y i).1) = l i := fun π ↦ by
    rw [Finsupp.ext_iff]; refine forall_congr' fun i ↦ ?_
    simp only [Finset.sum_apply', activeTransformedExponents_apply, transformedExponents_apply,
      mem_adversariesAbove_iff]; set k := activeCandOrderIso X Y i
    rcases Finset.mem_union.mp k.2 with hkX | hkY
    · simp only [hkX, ↓reduceIte]; rw [votersPreferringAdversary_def, Finset.card_filter]
    · simp only [Finset.disjoint_right.mp hXY hkY, hkY, ↓reduceIte]
      rw [votersPreferringTarget_def, Finset.card_filter]
  simp_rw [hexp]; rw [Finset.sum_filter]

/-- Symbolic coefficient extraction for `C.mixedOutcomeProb α n X Y`. -/
theorem mixedOutcomeProb_eq_coeff_divProdOneSub_of_pos {m : ℕ} [NeZero m] (C : Culture m)
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) {α : Fin (m - 1) → ℝ} {n : ℕ}
    (hX : ∀ k ∈ X, 0 < ⌈complementThreshold α k * (n : ℝ)⌉)
    (hY : ∀ k ∈ Y, 0 ≤ ⌊α k * (n : ℝ)⌋) :
    C.mixedOutcomeProb α n X Y = MvPowerSeries.coeff (activeMixedThresholdIndex α X Y n)
      ((C.activeTransformedCharSeries X Y) ^ n).divProdOneSub := by
  rw [Papers.arxiv_2505_06028.coeff_divProdOneSub]
  have hcast : ∀ l, MvPowerSeries.coeff l ((C.activeTransformedCharSeries X Y) ^ n) =
      ((C.activeTransformedCharPoly X Y) ^ n).coeff l := fun l ↦ by
    rw [activeTransformedCharSeries_def, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  let profExp : (Fin n → Equiv.Perm (Fin m)) → (Fin (X ∪ Y).card →₀ ℕ) := fun π ↦
    Finsupp.equivFunOnFinite.symm fun i ↦ if (activeCandOrderIso X Y i).1 ∈ X then
      votersPreferringAdversary π (activeCandOrderIso X Y i).1
    else votersPreferringTarget π (activeCandOrderIso X Y i).1
  have hprof (π : Fin n → Equiv.Perm (Fin m)) (i : Fin (X ∪ Y).card) : profExp π i =
      if (activeCandOrderIso X Y i).1 ∈ X then
        votersPreferringAdversary π (activeCandOrderIso X Y i).1
      else votersPreferringTarget π (activeCandOrderIso X Y i).1 := rfl
  have hcoeff : ∀ l, ((C.activeTransformedCharPoly X Y) ^ n).coeff l =
      ∑ π ∈ Finset.univ.filter (fun π ↦ profExp π = l), C.profileProb n π := fun l ↦ by
    rw [C.coeff_activeTransformedCharPoly_pow_eq_profileProb hXY]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext π; simp [profExp, Finsupp.ext_iff]
  simp_rw [hcast, hcoeff]; rw [← Finset.sum_biUnion]
  · rw [mixedOutcomeProb_def]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext π; simp only [Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_eq_right', Finsupp.le_def, activeMixedThresholdIndex_apply]
    refine ⟨fun ⟨hwins, hloses⟩ i ↦ ?_, fun hle ↦ ⟨fun k hkX ↦ ?_, fun k hkY ↦ ?_⟩⟩
    · rw [hprof]; set k := activeCandOrderIso X Y i
      rcases Finset.mem_union.mp k.2 with hkX | hkY
      · simp only [hkX, ↓reduceIte]
        exact (winsAgainst_iff_votersPreferringAdversary_le α π k.1
          (Int.ceil_pos.mp (hX k.1 hkX))).mp (hwins k.1 hkX)
      · simp only [Finset.disjoint_right.mp hXY hkY, ↓reduceIte]
        exact (Int.le_toNat (hY k.1 hkY)).mpr
          (Int.le_floor.mpr (by exact_mod_cast losesOrTiesAgainst_iff.mp (hloses k.1 hkY)))
    · have hb := hle ((activeCandOrderIso X Y).symm ⟨k, Finset.mem_union_left Y hkX⟩)
      rw [hprof] at hb
      simp only [activeCandOrderIso, OrderIso.apply_symm_apply, hkX, ↓reduceIte] at hb
      exact (winsAgainst_iff_votersPreferringAdversary_le α π k (Int.ceil_pos.mp (hX k hkX))).mpr hb
    · have hb := hle ((activeCandOrderIso X Y).symm ⟨k, Finset.mem_union_right X hkY⟩)
      rw [hprof] at hb; simp only [activeCandOrderIso, OrderIso.apply_symm_apply,
        Finset.disjoint_right.mp hXY hkY, ↓reduceIte] at hb
      exact losesOrTiesAgainst_iff.mpr
        (by exact_mod_cast Int.le_floor.mp ((Int.le_toNat (hY k hkY)).mp hb))
  · intro l₁ _ l₂ _ hne; change Disjoint _ _
    rw [Finset.disjoint_filter]; exact fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- Mixed-outcome coefficient extraction when $\bm{\alpha} \in (0, 1)^{m-1}$ and $n \ge 1$. -/
theorem mixedOutcomeProb_eq_coeff_divProdOneSub {m : ℕ} [NeZero m] (C : Culture m)
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y)
    {α : Fin (m - 1) → ℝ} (hα : ∀ k : Fin (m - 1), α k ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    C.mixedOutcomeProb α n X Y = MvPowerSeries.coeff (activeMixedThresholdIndex α X Y n)
      ((C.activeTransformedCharSeries X Y) ^ n).divProdOneSub := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  exact C.mixedOutcomeProb_eq_coeff_divProdOneSub_of_pos hXY
    (fun k _ ↦ by rw [Int.ceil_pos, complementThreshold_apply]
                  exact mul_pos (sub_pos.mpr (hα k).2) hn_pos)
    (fun k _ ↦ Int.floor_nonneg.mpr (mul_nonneg (hα k).1.le hn_pos.le))

private theorem neg_signs_sum_aux {m : ℕ} [NeZero m] (C : Culture m) (α : Fin (m - 1) → ℝ)
    (n : ℕ) (L : List (ℤ × Finset (Fin (m - 1)) × Finset (Fin (m - 1)))) :
    ((L.map fun t ↦ (-t.1, t.2.1, t.2.2)).map fun t ↦
      (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2).sum =
    -(L.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, Int.cast_neg, neg_mul, List.sum_cons, ih]; ring

/-- General finite supercriticality reduction for any disjoint pair $(\mathcal{X}, \mathcal{Y})$. -/
theorem exists_subcritical_signed_sum_mixedOutcomeProb {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) :
    ∃ L : List (ℤ × Finset (Fin (m - 1)) × Finset (Fin (m - 1))),
      (∀ t ∈ L, (t.1 = 1 ∨ t.1 = -1) ∧ Disjoint t.2.1 t.2.2 ∧ ∀ k : ↥(t.2.1 ∪ t.2.2),
        (k.1 ∈ t.2.1 → C.transformedSaddlePoint t.2.1 t.2.2 α k ≤ 1) ∧
          (k.1 ∈ t.2.2 → C.transformedSaddlePoint t.2.1 t.2.2 α k < 1)) ∧
      (∀ n : ℕ, C.mixedOutcomeProb α n X Y =
        (L.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2).sum) := by
  classical
  let bad (A B : Finset (Fin (m - 1))) : Finset (Fin (m - 1)) :=
    (A ∪ B).filter fun j ↦ if h : j ∈ A ∪ B then
      (j ∈ A ∧ 1 < C.transformedSaddlePoint A B α ⟨j, h⟩) ∨
        (j ∈ B ∧ 1 ≤ C.transformedSaddlePoint A B α ⟨j, h⟩) else False
  have bad_lt (A B : Finset (Fin (m - 1))) : (bad A B).card < m := by
    have h1 : (bad A B).card ≤ (A ∪ B).card := Finset.card_filter_le _ _
    have h2 : (A ∪ B).card ≤ m - 1 := by simpa using Finset.card_le_univ (A ∪ B)
    have hm_pos : 0 < m := NeZero.pos m; omega
  let Valid (L : List (ℤ × Finset (Fin (m - 1)) × Finset (Fin (m - 1)))) : Prop :=
    ∀ t ∈ L, (t.1 = 1 ∨ t.1 = -1) ∧ Disjoint t.2.1 t.2.2 ∧ ∀ k : ↥(t.2.1 ∪ t.2.2),
      (k.1 ∈ t.2.1 → C.transformedSaddlePoint t.2.1 t.2.2 α k ≤ 1) ∧
        (k.1 ∈ t.2.2 → C.transformedSaddlePoint t.2.1 t.2.2 α k < 1)
  let μ (A B : Finset (Fin (m - 1))) : ℕ := m * (A ∪ B).card + (bad A B).card
  have hleaf (A B : Finset (Fin (m - 1))) (hAB : Disjoint A B) (h0 : (bad A B).card = 0) :
      ∃ L, Valid L ∧ ∀ n, C.mixedOutcomeProb α n A B =
        (L.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2).sum := by
    refine ⟨[(1, A, B)], fun t ht ↦ ?_, fun n ↦ by simp⟩
    rw [List.mem_singleton] at ht; subst ht; refine ⟨Or.inl rfl, hAB, fun k ↦ ?_⟩
    have hk_not : k.1 ∉ bad A B := by rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty k.1
    simp only [bad, Finset.mem_filter, k.2, ↓reduceDIte, true_and] at hk_not
    push Not at hk_not; exact ⟨hk_not.1, hk_not.2⟩
  suffices hrec : ∀ M A B, Disjoint A B → μ A B ≤ M →
      ∃ L, Valid L ∧ ∀ n, C.mixedOutcomeProb α n A B =
        (L.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2).sum from
    hrec (μ X Y) X Y hXY le_rfl
  intro M; induction M with
  | zero => intro A B hAB hμ; exact hleaf A B hAB (by dsimp [μ] at hμ; omega)
  | succ M ih =>
    intro A B hAB hμ
    have hcomb {A₁ B₁ A₂ B₂ : Finset (Fin (m - 1))} (hd₁ : Disjoint A₁ B₁) (hd₂ : Disjoint A₂ B₂)
        (hm₁ : μ A₁ B₁ ≤ M) (hm₂ : μ A₂ B₂ ≤ M)
        (hsub : ∀ n, C.mixedOutcomeProb α n A B =
          C.mixedOutcomeProb α n A₁ B₁ - C.mixedOutcomeProb α n A₂ B₂) :
        ∃ L, Valid L ∧ ∀ n, C.mixedOutcomeProb α n A B =
          (L.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2).sum := by
      obtain ⟨L₁, hL₁, hs₁⟩ := ih A₁ B₁ hd₁ hm₁; obtain ⟨L₂, hL₂, hs₂⟩ := ih A₂ B₂ hd₂ hm₂
      refine ⟨L₁ ++ L₂.map (fun t ↦ (-t.1, t.2.1, t.2.2)), fun t ht ↦ ?_, fun n ↦ ?_⟩
      · rcases List.mem_append.mp ht with ht1 | ht2
        · exact hL₁ t ht1
        · rcases List.mem_map.mp ht2 with ⟨u, hu, rfl⟩; obtain ⟨hs, hd, hb⟩ := hL₂ u hu
          exact ⟨by rcases hs with h | h <;> [right; left] <;> omega, hd, hb⟩
      · rw [hsub n, hs₁ n, hs₂ n, List.map_append, List.sum_append, neg_signs_sum_aux]; ring
    by_cases hbad0 : (bad A B).card = 0
    · exact hleaf A B hAB hbad0
    · obtain ⟨j, hj_bad⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
      have hjU : j ∈ A ∪ B := (Finset.mem_filter.mp hj_bad).1
      have hj_cond := (Finset.mem_filter.mp hj_bad).2; simp only [hjU, ↓reduceDIte] at hj_cond
      rcases hj_cond with ⟨hjA, hgt1⟩ | ⟨hjB, hge1⟩
      · have hjB' : j ∉ B := Finset.disjoint_left.mp hAB hjA
        have hd₁ : Disjoint (A.erase j) B := hAB.mono_left (Finset.erase_subset j A)
        have hd₂ := Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase j A, hd₁⟩
        have hc₁ : (A.erase j ∪ B).card + 1 = (A ∪ B).card := by
          have : A.erase j ∪ B = (A ∪ B).erase j := by
            ext x; by_cases hx : x = j <;> simp [hx, hjB']
          rw [this]; exact Finset.card_erase_add_one hjU
        have hm₁ : μ (A.erase j) B ≤ M := by
          have hb := bad_lt (A.erase j) B
          have : m * (A ∪ B).card = m * (A.erase j ∪ B).card + m := by rw [← hc₁, mul_add, mul_one]
          dsimp only [μ] at hμ ⊢; omega
        have hsub2 : bad (A.erase j) (insert j B) ⊆ (bad A B).erase j := fun l hl ↦ by
          have hlU' := (Finset.mem_filter.mp hl).1; have hlU := (mem_erase_union_insert hjA).mp hlU'
          have hl_c := (Finset.mem_filter.mp hl).2; simp only [hlU', ↓reduceDIte] at hl_c
          have hinv := C.transformedSaddlePoint_erase_insert_apply hAB hjA hα ⟨l, hlU'⟩
          have hlj : l ≠ j := fun h ↦ by
            subst h; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hinv
            rcases hl_c with ⟨hlA', _⟩ | ⟨_, hlge⟩
            exacts [Finset.notMem_erase l A hlA', by linarith [inv_lt_one_of_one_lt₀ hgt1]]
          simp only [ne_eq, hlj, not_false_eq_true, ↓reduceIte] at hinv; rw [hinv] at hl_c
          refine Finset.mem_erase.mpr ⟨hlj, Finset.mem_filter.mpr ⟨hlU, ?_⟩⟩
          simp only [hlU, ↓reduceDIte]; exact hl_c.imp (fun h ↦ ⟨Finset.mem_of_mem_erase h.1, h.2⟩)
            (fun h ↦ ⟨Finset.mem_of_mem_insert_of_ne h.1 hlj, h.2⟩)
        have hb₂ := lt_of_le_of_lt (Finset.card_le_card hsub2) (Finset.card_erase_lt_of_mem hj_bad)
        have hu₂ := congrArg Finset.card (Finset.ext fun _ ↦ mem_erase_union_insert (Y := B) hjA)
        have hm₂ : μ (A.erase j) (insert j B) ≤ M := by
          change m * (A.erase j ∪ insert j B).card + _ ≤ M; rw [hu₂]; dsimp only [μ] at hμ; omega
        exact hcomb hd₁ hd₂ hm₁ hm₂ (fun n ↦ C.mixedOutcomeProb_eq_sub α n hjA)
      · have hjA' : j ∉ A := Finset.disjoint_right.mp hAB hjB
        let A' := insert j A; let B' := B.erase j
        have hjA_mem : j ∈ A' := Finset.mem_insert_self j A
        have hAe : A'.erase j = A := Finset.erase_insert hjA'
        have hBi : B = insert j B' := (Finset.insert_erase hjB).symm
        have hd₁ : Disjoint A B' := hAB.mono_right (Finset.erase_subset j B)
        have hd₂ : Disjoint A' B' := Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase j B, hd₁⟩
        have hc₁ : (A ∪ B').card + 1 = (A ∪ B).card := by
          have : A ∪ B' = (A ∪ B).erase j := by ext x; by_cases hx : x = j <;> simp [B', hx, hjA']
          rw [this]; exact Finset.card_erase_add_one hjU
        have hm₁ : μ A B' ≤ M := by
          have hb := bad_lt A B'
          have : m * (A ∪ B).card = m * (A ∪ B').card + m := by rw [← hc₁, mul_add, mul_one]
          dsimp only [μ] at hμ ⊢; omega
        have hu₂ : A' ∪ B' = A ∪ B := by
          ext x; simpa [hAe, ← hBi] using (mem_erase_union_insert (Y := B') (l := x) hjA_mem).symm
        have hsub2 : bad A' B' ⊆ (bad A B).erase j := fun l hl ↦ by
          have hlU' : l ∈ A' ∪ B' := (Finset.mem_filter.mp hl).1; have hlU : l ∈ A ∪ B := hu₂ ▸ hlU'
          have hl_c := (Finset.mem_filter.mp hl).2; simp only [hlU', ↓reduceDIte] at hl_c
          have hlU_ab : l ∈ A'.erase j ∪ insert j B' := by rw [hAe, ← hBi]; exact hlU
          have hflip := C.transformedSaddlePoint_erase_insert_apply hd₂ hjA_mem hα ⟨l, hlU_ab⟩
          rw [C.transformedSaddlePoint_congr hAe hBi α l hlU_ab] at hflip
          have hlj : l ≠ j := fun h ↦ by
            subst h; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hflip
            rcases hl_c with ⟨_, hlgt⟩ | ⟨hlB', _⟩
            · have heq_sp : C.transformedSaddlePoint A B α ⟨l, hjU⟩ =
                  C.transformedSaddlePoint A B α ⟨l, _⟩ := rfl
              linarith [inv_lt_one_of_one_lt₀ hlgt]
            · exact Finset.notMem_erase l B hlB'
          simp only [ne_eq, hlj, not_false_eq_true, ↓reduceIte] at hflip
          have hl_eq : C.transformedSaddlePoint A' B' α ⟨l, _⟩ =
              C.transformedSaddlePoint A' B' α ⟨l, hlU'⟩ := rfl
          rw [hl_eq] at hflip; rw [← hflip] at hl_c
          refine Finset.mem_erase.mpr ⟨hlj, Finset.mem_filter.mpr ⟨hlU, ?_⟩⟩
          simp only [hlU, ↓reduceDIte]; exact hl_c.imp
            (fun h ↦ ⟨Finset.mem_of_mem_insert_of_ne h.1 hlj, h.2⟩)
            (fun h ↦ ⟨Finset.mem_of_mem_erase h.1, h.2⟩)
        have hb₂ := lt_of_le_of_lt (Finset.card_le_card hsub2) (Finset.card_erase_lt_of_mem hj_bad)
        have hm₂ : μ A' B' ≤ M := by
          change m * (A' ∪ B').card + _ ≤ M; rw [hu₂]; dsimp only [μ] at hμ; omega
        refine hcomb hd₁ hd₂ hm₁ hm₂ fun n ↦ ?_
        have hsub_eq := C.mixedOutcomeProb_eq_sub α n (Y := B') hjA_mem
        rw [hAe, ← hBi] at hsub_eq; linarith

/-- Finite supercriticality elimination for `C.alphaWinnerProb α n`. -/
theorem exists_subcritical_signed_sum_alphaWinnerProb {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ L : List (ℤ × Finset (Fin (m - 1)) × Finset (Fin (m - 1))),
      (∀ t ∈ L, (t.1 = 1 ∨ t.1 = -1) ∧ Disjoint t.2.1 t.2.2 ∧ ∀ k : ↥(t.2.1 ∪ t.2.2),
        (k.1 ∈ t.2.1 → C.transformedSaddlePoint t.2.1 t.2.2 α k ≤ 1) ∧
          (k.1 ∈ t.2.2 → C.transformedSaddlePoint t.2.1 t.2.2 α k < 1)) ∧
      (∀ n : ℕ, C.alphaWinnerProb α n =
        (L.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2).sum) := by
  obtain ⟨L, hL_prop, hL_sum⟩ := C.exists_subcritical_signed_sum_mixedOutcomeProb hα
    (Finset.disjoint_empty_right (Finset.univ : Finset (Fin (m - 1))))
  exact ⟨L, hL_prop, fun n ↦ (C.mixedOutcomeProb_univ_empty α n).symm.trans (hL_sum n)⟩

end Culture

export Culture (activeTransformedCharPoly activeTransformedCharPoly_def
  activeTransformedCharSeries activeTransformedCharSeries_def coeff_activeTransformedCharPoly_pos
  instHasNonnegCoeffsActiveTransformedCharSeries hasFullRank_activeTransformedCharSeries
  isAperiodic_activeTransformedCharSeries evalReal_activeTransformedCharSeries_expVec
  cumulantGrad_activeTransformedCharSeries_apply cumulantGrad_transformedCharSeries_of_notMem
  IsTransformedLogSaddlePoint isTransformedLogSaddlePoint_iff
  isTransformedLogSaddlePoint_iff_active existsUnique_isTransformedLogSaddlePoint
  transformedLogSaddlePoint transformedSaddlePoint transformedSaddlePoint_def
  transformedSaddlePoint_apply transformedSaddlePoint_pos log_transformedSaddlePoint
  isTransformedLogSaddlePoint_transformedLogSaddlePoint
  eq_transformedLogSaddlePoint_of_isTransformedLogSaddlePoint
  isTransformedLogSaddlePoint_iff_eq_transformedLogSaddlePoint
  transformedLogSaddlePoint_univ_empty transformedSaddlePoint_univ_empty mem_erase_union_insert
  transformedLogSaddlePoint_erase_insert_apply transformedSaddlePoint_erase_insert_apply
  coeff_activeTransformedCharPoly_pow_eq_profileProb
  mixedOutcomeProb_eq_coeff_divProdOneSub_of_pos mixedOutcomeProb_eq_coeff_divProdOneSub
  exists_subcritical_signed_sum_mixedOutcomeProb exists_subcritical_signed_sum_alphaWinnerProb)

end Papers.arxiv_2505_06028

end
