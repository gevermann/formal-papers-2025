module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
public import CslibFrontier.Probability.Collision
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MinEntropy
public import Papers.arxiv_2510_17717.InfoTheory
import CslibFrontier.Foundations.Analysis.LpNorm
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Min-Entropy, Average Min-Entropy, and Hypercontractivity (`arxiv-2510.17717`, Section 4.1)

Formalizes the Rényi 2-entropy, min-entropy, average min-entropy, DORS chain rule, KKL-style
hypercontractivity inequality, and direct min-entropy Fourier-bias bounds from Section 4.1 of
Young Kun Ko, *Unifying the Landscape of Super-Logarithmic Dynamic Cell-Probe Lower Bounds*
(`arXiv:2510.17717`, `main.tex:1098-1250`).

## Main definitions

* `Papers.arxiv_2510_17717.renyiEntropy`: Rényi 2-entropy `H₂(A) = -log₂(∑ a, Pr[A = a]²)`.
* `Papers.arxiv_2510_17717.avgMinEntropy`: average min-entropy
  `H̃_∞(A | B) = -log₂(E_b [2 ^ (-H_∞(A | B = b))])`.
* `Papers.arxiv_2510_17717.worstMinEntropy`: worst-case conditional min-entropy
  `H_∞(A | B) = min_b H_∞(A | B = b)`.

## Main results

* `Papers.arxiv_2510_17717.fact_renyi` (`fact:renyi`): `H(A) ≥ H₂(A) ≥ H_∞(A)`.
* `Papers.arxiv_2510_17717.lem_dors` (`lem:dors`, Lemma 2.2 of Dodis et al. 2008).
* `Papers.arxiv_2510_17717.cl_conditioning_infty` (`cl:conditioning_infty`).
* `Papers.arxiv_2510_17717.cl_min_entropy_supp` (`cl:min_entropy_supp`).
* `Papers.arxiv_2510_17717.lem_kkl` (`lem:kkl`): weighted Fourier sum bound via
  hypercontractivity.
* `Papers.arxiv_2510_17717.sum_rpow_fourier_sq_le_of_avgMinEntropy`: direct Fourier bias bound
  for distributions with high average min-entropy.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

variable {α β γ Ω : Type*}

/-! ### Definitions (`main.tex:1102-1126`) -/

/-- Rényi 2-entropy `H₂(A) = -log₂(∑ a, Pr[A = a]²)` (`main.tex:1102-1107`). -/
@[expose] noncomputable def renyiEntropy (p : PMF α) : ℝ :=
  -Real.logb 2 (collisionProbability p)

/-- Expected conditional maximum probability `E_{b ~ B}[2 ^ (-H_∞(A | B = b))]`. -/
@[expose] noncomputable def avgGuessProb [Fintype β] (joint : PMF (β × α)) : ℝ :=
  ∑ b, ((joint.map Prod.fst) b).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b))

theorem avgGuessProb_eq_sum [Fintype β] (joint : PMF (β × α)) :
    avgGuessProb joint =
      ∑ b, ((joint.map Prod.fst) b).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b)) := rfl

/-- Average min-entropy `H̃_∞(A | B) = -log₂(E_b [2 ^ (-H_∞(A | B = b))])`
(`main.tex:1122-1126`), with conditioning variable first matching `conditionalSnd`. -/
@[expose] noncomputable def avgMinEntropy [Fintype β] (joint : PMF (β × α)) : ℝ :=
  -Real.logb 2 (avgGuessProb joint)

theorem avgMinEntropy_eq_neg_logb [Fintype β] (joint : PMF (β × α)) :
    avgMinEntropy joint = -Real.logb 2 (avgGuessProb joint) := rfl

/-- Worst-case conditional min-entropy `H_∞(A | B) = inf_{b ∈ supp(B)} H_∞(A | B = b)`. -/
@[expose] noncomputable def worstMinEntropy (joint : PMF (β × α)) : ℝ :=
  ⨅ b : (joint.map Prod.fst).support, minEntropy (conditionalSnd joint b)

/-! ### Basic properties of `avgGuessProb` and `avgMinEntropy` -/

private theorem two_rpow_neg_minEntropy_pos (p : PMF α) : 0 < (2 : ℝ) ^ (-minEntropy p) := by
  positivity

theorem two_rpow_neg_minEntropy_le_one (p : PMF α) : (2 : ℝ) ^ (-minEntropy p) ≤ 1 := by
  calc (2 : ℝ) ^ (-minEntropy p) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (minEntropy_nonneg p))
    _ = 1 := Real.rpow_zero 2

theorem avgGuessProb_pos [Fintype β] (joint : PMF (β × α)) : 0 < avgGuessProb joint := by
  obtain ⟨⟨b₀, a₀⟩, h₀⟩ := joint.support_nonempty
  have hb₀ : (joint.map Prod.fst) b₀ ≠ 0 := by
    have hle := le_map_apply joint Prod.fst (b₀, a₀)
    intro hz
    exact h₀ (le_antisymm (hz ▸ hle) bot_le)
  have hpos : 0 < ((joint.map Prod.fst) b₀).toReal *
      (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b₀)) :=
    mul_pos (ENNReal.toReal_pos hb₀ (PMF.apply_ne_top _ _)) (two_rpow_neg_minEntropy_pos _)
  refine lt_of_lt_of_le hpos ?_
  exact Finset.single_le_sum (fun b _ => mul_nonneg ENNReal.toReal_nonneg
    (two_rpow_neg_minEntropy_pos _).le) (Finset.mem_univ b₀)

theorem avgGuessProb_le_one [Fintype β] (joint : PMF (β × α)) : avgGuessProb joint ≤ 1 := by
  calc avgGuessProb joint
      ≤ ∑ b, ((joint.map Prod.fst) b).toReal * 1 :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (two_rpow_neg_minEntropy_le_one _) ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one, sum_toReal]

theorem two_rpow_neg_avgMinEntropy [Fintype β] (joint : PMF (β × α)) :
    (2 : ℝ) ^ (-avgMinEntropy joint) = avgGuessProb joint := by
  rw [avgMinEntropy, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) (avgGuessProb_pos joint)]

theorem avgMinEntropy_nonneg [Fintype β] (joint : PMF (β × α)) : 0 ≤ avgMinEntropy joint := by
  rw [avgMinEntropy, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (avgGuessProb_pos joint).le (avgGuessProb_le_one joint)

theorem two_rpow_neg_minEntropy_eq_sup [Finite α] (p : PMF α) :
    ∃ a ∈ p.support, (p a).toReal = (2 : ℝ) ^ (-minEntropy p) := by
  obtain ⟨a, ha, hsurp⟩ := exists_surprisal_eq_minEntropy p
  refine ⟨a, ha, ?_⟩
  rw [← hsurp, surprisal, neg_neg,
    Real.rpow_logb (by norm_num) (by norm_num) (ENNReal.toReal_pos ha (PMF.apply_ne_top _ _))]

theorem worstMinEntropy_le_avgMinEntropy [Fintype β] (joint : PMF (β × α)) :
    worstMinEntropy joint ≤ avgMinEntropy joint := by
  have hne : Nonempty (joint.map Prod.fst).support :=
    (joint.map Prod.fst).support_nonempty.to_subtype
  have hbdd : BddBelow (Set.range fun b : (joint.map Prod.fst).support =>
      minEntropy (conditionalSnd joint b)) :=
    ⟨0, by rintro _ ⟨b, rfl⟩; exact minEntropy_nonneg _⟩
  have hle : avgGuessProb joint ≤ (2 : ℝ) ^ (-worstMinEntropy joint) := by
    calc avgGuessProb joint
        ≤ ∑ b, ((joint.map Prod.fst) b).toReal * (2 : ℝ) ^ (-worstMinEntropy joint) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hb : b ∈ (joint.map Prod.fst).support
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (neg_le_neg (ciInf_le hbdd ⟨b, hb⟩))) ENNReal.toReal_nonneg
          · rw [((joint.map Prod.fst).apply_eq_zero_iff b).mpr hb, ENNReal.toReal_zero,
              zero_mul, zero_mul]
      _ = (2 : ℝ) ^ (-worstMinEntropy joint) := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  rw [avgMinEntropy, le_neg]
  exact (Real.logb_le_iff_le_rpow (by norm_num) (avgGuessProb_pos joint)).mpr hle

/-! ### Fact (`fact:renyi`, `main.tex:1109-1118`) -/

/-- **Fact (`fact:renyi`, `main.tex:1109-1118`)**: `H_∞(A) ≤ H₂(A) ≤ H(A)` for any finite
distribution `A`. -/
theorem fact_renyi [Finite α] (p : PMF α) :
    minEntropy p ≤ renyiEntropy p ∧ renyiEntropy p ≤ entropy p := by
  classical
  let := Fintype.ofFinite α
  have hcol_pos : 0 < collisionProbability p := collisionProbability_pos p
  have h1 : minEntropy p ≤ renyiEntropy p := by
    rw [renyiEntropy, le_neg]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hcol_pos).mpr
      (collisionProbability_le_rpow_neg_minEntropy p)
  have h2 : renyiEntropy p ≤ entropy p := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hkey : ∑ a, (p a).toReal * Real.log ((p a).toReal / collisionProbability p) ≤ 0 := by
      calc ∑ a, (p a).toReal * Real.log ((p a).toReal / collisionProbability p)
          ≤ ∑ a, (p a).toReal * ((p a).toReal / collisionProbability p - 1) := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases ha : p a = 0
            · simp [ha]
            · have hpa : 0 < (p a).toReal := ENNReal.toReal_pos ha (PMF.apply_ne_top _ _)
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos hpa hcol_pos)) hpa.le
        _ = (∑ a, (p a).toReal ^ 2) / collisionProbability p - ∑ a, (p a).toReal := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc, ← sq,
              ← Finset.sum_div]
        _ = 0 := by
            rw [← collisionProbability_eq_sum, div_self hcol_pos.ne', sum_toReal, sub_self]
    have hexpand : ∑ a, (p a).toReal * Real.log ((p a).toReal / collisionProbability p) =
        -(entropy p - renyiEntropy p) * Real.log 2 := by
      have hterm (a : α) : (p a).toReal * Real.log ((p a).toReal / collisionProbability p) =
          -(Real.negMulLog (p a).toReal) - (p a).toReal * Real.log (collisionProbability p) := by
        by_cases ha : p a = 0
        · simp [ha]
        · have hpa : (p a).toReal ≠ 0 := by ennreal_to_real using ha
          rw [Real.log_div hpa hcol_pos.ne', Real.negMulLog]
          ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
        sum_toReal, one_mul, entropy_eq_sum, renyiEntropy, Real.logb]
      field_simp
      ring
    rw [hexpand] at hkey
    nlinarith
  exact ⟨h1, h2⟩

/-- Conditioned version of `fact:renyi` (`main.tex:1115-1117`):
`H_∞(A | B = b) ≤ H₂(A | B = b)`. -/
theorem fact_renyi_cond [Finite α] (joint : PMF (β × α)) (b : β) :
    minEntropy (conditionalSnd joint b) ≤ renyiEntropy (conditionalSnd joint b) :=
  (fact_renyi (conditionalSnd joint b)).1

/-! ### Lemma `lem:dors`, Claim `cl:conditioning_infty`, Claim `cl:min_entropy_supp` -/

/-- **Lemma (`lem:dors`, Lemma 2.2 of Dodis et al. 2008, `main.tex:1128-1133`)**: if `B` takes at
most `2 ^ λ` values, then `H̃_∞(A | B) ≥ H_∞(A, B) - λ ≥ H_∞(A) - λ`. -/
theorem lem_dors [Finite α] [Fintype β] (joint : PMF (β × α)) {lam : ℝ}
    (hcard : (Fintype.card β : ℝ) ≤ (2 : ℝ) ^ lam) :
    minEntropy (joint.map Prod.snd) - lam ≤ minEntropy joint - lam ∧
      minEntropy joint - lam ≤ avgMinEntropy joint := by
  have h1 : minEntropy (joint.map Prod.snd) ≤ minEntropy joint := by
    rw [le_minEntropy_iff]
    intro ⟨b, a⟩
    exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_map_apply joint Prod.snd (b, a))).trans
      (toReal_apply_le_rpow_neg_minEntropy _ a)
  have h2 : minEntropy joint - lam ≤ avgMinEntropy joint := by
    have hguess : avgGuessProb joint ≤ (2 : ℝ) ^ (-(minEntropy joint - lam)) := by
      calc avgGuessProb joint
          ≤ ∑ _b : β, (2 : ℝ) ^ (-minEntropy joint) := by
            refine Finset.sum_le_sum fun b _ => ?_
            by_cases hb : b ∈ (joint.map Prod.fst).support
            · obtain ⟨a, -, ha⟩ := two_rpow_neg_minEntropy_eq_sup (conditionalSnd joint b)
              rw [← ha, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
              exact toReal_apply_le_rpow_neg_minEntropy joint (b, a)
            · rw [((joint.map Prod.fst).apply_eq_zero_iff b).mpr hb, ENNReal.toReal_zero, zero_mul]
              positivity
        _ = (Fintype.card β : ℝ) * (2 : ℝ) ^ (-minEntropy joint) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ lam * (2 : ℝ) ^ (-minEntropy joint) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 : ℝ) ^ (-(minEntropy joint - lam)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            ring_nf
    rw [avgMinEntropy, le_neg]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (avgGuessProb_pos joint)).mpr hguess
  exact ⟨by linarith, h2⟩

/-- **Claim (`cl:conditioning_infty`, `main.tex:1135-1165`)**: conditioning on an additional random
variable `C` can only decrease average min-entropy, `H̃_∞(A | B, C) ≤ H̃_∞(A | B)`. -/
theorem cl_conditioning_infty [Finite α] [Fintype β] [Fintype γ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    avgMinEntropy (ν.map fun ω => ((B ω, C ω), A ω)) ≤
      avgMinEntropy (ν.map fun ω => (B ω, A ω)) := by
  classical
  let := Fintype.ofFinite α
  set J₁ := ν.map fun ω => (B ω, A ω)
  set J₂ := ν.map fun ω => ((B ω, C ω), A ω)
  have hle : avgGuessProb J₁ ≤ avgGuessProb J₂ := by
    rw [avgGuessProb, avgGuessProb, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b ∈ (J₁.map Prod.fst).support
    · obtain ⟨a, -, ha⟩ := two_rpow_neg_minEntropy_eq_sup (conditionalSnd J₁ b)
      rw [← ha, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
      have hdecomp : J₁ (b, a) = ∑ c : γ, J₂ ((b, c), a) := by
        have hmap : J₁ = J₂.map (fun t => (t.1.1, t.2)) := by
          dsimp only [J₁, J₂]; rw [PMF.map_comp]; rfl
        rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Prod.mk.injEq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hinner : ∑ b' : β, ∑ a' : α, (if b = b' ∧ a = a' then J₂ ((b', c), a') else 0) =
            ∑ b' : β, if b = b' then J₂ ((b', c), a) else 0 := by
          refine Finset.sum_congr rfl fun b' _ => ?_
          by_cases hbb : b = b'
          · simp [hbb]
          · simp [hbb]
        rw [hinner]
        simp
      rw [hdecomp, ENNReal.toReal_sum (fun c _ => PMF.apply_ne_top _ _)]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← marginal_mul_conditionalSnd J₂ (b, c) a, ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (toReal_apply_le_rpow_neg_minEntropy _ a)
        ENNReal.toReal_nonneg
    · rw [((J₁.map Prod.fst).apply_eq_zero_iff b).mpr hb, ENNReal.toReal_zero, zero_mul]
      exact Finset.sum_nonneg fun c _ =>
        mul_nonneg ENNReal.toReal_nonneg (two_rpow_neg_minEntropy_pos _).le
  rw [avgMinEntropy, avgMinEntropy, neg_le_neg_iff]
  exact Real.logb_le_logb_of_le (by norm_num) (avgGuessProb_pos J₁) hle

/-- **Claim (`cl:min_entropy_supp`, `main.tex:1169-1182`)**: the support size of a finite
distribution is at least `2 ^ H_∞(X)`. -/
theorem cl_min_entropy_supp [Finite α] (p : PMF α) :
    (2 : ℝ) ^ (minEntropy p) ≤ (p.support.ncard : ℝ) := by
  classical
  let := Fintype.ofFinite α
  have h1 : (1 : ℝ) ≤ (p.support.toFinset.card : ℝ) *
      (2 : ℝ) ^ (-minEntropy p) := by
    calc (1 : ℝ) = ∑ a : α, (p a).toReal := (sum_toReal p).symm
      _ = ∑ a ∈ p.support.toFinset, (p a).toReal := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
          rw [Set.mem_toFinset] at ha
          rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero]
      _ ≤ ∑ _a ∈ p.support.toFinset, (2 : ℝ) ^ (-minEntropy p) :=
          Finset.sum_le_sum fun a _ => toReal_apply_le_rpow_neg_minEntropy p a
      _ = (p.support.toFinset.card : ℝ) * (2 : ℝ) ^ (-minEntropy p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [Set.ncard_eq_toFinset_card' p.support]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (minEntropy p) := by positivity
  calc (2 : ℝ) ^ (minEntropy p)
      = (2 : ℝ) ^ (minEntropy p) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (minEntropy p) *
        ((p.support.toFinset.card : ℝ) * (2 : ℝ) ^ (-minEntropy p)) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
    _ = (p.support.toFinset.card : ℝ) *
        ((2 : ℝ) ^ (minEntropy p) * (2 : ℝ) ^ (-minEntropy p)) := by ring
    _ = (p.support.toFinset.card : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, mul_one]

/-- Unconditional bounded differences for average min-entropy: adjoining a variable `U : Ω → γ`
increases `H̃_∞(A | W)` by between `0` and `log₂ |γ|`. -/
theorem avgMinEntropy_pair_bounds [Finite α] [Fintype β] [Fintype γ] [Nonempty γ]
    (ν : PMF Ω) (W : Ω → β) (A : Ω → α) (U : Ω → γ) :
    avgMinEntropy (ν.map fun ω => (W ω, A ω)) ≤
        avgMinEntropy (ν.map fun ω => (W ω, (A ω, U ω))) ∧
      avgMinEntropy (ν.map fun ω => (W ω, (A ω, U ω))) ≤
        avgMinEntropy (ν.map fun ω => (W ω, A ω)) + Real.logb 2 (Fintype.card γ) := by
  classical
  let := Fintype.ofFinite α
  set J₁ := ν.map fun ω => (W ω, A ω)
  set J₂ := ν.map fun ω => (W ω, (A ω, U ω))
  have hfst : J₂.map Prod.fst = J₁.map Prod.fst := by
    dsimp only [J₁, J₂]; rw [PMF.map_comp, PMF.map_comp]; rfl
  have hproj (w : β) (hw : w ∈ (J₁.map Prod.fst).support) :
      (conditionalSnd J₂ w).map Prod.fst = conditionalSnd J₁ w := by
    have hw2 : w ∈ (J₂.map Prod.fst).support := by rwa [hfst]
    have hW : (ν.map W) w ≠ 0 := by
      have : J₁.map Prod.fst = ν.map W := by rw [PMF.map_comp]; rfl
      rwa [← this]
    have h1 := conditionalSnd_map_prodMk_map ν W A hW
    have h2 := conditionalSnd_map_prodMk_map ν W (fun ω => (A ω, U ω)) hW
    rw [← h1, ← h2, PMF.map_comp]; rfl
  have hlower : avgGuessProb J₂ ≤ avgGuessProb J₁ := by
    rw [avgGuessProb, avgGuessProb, hfst]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w ∈ (J₁.map Prod.fst).support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [neg_le_neg_iff, le_minEntropy_iff]
      intro ⟨a, u⟩
      rw [← hproj w hw]
      exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (le_map_apply (conditionalSnd J₂ w) Prod.fst (a, u))).trans
        (toReal_apply_le_rpow_neg_minEntropy _ a)
    · rw [((J₁.map Prod.fst).apply_eq_zero_iff w).mpr hw, ENNReal.toReal_zero, zero_mul, zero_mul]
  have hupper : avgGuessProb J₁ ≤ (Fintype.card γ : ℝ) * avgGuessProb J₂ := by
    rw [avgGuessProb, avgGuessProb, hfst, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w ∈ (J₁.map Prod.fst).support
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      obtain ⟨a, -, ha⟩ := two_rpow_neg_minEntropy_eq_sup (conditionalSnd J₁ w)
      rw [← ha, ← hproj w hw, map_apply_toReal]
      have hcard_sum : ∑ p : α × γ, (if a = p.1 then (conditionalSnd J₂ w p).toReal else 0) =
          ∑ u : γ, (conditionalSnd J₂ w (a, u)).toReal := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
      rw [hcard_sum]
      calc ∑ u : γ, (conditionalSnd J₂ w (a, u)).toReal
          ≤ ∑ _u : γ, (2 : ℝ) ^ (-minEntropy (conditionalSnd J₂ w)) :=
            Finset.sum_le_sum fun u _ => toReal_apply_le_rpow_neg_minEntropy _ (a, u)
        _ = (Fintype.card γ : ℝ) * (2 : ℝ) ^ (-minEntropy (conditionalSnd J₂ w)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    · rw [((J₁.map Prod.fst).apply_eq_zero_iff w).mpr hw, ENNReal.toReal_zero, zero_mul, zero_mul,
        mul_zero]
  have hcard_pos : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rw [avgMinEntropy, avgMinEntropy, neg_le_neg_iff]
    exact Real.logb_le_logb_of_le (by norm_num) (avgGuessProb_pos J₂) hlower
  · rw [avgMinEntropy, avgMinEntropy]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (avgGuessProb_pos J₁) hupper
    rw [Real.logb_mul hcard_pos.ne' (avgGuessProb_pos J₂).ne'] at hlog
    linarith

/-- Conditioning `H̃_∞(A | W)` on an event `O` determined by `W` reduces average min-entropy by at
most `-log₂ Pr[W ∈ O]` (`main.tex:1499`). -/
theorem avgMinEntropy_filter_fst_ge [Finite α] [Fintype β]
    (joint : PMF (β × α)) (O : Set β)
    (hO : ∃ p ∈ Prod.fst ⁻¹' O, p ∈ joint.support) :
    avgMinEntropy joint + Real.logb 2 ((joint.map Prod.fst).toOuterMeasure O).toReal ≤
      avgMinEntropy (joint.filter (Prod.fst ⁻¹' O) hO) := by
  classical
  set jf := joint.filter (Prod.fst ⁻¹' O) hO
  set pO : ℝ := ((joint.map Prod.fst).toOuterMeasure O).toReal
  have hpO_eq : (joint.toOuterMeasure (Prod.fst ⁻¹' O)).toReal = pO := by
    dsimp only [pO]
    rw [PMF.toOuterMeasure_map_apply]
  have hpO_pos : 0 < pO := by
    rw [← hpO_eq]
    exact (toOuterMeasure_toReal_pos_iff joint (Prod.fst ⁻¹' O)).mpr hO
  have hguess : pO * avgGuessProb jf ≤ avgGuessProb joint := by
    rw [avgGuessProb, avgGuessProb, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w ∈ (jf.map Prod.fst).support
    · obtain ⟨a, -, ha⟩ := two_rpow_neg_minEntropy_eq_sup (conditionalSnd jf w)
      rw [← ha, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
      have hwO : (w, a) ∈ Prod.fst ⁻¹' O := by
        rw [PMF.support_map] at hw
        obtain ⟨⟨w', a'⟩, hmem, heq⟩ := hw
        have hf : (w', a') ∈ Prod.fst ⁻¹' O := ((PMF.mem_support_filter_iff hO).mp hmem).1
        exact heq ▸ hf
      rw [filter_apply_toReal, ite_eq_left hwO, hpO_eq, mul_div_cancel₀ _ hpO_pos.ne']
      rw [← marginal_mul_conditionalSnd joint w a, ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (toReal_apply_le_rpow_neg_minEntropy _ a)
        ENNReal.toReal_nonneg
    · rw [((jf.map Prod.fst).apply_eq_zero_iff w).mpr hw, ENNReal.toReal_zero, zero_mul, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (two_rpow_neg_minEntropy_pos _).le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos hpO_pos (avgGuessProb_pos jf)) hguess
  rw [Real.logb_mul hpO_pos.ne' (avgGuessProb_pos jf).ne'] at hlog
  rw [avgMinEntropy, avgMinEntropy]
  linarith

/-! ### KKL-Style Hypercontractivity (`lem:kkl`, `main.tex:1231-1250`) and Min-Entropy Bounds -/

/-- **Lemma (`lem:kkl`, `main.tex:1231-1250`)**: KKL-style weighted Fourier sum inequality via
`(1 + δ, 2)`-hypercontractivity. -/
theorem lem_kkl {n : ℕ} (T : Finset (Fin n → Bool)) (hT : T.Nonempty)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (f : (Fin n → Bool) → ℝ)
    (hsupp : ∀ x, x ∉ T → f x = 0)
    (hbd : ∀ x ∈ T, |f x| ≤ 1 + ε) :
    ∑ S : Finset (Fin n),
        δ ^ S.card * (fourierCoeff f S * (2 : ℝ) ^ n / (T.card : ℝ)) ^ 2 ≤
      (1 + ε) ^ 2 * ((2 : ℝ) ^ n / (T.card : ℝ)) ^ (2 * δ) := by
  have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hratio_pos : (0 : ℝ) < (T.card : ℝ) / (2 : ℝ) ^ n := div_pos hTpos h2pos
  have hratio_le : (T.card : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one h2pos]
    have hc : T.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ T
    simpa only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hc
  have hhyp : ∑ S : Finset (Fin n), δ ^ S.card * fourierCoeff f S ^ 2 ≤
      lpNorm (1 + δ) f ^ 2 := by
    rw [← noiseStability_eq_sum]
    exact noiseStability_le_lpNorm_sq hδ0 hδ1 f
  have hlp : lpNorm (1 + δ) f ^ 2 ≤ (1 + ε) ^ 2 * ((T.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / (1 + δ)) := by
    have hp_pos : (0 : ℝ) < 1 + δ := by linarith
    have hexp_bound : 𝔼 x : Fin n → Bool, |f x| ^ (1 + δ) ≤
        (1 + ε) ^ (1 + δ) * ((T.card : ℝ) / (2 : ℝ) ^ n) := by
      rw [Finset.expect_eq_sum_div_card]
      have hcard_cube : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
        simp [Fintype.card_pi, Fintype.card_bool]
      rw [Finset.card_univ, hcard_cube]
      calc (∑ x : Fin n → Bool, |f x| ^ (1 + δ)) / (2 : ℝ) ^ n
          = (∑ x ∈ T, |f x| ^ (1 + δ)) / (2 : ℝ) ^ n := by
            congr 1
            symm
            refine Finset.sum_subset (Finset.subset_univ T) fun x _ hx => ?_
            rw [hsupp x hx, abs_zero, Real.zero_rpow hp_pos.ne']
        _ ≤ (∑ _x ∈ T, (1 + ε) ^ (1 + δ)) / (2 : ℝ) ^ n := by
            apply div_le_div_of_nonneg_right _ h2pos.le
            exact Finset.sum_le_sum fun x hx =>
              Real.rpow_le_rpow (abs_nonneg _) (hbd x hx) hp_pos.le
        _ = (1 + ε) ^ (1 + δ) * ((T.card : ℝ) / (2 : ℝ) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hnn : 0 ≤ 𝔼 x : Fin n → Bool, |f x| ^ (1 + δ) :=
      Finset.expect_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
    rw [lpNorm, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hnn,
      show (1 + δ)⁻¹ * (2 : ℝ) = 2 / (1 + δ) by ring]
    calc (𝔼 x : Fin n → Bool, |f x| ^ (1 + δ)) ^ (2 / (1 + δ))
        ≤ ((1 + ε) ^ (1 + δ) * ((T.card : ℝ) / (2 : ℝ) ^ n)) ^ (2 / (1 + δ)) :=
          Real.rpow_le_rpow hnn hexp_bound (div_nonneg (by norm_num) hp_pos.le)
      _ = ((1 + ε) ^ (1 + δ)) ^ (2 / (1 + δ)) * ((T.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / (1 + δ)) :=
          Real.mul_rpow (by positivity) hratio_pos.le
      _ = (1 + ε) ^ 2 * ((T.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / (1 + δ)) := by
          rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
  have hscale : ∑ S : Finset (Fin n),
      δ ^ S.card * (fourierCoeff f S * (2 : ℝ) ^ n / (T.card : ℝ)) ^ 2 =
      ((2 : ℝ) ^ n / (T.card : ℝ)) ^ 2 *
        ∑ S : Finset (Fin n), δ ^ S.card * fourierCoeff f S ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hscale]
  calc ((2 : ℝ) ^ n / (T.card : ℝ)) ^ 2 *
        ∑ S : Finset (Fin n), δ ^ S.card * fourierCoeff f S ^ 2
      ≤ ((2 : ℝ) ^ n / (T.card : ℝ)) ^ 2 *
        ((1 + ε) ^ 2 * ((T.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / (1 + δ))) :=
        mul_le_mul_of_nonneg_left (hhyp.trans hlp) (sq_nonneg _)
    _ = (1 + ε) ^ 2 * (((2 : ℝ) ^ n / (T.card : ℝ)) ^ (2 : ℝ) *
        ((2 : ℝ) ^ n / (T.card : ℝ)) ^ (-(2 / (1 + δ)))) := by
        rw [Real.rpow_neg (div_nonneg h2pos.le hTpos.le),
          ← Real.inv_rpow (div_nonneg h2pos.le hTpos.le),
          inv_div, ← Real.rpow_natCast, Nat.cast_ofNat]
        ring
    _ = (1 + ε) ^ 2 * ((2 : ℝ) ^ n / (T.card : ℝ)) ^ (2 * δ / (1 + δ)) := by
        rw [← Real.rpow_add (div_pos h2pos hTpos)]
        congr 2
        have hp_ne : (1 + δ) ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ (1 + ε) ^ 2 * ((2 : ℝ) ^ n / (T.card : ℝ)) ^ (2 * δ) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hge1 : 1 ≤ (2 : ℝ) ^ n / (T.card : ℝ) := by
          rw [one_le_div hTpos]
          have hc : T.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ T
          simpa only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hc
        refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
        rw [div_le_iff₀ (by linarith)]
        nlinarith

/-- Direct hypercontractivity Fourier-bias bound for any distribution `p` on `ι → Bool` with
min-entropy `H_∞(p)`, requiring no flatness or support approximation:
`∑ S, δ ^ |S| * (E_{x ~ p}[χ_S(x)])² ≤ 2 ^ (2 δ (|ι| - H_∞(p)))`. -/
theorem sum_rpow_fourier_sq_le_of_minEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ S : Finset ι, δ ^ S.card * (∑ x, (p x).toReal * chi ℝ S x) ^ 2 ≤
      (2 : ℝ) ^ (2 * δ * (Fintype.card ι - minEntropy p)) := by
  let N := Fintype.card ι
  let f : (ι → Bool) → ℝ := fun x => (2 : ℝ) ^ N * (p x).toReal
  have hf_fourier (S : Finset ι) : fourierCoeff f S = ∑ x, (p x).toReal * chi ℝ S x := by
    rw [fourierCoeff, Finset.expect_eq_sum_div_card]
    have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ N := by
      simp [N, Fintype.card_pi, Fintype.card_bool]
    rw [Finset.card_univ, hcard]
    have hnum : ∑ x : ι → Bool, f x * chi ℝ S x =
        (2 : ℝ) ^ N * ∑ x : ι → Bool, (p x).toReal * chi ℝ S x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [f]; ring
    rw [hnum, mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [← hf_fourier]
  have hhyp : ∑ S : Finset ι, δ ^ S.card * fourierCoeff f S ^ 2 ≤ lpNorm (1 + δ) f ^ 2 := by
    rw [← noiseStability_eq_sum]
    exact noiseStability_le_lpNorm_sq hδ0 hδ1 f
  refine hhyp.trans ?_
  have hp_pos : (0 : ℝ) < 1 + δ := by linarith
  have hexp_le : 𝔼 x : ι → Bool, |f x| ^ (1 + δ) ≤
      (2 : ℝ) ^ (δ * (N - minEntropy p)) := by
    rw [Finset.expect_eq_sum_div_card]
    have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ N := by
      simp [N, Fintype.card_pi, Fintype.card_bool]
    rw [Finset.card_univ, hcard]
    have hpt (x : ι → Bool) : |f x| ^ (1 + δ) ≤
        (2 : ℝ) ^ N * (2 : ℝ) ^ (δ * (N - minEntropy p)) * (p x).toReal := by
      have hf_nn : 0 ≤ f x := mul_nonneg (by positivity) ENNReal.toReal_nonneg
      rw [abs_of_nonneg hf_nn, Real.rpow_add' hf_nn hp_pos.ne', Real.rpow_one]
      have hfx_le : f x ≤ (2 : ℝ) ^ ((N : ℝ) - minEntropy p) := by
        dsimp only [f]
        calc (2 : ℝ) ^ N * (p x).toReal
            ≤ (2 : ℝ) ^ N * (2 : ℝ) ^ (-minEntropy p) :=
              mul_le_mul_of_nonneg_left (toReal_apply_le_rpow_neg_minEntropy p x) (by positivity)
          _ = (2 : ℝ) ^ ((N : ℝ) - minEntropy p) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
      have hrpow_le : (f x) ^ δ ≤ (2 : ℝ) ^ (δ * ((N : ℝ) - minEntropy p)) := by
        calc (f x) ^ δ
            ≤ ((2 : ℝ) ^ ((N : ℝ) - minEntropy p)) ^ δ := Real.rpow_le_rpow hf_nn hfx_le hδ0
          _ = (2 : ℝ) ^ (δ * ((N : ℝ) - minEntropy p)) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      calc f x * (f x) ^ δ
          ≤ f x * (2 : ℝ) ^ (δ * ((N : ℝ) - minEntropy p)) :=
            mul_le_mul_of_nonneg_left hrpow_le hf_nn
        _ = (2 : ℝ) ^ N * (2 : ℝ) ^ (δ * ((N : ℝ) - minEntropy p)) * (p x).toReal := by
            dsimp only [f]; ring
    calc (∑ x : ι → Bool, |f x| ^ (1 + δ)) / (2 : ℝ) ^ N
        ≤ (∑ x : ι → Bool, (2 : ℝ) ^ N * (2 : ℝ) ^ (δ * (N - minEntropy p)) * (p x).toReal) /
            (2 : ℝ) ^ N :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
      _ = (2 : ℝ) ^ (δ * (N - minEntropy p)) := by
          rw [← Finset.mul_sum, sum_toReal, mul_one, mul_div_cancel_left₀ _ (by positivity)]
  have hnn : 0 ≤ 𝔼 x : ι → Bool, |f x| ^ (1 + δ) :=
    Finset.expect_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  have hdef_nn : 0 ≤ (N : ℝ) - minEntropy p := by
    have hle := minEntropy_le_logb_card p
    have hc : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ N := by
      simp [N, Fintype.card_pi, Fintype.card_bool]
    rw [hc, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
    linarith
  rw [lpNorm, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hnn,
    show (1 + δ)⁻¹ * (2 : ℝ) = 2 / (1 + δ) by ring]
  calc (𝔼 x : ι → Bool, |f x| ^ (1 + δ)) ^ (2 / (1 + δ))
      ≤ ((2 : ℝ) ^ (δ * ((N : ℝ) - minEntropy p))) ^ (2 / (1 + δ)) :=
        Real.rpow_le_rpow hnn hexp_le (div_nonneg (by norm_num) hp_pos.le)
    _ = (2 : ℝ) ^ (δ * ((N : ℝ) - minEntropy p) * (2 / (1 + δ))) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (2 : ℝ) ^ (2 * δ * ((N : ℝ) - minEntropy p)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hle1 : 2 / (1 + δ) ≤ 2 := by
          rw [div_le_iff₀ hp_pos]; linarith
        have hm := mul_le_mul_of_nonneg_left hle1 (mul_nonneg hδ0 hdef_nn)
        linarith

/-- Finite-PMF Jensen inequality for concave `u ↦ u ^ r` (`0 < r ≤ 1`):
`∑ b, p b * (f b) ^ r ≤ (∑ b, p b * f b) ^ r`. -/
theorem sum_mul_rpow_le_rpow_sum [Fintype β] (p : PMF β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∑ b, (p b).toReal * (f b) ^ r ≤ (∑ b, (p b).toReal * f b) ^ r := by
  by_cases hr_eq : r = 1
  · subst hr_eq; simp
  have hr_lt : r < 1 := lt_of_le_of_ne hr1 hr_eq
  set m := ∑ b, (p b).toReal * f b
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (hf b)
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hzero (b : β) : (p b).toReal * (f b) ^ r = 0 := by
      have hterm : (p b).toReal * f b = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
          mul_nonneg ENNReal.toReal_nonneg (hf b')).mp hm0.symm b (Finset.mem_univ b)
      rcases mul_eq_zero.mp hterm with h1 | h2
      · simp [h1]
      · simp [h2, Real.zero_rpow hr0.ne']
    simp only [hzero, Finset.sum_const_zero, ← hm0, Real.zero_rpow hr0.ne', le_refl]
  · have hpt (b : β) : (f b) ^ r ≤ m ^ r * (r * (f b / m) + (1 - r)) := by
      have hy := Real.geom_mean_le_arith_mean2_weighted hr0.le (by linarith : 0 ≤ 1 - r)
        (div_nonneg (hf b) hm_pos.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow (hf b) hm_pos.le] at hy
      have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_pos_of_pos hm_pos r).le
      rwa [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hm_pos r).ne'] at hmul
    calc ∑ b, (p b).toReal * (f b) ^ r
        ≤ ∑ b, (p b).toReal * (m ^ r * (r * (f b / m) + (1 - r))) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpt b) ENNReal.toReal_nonneg
      _ = ∑ b, (m ^ r * r / m) * ((p b).toReal * f b) +
            ∑ b, (m ^ r * (1 - r)) * (p b).toReal := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = (m ^ r * r / m) * m + (m ^ r * (1 - r)) * 1 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, sum_toReal]
      _ = m ^ r := by
          field_simp
          ring

/-- Direct hypercontractivity + Jensen Fourier-bias bound for **average min-entropy**:
for any `0 < δ ≤ 1 / 2` and joint distribution `(W, X)` with `X : ι → Bool`,
`∑ S, δ ^ |S| * (E_X[χ_S(X)])² ≤ 2 ^ (2 δ (|ι| - H̃_∞(X | W)))`. -/
theorem sum_rpow_fourier_sq_le_of_avgMinEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] (joint : PMF (β × (ι → Bool))) {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∑ S : Finset ι, δ ^ S.card * (∑ x, ((joint.map Prod.snd) x).toReal * chi ℝ S x) ^ 2 ≤
      (2 : ℝ) ^ (2 * δ * (Fintype.card ι - avgMinEntropy joint)) := by
  let N := Fintype.card ι
  have hsq (S : Finset ι) :
      (∑ x, ((joint.map Prod.snd) x).toReal * chi ℝ S x) ^ 2 ≤
        ∑ b : β, ((joint.map Prod.fst) b).toReal *
          (∑ x, (conditionalSnd joint b x).toReal * chi ℝ S x) ^ 2 := by
    have hlaw : ∑ x, ((joint.map Prod.snd) x).toReal * chi ℝ S x =
        ∑ b : β, ((joint.map Prod.fst) b).toReal *
          (∑ x, (conditionalSnd joint b x).toReal * chi ℝ S x) := by
      rw [sum_map_mul joint Prod.snd (fun x => chi ℝ S x), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
    rw [hlaw]
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun b => ((joint.map Prod.fst) b).toReal *
        (∑ x, (conditionalSnd joint b x).toReal * chi ℝ S x))
      (f := fun b => ((joint.map Prod.fst) b).toReal)
      (g := fun b => ((joint.map Prod.fst) b).toReal *
        (∑ x, (conditionalSnd joint b x).toReal * chi ℝ S x) ^ 2)
      (fun _ _ => ENNReal.toReal_nonneg)
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (fun _ _ => by ring_nf; rfl)
    simpa only [sum_toReal, one_mul] using hcs
  calc ∑ S : Finset ι, δ ^ S.card * (∑ x, ((joint.map Prod.snd) x).toReal * chi ℝ S x) ^ 2
      ≤ ∑ S : Finset ι, δ ^ S.card * ∑ b : β, ((joint.map Prod.fst) b).toReal *
          (∑ x, (conditionalSnd joint b x).toReal * chi ℝ S x) ^ 2 :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hsq S) (by positivity)
    _ = ∑ b : β, ((joint.map Prod.fst) b).toReal *
          ∑ S : Finset ι, δ ^ S.card *
            (∑ x, (conditionalSnd joint b x).toReal * chi ℝ S x) ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ∑ b : β, ((joint.map Prod.fst) b).toReal *
          (2 : ℝ) ^ (2 * δ * ((N : ℝ) - minEntropy (conditionalSnd joint b))) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (sum_rpow_fourier_sq_le_of_minEntropy (conditionalSnd joint b) hδ0.le (by linarith))
          ENNReal.toReal_nonneg
    _ = (2 : ℝ) ^ (2 * δ * (N : ℝ)) *
          ∑ b : β, ((joint.map Prod.fst) b).toReal *
            ((2 : ℝ) ^ (-minEntropy (conditionalSnd joint b))) ^ (2 * δ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_left_comm,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2
        ring
    _ ≤ (2 : ℝ) ^ (2 * δ * (N : ℝ)) * (avgGuessProb joint) ^ (2 * δ) :=
        mul_le_mul_of_nonneg_left
          (sum_mul_rpow_le_rpow_sum (joint.map Prod.fst)
            (fun b => (2 : ℝ) ^ (-minEntropy (conditionalSnd joint b)))
            (fun _ => (two_rpow_neg_minEntropy_pos _).le) (by linarith) (by linarith))
          (by positivity)
    _ = (2 : ℝ) ^ (2 * δ * ((N : ℝ) - avgMinEntropy joint)) := by
        rw [← two_rpow_neg_avgMinEntropy joint, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring

end Papers.arxiv_2510_17717
