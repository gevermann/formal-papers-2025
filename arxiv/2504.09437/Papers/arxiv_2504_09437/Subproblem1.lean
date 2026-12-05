module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Amiriara, Mahtab Mirmohseni, Rahim
   Tafazolli, "PLS-Assisted Offloading for Edge Computing-Enabled Post-Quantum Security in
   Resource-Constrained Devices", arXiv:2504.09437, https://arxiv.org/abs/2504.09437. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2504_09437.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-problem 1: DC Decomposition, Taylor Majorizers, and SCA Convexity (`arXiv:2504.09437`, III-A)

This module formalizes Sub-problem 1 (`(SP1)`) and its successive convex approximation (`(SP1.r)`)
from Section III-A of Hamid Amiriara, Mahtab Mirmohseni, and Rahim Tafazolli, *PLS-Assisted
Offloading for Edge Computing-Enabled Post-Quantum Security in Resource-Constrained Devices*
(`arXiv:2504.09437`, `main.tex:249-296`).

## Main definitions

* `Papers.arxiv_2504_09437.IsSP1Feasible`, `IsSP1rFeasible`, `sp1rFeasibleSet`: Feasible sets
  for `(SP1)` (`eq:SP1_obj`–`eq:SP1_cons`) and its `r`-th convex SCA subproblem `(SP1.r)`
  (`eq:SP1r_obj`–`eq:SP1r_cons`).
* `Papers.arxiv_2504_09437.rcdConcaveI`, `rcdConcaveJ`, `jTaylor`: DC decomposition of
  `R_k^{\mathrm{RCD}}` (`eq:RCD_decomp`, `main.tex:261-264`) and first-order Taylor upper bound
  `\hat{J}_k^{(r)}` (`eq:J_taylor`, `main.tex:267`).
* `Papers.arxiv_2504_09437.eveConcaveS`, `eveConcaveW`, `sTaylor`: DC decomposition of
  `R_k^{\mathrm{EVE},\mathrm{UB}}` (`eq:UR_EVE_decomp`, `main.tex:273-276`) and first-order Taylor
  upper bound `\hat{S}_k^{(r)}` (`eq:S_taylor`, `main.tex:280`).
* `Papers.arxiv_2504_09437.scaSurrogateRate`: Concave SCA minorant
  `I(p) - \hat{J}_k^{(r)}(p) - \hat{S}_k^{(r)}(p) + W_k(p)` (`eq:SP1r_cons`, `main.tex:290-291`).

## Main results

* `Papers.arxiv_2504_09437.isP2Feasible_iff_isSP1Feasible`: Equivalence of `(SP1)` with `(P.2)`
  for fixed computing allocations and binary offloading decisions.
* `Papers.arxiv_2504_09437.rcdRate_eq_I_sub_J`, `eveRateUB_eq_S_sub_W`: Exact DC decompositions.
* `Papers.arxiv_2504_09437.concaveOn_rcdConcaveI`, `concaveOn_rcdConcaveJ`,
  `concaveOn_eveConcaveS`, `concaveOn_eveConcaveW`, `concaveOn_scaSurrogateRate`: Concavity of the
  logarithmic components and SCA surrogate rate.
* `Papers.arxiv_2504_09437.hasFDerivAt_rcdConcaveJ`, `hasFDerivAt_eveConcaveS`,
  `rcdConcaveJ_le_jTaylor`, `eveConcaveS_le_sTaylor`: Exact Fréchet first-order Taylor identities
  and global upper-bound inequalities.
* `Papers.arxiv_2504_09437.convex_sp1rFeasibleSet`, `convexOn_sp1rObj`: Convexity of `(SP1.r)`
  (`main.tex:296`).
* `Papers.arxiv_2504_09437.sp1rFeasible_imp_sp1Feasible`, `self_sp1rFeasible_of_sp1Feasible`,
  `sca_step_nonincreasing`: Inner-approximation feasibility preservation and monotone SCA descent.
-/

public section

namespace Papers.arxiv_2504_09437

open scoped BigOperators

variable {K : ℕ}

/-- The nonnegative transmit-power orthant `\{p \in \mathbb{R}^K \mid \forall k, 0 ≤ p_k\}`. -/
@[expose]
def nonnegPowers : Set (Fin K → ℝ) :=
  {p | ∀ k, 0 ≤ p k}

/-- `nonnegPowers` is a convex subset of `Fin K → ℝ`. -/
theorem convex_nonnegPowers : Convex ℝ (nonnegPowers (K := K)) := by
  intro p hp q hq a b ha hb _ k
  exact add_nonneg (mul_nonneg ha (hp k)) (mul_nonneg hb (hq k))

/-- Required minimum secrecy rate `d_k / (B (t_k^{\mathrm{Th}} - T_k^{\mathrm{Off}}))` appearing
on the right-hand side of `eq:SP1_cons` (`main.tex:255`) and `eq:SP1r_cons` (`main.tex:291`). -/
@[expose]
noncomputable def requiredSecrecyRate (sys : SystemParams K) (f : Fin K → ℝ)
    (k : Fin K) (t : ℝ) : ℝ :=
  sys.dataSize k / (sys.bandwidth * (t - offloadingLatency sys f k))

/-- Feasibility for Sub-problem 1 `(SP1)` (`eq:SP1_obj`–`eq:SP1_cons`, `main.tex:253-257`) with
fixed computing capacity allocation `f` and binary offloading vector `α`, retaining the
non-offloading latency bound from `eq:P1_auxiliary` (`main.tex:237`) and the implicit domain
`T_k^{\mathrm{Off}} < t_k^{\mathrm{Th}}` for offloading devices. -/
structure IsSP1Feasible (sys : SystemParams K) (f α p tTh : Fin K → ℝ) : Prop where
  /-- Nonnegativity of transmit powers `0 ≤ p_k`. -/
  power_nonneg : ∀ k, 0 ≤ p k
  /-- Maximum transmit power constraint `p_k ≤ p^{\mathrm{Max}}` (`eq:power_constraint`). -/
  power_le_max : ∀ k, p k ≤ sys.maxPower
  /-- Local latency threshold bound for non-offloading RCDs (from `eq:P1_auxiliary`). -/
  nonOff_latency_le : ∀ k, α k = 0 → localLatency sys k ≤ tTh k
  /-- Strict domain condition `T_k^{\mathrm{Off}} < t_k^{\mathrm{Th}}` for offloading RCDs. -/
  off_time_gt : ∀ k, α k = 1 → offloadingLatency sys f k < tTh k
  /-- Secrecy rate lower bound constraint (`eq:SP1_cons`, `main.tex:255`). -/
  off_rate_ge : ∀ k, α k = 1 → requiredSecrecyRate sys f k (tTh k) ≤ secrecyRateLB sys p k

/-- Equivalence of the offloading latency constraint
`T_k^{\mathrm{Tot},\mathrm{UB}} ≤ t_k^{\mathrm{Th}}` (with `0 < SR_k^{\mathrm{LB}}`) and the rate
constraint `eq:SP1_cons` (`main.tex:255`). -/
theorem sp1Cons_iff_totalLatencyUB_le (sys : SystemParams K) {f α p tTh : Fin K → ℝ} {k : Fin K}
    (hα : α k = 1) :
    (0 < secrecyRateLB sys p k ∧ totalLatencyUB sys p f α k ≤ tTh k) ↔
    (offloadingLatency sys f k < tTh k ∧
      requiredSecrecyRate sys f k (tTh k) ≤ secrecyRateLB sys p k) := by
  rw [totalLatencyUB_of_one sys p f α hα]
  dsimp only [requiredSecrecyRate]
  constructor
  · rintro ⟨hsr, hle⟩
    have htra : 0 < transmissionLatency sys (secrecyRateLB sys p k) k :=
      transmissionLatency_pos sys hsr k
    have hdt : 0 < tTh k - offloadingLatency sys f k := by linarith
    refine ⟨by linarith, ?_⟩
    exact (transmissionLatency_le_iff sys hsr hdt k).mp (by linarith)
  · rintro ⟨hgt, hge⟩
    have hdt : 0 < tTh k - offloadingLatency sys f k := sub_pos.mpr hgt
    have hreq_pos : 0 < sys.dataSize k / (sys.bandwidth * (tTh k - offloadingLatency sys f k)) :=
      div_pos (sys.dataSize_pos k) (mul_pos sys.bandwidth_pos hdt)
    have hsr : 0 < secrecyRateLB sys p k := lt_of_lt_of_le hreq_pos hge
    have htra := (transmissionLatency_le_iff sys hsr hdt k).mpr hge
    exact ⟨hsr, by linarith⟩

/-- For fixed feasible computing allocation `f` and binary offloading decisions `α`, `(SP1)` has
the exact same feasible `(p, tTh)` pairs as `(P.2)` (`main.tex:251-257`). -/
theorem isP2Feasible_iff_isSP1Feasible {sys : SystemParams K} {f α p tTh : Fin K → ℝ}
    (hbin : IsBinary α) (hcap : ∑ k, α k * f k ≤ sys.totalCap)
    (hfpos : ∀ k, α k = 1 → 0 < f k) :
    IsP2Feasible sys p f α tTh ↔ IsSP1Feasible sys f α p tTh := by
  constructor
  · intro h
    refine ⟨h.power_nonneg, h.power_le_max, ?_, ?_, ?_⟩
    · intro k h0
      have := h.latencyUB_le k
      rwa [totalLatencyUB_of_zero sys p f α h0] at this
    · intro k h1
      exact ((sp1Cons_iff_totalLatencyUB_le sys h1).mp
        ⟨h.secrecyLB_pos k h1, h.latencyUB_le k⟩).1
    · intro k h1
      exact ((sp1Cons_iff_totalLatencyUB_le sys h1).mp
        ⟨h.secrecyLB_pos k h1, h.latencyUB_le k⟩).2
  · intro h
    refine ⟨h.power_nonneg, h.power_le_max, hcap, hbin, hfpos, ?_, ?_⟩
    · intro k h1
      exact ((sp1Cons_iff_totalLatencyUB_le sys h1).mpr
        ⟨h.off_time_gt k h1, h.off_rate_ge k h1⟩).1
    · intro k
      rcases hbin k with h0 | h1
      · rw [totalLatencyUB_of_zero sys p f α h0]
        exact h.nonOff_latency_le k h0
      · exact ((sp1Cons_iff_totalLatencyUB_le sys h1).mpr
          ⟨h.off_time_gt k h1, h.off_rate_ge k h1⟩).2

/-! ### Helper Lemmas for Base-2 Logarithm Concavity and First-Order Upper Bounds -/

/-- Concavity of `\log_2` on positive real numbers (`x \mapsto \log_2 x`). -/
private theorem logb_two_concave_comb {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.logb 2 u + b * Real.logb 2 v ≤ Real.logb 2 (a * u + b * v) := by
  have hm : 0 < a * u + b * v := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_mul, one_mul, zero_add]
      exact hv
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_le : Real.log (u / (a * u + b * v)) ≤ u / (a * u + b * v) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu hm)
  have hv_le : Real.log (v / (a * u + b * v)) ≤ v / (a * u + b * v) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv hm)
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hm)] at hu_le
  rw [Real.log_div (ne_of_gt hv) (ne_of_gt hm)] at hv_le
  have hcomb : a * (Real.log u - Real.log (a * u + b * v)) +
      b * (Real.log v - Real.log (a * u + b * v)) ≤
      a * (u / (a * u + b * v) - 1) + b * (v / (a * u + b * v) - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left hu_le ha) (mul_le_mul_of_nonneg_left hv_le hb)
  have hrhs : a * (u / (a * u + b * v) - 1) + b * (v / (a * u + b * v) - 1) = 0 := by
    have hm_ne : a * u + b * v ≠ 0 := ne_of_gt hm
    field_simp
    nlinarith
  have hlog_ineq : a * Real.log u + b * Real.log v ≤ Real.log (a * u + b * v) := by
    have hrewrite : a * (Real.log u - Real.log (a * u + b * v)) +
        b * (Real.log v - Real.log (a * u + b * v)) =
        a * Real.log u + b * Real.log v - (a + b) * Real.log (a * u + b * v) := by ring
    rw [hrewrite, hab, one_mul] at hcomb
    linarith
  dsimp only [Real.logb]
  have hdiv := div_le_div_of_nonneg_right hlog_ineq (le_of_lt hlog2)
  linarith [show a * (Real.log u / Real.log 2) + b * (Real.log v / Real.log 2) =
      (a * Real.log u + b * Real.log v) / Real.log 2 by ring]

/-- First-order tangent upper bound for `\log_2`: for any `u, v > 0`,
`\log_2 u ≤ \log_2 v + (u - v) / (\ln 2 \cdot v)`. -/
private theorem logb_two_le_tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.logb 2 u ≤ Real.logb 2 v + (u - v) / (Real.log 2 * v) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv)] at h1
  have h2 : Real.log u - Real.log v ≤ (u - v) / v := by
    have hv_ne : v ≠ 0 := ne_of_gt hv
    have heq : u / v - 1 = (u - v) / v := by field_simp
    linarith
  have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hlog2)
  dsimp only [Real.logb]
  have h4 : (Real.log u - Real.log v) / Real.log 2 =
      Real.log u / Real.log 2 - Real.log v / Real.log 2 := sub_div _ _ _
  have h5 : (u - v) / v / Real.log 2 = (u - v) / (Real.log 2 * v) := by
    rw [div_div, mul_comm]
  linarith

/-- Concavity of `p \mapsto \log_2 (\sum_{i \in S} p_i w_i + c)` on `nonnegPowers` when
`w_i ≥ 0` and `c > 0`. -/
private theorem concaveOn_logb_two_affine {w : Fin K → ℝ} {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) :
    ConcaveOn ℝ (nonnegPowers (K := K)) (fun p ↦ Real.logb 2 (∑ i, p i * w i + c)) := by
  refine ⟨convex_nonnegPowers, ?_⟩
  intro p hp q hq a b ha hb hab
  have hu : 0 < ∑ i, p i * w i + c := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hp i) (hw i)]
  have hv : 0 < ∑ i, q i * w i + c := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hq i) (hw i)]
  have hlin : a * (∑ i, p i * w i + c) + b * (∑ i, q i * w i + c) =
      ∑ i, (a • p + b • q) i * w i + c := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith
  simpa only [smul_eq_mul, hlin] using logb_two_concave_comb hu hv ha hb hab

/-- Exact Fréchet derivative of `p \mapsto \log_2 (\sum_i p_i w_i + c)` at `pRef` when the
argument is strictly positive. -/
private theorem hasFDerivAt_logb_two_affine {w : Fin K → ℝ} {c : ℝ} {pRef : Fin K → ℝ}
    (hpos : 0 < ∑ i, pRef i * w i + c) :
    HasFDerivAt (fun p : Fin K → ℝ ↦ Real.logb 2 (∑ i, p i * w i + c))
      (((Real.log 2 * (∑ i, pRef i * w i + c))⁻¹) •
        (∑ i : Fin K, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i))
      pRef := by
  let L : (Fin K → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin K, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i
  have hL_apply : ∀ p : Fin K → ℝ, L p = ∑ i, p i * w i := by
    intro p
    simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have haff : HasFDerivAt (fun p : Fin K → ℝ ↦ ∑ i, p i * w i + c) L pRef := by
    have h1 : HasFDerivAt (fun p : Fin K → ℝ ↦ L p + c) L pRef :=
      (L.hasFDerivAt (x := pRef)).add_const c
    simpa only [hL_apply] using h1
  have hlog : HasFDerivAt (fun p : Fin K → ℝ ↦ Real.log (∑ i, p i * w i + c))
      ((∑ i, pRef i * w i + c)⁻¹ • L) pRef :=
    haff.log (ne_of_gt hpos)
  have hlogb : HasFDerivAt (fun p : Fin K → ℝ ↦ Real.log (∑ i, p i * w i + c) / Real.log 2)
      ((Real.log 2)⁻¹ • ((∑ i, pRef i * w i + c)⁻¹ • L)) pRef := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using hlog.const_mul (Real.log 2)⁻¹
  have hsmul : (Real.log 2)⁻¹ • ((∑ i, pRef i * w i + c)⁻¹ • L) =
      (Real.log 2 * (∑ i, pRef i * w i + c))⁻¹ • L := by
    rw [smul_smul, ← mul_inv]
  rw [hsmul] at hlogb
  exact hlogb

/-! ### DC Decomposition & Taylor Bound for `R_k^{\mathrm{RCD}}` (`eq:RCD_decomp`, `eq:J_taylor`) -/

/-- First concave term
`I(\mathbf{p}) = \log_2(\sum_{i \in \mathcal{K}} p_i h_i + \sigma_{\mathrm{RCD}}^2)`
in the DC decomposition `eq:RCD_decomp` (`main.tex:264`). -/
@[expose]
noncomputable def rcdConcaveI (sys : SystemParams K) (p : Fin K → ℝ) : ℝ :=
  Real.logb 2 (rcdTotalPower sys p)

/-- Second concave term `J_k(\mathbf{p}) = \log_2(\sum_{j \ne k} p_j h_j + \sigma_{\mathrm{RCD}}^2)`
in the DC decomposition `eq:RCD_decomp` (`main.tex:264`). -/
@[expose]
noncomputable def rcdConcaveJ (sys : SystemParams K) (k : Fin K) (p : Fin K → ℝ) : ℝ :=
  Real.logb 2 (rcdInterfNoise sys p k)

/-- Exact DC decomposition `R_k^{\mathrm{RCD}}(\mathbf{p}) = I(\mathbf{p}) - J_k(\mathbf{p})`
(`eq:RCD_decomp`, `main.tex:261`). -/
theorem rcdRate_eq_I_sub_J (sys : SystemParams K) {p : Fin K → ℝ}
    (hp : p ∈ nonnegPowers) (k : Fin K) :
    rcdRate sys p k = rcdConcaveI sys p - rcdConcaveJ sys k p :=
  rcdRate_eq_logb_sub sys hp k

/-- `I(\mathbf{p})` is concave on `nonnegPowers` (`main.tex:259-264`). -/
theorem concaveOn_rcdConcaveI (sys : SystemParams K) :
    ConcaveOn ℝ (nonnegPowers (K := K)) (rcdConcaveI sys) :=
  concaveOn_logb_two_affine sys.pqesGain_nonneg sys.noiseRcd_pos

/-- `J_k(\mathbf{p})` is concave on `nonnegPowers` (`main.tex:259-264`). -/
theorem concaveOn_rcdConcaveJ (sys : SystemParams K) (k : Fin K) :
    ConcaveOn ℝ (nonnegPowers (K := K)) (rcdConcaveJ sys k) := by
  let w : Fin K → ℝ := fun i ↦ if i = k then 0 else sys.pqesGain i
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · exact sys.pqesGain_nonneg i
  have heq : rcdConcaveJ sys k = fun p ↦ Real.logb 2 (∑ i, p i * w i + sys.noiseRcd) := by
    ext p
    dsimp only [rcdConcaveJ, w]
    rw [rcdInterfNoise_eq_sum_ite]
  rw [heq]
  exact concaveOn_logb_two_affine hw sys.noiseRcd_pos

/-- Continuous linear map giving the Fréchet derivative of `J_k` at `pRef`. -/
@[expose]
noncomputable def jGradCLM (sys : SystemParams K) (k : Fin K) (pRef : Fin K → ℝ) :
    (Fin K → ℝ) →L[ℝ] ℝ :=
  (Real.log 2 * rcdInterfNoise sys pRef k)⁻¹ •
    (∑ i : Fin K, (if i = k then (0 : ℝ) else sys.pqesGain i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i)

/-- Evaluation of `jGradCLM` matches the numerator/denominator in `eq:J_taylor` (`main.tex:267`). -/
theorem jGradCLM_apply (sys : SystemParams K) (k : Fin K) (pRef v : Fin K → ℝ) :
    jGradCLM sys k pRef v =
      (∑ i ∈ Finset.univ.erase k, v i * sys.pqesGain i) /
        (Real.log 2 * rcdInterfNoise sys pRef k) := by
  dsimp only [jGradCLM]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [div_eq_inv_mul]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun i ↦ (if i = k then (0 : ℝ) else sys.pqesGain i) * v i) (Finset.mem_univ k)]
  simp only [↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ k := Finset.ne_of_mem_erase hi
  simp only [hne, ↓reduceIte, mul_comm]

/-- First-order Taylor upper bound `\hat{J}_k^{(r)}(\mathbf{p})` around `\mathbf{p}^{(r)}`
(`eq:J_taylor`, `main.tex:267`). -/
@[expose]
noncomputable def jTaylor (sys : SystemParams K) (k : Fin K) (pRef p : Fin K → ℝ) : ℝ :=
  rcdConcaveJ sys k pRef +
    (∑ i ∈ Finset.univ.erase k, (p i - pRef i) * sys.pqesGain i) /
      (Real.log 2 * rcdInterfNoise sys pRef k)

/-- Exact Fréchet derivative of `J_k` at any `pRef ∈ nonnegPowers` (`main.tex:267-270`). -/
theorem hasFDerivAt_rcdConcaveJ (sys : SystemParams K) {pRef : Fin K → ℝ}
    (hpRef : pRef ∈ nonnegPowers) (k : Fin K) :
    HasFDerivAt (rcdConcaveJ sys k) (jGradCLM sys k pRef) pRef := by
  let w : Fin K → ℝ := fun i ↦ if i = k then 0 else sys.pqesGain i
  have hsum_eq : ∀ p : Fin K → ℝ, ∑ i, p i * w i + sys.noiseRcd = rcdInterfNoise sys p k :=
    fun p ↦ (rcdInterfNoise_eq_sum_ite sys p k).symm
  have hpos : 0 < ∑ i, pRef i * w i + sys.noiseRcd := by
    rw [hsum_eq]
    exact rcdInterfNoise_pos sys hpRef k
  have hf := hasFDerivAt_logb_two_affine (w := w) (c := sys.noiseRcd) hpos
  have hfun : (fun p ↦ Real.logb 2 (∑ i, p i * w i + sys.noiseRcd)) = rcdConcaveJ sys k := by
    ext p
    dsimp only [rcdConcaveJ]
    rw [hsum_eq]
  rw [hfun, hsum_eq] at hf
  exact hf

/-- `\hat{J}_k^{(r)}(\mathbf{p})` equals the exact first-order Fréchet Taylor polynomial of `J_k`
around `\mathbf{p}^{(r)}` (`main.tex:270`). -/
theorem jTaylor_eq_firstOrderTaylor (sys : SystemParams K) (k : Fin K) (pRef p : Fin K → ℝ) :
    jTaylor sys k pRef p = rcdConcaveJ sys k pRef + jGradCLM sys k pRef (p - pRef) := by
  dsimp only [jTaylor]
  rw [jGradCLM_apply]
  rfl

/-- Tightness at the expansion point:
`\hat{J}_k^{(r)}(\mathbf{p}^{(r)}) = J_k(\mathbf{p}^{(r)})`. -/
theorem jTaylor_self (sys : SystemParams K) (k : Fin K) (pRef : Fin K → ℝ) :
    jTaylor sys k pRef pRef = rcdConcaveJ sys k pRef := by
  dsimp only [jTaylor]
  simp

/-- Global upper bound (`main.tex:265-270`): `J_k(\mathbf{p}) ≤ \hat{J}_k^{(r)}(\mathbf{p})` for
all nonnegative power vectors `\mathbf{p}, \mathbf{p}^{(r)}`. -/
theorem rcdConcaveJ_le_jTaylor (sys : SystemParams K) {pRef p : Fin K → ℝ}
    (hpRef : pRef ∈ nonnegPowers) (hp : p ∈ nonnegPowers) (k : Fin K) :
    rcdConcaveJ sys k p ≤ jTaylor sys k pRef p := by
  dsimp only [rcdConcaveJ, jTaylor]
  rw [← rcdInterfNoise_sub sys p pRef k]
  exact logb_two_le_tangent (rcdInterfNoise_pos sys hp k) (rcdInterfNoise_pos sys hpRef k)

/-- `\hat{J}_k^{(r)}` is convex on `nonnegPowers` (in fact affine). -/
theorem convexOn_jTaylor (sys : SystemParams K) (k : Fin K) (pRef : Fin K → ℝ) :
    ConvexOn ℝ (nonnegPowers (K := K)) (jTaylor sys k pRef) := by
  refine ⟨convex_nonnegPowers, ?_⟩
  intro p _ q _ a b _ _ hab
  simp only [jTaylor_eq_firstOrderTaylor, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hlin : a • p + b • q - pRef = a • (p - pRef) + b • (q - pRef) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb_eq]
    ring
  rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb_eq]
  linarith

/-! ### DC Decomposition & Taylor Bound for `R_k^{\mathrm{EVE},\mathrm{UB}}` (`eq:UR_EVE_decomp`) -/

/-- First concave term
`S_k(\mathbf{p}) = \log_2(p_k g_k^+ + \sum_{i \ne k} p_i g_i^- + \sigma_{\mathrm{EVE}}^2)`
in `eq:UR_EVE_decomp` (`main.tex:276`). -/
@[expose]
noncomputable def eveConcaveS (sys : SystemParams K) (k : Fin K) (p : Fin K → ℝ) : ℝ :=
  Real.logb 2 (eveUBTotalPower sys p k)

/-- Second concave term
`W_k(\mathbf{p}) = \log_2(\sum_{i \ne k} p_i g_i^- + \sigma_{\mathrm{EVE}}^2)`
in `eq:UR_EVE_decomp` (`main.tex:276`). -/
@[expose]
noncomputable def eveConcaveW (sys : SystemParams K) (k : Fin K) (p : Fin K → ℝ) : ℝ :=
  Real.logb 2 (eveUBInterfNoise sys p k)

/-- Exact DC decomposition
`R_k^{\mathrm{EVE},\mathrm{UB}}(\mathbf{p}) = S_k(\mathbf{p}) - W_k(\mathbf{p})`
(`eq:UR_EVE_decomp`, `main.tex:273`). -/
theorem eveRateUB_eq_S_sub_W (sys : SystemParams K) {p : Fin K → ℝ}
    (hp : p ∈ nonnegPowers) (k : Fin K) :
    eveRateUB sys p k = eveConcaveS sys k p - eveConcaveW sys k p :=
  eveRateUB_eq_logb_sub sys hp k

/-- `S_k(\mathbf{p})` is concave on `nonnegPowers` (`main.tex:271-277`). -/
theorem concaveOn_eveConcaveS (sys : SystemParams K) (k : Fin K) :
    ConcaveOn ℝ (nonnegPowers (K := K)) (eveConcaveS sys k) := by
  let w : Fin K → ℝ := fun i ↦ if i = k then gPlus sys k else gMinus sys i
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp only [w]
    split_ifs
    · exact gPlus_nonneg sys k
    · exact gMinus_nonneg sys i
  have heq : eveConcaveS sys k = fun p ↦ Real.logb 2 (∑ i, p i * w i + sys.noiseEve) := by
    ext p
    dsimp only [eveConcaveS, w]
    rw [eveUBTotalPower_eq_sum_ite]
  rw [heq]
  exact concaveOn_logb_two_affine hw sys.noiseEve_pos

/-- `W_k(\mathbf{p})` is concave on `nonnegPowers` (`main.tex:271-277`). -/
theorem concaveOn_eveConcaveW (sys : SystemParams K) (k : Fin K) :
    ConcaveOn ℝ (nonnegPowers (K := K)) (eveConcaveW sys k) := by
  let w : Fin K → ℝ := fun i ↦ if i = k then 0 else gMinus sys i
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · exact gMinus_nonneg sys i
  have heq : eveConcaveW sys k = fun p ↦ Real.logb 2 (∑ i, p i * w i + sys.noiseEve) := by
    ext p
    dsimp only [eveConcaveW, w]
    rw [eveUBInterfNoise_eq_sum_ite]
  rw [heq]
  exact concaveOn_logb_two_affine hw sys.noiseEve_pos

/-- Continuous linear map giving the Fréchet derivative of `S_k` at `pRef`. -/
@[expose]
noncomputable def sGradCLM (sys : SystemParams K) (k : Fin K) (pRef : Fin K → ℝ) :
    (Fin K → ℝ) →L[ℝ] ℝ :=
  (Real.log 2 * eveUBTotalPower sys pRef k)⁻¹ •
    (∑ i : Fin K, (if i = k then gPlus sys k else gMinus sys i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i)

/-- Evaluation of `sGradCLM` matches the numerator/denominator in `eq:S_taylor` (`main.tex:280`). -/
theorem sGradCLM_apply (sys : SystemParams K) (k : Fin K) (pRef v : Fin K → ℝ) :
    sGradCLM sys k pRef v =
      (v k * gPlus sys k + ∑ i ∈ Finset.univ.erase k, v i * gMinus sys i) /
        (Real.log 2 * eveUBTotalPower sys pRef k) := by
  dsimp only [sGradCLM]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [div_eq_inv_mul]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun i ↦ (if i = k then gPlus sys k else gMinus sys i) * v i) (Finset.mem_univ k)]
  simp only [↓reduceIte, mul_comm (gPlus sys k) (v k)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ k := Finset.ne_of_mem_erase hi
  simp only [hne, ↓reduceIte, mul_comm]

/-- First-order Taylor upper bound `\hat{S}_k^{(r)}(\mathbf{p})` around `\mathbf{p}^{(r)}`
(`eq:S_taylor`, `main.tex:280`). -/
@[expose]
noncomputable def sTaylor (sys : SystemParams K) (k : Fin K) (pRef p : Fin K → ℝ) : ℝ :=
  eveConcaveS sys k pRef +
    ((p k - pRef k) * gPlus sys k + ∑ i ∈ Finset.univ.erase k, (p i - pRef i) * gMinus sys i) /
      (Real.log 2 * eveUBTotalPower sys pRef k)

/-- Exact Fréchet derivative of `S_k` at any `pRef ∈ nonnegPowers` (`main.tex:277-282`). -/
theorem hasFDerivAt_eveConcaveS (sys : SystemParams K) {pRef : Fin K → ℝ}
    (hpRef : pRef ∈ nonnegPowers) (k : Fin K) :
    HasFDerivAt (eveConcaveS sys k) (sGradCLM sys k pRef) pRef := by
  let w : Fin K → ℝ := fun i ↦ if i = k then gPlus sys k else gMinus sys i
  have hsum_eq : ∀ p : Fin K → ℝ, ∑ i, p i * w i + sys.noiseEve = eveUBTotalPower sys p k :=
    fun p ↦ (eveUBTotalPower_eq_sum_ite sys p k).symm
  have hpos : 0 < ∑ i, pRef i * w i + sys.noiseEve := by
    rw [hsum_eq]
    exact eveUBTotalPower_pos sys hpRef k
  have hf := hasFDerivAt_logb_two_affine (w := w) (c := sys.noiseEve) hpos
  have hfun : (fun p ↦ Real.logb 2 (∑ i, p i * w i + sys.noiseEve)) = eveConcaveS sys k := by
    ext p
    dsimp only [eveConcaveS]
    rw [hsum_eq]
  rw [hfun, hsum_eq] at hf
  exact hf

/-- `\hat{S}_k^{(r)}(\mathbf{p})` equals the exact first-order Fréchet Taylor polynomial of `S_k`
around `\mathbf{p}^{(r)}` (`main.tex:277-282`). -/
theorem sTaylor_eq_firstOrderTaylor (sys : SystemParams K) (k : Fin K) (pRef p : Fin K → ℝ) :
    sTaylor sys k pRef p = eveConcaveS sys k pRef + sGradCLM sys k pRef (p - pRef) := by
  dsimp only [sTaylor]
  rw [sGradCLM_apply]
  rfl

/-- Tightness at the expansion point:
`\hat{S}_k^{(r)}(\mathbf{p}^{(r)}) = S_k(\mathbf{p}^{(r)})`. -/
theorem sTaylor_self (sys : SystemParams K) (k : Fin K) (pRef : Fin K → ℝ) :
    sTaylor sys k pRef pRef = eveConcaveS sys k pRef := by
  dsimp only [sTaylor]
  simp

/-- Global upper bound (`main.tex:277-282`): `S_k(\mathbf{p}) ≤ \hat{S}_k^{(r)}(\mathbf{p})` for
all nonnegative power vectors `\mathbf{p}, \mathbf{p}^{(r)}`. -/
theorem eveConcaveS_le_sTaylor (sys : SystemParams K) {pRef p : Fin K → ℝ}
    (hpRef : pRef ∈ nonnegPowers) (hp : p ∈ nonnegPowers) (k : Fin K) :
    eveConcaveS sys k p ≤ sTaylor sys k pRef p := by
  dsimp only [eveConcaveS, sTaylor]
  rw [← eveUBTotalPower_sub sys p pRef k]
  exact logb_two_le_tangent (eveUBTotalPower_pos sys hp k) (eveUBTotalPower_pos sys hpRef k)

/-- `\hat{S}_k^{(r)}` is convex on `nonnegPowers` (in fact affine). -/
theorem convexOn_sTaylor (sys : SystemParams K) (k : Fin K) (pRef : Fin K → ℝ) :
    ConvexOn ℝ (nonnegPowers (K := K)) (sTaylor sys k pRef) := by
  refine ⟨convex_nonnegPowers, ?_⟩
  intro p _ q _ a b _ _ hab
  simp only [sTaylor_eq_firstOrderTaylor, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hlin : a • p + b • q - pRef = a • (p - pRef) + b • (q - pRef) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb_eq]
    ring
  rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb_eq]
  linarith

/-! ### Convex SCA Subproblem `(SP1.r)` (`eq:SP1r_obj`–`eq:SP1r_cons`, `main.tex:284-296`) -/

/-- Concave SCA surrogate rate
`I(\mathbf{p}) - \hat{J}_k^{(r)}(\mathbf{p}) - \hat{S}_k^{(r)}(\mathbf{p}) + W_k(\mathbf{p})`
from the left-hand side of `eq:SP1r_cons` (`main.tex:290-291`). -/
@[expose]
noncomputable def scaSurrogateRate (sys : SystemParams K) (k : Fin K)
    (pRef p : Fin K → ℝ) : ℝ :=
  rcdConcaveI sys p - jTaylor sys k pRef p - sTaylor sys k pRef p + eveConcaveW sys k p

/-- The SCA surrogate rate is concave in `\mathbf{p}` on `nonnegPowers`. -/
theorem concaveOn_scaSurrogateRate (sys : SystemParams K) (k : Fin K) (pRef : Fin K → ℝ) :
    ConcaveOn ℝ (nonnegPowers (K := K)) (scaSurrogateRate sys k pRef) := by
  have h1 : ConcaveOn ℝ nonnegPowers (fun p ↦ rcdConcaveI sys p - jTaylor sys k pRef p) :=
    (concaveOn_rcdConcaveI sys).sub (convexOn_jTaylor sys k pRef)
  have h2 : ConcaveOn ℝ nonnegPowers
      (fun p ↦ rcdConcaveI sys p - jTaylor sys k pRef p - sTaylor sys k pRef p) :=
    h1.sub (convexOn_sTaylor sys k pRef)
  exact h2.add (concaveOn_eveConcaveW sys k)

/-- Global minorant property: the SCA surrogate rate lower-bounds
`R_k^{\mathrm{RCD}} - R_k^{\mathrm{EVE},\mathrm{UB}}`. -/
theorem scaSurrogateRate_le_rateDiff (sys : SystemParams K) {pRef p : Fin K → ℝ}
    (hpRef : pRef ∈ nonnegPowers) (hp : p ∈ nonnegPowers) (k : Fin K) :
    scaSurrogateRate sys k pRef p ≤ rcdRate sys p k - eveRateUB sys p k := by
  rw [rcdRate_eq_I_sub_J sys hp k, eveRateUB_eq_S_sub_W sys hp k]
  dsimp only [scaSurrogateRate]
  linarith [rcdConcaveJ_le_jTaylor sys hpRef hp k, eveConcaveS_le_sTaylor sys hpRef hp k]

/-- Global minorant property against `SR_k^{\mathrm{LB}}`. -/
theorem scaSurrogateRate_le_secrecyRateLB (sys : SystemParams K) {pRef p : Fin K → ℝ}
    (hpRef : pRef ∈ nonnegPowers) (hp : p ∈ nonnegPowers) (k : Fin K) :
    scaSurrogateRate sys k pRef p ≤ secrecyRateLB sys p k :=
  le_trans (scaSurrogateRate_le_rateDiff sys hpRef hp k) (le_max_right _ _)

/-- Tightness of the SCA surrogate rate at `\mathbf{p} = \mathbf{p}^{(r)}`. -/
theorem scaSurrogateRate_self (sys : SystemParams K) {pRef : Fin K → ℝ}
    (hpRef : pRef ∈ nonnegPowers) (k : Fin K) :
    scaSurrogateRate sys k pRef pRef = rcdRate sys pRef k - eveRateUB sys pRef k := by
  rw [rcdRate_eq_I_sub_J sys hpRef k, eveRateUB_eq_S_sub_W sys hpRef k]
  dsimp only [scaSurrogateRate]
  rw [jTaylor_self, sTaylor_self]
  ring

/-- In the interference-free, eavesdropper-free, unit-noise regime, the SCA surrogate rate
reduces identically to the single-user channel capacity `\log_2 (p_k h_k + 1)`. -/
theorem scaSurrogateRate_eq_logb_of_zero_interf_eve (sys : SystemParams K) {k : Fin K}
    (hinterf : ∀ j, j ≠ k → sys.pqesGain j = 0)
    (heve : ∀ j, sys.estEveGain j = 0) (heps : sys.maxError = 0)
    (hnR : sys.noiseRcd = 1) (hnE : sys.noiseEve = 1) (pRef p : Fin K → ℝ) :
    scaSurrogateRate sys k pRef p = Real.logb 2 (p k * sys.pqesGain k + 1) := by
  have hI : rcdConcaveI sys p = Real.logb 2 (p k * sys.pqesGain k + 1) := by
    dsimp only [rcdConcaveI]
    rw [rcdTotalPower_eq_single_add_noise sys p hinterf, hnR]
  have hJ : jTaylor sys k pRef p = 0 := by
    dsimp only [jTaylor, rcdConcaveJ]
    rw [rcdInterfNoise_eq_noise_of_zero_interf sys pRef hinterf, hnR, Real.logb_one]
    have hsum : ∑ i ∈ Finset.univ.erase k, (p i - pRef i) * sys.pqesGain i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hinterf i (Finset.ne_of_mem_erase hi), mul_zero]
    rw [hsum, zero_div, add_zero]
  have hS : sTaylor sys k pRef p = 0 := by
    dsimp only [sTaylor, eveConcaveS]
    rw [eveUBTotalPower_eq_noise_of_zero_eve sys pRef k heve heps, hnE, Real.logb_one,
      gPlus_eq_zero_of_zero_eve sys (heve k) heps, mul_zero, zero_add]
    have hsum : ∑ i ∈ Finset.univ.erase k, (p i - pRef i) * gMinus sys i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [gMinus_eq_zero_of_zero_eve sys (heve i) heps, mul_zero]
    rw [hsum, add_zero, zero_div]
  have hW : eveConcaveW sys k p = 0 := by
    dsimp only [eveConcaveW]
    rw [eveUBInterfNoise_eq_noise_of_zero_eve sys p k heve heps, hnE, Real.logb_one]
  dsimp only [scaSurrogateRate]
  rw [hI, hJ, hS, hW]
  ring

/-- Convexity of the right-hand side `t \mapsto d_k / (B (t - T_k^{\mathrm{Off}}))` of
`eq:SP1r_cons` on `(T_k^{\mathrm{Off}}, +\infty)`. -/
theorem convexOn_requiredSecrecyRate (sys : SystemParams K) (f : Fin K → ℝ) (k : Fin K) :
    ConvexOn ℝ (Set.Ioi (offloadingLatency sys f k)) (requiredSecrecyRate sys f k) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 < x - offloadingLatency sys f k := sub_pos.mpr hx
  have hy' : 0 < y - offloadingLatency sys f k := sub_pos.mpr hy
  have hb_eq : b = 1 - a := by linarith
  have hcomb : a * x + b * y - offloadingLatency sys f k =
      a * (x - offloadingLatency sys f k) + b * (y - offloadingLatency sys f k) := by
    rw [hb_eq]
    ring
  have hm : 0 < a * (x - offloadingLatency sys f k) + b * (y - offloadingLatency sys f k) := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_mul, one_mul, zero_add]
      exact hy'
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hinv : (a * (x - offloadingLatency sys f k) + b * (y - offloadingLatency sys f k))⁻¹ ≤
      a * (x - offloadingLatency sys f k)⁻¹ + b * (y - offloadingLatency sys f k)⁻¹ := by
    have hsq : 0 ≤ a * b *
        ((x - offloadingLatency sys f k) - (y - offloadingLatency sys f k)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hprod : 0 < (x - offloadingLatency sys f k) * (y - offloadingLatency sys f k) *
        (a * (x - offloadingLatency sys f k) + b * (y - offloadingLatency sys f k)) :=
      mul_pos (mul_pos hx' hy') hm
    rw [← sub_nonneg]
    have hx_ne : x - offloadingLatency sys f k ≠ 0 := ne_of_gt hx'
    have hy_ne : y - offloadingLatency sys f k ≠ 0 := ne_of_gt hy'
    have hm_ne : a * (x - offloadingLatency sys f k) + b * (y - offloadingLatency sys f k) ≠ 0 :=
      ne_of_gt hm
    have hid : a * (x - offloadingLatency sys f k)⁻¹ + b * (y - offloadingLatency sys f k)⁻¹ -
        (a * (x - offloadingLatency sys f k) + b * (y - offloadingLatency sys f k))⁻¹ =
        (a * b * ((x - offloadingLatency sys f k) - (y - offloadingLatency sys f k)) ^ 2) /
          ((x - offloadingLatency sys f k) * (y - offloadingLatency sys f k) *
            (a * (x - offloadingLatency sys f k) + b * (y - offloadingLatency sys f k))) := by
      field_simp
      rw [hb_eq]
      ring
    rw [hid]
    exact div_nonneg hsq (le_of_lt hprod)
  dsimp only [requiredSecrecyRate]
  simp only [smul_eq_mul, hcomb]
  have hc : 0 ≤ sys.dataSize k / sys.bandwidth :=
    div_nonneg (le_of_lt (sys.dataSize_pos k)) (le_of_lt sys.bandwidth_pos)
  have hscale := mul_le_mul_of_nonneg_left hinv hc
  have hB : sys.bandwidth ≠ 0 := ne_of_gt sys.bandwidth_pos
  have heqL : sys.dataSize k / (sys.bandwidth *
        (a * (x - offloadingLatency sys f k) + b * (y - offloadingLatency sys f k))) =
      sys.dataSize k / sys.bandwidth *
        (a * (x - offloadingLatency sys f k) + b * (y - offloadingLatency sys f k))⁻¹ := by
    field_simp
  have heqR : a * (sys.dataSize k / (sys.bandwidth * (x - offloadingLatency sys f k))) +
        b * (sys.dataSize k / (sys.bandwidth * (y - offloadingLatency sys f k))) =
      sys.dataSize k / sys.bandwidth *
        (a * (x - offloadingLatency sys f k)⁻¹ + b * (y - offloadingLatency sys f k)⁻¹) := by
    field_simp
  linarith

/-- Feasibility for the `r`-th convex SCA approximation `(SP1.r)` (`eq:SP1r_obj`–`eq:SP1r_cons`,
`main.tex:287-295`). -/
structure IsSP1rFeasible (sys : SystemParams K) (f α pRef p tTh : Fin K → ℝ) : Prop where
  /-- Nonnegativity of transmit powers `0 ≤ p_k`. -/
  power_nonneg : ∀ k, 0 ≤ p k
  /-- Maximum transmit power constraint `p_k ≤ p^{\mathrm{Max}}` (`eq:power_constraint`). -/
  power_le_max : ∀ k, p k ≤ sys.maxPower
  /-- Local latency threshold bound for non-offloading RCDs. -/
  nonOff_latency_le : ∀ k, α k = 0 → localLatency sys k ≤ tTh k
  /-- Strict domain condition `T_k^{\mathrm{Off}} < t_k^{\mathrm{Th}}` for offloading RCDs. -/
  off_time_gt : ∀ k, α k = 1 → offloadingLatency sys f k < tTh k
  /-- Convexified SCA rate constraint (`eq:SP1r_cons`, `main.tex:290-291`). -/
  off_surrogate_ge : ∀ k, α k = 1 →
    requiredSecrecyRate sys f k (tTh k) ≤ scaSurrogateRate sys k pRef p

/-- Feasible set of `(SP1.r)` viewed as a subset of `(Fin K → ℝ) × (Fin K → ℝ)`. -/
@[expose]
def sp1rFeasibleSet (sys : SystemParams K) (f α pRef : Fin K → ℝ) :
    Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
  {x | IsSP1rFeasible sys f α pRef x.1 x.2}

/-- Convexity of `(SP1.r)` (`main.tex:296`): the feasible region `sp1rFeasibleSet` is a convex
set in `(Fin K → ℝ) × (Fin K → ℝ)`. -/
theorem convex_sp1rFeasibleSet (sys : SystemParams K) (f α pRef : Fin K → ℝ) :
    Convex ℝ (sp1rFeasibleSet sys f α pRef) := by
  rintro ⟨p₁, t₁⟩ h₁ ⟨p₂, t₂⟩ h₂ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact add_nonneg (mul_nonneg ha (h₁.power_nonneg k)) (mul_nonneg hb (h₂.power_nonneg k))
  · intro k
    change a * p₁ k + b * p₂ k ≤ sys.maxPower
    have hle1 := mul_le_mul_of_nonneg_left (h₁.power_le_max k) ha
    have hle2 := mul_le_mul_of_nonneg_left (h₂.power_le_max k) hb
    have hsum : a * sys.maxPower + b * sys.maxPower = sys.maxPower := by
      rw [← add_mul, hab, one_mul]
    linarith
  · intro k h0
    change localLatency sys k ≤ a * t₁ k + b * t₂ k
    have hle1 := mul_le_mul_of_nonneg_left (h₁.nonOff_latency_le k h0) ha
    have hle2 := mul_le_mul_of_nonneg_left (h₂.nonOff_latency_le k h0) hb
    have hsum : a * localLatency sys k + b * localLatency sys k = localLatency sys k := by
      rw [← add_mul, hab, one_mul]
    linarith
  · intro k h1
    change offloadingLatency sys f k < a * t₁ k + b * t₂ k
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_mul, one_mul, zero_add]
      exact h₂.off_time_gt k h1
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hlt1 := mul_lt_mul_of_pos_left (h₁.off_time_gt k h1) ha_pos
      have hle2 := mul_le_mul_of_nonneg_left (le_of_lt (h₂.off_time_gt k h1)) hb
      have hsum : a * offloadingLatency sys f k + b * offloadingLatency sys f k =
          offloadingLatency sys f k := by
        rw [← add_mul, hab, one_mul]
      linarith
  · intro k h1
    have hreq := (convexOn_requiredSecrecyRate sys f k).2
      (h₁.off_time_gt k h1) (h₂.off_time_gt k h1) ha hb hab
    have hsurr := (concaveOn_scaSurrogateRate sys k pRef).2
      h₁.power_nonneg h₂.power_nonneg ha hb hab
    simp only [smul_eq_mul] at hreq hsurr
    have hcomb : a * requiredSecrecyRate sys f k (t₁ k) +
        b * requiredSecrecyRate sys f k (t₂ k) ≤
        a * scaSurrogateRate sys k pRef p₁ + b * scaSurrogateRate sys k pRef p₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁.off_surrogate_ge k h1) ha)
        (mul_le_mul_of_nonneg_left (h₂.off_surrogate_ge k h1) hb)
    exact le_trans hreq (le_trans hcomb hsurr)

/-- The linear objective `(p, tTh) \mapsto \sum_k t_k^{\mathrm{Th}}` of `(SP1.r)` is convex on
the convex feasible set `sp1rFeasibleSet` (`main.tex:287, 296`). -/
theorem convexOn_sp1rObj (sys : SystemParams K) (f α pRef : Fin K → ℝ) :
    ConvexOn ℝ (sp1rFeasibleSet sys f α pRef) (fun x ↦ ∑ k, x.2 k) := by
  refine ⟨convex_sp1rFeasibleSet sys f α pRef, ?_⟩
  rintro ⟨p₁, t₁⟩ _ ⟨p₂, t₂⟩ _ a b _ _ _
  simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, le_rfl]

/-- Inner approximation property of SCA: every feasible solution of `(SP1.r)` is feasible for the
original non-convex subproblem `(SP1)` (`main.tex:284-296`). -/
theorem sp1rFeasible_imp_sp1Feasible {sys : SystemParams K} {f α pRef p tTh : Fin K → ℝ}
    (hpRef : pRef ∈ nonnegPowers) (h : IsSP1rFeasible sys f α pRef p tTh) :
    IsSP1Feasible sys f α p tTh where
  power_nonneg := h.power_nonneg
  power_le_max := h.power_le_max
  nonOff_latency_le := h.nonOff_latency_le
  off_time_gt := h.off_time_gt
  off_rate_ge k h1 :=
    le_trans (h.off_surrogate_ge k h1)
      (scaSurrogateRate_le_secrecyRateLB sys hpRef h.power_nonneg k)

/-- Every feasible iterate `(pRef, tRef)` of `(SP1)` remains feasible for the `r`-th convex
approximation `(SP1.r)` centered at `pRef`. -/
theorem self_sp1rFeasible_of_sp1Feasible {sys : SystemParams K} {f α pRef tRef : Fin K → ℝ}
    (h : IsSP1Feasible sys f α pRef tRef) :
    IsSP1rFeasible sys f α pRef pRef tRef where
  power_nonneg := h.power_nonneg
  power_le_max := h.power_le_max
  nonOff_latency_le := h.nonOff_latency_le
  off_time_gt := h.off_time_gt
  off_surrogate_ge k h1 := by
    have hdt : 0 < tRef k - offloadingLatency sys f k := sub_pos.mpr (h.off_time_gt k h1)
    have hreq_pos : 0 < requiredSecrecyRate sys f k (tRef k) :=
      div_pos (sys.dataSize_pos k) (mul_pos sys.bandwidth_pos hdt)
    have hlb_pos : 0 < secrecyRateLB sys pRef k := lt_of_lt_of_le hreq_pos (h.off_rate_ge k h1)
    have heq : secrecyRateLB sys pRef k = scaSurrogateRate sys k pRef pRef := by
      rw [scaSurrogateRate_self sys h.power_nonneg k]
      exact secrecyRateLB_eq_of_pos sys hlb_pos
    rw [← heq]
    exact h.off_rate_ge k h1

/-- Monotone descent of a single SCA step: if `(pRef, tRef)` is feasible for `(SP1)` and
`(pNext, tNext)` is optimal for `(SP1.r)` around `pRef`, then `(pNext, tNext)` is feasible for
`(SP1)` and does not increase the total latency threshold `\sum_k t_k^{\mathrm{Th}}`. -/
theorem sca_step_nonincreasing {sys : SystemParams K} {f α pRef tRef pNext tNext : Fin K → ℝ}
    (hRef : IsSP1Feasible sys f α pRef tRef)
    (hNext : IsSP1rFeasible sys f α pRef pNext tNext)
    (hOpt : ∀ p' t', IsSP1rFeasible sys f α pRef p' t' → ∑ k, tNext k ≤ ∑ k, t' k) :
    IsSP1Feasible sys f α pNext tNext ∧ ∑ k, tNext k ≤ ∑ k, tRef k :=
  ⟨sp1rFeasible_imp_sp1Feasible hRef.power_nonneg hNext,
    hOpt pRef tRef (self_sp1rFeasible_of_sp1Feasible hRef)⟩

end Papers.arxiv_2504_09437
