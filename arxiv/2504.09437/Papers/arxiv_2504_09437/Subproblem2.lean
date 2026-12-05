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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2504_09437.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-problem 2: Computing Capacity Allocation and KKT Optimality (`arXiv:2504.09437`, III-B)

This module formalizes Sub-problem 2 (`(SP2)`) from Section III-B of Hamid Amiriara, Mahtab
Mirmohseni, and Rahim Tafazolli, *PLS-Assisted Offloading for Edge Computing-Enabled Post-Quantum
Security in Resource-Constrained Devices* (`arXiv:2504.09437`, `main.tex:300-313`).

## Main definitions

* `Papers.arxiv_2504_09437.sp2Obj`, `sp2ActiveObj`: Offloading computing latency objective
  `\sum_{k \in S} d_k c_k / f_k` over an active device subset `S \subseteq \mathcal{K}`.
* `Papers.arxiv_2504_09437.sp2OptAlloc`: Closed-form optimal PQES capacity allocation
  `f_k^* = (\sqrt{d_k c_k} / \sum_{j \in S} \sqrt{d_j c_j}) f^{\mathrm{Tot}}` (`eq:SP2_opt`,
  `main.tex:311`, indexed over the active offloading set `S`).
* `Papers.arxiv_2504_09437.sp2LagrangeMult`, `sp2Lagrangian`: Dual multiplier `\lambda^*` and
  Lagrangian `\mathcal{L}(\mathbf{f}, \lambda)` (`main.tex:309`).

## Main results

* `Papers.arxiv_2504_09437.strictConvexOn_sp2ActiveObj`: Strict convexity of `(SP2)` on the
  positive allocation orthant (`main.tex:309`).
* `Papers.arxiv_2504_09437.sp2Lagrangian_hasDerivAt_zero`, `sp2OptAlloc_eq_sqrt_div_lam`: Exact
  KKT stationarity, dual feasibility, primal feasibility, and complementary slackness
  (`main.tex:309`).
* `Papers.arxiv_2504_09437.sp2OptAlloc_isGlobalMin`, `sp2OptAlloc_unique`,
  `sp2OptAlloc_offloadingSet_minimizes_systemLatencyUB`: Global optimality and uniqueness of the
  closed-form allocation (`eq:SP2_opt`, `main.tex:311`), specialized to `S = offloadingSet α` and
  to `S = Finset.univ` when all RCDs offload.
* `Papers.arxiv_2504_09437.sp2_literal_formula_suboptimal`,
  `sp2_literal_objective_no_minimizer`: Compiling counterexamples documenting the index-set
  discrepancy between `\mathcal{K}` and `\mathcal{K}_{\mathrm{Off}}` in `eq:SP2_obj` and
  `eq:SP2_opt` (`main.tex:305, 311`) when non-offloading RCDs are present.
-/

public section

namespace Papers.arxiv_2504_09437

open scoped BigOperators

variable {K : ℕ}

/-- Offloading computing latency objective `\sum_{k \in S} d_k c_k / f_k` over an active index set
`S \subseteq \mathcal{K}` (`eq:SP2_obj`, `main.tex:305`). -/
@[expose]
noncomputable def sp2Obj (sys : SystemParams K) (S : Finset (Fin K)) (f : Fin K → ℝ) : ℝ :=
  ∑ k ∈ S, offloadingLatency sys f k

/-- Active-coordinate positive allocation orthant
`\{f : S \to \mathbb{R} \mid \forall k, 0 < f k\}`. -/
@[expose]
def posAllocSet (S : Finset (Fin K)) : Set (S → ℝ) :=
  {f | ∀ k, 0 < f k}

/-- Offloading computing latency objective restricted to the active coordinates `S`. -/
@[expose]
noncomputable def sp2ActiveObj (sys : SystemParams K) (S : Finset (Fin K)) (f : S → ℝ) : ℝ :=
  ∑ k : S, sys.dataSize k.1 * sys.cyclesPerBit k.1 / f k

/-- Closed-form optimal computing capacity allocation over an active offloading set `S`
(`eq:SP2_opt`, `main.tex:311`):
`f_k^* = (\sqrt{d_k c_k} / \sum_{j \in S} \sqrt{d_j c_j}) f^{\mathrm{Tot}}`. -/
@[expose]
noncomputable def sp2OptAlloc (sys : SystemParams K) (S : Finset (Fin K)) (k : Fin K) : ℝ :=
  Real.sqrt (sys.dataSize k * sys.cyclesPerBit k) /
    (∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j)) * sys.totalCap

/-- Optimal KKT Lagrange multiplier
`\lambda^* = (\sum_{j \in S} \sqrt{d_j c_j} / f^{\mathrm{Tot}})^2` (`main.tex:309`). -/
@[expose]
noncomputable def sp2LagrangeMult (sys : SystemParams K) (S : Finset (Fin K)) : ℝ :=
  ((∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j)) / sys.totalCap) ^ 2

/-- Lagrangian `\mathcal{L}(\mathbf{f}, \lambda) = \sum_{k \in S} d_k c_k / f_k +
\lambda (\sum_{k \in S} f_k - f^{\mathrm{Tot}})` (`main.tex:309`). -/
@[expose]
noncomputable def sp2Lagrangian (sys : SystemParams K) (S : Finset (Fin K))
    (f : Fin K → ℝ) (lam : ℝ) : ℝ :=
  sp2Obj sys S f + lam * (∑ k ∈ S, f k - sys.totalCap)

/-- Sum of square-rooted workloads `\sum_{j \in S} \sqrt{d_j c_j}` is strictly positive whenever
`S` is nonempty. -/
theorem sum_sqrt_workload_pos (sys : SystemParams K) {S : Finset (Fin K)} (hS : S.Nonempty) :
    0 < ∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j) := by
  refine Finset.sum_pos (fun j _ ↦ ?_) hS
  exact Real.sqrt_pos.mpr (mul_pos (sys.dataSize_pos j) (sys.cyclesPerBit_pos j))

/-- `posAllocSet S` is convex. -/
theorem convex_posAllocSet (S : Finset (Fin K)) : Convex ℝ (posAllocSet S) := by
  intro f hf g hg a b ha hb hab k
  change 0 < a * f k + b * g k
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_mul, one_mul, zero_add]
    exact hg k
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith [hf k, hg k]

/-- Strict convexity of `(SP2)` on the positive active allocation orthant (`main.tex:309`). -/
theorem strictConvexOn_sp2ActiveObj (sys : SystemParams K) (S : Finset (Fin K)) :
    StrictConvexOn ℝ (posAllocSet S) (sp2ActiveObj sys S) := by
  refine ⟨convex_posAllocSet S, ?_⟩
  intro f hf g hg hne a b ha hb hab
  have hex : ∃ k₀ : S, f k₀ ≠ g k₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨k₀, hk₀⟩
  dsimp only [sp2ActiveObj]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · intro k _
    have hw : 0 < sys.dataSize k.1 * sys.cyclesPerBit k.1 :=
      mul_pos (sys.dataSize_pos k.1) (sys.cyclesPerBit_pos k.1)
    have hfk : 0 < f k := hf k
    have hgk : 0 < g k := hg k
    have hm : 0 < a * f k + b * g k := by nlinarith
    have hfk_ne : f k ≠ 0 := ne_of_gt hfk
    have hgk_ne : g k ≠ 0 := ne_of_gt hgk
    have hm_ne : a * f k + b * g k ≠ 0 := ne_of_gt hm
    rw [← sub_nonneg]
    have hb_eq : b = 1 - a := by linarith
    have hid : a * (sys.dataSize k.1 * sys.cyclesPerBit k.1 / f k) +
          b * (sys.dataSize k.1 * sys.cyclesPerBit k.1 / g k) -
          sys.dataSize k.1 * sys.cyclesPerBit k.1 / (a * f k + b * g k) =
        (sys.dataSize k.1 * sys.cyclesPerBit k.1 * a * b * (f k - g k) ^ 2) /
          (f k * g k * (a * f k + b * g k)) := by
      field_simp
      rw [hb_eq]
      ring
    rw [hid]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hw) (le_of_lt ha)) (le_of_lt hb))
        (sq_nonneg _))
      (le_of_lt (mul_pos (mul_pos hfk hgk) hm))
  · have hw : 0 < sys.dataSize k₀.1 * sys.cyclesPerBit k₀.1 :=
      mul_pos (sys.dataSize_pos k₀.1) (sys.cyclesPerBit_pos k₀.1)
    have hfk : 0 < f k₀ := hf k₀
    have hgk : 0 < g k₀ := hg k₀
    have hm : 0 < a * f k₀ + b * g k₀ := by nlinarith
    have hfk_ne : f k₀ ≠ 0 := ne_of_gt hfk
    have hgk_ne : g k₀ ≠ 0 := ne_of_gt hgk
    have hm_ne : a * f k₀ + b * g k₀ ≠ 0 := ne_of_gt hm
    have hdiff_ne : f k₀ - g k₀ ≠ 0 := sub_ne_zero.mpr hk₀
    rw [← sub_pos]
    have hb_eq : b = 1 - a := by linarith
    have hid : a * (sys.dataSize k₀.1 * sys.cyclesPerBit k₀.1 / f k₀) +
          b * (sys.dataSize k₀.1 * sys.cyclesPerBit k₀.1 / g k₀) -
          sys.dataSize k₀.1 * sys.cyclesPerBit k₀.1 / (a * f k₀ + b * g k₀) =
        (sys.dataSize k₀.1 * sys.cyclesPerBit k₀.1 * a * b * (f k₀ - g k₀) ^ 2) /
          (f k₀ * g k₀ * (a * f k₀ + b * g k₀)) := by
      field_simp
      rw [hb_eq]
      ring
    rw [hid]
    exact div_pos
      (mul_pos (mul_pos (mul_pos hw ha) hb) (sq_pos_of_ne_zero hdiff_ne))
      (mul_pos (mul_pos hfk hgk) hm)

/-! ### KKT Conditions and Closed-Form Optimal Solution (`eq:SP2_opt`, `main.tex:309-312`) -/

/-- Strict positivity of `sp2OptAlloc sys S k` when `S` is nonempty. -/
theorem sp2OptAlloc_pos (sys : SystemParams K) {S : Finset (Fin K)} (hS : S.Nonempty)
    (k : Fin K) : 0 < sp2OptAlloc sys S k := by
  dsimp only [sp2OptAlloc]
  exact mul_pos
    (div_pos (Real.sqrt_pos.mpr (mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k)))
      (sum_sqrt_workload_pos sys hS))
    sys.totalCap_pos

/-- Active capacity constraint (`eq:P_comp_cap`): `\sum_{k \in S} f_k^* = f^{\mathrm{Tot}}`. -/
theorem sp2OptAlloc_sum_eq (sys : SystemParams K) {S : Finset (Fin K)} (hS : S.Nonempty) :
    ∑ k ∈ S, sp2OptAlloc sys S k = sys.totalCap := by
  dsimp only [sp2OptAlloc]
  have hsum_ne : (∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j)) ≠ 0 :=
    ne_of_gt (sum_sqrt_workload_pos sys hS)
  rw [← Finset.sum_mul]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ hsum_ne, one_mul]

/-- Dual feasibility: `\lambda^* > 0`. -/
theorem sp2LagrangeMult_pos (sys : SystemParams K) {S : Finset (Fin K)} (hS : S.Nonempty) :
    0 < sp2LagrangeMult sys S := by
  dsimp only [sp2LagrangeMult]
  exact sq_pos_of_pos (div_pos (sum_sqrt_workload_pos sys hS) sys.totalCap_pos)

/-- Complementary slackness: `\lambda^* (\sum_{k \in S} f_k^* - f^{\mathrm{Tot}}) = 0`. -/
theorem sp2OptAlloc_complementary_slackness (sys : SystemParams K) {S : Finset (Fin K)}
    (hS : S.Nonempty) :
    sp2LagrangeMult sys S * (∑ k ∈ S, sp2OptAlloc sys S k - sys.totalCap) = 0 := by
  rw [sp2OptAlloc_sum_eq sys hS, sub_self, mul_zero]

/-- Equal optimal allocations `f_i^* = f_j^*` hold if and only if devices `i` and `j` have equal
computational workloads `d_i c_i = d_j c_j`. -/
theorem sp2OptAlloc_eq_iff_workload_eq (sys : SystemParams K) {S : Finset (Fin K)}
    (hS : S.Nonempty) (i j : Fin K) :
    sp2OptAlloc sys S i = sp2OptAlloc sys S j ↔
      sys.dataSize i * sys.cyclesPerBit i = sys.dataSize j * sys.cyclesPerBit j := by
  dsimp only [sp2OptAlloc]
  have hsum_ne : (∑ m ∈ S, Real.sqrt (sys.dataSize m * sys.cyclesPerBit m)) ≠ 0 :=
    ne_of_gt (sum_sqrt_workload_pos sys hS)
  have hfTot_ne : sys.totalCap ≠ 0 := ne_of_gt sys.totalCap_pos
  constructor
  · intro heq
    have h1 := mul_right_cancel₀ hfTot_ne heq
    have hsqrt := (div_left_inj₀ hsum_ne).mp h1
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt
    rw [Real.sq_sqrt (le_of_lt (mul_pos (sys.dataSize_pos i) (sys.cyclesPerBit_pos i))),
      Real.sq_sqrt (le_of_lt (mul_pos (sys.dataSize_pos j) (sys.cyclesPerBit_pos j)))] at hsq
    exact hsq
  · intro heq
    rw [heq]

/-- Stationarity formula `f_k^* = \sqrt{d_k c_k / \lambda^*}` (`main.tex:309`). -/
theorem sp2OptAlloc_eq_sqrt_div_lam (sys : SystemParams K) {S : Finset (Fin K)}
    (hS : S.Nonempty) (k : Fin K) :
    sp2OptAlloc sys S k =
      Real.sqrt (sys.dataSize k * sys.cyclesPerBit k / sp2LagrangeMult sys S) := by
  have hsum_pos : 0 < ∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j) :=
    sum_sqrt_workload_pos sys hS
  have hfTot_pos : 0 < sys.totalCap := sys.totalCap_pos
  have hratio_pos : 0 < (∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j)) /
      sys.totalCap := div_pos hsum_pos hfTot_pos
  dsimp only [sp2OptAlloc, sp2LagrangeMult]
  rw [Real.sqrt_div (le_of_lt (mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k))),
    Real.sqrt_sq (le_of_lt hratio_pos), div_div_eq_mul_div, mul_div_right_comm]

/-- Exact KKT coordinate stationarity (`main.tex:309`): for every `k \in S`, the partial
derivative of the Lagrangian `\mathcal{L}(\mathbf{f}, \lambda^*)` with respect to `f_k` vanishes
at `\mathbf{f}^*`. -/
theorem sp2Lagrangian_hasDerivAt_zero (sys : SystemParams K) {S : Finset (Fin K)}
    (hS : S.Nonempty) {k : Fin K} (hk : k ∈ S) :
    HasDerivAt
      (fun t ↦ sp2Lagrangian sys S (Function.update (sp2OptAlloc sys S) k t)
        (sp2LagrangeMult sys S))
      0 (sp2OptAlloc sys S k) := by
  let w := sys.dataSize k * sys.cyclesPerBit k
  let lam := sp2LagrangeMult sys S
  let fStar := sp2OptAlloc sys S
  let C : ℝ :=
    (∑ j ∈ S.erase k, offloadingLatency sys fStar j) +
      lam * ((∑ j ∈ S.erase k, fStar j) - sys.totalCap)
  have heq : (fun t ↦ sp2Lagrangian sys S (Function.update fStar k t) lam) =
      (fun t ↦ w * t⁻¹ + lam * t + C) := by
    ext t
    dsimp only [sp2Lagrangian, sp2Obj, C, w]
    rw [← Finset.add_sum_erase S (fun j ↦ offloadingLatency sys (Function.update fStar k t) j) hk]
    rw [← Finset.add_sum_erase S (fun j ↦ Function.update fStar k t j) hk]
    rw [offloadingLatency_eq_mul_inv]
    simp only [Function.update_self]
    have hsum1 : ∑ j ∈ S.erase k, offloadingLatency sys (Function.update fStar k t) j =
        ∑ j ∈ S.erase k, offloadingLatency sys fStar j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact offloadingLatency_congr_at rfl rfl
        (Function.update_of_ne (Finset.ne_of_mem_erase hj) t fStar)
    have hsum2 : ∑ j ∈ S.erase k, Function.update fStar k t j =
        ∑ j ∈ S.erase k, fStar j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum1, hsum2]
    ring
  rw [heq]
  have hf_pos : 0 < fStar k := sp2OptAlloc_pos sys hS k
  have hf_ne : fStar k ≠ 0 := ne_of_gt hf_pos
  have hd1 : HasDerivAt (fun t : ℝ ↦ w * t⁻¹) (w * (-(fStar k ^ 2)⁻¹)) (fStar k) :=
    (hasDerivAt_inv hf_ne).const_mul w
  have hd2 : HasDerivAt (fun t : ℝ ↦ lam * t) (lam * 1) (fStar k) :=
    (hasDerivAt_id (fStar k)).const_mul lam
  have hd : HasDerivAt (fun t : ℝ ↦ w * t⁻¹ + lam * t + C)
      (w * (-(fStar k ^ 2)⁻¹) + lam * 1) (fStar k) :=
    (hd1.add hd2).add_const C
  have hzero : w * (-(fStar k ^ 2)⁻¹) + lam * 1 = 0 := by
    have hsq : fStar k ^ 2 = w / lam := by
      have h1 := sp2OptAlloc_eq_sqrt_div_lam sys hS k
      dsimp only [fStar, w, lam]
      rw [h1, Real.sq_sqrt (div_nonneg
        (le_of_lt (mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k)))
        (le_of_lt (sp2LagrangeMult_pos sys hS)))]
    have hlam_ne : lam ≠ 0 := ne_of_gt (sp2LagrangeMult_pos sys hS)
    have hw_ne : w ≠ 0 := ne_of_gt (mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k))
    rw [hsq]
    field_simp
    ring
  rwa [hzero] at hd

/-- Closed-form optimal offloading latency value at `sp2OptAlloc`:
`\sum_{k \in S} d_k c_k / f_k^* = (\sum_{k \in S} \sqrt{d_k c_k})^2 / f^{\mathrm{Tot}}`. -/
theorem sp2Obj_sp2OptAlloc (sys : SystemParams K) {S : Finset (Fin K)} (hS : S.Nonempty) :
    sp2Obj sys S (sp2OptAlloc sys S) =
      (∑ k ∈ S, Real.sqrt (sys.dataSize k * sys.cyclesPerBit k)) ^ 2 / sys.totalCap := by
  dsimp only [sp2Obj]
  have hfTot_ne : sys.totalCap ≠ 0 := ne_of_gt sys.totalCap_pos
  have hsum_ne : (∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j)) ≠ 0 :=
    ne_of_gt (sum_sqrt_workload_pos sys hS)
  have hterm : ∀ k ∈ S,
      offloadingLatency sys (sp2OptAlloc sys S) k =
      Real.sqrt (sys.dataSize k * sys.cyclesPerBit k) *
        ((∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j)) / sys.totalCap) := by
    intro k _
    rw [offloadingLatency_eq_mul_inv]
    dsimp only [sp2OptAlloc]
    have hw_nonneg : 0 ≤ sys.dataSize k * sys.cyclesPerBit k :=
      le_of_lt (mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k))
    have hsq_ne : Real.sqrt (sys.dataSize k * sys.cyclesPerBit k) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k)))
    have hsq : Real.sqrt (sys.dataSize k * sys.cyclesPerBit k) ^ 2 =
        sys.dataSize k * sys.cyclesPerBit k :=
      Real.sq_sqrt hw_nonneg
    field_simp
    exact hsq.symm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, mul_div_assoc', sq]

/-- Sum-of-squares identity underlying global optimality and uniqueness of `sp2OptAlloc`. -/
private theorem sp2_sos_identity (sys : SystemParams K) {S : Finset (Fin K)} (hS : S.Nonempty)
    {f : Fin K → ℝ} (hf : ∀ k ∈ S, 0 < f k) :
    sp2Obj sys S f + sp2LagrangeMult sys S * (∑ k ∈ S, f k) -
        2 * sp2Obj sys S (sp2OptAlloc sys S) =
      ∑ k ∈ S, (Real.sqrt (sys.dataSize k * sys.cyclesPerBit k / f k) -
        Real.sqrt (sp2LagrangeMult sys S * f k)) ^ 2 := by
  let lam := sp2LagrangeMult sys S
  have hlam_pos : 0 < lam := sp2LagrangeMult_pos sys hS
  have hsum_pos : 0 < ∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j) :=
    sum_sqrt_workload_pos sys hS
  have hsqrt_lam : Real.sqrt lam =
      (∑ j ∈ S, Real.sqrt (sys.dataSize j * sys.cyclesPerBit j)) / sys.totalCap :=
    Real.sqrt_sq (le_of_lt (div_pos hsum_pos sys.totalCap_pos))
  have hterm : ∀ k ∈ S,
      (Real.sqrt (sys.dataSize k * sys.cyclesPerBit k / f k) - Real.sqrt (lam * f k)) ^ 2 =
      offloadingLatency sys f k + lam * f k -
        2 * (Real.sqrt (sys.dataSize k * sys.cyclesPerBit k) * Real.sqrt lam) := by
    intro k hk
    have hw_pos : 0 < sys.dataSize k * sys.cyclesPerBit k :=
      mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k)
    have hfk_pos : 0 < f k := hf k hk
    have hfk_ne : f k ≠ 0 := ne_of_gt hfk_pos
    have hsq1 : Real.sqrt (sys.dataSize k * sys.cyclesPerBit k / f k) ^ 2 =
        offloadingLatency sys f k := by
      rw [Real.sq_sqrt (div_nonneg (le_of_lt hw_pos) (le_of_lt hfk_pos)),
        offloadingLatency_eq_mul_inv, div_eq_mul_inv]
    have hsq2 : Real.sqrt (lam * f k) ^ 2 = lam * f k :=
      Real.sq_sqrt (mul_nonneg (le_of_lt hlam_pos) (le_of_lt hfk_pos))
    have hcross : Real.sqrt (sys.dataSize k * sys.cyclesPerBit k / f k) * Real.sqrt (lam * f k) =
        Real.sqrt (sys.dataSize k * sys.cyclesPerBit k) * Real.sqrt lam := by
      rw [← Real.sqrt_mul (div_nonneg (le_of_lt hw_pos) (le_of_lt hfk_pos)),
        ← Real.sqrt_mul (le_of_lt hw_pos)]
      congr 1
      field_simp
    nlinarith [hsq1, hsq2, hcross]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hsqrt_lam,
    sp2Obj_sp2OptAlloc sys hS]
  dsimp only [sp2Obj]
  have hfTot_ne : sys.totalCap ≠ 0 := ne_of_gt sys.totalCap_pos
  field_simp
  ring

/-- Global optimality of `sp2OptAlloc` (`eq:SP2_opt`, `main.tex:309-312`): for any nonempty
`S \subseteq \mathcal{K}`, `sp2OptAlloc sys S` minimizes `\sum_{k \in S} d_k c_k / f_k` over all
positive allocations satisfying `\sum_{k \in S} f_k ≤ f^{\mathrm{Tot}}`. -/
theorem sp2OptAlloc_isGlobalMin (sys : SystemParams K) {S : Finset (Fin K)} (hS : S.Nonempty)
    {f : Fin K → ℝ} (hf_pos : ∀ k ∈ S, 0 < f k) (hf_cap : ∑ k ∈ S, f k ≤ sys.totalCap) :
    sp2Obj sys S (sp2OptAlloc sys S) ≤ sp2Obj sys S f := by
  have hsos := sp2_sos_identity sys hS hf_pos
  have hsos_nonneg : 0 ≤ ∑ k ∈ S,
      (Real.sqrt (sys.dataSize k * sys.cyclesPerBit k / f k) -
        Real.sqrt (sp2LagrangeMult sys S * f k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlam_pos : 0 < sp2LagrangeMult sys S := sp2LagrangeMult_pos sys hS
  have hlam_cap : sp2LagrangeMult sys S * (∑ k ∈ S, f k) ≤
      sp2LagrangeMult sys S * sys.totalCap :=
    mul_le_mul_of_nonneg_left hf_cap (le_of_lt hlam_pos)
  have hlam_tot : sp2LagrangeMult sys S * sys.totalCap = sp2Obj sys S (sp2OptAlloc sys S) := by
    rw [sp2Obj_sp2OptAlloc sys hS]
    dsimp only [sp2LagrangeMult]
    have hfTot_ne : sys.totalCap ≠ 0 := ne_of_gt sys.totalCap_pos
    field_simp
  linarith

/-- Uniqueness of the global minimizer of `(SP2)` on `S` (`main.tex:309`): any feasible positive
allocation achieving the optimal value agrees with `sp2OptAlloc sys S` on every `k \in S`. -/
theorem sp2OptAlloc_unique (sys : SystemParams K) {S : Finset (Fin K)} (hS : S.Nonempty)
    {f : Fin K → ℝ} (hf_pos : ∀ k ∈ S, 0 < f k) (hf_cap : ∑ k ∈ S, f k ≤ sys.totalCap)
    (hopt : sp2Obj sys S f = sp2Obj sys S (sp2OptAlloc sys S)) :
    ∀ k ∈ S, f k = sp2OptAlloc sys S k := by
  have hsos := sp2_sos_identity sys hS hf_pos
  have hlam_pos : 0 < sp2LagrangeMult sys S := sp2LagrangeMult_pos sys hS
  have hlam_cap : sp2LagrangeMult sys S * (∑ k ∈ S, f k) ≤
      sp2LagrangeMult sys S * sys.totalCap :=
    mul_le_mul_of_nonneg_left hf_cap (le_of_lt hlam_pos)
  have hlam_tot : sp2LagrangeMult sys S * sys.totalCap = sp2Obj sys S (sp2OptAlloc sys S) := by
    rw [sp2Obj_sp2OptAlloc sys hS]
    dsimp only [sp2LagrangeMult]
    have hfTot_ne : sys.totalCap ≠ 0 := ne_of_gt sys.totalCap_pos
    field_simp
  have hsum_le : ∑ k ∈ S, (Real.sqrt (sys.dataSize k * sys.cyclesPerBit k / f k) -
      Real.sqrt (sp2LagrangeMult sys S * f k)) ^ 2 ≤ 0 := by linarith
  have hsum_eq : ∑ k ∈ S, (Real.sqrt (sys.dataSize k * sys.cyclesPerBit k / f k) -
      Real.sqrt (sp2LagrangeMult sys S * f k)) ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq
  intro k hk
  have hterm : Real.sqrt (sys.dataSize k * sys.cyclesPerBit k / f k) =
      Real.sqrt (sp2LagrangeMult sys S * f k) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero k hk))
  have hw_pos : 0 < sys.dataSize k * sys.cyclesPerBit k :=
    mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k)
  have hfk_pos : 0 < f k := hf_pos k hk
  have hsq_eq : sys.dataSize k * sys.cyclesPerBit k / f k = sp2LagrangeMult sys S * f k := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ 2) hterm
    rw [Real.sq_sqrt (div_nonneg (le_of_lt hw_pos) (le_of_lt hfk_pos)),
      Real.sq_sqrt (mul_nonneg (le_of_lt hlam_pos) (le_of_lt hfk_pos))] at h1
    exact h1
  have hfk_sq : f k ^ 2 = sys.dataSize k * sys.cyclesPerBit k / sp2LagrangeMult sys S := by
    have hfk_ne : f k ≠ 0 := ne_of_gt hfk_pos
    have hlam_ne : sp2LagrangeMult sys S ≠ 0 := ne_of_gt hlam_pos
    field_simp at hsq_eq ⊢
    nlinarith
  rw [sp2OptAlloc_eq_sqrt_div_lam sys hS k, ← hfk_sq, Real.sqrt_sq (le_of_lt hfk_pos)]

/-- Specialization to `(P)` / `(P.2)`: for fixed `p` and binary `α` with nonempty offloading set
`\mathcal{K}_{\mathrm{Off}}`, `sp2OptAlloc sys (offloadingSet α)` satisfies
`\sum_k \alpha_k f_k^* = f^{\mathrm{Tot}}` and globally minimizes the system-wide conservative
latency `systemLatencyUB sys p f α` over all feasible computing allocations `f`. -/
theorem sp2OptAlloc_offloadingSet_minimizes_systemLatencyUB (sys : SystemParams K)
    {p α f : Fin K → ℝ} (hbin : IsBinary α) (hne : (offloadingSet α).Nonempty)
    (hf_pos : ∀ k, α k = 1 → 0 < f k) (hf_cap : ∑ k, α k * f k ≤ sys.totalCap) :
    (∑ k, α k * sp2OptAlloc sys (offloadingSet α) k = sys.totalCap) ∧
    (∀ k, α k = 1 → 0 < sp2OptAlloc sys (offloadingSet α) k) ∧
    systemLatencyUB sys p (sp2OptAlloc sys (offloadingSet α)) α ≤
      systemLatencyUB sys p f α := by
  have hcap_S : ∑ k ∈ offloadingSet α, f k ≤ sys.totalCap := by
    rwa [← sum_binary_mul hbin]
  have hpos_S : ∀ k ∈ offloadingSet α, 0 < f k := fun k hk ↦ hf_pos k (mem_offloadingSet.mp hk)
  refine ⟨?_, fun k _ ↦ sp2OptAlloc_pos sys hne k, ?_⟩
  · rw [sum_binary_mul hbin, sp2OptAlloc_sum_eq sys hne]
  · have hsplit : ∀ g : Fin K → ℝ,
        systemLatencyUB sys p g α =
          (∑ k ∈ nonOffloadingSet α, localLatency sys k) +
          (∑ k ∈ offloadingSet α, transmissionLatency sys (secrecyRateLB sys p k) k) +
          sp2Obj sys (offloadingSet α) g :=
      fun g ↦ systemLatencyUB_eq_sum_offloading_add_nonOffloading sys p g hbin
    rw [hsplit (sp2OptAlloc sys (offloadingSet α)), hsplit f]
    linarith [sp2OptAlloc_isGlobalMin sys hne hpos_S hcap_S]

/-- When all RCDs offload (`\alpha_k = 1` for all `k \in \mathcal{K}` with `0 < K`), literal
`eq:SP2_opt` (`S = Finset.univ`) is exact and uniquely optimal. -/
theorem sp2OptAlloc_univ_isUniqueMin (sys : SystemParams K) (hK : 0 < K)
    {f : Fin K → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_cap : ∑ k, f k ≤ sys.totalCap) :
    sp2Obj sys Finset.univ (sp2OptAlloc sys Finset.univ) ≤ sp2Obj sys Finset.univ f ∧
    (sp2Obj sys Finset.univ f = sp2Obj sys Finset.univ (sp2OptAlloc sys Finset.univ) →
      f = sp2OptAlloc sys Finset.univ) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  refine ⟨sp2OptAlloc_isGlobalMin sys hne (fun k _ ↦ hf_pos k) hf_cap, fun heq ↦ ?_⟩
  ext k
  exact sp2OptAlloc_unique sys hne (fun j _ ↦ hf_pos j) hf_cap heq k (Finset.mem_univ k)

/-! ### Formalization Note 1: Index-Set Counterexamples (`eq:SP2_obj`, `eq:SP2_opt`) -/

/-- Concrete two-device system satisfying all standing physical hypotheses, used to witness the
index-set discrepancy in `eq:SP2_obj` and `eq:SP2_opt` when one device computes locally. -/
@[expose]
noncomputable def sp2CounterexampleSystem : SystemParams 2 where
  dataSize := fun _ ↦ 1
  cyclesPerBit := fun _ ↦ 1
  localCap := 1
  bandwidth := 1
  pqesGain := fun _ ↦ 1
  estEveGain := fun _ ↦ 1
  maxError := 0
  noiseRcd := 1
  noiseEve := 1
  totalCap := 1
  maxPower := 1
  dataSize_pos _ := by norm_num
  cyclesPerBit_pos _ := by norm_num
  localCap_pos := by norm_num
  bandwidth_pos := by norm_num
  pqesGain_nonneg _ := by norm_num
  maxError_nonneg := by norm_num
  maxError_le_estEveGain _ := by norm_num
  noiseRcd_pos := by norm_num
  noiseEve_pos := by norm_num
  totalCap_pos := by norm_num
  maxPower_pos := by norm_num

/-- Counterexample 1a (`eq:SP2_opt`, `main.tex:311`): when RCD `0` offloads (`\alpha_0 = 1`) and
RCD `1` computes locally (`\alpha_1 = 0`), summing the denominator of `eq:SP2_opt` literally over
all `\mathcal{K} = \{0, 1\}` instead of `\mathcal{K}_{\mathrm{Off}} = \{0\}` allocates only
`f^{\mathrm{Tot}} / 2` to RCD `0` and is strictly suboptimal for
`\sum_{k \in \mathcal{K}_{\mathrm{Off}}} T_k^{\mathrm{Off}}`. -/
theorem sp2_literal_formula_suboptimal :
    let sys := sp2CounterexampleSystem
    let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    IsBinary α ∧
    (∑ k, α k * sp2OptAlloc sys Finset.univ k ≤ sys.totalCap) ∧
    (∑ k, α k * sp2OptAlloc sys (offloadingSet α) k ≤ sys.totalCap) ∧
    sp2Obj sys (offloadingSet α) (sp2OptAlloc sys (offloadingSet α)) <
      sp2Obj sys (offloadingSet α) (sp2OptAlloc sys Finset.univ) := by
  intro sys α
  have hbin : IsBinary α := by
    intro k
    fin_cases k <;> simp [α]
  have hoff : offloadingSet α = {0} := by
    ext k
    rw [mem_offloadingSet, Finset.mem_singleton]
    fin_cases k <;> simp [α]
  have hlit_val : sp2OptAlloc sys Finset.univ 0 = 1 / 2 := by
    dsimp only [sp2OptAlloc, sys, sp2CounterexampleSystem]
    rw [Fin.sum_univ_two]
    norm_num
  have hrep_val : sp2OptAlloc sys (offloadingSet α) 0 = 1 := by
    rw [hoff]
    dsimp only [sp2OptAlloc, sys, sp2CounterexampleSystem]
    norm_num
  refine ⟨hbin, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    simp only [α, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, zero_mul, add_zero, one_mul,
      hlit_val]
    dsimp only [sys, sp2CounterexampleSystem]
    norm_num
  · rw [Fin.sum_univ_two]
    simp only [α, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, zero_mul, add_zero, one_mul,
      hrep_val]
    dsimp only [sys, sp2CounterexampleSystem]
    norm_num
  · rw [hoff]
    dsimp only [sp2Obj]
    rw [Finset.sum_singleton, Finset.sum_singleton, offloadingLatency_eq_mul_inv,
      offloadingLatency_eq_mul_inv, ← hoff, hrep_val, hlit_val]
    dsimp only [sys, sp2CounterexampleSystem]
    norm_num

/-- Counterexample 1b (`eq:SP2_obj`, `main.tex:305`): minimizing the literal sum
`\sum_{k \in \mathcal{K}} T_k^{\mathrm{Off}}` over all `k \in \mathcal{K}` subject to
`\sum_{k \in \mathcal{K}} \alpha_k f_k ≤ f^{\mathrm{Tot}}` (`eq:P_comp_cap`) when some device
does not offload (`\alpha_{k_0} = 0`) admits no positive global minimizer. -/
theorem sp2_literal_objective_no_minimizer :
    let sys := sp2CounterexampleSystem
    let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    ¬ ∃ f : Fin 2 → ℝ,
      (∀ k, 0 < f k) ∧
      (∑ k, α k * f k ≤ sys.totalCap) ∧
      (∀ f' : Fin 2 → ℝ, (∀ k, 0 < f' k) → (∑ k, α k * f' k ≤ sys.totalCap) →
        sp2Obj sys Finset.univ f ≤ sp2Obj sys Finset.univ f') := by
  intro sys α
  rintro ⟨f, hf_pos, hf_cap, hmin⟩
  let f' : Fin 2 → ℝ := fun i ↦ if i = 0 then f 0 else 2 * f 1
  have hf'_pos : ∀ k, 0 < f' k := by
    intro k
    fin_cases k
    · simpa [f'] using hf_pos 0
    · change 0 < if (1 : Fin 2) = 0 then f 0 else 2 * f 1
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      linarith [hf_pos 1]
  have hf'_cap : ∑ k, α k * f' k ≤ sys.totalCap := by
    have heq : ∑ k, α k * f' k = ∑ k, α k * f k := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp [α, f']
    linarith
  have hle := hmin f' hf'_pos hf'_cap
  dsimp only [sp2Obj] at hle
  rw [Fin.sum_univ_two, Fin.sum_univ_two, offloadingLatency_eq_mul_inv,
    offloadingLatency_eq_mul_inv, offloadingLatency_eq_mul_inv,
    offloadingLatency_eq_mul_inv] at hle
  dsimp only [sys, sp2CounterexampleSystem] at hle
  simp only [f', ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, one_mul] at hle
  have hf1 : 0 < f 1 := hf_pos 1
  have hlt : (2 * f 1)⁻¹ < (f 1)⁻¹ :=
    inv_strictAnti₀ hf1 (by linarith)
  linarith

end Papers.arxiv_2504_09437
