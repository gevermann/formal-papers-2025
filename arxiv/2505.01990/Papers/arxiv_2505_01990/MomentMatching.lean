module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.Defs
public import Papers.arxiv_2505_01990.Prelims
public import Papers.arxiv_2505_01990.Hardcore
public import Papers.arxiv_2505_01990.PPTBasics
public import Papers.arxiv_2505_01990.PPTHardcore

import Papers.arxiv_2505_01990.VertexResampling
import Papers.arxiv_2505_01990.Applications
import Papers.arxiv_2505_01990.PerturbationTheorems
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment-Matching Hardcore Distributions for Planted Clique

This module proves the moment-matching planted-clique theorems of Nagda–Raghavendra
(`intro.tex:131-137`, `applications.tex:72-86`):

## Main results

* `thm_intro_moment_match_ppt`: uniform strict PPT moment-matching hardcore distribution sampler
  for Planted Clique (`thm:intro-moment-match`, `intro.tex:131-137`) for any rational
  $\alpha = a / b \in (0, 1/2)$, any degree $d \in \mathbb{N}$, and any unary-polytime inverse
  tolerance $D_\delta(n) = \delta(n)^{-1}$.
* `thm_intro_moment_match`: exact zero-moment-matching hardcore distribution for all real
  $\alpha \in (0, 1/2)$, all $d \in \mathbb{N}$, and all $\delta(n) > 0$.
* `thm_main_clique`: assuming `PlantedCliqueConjecture`, for every real $\alpha \in (0, 1/2)$ and
  every $D \in \mathbb{N}$, an explicit uniform strict PPT distribution over $n$-vertex graphs
  supported 100% on graphs containing a clique of size at least $\lceil n^{1/2 - \alpha} \rceil$
  that is $o(n^{-D})$-indistinguishable from $G(n, 1/2)$ against every uniform strict PPT
  distinguisher (`thm:main-clique`, `intro.tex:142-145`, `applications.tex:89-97`).
* `nonvacuity_general_1_amplification`, `nonvacuity_general_2_hardcore`,
  `nonvacuity_lemma_planted_clique_hyp`: unconditional non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Low-Degree Algebra, Data Processing, Polytime, and SGD Budget Helpers -/

section Helpers

/-- Four-fold pointwise product of degree-`≤ d` graph functions lies in degree `≤ 4 * d`. -/
theorem pointwisePow_lowDegreeGraphs_le (n d : ℕ) :
    pointwisePow (lowDegreeGraphs n d) 4 ≤ lowDegreeGraphs n (4 * d) := by
  simp_rw [lowDegreeGraphs_eq_lowDegree]
  have hmul (d₁ d₂ : ℕ) :
      Cslib.BitString.lowDegree ℝ (Edge n) d₁ * Cslib.BitString.lowDegree ℝ (Edge n) d₂ ≤
        Cslib.BitString.lowDegree ℝ (Edge n) (d₁ + d₂) :=
    Submodule.mul_le.mpr fun _ hf _ hg ↦ Cslib.BitString.mul_mem_lowDegree hf hg
  have h2 : Cslib.BitString.lowDegree ℝ (Edge n) d ^ 2 ≤
      Cslib.BitString.lowDegree ℝ (Edge n) (2 * d) := by
    rw [sq, two_mul]; exact hmul d d
  change Cslib.BitString.lowDegree ℝ (Edge n) d ^ 4 ≤
    Cslib.BitString.lowDegree ℝ (Edge n) (4 * d)
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, show 4 * d = 2 * d + 2 * d by omega]
  exact Submodule.mul_le.mpr fun _ hf _ hg ↦
    Cslib.BitString.mul_mem_lowDegree (h2 hf) (h2 hg)

/-- Submultiplicativity of `relDensityLInf` under nested supports. -/
theorem relDensityLInf_trans_le {Ω : Type*} [Finite Ω] (P Q R : PMF Ω)
    (hPQ : P.support ⊆ Q.support) (hQR : Q.support ⊆ R.support) :
    relDensityLInf P R ≤ relDensityLInf P Q * relDensityLInf Q R := by
  refine relDensityLInf_le_of_forall (mul_nonneg (lInfNorm_nonneg _) (lInfNorm_nonneg _)) fun x ↦ ?_
  have hle_pt {A B : PMF Ω} (hAB : A.support ⊆ B.support) :
      (A x).toReal ≤ relDensityLInf A B * (B x).toReal := by
    by_cases hB : B x = 0
    · have hA : A x = 0 := by
        by_contra hne
        exact (PMF.mem_support_iff B x).mp (hAB ((PMF.mem_support_iff A x).mpr hne)) hB
      simp [hA, hB]
    · have hBpos : 0 < (B x).toReal := ENNReal.toReal_pos hB (B.apply_ne_top x)
      have h1 := abs_le_lInfNorm (relDensity A B) x
      rw [relDensity_eq_div, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hBpos.le)] at h1
      exact (div_le_iff₀ hBpos).mp h1
  calc (P x).toReal ≤ relDensityLInf P Q * (Q x).toReal := hle_pt hPQ
    _ ≤ relDensityLInf P Q * (relDensityLInf Q R * (R x).toReal) :=
        mul_le_mul_of_nonneg_left (hle_pt hQR) (lInfNorm_nonneg _)
    _ = relDensityLInf P Q * relDensityLInf Q R * (R x).toReal := (mul_assoc _ _ _).symm

/-- Monotonicity of `familyAdv` in the function subspace. -/
theorem familyAdv_mono_submodule {Ω : Type*} [Fintype Ω] {P N : PMF Ω}
    (hsupp : P.support ⊆ N.support) {V₁ V₂ : Submodule ℝ (Ω → ℝ)} (hle : V₁ ≤ V₂) :
    familyAdv P N (V₁ : Set (Ω → ℝ)) ≤ familyAdv P N (V₂ : Set (Ω → ℝ)) :=
  csSup_le_csSup (bddAbove_testAdv_of_support_subset hsupp _)
    ⟨testAdv P N 0, 0, V₁.zero_mem, rfl⟩
    (Set.image_mono fun _ hf ↦ hle hf)

/-- Degree-`0` low-degree advantage vanishes identically for every distribution. -/
theorem familyAdv_lowDegreeGraphs_zero (n : ℕ) (P : PMF (GraphBits n)) :
    familyAdv P (erdosRenyi n) (lowDegreeGraphs n 0 : Set (GraphBits n → ℝ)) = 0 := by
  have hconst (f : GraphBits n → ℝ) (hf : f ∈ lowDegreeGraphs n 0) :
      ∃ c : ℝ, f = fun _ ↦ c := by
    rw [lowDegreeGraphs_eq_span] at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S, hS, rfl⟩ := hg
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      exact ⟨1, by subst hS0; funext G; simp [graphChi_eq_prod]⟩
    | zero => exact ⟨0, rfl⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨c₁, rfl⟩ := ih₁; obtain ⟨c₂, rfl⟩ := ih₂; exact ⟨c₁ + c₂, rfl⟩
    | smul a _ _ ih =>
      obtain ⟨c, rfl⟩ := ih; exact ⟨a * c, rfl⟩
  have hzero (f : GraphBits n → ℝ) (hf : f ∈ lowDegreeGraphs n 0) :
      testAdv P (erdosRenyi n) f = 0 := by
    obtain ⟨c, rfl⟩ := hconst f hf
    simp [testAdv_eq_div]
  apply le_antisymm
  · refine csSup_le ⟨testAdv P (erdosRenyi n) 0, 0, (lowDegreeGraphs n 0).zero_mem, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (hzero f hf).le
  · have h0 : testAdv P (erdosRenyi n) 0 = 0 := by simp [testAdv_eq_div]
    exact h0 ▸ le_csSup
      (bddAbove_testAdv_of_support_subset (fun _ _ ↦ by simp [erdosRenyi_eq_uniform]) _)
      ⟨0, (lowDegreeGraphs n 0).zero_mem, rfl⟩

/-- Bonami's `(4, 8)`-hypercontractivity for `lowDegreeGraphs n d` in `c^(1/4)` form with
`c = 9 ^ d`. -/
theorem bonami_l8_l4_lowDegreeGraphs (n d : ℕ) :
    ∀ f ∈ lowDegreeGraphs n d,
      l8NormPMF (erdosRenyi n) f ≤ ((9 : ℝ) ^ d) ^ ((1 : ℝ) / 4) * l4NormPMF (erdosRenyi n) f := by
  have hc_eq : ((9 : ℝ) ^ d) ^ ((1 : ℝ) / 4) = Real.sqrt 3 ^ d := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp ?_
    rw [← Real.rpow_natCast (((9 : ℝ) ^ d) ^ _), ← Real.rpow_mul (by positivity),
      show (1 : ℝ) / 4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one, ← pow_mul, mul_comm d 4,
      pow_mul, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hc_eq]
  intro f hf
  exact bonami_lemma_l8_l4 ((lowDegreeGraphs_eq_lowDegree n d).symm ▸ hf)

/-- Upper bound on `familyAdv (plantedClique n q) (erdosRenyi n) (lowDegreeGraphs n d)` when
`q ≤ 2 * n ^ (-1/2 - α)` and `4 * n ^ (-2 * α) ≤ 1`. -/
theorem familyAdv_plantedClique_sq_le_of_q_le {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {α q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq_le : q ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ) - α))
    (hsmall : 4 * (n : ℝ) ^ (-(2 * α)) ≤ 1) :
    familyAdv (plantedClique n q hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ^ 2 ≤
      (8 + 4 * ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ)) * (n : ℝ) ^ (-(2 * α)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnq2 : (n : ℝ) * q ^ 2 ≤ 4 * (n : ℝ) ^ (-(2 * α)) := by
    have hq2 : q ^ 2 ≤ 4 * (n : ℝ) ^ (-1 - 2 * α) := by
      have h1 := pow_le_pow_left₀ hq0 hq_le 2
      have h2 : (2 * (n : ℝ) ^ (-(1 / 2 : ℝ) - α)) ^ 2 = 4 * (n : ℝ) ^ (-1 - 2 * α) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le]
        rw [show (-(1 / 2 : ℝ) - α) * ((2 : ℕ) : ℝ) = -1 - 2 * α by norm_num; ring]
        norm_num
      linarith
    have hmul := mul_le_mul_of_nonneg_left hq2 hnR.le
    have hrew : (n : ℝ) * (4 * (n : ℝ) ^ (-1 - 2 * α)) = 4 * (n : ℝ) ^ (-(2 * α)) := by
      have : (n : ℝ) * (n : ℝ) ^ (-1 - 2 * α) = (n : ℝ) ^ (-(2 * α)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR]; congr 1; ring
      linarith
    linarith
  have hterm1 : (n.choose 2 : ℝ) * q ^ 4 ≤ 8 * (n : ℝ) ^ (-(2 * α)) := by
    have hch : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
      nlinarith
    have hnq2_sq : ((n : ℝ) * q ^ 2) ^ 2 ≤ 16 * (n : ℝ) ^ (-(2 * α)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hnq2 2
      have h2 : (4 * (n : ℝ) ^ (-(2 * α))) ^ 2 ≤ 4 * (4 * (n : ℝ) ^ (-(2 * α))) := by
        nlinarith [Real.rpow_nonneg hnR.le (-(2 * α))]
      linarith
    have h4 : (n.choose 2 : ℝ) * q ^ 4 ≤ ((n : ℝ) * q ^ 2) ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hch (pow_nonneg hq0 4)
      linarith [show ((n : ℝ) * q ^ 2) ^ 2 / 2 = (n : ℝ) ^ 2 / 2 * q ^ 4 by ring]
    linarith
  have hterm2 : ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ) * ((n : ℝ) * q ^ 2) ^ v ≤
      (4 * ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ)) * (n : ℝ) ^ (-(2 * α)) := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun v hv ↦ ?_
    have hv1 : 1 ≤ v := by have := (mem_Icc.mp hv).1; omega
    have hpow : ((n : ℝ) * q ^ 2) ^ v ≤ 4 * (n : ℝ) ^ (-(2 * α)) := by
      calc ((n : ℝ) * q ^ 2) ^ v ≤ ((n : ℝ) * q ^ 2) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (hnq2.trans hsmall) hv1
        _ = (n : ℝ) * q ^ 2 := pow_one _
        _ ≤ 4 * (n : ℝ) ^ (-(2 * α)) := hnq2
    have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) (2 ^ v.choose 2))
    linarith
  exact (familyAdv_plantedClique_lowDegreeGraphs_bounds n d hd hq0 hq1).2.trans (by linarith)

/-- `n ↦ (n + 1) ^ E` is unary-to-unary polynomial-time computable for every constant `E`. -/
theorem unary_pow_succ_polyTime (E : ℕ) :
    ComputableInPolyTime (fun n : ℕ ↦ (n + 1) ^ E) encUnary encUnary := by
  induction E with
  | zero => simpa using (ComputableInPolyTime.const 1 :
      ComputableInPolyTime (fun _ : ℕ ↦ 1) encUnary encUnary)
  | succ E ih =>
    simpa [pow_succ] using ComputableInPolyTime.unary_mul' ih
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))

/-- `n ↦ (n + 1) ^ E` is unary-to-binary polynomial-time computable for every constant `E`. -/
theorem binary_pow_succ_polyTime (E : ℕ) :
    ComputableInPolyTime (fun n : ℕ ↦ (n + 1) ^ E) encUnary encNat :=
  ComputableInPolyTime.binary_pow'
    (ComputableInPolyTime.binary_add' ComputableInPolyTime.unary_to_binary
      (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const E)

/-- Pointwise `max` of two unary-polytime functions is unary-polytime. -/
private theorem unary_max_polyTime {f g : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary)
    (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime (fun n ↦ max (f n) (g n)) encUnary encUnary := by
  have hcond : ComputableInPolyTime (fun n ↦ decide (f n ≤ g n)) encUnary encBool :=
    ComputableInPolyTime.unary_le' hf hg
  have hite := hcond.ite' hg hf
  convert hite using 1
  funext n
  by_cases h : f n ≤ g n
  · simp [h]
  · simp [h, le_of_not_ge h]

/-- Every unary-to-unary polynomial-time function is eventually bounded by `(n + 1) ^ E`. -/
private theorem unary_polyTime_exists_pow_bound {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ E : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ (n + 1) ^ E := by
  obtain ⟨c, d, hlen⟩ := hf.isPPTOn.length_le
  refine ⟨d + 1, ?_⟩
  filter_upwards [eventually_ge_atTop c] with n hn
  have hmem : f n ∈ (ProbComp.eval (pure (f n))).support := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff]
  have h1 := hlen n (f n) hmem
  simp only [encUnary_apply, List.length_replicate] at h1
  calc f n ≤ c * (n + 1) ^ d := h1
    _ ≤ (n + 1) * (n + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
    _ = (n + 1) ^ (d + 1) := by rw [pow_succ']

/-- Explicit polynomial schedules `(T, M_η, S)` satisfying the `hsgd_budget` inequality of
`eval_pptHardcoreSampler_props` for `β n = 1 / (n + 1) ^ E_β` and `c = 9 ^ d`. -/
theorem sgd_budget_eventually_le (d E_D E_β : ℕ) {D_δ : ℕ → ℕ}
    (hD_pos : ∀ n, 1 ≤ D_δ n) (hD_le : ∀ᶠ n : ℕ in atTop, D_δ n ≤ (n + 1) ^ E_D) :
    let E_q := 2 * d
    let E_δ' := 3 * E_q + 3 * E_D + 2
    let E_M := 6 * E_q + E_β + E_δ' + 2
    let E_T := E_M + E_β + E_δ' + 4
    let E_S := E_q + E_T + E_M + E_β + E_δ' + 4
    let T : ℕ → ℕ := fun n ↦ (n + 1) ^ E_T
    let M_η : ℕ → ℕ := fun n ↦ (n + 1) ^ E_M
    let S : ℕ → ℕ := fun n ↦ (n + 1) ^ E_S
    ∀ᶠ n : ℕ in atTop,
      let q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d
      let δ_eff : ℝ := 1 / (D_δ n : ℝ)
      let B : ℝ := 4 * (9 : ℝ) ^ d + 1
      let K_g : ℝ := q_tr ^ 3
      let R : ℝ := q_tr ^ 3 / δ_eff
      let δ' : ℝ := δ_eff ^ 2 / (18 * R)
      let η : ℝ := 1 / (M_η n : ℝ)
      let εq : ℝ := q_tr / (S n : ℝ)
      (B ^ 2 + (T n : ℝ) * (η * K_g + εq) ^ 2 +
        2 * (T n : ℝ) * εq * (B + (T n : ℝ) * (η * K_g + εq))) /
        (2 * η * (T n : ℝ) * δ') ≤ 1 / ((n + 1 : ℝ) ^ E_β) := by
  intro E_q E_δ' E_M E_T E_S T M_η S
  let B₀ : ℝ := 4 * (9 : ℝ) ^ d + 1
  have hB₀_pos : 0 < B₀ := by positivity
  let N₀ : ℕ := Nat.ceil (3 * B₀ ^ 2) + 20
  filter_upwards [eventually_ge_atTop N₀, hD_le] with n hn hD_bd
  intro q_tr δ_eff B K_g R δ' η εq
  set u : ℝ := (n : ℝ) + 1
  have hu2 : (2 : ℝ) ≤ u := by
    have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
    linarith
  have hu_pos : 0 < u := by linarith
  have huB : 3 * B ^ 2 ≤ u := by
    have h1 : 3 * B₀ ^ 2 ≤ (Nat.ceil (3 * B₀ ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (3 * B₀ ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (3 * B₀ ^ 2) ≤ n)
    change 3 * B₀ ^ 2 ≤ u
    linarith
  have huB_le : B ≤ u := by
    have hB1 : 1 ≤ B := by dsimp only [B]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9) d]
    nlinarith
  have hq_ge1 : 1 ≤ q_tr :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos (n ^ 2) : (1 : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ))
  have hq_le : q_tr ≤ u ^ E_q := by
    have h1 : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ u ^ 2 := by push_cast; dsimp only [u]; nlinarith
    calc q_tr ≤ (u ^ 2) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = u ^ E_q := by rw [← pow_mul]
  have hKg_ge1 : 1 ≤ K_g := one_le_pow₀ hq_ge1
  have hKg_le : K_g ≤ u ^ (3 * E_q) := by
    calc K_g ≤ (u ^ E_q) ^ 3 := pow_le_pow_left₀ (by positivity) hq_le 3
      _ = u ^ (3 * E_q) := by rw [← pow_mul, mul_comm]
  have hDR_pos : (0 : ℝ) < (D_δ n : ℝ) := Nat.cast_pos.mpr (hD_pos n)
  have hDR_le : (D_δ n : ℝ) ≤ u ^ E_D := by
    have : ((D_δ n : ℕ) : ℝ) ≤ (((n + 1) ^ E_D : ℕ) : ℝ) := by exact_mod_cast hD_bd
    simpa [u] using this
  have hδ'_inv : 1 / δ' ≤ u ^ E_δ' := by
    have hrew : 1 / δ' = 18 * q_tr ^ 3 * (D_δ n : ℝ) ^ 3 := by
      dsimp only [δ', R, δ_eff]; field_simp [hDR_pos.ne', (by positivity : q_tr ≠ 0)]
    rw [hrew]
    have h18 : (18 : ℝ) ≤ u ^ 2 := by
      have : (20 : ℝ) ≤ u := by
        have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
        linarith
      nlinarith
    have hD3 : (D_δ n : ℝ) ^ 3 ≤ u ^ (3 * E_D) := by
      calc (D_δ n : ℝ) ^ 3 ≤ (u ^ E_D) ^ 3 := pow_le_pow_left₀ hDR_pos.le hDR_le 3
        _ = u ^ (3 * E_D) := by rw [← pow_mul, mul_comm]
    calc 18 * q_tr ^ 3 * (D_δ n : ℝ) ^ 3
        ≤ u ^ 2 * u ^ (3 * E_q) * u ^ (3 * E_D) :=
          mul_le_mul (mul_le_mul h18 hKg_le (by positivity) (by positivity)) hD3
            (by positivity) (by positivity)
      _ = u ^ E_δ' := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hδ'_pos : 0 < δ' := by
    dsimp only [δ', R, δ_eff]; positivity
  have hη_eq : η = 1 / u ^ E_M := by simp [η, M_η, u]
  have hT_eq : (T n : ℝ) = u ^ E_T := by simp [T, u]
  have hS_eq : (S n : ℝ) = u ^ E_S := by simp [S, u]
  have hεq_le : εq ≤ η * K_g := by
    rw [show εq = q_tr / u ^ E_S from by simp [εq, hS_eq], hη_eq]
    calc q_tr / u ^ E_S ≤ u ^ E_q / u ^ E_S := div_le_div_of_nonneg_right hq_le (by positivity)
      _ = 1 / u ^ (E_S - E_q) := by
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
          congr 1; omega
      _ ≤ 1 / u ^ E_M :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by linarith) (by omega))
      _ ≤ 1 / u ^ E_M * K_g := le_mul_of_one_le_right (by positivity) hKg_ge1
  have hstep_le : η * K_g + εq ≤ 2 * (η * K_g) := by linarith
  have hηKg_le1 : η * K_g ≤ 1 := by
    rw [hη_eq, one_div_mul_eq_div, div_le_one (by positivity)]
    exact hKg_le.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hdenom_pos : 0 < 2 * η * (T n : ℝ) * δ' := by
    rw [hη_eq, hT_eq]; positivity
  set β : ℝ := 1 / u ^ E_β
  have hterm1 : B ^ 2 / (2 * η * (T n : ℝ) * δ') ≤ β / 3 := by
    have hden_ge : 2 * u ^ (E_β + 4) ≤ 2 * η * (T n : ℝ) * δ' := by
      have hδ'_ge : 1 / u ^ E_δ' ≤ δ' := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hδ'_pos).mp hδ'_inv
        linarith
      calc 2 * u ^ (E_β + 4)
          = 2 * (1 / u ^ E_M) * u ^ E_T * (1 / u ^ E_δ') := by
              have hsplit : u ^ E_T = u ^ (E_β + 4) * u ^ E_M * u ^ E_δ' := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              rw [hsplit]; field_simp [hu_pos.ne']
        _ ≤ 2 * (1 / u ^ E_M) * u ^ E_T * δ' :=
            mul_le_mul_of_nonneg_left hδ'_ge (by positivity)
        _ = 2 * η * (T n : ℝ) * δ' := by rw [hη_eq, hT_eq]
    calc B ^ 2 / (2 * η * (T n : ℝ) * δ')
        ≤ B ^ 2 / (2 * u ^ (E_β + 4)) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            hden_ge
      _ ≤ (u / 3) / (2 * u ^ (E_β + 4)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ β / 3 := by
          dsimp only [β]
          rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow : u * u ^ E_β ≤ 2 * u ^ (E_β + 4) := by
            have : u ^ (E_β + 1) ≤ u ^ (E_β + 4) := pow_le_pow_right₀ (by linarith) (by omega)
            rw [pow_succ, mul_comm] at this
            linarith [pow_nonneg hu_pos.le (E_β + 4)]
          linarith only [hpow]
  have hterm2 : (T n : ℝ) * (η * K_g + εq) ^ 2 / (2 * η * (T n : ℝ) * δ') ≤ β / 3 := by
    have hT_pos : (0 : ℝ) < (T n : ℝ) := by rw [hT_eq]; positivity
    have hη_pos : 0 < η := by rw [hη_eq]; positivity
    have hcancel : (T n : ℝ) * (η * K_g + εq) ^ 2 / (2 * η * (T n : ℝ) * δ') =
        (η * K_g + εq) ^ 2 / (2 * η * δ') := by
      field_simp [hT_pos.ne', hη_pos.ne', hδ'_pos.ne']
    rw [hcancel]
    have hnum_le : (η * K_g + εq) ^ 2 ≤ 4 * (η * K_g) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hstep_le 2
      linarith [show (2 * (η * K_g)) ^ 2 = 4 * (η * K_g) ^ 2 by ring]
    calc (η * K_g + εq) ^ 2 / (2 * η * δ')
        ≤ 4 * (η * K_g) ^ 2 / (2 * η * δ') := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 2 * η * K_g ^ 2 * (1 / δ') := by field_simp [hη_pos.ne', hδ'_pos.ne']; ring
      _ ≤ 2 * (1 / u ^ E_M) * (u ^ (3 * E_q)) ^ 2 * u ^ E_δ' := by
          rw [hη_eq]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hKg_le 2) (by positivity))
            hδ'_inv (by positivity) (by positivity)
      _ = 2 / u ^ (E_β + 2) := by
          rw [← pow_mul, mul_comm (3 * E_q) 2]
          have hsplit : u ^ E_M = u ^ (E_β + 2) * u ^ (2 * (3 * E_q)) * u ^ E_δ' := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hsplit]; field_simp [hu_pos.ne']
      _ ≤ β / 3 := by
          dsimp only [β]
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h6 : (6 : ℝ) ≤ u ^ 2 := by
            have : (20 : ℝ) ≤ u := by
              have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
              linarith
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left h6 (pow_nonneg hu_pos.le E_β)
          rw [← pow_add] at hmul
          linarith
  have hterm3 : 2 * (T n : ℝ) * εq * (B + (T n : ℝ) * (η * K_g + εq)) /
      (2 * η * (T n : ℝ) * δ') ≤ β / 3 := by
    have hT_pos : (0 : ℝ) < (T n : ℝ) := by rw [hT_eq]; positivity
    have hη_pos : 0 < η := by rw [hη_eq]; positivity
    have hcancel : 2 * (T n : ℝ) * εq * (B + (T n : ℝ) * (η * K_g + εq)) /
        (2 * η * (T n : ℝ) * δ') =
        εq * (B + (T n : ℝ) * (η * K_g + εq)) * (1 / η) * (1 / δ') := by
      field_simp [hT_pos.ne', hη_pos.ne', hδ'_pos.ne']
    rw [hcancel]
    have hpar : B + (T n : ℝ) * (η * K_g + εq) ≤ 3 * u ^ E_T := by
      have hB_T : B ≤ u ^ E_T := huB_le.trans (by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ u) (by omega : 1 ≤ E_T))
      have h2T : (T n : ℝ) * (η * K_g + εq) ≤ 2 * u ^ E_T := by
        rw [hT_eq]; nlinarith [pow_nonneg hu_pos.le E_T]
      linarith
    have hεq_bd : εq ≤ u ^ E_q / u ^ E_S := by
      dsimp only [εq]; rw [hS_eq]; exact div_le_div_of_nonneg_right hq_le (by positivity)
    have hη_inv : 1 / η = u ^ E_M := by rw [hη_eq, one_div_one_div]
    calc εq * (B + (T n : ℝ) * (η * K_g + εq)) * (1 / η) * (1 / δ')
        ≤ (u ^ E_q / u ^ E_S) * (3 * u ^ E_T) * u ^ E_M * u ^ E_δ' := by
          rw [hη_inv]
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul hεq_bd hpar (by positivity) (by positivity)) (by positivity))
            hδ'_inv (by positivity) (by positivity)
      _ = 3 / u ^ (E_β + 4) := by
          have hsplit : u ^ E_S = u ^ (E_β + 4) * u ^ E_q * u ^ E_T * u ^ E_M * u ^ E_δ' := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          rw [hsplit]; field_simp [hu_pos.ne']
      _ ≤ β / 3 := by
          dsimp only [β]
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h9 : (9 : ℝ) ≤ u ^ 4 := by
            have hu20 : (20 : ℝ) ≤ u := by
              have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
              linarith
            calc (9 : ℝ) ≤ (20 : ℝ) ^ 4 := by norm_num
              _ ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu20 4
          have hmul := mul_le_mul_of_nonneg_left h9 (pow_nonneg hu_pos.le E_β)
          rw [← pow_add] at hmul
          linarith
  have hsum_div : (B ^ 2 + (T n : ℝ) * (η * K_g + εq) ^ 2 +
        2 * (T n : ℝ) * εq * (B + (T n : ℝ) * (η * K_g + εq))) /
        (2 * η * (T n : ℝ) * δ') =
      B ^ 2 / (2 * η * (T n : ℝ) * δ') +
        (T n : ℝ) * (η * K_g + εq) ^ 2 / (2 * η * (T n : ℝ) * δ') +
        2 * (T n : ℝ) * εq * (B + (T n : ℝ) * (η * K_g + εq)) /
          (2 * η * (T n : ℝ) * δ') := by
    ring
  rw [hsum_div]
  linarith

end Helpers

/-! ### Moment-Matching Hardcore Distribution for Planted Clique (`thm:intro-moment-match`) -/

section MomentMatching

/-- Exponential growth dominates polynomial growth: `(n + 1) ^ E / 2 ^ n → 0`. -/
theorem tendsto_add_one_pow_div_two_pow (E : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ E / (2 : ℝ) ^ n) atTop (nhds 0) := by
  have hbase := tendsto_pow_const_div_const_pow_of_one_lt E (by norm_num : (1 : ℝ) < 2)
  have hshift : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ E / (2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    hbase.comp (tendsto_add_atTop_nat 1)
  have h2 := hshift.const_mul (2 : ℝ)
  rw [mul_zero] at h2
  refine h2.congr fun n ↦ ?_
  push_cast
  rw [pow_succ]
  field_simp

/-- Lower bound on `familyAdv (plantedClique n qApprox) (erdosRenyi n) (lowDegreeGraphs n d')`
from `qApprox ≥ q / 2` where `q = n ^ (-1/2 - α)` and `1 / (n + 1)^2 ≤ n ^ (-2α) / 16`. -/
private theorem inv_le_familyAdv_plantedClique_of_approx {n d' : ℕ} (hn : 16 ≤ n) (hd' : 1 ≤ d')
    {α qApprox : ℝ} (hq0 : 0 ≤ qApprox) (hq1 : qApprox ≤ 1)
    (hq_lo : (n : ℝ) ^ (-(1 / 2 : ℝ) - α) / 2 ≤ qApprox)
    {D_eff : ℕ} (hD_ge_sq : (n + 1) ^ 2 ≤ D_eff)
    (hδε : 1 / (((n : ℝ) + 1) ^ 2) ≤ (n : ℝ) ^ (-(2 * α)) / 16) :
    1 / (D_eff : ℝ) ≤
      familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d' : Set (GraphBits n → ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo := (familyAdv_plantedClique_lowDegreeGraphs_bounds n d' hd' hq0 hq1).1
  have hch_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hn16]
  have hq4_ge : ((n : ℝ) ^ (-(2 * α))) ^ 2 / (16 * (n : ℝ) ^ 2) ≤ qApprox ^ 4 := by
    have hq4 : ((n : ℝ) ^ (-(1 / 2 : ℝ) - α) / 2) ^ 4 ≤ qApprox ^ 4 :=
      pow_le_pow_left₀ (by positivity) hq_lo 4
    have hrew : ((n : ℝ) ^ (-(1 / 2 : ℝ) - α) / 2) ^ 4 =
        ((n : ℝ) ^ (-(2 * α))) ^ 2 / (16 * (n : ℝ) ^ 2) := by
      have h1 : ((n : ℝ) ^ (-(1 / 2 : ℝ) - α)) ^ 4 = (n : ℝ) ^ (-2 - 4 * α) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 4, ← Real.rpow_mul hnR.le]
        congr 1; rw [Nat.cast_ofNat]; ring
      have h2 : ((n : ℝ) ^ (-(2 * α))) ^ 2 / (n : ℝ) ^ 2 = (n : ℝ) ^ (-2 - 4 * α) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnR.le,
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hnR]
        congr 1; rw [Nat.cast_ofNat]; ring
      rw [div_pow, h1, ← h2]; ring
    linarith only [hq4, hrew]
  have hsq_ge : ((n : ℝ) ^ (-(2 * α)) / 16) ^ 2 ≤
      familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d' : Set (GraphBits n → ℝ)) ^ 2 := by
    have hmul := mul_le_mul hch_ge hq4_ge (by positivity) (by positivity)
    have hsimp : (n : ℝ) ^ 2 / 4 * (((n : ℝ) ^ (-(2 * α))) ^ 2 / (16 * (n : ℝ) ^ 2)) =
        ((n : ℝ) ^ (-(2 * α))) ^ 2 / 64 := by field_simp [hnR.ne']; ring
    rw [hsimp] at hmul
    have h16 : ((n : ℝ) ^ (-(2 * α)) / 16) ^ 2 ≤ ((n : ℝ) ^ (-(2 * α))) ^ 2 / 64 := by
      have hnn : 0 ≤ ((n : ℝ) ^ (-(2 * α))) ^ 2 := sq_nonneg _
      have heq : ((n : ℝ) ^ (-(2 * α)) / 16) ^ 2 = ((n : ℝ) ^ (-(2 * α))) ^ 2 / 256 := by ring
      linarith only [hnn, heq]
    exact h16.trans (hmul.trans hlo)
  have hfam_nn : 0 ≤ familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
      (lowDegreeGraphs n d' : Set (GraphBits n → ℝ)) := by
    have h0 : testAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n) 0 = 0 := by
      simp [testAdv_eq_div]
    exact h0 ▸ le_csSup
      (bddAbove_testAdv_of_support_subset (fun _ _ ↦ by simp [erdosRenyi_eq_uniform]) _)
      ⟨0, (lowDegreeGraphs n d').zero_mem, rfl⟩
  have hD_ge : 1 / (D_eff : ℝ) ≤ 1 / (((n : ℝ) + 1) ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hcast : (((n + 1) ^ 2 : ℕ) : ℝ) ≤ (D_eff : ℝ) := by exact_mod_cast hD_ge_sq
    simpa using hcast
  exact (hD_ge.trans hδε).trans (le_of_sq_le_sq hsq_ge hfam_nn)

/-- For any positive schedule parameters, `pptHardcoreSampler` evaluates to the pushforward of a
concrete `GraphBits n` PMF under `encodeGraphBits n`. -/
private theorem eval_pptHardcoreSampler_exists_pmf (d : ℕ) (qNum : ℕ → ℕ → ℕ)
    (wP D_δ T S M_η wCoin K_rej : ℕ → ℕ) (n : ℕ)
    (hD : 0 < D_δ n) (hT : 0 < T n) (hS : 0 < S n) (hM : 0 < M_η n) :
    ∃ μ : PMF (GraphBits n),
      ProbComp.eval (pptHardcoreSampler d qNum wP D_δ T S M_η wCoin K_rej n) =
        μ.map (encodeGraphBits n) := by
  let qApprox : ℝ := ((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ)
  have hq0 : 0 ≤ qApprox := by positivity
  have hq1 : qApprox ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ wP n : ℕ) : ℝ))]
    exact_mod_cast min_le_left _ _
  let P_approx := plantedClique n qApprox hq0 hq1
  let Q_approx := plantedCliqueWithSupport n qApprox hq0 hq1
  let intFold (S_tr : Fin (T n) → GraphBits n) : List ℤ × List ℤ :=
    (List.ofFn S_tr).foldl
      (fun st G ↦ sgdIntStep n (D_δ n) (S n) (M_η n) (lowDegNonConstSubsets n d) st
        (encodeGraphBits n G))
      (List.replicate (lowDegNonConstSubsets n d).length 0,
       List.replicate (lowDegNonConstSubsets n d).length 0)
  let accG (Wsum : List ℤ) (G : GraphBits n) : ℝ :=
    let pNum := evalQuadDerivNum n (D_δ n) (T n * S n) (lowDegNonConstSubsets n d) Wsum
      (encodeGraphBits n G)
    let coinNum := (pNum * 2 ^ wCoin n) / (2 * (T n * S n))
    ((min (2 ^ wCoin n) coinNum : ℕ) : ℝ) / ((2 ^ wCoin n : ℕ) : ℝ)
  have ha0 (Wsum : List ℤ) (p : (Fin n → Bool) × GraphBits n) : 0 ≤ accG Wsum p.2 := by positivity
  have ha1 (Wsum : List ℤ) (p : (Fin n → Bool) × GraphBits n) : accG Wsum p.2 ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ wCoin n : ℕ) : ℝ))]
    exact_mod_cast min_le_left _ _
  let Ksup (S_tr : Fin (T n) → GraphBits n) : PMF ((Fin n → Bool) × GraphBits n) :=
    rejectFallbackPMF Q_approx (fun p ↦ accG (intFold S_tr).2 p.2)
      (ha0 (intFold S_tr).2) (ha1 (intFold S_tr).2) (K_rej n)
  let P_alg_sup : PMF ((Fin n → Bool) × GraphBits n) := (iidPMF (T n) P_approx).bind Ksup
  have hP_eval : ProbComp.eval (pptHardcoreWithSupport d qNum wP D_δ T S M_η wCoin K_rej n) =
      P_alg_sup.map (fun p ↦ (List.ofFn p.1, encodeGraphBits n p.2)) := by
    obtain ⟨hsgd_ev, _⟩ := eval_pptRunSGD_eq d qNum wP D_δ T S M_η n hD hT hS hM
    simp only [pptHardcoreWithSupport_eq_bind, ProbComp.eval_bind, P_alg_sup, PMF.map_bind]
    rw [hsgd_ev, PMF.bind_map]
    congr 1; funext S_tr
    exact eval_pptRejectWithSupport_eq d qNum wP D_δ T S wCoin K_rej n (intFold S_tr).2
  refine ⟨P_alg_sup.map Prod.snd, ?_⟩
  rw [pptHardcoreSampler_eq_map, ProbComp.eval_map, hP_eval, PMF.map_comp, PMF.map_comp]
  rfl

/-- Rejection-sampling and SGD-failure error terms vanish as `n → ∞`. -/
private theorem tendsto_hardcore_err (E_β : ℕ) (hE : 2 ≤ E_β) :
    Tendsto (fun n : ℕ ↦
      2 * ((3 / 4 : ℝ) ^ (4 * (n + 10)) + 8 / ((2 ^ (n + 10) : ℕ) : ℝ)) +
        1 / ((n + 1 : ℝ) ^ E_β) * (((4 * (n + 10) : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ (4 * (n + 10))) atTop (nhds 0) := by
    have hbase : Tendsto (fun m : ℕ ↦ (3 / 4 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine hbase.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have h2 : Tendsto (fun n : ℕ ↦ 8 / ((2 ^ (n + 10) : ℕ) : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_add_one_pow_div_two_pow 0).const_mul (8 : ℝ)
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    simp only [pow_zero, one_div]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ E_β) * (((4 * (n + 10) : ℕ) : ℝ) + 1))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (41 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (41 : ℝ)
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    have hu1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hK_le : ((4 * (n + 10) : ℕ) : ℝ) + 1 ≤ 41 * ((n : ℝ) + 1) := by push_cast; linarith
    have hpow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ E_β := pow_le_pow_right₀ hu1 hE
    calc 1 / ((n + 1 : ℝ) ^ E_β) * (((4 * (n + 10) : ℕ) : ℝ) + 1)
        ≤ 1 / ((n + 1 : ℝ) ^ 2) * (41 * ((n : ℝ) + 1)) :=
          mul_le_mul (one_div_le_one_div_of_le (by positivity) hpow) hK_le (by positivity)
            (by positivity)
      _ = 41 / ((n : ℝ) + 1) := by field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
  simpa using ((h1.add h2).const_mul 2).add h3

/-- Dyadic density approximation error `2 * n * ((1 / 2^(2n+10)) / n^(-1/2 - α))` vanishes. -/
private theorem tendsto_hardcore_qerr {α : ℝ} (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦
      2 * (n : ℝ) * ((1 / ((2 ^ (2 * n + 10) : ℕ) : ℝ)) / (n : ℝ) ^ (-(1 / 2 : ℝ) - α)))
      atTop (nhds 0) := by
  have h0 := (tendsto_add_one_pow_div_two_pow 2).const_mul (2 : ℝ)
  rw [mul_zero] at h0
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ h0
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hq_ge : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - α) := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (-1 : ℝ) ≤ -(1 / 2 : ℝ) - α)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have h2w : (2 : ℝ) ^ n ≤ ((2 ^ (2 * n + 10) : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc 2 * (n : ℝ) * ((1 / ((2 ^ (2 * n + 10) : ℕ) : ℝ)) / (n : ℝ) ^ (-(1 / 2 : ℝ) - α))
      ≤ 2 * (n : ℝ) * ((1 / (2 : ℝ) ^ n) / (1 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) (one_div_le_one_div_of_le (by positivity) h2w)
            (by positivity) hq_ge) (by positivity)
    _ = 2 * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n) := by field_simp [hnR.ne']
    _ ≤ 2 * (((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
          (by norm_num)

/-- Additive advantage error from rejection sampling and SGD failure is eventually bounded by
`1 / (2 * (n + 1) ^ E_D)`. -/
private theorem eventually_hardcore_adv_err (d' E_D : ℕ) :
    let E_β : ℕ := 2 * d' + E_D + 4
    ∀ᶠ n : ℕ in atTop,
      let q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d'
      let errC : ℝ := (3 / 4 : ℝ) ^ (4 * (n + 10)) + 8 / ((2 ^ (n + 10) : ℕ) : ℝ)
      let β : ℝ := 1 / ((n + 1 : ℝ) ^ E_β)
      2 * q_tr * errC + β * q_tr ≤ 1 / (2 * ((n : ℝ) + 1) ^ E_D) := by
  intro E_β
  have h1 : Tendsto (fun n : ℕ ↦
      4 * ((n : ℝ) + 1) ^ (2 * d' + E_D) * (3 / 4 : ℝ) ^ (4 * (n + 10))) atTop (nhds 0) := by
    have h0 := (tendsto_add_one_pow_div_two_pow (2 * d' + E_D)).const_mul (4 : ℝ)
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    have h34 : (3 / 4 : ℝ) ^ (4 * (n + 10)) ≤ 1 / (2 : ℝ) ^ n := by
      have h4 : (3 / 4 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
      calc (3 / 4 : ℝ) ^ (4 * (n + 10))
          = ((3 / 4 : ℝ) ^ 4) ^ (n + 10) := by rw [← pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ (n + 10) := pow_le_pow_left₀ (by positivity) h4 _
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ = 1 / (2 : ℝ) ^ n := by rw [one_div_pow]
    have := mul_le_mul_of_nonneg_left h34
      (by positivity : 0 ≤ 4 * ((n : ℝ) + 1) ^ (2 * d' + E_D))
    linarith [show 4 * ((n : ℝ) + 1) ^ (2 * d' + E_D) * (1 / (2 : ℝ) ^ n) =
      4 * (((n : ℝ) + 1) ^ (2 * d' + E_D) / (2 : ℝ) ^ n) by ring]
  have h2 : Tendsto (fun n : ℕ ↦
      32 * ((n : ℝ) + 1) ^ (2 * d' + E_D) / ((2 ^ (n + 10) : ℕ) : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_add_one_pow_div_two_pow (2 * d' + E_D)).const_mul (32 : ℝ)
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    have h2w : (2 : ℝ) ^ n ≤ ((2 ^ (n + 10) : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h2w) (by norm_num)
  filter_upwards [eventually_ge_atTop 10,
    h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn h1b h2b
  intro q_tr errC β
  set u : ℝ := (n : ℝ) + 1
  have hu10 : (10 : ℝ) ≤ u := by
    have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq_le : q_tr ≤ u ^ (2 * d') := by
    have h1' : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ u ^ 2 := by push_cast; dsimp only [u]; nlinarith
    calc q_tr ≤ (u ^ 2) ^ d' := pow_le_pow_left₀ (by positivity) h1' d'
      _ = u ^ (2 * d') := by rw [← pow_mul]
  have hmul_le : (2 * q_tr * errC + β * q_tr) * (2 * u ^ E_D) ≤ 1 := by
    have ht1 : 4 * q_tr * u ^ E_D * (3 / 4 : ℝ) ^ (4 * (n + 10)) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 4))
          (pow_nonneg (by linarith only [hu10] : (0 : ℝ) ≤ u) E_D))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (4 * (n + 10)))
      rw [mul_assoc (4 : ℝ) (u ^ (2 * d')), ← pow_add] at this
      linarith only [this, h1b]
    have ht2 : 32 * q_tr * u ^ E_D / ((2 ^ (n + 10) : ℕ) : ℝ) ≤ 1 / 4 := by
      have := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 32))
          (pow_nonneg (by linarith only [hu10] : (0 : ℝ) ≤ u) E_D))
        (by positivity : (0 : ℝ) ≤ ((2 ^ (n + 10) : ℕ) : ℝ))
      rw [mul_assoc (32 : ℝ) (u ^ (2 * d')), ← pow_add] at this
      linarith only [this, h2b]
    have ht3 : 2 * β * q_tr * u ^ E_D ≤ 1 / 2 := by
      have h1' : 2 * β * q_tr * u ^ E_D ≤ 2 * (1 / u ^ E_β) * u ^ (2 * d') * u ^ E_D := by
        dsimp only [β]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by positivity))
          (by positivity)
      have h2' : 2 * (1 / u ^ E_β) * u ^ (2 * d') * u ^ E_D = 2 / u ^ 4 := by
        have hsplit : u ^ E_β = u ^ 4 * u ^ (2 * d') * u ^ E_D := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp only [E_β]; omega
        rw [hsplit]; field_simp [(by linarith only [hu10] : u ≠ 0)]
      have h3' : 2 / u ^ 4 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h4 : (4 : ℝ) ≤ u ^ 4 :=
          calc (4 : ℝ) ≤ (10 : ℝ) ^ 4 := by norm_num
            _ ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu10 4
        linarith only [h4]
      linarith only [h1', h2', h3']
    have hrew : (2 * q_tr * errC + β * q_tr) * (2 * u ^ E_D) =
        4 * q_tr * u ^ E_D * (3 / 4 : ℝ) ^ (4 * (n + 10)) +
        32 * q_tr * u ^ E_D / ((2 ^ (n + 10) : ℕ) : ℝ) +
        2 * β * q_tr * u ^ E_D := by
      dsimp only [errC]; ring
    linarith only [ht1, ht2, ht3, hrew]
  exact (le_div_iff₀ (by positivity : 0 < 2 * u ^ E_D)).mpr hmul_le

/-- **Uniform Strict PPT Moment-Matching Hardcore Distribution** (`thm:intro-moment-match`,
`intro.tex:131-137`, `applications.tex:72-86`): for any rational $\alpha = a / b \in (0, 1/2)$,
any constant degree $d \in \mathbb{N}$, and any unary-polytime inverse tolerance
$D_\delta(n) = \delta(n)^{-1} \ge 1$, `pptHardcoreSampler` yields an explicit uniform strict PPT
sampler for a graph distribution $\mathcal{P}^*_n$ supported on $\mathrm{supp}(\mathcal{P}_n)$
with $\|d\mathcal{P}^*_n / d\mathcal{P}_n\|_\infty \le 1 + o_n(1)$ and
$\mathrm{R}^{(\mathcal{P}^*_n, G(n, 1/2))}[\mathcal{F}_{\le d}] \le 1 / D_\delta(n)$. -/
theorem thm_intro_moment_match_ppt {a b : ℕ} (ha : 0 < a) (hab : 2 * a < b) (d : ℕ)
    {D_δ : ℕ → ℕ} (hD_pt : ComputableInPolyTime D_δ encUnary encUnary)
    (hD_pos : ∀ n, 1 ≤ D_δ n) :
    let α : ℝ := (a : ℝ) / (b : ℝ)
    ∃ (samp : ℕ → ProbComp (List Bool)) (Pstar : (n : ℕ) → PMF (GraphBits n)),
      IsPPTOn encUnary encBits samp ∧
      (∀ n, ProbComp.eval (samp n) = (Pstar n).map (encodeGraphBits n)) ∧
      (∀ᶠ n : ℕ in atTop,
        (Pstar n).support ⊆ (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))).support) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        relDensityLInf (Pstar n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) ≤ 1 + ε) ∧
      (∀ᶠ n : ℕ in atTop,
        familyAdv (Pstar n) (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
          1 / (D_δ n : ℝ)) := by
  intro α
  have hb : 0 < b := by omega
  have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hα1 : α < 1 / 2 := by
    dsimp only [α]
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hb) (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by omega : a * 2 < 1 * b)
  let d' : ℕ := max d 1
  have hd'1 : 1 ≤ d' := le_max_right d 1
  obtain ⟨E_D0, hD0_le⟩ := unary_polyTime_exists_pow_bound hD_pt
  let D_eff : ℕ → ℕ := fun n ↦ max (2 * D_δ n) ((n + 1) ^ 2)
  have hD_eff_pos (n : ℕ) : 1 ≤ D_eff n :=
    le_trans (Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)) (le_max_right _ _)
  have hD_eff_pt : ComputableInPolyTime D_eff encUnary encUnary :=
    unary_max_polyTime
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hD_pt)
      (unary_pow_succ_polyTime 2)
  let E_D : ℕ := max (E_D0 + 1) 2
  have hD_eff_le : ∀ᶠ n : ℕ in atTop, D_eff n ≤ (n + 1) ^ E_D := by
    filter_upwards [eventually_ge_atTop 2, hD0_le] with n hn hle
    refine max_le ?_ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _))
    calc 2 * D_δ n ≤ (n + 1) * (n + 1) ^ E_D0 :=
          Nat.mul_le_mul (by omega) hle
      _ = (n + 1) ^ (E_D0 + 1) := by rw [pow_succ']
      _ ≤ (n + 1) ^ E_D := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  -- Dyadic approximation to `q n = n ^ (-1/2 - α) = n ^ (-(b + 2*a) / (2*b))`.
  obtain ⟨qNum, hqNum_pt, hqNum_err⟩ :=
    polyTimeApproximable_rpow_neg_div (b + 2 * a) (2 * b) (by omega)
  have hq_eq_rpow (n : ℕ) : (n : ℝ) ^ (-((b + 2 * a : ℕ) : ℝ) / ((2 * b : ℕ) : ℝ)) =
      (n : ℝ) ^ (-(1 / 2 : ℝ) - α) := by
    congr 1; dsimp only [α]; push_cast; field_simp [(Nat.cast_pos.mpr hb).ne']; ring
  let wP : ℕ → ℕ := fun n ↦ 2 * n + 10
  let wCoin : ℕ → ℕ := fun n ↦ n + 10
  let K_rej : ℕ → ℕ := fun n ↦ 4 * (n + 10)
  let E_β : ℕ := 2 * d' + E_D + 4
  let E_q := 2 * d'
  let E_δ' := 3 * E_q + 3 * E_D + 2
  let E_M := 6 * E_q + E_β + E_δ' + 2
  let E_T := E_M + E_β + E_δ' + 4
  let E_S := E_q + E_T + E_M + E_β + E_δ' + 4
  let T : ℕ → ℕ := fun n ↦ (n + 1) ^ E_T
  let M_η : ℕ → ℕ := fun n ↦ (n + 1) ^ E_M
  let S : ℕ → ℕ := fun n ↦ (n + 1) ^ E_S
  have hwP_pt : ComputableInPolyTime wP encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id')
      (ComputableInPolyTime.const 10)
  have hwCoin_pt : ComputableInPolyTime wCoin encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 10)
  have hK_pt : ComputableInPolyTime K_rej encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hwCoin_pt
  let samp := pptHardcoreSampler d' qNum wP D_eff T S M_η wCoin K_rej
  have hsamp_ppt : IsPPTOn encUnary encBits samp :=
    isPPTOn_pptHardcoreSampler d' hqNum_pt hwP_pt hD_eff_pt (unary_pow_succ_polyTime E_T)
      (binary_pow_succ_polyTime E_S) (binary_pow_succ_polyTime E_M) hwCoin_pt hK_pt
      fun n ↦ Nat.one_le_pow E_M (n + 1) (Nat.succ_pos n)
  -- Extract the exact PMF `Pstar n` for every `n` via `eval_pptHardcoreSampler_exists_pmf`.
  have hex_Pstar (n : ℕ) : ∃ μ : PMF (GraphBits n),
      ProbComp.eval (samp n) = μ.map (encodeGraphBits n) :=
    eval_pptHardcoreSampler_exists_pmf d' qNum wP D_eff T S M_η wCoin K_rej n
      (hD_eff_pos n) (pow_pos (Nat.succ_pos n) E_T) (pow_pos (Nat.succ_pos n) E_S)
      (pow_pos (Nat.succ_pos n) E_M)
  choose Pstar hPstar_eval using hex_Pstar
  have hPstar_unique (n : ℕ) {μ : PMF (GraphBits n)}
      (hμ : ProbComp.eval (samp n) = μ.map (encodeGraphBits n)) : Pstar n = μ := by
    have heq := (hPstar_eval n).symm.trans hμ
    ext G
    have h1 := congrArg (fun ν : PMF (List Bool) ↦ ν (encodeGraphBits n G)) heq
    have hinj (ν : PMF (GraphBits n)) : (ν.map (encodeGraphBits n)) (encodeGraphBits n G) =
      ν G := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single G]
      · simp
      · intro G' _ hG'
        simp [show encodeGraphBits n G ≠ encodeGraphBits n G' from
          fun h ↦ hG' (encodeGraphBits_injective n h).symm]
      · intro hm; exact False.elim (hm (mem_univ G))
    rwa [hinj, hinj] at h1
  -- Collect asymptotic events for `eval_pptHardcoreSampler_props`.
  let c : ℝ := (9 : ℝ) ^ d'
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hbudget := sgd_budget_eventually_le d' E_D E_β hD_eff_pos hD_eff_le
  have hpow2α_0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * α))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * α)).comp tendsto_natCast_atTop_atTop
  have hq_ev : ∀ᶠ n : ℕ in atTop,
      let q : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ) - α)
      let qApprox : ℝ := ((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ)
      q ≤ 1 / 2 ∧
      (1 : ℝ) / ((2 ^ wP n : ℕ) : ℝ) ≤ q / 2 ∧
      (n : ℝ) * ((1 / ((2 ^ wP n : ℕ) : ℝ)) / q) ≤ 1 / 2 ∧
      |qApprox - q| ≤ 1 / ((2 ^ wP n : ℕ) : ℝ) ∧
      q / 2 ≤ qApprox ∧ qApprox ≤ 2 * q := by
    have hq0_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ) - α)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 + α) |> fun h ↦ by
        convert h.comp tendsto_natCast_atTop_atTop using 1; funext n; congr 1; ring)
    have h2w_lim := (tendsto_add_one_pow_div_two_pow 3).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [eventually_ge_atTop 16, hq0_lim.eventually (gt_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 2)), h2w_lim] with n hn hq_half h2w3
    intro q qApprox
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hnR _
    have hq_ge : 1 / (n : ℝ) ≤ q := by
      have h1 : (n : ℝ) ^ (-1 : ℝ) ≤ q :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      rwa [Real.rpow_neg_one, ← one_div] at h1
    have h2w_ge : (2 : ℝ) ^ n ≤ ((2 ^ wP n : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (by dsimp only [wP]; omega : n ≤ wP n)
    have h1w_le : 1 / ((2 ^ wP n : ℕ) : ℝ) ≤ 1 / (4 * ((n : ℝ) + 1) ^ 3) := by
      have h1 : 4 * ((n : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ n := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp h2w3
        linarith
      exact one_div_le_one_div_of_le (by positivity) (h1.trans h2w_ge)
    have hn_le_cube : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
      calc (n : ℝ) ≤ ((n : ℝ) + 1) ^ 1 := by rw [pow_one]; linarith
        _ ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
    have h1w_q : 1 / ((2 ^ wP n : ℕ) : ℝ) ≤ q / 2 := by
      have : 1 / (4 * ((n : ℝ) + 1) ^ 3) ≤ 1 / (2 * (n : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hn_le_cube, hnR])
      linarith [show 1 / (2 * (n : ℝ)) = (1 / (n : ℝ)) / 2 by ring]
    have hnq_small : (n : ℝ) * ((1 / ((2 ^ wP n : ℕ) : ℝ)) / q) ≤ 1 / 2 := by
      have h1 : (1 / ((2 ^ wP n : ℕ) : ℝ)) / q ≤ (1 / (4 * ((n : ℝ) + 1) ^ 3)) / (1 / (n : ℝ)) :=
        div_le_div₀ (by positivity) h1w_le (by positivity) hq_ge
      have h2 : (n : ℝ) * ((1 / (4 * ((n : ℝ) + 1) ^ 3)) / (1 / (n : ℝ))) ≤ 1 / 2 := by
        have hrew : (n : ℝ) * ((1 / (4 * ((n : ℝ) + 1) ^ 3)) / (1 / (n : ℝ))) =
            (n : ℝ) ^ 2 / (4 * ((n : ℝ) + 1) ^ 3) := by field_simp [hnR.ne']
        have hsq_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
          calc (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hnR.le (by linarith) 2
            _ ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
        rw [hrew, div_le_iff₀ (by positivity)]
        linarith only [hsq_le, sq_nonneg (n : ℝ)]
      exact (mul_le_mul_of_nonneg_left h1 hnR.le).trans h2
    have hclose : |qApprox - q| ≤ 1 / ((2 ^ wP n : ℕ) : ℝ) := by
      have herr := hqNum_err n (wP n)
      dsimp only at herr
      rw [hq_eq_rpow] at herr
      have h2w_cast : ((2 ^ wP n : ℕ) : ℝ) = (2 : ℝ) ^ wP n := by push_cast; rfl
      rw [h2w_cast]
      by_cases hle : qNum n (wP n) ≤ 2 ^ wP n
      · dsimp only [qApprox]; rw [Nat.min_eq_right hle, h2w_cast]; exact herr
      · dsimp only [qApprox]; rw [Nat.min_eq_left (le_of_not_ge hle),
          div_self (by positivity : ((2 ^ wP n : ℕ) : ℝ) ≠ 0)]
        have hgt : (1 : ℝ) < (qNum n (wP n) : ℝ) / (2 : ℝ) ^ wP n := by
          rw [one_lt_div (by positivity)]; exact_mod_cast lt_of_not_ge hle
        rw [abs_of_pos (by linarith)]
        have hhi := (abs_le.mp herr).2
        linarith
    have hq_lo : q / 2 ≤ qApprox := by linarith [(abs_le.mp hclose).1]
    have hq_hi : qApprox ≤ 2 * q := by linarith [(abs_le.mp hclose).2]
    exact ⟨hq_half.le, h1w_q, hnq_small, hclose, hq_lo, hq_hi⟩
  -- Master event bundling `hadv4`, `δ_eff ≤ ε₁`, and all error decays.
  have hmaster : ∀ᶠ n : ℕ in atTop,
      let q : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ) - α)
      let qApprox : ℝ := ((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ)
      let q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d'
      let errC : ℝ := (3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)
      let β : ℝ := 1 / ((n + 1 : ℝ) ^ E_β)
      ∃ (hq0 : 0 ≤ qApprox) (hq1 : qApprox ≤ 1),
        let P_approx := plantedClique n qApprox hq0 hq1
        let P_exact := plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))
        let ε₁ := familyAdv P_approx (erdosRenyi n) (lowDegreeGraphs n d' : Set (GraphBits n → ℝ))
        (Pstar n).support ⊆ P_exact.support ∧
        relDensityLInf (Pstar n) P_exact ≤
          ((1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1)) *
            (1 + 2 * (n : ℝ) * ((1 / ((2 ^ wP n : ℕ) : ℝ)) / q)) ∧
        familyAdv (Pstar n) (erdosRenyi n) (lowDegreeGraphs n d' : Set (GraphBits n → ℝ)) ≤
          1 / (D_eff n : ℝ) + 2 * q_tr * errC + β * q_tr ∧
        ε₁ ≤ Real.sqrt ((8 + 4 * ∑ v ∈ Icc 3 (2 * d'), ((2 ^ (v.choose 2) : ℕ) : ℝ)) *
          (n : ℝ) ^ (-(2 * α))) := by
    let C4 : ℝ := 8 + 4 * ∑ v ∈ Icc 3 (2 * (4 * d')), ((2 ^ (v.choose 2) : ℕ) : ℝ)
    have h4_small : ∀ᶠ n : ℕ in atTop, C4 * (n : ℝ) ^ (-(2 * α)) ≤ (1 / (8 * c)) ^ 2 := by
      have h0 : Tendsto (fun n : ℕ ↦ C4 * (n : ℝ) ^ (-(2 * α))) atTop (nhds 0) := by
        simpa using hpow2α_0.const_mul C4
      exact (h0.eventually (gt_mem_nhds (by positivity : 0 < (1 / (8 * c)) ^ 2))).mono
        fun _ h ↦ h.le
    have h4a_le1 : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ (-(2 * α)) ≤ 1 := by
      have h0 : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(2 * α))) atTop (nhds 0) := by
        simpa using hpow2α_0.const_mul (4 : ℝ)
      exact (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    have hδ_le_ε : ∀ᶠ n : ℕ in atTop,
        1 / (((n : ℝ) + 1) ^ 2) ≤ (n : ℝ) ^ (-(2 * α)) / 16 := by
      have hexp : 0 < 2 - 2 * α := by linarith
      have h0 : Tendsto (fun n : ℕ ↦ 16 * (n : ℝ) ^ (-(2 - 2 * α))) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul
          (16 : ℝ)
      filter_upwards [eventually_ge_atTop 2,
        h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with n hn hlt
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : 1 / (((n : ℝ) + 1) ^ 2) ≤ 1 / (n : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2 : 1 / (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(2 * α)) / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hrew : (n : ℝ) ^ (-(2 - 2 * α)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnR]; congr 1; push_cast; ring
        have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hnR.le (-(2 * α)))
        have h3 : 16 * (n : ℝ) ^ (-(2 - 2 * α)) = 16 / (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * α) := by
          rw [show -(2 - 2 * α) = -2 + 2 * α by ring, Real.rpow_add hnR,
            show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnR.le,
            Real.rpow_natCast]; ring
        have h4 : (16 / (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * α)) * (n : ℝ) ^ (-(2 * α)) =
            16 / (n : ℝ) ^ 2 := by
          rw [mul_assoc, ← Real.rpow_add hnR, add_neg_cancel, Real.rpow_zero, mul_one]
        rw [h3, h4] at hmul
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mp hmul
        linarith
      exact h1.trans h2
    filter_upwards [eventually_ge_atTop 16, hq_ev, hbudget, h4_small, h4a_le1, hδ_le_ε]
      with n hn hq hbud h4s h4a hδε
    rcases hq with ⟨hq_half, h1w_q, hnq_small, hclose, hq_lo, hq_hi⟩
    set q : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ) - α)
    set qApprox : ℝ := ((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hnR _
    have hq0 : 0 ≤ qApprox := by positivity
    have hq1 : qApprox ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ wP n : ℕ) : ℝ))]
      exact_mod_cast min_le_left _ _
    have hP_exact_eq : plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) =
        plantedClique n q hq_pos.le (by linarith) := by
      have hk_le : (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_one _)
      rw [plantedCliqueK_eq (by omega) (by positivity) hk_le]
      have hdiv : (n : ℝ) ^ ((1 : ℝ) / 2 - α) / (n : ℝ) = q := by
        dsimp only [q]; rw [← Real.rpow_sub_one hnR.ne']; congr 1; ring
      simp_rw [hdiv]
    have hadv4 : familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
        (pointwisePow (lowDegreeGraphs n d') 4 : Set (GraphBits n → ℝ)) ≤ 1 / (8 * c) := by
      have hmono := familyAdv_mono_submodule (P := plantedClique n qApprox hq0 hq1)
        (N := erdosRenyi n) (fun _ _ ↦ by simp [erdosRenyi_eq_uniform])
          (pointwisePow_lowDegreeGraphs_le n d')
      refine hmono.trans ?_
      have hsq := (familyAdv_plantedClique_sq_le_of_q_le (by omega) (by omega : 1 ≤ 4 * d')
        hq0 hq1 hq_hi h4a).trans h4s
      exact le_of_sq_le_sq hsq (by positivity)
    have hcoin_small : 1 / ((2 ^ wCoin n : ℕ) : ℝ) ≤ 1 / 8 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (8 : ℕ) ≤ 2 ^ wCoin n :=
        (show 8 = 2 ^ 3 by norm_num) ▸
          Nat.pow_le_pow_right (by decide) (by dsimp only [wCoin]; omega)
      exact_mod_cast this
    obtain ⟨P_alg_sup, _, hP_snd, _, hmain⟩ :=
      eval_pptHardcoreSampler_props d' qNum wP D_eff T S M_η wCoin K_rej n
        (hD_eff_pos n) (pow_pos (Nat.succ_pos n) E_T) (pow_pos (Nat.succ_pos n) E_S)
        (pow_pos (Nat.succ_pos n) E_M) hc1 (bonami_l8_l4_lowDegreeGraphs n d')
        rfl hq0 hq1 hadv4 (β := 1 / ((n + 1 : ℝ) ^ E_β)) (by positivity) hcoin_small hbud
    have hPstar_eq : Pstar n = P_alg_sup.map Prod.snd := hPstar_unique n hP_snd
    -- Verify `δ_eff ≤ ε₁`.
    have hδ_le_ε₁ : 1 / (D_eff n : ℝ) ≤
        familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
          (lowDegreeGraphs n d' : Set (GraphBits n → ℝ)) :=
      inv_le_familyAdv_plantedClique_of_approx hn hd'1 hq0 hq1 hq_lo (le_max_right _ _) hδε
    obtain ⟨_, hdens_approx, hadv_approx⟩ := hmain hδ_le_ε₁
    have hdens_q : relDensityLInf (plantedClique n qApprox hq0 hq1) (plantedClique n q hq_pos.le
        (by linarith only [hq_half])) ≤ 1 + 2 * (n : ℝ) * ((1 / ((2 ^ wP n : ℕ) : ℝ)) / q) := by
      have hmin : min q (1 - q) = q := min_eq_left (by linarith only [hq_half])
      have h1 := relDensityLInf_plantedClique_approx_le n hq_pos
        (by linarith only [hq_half] : q < 1) hq0 hq1 hclose (by rwa [hmin])
      rwa [hmin] at h1
    have hsupp_exact : (Pstar n).support ⊆ (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 -
      α))).support :=
      fun G _ ↦ by
        rw [hP_exact_eq]
        exact (PMF.mem_support_iff _ G).mpr
          (plantedClique_apply_ne_zero hq_pos.le (by linarith only [hq_half]) G)
    have hsupp_approx : (Pstar n).support ⊆ (plantedClique n qApprox hq0 hq1).support := by
      have hqA_lt1 : qApprox < 1 := by
        have hhi := (abs_le.mp hclose).2
        linarith only [hhi, h1w_q, hq_half]
      intro G _
      exact (PMF.mem_support_iff _ G).mpr (plantedClique_apply_ne_zero hq0 hqA_lt1 G)
    have hsupp_q : (plantedClique n qApprox hq0 hq1).support ⊆
        (plantedClique n q hq_pos.le (by linarith only [hq_half])).support := fun G _ ↦
      (PMF.mem_support_iff _ G).mpr
        (plantedClique_apply_ne_zero hq_pos.le (by linarith only [hq_half]) G)
    have hdens_total : relDensityLInf (Pstar n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) ≤
        ((1 + 14 * c * familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
          (lowDegreeGraphs n d' : Set (GraphBits n → ℝ))) +
          2 * ((3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)) +
          1 / ((n + 1 : ℝ) ^ E_β) * ((K_rej n : ℝ) + 1)) *
        (1 + 2 * (n : ℝ) * ((1 / ((2 ^ wP n : ℕ) : ℝ)) / q)) := by
      rw [hP_exact_eq]
      refine (relDensityLInf_trans_le _ _ _ hsupp_approx hsupp_q).trans ?_
      rw [hPstar_eq]
      exact mul_le_mul hdens_approx hdens_q (lInfNorm_nonneg _) (by
        have : 0 ≤ familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
            (lowDegreeGraphs n d' : Set (GraphBits n → ℝ)) :=
          le_trans (by positivity) hδ_le_ε₁
        positivity)
    have hε₁_bd : familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
          (lowDegreeGraphs n d' : Set (GraphBits n → ℝ)) ≤
        Real.sqrt ((8 + 4 * ∑ v ∈ Icc 3 (2 * d'), ((2 ^ (v.choose 2) : ℕ) : ℝ)) *
          (n : ℝ) ^ (-(2 * α))) :=
      Real.le_sqrt_of_sq_le (familyAdv_plantedClique_sq_le_of_q_le (by omega) hd'1 hq0 hq1 hq_hi
        h4a)
    refine ⟨hq0, hq1, hsupp_exact, hdens_total, ?_, hε₁_bd⟩
    rw [hPstar_eq]; exact hadv_approx
  -- Conclude all 5 parts!
  refine ⟨samp, Pstar, hsamp_ppt, hPstar_eval, ?_, ?_, ?_⟩
  · exact hmaster.mono fun _ ⟨_, _, hsupp, _, _, _⟩ ↦ hsupp
  · intro ε hε
    let C₁ : ℝ := 8 + 4 * ∑ v ∈ Icc 3 (2 * d'), ((2 ^ (v.choose 2) : ℕ) : ℝ)
    have hlim_ε₁ : Tendsto (fun n : ℕ ↦ 14 * c * Real.sqrt (C₁ * (n : ℝ) ^ (-(2 * α))))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ C₁ * (n : ℝ) ^ (-(2 * α))) atTop (nhds 0) := by
        simpa using hpow2α_0.const_mul C₁
      have hsq := (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Real.sqrt_zero] at hsq
      simpa using hsq.const_mul (14 * c)
    have hlim_err : Tendsto (fun n : ℕ ↦
        2 * ((3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)) +
          1 / ((n + 1 : ℝ) ^ E_β) * ((K_rej n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_hardcore_err E_β (by dsimp only [E_β]; omega)
    have hlim_qerr : Tendsto (fun n : ℕ ↦
        2 * (n : ℝ) * ((1 / ((2 ^ wP n : ℕ) : ℝ)) / (n : ℝ) ^ (-(1 / 2 : ℝ) - α)))
        atTop (nhds 0) :=
      tendsto_hardcore_qerr hα1
    let ε' : ℝ := min ε 1
    have hε' : 0 < ε' := lt_min hε zero_lt_one
    have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
    have hε'_le : ε' ≤ ε := min_le_left ε 1
    filter_upwards [hmaster,
      hlim_ε₁.eventually (gt_mem_nhds (by positivity : 0 < ε' / 8)),
      hlim_err.eventually (gt_mem_nhds (by positivity : 0 < ε' / 8)),
      hlim_qerr.eventually (gt_mem_nhds (by positivity : 0 < ε' / 4))]
      with n hm h1 h2 h3
    rcases hm with ⟨hq0, hq1, _, hdens, _, hε₁_bd⟩
    have hfac1 : (1 + 14 * c * familyAdv (plantedClique n
          (((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ)) hq0 hq1)
          (erdosRenyi n) (lowDegreeGraphs n d' : Set (GraphBits n → ℝ))) +
        2 * ((3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)) +
        1 / ((n + 1 : ℝ) ^ E_β) * ((K_rej n : ℝ) + 1) ≤ 1 + ε' / 4 := by
      have h14 := mul_le_mul_of_nonneg_left hε₁_bd (by positivity : 0 ≤ 14 * c)
      linarith only [h14, h1, h2]
    have hmul : (1 + ε' / 4) * (1 + ε' / 4) ≤ 1 + ε := by nlinarith only [hε', hε'_le1, hε'_le]
    exact hdens.trans ((mul_le_mul hfac1 (by linarith only [h3]) (by positivity)
      (by positivity)).trans hmul)
  · -- Low-degree advantage `≤ 1 / D_δ n`.
    have herr_lim : ∀ᶠ n : ℕ in atTop,
        let q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d'
        let errC : ℝ := (3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)
        let β : ℝ := 1 / ((n + 1 : ℝ) ^ E_β)
        2 * q_tr * errC + β * q_tr ≤ 1 / (2 * ((n : ℝ) + 1) ^ E_D) :=
      eventually_hardcore_adv_err d' E_D
    filter_upwards [hmaster, hD_eff_le, herr_lim] with n hm hDeff_bd herr
    rcases hm with ⟨_, _, _, _, hadv_d', _⟩
    have hD_le_eff : (2 * D_δ n : ℝ) ≤ (D_eff n : ℝ) := by
      exact_mod_cast (le_max_left (2 * D_δ n) ((n + 1) ^ 2))
    have hD_posR : (0 : ℝ) < (D_δ n : ℝ) := Nat.cast_pos.mpr (hD_pos n)
    have h1 : 1 / (D_eff n : ℝ) ≤ 1 / (2 * (D_δ n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hD_le_eff
    have h2 : 1 / (2 * ((n : ℝ) + 1) ^ E_D) ≤ 1 / (2 * (D_δ n : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hcast : (D_eff n : ℝ) ≤ ((n : ℝ) + 1) ^ E_D := by exact_mod_cast hDeff_bd
      linarith only [hD_le_eff, hcast]
    have hbound_d' : familyAdv (Pstar n) (erdosRenyi n)
        (lowDegreeGraphs n d' : Set (GraphBits n → ℝ)) ≤ 1 / (D_δ n : ℝ) := by
      have hsum : 1 / (2 * (D_δ n : ℝ)) + 1 / (2 * (D_δ n : ℝ)) = 1 / (D_δ n : ℝ) := by ring
      linarith only [hadv_d', herr, h1, h2, hsum]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [familyAdv_lowDegreeGraphs_zero]; exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · have : d' = d := max_eq_left hd_pos
      rwa [← this]

/-- **Moment-Matching Hardcore Distribution (all real $\alpha \in (0, 1/2)$, all $\delta > 0$)**
(`thm:intro-moment-match`, `intro.tex:131-137`): for any real $\alpha \in (0, 1/2)$, any constant
$d \in \mathbb{N}$, and any $\delta : \mathbb{N} \to \mathbb{R}$ with $\delta(n) > 0$, there exists
a sequence of graph distributions $\mathcal{P}^*_n$ supported on $\mathrm{supp}(\mathcal{P}_n)$
with $\|d\mathcal{P}^*_n / d\mathcal{P}_n\|_\infty \le 1 + o_n(1)$ and exact zero degree-$d$
advantage $\mathrm{R}^{(\mathcal{P}^*_n, G(n, 1/2))}[\mathcal{F}_{\le d}] =
  0 \le \delta(n)$. -/
theorem thm_intro_moment_match {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (d : ℕ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ Pstar : (n : ℕ) → PMF (GraphBits n),
      (∀ n, (Pstar n).support ⊆ (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))).support) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        relDensityLInf (Pstar n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) ≤ 1 + ε) ∧
      (∀ᶠ n : ℕ in atTop,
        familyAdv (Pstar n) (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) = 0 ∧
        familyAdv (Pstar n) (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n →
          ℝ)) ≤ δ n) := by
  let c : ℝ := (9 : ℝ) ^ d
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  let P : (n : ℕ) → PMF (GraphBits n) := fun n ↦
    plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))
  have hadv4_ev : ∀ᶠ n : ℕ in atTop,
      familyAdv (P n) (erdosRenyi n)
        (pointwisePow (lowDegreeGraphs n d) 4 : Set (GraphBits n → ℝ)) ≤ 1 / (8 * c) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine Eventually.of_forall fun n ↦ ?_
      have hle : pointwisePow (lowDegreeGraphs n 0) 4 ≤ lowDegreeGraphs n 0 := by
        simpa using pointwisePow_lowDegreeGraphs_le n 0
      exact (familyAdv_mono_submodule (fun _ _ ↦ by simp [erdosRenyi_eq_uniform]) hle).trans
        (by rw [familyAdv_lowDegreeGraphs_zero]; positivity)
    · have hldlr := claim_ldlr_exact hα0 hα1 (d := 4 * d) (by omega)
      have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * α)) / Real.sqrt 2) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < 2 * α)).comp
          tendsto_natCast_atTop_atTop).div_const (Real.sqrt 2)
      filter_upwards [eventually_ge_atTop 2,
        hldlr.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        hpow0.eventually (gt_mem_nhds (by positivity : 0 < 1 / (16 * c)))] with n hn h2 hsmall
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio : ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)) =
          (n : ℝ) ^ (-(2 * α)) / Real.sqrt 2 := by
        have h1 : ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (n : ℝ) = (n : ℝ) ^ (-(2 * α)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnR.le,
            ← Real.rpow_sub_one hnR.ne']
          congr 1; push_cast; ring
        rw [← h1]; ring
      have hden_pos : 0 < ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)) := by
        rw [hratio]; positivity
      have h4 := (div_le_iff₀ hden_pos).mp h2.le
      rw [hratio] at h4
      refine (familyAdv_mono_submodule (fun _ _ ↦ by simp [erdosRenyi_eq_uniform])
        (pointwisePow_lowDegreeGraphs_le n d)).trans ?_
      dsimp only [P]
      have h216 : 2 * (1 / (16 * c)) = 1 / (8 * c) := by ring
      linarith only [h4, hsmall, h216]
  have hex (n : ℕ) : ∃ Q : PMF (GraphBits n),
      Q.support ⊆ (P n).support ∧
      (familyAdv (P n) (erdosRenyi n)
          (pointwisePow (lowDegreeGraphs n d) 4 : Set (GraphBits n → ℝ)) ≤ 1 / (8 * c) →
        relDensityLInf Q (P n) ≤
          1 + 14 * c * familyAdv (P n) (erdosRenyi n)
            (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ∧
        familyAdv Q (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) = 0) := by
    by_cases h4 : familyAdv (P n) (erdosRenyi n)
        (pointwisePow (lowDegreeGraphs n d) 4 : Set (GraphBits n → ℝ)) ≤ 1 / (8 * c)
    · have hq1 : (1 : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) ^ d :=
        one_le_pow₀ (by exact_mod_cast Nat.succ_pos (n ^ 2))
      obtain ⟨Q, hQ_supp, hQ_dens, hQ_adv⟩ := general_2_exact_zero_moment_match
        (P := P n) (N := erdosRenyi n) (fun _ _ ↦ by simp [erdosRenyi_eq_uniform])
        hq1 hc1 (lowDegTractableBasis n d) (bonami_l8_l4_lowDegreeGraphs n d) h4
      exact ⟨Q, hQ_supp, fun _ ↦ ⟨hQ_dens, hQ_adv⟩⟩
    · exact ⟨P n, subset_rfl, fun h ↦ absurd h h4⟩
  choose Pstar hPstar_supp hPstar_props using hex
  refine ⟨Pstar, hPstar_supp, ?_, ?_⟩
  · intro ε hε
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · filter_upwards [hadv4_ev] with n h4
      have h1 := (hPstar_props n h4).1
      rw [familyAdv_lowDegreeGraphs_zero, mul_zero, add_zero] at h1
      linarith
    · have hldlr := claim_ldlr_exact hα0 hα1 hd_pos
      have hpow0 : Tendsto (fun n : ℕ ↦ 28 * c * ((n : ℝ) ^ (-(2 * α)) / Real.sqrt 2))
          atTop (nhds 0) := by
        simpa using (((tendsto_rpow_neg_atTop (by positivity : 0 < 2 * α)).comp
          tendsto_natCast_atTop_atTop).div_const (Real.sqrt 2)).const_mul (28 * c)
      filter_upwards [eventually_ge_atTop 2, hadv4_ev,
        hldlr.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        hpow0.eventually (gt_mem_nhds hε)] with n hn h4 h2 hsmall
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio : ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)) =
          (n : ℝ) ^ (-(2 * α)) / Real.sqrt 2 := by
        have h1 : ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (n : ℝ) = (n : ℝ) ^ (-(2 * α)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnR.le,
            ← Real.rpow_sub_one hnR.ne']
          congr 1; push_cast; ring
        rw [← h1]; ring
      have hden_pos : 0 < ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)) := by
        rw [hratio]; positivity
      have hfam_le := (div_le_iff₀ hden_pos).mp h2.le
      rw [hratio] at hfam_le
      have hdens := (hPstar_props n h4).1
      have h14 := mul_le_mul_of_nonneg_left hfam_le (by positivity : 0 ≤ 14 * c)
      linarith
  · filter_upwards [hadv4_ev] with n h4
    have h0 := (hPstar_props n h4).2
    exact ⟨h0, by rw [h0]; exact (hδ n).le⟩

end MomentMatching

end Papers.arxiv_2505_01990
