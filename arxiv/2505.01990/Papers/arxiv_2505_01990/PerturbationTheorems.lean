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
public import Papers.arxiv_2505_01990.VertexResampling
public import Papers.arxiv_2505_01990.PPTBasics
public import Papers.arxiv_2505_01990.Applications
public import Papers.arxiv_2505_01990.EdgeCountOptimality

import Papers.arxiv_2505_01990.Reduction
import Papers.arxiv_2505_01990.Hardcore
import Papers.arxiv_2505_01990.Anticoncentration
import Papers.arxiv_2505_01990.PPTAmplify
import Papers.arxiv_2505_01990.PPTReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation Hardness and Optimal Distinguishers for Planted Clique

This module proves the central computational hardness theorems of Section 1 and Section 6 of
Nagda–Raghavendra (`intro.tex:28-31, 85-94, 109-113`, `applications.tex:8-70`) unconditionally
under the `PlantedCliqueConjecture` and standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

## Main results

* `thm_perturbation_full_of_polyTimeApproximable`: exact sharp `O(n^{-(β-α)d'})` bound of
  `thm:perturbation-full` (`applications.tex:8-13`) whenever $n \mapsto n^{\alpha-\beta}$ is
  `PolyTimeApproximable` (including all rational $0 < \alpha < \beta < 1/2$).
* `thm_perturbation_full`: full perturbation bound for **all real** $0 < \alpha < \beta < 1/2$
  via semigroup factoring $M^{\mathrm{sym}}_p = M^{\mathrm{sym}}_{p_1} \cdot M^{\mathrm{sym}}_{p_2}$
  with rational $p_1 = n^{-a/b}$, giving both the $O(n^{-r d'})$ bound for every $r < \beta -
  \alpha$
  and the exact simplified bound $O(n^{-(\beta-\alpha)\sqrt{d}})$.
* `thm_perturbation`: `intro.tex:109-113` simplified perturbation theorem.
* `cor_ldlr_value`: `intro.tex:91-94`, `applications.tex:44-70`, optimal advantage bound
  $\mathrm{Adv}^{(G(n,1/2,k), G(n,1/2))}(A) \le (1 + o_n(1)) \frac{k^2}{\sqrt{\pi}\, n}$.
* `thm_main_1`: `intro.tex:85-88`, low-degree optimality
  $\mathrm{Adv}^{(P, N)}(A) \le (1 + o_n(1)) \mathrm{R}^{(P, N)}[\mathcal{F}_{\le d}]$.
* `thm_hirahara`: `intro.tex:28-31`, Hirahara–Shimizu bound $O(n^\gamma k^2 / n)$.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Clamped Retention Chain, Full Support, and Rational Approximation Helpers -/

section Helpers

/-- Clamped retention probability `max 0 (min 1 (n ^ (α - β))) ∈ [0, 1]`, equal to `n ^ (α - β)`
for all `n ≥ 1` whenever `α < β`. -/
@[expose] noncomputable def clampedRetention (α β : ℝ) (n : ℕ) : ℝ :=
  max 0 (min 1 ((n : ℝ) ^ (α - β)))

/-- `clampedRetention α β n ∈ [0, 1]`. -/
theorem clampedRetention_bounds (α β : ℝ) (n : ℕ) :
    0 ≤ clampedRetention α β n ∧ clampedRetention α β n ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- For `n ≥ 1` and `α < β`, `clampedRetention α β n = (n : ℝ) ^ (α - β)`. -/
theorem clampedRetention_eq {α β : ℝ} (hαβ : α < β) {n : ℕ} (hn : 1 ≤ n) :
    clampedRetention α β n = (n : ℝ) ^ (α - β) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) ^ (α - β) := Real.rpow_nonneg (by linarith) _
  have h1 : (n : ℝ) ^ (α - β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  simp [clampedRetention, min_eq_right h1, max_eq_right h0]

/-- Shorthand for the permuted vertex-resampling Markov chain with retention `n ^ (α - β)`
(`applications.tex:9`). -/
@[expose] noncomputable def permutedNoiseChain (α β : ℝ) (n : ℕ) : MarkovChain (GraphBits n) :=
  permutedVertexResample n (clampedRetention α β n)
    (clampedRetention_bounds α β n).1 (clampedRetention_bounds α β n).2

/-- Characterization of `permutedNoiseChain` as `permutedVertexResample` at `clampedRetention`. -/
theorem permutedNoiseChain_eq (α β : ℝ) (n : ℕ) :
    permutedNoiseChain α β n =
      permutedVertexResample n (clampedRetention α β n)
        (clampedRetention_bounds α β n).1 (clampedRetention_bounds α β n).2 :=
  rfl

/-- Every graph `G : GraphBits n` has strictly positive probability under `plantedClique n q`
whenever `0 ≤ q < 1`. -/
theorem plantedClique_apply_ne_zero {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (G : GraphBits n) :
    plantedClique n q hq0 hq1.le G ≠ 0 := by
  rw [plantedClique_eq_bind, PMF.bind_apply]
  intro hzero
  have hall := tsum_eq_zero_iff.mp hzero
  have hx0 := hall (fun _ : Fin n ↦ false)
  have hbw_pos : 0 < Cslib.BitString.bernoulliWeight q (fun _ : Fin n ↦ false) := by
    rw [Cslib.BitString.bernoulliWeight]
    exact prod_pos fun _ _ ↦ by simp; linarith
  have hber_ne : bernoulliPi n q hq0 hq1.le (fun _ : Fin n ↦ false) ≠ 0 := by
    change ENNReal.ofReal (Cslib.BitString.bernoulliWeight q (fun _ : Fin n ↦ false)) ≠ 0
    exact (ENNReal.ofReal_pos.mpr hbw_pos).ne'
  have hmap_ne : ((erdosRenyi n).map (plantClique (fun _ : Fin n ↦ false))) G ≠ 0 := by
    rw [PMF.map_apply]
    intro hm0
    have hG := tsum_eq_zero_iff.mp hm0 G
    have hpc : plantClique (fun _ : Fin n ↦ false) G = G := by
      funext e; simp [plantClique_eq_or]
    simp only [hpc, ↓reduceIte] at hG
    exact (by simp [erdosRenyi_eq_uniform] : erdosRenyi n G ≠ 0) hG
  exact mul_ne_zero hber_ne hmap_ne hx0

/-- Between any two real numbers `0 ≤ x < y`, there exists a positive rational `a / b` with
`x < a / b < y`. -/
theorem exists_rat_div_between {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x < (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) < y := by
  let b : ℕ := Nat.ceil (2 / (y - x)) + 1
  have hb : 0 < b := Nat.succ_pos _
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hb_gt : 2 / (y - x) < (b : ℝ) := by
    have h1 : 2 / (y - x) ≤ (Nat.ceil (2 / (y - x)) : ℝ) := Nat.le_ceil _
    have h2 : (b : ℝ) = (Nat.ceil (2 / (y - x)) : ℝ) + 1 := by push_cast [b]; ring
    linarith
  have hgap : 2 < (b : ℝ) * (y - x) := by
    have := mul_lt_mul_of_pos_right hb_gt (sub_pos.mpr hxy)
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'] at this
  let a : ℕ := Nat.floor (x * (b : ℝ)) + 1
  have ha : 0 < a := Nat.succ_pos _
  have hlo : x * (b : ℝ) < (a : ℝ) := by
    have := Nat.lt_floor_add_one (x * (b : ℝ))
    push_cast [a]; linarith
  have hhi : (a : ℝ) ≤ x * (b : ℝ) + 1 := by
    have := Nat.floor_le (mul_nonneg hx hbR.le)
    push_cast [a]; linarith
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · rwa [lt_div_iff₀ hbR]
  · rw [div_lt_iff₀ hbR]; linarith

/-- Variance of the degree-`d` projection of any test expectation is at most `1`. -/
theorem sqrt_var_proj_le_one (n d : ℕ) (A : GraphBits n → PMF Bool) :
    Real.sqrt (varPMF (erdosRenyi n)
        (projOntoBasis (erdosRenyi n) (lowDegTractableBasis n d).basis (testExpectation A))) ≤
          1 := by
  let N := erdosRenyi n
  let hV := lowDegTractableBasis n d
  let g := projOntoBasis N hV.basis (testExpectation A)
  have hvar_le : varPMF N g ≤ l2NormPMF N g ^ 2 := by
    rw [varPMF_eq_expectPMF, l2NormPMF_sq]
    have hpt (G : GraphBits n) :
        (g G - expectPMF N g) ^ 2 = g G ^ 2 - 2 * expectPMF N g * g G + expectPMF N g ^ 2 := by
      ring
    simp_rw [hpt, expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const]
    nlinarith [sq_nonneg (expectPMF N g)]
  have hproj_le : l2NormPMF N g ≤ 1 := by
    refine (l2NormPMF_projOntoBasis_le hV.orthonormal (testExpectation A)).trans ?_
    refine (l2NormPMF_le_lInfNorm N _).trans ?_
    exact (lInfNorm_le_iff zero_le_one).mpr (abs_testExpectation_le_one A)
  refine Real.sqrt_le_one.mpr (hvar_le.trans ?_)
  have hsq : l2NormPMF N g ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (l2NormPMF_nonneg N g) hproj_le 2
  linarith

/-- Monotonicity of `eigenspaceAbsGt M ε` in `ε`: larger threshold gives a smaller eigenspace. -/
theorem eigenspaceAbsGt_antitone {Ω : Type*} [Fintype Ω] (M : MarkovChain Ω)
    {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) : eigenspaceAbsGt M ε₂ ≤ eigenspaceAbsGt M ε₁ := by
  rw [eigenspaceAbsGt_eq_span, eigenspaceAbsGt_eq_span, Submodule.span_le]
  rintro f ⟨μ, hμ, hf⟩
  exact Submodule.subset_span ⟨μ, lt_of_le_of_lt hle hμ, hf⟩

/-- Exponential growth dominates polynomial growth: `(n + 1) ^ E / 2 ^ n → 0`. -/
private theorem tendsto_add_one_pow_div_two_pow (E : ℕ) :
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

end Helpers

/-! ### Central Perturbation Theorem (`thm:perturbation-full`, `thm:perturbation`) -/

section PerturbationTheorems

/-- Per-`n` reduction transfer step for `thm_perturbation_full_of_polyTimeApproximable`:
if a distinguisher `A` violates the perturbation bound at `n`, then `pptReductionTest` achieves
constant advantage `≥ 1 / M_γ` between `plantedCliqueK n (n ^ (1/2 - α))` and `erdosRenyi n`. -/
private theorem reduction_step_of_bad_n
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1 / 2)
    (d : ℕ) {n : ℕ} (hn2 : 2 ≤ n) (P' : PMF (GraphBits n)) (A : Cslib.Crypto.Distinguisher)
    (num : ℕ → ℕ → ℕ)
    (hnum_err : ∀ n w : ℕ, |(num n w : ℝ) / (2 : ℝ) ^ w - (n : ℝ) ^ (α - β)| ≤ 1 / (2 : ℝ) ^ w)
    {M_γ : ℕ} (hM_γ_pos : 0 < M_γ)
    (wFn kFn : ℕ → ℕ)
    (hγ_le_γ₀ : (1 : ℝ) / (M_γ : ℝ) ≤
      antiConst ^ ((minVerticesForEdges d + Nat.ceil (3 * (d : ℝ) / (β - α)) + 1) ^ 2))
    (hp_small : 100 * ((n : ℝ) ^ (α - β)) ^
        (2 * (minVerticesForEdges d + Nat.ceil (3 * (d : ℝ) / (β - α)) + 1)) ≤
      antiConst ^ ((minVerticesForEdges d + Nat.ceil (3 * (d : ℝ) / (β - α)) + 1) ^ 2))
    (hq_ge : ((8 * (minVerticesForEdges d + Nat.ceil (3 * (d : ℝ) / (β - α)) + 1) : ℕ) : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 - α))
    (hq_le : (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) / 2)
    (hprec : 2 / ((2 ^ wFn n : ℕ) : ℝ) ≤ (n : ℝ) ^ (α - β))
    (htv : (kFn n : ℝ) * (((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wFn n : ℕ) : ℝ)) ≤
      (1 / (M_γ : ℝ)) / 8)
    (hkFn_eq : kFn n = 36 * (n + 1) ^
      (12 * d + Nat.ceil (2 * (β - α) * (minVerticesForEdges d : ℝ)) + 10))
    (hbad : ¬(let P := plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))
      let Pstar := markovPushforward (permutedNoiseChain α β n) P'
      algAdv Pstar (erdosRenyi n) (runDistinguisher A n) ≤
        Real.sqrt (varPMF (erdosRenyi n)
          (projOntoBasis (erdosRenyi n) (lowDegTractableBasis n d).basis
            (testExpectation (runDistinguisher A n)))) *
          familyAdv Pstar (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) +
        (400 * (M_γ : ℝ) * (2 : ℝ) ^ minVerticesForEdges d) *
          (n : ℝ) ^ (-((β - α) * (minVerticesForEdges d : ℝ))) * relDensityLInf P' P)) :
    (1 : ℝ) / (M_γ : ℝ) ≤
      algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (runDistinguisher
          (pptReductionTest d A num wFn kFn kFn
            (fun m ↦ 20 * M_γ * (num m (wFn m) + 1) ^ minVerticesForEdges d)
            (fun m ↦ 2 ^ (wFn m * minVerticesForEdges d))) n) := by
  let d' := minVerticesForEdges d
  let D : ℕ := d' + Nat.ceil (3 * (d : ℝ) / (β - α)) + 1
  let γ₀ : ℝ := antiConst ^ (D ^ 2)
  let γ : ℝ := 1 / (M_γ : ℝ)
  let C : ℝ := 400 * (M_γ : ℝ) * (2 : ℝ) ^ d'
  let E_k : ℕ := 12 * d + Nat.ceil (2 * (β - α) * (d' : ℝ)) + 10
  let thrNum : ℕ → ℕ := fun m ↦ 20 * M_γ * (num m (wFn m) + 1) ^ d'
  let thrDen : ℕ → ℕ := fun m ↦ 2 ^ (wFn m * d')
  let B := pptReductionTest d A num wFn kFn kFn thrNum thrDen
  have hγ_pos : 0 < γ := by positivity
  have hγ₀_le1 : γ₀ ≤ 1 := pow_le_one₀ antiConst_pos.le (by linarith [antiConst_le_half])
  have hγ_le1 : γ ≤ 1 := hγ_le_γ₀.trans hγ₀_le1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set p : ℝ := (n : ℝ) ^ (α - β)
  have hp0 : 0 < p := Real.rpow_pos_of_pos hnR _
  have hp1 : p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < n))
    (by linarith)
  set q_pc : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 - α) / (n : ℝ)
  have hq0 : 0 < q_pc := div_pos (Real.rpow_pos_of_pos hnR _) hnR
  have hq_half : q_pc ≤ 1 / 2 := (div_le_iff₀ hnR).mpr (by linarith)
  have hq1 : q_pc < 1 := by linarith
  have hPC_eq : plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) =
      plantedClique n q_pc hq0.le hq1.le :=
    plantedCliqueK_eq (by omega) (Real.rpow_nonneg hnR.le _) (by linarith)
  have hM_eq : permutedNoiseChain α β n = permutedVertexResample n p hp0.le hp1.le := by
    unfold permutedNoiseChain
    have hcl : clampedRetention α β n = p := clampedRetention_eq hαβ (by omega : 1 ≤ n)
    simp_rw [hcl]
  set p_hi : ℝ := ((num n (wFn n) + 1 : ℕ) : ℝ) / ((2 ^ wFn n : ℕ) : ℝ)
  have hp_lo : p ≤ p_hi := by
    have herr : -(1 / (2 : ℝ) ^ wFn n) ≤ (num n (wFn n) : ℝ) / (2 : ℝ) ^ wFn n - p :=
      (abs_le.mp (hnum_err n (wFn n))).1
    have hcast : p_hi = (num n (wFn n) : ℝ) / (2 : ℝ) ^ wFn n + 1 / (2 : ℝ) ^ wFn n := by
      dsimp only [p_hi]; push_cast; rw [add_div]
    linarith only [herr, hcast]
  have hp_hi_le : p_hi ≤ 2 * p := by
    have herr : (num n (wFn n) : ℝ) / (2 : ℝ) ^ wFn n - p ≤ 1 / (2 : ℝ) ^ wFn n :=
      (abs_le.mp (hnum_err n (wFn n))).2
    have hcast : p_hi = (num n (wFn n) : ℝ) / (2 : ℝ) ^ wFn n + 1 / (2 : ℝ) ^ wFn n := by
      dsimp only [p_hi]; push_cast; rw [add_div]
    have h2w : 2 / (2 : ℝ) ^ wFn n ≤ p := by simpa using hprec
    have h2div : 1 / (2 : ℝ) ^ wFn n + 1 / (2 : ℝ) ^ wFn n = 2 / (2 : ℝ) ^ wFn n := by ring
    linarith only [herr, hcast, h2w, h2div]
  set ε_rat : ℝ := p_hi ^ d'
  have hε_pos : 0 < ε_rat := pow_pos (lt_of_lt_of_le hp0 hp_lo) d'
  have hε_ge_pd' : p ^ d' ≤ ε_rat := pow_le_pow_left₀ hp0.le hp_lo d'
  have hε_le : ε_rat ≤ (2 : ℝ) ^ d' * p ^ d' := by
    calc p_hi ^ d' ≤ (2 * p) ^ d' := pow_le_pow_left₀ (lt_of_lt_of_le hp0 hp_lo).le hp_hi_le d'
      _ = (2 : ℝ) ^ d' * p ^ d' := mul_pow 2 p d'
  have hthr_eq : (thrNum n : ℝ) / (thrDen n : ℝ) = 400 * γ⁻¹ * ε_rat / 20 := by
    have hden_eq : (thrDen n : ℝ) = ((2 ^ wFn n : ℕ) : ℝ) ^ d' := by
      dsimp only [thrDen]; push_cast; rw [pow_mul]
    have hnum_eq : (thrNum n : ℝ) = 20 * (M_γ : ℝ) * ((num n (wFn n) + 1 : ℕ) : ℝ) ^ d' := by
      dsimp only [thrNum]; push_cast; ring
    rw [hnum_eq, hden_eq, show γ⁻¹ = (M_γ : ℝ) by simp [γ],
      show ε_rat = ((num n (wFn n) + 1 : ℕ) : ℝ) ^ d' / ((2 ^ wFn n : ℕ) : ℝ) ^ d' by
        simp [ε_rat, p_hi, div_pow]]
    field_simp [(by positivity : (0 : ℝ) < ((2 ^ wFn n : ℕ) : ℝ) ^ d').ne']
    ring
  set q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d
  have hq_tr1 : 1 ≤ q_tr := one_le_pow₀ (by exact_mod_cast Nat.succ_pos (n ^ 2))
  have hspec : eigenspaceAbsGt (permutedVertexResample n p hp0.le hp1.le) ε_rat ≤
      lowDegreeGraphs n d :=
    (eigenspaceAbsGt_antitone _ hε_ge_pd').trans (fact_inclusion n d hp0 hp1)
  have hanti : ∀ g : GraphBits n → ℝ,
      ε_rat / q_tr * l2NormPMF
          (markovPushforward (permutedVertexResample n p hp0.le hp1.le)
            (plantedClique n q_pc hq0.le hq1.le)) g ≤
        l2NormPMF (plantedClique n q_pc hq0.le hq1.le)
          (noiseOp (permutedVertexResample n p hp0.le hp1.le) g) →
      IsAnticoncentrated (plantedClique n q_pc hq0.le hq1.le)
        (noiseOp (permutedVertexResample n p hp0.le hp1.le) g) γ (1 / 10) := by
    intro g hsurv
    have hmin_eq : min q_pc (1 - q_pc) = q_pc := min_eq_left (by linarith)
    have hD_q : ((8 * D : ℕ) : ℝ) ≤ (n : ℝ) * min q_pc (1 - q_pc) := by
      rw [hmin_eq, mul_div_cancel₀ _ hnR.ne']; exact hq_ge
    have hpD_le : p ^ D ≤ ε_rat / q_tr := by
      have hq_le_n3 : q_tr ≤ (n : ℝ) ^ (3 * d) := by
        have h1 : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
          have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          push_cast; nlinarith only [hn2R]
        calc q_tr ≤ ((n : ℝ) ^ 3) ^ d := pow_le_pow_left₀ (by positivity) h1 d
          _ = (n : ℝ) ^ (3 * d) := by rw [← pow_mul]
      have h3d_le : (3 * d : ℝ) ≤ (β - α) * ((D - d' : ℕ) : ℝ) := by
        have hceil : 3 * (d : ℝ) / (β - α) ≤ ((D - d' : ℕ) : ℝ) := by
          have h1 := Nat.le_ceil (3 * (d : ℝ) / (β - α))
          have hsub : D - d' = Nat.ceil (3 * (d : ℝ) / (β - α)) + 1 := by omega
          rw [hsub]; push_cast; linarith only [h1]
        have := mul_le_mul_of_nonneg_left hceil (sub_pos.mpr hαβ).le
        rwa [mul_div_cancel₀ _ (sub_pos.mpr hαβ).ne'] at this
      have hp_tail : p ^ (D - d') ≤ 1 / q_tr := by
        have hpow : p ^ (D - d') = (n : ℝ) ^ (-((β - α) * ((D - d' : ℕ) : ℝ))) := by
          dsimp only [p]
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le]
          congr 1; ring
        have hn3d : (n : ℝ) ^ (-((3 * d : ℕ) : ℝ)) = 1 / (n : ℝ) ^ (3 * d) := by
          rw [Real.rpow_neg hnR.le, Real.rpow_natCast, one_div]
        have hle1 : (n : ℝ) ^ (-((β - α) * ((D - d' : ℕ) : ℝ))) ≤
            (n : ℝ) ^ (-((3 * d : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith only [h3d_le])
        rw [hpow]
        exact hle1.trans (hn3d ▸ one_div_le_one_div_of_le (by positivity) hq_le_n3)
      have hD_split : p ^ D = p ^ d' * p ^ (D - d') := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : d' ≤ D)]
      calc p ^ D = p ^ d' * p ^ (D - d') := hD_split
        _ ≤ ε_rat * (1 / q_tr) := mul_le_mul hε_ge_pd' hp_tail (by positivity) hε_pos.le
        _ = ε_rat / q_tr := by ring
    have hpq_le1 : p * q_pc ≤ 1 := (mul_le_of_le_one_left hq0.le hp1.le).trans hq1.le
    have hsurv_D : p ^ D * l2NormPMF (plantedClique n (p * q_pc) (mul_pos hp0 hq0).le hpq_le1) g ≤
        l2NormPMF (plantedClique n q_pc hq0.le hq1.le)
          (noiseOp (permutedVertexResample n p hp0.le hp1.le) g) := by
      rw [← markovPushforward_permutedVertexResample_plantedClique n hp0.le hp1.le hq0.le hq1.le]
      exact (mul_le_mul_of_nonneg_right hpD_le (l2NormPMF_nonneg _ g)).trans hsurv
    have hp_small' : 100 * p ^ (2 * D) ≤ antiConst ^ (D ^ 2) := hp_small
    have hAC0 := lemma_planted_clique_hyp (d := D) hp0 hp1 hq0 hq1 hD_q hp_small' g hsurv_D
    exact hγ_le_γ₀.trans hAC0
  have hk_ge : 36 * q_tr ^ 6 / ε_rat ^ 2 ≤ (kFn n : ℝ) := by
    have hq6 : q_tr ^ 6 ≤ ((n : ℝ) + 1) ^ (12 * d) := by
      have h1 : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by push_cast; nlinarith only [hnR]
      calc q_tr ^ 6 = ((n ^ 2 + 1 : ℕ) : ℝ) ^ (6 * d) := by
            dsimp only [q_tr]; rw [← pow_mul, mul_comm d 6]
        _ ≤ (((n : ℝ) + 1) ^ 2) ^ (6 * d) := pow_le_pow_left₀ (by positivity) h1 _
        _ = ((n : ℝ) + 1) ^ (12 * d) := by rw [← pow_mul]; ring
    have hε_inv : 1 / ε_rat ^ 2 ≤ ((n : ℝ) + 1) ^ (Nat.ceil (2 * (β - α) * (d' : ℝ))) := by
      have h1 : (n : ℝ) ^ (-(2 * (β - α) * (d' : ℝ))) = (p ^ d') ^ 2 := by
        dsimp only [p]
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le,
          ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le]
        congr 1; push_cast; ring
      have h2 : 1 / ε_rat ^ 2 ≤ 1 / (p ^ d') ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hε_ge_pd' 2)
      have h3 : 1 / (p ^ d') ^ 2 = (n : ℝ) ^ (2 * (β - α) * (d' : ℝ)) := by
        rw [← h1, Real.rpow_neg hnR.le, one_div, inv_inv]
      calc 1 / ε_rat ^ 2 ≤ (n : ℝ) ^ (2 * (β - α) * (d' : ℝ)) := h2.trans_eq h3
        _ ≤ (n : ℝ) ^ ((Nat.ceil (2 * (β - α) * (d' : ℝ)) : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
        _ = (n : ℝ) ^ Nat.ceil (2 * (β - α) * (d' : ℝ)) := Real.rpow_natCast _ _
        _ ≤ ((n : ℝ) + 1) ^ Nat.ceil (2 * (β - α) * (d' : ℝ)) :=
            pow_le_pow_left₀ hnR.le (by linarith) _
    calc 36 * q_tr ^ 6 / ε_rat ^ 2 = 36 * q_tr ^ 6 * (1 / ε_rat ^ 2) := by ring
      _ ≤ 36 * ((n : ℝ) + 1) ^ (12 * d) *
            ((n : ℝ) + 1) ^ Nat.ceil (2 * (β - α) * (d' : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq6 (by norm_num)) hε_inv (by positivity)
            (by positivity)
      _ = 36 * ((n : ℝ) + 1) ^ (12 * d + Nat.ceil (2 * (β - α) * (d' : ℝ))) := by
          rw [mul_assoc, ← pow_add]
      _ ≤ 36 * ((n : ℝ) + 1) ^ E_k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) (by omega : _ ≤ E_k)) (by norm_num)
      _ = (kFn n : ℝ) := by rw [hkFn_eq]; push_cast; ring
  have hk_pos : 0 < kFn n := by
    rw [hkFn_eq]; exact Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos n) E_k)
  have hC_l1 (G : GraphBits n) :
      expectPMF (reductionSamplePMF (permutedVertexResample n p hp0.le hp1.le) (erdosRenyi n)
          (runDistinguisher A n) (kFn n) (kFn n) G)
        (fun zy ↦ |approxHighDegreeVal (lowDegTractableBasis n d).basis zy.1 zy.2 -
          noiseOp (permutedVertexResample n p hp0.le hp1.le)
            (fun y ↦ testExpectation (runDistinguisher A n) y -
              projOntoBasis (erdosRenyi n) (lowDegTractableBasis n d).basis
                (testExpectation (runDistinguisher A n)) y) G|) ≤ ε_rat := by
    refine (approxHighDegree_l1_error (M := permutedVertexResample n p hp0.le hp1.le)
      hq_tr1 (lowDegTractableBasis n d) (runDistinguisher A n) hk_pos hk_pos G).trans ?_
    have hsqrt : 6 * q_tr ^ 3 / ε_rat ≤ Real.sqrt (kFn n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * q_tr ^ 3 / ε_rat)]
      refine Real.sqrt_le_sqrt ?_
      have hsq : (6 * q_tr ^ 3 / ε_rat) ^ 2 = 36 * q_tr ^ 6 / ε_rat ^ 2 := by ring
      linarith only [hsq, hk_ge]
    have hinv : q_tr ^ 3 / Real.sqrt (kFn n : ℝ) ≤ ε_rat / 6 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos))
        (by norm_num : (0 : ℝ) < 6)]
      have hmul := (div_le_iff₀ hε_pos).mp hsqrt
      linarith only [hmul]
    rw [mul_div_assoc, mul_div_assoc]
    linarith only [hinv, hε_pos]
  have hA_cond :
      Real.sqrt (varPMF (erdosRenyi n)
        (projOntoBasis (erdosRenyi n) (lowDegTractableBasis n d).basis
          (testExpectation (runDistinguisher A n)))) *
        familyAdv (markovPushforward (permutedVertexResample n p hp0.le hp1.le) P')
          (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) +
        (400 * γ⁻¹ * ε_rat) * relDensityLInf P' (plantedClique n q_pc hq0.le hq1.le) ≤
      algAdv (markovPushforward (permutedVertexResample n p hp0.le hp1.le) P')
        (erdosRenyi n) (runDistinguisher A n) := by
    have hbad_lt :
        Real.sqrt (varPMF (erdosRenyi n)
          (projOntoBasis (erdosRenyi n) (lowDegTractableBasis n d).basis
            (testExpectation (runDistinguisher A n)))) *
          familyAdv (markovPushforward (permutedVertexResample n p hp0.le hp1.le) P')
            (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) +
          C * (n : ℝ) ^ (-((β - α) * (d' : ℝ))) *
            relDensityLInf P' (plantedClique n q_pc hq0.le hq1.le) <
        algAdv (markovPushforward (permutedVertexResample n p hp0.le hp1.le) P')
          (erdosRenyi n) (runDistinguisher A n) := by
      simpa only [hPC_eq, hM_eq, d', C] using lt_of_not_ge hbad
    have hpd'_eq : p ^ d' = (n : ℝ) ^ (-((β - α) * (d' : ℝ))) := by
      dsimp only [p]
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le]
      congr 1; ring
    have herr_le : 400 * γ⁻¹ * ε_rat ≤ C * (n : ℝ) ^ (-((β - α) * (d' : ℝ))) := by
      rw [show γ⁻¹ = (M_γ : ℝ) by simp [γ], ← hpd'_eq]
      dsimp only [C]
      have hmul := mul_le_mul_of_nonneg_left hε_le (by positivity : (0 : ℝ) ≤ 400 * (M_γ : ℝ))
      linarith only [hmul]
    have hdens_nn : 0 ≤ relDensityLInf P' (plantedClique n q_pc hq0.le hq1.le) :=
      lInfNorm_nonneg _
    have := mul_le_mul_of_nonneg_right herr_le hdens_nn
    linarith only [hbad_lt, this]
  have hsupp : P'.support ⊆ (plantedClique n q_pc hq0.le hq1.le).support := fun G _ ↦
    (PMF.mem_support_iff _ G).mpr (plantedClique_apply_ne_zero hq0.le hq1 G)
  have hSem := reductionTest_advantage_ge
    (permutedVertexResample_isReversible n hp0.le hp1.le)
    (fun G ↦ by simp [erdosRenyi_eq_uniform]) hq_tr1 hε_pos hγ_pos hγ_le1
    (lowDegTractableBasis n d) hspec hanti hsupp (runDistinguisher A n) hA_cond hC_l1
  have hnum_min_err :
      |((min (2 ^ wFn n) (num n (wFn n)) : ℕ) : ℝ) / ((2 ^ wFn n : ℕ) : ℝ) - p| ≤
        1 / ((2 ^ wFn n : ℕ) : ℝ) := by
    have h1 := hnum_err n (wFn n)
    by_cases hle : num n (wFn n) ≤ 2 ^ wFn n
    · rw [Nat.min_eq_right hle]; simpa using h1
    · rw [Nat.min_eq_left (le_of_not_ge hle)]
      rw [div_self (by positivity : ((2 ^ wFn n : ℕ) : ℝ) ≠ 0)]
      have hgt : (1 : ℝ) < (num n (wFn n) : ℝ) / (2 : ℝ) ^ wFn n := by
        rw [one_lt_div (by positivity)]
        exact_mod_cast lt_of_not_ge hle
      rw [abs_of_pos (sub_pos.mpr hp1)]
      have hupper := (abs_le.mp h1).2
      have h2w_cast : ((2 ^ wFn n : ℕ) : ℝ) = (2 : ℝ) ^ wFn n := by push_cast; rfl
      rw [h2w_cast]; linarith only [hgt, hupper]
  have hden_pos : 0 < thrDen n := pow_pos (by decide) _
  have hdist_B (G : GraphBits n) :
      dist (runDistinguisher B n G)
        (reductionTest (permutedVertexResample n p hp0.le hp1.le) (erdosRenyi n)
          (lowDegTractableBasis n d).basis (runDistinguisher A n) (kFn n) (kFn n)
          (400 * γ⁻¹ * ε_rat / 20) G) ≤ γ / 8 := by
    rw [← hthr_eq]
    exact (dist_runDistinguisher_pptReductionTest_le d A num wFn kFn kFn thrNum thrDen n
      hp0.le hp1.le hnum_min_err hk_pos hk_pos hden_pos G).trans htv
  have hadv_diff := abs_algAdv_sub_le_of_dist (plantedClique n q_pc hq0.le hq1.le) (erdosRenyi n)
    (runDistinguisher B n)
    (reductionTest (permutedVertexResample n p hp0.le hp1.le) (erdosRenyi n)
      (lowDegTractableBasis n d).basis (runDistinguisher A n) (kFn n) (kFn n)
      (400 * γ⁻¹ * ε_rat / 20)) hdist_B
  rw [hPC_eq]
  have hlow := (abs_le.mp hadv_diff).1
  change γ ≤ algAdv (plantedClique n q_pc hq0.le hq1.le) (erdosRenyi n) (runDistinguisher B n)
  linarith only [hSem, hlow, hγ_pos]

/-- **Central Perturbation Theorem (sharp `d'` exponent under `PolyTimeApproximable`)**
(`thm:perturbation-full`, `applications.tex:8-13`): assuming `PlantedCliqueConjecture`, for any
$0 < \alpha < \beta < 1/2$ such that $n \mapsto n^{\alpha - \beta}$ is `PolyTimeApproximable`
(in particular for all rational $\alpha, \beta$), any constant $d \in \mathbb{N}$, any family of
graph distributions $P'_n$, and any uniform strict PPT distinguisher $A$, letting
$P^*_n = M^{\mathrm{sym}}_{n^{\alpha-\beta}}(P'_n)$ and $d' = \mathrm{minVerticesForEdges}\ d$:
$$\mathrm{Adv}^{(P^*_n, G(n,1/2))}(A) \le
  \sqrt{\mathrm{Var}_{G(n,1/2)}(\Pi_{\mathcal{F}_{\le d}} f_n)} \cdot
  \mathrm{R}^{(P^*_n, G(n,1/2))}[\mathcal{F}_{\le d}] +
  O(n^{-(\beta-\alpha)d'}) \cdot \left\|\frac{d P'_n}{d P_n}\right\|_\infty.$$ -/
theorem thm_perturbation_full_of_polyTimeApproximable
    (hPC : PlantedCliqueConjecture)
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1 / 2)
    (happrox : PolyTimeApproximable (fun n : ℕ ↦ (n : ℝ) ^ (α - β)))
    (d : ℕ) (P' : (n : ℕ) → PMF (GraphBits n))
    (A : Cslib.Crypto.Distinguisher) (hA : IsPPT encBool A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let P := plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))
      let Pstar := markovPushforward (permutedNoiseChain α β n) (P' n)
      algAdv Pstar (erdosRenyi n) (runDistinguisher A n) ≤
        Real.sqrt (varPMF (erdosRenyi n)
          (projOntoBasis (erdosRenyi n) (lowDegTractableBasis n d).basis
            (testExpectation (runDistinguisher A n)))) *
          familyAdv Pstar (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) +
        C * (n : ℝ) ^ (-((β - α) * (minVerticesForEdges d : ℝ))) * relDensityLInf (P' n) P := by
  obtain ⟨num, hnum_pt, hnum_err⟩ := happrox
  let d' := minVerticesForEdges d
  let D : ℕ := d' + Nat.ceil (3 * (d : ℝ) / (β - α)) + 1
  let γ₀ : ℝ := antiConst ^ (D ^ 2)
  have hγ₀_pos : 0 < γ₀ := pow_pos antiConst_pos _
  let M_γ : ℕ := Nat.ceil (1 / γ₀) + 1
  have hM_γ_pos : 0 < M_γ := Nat.succ_pos _
  let γ : ℝ := 1 / (M_γ : ℝ)
  have hγ_pos : 0 < γ := by positivity
  have hγ_le_γ₀ : γ ≤ γ₀ := by
    have h1 : 1 / γ₀ ≤ (M_γ : ℝ) := by
      have := Nat.le_ceil (1 / γ₀)
      push_cast [M_γ]; linarith
    dsimp only [γ]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM_γ_pos)]
    have := mul_le_mul_of_nonneg_left h1 hγ₀_pos.le
    rw [mul_one_div_cancel hγ₀_pos.ne'] at this
    linarith
  let C : ℝ := 400 * (M_γ : ℝ) * (2 : ℝ) ^ d'
  refine ⟨C, by positivity, ?_⟩
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  -- Construct the uniform strict PPT reduction distinguisher `B`.
  let wFn : ℕ → ℕ := fun n ↦ n + 10
  let E_k : ℕ := 12 * d + Nat.ceil (2 * (β - α) * (d' : ℝ)) + 10
  let kFn : ℕ → ℕ := fun n ↦ 36 * (n + 1) ^ E_k
  let thrNum : ℕ → ℕ := fun n ↦ 20 * M_γ * (num n (wFn n) + 1) ^ d'
  let thrDen : ℕ → ℕ := fun n ↦ 2 ^ (wFn n * d')
  let B := pptReductionTest d A num wFn kFn kFn thrNum thrDen
  have hwFn_pt : ComputableInPolyTime wFn encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 10)
  have hkFn_pt : ComputableInPolyTime kFn encUnary encUnary := by
    have hpow : ∀ e : ℕ, ComputableInPolyTime (fun n : ℕ ↦ (n + 1) ^ e) encUnary encUnary := by
      intro e
      induction e with
      | zero => simpa using (ComputableInPolyTime.const 1 :
          ComputableInPolyTime (fun _ : ℕ ↦ 1) encUnary encUnary)
      | succ e ih =>
        simpa [pow_succ] using ComputableInPolyTime.unary_mul' ih
          (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 36) (hpow E_k)
  have hthrNum_pt : ComputableInPolyTime thrNum encUnary encNat := by
    have hnum_n : ComputableInPolyTime (fun n : ℕ ↦ num n (wFn n)) encUnary encNat :=
      hnum_pt.comp (ComputableInPolyTime.id'.prod hwFn_pt)
    have hadd1 : ComputableInPolyTime (fun n : ℕ ↦ num n (wFn n) + 1) encUnary encNat :=
      ComputableInPolyTime.binary_add' hnum_n (ComputableInPolyTime.const 1)
    have hpow : ComputableInPolyTime (fun n : ℕ ↦ (num n (wFn n) + 1) ^ d') encUnary encNat :=
      ComputableInPolyTime.binary_pow' hadd1 (ComputableInPolyTime.const d')
    exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (20 * M_γ)) hpow
  have hthrDen_pt : ComputableInPolyTime thrDen encUnary encNat := by
    have hmul : ComputableInPolyTime (fun n : ℕ ↦ wFn n * d') encUnary encUnary :=
      ComputableInPolyTime.unary_mul' hwFn_pt (ComputableInPolyTime.const d')
    exact ComputableInPolyTime.binary_two_pow.comp hmul
  have hB_ppt : IsPPT encBool B :=
    isPPT_pptReductionTest d hA hwFn_pt hnum_pt hkFn_pt hkFn_pt hthrNum_pt hthrDen_pt
  -- Collect all asymptotic thresholds needed for `n` large enough.
  have hev_p_small : ∀ᶠ n : ℕ in atTop, 100 * ((n : ℝ) ^ (α - β)) ^ (2 * D) ≤ γ₀ := by
    have h0 : Tendsto (fun n : ℕ ↦ 100 * (n : ℝ) ^ ((α -
      β) * ((2 * D : ℕ) : ℝ))) atTop (nhds 0) := by
      have hexp : 0 < -((α - β) * ((2 * D : ℕ) : ℝ)) := by
        have : (0 : ℝ) < ((2 * D : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      simpa using ((tendsto_rpow_neg_atTop hexp).comp
        tendsto_natCast_atTop_atTop).const_mul (100 : ℝ)
    refine (h0.eventually (gt_mem_nhds hγ₀_pos)).mono fun n hn ↦ ?_
    have hrew : ((n : ℝ) ^ (α - β)) ^ (2 * D) = (n : ℝ) ^ ((α - β) * ((2 * D : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n)]
    linarith
  have hev_q_large : ∀ᶠ n : ℕ in atTop,
      ((8 * D : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - α) ∧
      (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) / 2 := by
    have hk_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2 - α)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < (1 : ℝ) / 2 - α)).comp tendsto_natCast_atTop_atTop
    have hq_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 : ℝ) / 2 + α))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (1 : ℝ) / 2 + α)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2,
      hk_tend.eventually (eventually_ge_atTop ((8 * D : ℕ) : ℝ)),
      hq_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hge hlt
    refine ⟨hge, ?_⟩
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : (n : ℝ) ^ ((1 : ℝ) / 2 - α) / (n : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2 + α)) := by
      rw [← Real.rpow_sub_one hnR.ne']; congr 1; ring
    have hle : (n : ℝ) ^ ((1 : ℝ) / 2 - α) / (n : ℝ) ≤ 1 / 2 := by linarith
    have := (div_le_iff₀ hnR).mp hle
    linarith
  have hev_prec : ∀ᶠ n : ℕ in atTop, 2 / ((2 ^ wFn n : ℕ) : ℝ) ≤ (n : ℝ) ^ (α - β) := by
    let E_p : ℕ := Nat.ceil (β - α) + 1
    have h0 := (tendsto_add_one_pow_div_two_pow E_p).const_mul (2 : ℝ)
    rw [mul_zero] at h0
    filter_upwards [eventually_ge_atTop 2, h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn hlt
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow_le : (n : ℝ) ^ (β - α) ≤ ((n : ℝ) + 1) ^ E_p := by
      calc (n : ℝ) ^ (β - α) ≤ (n : ℝ) ^ (E_p : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by
              have := Nat.le_ceil (β - α); push_cast [E_p]; linarith)
        _ = (n : ℝ) ^ E_p := Real.rpow_natCast _ _
        _ ≤ ((n : ℝ) + 1) ^ E_p := pow_le_pow_left₀ hnR.le (by linarith) E_p
    have h2w : (2 : ℝ) ^ n ≤ ((2 ^ wFn n : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by dsimp only [wFn]; omega)
    have h1 : 2 * (n : ℝ) ^ (β - α) ≤ ((2 ^ wFn n : ℕ) : ℝ) := by
      have hdiv : 2 * ((n : ℝ) + 1) ^ E_p / (2 : ℝ) ^ n ≤ 1 := by
        simpa [mul_div_assoc] using hlt.le
      have hmul : 2 * ((n : ℝ) + 1) ^ E_p ≤ (2 : ℝ) ^ n := by
        rwa [div_le_one (by positivity)] at hdiv
      linarith [mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show α - β = -(β - α) by ring, Real.rpow_neg hnR.le, ← one_div,
      div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hnR _)]
    linarith
  have hev_tv : ∀ᶠ n : ℕ in atTop,
      (kFn n : ℝ) * (((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wFn n : ℕ) : ℝ)) ≤ γ / 8 := by
    have h0 := (tendsto_add_one_pow_div_two_pow (E_k + 2)).const_mul (72 : ℝ)
    rw [mul_zero] at h0
    filter_upwards [eventually_ge_atTop 2, h0.eventually (gt_mem_nhds (by positivity : 0 < γ / 8))]
      with n hn hlt
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_le : (kFn n : ℝ) * ((n : ℝ) + (n : ℝ) ^ 2) ≤ 72 * ((n : ℝ) + 1) ^ (E_k + 2) := by
      have h1 : (kFn n : ℝ) = 36 * ((n : ℝ) + 1) ^ E_k := by push_cast [kFn]; ring
      have h2 : (n : ℝ) + (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      calc (kFn n : ℝ) * ((n : ℝ) + (n : ℝ) ^ 2)
          = 36 * ((n : ℝ) + 1) ^ E_k * ((n : ℝ) + (n : ℝ) ^ 2) := by rw [h1]
        _ ≤ 36 * ((n : ℝ) + 1) ^ E_k * (2 * ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 72 * ((n : ℝ) + 1) ^ (E_k + 2) := by rw [pow_add]; ring
    have h2w : (2 : ℝ) ^ n ≤ ((2 ^ wFn n : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (by dsimp only [wFn]; omega)
    calc (kFn n : ℝ) * (((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wFn n : ℕ) : ℝ))
        = (kFn n : ℝ) * ((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wFn n : ℕ) : ℝ) := by ring
      _ ≤ (72 * ((n : ℝ) + 1) ^ (E_k + 2)) / (2 : ℝ) ^ n :=
          div_le_div₀ (by positivity) hnum_le (by positivity) h2w
      _ = 72 * (((n : ℝ) + 1) ^ (E_k + 2) / (2 : ℝ) ^ n) := by ring
      _ ≤ γ / 8 := hlt.le
  -- Obtain infinitely many `n` where `algAdv P N (runDistinguisher B n) ≥ γ`, contradicting `hPC`.
  have hB_inf : ∃ᶠ n : ℕ in atTop,
      γ ≤ algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (runDistinguisher B n) := by
    have hcomb := hnot.and_eventually
      (eventually_ge_atTop 2 |>.and (hev_p_small.and (hev_q_large.and (hev_prec.and hev_tv))))
    exact hcomb.mono fun n ⟨hbad, hn2, hp_small, ⟨hq_ge, hq_le⟩, hprec, htv⟩ ↦
      reduction_step_of_bad_n hα0 hαβ hβ1 d hn2 (P' n) A num hnum_err hM_γ_pos wFn kFn
        hγ_le_γ₀ hp_small hq_ge hq_le hprec htv rfl hbad
  exact not_plantedCliqueConjecture_of_infinitely_often_const_adv hα0 (hαβ.trans hβ1) hγ_pos
    hB_ppt hB_inf hPC

/-- **Central Perturbation Theorem (all real $0 < \alpha < \beta < 1/2$)**
(`thm:perturbation-full`, `applications.tex:8-13`): assuming `PlantedCliqueConjecture`, for **all
real** $0 < \alpha < \beta < 1/2$, any constant $d \in \mathbb{N}$, any family of graph
distributions $P'_n$, and any uniform strict PPT distinguisher $A$:
1. For every real $r \in (0, \beta - \alpha)$, letting $d' = \mathrm{minVerticesForEdges}\ d$,
   $\mathrm{Adv}^{(P^*_n, N_n)}(A) \le \sqrt{\mathrm{Var}_{N_n}(\Pi_{\mathcal{F}_{\le
   d}} f_n)}
   \cdot \mathrm{R}^{(P^*_n, N_n)}[\mathcal{F}_{\le d}] + O(n^{-r d'}) \|dP'_n/dP_n\|_\infty$.
2. Simplified statement (`applications.tex:12`, `thm:perturbation` `intro.tex:109-113`):
   $\mathrm{Adv}^{(P^*_n, N_n)}(A) \le \mathrm{R}^{(P^*_n, N_n)}[\mathcal{F}_{\le d}] +
   O(n^{-(\beta - \alpha)\sqrt{d}}) \|dP'_n/dP_n\|_\infty$. -/
theorem thm_perturbation_full (hPC : PlantedCliqueConjecture)
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1 / 2)
    (d : ℕ) (P' : (n : ℕ) → PMF (GraphBits n))
    (A : Cslib.Crypto.Distinguisher) (hA : IsPPT encBool A) :
    (∀ r : ℝ, 0 < r → r < β - α →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        let P := plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))
        let Pstar := markovPushforward (permutedNoiseChain α β n) (P' n)
        algAdv Pstar (erdosRenyi n) (runDistinguisher A n) ≤
          Real.sqrt (varPMF (erdosRenyi n)
            (projOntoBasis (erdosRenyi n) (lowDegTractableBasis n d).basis
              (testExpectation (runDistinguisher A n)))) *
            familyAdv Pstar (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) +
          C * (n : ℝ) ^ (-(r * (minVerticesForEdges d : ℝ))) * relDensityLInf (P' n) P) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let P := plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))
      let Pstar := markovPushforward (permutedNoiseChain α β n) (P' n)
      algAdv Pstar (erdosRenyi n) (runDistinguisher A n) ≤
        familyAdv Pstar (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) +
        C * (n : ℝ) ^ (-((β - α) * Real.sqrt (d : ℝ))) * relDensityLInf (P' n) P) := by
  have hpart1 : ∀ r : ℝ, 0 < r → r < β - α →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        let P := plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))
        let Pstar := markovPushforward (permutedNoiseChain α β n) (P' n)
        algAdv Pstar (erdosRenyi n) (runDistinguisher A n) ≤
          Real.sqrt (varPMF (erdosRenyi n)
            (projOntoBasis (erdosRenyi n) (lowDegTractableBasis n d).basis
              (testExpectation (runDistinguisher A n)))) *
            familyAdv Pstar (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) +
          C * (n : ℝ) ^ (-(r * (minVerticesForEdges d : ℝ))) * relDensityLInf (P' n) P := by
    intro r hr0 hr_lt
    obtain ⟨a, b, ha, hb, hr_lo, hr_hi⟩ := exists_rat_div_between hr0.le hr_lt
    let rRat : ℝ := (a : ℝ) / (b : ℝ)
    let α₁ : ℝ := β - rRat
    have hα₁0 : 0 < α₁ := by simp only [α₁]; linarith
    have hα₁β : α₁ < β := by
      simp only [α₁, rRat]
      linarith [div_pos (Nat.cast_pos (α := ℝ).mpr ha) (Nat.cast_pos (α := ℝ).mpr hb)]
    have hαα₁ : α < α₁ := by simp only [α₁]; linarith
    have happrox : PolyTimeApproximable (fun n : ℕ ↦ (n : ℝ) ^ (α₁ - β)) := by
      have heq : (fun n : ℕ ↦ (n : ℝ) ^ (α₁ - β)) =
          fun n : ℕ ↦ (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) := by
        funext n; congr 1; simp only [α₁, rRat]; ring
      rw [heq]
      exact polyTimeApproximable_rpow_neg_div a b hb
    let P₁' : (n : ℕ) → PMF (GraphBits n) := fun n ↦
      markovPushforward (permutedNoiseChain α α₁ n) (P' n)
    obtain ⟨C, hC0, hEv⟩ := thm_perturbation_full_of_polyTimeApproximable hPC hα₁0 hα₁β hβ1
      happrox d P₁' A hA
    refine ⟨C, hC0, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hEv] with n hn hbound
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    -- Semigroup identity `permutedNoiseChain α₁ β n * permutedNoiseChain α α₁ n =
    -- permutedNoiseChain α β n`.
    have hM_mul : permutedNoiseChain α₁ β n * permutedNoiseChain α α₁ n =
        permutedNoiseChain α β n := by
      unfold permutedNoiseChain
      rw [permutedVertexResample_mul]
      have hprod_eq : clampedRetention α₁ β n * clampedRetention α α₁ n =
          clampedRetention α β n := by
        rw [clampedRetention_eq hα₁β (by omega), clampedRetention_eq hαα₁ (by omega),
          clampedRetention_eq hαβ (by omega), ← Real.rpow_add hnR]
        congr 1; ring
      simp_rw [hprod_eq]
    have hPstar_eq : markovPushforward (permutedNoiseChain α₁ β n) (P₁' n) =
        markovPushforward (permutedNoiseChain α β n) (P' n) := by
      dsimp only [P₁']
      rw [← hM_mul]
      simp only [markovPushforward_eq_bind, PMF.bind_bind]
      congr 1; funext H
      have hcomm : permutedNoiseChain α₁ β n * permutedNoiseChain α α₁ n =
          permutedNoiseChain α α₁ n * permutedNoiseChain α₁ β n := by
        unfold permutedNoiseChain
        rw [permutedVertexResample_mul, permutedVertexResample_mul]
        simp_rw [mul_comm (clampedRetention α₁ β n)]
      rw [hcomm]; rfl
    have hP_push : markovPushforward (permutedNoiseChain α α₁ n)
          (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) =
        plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₁)) := by
      have hkα : (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
      have hkα₁ : (n : ℝ) ^ ((1 : ℝ) / 2 - α₁) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 2 - α₁) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
      rw [plantedCliqueK_eq (by omega) (by positivity) hkα,
        plantedCliqueK_eq (by omega) (by positivity) hkα₁]
      unfold permutedNoiseChain
      rw [markovPushforward_permutedVertexResample_plantedClique]
      have hq_eq : clampedRetention α α₁ n * ((n : ℝ) ^ ((1 : ℝ) / 2 - α) / (n : ℝ)) =
          (n : ℝ) ^ ((1 : ℝ) / 2 - α₁) / (n : ℝ) := by
        rw [clampedRetention_eq hαα₁ (by omega), ← mul_div_assoc, ← Real.rpow_add hnR]
        congr 2; ring
      simp_rw [hq_eq]
    have hdens_dp : relDensityLInf (P₁' n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₁))) ≤
        relDensityLInf (P' n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) := by
      rw [← hP_push]
      refine relDensityLInf_markovPushforward_le _ ?_
      have hkα : (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
      have hq_lt1 : (n : ℝ) ^ ((1 : ℝ) / 2 - α) / (n : ℝ) < 1 := by
        rw [div_lt_one hnR]
        exact (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n))
          (by linarith : (1 : ℝ) / 2 - α < 1)).trans_eq (Real.rpow_one _)
      rw [plantedCliqueK_eq (by omega) (by positivity) hkα]
      intro G _
      exact (PMF.mem_support_iff _ G).mpr (plantedClique_apply_ne_zero (by positivity) hq_lt1 G)
    have hpow_le : (n : ℝ) ^ (-((β - α₁) * (minVerticesForEdges d : ℝ))) ≤
        (n : ℝ) ^ (-(r * (minVerticesForEdges d : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have : r ≤ β - α₁ := by simp only [α₁]; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (minVerticesForEdges d)]
    rw [hPstar_eq] at hbound
    have hterm : C * (n : ℝ) ^ (-((β - α₁) * (minVerticesForEdges d : ℝ))) *
          relDensityLInf (P₁' n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₁))) ≤
        C * (n : ℝ) ^ (-(r * (minVerticesForEdges d : ℝ))) *
          relDensityLInf (P' n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC0.le) hdens_dp (lInfNorm_nonneg _)
        (by positivity)
    linarith
  refine ⟨hpart1, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- For `d = 0`, `√0 = 0` so `n^0 = 1`; `algAdv ≤ 2 ≤ 0 + 2 * 1 * ‖dP'/dP‖_∞`.
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hdens1 : 1 ≤ relDensityLInf (P' n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) := by
      refine one_le_relDensityLInf fun G _ ↦ ?_
      have hkα : (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_one _)
      have hq_lt1 : (n : ℝ) ^ ((1 : ℝ) / 2 - α) / (n : ℝ) < 1 := by
        rw [div_lt_one hnR]
        exact (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n))
          (by linarith : (1 : ℝ) / 2 - α < 1)).trans_eq (Real.rpow_one _)
      rw [plantedCliqueK_eq (by omega) (by positivity) hkα]
      exact (PMF.mem_support_iff _ G).mpr (plantedClique_apply_ne_zero (by positivity) hq_lt1 G)
    have hadv_le2 : algAdv (markovPushforward (permutedNoiseChain α β n) (P' n)) (erdosRenyi n)
        (runDistinguisher A n) ≤ 2 := by
      rw [algAdv_eq_abs]
      have hb (Q : PMF (GraphBits n)) : |expectPMF Q (testExpectation (runDistinguisher A n))| ≤
        1 :=
        (abs_expectPMF_le Q _).trans (expectPMF_le_of_le Q (abs_testExpectation_le_one _))
      have htri := abs_sub (expectPMF (markovPushforward (permutedNoiseChain α β n) (P' n))
        (testExpectation (runDistinguisher A n)))
        (expectPMF (erdosRenyi n) (testExpectation (runDistinguisher A n)))
      linarith [hb (markovPushforward (permutedNoiseChain α β n) (P' n)), hb (erdosRenyi n)]
    have hfam_nn : 0 ≤ familyAdv (markovPushforward (permutedNoiseChain α β n) (P' n))
        (erdosRenyi n) (lowDegreeGraphs n 0 : Set (GraphBits n → ℝ)) := by
      have hsupp : (markovPushforward (permutedNoiseChain α β n) (P' n)).support ⊆
          (erdosRenyi n).support := fun _ _ ↦ by simp [erdosRenyi_eq_uniform]
      have h0 : testAdv (markovPushforward (permutedNoiseChain α β n) (P' n)) (erdosRenyi n) 0 =
        0 := by
        simp [testAdv_eq_div]
      exact h0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp _)
        ⟨0, (lowDegreeGraphs n 0).zero_mem, rfl⟩
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    linarith
  · -- For `d ≥ 1`, `√d < √(2 d) < minVerticesForEdges d`, so choose `r` strictly between
    -- `(β - α) * √d / d'` and `β - α`.
    have hd'_gt : Real.sqrt (d : ℝ) < (minVerticesForEdges d : ℝ) := by
      calc Real.sqrt (d : ℝ) < Real.sqrt (2 * (d : ℝ)) :=
            Real.sqrt_lt_sqrt (Nat.cast_nonneg d)
              (by linarith [Nat.cast_pos (α := ℝ).mpr hd])
        _ < (minVerticesForEdges d : ℝ) := sqrt_two_mul_lt_minVerticesForEdges hd
    have hd'_pos : (0 : ℝ) < (minVerticesForEdges d : ℝ) :=
      lt_of_le_of_lt (Real.sqrt_nonneg _) hd'_gt
    have hr_lo_lt : (β - α) * Real.sqrt (d : ℝ) / (minVerticesForEdges d : ℝ) < β - α := by
      rw [div_lt_iff₀ hd'_pos]
      exact mul_lt_mul_of_pos_left hd'_gt (sub_pos.mpr hαβ)
    obtain ⟨a, b, ha, hb, hr_lo, hr_hi⟩ := exists_rat_div_between (by positivity) hr_lo_lt
    let r : ℝ := (a : ℝ) / (b : ℝ)
    have hr0 : 0 < r := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
    obtain ⟨C, hC0, hEv⟩ := hpart1 r hr0 hr_hi
    refine ⟨C, hC0, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hEv] with n hn hbound
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hvar1 := sqrt_var_proj_le_one n d (runDistinguisher A n)
    have hfam_nn : 0 ≤ familyAdv (markovPushforward (permutedNoiseChain α β n) (P' n))
        (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) := by
      have hsupp : (markovPushforward (permutedNoiseChain α β n) (P' n)).support ⊆
          (erdosRenyi n).support := fun _ _ ↦ by simp [erdosRenyi_eq_uniform]
      have h0 : testAdv (markovPushforward (permutedNoiseChain α β n) (P' n)) (erdosRenyi n) 0 =
        0 := by
        simp [testAdv_eq_div]
      exact h0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp _)
        ⟨0, (lowDegreeGraphs n d).zero_mem, rfl⟩
    have h1 : Real.sqrt (varPMF (erdosRenyi n)
          (projOntoBasis (erdosRenyi n) (lowDegTractableBasis n d).basis
            (testExpectation (runDistinguisher A n)))) *
        familyAdv (markovPushforward (permutedNoiseChain α β n) (P' n)) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
        familyAdv (markovPushforward (permutedNoiseChain α β n) (P' n)) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) :=
      mul_le_of_le_one_left hfam_nn hvar1
    have hexp_ge : (β - α) * Real.sqrt (d : ℝ) ≤ r * (minVerticesForEdges d : ℝ) := by
      have := (div_lt_iff₀ hd'_pos).mp hr_lo
      linarith
    have hpow_le : (n : ℝ) ^ (-(r * (minVerticesForEdges d : ℝ))) ≤
        (n : ℝ) ^ (-((β - α) * Real.sqrt (d : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h2 : C * (n : ℝ) ^ (-(r * (minVerticesForEdges d : ℝ))) *
          relDensityLInf (P' n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) ≤
        C * (n : ℝ) ^ (-((β - α) * Real.sqrt (d : ℝ))) *
          relDensityLInf (P' n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC0.le) (lInfNorm_nonneg _)
    linarith

/-- **Perturbation Hardness Theorem** (`thm:perturbation`, `intro.tex:109-113`): simplified version
of `thm_perturbation_full` for any real $0 < \alpha < \beta < 1/2$ and constant $d$. -/
theorem thm_perturbation (hPC : PlantedCliqueConjecture)
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1 / 2)
    (d : ℕ) (P' : (n : ℕ) → PMF (GraphBits n))
    (A : Cslib.Crypto.Distinguisher) (hA : IsPPT encBool A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let P := plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))
      let Pstar := markovPushforward (permutedNoiseChain α β n) (P' n)
      algAdv Pstar (erdosRenyi n) (runDistinguisher A n) ≤
        familyAdv Pstar (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) +
        C * (n : ℝ) ^ (-((β - α) * Real.sqrt (d : ℝ))) * relDensityLInf (P' n) P :=
  (thm_perturbation_full hPC hα0 hαβ hβ1 d P' A hA).2

end PerturbationTheorems

/-! ### Implications for Vanilla Planted Clique (`cor:ldlr-value`, `thm:main-1`, `thm:hirahara`) -/

section VanillaPlantedClique

/-- **Optimal Advantage Bound for Planted Clique** (`cor:ldlr-value`, `intro.tex:91-94`,
`applications.tex:44-70`): assuming `PlantedCliqueConjecture`, for every real $\alpha \in (0, 1/2)$
with $k = n^{1/2 - \alpha}$ and every uniform strict PPT distinguisher $A$,
$$\mathrm{Adv}^{(G(n,1/2,k), G(n,1/2))}(A) \le (1 + o_n(1)) \cdot \frac{k^2}{\sqrt{\pi}\,
n}.$$
Together with `remark_edge_count_optimality`, this pins down the optimal polynomial-time
distinguishing advantage for Planted Clique up to a $1 \pm o_n(1)$ factor. -/
theorem cor_ldlr_value (hPC : PlantedCliqueConjecture)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (A : Cslib.Crypto.Distinguisher) (hA : IsPPT encBool A) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (runDistinguisher A n) ≤
      (1 + ε) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) := by
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  -- Symmetrize `A` via `symmetrizeDistinguisher A (fun n ↦ n + 10)`.
  let wFn : ℕ → ℕ := fun n ↦ n + 10
  have hwFn_pt : ComputableInPolyTime wFn encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 10)
  let Asym := symmetrizeDistinguisher A wFn
  have hAsym_ppt : IsPPT encBool Asym := isPPT_symmetrizeDistinguisher hA hwFn_pt
  -- Apply `thm_perturbation_full` at `(α / 10, α)`, `d = 1` (`d' = 3`), `r = 4 * α / 5`
  -- so `r * d' = 2.4 * α > 2 * α`!
  let α₀ : ℝ := α / 10
  let P_base : (n : ℕ) → PMF (GraphBits n) := fun n ↦
    plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₀))
  obtain ⟨C, hC0, hPert⟩ := (thm_perturbation_full hPC (by positivity : 0 < α₀)
    (by simp only [α₀]; linarith : α₀ < α) hα1 1 P_base Asym hAsym_ppt).1
    (4 * α / 5) (by positivity) (by simp only [α₀]; linarith)
  have hldlr := claim_ldlr_exact hα0 hα1 (d := 1) le_rfl
  -- Asymptotic control of the four error terms.
  have hldlr_ev : ∀ᶠ n : ℕ in atTop,
      familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (lowDegreeGraphs n 1 : Set (GraphBits n → ℝ)) ≤
      (1 + ε' / 8) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ))) := by
    have h1 := hldlr.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε' / 8))
    filter_upwards [eventually_ge_atTop 2, h1] with n hn hlt
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : 0 < ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)) := by
      have := Real.rpow_pos_of_pos hnR ((1 : ℝ) / 2 - α); positivity
    exact (div_le_iff₀ hden).mp hlt.le
  have hsqrt_ev : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (1 + 1 / ((n.choose 2 : ℕ) : ℝ)) ≤ 1 + ε' / 8 := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n.choose 2 : ℕ) : ℝ)) atTop (nhds 1) := by
      have hch_atTop : Tendsto (fun n : ℕ ↦ ((n.choose 2 : ℕ) : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨Nat.ceil b + 3, fun n hn ↦ ?_⟩
        have h1 : n ≤ n.choose 2 := by
          rw [Nat.choose_two_right]
          have : 2 * n ≤ n * (n - 1) := by
            rw [mul_comm 2 n]; exact Nat.mul_le_mul_left n (by omega)
          omega
        have h2 : b ≤ (n : ℝ) :=
          (Nat.le_ceil b).trans (by exact_mod_cast (by omega : Nat.ceil b ≤ n))
        exact h2.trans (by exact_mod_cast h1)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hch_atTop)
    have hsq := (Real.continuous_sqrt.tendsto 1).comp h0
    rw [Real.sqrt_one] at hsq
    exact (hsq.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε' / 8))).mono fun _ h ↦ h.le
  have hpert_small : ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (-(4 * α / 5 * (minVerticesForEdges 1 : ℝ))) ≤
        (ε' / 4) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) := by
    have hexp_pos : 0 < 2 * α / 5 := by positivity
    have h0 : Tendsto (fun n : ℕ ↦ C * Real.sqrt Real.pi * (n : ℝ) ^ (-(2 * α / 5))) atTop
        (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul
        (C * Real.sqrt Real.pi)
    filter_upwards [eventually_ge_atTop 2, h0.eventually (gt_mem_nhds (by positivity : 0 < ε' / 4))]
      with n hn hlt
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (n : ℝ) = (n : ℝ) ^ (-(2 * α)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnR.le, ← Real.rpow_sub_one hnR.ne']
      congr 1; push_cast; ring
    have h3 : minVerticesForEdges 1 = 3 := minVerticesForEdges_one
    rw [h3, Nat.cast_ofNat]
    have hsplit : (n : ℝ) ^ (-(4 * α / 5 * (3 : ℝ))) =
        (n : ℝ) ^ (-(2 * α / 5)) * (n : ℝ) ^ (-(2 * α)) := by
      rw [← Real.rpow_add hnR]; congr 1; ring
    have hrhs : (ε' / 4) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) =
        ((ε' / 4) / Real.sqrt Real.pi) * (n : ℝ) ^ (-(2 * α)) := by
      rw [← hratio]; ring
    rw [hsplit, hrhs]
    have h1 : C * (n : ℝ) ^ (-(2 * α / 5)) ≤ (ε' / 4) / Real.sqrt Real.pi := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
      linarith only [hlt]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnR.le (-(2 * α)))
    linarith only [h2]
  have hsym_small : ∀ᶠ n : ℕ in atTop,
      4 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)) +
        2 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)) *
          ((1 + ε' / 8) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)))) ≤
        (ε' / 4) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) := by
    let E_s : ℕ := Nat.ceil (2 * α) + 4
    have h0 := (tendsto_add_one_pow_div_two_pow E_s).const_mul
      ((6 + ε') * Real.sqrt Real.pi)
    rw [mul_zero] at h0
    filter_upwards [eventually_ge_atTop 2, h0.eventually (gt_mem_nhds (by positivity : 0 < ε' / 4))]
      with n hn hlt
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hratio : ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (n : ℝ) = (n : ℝ) ^ (-(2 * α)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnR.le, ← Real.rpow_sub_one hnR.ne']
      congr 1; push_cast; ring
    have hratio_le1 : ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)) ≤ 1 := by
      have h1 : (n : ℝ) ^ (-(2 * α)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.one_le_sqrt]; norm_num
      have hrew : ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)) =
          ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (n : ℝ) / Real.sqrt 2 := by ring
      rw [hrew, hratio]
      exact (div_le_one (by positivity)).mpr (h1.trans hsq2)
    have h2w : (2 : ℝ) ^ n ≤ ((2 ^ wFn n : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (by dsimp only [wFn]; omega)
    have hLHS : 4 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)) +
        2 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)) *
          ((1 + ε' / 8) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)))) ≤
        (6 + ε') * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n) := by
      have hterm1 : (1 + ε' / 8) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ))) ≤
          1 + ε' / 2 := by
        have := mul_le_mul_of_nonneg_left hratio_le1 (by positivity : 0 ≤ 1 + ε' / 8)
        linarith
      have hdiv_le : (n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h2w
      have h1 := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤
        2 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)))
      nlinarith
    have hn2_pow : (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * α) ≤ ((n : ℝ) + 1) ^ E_s := by
      have h1 : (n : ℝ) ^ (2 * α) ≤ (n : ℝ) ^ (Nat.ceil (2 * α)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
      calc (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * α)
          ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (Nat.ceil (2 * α)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (n : ℝ) ^ (2 + Nat.ceil (2 * α)) := by rw [← pow_add]
        _ ≤ ((n : ℝ) + 1) ^ (2 + Nat.ceil (2 * α)) := pow_le_pow_left₀ hnR.le (by linarith) _
        _ ≤ ((n : ℝ) + 1) ^ E_s := pow_le_pow_right₀ (by linarith) (by omega)
    have hRHS_bound : (6 + ε') * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n) ≤
        (ε' / 4) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) := by
      have hrew : (ε' / 4) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) =
          ((ε' / 4) / Real.sqrt Real.pi) * (n : ℝ) ^ (-(2 * α)) := by
        rw [← hratio]; ring
      rw [hrew, Real.rpow_neg hnR.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hnR _),
        le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
      calc (6 + ε') * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n) * (n : ℝ) ^ (2 * α) * Real.sqrt Real.pi
          = (6 + ε') * Real.sqrt Real.pi * (((n : ℝ) ^ 2 * (n : ℝ) ^ (2 * α)) / (2 : ℝ) ^ n) := by
              ring
        _ ≤ (6 + ε') * Real.sqrt Real.pi * (((n : ℝ) + 1) ^ E_s / (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hn2_pow (by positivity)) (by positivity)
        _ ≤ ε' / 4 := hlt.le
    exact hLHS.trans hRHS_bound
  filter_upwards [eventually_ge_atTop 2, hPert, hldlr_ev, hsqrt_ev, hpert_small, hsym_small]
    with n hn hpert hldlr_b hsqrt_b hpert_s hsym_s
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  -- Check `markovPushforward (permutedNoiseChain α₀ α n) (P_base n) = plantedCliqueK n
  -- (n^(1/2-α))`.
  have hPstar_eq : markovPushforward (permutedNoiseChain α₀ α n) (P_base n) =
      plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) := by
    dsimp only [P_base]
    have hk0 : (n : ℝ) ^ ((1 : ℝ) / 2 - α₀) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1
        (by simp only [α₀]; linarith)).trans_eq (Real.rpow_one _)
    have hk1 : (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_one _)
    rw [plantedCliqueK_eq (by omega) (by positivity) hk0,
      plantedCliqueK_eq (by omega) (by positivity) hk1]
    unfold permutedNoiseChain
    rw [markovPushforward_permutedVertexResample_plantedClique]
    have hq_eq : clampedRetention α₀ α n * ((n : ℝ) ^ ((1 : ℝ) / 2 - α₀) / (n : ℝ)) =
        (n : ℝ) ^ ((1 : ℝ) / 2 - α) / (n : ℝ) := by
      rw [clampedRetention_eq (by simp only [α₀]; linarith) (by omega), ← mul_div_assoc,
        ← Real.rpow_add hnR]
      congr 2; ring
    simp_rw [hq_eq]
  rw [hPstar_eq] at hpert
  have hdens_self : relDensityLInf (P_base n) (P_base n) ≤ 1 :=
    relDensityLInf_le_of_forall zero_le_one fun _ ↦ by rw [one_mul]
  -- Relate `A` and `Asym` via `symmetrizeDistinguisher_props`.
  obtain ⟨hfsym, hfbound, hLinf_sym, hadv_sym⟩ := symmetrizeDistinguisher_props A wFn n
  set f_sym : GraphBits n → ℝ := fun G ↦
    expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
      fun π ↦ testExpectation (runDistinguisher A n) (permuteGraph π G)
  have hP_inv : markovPushforward (permuteChain n)
        (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) =
      plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) := by
    have hk1 : (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_one _)
    rw [plantedCliqueK_eq (by omega) (by positivity) hk1]
    exact markovPushforward_permuteChain_plantedClique n (by positivity)
      ((div_le_one hnR).mpr hk1)
  have hN_inv : markovPushforward (permuteChain n) (erdosRenyi n) = erdosRenyi n := by
    refine pmf_eq_of_expect_graphChi fun S ↦ ?_
    rw [expectPMF_markovPushforward]
    have hrev := permuteChain_isReversible n
    have hsym := hrev.sum_mul_stepOp_comm (fun _ ↦ (1 : ℝ)) (graphChi n S)
    have h1 : noiseOp (permuteChain n) (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
      funext G; rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum,
        expectPMF_const]
    simpa [expectPMF_eq_sum, noiseOp_eq_stepOp, h1] using hsym
  have hadv_A_le : algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (runDistinguisher A n) ≤
      algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (runDistinguisher Asym n) + 4 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)) := by
    have h1 := (abs_le.mp (hadv_sym _ _ hP_inv hN_inv)).1
    linarith
  -- Bound `√(varPMF (Π_{≤ 1} (testExpectation Asym)))` via `√(varPMF (Π_{≤ 1} f_sym)) + L∞ error`.
  let hV1 := lowDegTractableBasis n 1
  have hvar_tri :
      Real.sqrt (varPMF (erdosRenyi n)
        (projOntoBasis (erdosRenyi n) hV1.basis (testExpectation (runDistinguisher Asym n)))) ≤
      Real.sqrt (varPMF (erdosRenyi n) (projOntoBasis (erdosRenyi n) hV1.basis f_sym)) +
        2 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)) := by
    let g₁ := projOntoBasis (erdosRenyi n) hV1.basis (testExpectation (runDistinguisher Asym n))
    let g₂ := projOntoBasis (erdosRenyi n) hV1.basis f_sym
    let h₁ : GraphBits n → ℝ := fun G ↦ g₁ G - expectPMF (erdosRenyi n) g₁
    let h₂ : GraphBits n → ℝ := fun G ↦ g₂ G - expectPMF (erdosRenyi n) g₂
    have hdiff_eq : h₁ = fun G ↦ h₂ G + (h₁ G - h₂ G) := funext fun G ↦ by ring
    have htri : l2NormPMF (erdosRenyi n) h₁ ≤
        l2NormPMF (erdosRenyi n) h₂ + l2NormPMF (erdosRenyi n) (fun G ↦ h₁ G - h₂ G) := by
      conv_lhs => rw [hdiff_eq]
      exact l2NormPMF_add_le (erdosRenyi n) h₂ (fun G ↦ h₁ G - h₂ G)
    have hproj_diff : (fun G ↦ g₁ G - g₂ G) =
        projOntoBasis (erdosRenyi n) hV1.basis
          (fun G ↦ testExpectation (runDistinguisher Asym n) G - f_sym G) := by
      funext G
      simp only [g₁, g₂, projOntoBasis_eq_sum, ← sum_sub_distrib, ← sub_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      congr 1
      simp only [innerPMF_eq_expectPMF, sub_mul, expectPMF_sub]
    have hvar_diff : l2NormPMF (erdosRenyi n) (fun G ↦ h₁ G - h₂ G) ≤
        l2NormPMF (erdosRenyi n) (fun G ↦ g₁ G - g₂ G) := by
      have hEsub : expectPMF (erdosRenyi n) (fun G ↦ g₁ G - g₂ G) =
          expectPMF (erdosRenyi n) g₁ - expectPMF (erdosRenyi n) g₂ := expectPMF_sub _ _ _
      refine le_of_sq_le_sq ?_ (l2NormPMF_nonneg _ _)
      rw [l2NormPMF_sq, l2NormPMF_sq]
      have hpt (G : GraphBits n) : (h₁ G - h₂ G) ^ 2 =
          (g₁ G - g₂ G) ^ 2 - 2 * (expectPMF (erdosRenyi n) (fun H ↦ g₁ H - g₂ H)) * (g₁ G - g₂ G) +
            expectPMF (erdosRenyi n) (fun H ↦ g₁ H - g₂ H) ^ 2 := by
        dsimp only [h₁, h₂]; rw [hEsub]; ring
      simp_rw [hpt, expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const]
      nlinarith [sq_nonneg (expectPMF (erdosRenyi n) (fun H ↦ g₁ H - g₂ H))]
    have hnorm_diff : l2NormPMF (erdosRenyi n) (fun G ↦ g₁ G - g₂ G) ≤
        2 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)) := by
      rw [hproj_diff]
      refine (l2NormPMF_projOntoBasis_le hV1.orthonormal _).trans ?_
      refine (l2NormPMF_le_lInfNorm _ _).trans ?_
      exact (lInfNorm_le_iff (by positivity)).mpr hLinf_sym
    have h1 : Real.sqrt (varPMF (erdosRenyi n) g₁) = l2NormPMF (erdosRenyi n) h₁ := rfl
    have h2 : Real.sqrt (varPMF (erdosRenyi n) g₂) = l2NormPMF (erdosRenyi n) h₂ := rfl
    rw [h1, h2]
    linarith [htri, hvar_diff, hnorm_diff]
  have hvar_fsym : Real.sqrt (varPMF (erdosRenyi n)
        (projOntoBasis (erdosRenyi n) hV1.basis f_sym)) ≤
      Real.sqrt (2 / Real.pi) * (1 + ε' / 8) :=
    (sqrt_var_proj_deg1_le_of_vertexSymmetric hn hfbound hfsym).trans
      (mul_le_mul_of_nonneg_left hsqrt_b (Real.sqrt_nonneg _))
  -- Combine all bounds!
  have hfam_nn : 0 ≤ familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
      (lowDegreeGraphs n 1 : Set (GraphBits n → ℝ)) := by
    have hsupp : (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))).support ⊆
        (erdosRenyi n).support := fun _ _ ↦ by simp [erdosRenyi_eq_uniform]
    have h0 : testAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n) 0 = 0 := by
      simp [testAdv_eq_div]
    exact h0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp _)
      ⟨0, (lowDegreeGraphs n 1).zero_mem, rfl⟩
  have hmain_prod : Real.sqrt (2 / Real.pi) * (1 + ε' / 8) *
        ((1 + ε' / 8) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)))) =
      (1 + ε' / 8) ^ 2 * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', hnR.ne']
  have hsq_le : (1 + ε' / 8) ^ 2 ≤ 1 + ε' / 2 := by nlinarith [sq_nonneg ε', hε'_le1]
  have hprod_le : Real.sqrt (varPMF (erdosRenyi n)
        (projOntoBasis (erdosRenyi n) hV1.basis (testExpectation (runDistinguisher Asym n)))) *
        familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
          (lowDegreeGraphs n 1 : Set (GraphBits n → ℝ)) ≤
      (Real.sqrt (2 / Real.pi) * (1 + ε' / 8) + 2 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ))) *
        ((1 + ε' / 8) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)))) :=
    mul_le_mul (hvar_tri.trans (add_le_add hvar_fsym le_rfl)) hldlr_b hfam_nn (by positivity)
  have hCterm : C * (n : ℝ) ^ (-(4 * α / 5 * (minVerticesForEdges 1 : ℝ))) *
        relDensityLInf (P_base n) (P_base n) ≤
      (ε' / 4) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) :=
    (mul_le_of_le_one_right (by positivity) hdens_self).trans hpert_s
  rw [add_mul, hmain_prod] at hprod_le
  have hlin : (1 +
    ε' / 8) ^ 2 * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) +
        (ε' / 4) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) +
        (ε' / 4) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) ≤
      (1 + ε) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) := by
    have hcoeff : (1 + ε' / 8) ^ 2 + ε' / 4 + ε' / 4 ≤ 1 + ε := by linarith
    have := mul_le_mul_of_nonneg_right hcoeff
      (by positivity : 0 ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ)))
    linarith
  linarith

/-- **Low-Degree Optimality for Planted Clique** (`thm:main-1`, `intro.tex:85-88`): assuming
`PlantedCliqueConjecture`, for every real $\alpha \in (0, 1/2)$ with $k = n^{1/2 - \alpha}$,
every constant $d \ge 1$, and every uniform strict PPT distinguisher $A$,
$$\mathrm{Adv}^{(G(n,1/2,k), G(n,1/2))}(A) \le
  (1 + o_n(1)) \cdot \mathrm{R}^{(G(n,1/2,k), G(n,1/2))}[\mathcal{F}_{\le d}].$$ -/
theorem thm_main_1 (hPC : PlantedCliqueConjecture)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) {d : ℕ} (hd : 1 ≤ d)
    (A : Cslib.Crypto.Distinguisher) (hA : IsPPT encBool A) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (runDistinguisher A n) ≤
      (1 + ε) * familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) := by
  intro ε hε
  have hcor := cor_ldlr_value hPC hα0 hα1 A hA (1 / 10) (by norm_num)
  have hldlr := claim_ldlr_exact hα0 hα1 hd
  have hldlr_lo : ∀ᶠ n : ℕ in atTop,
      (9 / 10 : ℝ) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ))) ≤
        familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) := by
    filter_upwards [eventually_ge_atTop 2,
      hldlr.eventually (lt_mem_nhds (by norm_num : (9 / 10 : ℝ) < 1))] with n hn hgt
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : 0 < ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ)) := by
      have := Real.rpow_pos_of_pos hnR ((1 : ℝ) / 2 - α); positivity
    exact (le_div_iff₀ hden).mp hgt.le
  -- Note `(11/10) / √π ≤ (9/10) / √2` since `121 * 2 = 242 < 81 * 3 < 81 * π`!
  have hconst : (1 + (1 : ℝ) / 10) / Real.sqrt Real.pi ≤ (9 / 10 : ℝ) / Real.sqrt 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      div_le_div_iff₀ Real.pi_pos (by norm_num)]
    nlinarith
  filter_upwards [eventually_ge_atTop 2, hcor, hldlr_lo] with n hn h1 h2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfam_nn : 0 ≤ familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
      (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) := by
    have hsupp : (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))).support ⊆
        (erdosRenyi n).support := fun _ _ ↦ by simp [erdosRenyi_eq_uniform]
    have h0 : testAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n) 0 = 0 := by
      simp [testAdv_eq_div]
    exact h0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp _)
      ⟨0, (lowDegreeGraphs n d).zero_mem, rfl⟩
  have hmid : (1 +
    (1 : ℝ) / 10) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) ≤
      (9 / 10 : ℝ) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ))) := by
    have hrew1 : (1 +
      (1 : ℝ) / 10) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) =
        ((1 + (1 : ℝ) / 10) / Real.sqrt Real.pi) * (((n : ℝ) ^ ((1 : ℝ) / 2 -
          α)) ^ 2 / (n : ℝ)) := by
      ring
    have hrew2 : (9 / 10 : ℝ) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt 2 * (n : ℝ))) =
        ((9 / 10 : ℝ) / Real.sqrt 2) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (n : ℝ)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right hconst (by positivity)
  calc algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
          (runDistinguisher A n)
      ≤ familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) := h1.trans (hmid.trans h2)
    _ ≤ (1 + ε) * familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) :=
        le_mul_of_one_le_left hfam_nn (by linarith)

/-- **Hirahara–Shimizu Planted Clique Advantage Bound** (`thm:hirahara`, `intro.tex:28-31`):
assuming `PlantedCliqueConjecture`, for every real $\alpha \in (0, 1/2)$ with
$k = n^{1/2 - \alpha}$, every $\gamma > 0$, and every uniform strict PPT distinguisher $A$,
$$\mathrm{Adv}^{(G(n,1/2,k), G(n,1/2))}(A) = O\left(n^\gamma \cdot \frac{k^2}{n}\right).$$ -/
theorem thm_hirahara (hPC : PlantedCliqueConjecture)
    {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hγ : 0 < γ)
    (A : Cslib.Crypto.Distinguisher) (hA : IsPPT encBool A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
        (runDistinguisher A n) ≤
      C * (n : ℝ) ^ γ * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (n : ℝ)) := by
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 2, cor_ldlr_value hPC hα0 hα1 A hA 1 zero_lt_one]
    with n hn hcor
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hng : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn1 hγ.le
  have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have h1 : (1 + (1 : ℝ)) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) ≤
      2 * (n : ℝ) ^ γ * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (n : ℝ)) := by
    have hrew : (1 +
      (1 : ℝ)) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) =
        (2 / Real.sqrt Real.pi) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (n : ℝ)) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : 2 / Real.sqrt Real.pi ≤ 2 := div_le_self (by norm_num) hpi1
    nlinarith
  exact hcor.trans h1

end VanillaPlantedClique

end Papers.arxiv_2505_01990
