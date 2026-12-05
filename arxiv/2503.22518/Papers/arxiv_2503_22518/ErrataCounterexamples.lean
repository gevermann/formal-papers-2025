module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Rik
   Versendaal, "A limit theorem for the total progeny distribution of multi-type branching
   processes", arXiv:2503.22518, https://arxiv.org/abs/2503.22518v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22518.Defs
public import PaperLib.Combinatorics.Analytic.LagrangeGood

import Papers.arxiv_2503_22518.Lagrange
import Mathlib.Analysis.PSeries

/-!
# Boundary and Moment Counterexamples (`arXiv:2503.22518`)

Compiling counterexamples on genuine discrete-time multi-type Galton–Watson branching processes
illustrating the exact boundary hypotheses required by the statements and proof steps of
Hoogendijk, Kryven, and Versendaal (`arXiv:2503.22518`):
- Boundary simplex direction `ρ = (1, 0)` with root distribution `p = (0, 1)` where
  `P(T = n_N) = 0` for all `N` while `-Γ(ρ) = -1`.
- Zero-coordinate total progeny vector `n = (1, 0)` where `∏_i n_i = 0` causes `1 / ∏_i n_i`
  and `n - 1` in `ℕ^m` to degenerate while `P(T = n) = exp(-2) > 0`.
- Offspring distribution whose moment generating function is finite only on the open ball
  `(-log 2, log 2)` (`OffspringAssumption`), refuting Section 3.3's direct interior-minimizer
  and tilted-variance proof step (while Theorem 2.3 itself holds under `OffspringAssumption` and
  `hρ_pos` via finite truncation): the shifted generating function `ϕ` attains its minimum on
  `(-∞, log 2]` at the boundary point `τ = log 2` with strictly negative tilted mean and divergent
  tilted variance.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_22518.counterexample_boundary_simplex_zero_root_prob`: boundary simplex
  direction `ρ = (1, 0)` and orthogonal root `p = (0, 1)`.
- `Papers.arxiv_2503_22518.counterexample_arborescent_lagrange_zero_coord`: zero-coordinate
  degeneracy of the `1 / ∏_i n_i` prefactor and `n - 1` shift on `n = (1, 0)`.
- `Papers.arxiv_2503_22518.counterexample_local_ball_mgf_boundary_minimizer`: local-ball MGF
  finiteness with boundary minimizer `τ = log 2`, negative tilted mean, and divergent variance.

## Source correspondence

`mixing_in_multitype_bps.tex`:
- `\label{thm:main_theorem}` (lines 169–187): `counterexample_boundary_simplex_zero_root_prob`.
- `\label{lem:arborescent_good_lagrange}` (lines 245–251):
  `counterexample_arborescent_lagrange_zero_coord`.
- `\label{ass:offspring_assumptions}` and Section 3.3 proof step (`lines 423–500`):
  `counterexample_local_ball_mgf_boundary_minimizer`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2503_22518

/-! ### Shared Poisson and simplex helpers -/

private lemma hasSum_ofReal_one {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hsum : HasSum f 1) :
    HasSum (fun x ↦ ENNReal.ofReal (f x)) 1 := by
  refine ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp ?_)
  convert hsum using 1
  · ext x
    exact Real.coe_toNNReal (f x) (hf x)
  · rfl

private lemma summable_pow_div_factorial (x : ℝ) :
    Summable fun l : ℕ ↦ x ^ l / (l.factorial : ℝ) :=
  NormedSpace.expSeries_div_summable x

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun l : ℕ ↦ x ^ l / (l.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_poissonOne_real :
    HasSum (fun l : ℕ ↦ Real.exp (-1) / (l.factorial : ℝ)) 1 := by
  have h1 := (hasSum_pow_div_factorial 1).mul_left (Real.exp (-1))
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hexp] at h1
  refine h1.congr fun l ↦ ?_
  simp [div_eq_mul_inv]

private def poissonOnePMF : PMF ℕ :=
  ⟨fun l ↦ ENNReal.ofReal (Real.exp (-1) / (l.factorial : ℝ)),
    hasSum_ofReal_one
      (fun _ ↦ div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
      hasSum_poissonOne_real⟩

private lemma poissonOnePMF_apply_toReal (l : ℕ) :
    (poissonOnePMF l).toReal = Real.exp (-1) / (l.factorial : ℝ) :=
  ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))

private lemma poissonOnePMF_apply_toReal_pos (l : ℕ) :
    0 < (poissonOnePMF l).toReal := by
  rw [poissonOnePMF_apply_toReal]
  exact div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos l))

private lemma summable_poissonOne_mul_exp (t : ℝ) :
    Summable fun l : ℕ ↦ (poissonOnePMF l).toReal * Real.exp (t * (l : ℝ)) := by
  refine ((summable_pow_div_factorial (Real.exp t)).mul_left (Real.exp (-1))).congr fun l ↦ ?_
  rw [poissonOnePMF_apply_toReal, mul_comm t (l : ℝ), Real.exp_nat_mul]
  ring

private lemma marginalMGF_poissonOne (t : ℝ) :
    marginalMGF poissonOnePMF t = Real.exp (Real.exp t - 1) := by
  rw [marginalMGF_def]
  have hsum : HasSum (fun l : ℕ ↦ (poissonOnePMF l).toReal * Real.exp (t * (l : ℝ)))
      (Real.exp (-1) * Real.exp (Real.exp t)) := by
    refine ((hasSum_pow_div_factorial (Real.exp t)).mul_left (Real.exp (-1))).congr_fun
      fun l ↦ ?_
    rw [poissonOnePMF_apply_toReal, mul_comm t (l : ℝ), Real.exp_nat_mul]
    ring
  rw [hsum.tsum_eq, ← Real.exp_add]
  ring_nf

private def poissonTwoType : Fin 2 → Fin 2 → PMF ℕ :=
  fun _ _ ↦ poissonOnePMF

private lemma strongOffspring_poissonTwoType :
    StrongOffspringAssumption poissonTwoType :=
  ⟨fun lam _ j ↦ summable_poissonOne_mul_exp (lam j),
    fun _ _ l ↦ poissonOnePMF_apply_toReal_pos l⟩

private def vertexSimplexFin2 (i : Fin 2) : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.single i 1
  nonneg j := by
    by_cases hji : j = i
    · subst hji; simp
    · simp [Ne.symm hji]
  total := by simp

private lemma vertexSimplexFin2_weights_self (i : Fin 2) :
    (vertexSimplexFin2 i).weights i = 1 := by
  simp [vertexSimplexFin2]

private lemma vertexSimplexFin2_weights_ne {i j : Fin 2} (hji : j ≠ i) :
    (vertexSimplexFin2 i).weights j = 0 := by
  simp [vertexSimplexFin2, Ne.symm hji]

/-! ### 1. Boundary simplex direction with orthogonal root -/

private lemma rateFunction_poissonTwoType_vertexZero :
    rateFunction poissonTwoType (vertexSimplexFin2 0) = 1 := by
  rw [strongOffspring_poissonTwoType.toGlobalMGFSupportTwo.rateFunction_eq_sSup_range]
  let f : (Fin 2 → ℝ) → ℝ := fun lam ↦
    (∑ j : Fin 2, lam j * (vertexSimplexFin2 0).weights j) -
      ∑ k : Fin 2, (vertexSimplexFin2 0).weights k * Real.log (offspringMGF poissonTwoType k lam)
  change sSup (Set.range f) = 1
  have hf_eq : ∀ lam : Fin 2 → ℝ,
      f lam = (lam 0 + 1 - Real.exp (lam 0)) + (1 - Real.exp (lam 1)) := fun lam ↦ by
    dsimp only [f]
    rw [Fin.sum_univ_two, Fin.sum_univ_two,
      vertexSimplexFin2_weights_self 0,
      vertexSimplexFin2_weights_ne (by decide : (1 : Fin 2) ≠ 0),
      strongOffspring_poissonTwoType.offspringMGF_eq_prod 0 lam,
      Fin.prod_univ_two]
    dsimp only [poissonTwoType]
    rw [marginalMGF_poissonOne, marginalMGF_poissonOne, ← Real.exp_add, Real.log_exp]
    ring
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨f 0, ⟨0, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨lam, rfl⟩
    rw [hf_eq]
    have h0 : lam 0 + 1 ≤ Real.exp (lam 0) := Real.add_one_le_exp (lam 0)
    have h1 : 0 < Real.exp (lam 1) := Real.exp_pos (lam 1)
    linarith
  · intro w hw
    have hpos : 0 < min (1 / 2 : ℝ) ((1 - w) / 2) := lt_min (by norm_num) (by linarith)
    let lam : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else Real.log (min (1 / 2) ((1 - w) / 2))
    refine ⟨f lam, ⟨lam, rfl⟩, ?_⟩
    rw [hf_eq]
    have hlam0 : lam 0 = 0 := rfl
    have hlam1 : lam 1 = Real.log (min (1 / 2) ((1 - w) / 2)) := rfl
    rw [hlam0, hlam1, Real.exp_zero, Real.exp_log hpos]
    have hmin : min (1 / 2 : ℝ) ((1 - w) / 2) ≤ (1 - w) / 2 := min_le_right _ _
    linarith

/-- On a two-type unit-rate Poisson branching process satisfying `StrongOffspringAssumption`,
taking the boundary simplex direction `ρ = (1, 0)`, root type distribution `p = (0, 1)`, and
sequence `n_N = (N + 1, 0)` satisfies `SequenceAssumption`, yet `P(T = n_N) = 0` for every `N`
while `Γ(ρ) = 1` (so `(1 / |n_N|) log P(T = n_N)` is undefined rather than converging to `-1`). -/
theorem counterexample_boundary_simplex_zero_root_prob :
    ∃ (μ : Fin 2 → Fin 2 → PMF ℕ) (p ρ : StdSimplex ℝ (Fin 2)) (nSeq : ℕ → (Fin 2 → ℕ)),
      (∀ (k j : Fin 2) (l : ℕ), (μ k j l).toReal = Real.exp (-1) / (l.factorial : ℝ)) ∧
      p.weights 0 = 0 ∧ p.weights 1 = 1 ∧
      ρ.weights 0 = 1 ∧ ρ.weights 1 = 0 ∧
      (∀ N : ℕ, nSeq N = fun i : Fin 2 ↦ if i = 0 then N + 1 else 0) ∧
      StrongOffspringAssumption μ ∧
      OffspringAssumption μ ∧
      SequenceAssumption nSeq ρ ∧
      (∀ N : ℕ, totalProgenyProb μ p (nSeq N) = 0) ∧
      rateFunction μ ρ = 1 := by
  let p := vertexSimplexFin2 1
  let ρ := vertexSimplexFin2 0
  let nSeq : ℕ → (Fin 2 → ℕ) := fun N i ↦ if i = 0 then N + 1 else 0
  have hSeq : SequenceAssumption nSeq ρ := by
    refine ⟨?_, 0, le_rfl, fun N ↦ ?_⟩
    · have hsz : (fun N ↦ totalSize (nSeq N)) = fun N ↦ N + 1 := by
        ext N
        simp [totalSize_def, nSeq]
      rw [hsz]
      exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    · have hzero : (fun j : Fin 2 ↦
          (nSeq N j : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights j) = 0 := by
        ext j
        fin_cases j <;> simp [nSeq, ρ, totalSize_def, vertexSimplexFin2]
      rw [hzero]
      simp
  have hprob : ∀ N : ℕ, totalProgenyProb poissonTwoType p (nSeq N) = 0 := by
    intro N
    rw [totalProgenyProb_def, Fin.sum_univ_two,
      vertexSimplexFin2_weights_ne (by decide : (0 : Fin 2) ≠ 1),
      vertexSimplexFin2_weights_self 1, zero_mul, zero_add, one_mul,
      totalProgenyProbAtRoot_def]
    have hemp : totalProgenyAtRootEvent poissonTwoType 1 (nSeq N) = ∅ := by
      ext ω
      simp only [totalProgenyAtRootEvent_def, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro g _ hsum
      have h1 := congrFun hsum 1
      simp only [Finset.sum_apply] at h1
      have hle : branchingProcess poissonTwoType 1 0 ω 1 ≤
          ∑ t ∈ Finset.range (g + 1), branchingProcess poissonTwoType 1 t ω 1 :=
        Finset.single_le_sum (f := fun t ↦ branchingProcess poissonTwoType 1 t ω 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ g))
      rw [h1, branchingProcess_zero] at hle
      simp [nSeq] at hle
    rw [hemp, measureReal_empty]
  have hrate : rateFunction poissonTwoType ρ = 1 := rateFunction_poissonTwoType_vertexZero
  exact ⟨poissonTwoType, p, ρ, nSeq,
    fun _ _ l ↦ poissonOnePMF_apply_toReal l,
    vertexSimplexFin2_weights_ne (by decide : (0 : Fin 2) ≠ 1),
    vertexSimplexFin2_weights_self 1,
    vertexSimplexFin2_weights_self 0,
    vertexSimplexFin2_weights_ne (by decide : (1 : Fin 2) ≠ 0),
    fun _ ↦ rfl,
    strongOffspring_poissonTwoType,
    strongOffspring_poissonTwoType.toOffspringAssumption,
    hSeq, hprob, hrate⟩

/-! ### 2. Zero coordinates in arborescent Lagrange inversion -/

/-- For the two-type unit-rate Poisson branching process with root concentrated at type `0`
(`p = (1, 0)`) and total progeny vector `n = (1, 0)`, the coordinate `n 1 = 0` makes the product
`∏_i n_i = 0` vanish (so `1 / ∏_i n_i` divides by zero and `n - 1` lies outside `ℕ^m`), whereas
`P(T = (1, 0)) = exp(-2) > 0`. -/
theorem counterexample_arborescent_lagrange_zero_coord :
    ∃ (μ : Fin 2 → Fin 2 → PMF ℕ) (p : StdSimplex ℝ (Fin 2)) (n : Fin 2 → ℕ),
      (∀ (k j : Fin 2) (l : ℕ), (μ k j l).toReal = Real.exp (-1) / (l.factorial : ℝ)) ∧
      p.weights 0 = 1 ∧ p.weights 1 = 0 ∧
      n = ![1, 0] ∧
      StrongOffspringAssumption μ ∧
      OffspringAssumption μ ∧
      (∏ i : Fin 2, (n i : ℝ)) = 0 ∧
      n 1 = 0 ∧
      totalProgenyProb μ p n = Real.exp (-2) ∧
      0 < totalProgenyProb μ p n := by
  let p := vertexSimplexFin2 0
  let n : Fin 2 → ℕ := ![1, 0]
  have h0 : ∀ i j : Fin 2, 0 < (poissonTwoType i j 0).toReal :=
    fun _ _ ↦ poissonOnePMF_apply_toReal_pos 0
  have hprob : totalProgenyProb poissonTwoType p n = Real.exp (-2) := by
    rw [totalProgenyProb_eq_sum_goodLagrange poissonTwoType h0 p n, Fin.sum_univ_two,
      vertexSimplexFin2_weights_self 0,
      vertexSimplexFin2_weights_ne (by decide : (1 : Fin 2) ≠ 0),
      one_mul, zero_mul, add_zero]
    let α : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm n
    have hα_eq : α = Finsupp.single 0 1 := by
      ext j
      fin_cases j <;> simp [α, n]
    change MvPowerSeries.coeff α
      (MvPowerSeries.X 0 *
        (MvPowerSeries.goodLagrangeJacobian (offspringPGF poissonTwoType)
          (fun i ↦ isUnit_constantCoeff_offspringPGF (h0 i))).det *
        ∏ i : Fin 2, offspringPGF poissonTwoType i ^ (n i)) = Real.exp (-2)
    rw [mul_assoc (MvPowerSeries.X 0), hα_eq, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    simp only [le_rfl, ↓reduceIte, tsub_self, one_mul,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, RingHom.map_det]
    have hmat : MvPowerSeries.constantCoeff.mapMatrix
        (MvPowerSeries.goodLagrangeJacobian (offspringPGF poissonTwoType)
          (fun i ↦ isUnit_constantCoeff_offspringPGF (h0 i))) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      simp [Matrix.map_apply, MvPowerSeries.goodLagrangeJacobian_apply, Matrix.one_apply]
    rw [hmat, Matrix.det_one, one_mul, Fin.prod_univ_two, map_mul, map_pow, map_pow]
    dsimp only [n]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      pow_one, pow_zero, mul_one, constantCoeff_offspringPGF, Fin.prod_univ_two]
    simp only [poissonTwoType, poissonOnePMF_apply_toReal, Nat.factorial_zero, Nat.cast_one,
      div_one, ← Real.exp_add]
    norm_num
  exact ⟨poissonTwoType, p, n,
    fun _ _ l ↦ poissonOnePMF_apply_toReal l,
    vertexSimplexFin2_weights_self 0,
    vertexSimplexFin2_weights_ne (by decide : (1 : Fin 2) ≠ 0),
    rfl,
    strongOffspring_poissonTwoType,
    strongOffspring_poissonTwoType.toOffspringAssumption,
    by simp [n, Fin.prod_univ_two],
    by simp [n],
    hprob,
    hprob ▸ Real.exp_pos (-2)⟩

/-! ### 3. Local-ball MGF finiteness vs. boundary minimizer -/

private def boundaryWeight (l : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ l / ((l + 1 : ℝ) ^ 3)

private lemma boundaryWeight_pos (l : ℕ) : 0 < boundaryWeight l := by
  dsimp only [boundaryWeight]
  positivity

private lemma summable_boundaryWeight : Summable boundaryWeight := by
  refine Summable.of_nonneg_of_le (fun l ↦ (boundaryWeight_pos l).le) (fun l ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
  dsimp only [boundaryWeight]
  have hden : (1 : ℝ) ≤ (l + 1 : ℝ) ^ 3 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) l])
  exact div_le_self (pow_nonneg (by norm_num) l) hden

private def boundaryNormConst : ℝ :=
  (∑' l : ℕ, boundaryWeight l)⁻¹

private lemma boundaryNormConst_pos : 0 < boundaryNormConst := by
  dsimp only [boundaryNormConst]
  rw [inv_pos]
  exact lt_of_lt_of_le (boundaryWeight_pos 0)
    (summable_boundaryWeight.le_tsum 0 (fun l _ ↦ (boundaryWeight_pos l).le))

private lemma hasSum_boundaryPMF_real :
    HasSum (fun l : ℕ ↦ boundaryNormConst * boundaryWeight l) 1 := by
  have hsum := summable_boundaryWeight.hasSum.mul_left boundaryNormConst
  have hZ_ne : (∑' l : ℕ, boundaryWeight l) ≠ 0 :=
    (inv_pos.mp boundaryNormConst_pos).ne'
  rwa [boundaryNormConst, inv_mul_cancel₀ hZ_ne] at hsum

private def boundaryMGFPMF : PMF ℕ :=
  ⟨fun l ↦ ENNReal.ofReal (boundaryNormConst * boundaryWeight l),
    hasSum_ofReal_one
      (fun l ↦ mul_nonneg boundaryNormConst_pos.le (boundaryWeight_pos l).le)
      hasSum_boundaryPMF_real⟩

private lemma boundaryMGFPMF_apply_toReal (l : ℕ) :
    (boundaryMGFPMF l).toReal = boundaryNormConst * ((2 : ℝ)⁻¹ ^ l / ((l + 1 : ℝ) ^ 3)) :=
  ENNReal.toReal_ofReal (mul_nonneg boundaryNormConst_pos.le (boundaryWeight_pos l).le)

private lemma boundaryMGFPMF_apply_toReal_pos (l : ℕ) :
    0 < (boundaryMGFPMF l).toReal := by
  rw [boundaryMGFPMF_apply_toReal]
  exact mul_pos boundaryNormConst_pos (boundaryWeight_pos l)

private lemma boundaryMGFPMF_mul_exp_shift_at_logTwo (l : ℕ) :
    (boundaryMGFPMF l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1)) =
      (boundaryNormConst / 2) / ((l + 1 : ℝ) ^ 3) := by
  rw [boundaryMGFPMF_apply_toReal, mul_sub, mul_one, Real.exp_sub, Real.exp_log (by norm_num),
    mul_comm (Real.log 2) (l : ℝ), Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hinv : (2 : ℝ)⁻¹ ^ l * (2 : ℝ) ^ l = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  calc boundaryNormConst * ((2 : ℝ)⁻¹ ^ l / ((l + 1 : ℝ) ^ 3)) * ((2 : ℝ) ^ l / 2)
      = (boundaryNormConst / 2) * ((2 : ℝ)⁻¹ ^ l * (2 : ℝ) ^ l) / ((l + 1 : ℝ) ^ 3) := by ring
    _ = (boundaryNormConst / 2) / ((l + 1 : ℝ) ^ 3) := by rw [hinv, mul_one]

private lemma summable_inv_cube_shift :
    Summable fun l : ℕ ↦ (1 : ℝ) / ((l + 1 : ℝ) ^ 3) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
    (fun a b (hab : a + 1 = b + 1) ↦ by omega)
  refine h.congr fun l ↦ ?_
  simp [Function.comp_apply]

private lemma summable_inv_sq_shift :
    Summable fun l : ℕ ↦ (1 : ℝ) / ((l + 1 : ℝ) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    (fun a b (hab : a + 1 = b + 1) ↦ by omega)
  refine h.congr fun l ↦ ?_
  simp [Function.comp_apply]

private lemma not_summable_inv_shift :
    ¬ Summable fun l : ℕ ↦ (1 : ℝ) / ((l + 1 : ℝ)) := by
  intro hsum
  have h' : Summable fun n : ℕ ↦ (n : ℝ)⁻¹ := by
    rw [← summable_nat_add_iff 1]
    refine hsum.congr fun n ↦ ?_
    simp [one_div]
  exact Real.not_summable_natCast_inv h'

private lemma summable_boundary_at_logTwo :
    Summable fun l : ℕ ↦
      (boundaryMGFPMF l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1)) := by
  refine (summable_inv_cube_shift.mul_left (boundaryNormConst / 2)).congr fun l ↦ ?_
  rw [boundaryMGFPMF_mul_exp_shift_at_logTwo]
  ring

private lemma summable_boundary_weighted_at_logTwo :
    Summable fun l : ℕ ↦
      (boundaryMGFPMF l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1)) * ((l : ℝ) - 1) := by
  refine Summable.of_norm_bounded (g := fun l : ℕ ↦
      (boundaryNormConst / 2) * ((1 : ℝ) / ((l + 1 : ℝ) ^ 2)))
    (summable_inv_sq_shift.mul_left _) fun l ↦ ?_
  rw [boundaryMGFPMF_mul_exp_shift_at_logTwo, Real.norm_eq_abs, abs_mul,
    abs_of_pos (div_pos (div_pos boundaryNormConst_pos (by norm_num)) (by positivity))]
  have hlin : |(l : ℝ) - 1| ≤ (l + 1 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) l]
  have hnonneg : 0 ≤ (boundaryNormConst / 2) / ((l + 1 : ℝ) ^ 3) :=
    div_nonneg (div_nonneg boundaryNormConst_pos.le (by norm_num)) (by positivity)
  calc ((boundaryNormConst / 2) / ((l + 1 : ℝ) ^ 3)) * |(l : ℝ) - 1|
      ≤ ((boundaryNormConst / 2) / ((l + 1 : ℝ) ^ 3)) * (l + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hlin hnonneg
    _ = (boundaryNormConst / 2) * ((1 : ℝ) / ((l + 1 : ℝ) ^ 2)) := by
        have hne : (l + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hne]

private lemma tsum_boundary_weighted_at_logTwo_neg :
    (∑' l : ℕ,
      (boundaryMGFPMF l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1)) * ((l : ℝ) - 1)) < 0 := by
  simp_rw [boundaryMGFPMF_mul_exp_shift_at_logTwo]
  have hfactor : (∑' l : ℕ, ((boundaryNormConst / 2) / ((l + 1 : ℝ) ^ 3)) * ((l : ℝ) - 1)) =
      (boundaryNormConst / 2) * ∑' l : ℕ, ((l : ℝ) - 1) / ((l + 1 : ℝ) ^ 3) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    ring
  rw [hfactor]
  refine mul_neg_of_pos_of_neg (div_pos boundaryNormConst_pos (by norm_num)) ?_
  have hsum_raw : Summable fun l : ℕ ↦ ((l : ℝ) - 1) / ((l + 1 : ℝ) ^ 3) := by
    have h := summable_boundary_weighted_at_logTwo.mul_left ((boundaryNormConst / 2)⁻¹)
    have hne : boundaryNormConst ≠ 0 := boundaryNormConst_pos.ne'
    refine h.congr fun l ↦ ?_
    rw [boundaryMGFPMF_mul_exp_shift_at_logTwo]
    field_simp [hne]
  rw [← hsum_raw.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  have htail_le : (∑' k : ℕ, (((k + 2 : ℕ) : ℝ) - 1) / (((k + 2 : ℕ) : ℝ) + 1) ^ 3) ≤ 1 / 2 := by
    have htel : HasSum (fun k : ℕ ↦ 1 / ((k + 2 : ℝ)) - 1 / ((k + 3 : ℝ))) (1 / 2) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 / ((k + 2 : ℝ)) - 1 / ((k + 3 : ℝ)))) =
            fun N : ℕ ↦ 1 / 2 - 1 / ((N + 2 : ℝ)) := by
          ext N
          have h := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) N
          convert h using 2 <;> push_cast <;> ring
        rw [hpart]
        have hlim : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) - 1 / (((N + 1 : ℕ) : ℝ) + 1))
            atTop (nhds (1 / 2)) := by
          have h0 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
          rwa [sub_zero] at h0
        refine hlim.congr fun N ↦ ?_
        push_cast
        ring
      · intro k
        have h1 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
        have h2 : (k + 2 : ℝ) ≤ (k + 3 : ℝ) := by linarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    rw [← htel.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 2).mpr hsum_raw) htel.summable
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hnum : (((k + 2 : ℕ) : ℝ) - 1) = (k + 1 : ℝ) := by push_cast; ring
    have hden : (((k + 2 : ℕ) : ℝ) + 1) = (k + 3 : ℝ) := by push_cast; ring
    rw [hnum, hden]
    have hdiff : 1 / (k + 2 : ℝ) - 1 / (k + 3 : ℝ) = 1 / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
      have hne2 : (k + 2 : ℝ) ≠ 0 := by positivity
      have hne3 : (k + 3 : ℝ) ≠ 0 := by positivity
      field_simp [hne2, hne3]
      ring
    rw [hdiff]
    have hpos_den : 0 < (k + 3 : ℝ) ^ 3 := by positivity
    rw [div_le_div_iff₀ hpos_den (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  norm_num at htail_le ⊢
  linarith

private lemma not_summable_boundary_gt_logTwo {t : ℝ} (ht : Real.log 2 < t) :
    ¬ Summable fun l : ℕ ↦ (boundaryMGFPMF l).toReal * Real.exp (t * ((l : ℝ) - 1)) := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  let q : ℝ := (2 : ℝ)⁻¹ * Real.exp t
  have hq_gt : 1 < q := by
    have h2 : (2 : ℝ) < Real.exp t := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp t := Real.exp_lt_exp.mpr ht
    dsimp only [q]
    linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  let δ : ℝ := q - 1
  have hδ : 0 < δ := sub_pos.mpr hq_gt
  let B : ℝ := boundaryNormConst * Real.exp (-t) * (δ ^ 4 / (24 * q ^ 4))
  have hB : 0 < B := by
    dsimp only [B]
    exact mul_pos (mul_pos boundaryNormConst_pos (Real.exp_pos _))
      (div_pos (pow_pos hδ 4) (by positivity))
  have hge : ∀ l : ℕ, B ≤ (boundaryMGFPMF l).toReal * Real.exp (t * ((l : ℝ) - 1)) := by
    intro l
    have hterm : (boundaryMGFPMF l).toReal * Real.exp (t * ((l : ℝ) - 1)) =
        boundaryNormConst * Real.exp (-t) * (q ^ l / ((l + 1 : ℝ) ^ 3)) := by
      rw [boundaryMGFPMF_apply_toReal, mul_sub, mul_one, Real.exp_sub, Real.exp_neg,
        mul_comm t (l : ℝ), Real.exp_nat_mul]
      dsimp only [q]
      rw [mul_pow]
      ring
    rw [hterm]
    dsimp only [B]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg boundaryNormConst_pos.le (Real.exp_nonneg _))
    have hpow4 : (δ ^ 4 / 24) * ((l + 1 : ℝ) ^ 4) ≤ q ^ (l + 4) := by
      have hbin : δ ^ 4 * ((l + 4).choose 4 : ℝ) ≤ (1 + δ) ^ (l + 4) := by
        rw [add_comm 1 δ, add_pow]
        have hmem : 4 ∈ Finset.range (l + 5) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum
          (f := fun k ↦ δ ^ k * 1 ^ (l + 4 - k) * ((l + 4).choose k : ℝ))
          (fun k _ ↦ by positivity) hmem
        simpa only [one_pow, mul_one, Nat.add_sub_cancel] using hle
      have hchoose : ((l + 1 : ℝ) ^ 4) ≤ 24 * ((l + 4).choose 4 : ℝ) := by
        have hnat : (l + 1) ^ 4 ≤ 24 * (l + 4).choose 4 := by
          have hdesc : (l + 4).choose 4 * 24 = (l + 4) * (l + 3) * (l + 2) * (l + 1) := by
            have := Nat.descFactorial_eq_factorial_mul_choose (l + 4) 4
            simp [Nat.descFactorial_succ, Nat.factorial] at this
            linarith
          have h4 : (l + 1) ^ 4 ≤ (l + 4) * (l + 3) * (l + 2) * (l + 1) := by
            calc (l + 1) ^ 4 = (l + 1) * (l + 1) * (l + 1) * (l + 1) := by ring
              _ ≤ (l + 4) * (l + 3) * (l + 2) * (l + 1) := by gcongr <;> omega
          linarith
        exact_mod_cast hnat
      have hq1 : 1 + δ = q := by dsimp only [δ]; ring
      rw [hq1] at hbin
      have hmul := mul_le_mul_of_nonneg_left hchoose (pow_nonneg hδ.le 4)
      linarith
    have hl1_pos : (0 : ℝ) < (l + 1 : ℝ) ^ 3 := by positivity
    rw [div_le_div_iff₀ (by positivity) hl1_pos]
    have hpow_split : q ^ (l + 4) = q ^ l * q ^ 4 := pow_add q l 4
    have hl_ge_one : (1 : ℝ) ≤ (l + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
    have h4_le : ((l + 1 : ℝ) ^ 3) ≤ ((l + 1 : ℝ) ^ 4) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right hl1_pos.le hl_ge_one
    nlinarith [pow_pos hδ 4, pow_pos hq_pos 4]
  have hlim_ge : B ≤ 0 := ge_of_tendsto' htend hge
  linarith

/-- An `m = 1` multi-type branching process whose offspring PMF satisfies
`P(X_{0,0} = l) = c · 2^{-l} / (l + 1)^3` satisfies `OffspringAssumption` with radius `log 2 > 0`,
has divergent MGF for all `t > log 2`, and attains the minimum of its shifted MGF `ϕ(t)` on
`(-∞, log 2]` at the boundary point `τ = log 2`, where the tilted mean is strictly negative (`< 0`)
and the tilted variance series diverges. -/
theorem counterexample_local_ball_mgf_boundary_minimizer :
    ∃ (μ : Fin 1 → Fin 1 → PMF ℕ) (c : ℝ),
      0 < c ∧
      (∀ l : ℕ, (μ 0 0 l).toReal = c * (2 : ℝ)⁻¹ ^ l / ((l + 1 : ℝ) ^ 3)) ∧
      OffspringAssumption μ ∧
      (∀ t : ℝ, Real.log 2 < t →
        ¬ Summable fun l : ℕ ↦ (μ 0 0 l).toReal * Real.exp (t * ((l : ℝ) - 1))) ∧
      (let phi : ℝ → ℝ := fun t ↦
        ∑' l : ℕ, (μ 0 0 l).toReal * Real.exp (t * ((l : ℝ) - 1))
       0 < phi (Real.log 2) ∧
       (∀ t : ℝ, t ≤ Real.log 2 → phi (Real.log 2) ≤ phi t) ∧
       (∑' l : ℕ,
         ((μ 0 0 l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1)) / phi (Real.log 2)) *
           ((l : ℝ) - 1)) < 0 ∧
       ¬ Summable fun l : ℕ ↦
         ((μ 0 0 l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1)) / phi (Real.log 2)) *
           ((l : ℝ) - 1) ^ 2) := by
  let μ : Fin 1 → Fin 1 → PMF ℕ := fun _ _ ↦ boundaryMGFPMF
  have hoff : OffspringAssumption μ := by
    refine ⟨⟨Real.log 2, Real.log_pos (by norm_num), fun lam hlam _ j ↦ ?_⟩,
      fun _ _ l ↦ boundaryMGFPMF_apply_toReal_pos l⟩
    fin_cases j
    have hlam0 : lam 0 < Real.log 2 := by
      have habs : |lam 0| ≤ ‖(WithLp.equiv 2 (Fin 1 → ℝ)).symm lam‖ := by
        simpa using PiLp.norm_apply_le ((WithLp.equiv 2 (Fin 1 → ℝ)).symm lam) 0
      exact lt_of_le_of_lt (le_abs_self (lam 0)) (lt_of_le_of_lt habs hlam)
    have hq_lt : (2 : ℝ)⁻¹ * Real.exp (lam 0) < 1 := by
      have hexp : Real.exp (lam 0) < 2 := by
        calc Real.exp (lam 0) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlam0
          _ = 2 := Real.exp_log (by norm_num)
      linarith
    refine Summable.of_nonneg_of_le
      (fun l ↦ mul_nonneg (boundaryMGFPMF_apply_toReal_pos l).le (Real.exp_nonneg _))
      (fun l ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left boundaryNormConst)
    dsimp only [μ]
    rw [boundaryMGFPMF_apply_toReal]
    change boundaryNormConst * ((2 : ℝ)⁻¹ ^ l / ((l + 1 : ℝ) ^ 3)) *
        Real.exp (lam 0 * (l : ℝ)) ≤
      boundaryNormConst * ((2 : ℝ)⁻¹ * Real.exp (lam 0)) ^ l
    rw [mul_comm (lam 0) (l : ℝ), Real.exp_nat_mul]
    have hden : (1 : ℝ) ≤ (l + 1 : ℝ) ^ 3 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) l])
    calc boundaryNormConst * ((2 : ℝ)⁻¹ ^ l / ((l + 1 : ℝ) ^ 3)) * Real.exp (lam 0) ^ l
        ≤ boundaryNormConst * ((2 : ℝ)⁻¹ ^ l / 1) * Real.exp (lam 0) ^ l := by
          gcongr
          exact boundaryNormConst_pos.le
      _ = boundaryNormConst * ((2 : ℝ)⁻¹ * Real.exp (lam 0)) ^ l := by
          rw [div_one, mul_pow]
          ring
  refine ⟨μ, boundaryNormConst, boundaryNormConst_pos,
    fun l ↦ by dsimp only [μ]; rw [boundaryMGFPMF_apply_toReal]; ring,
    hoff,
    fun _ ht ↦ not_summable_boundary_gt_logTwo ht,
    ?_⟩
  dsimp only
  let a : ℕ → ℝ := fun l ↦
    (boundaryMGFPMF l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1))
  let phi : ℝ → ℝ := fun t ↦
    ∑' l : ℕ, (boundaryMGFPMF l).toReal * Real.exp (t * ((l : ℝ) - 1))
  have hphi_pos : 0 < phi (Real.log 2) := by
    have ha0 : 0 < a 0 :=
      mul_pos (boundaryMGFPMF_apply_toReal_pos 0) (Real.exp_pos _)
    exact lt_of_lt_of_le ha0
      (summable_boundary_at_logTwo.le_tsum 0 fun l _ ↦
        mul_nonneg (boundaryMGFPMF_apply_toReal_pos l).le (Real.exp_nonneg _))
  have hphi_min : ∀ t : ℝ, t ≤ Real.log 2 → phi (Real.log 2) ≤ phi t := by
    intro t ht
    have hlin_sum : Summable fun l : ℕ ↦ a l + (t - Real.log 2) * (a l * ((l : ℝ) - 1)) :=
      summable_boundary_at_logTwo.add (summable_boundary_weighted_at_logTwo.mul_left _)
    have hpt : ∀ l : ℕ,
        a l + (t - Real.log 2) * (a l * ((l : ℝ) - 1)) ≤
          (boundaryMGFPMF l).toReal * Real.exp (t * ((l : ℝ) - 1)) := fun l ↦ by
      have hexp_split :
          (boundaryMGFPMF l).toReal * Real.exp (t * ((l : ℝ) - 1)) =
            a l * Real.exp ((t - Real.log 2) * ((l : ℝ) - 1)) := by
        dsimp only [a]
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [hexp_split]
      have ha_nn : 0 ≤ a l :=
        mul_nonneg (boundaryMGFPMF_apply_toReal_pos l).le (Real.exp_nonneg _)
      have hconv : 1 + (t - Real.log 2) * ((l : ℝ) - 1) ≤
          Real.exp ((t - Real.log 2) * ((l : ℝ) - 1)) := by
        linarith [Real.add_one_le_exp ((t - Real.log 2) * ((l : ℝ) - 1))]
      calc a l + (t - Real.log 2) * (a l * ((l : ℝ) - 1))
          = a l * (1 + (t - Real.log 2) * ((l : ℝ) - 1)) := by ring
        _ ≤ a l * Real.exp ((t - Real.log 2) * ((l : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hconv ha_nn
    have ht_sum : Summable fun l : ℕ ↦
        (boundaryMGFPMF l).toReal * Real.exp (t * ((l : ℝ) - 1)) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le
        (fun l ↦ mul_nonneg (boundaryMGFPMF_apply_toReal_pos (l + 1)).le (Real.exp_nonneg _))
        (fun l ↦ ?_)
        ((summable_nat_add_iff 1).mpr summable_boundary_at_logTwo)
      have hge1 : 0 ≤ (((l + 1 : ℕ) : ℝ) - 1) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) l]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (boundaryMGFPMF_apply_toReal_pos (l + 1)).le
      exact mul_le_mul_of_nonneg_right ht hge1
    have htsum_le := hlin_sum.tsum_le_tsum hpt ht_sum
    rw [summable_boundary_at_logTwo.tsum_add (summable_boundary_weighted_at_logTwo.mul_left _),
      tsum_mul_left] at htsum_le
    have hnonneg : 0 ≤ (t - Real.log 2) * ∑' l : ℕ, a l * ((l : ℝ) - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) tsum_boundary_weighted_at_logTwo_neg.le
    change (∑' l : ℕ, a l) + (t - Real.log 2) * ∑' l : ℕ, a l * ((l : ℝ) - 1) ≤ phi t at htsum_le
    change (∑' l : ℕ, a l) ≤ phi t
    linarith
  have hmean_neg : (∑' l : ℕ,
      ((boundaryMGFPMF l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1)) / phi (Real.log 2)) *
        ((l : ℝ) - 1)) < 0 := by
    have hrew : (∑' l : ℕ,
        ((boundaryMGFPMF l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1)) / phi (Real.log 2)) *
          ((l : ℝ) - 1)) =
        (phi (Real.log 2))⁻¹ * ∑' l : ℕ, a l * ((l : ℝ) - 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun l ↦ ?_
      dsimp only [a]
      ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hphi_pos) tsum_boundary_weighted_at_logTwo_neg
  have hvar_not_sum : ¬ Summable fun l : ℕ ↦
      ((boundaryMGFPMF l).toReal * Real.exp (Real.log 2 * ((l : ℝ) - 1)) / phi (Real.log 2)) *
        ((l : ℝ) - 1) ^ 2 := by
    intro hsum
    let K : ℝ := (boundaryNormConst / 2) / phi (Real.log 2)
    have hK : 0 < K := div_pos (div_pos boundaryNormConst_pos (by norm_num)) hphi_pos
    have hsum' : Summable fun l : ℕ ↦ K * (((l : ℝ) - 1) ^ 2 / ((l + 1 : ℝ) ^ 3)) := by
      refine hsum.congr fun l ↦ ?_
      rw [boundaryMGFPMF_mul_exp_shift_at_logTwo]
      dsimp only [K]
      ring
    have hsum'' : Summable fun l : ℕ ↦ ((l : ℝ) - 1) ^ 2 / ((l + 1 : ℝ) ^ 3) := by
      refine (hsum'.mul_left K⁻¹).congr fun l ↦ ?_
      field_simp [hK.ne']
    have hsum_shift := (summable_nat_add_iff 3).mpr hsum''
    have hinv_shift : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 4 : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
        (hsum_shift.mul_left 4)
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnum : (((k + 3 : ℕ) : ℝ) - 1) = (k + 2 : ℝ) := by push_cast; ring
      have hden : (((k + 3 : ℕ) : ℝ) + 1) = (k + 4 : ℝ) := by push_cast; ring
      rw [hnum, hden, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (k : ℝ)]
    have hinv_all : Summable fun l : ℕ ↦ (1 : ℝ) / ((l + 1 : ℝ)) := by
      rw [← summable_nat_add_iff 3]
      refine hinv_shift.congr fun k ↦ ?_
      push_cast
      ring_nf
    exact not_summable_inv_shift hinv_all
  exact ⟨hphi_pos, hphi_min, hmean_neg, hvar_not_sum⟩

end Papers.arxiv_2503_22518
