module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang
   Deng, "Complexity of normalized stochastic first-order methods with momentum under
   heavy-tailed noise", arXiv:2506.11214 (v2), https://arxiv.org/abs/2506.11214, DOI:
   https://doi.org/10.1287/moor.2025.1081. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.PowerNormHolder
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2506_11214.Defs
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Power-of-Norm Expansions, Filtration Disintegration, and Iterate Integrability

Reusable fractional power-of-norm inequalities, natural sample-filtration conditional expectation
disintegration, mean-zero heavy-tailed noise elimination, and measurability, deterministic ball
boundedness, and Bochner integrability of iterates and Lyapunov potentials for `arXiv:2506.11214v2`
(*Complexity of normalized stochastic first-order methods with momentum under heavy-tailed
noise*, Mathematics of Operations Research, DOI `10.1287/moor.2025.1081`), proved under standard
Lean axioms.

## Main declarations

- **Power-of-norm expansions & Young couplings**:
  `Papers.arxiv_2506_11214.norm_add_rpow_le_open_alpha`,
  `Papers.arxiv_2506_11214.norm_add_rpow_le_open_alpha_young`,
  `Papers.arxiv_2506_11214.norm_add_three_rpow_le`,
  `Papers.arxiv_2506_11214.norm_one_sub_smul_add_rpow_le`,
  `Papers.arxiv_2506_11214.two_mul_mul_le_young`.
- **Sample filtration & conditional expectation disintegration**:
  `Papers.arxiv_2506_11214.sampleFiltration`,
  `Papers.arxiv_2506_11214.sampleFiltration_le`,
  `Papers.arxiv_2506_11214.sampleFiltration_mono`,
  `Papers.arxiv_2506_11214.indep_sampleFiltration_succ`,
  `Papers.arxiv_2506_11214.integrable_integral_of_indep`,
  `Papers.arxiv_2506_11214.condExp_sampleFiltration_eq_integral`,
  `Papers.arxiv_2506_11214.integral_eq_integral_fiber`,
  `Papers.arxiv_2506_11214.integrable_of_fiber_norm_le`,
  `Papers.arxiv_2506_11214.integrable_of_fiber_bound`,
  `Papers.arxiv_2506_11214.integral_norm_add_rpow_le_of_integral_eq_zero`,
  `Papers.arxiv_2506_11214.integral_open_alpha_noise_le`.
- **Filtration measurability, deterministic boundedness & integrability of iterates**:
  measurability with respect to `sampleFiltration ξ k`, uniform deterministic closed-ball bounds,
  and `P`-integrability of objective values, gradient norms, `α`-th momentum estimation errors,
  and Lyapunov potentials `potentialSeq` for Polyak momentum (`polyakIter`, `polyakDir`),
  multi-extrapolated momentum (`multiExtrapIter`, `multiExtrapPoint`, `multiExtrapDir`), and
  recursive momentum (`recursiveIter`, `recursiveDir`).

## References

Read against `main.tex` (`arXiv:2506.11214v2`):
- Section 5 (`\label{sec:pf-man}`, lines 723–756):
  `\label{open-alpha}` (`norm_add_rpow_le_open_alpha`),
  `\label{open-alpha-2}` (`norm_add_rpow_le_open_alpha_young`).
- Section 5.1 (`main.tex`, lines 860–934):
  momentum contraction (`norm_one_sub_smul_add_rpow_le`), Young potential coupling
  (`two_mul_mul_le_young`), conditional noise elimination (`integral_open_alpha_noise_le`), and
  measurability/integrability of `(polyakIter, polyakDir)` and `potentialSeq`.
- Section 5.2 (`main.tex`, lines 1171–1278):
  mean-zero conditional expansion (`integral_norm_add_rpow_le_of_integral_eq_zero`) and
  measurability/integrability of `(multiExtrapIter, multiExtrapPoint, multiExtrapDir)` and
  `potentialSeq`.
- Section 5.3 (`main.tex`, lines 1429–1493):
  ternary norm-power bound (`norm_add_three_rpow_le`) and measurability/integrability of
  `(recursiveIter, recursiveDir)` and `potentialSeq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_11214

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace Topology

/-! ### Power-of-norm expansions, momentum contraction, and Young coupling -/

/-- Linearized fractional power-of-norm upper bound on `ℝⁿ`: for `1 < α ≤ 2` and all `u, v ∈ ℝⁿ`,
`‖u + v‖ ^ α ≤ ‖u‖ ^ α + α * ‖u‖ ^ (α - 2) * ⟪u, v⟫_ℝ + 2 * ‖v‖ ^ α`. -/
theorem norm_add_rpow_le_open_alpha {n : ℕ} {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖u + v‖ ^ α ≤ ‖u‖ ^ α + α * ‖u‖ ^ (α - 2) * ⟪u, v⟫_ℝ + 2 * ‖v‖ ^ α :=
  Optimization.norm_add_rpow_le_linear_add hα₁ hα₂ u v

/-- Parameterized Young-coupled fractional power-of-norm inequality on `ℝⁿ`: for `1 < α ≤ 2`,
`0 < c`, and all `u, v ∈ ℝⁿ`,
`‖u + v‖ ^ α ≤ (1 + c) * ‖u‖ ^ α + (2 + (α - 1) ^ (α - 1) * c ^ (1 - α)) * ‖v‖ ^ α`. -/
theorem norm_add_rpow_le_open_alpha_young {n : ℕ} {α c : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2)
    (hc : 0 < c) (u v : EuclideanSpace ℝ (Fin n)) :
    ‖u + v‖ ^ α ≤ (1 + c) * ‖u‖ ^ α + (2 + (α - 1) ^ (α - 1) * c ^ (1 - α)) * ‖v‖ ^ α :=
  Optimization.norm_add_rpow_le_young hα₁ hα₂ hc u v

/-- Ternary power-of-norm convexity bound for `1 ≤ α ≤ 2`:
`‖a + b + c‖ ^ α ≤ 3 * (‖a‖ ^ α + ‖b‖ ^ α + ‖c‖ ^ α)`. -/
theorem norm_add_three_rpow_le {n : ℕ} {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (a b c : EuclideanSpace ℝ (Fin n)) :
    ‖a + b + c‖ ^ α ≤ 3 * (‖a‖ ^ α + ‖b‖ ^ α + ‖c‖ ^ α) := by
  have hsum := Optimization.norm_sum_rpow_le (Finset.univ : Finset (Fin 3)) ![a, b, c] hα₁
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hsum
  have h3 : (3 : ℝ) ^ (α - 1) ≤ 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith : α - 1 ≤ 1)
  exact hsum.trans (mul_le_mul_of_nonneg_right h3 (by positivity))

/-- Momentum contraction bound for `1 < α ≤ 2` and `0 < θ ≤ 1`:
`‖(1 - θ) • a + b‖ ^ α ≤ (1 - θ) * ‖a‖ ^ α + 3 * θ ^ (1 - α) * ‖b‖ ^ α`. -/
theorem norm_one_sub_smul_add_rpow_le {n : ℕ} {α θ : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (a b : EuclideanSpace ℝ (Fin n)) :
    ‖(1 - θ) • a + b‖ ^ α ≤ (1 - θ) * ‖a‖ ^ α + 3 * θ ^ (1 - α) * ‖b‖ ^ α := by
  have hbn : 0 ≤ ‖b‖ ^ α := Real.rpow_nonneg (norm_nonneg b) α
  rcases hθ₁.eq_or_lt with rfl | hθ_lt
  · rw [sub_self, zero_smul, zero_add, zero_mul, zero_add, Real.one_rpow, mul_one]
    linarith
  · set s : ℝ := 1 - θ
    set β : ℝ := α - 1
    have hs_pos : 0 < s := sub_pos.mpr hθ_lt
    have hβ_pos : 0 < β := sub_pos.mpr hα₁
    have hβ_le : β ≤ 1 := by dsimp only [β]; linarith
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hβ_pos.le (sub_nonneg.mpr hβ_le)
      hs_pos.le zero_le_one (add_sub_cancel β 1)
    rw [Real.one_rpow, mul_one, show β * s + (1 - β) * 1 = 1 - β * θ by dsimp only [s]; ring]
      at hamgm
    have hsβ_pos : 0 < s ^ β := Real.rpow_pos_of_pos hs_pos β
    have hβθ_pos : 0 < β * θ := mul_pos hβ_pos hθ₀
    have hprod_le : (1 + β * θ) * s ^ β ≤ 1 := by
      calc
        (1 + β * θ) * s ^ β ≤ (1 + β * θ) * (1 - β * θ) :=
          mul_le_mul_of_nonneg_left hamgm (by linarith)
        _ = 1 - (β * θ) ^ 2 := by ring
        _ ≤ 1 := by nlinarith [sq_nonneg (β * θ)]
    have hs_inv_eq : s ^ (1 - α) = (s ^ β)⁻¹ := by
      rw [show 1 - α = -β by dsimp only [β]; ring, Real.rpow_neg hs_pos.le]
    set c : ℝ := s ^ (1 - α) - 1
    have hβθ_le_c : β * θ ≤ c := by
      have hdiv : 1 + β * θ ≤ (s ^ β)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hsβ_pos]
        exact hprod_le
      dsimp only [c]
      linarith [hs_inv_eq]
    have hc_pos : 0 < c := hβθ_pos.trans_le hβθ_le_c
    have hyoung := norm_add_rpow_le_open_alpha_young hα₁ hα₂ hc_pos (s • a) b
    have hterm₁ : (1 + c) * ‖s • a‖ ^ α = s * ‖a‖ ^ α := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, Real.mul_rpow hs_pos.le (norm_nonneg a),
        ← mul_assoc]
      congr 1
      have h1c : 1 + c = s ^ (1 - α) := by dsimp only [c]; ring
      rw [h1c, ← Real.rpow_add hs_pos, show 1 - α + α = (1 : ℝ) by ring, Real.rpow_one]
    have hc_rpow_le : (α - 1) ^ (α - 1) * c ^ (1 - α) ≤ θ ^ (1 - α) := by
      change β ^ β * c ^ (1 - α) ≤ θ ^ (1 - α)
      have hc_neg : c ^ (1 - α) ≤ (β * θ) ^ (1 - α) := by
        rw [show 1 - α = -β by dsimp only [β]; ring, Real.rpow_neg hc_pos.le,
          Real.rpow_neg hβθ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hβθ_pos β)
          (Real.rpow_le_rpow hβθ_pos.le hβθ_le_c hβ_pos.le)
      calc
        β ^ β * c ^ (1 - α) ≤ β ^ β * (β * θ) ^ (1 - α) :=
          mul_le_mul_of_nonneg_left hc_neg (Real.rpow_nonneg hβ_pos.le β)
        _ = (β ^ β * β ^ (1 - α)) * θ ^ (1 - α) := by
          rw [Real.mul_rpow hβ_pos.le hθ₀.le]; ring
        _ = θ ^ (1 - α) := by
          rw [← Real.rpow_add hβ_pos, show β + (1 - α) = 0 by dsimp only [β]; ring,
            Real.rpow_zero, one_mul]
    have hθ_ge_one : 1 ≤ θ ^ (1 - α) := by
      have hθβ_le : θ ^ β ≤ 1 :=
        (Real.rpow_le_rpow hθ₀.le hθ₁ hβ_pos.le).trans_eq (Real.one_rpow β)
      rw [show 1 - α = -β by dsimp only [β]; ring, Real.rpow_neg hθ₀.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hθ₀ β)).mpr hθβ_le
    have hcoeff₂ : 2 + (α - 1) ^ (α - 1) * c ^ (1 - α) ≤ 3 * θ ^ (1 - α) := by linarith
    have hb_mul : (2 + (α - 1) ^ (α - 1) * c ^ (1 - α)) * ‖b‖ ^ α ≤ 3 * θ ^ (1 - α) * ‖b‖ ^ α :=
      mul_le_mul_of_nonneg_right hcoeff₂ hbn
    rw [hterm₁] at hyoung
    linarith

/-- Conjugate-exponent Young inequality for potential descent: for `1 < α`, `0 ≤ η`, `0 < w`, and
`0 ≤ e`, `2 * η * e` is bounded above by
`w * e ^ α + (α - 1) * (2 * η) ^ (α / (α - 1)) / (α ^ (α / (α - 1)) * w ^ (1 / (α - 1)))`. -/
theorem two_mul_mul_le_young {α η w e : ℝ} (hα : 1 < α) (hη : 0 ≤ η) (hw : 0 < w)
    (he : 0 ≤ e) :
    2 * η * e ≤
      w * e ^ α +
        (α - 1) * (2 * η) ^ (α / (α - 1)) / (α ^ (α / (α - 1)) * w ^ (1 / (α - 1))) := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  set q : ℝ := α / (α - 1)
  have hq_pos : 0 < q := div_pos hα_pos hα1_pos
  have hpq : Real.HolderConjugate α q := by
    refine ⟨?_, hα_pos, hq_pos⟩
    dsimp only [q]
    rw [inv_div]
    field_simp [hα_pos.ne']
    ring
  have hαw_pos : 0 < α * w := mul_pos hα_pos hw
  set A : ℝ := (α * w) ^ (1 / α)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hαw_pos _
  set a : ℝ := A * e
  set b : ℝ := 2 * η / A
  have ha : 0 ≤ a := mul_nonneg hA_pos.le he
  have hb : 0 ≤ b := div_nonneg (mul_nonneg zero_le_two hη) hA_pos.le
  have hyoung := Real.young_inequality_of_nonneg ha hb hpq
  have hab : a * b = 2 * η * e := by
    dsimp only [a, b]
    field_simp [hA_pos.ne']
  have hap : a ^ α / α = w * e ^ α := by
    dsimp only [a, A]
    rw [Real.mul_rpow hA_pos.le he, ← Real.rpow_mul hαw_pos.le, one_div_mul_cancel hα_pos.ne',
      Real.rpow_one, mul_assoc, mul_div_cancel_left₀ _ hα_pos.ne']
  have hbq : b ^ q / q = (α - 1) * (2 * η) ^ q / (α ^ q * w ^ (1 / (α - 1))) := by
    have hAq : A ^ q = α ^ (1 / (α - 1)) * w ^ (1 / (α - 1)) := by
      dsimp only [A, q]
      rw [← Real.rpow_mul hαw_pos.le,
        show (1 / α) * (α / (α - 1)) = 1 / (α - 1) by field_simp [hα_pos.ne'],
        Real.mul_rpow hα_pos.le hw.le]
    have hα_pow : α * α ^ (1 / (α - 1)) = α ^ q := by
      nth_rw 1 [← Real.rpow_one α]
      rw [← Real.rpow_add hα_pos]
      congr 1
      dsimp only [q]
      field_simp [hα1_pos.ne']
      ring
    have hden : α ^ (1 / (α - 1)) * w ^ (1 / (α - 1)) * q =
        (α ^ q * w ^ (1 / (α - 1))) / (α - 1) := by
      calc
        α ^ (1 / (α - 1)) * w ^ (1 / (α - 1)) * (α / (α - 1))
            = ((α * α ^ (1 / (α - 1))) * w ^ (1 / (α - 1))) / (α - 1) := by ring
        _ = (α ^ q * w ^ (1 / (α - 1))) / (α - 1) := by rw [hα_pow]
    dsimp only [b]
    rw [Real.div_rpow (mul_nonneg zero_le_two hη) hA_pos.le q, hAq, div_div, hden,
      div_div_eq_mul_div, mul_comm ((2 * η) ^ q) (α - 1)]
  linarith

/-! ### Sample filtration, conditional expectation disintegration, and noise elimination -/

/-- Natural sample filtration `ℱ_k = σ(ξ⁰, …, ξ^k)` generated by the prefix `{0, …, k}` of the
oracle sample stream `ξ`. -/
@[implicit_reducible]
def sampleFiltration {Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma ξ (Set.Iic k)

/-- Definitional unfolding of `sampleFiltration`. -/
theorem sampleFiltration_def {Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    sampleFiltration ξ k = TauCeti.Probability.blockSigma ξ (Set.Iic k) := by rfl

/-- Coordinate `ξ j` is measurable with respect to `sampleFiltration ξ k` whenever `j ≤ k`. -/
theorem measurable_sampleFiltration_of_le {Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ)
    {j k : ℕ} (hjk : j ≤ k) : Measurable[sampleFiltration ξ k] (ξ j) :=
  TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ) (Set.mem_Iic.mpr hjk)

/-- Coordinate `ξ k` is measurable with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_self {Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ)
    (k : ℕ) : Measurable[sampleFiltration ξ k] (ξ k) :=
  measurable_sampleFiltration_of_le ξ le_rfl

/-- Monotonicity of `k ↦ sampleFiltration ξ k`. -/
theorem sampleFiltration_mono {Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) :
    Monotone (sampleFiltration ξ) :=
  fun _ _ hjk ↦ TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr hjk)

section FiltrationDisintegration

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ξ : ℕ → Ω → Ξ} {μ : Measure Ξ} {P : Measure Ω}

/-- Under an i.i.d. sample stream `ξ`, `sampleFiltration ξ k` is a sub-σ-algebra of the ambient
measurable space on `Ω`. -/
theorem sampleFiltration_le (hξ : IsIIDSample ξ μ P) (k : ℕ) :
    sampleFiltration ξ k ≤ (inferInstance : MeasurableSpace Ω) :=
  TauCeti.Probability.blockSigma_le (Set.Iic k) (fun i _ ↦ hξ.measurable i)

/-- Independence of the prefix filtration `sampleFiltration ξ k` from `ξ (k + 1)`. -/
theorem indep_sampleFiltration_succ (hξ : IsIIDSample ξ μ P) (k : ℕ) :
    ProbabilityTheory.Indep (sampleFiltration ξ k)
      (MeasurableSpace.comap (ξ (k + 1)) inferInstance) P := by
  have hdisj : Disjoint (Set.Iic k) ({k + 1} : Set ℕ) :=
    Set.disjoint_singleton_right.mpr (by simp)
  have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint hξ.iIndepFun hξ.measurable hdisj
  have hmem := TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ)
    (Set.mem_singleton (k + 1))
  exact ProbabilityTheory.indep_of_indep_of_le hblk le_rfl hmem.comap_le

/-- Any `sampleFiltration ξ k`-measurable random element `Y` is independent of `ξ (k + 1)`. -/
theorem indepFun_of_measurable_sampleFiltration_succ {α : Type*} [MeasurableSpace α]
    (hξ : IsIIDSample ξ μ P) {k : ℕ} {Y : Ω → α} (hY : Measurable[sampleFiltration ξ k] Y) :
    IndepFun Y (ξ (k + 1)) P := by
  rw [IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le (indep_sampleFiltration_succ hξ k) hY.comap_le
    le_rfl

private lemma map_prod_sampleFiltration_succ {α : Type*} [MeasurableSpace α]
    (hξ : IsIIDSample ξ μ P) {k : ℕ} {Y : Ω → α} (hY : Measurable[sampleFiltration ξ k] Y) :
    Measure.map (fun ω ↦ (Y ω, ξ (k + 1) ω)) P = (Measure.map Y P).prod μ := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hY_meas : Measurable Y := hY.mono (sampleFiltration_le hξ k) le_rfl
  have hind := indepFun_of_measurable_sampleFiltration_succ hξ hY
  rw [(indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable
    (hξ.measurable (k + 1)).aemeasurable).mp hind, hξ.map_eq (k + 1)]

private lemma integrable_uncurry_prod_iff {α : Type*} [MeasurableSpace α]
    (hξ : IsIIDSample ξ μ P) {k : ℕ} {Y : Ω → α} (hY : Measurable[sampleFiltration ξ k] Y)
    {Φ : α → Ξ → ℝ} (hΦ : Measurable (Function.uncurry Φ)) :
    Integrable (Function.uncurry Φ) ((Measure.map Y P).prod μ) ↔
      Integrable (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) P := by
  have hY_meas : Measurable Y := hY.mono (sampleFiltration_le hξ k) le_rfl
  have hpair_meas : Measurable (fun ω ↦ (Y ω, ξ (k + 1) ω)) :=
    hY_meas.prodMk (hξ.measurable (k + 1))
  rw [← map_prod_sampleFiltration_succ hξ hY]
  exact integrable_map_measure hΦ.stronglyMeasurable.aestronglyMeasurable hpair_meas.aemeasurable

/-- Fiberwise integrability of `ω ↦ ∫ z, Φ (Y ω) z ∂μ` when `Y` is measurable with respect to
`sampleFiltration ξ k` and `ω ↦ Φ (Y ω) (ξ (k + 1) ω)` is `P`-integrable. -/
theorem integrable_integral_of_indep {α : Type*} [MeasurableSpace α]
    (hξ : IsIIDSample ξ μ P) {k : ℕ} {Y : Ω → α} (hY : Measurable[sampleFiltration ξ k] Y)
    {Φ : α → Ξ → ℝ} (hΦ : Measurable (Function.uncurry Φ))
    (hInt : Integrable (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) P) :
    Integrable (fun ω ↦ ∫ z, Φ (Y ω) z ∂μ) P := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_right
  have hY_meas : Measurable Y := hY.mono (sampleFiltration_le hξ k) le_rfl
  have hInt_prod := (integrable_uncurry_prod_iff hξ hY hΦ).mpr hInt
  exact (integrable_map_measure
    hΦ.stronglyMeasurable.integral_prod_right.aestronglyMeasurable hY_meas.aemeasurable).mp
    hInt_prod.integral_prod_left

/-- Law of total expectation along an independent fresh sample: for `Y` measurable with respect to
`sampleFiltration ξ k` and jointly measurable `Φ`,
`∫ ω, Φ (Y ω) (ξ (k + 1) ω) ∂P = ∫ ω, (∫ z, Φ (Y ω) z ∂μ) ∂P`. -/
theorem integral_eq_integral_fiber {α : Type*} [MeasurableSpace α]
    (hξ : IsIIDSample ξ μ P) {k : ℕ} {Y : Ω → α} (hY : Measurable[sampleFiltration ξ k] Y)
    {Φ : α → Ξ → ℝ} (hΦ : Measurable (Function.uncurry Φ))
    (hInt : Integrable (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) P) :
    (∫ ω, Φ (Y ω) (ξ (k + 1) ω) ∂P) = ∫ ω, (∫ z, Φ (Y ω) z ∂μ) ∂P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_right
  have hY_meas : Measurable Y := hY.mono (sampleFiltration_le hξ k) le_rfl
  have hpair_meas : Measurable (fun ω ↦ (Y ω, ξ (k + 1) ω)) :=
    hY_meas.prodMk (hξ.measurable (k + 1))
  have hInt_prod := (integrable_uncurry_prod_iff hξ hY hΦ).mpr hInt
  calc
    (∫ ω, Φ (Y ω) (ξ (k + 1) ω) ∂P)
        = ∫ p, Function.uncurry Φ p ∂Measure.map (fun ω ↦ (Y ω, ξ (k + 1) ω)) P :=
      (integral_map hpair_meas.aemeasurable hΦ.stronglyMeasurable.aestronglyMeasurable).symm
    _ = ∫ p, Function.uncurry Φ p ∂(Measure.map Y P).prod μ := by
      rw [map_prod_sampleFiltration_succ hξ hY]
    _ = ∫ y, (∫ z, Φ y z ∂μ) ∂Measure.map Y P :=
      integral_prod (Function.uncurry Φ) hInt_prod
    _ = ∫ ω, (∫ z, Φ (Y ω) z ∂μ) ∂P :=
      integral_map hY_meas.aemeasurable
        hΦ.stronglyMeasurable.integral_prod_right.aestronglyMeasurable

/-- Conditional expectation disintegration along `sampleFiltration ξ k`: for `Y` measurable with
respect to `sampleFiltration ξ k` and jointly measurable `Φ`,
`P[fun ω ↦ Φ (Y ω) (ξ (k + 1) ω) | sampleFiltration ξ k] =ᵐ[P] fun ω ↦ ∫ z, Φ (Y ω) z ∂μ`. -/
theorem condExp_sampleFiltration_eq_integral {α : Type*} [MeasurableSpace α]
    (hξ : IsIIDSample ξ μ P) {k : ℕ} {Y : Ω → α} (hY : Measurable[sampleFiltration ξ k] Y)
    {Φ : α → Ξ → ℝ} (hΦ : Measurable (Function.uncurry Φ))
    (hInt : Integrable (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) P) :
    P[fun ω ↦ Φ (Y ω) (ξ (k + 1) ω) | sampleFiltration ξ k] =ᵐ[P]
      fun ω ↦ ∫ z, Φ (Y ω) z ∂μ := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_right
  have hm : sampleFiltration ξ k ≤ (inferInstance : MeasurableSpace Ω) :=
    sampleFiltration_le hξ k
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hg_int : Integrable (fun ω ↦ ∫ z, Φ (Y ω) z ∂μ) P :=
    integrable_integral_of_indep hξ hY hΦ hInt
  have hg_meas : StronglyMeasurable[sampleFiltration ξ k] (fun ω ↦ ∫ z, Φ (Y ω) z ∂μ) :=
    hΦ.stronglyMeasurable.integral_prod_right.comp_measurable hY
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hInt
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable
  have hs_amb : MeasurableSet s := hm s hs
  let Y' : Ω → ℝ × α := fun ω ↦ (s.indicator (1 : Ω → ℝ) ω, Y ω)
  let Φ' : ℝ × α → Ξ → ℝ := fun p z ↦ p.1 * Φ p.2 z
  have hY' : Measurable[sampleFiltration ξ k] Y' :=
    ((measurable_const : Measurable[sampleFiltration ξ k] (1 : Ω → ℝ)).indicator hs).prodMk hY
  have hΦ' : Measurable (Function.uncurry Φ') :=
    measurable_fst.fst.mul (hΦ.comp (measurable_fst.snd.prodMk measurable_snd))
  have hfg_eq : (fun ω ↦ Φ' (Y' ω) (ξ (k + 1) ω)) =
      s.indicator (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [Y', Φ', hω]
  have hInt' : Integrable (fun ω ↦ Φ' (Y' ω) (ξ (k + 1) ω)) P := by
    rw [hfg_eq]
    exact hInt.indicator hs_amb
  have hfib := integral_eq_integral_fiber hξ hY' hΦ' hInt'
  have hlhs : (∫ ω, Φ' (Y' ω) (ξ (k + 1) ω) ∂P) =
      ∫ ω in s, Φ (Y ω) (ξ (k + 1) ω) ∂P := by
    rw [hfg_eq, integral_indicator hs_amb]
  have hrhs : (∫ ω, (∫ z, Φ' (Y' ω) z ∂μ) ∂P) =
      ∫ ω in s, (∫ z, Φ (Y ω) z ∂μ) ∂P := by
    have hpt : (fun ω ↦ ∫ z, Φ' (Y' ω) z ∂μ) =
        s.indicator (fun ω ↦ ∫ z, Φ (Y ω) z ∂μ) := by
      ext ω
      dsimp only [Y', Φ']
      rw [integral_const_mul]
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [hpt, integral_indicator hs_amb]
  linarith

/-- Tonelli-Fubini integrability criterion with a random `P`-integrable fiber norm bound `g`. -/
theorem integrable_of_fiber_norm_le {α : Type*} [MeasurableSpace α]
    (hξ : IsIIDSample ξ μ P) {k : ℕ} {Y : Ω → α} (hY : Measurable[sampleFiltration ξ k] Y)
    {Φ : α → Ξ → ℝ} (hΦ : Measurable (Function.uncurry Φ))
    (hΦ_int : ∀ y : α, Integrable (Φ y) μ) {g : Ω → ℝ} (hg : Integrable g P)
    (hbound : ∀ ω : Ω, (∫ z, ‖Φ (Y ω) z‖ ∂μ) ≤ g ω) :
    Integrable (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) P := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_right
  have hY_meas : Measurable Y := hY.mono (sampleFiltration_le hξ k) le_rfl
  have hnorm_meas : StronglyMeasurable (fun y : α ↦ ∫ z, ‖Φ y z‖ ∂μ) :=
    hΦ.norm.stronglyMeasurable.integral_prod_right
  have hnorm_int_P : Integrable (fun ω ↦ ∫ z, ‖Φ (Y ω) z‖ ∂μ) P := by
    refine hg.mono' (hnorm_meas.comp_measurable hY_meas).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
      exact hbound ω
  have hnorm_int_map : Integrable (fun y : α ↦ ∫ z, ‖Φ y z‖ ∂μ) (Measure.map Y P) :=
    (integrable_map_measure hnorm_meas.aestronglyMeasurable hY_meas.aemeasurable).mpr hnorm_int_P
  exact (integrable_uncurry_prod_iff hξ hY hΦ).mp
    ((integrable_prod_iff hΦ.stronglyMeasurable.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hΦ_int, hnorm_int_map⟩)

/-- Nonnegative Tonelli integrability helper under a uniform constant fiber bound `B`. -/
theorem integrable_of_fiber_bound {α : Type*} [MeasurableSpace α]
    (hξ : IsIIDSample ξ μ P) {k : ℕ} {Y : Ω → α} (hY : Measurable[sampleFiltration ξ k] Y)
    {Φ : α → Ξ → ℝ} (hΦ : Measurable (Function.uncurry Φ)) (hΦ_nn : ∀ y z, 0 ≤ Φ y z)
    {B : ℝ} (hB : ∀ y : α, Integrable (Φ y) μ ∧ (∫ z, Φ y z ∂μ) ≤ B) :
    Integrable (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  refine integrable_of_fiber_norm_le hξ hY hΦ (fun y ↦ (hB y).1) (integrable_const B) (fun ω ↦ ?_)
  have hpt : (fun z ↦ ‖Φ (Y ω) z‖) = Φ (Y ω) := by
    ext z
    exact Real.norm_of_nonneg (hΦ_nn (Y ω) z)
  rw [hpt]
  exact (hB (Y ω)).2

/-- Total-expectation monotonicity from an almost-sure `sampleFiltration` conditional expectation
inequality. -/
theorem integral_le_of_condExp_sampleFiltration_le (hξ : IsIIDSample ξ μ P) {k : ℕ}
    {X Y : Ω → ℝ} (hY : Integrable Y P) (hle : P[X | sampleFiltration ξ k] ≤ᵐ[P] Y) :
    (∫ ω, X ω ∂P) ≤ ∫ ω, Y ω ∂P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hm : sampleFiltration ξ k ≤ (inferInstance : MeasurableSpace Ω) := sampleFiltration_le hξ k
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  calc
    (∫ ω, X ω ∂P) = ∫ ω, P[X | sampleFiltration ξ k] ω ∂P := (integral_condExp hm).symm
    _ ≤ ∫ ω, Y ω ∂P := integral_mono_ae integrable_condExp hY hle

end FiltrationDisintegration

/-- Mean-zero `α`-th norm-power expectation bound: for `1 < α ≤ 2`, a probability measure `μ`, any
deterministic vector `u ∈ ℝⁿ`, and any mean-zero `L^α` random vector `V : Ξ → ℝⁿ`,
`z ↦ ‖u + V z‖ ^ α` is `μ`-integrable and satisfies
`∫ z, ‖u + V z‖ ^ α ∂μ ≤ ‖u‖ ^ α + 2 * ∫ z, ‖V z‖ ^ α ∂μ`. -/
theorem integral_norm_add_rpow_le_of_integral_eq_zero {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2)
    (u : EuclideanSpace ℝ (Fin n)) {V : Ξ → EuclideanSpace ℝ (Fin n)}
    (hV_int : Integrable V μ) (hV_zero : ∫ z, V z ∂μ = 0)
    (hV_rpow : Integrable (fun z ↦ ‖V z‖ ^ α) μ) :
    Integrable (fun z ↦ ‖u + V z‖ ^ α) μ ∧
      (∫ z, ‖u + V z‖ ^ α ∂μ) ≤ ‖u‖ ^ α + 2 * ∫ z, ‖V z‖ ^ α ∂μ := by
  have hsum_meas : AEStronglyMeasurable (fun z ↦ ‖u + V z‖ ^ α) μ :=
    (((aestronglyMeasurable_const.add hV_int.aestronglyMeasurable).norm).aemeasurable.pow_const
      α).aestronglyMeasurable
  have hdom_int : Integrable (fun z ↦ 2 ^ (α - 1) * (‖u‖ ^ α + ‖V z‖ ^ α)) μ :=
    ((integrable_const (‖u‖ ^ α)).add hV_rpow).const_mul (2 ^ (α - 1))
  have hlhs_int : Integrable (fun z ↦ ‖u + V z‖ ^ α) μ := by
    refine hdom_int.mono' hsum_meas (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
    exact Optimization.norm_add_rpow_le_two_rpow_mul hα₁.le u (V z)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (α * ‖u‖ ^ (α - 2)) • innerSL ℝ u
  have hL_apply : ∀ z : Ξ, L (V z) = α * ‖u‖ ^ (α - 2) * ⟪u, V z⟫_ℝ := fun z ↦ by simp [L]
  have hL_int : Integrable (fun z ↦ α * ‖u‖ ^ (α - 2) * ⟪u, V z⟫_ℝ) μ := by
    simpa only [hL_apply] using L.integrable_comp hV_int
  have hL_zero : (∫ z, α * ‖u‖ ^ (α - 2) * ⟪u, V z⟫_ℝ ∂μ) = 0 := by
    calc
      (∫ z, α * ‖u‖ ^ (α - 2) * ⟪u, V z⟫_ℝ ∂μ) = ∫ z, L (V z) ∂μ := by simp_rw [hL_apply]
      _ = L (∫ z, V z ∂μ) := L.integral_comp_comm hV_int
      _ = 0 := by rw [hV_zero, map_zero]
  have h1 : Integrable (fun _ : Ξ ↦ ‖u‖ ^ α) μ := integrable_const (‖u‖ ^ α)
  have h12 : Integrable (fun z ↦ ‖u‖ ^ α + α * ‖u‖ ^ (α - 2) * ⟪u, V z⟫_ℝ) μ := h1.add hL_int
  have h2 : Integrable (fun z ↦ 2 * ‖V z‖ ^ α) μ := hV_rpow.const_mul 2
  have hrhs_int : Integrable
      (fun z ↦ ‖u‖ ^ α + α * ‖u‖ ^ (α - 2) * ⟪u, V z⟫_ℝ + 2 * ‖V z‖ ^ α) μ := h12.add h2
  have hmono := integral_mono hlhs_int hrhs_int
    (fun z ↦ norm_add_rpow_le_open_alpha hα₁ hα₂ u (V z))
  rw [integral_add h12 h2, integral_add h1 hL_int, integral_const, probReal_univ, one_smul,
    hL_zero, add_zero, integral_const_mul] at hmono
  exact ⟨hlhs_int, hmono⟩

/-- Integrability of `z ↦ ‖u + θ • (G x z - ∇ f x)‖ ^ α` under `BasicAssumption`. -/
theorem integrable_open_alpha_noise {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ξ} {fLow L₁ σ α : ℝ} (hB : BasicAssumption f G μ fLow L₁ σ α)
    (u x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    Integrable (fun z ↦ ‖u + θ • (G x z - ∇ f x)‖ ^ α) μ := by
  have : IsProbabilityMeasure μ := hB.isProbabilityMeasure_μ
  have hV_int : Integrable (fun z ↦ θ • (G x z - ∇ f x)) μ := (hB.integrable_sub_grad x).smul θ
  have hV_zero : (∫ z, θ • (G x z - ∇ f x) ∂μ) = 0 := by
    rw [integral_smul, hB.integral_sub_grad_eq_zero x, smul_zero]
  have hV_rpow : Integrable (fun z ↦ ‖θ • (G x z - ∇ f x)‖ ^ α) μ := by
    have heq : (fun z ↦ ‖θ • (G x z - ∇ f x)‖ ^ α) =
        fun z ↦ |θ| ^ α * ‖G x z - ∇ f x‖ ^ α := by
      ext z
      rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg θ) (norm_nonneg _)]
    rw [heq]
    exact (hB.integrable_central_moment x).const_mul (|θ| ^ α)
  exact (integral_norm_add_rpow_le_of_integral_eq_zero hB.one_lt_α hB.α_le_two u
    hV_int hV_zero hV_rpow).1

/-- Mean-zero conditional noise elimination under `BasicAssumption`: for any `u, x ∈ ℝⁿ` and
`θ ∈ ℝ`, `∫ z, ‖u + θ • (G x z - ∇ f x)‖ ^ α ∂μ ≤ ‖u‖ ^ α + 2 * |θ| ^ α * σ ^ α`. -/
theorem integral_open_alpha_noise_le {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ξ} {fLow L₁ σ α : ℝ} (hB : BasicAssumption f G μ fLow L₁ σ α)
    (u x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    (∫ z, ‖u + θ • (G x z - ∇ f x)‖ ^ α ∂μ) ≤ ‖u‖ ^ α + 2 * |θ| ^ α * σ ^ α := by
  have : IsProbabilityMeasure μ := hB.isProbabilityMeasure_μ
  have hV_int : Integrable (fun z ↦ θ • (G x z - ∇ f x)) μ := (hB.integrable_sub_grad x).smul θ
  have hV_zero : (∫ z, θ • (G x z - ∇ f x) ∂μ) = 0 := by
    rw [integral_smul, hB.integral_sub_grad_eq_zero x, smul_zero]
  have heq : (fun z ↦ ‖θ • (G x z - ∇ f x)‖ ^ α) =
      fun z ↦ |θ| ^ α * ‖G x z - ∇ f x‖ ^ α := by
    ext z
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg θ) (norm_nonneg _)]
  have hV_rpow : Integrable (fun z ↦ ‖θ • (G x z - ∇ f x)‖ ^ α) μ := by
    rw [heq]
    exact (hB.integrable_central_moment x).const_mul (|θ| ^ α)
  have hmain := (integral_norm_add_rpow_le_of_integral_eq_zero hB.one_lt_α hB.α_le_two u
    hV_int hV_zero hV_rpow).2
  rw [heq, integral_const_mul] at hmain
  have hσ : |θ| ^ α * (∫ z, ‖G x z - ∇ f x‖ ^ α ∂μ) ≤ |θ| ^ α * σ ^ α :=
    mul_le_mul_of_nonneg_left (hB.central_moment_le x) (Real.rpow_nonneg (abs_nonneg θ) α)
  linarith

/-! ### Shared measurability, bounded-ball, and `L^α` oracle helpers for iterate sequences -/

private lemma measurable_normalizedDir {n : ℕ} :
    Measurable (normalizedDir : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  rw [show (normalizedDir : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
    fun m ↦ ‖m‖⁻¹ • m from funext normalizedDir_def]
  exact (continuous_norm.measurable.inv).smul measurable_id

private lemma norm_grad_le_of_norm_sub_le {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ξ} {fLow L₁ σ α : ℝ} (hB : BasicAssumption f G μ fLow L₁ σ α)
    {x x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : ‖x - x₀‖ ≤ R) :
    ‖∇ f x‖ ≤ L₁ * R + ‖∇ f x₀‖ := by
  have hsub : ‖∇ f x‖ - ‖∇ f x₀‖ ≤ ‖∇ f x - ∇ f x₀‖ := norm_sub_norm_le (∇ f x) (∇ f x₀)
  have hlip : ‖∇ f x - ∇ f x₀‖ ≤ L₁ * ‖x - x₀‖ := hB.grad_lipschitz x x₀
  have hmul : L₁ * ‖x - x₀‖ ≤ L₁ * R := mul_le_mul_of_nonneg_left hR hB.L₁_pos.le
  linarith

private lemma integrable_f_and_grad_of_ball {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α : ℝ}
    (hB : BasicAssumption f G μ fLow L₁ σ α) [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin n)} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {R : ℝ} (hR : ∀ ω : Ω, ‖X ω - x₀‖ ≤ R) :
    Integrable (fun ω ↦ f (X ω)) P ∧
      Integrable (fun ω ↦ ‖∇ f (X ω)‖) P ∧
      Integrable (fun ω ↦ ‖∇ f (X ω)‖ ^ α) P := by
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  have hR'_bd : ∀ ω : Ω, ‖X ω - x₀‖ ≤ R' := fun ω ↦ (hR ω).trans (le_max_left R 0)
  set Cg : ℝ := L₁ * R' + ‖∇ f x₀‖
  have hgrad_bd : ∀ ω : Ω, ‖∇ f (X ω)‖ ≤ Cg := fun ω ↦
    norm_grad_le_of_norm_sub_le hB (hR'_bd ω)
  set Cf : ℝ := max |fLow| |f x₀ + ‖∇ f x₀‖ * R' + L₁ / 2 * R' ^ 2|
  have hf_int : Integrable (fun ω ↦ f (X ω)) P := by
    refine (integrable_const Cf).mono' (hB.continuous_f.measurable.comp hX).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hlow : -Cf ≤ f (X ω) := by
      calc
        -Cf ≤ -|fLow| := neg_le_neg (le_max_left _ _)
        _ ≤ fLow := neg_abs_le fLow
        _ ≤ f (X ω) := hB.lower_bound (X ω)
    have hup_quad := hB.apply_le_quadratic_upper x₀ (X ω)
    have hcs : ⟪∇ f x₀, X ω - x₀⟫_ℝ ≤ ‖∇ f x₀‖ * R' :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hR'_bd ω) (norm_nonneg _))
    have hsq : L₁ / 2 * ‖X ω - x₀‖ ^ 2 ≤ L₁ / 2 * R' ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR'_bd ω) 2)
        (div_nonneg hB.L₁_pos.le zero_le_two)
    have hup : f (X ω) ≤ Cf := by
      calc
        f (X ω) ≤ f x₀ + ‖∇ f x₀‖ * R' + L₁ / 2 * R' ^ 2 := by linarith
        _ ≤ |f x₀ + ‖∇ f x₀‖ * R' + L₁ / 2 * R' ^ 2| := le_abs_self _
        _ ≤ Cf := le_max_right _ _
    exact ⟨hlow, hup⟩
  have hgrad_meas : Measurable (fun ω ↦ ‖∇ f (X ω)‖) :=
    (hB.continuous_grad.measurable.comp hX).norm
  have hgrad_int : Integrable (fun ω ↦ ‖∇ f (X ω)‖) P := by
    refine (integrable_const Cg).mono' hgrad_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hgrad_bd ω
  have hgrad_rpow_int : Integrable (fun ω ↦ ‖∇ f (X ω)‖ ^ α) P := by
    refine (integrable_const (Cg ^ α)).mono'
      (hgrad_meas.pow_const α).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hgrad_bd ω) (by linarith [hB.one_lt_α])
  exact ⟨hf_int, hgrad_int, hgrad_rpow_int⟩

private lemma integrable_norm_G_rpow_mu {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ξ} {fLow L₁ σ α : ℝ} (hB : BasicAssumption f G μ fLow L₁ σ α)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ ‖G x z‖ ^ α) μ ∧
      (∫ z, ‖G x z‖ ^ α ∂μ) ≤ 2 ^ (α - 1) * (σ ^ α + ‖∇ f x‖ ^ α) := by
  have : IsProbabilityMeasure μ := hB.isProbabilityMeasure_μ
  have hmeas : Measurable (fun z ↦ ‖G x z‖ ^ α) :=
    (hB.measurable_G_right x).norm.pow_const α
  have hdom : Integrable (fun z ↦ 2 ^ (α - 1) * (‖G x z - ∇ f x‖ ^ α + ‖∇ f x‖ ^ α)) μ :=
    ((hB.integrable_central_moment x).add
      (integrable_const (‖∇ f x‖ ^ α))).const_mul (2 ^ (α - 1))
  have hpt : ∀ z : Ξ, ‖G x z‖ ^ α ≤ 2 ^ (α - 1) * (‖G x z - ∇ f x‖ ^ α + ‖∇ f x‖ ^ α) := by
    intro z
    simpa only [sub_add_cancel] using
      Optimization.norm_add_rpow_le_two_rpow_mul hB.one_lt_α.le (G x z - ∇ f x) (∇ f x)
  have hint : Integrable (fun z ↦ ‖G x z‖ ^ α) μ := by
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
    exact hpt z
  have hle := integral_mono hint hdom hpt
  rw [integral_const_mul, integral_add (hB.integrable_central_moment x) (integrable_const _),
    integral_const, probReal_univ, one_smul] at hle
  have hσ : 2 ^ (α - 1) * ((∫ z, ‖G x z - ∇ f x‖ ^ α ∂μ) + ‖∇ f x‖ ^ α) ≤
      2 ^ (α - 1) * (σ ^ α + ‖∇ f x‖ ^ α) :=
    mul_le_mul_of_nonneg_left (add_le_add_left (hB.central_moment_le x) _) (by positivity)
  exact ⟨hint, hle.trans hσ⟩

private lemma integrable_norm_G_rpow_of_ball {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α : ℝ} {ξ : ℕ → Ω → Ξ}
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hξ : IsIIDSample ξ μ P)
    {x₀ : EuclideanSpace ℝ (Fin n)} {k : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measurable[sampleFiltration ξ k] Z) {R : ℝ} (hR : ∀ ω : Ω, ‖Z ω - x₀‖ ≤ R) :
    Integrable (fun ω ↦ ‖G (Z ω) (ξ (k + 1) ω)‖ ^ α) P := by
  set R' : ℝ := max R 0
  set Cg : ℝ := L₁ * R' + ‖∇ f x₀‖
  let Φ : EuclideanSpace ℝ (Fin n) → Ξ → ℝ := fun y z ↦ ‖G y z‖ ^ α
  have hΦ : Measurable (Function.uncurry Φ) := (hB.measurable_G.norm).pow_const α
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  refine integrable_of_fiber_norm_le hξ hZ hΦ
    (fun y ↦ (integrable_norm_G_rpow_mu hB y).1)
    (integrable_const (2 ^ (α - 1) * (σ ^ α + Cg ^ α))) (fun ω ↦ ?_)
  have hpt : (fun z ↦ ‖Φ (Z ω) z‖) = fun z ↦ ‖G (Z ω) z‖ ^ α := by
    ext z
    exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)
  rw [hpt]
  have hgrad_le : ‖∇ f (Z ω)‖ ≤ Cg :=
    norm_grad_le_of_norm_sub_le hB ((hR ω).trans (le_max_left R 0))
  have hgrad_rpow : ‖∇ f (Z ω)‖ ^ α ≤ Cg ^ α :=
    Real.rpow_le_rpow (norm_nonneg _) hgrad_le (by linarith [hB.one_lt_α])
  exact (integrable_norm_G_rpow_mu hB (Z ω)).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hgrad_rpow _) (by positivity))

private lemma integrable_norm_add_rpow {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα : 1 ≤ α) {U V : Ω → EuclideanSpace ℝ (Fin n)} (hU_meas : Measurable U)
    (hV_meas : Measurable V) (hU : Integrable (fun ω ↦ ‖U ω‖ ^ α) P)
    (hV : Integrable (fun ω ↦ ‖V ω‖ ^ α) P) :
    Integrable (fun ω ↦ ‖U ω + V ω‖ ^ α) P := by
  have hdom : Integrable (fun ω ↦ 2 ^ (α - 1) * (‖U ω‖ ^ α + ‖V ω‖ ^ α)) P :=
    (hU.add hV).const_mul (2 ^ (α - 1))
  refine hdom.mono' (((hU_meas.add hV_meas).norm).pow_const α).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
  exact Optimization.norm_add_rpow_le_two_rpow_mul hα (U ω) (V ω)

private lemma integrable_norm_sub_rpow {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα : 1 ≤ α) {U V : Ω → EuclideanSpace ℝ (Fin n)} (hU_meas : Measurable U)
    (hV_meas : Measurable V) (hU : Integrable (fun ω ↦ ‖U ω‖ ^ α) P)
    (hV : Integrable (fun ω ↦ ‖V ω‖ ^ α) P) :
    Integrable (fun ω ↦ ‖U ω - V ω‖ ^ α) P := by
  have hdom : Integrable (fun ω ↦ 2 ^ (α - 1) * (‖U ω‖ ^ α + ‖V ω‖ ^ α)) P :=
    (hU.add hV).const_mul (2 ^ (α - 1))
  refine hdom.mono' (((hU_meas.sub hV_meas).norm).pow_const α).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α), sub_eq_add_neg]
  simpa only [norm_neg] using Optimization.norm_add_rpow_le_two_rpow_mul hα (U ω) (-V ω)

private lemma integrable_norm_smul_rpow {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (c : ℝ) {U : Ω → EuclideanSpace ℝ (Fin n)}
    (hU : Integrable (fun ω ↦ ‖U ω‖ ^ α) P) :
    Integrable (fun ω ↦ ‖c • U ω‖ ^ α) P := by
  have heq : (fun ω ↦ ‖c • U ω‖ ^ α) = fun ω ↦ |c| ^ α * ‖U ω‖ ^ α := by
    ext ω
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  rw [heq]
  exact hU.const_mul (|c| ^ α)

private lemma integrable_norm_sum_rpow {n : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα : 1 ≤ α) (s : Finset ι) {W : ι → Ω → EuclideanSpace ℝ (Fin n)}
    (hW_meas : ∀ i ∈ s, Measurable (W i))
    (hW_int : ∀ i ∈ s, Integrable (fun ω ↦ ‖W i ω‖ ^ α) P) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, W i ω‖ ^ α) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have heq : (fun _ : Ω ↦ ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ α) = (0 : Ω → ℝ) := by
        ext _
        simp [Real.zero_rpow (by linarith : α ≠ 0)]
      simpa only [Finset.sum_empty, heq] using integrable_zero Ω ℝ P
  | @insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      have ha_meas := hW_meas a (Finset.mem_insert_self a t)
      have ht_meas : Measurable (fun ω ↦ ∑ i ∈ t, W i ω) :=
        Finset.measurable_sum t (fun i hi ↦ hW_meas i (Finset.mem_insert_of_mem hi))
      exact integrable_norm_add_rpow hα ha_meas ht_meas
        (hW_int a (Finset.mem_insert_self a t))
        (ih (fun i hi ↦ hW_meas i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hW_int i (Finset.mem_insert_of_mem hi)))

private lemma integrable_norm_G_zero_rpow {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α : ℝ} {ξ : ℕ → Ω → Ξ}
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hξ : IsIIDSample ξ μ P)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ‖G x₀ (ξ 0 ω)‖ ^ α) P := by
  have hμ := (integrable_norm_G_rpow_mu hB x₀).1
  rw [← hξ.map_eq 0] at hμ
  exact (integrable_map_measure
    ((hB.measurable_G_right x₀).norm.pow_const α).aestronglyMeasurable
    (hξ.measurable 0).aemeasurable).mp hμ

/-- Initial central-moment expectation bound `∫ ω, ‖G x₀ (ξ 0 ω) - ∇ f x₀‖ ^ α ∂P ≤ σ ^ α`. -/
theorem integral_init_central_moment_le {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α : ℝ} {ξ : ℕ → Ω → Ξ}
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hξ : IsIIDSample ξ μ P)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∫ ω, ‖G x₀ (ξ 0 ω) - ∇ f x₀‖ ^ α ∂P) ≤ σ ^ α := by
  have hmeas : Measurable (fun z ↦ ‖G x₀ z - ∇ f x₀‖ ^ α) :=
    ((hB.measurable_G_right x₀).sub measurable_const).norm.pow_const α
  have heq : (∫ ω, ‖G x₀ (ξ 0 ω) - ∇ f x₀‖ ^ α ∂P) = ∫ z, ‖G x₀ z - ∇ f x₀‖ ^ α ∂μ := by
    rw [← hξ.map_eq 0, integral_map (hξ.measurable 0).aemeasurable hmeas.aestronglyMeasurable]
  rw [heq]
  exact hB.central_moment_le x₀

/-! ### Polyak momentum iterates: measurability, ball boundedness, and integrability -/

/-- Deterministic closed-ball bound on `polyakIter G x₀ η θ ξ k`. -/
theorem exists_norm_polyakIter_sub_le {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    ∃ R : ℝ, ∀ ω : Ω, ‖polyakIter G x₀ η θ ξ k ω - x₀‖ ≤ R := by
  refine ⟨∑ j ∈ Finset.range k, |η j|, fun ω ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, polyakIter_succ]
      calc
        ‖polyakIter G x₀ η θ ξ k ω - η k • normalizedDir (polyakDir G x₀ η θ ξ k ω) - x₀‖
            = ‖(polyakIter G x₀ η θ ξ k ω - x₀) -
                η k • normalizedDir (polyakDir G x₀ η θ ξ k ω)‖ := by abel_nf
        _ ≤ ‖polyakIter G x₀ η θ ξ k ω - x₀‖ +
              ‖η k • normalizedDir (polyakDir G x₀ η θ ξ k ω)‖ := norm_sub_le _ _
        _ ≤ (∑ j ∈ Finset.range k, |η j|) + |η k| := by
          refine add_le_add ih ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (norm_normalizedDir_le_one _)

section PolyakMeasurable

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}

/-- Joint `sampleFiltration ξ k`-measurability of `polyakIter` and `polyakDir` at step `k`. -/
theorem measurable_sampleFiltration_polyakIter_and_Dir (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (polyakIter G x₀ η θ ξ k) ∧
      Measurable[sampleFiltration ξ k] (polyakDir G x₀ η θ ξ k) := by
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩
      · rw [funext (polyakIter_zero G x₀ η θ ξ)]
        exact measurable_const
      · rw [funext (polyakDir_zero G x₀ η θ ξ)]
        exact hG.comp (measurable_const.prodMk (measurable_sampleFiltration_self ξ 0))
  | succ k ih =>
      have hmono := sampleFiltration_mono ξ (Nat.le_succ k)
      have hx_prev : Measurable[sampleFiltration ξ (k + 1)] (polyakIter G x₀ η θ ξ k) :=
        ih.1.mono hmono le_rfl
      have hm_prev : Measurable[sampleFiltration ξ (k + 1)] (polyakDir G x₀ η θ ξ k) :=
        ih.2.mono hmono le_rfl
      have hx_next : Measurable[sampleFiltration ξ (k + 1)] (polyakIter G x₀ η θ ξ (k + 1)) := by
        rw [funext (polyakIter_succ G x₀ η θ ξ k)]
        exact hx_prev.sub ((measurable_normalizedDir.comp hm_prev).const_smul (η k))
      have hm_next : Measurable[sampleFiltration ξ (k + 1)] (polyakDir G x₀ η θ ξ (k + 1)) := by
        rw [funext (polyakDir_succ G x₀ η θ ξ k)]
        exact (hm_prev.const_smul (1 - θ k)).add
          ((hG.comp (hx_next.prodMk (measurable_sampleFiltration_self ξ (k + 1)))).const_smul
            (θ k))
      exact ⟨hx_next, hm_next⟩

/-- `polyakIter ... k` is measurable with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_polyakIter (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (polyakIter G x₀ η θ ξ k) :=
  (measurable_sampleFiltration_polyakIter_and_Dir hG x₀ η θ ξ k).1

/-- `polyakDir ... k` is measurable with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_polyakDir (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (polyakDir G x₀ η θ ξ k) :=
  (measurable_sampleFiltration_polyakIter_and_Dir hG x₀ η θ ξ k).2

/-- Predictability of the next Polyak-momentum iterate: `polyakIter ... (k + 1)` is already
measurable with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_polyakIter_succ (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (polyakIter G x₀ η θ ξ (k + 1)) := by
  have h := measurable_sampleFiltration_polyakIter_and_Dir hG x₀ η θ ξ k
  rw [funext (polyakIter_succ G x₀ η θ ξ k)]
  exact h.1.sub ((measurable_normalizedDir.comp h.2).const_smul (η k))

end PolyakMeasurable

section PolyakIntegrable

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α : ℝ} {ξ : ℕ → Ω → Ξ}

private lemma integrable_norm_polyakDir_rpow (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖polyakDir G x₀ η θ ξ k ω‖ ^ α) P := by
  induction k with
  | zero =>
      simpa only [polyakDir_zero] using integrable_norm_G_zero_rpow hB hξ x₀
  | succ k ih =>
      obtain ⟨R, hR⟩ := exists_norm_polyakIter_sub_le G x₀ η θ ξ (k + 1)
      have hx_succ := measurable_sampleFiltration_polyakIter_succ hB.measurable_G x₀ η θ ξ k
      have hG_int := integrable_norm_G_rpow_of_ball hB hξ hx_succ hR
      have hm_meas : Measurable (polyakDir G x₀ η θ ξ k) :=
        (measurable_sampleFiltration_polyakDir hB.measurable_G x₀ η θ ξ k).mono
          (sampleFiltration_le hξ k) le_rfl
      have hx_meas : Measurable (polyakIter G x₀ η θ ξ (k + 1)) :=
        hx_succ.mono (sampleFiltration_le hξ k) le_rfl
      have hG_meas : Measurable (fun ω ↦ G (polyakIter G x₀ η θ ξ (k + 1) ω) (ξ (k + 1) ω)) :=
        hB.measurable_G.comp (hx_meas.prodMk (hξ.measurable (k + 1)))
      simp_rw [polyakDir_succ]
      exact integrable_norm_add_rpow hB.one_lt_α.le
        (U := fun ω ↦ (1 - θ k) • polyakDir G x₀ η θ ξ k ω)
        (V := fun ω ↦ θ k • G (polyakIter G x₀ η θ ξ (k + 1) ω) (ξ (k + 1) ω))
        (hm_meas.const_smul (1 - θ k)) (hG_meas.const_smul (θ k))
        (integrable_norm_smul_rpow (1 - θ k) ih) (integrable_norm_smul_rpow (θ k) hG_int)

/-- `P`-integrability of `f (polyakIter ... k ω)`. -/
theorem integrable_f_polyakIter (hB : BasicAssumption f G μ fLow L₁ σ α) (hξ : IsIIDSample ξ μ P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ f (polyakIter G x₀ η θ ξ k ω)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, hR⟩ := exists_norm_polyakIter_sub_le G x₀ η θ ξ k
  have hx := (measurable_sampleFiltration_polyakIter hB.measurable_G x₀ η θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  exact (integrable_f_and_grad_of_ball hB hx hR).1

/-- `P`-integrability of `‖∇ f (polyakIter ... k ω)‖`. -/
theorem integrable_norm_grad_polyakIter (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖∇ f (polyakIter G x₀ η θ ξ k ω)‖) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, hR⟩ := exists_norm_polyakIter_sub_le G x₀ η θ ξ k
  have hx := (measurable_sampleFiltration_polyakIter hB.measurable_G x₀ η θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  exact (integrable_f_and_grad_of_ball hB hx hR).2.1

/-- `P`-integrability of `‖polyakDir ... k ω - ∇ f (polyakIter ... k ω)‖ ^ α`. -/
theorem integrable_polyakDir_sub_grad_rpow (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖polyakDir G x₀ η θ ξ k ω - ∇ f (polyakIter G x₀ η θ ξ k ω)‖ ^ α) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, hR⟩ := exists_norm_polyakIter_sub_le G x₀ η θ ξ k
  have hx := (measurable_sampleFiltration_polyakIter hB.measurable_G x₀ η θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  have hm := (measurable_sampleFiltration_polyakDir hB.measurable_G x₀ η θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  exact integrable_norm_sub_rpow hB.one_lt_α.le hm (hB.continuous_grad.measurable.comp hx)
    (integrable_norm_polyakDir_rpow hB hξ x₀ η θ k)
    (integrable_f_and_grad_of_ball hB hx hR).2.2

/-- `P`-integrability of the Polyak-momentum Lyapunov potential `potentialSeq ... k`. -/
theorem integrable_potentialSeq_polyak (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ pSeq : ℕ → ℝ) (k : ℕ) :
    Integrable (potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) k) P := by
  rw [funext (potentialSeq_def f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) k)]
  exact (integrable_f_polyakIter hB hξ x₀ η θ k).add
    ((integrable_polyakDir_sub_grad_rpow hB hξ x₀ η θ k).const_mul (pSeq k))

end PolyakIntegrable

/-! ### Multi-extrapolated momentum: measurability, ball boundedness, and integrability -/

/-- Deterministic closed-ball bound on `multiExtrapIter G x₀ q η γ θ ξ k`. -/
theorem exists_norm_multiExtrapIter_sub_le {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    ∃ R : ℝ, ∀ ω : Ω, ‖multiExtrapIter G x₀ q η γ θ ξ k ω - x₀‖ ≤ R := by
  refine ⟨∑ j ∈ Finset.range k, |η j|, fun ω ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, multiExtrapIter_succ]
      calc
        ‖multiExtrapIter G x₀ q η γ θ ξ k ω -
              η k • normalizedDir (multiExtrapDir G x₀ q η γ θ ξ k ω) - x₀‖
            = ‖(multiExtrapIter G x₀ q η γ θ ξ k ω - x₀) -
                η k • normalizedDir (multiExtrapDir G x₀ q η γ θ ξ k ω)‖ := by abel_nf
        _ ≤ ‖multiExtrapIter G x₀ q η γ θ ξ k ω - x₀‖ +
              ‖η k • normalizedDir (multiExtrapDir G x₀ q η γ θ ξ k ω)‖ := norm_sub_le _ _
        _ ≤ (∑ j ∈ Finset.range k, |η j|) + |η k| := by
          refine add_le_add ih ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (norm_normalizedDir_le_one _)

/-- Deterministic closed-ball bound on `multiExtrapPoint G x₀ q η γ θ ξ k t`. -/
theorem exists_norm_multiExtrapPoint_sub_le {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k t : ℕ) :
    ∃ R : ℝ, ∀ ω : Ω, ‖multiExtrapPoint G x₀ q η γ θ ξ k t ω - x₀‖ ≤ R := by
  cases k with
  | zero => exact ⟨0, fun _ ↦ by simp⟩
  | succ k =>
      obtain ⟨R₁, hR₁⟩ := exists_norm_multiExtrapIter_sub_le G x₀ q η γ θ ξ (k + 1)
      obtain ⟨R₀, hR₀⟩ := exists_norm_multiExtrapIter_sub_le G x₀ q η γ θ ξ k
      refine ⟨R₁ + |(1 - γ k t) / γ k t| * (R₁ + R₀), fun ω ↦ ?_⟩
      rw [multiExtrapPoint_succ]
      set x₁ := multiExtrapIter G x₀ q η γ θ ξ (k + 1) ω
      set x_prev := multiExtrapIter G x₀ q η γ θ ξ k ω
      set c := (1 - γ k t) / γ k t
      calc
        ‖x₁ + c • (x₁ - x_prev) - x₀‖
            = ‖(x₁ - x₀) + c • ((x₁ - x₀) - (x_prev - x₀))‖ := by abel_nf
        _ ≤ ‖x₁ - x₀‖ + ‖c • ((x₁ - x₀) - (x_prev - x₀))‖ := norm_add_le _ _
        _ ≤ R₁ + |c| * (R₁ + R₀) := by
          refine add_le_add (hR₁ ω) ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hR₁ ω) (hR₀ ω)))
            (abs_nonneg c)

section MultiExtrapMeasurable

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}

/-- Joint `sampleFiltration ξ k`-measurability of `multiExtrapIter`, `multiExtrapPoint`, and
`multiExtrapDir` at step `k`. -/
theorem measurable_sampleFiltration_multiExtrapState (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (multiExtrapIter G x₀ q η γ θ ξ k) ∧
      (∀ t : ℕ, Measurable[sampleFiltration ξ k] (multiExtrapPoint G x₀ q η γ θ ξ k t)) ∧
      Measurable[sampleFiltration ξ k] (multiExtrapDir G x₀ q η γ θ ξ k) := by
  induction k with
  | zero =>
      refine ⟨?_, fun t ↦ ?_, ?_⟩
      · rw [funext (multiExtrapIter_zero G x₀ q η γ θ ξ)]
        exact measurable_const
      · rw [funext (multiExtrapPoint_zero G x₀ q η γ θ ξ t)]
        exact measurable_const
      · rw [funext (multiExtrapDir_zero G x₀ q η γ θ ξ)]
        exact hG.comp (measurable_const.prodMk (measurable_sampleFiltration_self ξ 0))
  | succ k ih =>
      have hmono := sampleFiltration_mono ξ (Nat.le_succ k)
      have hx_prev : Measurable[sampleFiltration ξ (k + 1)]
          (multiExtrapIter G x₀ q η γ θ ξ k) := ih.1.mono hmono le_rfl
      have hm_prev : Measurable[sampleFiltration ξ (k + 1)]
          (multiExtrapDir G x₀ q η γ θ ξ k) := ih.2.2.mono hmono le_rfl
      have hx_next : Measurable[sampleFiltration ξ (k + 1)]
          (multiExtrapIter G x₀ q η γ θ ξ (k + 1)) := by
        rw [funext (multiExtrapIter_succ G x₀ q η γ θ ξ k)]
        exact hx_prev.sub ((measurable_normalizedDir.comp hm_prev).const_smul (η k))
      have hz_next : ∀ t : ℕ, Measurable[sampleFiltration ξ (k + 1)]
          (multiExtrapPoint G x₀ q η γ θ ξ (k + 1) t) := fun t ↦ by
        rw [funext (multiExtrapPoint_succ G x₀ q η γ θ ξ k t)]
        exact hx_next.add ((hx_next.sub hx_prev).const_smul ((1 - γ k t) / γ k t))
      have hm_next : Measurable[sampleFiltration ξ (k + 1)]
          (multiExtrapDir G x₀ q η γ θ ξ (k + 1)) := by
        rw [funext (multiExtrapDir_succ G x₀ q η γ θ ξ k)]
        refine (hm_prev.const_smul (1 - ∑ t ∈ Finset.Icc 1 q, θ k t)).add
          (Finset.measurable_sum (Finset.Icc 1 q) fun t _ ↦ ?_)
        exact (hG.comp ((hz_next t).prodMk
          (measurable_sampleFiltration_self ξ (k + 1)))).const_smul (θ k t)
      exact ⟨hx_next, hz_next, hm_next⟩

/-- `multiExtrapIter ... k` is measurable with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_multiExtrapIter (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (multiExtrapIter G x₀ q η γ θ ξ k) :=
  (measurable_sampleFiltration_multiExtrapState hG x₀ q η γ θ ξ k).1

/-- `multiExtrapPoint ... k t` is measurable with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_multiExtrapPoint (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k t : ℕ) :
    Measurable[sampleFiltration ξ k] (multiExtrapPoint G x₀ q η γ θ ξ k t) :=
  (measurable_sampleFiltration_multiExtrapState hG x₀ q η γ θ ξ k).2.1 t

/-- `multiExtrapDir ... k` is measurable with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_multiExtrapDir (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (multiExtrapDir G x₀ q η γ θ ξ k) :=
  (measurable_sampleFiltration_multiExtrapState hG x₀ q η γ θ ξ k).2.2

/-- Predictability of `multiExtrapIter ... (k + 1)` with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_multiExtrapIter_succ (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (multiExtrapIter G x₀ q η γ θ ξ (k + 1)) := by
  have h := measurable_sampleFiltration_multiExtrapState hG x₀ q η γ θ ξ k
  rw [funext (multiExtrapIter_succ G x₀ q η γ θ ξ k)]
  exact h.1.sub ((measurable_normalizedDir.comp h.2.2).const_smul (η k))

/-- Predictability of `multiExtrapPoint ... (k + 1) t` with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_multiExtrapPoint_succ (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ) (γ θ : ℕ → ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k t : ℕ) :
    Measurable[sampleFiltration ξ k] (multiExtrapPoint G x₀ q η γ θ ξ (k + 1) t) := by
  have hx_prev := measurable_sampleFiltration_multiExtrapIter hG x₀ q η γ θ ξ k
  have hx_next := measurable_sampleFiltration_multiExtrapIter_succ hG x₀ q η γ θ ξ k
  rw [funext (multiExtrapPoint_succ G x₀ q η γ θ ξ k t)]
  exact hx_next.add ((hx_next.sub hx_prev).const_smul ((1 - γ k t) / γ k t))

end MultiExtrapMeasurable

section MultiExtrapIntegrable

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α : ℝ} {ξ : ℕ → Ω → Ξ}

private lemma integrable_norm_multiExtrapDir_rpow (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖multiExtrapDir G x₀ q η γ θ ξ k ω‖ ^ α) P := by
  induction k with
  | zero =>
      simpa only [multiExtrapDir_zero] using integrable_norm_G_zero_rpow hB hξ x₀
  | succ k ih =>
      have hm_meas : Measurable (multiExtrapDir G x₀ q η γ θ ξ k) :=
        (measurable_sampleFiltration_multiExtrapDir hB.measurable_G x₀ q η γ θ ξ k).mono
          (sampleFiltration_le hξ k) le_rfl
      have hW_meas : ∀ t ∈ Finset.Icc 1 q, Measurable
          (fun ω ↦ θ k t • G (multiExtrapPoint G x₀ q η γ θ ξ (k + 1) t ω) (ξ (k + 1) ω)) := by
        intro t _
        have hz := (measurable_sampleFiltration_multiExtrapPoint_succ hB.measurable_G
          x₀ q η γ θ ξ k t).mono (sampleFiltration_le hξ k) le_rfl
        exact (hB.measurable_G.comp (hz.prodMk (hξ.measurable (k + 1)))).const_smul (θ k t)
      have hW_int : ∀ t ∈ Finset.Icc 1 q, Integrable
          (fun ω ↦ ‖θ k t • G (multiExtrapPoint G x₀ q η γ θ ξ (k + 1) t ω)
            (ξ (k + 1) ω)‖ ^ α) P := by
        intro t _
        obtain ⟨R, hR⟩ := exists_norm_multiExtrapPoint_sub_le G x₀ q η γ θ ξ (k + 1) t
        have hz := measurable_sampleFiltration_multiExtrapPoint_succ hB.measurable_G
          x₀ q η γ θ ξ k t
        exact integrable_norm_smul_rpow (θ k t) (integrable_norm_G_rpow_of_ball hB hξ hz hR)
      set sθ : ℝ := 1 - ∑ t ∈ Finset.Icc 1 q, θ k t
      simp_rw [multiExtrapDir_succ]
      exact integrable_norm_add_rpow hB.one_lt_α.le
        (U := fun ω ↦ sθ • multiExtrapDir G x₀ q η γ θ ξ k ω)
        (V := fun ω ↦ ∑ t ∈ Finset.Icc 1 q,
          θ k t • G (multiExtrapPoint G x₀ q η γ θ ξ (k + 1) t ω) (ξ (k + 1) ω))
        (hm_meas.const_smul sθ) (Finset.measurable_sum (Finset.Icc 1 q) hW_meas)
        (integrable_norm_smul_rpow sθ ih)
        (integrable_norm_sum_rpow hB.one_lt_α.le (Finset.Icc 1 q) hW_meas hW_int)

/-- `P`-integrability of `f (multiExtrapIter ... k ω)`. -/
theorem integrable_f_multiExtrapIter (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ f (multiExtrapIter G x₀ q η γ θ ξ k ω)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, hR⟩ := exists_norm_multiExtrapIter_sub_le G x₀ q η γ θ ξ k
  have hx := (measurable_sampleFiltration_multiExtrapIter hB.measurable_G x₀ q η γ θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  exact (integrable_f_and_grad_of_ball hB hx hR).1

/-- `P`-integrability of `‖∇ f (multiExtrapIter ... k ω)‖`. -/
theorem integrable_norm_grad_multiExtrapIter (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖∇ f (multiExtrapIter G x₀ q η γ θ ξ k ω)‖) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, hR⟩ := exists_norm_multiExtrapIter_sub_le G x₀ q η γ θ ξ k
  have hx := (measurable_sampleFiltration_multiExtrapIter hB.measurable_G x₀ q η γ θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  exact (integrable_f_and_grad_of_ball hB hx hR).2.1

/-- `P`-integrability of `‖multiExtrapDir ... k ω - ∇ f (multiExtrapIter ... k ω)‖ ^ α`. -/
theorem integrable_multiExtrapDir_sub_grad_rpow (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → ℕ → ℝ) (k : ℕ) :
    Integrable
      (fun ω ↦ ‖multiExtrapDir G x₀ q η γ θ ξ k ω -
        ∇ f (multiExtrapIter G x₀ q η γ θ ξ k ω)‖ ^ α) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, hR⟩ := exists_norm_multiExtrapIter_sub_le G x₀ q η γ θ ξ k
  have hx := (measurable_sampleFiltration_multiExtrapIter hB.measurable_G x₀ q η γ θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  have hm := (measurable_sampleFiltration_multiExtrapDir hB.measurable_G x₀ q η γ θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  exact integrable_norm_sub_rpow hB.one_lt_α.le hm (hB.continuous_grad.measurable.comp hx)
    (integrable_norm_multiExtrapDir_rpow hB hξ x₀ q η γ θ k)
    (integrable_f_and_grad_of_ball hB hx hR).2.2

/-- `P`-integrability of the multi-extrapolated Lyapunov potential `potentialSeq ... k`. -/
theorem integrable_potentialSeq_multiExtrap (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (q : ℕ) (η : ℕ → ℝ)
    (γ θ : ℕ → ℕ → ℝ) (pSeq : ℕ → ℝ) (k : ℕ) :
    Integrable
      (potentialSeq f α pSeq (multiExtrapIter G x₀ q η γ θ ξ)
        (multiExtrapDir G x₀ q η γ θ ξ) k) P := by
  rw [funext (potentialSeq_def f α pSeq (multiExtrapIter G x₀ q η γ θ ξ)
    (multiExtrapDir G x₀ q η γ θ ξ) k)]
  exact (integrable_f_multiExtrapIter hB hξ x₀ q η γ θ k).add
    ((integrable_multiExtrapDir_sub_grad_rpow hB hξ x₀ q η γ θ k).const_mul (pSeq k))

end MultiExtrapIntegrable

/-! ### Recursive momentum iterates: measurability, ball boundedness, and integrability -/

/-- Deterministic closed-ball bound on `recursiveIter G x₀ η θ ξ k`. -/
theorem exists_norm_recursiveIter_sub_le {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    ∃ R : ℝ, ∀ ω : Ω, ‖recursiveIter G x₀ η θ ξ k ω - x₀‖ ≤ R := by
  refine ⟨∑ j ∈ Finset.range k, |η j|, fun ω ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, recursiveIter_succ]
      calc
        ‖recursiveIter G x₀ η θ ξ k ω - η k • normalizedDir (recursiveDir G x₀ η θ ξ k ω) - x₀‖
            = ‖(recursiveIter G x₀ η θ ξ k ω - x₀) -
                η k • normalizedDir (recursiveDir G x₀ η θ ξ k ω)‖ := by abel_nf
        _ ≤ ‖recursiveIter G x₀ η θ ξ k ω - x₀‖ +
              ‖η k • normalizedDir (recursiveDir G x₀ η θ ξ k ω)‖ := norm_sub_le _ _
        _ ≤ (∑ j ∈ Finset.range k, |η j|) + |η k| := by
          refine add_le_add ih ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (norm_normalizedDir_le_one _)

section RecursiveMeasurable

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}

/-- Joint `sampleFiltration ξ k`-measurability of `recursiveIter` and `recursiveDir`. -/
theorem measurable_sampleFiltration_recursiveIter_and_Dir (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (recursiveIter G x₀ η θ ξ k) ∧
      Measurable[sampleFiltration ξ k] (recursiveDir G x₀ η θ ξ k) := by
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩
      · rw [funext (recursiveIter_zero G x₀ η θ ξ)]
        exact measurable_const
      · rw [funext (recursiveDir_zero G x₀ η θ ξ)]
        exact hG.comp (measurable_const.prodMk (measurable_sampleFiltration_self ξ 0))
  | succ k ih =>
      have hmono := sampleFiltration_mono ξ (Nat.le_succ k)
      have hx_prev : Measurable[sampleFiltration ξ (k + 1)] (recursiveIter G x₀ η θ ξ k) :=
        ih.1.mono hmono le_rfl
      have hm_prev : Measurable[sampleFiltration ξ (k + 1)] (recursiveDir G x₀ η θ ξ k) :=
        ih.2.mono hmono le_rfl
      have hx_next :
          Measurable[sampleFiltration ξ (k + 1)] (recursiveIter G x₀ η θ ξ (k + 1)) := by
        rw [funext (recursiveIter_succ G x₀ η θ ξ k)]
        exact hx_prev.sub ((measurable_normalizedDir.comp hm_prev).const_smul (η k))
      have hm_next :
          Measurable[sampleFiltration ξ (k + 1)] (recursiveDir G x₀ η θ ξ (k + 1)) := by
        rw [funext (recursiveDir_succ G x₀ η θ ξ k)]
        have hξ_succ := measurable_sampleFiltration_self ξ (k + 1)
        exact ((hm_prev.const_smul (1 - θ k)).add (hG.comp (hx_next.prodMk hξ_succ))).sub
          ((hG.comp (hx_prev.prodMk hξ_succ)).const_smul (1 - θ k))
      exact ⟨hx_next, hm_next⟩

/-- `recursiveIter ... k` is measurable with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_recursiveIter (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (recursiveIter G x₀ η θ ξ k) :=
  (measurable_sampleFiltration_recursiveIter_and_Dir hG x₀ η θ ξ k).1

/-- `recursiveDir ... k` is measurable with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_recursiveDir (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (recursiveDir G x₀ η θ ξ k) :=
  (measurable_sampleFiltration_recursiveIter_and_Dir hG x₀ η θ ξ k).2

/-- Predictability of `recursiveIter ... (k + 1)` with respect to `sampleFiltration ξ k`. -/
theorem measurable_sampleFiltration_recursiveIter_succ (hG : Measurable (Function.uncurry G))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[sampleFiltration ξ k] (recursiveIter G x₀ η θ ξ (k + 1)) := by
  have h := measurable_sampleFiltration_recursiveIter_and_Dir hG x₀ η θ ξ k
  rw [funext (recursiveIter_succ G x₀ η θ ξ k)]
  exact h.1.sub ((measurable_normalizedDir.comp h.2).const_smul (η k))

end RecursiveMeasurable

section RecursiveIntegrable

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α : ℝ} {ξ : ℕ → Ω → Ξ}

private lemma integrable_norm_recursiveDir_rpow (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖recursiveDir G x₀ η θ ξ k ω‖ ^ α) P := by
  induction k with
  | zero =>
      simpa only [recursiveDir_zero] using integrable_norm_G_zero_rpow hB hξ x₀
  | succ k ih =>
      obtain ⟨R₁, hR₁⟩ := exists_norm_recursiveIter_sub_le G x₀ η θ ξ (k + 1)
      obtain ⟨R₀, hR₀⟩ := exists_norm_recursiveIter_sub_le G x₀ η θ ξ k
      have hx_succ := measurable_sampleFiltration_recursiveIter_succ hB.measurable_G x₀ η θ ξ k
      have hx_curr := measurable_sampleFiltration_recursiveIter hB.measurable_G x₀ η θ ξ k
      have hG₁_int := integrable_norm_G_rpow_of_ball hB hξ hx_succ hR₁
      have hG₀_int := integrable_norm_G_rpow_of_ball hB hξ hx_curr hR₀
      have hm_meas : Measurable (recursiveDir G x₀ η θ ξ k) :=
        (measurable_sampleFiltration_recursiveDir hB.measurable_G x₀ η θ ξ k).mono
          (sampleFiltration_le hξ k) le_rfl
      have hx₁_meas : Measurable (recursiveIter G x₀ η θ ξ (k + 1)) :=
        hx_succ.mono (sampleFiltration_le hξ k) le_rfl
      have hx₀_meas : Measurable (recursiveIter G x₀ η θ ξ k) :=
        hx_curr.mono (sampleFiltration_le hξ k) le_rfl
      have hG₁_meas : Measurable (fun ω ↦ G (recursiveIter G x₀ η θ ξ (k + 1) ω) (ξ (k + 1) ω)) :=
        hB.measurable_G.comp (hx₁_meas.prodMk (hξ.measurable (k + 1)))
      have hG₀_meas : Measurable (fun ω ↦ G (recursiveIter G x₀ η θ ξ k ω) (ξ (k + 1) ω)) :=
        hB.measurable_G.comp (hx₀_meas.prodMk (hξ.measurable (k + 1)))
      simp_rw [recursiveDir_succ]
      exact integrable_norm_sub_rpow hB.one_lt_α.le
        (U := fun ω ↦ (1 - θ k) • recursiveDir G x₀ η θ ξ k ω +
          G (recursiveIter G x₀ η θ ξ (k + 1) ω) (ξ (k + 1) ω))
        (V := fun ω ↦ (1 - θ k) • G (recursiveIter G x₀ η θ ξ k ω) (ξ (k + 1) ω))
        ((hm_meas.const_smul (1 - θ k)).add hG₁_meas)
        (hG₀_meas.const_smul (1 - θ k))
        (integrable_norm_add_rpow hB.one_lt_α.le
          (U := fun ω ↦ (1 - θ k) • recursiveDir G x₀ η θ ξ k ω)
          (V := fun ω ↦ G (recursiveIter G x₀ η θ ξ (k + 1) ω) (ξ (k + 1) ω))
          (hm_meas.const_smul (1 - θ k)) hG₁_meas
          (integrable_norm_smul_rpow (1 - θ k) ih) hG₁_int)
        (integrable_norm_smul_rpow (1 - θ k) hG₀_int)

/-- `P`-integrability of `f (recursiveIter ... k ω)`. -/
theorem integrable_f_recursiveIter (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ f (recursiveIter G x₀ η θ ξ k ω)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, hR⟩ := exists_norm_recursiveIter_sub_le G x₀ η θ ξ k
  have hx := (measurable_sampleFiltration_recursiveIter hB.measurable_G x₀ η θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  exact (integrable_f_and_grad_of_ball hB hx hR).1

/-- `P`-integrability of `‖∇ f (recursiveIter ... k ω)‖`. -/
theorem integrable_norm_grad_recursiveIter (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖∇ f (recursiveIter G x₀ η θ ξ k ω)‖) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, hR⟩ := exists_norm_recursiveIter_sub_le G x₀ η θ ξ k
  have hx := (measurable_sampleFiltration_recursiveIter hB.measurable_G x₀ η θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  exact (integrable_f_and_grad_of_ball hB hx hR).2.1

/-- `P`-integrability of `‖recursiveDir ... k ω - ∇ f (recursiveIter ... k ω)‖ ^ α`. -/
theorem integrable_recursiveDir_sub_grad_rpow (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (k : ℕ) :
    Integrable
      (fun ω ↦ ‖recursiveDir G x₀ η θ ξ k ω - ∇ f (recursiveIter G x₀ η θ ξ k ω)‖ ^ α) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, hR⟩ := exists_norm_recursiveIter_sub_le G x₀ η θ ξ k
  have hx := (measurable_sampleFiltration_recursiveIter hB.measurable_G x₀ η θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  have hm := (measurable_sampleFiltration_recursiveDir hB.measurable_G x₀ η θ ξ k).mono
    (sampleFiltration_le hξ k) le_rfl
  exact integrable_norm_sub_rpow hB.one_lt_α.le hm (hB.continuous_grad.measurable.comp hx)
    (integrable_norm_recursiveDir_rpow hB hξ x₀ η θ k)
    (integrable_f_and_grad_of_ball hB hx hR).2.2

/-- `P`-integrability of the recursive-momentum Lyapunov potential `potentialSeq ... k`. -/
theorem integrable_potentialSeq_recursive (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ pSeq : ℕ → ℝ) (k : ℕ) :
    Integrable
      (potentialSeq f α pSeq (recursiveIter G x₀ η θ ξ) (recursiveDir G x₀ η θ ξ) k) P := by
  rw [funext (potentialSeq_def f α pSeq (recursiveIter G x₀ η θ ξ) (recursiveDir G x₀ η θ ξ) k)]
  exact (integrable_f_recursiveIter hB hξ x₀ η θ k).add
    ((integrable_recursiveDir_sub_grad_rpow hB hξ x₀ η θ k).const_mul (pSeq k))

end RecursiveIntegrable

end Papers.arxiv_2506_11214
