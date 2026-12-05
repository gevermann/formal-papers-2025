module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Wang, Guanghui Wang, Zhaojun Wang,
   Changliang Zou, "Power Enhancement of Permutation-Augmented Partial-Correlation Tests via
   Fixed-Row Permutations", arXiv:2506.02906 (v1), https://arxiv.org/abs/2506.02906. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2506_02906.Defs

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic

/-!
# Finite-Sample Power Lower Bound for Fixed-Row Permutation Tests

Formalization of the finite-sample power lower bound, Hoeffding concentration for fixed-row
permutation indicators, and the non-strict counterexample from Section 2.3 and Appendix A.4 of
`arXiv:2506.02906v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.02906».powerLinearRemainder`,
  `Papers.«arxiv-2506.02906».powerLinearRemainder_one`: Linear-in-noise remainder term
  $g(P_\pi, \epsilon; X, Z)$ in Eq. (A1) and its vanishing at $\pi = 1$.
- `Papers.«arxiv-2506.02906».pairedFStat_sub_eq`: Exact decomposition
  $T_{i,0} - T_{0,i} = g(P_{\pi_i}, \epsilon; X, Z) - \beta^2 D_{\mathcal{R}}(\pi_i)$.
- `Papers.«arxiv-2506.02906».hoeffding_indicator_fixedRowLaw`: Finite-sample Hoeffding upper
  tail bound for i.i.d. Bernoulli indicators under
  $\mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})^{\otimes B}$.
- `Papers.«arxiv-2506.02906».powerQuantileSlack`,
  `Papers.«arxiv-2506.02906».isBigO_powerQuantileSlack`: Finite-sample quantile slack
  $\frac{1}{B} + \sqrt{\frac{\log B}{2B}}$ and its $O(B^{-1/2}(\log B)^{1/2})$ rate.
- `Papers.«arxiv-2506.02906».proposition1_power_lower_bound`: Strict-inequality finite-sample
  power lower bound (repaired Proposition 1, Appendix A.4).
- `Papers.«arxiv-2506.02906».proposition1_counterexample_nonStrict`: Counterexample refuting the
  non-strict $\le$ version of Proposition 1 (`prop:angle`, Appendix A.4).

## Source correspondence

- Section 2.3 (`prop:angle`).
- Appendix A.4 (`sec:power`, `eq:expression_g`).

## Formalization notes

- **Proposition 1 (`prop:angle`, `main.tex:254-260`) and Appendix A.4 (`sec:power`,
  `main.tex:458-476`)**: Stated with the non-strict inequality
  $\max_{P_\pi \in \mathcal{S}_n} g(P_\pi, \epsilon; X, Z) \le
  \beta^2 F_{D_{\mathcal{R}}}^{-1}(\alpha - \delta_B; X, Z)$
  inside the noise event probability (while Appendix A.4 simultaneously omits the half-tie weight
  $\frac{1}{2}\mathbb{I}(T_{i,0} = T_{0,i})$ from Eq. (2)). When ties $T_{i,0} = T_{0,i}$ hold
  identically (for instance $n = 3 > 2p$, $p = 1$, $X = (1, 1, 1)^\top \notin \mathcal{C}(Z)$,
  full-column-rank $Z = (1, 0, 0)^\top$, $\mathcal{R} = \emptyset$, $\alpha = 1/2$),
  $p_{\mathrm{val}} = \frac{1 + B/2}{B+1} > 1/2$ almost surely (left-hand probability $0$),
  whereas $g = 0 \le \beta^2 q = 0$ everywhere (right-hand probability $1 - r > 0$ for any
  $r < 1$). Refuted in
  `Papers.«arxiv-2506.02906».proposition1_counterexample_nonStrict` and repaired with the strict
  remainder bound $<$ in `Papers.«arxiv-2506.02906».proposition1_power_lower_bound`.
-/

namespace Papers.arxiv_2506_02906

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

public section

/-! ### Proposition 1 and Appendix A.4: Power Lower Bound -/

/-- Linear-in-noise remainder $g(P_\pi, \epsilon; X, Z)$ from Eq. (A1) of Appendix A.4:
$g(P_\pi, \epsilon; X, Z) = \|(I - H_{X,Z,P_\pi Z})\epsilon\|_2^2 -
\|(I - H_{P_\pi X,Z,P_\pi Z})\epsilon\|_2^2 -
2 \beta \langle X, (I - H_{P_\pi X,Z,P_\pi Z})\epsilon \rangle$. -/
noncomputable def powerLinearRemainder {n p : ℕ} (π : Equiv.Perm (Fin n)) (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) : ℝ :=
  residNormSq (augSpace X Z (permRows π Z)) ε -
    residNormSq (augSpace (permVec π X) Z (permRows π Z)) ε -
    2 * β * inner ℝ X (residProj (augSpace (permVec π X) Z (permRows π Z)) ε)

theorem powerLinearRemainder_def {n p : ℕ} (π : Equiv.Perm (Fin n)) (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) :
    powerLinearRemainder π β X Z ε =
      residNormSq (augSpace X Z (permRows π Z)) ε -
        residNormSq (augSpace (permVec π X) Z (permRows π Z)) ε -
        2 * β * inner ℝ X (residProj (augSpace (permVec π X) Z (permRows π Z)) ε) := by
  simp only [powerLinearRemainder]

private lemma residProj_add {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n)) :
    residProj K (u + v) = residProj K u + residProj K v := by
  rw [residProj_def, residProj_def, residProj_def, map_add]

private lemma residProj_smul {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    residProj K (c • u) = c • residProj K u := by
  rw [residProj_def, residProj_def, map_smul]

private lemma residProj_eq_zero_of_mem {n : ℕ} {K : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ K) :
    residProj K u = 0 := by
  have hproj : K.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr hu
  simp [residProj_def, Submodule.starProjection_orthogonal, hproj]

private lemma mulVec_mem_colSpace {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (θ : Fin p → ℝ) :
    WithLp.toLp 2 (Z.mulVec θ) ∈ colSpace Z := by
  have hvec : WithLp.toLp 2 (Z.mulVec θ) = ∑ j : Fin p, θ j • matrixCol Z j := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hvec, colSpace_def]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨j, rfl⟩

private lemma inner_residProj_left {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (residProj K u) (residProj K v) = inner ℝ u (residProj K v) := by
  have hmemK : K.starProjection u ∈ K := Submodule.starProjection_apply_mem K u
  have horth : inner ℝ (K.starProjection u) (Kᗮ.starProjection v) = 0 := by
    rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
      real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero v (K.starProjection u) hmemK
  have hsplit : u = K.starProjection u + Kᗮ.starProjection u := by
    simp [Submodule.starProjection_orthogonal]
  rw [residProj_def, residProj_def]
  conv_rhs => rw [hsplit, inner_add_left, horth, zero_add]

/-- At the identity permutation $\pi = 1$, the linear remainder vanishes identically:
$g(I_n, \epsilon; X, Z) = 0$. -/
@[simp]
theorem powerLinearRemainder_one {n p : ℕ} (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) :
    powerLinearRemainder 1 β X Z ε = 0 := by
  rw [powerLinearRemainder_def, permVec_one, permRows_one, sub_self, zero_sub]
  have hmem : X ∈ augSpace X Z Z := by
    rw [augSpace_def]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self X))
  rw [← inner_residProj_left, residProj_eq_zero_of_mem hmem, inner_zero_left, mul_zero, neg_zero]

/-- Exact algebraic decomposition of the paired F-statistic difference under
$Y = \beta X + Z\theta + \epsilon$:
$T_{i,0} - T_{0,i} = g(P_{\pi_i}, \epsilon; X, Z) - \beta^2 D_{\mathcal{R}}(\pi_i)$. -/
theorem pairedFStat_sub_eq {n p : ℕ} (π : Equiv.Perm (Fin n)) (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (θ : Fin p → ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    let Y := β • X + WithLp.toLp 2 (Z.mulVec θ) + ε
    pairedFStatLeft π X Z Y - pairedFStatRight π X Z Y =
      powerLinearRemainder π β X Z ε - β ^ 2 * collinearityResidSq X Z π := by
  intro Y
  set K₁ := augSpace X Z (permRows π Z)
  set K₂ := augSpace (permVec π X) Z (permRows π Z)
  set z := WithLp.toLp 2 (Z.mulVec θ)
  have hz_col : z ∈ colSpace Z := mulVec_mem_colSpace Z θ
  have hz_K₁ : z ∈ K₁ := by
    rw [show K₁ = (ℝ ∙ X) ⊔ colSpace Z ⊔ colSpace (permRows π Z) from augSpace_def _ _ _]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right hz_col)
  have hz_K₂ : z ∈ K₂ := by
    rw [show K₂ = (ℝ ∙ permVec π X) ⊔ colSpace Z ⊔ colSpace (permRows π Z) from augSpace_def _ _ _]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right hz_col)
  have hX_K₁ : β • X ∈ K₁ := by
    rw [show K₁ = (ℝ ∙ X) ⊔ colSpace Z ⊔ colSpace (permRows π Z) from augSpace_def _ _ _]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem (ℝ ∙ X) β (Submodule.mem_span_singleton_self X)))
  have hleft : pairedFStatLeft π X Z Y = residNormSq K₁ ε := by
    rw [pairedFStatLeft_def, residNormSq_def, residNormSq_def]
    have hproj : residProj K₁ Y = residProj K₁ ε := by
      dsimp [Y]
      rw [residProj_add, residProj_add, residProj_eq_zero_of_mem hX_K₁,
        residProj_eq_zero_of_mem hz_K₁, zero_add, zero_add]
    rw [hproj]
  have hright : pairedFStatRight π X Z Y =
      β ^ 2 * collinearityResidSq X Z π +
        2 * β * inner ℝ X (residProj K₂ ε) + residNormSq K₂ ε := by
    rw [pairedFStatRight_def, residNormSq_def, collinearityResidSq_def, residNormSq_def,
      residNormSq_def]
    have hproj : residProj K₂ Y = β • residProj K₂ X + residProj K₂ ε := by
      dsimp [Y]
      rw [residProj_add, residProj_add, residProj_smul, residProj_eq_zero_of_mem hz_K₂,
        add_zero]
    rw [hproj, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, conj_trivial, inner_residProj_left]
    ring
  rw [hleft, hright, powerLinearRemainder_def]
  ring

/-- Finite-sample Hoeffding upper tail bound for i.i.d. bounded variables in $[0, 1]$ sampled
from $\mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})^{\otimes B}$. -/
private lemma hoeffding_unitInterval_pi {n B : ℕ} (R : Finset (Fin n))
    {g : fixedRowSubgroup R → ℝ} (hg0 : ∀ π, 0 ≤ g π) (hg1 : ∀ π, g π ≤ 1)
    {q η : ℝ} (hq : (∫ π, g π ∂(uniformFixedRowLaw R)) ≤ q) (hη : 0 < η) :
    (Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R).real
      {ω | q + η ≤ (∑ i : Fin B, g (ω i)) / (B : ℝ)} ≤
      Real.exp (-2 * (B : ℝ) * η ^ 2) := by
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · simp only [Nat.cast_zero, div_zero]
    have hq_nonneg : 0 ≤ q := (integral_nonneg hg0).trans hq
    have hempty : {ω : Fin 0 → fixedRowSubgroup R | q + η ≤ 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith
    rw [hempty, measureReal_empty]
    positivity
  · let μ₀ := uniformFixedRowLaw R
    let μ := Measure.pi fun _ : Fin B ↦ μ₀
    let m := ∫ π, g π ∂μ₀
    have hmeas_g : Measurable g := .of_discrete
    have hindep : iIndepFun (fun (i : Fin B) (ω : Fin B → fixedRowSubgroup R) ↦ g (ω i) - m) μ :=
      iIndepFun_pi (μ := fun _ : Fin B ↦ μ₀) (X := fun _ π ↦ g π - m)
        fun _ ↦ (hmeas_g.sub measurable_const).aemeasurable
    have hsubG_i : ∀ i ∈ (Finset.univ : Finset (Fin B)),
        HasSubgaussianMGF (fun ω : Fin B → fixedRowSubgroup R ↦ g (ω i) - m)
          ((1 / 2 : ℝ≥0) ^ 2) μ := by
      intro i _
      have hmp : MeasurePreserving (fun ω : Fin B → fixedRowSubgroup R ↦ ω i) μ μ₀ :=
        measurePreserving_eval (fun _ : Fin B ↦ μ₀) i
      have hmeas_i : Measurable (fun ω : Fin B → fixedRowSubgroup R ↦ g (ω i)) :=
        hmeas_g.comp (measurable_pi_apply i)
      have hmean_i : (∫ ω, g (ω i) ∂μ) = m := by
        rw [← integral_map (measurable_pi_apply i).aemeasurable hmeas_g.aestronglyMeasurable,
          hmp.map_eq]
      have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1)
        hmeas_i.aemeasurable (Filter.Eventually.of_forall fun ω ↦ ⟨hg0 (ω i), hg1 (ω i)⟩)
      have hnorm : ‖(1 : ℝ) - 0‖₊ = 1 := by simp
      rw [hnorm, hmean_i] at h
      exact h
    have hsum : HasSubgaussianMGF
        (fun ω : Fin B → fixedRowSubgroup R ↦ ∑ i : Fin B, (g (ω i) - m))
        (∑ _ ∈ (Finset.univ : Finset (Fin B)), ((1 / 2 : ℝ≥0) ^ 2)) μ :=
      HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG_i
    have hB_pos_real : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hBpos
    have htail := hsum.measure_ge_le (ε := (B : ℝ) * η) (by positivity)
    have hsub : {ω : Fin B → fixedRowSubgroup R | q + η ≤ (∑ i : Fin B, g (ω i)) / (B : ℝ)} ⊆
        {ω : Fin B → fixedRowSubgroup R | (B : ℝ) * η ≤ ∑ i : Fin B, (g (ω i) - m)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h1 : (q + η) * (B : ℝ) ≤ ∑ i : Fin B, g (ω i) := (le_div_iff₀ hB_pos_real).mp hω
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hm : (B : ℝ) * m ≤ (B : ℝ) * q := mul_le_mul_of_nonneg_left hq hB_pos_real.le
      nlinarith
    refine (measureReal_mono hsub).trans (htail.trans ?_)
    have hc : ((∑ _ ∈ (Finset.univ : Finset (Fin B)), ((1 / 2 : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) =
        (B : ℝ) / 4 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      ring
    rw [hc]
    have hexp_eq : -((B : ℝ) * η) ^ 2 / (2 * ((B : ℝ) / 4)) = -2 * (B : ℝ) * η ^ 2 := by
      field_simp [hB_pos_real.ne']
      ring
    rw [hexp_eq]

/-- Finite-sample Hoeffding concentration for i.i.d. Bernoulli indicators under
$\mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})^{\otimes B}$. -/
theorem hoeffding_indicator_fixedRowLaw {n B : ℕ} (R : Finset (Fin n))
    (f : Equiv.Perm (Fin n) → ℝ) {q η : ℝ}
    (hq : (uniformFixedRowLaw R).real {π : fixedRowSubgroup R | 0 ≤ f π.1} ≤ q)
    (hη : 0 < η) :
    (Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R).real
      {π | q + η ≤ ((Finset.univ.filter fun i : Fin B ↦ 0 ≤ f (π i).1).card : ℝ) / (B : ℝ)} ≤
      Real.exp (-2 * (B : ℝ) * η ^ 2) := by
  classical
  let g : fixedRowSubgroup R → ℝ := fun π ↦ if 0 ≤ f π.1 then 1 else 0
  have hg0 : ∀ π, 0 ≤ g π := fun π ↦ by dsimp [g]; split_ifs <;> norm_num
  have hg1 : ∀ π, g π ≤ 1 := fun π ↦ by dsimp [g]; split_ifs <;> norm_num
  have hint : (∫ π, g π ∂(uniformFixedRowLaw R)) ≤ q := by
    have heq : (∫ π, g π ∂(uniformFixedRowLaw R)) =
        (uniformFixedRowLaw R).real {π : fixedRowSubgroup R | 0 ≤ f π.1} := by
      have hind : g = {π : fixedRowSubgroup R | 0 ≤ f π.1}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext π
        simp [g, Set.indicator_apply]
      rw [hind, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]
    rw [heq]
    exact hq
  have hsum_eq : ∀ ω : Fin B → fixedRowSubgroup R,
      ((Finset.univ.filter fun i : Fin B ↦ 0 ≤ f (ω i).1).card : ℝ) =
        ∑ i : Fin B, g (ω i) := by
    intro ω
    simp [g, Finset.sum_boole]
  have hset_eq :
      {ω : Fin B → fixedRowSubgroup R |
        q + η ≤ ((Finset.univ.filter fun i : Fin B ↦ 0 ≤ f (ω i).1).card : ℝ) / (B : ℝ)} =
      {ω : Fin B → fixedRowSubgroup R | q + η ≤ (∑ i : Fin B, g (ω i)) / (B : ℝ)} := by
    ext ω
    simp [hsum_eq]
  rw [hset_eq]
  exact hoeffding_unitInterval_pi R hg0 hg1 hint hη

/-- Finite-sample quantile slack $\frac{1}{B} + \sqrt{\frac{\log B}{2B}}$ appearing in the
power lower bound of Proposition 1. -/
noncomputable def powerQuantileSlack (B : ℕ) : ℝ :=
  1 / (B : ℝ) + Real.sqrt (Real.log (B : ℝ) / (2 * (B : ℝ)))

theorem powerQuantileSlack_def (B : ℕ) :
    powerQuantileSlack B =
      1 / (B : ℝ) + Real.sqrt (Real.log (B : ℝ) / (2 * (B : ℝ))) := by
  simp only [powerQuantileSlack]

theorem powerQuantileSlack_pos {B : ℕ} (hB : 1 ≤ B) : 0 < powerQuantileSlack B := by
  rw [powerQuantileSlack_def]
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < 1 / (B : ℝ) := by positivity
  have h2 : 0 ≤ Real.sqrt (Real.log (B : ℝ) / (2 * (B : ℝ))) := Real.sqrt_nonneg _
  linarith

/-- Asymptotic rate $\frac{1}{B} + \sqrt{\frac{\log B}{2B}} = O(B^{-1/2}(\log B)^{1/2})$ as
$B \to \infty$ (Proposition 1). -/
theorem isBigO_powerQuantileSlack :
    powerQuantileSlack =O[atTop]
      fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (B : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with B hB
  have hB_ge3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (B : ℝ) := by
    rw [Real.le_log_iff_exp_le hB_pos]
    linarith [Real.exp_one_lt_three]
  have hlog_pos : 0 < Real.log (B : ℝ) := by linarith
  have hsqrt_le : Real.sqrt (Real.log (B : ℝ) / (2 * (B : ℝ))) ≤
      (B : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (B : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hlog_pos.le (by positivity),
      Real.mul_rpow (by norm_num) hB_pos.le, Real.rpow_neg hB_pos.le]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    calc (Real.log (B : ℝ)) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ) * (B : ℝ) ^ (1 / 2 : ℝ))
        ≤ (Real.log (B : ℝ)) ^ (1 / 2 : ℝ) / (1 * (B : ℝ) ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = ((B : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (Real.log (B : ℝ)) ^ (1 / 2 : ℝ) := by ring
  have hinv_le : 1 / (B : ℝ) ≤
      (B : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (B : ℝ)) ^ (1 / 2 : ℝ) := by
    have h1 : 1 / (B : ℝ) = (B : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have h2 : (B : ℝ) ^ (-1 : ℝ) ≤ (B : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : (1 : ℝ) ≤ (Real.log (B : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow hlog_ge1 (by norm_num)
    calc 1 / (B : ℝ) ≤ (B : ℝ) ^ (-(1 / 2 : ℝ)) := h1.le.trans h2
      _ = (B : ℝ) ^ (-(1 / 2 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (B : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (B : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hB_pos.le _)
  rw [Real.norm_of_nonneg (powerQuantileSlack_pos (by omega)).le,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hB_pos.le _)
      (Real.rpow_nonneg hlog_pos.le _)), powerQuantileSlack_def]
  linarith

private lemma measurableSet_goodNoise {n p : ℕ} (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (c : ℝ) :
    MeasurableSet {ε : EuclideanSpace ℝ (Fin n) |
      ∀ π : Equiv.Perm (Fin n), powerLinearRemainder π β X Z ε < c} := by
  have hcont : ∀ π : Equiv.Perm (Fin n), Continuous (powerLinearRemainder π β X Z) := by
    intro π
    have hfn : powerLinearRemainder π β X Z = fun ε ↦
        ‖(augSpace X Z (permRows π Z))ᗮ.starProjection ε‖ ^ 2 -
          ‖(augSpace (permVec π X) Z (permRows π Z))ᗮ.starProjection ε‖ ^ 2 -
          2 * β * inner ℝ X
            ((augSpace (permVec π X) Z (permRows π Z))ᗮ.starProjection ε) := by
      ext ε
      simp [powerLinearRemainder_def, residNormSq_def, residProj_def]
    rw [hfn]
    refine (((continuous_norm.comp
      ((augSpace X Z (permRows π Z))ᗮ.starProjection.continuous)).pow 2).sub
      ((continuous_norm.comp
        ((augSpace (permVec π X) Z (permRows π Z))ᗮ.starProjection.continuous)).pow 2)).sub ?_
    exact continuous_const.mul (continuous_const.inner
      (augSpace (permVec π X) Z (permRows π Z))ᗮ.starProjection.continuous)
  have hopen : IsOpen {ε : EuclideanSpace ℝ (Fin n) |
      ∀ π : Equiv.Perm (Fin n), powerLinearRemainder π β X Z ε < c} := by
    rw [show {ε : EuclideanSpace ℝ (Fin n) |
        ∀ π : Equiv.Perm (Fin n), powerLinearRemainder π β X Z ε < c} =
      ⋂ π : Equiv.Perm (Fin n), {ε | powerLinearRemainder π β X Z ε < c} by ext; simp]
    exact isOpen_iInter_of_finite fun π ↦ isOpen_lt (hcont π) continuous_const
  exact hopen.measurableSet

private lemma measurableSet_conformalReject {n p B : ℕ} (R : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hY : Continuous Y) (α : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R) |
      conformalPValue (fun i ↦ pairedFStatLeft (p.2 i).1 X Z (Y p.1))
        (fun i ↦ pairedFStatRight (p.2 i).1 X Z (Y p.1)) ≤ α} := by
  have heq :
      {p : EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R) |
        conformalPValue (fun i ↦ pairedFStatLeft (p.2 i).1 X Z (Y p.1))
          (fun i ↦ pairedFStatRight (p.2 i).1 X Z (Y p.1)) ≤ α} =
      ⋃ ω : Fin B → fixedRowSubgroup R,
        {ε : EuclideanSpace ℝ (Fin n) |
          conformalPValue (fun i ↦ pairedFStatLeft (ω i).1 X Z (Y ε))
            (fun i ↦ pairedFStatRight (ω i).1 X Z (Y ε)) ≤ α} ×ˢ {ω} := by
    ext ⟨ε, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨ω, h, rfl⟩, fun ⟨_, h, heqω⟩ ↦ heqω ▸ h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun ω ↦ MeasurableSet.prod ?_ .of_discrete
  have hmeas_left : ∀ i : Fin B,
      Measurable fun ε ↦ pairedFStatLeft (ω i).1 X Z (Y ε) := by
    intro i
    have hfn : (fun ε ↦ pairedFStatLeft (ω i).1 X Z (Y ε)) =
        fun ε ↦ ‖(augSpace X Z (permRows (ω i).1 Z))ᗮ.starProjection (Y ε)‖ ^ 2 := by
      ext ε
      simp [pairedFStatLeft_def, residNormSq_def, residProj_def]
    rw [hfn]
    exact ((continuous_norm.comp
      ((augSpace X Z (permRows (ω i).1 Z))ᗮ.starProjection.continuous.comp hY)).pow 2).measurable
  have hmeas_right : ∀ i : Fin B,
      Measurable fun ε ↦ pairedFStatRight (ω i).1 X Z (Y ε) := by
    intro i
    have hfn : (fun ε ↦ pairedFStatRight (ω i).1 X Z (Y ε)) =
        fun ε ↦ ‖(augSpace (permVec (ω i).1 X) Z (permRows (ω i).1 Z))ᗮ.starProjection
          (Y ε)‖ ^ 2 := by
      ext ε
      simp [pairedFStatRight_def, residNormSq_def, residProj_def]
    rw [hfn]
    exact ((continuous_norm.comp
      ((augSpace (permVec (ω i).1 X) Z (permRows (ω i).1 Z))ᗮ.starProjection.continuous.comp
        hY)).pow 2).measurable
  have hmeas_pval : Measurable fun ε ↦
      conformalPValue (fun i ↦ pairedFStatLeft (ω i).1 X Z (Y ε))
        (fun i ↦ pairedFStatRight (ω i).1 X Z (Y ε)) := by
    classical
    have hfn : (fun ε ↦ conformalPValue (fun i ↦ pairedFStatLeft (ω i).1 X Z (Y ε))
        (fun i ↦ pairedFStatRight (ω i).1 X Z (Y ε))) =
        fun ε ↦ (1 + ∑ i : Fin B,
          ((if pairedFStatRight (ω i).1 X Z (Y ε) < pairedFStatLeft (ω i).1 X Z (Y ε)
              then (1 : ℝ) else 0) +
            (if pairedFStatLeft (ω i).1 X Z (Y ε) = pairedFStatRight (ω i).1 X Z (Y ε)
              then (1 / 2 : ℝ) else 0))) / ((B : ℝ) + 1) := by
      ext ε
      exact conformalPValue_def _ _
    rw [hfn]
    refine (measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)).div_const _
    refine Measurable.add ?_ ?_
    · exact Measurable.ite (measurableSet_lt (hmeas_right i) (hmeas_left i))
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_eq_fun (hmeas_left i) (hmeas_right i))
        measurable_const measurable_const
  exact hmeas_pval measurableSet_Iic

/-- **Proposition 1 (Power Lower Bound, Section 2.3 & Appendix A.4)**:
Under $Y = \beta X + Z\theta + \epsilon$ with $B \ge 1$ i.i.d. restricted permutations from
$\mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})$, the rejection probability of the fixed-row
conformal test is bounded below by the probability that the maximal linear remainder stays
strictly below $\beta^2 F_{D_{\mathcal{R}}}^{-1}(\alpha - \delta_B; X, Z)$ minus $B^{-1}$, where
$\delta_B = \frac{1}{B} + \sqrt{\frac{\log B}{2B}}$. -/
theorem proposition1_power_lower_bound {n p B : ℕ} (hB : 1 ≤ B)
    (R : Finset (Fin n)) (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (θ : Fin p → ℝ) (α : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] :
    let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun ε ↦ β • X + WithLp.toLp 2 (Z.mulVec θ) + ε
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R)).real
      {p | conformalPValue (fun i ↦ pairedFStatLeft (p.2 i).1 X Z (Y p.1))
             (fun i ↦ pairedFStatRight (p.2 i).1 X Z (Y p.1)) ≤ α} ≥
      P.real {ε | Finset.univ.sup' Finset.univ_nonempty
          (fun π : Equiv.Perm (Fin n) ↦ powerLinearRemainder π β X Z ε) <
          β ^ 2 * collinearityResidQuantile R X Z (α - powerQuantileSlack B)} -
        1 / (B : ℝ) := by
  classical
  intro Y
  let μ₀ := uniformFixedRowLaw R
  let μ := Measure.pi fun _ : Fin B ↦ μ₀
  let α₀ := α - powerQuantileSlack B
  let q₀ := collinearityResidQuantile R X Z α₀
  let E_good := {ε : EuclideanSpace ℝ (Fin n) |
    Finset.univ.sup' Finset.univ_nonempty
      (fun π : Equiv.Perm (Fin n) ↦ powerLinearRemainder π β X Z ε) < β ^ 2 * q₀}
  let A := {p : EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R) |
    conformalPValue (fun i ↦ pairedFStatLeft (p.2 i).1 X Z (Y p.1))
      (fun i ↦ pairedFStatRight (p.2 i).1 X Z (Y p.1)) ≤ α}
  have hE_eq : E_good = {ε : EuclideanSpace ℝ (Fin n) |
      ∀ π : Equiv.Perm (Fin n), powerLinearRemainder π β X Z ε < β ^ 2 * q₀} := by
    ext ε
    simp [E_good, Finset.sup'_lt_iff]
  by_cases hcond_pos : 0 < α₀ ∧ β ≠ 0
  · rcases hcond_pos with ⟨hα_lo, hβ⟩
    let η := Real.sqrt (Real.log (B : ℝ) / (2 * (B : ℝ)))
    have hB_pos_real : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hY_cont : Continuous Y :=
      (continuous_const.add continuous_const).add continuous_id
    have hA_meas : MeasurableSet A := measurableSet_conformalReject R X Z Y hY_cont α
    have hE_meas : MeasurableSet E_good := by
      rw [hE_eq]
      exact measurableSet_goodNoise β X Z (β ^ 2 * q₀)
    have hcond : ∀ ε ∈ E_good, 1 - ENNReal.ofReal (1 / (B : ℝ)) ≤ μ (Prod.mk ε ⁻¹' A) := by
      intro ε hε
      rw [hE_eq] at hε
      let U : fixedRowSubgroup R → ℝ := fun π ↦
        (if pairedFStatRight π.1 X Z (Y ε) < pairedFStatLeft π.1 X Z (Y ε)
            then (1 : ℝ) else 0) +
          (if pairedFStatLeft π.1 X Z (Y ε) = pairedFStatRight π.1 X Z (Y ε)
            then (1 / 2 : ℝ) else 0)
      have hU0 : ∀ π, 0 ≤ U π := fun π ↦ by dsimp [U]; split_ifs <;> linarith
      have hU1 : ∀ π, U π ≤ 1 := fun π ↦ by dsimp [U]; split_ifs <;> linarith
      have hU_le_ind : ∀ π : fixedRowSubgroup R,
          U π ≤ {π' : fixedRowSubgroup R | collinearityResidSq X Z π'.1 < q₀}.indicator
            (fun _ ↦ (1 : ℝ)) π := by
        intro π
        have hdiff := pairedFStat_sub_eq π.1 β X Z θ ε
        dsimp [Y] at hdiff
        have hrem : powerLinearRemainder π.1 β X Z ε < β ^ 2 * q₀ := hε π.1
        have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
        let S_lt := {π' : fixedRowSubgroup R | collinearityResidSq X Z π'.1 < q₀}
        by_cases hlt : pairedFStatRight π.1 X Z (Y ε) < pairedFStatLeft π.1 X Z (Y ε)
        · have hcol : π ∈ S_lt := by
            change collinearityResidSq X Z π.1 < q₀
            have : 0 < β ^ 2 * (q₀ - collinearityResidSq X Z π.1) := by linarith
            have : 0 < q₀ - collinearityResidSq X Z π.1 := (mul_pos_iff_of_pos_left hβ2).mp this
            linarith
          rw [Set.indicator_of_mem hcol]
          simp only [U, hlt, ne_of_gt hlt, ↓reduceIte, add_zero, le_refl]
        · by_cases heq : pairedFStatLeft π.1 X Z (Y ε) = pairedFStatRight π.1 X Z (Y ε)
          · have hcol : π ∈ S_lt := by
              change collinearityResidSq X Z π.1 < q₀
              have : 0 < β ^ 2 * (q₀ - collinearityResidSq X Z π.1) := by linarith
              have : 0 < q₀ - collinearityResidSq X Z π.1 := (mul_pos_iff_of_pos_left hβ2).mp this
              linarith
            rw [Set.indicator_of_mem hcol]
            simp only [U, heq, ↓reduceIte]
            norm_num
          · have hU_zero : U π = 0 := by simp [U, hlt, heq]
            rw [hU_zero]
            exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) π
      have hlaw_prob : IsProbabilityMeasure (collinearityResidLaw R X Z) := by
        refine ⟨?_⟩
        rw [collinearityResidLaw_def, Measure.map_apply .of_discrete MeasurableSet.univ]
        simp
      have hmean_le : (∫ π, U π ∂μ₀) ≤ α₀ := by
        calc (∫ π, U π ∂μ₀)
            ≤ ∫ π, {π' : fixedRowSubgroup R | collinearityResidSq X Z π'.1 < q₀}.indicator
                (fun _ ↦ (1 : ℝ)) π ∂μ₀ :=
              integral_mono Integrable.of_finite Integrable.of_finite hU_le_ind
          _ = μ₀.real {π' : fixedRowSubgroup R | collinearityResidSq X Z π'.1 < q₀} := by
              rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]
          _ = (collinearityResidLaw R X Z).real (Set.Iio q₀) := by
              rw [collinearityResidLaw_def, map_measureReal_apply .of_discrete measurableSet_Iio]
              rfl
          _ ≤ α₀ := by
              dsimp [q₀]
              rw [collinearityResidQuantile_def]
              exact (collinearityResidLaw R X Z).measureReal_Iio_quantile_le hα_lo
      by_cases hη_pos : 0 < η
      · have hcompl_sub : (Prod.mk ε ⁻¹' A)ᶜ ⊆
            {ω : Fin B → fixedRowSubgroup R | α₀ + η ≤ (∑ i : Fin B, U (ω i)) / (B : ℝ)} := by
          intro ω hω
          simp only [Set.mem_compl_iff, Set.mem_preimage, A, Set.mem_ofPred_eq, not_le] at hω ⊢
          rw [conformalPValue_def] at hω
          have h1 : α * ((B : ℝ) + 1) < 1 + ∑ i : Fin B, U (ω i) :=
            (lt_div_iff₀ (by positivity)).mp hω
          have hα_pos : 0 < α := by linarith [powerQuantileSlack_pos hB]
          have hα_expand : α * ((B : ℝ) + 1) = α * (B : ℝ) + α := by ring
          have hsum_ge : α * (B : ℝ) - 1 ≤ ∑ i : Fin B, U (ω i) := by linarith
          have hdiv : α - 1 / (B : ℝ) ≤ (∑ i : Fin B, U (ω i)) / (B : ℝ) := by
            rw [le_div_iff₀ hB_pos_real]
            have : (α - 1 / (B : ℝ)) * (B : ℝ) = α * (B : ℝ) - 1 := by
              field_simp [hB_pos_real.ne']
            linarith
          have hα₀η : α₀ + η = α - 1 / (B : ℝ) := by
            dsimp [α₀, η]
            rw [powerQuantileSlack_def]
            ring
          rw [hα₀η]
          exact hdiv
        have hexp_le : Real.exp (-2 * (B : ℝ) * η ^ 2) ≤ 1 / (B : ℝ) := by
          have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB_ge1
          have hη_sq : η ^ 2 = Real.log (B : ℝ) / (2 * (B : ℝ)) := by
            dsimp [η]
            exact Real.sq_sqrt (by positivity)
          have hexp_arg : -2 * (B : ℝ) * η ^ 2 = -Real.log (B : ℝ) := by
            rw [hη_sq]
            field_simp [hB_pos_real.ne']
          rw [hexp_arg, Real.exp_neg, Real.exp_log hB_pos_real, one_div]
        have hcompl_real : μ.real (Prod.mk ε ⁻¹' A)ᶜ ≤ 1 / (B : ℝ) :=
          (measureReal_mono hcompl_sub).trans
            ((hoeffding_unitInterval_pi R hU0 hU1 hmean_le hη_pos).trans hexp_le)
        have hcompl_enn : μ (Prod.mk ε ⁻¹' A)ᶜ ≤ ENNReal.ofReal (1 / (B : ℝ)) := by
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal hcompl_real
        have hpart : μ (Prod.mk ε ⁻¹' A) + μ (Prod.mk ε ⁻¹' A)ᶜ = 1 := by
          rw [measure_add_measure_compl .of_discrete, measure_univ]
        have hsum1 : 1 ≤ μ (Prod.mk ε ⁻¹' A) + ENNReal.ofReal (1 / (B : ℝ)) := by
          calc (1 : ℝ≥0∞) = μ (Prod.mk ε ⁻¹' A) + μ (Prod.mk ε ⁻¹' A)ᶜ := hpart.symm
            _ ≤ μ (Prod.mk ε ⁻¹' A) + ENNReal.ofReal (1 / (B : ℝ)) := by gcongr
        exact tsub_le_iff_right.mpr hsum1
      · have hB_eq1 : B = 1 := by
          by_contra hne1
          have hB_ge2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 2 ≤ B by omega)
          have hlog_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
          exact hη_pos (Real.sqrt_pos.mpr (by positivity))
        subst hB_eq1
        simp
    have hprod : (P.prod μ) A = ∫⁻ ε, μ (Prod.mk ε ⁻¹' A) ∂P :=
      Measure.prod_apply hA_meas
    have hlint : P E_good ≤ (P.prod μ) A + ENNReal.ofReal (1 / (B : ℝ)) := by
      have h1 : P E_good = ∫⁻ _ in E_good, (1 : ℝ≥0∞) ∂P := by
        rw [setLIntegral_const, one_mul]
      have h2 : ∫⁻ _ in E_good, (1 : ℝ≥0∞) ∂P ≤
          ∫⁻ ε in E_good, (μ (Prod.mk ε ⁻¹' A) + ENNReal.ofReal (1 / (B : ℝ))) ∂P := by
        refine setLIntegral_mono' hE_meas fun ε hε ↦ ?_
        exact tsub_le_iff_right.mp (hcond ε hε)
      have h3 : ∫⁻ ε in E_good, (μ (Prod.mk ε ⁻¹' A) + ENNReal.ofReal (1 / (B : ℝ))) ∂P =
          (∫⁻ ε in E_good, μ (Prod.mk ε ⁻¹' A) ∂P) +
            P E_good * ENNReal.ofReal (1 / (B : ℝ)) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
      have h4 : (∫⁻ ε in E_good, μ (Prod.mk ε ⁻¹' A) ∂P) ≤ (P.prod μ) A := by
        rw [hprod]
        exact setLIntegral_le_lintegral E_good _
      have h5 : P E_good * ENNReal.ofReal (1 / (B : ℝ)) ≤ ENNReal.ofReal (1 / (B : ℝ)) := by
        calc P E_good * ENNReal.ofReal (1 / (B : ℝ)) ≤ 1 * ENNReal.ofReal (1 / (B : ℝ)) :=
              mul_le_mul_of_nonneg_right prob_le_one (by positivity)
          _ = ENNReal.ofReal (1 / (B : ℝ)) := one_mul _
      calc P E_good = ∫⁻ _ in E_good, (1 : ℝ≥0∞) ∂P := h1
        _ ≤ ∫⁻ ε in E_good, (μ (Prod.mk ε ⁻¹' A) + ENNReal.ofReal (1 / (B : ℝ))) ∂P := h2
        _ = (∫⁻ ε in E_good, μ (Prod.mk ε ⁻¹' A) ∂P) +
              P E_good * ENNReal.ofReal (1 / (B : ℝ)) := h3
        _ ≤ (P.prod μ) A + ENNReal.ofReal (1 / (B : ℝ)) := add_le_add h4 h5
    have hreal : P.real E_good ≤ (P.prod μ).real A + 1 / (B : ℝ) := by
      have hfin : (P.prod μ) A + ENNReal.ofReal (1 / (B : ℝ)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
      have htr := ENNReal.toReal_mono hfin hlint
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr
    dsimp [A, E_good, q₀, α₀, μ, μ₀] at hreal
    linarith
  · have hprod_zero : β ^ 2 * q₀ = 0 := by
      rw [not_and_or, not_lt, not_ne_iff] at hcond_pos
      rcases hcond_pos with hα_nonpos | rfl
      · have hq0 : q₀ = 0 := by
          dsimp [q₀]
          rw [collinearityResidQuantile_def, Measure.quantile_of_nonpos _ hα_nonpos]
        rw [hq0, mul_zero]
      · ring
    have hE_empty : E_good = ∅ := by
      rw [hE_eq, hprod_zero]
      ext ε
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨1, le_of_eq (powerLinearRemainder_one β X Z ε).symm⟩
    have hB_nonneg : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    have hA_nonneg : (0 : ℝ) ≤ (P.prod μ).real A := measureReal_nonneg
    dsimp [A, E_good, q₀, α₀, μ, μ₀] at hE_empty hA_nonneg
    rw [hE_empty, measureReal_empty]
    linarith

/-- **Counterexample to the Non-Strict Inequality in Proposition 1**:
In Proposition 1 and Appendix A.4, replacing the strict remainder bound $<$ by $\le$ fails
under all standing assumptions—including $n = 3 > 2p$, full column rank $\mathrm{rank}(Z) = 1 = p$,
$X \notin \mathcal{C}(Z)$, arbitrary $B$, $\beta \in \mathbb{R}$, $\theta$, quantile shift
$\delta \in \mathbb{R}$, error term $r < 1$, and any probability measure $P$ on $\mathbb{R}^3$
(in particular any exchangeable noise law). For $X = (1, 1, 1)^\top$, $Z = (1, 0, 0)^\top$,
$\mathcal{R} = \emptyset$, and $\alpha = 1/2$, every permutation fixes $X$, so
$T_{i,0} = T_{0,i}$ and $p_{\mathrm{val}} = \frac{1 + B/2}{B+1} > 1/2$ everywhere, while
$g(P_\pi, \epsilon; X, Z) = 0 \le \beta^2 F_{D_{\mathcal{R}}}^{-1}(1/2 - \delta; X, Z) = 0$
everywhere. -/
theorem proposition1_counterexample_nonStrict :
    let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let Z : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
    let R : Finset (Fin 3) := ∅
    Z.rank = 1 ∧
      X ∉ colSpace Z ∧
      ∀ (B : ℕ) (β : ℝ) (θ : Fin 1 → ℝ) (δ r : ℝ), r < 1 →
        ∀ (P : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure P],
        let Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
          fun ε ↦ β • X + WithLp.toLp 2 (Z.mulVec θ) + ε
        (P.prod (Measure.pi fun _ : Fin B ↦ uniformFixedRowLaw R)).real
          {p | conformalPValue (fun i ↦ pairedFStatLeft (p.2 i).1 X Z (Y p.1))
                 (fun i ↦ pairedFStatRight (p.2 i).1 X Z (Y p.1)) ≤ (1 / 2 : ℝ)} <
          P.real {ε | Finset.univ.sup' Finset.univ_nonempty
              (fun π : Equiv.Perm (Fin 3) ↦ powerLinearRemainder π β X Z ε) ≤
              β ^ 2 * collinearityResidQuantile R X Z ((1 / 2 : ℝ) - δ)} - r := by
  intro X Z R
  have hX_const : ∀ i : Fin 3, X i = 1 := by
    intro i
    fin_cases i <;> rfl
  have hpermX : ∀ π : Equiv.Perm (Fin 3), permVec π X = X := by
    intro π
    ext i
    simp [permVec_apply, hX_const]
  refine ⟨?_, ?_, ?_⟩
  · have hle : Z.rank ≤ 1 := by
      simpa using Matrix.rank_le_card_width Z
    have hne : Z.rank ≠ 0 := by
      rw [Matrix.rank, ne_eq, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
      intro hbot
      have h00 := congrArg (fun v : Fin 3 → ℝ ↦ v 0) (hbot (Z.mulVec ![1]) ⟨![1], rfl⟩)
      simp [Z] at h00
    omega
  · intro hmem
    rw [colSpace_def] at hmem
    have h1 : ∀ w ∈ Submodule.span ℝ (Set.range (matrixCol Z)), w 1 = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨j, rfl⟩
        fin_cases j
        simp [Z]
      | zero => simp
      | add _ _ _ _ ha hb =>
        simp only [PiLp.add_apply]
        rw [ha, hb, add_zero]
      | smul c _ _ ha =>
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [ha, mul_zero]
    have hX1 := h1 X hmem
    simp [X] at hX1
  · intro B β θ δ r hr P _ Y
    have hF_eq : ∀ (π : Equiv.Perm (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)),
        pairedFStatLeft π X Z y = pairedFStatRight π X Z y := by
      intro π y
      rw [pairedFStatLeft_def, pairedFStatRight_def, hpermX π]
    have hpval : ∀ (p : EuclideanSpace ℝ (Fin 3) × (Fin B → fixedRowSubgroup R)),
        conformalPValue (fun i ↦ pairedFStatLeft (p.2 i).1 X Z (Y p.1))
          (fun i ↦ pairedFStatRight (p.2 i).1 X Z (Y p.1)) =
          (1 + (B : ℝ) * (1 / 2 : ℝ)) / ((B : ℝ) + 1) := by
      intro p
      classical
      rw [conformalPValue_def]
      simp [hF_eq]
    have hpval_gt : (1 / 2 : ℝ) < (1 + (B : ℝ) * (1 / 2 : ℝ)) / ((B : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlhs_empty :
        {p : EuclideanSpace ℝ (Fin 3) × (Fin B → fixedRowSubgroup R) |
          conformalPValue (fun i ↦ pairedFStatLeft (p.2 i).1 X Z (Y p.1))
            (fun i ↦ pairedFStatRight (p.2 i).1 X Z (Y p.1)) ≤ (1 / 2 : ℝ)} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hpval p]
      exact hpval_gt
    have hcol_zero : ∀ π : Equiv.Perm (Fin 3), collinearityResidSq X Z π = 0 := by
      intro π
      rw [collinearityResidSq_def, hpermX π]
      have hmem : X ∈ augSpace X Z (permRows π Z) := by
        rw [augSpace_def]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self X))
      exact residNormSq_eq_zero_of_mem hmem
    have hν_dirac : collinearityResidLaw R X Z = Measure.dirac 0 := by
      rw [collinearityResidLaw_def]
      have hfn : (fun π : fixedRowSubgroup R ↦ collinearityResidSq X Z π.1) =
          fun _ ↦ (0 : ℝ) := funext fun π ↦ hcol_zero π.1
      rw [hfn, Measure.map_const, measure_univ, one_smul]
    have hquant_zero : ∀ t : ℝ, collinearityResidQuantile R X Z t = 0 := by
      intro t
      rw [collinearityResidQuantile_def, hν_dirac]
      rcases le_or_gt t 0 with ht0 | ht0
      · exact Measure.quantile_of_nonpos _ ht0
      · rcases le_or_gt t 1 with ht1 | ht1
        · have hset : {x : ℝ | t ≤ cdf (Measure.dirac (0 : ℝ)) x} = Set.Ici 0 := by
            ext x
            rw [Set.mem_ofPred_eq, Set.mem_Ici, cdf_eq_real, Measure.real_def,
              Measure.dirac_apply' (0 : ℝ) measurableSet_Iic]
            by_cases hx : 0 ≤ x
            · have hmem : (0 : ℝ) ∈ Set.Iic x := hx
              rw [Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]
              exact iff_of_true ht1 hx
            · have hnot : (0 : ℝ) ∉ Set.Iic x := hx
              rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
              exact iff_of_false (not_le.mpr ht0) hx
          rw [Measure.quantile_def, hset, csInf_Ici]
        · exact Measure.quantile_of_one_lt _ ht1
    have hrem_zero : ∀ (π : Equiv.Perm (Fin 3)) (ε : EuclideanSpace ℝ (Fin 3)),
        powerLinearRemainder π β X Z ε = 0 := by
      intro π ε
      rw [powerLinearRemainder_def, hpermX π, sub_self, zero_sub]
      have hmem : X ∈ augSpace X Z (permRows π Z) := by
        rw [augSpace_def]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self X))
      rw [← inner_residProj_left, residProj_eq_zero_of_mem hmem, inner_zero_left, mul_zero,
        neg_zero]
    have hrhs_univ :
        {ε : EuclideanSpace ℝ (Fin 3) | Finset.univ.sup' Finset.univ_nonempty
            (fun π : Equiv.Perm (Fin 3) ↦ powerLinearRemainder π β X Z ε) ≤
            β ^ 2 * collinearityResidQuantile R X Z ((1 / 2 : ℝ) - δ)} = Set.univ := by
      ext ε
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hquant_zero ((1 / 2 : ℝ) - δ), mul_zero]
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun π : Equiv.Perm (Fin 3) ↦ powerLinearRemainder π β X Z ε) = 0 := by
        simp_rw [hrem_zero]
        exact Finset.sup'_const Finset.univ_nonempty (0 : ℝ)
      rw [hsup]
    rw [hlhs_empty, measureReal_empty, hrhs_univ, Measure.real_def, measure_univ,
      ENNReal.toReal_one]
    linarith

end

end Papers.arxiv_2506_02906
