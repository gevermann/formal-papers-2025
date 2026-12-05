module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Dubey, Mrinal Kanti Roychowdhury,
   Saurabh Verma, "Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated
   function system", arXiv:2503.11105 (v2), https://arxiv.org/abs/2503.11105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11105.ConformalQuantization
public import Papers.arxiv_2503_11105.MainResult
public import Papers.arxiv_2503_11105.QuantizationPreliminaries
public import Mathlib.Dynamics.Ergodic.Ergodic
import TauCeti.Probability.Ergodic.BernoulliShift
import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Example 3.6: Concrete Condensation System with Conformal Source Measure on $\mathbb{R}$

This module formalizes Example 3.6
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex`, lines 473–501) of
Shivam Dubey, Mrinal Kanti Roychowdhury, and Saurabh Verma, *"Quantization dimension for a
generalized inhomogeneous bi-Lipschitz iterated function system"* (`arXiv:2503.11105v2`), providing
a complete concrete intended-domain instantiation on $\mathbb{R}$ of all bi-Lipschitz, conformal
(`Dynamics.IsConformalIFS`), inhomogeneous attractor, strong separation, condensation OSC, and
condensation measure structures:

* The Cantor bi-Lipschitz IFS $\mathcal{I}_1 = \{f_1, f_2\}$ on $\mathbb{R}$ with
  $f_1(x) = x / 3$ and $f_2(x) = (x + 2) / 3$ (`example36BiLipIFS`) and parameters
  $a_i = b_i = 1 / 3$ (`example36Param`, `isBiLipschitzIFS_example36`).
* The conformal IFS $\mathcal{I}_2 = \{g_1, g_2\}$ on $\mathbb{R}$ with
  $g_1(x) = \frac{2}{5} + \frac{1}{3}(x - \frac{2}{5})$ and
  $g_2(x) = \frac{3}{5} + \frac{1}{3}(x - \frac{3}{5})$ (`example36ConformalIFS`), compact seed
  set $X = [2/5, 3/5]$ (`example36SeedSet`), ambient open neighborhood $V = (3/10, 7/10)$
  (`example36OpenNbhd`), verification of `Dynamics.IsConformalIFS` (`isConformalIFS_example36`),
  and word derivative sup-norms $\|g_w'\|_V = (1 / 3)^{|w|}$ (`derivSupNorm_example36`).
* The interval mapping and strong separation properties on lines 479–491
  (`example36_conformal_mapsTo_Icc`, `example36_disjoint_f1_f2_Icc`,
  `example36_disjoint_fi_conformal_Icc`, `example36_disjoint_g1_g2_Icc`).
* The canonical self-conformal limit set $C \subseteq [2/5, 3/5]$ (`example36ConformalSet`),
  coding map $\pi : (\mathbb{N} \to \mathrm{Fin}\ 2) \to \mathbb{R}$ (`example36CodingMap`),
  uniform Bernoulli code measure $\hat{\nu}$ (`example36CodeMeasure`), self-conformal source
  measure $\nu = \hat{\nu} \circ \pi^{-1}$ (`example36CondensationSourceMeasure`), inhomogeneous
  attractor $K \subseteq [0, 1]$ (`example36InhomogeneousAttractor`), condensation weights
  $(1/3, 1/3, 1/3)$ (`example36Weights`), and condensation measure $\mu$
  (`example36CondensationMeasure`), together with proofs of all Theorem 3.1 hypotheses and
  `SatisfiesCondensationOSC` (`satisfiesCondensationOSC_example36`).
* Exact evaluation of the bi-Lipschitz dimension root
  $l_2 = d_2 = \frac{2 \log(1/2)}{\log(2/27)}$ (`example36_dimRoot_relation`,
  `example36_dimRoot_eq`), the conformal quantization dimension root
  $k_2 = D_2(\nu) = \frac{\log 2}{\log 3}$ (`example36_conformalDimRoot_eq`), and concrete
  instantiation of Theorem 3.1 (`example36_thm1_lower_bound`,
  `example36_thm1_quantizationDim_bounds`, `example36_lower_upper_quantizationDim_eq`).

## Main declarations

* `Papers.arxiv_2503_11105.example36BiLipIFS`
* `Papers.arxiv_2503_11105.example36Param`
* `Papers.arxiv_2503_11105.isBiLipschitzIFS_example36`
* `Papers.arxiv_2503_11105.example36ConformalIFS`
* `Papers.arxiv_2503_11105.example36SeedSet`
* `Papers.arxiv_2503_11105.example36OpenNbhd`
* `Papers.arxiv_2503_11105.isConformalIFS_example36`
* `Papers.arxiv_2503_11105.derivSupNorm_example36`
* `Papers.arxiv_2503_11105.example36_conformal_mapsTo_Icc`
* `Papers.arxiv_2503_11105.example36_disjoint_f1_f2_Icc`
* `Papers.arxiv_2503_11105.example36_disjoint_fi_conformal_Icc`
* `Papers.arxiv_2503_11105.example36_disjoint_g1_g2_Icc`
* `Papers.arxiv_2503_11105.example36ConformalSet`
* `Papers.arxiv_2503_11105.example36CodingMap`
* `Papers.arxiv_2503_11105.satisfiesSSC_example36ConformalIFS`
* `Papers.arxiv_2503_11105.example36CodeMeasure`
* `Papers.arxiv_2503_11105.isBoundedDistortionCodeMeasure_example36`
* `Papers.arxiv_2503_11105.ergodic_example36CodeMeasure`
* `Papers.arxiv_2503_11105.example36CondensationSourceMeasure`
* `Papers.arxiv_2503_11105.example36InhomogeneousAttractor`
* `Papers.arxiv_2503_11105.isInhomogeneousAttractor_example36`
* `Papers.arxiv_2503_11105.satisfiesCondensationSSC_example36`
* `Papers.arxiv_2503_11105.satisfiesCondensationOSC_example36`
* `Papers.arxiv_2503_11105.example36Weights`
* `Papers.arxiv_2503_11105.isCondensationWeights_example36`
* `Papers.arxiv_2503_11105.example36CondensationMeasure`
* `Papers.arxiv_2503_11105.isCondensationMeasure_example36`
* `Papers.arxiv_2503_11105.example36_dimRoot_relation`
* `Papers.arxiv_2503_11105.example36_dimRoot_eq`
* `Papers.arxiv_2503_11105.example36_conformalDimRoot_eq`
* `Papers.arxiv_2503_11105.example36_thm1_lower_bound`
* `Papers.arxiv_2503_11105.example36_thm1_quantizationDim_bounds`
* `Papers.arxiv_2503_11105.example36_lower_upper_quantizationDim_eq`
* `Papers.arxiv_2503_11105.prop3_5_literal_pb_false`
-/

public section

namespace Papers.arxiv_2503_11105

open MeasureTheory Filter Topology Set Metric Dynamics
open scoped ENNReal NNReal

/-! ### 1. Concrete Bi-Lipschitz and Conformal IFS Definitions -/

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:474`): The two-branch Cantor
bi-Lipschitz IFS $\mathcal{I}_1 = \{f_1, f_2\}$ on $\mathbb{R}$ defined by $f_1(x) = x / 3$
(indexed at $0$) and $f_2(x) = (x + 2) / 3$ (indexed at $1$). -/
noncomputable def example36BiLipIFS (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then x / 3 else (x + 2) / 3

theorem example36BiLipIFS_def (i : Fin 2) (x : ℝ) :
    example36BiLipIFS i x = if i = 0 then x / 3 else (x + 2) / 3 := by rfl

@[simp]
theorem example36BiLipIFS_zero (x : ℝ) :
    example36BiLipIFS 0 x = x / 3 := by rfl

@[simp]
theorem example36BiLipIFS_one (x : ℝ) :
    example36BiLipIFS 1 x = (x + 2) / 3 := by rfl

/-- Example 3.6 contraction parameter $a_i = b_i = 1 / 3$ for $i \in \mathrm{Fin}\ 2$. -/
noncomputable def example36Param : Fin 2 → ℝ :=
  fun _ ↦ 1 / 3

theorem example36Param_def :
    example36Param = fun _ : Fin 2 ↦ (1 / 3 : ℝ) := by rfl

@[simp]
theorem example36Param_apply (i : Fin 2) :
    example36Param i = 1 / 3 := by rfl

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:474`): $\mathcal{I}_1 = \{f_1, f_2\}$
is a contractive bi-Lipschitz IFS on $\mathbb{R}$ with lower and upper parameters
$a_i = b_i = 1 / 3$. -/
theorem isBiLipschitzIFS_example36 :
    IsBiLipschitzIFS example36BiLipIFS example36Param example36Param := by
  rw [isBiLipschitzIFS_iff]
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun i x y ↦ ?_⟩
  have hdist : dist (example36BiLipIFS i x) (example36BiLipIFS i y) = (1 / 3 : ℝ) * dist x y := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [example36BiLipIFS_zero, Real.dist_eq]
      rw [show x / 3 - y / 3 = (1 / 3 : ℝ) * (x - y) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    · simp only [example36BiLipIFS_one, Real.dist_eq]
      rw [show (x + 2) / 3 - (y + 2) / 3 = (1 / 3 : ℝ) * (x - y) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  simp [hdist]

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:474–477`): The two-branch conformal
IFS $\mathcal{I}_2 = \{g_1, g_2\}$ on $\mathbb{R}$ defined by
$g_1(x) = \frac{2}{5} + \frac{1}{3}(x - \frac{2}{5})$ (indexed at $0$) and
$g_2(x) = \frac{3}{5} + \frac{1}{3}(x - \frac{3}{5})$ (indexed at $1$). -/
noncomputable def example36ConformalIFS (j : Fin 2) (x : ℝ) : ℝ :=
  if j = 0 then 2 / 5 + (x - 2 / 5) / 3 else 3 / 5 + (x - 3 / 5) / 3

theorem example36ConformalIFS_def (j : Fin 2) (x : ℝ) :
    example36ConformalIFS j x =
      if j = 0 then 2 / 5 + (x - 2 / 5) / 3 else 3 / 5 + (x - 3 / 5) / 3 := by rfl

@[simp]
theorem example36ConformalIFS_zero (x : ℝ) :
    example36ConformalIFS 0 x = 2 / 5 + (x - 2 / 5) / 3 := by rfl

@[simp]
theorem example36ConformalIFS_one (x : ℝ) :
    example36ConformalIFS 1 x = 3 / 5 + (x - 3 / 5) / 3 := by rfl

/-- Canonical compact connected seed interval $[2/5, 3/5] \subset \mathbb{R}$ for Example 3.6's
conformal IFS $\mathcal{I}_2 = \{g_1, g_2\}$. -/
noncomputable def example36SeedSet : Set ℝ :=
  Icc (2 / 5 : ℝ) (3 / 5)

theorem example36SeedSet_def :
    example36SeedSet = Icc (2 / 5 : ℝ) (3 / 5) := by rfl

/-- Canonical open neighborhood $(3/10, 7/10) \supset [2/5, 3/5]$ on which `example36ConformalIFS`
is strictly contractive and conformal. -/
noncomputable def example36OpenNbhd : Set ℝ :=
  Ioo (3 / 10 : ℝ) (7 / 10)

theorem example36OpenNbhd_def :
    example36OpenNbhd = Ioo (3 / 10 : ℝ) (7 / 10) := by rfl

private lemma hasFDerivAt_wordMap_example36ConformalIFS (w : Word (Fin 2)) (x : ℝ) :
    HasFDerivAt (wordMap example36ConformalIFS w)
      (((3⁻¹ : ℝ) ^ w.length) • ContinuousLinearMap.id ℝ ℝ) x := by
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 4 / 15 else 2 / 5
  have hSc : ∀ j y, example36ConformalIFS j y = y / 3 + c j := fun j y ↦ by
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [c] <;> ring
  let L : ℝ →L[ℝ] ℝ := (3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hSf : ∀ j y, HasFDerivAt (example36ConformalIFS j) L y := fun j y ↦
    (((hasFDerivAt_id y).const_smul (3⁻¹ : ℝ)).add_const (c j)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by rw [hSc]; simp [div_eq_inv_mul])
  induction w with
  | nil => simpa using hasFDerivAt_id x
  | cons j u ih =>
    rw [wordMap_cons]
    exact (show L.comp (((3⁻¹ : ℝ) ^ u.length) • ContinuousLinearMap.id ℝ ℝ) =
      ((3⁻¹ : ℝ) ^ (j :: u).length) • ContinuousLinearMap.id ℝ ℝ by
        ext; simp [L, pow_succ']; ring) ▸ (hSf j (wordMap example36ConformalIFS u x)).comp x ih

/-- Example 3.6: $\mathcal{I}_2 = \{g_1, g_2\}$ satisfies `Dynamics.IsConformalIFS` on the compact
connected seed interval $[2/5, 3/5]$ with ambient open neighborhood $(3/10, 7/10)$. -/
theorem isConformalIFS_example36 :
    IsConformalIFS example36ConformalIFS (Icc (2 / 5 : ℝ) (3 / 5)) (Ioo (3 / 10 : ℝ) (7 / 10)) := by
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 4 / 15 else 2 / 5
  have hSc : ∀ j x, example36ConformalIFS j x = x / 3 + c j := fun j x ↦ by
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [c] <;> ring
  let L : ℝ →L[ℝ] ℝ := (3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hSf : ∀ j x, HasFDerivAt (example36ConformalIFS j) L x := fun j x ↦
    (((hasFDerivAt_id x).const_smul (3⁻¹ : ℝ)).add_const (c j)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [hSc]; simp [div_eq_inv_mul])
  have hSe : ∀ j x, fderiv ℝ (example36ConformalIFS j) x = L := fun j x ↦ (hSf j x).fderiv
  refine ⟨inferInstance, ⟨0⟩, isCompact_Icc, isConnected_Icc (by norm_num),
    ⟨1 / 2, by rw [interior_Icc]; norm_num⟩,
    fun j x hx ↦ by
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp <;>
        constructor <;> linarith [hx.1, hx.2],
    fun j x hx ↦ by
      rw [interior_Icc] at hx ⊢
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp <;>
        constructor <;> linarith [hx.1, hx.2],
    fun i j hij ↦ by
      dsimp only; rw [interior_Icc, disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · exact (hij rfl).elim
      · simp only [example36ConformalIFS_zero, example36ConformalIFS_one, mem_Ioo] at hx hy hxy
        linarith
      · simp only [example36ConformalIFS_zero, example36ConformalIFS_one, mem_Ioo] at hx hy hxy
        linarith
      · exact (hij rfl).elim,
    ⟨1 / 5, by norm_num, fun x hx r hr ↦ by
      rw [Module.finrank_self, pow_one, interior_Icc]
      have hvol : ∀ a b : ℝ, Ioo a b ⊆ ball x r ∩ Ioo (2 / 5 : ℝ) (3 / 5) →
          (1 / 5 : ℝ) * r ≤ b - a →
          (1 / 5 : ℝ) * r ≤ (volume (ball x r ∩ Ioo (2 / 5 : ℝ) (3 / 5))).toReal :=
        fun a b hs hba ↦ by
          have htr : (volume (Ioo a b)).toReal ≤
              (volume (ball x r ∩ Ioo (2 / 5 : ℝ) (3 / 5))).toReal :=
            ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
              (measure_mono inter_subset_left)) (measure_mono hs)
          rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hr.1])] at htr
          linarith
      rcases le_or_gt r (1 / 5) with hr_le | hr_gt
      · rcases le_or_gt x (1 / 2) with hx_le | hx_gt
        · exact hvol x (x + r / 2) (fun y hy ↦ ⟨by
            rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
            ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hr_le]⟩⟩) (by linarith [hr.1])
        · exact hvol (x - r / 2) x (fun y hy ↦ ⟨by
            rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
            ⟨by linarith [hy.1, hr_le], by linarith [hx.2, hy.2]⟩⟩) (by linarith [hr.1])
      · exact hvol (2 / 5) (3 / 5) (fun y hy ↦ ⟨by
          rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2],
          hy⟩) (by linarith [hr.2])⟩,
    isOpen_Ioo, isBounded_Ioo _ _, isConnected_Ioo (by norm_num),
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun j _ hx ↦ by
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp <;>
        constructor <;> linarith [hx.1, hx.2],
    fun j ↦ by
      convert isOpen_Ioo (a := 1 / 10 + c j) (b := 7 / 30 + c j) using 1
      ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨3 * (y - c j), ⟨by linarith [hy.1],
        by linarith [hy.2]⟩, by rw [hSc]; ring⟩⟩
      have : y = x / 3 + c j := hxy.symm.trans (hSc j x)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun j x _ y _ hxy ↦ by
      change example36ConformalIFS j x = example36ConformalIFS j y at hxy
      rw [hSc, hSc] at hxy; linarith,
    fun j ↦ (contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hSf j x).differentiableAt, by
      change Continuous (fun x ↦ fderiv ℝ (example36ConformalIFS j) x)
      simpa [hSe] using continuous_const⟩).contDiffOn,
    ⟨1, zero_lt_one, fun j ↦ ⟨0, fun x _ y _ ↦ by
      change edist (fderiv ℝ (example36ConformalIFS j) x)
        (fderiv ℝ (example36ConformalIFS j) y) ≤ _; simp [hSe]⟩⟩,
    fun j x _ ↦ ⟨L, hSf j x, 3⁻¹, by norm_num, LinearIsometry.id, rfl⟩,
    ⟨1 / 2, by norm_num, fun j x _ ↦ by
      change ‖fderiv ℝ (example36ConformalIFS j) x‖ < 1 / 2
      rw [hSe]; simp [L, norm_smul]; norm_num⟩,
    ⟨1, le_rfl, fun w x _ y _ ↦ by
      rw [(hasFDerivAt_wordMap_example36ConformalIFS w y).fderiv,
        (hasFDerivAt_wordMap_example36ConformalIFS w x).fderiv, one_mul]⟩⟩

/-- Example 3.6 word derivative supremum norm $\|g_w'\|_{(3/10, 7/10)} = (1 / 3)^{|w|}$. -/
theorem derivSupNorm_example36 (w : Word (Fin 2)) :
    derivSupNorm example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10)) w = (1 / 3 : ℝ) ^ w.length := by
  have hnorm : ∀ x : Ioo (3 / 10 : ℝ) (7 / 10),
      ‖fderiv ℝ (wordMap example36ConformalIFS w) x‖ = (1 / 3 : ℝ) ^ w.length := fun x ↦ by
    rw [(hasFDerivAt_wordMap_example36ConformalIFS w x).fderiv, norm_smul,
      ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by positivity)]
    norm_num
  have _ : Nonempty (Ioo (3 / 10 : ℝ) (7 / 10)) := ⟨⟨1 / 2, by norm_num⟩⟩
  rw [derivSupNorm_def]
  simp_rw [hnorm]
  exact ciSup_const

/-! ### 2. Interval Mapping and Strong Separation Properties -/

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:479–481`): Each conformal branch
$g_j$ maps $[2/5, 3/5]$ into $[2/5, 3/5]$. -/
theorem example36_conformal_mapsTo_Icc (j : Fin 2) :
    MapsTo (example36ConformalIFS j) (Icc (2 / 5 : ℝ) (3 / 5)) (Icc (2 / 5 : ℝ) (3 / 5)) := by
  rintro x ⟨hx0, hx1⟩
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simp only [example36ConformalIFS_zero, mem_Icc]
    constructor <;> linarith
  · simp only [example36ConformalIFS_one, mem_Icc]
    constructor <;> linarith

/-- Each bi-Lipschitz branch $f_i$ maps $[0, 1]$ into $[0, 1]$. -/
theorem example36_biLip_mapsTo_Icc (i : Fin 2) :
    MapsTo (example36BiLipIFS i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  rintro x ⟨hx0, hx1⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [example36BiLipIFS_zero, mem_Icc]
    constructor <;> linarith
  · simp only [example36BiLipIFS_one, mem_Icc]
    constructor <;> linarith

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:484`):
$f_1([0, 1]) \cap f_2([0, 1]) = \emptyset$. -/
theorem example36_disjoint_f1_f2_Icc :
    Disjoint (example36BiLipIFS 0 '' Icc (0 : ℝ) 1) (example36BiLipIFS 1 '' Icc (0 : ℝ) 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, ⟨_, hx1⟩, rfl⟩ ⟨y, ⟨hy0, _⟩, hxy⟩
  simp only [example36BiLipIFS_zero, example36BiLipIFS_one] at hxy ⊢
  linarith

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:486`):
$f_i([0, 1]) \cap [2/5, 3/5] = \emptyset$ for both branches $i \in \mathrm{Fin}\ 2$. -/
theorem example36_disjoint_fi_conformal_Icc (i : Fin 2) :
    Disjoint (example36BiLipIFS i '' Icc (0 : ℝ) 1) (Icc (2 / 5 : ℝ) (3 / 5)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩ ⟨hy0, hy1⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [example36BiLipIFS_zero] at hy0 hy1
    linarith
  · simp only [example36BiLipIFS_one] at hy0 hy1
    linarith

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:490`):
$g_1([2/5, 3/5]) \cap g_2([2/5, 3/5]) = \emptyset$. -/
theorem example36_disjoint_g1_g2_Icc :
    Disjoint (example36ConformalIFS 0 '' Icc (2 / 5 : ℝ) (3 / 5))
      (example36ConformalIFS 1 '' Icc (2 / 5 : ℝ) (3 / 5)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, ⟨_, hx1⟩, rfl⟩ ⟨y, ⟨hy0, _⟩, hxy⟩
  simp only [example36ConformalIFS_zero, example36ConformalIFS_one] at hxy ⊢
  linarith

/-! ### 3. Self-Conformal Attractor, Coding Map, and Bernoulli Code Measure -/

/-- The canonical self-conformal limit set $C \subseteq [2/5, 3/5]$ of
$\mathcal{I}_2 = \{g_1, g_2\}$ in Example 3.6. -/
noncomputable def example36ConformalSet : Set ℝ :=
  isConformalIFS_example36.limitSet

theorem example36ConformalSet_def :
    example36ConformalSet = isConformalIFS_example36.limitSet := by rfl

/-- The canonical symbolic coding map $\pi : (\mathbb{N} \to \mathrm{Fin}\ 2) \to \mathbb{R}$ for
$\mathcal{I}_2 = \{g_1, g_2\}$ onto `example36ConformalSet`. -/
noncomputable def example36CodingMap : (ℕ → Fin 2) → ℝ :=
  isConformalIFS_example36.codingMap

theorem example36CodingMap_def :
    example36CodingMap = isConformalIFS_example36.codingMap := by rfl

/-- The self-conformal attractor `example36ConformalSet` is contained in $[2/5, 3/5]$. -/
theorem example36ConformalSet_subset_Icc :
    example36ConformalSet ⊆ Icc (2 / 5 : ℝ) (3 / 5) :=
  isConformalIFS_example36.limitSet_subset_X

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:490`): The conformal IFS
$\mathcal{I}_2 = \{g_1, g_2\}$ satisfies the Strong Separation Condition on
`isConformalIFS_example36.limitSet`. -/
theorem satisfiesSSC_example36ConformalIFS :
    SatisfiesSSC example36ConformalIFS isConformalIFS_example36.limitSet := by
  refine ⟨isCompact_limitSet_of_isConformalIFS isConformalIFS_example36,
    isConformalIFS_example36.limitSet_nonempty,
    isConformalIFS_example36.limitSet_eq_iUnion.symm, fun i j hij ↦ ?_⟩
  have hsub : ∀ k : Fin 2, example36ConformalIFS k '' isConformalIFS_example36.limitSet ⊆
      example36ConformalIFS k '' Icc (2 / 5 : ℝ) (3 / 5) :=
    fun k ↦ image_mono isConformalIFS_example36.limitSet_subset_X
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact (hij rfl).elim
  · exact example36_disjoint_g1_g2_Icc.mono (hsub 0) (hsub 1)
  · exact example36_disjoint_g1_g2_Icc.symm.mono (hsub 1) (hsub 0)
  · exact (hij rfl).elim

/-- The uniform Bernoulli product measure $\hat{\nu}$ with weights $(1/2, 1/2)$ on the symbolic
space $\mathbb{N} \to \mathrm{Fin}\ 2$. -/
noncomputable def example36CodeMeasure : Measure (ℕ → Fin 2) :=
  bernoulliSymMeasure (fun _ : Fin 2 ↦ (1 / 2 : ℝ))

theorem example36CodeMeasure_def :
    example36CodeMeasure = bernoulliSymMeasure (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by rfl

private lemma measurable_seqShift_fin2 :
    Measurable (seqShift : (ℕ → Fin 2) → ℕ → Fin 2) :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)

private lemma example36CodeMeasure_wordCylinder (w : Word (Fin 2)) :
    example36CodeMeasure (PiNat.wordCylinder w) = ENNReal.ofReal ((1 / 2 : ℝ) ^ w.length) := by
  rw [example36CodeMeasure_def,
    bernoulliSymMeasure_wordCylinder (fun _ ↦ by norm_num) (by simp) w,
    wordProd_const]

private lemma example36CodeMeasure_wordCylinder_toReal (w : Word (Fin 2)) :
    (example36CodeMeasure (PiNat.wordCylinder w)).toReal = (1 / 2 : ℝ) ^ w.length := by
  rw [example36CodeMeasure_wordCylinder, ENNReal.toReal_ofReal (by positivity)]

private lemma isProbabilityMeasure_example36CodeMeasure :
    IsProbabilityMeasure example36CodeMeasure := by
  constructor
  rw [← PiNat.wordCylinder_nil (α := Fin 2), example36CodeMeasure_wordCylinder]
  simp

private lemma example36CodeMeasure_map_seqShift :
    example36CodeMeasure.map seqShift = example36CodeMeasure := by
  set μ₀ : Measure (Fin 2) := ∑ i : Fin 2, ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac i
  have hprob₀ : IsProbabilityMeasure μ₀ := by
    constructor
    rw [finset_sum_measure_apply]
    simp only [Fin.sum_univ_two, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ μ₀) fun s u hu ↦ ?_
  rw [Measure.map_apply measurable_seqShift_fin2
    (MeasurableSet.pi s.countable_toSet fun n _ ↦ hu n)]
  let s' : Finset ℕ := s.image (· + 1)
  let u' : ℕ → Set (Fin 2) := fun k ↦ u (k - 1)
  have hpre : seqShift ⁻¹' Set.pi (s : Set ℕ) u = Set.pi (s' : Set ℕ) u' := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, s', u', seqShift_apply]
    constructor
    · rintro h _ ⟨n, hn, rfl⟩
      simpa using h n hn
    · intro h n hn
      simpa using h (n + 1) ⟨n, hn, rfl⟩
  rw [hpre, example36CodeMeasure_def, bernoulliSymMeasure_def,
    Measure.infinitePi_pi _ (fun k _ ↦ hu (k - 1)),
    Finset.prod_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  exact Finset.prod_congr rfl fun n _ ↦ rfl

/-- `example36CodeMeasure` is a shift-invariant bounded distortion code measure with distortion
constant $L = 1$ (Remark 1.5). -/
theorem isBoundedDistortionCodeMeasure_example36 :
    IsBoundedDistortionCodeMeasure example36CodeMeasure 1 where
  isProbabilityMeasure := isProbabilityMeasure_example36CodeMeasure
  shift_invariant := example36CodeMeasure_map_seqShift
  one_le_L := le_rfl
  cylinder_pos w := by
    rw [example36CodeMeasure_wordCylinder_toReal]
    positivity
  distortion_lower u v := by
    simp only [example36CodeMeasure_wordCylinder_toReal, List.length_append, pow_add, inv_one,
      one_mul, le_refl]
  distortion_upper u v := by
    simp only [example36CodeMeasure_wordCylinder_toReal, List.length_append, pow_add, one_mul,
      le_refl]

private lemma ergodic_bernoulliSymMeasure_fin2 {p : Fin 2 → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i : Fin 2, p i = 1) :
    Ergodic seqShift (bernoulliSymMeasure p) := by
  set μ₀ : Measure (Fin 2) := ∑ i : Fin 2, ENNReal.ofReal (p i) • Measure.dirac i
  have hprob₀ : IsProbabilityMeasure μ₀ := by
    constructor
    rw [finset_sum_measure_apply]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        (ENNReal.ofReal (p i) • Measure.dirac i) univ = ENNReal.ofReal (p i) := fun i _ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
        Pi.one_apply, mul_one]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1,
      ENNReal.ofReal_one]
  have hshift : (seqShift : (ℕ → Fin 2) → ℕ → Fin 2) = TauCeti.Probability.shift (Fin 2) := by
    funext ω n
    rw [seqShift_apply, TauCeti.Probability.shift_apply]
  rw [hshift, bernoulliSymMeasure_def]
  exact MeasureTheory.Measure.ergodic_shift_infinitePi_const μ₀

/-- `example36CodeMeasure` is ergodic with respect to the shift `seqShift` (Note 1.3,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:295`). -/
theorem ergodic_example36CodeMeasure :
    Ergodic seqShift example36CodeMeasure :=
  ergodic_bernoulliSymMeasure_fin2 (fun _ ↦ by norm_num) (by simp)

/-- The self-conformal source probability measure $\nu = \hat{\nu} \circ \pi^{-1}$ on
$\mathbb{R}$ in Example 3.6. -/
noncomputable def example36CondensationSourceMeasure : Measure ℝ :=
  example36CodeMeasure.map isConformalIFS_example36.codingMap

theorem example36CondensationSourceMeasure_def :
    example36CondensationSourceMeasure =
      example36CodeMeasure.map isConformalIFS_example36.codingMap := by rfl

/-- `example36CondensationSourceMeasure` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_example36CondensationSourceMeasure :
    IsProbabilityMeasure example36CondensationSourceMeasure := by
  have := isProbabilityMeasure_example36CodeMeasure
  have hmeas := measurable_codingMap_of_isConformalIFS isConformalIFS_example36
  rw [example36CondensationSourceMeasure_def,
    Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable]
  infer_instance

/-- `example36CondensationSourceMeasure` is supported on `example36ConformalSet`:
$\nu(C^c) = 0$. -/
theorem example36_condensationSourceMeasure_compl_eq_zero :
    example36CondensationSourceMeasure example36ConformalSetᶜ = 0 :=
  limitSet_compl_map_codingMap_eq_zero isConformalIFS_example36 example36CodeMeasure

/-! ### 4. Inhomogeneous Attractor $K$, Condensation Weights, and Condensation Measure $\mu$ -/

/-- The inhomogeneous invariant set
$K = \overline{\bigcup_{w \in \Sigma^*} f_w(C)} \subseteq [0, 1]$
associated with $(\mathcal{I}_1, C)$ in Example 3.6. -/
noncomputable def example36InhomogeneousAttractor : Set ℝ :=
  closure (⋃ w : Word (Fin 2), wordMap example36BiLipIFS w '' example36ConformalSet)

theorem example36InhomogeneousAttractor_def :
    example36InhomogeneousAttractor =
      closure (⋃ w : Word (Fin 2), wordMap example36BiLipIFS w '' example36ConformalSet) := by rfl

private lemma wordMap_example36BiLipIFS_image_Icc_subset (w : Word (Fin 2)) :
    wordMap example36BiLipIFS w '' Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
  ifsCell_subset_of_mapsTo (fun i ↦ (example36_biLip_mapsTo_Icc i).image_subset) w

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:482`): The inhomogeneous invariant set
`example36InhomogeneousAttractor` is contained in $[0, 1]$. -/
theorem example36InhomogeneousAttractor_subset_Icc :
    example36InhomogeneousAttractor ⊆ Icc (0 : ℝ) 1 := by
  have hC01 : example36ConformalSet ⊆ Icc (0 : ℝ) 1 :=
    example36ConformalSet_subset_Icc.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  refine closure_minimal (iUnion_subset fun w ↦ ?_) isClosed_Icc
  exact (image_mono hC01).trans (wordMap_example36BiLipIFS_image_Icc_subset w)

/-- `example36InhomogeneousAttractor` is a genuine inhomogeneous attractor of
`example36BiLipIFS` with condensation set `example36ConformalSet`. -/
theorem isInhomogeneousAttractor_example36 :
    IsInhomogeneousAttractor example36BiLipIFS example36ConformalSet
      example36InhomogeneousAttractor := by
  have hC_comp := isCompact_limitSet_of_isConformalIFS isConformalIFS_example36
  have hC_ne := isConformalIFS_example36.limitSet_nonempty
  have hf := isBiLipschitzIFS_example36
  have hK_comp : IsCompact example36InhomogeneousAttractor :=
    isCompact_Icc.of_isClosed_subset isClosed_closure example36InhomogeneousAttractor_subset_Icc
  have hC_sub_K : example36ConformalSet ⊆ example36InhomogeneousAttractor := by
    calc
      example36ConformalSet = wordMap example36BiLipIFS [] '' example36ConformalSet := by simp
      _ ⊆ ⋃ w : Word (Fin 2), wordMap example36BiLipIFS w '' example36ConformalSet :=
        subset_iUnion (fun w : Word (Fin 2) ↦
          wordMap example36BiLipIFS w '' example36ConformalSet) []
      _ ⊆ example36InhomogeneousAttractor := subset_closure
  refine ⟨hC_comp, hC_ne, hK_comp, hC_ne.mono hC_sub_K, Subset.antisymm ?_ ?_⟩
  · refine union_subset (iUnion_subset fun i ↦ ?_) hC_sub_K
    rw [example36InhomogeneousAttractor_def]
    refine (image_closure_subset_closure_image (hf.continuous i)).trans
      (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_iUnion.mp hx with ⟨w, y, hy, rfl⟩
    exact subset_closure (mem_iUnion.mpr ⟨i :: w, y, hy, rfl⟩)
  · have hRHS_comp : IsCompact
        ((⋃ i : Fin 2, example36BiLipIFS i '' example36InhomogeneousAttractor) ∪
          example36ConformalSet) :=
      (isCompact_iUnion fun i ↦ hK_comp.image (hf.continuous i)).union hC_comp
    refine closure_minimal (iUnion_subset fun w ↦ ?_) hRHS_comp.isClosed
    cases w with
    | nil =>
      simp
    | cons i u =>
      rw [wordMap_cons, image_comp]
      refine (image_mono ?_).trans
        ((subset_iUnion (fun j : Fin 2 ↦
          example36BiLipIFS j '' example36InhomogeneousAttractor) i).trans subset_union_left)
      exact (subset_iUnion
        (fun v : Word (Fin 2) ↦ wordMap example36BiLipIFS v '' example36ConformalSet) u).trans
        subset_closure

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:483–487`): The condensation system
satisfies `SatisfiesCondensationSSC`. -/
theorem satisfiesCondensationSSC_example36 :
    SatisfiesCondensationSSC example36BiLipIFS example36ConformalSet
      example36InhomogeneousAttractor where
  toIsInhomogeneousAttractor := isInhomogeneousAttractor_example36
  pairwise_disjoint i j hij := by
    have hsub : ∀ k : Fin 2, example36BiLipIFS k '' example36InhomogeneousAttractor ⊆
        example36BiLipIFS k '' Icc (0 : ℝ) 1 :=
      fun k ↦ image_mono example36InhomogeneousAttractor_subset_Icc
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact (hij rfl).elim
    · exact example36_disjoint_f1_f2_Icc.mono (hsub 0) (hsub 1)
    · exact example36_disjoint_f1_f2_Icc.symm.mono (hsub 1) (hsub 0)
    · exact (hij rfl).elim
  disjoint_condensation i :=
    (example36_disjoint_fi_conformal_Icc i).mono
      (image_mono example36InhomogeneousAttractor_subset_Icc)
      example36ConformalSet_subset_Icc

/-- The condensation system of Example 3.6 also satisfies the Condensation Open Set Condition
(`SatisfiesCondensationOSC`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:267`) with open set
$U = (0, 1)$. -/
theorem satisfiesCondensationOSC_example36 :
    SatisfiesCondensationOSC example36BiLipIFS example36ConformalSet := by
  rw [satisfiesCondensationOSC_iff]
  refine ⟨Ioo (0 : ℝ) 1, isOpen_Ioo, Metric.isBounded_Ioo 0 1, ⟨1 / 2, by norm_num, by norm_num⟩,
    fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [example36BiLipIFS_zero, mem_Ioo]; constructor <;> linarith
    · simp only [example36BiLipIFS_one, mem_Ioo]; constructor <;> linarith
  · have hsub : ∀ k : Fin 2, example36BiLipIFS k '' Ioo (0 : ℝ) 1 ⊆
        example36BiLipIFS k '' Icc (0 : ℝ) 1 :=
      fun k ↦ image_mono Ioo_subset_Icc_self
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact (hij rfl).elim
    · exact example36_disjoint_f1_f2_Icc.mono (hsub 0) (hsub 1)
    · exact example36_disjoint_f1_f2_Icc.symm.mono (hsub 1) (hsub 0)
    · exact (hij rfl).elim
  · rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact example36ConformalSet_subset_Icc.trans (Icc_subset_Icc (by norm_num) (by norm_num))

/-- Example 3.6 condensation weight vector $(p_1, p_2) = (1/3, 1/3)$ with $p_0 = 1/3$. -/
noncomputable def example36Weights : Fin 2 → ℝ :=
  fun _ ↦ 1 / 3

theorem example36Weights_def :
    example36Weights = fun _ : Fin 2 ↦ (1 / 3 : ℝ) := by rfl

@[simp]
theorem example36Weights_apply (i : Fin 2) :
    example36Weights i = 1 / 3 := by rfl

/-- $(1/3, (1/3, 1/3))$ is a valid condensation probability weight vector. -/
theorem isCondensationWeights_example36 :
    IsCondensationWeights (1 / 3) example36Weights := by
  rw [isCondensationWeights_iff]
  refine ⟨by norm_num, fun _ ↦ by norm_num, ?_⟩
  simp
  norm_num

/-- Level-$n$ component of the condensation measure in Example 3.6:
$\sum_{|w|=n} p_w (\nu \circ f_w^{-1})$. -/
noncomputable def example36CondensationLevel (n : ℕ) : Measure ℝ :=
  ∑ w ∈ wordsOfLengthFinset (Fin 2) n,
    ENNReal.ofReal (wordProd example36Weights w) •
      example36CondensationSourceMeasure.map (wordMap example36BiLipIFS w)

theorem example36CondensationLevel_def (n : ℕ) :
    example36CondensationLevel n =
      ∑ w ∈ wordsOfLengthFinset (Fin 2) n,
        ENNReal.ofReal (wordProd example36Weights w) •
          example36CondensationSourceMeasure.map (wordMap example36BiLipIFS w) := by rfl

/-- The condensation probability measure
$\mu = p_0 \sum_{n=0}^\infty \sum_{|w|=n} p_w (\nu \circ f_w^{-1})$ on $\mathbb{R}$ for
Example 3.6. -/
noncomputable def example36CondensationMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 3 : ℝ) • Measure.sum example36CondensationLevel

theorem example36CondensationMeasure_def :
    example36CondensationMeasure =
      ENNReal.ofReal (1 / 3 : ℝ) • Measure.sum example36CondensationLevel := by rfl

private lemma measurable_wordMap_example36BiLipIFS (w : Word (Fin 2)) :
    Measurable (wordMap example36BiLipIFS w) :=
  (continuous_wordMap isBiLipschitzIFS_example36.continuous w).measurable

private lemma example36CondensationLevel_zero :
    example36CondensationLevel 0 = example36CondensationSourceMeasure := by
  simp [example36CondensationLevel_def, wordsOfLengthFinset_zero]

private lemma sum_wordsOfLengthFinset_cons_fin2 {M : Type*} [AddCommMonoid M]
    (n : ℕ) (F : Word (Fin 2) → M) :
    ∑ w ∈ wordsOfLengthFinset (Fin 2) (n + 1), F w =
      ∑ i : Fin 2, ∑ u ∈ wordsOfLengthFinset (Fin 2) n, F (i :: u) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : Fin 2 × Word (Fin 2)) _ ↦ p.1 :: p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨i, u⟩ hmem
    rw [Finset.mem_product] at hmem
    rw [mem_wordsOfLengthFinset_iff] at hmem ⊢
    simp [hmem.2]
  · rintro ⟨i₁, u₁⟩ _ ⟨i₂, u₂⟩ _ h_eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj h_eq
    rfl
  · intro w hw
    rw [mem_wordsOfLengthFinset_iff] at hw
    cases w with
    | nil => simp at hw
    | cons i u =>
      refine ⟨(i, u), ?_, rfl⟩
      rw [Finset.mem_product, mem_wordsOfLengthFinset_iff]
      exact ⟨Finset.mem_univ i, Nat.succ.inj hw⟩

private lemma example36CondensationLevel_succ (n : ℕ) :
    example36CondensationLevel (n + 1) =
      ∑ i : Fin 2, ENNReal.ofReal (example36Weights i) •
        (example36CondensationLevel n).map (example36BiLipIFS i) := by
  ext A hA
  rw [example36CondensationLevel_def, finset_sum_measure_apply,
    sum_wordsOfLengthFinset_cons_fin2, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi : Measurable (example36BiLipIFS i) := isBiLipschitzIFS_example36.measurable i
  rw [smul_apply, smul_eq_mul, Measure.map_apply hfi hA, example36CondensationLevel_def,
    finset_sum_measure_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfu := measurable_wordMap_example36BiLipIFS u
  have hfiu := measurable_wordMap_example36BiLipIFS (i :: u)
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply hfiu hA, Measure.map_apply hfu (hfi hA), wordProd_cons,
    ENNReal.ofReal_mul (by simp), mul_assoc, wordMap_cons, preimage_comp]

private lemma example36CondensationLevel_univ (n : ℕ) :
    example36CondensationLevel n univ = ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
  have := isProbabilityMeasure_example36CondensationSourceMeasure
  rw [example36CondensationLevel_def, finset_sum_measure_apply]
  have hterm : ∀ w ∈ wordsOfLengthFinset (Fin 2) n,
      (ENNReal.ofReal (wordProd example36Weights w) •
        example36CondensationSourceMeasure.map (wordMap example36BiLipIFS w)) univ =
        ENNReal.ofReal (wordProd example36Weights w) := fun w _ ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_wordMap_example36BiLipIFS w) MeasurableSet.univ,
      preimage_univ, measure_univ, mul_one]
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ wordProd_nonneg (fun _ ↦ by simp) w),
    sum_wordsOfLengthFinset_wordProd]
  congr 2
  simp
  norm_num

/-- `example36CondensationMeasure` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_example36CondensationMeasure :
    IsProbabilityMeasure example36CondensationMeasure := by
  constructor
  rw [example36CondensationMeasure_def, smul_apply, smul_eq_mul,
    Measure.sum_apply _ MeasurableSet.univ, tsum_congr example36CondensationLevel_univ]
  have hgeom : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) ((1 - 2 / 3 : ℝ)⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeom.summable,
    hgeom.tsum_eq, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:482`): `example36CondensationMeasure`
satisfies the condensation measure equation $\mu = \sum_{i=1}^2 p_i (\mu \circ f_i^{-1}) + p_0 \nu$.
-/
theorem isCondensationMeasure_example36 :
    IsCondensationMeasure example36BiLipIFS (1 / 3) example36Weights
      example36CondensationSourceMeasure example36CondensationMeasure := by
  rw [isCondensationMeasure_iff]
  refine ⟨isProbabilityMeasure_example36CondensationMeasure, ?_⟩
  ext A hA
  have hmap : ∀ i : Fin 2,
      (example36CondensationMeasure.map (example36BiLipIFS i)) A =
        ENNReal.ofReal (1 / 3 : ℝ) *
          ∑' n : ℕ, ((example36CondensationLevel n).map (example36BiLipIFS i)) A := fun i ↦ by
    have hfi : Measurable (example36BiLipIFS i) := isBiLipschitzIFS_example36.measurable i
    rw [Measure.map_apply hfi hA, example36CondensationMeasure_def, smul_apply, smul_eq_mul,
      Measure.sum_apply _ (hfi hA)]
    exact congrArg (ENNReal.ofReal (1 / 3 : ℝ) * ·)
      (tsum_congr fun n ↦ (Measure.map_apply hfi hA).symm)
  simp only [add_apply, Fin.sum_univ_two, smul_apply, smul_eq_mul, hmap, example36Weights_apply]
  rw [example36CondensationMeasure_def, smul_apply, smul_eq_mul,
    Measure.sum_apply _ hA, tsum_eq_zero_add' CompleteLattice.summable,
    example36CondensationLevel_zero, mul_add, add_comm]
  refine congrArg (· + ENNReal.ofReal (1 / 3 : ℝ) * example36CondensationSourceMeasure A) ?_
  have hsucc : ∀ n : ℕ,
      example36CondensationLevel (n + 1) A =
        ENNReal.ofReal (1 / 3 : ℝ) *
            ((example36CondensationLevel n).map (example36BiLipIFS 0)) A +
          ENNReal.ofReal (1 / 3 : ℝ) *
            ((example36CondensationLevel n).map (example36BiLipIFS 1)) A := fun n ↦ by
    rw [example36CondensationLevel_succ, Fin.sum_univ_two, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      example36Weights_apply, example36Weights_apply]
  rw [tsum_congr hsucc, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_add]

/-- `example36CondensationMeasure` is supported on `example36InhomogeneousAttractor`:
$\mu(K^c) = 0$. -/
theorem example36_condensationMeasure_compl_eq_zero :
    example36CondensationMeasure example36InhomogeneousAttractorᶜ = 0 := by
  have hK_closed := isInhomogeneousAttractor_example36.isCompact_K.isClosed
  rw [example36CondensationMeasure_def, smul_apply, smul_eq_mul,
    Measure.sum_apply _ hK_closed.measurableSet.compl]
  have hlevel : ∀ n : ℕ, example36CondensationLevel n example36InhomogeneousAttractorᶜ = 0 := by
    intro n
    rw [example36CondensationLevel_def, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_wordMap_example36BiLipIFS w) hK_closed.measurableSet.compl]
    have hpre : wordMap example36BiLipIFS w ⁻¹' example36InhomogeneousAttractorᶜ ⊆
        example36ConformalSetᶜ := by
      intro x hx hxC
      exact hx (isInhomogeneousAttractor_example36.wordMap_image_C_subset_K w ⟨x, hxC, rfl⟩)
    rw [measure_mono_null hpre example36_condensationSourceMeasure_compl_eq_zero, mul_zero]
  rw [tsum_congr hlevel, tsum_zero, mul_zero]

/-! ### 5. Exact Evaluation of Dimension Roots $l_2 = d_2$ and $k_2 = D_2(\nu)$ -/

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:494–499`): The quantity
$l_2 = \frac{2 \log(1/2)}{\log(2/27)}$ satisfies
$2 \left(\frac{1}{3} \cdot \left(\frac{1}{3}\right)^2\right)^{\frac{l_2}{2 + l_2}} = 1$. -/
theorem example36_dimRoot_relation :
    let l₂ := 2 * Real.log (1 / 2) / Real.log (2 / 27)
    2 * ((1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (2 : ℝ)) ^ (l₂ / (2 + l₂)) = 1 := by
  intro l₂
  have hlog27_neg : Real.log (1 / 27 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  have hlog2_27_neg : Real.log (2 / 27 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  have hlog_add : Real.log (2 / 27 : ℝ) + Real.log (1 / 2 : ℝ) = Real.log (1 / 27 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hratio : l₂ / (2 + l₂) = Real.log (1 / 2 : ℝ) / Real.log (1 / 27 : ℝ) := by
    dsimp [l₂]
    have h1 : 2 + 2 * Real.log (1 / 2 : ℝ) / Real.log (2 / 27 : ℝ) =
        2 * Real.log (1 / 27 : ℝ) / Real.log (2 / 27 : ℝ) := by
      rw [← hlog_add, mul_add, add_div,
        mul_div_cancel_right₀ 2 hlog2_27_neg.ne]
    rw [h1, div_div_div_cancel_right₀ hlog2_27_neg.ne,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hratio, show (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (2 : ℝ) = 1 / 27 by norm_num,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 27),
    mul_div_cancel₀ _ hlog27_neg.ne,
    Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:493–500`): The bi-Lipschitz dimension
root $l_2 = d_2$ for order $r = 2$ equals $\frac{2 \log(1/2)}{\log(2/27)}$. -/
theorem example36_dimRoot_eq :
    biLipschitzDimRoot example36Weights example36Param 2 =
      2 * Real.log (1 / 2) / Real.log (2 / 27) := by
  have hlog12_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog2_27_neg : Real.log (2 / 27 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hl₂_pos : 0 < 2 * Real.log (1 / 2) / Real.log (2 / 27) :=
    div_pos_of_neg_of_neg (by linarith) hlog2_27_neg
  symm
  refine eq_biLipschitzDimRoot_of_sum_rpow_eq_one (by norm_num : (0 : ℝ) < 2)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (by simp; norm_num) hl₂_pos.le ?_
  simp only [Fin.sum_univ_two, example36Weights_apply, example36Param_apply, ← two_mul]
  exact example36_dimRoot_relation

private lemma conformalPartitionSum_example36 (t : ℝ) (n : ℕ) :
    conformalPartitionSum example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
        example36CodeMeasure 2 t n =
      (2 * (1 / 18 : ℝ) ^ t) ^ n := by
  rw [conformalPartitionSum_def]
  have hterm : ∀ τ ∈ wordsOfLengthFinset (Fin 2) n,
      (conformalCylinderWeight example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
        example36CodeMeasure 2 τ) ^ t = ((1 / 18 : ℝ) ^ t) ^ n := fun τ hτ ↦ by
    rw [mem_wordsOfLengthFinset_iff] at hτ
    rw [conformalCylinderWeight_apply, derivSupNorm_example36,
      example36CodeMeasure_wordCylinder_toReal, hτ,
      Real.rpow_two, sq, ← mul_pow, ← mul_pow,
      show (1 / 3 : ℝ) * (1 / 3) * (1 / 2) = 1 / 18 by norm_num,
      ← Real.rpow_natCast (1 / 18 : ℝ) n,
      ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ) t,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_wordsOfLengthFinset,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]

private lemma conformalPressure_example36 (t : ℝ) :
    conformalPressure example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
        example36CodeMeasure 2 t =
      Real.log 2 + t * Real.log (1 / 18 : ℝ) := by
  have hbase_pos : 0 < 2 * (1 / 18 : ℝ) ^ t := by positivity
  have hlog_eq : Real.log (2 * (1 / 18 : ℝ) ^ t) = Real.log 2 + t * Real.log (1 / 18 : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by norm_num)]
  have htend : Tendsto
      (fun n : ℕ ↦
        Real.log (conformalPartitionSum example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
          example36CodeMeasure 2 t n) / (n : ℝ))
      atTop (𝓝 (Real.log 2 + t * Real.log (1 / 18 : ℝ))) := by
    refine tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    dsimp only
    rw [conformalPartitionSum_example36, Real.log_pow,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn), hlog_eq]
  rw [conformalPressure_def, htend.limUnder_eq]

/-- Example 3.6: The conformal pressure root $k_2$ of order $r = 2$ for
`example36CondensationSourceMeasure` is $\frac{\log 2}{\log 3}$, satisfying
$h(k_2 / (2 + k_2)) = 0$, `conformalDimRoot = k₂`, and
`HasQuantizationDim example36CondensationSourceMeasure 2 k₂`. -/
theorem example36_conformalDimRoot_eq :
    let k₂ := Real.log 2 / Real.log 3
    conformalPressure example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
        example36CodeMeasure 2 (k₂ / (2 + k₂)) = 0 ∧
      conformalDimRoot example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
        example36CodeMeasure 2 = k₂ ∧
      HasQuantizationDim example36CondensationSourceMeasure 2 k₂ := by
  intro k₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk₂_pos : 0 < k₂ := div_pos hlog2 hlog3
  have hroot : conformalPressure example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
      example36CodeMeasure 2 (k₂ / (2 + k₂)) = 0 := by
    rw [conformalPressure_example36]
    have hlog18 : Real.log (1 / 18 : ℝ) = -(Real.log 2 + 2 * Real.log 3) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
        show (18 : ℝ) = 2 * 3 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    rw [hlog18]
    dsimp [k₂]
    have h3 : Real.log 3 ≠ 0 := hlog3.ne'
    have h23 : 2 * Real.log 3 + Real.log 2 ≠ 0 := by linarith
    field_simp
    ring
  have hdim_eq : conformalDimRoot example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
      example36CodeMeasure 2 = k₂ :=
    (eq_conformalDimRoot_of_conformalPressure_eq_zero isConformalIFS_example36
      isBoundedDistortionCodeMeasure_example36 (by norm_num : (0 : ℝ) < 2) hk₂_pos.le hroot).symm
  have hhas_dim : HasQuantizationDim example36CondensationSourceMeasure 2 k₂ := by
    have h := lemma2_3_hasQuantizationDim isConformalIFS_example36
      isBoundedDistortionCodeMeasure_example36 (by norm_num : (0 : ℝ) < 2)
    rwa [hdim_eq, ← example36CondensationSourceMeasure_def] at h
  exact ⟨hroot, hdim_eq, hhas_dim⟩

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:492–500`): Concrete instantiation of
the lower bound of Theorem 3.1 (`\label{thm1}`, `thm1_lower_bound`) on the condensation system
$(\mathcal{I}_1, (1/3, 1/3, 1/3), \nu)$ of Example 3.6, yielding $\max\{d_2, D_2(\nu)\} \le
\underline{D}_2(\mu)$. -/
theorem example36_thm1_lower_bound :
    ((max (biLipschitzDimRoot example36Weights example36Param 2)
        (quantizationDim example36CondensationSourceMeasure 2) : ℝ) : EReal) ≤
      lowerQuantizationDim example36CondensationMeasure 2 :=
  thm1_lower_bound
    isConformalIFS_example36
    isBoundedDistortionCodeMeasure_example36
    satisfiesCondensationSSC_example36
    isBiLipschitzIFS_example36
    isCondensationWeights_example36
    isCondensationMeasure_example36
    (by norm_num : (0 : ℝ) < 2)

/-- Example 3.6 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:492–500`): Concrete instantiation of
Theorem 3.1 on the condensation system $(\mathcal{I}_1, (1/3, 1/3, 1/3), \nu)$ of
Example 3.6, establishing joint non-vacuity of all hypotheses of Theorem 3.1 and yielding
$\max\{d_2, D_2(\nu)\} \le \underline{D}_2(\mu) \le \overline{D}_2(\mu) \le \max\{l_2, D_2(\nu)\}$.
-/
theorem example36_thm1_quantizationDim_bounds :
    ((max (biLipschitzDimRoot example36Weights example36Param 2)
        (quantizationDim example36CondensationSourceMeasure 2) : ℝ) : EReal) ≤
      lowerQuantizationDim example36CondensationMeasure 2 ∧
    lowerQuantizationDim example36CondensationMeasure 2 ≤
      upperQuantizationDim example36CondensationMeasure 2 ∧
    upperQuantizationDim example36CondensationMeasure 2 ≤
      ((max (biLipschitzDimRoot example36Weights example36Param 2)
        (quantizationDim example36CondensationSourceMeasure 2) : ℝ) : EReal) :=
  thm1_quantizationDim_bounds
    isConformalIFS_example36
    satisfiesSSC_example36ConformalIFS
    isBoundedDistortionCodeMeasure_example36
    satisfiesCondensationSSC_example36
    isBiLipschitzIFS_example36
    isCondensationWeights_example36
    isCondensationMeasure_example36
    (by norm_num : (0 : ℝ) < 2)

/-- In Example 3.6, since $a_i = b_i = 1 / 3$ so $d_2 = l_2$, the lower and upper bounds of
Theorem 3.1 coincide:
$\underline{D}_2(\mu) = \overline{D}_2(\mu)
= \max\left\{\frac{2 \log(1/2)}{\log(2/27)}, D_2(\nu)\right\}$. -/
theorem example36_lower_upper_quantizationDim_eq :
    lowerQuantizationDim example36CondensationMeasure 2 =
      ((max (2 * Real.log (1 / 2) / Real.log (2 / 27))
        (quantizationDim example36CondensationSourceMeasure 2) : ℝ) : EReal) ∧
    upperQuantizationDim example36CondensationMeasure 2 =
      ((max (2 * Real.log (1 / 2) / Real.log (2 / 27))
        (quantizationDim example36CondensationSourceMeasure 2) : ℝ) : EReal) := by
  obtain ⟨h1, h2, h3⟩ := example36_thm1_quantizationDim_bounds
  rw [example36_dimRoot_eq] at h1 h3
  exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩

/-! ### 6. Counterexample to the Literal $(p_i b_i)$ Wording of Proposition 3.5 (`v2 TeX:443`) -/

private noncomputable def skewCodeWeights : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then 1 / 1000 else 999 / 1000

private noncomputable def skewCodeMeasure : Measure (ℕ → Fin 2) :=
  bernoulliSymMeasure skewCodeWeights

private lemma skewCodeWeights_pos (j : Fin 2) : 0 < skewCodeWeights j := by
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> norm_num [skewCodeWeights]

private lemma sum_skewCodeWeights : ∑ j : Fin 2, skewCodeWeights j = 1 := by
  simp [Fin.sum_univ_two, skewCodeWeights]; norm_num

private lemma skewCodeMeasure_wordCylinder (w : Word (Fin 2)) :
    skewCodeMeasure (PiNat.wordCylinder w) = ENNReal.ofReal (wordProd skewCodeWeights w) :=
  bernoulliSymMeasure_wordCylinder (fun j ↦ (skewCodeWeights_pos j).le) sum_skewCodeWeights w

private lemma skewCodeMeasure_wordCylinder_toReal (w : Word (Fin 2)) :
    (skewCodeMeasure (PiNat.wordCylinder w)).toReal = wordProd skewCodeWeights w := by
  rw [skewCodeMeasure_wordCylinder,
    ENNReal.toReal_ofReal (wordProd_nonneg (fun j ↦ (skewCodeWeights_pos j).le) w)]

private lemma isProbabilityMeasure_skewCodeMeasure :
    IsProbabilityMeasure skewCodeMeasure := by
  constructor
  rw [← PiNat.wordCylinder_nil (α := Fin 2), skewCodeMeasure_wordCylinder]
  simp

private lemma skewCodeMeasure_map_seqShift :
    skewCodeMeasure.map seqShift = skewCodeMeasure := by
  set μ₀ : Measure (Fin 2) := ∑ i : Fin 2, ENNReal.ofReal (skewCodeWeights i) • Measure.dirac i
  have hprob₀ : IsProbabilityMeasure μ₀ := by
    constructor
    rw [finset_sum_measure_apply]
    simp only [Fin.sum_univ_two, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, skewCodeWeights, ite_true,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ μ₀) fun s u hu ↦ ?_
  rw [Measure.map_apply measurable_seqShift_fin2
    (MeasurableSet.pi s.countable_toSet fun n _ ↦ hu n)]
  let s' : Finset ℕ := s.image (· + 1)
  let u' : ℕ → Set (Fin 2) := fun k ↦ u (k - 1)
  have hpre : seqShift ⁻¹' Set.pi (s : Set ℕ) u = Set.pi (s' : Set ℕ) u' := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, s', u', seqShift_apply]
    constructor
    · rintro h _ ⟨n, hn, rfl⟩; simpa using h n hn
    · intro h n hn; simpa using h (n + 1) ⟨n, hn, rfl⟩
  rw [hpre, skewCodeMeasure, bernoulliSymMeasure_def,
    Measure.infinitePi_pi _ (fun k _ ↦ hu (k - 1)),
    Finset.prod_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

private lemma isBoundedDistortionCodeMeasure_skew :
    IsBoundedDistortionCodeMeasure skewCodeMeasure 1 where
  isProbabilityMeasure := isProbabilityMeasure_skewCodeMeasure
  shift_invariant := skewCodeMeasure_map_seqShift
  one_le_L := le_rfl
  cylinder_pos w := by
    rw [skewCodeMeasure_wordCylinder_toReal]
    exact wordProd_pos skewCodeWeights_pos w
  distortion_lower u v := by
    simp only [skewCodeMeasure_wordCylinder_toReal, wordProd_append, inv_one, one_mul, le_refl]
  distortion_upper u v := by
    simp only [skewCodeMeasure_wordCylinder_toReal, wordProd_append, one_mul, le_refl]

private lemma ergodic_skewCodeMeasure :
    Ergodic seqShift skewCodeMeasure :=
  ergodic_bernoulliSymMeasure_fin2 (fun j ↦ (skewCodeWeights_pos j).le) sum_skewCodeWeights

private noncomputable def skewSourceMeasure : Measure ℝ :=
  skewCodeMeasure.map isConformalIFS_example36.codingMap

private lemma isProbabilityMeasure_skewSourceMeasure :
    IsProbabilityMeasure skewSourceMeasure := by
  have := isProbabilityMeasure_skewCodeMeasure
  have hmeas := measurable_codingMap_of_isConformalIFS isConformalIFS_example36
  rw [skewSourceMeasure, Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable]
  infer_instance

private noncomputable def skewCondensationLevel (n : ℕ) : Measure ℝ :=
  ∑ w ∈ wordsOfLengthFinset (Fin 2) n,
    ENNReal.ofReal (wordProd example36Weights w) •
      skewSourceMeasure.map (wordMap example36BiLipIFS w)

private noncomputable def skewCondensationMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 3 : ℝ) • Measure.sum skewCondensationLevel

private lemma skewCondensationLevel_zero :
    skewCondensationLevel 0 = skewSourceMeasure := by
  simp [skewCondensationLevel, wordsOfLengthFinset_zero]

private lemma skewCondensationLevel_succ (n : ℕ) :
    skewCondensationLevel (n + 1) =
      ∑ i : Fin 2, ENNReal.ofReal (example36Weights i) •
        (skewCondensationLevel n).map (example36BiLipIFS i) := by
  ext A hA
  rw [skewCondensationLevel, finset_sum_measure_apply,
    sum_wordsOfLengthFinset_cons_fin2, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi : Measurable (example36BiLipIFS i) := isBiLipschitzIFS_example36.measurable i
  rw [smul_apply, smul_eq_mul, Measure.map_apply hfi hA, skewCondensationLevel,
    finset_sum_measure_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfu := measurable_wordMap_example36BiLipIFS u
  have hfiu := measurable_wordMap_example36BiLipIFS (i :: u)
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply hfiu hA, Measure.map_apply hfu (hfi hA), wordProd_cons,
    ENNReal.ofReal_mul (by simp), mul_assoc, wordMap_cons, preimage_comp]

private lemma skewCondensationLevel_univ (n : ℕ) :
    skewCondensationLevel n univ = ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
  have := isProbabilityMeasure_skewSourceMeasure
  rw [skewCondensationLevel, finset_sum_measure_apply]
  have hterm : ∀ w ∈ wordsOfLengthFinset (Fin 2) n,
      (ENNReal.ofReal (wordProd example36Weights w) •
        skewSourceMeasure.map (wordMap example36BiLipIFS w)) univ =
        ENNReal.ofReal (wordProd example36Weights w) := fun w _ ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_wordMap_example36BiLipIFS w) MeasurableSet.univ,
      preimage_univ, measure_univ, mul_one]
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ wordProd_nonneg (fun _ ↦ by simp) w),
    sum_wordsOfLengthFinset_wordProd]
  congr 2; simp; norm_num

private lemma isProbabilityMeasure_skewCondensationMeasure :
    IsProbabilityMeasure skewCondensationMeasure := by
  constructor
  rw [skewCondensationMeasure, smul_apply, smul_eq_mul,
    Measure.sum_apply _ MeasurableSet.univ, tsum_congr skewCondensationLevel_univ]
  have hgeom : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) ((1 - 2 / 3 : ℝ)⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeom.summable,
    hgeom.tsum_eq, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma isCondensationMeasure_skew :
    IsCondensationMeasure example36BiLipIFS (1 / 3) example36Weights
      skewSourceMeasure skewCondensationMeasure := by
  rw [isCondensationMeasure_iff]
  refine ⟨isProbabilityMeasure_skewCondensationMeasure, ?_⟩
  ext A hA
  have hmap : ∀ i : Fin 2,
      (skewCondensationMeasure.map (example36BiLipIFS i)) A =
        ENNReal.ofReal (1 / 3 : ℝ) *
          ∑' n : ℕ, ((skewCondensationLevel n).map (example36BiLipIFS i)) A := fun i ↦ by
    have hfi : Measurable (example36BiLipIFS i) := isBiLipschitzIFS_example36.measurable i
    rw [Measure.map_apply hfi hA, skewCondensationMeasure, smul_apply, smul_eq_mul,
      Measure.sum_apply _ (hfi hA)]
    exact congrArg (ENNReal.ofReal (1 / 3 : ℝ) * ·)
      (tsum_congr fun n ↦ (Measure.map_apply hfi hA).symm)
  simp only [add_apply, Fin.sum_univ_two, smul_apply, smul_eq_mul, hmap, example36Weights_apply]
  rw [skewCondensationMeasure, smul_apply, smul_eq_mul,
    Measure.sum_apply _ hA, tsum_eq_zero_add' CompleteLattice.summable,
    skewCondensationLevel_zero, mul_add, add_comm]
  refine congrArg (· + ENNReal.ofReal (1 / 3 : ℝ) * skewSourceMeasure A) ?_
  have hsucc : ∀ n : ℕ,
      skewCondensationLevel (n + 1) A =
        ENNReal.ofReal (1 / 3 : ℝ) *
            ((skewCondensationLevel n).map (example36BiLipIFS 0)) A +
          ENNReal.ofReal (1 / 3 : ℝ) *
            ((skewCondensationLevel n).map (example36BiLipIFS 1)) A := fun n ↦ by
    rw [skewCondensationLevel_succ, Fin.sum_univ_two, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      example36Weights_apply, example36Weights_apply]
  rw [tsum_congr hsucc, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_add]

private lemma wordProd_const_mul (c : ℝ) (q : Fin 2 → ℝ) (w : Word (Fin 2)) :
    c ^ w.length * wordProd q w = wordProd (fun j ↦ c * q j) w := by
  induction w with
  | nil => simp
  | cons a u ih => simp only [List.length_cons, pow_succ', wordProd_cons, ← ih]; ring

private lemma wordProd_rpow_fin2 {q : Fin 2 → ℝ} (hq : ∀ j, 0 ≤ q j) (t : ℝ) (w : Word (Fin 2)) :
    (wordProd q w) ^ t = wordProd (fun j ↦ (q j) ^ t) w := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [wordProd_cons, wordProd_cons, Real.mul_rpow (hq a) (wordProd_nonneg hq u), ih]

private lemma conformalPartitionSum_skew (t : ℝ) (n : ℕ) :
    conformalPartitionSum example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
        skewCodeMeasure (1 / 2) t n =
      (∑ j : Fin 2, ((1 / 3 : ℝ) ^ (1 / 2 : ℝ) * skewCodeWeights j) ^ t) ^ n := by
  rw [conformalPartitionSum_def, ← sum_wordsOfLengthFinset_wordProd]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [conformalCylinderWeight_apply, derivSupNorm_example36, skewCodeMeasure_wordCylinder_toReal,
    ← Real.rpow_natCast (1 / 3 : ℝ) w.length, ← Real.rpow_mul (by norm_num),
    mul_comm (w.length : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast,
    wordProd_const_mul, wordProd_rpow_fin2 (fun j ↦ mul_nonneg (by positivity)
      (skewCodeWeights_pos j).le)]

private lemma conformalPressure_skew (t : ℝ) :
    conformalPressure example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
        skewCodeMeasure (1 / 2) t =
      Real.log (∑ j : Fin 2, ((1 / 3 : ℝ) ^ (1 / 2 : ℝ) * skewCodeWeights j) ^ t) := by
  have htend : Tendsto
      (fun n : ℕ ↦
        Real.log (conformalPartitionSum example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
          skewCodeMeasure (1 / 2) t n) / (n : ℝ))
      atTop (𝓝 (Real.log (∑ j : Fin 2, ((1 / 3 : ℝ) ^ (1 / 2 : ℝ) * skewCodeWeights j) ^ t))) := by
    refine tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    dsimp only
    rw [conformalPartitionSum_skew, Real.log_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]
  rw [conformalPressure_def, htend.limUnder_eq]

private lemma skew_conformalDimRoot_lt :
    conformalDimRoot example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
        skewCodeMeasure (1 / 2) < 1 / 3 := by
  have h1 : (1 / 1000 : ℝ) ^ (2 / 5 : ℝ) < 1 / 10 := by
    refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (999 / 1000 : ℝ) ^ (2 / 5 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1 / 3 : ℝ) ^ (1 / 5 : ℝ) * (11 / 10) < 1 := by
    refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsum_lt :
      ∑ j : Fin 2, ((1 / 3 : ℝ) ^ (1 / 2 : ℝ) * skewCodeWeights j) ^ (2 / 5 : ℝ) < 1 := by
    rw [Fin.sum_univ_two]
    simp only [skewCodeWeights, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
    rw [Real.mul_rpow (by positivity) (by norm_num), Real.mul_rpow (by positivity) (by norm_num),
      ← Real.rpow_mul (by norm_num), show (1 / 2 : ℝ) * (2 / 5) = 1 / 5 by norm_num, ← mul_add]
    exact (mul_lt_mul_of_pos_left (by linarith) (by positivity)).trans h3
  have hsum_pos :
      0 < ∑ j : Fin 2, ((1 / 3 : ℝ) ^ (1 / 2 : ℝ) * skewCodeWeights j) ^ (2 / 5 : ℝ) :=
    Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos
      (mul_pos (by positivity) (skewCodeWeights_pos j)) _) Finset.univ_nonempty
  have hpress : conformalPressure example36ConformalIFS (Ioo (3 / 10 : ℝ) (7 / 10))
      skewCodeMeasure (1 / 2) ((1 / 3 : ℝ) / (1 / 2 + 1 / 3)) < 0 := by
    rw [show (1 / 3 : ℝ) / (1 / 2 + 1 / 3) = 2 / 5 by norm_num, conformalPressure_skew]
    exact Real.log_neg hsum_pos hsum_lt
  by_contra! hge
  have hroot := conformalPressure_conformalDimRoot isConformalIFS_example36
    isBoundedDistortionCodeMeasure_skew (by norm_num : (0 : ℝ) < 1 / 2)
  rcases eq_or_lt_of_le hge with heq | hlt
  · linarith [heq ▸ hpress]
  · linarith [conformalPressure_pos_of_lt isConformalIFS_example36
      isBoundedDistortionCodeMeasure_skew (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) hlt hroot]

private lemma example36_biLipschitzDimRoot_half_gt :
    (1 / 3 : ℝ) < biLipschitzDimRoot example36Weights example36Param (1 / 2) := by
  have hsum_gt : 1 < ∑ i : Fin 2,
      (example36Weights i * (example36Param i) ^ (1 / 2 : ℝ)) ^ ((1 / 3 : ℝ) / (1 / 2 +
        1 / 3)) := by
    rw [show (1 / 3 : ℝ) / (1 / 2 + 1 / 3) = 2 / 5 by norm_num, Fin.sum_univ_two]
    simp only [example36Weights_apply, example36Param_apply, ← two_mul]
    have hmul : (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ) = (1 / 3 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 3), Real.rpow_one]
    rw [hmul, ← Real.rpow_mul (by norm_num), show (3 / 2 : ℝ) * (2 / 5) = 3 / 5 by norm_num]
    refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
    rw [mul_pow, ← Real.rpow_natCast ((1 / 3 : ℝ) ^ (3 / 5 : ℝ)) 5,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsum_lt1 : ∑ i : Fin 2, example36Weights i * (example36Param i) ^ (1 / 2 : ℝ) < 1 :=
    sum_mul_rpow_lt_one_of_isCondensationWeights isCondensationWeights_example36
      (fun _ ↦ by simp) (fun _ ↦ by simp; norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h1 := sum_rpow_biLipschitzDimRoot_eq_one (by norm_num : (0 : ℝ) < 1 / 2)
      (fun _ ↦ by simp) (fun _ ↦ by simp) hsum_lt1
    linarith [heq ▸ h1]
  · have h1 := sum_rpow_lt_one_of_gt_biLipschitzDimRoot (by norm_num : (0 : ℝ) < 1 / 2)
      (fun _ ↦ by simp) (fun _ ↦ by simp) hsum_lt1 hlt
    linarith

/-- Case-1 counterexample refuting the literal wording of Proposition 3.5 (`\label{prop00}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:443`), where $l_r$ is printed with $\sum_{i=1}^N (p_i
b_i)^{l_r / (r + l_r)} = 1$ omitting the exponent $r$ on $b_i$: at $r = 1/2$ and $s = 1/3$, the
bi-Lipschitz condensation system of Example 3.6 with the skewed Bernoulli code measure $(1/1000,
999/1000)$ satisfies every standing and local hypothesis of Proposition 3.5, has unique literal root
$l_{\mathrm{lit}} = \frac{\log 2}{2 \log(9/2)} < 1/3$ and conformal root $k_{1/2} < 1/3$, yet $1/3 <
d_{1/2} \le \underline{D}_{1/2}(\mu)$, so $n (V_{n, 1/2}(\mu))^{s / (1/2)} \to \infty$ and is not
eventually bounded above. -/
theorem prop3_5_literal_pb_false :
    ∃ (g : Fin 2 → ℝ → ℝ) (S V : Set ℝ) (ν_hat : Measure (ℕ → Fin 2)) (L : ℝ)
      (f : Fin 2 → ℝ → ℝ) (a b : Fin 2 → ℝ) (p₀ : ℝ) (p : Fin 2 → ℝ)
      (K : Set ℝ) (μ : Measure ℝ) (r l_lit s : ℝ) (hg : IsConformalIFS g S V),
      SatisfiesSSC g hg.limitSet ∧
      IsBoundedDistortionCodeMeasure ν_hat L ∧
      Ergodic seqShift ν_hat ∧
      SatisfiesCondensationSSC f hg.limitSet K ∧
      IsBiLipschitzIFS f a b ∧
      IsCondensationWeights p₀ p ∧
      IsCondensationMeasure f p₀ p (ν_hat.map hg.codingMap) μ ∧
      0 < r ∧ 0 ≤ l_lit ∧
      (∑ i : Fin 2, (p i * b i) ^ (l_lit / (r + l_lit)) = 1) ∧
      (∀ l' : ℝ, 0 ≤ l' → (∑ i : Fin 2, (p i * b i) ^ (l' / (r + l')) = 1) → l' = l_lit) ∧
      max l_lit (conformalDimRoot g V ν_hat r) < s ∧
      ¬ ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (quantizationError μ r n) ^ (s / r) ≤ M := by
  let l_lit : ℝ := Real.log 2 / (2 * Real.log (9 / 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog92 : 0 < Real.log (9 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hl_pos : 0 < l_lit := div_pos hlog2 (by positivity)
  have hlog_add : Real.log (9 / 2 : ℝ) + Real.log 2 = Real.log 9 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hratio : l_lit / (1 / 2 + l_lit) = Real.log 2 / Real.log 9 := by
    dsimp [l_lit]
    have h1 : 1 / 2 + Real.log 2 / (2 * Real.log (9 / 2 : ℝ)) =
        Real.log 9 / (2 * Real.log (9 / 2 : ℝ)) := by
      have hne : Real.log (9 / 2 : ℝ) ≠ 0 := hlog92.ne'
      rw [← hlog_add]; field_simp
    rw [h1, div_div_div_cancel_right₀ (by positivity)]
  have hlit_eq : ∑ i : Fin 2,
      (example36Weights i * example36Param i) ^ (l_lit / (1 / 2 + l_lit)) = 1 := by
    rw [Fin.sum_univ_two]
    simp only [example36Weights_apply, example36Param_apply, ← two_mul, hratio]
    rw [show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 9),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
      neg_mul, mul_div_cancel₀ _ hlog9.ne', Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hlit_uniq : ∀ l' : ℝ, 0 ≤ l' →
      (∑ i : Fin 2, (example36Weights i * example36Param i) ^ (l' / (1 / 2 + l')) = 1) →
      l' = l_lit := by
    intro l' hl' hsum'
    have h_eq : ((1 / 9 : ℝ) ^ (l' / (1 / 2 + l'))) = (1 / 9 : ℝ) ^ (l_lit / (1 / 2 + l_lit)) := by
      rw [Fin.sum_univ_two] at hsum' hlit_eq
      simp only [example36Weights_apply, example36Param_apply, ← two_mul,
        show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num] at hsum' hlit_eq
      linarith
    have hlog19 : Real.log (1 / 9 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    have hdiv_eq : l' / (1 / 2 + l') = l_lit / (1 / 2 + l_lit) := by
      have h := congrArg Real.log h_eq
      rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h
      exact mul_right_cancel₀ hlog19 h
    have hd1 : (1 / 2 : ℝ) + l' ≠ 0 := by linarith
    have hd2 : (1 / 2 : ℝ) + l_lit ≠ 0 := by linarith
    rw [div_eq_div_iff hd1 hd2] at hdiv_eq
    linarith
  have hlit_lt : l_lit < 1 / 3 := by
    dsimp [l_lit]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hpow_lt : Real.log ((2 : ℝ) ^ 3) < Real.log ((9 / 2 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow_lt
    push_cast at hpow_lt
    linarith
  refine ⟨example36ConformalIFS, Icc (2 / 5 : ℝ) (3 / 5), Ioo (3 / 10 : ℝ) (7 / 10),
    skewCodeMeasure, 1, example36BiLipIFS, example36Param, example36Param, 1 / 3,
    example36Weights, example36InhomogeneousAttractor, skewCondensationMeasure,
    1 / 2, l_lit, 1 / 3, isConformalIFS_example36,
    satisfiesSSC_example36ConformalIFS, isBoundedDistortionCodeMeasure_skew,
    ergodic_skewCodeMeasure, satisfiesCondensationSSC_example36, isBiLipschitzIFS_example36,
    isCondensationWeights_example36, isCondensationMeasure_skew,
    by norm_num, hl_pos.le, hlit_eq, hlit_uniq,
    max_lt hlit_lt skew_conformalDimRoot_lt, ?_⟩
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have h_lower :
      ((1 / 3 : ℝ) : EReal) < lowerQuantizationDim skewCondensationMeasure (1 / 2) :=
    (EReal.coe_lt_coe_iff.mpr example36_biLipschitzDimRoot_half_gt).trans_le
      ((EReal.coe_le_coe_iff.mpr (le_max_left _ _)).trans
        (thm1_lower_bound isConformalIFS_example36
          isBoundedDistortionCodeMeasure_skew satisfiesCondensationSSC_example36
          isBiLipschitzIFS_example36 isCondensationWeights_example36
          isCondensationMeasure_skew hr))
  have := isProbabilityMeasure_skewCondensationMeasure
  have hνC := limitSet_compl_map_codingMap_eq_zero isConformalIFS_example36 skewCodeMeasure
  have hμK := condensationMeasure_compl_eq_zero isInhomogeneousAttractor_example36
    isBiLipschitzIFS_example36 isCondensationWeights_example36 isCondensationMeasure_skew hνC
  obtain ⟨C₁, _, hC₁_pos, _, h_nu_bounds⟩ :=
    lemma2_3_eventually_quantizationError_bounds isConformalIFS_example36
      isBoundedDistortionCodeMeasure_skew hr
  have hVμ_lt : ∀ᶠ n : ℕ in atTop, quantizationError skewCondensationMeasure (1 / 2) n < 1 := by
    obtain ⟨C, _, hC⟩ := exists_quantizationError_le_rpow_neg_of_isCompact
      isInhomogeneousAttractor_example36.isCompact_K
      isInhomogeneousAttractor_example36.nonempty_K hμK hr
    have hD_pos : (0 : ℝ) < (max 1 (Module.finrank ℝ ℝ) : ℝ) := by positivity
    have h_zero : Tendsto (fun n : ℕ ↦
        C * (n : ℝ) ^ (-(1 / 2 : ℝ) / (max 1 (Module.finrank ℝ ℝ) : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦
          (n : ℝ) ^ (-(1 / 2 : ℝ) / (max 1 (Module.finrank ℝ ℝ) : ℝ))) atTop (𝓝 0) := by
        simpa [neg_div, Function.comp_def] using
          (tendsto_rpow_neg_atTop (div_pos hr hD_pos)).comp tendsto_natCast_atTop_atTop
      simpa using h1.const_mul C
    filter_upwards [eventually_ge_atTop 1, h_zero.eventually (gt_mem_nhds zero_lt_one)]
      with n hn1 hlt
    exact (hC n hn1).trans_lt hlt
  have h_int : ∀ A : Finset ℝ, A.Nonempty →
      Integrable (fun x : ℝ ↦ (Metric.infDist x (A : Set ℝ)) ^ (1 / 2 : ℝ))
        skewCondensationMeasure := fun A _ ↦ by
    have hcont : Continuous (fun x : ℝ ↦ (Metric.infDist x (A : Set ℝ)) ^ (1 / 2 : ℝ)) :=
      (Metric.continuous_infDist_pt (A : Set ℝ)).rpow_const fun _ ↦ Or.inr hr.le
    obtain ⟨B, hB⟩ := isInhomogeneousAttractor_example36.isCompact_K.exists_bound_of_continuousOn
      hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable B
      ((ae_iff.mpr hμK).mono fun x hx ↦ hB x hx)
  have hVμ : ∀ᶠ n : ℕ in atTop,
      0 < quantizationError skewCondensationMeasure (1 / 2) n ∧
        quantizationError skewCondensationMeasure (1 / 2) n < 1 := by
    filter_upwards [eventually_ge_atTop 2, h_nu_bounds, hVμ_lt] with n hn2 hnu hlt
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hnu_pos : 0 < quantizationError skewSourceMeasure (1 / 2) n :=
      (mul_pos hC₁_pos (Real.rpow_pos_of_pos
        (mul_pos (zero_lt_one.trans hn_gt1) (Real.log_pos hn_gt1)) _)).trans_le hnu.1
    exact ⟨(mul_pos isCondensationWeights_example36.p₀_pos hnu_pos).trans_le
      (quantizationError_condensation_ge isCondensationWeights_example36 isCondensationMeasure_skew
        (1 / 2) (by omega : 1 ≤ n) (fun A hA _ ↦ h_int A hA)), hlt⟩
  have htend := tendsto_quantizationError_rpow_atTop_of_lt_lowerQuantizationDim hr hVμ
    (by norm_num : (0 : ℝ) ≤ 1 / 3) h_lower
  rintro ⟨M, hM⟩
  obtain ⟨n, hn1, hn2⟩ := ((tendsto_atTop.mp htend (M + 1)).and hM).exists
  linarith

end Papers.arxiv_2503_11105
