module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.LowerBounds
public import Papers.arxiv_2501_10025.UpperBound

import PaperLib.Probability.Concentration.ChernoffKL
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Minimax Rate and High-Corruption Tolerance (`arxiv-2501.10025`)

Formalizes the remaining core theorems of Section 3 of `arXiv:2501.10025v1`:

1. High-corruption (`ε > 1 / 3`, up to `ε < 1 / 2`) group log-likelihood concentration using group
   size `k = 1 / ((2 + γ) ε)` (`Remark`, `main.tex:360-362`).
2. Small-corruption domination `lemma for minimax rate` (`main.tex:583-587, 1118-1131`).
3. Two-sided optimal minimax squared-$L_2$ rate `Theorem Minimax Rate` (`main.tex:591-596,
   1133-1196`) for both `robustMinimaxRiskDet` and `robustMinimaxRiskRand`, achieved by the
   pruned-tree multistage sieve estimator `sieveEstimatorKernel`, plus concrete non-vacuity.

## Formalization Notes

None in this module; all results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_10025

/-! ### 1. Group Likelihood Concentration Beyond `ε = 1 / 3` (`main.tex:360-362`) -/

section HighCorruption

variable {B : Type*} [MeasurableSpace B]

/-- Corrupted group-test rate for general excess parameter `γ > 0`:
$C_{\gamma} := \frac{\gamma}{4(2 + \gamma)} L(\alpha, \beta, C)$. -/
noncomputable def gammaCorruptRate (α β C γ : ℝ) : ℝ :=
  (γ / (4 * (2 + γ))) * shrotriyaRate α β C

lemma gammaCorruptRate_def (α β C γ : ℝ) :
    gammaCorruptRate α β C γ = (γ / (4 * (2 + γ))) * shrotriyaRate α β C := by rfl

theorem gammaCorruptRate_pos {α β C γ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hγ : 0 < γ) :
    0 < gammaCorruptRate α β C γ := by
  rw [gammaCorruptRate_def]
  have hsr := shrotriyaRate_pos hα hαβ hC
  positivity

/-- Auxiliary excess-parameter logarithmic margin used in `gammaCorruptDeltaConst`. -/
noncomputable def gammaMargin (γ : ℝ) : ℝ :=
  let q := γ / (2 * (2 + γ))
  let h := -(q * Real.log q + (1 - q) * Real.log (1 - q))
  max 1 (max (-Real.log q) (2 * h / q))

private lemma one_le_gammaMargin (γ : ℝ) : 1 ≤ gammaMargin γ := le_max_left _ _

/-- Threshold constant $C_1(\alpha, \beta, C, \gamma) > 0$ ensuring Chernoff concentration when
`k = 1 / ((2 + γ) * ε)`. -/
noncomputable def gammaCorruptDeltaConst (α β C γ : ℝ) : ℝ :=
  Real.sqrt (gammaMargin γ * (2 + γ) / shrotriyaRate α β C)

lemma gammaCorruptDeltaConst_def (α β C γ : ℝ) :
    gammaCorruptDeltaConst α β C γ =
      Real.sqrt (gammaMargin γ * (2 + γ) / shrotriyaRate α β C) := by rfl

theorem gammaCorruptDeltaConst_pos {α β C γ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hγ : 0 < γ) :
    0 < gammaCorruptDeltaConst α β C γ := by
  rw [gammaCorruptDeltaConst_def]
  have hsr := shrotriyaRate_pos hα hαβ hC
  have hgm : 0 < gammaMargin γ := lt_of_lt_of_le zero_lt_one (one_le_gammaMargin γ)
  exact Real.sqrt_pos.mpr (by positivity)

private lemma iIndepFun_block_of_pairwise_disjoint {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {f : B → ℝ} (hf : f ∈ ambientDensityClass μ α β)
    {N m : ℕ} {G : Fin m → Finset (Fin N)} (hdisj : Pairwise (Function.onFun Disjoint G))
    {h : Fin m → (Fin N → B) → ℝ} (hh_meas : ∀ j, Measurable (h j))
    (hh_dep : ∀ j (x y : Fin N → B), (∀ i ∈ G j, x i = y i) → h j x = h j y) :
    iIndepFun h (iidDensityProduct μ f N) := by
  have : IsProbabilityMeasure (densityMeasure μ f) := isProbabilityMeasure_densityMeasure hα hf
  have : IsProbabilityMeasure (iidDensityProduct μ f N) :=
    isProbabilityMeasure_iidDensityProduct hα hf N
  set P := iidDensityProduct μ f N
  have hpi_eq : P = Measure.infinitePi (fun _ : Fin N ↦ densityMeasure μ f) := by
    refine Measure.eq_infinitePi (fun _ : Fin N ↦ densityMeasure μ f) fun s t _ ↦ ?_
    classical
    rw [show Set.pi (s : Set (Fin N)) t =
      Set.univ.pi (fun i : Fin N ↦ if i ∈ s then t i else Set.univ) by ext x; simp,
      show P = Measure.pi (fun _ : Fin N ↦ densityMeasure μ f) from rfl, Measure.pi_pi,
      ← Finset.prod_subset (Finset.subset_univ s)]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    · intro i _ hi; simp [hi]
  let φ : (j : Fin m) → (G j) → Fin N := fun _ a ↦ a.1
  have hφ_inj : ∀ j, Function.Injective (φ j) := fun _ _ _ h ↦ Subtype.ext h
  have hind_blocks : iIndepFun (fun j (x : Fin N → B) (a : G j) ↦ x (φ j a)) P := by
    rw [hpi_eq, iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    let Φ : (p : Σ j : Fin m, G j) → Fin N := fun p ↦ φ p.1 p.2
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ heq
      by_cases hj : j₁ = j₂
      · subst hj; exact congrArg (Sigma.mk j₁) (hφ_inj j₁ heq)
      · change a₁.1 = a₂.1 at heq
        exact False.elim (Finset.disjoint_left.mp (hdisj hj) a₁.2 (heq ▸ a₂.2))
    have hcurry : (fun (x : Fin N → B) (j : Fin m) (a : G j) ↦ x (φ j a)) =
        (MeasurableEquiv.piCurry (fun _ _ ↦ B)) ∘ (fun x (p : Σ j : Fin m, G j) ↦ x (Φ p)) :=
      rfl
    rw [hcurry, ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin N ↦ densityMeasure μ f) hΦ_inj,
      Measure.infinitePi_map_piCurry (fun j (_ : G j) ↦ densityMeasure μ f)]
    exact congrArg Measure.infinitePi (funext fun j ↦
      (Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : Fin N ↦ densityMeasure μ f) (hφ_inj j)).symm)
  have ⟨b₀⟩ : Nonempty B := by
    by_contra hne; rw [not_nonempty_iff] at hne
    have h0 : μ Set.univ = 0 := by simp [Measure.eq_zero_of_isEmpty μ]
    have h1 : μ Set.univ = 1 := measure_univ; simp [h0] at h1
  classical
  let extj : (j : Fin m) → (G j → B) → (Fin N → B) := fun j z i ↦
    if hi : i ∈ G j then z ⟨i, hi⟩ else b₀
  have hextj_meas : ∀ j, Measurable (extj j) := fun j ↦ Measurable.of_eval fun i ↦ by
    change Measurable (fun z : G j → B ↦ if hi : i ∈ G j then z ⟨i, hi⟩ else b₀)
    split_ifs with hi
    · exact measurable_pi_apply (⟨i, hi⟩ : G j)
    · exact measurable_const
  rw [show h = fun j x ↦ (h j ∘ extj j) (fun a : G j ↦ x (φ j a)) by
    ext j x; exact (hh_dep j _ x fun i hi ↦ by simp [extj, hi, φ]).symm]
  exact hind_blocks.comp (fun j ↦ h j ∘ extj j) fun j ↦ (hh_meas j).comp (hextj_meas j)

private lemma binaryKLDiv_gamma_lower {γ ϱ : ℝ} (hγ : 0 < γ) (hϱ0 : 0 < ϱ)
    (hx : gammaMargin γ ≤ -Real.log ϱ) :
    let q := γ / (2 * (2 + γ))
    ϱ ≤ q ∧ (q / 2) * (-Real.log ϱ) ≤ binaryKLDiv q ϱ := by
  intro q
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]; rw [div_lt_one (by positivity)]; linarith
  have hlogq : -Real.log q ≤ -Real.log ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hϱ_le_q : ϱ ≤ q := by
    have : Real.log ϱ ≤ Real.log q := by linarith
    exact (Real.log_le_log_iff hϱ0 hq0).mp this
  have h1ϱ_pos : 0 < 1 - ϱ := by linarith
  have h1ϱ_le1 : 1 - ϱ ≤ 1 := by linarith
  have hlog1ϱ : 0 ≤ -Real.log (1 - ϱ) := by
    have : Real.log (1 - ϱ) ≤ 0 := Real.log_nonpos h1ϱ_pos.le h1ϱ_le1
    linarith
  have h1q : 0 < 1 - q := by linarith
  rw [binaryKLDiv_def, Real.log_div hq0.ne' hϱ0.ne', Real.log_div h1q.ne' h1ϱ_pos.ne']
  set H := -(q * Real.log q + (1 - q) * Real.log (1 - q))
  have hH_le : H ≤ (q / 2) * (-Real.log ϱ) := by
    have hlogH : 2 * H / q ≤ -Real.log ϱ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hmul := (div_le_iff₀ hq0).mp hlogH
    linarith
  have hnonneg : 0 ≤ (1 - q) * (-Real.log (1 - ϱ)) := mul_nonneg h1q.le hlog1ϱ
  have hbin : q * (Real.log q - Real.log ϱ) + (1 - q) * (Real.log (1 - q) - Real.log (1 - ϱ)) =
      -H + q * (-Real.log ϱ) + (1 - q) * (-Real.log (1 - ϱ)) := by
    dsimp [H]; ring
  refine ⟨hϱ_le_q, ?_⟩
  linarith [hH_le, hnonneg, hbin]

/-- **Group log-likelihood concentration (`Remark`, `main.tex:360-362`)**: with
`k = 1 / ((2 + γ) ε)`, tolerable corruption extends to any `γ > 0` (`ε > 1/3` when `ε < 1/2`).
-/
theorem group_likelihood_concentration_of_gamma_exact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C γ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hγ : 0 < γ)
    (hδ : 0 < δ) (hδε : gammaCorruptDeltaConst α β C γ * Real.sqrt ε ≤ δ) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) (hgg' : C * δ ≤ l2Norm μ (g - g'))
    (hg'f : l2Norm μ (g' - f) ≤ δ) {N m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : m * k = N)
    (hmε : (2 + γ) * ε * (N : ℝ) = (m : ℝ)) {G : Fin m → Finset (Fin N)}
    (hdisj : Pairwise (Function.onFun Disjoint G)) (hcard : ∀ j, (G j).card = k)
    {X_clean X_obs : Ω → Fin N → B} (hXc_meas : Measurable X_clean)
    (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    P.real {ω | groupLogPsi G g g' (X_obs ω) = 1} ≤
      Real.exp (-(N : ℝ) * gammaCorruptRate α β C γ * δ ^ 2) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hN1 : 1 ≤ N := by rw [← hmk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hN_pos : (0 : ℝ) < N := by positivity
  have h2γ_pos : 0 < 2 + γ := by linarith
  have h2N : 0 < (2 + γ) * (N : ℝ) := mul_pos h2γ_pos hN_pos
  have hε_pos : 0 < ε := by nlinarith [hmε, hm_pos, h2N]
  have hmk_R : (m : ℝ) * (k : ℝ) = (N : ℝ) := by exact_mod_cast hmk
  have hk_eq : (k : ℝ) = 1 / ((2 + γ) * ε) := by
    have : (2 + γ) * ε * ((m : ℝ) * (k : ℝ)) = (m : ℝ) := by rw [hmk_R]; exact hmε
    field_simp [h2γ_pos.ne', hε_pos.ne']; nlinarith [hm_pos]
  have hL_pos := shrotriyaRate_pos hα hαβ hC
  have hM_pos : 0 < gammaMargin γ := lt_of_lt_of_le zero_lt_one (one_le_gammaMargin γ)
  have hx_ge : gammaMargin γ ≤ (k : ℝ) * shrotriyaRate α β C * δ ^ 2 := by
    have hsq := pow_le_pow_left₀
      (mul_nonneg (gammaCorruptDeltaConst_pos hα hαβ hC hγ).le (Real.sqrt_nonneg _)) hδε 2
    rw [mul_pow, Real.sq_sqrt hε_pos.le, gammaCorruptDeltaConst_def, Real.sq_sqrt (by positivity)]
      at hsq
    have h1 : gammaMargin γ * (2 + γ) * ε ≤ shrotriyaRate α β C * δ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq hL_pos.le
      have hsimp : shrotriyaRate α β C * (gammaMargin γ * (2 + γ) / shrotriyaRate α β C * ε) =
          gammaMargin γ * (2 + γ) * ε := by field_simp [hL_pos.ne']
      linarith
    have hmul_k := mul_le_mul_of_nonneg_left h1 hk_pos.le
    have hk_simp : (k : ℝ) * (gammaMargin γ * (2 + γ) * ε) = gammaMargin γ := by
      rw [hk_eq]; field_simp [h2γ_pos.ne', hε_pos.ne']
    linarith
  set x : ℝ := (k : ℝ) * shrotriyaRate α β C * δ ^ 2
  set ϱ : ℝ := Real.exp (-x)
  have hϱ_pos : 0 < ϱ := Real.exp_pos _
  have hlogϱ : -Real.log ϱ = x := by simp [ϱ]
  obtain ⟨hϱ_le_q, hbin_le⟩ := binaryKLDiv_gamma_lower hγ hϱ_pos (hlogϱ ▸ hx_ge)
  set q : ℝ := γ / (2 * (2 + γ))
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [div_lt_one (by positivity)]; linarith
  have hq_le1 : q ≤ 1 := hq_lt1.le
  classical
  let indClean : Fin m → (Fin N → B) → ℝ := fun j y ↦
    if 0 < ∑ i ∈ G j, Real.log (g (y i) / g' (y i)) then 1 else 0
  have hmeas_ind : ∀ j : Fin m, Measurable (indClean j) := fun j ↦
    Measurable.ite (measurableSet_lt measurable_const (Finset.measurable_sum (G j) fun i _ ↦
      ((hg.1.comp (measurable_pi_apply i)).div (hg'.1.comp (measurable_pi_apply i))).log))
      measurable_const measurable_const
  set E : Set (Fin N → B) := {y : Fin N → B | q * (m : ℝ) ≤ ∑ j : Fin m, indClean j y}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun j _ ↦ hmeas_ind j)
  set Q := iidDensityProduct μ f N
  have : IsProbabilityMeasure Q := isProbabilityMeasure_iidDensityProduct hα.le hf N
  have hE_prob : Q.real E ≤ Real.exp (-(N : ℝ) * gammaCorruptRate α β C γ * δ ^ 2) := by
    have hind : iIndepFun indClean Q :=
      iIndepFun_block_of_pairwise_disjoint hα.le hf hdisj hmeas_ind fun j y₁ y₂ heq ↦ by
        dsimp only [indClean]; rw [Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi]]
    have hBdd : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        ∀ᵐ y ∂Q, indClean j y ∈ Set.Icc (0 : ℝ) 1 :=
      fun j _ ↦ ae_of_all _ fun y ↦ by dsimp only [indClean]; split_ifs <;> norm_num
    have hmean : ∑ j ∈ (Finset.univ : Finset (Fin m)), ∫ y, indClean j y ∂Q ≤
        ((Finset.univ : Finset (Fin m)).card : ℝ) * ϱ := by
      refine (Finset.sum_le_sum (g := fun _ ↦ ϱ) fun j _ ↦ ?_).trans_eq (by simp)
      have hset_j : MeasurableSet {y : Fin N → B | 0 < ∑ i ∈ G j, Real.log (g (y i) / g' (y i))} :=
        measurableSet_lt measurable_const (Finset.measurable_sum (G j) fun i _ ↦
          ((hg.1.comp (measurable_pi_apply i)).div (hg'.1.comp (measurable_pi_apply i))).log)
      rw [show indClean j = Set.indicator {y | 0 < ∑ i ∈ G j, Real.log (g (y i) / g' (y i))} 1 by
        ext y; simp [indClean, Set.indicator], integral_indicator_one hset_j]
      have htail := single_group_log_likelihood_tail hα hαβ hf hg hg' (X_clean := id)
        measurable_id Measure.map_id (Finset.card_pos.mp (by rw [hcard j]; omega)) hC hδ hgg' hg'f
      rw [hcard j] at htail
      simpa [Q, x, ϱ, id] using htail
    have hcher := hind.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
      (s := (Finset.univ : Finset (Fin m))) (p := ϱ) (q := q)
      (fun j _ ↦ (hmeas_ind j).aemeasurable) hBdd hϱ_pos (by linarith [hϱ_le_q, hq_lt1])
      hmean hϱ_le_q hq_le1
    simp only [Finset.card_univ, Fintype.card_fin] at hcher
    refine hcher.trans (Real.exp_le_exp.mpr ?_)
    have hkl : (m : ℝ) * ((q / 2) * x) ≤ (m : ℝ) * binaryKLDiv q ϱ :=
      mul_le_mul_of_nonneg_left (hlogϱ ▸ hbin_le) hm_pos.le
    have hrate_eq : (m : ℝ) * ((q / 2) * x) = (N : ℝ) * gammaCorruptRate α β C γ * δ ^ 2 := by
      dsimp only [q, x]; rw [gammaCorruptRate_def, ← hmk_R]; field_simp [h2γ_pos.ne']; ring
    linarith
  have hsub_ae : ∀ᵐ ω ∂P, groupLogPsi G g g' (X_obs ω) = 1 → X_clean ω ∈ E := by
    filter_upwards [hcorrupt] with ω hcorr hpsi
    have hbet : groupBetterProp G g g' (X_obs ω) := (groupLogPsi_eq_one_iff _ _ _ _).mp hpsi
    let Bset := Finset.univ.filter fun j : Fin m ↦
      0 < ∑ i ∈ G j, Real.log (g (X_obs ω i) / g' (X_obs ω i))
    let Aset := Finset.univ.filter fun j : Fin m ↦
      0 < ∑ i ∈ G j, Real.log (g (X_clean ω i) / g' (X_clean ω i))
    let Cset := Finset.univ.filter fun j : Fin m ↦ ∃ i ∈ G j, X_obs ω i ≠ X_clean ω i
    have hB_sub : Bset ⊆ Aset ∪ Cset := fun j hj ↦ by
      rw [Finset.mem_union]
      by_cases hc : ∃ i ∈ G j, X_obs ω i ≠ X_clean ω i
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
      · push Not at hc; left; rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [hc i hi]] at hj; exact hj.2
    have hC_card : (Cset.card : ℝ) ≤ ({i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard : ℝ) := by
      let corrFinset := Finset.univ.filter fun i : Fin N ↦ X_obs ω i ≠ X_clean ω i
      have hcard_le : Cset.card ≤ corrFinset.card := by
        choose pick hpick_mem hpick_ne using (fun j (hj : j ∈ Cset) ↦ (Finset.mem_filter.mp hj).2)
        have hGj_ne : ∀ j : Fin m, (G j).Nonempty := fun j ↦
          Finset.card_pos.mp (by rw [hcard j]; omega)
        let fPick : Fin m → Fin N := fun j ↦
          if hj : j ∈ Cset then pick j hj else (hGj_ne j).choose
        refine Finset.card_le_card_of_injOn fPick (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        · have hj' : j ∈ Cset := Finset.mem_coe.mp hj
          simp only [fPick, hj', ↓reduceDIte]
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick_ne j hj'⟩)
        · have hj₁' : j₁ ∈ Cset := Finset.mem_coe.mp hj₁
          have hj₂' : j₂ ∈ Cset := Finset.mem_coe.mp hj₂
          simp only [fPick, hj₁', hj₂', ↓reduceDIte] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) (hpick_mem j₁ hj₁') (heq ▸ hpick_mem j₂ hj₂')
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; exact_mod_cast hcard_le
    have hcorr_m : (Cset.card : ℝ) ≤ (m : ℝ) / (2 + γ) := by
      have h1 : ({i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard : ℝ) ≤ (Nat.floor (ε * N) : ℝ) := by
        exact_mod_cast hcorr
      have h2 : (Nat.floor (ε * N) : ℝ) ≤ ε * N := Nat.floor_le (by positivity)
      have h3 : ε * N = (m : ℝ) / (2 + γ) := by
        rw [eq_div_iff h2γ_pos.ne']; linarith [hmε]
      exact hC_card.trans (h1.trans (h2.trans_eq h3))
    have hB_ge : (m : ℝ) / 2 ≤ (Bset.card : ℝ) := by
      rw [groupBetterProp_iff] at hbet
      simpa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Bset] using hbet
    have hcard_union : (Bset.card : ℝ) ≤ (Aset.card : ℝ) + (Cset.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hB_sub).trans (Finset.card_union_le Aset Cset)
    change q * (m : ℝ) ≤ ∑ j : Fin m, indClean j (X_clean ω)
    rw [show ∑ j : Fin m, indClean j (X_clean ω) = (Aset.card : ℝ) by
      simp [indClean, Aset, Finset.sum_boole]]
    have hq_eq : q = 1 / 2 - 1 / (2 + γ) := by
      dsimp [q]; field_simp [h2γ_pos.ne']; ring
    have hm_sub : (m : ℝ) / 2 - (m : ℝ) / (2 + γ) = q * (m : ℝ) := by
      rw [hq_eq]; ring
    linarith
  have h1 : P.real {ω | groupLogPsi G g g' (X_obs ω) = 1} ≤ P.real (X_clean ⁻¹' E) := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have h2 : P.real (X_clean ⁻¹' E) = Q.real E := by
    rw [← hXc_law, Measure.real, Measure.real, Measure.map_apply hXc_meas hE_meas]
  exact (h1.trans_eq h2).trans hE_prob

/-- Explicit singleton-group specialization (`k = 1`, `m = N`, `γ = 1 / ε - 2 > 0`) handling
corruption rates strictly above `1 / 3` up to `< 1 / 2` (`Remark`, `main.tex:360-362`). -/
theorem group_likelihood_concentration_gt_one_third {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hε_lo : 1 / 3 < ε)
    (hε_hi : ε < 1 / 2) (hδ : 0 < δ)
    (hδε : gammaCorruptDeltaConst α β C (1 / ε - 2) * Real.sqrt ε ≤ δ) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) (hgg' : C * δ ≤ l2Norm μ (g - g'))
    (hg'f : l2Norm μ (g' - f) ≤ δ) {N : ℕ} (hN : 1 ≤ N) {X_clean X_obs : Ω → Fin N → B}
    (hXc_meas : Measurable X_clean) (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    let G : Fin N → Finset (Fin N) := fun j ↦ {j}
    P.real {ω | groupLogPsi G g g' (X_obs ω) = 1} ≤
      Real.exp (-(N : ℝ) * gammaCorruptRate α β C (1 / ε - 2) * δ ^ 2) := by
  intro G
  have hε_pos : 0 < ε := by linarith
  have hγ : 0 < 1 / ε - 2 := by
    have : 2 < 1 / ε := (lt_div_iff₀ hε_pos).mpr (by linarith)
    linarith
  have hmε : (2 + (1 / ε - 2)) * ε * (N : ℝ) = (N : ℝ) := by
    field_simp [hε_pos.ne']; ring
  have hdisj : Pairwise (Function.onFun Disjoint G) := fun j₁ j₂ hne ↦ by
    simp [Function.onFun, G, hne]
  exact group_likelihood_concentration_of_gamma_exact hα hαβ hC hγ hδ hδε hf hg hg' hgg' hg'f
    hN le_rfl (mul_one N) hmε hdisj (fun j ↦ Finset.card_singleton j) hXc_meas hXc_law hcorrupt

end HighCorruption

/-! ### 2. Small-Corruption Domination (`lemma for minimax rate`, `main.tex:583-587`) -/

section SmallEpsilonLemma

variable {B : Type*} [MeasurableSpace B]

/-- For `2 * exp k < c` (`0 < k`, `1 ≤ N`), star-shaped local metric entropy forces
`(1 / 9) * min (k / N) (l2Diam μ F ^ 2) ≤ min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)`. -/
theorem min_tauStar_sq_ge_of_gt_exp {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {N : ℕ} (hN : 1 ≤ N) {k c : ℝ} (hk : 0 < k) (hc : 2 * Real.exp k < c) :
    (1 / 9 : ℝ) * min (k / (N : ℝ)) (l2Diam μ F ^ 2) ≤
      min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hc0 : 0 < c := lt_trans (by positivity) hc
  rcases eq_or_lt_of_le (l2Diam_nonneg μ F) with hd0 | hd_pos
  · rw [← hd0, zero_pow two_ne_zero]
    have hle0 : (1 / 9 : ℝ) * min (k / (N : ℝ)) 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (min_le_right _ _)
    exact le_min (hle0.trans (sq_nonneg _)) hle0
  · set M : ℕ := Nat.floor (Real.exp k) + 1
    have hexp1 : (1 : ℝ) ≤ Real.exp k := Real.one_le_exp hk.le
    have hM2 : 2 ≤ M := by
      have hfl1 : 1 ≤ Nat.floor (Real.exp k) := Nat.le_floor (by simpa using hexp1)
      omega
    have hc_M : 2 * ((M : ℝ) - 1) < c := by
      have hfl : ((Nat.floor (Real.exp k) : ℕ) : ℝ) ≤ Real.exp k := Nat.floor_le (by positivity)
      have hMeq : (M : ℝ) - 1 = (Nat.floor (Real.exp k) : ℝ) := by push_cast [M]; ring
      linarith
    have hlogM : k < Real.log (M : ℝ) := by
      have hlt : Real.exp k < (M : ℝ) := by push_cast [M]; exact Nat.lt_floor_add_one _
      calc k = Real.log (Real.exp k) := (Real.log_exp k).symm
        _ < Real.log (M : ℝ) := Real.log_lt_log (Real.exp_pos k) hlt
    have hbd := bddAbove_tauStar_set hα hF ⟨f₀, hf₀⟩ hN (c := c) hc0
    by_cases hdr : Real.sqrt (k / (N : ℝ)) < l2Diam μ F
    · set r : ℝ := Real.sqrt (k / (N : ℝ))
      have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos hk hN_pos)
      have hpack : (M : ℕ∞) ≤ localPackingNumber μ F r c :=
        segment_localPackingNumber_ge hα hF hf₀ hstar hr0 hdr hM2 hc_M
      have hent : ((k : ℝ) : EReal) ≤ localMetricEntropy μ F r c := by
        rw [localMetricEntropy_def]
        refine (EReal.coe_le_coe_iff.mpr hlogM.le).trans ?_
        have hl := monotone_enatLog hpack
        rwa [enatLog_coe_pos (by omega)] at hl
      have hr_le : r ≤ tauStar μ F N c := by
        refine le_csSup hbd ⟨hr0, ?_⟩
        have heq : (N : ℝ) * r ^ 2 = k := by
          dsimp only [r]; rw [Real.sq_sqrt (div_nonneg hk.le hN_pos.le)]
          field_simp [hN_pos.ne']
        exact (EReal.coe_le_coe_iff.mpr heq.le).trans hent
      have hkn_le : k / (N : ℝ) ≤ tauStar μ F N c ^ 2 := by
        have hsq := pow_le_pow_left₀ hr0.le hr_le 2
        rwa [show r ^ 2 = k / (N : ℝ) from Real.sq_sqrt (div_nonneg hk.le hN_pos.le)] at hsq
      have hmin_le : min (k / (N : ℝ)) (l2Diam μ F ^ 2) ≤
          min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) :=
        min_le_min_right (l2Diam μ F ^ 2) hkn_le
      have hnn : 0 ≤ min (k / (N : ℝ)) (l2Diam μ F ^ 2) :=
        le_min (div_pos hk hN_pos).le (sq_nonneg _)
      exact (mul_le_of_le_one_left hnn (by norm_num)).trans hmin_le
    · push Not at hdr
      set r : ℝ := l2Diam μ F / 3
      have hr0 : 0 < r := div_pos hd_pos (by norm_num)
      have hrd : r < l2Diam μ F := by dsimp [r]; linarith
      have hpack : (M : ℕ∞) ≤ localPackingNumber μ F r c :=
        segment_localPackingNumber_ge hα hF hf₀ hstar hr0 hrd hM2 hc_M
      have hent : ((k : ℝ) : EReal) ≤ localMetricEntropy μ F r c := by
        rw [localMetricEntropy_def]
        refine (EReal.coe_le_coe_iff.mpr hlogM.le).trans ?_
        have hl := monotone_enatLog hpack
        rwa [enatLog_coe_pos (by omega)] at hl
      have hd_sq : l2Diam μ F ^ 2 ≤ k / (N : ℝ) := by
        have hsq := pow_le_pow_left₀ hd_pos.le hdr 2
        rwa [Real.sq_sqrt (div_nonneg hk.le hN_pos.le)] at hsq
      have hr_le : r ≤ tauStar μ F N c := by
        refine le_csSup hbd ⟨hr0, ?_⟩
        refine (EReal.coe_le_coe_iff.mpr ?_).trans hent
        have h1 : (N : ℝ) * r ^ 2 = (N : ℝ) * l2Diam μ F ^ 2 / 9 := by dsimp [r]; ring
        have h2 : (N : ℝ) * l2Diam μ F ^ 2 ≤ k := (le_div_iff₀' hN_pos).mp hd_sq
        linarith
      have hdsq_le : (1 / 9 : ℝ) * l2Diam μ F ^ 2 ≤ tauStar μ F N c ^ 2 := by
        have hsq := pow_le_pow_left₀ hr0.le hr_le 2
        linarith [show r ^ 2 = (1 / 9 : ℝ) * l2Diam μ F ^ 2 by dsimp [r]; ring]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        (le_min hdsq_le (mul_le_of_le_one_left (sq_nonneg _) (by norm_num)))

/-- **Lemma `lemma for minimax rate` (`main.tex:583-587, 1118-1131`)**: when `ε < k / N`
with `2 * exp k < c` (`0 < k`, in particular `k > 7`),
`min (τ*^2) (d^2) ≤ max (min (τ*^2) (d^2)) (min ε (d^2)) ≤ 9 * min (τ*^2) (d^2)`. -/
theorem minimax_rate_small_epsilon_lemma {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {N : ℕ} (hN : 1 ≤ N) {k c ε : ℝ} (hk : 0 < k) (hc : 2 * Real.exp k < c)
    (hε : ε < k / (N : ℝ)) :
    min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) ≤
        max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2)) ∧
      max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2)) ≤
        9 * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) := by
  have hge := min_tauStar_sq_ge_of_gt_exp hα hF hf₀ hstar hN hk hc
  have hnonneg : 0 ≤ min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) :=
    le_min (sq_nonneg _) (sq_nonneg _)
  have hleft : min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) ≤
      9 * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) := by linarith
  have hright : min ε (l2Diam μ F ^ 2) ≤ 9 * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) := by
    have h1 : min ε (l2Diam μ F ^ 2) ≤ min (k / (N : ℝ)) (l2Diam μ F ^ 2) :=
      min_le_min_right _ hε.le
    linarith
  exact ⟨le_max_left _ _, max_le hleft hright⟩

end SmallEpsilonLemma

/-! ### 3. Minimax Rate (`Theorem Minimax Rate`, `main.tex:591-596, 1133-1196`) -/

section MinimaxRate

variable {B : Type*} [MeasurableSpace B]

/-- Explicit threshold on the local-entropy constant `c` combining:
- `8 + 4 * √(1 / (α * klLowerConst α β)) < c` (ensuring `C = c / 4 - 1 > 1 + √(...)`),
- `2 * exp k < c` (small-`ε` packing domination),
- `2 * exp (128 * log 2 / α + 2 * log 2) < c` (Fano lower bound when `N τ*^2 ≤ 4 log 2`),
- `131072 < c` (ensuring `d ≤ 4 τ*` when `N τ*^2 ≤ 4 log 2`). -/
noncomputable def minimaxThresholdC (α β k : ℝ) : ℝ :=
  max (8 + 4 * Real.sqrt (1 / (α * klLowerConst α β)))
    (max (2 * Real.exp k)
      (max (2 * Real.exp (128 * Real.log 2 / α + 2 * Real.log 2)) 131072))

lemma minimaxThresholdC_def (α β k : ℝ) :
    minimaxThresholdC α β k =
      max (8 + 4 * Real.sqrt (1 / (α * klLowerConst α β)))
        (max (2 * Real.exp k)
          (max (2 * Real.exp (128 * Real.log 2 / α + 2 * Real.log 2)) 131072)) := by rfl

/-- Explicit upper-bound constant for Theorem `Minimax Rate`. -/
noncomputable def minimaxUpperConst (α β c φ : ℝ) : ℝ :=
  sieveUpperBoundConst α β (c / 4 - 1) φ *
    max 16 ((8 * max 1 (2 * Real.sqrt (corruptRate α β (c / 4 - 1) φ) / c)) ^ 2)

lemma minimaxUpperConst_def (α β c φ : ℝ) :
    minimaxUpperConst α β c φ =
      sieveUpperBoundConst α β (c / 4 - 1) φ *
        max 16 ((8 * max 1 (2 * Real.sqrt (corruptRate α β (c / 4 - 1) φ) / c)) ^ 2) := by rfl

theorem minimaxUpperConst_pos {α β c φ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hc : 8 + 4 * Real.sqrt (1 / (α * klLowerConst α β)) < c) (hφ : φ < 3 / 2) :
    0 < minimaxUpperConst α β c φ := by
  have hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < c / 4 - 1 := by linarith
  have hs := sieveUpperBoundConst_pos hα hαβ hC hφ
  have hmax : (16 : ℝ) ≤
      max 16 ((8 * max 1 (2 * Real.sqrt (corruptRate α β (c / 4 - 1) φ) / c)) ^ 2) :=
    le_max_left _ _
  rw [minimaxUpperConst_def]
  positivity

/-- Local-entropy component of the minimax lower-bound constant. -/
noncomputable def minimaxLocalLowerConst (α c : ℝ) : ℝ :=
  min (1 / (8 * c ^ 2 * max (8 / α) 8)) (1 / (32 * c ^ 2))

lemma minimaxLocalLowerConst_def (α c : ℝ) :
    minimaxLocalLowerConst α c =
      min (1 / (8 * c ^ 2 * max (8 / α) 8)) (1 / (32 * c ^ 2)) := by rfl

theorem minimaxLocalLowerConst_pos {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    0 < minimaxLocalLowerConst α c := by
  have h8α : 0 < max (8 / α) 8 := lt_max_of_lt_right (by norm_num)
  rw [minimaxLocalLowerConst_def]
  positivity

/-- Full lower-bound constant for Theorem `Minimax Rate`. -/
noncomputable def minimaxLowerConst (α c c₀ : ℝ) : ℝ :=
  min (minimaxLocalLowerConst α c / 9) (corruptLowerConst * min c₀ 1)

lemma minimaxLowerConst_def (α c c₀ : ℝ) :
    minimaxLowerConst α c c₀ =
      min (minimaxLocalLowerConst α c / 9) (corruptLowerConst * min c₀ 1) := by rfl

theorem minimaxLowerConst_pos {α c c₀ : ℝ} (hα : 0 < α) (hc : 0 < c) (hc₀ : 0 < c₀) :
    0 < minimaxLowerConst α c c₀ := by
  rw [minimaxLowerConst_def]
  have h1 := minimaxLocalLowerConst_pos hα hc
  have h2 := corruptLowerConst_pos
  exact lt_min (by positivity) (mul_pos h2 (lt_min hc₀ zero_lt_one))

theorem tauStar_pos_of_l2Diam_pos {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 2 < c) (hd : 0 < l2Diam μ F) :
    0 < tauStar μ F N c := by
  have hbd := bddAbove_tauStar_set hα hF ⟨f₀, hf₀⟩ hN (c := c) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < N := by positivity
  set r : ℝ := min (l2Diam μ F / 2) (Real.sqrt (Real.log 2 / (N : ℝ)))
  have hr0 : 0 < r := lt_min (by linarith) (Real.sqrt_pos.mpr (div_pos hlog2 hNpos))
  have hrd : r < l2Diam μ F := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpack : ((2 : ℕ) : ℕ∞) ≤ localPackingNumber μ F r c :=
    segment_localPackingNumber_ge hα hF hf₀ hstar hr0 hrd le_rfl (by norm_num; linarith)
  have hent : ((Real.log 2 : ℝ) : EReal) ≤ localMetricEntropy μ F r c := by
    rw [localMetricEntropy_def]
    have hl := monotone_enatLog hpack
    rw [enatLog_coe_pos (by omega)] at hl
    simpa using hl
  have hr_le : r ≤ tauStar μ F N c := by
    refine le_csSup hbd ⟨hr0, (EReal.coe_le_coe_iff.mpr ?_).trans hent⟩
    have hsq : r ^ 2 ≤ Real.log 2 / (N : ℝ) := by
      calc r ^ 2 ≤ Real.sqrt (Real.log 2 / (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hr0.le (min_le_right _ _) 2
        _ = Real.log 2 / (N : ℝ) := Real.sq_sqrt (div_nonneg hlog2.le hNpos.le)
    exact (le_div_iff₀' hNpos).mp hsq
  exact lt_of_lt_of_le hr0 hr_le

theorem tauStar_eq_zero_iff_l2Diam_eq_zero {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 2 < c) :
    tauStar μ F N c = 0 ↔ l2Diam μ F = 0 := by
  constructor
  · intro hτ0
    by_contra hd0
    have hd_pos : 0 < l2Diam μ F := lt_of_le_of_ne (l2Diam_nonneg μ F) (Ne.symm hd0)
    exact (tauStar_pos_of_l2Diam_pos hα hF hf₀ hstar hN hc hd_pos).ne' hτ0
  · intro hd0
    refine le_antisymm ?_ (tauStar_nonneg μ F N c)
    rw [tauStar_def]
    refine Real.sSup_le (fun τ hτ ↦ ?_) le_rfl
    exfalso
    have hloc := localPackingNumber_eq_one_of_le hα hF ⟨f₀, hf₀⟩ hτ.1 (zero_lt_two.trans hc)
      (by rw [hd0, mul_zero]; exact hτ.1.le)
    have hle : ((N : ℝ) * τ ^ 2 : EReal) ≤ (0 : EReal) := by
      simpa [localMetricEntropy_def, hloc] using hτ.2
    have hN_pos : (0 : ℝ) < N := by positivity
    exact (EReal.coe_le_coe_iff.mp hle).not_gt (mul_pos hN_pos (sq_pos_of_pos hτ.1))

private lemma l2Diam_le_four_mul_tauStar {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 131072 < c)
    (hτ_small : (N : ℝ) * tauStar μ F N c ^ 2 ≤ 4 * Real.log 2) :
    l2Diam μ F ≤ 4 * tauStar μ F N c := by
  rcases eq_or_lt_of_le (l2Diam_nonneg μ F) with hd0 | hd_pos
  · rw [← hd0]; exact mul_nonneg (by norm_num) (tauStar_nonneg μ F N c)
  have hc2 : 2 < c := by linarith
  have hτ_pos : 0 < tauStar μ F N c :=
    tauStar_pos_of_l2Diam_pos hα hF hf₀ hstar hN hc2 hd_pos
  by_contra! hgt
  have h2τ_lt_d : 2 * tauStar μ F N c < l2Diam μ F := by linarith
  have hpack : ((65537 : ℕ) : ℕ∞) ≤ localPackingNumber μ F (2 * tauStar μ F N c) c :=
    segment_localPackingNumber_ge hα hF hf₀ hstar (by linarith) h2τ_lt_d (M := 65537)
      (by omega) (by norm_num; linarith)
  have hent_ge : ((Real.log 65537 : ℝ) : EReal) ≤
      localMetricEntropy μ F (2 * tauStar μ F N c) c := by
    rw [localMetricEntropy_def]
    have hl := monotone_enatLog hpack
    rw [enatLog_coe_pos (by omega)] at hl
    simpa using hl
  have hent_lt : localMetricEntropy μ F (2 * tauStar μ F N c) c <
      (((N : ℝ) * (2 * tauStar μ F N c) ^ 2 : ℝ) : EReal) :=
    localMetricEntropy_lt_of_gt_tauStar hα hF ⟨f₀, hf₀⟩ hN (by linarith) (by linarith)
  have hlog_lt := EReal.coe_lt_coe_iff.mp (hent_ge.trans_lt hent_lt)
  have h16 : (Real.log 65536 : ℝ) = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog_strict : (16 * Real.log 2 : ℝ) < Real.log 65537 := by
    rw [← h16]; exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith [show (N : ℝ) * (2 * tauStar μ F N c) ^ 2 = 4 * ((N : ℝ) * tauStar μ F N c ^ 2) by ring]

/-- Unconditional minimax upper bound (`main.tex:1158-1182, 1191`) for Theorem `Minimax Rate`:
putting `C := c / 4 - 1` (so `4 * (C + 1) = c` and tree packing parameter `2 * (C + 1) = c / 2`),
there exists an explicit `PrunedSieveTree` of depth `J̄ := sieveStopLevel μ F α β C φ N c`
whose multistage sieve estimator achieves risk at most
`minimaxUpperConst α β c φ * max (min (tauStar^2) (d^2)) (min ε (d^2))`. -/
theorem robust_minimax_rate_upper_tree {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c φ ε : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hc_C : 8 + 4 * Real.sqrt (1 / (α * klLowerConst α β)) < c) (hc_13 : 131072 < c)
    (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N) :
    let C := c / 4 - 1
    let J_bar := sieveStopLevel μ F α β C φ N c
    ∃ T : PrunedSieveTree μ F f₀ (2 * (C + 1)) J_bar,
      (∀ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)), IsRandCorrupt N ε κ_c →
        corruptedKernelRisk μ hα.le F hF N (sieveEstimatorKernel hα.le hF T N ε) κ_c f ≤
          ENNReal.ofReal (minimaxUpperConst α β c φ *
            max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2)))) ∧
      robustMinimaxRiskRand μ hα.le F hF N ε ≤
        ENNReal.ofReal (minimaxUpperConst α β c φ *
          max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))) ∧
      robustMinimaxRiskDet μ hα.le F hF N ε ≤
        ENNReal.ofReal (minimaxUpperConst α β c φ *
          max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))) := by
  intro C J_bar
  have hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C := by dsimp [C]; linarith
  have h4C : 4 * (C + 1) = c := by dsimp [C]; ring
  obtain ⟨T, hrisk, hrand, hdet⟩ := multistage_sieve_upper_bound_tree_uncond hα hαβ hC
    hφ1 hφ32 hε0 hε1 hF hf₀ hstar N hN
  revert T hrisk hrand hdet; rw [h4C]; intro T hrisk hrand hdet
  set d := l2Diam μ F
  set τ_star := tauStar μ F N c
  set τ_Jb := sieveRateThreshold μ F α β C φ J_bar
  set target := max (min (τ_star ^ 2) (d ^ 2)) (min ε (d ^ 2))
  have hbound : sieveUpperBoundConst α β C φ * min (max (τ_Jb ^ 2) ε) (d ^ 2) ≤
      minimaxUpperConst α β c φ * target := by
    set K := max 16 ((8 * max 1 (2 * Real.sqrt (corruptRate α β C φ) / c)) ^ 2)
    have hK16 : 16 ≤ K := le_max_left _ _
    have hK1 : 1 ≤ K := by linarith
    have hs_pos : 0 < sieveUpperBoundConst α β C φ := sieveUpperBoundConst_pos hα hαβ hC hφ32
    have hmin_eq : min (max (τ_Jb ^ 2) ε) (d ^ 2) = max (min (τ_Jb ^ 2) (d ^ 2)) (min ε (d ^ 2)) :=
      min_max_distrib_right _ _ _
    have hK_target : min (max (τ_Jb ^ 2) ε) (d ^ 2) ≤ K * target := by
      rcases eq_or_lt_of_le (l2Diam_nonneg μ F) with hd0 | hd_pos
      · have : d ^ 2 = 0 := by dsimp [d]; rw [← hd0, zero_pow two_ne_zero]
        have h1 : min (max (τ_Jb ^ 2) ε) (d ^ 2) ≤ 0 := (min_le_right _ _).trans_eq this
        have h2 : 0 ≤ target := le_max_of_le_left (le_min (sq_nonneg _) (sq_nonneg _))
        exact h1.trans (mul_nonneg (by positivity) h2)
      have hc0 : 0 < c := by linarith
      have hc2 : 2 < c := by linarith
      have hτ_pos : 0 < τ_star := tauStar_pos_of_l2Diam_pos hα.le hF hf₀ hstar hN hc2 hd_pos
      by_cases hbig : 4 * Real.log 2 < (N : ℝ) * τ_star ^ 2
      · set M₀ := max 1 (2 * Real.sqrt (corruptRate α β C φ) / c)
        set τ_tilde := 4 * M₀ * τ_star
        have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
        have hM₀_pos : 0 < M₀ := by linarith
        have hrate_pos : 0 < corruptRate α β C φ := corruptRate_pos hα hαβ hC hφ32
        have hsqrt_pos : 0 < Real.sqrt (corruptRate α β C φ) := Real.sqrt_pos.mpr hrate_pos
        have hr_ge : 2 * τ_star ≤ τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ) := by
          have hM₀_ge2 : 2 * Real.sqrt (corruptRate α β C φ) / c ≤ M₀ := le_max_right _ _
          have hfac : 1 ≤ M₀ * (c / (2 * Real.sqrt (corruptRate α β C φ))) := by
            have hnn : 0 ≤ c / (2 * Real.sqrt (corruptRate α β C φ)) := by positivity
            have := mul_le_mul_of_nonneg_right hM₀_ge2 hnn
            rwa [show 2 * Real.sqrt (corruptRate α β C φ) / c *
                (c / (2 * Real.sqrt (corruptRate α β C φ))) = 1 by
              field_simp [hc0.ne', hsqrt_pos.ne']] at this
          have h2C : 2 * (C + 1) = c / 2 := by dsimp [C]; ring
          have hr_eq : τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ) =
              4 * (M₀ * (c / (2 * Real.sqrt (corruptRate α β C φ)))) * τ_star := by
            rw [h2C]; dsimp [τ_tilde]; ring
          rw [hr_eq]; nlinarith
        have hpack : localPackingNumber μ F
            (τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ)) c ≤
            localPackingNumber μ F (2 * τ_star) c :=
          localPackingNumber_anti_tau hα.le hF hf₀ hstar (by linarith) hr_ge hc0
        have hent_le := monotone_enatLog hpack
        rw [← localMetricEntropy_def, ← localMetricEntropy_def] at hent_le
        have hent_lt := localMetricEntropy_lt_of_gt_tauStar hα.le hF ⟨f₀, hf₀⟩ hN hc0
          (by linarith : τ_star < 2 * τ_star)
        have h4ent_lt : 4 * localMetricEntropy μ F
            (τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ)) c <
            (((N : ℝ) * τ_tilde ^ 2 : ℝ) : EReal) := by
          have h4τ : (4 * τ_star) ^ 2 ≤ τ_tilde ^ 2 := by
            dsimp [τ_tilde]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
          have hN4 : (N : ℝ) * (4 * τ_star) ^ 2 ≤ (N : ℝ) * τ_tilde ^ 2 :=
            mul_le_mul_of_nonneg_left h4τ (Nat.cast_nonneg _)
          cases hr : localMetricEntropy μ F
              (τ_tilde * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ)) c with
          | bot => rw [EReal.mul_bot_of_pos (by norm_num)]; exact EReal.bot_lt_coe _
          | top => exact absurd ((hr ▸ hent_le).trans_lt hent_lt) (not_lt_of_ge le_top)
          | coe r =>
            cases hs : localMetricEntropy μ F (2 * τ_star) c with
            | bot =>
              have hbot := hent_le
              rw [hr, hs] at hbot
              exact absurd hbot (by simp)
            | top => rw [hs] at hent_lt; exact absurd hent_lt (not_lt_of_ge le_top)
            | coe s =>
              have hrs : r ≤ s := EReal.coe_le_coe_iff.mp (by simpa [hr, hs] using hent_le)
              have hs_lt : s < (N : ℝ) * (2 * τ_star) ^ 2 :=
                EReal.coe_lt_coe_iff.mp (by simpa [hs] using hent_lt)
              rw [show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_mul,
                EReal.coe_lt_coe_iff]
              have h4eq : (N : ℝ) * (4 * τ_star) ^ 2 = 4 * ((N : ℝ) * (2 * τ_star) ^ 2) := by
                ring
              linarith
        have hlog_lt : ((Real.log 2 : ℝ) : EReal) < (((N : ℝ) * τ_tilde ^ 2 : ℝ) : EReal) := by
          rw [EReal.coe_lt_coe_iff]
          have h1 : Real.log 2 < 4 * Real.log 2 := by
            linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
          have h4τ : (4 * τ_star) ^ 2 ≤ τ_tilde ^ 2 := by
            dsimp [τ_tilde]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
          have hN4 : (N : ℝ) * τ_star ^ 2 ≤ (N : ℝ) * τ_tilde ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg τ_star]) (Nat.cast_nonneg _)
          linarith
        have hτ_tilde_pos : 0 < τ_tilde := by dsimp [τ_tilde]; positivity
        have hJb_le := sieveRateThreshold_stopLevel_le_two_mul_of_cond hα hαβ hF hf₀ hstar
          hC hφ32 hc0 hd_pos hτ_tilde_pos (max_lt h4ent_lt hlog_lt)
        have hτJb_sq : τ_Jb ^ 2 ≤ K * τ_star ^ 2 := by
          have hle1 : τ_Jb ≤ (8 * M₀) * τ_star := by
            have h2τ : 2 * τ_tilde = (8 * M₀) * τ_star := by dsimp [τ_tilde]; ring
            dsimp [τ_Jb, J_bar]; linarith
          have hsq := pow_le_pow_left₀ (sieveRateThreshold_nonneg μ F (by linarith) J_bar) hle1 2
          have hK_ge : (8 * M₀) ^ 2 ≤ K := le_max_right _ _
          calc τ_Jb ^ 2 ≤ ((8 * M₀) * τ_star) ^ 2 := hsq
            _ = (8 * M₀) ^ 2 * τ_star ^ 2 := by ring
            _ ≤ K * τ_star ^ 2 := mul_le_mul_of_nonneg_right hK_ge (sq_nonneg _)
        rw [hmin_eq]
        refine max_le ?_ ?_
        · refine (min_le_min_right (d ^ 2) hτJb_sq).trans ?_
          have hmin_le : min (K * τ_star ^ 2) (d ^ 2) ≤ K * min (τ_star ^ 2) (d ^ 2) := by
            rcases le_total (τ_star ^ 2) (d ^ 2) with h | h
            · rw [min_eq_left h]; exact min_le_left _ _
            · rw [min_eq_right h]
              exact (min_le_right _ _).trans (le_mul_of_one_le_left (sq_nonneg _) hK1)
          exact hmin_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        · refine (le_mul_of_one_le_left (le_min hε0 (sq_nonneg _)) hK1).trans ?_
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      · push Not at hbig
        have hd_le := l2Diam_le_four_mul_tauStar hα.le hF hf₀ hstar hN hc_13 hbig
        have hd_sq : d ^ 2 ≤ 16 * τ_star ^ 2 := by
          have := pow_le_pow_left₀ hd_pos.le hd_le 2
          linarith
        have hmin_d : d ^ 2 ≤ 16 * min (τ_star ^ 2) (d ^ 2) := by
          rcases le_total (τ_star ^ 2) (d ^ 2) with h | h
          · rw [min_eq_left h]; exact hd_sq
          · rw [min_eq_right h]; nlinarith [sq_nonneg d]
        exact (min_le_right _ _).trans (hmin_d.trans ((mul_le_mul_of_nonneg_right hK16
          (le_min (sq_nonneg _) (sq_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))))
    have hmul := mul_le_mul_of_nonneg_left hK_target hs_pos.le
    simpa [minimaxUpperConst_def, C, K, mul_assoc] using hmul
  refine ⟨T, fun f κ_c hκc ↦ (hrisk f κ_c hκc).trans (ENNReal.ofReal_le_ofReal hbound),
    hrand.trans (ENNReal.ofReal_le_ofReal hbound), hdet.trans (ENNReal.ofReal_le_ofReal hbound)⟩

/-- Unconditional local-entropy minimax lower bound covering both `N * τ*^2 > 4 log 2` and
`N * τ*^2 ≤ 4 log 2` (`Cases 1 & 2`, `main.tex:1148-1156, 1185-1188`). -/
theorem robust_minimax_rate_local_lower {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c ε : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hc_exp : 2 * Real.exp (128 * Real.log 2 / α + 2 * Real.log 2) < c) (hc_13 : 131072 < c)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal (minimaxLocalLowerConst α c * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) ≤
        uncorruptedMinimaxRisk μ hα.le F hF N ∧
      ENNReal.ofReal (minimaxLocalLowerConst α c * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) ≤
        robustMinimaxRiskDet μ hα.le F hF N ε ∧
      ENNReal.ofReal (minimaxLocalLowerConst α c * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) ≤
        robustMinimaxRiskRand μ hα.le F hF N ε := by
  have hc0 : 0 < c := by linarith
  have hc2 : 2 < c := by linarith
  have hunc :
      ENNReal.ofReal (minimaxLocalLowerConst α c * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) ≤
        uncorruptedMinimaxRisk μ hα.le F hF N := by
    rcases eq_or_lt_of_le (l2Diam_nonneg μ F) with hd0 | hd_pos
    · rw [← hd0, zero_pow two_ne_zero]
      have : min (tauStar μ F N c ^ 2) (0 : ℝ) ≤ 0 := min_le_right _ _
      have h0 : minimaxLocalLowerConst α c * min (tauStar μ F N c ^ 2) (0 : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (minimaxLocalLowerConst_pos hα hc0).le this
      rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
    have hτ_pos : 0 < tauStar μ F N c :=
      tauStar_pos_of_l2Diam_pos hα.le hF hf₀ hstar hN hc2 hd_pos
    by_cases hbig : 4 * Real.log 2 < (N : ℝ) * tauStar μ F N c ^ 2
    · set M_scale : ℝ := max (8 / α) 8
      have hM_ge_8α : 8 / α ≤ M_scale := le_max_left _ _
      have hM_ge_8 : 8 ≤ M_scale := le_max_right _ _
      set δ_star : ℝ := tauStar μ F N c / Real.sqrt M_scale
      have hδ_pos : 0 < δ_star := div_pos hτ_pos (Real.sqrt_pos.mpr (by linarith))
      have hδ_sq : δ_star ^ 2 = tauStar μ F N c ^ 2 / M_scale := by
        dsimp [δ_star]; rw [div_pow, Real.sq_sqrt (by linarith)]
      have hδ_le_α : 2 * (N : ℝ) * δ_star ^ 2 / α ≤ (N : ℝ) * tauStar μ F N c ^ 2 / 4 := by
        rw [hδ_sq]
        have h1 : tauStar μ F N c ^ 2 / M_scale ≤ tauStar μ F N c ^ 2 / (8 / α) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hM_ge_8α
        have h2 : tauStar μ F N c ^ 2 / (8 / α) = α * tauStar μ F N c ^ 2 / 8 := by
          field_simp [hα.ne']
        have hnn_2N : 0 ≤ 2 * (N : ℝ) / α := by positivity
        have hmul := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hnn_2N
        have hsimp : 2 * (N : ℝ) / α * (α * tauStar μ F N c ^ 2 / 8) =
            (N : ℝ) * tauStar μ F N c ^ 2 / 4 := by field_simp [hα.ne']; ring
        linarith [show 2 * (N : ℝ) * (tauStar μ F N c ^ 2 / M_scale) / α =
          2 * (N : ℝ) / α * (tauStar μ F N c ^ 2 / M_scale) by ring]
      have hlhs_lt : 2 * (N : ℝ) * δ_star ^ 2 / α + 2 * Real.log 2 <
          (3 / 4 : ℝ) * (N : ℝ) * tauStar μ F N c ^ 2 := by linarith
      set S := {τ : ℝ | 0 < τ ∧ ((N : ℝ) * τ ^ 2 : EReal) ≤ localMetricEntropy μ F τ c}
      have hSne : S.Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty] at hem
        have h0 : tauStar μ F N c = 0 := by
          rw [tauStar_def]; change sSup S = 0; rw [hem, Real.sSup_empty]
        linarith
      have hsqrt34 : Real.sqrt (3 / 4 : ℝ) < 1 := by
        rw [Real.sqrt_lt' one_pos]; norm_num
      obtain ⟨u, ⟨hu0, hu_ent⟩, hu_gt⟩ :=
        exists_lt_of_lt_csSup hSne (mul_lt_of_lt_one_left hτ_pos hsqrt34)
      have hu_gt' : Real.sqrt (3 / 4 : ℝ) * tauStar μ F N c < u := hu_gt
      have hδ_lt_u : δ_star < u := by
        have hδ_le_r8 : δ_star ≤ tauStar μ F N c / Real.sqrt 8 :=
          div_le_div_of_nonneg_left hτ_pos.le (Real.sqrt_pos.mpr (by norm_num))
            (Real.sqrt_le_sqrt hM_ge_8)
        have h18_lt : 1 / Real.sqrt 8 < Real.sqrt (3 / 4 : ℝ) := by
          have : (1 / Real.sqrt 8) ^ 2 < Real.sqrt (3 / 4 : ℝ) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
            norm_num
          exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) this
        have := mul_lt_mul_of_pos_right h18_lt hτ_pos
        rw [div_mul_eq_mul_div, one_mul] at this
        linarith
      have hent_u : (((2 * (N : ℝ) * δ_star ^ 2 / α + 2 * Real.log 2) : ℝ) : EReal) <
          localMetricEntropy μ F δ_star c := by
        have hanti := monotone_enatLog
          (localPackingNumber_anti_tau hα.le hF hf₀ hstar hδ_pos hδ_lt_u.le hc0)
        have hNu : (3 / 4 : ℝ) * (N : ℝ) * tauStar μ F N c ^ 2 < (N : ℝ) * u ^ 2 := by
          have hsq := pow_lt_pow_left₀ hu_gt' (by positivity) two_ne_zero
          rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
          have hNpos : (0 : ℝ) < N := by positivity
          nlinarith
        exact (EReal.coe_lt_coe_iff.mpr (hlhs_lt.trans hNu)).trans_le (hu_ent.trans hanti)
      have hlb := minimax_lower_bound_general hα hαβ hF hc0 hδ_pos N hent_u
      refine (ENNReal.ofReal_le_ofReal ?_).trans hlb
      have hmin_le : minimaxLocalLowerConst α c ≤ 1 / (8 * c ^ 2 * M_scale) := by
        rw [minimaxLocalLowerConst_def]; exact min_le_left _ _
      have hcoef : minimaxLocalLowerConst α c * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) ≤
          minimaxLocalLowerConst α c * tauStar μ F N c ^ 2 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (minimaxLocalLowerConst_pos hα hc0).le
      have hdiv : minimaxLocalLowerConst α c * tauStar μ F N c ^ 2 ≤ δ_star ^ 2 / (8 * c ^ 2) := by
        rw [hδ_sq, div_div, show tauStar μ F N c ^ 2 / (M_scale * (8 * c ^ 2)) =
            (1 / (8 * c ^ 2 * M_scale)) * tauStar μ F N c ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)
      exact hcoef.trans hdiv
    · push Not at hbig
      have hd_le := l2Diam_le_four_mul_tauStar hα.le hF hf₀ hstar hN hc_13 hbig
      set B₀ : ℝ := 128 * Real.log 2 / α + 2 * Real.log 2
      have hB₀_pos : 0 < B₀ := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      set M : ℕ := Nat.floor (Real.exp B₀) + 1
      have hM2 : 2 ≤ M := by
        have hfl1 : 1 ≤ Nat.floor (Real.exp B₀) :=
          Nat.le_floor (by simpa using Real.one_le_exp hB₀_pos.le)
        omega
      have hc_M : 2 * ((M : ℝ) - 1) < c := by
        have hfl : ((Nat.floor (Real.exp B₀) : ℕ) : ℝ) ≤ Real.exp B₀ := Nat.floor_le (by positivity)
        have hMeq : (M : ℝ) - 1 = (Nat.floor (Real.exp B₀) : ℝ) := by push_cast [M]; ring
        linarith
      have hlogM : B₀ < Real.log (M : ℝ) := by
        have hlt : Real.exp B₀ < (M : ℝ) := by push_cast [M]; exact Nat.lt_floor_add_one _
        calc B₀ = Real.log (Real.exp B₀) := (Real.log_exp B₀).symm
          _ < Real.log (M : ℝ) := Real.log_lt_log (Real.exp_pos B₀) hlt
      set r : ℝ := l2Diam μ F / 2
      have hr0 : 0 < r := half_pos hd_pos
      have hrd : r < l2Diam μ F := half_lt_self hd_pos
      have hpack : (M : ℕ∞) ≤ localPackingNumber μ F r c :=
        segment_localPackingNumber_ge hα.le hF hf₀ hstar hr0 hrd hM2 hc_M
      have hent_ge : ((B₀ : ℝ) : EReal) < localMetricEntropy μ F r c := by
        rw [localMetricEntropy_def]
        refine (EReal.coe_lt_coe_iff.mpr hlogM).trans_le ?_
        have hl := monotone_enatLog hpack
        rwa [enatLog_coe_pos (by omega)] at hl
      have hNd_le : 2 * (N : ℝ) * r ^ 2 / α + 2 * Real.log 2 ≤ B₀ := by
        have hd_sq : (N : ℝ) * l2Diam μ F ^ 2 ≤ 64 * Real.log 2 := by
          have h1 : l2Diam μ F ^ 2 ≤ 16 * tauStar μ F N c ^ 2 := by
            have := pow_le_pow_left₀ hd_pos.le hd_le 2; linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        have hdiv : 2 * (N : ℝ) * r ^ 2 / α = ((N : ℝ) * l2Diam μ F ^ 2) / (2 * α) := by
          dsimp [r]; ring
        have h1 : ((N : ℝ) * l2Diam μ F ^ 2) / (2 * α) ≤ 32 * Real.log 2 / α := by
          rw [div_le_div_iff₀ (by positivity) hα]
          nlinarith [hα]
        have h32_128 : 32 * Real.log 2 / α ≤ 128 * Real.log 2 / α := by
          have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          exact div_le_div_of_nonneg_right (by linarith) hα.le
        dsimp [B₀]; linarith
      have hent_u : (((2 * (N : ℝ) * r ^ 2 / α + 2 * Real.log 2) : ℝ) : EReal) <
          localMetricEntropy μ F r c :=
        (EReal.coe_le_coe_iff.mpr hNd_le).trans_lt hent_ge
      have hlb := minimax_lower_bound_general hα hαβ hF hc0 hr0 N hent_u
      refine (ENNReal.ofReal_le_ofReal ?_).trans hlb
      have hmin_le : minimaxLocalLowerConst α c ≤ 1 / (32 * c ^ 2) := by
        rw [minimaxLocalLowerConst_def]; exact min_le_right _ _
      have hcoef : minimaxLocalLowerConst α c * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) ≤
          minimaxLocalLowerConst α c * l2Diam μ F ^ 2 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (minimaxLocalLowerConst_pos hα hc0).le
      have hdiv : minimaxLocalLowerConst α c * l2Diam μ F ^ 2 ≤ r ^ 2 / (8 * c ^ 2) := by
        have hr_eq : r ^ 2 / (8 * c ^ 2) = (1 / (32 * c ^ 2)) * l2Diam μ F ^ 2 := by
          dsimp [r]; ring
        rw [hr_eq]
        exact mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)
      exact hcoef.trans hdiv
  have hdet := hunc.trans (uncorruptedMinimaxRisk_le_robustMinimaxRiskDet μ hα.le F hF N ε)
  have hrand := hdet.trans (robustMinimaxRiskDet_le_robustMinimaxRiskRand μ hα.le F hF N ε)
  exact ⟨hunc, hdet, hrand⟩

/-- **Theorem `Minimax Rate` (pruned-tree constructive form, `main.tex:591-596, 1133-1196`)**:
when `c > minimaxThresholdC α β k` and `IsConditionOptimal μ F N ε c₀ k` holds (`k > 7`,
`0 ≤ ε ≤ 1 / 3`), putting `C := c / 4 - 1`, there exists an explicit pruned-tree sieve estimator
achieving the minimax optimal squared-$L_2$ rate
`max (min (tauStar^2) (d^2)) (min ε (d^2))`, matching both `robustMinimaxRiskDet` and
`robustMinimaxRiskRand` up to explicit positive constants depending only on `(α, β, c, c₀, φ)`. -/
theorem robust_minimax_rate_tree {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c φ ε c₀ k : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hc : minimaxThresholdC α β k < c) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N)
    (hopt : IsConditionOptimal μ F N ε c₀ k) :
    let C := c / 4 - 1
    let J_bar := sieveStopLevel μ F α β C φ N c
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ∃ T : PrunedSieveTree μ F f₀ (2 * (C + 1)) J_bar,
      (∀ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)), IsRandCorrupt N ε κ_c →
        corruptedKernelRisk μ hα.le F hF N (sieveEstimatorKernel hα.le hF T N ε) κ_c f ≤
          ENNReal.ofReal (minimaxUpperConst α β c φ * rate)) ∧
      ENNReal.ofReal (minimaxLowerConst α c c₀ * rate) ≤ robustMinimaxRiskDet μ hα.le F hF N ε ∧
      robustMinimaxRiskDet μ hα.le F hF N ε ≤ ENNReal.ofReal (minimaxUpperConst α β c φ * rate) ∧
      ENNReal.ofReal (minimaxLowerConst α c c₀ * rate) ≤
        robustMinimaxRiskRand μ hα.le F hF N ε ∧
      robustMinimaxRiskRand μ hα.le F hF N ε ≤
        ENNReal.ofReal (minimaxUpperConst α β c φ * rate) := by
  intro C J_bar rate
  rw [minimaxThresholdC_def] at hc
  have hc_C : 8 + 4 * Real.sqrt (1 / (α * klLowerConst α β)) < c :=
    lt_of_le_of_lt (le_max_left _ _) hc
  have hc_k : 2 * Real.exp k < c :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hc
  have hc_exp : 2 * Real.exp (128 * Real.log 2 / α + 2 * Real.log 2) < c :=
    lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hc
  have hc_13 : 131072 < c :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hc
  have hc0 : 0 < c := by linarith
  obtain ⟨T, hrisk, hrand_up, hdet_up⟩ := robust_minimax_rate_upper_tree hα hαβ hc_C hc_13
    hφ1 hφ32 hε0 hε1 hF hf₀ hstar N hN
  obtain ⟨_, hdet_loc, hrand_loc⟩ := robust_minimax_rate_local_lower (ε := ε) hα hαβ.le
    hc_exp hc_13 hF hf₀ hstar hN
  have hdet_lo : ENNReal.ofReal (minimaxLowerConst α c c₀ * rate) ≤
      robustMinimaxRiskDet μ hα.le F hF N ε := by
    by_cases hεk : k / (N : ℝ) ≤ ε
    · have hcorr := corruption_lower_bound_of_conditionOptimal_det hα.le hαβ.le hF hf₀ hstar
        hN hopt hεk hε1
      have hloc_le : ENNReal.ofReal (minimaxLowerConst α c c₀ *
          min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) ≤ robustMinimaxRiskDet μ hα.le F hF N ε := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans hdet_loc
        have h1 : minimaxLowerConst α c c₀ ≤ minimaxLocalLowerConst α c := by
          rw [minimaxLowerConst_def]
          exact (min_le_left _ _).trans (div_le_self (minimaxLocalLowerConst_pos hα hc0).le
            (by norm_num))
        exact mul_le_mul_of_nonneg_right h1 (le_min (sq_nonneg _) (sq_nonneg _))
      have hcorr_le : ENNReal.ofReal (minimaxLowerConst α c c₀ *
          min ε (l2Diam μ F ^ 2)) ≤ robustMinimaxRiskDet μ hα.le F hF N ε := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans hcorr
        have h1 : minimaxLowerConst α c c₀ ≤ corruptLowerConst * min c₀ 1 := by
          rw [minimaxLowerConst_def]; exact min_le_right _ _
        exact mul_le_mul_of_nonneg_right h1 (le_min hε0 (sq_nonneg _))
      rcases le_total (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2)) with
        hle | hle
      · simpa [rate, max_eq_right hle] using hcorr_le
      · simpa [rate, max_eq_left hle] using hloc_le
    · push Not at hεk
      have hsmall := minimax_rate_small_epsilon_lemma hα.le hF hf₀ hstar hN
        (by linarith [hopt.1]) hc_k hεk
      refine (ENNReal.ofReal_le_ofReal ?_).trans hdet_loc
      have h1 : minimaxLowerConst α c c₀ ≤ minimaxLocalLowerConst α c / 9 := by
        rw [minimaxLowerConst_def]; exact min_le_left _ _
      have hnn : 0 ≤ rate := le_max_of_le_left (le_min (sq_nonneg _) (sq_nonneg _))
      calc minimaxLowerConst α c c₀ * rate
          ≤ (minimaxLocalLowerConst α c / 9) * rate := mul_le_mul_of_nonneg_right h1 hnn
        _ ≤ (minimaxLocalLowerConst α c / 9) *
              (9 * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) :=
            mul_le_mul_of_nonneg_left hsmall.2
              (div_nonneg (minimaxLocalLowerConst_pos hα hc0).le (by norm_num))
        _ = minimaxLocalLowerConst α c * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) := by ring
  exact ⟨T, hrisk, hdet_lo, hdet_up,
    hdet_lo.trans (robustMinimaxRiskDet_le_robustMinimaxRiskRand μ hα.le F hF N ε), hrand_up⟩

/-- **Theorem `Minimax Rate` (`main.tex:591-596`)**: canonical minimax rate sandwich with fixed
excess margin `φ = 5 / 4` (`C_lo * rate ≤ robustMinimaxRiskDet ≤ robustMinimaxRiskRand ≤ C_up * r`
with `r = rate`). -/
theorem robust_minimax_rate {μ : Measure B} [IsProbabilityMeasure μ] [MeasurableSingletonClass B]
    {α β c ε c₀ k : ℝ} (hα : 0 < α) (hαβ : α < β) (hc : minimaxThresholdC α β k < c)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N)
    (hopt : IsConditionOptimal μ F N ε c₀ k) :
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ENNReal.ofReal (minimaxLowerConst α c c₀ * rate) ≤ robustMinimaxRiskDet μ hα.le F hF N ε ∧
      robustMinimaxRiskDet μ hα.le F hF N ε ≤ robustMinimaxRiskRand μ hα.le F hF N ε ∧
      robustMinimaxRiskRand μ hα.le F hF N ε ≤
        ENNReal.ofReal (minimaxUpperConst α β c (5 / 4) * rate) := by
  obtain ⟨_, _, hdet_lo, _, hrand_lo, hrand_up⟩ := robust_minimax_rate_tree (φ := 5 / 4) hα hαβ hc
    (by norm_num) (by norm_num) hε0 hε1 hF hf₀ hstar N hN hopt
  exact ⟨hdet_lo, robustMinimaxRiskDet_le_robustMinimaxRiskRand μ hα.le F hF N ε, hrand_up⟩

/-- Standing non-vacuity witness for `robust_minimax_rate` on `unitIntervalProbMeasure`
(`N = 32`, `ε = 1 / 4`, monotone densities in `[1 / 2, 3 / 2]`): every hypothesis holds jointly
and the minimax rate is strictly positive (`0 < rate` and `0 < C_lo ≤ C_up`). -/
theorem minimax_rate_nonvacuity :
    let F : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
      {f | f ∈ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) ∧ Monotone f}
    let hF : F ⊆ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) := fun _ hf ↦ hf.1
    let c : ℝ := minimaxThresholdC (1 / 2) (3 / 2) 8 + 1
    let rate := max (min (tauStar unitIntervalProbMeasure F 32 c ^ 2)
      (l2Diam unitIntervalProbMeasure F ^ 2))
      (min (1 / 4 : ℝ) (l2Diam unitIntervalProbMeasure F ^ 2))
    0 < minimaxLowerConst (1 / 2) c (1 / 4) ∧
      0 < minimaxUpperConst (1 / 2) (3 / 2) c (5 / 4) ∧
      0 < rate ∧
      ENNReal.ofReal (minimaxLowerConst (1 / 2) c (1 / 4) * rate) ≤
        robustMinimaxRiskDet unitIntervalProbMeasure (by norm_num) F hF 32 (1 / 4) ∧
      robustMinimaxRiskRand unitIntervalProbMeasure (by norm_num) F hF 32 (1 / 4) ≤
        ENNReal.ofReal (minimaxUpperConst (1 / 2) (3 / 2) c (5 / 4) * rate) := by
  intro F hF c rate
  obtain ⟨hstar, _, hopt⟩ := isConditionOptimal_piecewiseOptimal (N := 32) (by omega)
    (ε := 1 / 4) (by norm_num) (by norm_num)
  have h1mem : (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) ∈ F := by
    refine ⟨⟨measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩, monotone_const⟩
    simp [probReal_univ]
  have hc : minimaxThresholdC (1 / 2) (3 / 2) 8 < c := by dsimp [c]; linarith
  have hc_unfold := hc
  rw [minimaxThresholdC_def] at hc_unfold
  have hc_C : 8 + 4 * Real.sqrt (1 / ((1 / 2 : ℝ) * klLowerConst (1 / 2) (3 / 2))) < c :=
    lt_of_le_of_lt (le_max_left _ _) hc_unfold
  have hc0 : 0 < c := by
    have := Real.sqrt_nonneg (1 / ((1 / 2 : ℝ) * klLowerConst (1 / 2) (3 / 2)))
    linarith
  have hd_sq_pos : 0 < l2Diam unitIntervalProbMeasure F ^ 2 := by
    have hxi_ge : (1 / 16 : ℝ) ≤ xiEpsilon unitIntervalProbMeasure F 32 (1 / 4) := by
      rw [show (1 / 16 : ℝ) = (1 / 4) * (1 / 4) by norm_num]
      simpa [F, ambientDensityClass_def] using hopt.2.2 (by norm_num : (8 : ℝ) / (32 : ℕ) ≤ 1 / 4)
    have hxi_le := xiEpsilon_le_l2Diam_sq hF 32 (1 / 4)
    linarith
  have hrate_pos : 0 < rate :=
    lt_of_lt_of_le (lt_min (by norm_num) hd_sq_pos) (le_max_right _ _)
  obtain ⟨hdet_lo, _, hrand_up⟩ := robust_minimax_rate (μ := unitIntervalProbMeasure)
    (α := 1 / 2) (β := 3 / 2) (c := c) (ε := 1 / 4) (c₀ := 1 / 4) (k := 8)
    (by norm_num) (by norm_num) hc (by norm_num) (by norm_num) hF h1mem hstar 32 (by omega) hopt
  exact ⟨minimaxLowerConst_pos (by norm_num) hc0 (by norm_num),
    minimaxUpperConst_pos (by norm_num) (by norm_num) hc_C (by norm_num),
    hrate_pos, hdet_lo, hrand_up⟩

end MinimaxRate

end Papers.arxiv_2501_10025
