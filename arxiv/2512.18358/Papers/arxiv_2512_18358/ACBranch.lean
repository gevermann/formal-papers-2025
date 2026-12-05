module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau and Hansol Park,
   "Ground states and phase transitions for an aggregation model with fast diffusion on sphere",
   arXiv:2512.18358 (v1), https://arxiv.org/abs/2512.18358v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18358.HMonotonicity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Value Ordering and the AC Equilibrium Branch `(η_κ, s_κ, ρ_κ)`

Formalization of Section 3.1 Cases i–iii and Proposition 3.1(a) of `arXiv:2512.18358v1`:
ordering of `κ₁` and `κ₂`, existence and uniqueness of `η_κ > 1` solving `H(η_κ) = κ⁻¹`,
the AC equilibrium branch `(η_κ, s_κ, λ_κ, ρ_κ)`, strict monotonicity, implicit derivative
`\eqref{eqn:detakdk}`, Euler–Lagrange and probability-density properties, and boundary limits.

## Main declarations

* `Papers.arxiv_2512_18358.kappa1_lt_kappa2`, `kappa2_lt_kappa1`: ordering of `κ₁` and `κ₂`.
* `Papers.arxiv_2512_18358.existsUnique_HFun_eq_inv_case_i`,
  `existsUnique_HFun_eq_inv_case_ii`, `existsUnique_HFun_eq_inv_case_iii`: unique AC branch.
* `Papers.arxiv_2512_18358.etaKappa`, `sKappa`, `lambdaKappa`, `eqDensityKappa`:
  branch parameters and equilibrium density `ρ_κ`.
* `Papers.arxiv_2512_18358.hasDerivAt_etaKappa_case_i`, `hasDerivAt_etaKappa_case_ii`,
  `hasDerivAt_etaKappa_case_iii`: implicit derivative `\eqref{eqn:detakdk}`.
* `Papers.arxiv_2512_18358.isSphereProbDensity_eqDensityKappa`,
  `densityBarycenter_eqDensityKappa`, `eqDensityKappa_eulerLagrange`, `eqDensityKappa_pos`:
  equilibrium properties of `ρ_κ`.

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  Section 3.1 Cases i–iii, `\label{prop:bif}` part a), and `\label{eqn:detakdk}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18358

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation3 "E(" d ")" => EuclideanSpace ℝ (Fin (d + 1))
local notation3 "S(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

private lemma A_neg_of_gt {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m)
    (hm₂ : m < 1) : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h2 : (1 - m) * ((d : ℝ) - 1) < 2 := (lt_div_iff₀ hd1).mp (by linarith)
  have h3 : 1 / (m - 1) < -(((d : ℝ) - 1) / 2) := by
    rw [div_lt_iff_of_neg (by linarith)]
    linarith
  linarith

private lemma A_pos_of_lt {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    0 < 1 / (m - 1) + ((d : ℝ) - 1) / 2 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h2 : 2 < (1 - m) * ((d : ℝ) - 1) := (div_lt_iff₀ hd1).mp (by linarith)
  have h3 : -(((d : ℝ) - 1) / 2) < 1 / (m - 1) := by
    rw [lt_div_iff_of_neg (by linarith [div_pos two_pos hd1])]
    linarith
  linarith

private lemma sub_two_div_pred_nonneg {d : ℕ} (hd : 3 ≤ d) : 0 ≤ 1 - 2 / ((d : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  linarith [(div_le_one (by linarith)).mpr h]

private lemma sub_two_div_pred_lt_sub_two_div {d : ℕ} (hd : 2 ≤ d) :
    1 - 2 / ((d : ℝ) - 1) < 1 - 2 / (d : ℝ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have : 2 / (d : ℝ) < 2 / ((d : ℝ) - 1) := by gcongr; linarith
  linarith

/-! ### Critical value comparisons and unique AC equilibrium branch (Section 3.1, Prop 3.1a) -/

/-- In Case ii (`d ≥ 3`, `1 - 2 / (d - 1) < m < 1 - 2 / d`), `κ₁ < κ₂`. -/
theorem kappa1_lt_kappa2 {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    kappa1 d m < kappa2 d m := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ : 0 < m := lt_of_le_of_lt (sub_two_div_pred_nonneg hd) hm₁
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  have hmono := HFun_strictMonoOn_Ici hd hm₁ hm₂
  have h12 := hmono (mem_Ici.mpr le_rfl) (by norm_num : (2 : ℝ) ∈ Ici 1) (by norm_num)
  have h2le : HFun d m 2 ≤ (kappa1 d m)⁻¹ :=
    ge_of_tendsto (tendsto_HFun_atTop hd1 hm₀ hm_lt1) (by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with η hη
      exact (hmono (by norm_num : (2 : ℝ) ∈ Ici 1) (by linarith : (1 : ℝ) ≤ η) hη).le)
  have hinv := inv_strictAnti₀ (HFun_one_pos hd1 hm₀ hm₂) (lt_of_lt_of_le h12 h2le)
  rwa [inv_inv, ← kappa2_def] at hinv

/-- In Case iii (`d ≥ 4`, `0 < m < 1 - 2 / (d - 1)`), `κ₂ < κ₁`. -/
theorem kappa2_lt_kappa1 {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : kappa2 d m < kappa1 d m := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ : m < 1 - 2 / (d : ℝ) := lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega))
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  have hanti := HFun_strictAntiOn_Ici (by omega) hm₀ hm
  have h12 := hanti (mem_Ici.mpr le_rfl) (by norm_num : (2 : ℝ) ∈ Ici 1) (by norm_num)
  have hle2 : (kappa1 d m)⁻¹ ≤ HFun d m 2 :=
    le_of_tendsto (tendsto_HFun_atTop hd1 hm₀ hm_lt1) (by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with η hη
      exact (hanti (by norm_num : (2 : ℝ) ∈ Ici 1) (by linarith : (1 : ℝ) ≤ η) hη).le)
  have hinv := inv_strictAnti₀ (inv_pos.mpr (kappa1_pos d hm₀)) (lt_of_le_of_lt hle2 h12)
  rwa [inv_inv, ← kappa2_def] at hinv

private lemma existsUnique_strictMono_Ioi {f : ℝ → ℝ} {L₀ L₁ y : ℝ}
    (hmono : StrictMonoOn f (Ioi 1)) (hcont : ContinuousOn f (Ioi 1))
    (hlim0 : Tendsto f (𝓝[>] 1) (𝓝 L₀)) (hlim1 : Tendsto f atTop (𝓝 L₁))
    (hy0 : L₀ < y) (hy1 : y < L₁) : ∃! η, 1 < η ∧ f η = y := by
  obtain ⟨a, ha1, hfa⟩ : ∃ a > 1, f a < y :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hlim0.eventually (gt_mem_nhds hy0))).exists
  obtain ⟨b, hab, hfb⟩ : ∃ b > a, y < f b :=
    ((eventually_gt_atTop a).and (hlim1.eventually (lt_mem_nhds hy1))).exists
  have hsub : Icc a b ⊆ Ioi 1 := fun _ hx ↦ lt_of_lt_of_le ha1 hx.1
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc hab.le (hcont.mono hsub) ⟨hfa.le, hfb.le⟩
  exact ⟨η, ⟨hsub hη_mem, hη_eq⟩, fun η' ⟨hη'1, hη'eq⟩ ↦
    hmono.injOn hη'1 (hsub hη_mem) (hη'eq.trans hη_eq.symm)⟩

private lemma existsUnique_strictAnti_Ioi {f : ℝ → ℝ} {L₀ L₁ y : ℝ}
    (hanti : StrictAntiOn f (Ioi 1)) (hcont : ContinuousOn f (Ioi 1))
    (hlim0 : Tendsto f (𝓝[>] 1) (𝓝 L₀)) (hlim1 : Tendsto f atTop (𝓝 L₁))
    (hy1 : L₁ < y) (hy0 : y < L₀) : ∃! η, 1 < η ∧ f η = y := by
  obtain ⟨η, ⟨hη1, hηeq⟩, huniq⟩ := existsUnique_strictMono_Ioi (f := fun x ↦ -f x)
    (fun _ ha _ hb hab ↦ neg_lt_neg (hanti ha hb hab)) hcont.neg hlim0.neg hlim1.neg
    (neg_lt_neg hy0) (neg_lt_neg hy1)
  exact ⟨η, ⟨hη1, neg_inj.mp hηeq⟩, fun η' ⟨hη'1, hη'eq⟩ ↦ huniq η' ⟨hη'1, by rw [hη'eq]⟩⟩

private lemma A_neg_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm_gt : 1 - 2 / (d : ℝ) < m)
    (hm₁ : m < 1) : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0 := by
  by_cases hd1 : d = 1
  · subst hd1; simp only [Nat.cast_one, sub_self, zero_div, add_zero]
    exact div_neg_of_pos_of_neg one_pos (by linarith)
  · have hd2 : 2 ≤ d := by omega
    exact A_neg_of_gt hd2 (lt_trans (sub_two_div_pred_lt_sub_two_div hd2) hm_gt) hm₁

/-- Existence and uniqueness of `η_κ > 1` solving `H(η) = κ⁻¹` in Case i
(`1 - 2 / d < m < 1`, `κ > κ₁`). -/
theorem existsUnique_HFun_eq_inv_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ) :
    ∃! η, 1 < η ∧ HFun d m η = κ⁻¹ :=
  existsUnique_strictMono_Ioi (HFun_strictMonoOn_Ioi hd hm₀ hm₁ (A_neg_case_i hd hm_gt hm₁))
    (fun _ hη ↦ (hasDerivAt_HFun d hm₀ hm₁ hη).differentiableAt.continuousAt.continuousWithinAt)
    (tendsto_HFun_nhdsGT_one_zero hd hm₀ hm₁ hm_gt.le) (tendsto_HFun_atTop hd hm₀ hm₁)
    (inv_pos.mpr ((kappa1_pos d hm₀).trans hκ)) (inv_strictAnti₀ (kappa1_pos d hm₀) hκ)

/-- Existence and uniqueness of `η_κ > 1` solving `H(η) = κ⁻¹` in Case ii
(`d ≥ 3`, `1 - 2 / (d - 1) < m < 1 - 2 / d`, `κ₁ < κ < κ₂`). -/
theorem existsUnique_HFun_eq_inv_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) : ∃! η, 1 < η ∧ HFun d m η = κ⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ : 0 < m := lt_of_le_of_lt (sub_two_div_pred_nonneg hd) hm₁
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  have hy0 : HFun d m 1 < κ⁻¹ := by
    have hinv := inv_strictAnti₀ ((kappa1_pos d hm₀).trans hκ₁) hκ₂
    rwa [kappa2_def, inv_inv] at hinv
  exact existsUnique_strictMono_Ioi
    (HFun_strictMonoOn_Ioi hd1 hm₀ hm_lt1 (A_neg_of_gt (by omega) hm₁ hm_lt1))
    (fun _ hη ↦ (hasDerivAt_HFun d hm₀ hm_lt1 hη).differentiableAt.continuousAt.continuousWithinAt)
    (((continuousOn_HFun_Ici hd1 hm₂).continuousWithinAt (mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 1 Ioi_subset_Ici_self))
    (tendsto_HFun_atTop hd1 hm₀ hm_lt1) hy0 (inv_strictAnti₀ (kappa1_pos d hm₀) hκ₁)

/-- Existence and uniqueness of `η_κ > 1` solving `H(η) = κ⁻¹` in Case iii
(`d ≥ 4`, `0 < m < 1 - 2 / (d - 1)`, `κ₂ < κ < κ₁`). -/
theorem existsUnique_HFun_eq_inv_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ) (hκ₁ : κ < kappa1 d m) :
    ∃! η, 1 < η ∧ HFun d m η = κ⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ : m < 1 - 2 / (d : ℝ) := lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega))
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  have hy0 : κ⁻¹ < HFun d m 1 := by
    have hinv := inv_strictAnti₀ (kappa2_pos hd1 hm₀ hm₂) hκ₂; rwa [kappa2_def, inv_inv] at hinv
  exact existsUnique_strictAnti_Ioi (HFun_strictAntiOn_Ioi (by omega) hm₀ hm)
    (fun _ hη ↦ (hasDerivAt_HFun d hm₀ hm_lt1 hη).differentiableAt.continuousAt.continuousWithinAt)
    (((continuousOn_HFun_Ici hd1 hm₂).continuousWithinAt (mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 1 Ioi_subset_Ici_self))
    (tendsto_HFun_atTop hd1 hm₀ hm_lt1)
    (inv_strictAnti₀ ((kappa2_pos hd1 hm₀ hm₂).trans hκ₂) hκ₁) hy0

/-- Unique parameter `η_κ > 1` solving `H(η) = κ⁻¹` (Section 3.1). -/
def etaKappa (d : ℕ) (m κ : ℝ) : ℝ :=
  Classical.epsilon fun η ↦ 1 < η ∧ HFun d m η = κ⁻¹
theorem etaKappa_def (d : ℕ) (m κ : ℝ) :
    etaKappa d m κ = Classical.epsilon fun η ↦ 1 < η ∧ HFun d m η = κ⁻¹ := by rfl

/-- Center-of-mass magnitude `s_κ = s(η_κ)` along the AC equilibrium branch. -/
def sKappa (d : ℕ) (m κ : ℝ) : ℝ := sFun d m (etaKappa d m κ)
theorem sKappa_def (d : ℕ) (m κ : ℝ) : sKappa d m κ = sFun d m (etaKappa d m κ) := by rfl

/-- Lagrange multiplier `λ_κ = -κ s_κ η_κ` along the AC equilibrium branch. -/
def lambdaKappa (d : ℕ) (m κ : ℝ) : ℝ := -(κ * sKappa d m κ * etaKappa d m κ)
theorem lambdaKappa_def (d : ℕ) (m κ : ℝ) :
    lambdaKappa d m κ = -(κ * sKappa d m κ * etaKappa d m κ) := by rfl

/-- Fully supported AC equilibrium density `ρ_κ` centered at `x₀ ∈ S^d`. -/
def eqDensityKappa (d : ℕ) (m κ : ℝ) (x₀ x : S(d)) : ℝ :=
  acEqDensity d m κ (sKappa d m κ) (lambdaKappa d m κ) x₀ x
theorem eqDensityKappa_def (d : ℕ) (m κ : ℝ) (x₀ x : S(d)) :
    eqDensityKappa d m κ x₀ x = acEqDensity d m κ (sKappa d m κ) (lambdaKappa d m κ) x₀ x := by
  rfl

private lemma etaKappa_spec {d : ℕ} {m κ : ℝ} (h : ∃! η, 1 < η ∧ HFun d m η = κ⁻¹) :
    1 < etaKappa d m κ ∧ HFun d m (etaKappa d m κ) = κ⁻¹ := by
  rw [etaKappa_def]; exact Classical.epsilon_spec h.exists

/-- `1 < η_κ` in Case i. -/
theorem one_lt_etaKappa_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ) : 1 < etaKappa d m κ :=
  (etaKappa_spec (existsUnique_HFun_eq_inv_case_i hd hm₀ hm_gt hm₁ hκ)).1

/-- `H(η_κ) = κ⁻¹` in Case i. -/
theorem HFun_etaKappa_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ) :
    HFun d m (etaKappa d m κ) = κ⁻¹ :=
  (etaKappa_spec (existsUnique_HFun_eq_inv_case_i hd hm₀ hm_gt hm₁ hκ)).2

/-- Uniqueness characterization of `η_κ` in Case i. -/
theorem etaKappa_eq_of_HFun_eq_case_i {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ)
    (hη : 1 < η) (hH : HFun d m η = κ⁻¹) : etaKappa d m κ = η :=
  have h := existsUnique_HFun_eq_inv_case_i hd hm₀ hm_gt hm₁ hκ
  h.unique (etaKappa_spec h) ⟨hη, hH⟩

/-- `1 < η_κ` in Case ii. -/
theorem one_lt_etaKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) : 1 < etaKappa d m κ :=
  (etaKappa_spec (existsUnique_HFun_eq_inv_case_ii hd hm₁ hm₂ hκ₁ hκ₂)).1

/-- `H(η_κ) = κ⁻¹` in Case ii. -/
theorem HFun_etaKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) : HFun d m (etaKappa d m κ) = κ⁻¹ :=
  (etaKappa_spec (existsUnique_HFun_eq_inv_case_ii hd hm₁ hm₂ hκ₁ hκ₂)).2

/-- Uniqueness characterization of `η_κ` in Case ii. -/
theorem etaKappa_eq_of_HFun_eq_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ η : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) (hη : 1 < η) (hH : HFun d m η = κ⁻¹) :
    etaKappa d m κ = η :=
  have h := existsUnique_HFun_eq_inv_case_ii hd hm₁ hm₂ hκ₁ hκ₂
  h.unique (etaKappa_spec h) ⟨hη, hH⟩

/-- `1 < η_κ` in Case iii. -/
theorem one_lt_etaKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ) (hκ₁ : κ < kappa1 d m) :
    1 < etaKappa d m κ :=
  (etaKappa_spec (existsUnique_HFun_eq_inv_case_iii hd hm₀ hm hκ₂ hκ₁)).1

/-- `H(η_κ) = κ⁻¹` in Case iii. -/
theorem HFun_etaKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ) (hκ₁ : κ < kappa1 d m) :
    HFun d m (etaKappa d m κ) = κ⁻¹ :=
  (etaKappa_spec (existsUnique_HFun_eq_inv_case_iii hd hm₀ hm hκ₂ hκ₁)).2

/-- Uniqueness characterization of `η_κ` in Case iii. -/
theorem etaKappa_eq_of_HFun_eq_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ η : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ) (hκ₁ : κ < kappa1 d m)
    (hη : 1 < η) (hH : HFun d m η = κ⁻¹) : etaKappa d m κ = η :=
  have h := existsUnique_HFun_eq_inv_case_iii hd hm₀ hm hκ₂ hκ₁
  h.unique (etaKappa_spec h) ⟨hη, hH⟩

/-! ### Monotonicity of `η_κ` and `s_κ` -/

private lemma strictAnti_inv_of_strictMono_H {d : ℕ} {m : ℝ} {S : Set ℝ}
    (hmono : StrictMonoOn (HFun d m) (Ioi 1)) (hS_pos : ∀ κ ∈ S, 0 < κ)
    (hS_gt : ∀ κ ∈ S, 1 < etaKappa d m κ)
    (hS_eq : ∀ κ ∈ S, HFun d m (etaKappa d m κ) = κ⁻¹) : StrictAntiOn (etaKappa d m) S := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt; by_contra hle; push Not at hle
  have hH := hmono.monotoneOn (hS_gt κ₁ hκ₁) (hS_gt κ₂ hκ₂) hle
  rw [hS_eq κ₁ hκ₁, hS_eq κ₂ hκ₂] at hH; linarith [inv_strictAnti₀ (hS_pos κ₁ hκ₁) hlt]

private lemma strictMono_inv_of_strictAnti_H {d : ℕ} {m : ℝ} {S : Set ℝ}
    (hanti : StrictAntiOn (HFun d m) (Ioi 1)) (hS_pos : ∀ κ ∈ S, 0 < κ)
    (hS_gt : ∀ κ ∈ S, 1 < etaKappa d m κ)
    (hS_eq : ∀ κ ∈ S, HFun d m (etaKappa d m κ) = κ⁻¹) : StrictMonoOn (etaKappa d m) S := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt; by_contra hle; push Not at hle
  have hH := hanti.antitoneOn (hS_gt κ₂ hκ₂) (hS_gt κ₁ hκ₁) hle
  rw [hS_eq κ₁ hκ₁, hS_eq κ₂ hκ₂] at hH; linarith [inv_strictAnti₀ (hS_pos κ₁ hκ₁) hlt]

/-- `κ ↦ η_κ` is strictly decreasing on `(κ₁, ∞)` in Case i. -/
theorem etaKappa_strictAntiOn_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) :
    StrictAntiOn (etaKappa d m) (Ioi (kappa1 d m)) :=
  strictAnti_inv_of_strictMono_H (HFun_strictMonoOn_Ioi hd hm₀ hm₁ (A_neg_case_i hd hm_gt hm₁))
    (fun _ hκ ↦ (kappa1_pos d hm₀).trans hκ)
    (fun _ hκ ↦ one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ)
    (fun _ hκ ↦ HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ)

/-- `κ ↦ η_κ` is strictly decreasing on `(κ₁, κ₂)` in Case ii. -/
theorem etaKappa_strictAntiOn_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    StrictAntiOn (etaKappa d m) (Ioo (kappa1 d m) (kappa2 d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ : 0 < m := lt_of_le_of_lt (sub_two_div_pred_nonneg hd) hm₁
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  exact strictAnti_inv_of_strictMono_H
    (HFun_strictMonoOn_Ioi hd1 hm₀ hm_lt1 (A_neg_of_gt (by omega) hm₁ hm_lt1))
    (fun _ hκ ↦ (kappa1_pos d hm₀).trans hκ.1)
    (fun _ hκ ↦ one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2)
    (fun _ hκ ↦ HFun_etaKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2)

/-- `κ ↦ η_κ` is strictly increasing on `(κ₂, κ₁)` in Case iii. -/
theorem etaKappa_strictMonoOn_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    StrictMonoOn (etaKappa d m) (Ioo (kappa2 d m) (kappa1 d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ : m < 1 - 2 / (d : ℝ) := lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega))
  exact strictMono_inv_of_strictAnti_H (HFun_strictAntiOn_Ioi (by omega) hm₀ hm)
    (fun _ hκ ↦ (kappa2_pos hd1 hm₀ hm₂).trans hκ.1)
    (fun _ hκ ↦ one_lt_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2)
    (fun _ hκ ↦ HFun_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2)

/-- `κ ↦ s_κ` is strictly increasing on `(κ₁, ∞)` in Case i. -/
theorem sKappa_strictMonoOn_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) :
    StrictMonoOn (sKappa d m) (Ioi (kappa1 d m)) := fun _ hκ₁ _ hκ₂ hlt ↦
  sFun_strictAntiOn_Ioi d hm₁ (one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ₂)
    (one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ₁)
    (etaKappa_strictAntiOn_case_i hd hm₀ hm_gt hm₁ hκ₁ hκ₂ hlt)

/-- `κ ↦ s_κ` is strictly increasing on `(κ₁, κ₂)` in Case ii. -/
theorem sKappa_strictMonoOn_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    StrictMonoOn (sKappa d m) (Ioo (kappa1 d m) (kappa2 d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  exact fun _ hκ₁ _ hκ₂ hlt ↦
    sFun_strictAntiOn_Ioi d hm_lt1 (one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ₂.1 hκ₂.2)
      (one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ₁.1 hκ₁.2)
      (etaKappa_strictAntiOn_case_ii hd hm₁ hm₂ hκ₁ hκ₂ hlt)

/-- `κ ↦ s_κ` is strictly decreasing on `(κ₂, κ₁)` in Case iii. -/
theorem sKappa_strictAntiOn_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    StrictAntiOn (sKappa d m) (Ioo (kappa2 d m) (kappa1 d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ : m < 1 - 2 / (d : ℝ) := lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega))
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  exact fun _ hκ₁ _ hκ₂ hlt ↦
    sFun_strictAntiOn_Ioi d hm_lt1 (one_lt_etaKappa_case_iii hd hm₀ hm hκ₁.1 hκ₁.2)
      (one_lt_etaKappa_case_iii hd hm₀ hm hκ₂.1 hκ₂.2)
      (etaKappa_strictMonoOn_case_iii hd hm₀ hm hκ₁ hκ₂ hlt)

/-- In Case ii, `s_κ < s̄` for all `κ ∈ (κ₁, κ₂)`. -/
theorem sKappa_lt_sBar_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) : sKappa d m κ < sBar d m := by
  have hd1 : 1 ≤ d := by omega
  rw [sKappa_def, ← sFun_one_eq_sBar hd1 hm₂]
  have hη := one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ₁ hκ₂
  exact sFun_strictAntiOn_Ici hd1 hm₂ (mem_Ici.mpr le_rfl) hη.le hη

/-- In Case iii, `s_κ < s̄` for all `κ ∈ (κ₂, κ₁)`. -/
theorem sKappa_lt_sBar_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ) (hκ₁ : κ < kappa1 d m) :
    sKappa d m κ < sBar d m := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ : m < 1 - 2 / (d : ℝ) := lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega))
  rw [sKappa_def, ← sFun_one_eq_sBar hd1 hm₂]
  have hη := one_lt_etaKappa_case_iii hd hm₀ hm hκ₂ hκ₁
  exact sFun_strictAntiOn_Ici hd1 hm₂ (mem_Ici.mpr le_rfl) hη.le hη

/-! ### Implicit derivative `\eqref{eqn:detakdk}` -/

private lemma continuousAt_etaKappa_of_mono_H {d : ℕ} {m κ : ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hκ : κ ∈ S)
    (hH_pos : ∀ η > 1, 0 < HFun d m η) (hH_mono : StrictMonoOn (HFun d m) (Ioi 1))
    (hη_gt : ∀ κ' ∈ S, 1 < etaKappa d m κ')
    (hη_eq : ∀ κ' ∈ S, HFun d m (etaKappa d m κ') = κ'⁻¹) :
    ContinuousAt (etaKappa d m) κ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  set η := etaKappa d m κ; have hη1 : 1 < η := hη_gt κ hκ
  set a := max ((1 + η) / 2) (η - ε / 2); set b := η + ε / 2 with hb_def
  have ha1 : 1 < a := lt_max_of_lt_left (by linarith)
  have ha_lt : a < η := max_lt (by linarith) (by linarith)
  have hb1 : 1 < b := by linarith [hb_def]
  have hHb_lt : (HFun d m b)⁻¹ < κ := by
    have hlt := inv_strictAnti₀ (hH_pos η hη1) (hH_mono hη1 hb1 (by linarith [hb_def]))
    rwa [hη_eq κ hκ, inv_inv] at hlt
  have hκ_lt : κ < (HFun d m a)⁻¹ := by
    have hlt := inv_strictAnti₀ (hH_pos a ha1) (hH_mono ha1 hη1 ha_lt)
    rwa [hη_eq κ hκ, inv_inv] at hlt
  obtain ⟨δ, hδ0, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hS_open.mem_nhds hκ) (Ioo_mem_nhds hHb_lt hκ_lt))
  refine ⟨δ, hδ0, fun κ' hκ' ↦ ?_⟩
  obtain ⟨hκ'S, hκ'1, hκ'2⟩ := hball hκ'
  have hη'1 := hη_gt κ' hκ'S
  have hκ'0 : 0 < κ' := (inv_pos.mpr (hH_pos b hb1)).trans hκ'1
  have h1 : HFun d m a < HFun d m (etaKappa d m κ') := by
    rw [hη_eq κ' hκ'S]; have := inv_strictAnti₀ hκ'0 hκ'2; rwa [inv_inv] at this
  have h2 : HFun d m (etaKappa d m κ') < HFun d m b := by
    rw [hη_eq κ' hκ'S]
    have := inv_strictAnti₀ (inv_pos.mpr (hH_pos b hb1)) hκ'1; rwa [inv_inv] at this
  have ha_lt' : a < etaKappa d m κ' := by
    by_contra hle; push Not at hle; exact (hH_mono.monotoneOn hη'1 ha1 hle).not_gt h1
  have hlt_b' : etaKappa d m κ' < b := by
    by_contra hle; push Not at hle; exact (hH_mono.monotoneOn hb1 hη'1 hle).not_gt h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right ((1 + η) / 2) (η - ε / 2)], by linarith [hb_def]⟩

private lemma continuousAt_etaKappa_of_anti_H {d : ℕ} {m κ : ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hκ : κ ∈ S)
    (hH_pos : ∀ η > 1, 0 < HFun d m η) (hH_anti : StrictAntiOn (HFun d m) (Ioi 1))
    (hη_gt : ∀ κ' ∈ S, 1 < etaKappa d m κ')
    (hη_eq : ∀ κ' ∈ S, HFun d m (etaKappa d m κ') = κ'⁻¹) :
    ContinuousAt (etaKappa d m) κ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  set η := etaKappa d m κ; have hη1 : 1 < η := hη_gt κ hκ
  set a := max ((1 + η) / 2) (η - ε / 2); set b := η + ε / 2 with hb_def
  have ha1 : 1 < a := lt_max_of_lt_left (by linarith)
  have ha_lt : a < η := max_lt (by linarith) (by linarith)
  have hb1 : 1 < b := by linarith [hb_def]
  have hHa_lt : (HFun d m a)⁻¹ < κ := by
    have hlt := inv_strictAnti₀ (hH_pos η hη1) (hH_anti ha1 hη1 ha_lt)
    rwa [hη_eq κ hκ, inv_inv] at hlt
  have hκ_lt : κ < (HFun d m b)⁻¹ := by
    have hlt := inv_strictAnti₀ (hH_pos b hb1) (hH_anti hη1 hb1 (by linarith [hb_def]))
    rwa [hη_eq κ hκ, inv_inv] at hlt
  obtain ⟨δ, hδ0, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hS_open.mem_nhds hκ) (Ioo_mem_nhds hHa_lt hκ_lt))
  refine ⟨δ, hδ0, fun κ' hκ' ↦ ?_⟩
  obtain ⟨hκ'S, hκ'1, hκ'2⟩ := hball hκ'
  have hη'1 := hη_gt κ' hκ'S
  have hκ'0 : 0 < κ' := (inv_pos.mpr (hH_pos a ha1)).trans hκ'1
  have h1 : HFun d m (etaKappa d m κ') < HFun d m a := by
    rw [hη_eq κ' hκ'S]
    have := inv_strictAnti₀ (inv_pos.mpr (hH_pos a ha1)) hκ'1; rwa [inv_inv] at this
  have h2 : HFun d m b < HFun d m (etaKappa d m κ') := by
    rw [hη_eq κ' hκ'S]; have := inv_strictAnti₀ hκ'0 hκ'2; rwa [inv_inv] at this
  have ha_lt' : a < etaKappa d m κ' := by
    by_contra hle; push Not at hle; exact (hH_anti.antitoneOn hη'1 ha1 hle).not_gt h1
  have hlt_b' : etaKappa d m κ' < b := by
    by_contra hle; push Not at hle; exact (hH_anti.antitoneOn hb1 hη'1 hle).not_gt h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right ((1 + η) / 2) (η - ε / 2)], by linarith [hb_def]⟩

private lemma hasDerivAt_etaKappa_of_local {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) {S : Set ℝ} (hS_open : IsOpen S) (hκ : κ ∈ S)
    (hη_gt : ∀ κ' ∈ S, 1 < etaKappa d m κ')
    (hη_eq : ∀ κ' ∈ S, HFun d m (etaKappa d m κ') = κ'⁻¹)
    (hcont : ContinuousAt (etaKappa d m) κ)
    (hdH_ne : deriv (HFun d m) (etaKappa d m κ) ≠ 0) :
    HasDerivAt (etaKappa d m)
      (-(HFun d m (etaKappa d m κ) ^ 2 / deriv (HFun d m) (etaKappa d m κ))) κ := by
  set η := etaKappa d m κ; have hη1 := hη_gt κ hκ
  have hH_pos := HFun_pos hd hm₀ hm₁ hη1
  have hinv_has : HasDerivAt (fun x ↦ (HFun d m x)⁻¹)
      (-deriv (HFun d m) η / HFun d m η ^ 2) η :=
    ((hasDerivAt_HFun d hm₀ hm₁ hη1).differentiableAt.hasDerivAt).inv hH_pos.ne'
  have hfg : ∀ᶠ κ' in 𝓝 κ, (HFun d m (etaKappa d m κ'))⁻¹ = κ' := by
    filter_upwards [hS_open.mem_nhds hκ] with κ' hκ'; rw [hη_eq κ' hκ', inv_inv]
  exact (hinv_has.of_local_left_inverse hcont
    (div_ne_zero (neg_ne_zero.mpr hdH_ne) (pow_ne_zero 2 hH_pos.ne')) hfg).congr_deriv
    (by rw [inv_div, div_neg])

/-- Implicit derivative `\eqref{eqn:detakdk}` in Case i. -/
theorem hasDerivAt_etaKappa_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ) :
    HasDerivAt (etaKappa d m)
      (-(HFun d m (etaKappa d m κ) ^ 2 / deriv (HFun d m) (etaKappa d m κ))) κ := by
  have hA := A_neg_case_i hd hm_gt hm₁
  exact hasDerivAt_etaKappa_of_local hd hm₀ hm₁ isOpen_Ioi hκ
    (fun _ hκ' ↦ one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ')
    (fun _ hκ' ↦ HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ')
    (continuousAt_etaKappa_of_mono_H isOpen_Ioi hκ (fun _ hη ↦ HFun_pos hd hm₀ hm₁ hη)
      (HFun_strictMonoOn_Ioi hd hm₀ hm₁ hA)
      (fun _ hκ' ↦ one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ')
      (fun _ hκ' ↦ HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ'))
    (deriv_HFun_pos_of_A_neg hd hm₀ hm₁ hA (one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ)).ne'

/-- Implicit derivative `\eqref{eqn:detakdk}` in Case ii. -/
theorem hasDerivAt_etaKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) :
    HasDerivAt (etaKappa d m)
      (-(HFun d m (etaKappa d m κ) ^ 2 / deriv (HFun d m) (etaKappa d m κ))) κ := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ : 0 < m := lt_of_le_of_lt (sub_two_div_pred_nonneg hd) hm₁
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  have hA := A_neg_of_gt (by omega) hm₁ hm_lt1
  exact hasDerivAt_etaKappa_of_local hd1 hm₀ hm_lt1 isOpen_Ioo ⟨hκ₁, hκ₂⟩
    (fun _ hκ' ↦ one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ'.1 hκ'.2)
    (fun _ hκ' ↦ HFun_etaKappa_case_ii hd hm₁ hm₂ hκ'.1 hκ'.2)
    (continuousAt_etaKappa_of_mono_H isOpen_Ioo ⟨hκ₁, hκ₂⟩
      (fun _ hη ↦ HFun_pos hd1 hm₀ hm_lt1 hη) (HFun_strictMonoOn_Ioi hd1 hm₀ hm_lt1 hA)
      (fun _ hκ' ↦ one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ'.1 hκ'.2)
      (fun _ hκ' ↦ HFun_etaKappa_case_ii hd hm₁ hm₂ hκ'.1 hκ'.2))
    (deriv_HFun_pos_of_A_neg hd1 hm₀ hm_lt1 hA
      (one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ₁ hκ₂)).ne'

/-- Implicit derivative `\eqref{eqn:detakdk}` in Case iii. -/
theorem hasDerivAt_etaKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ) (hκ₁ : κ < kappa1 d m) :
    HasDerivAt (etaKappa d m)
      (-(HFun d m (etaKappa d m κ) ^ 2 / deriv (HFun d m) (etaKappa d m κ))) κ := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ : m < 1 - 2 / (d : ℝ) := lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega))
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  exact hasDerivAt_etaKappa_of_local hd1 hm₀ hm_lt1 isOpen_Ioo ⟨hκ₂, hκ₁⟩
    (fun _ hκ' ↦ one_lt_etaKappa_case_iii hd hm₀ hm hκ'.1 hκ'.2)
    (fun _ hκ' ↦ HFun_etaKappa_case_iii hd hm₀ hm hκ'.1 hκ'.2)
    (continuousAt_etaKappa_of_anti_H isOpen_Ioo ⟨hκ₂, hκ₁⟩
      (fun _ hη ↦ HFun_pos hd1 hm₀ hm_lt1 hη) (HFun_strictAntiOn_Ioi (by omega) hm₀ hm)
      (fun _ hκ' ↦ one_lt_etaKappa_case_iii hd hm₀ hm hκ'.1 hκ'.2)
      (fun _ hκ' ↦ HFun_etaKappa_case_iii hd hm₀ hm hκ'.1 hκ'.2))
    (deriv_HFun_neg_of_A_pos hd1 hm₀ hm_lt1 (A_pos_of_lt (by omega) hm)
      (one_lt_etaKappa_case_iii hd hm₀ hm hκ₂ hκ₁)).ne

/-! ### Equilibrium properties of `eqDensityKappa` (Section 3.1, Prop 3.1a) -/

private lemma neg_lambdaKappa_sub_pos {d : ℕ} {m κ : ℝ} (hm₁ : m < 1) (hκ : 0 < κ)
    (hη : 1 < etaKappa d m κ) (x₀ x : S(d)) :
    0 < -lambdaKappa d m κ - κ * sKappa d m κ * inner ℝ (x₀ : E(d)) (x : E(d)) := by
  rw [lambdaKappa_def, neg_neg,
    show κ * sKappa d m κ * etaKappa d m κ -
        κ * sKappa d m κ * inner ℝ (x₀ : E(d)) (x : E(d)) =
      κ * sKappa d m κ * (etaKappa d m κ - inner ℝ (x₀ : E(d)) (x : E(d))) by ring]
  have hle : inner ℝ (x₀ : E(d)) (x : E(d)) ≤ 1 := by
    calc inner ℝ (x₀ : E(d)) (x : E(d)) ≤ ‖(x₀ : E(d))‖ * ‖(x : E(d))‖ :=
          real_inner_le_norm (x₀ : E(d)) (x : E(d))
      _ = 1 := by simp [mem_sphere_zero_iff_norm.mp x₀.2, mem_sphere_zero_iff_norm.mp x.2]
  have hs : 0 < sKappa d m κ := by rw [sKappa_def]; exact sFun_pos d hm₁ hη
  exact mul_pos (mul_pos hκ hs) (by linarith)

/-- Strict positivity of `eqDensityKappa` everywhere on `S^d`. -/
theorem eqDensityKappa_pos {d : ℕ} {m κ : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hκ : 0 < κ)
    (hη : 1 < etaKappa d m κ) (x₀ x : S(d)) : 0 < eqDensityKappa d m κ x₀ x :=
  acEqDensity_pos hm₀ hm₁ (neg_lambdaKappa_sub_pos hm₁ hκ hη x₀ x)

/-- `eqDensityKappa` satisfies the AC Euler–Lagrange equation (`\eqref{eqn:equil}`). -/
theorem eqDensityKappa_eulerLagrange {d : ℕ} {m κ : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hκ : 0 < κ)
    (hη : 1 < etaKappa d m κ) (x₀ x : S(d)) :
    m / (m - 1) * eqDensityKappa d m κ x₀ x ^ (m - 1) -
      κ * inner ℝ (sKappa d m κ • (x₀ : E(d))) (x : E(d)) = lambdaKappa d m κ :=
  acEqDensity_eulerLagrange hm₀ hm₁ (neg_lambdaKappa_sub_pos hm₁ hκ hη x₀ x)

private lemma eqDensityKappa_compat {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hκ : 0 < κ) (hη : 1 < etaKappa d m κ) (hH : HFun d m (etaKappa d m κ) = κ⁻¹) (x₀ : S(d)) :
    IsSphereProbDensity d (eqDensityKappa d m κ x₀) ∧
      densityBarycenter d (eqDensityKappa d m κ x₀) = sKappa d m κ • (x₀ : E(d)) := by
  set η := etaKappa d m κ; set s := sKappa d m κ
  have hs : 0 < s := by dsimp only [s]; rw [sKappa_def]; exact sFun_pos d hm₁ hη
  have hks : 0 < κ * s := mul_pos hκ hs
  have hlam : |κ * s| < -lambdaKappa d m κ := by
    rw [lambdaKappa_def, neg_neg, abs_of_pos hks]; nlinarith
  rw [show eqDensityKappa d m κ x₀ = acEqDensity d m κ s (lambdaKappa d m κ) x₀ from rfl,
    acEqDensity_isSphereProbDensity_and_barycenter_iff hd hm₀ hm₁ hlam x₀]
  have hI0_pos := thetaIntegral0_pos d (1 / (m - 1)) hη
  let C := Metric.unitSphereArea d * (m / (1 - m)) ^ (1 / (1 - m)) * (κ * s) ^ (1 / (m - 1))
  have hC_pos : 0 < C := mul_pos (mul_pos (Metric.unitSphereArea_pos hd)
    (Real.rpow_pos_of_pos (div_pos hm₀ (sub_pos.mpr hm₁)) _)) (Real.rpow_pos_of_pos hks _)
  have hs_eq : s * thetaIntegral0 d (1 / (m - 1)) η = thetaIntegral1 d (1 / (m - 1)) η := by
    dsimp only [s]; rw [sKappa_def, sFun_def, div_mul_cancel₀ _ hI0_pos.ne']
  have hC_mul_I0 : C * thetaIntegral0 d (1 / (m - 1)) η = 1 := by
    have hpow : (C * thetaIntegral0 d (1 / (m - 1)) η) ^ (m - 1) = 1 := by
      have hm1_ne : m - 1 ≠ 0 := by linarith
      have h1m_ne : 1 - m ≠ 0 := by linarith
      dsimp only [C]
      rw [Real.mul_rpow hC_pos.le hI0_pos.le,
          Real.mul_rpow (mul_pos (Metric.unitSphereArea_pos hd)
            (Real.rpow_pos_of_pos (div_pos hm₀ (sub_pos.mpr hm₁)) _)).le
            (Real.rpow_pos_of_pos hks _).le,
          Real.mul_rpow (Metric.unitSphereArea_pos hd).le
            (Real.rpow_pos_of_pos (div_pos hm₀ (sub_pos.mpr hm₁)) _).le,
          ← Real.rpow_mul (div_pos hm₀ (sub_pos.mpr hm₁)).le, ← Real.rpow_mul hks.le,
          show 1 / (1 - m) * (m - 1) = -1 by field_simp [h1m_ne, hm1_ne]; ring,
          show 1 / (m - 1) * (m - 1) = 1 by field_simp [hm1_ne],
          Real.rpow_neg_one, inv_div, Real.rpow_one]
      have hmul : thetaIntegral0 d (1 / (m - 1)) η ^ (m - 1) =
          thetaIntegral0 d (1 / (m - 1)) η * thetaIntegral0 d (1 / (m - 1)) η ^ (m - 2) := by
        rw [mul_comm, ← Real.rpow_add_one hI0_pos.ne']; congr 1; ring
      calc Metric.unitSphereArea d ^ (m - 1) * ((1 - m) / m) * (κ * s) *
            thetaIntegral0 d (1 / (m - 1)) η ^ (m - 1)
          = κ * (((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1) *
              (s * thetaIntegral0 d (1 / (m - 1)) η) *
              thetaIntegral0 d (1 / (m - 1)) η ^ (m - 2)) := by rw [hmul]; ring
        _ = κ * HFun d m η := by rw [hs_eq, HFun_def]
        _ = 1 := by rw [hH, mul_inv_cancel₀ hκ.ne']
    have := congrArg (fun t : ℝ ↦ t ^ (1 / (m - 1))) hpow
    rwa [← Real.rpow_mul (mul_pos hC_pos hI0_pos).le, mul_one_div_cancel (by linarith : m - 1 ≠ 0),
      Real.rpow_one, Real.one_rpow] at this
  have hrew : ∀ θ : ℝ, (-lambdaKappa d m κ - κ * s * Real.cos θ) ^ (1 / (m - 1)) =
      (κ * s) ^ (1 / (m - 1)) * (η - Real.cos θ) ^ (1 / (m - 1)) := fun θ ↦ by
    rw [lambdaKappa_def, neg_neg, show κ * s * η - κ * s * Real.cos θ = (κ * s) * (η - Real.cos θ)
      by ring, Real.mul_rpow hks.le (by linarith [Real.cos_le_one θ])]
  refine ⟨?_, ?_⟩
  · rw [show Metric.unitSphereArea d * ∫ θ in (0 : ℝ)..Real.pi, (m / (1 - m)) ^ (1 / (1 - m)) *
          (-lambdaKappa d m κ - κ * s * Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) =
        C * thetaIntegral0 d (1 / (m - 1)) η by
        rw [thetaIntegral0_def, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hrew θ]; dsimp only [C]; ring]
    exact hC_mul_I0.symm
  · rw [show Metric.unitSphereArea d * ∫ θ in (0 : ℝ)..Real.pi, (m / (1 - m)) ^ (1 / (1 - m)) *
          (-lambdaKappa d m κ - κ * s * Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) *
            Real.cos θ = C * thetaIntegral1 d (1 / (m - 1)) η by
        rw [thetaIntegral1_def, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hrew θ]; dsimp only [C]; ring,
      ← hs_eq, ← mul_assoc, mul_comm C s, mul_assoc, hC_mul_I0, mul_one]

/-- `eqDensityKappa d m κ x₀` is a spherical probability density. -/
theorem isSphereProbDensity_eqDensityKappa {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (hκ : 0 < κ) (hη : 1 < etaKappa d m κ)
    (hH : HFun d m (etaKappa d m κ) = κ⁻¹) (x₀ : S(d)) :
    IsSphereProbDensity d (eqDensityKappa d m κ x₀) :=
  (eqDensityKappa_compat hd hm₀ hm₁ hκ hη hH x₀).1

/-- Center of mass of `eqDensityKappa d m κ x₀` is `s_κ • x₀`. -/
theorem densityBarycenter_eqDensityKappa {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (hκ : 0 < κ) (hη : 1 < etaKappa d m κ)
    (hH : HFun d m (etaKappa d m κ) = κ⁻¹) (x₀ : S(d)) :
    densityBarycenter d (eqDensityKappa d m κ x₀) = sKappa d m κ • (x₀ : E(d)) :=
  (eqDensityKappa_compat hd hm₀ hm₁ hκ hη hH x₀).2

/-! ### Boundary limits of `η_κ`, `s_κ`, and `λ_κ` -/

private lemma tendsto_etaKappa_atTop_of_mono {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hA : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0)
    (hgt : ∀ᶠ κ in 𝓝[>] (kappa1 d m), 1 < etaKappa d m κ)
    (heq : ∀ᶠ κ in 𝓝[>] (kappa1 d m), HFun d m (etaKappa d m κ) = κ⁻¹) :
    Tendsto (etaKappa d m) (𝓝[>] (kappa1 d m)) atTop := by
  have hmono := HFun_strictMonoOn_Ioi hd hm₀ hm₁ hA
  rw [Filter.tendsto_atTop]; intro M; set M' := max M 2
  have hM'1 : 1 < M' := lt_of_lt_of_le (by norm_num) (le_max_right M 2)
  have hM'p : 1 < M' + 1 := by linarith
  have hHM'_lt : HFun d m M' < (kappa1 d m)⁻¹ := lt_of_lt_of_le
    (hmono hM'1 hM'p (by linarith))
    (ge_of_tendsto (tendsto_HFun_atTop hd hm₀ hm₁) (by
      filter_upwards [eventually_gt_atTop (M' + 1)] with η hη
      exact (hmono hM'p (by linarith : (1 : ℝ) < η) hη).le))
  have hκ1_lt : kappa1 d m < (HFun d m M')⁻¹ := by
    have := inv_strictAnti₀ (HFun_pos hd hm₀ hm₁ hM'1) hHM'_lt; rwa [inv_inv] at this
  filter_upwards [hgt, heq, Ioo_mem_nhdsGT hκ1_lt] with κ hη1 hH hκ
  have hHM'_lt_H : HFun d m M' < HFun d m (etaKappa d m κ) := by
    rw [hH]; have := inv_strictAnti₀ ((kappa1_pos d hm₀).trans hκ.1) hκ.2; rwa [inv_inv] at this
  have hM'_le : M' ≤ etaKappa d m κ := by
    by_contra hlt; push Not at hlt; exact (hmono hη1 hM'1 hlt).not_gt hHM'_lt_H
  exact (le_max_left M 2).trans hM'_le

private lemma tendsto_etaKappa_atTop_of_anti {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1))
    (hgt : ∀ᶠ κ in 𝓝[<] (kappa1 d m), 1 < etaKappa d m κ)
    (heq : ∀ᶠ κ in 𝓝[<] (kappa1 d m), HFun d m (etaKappa d m κ) = κ⁻¹) :
    Tendsto (etaKappa d m) (𝓝[<] (kappa1 d m)) atTop := by
  have hd1 : 1 ≤ d := by omega
  have hm₁ : m < 1 := lt_trans (lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega)))
    (by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))])
  have hanti := HFun_strictAntiOn_Ioi (by omega) hm₀ hm
  rw [Filter.tendsto_atTop]; intro M; set M' := max M 2
  have hM'1 : 1 < M' := lt_of_lt_of_le (by norm_num) (le_max_right M 2)
  have hM'p : 1 < M' + 1 := by linarith
  have hHM'_gt : (kappa1 d m)⁻¹ < HFun d m M' := lt_of_le_of_lt
    (le_of_tendsto (tendsto_HFun_atTop hd1 hm₀ hm₁) (by
      filter_upwards [eventually_gt_atTop (M' + 1)] with η hη
      exact (hanti hM'p (by linarith : (1 : ℝ) < η) hη).le))
    (hanti hM'1 hM'p (by linarith))
  have hlt_κ1 : (HFun d m M')⁻¹ < kappa1 d m := by
    have := inv_strictAnti₀ (inv_pos.mpr (kappa1_pos d hm₀)) hHM'_gt; rwa [inv_inv] at this
  filter_upwards [hgt, heq, Ioo_mem_nhdsLT hlt_κ1] with κ hη1 hH hκ
  have hH_lt_HM' : HFun d m (etaKappa d m κ) < HFun d m M' := by
    rw [hH]; have := inv_strictAnti₀ (inv_pos.mpr (HFun_pos hd1 hm₀ hm₁ hM'1)) hκ.1
    rwa [inv_inv] at this
  have hM'_le : M' ≤ etaKappa d m κ := by
    by_contra hlt; push Not at hlt; exact (hanti hη1 hM'1 hlt).not_gt hH_lt_HM'
  exact (le_max_left M 2).trans hM'_le

private lemma tendsto_lambdaKappa_of_tendsto_etaKappa {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) {l : Filter ℝ} (heta : Tendsto (etaKappa d m) l atTop)
    (heq : ∀ᶠ κ in l, HFun d m (etaKappa d m κ) = κ⁻¹) :
    Tendsto (lambdaKappa d m) l (𝓝 (lambdaUni d m)) :=
  ((tendsto_lambda_atTop hd hm₀ hm₁).comp heta).congr' (by
    filter_upwards [heq] with κ hH; simp only [comp_apply, lambdaKappa_def, sKappa_def, hH, inv_inv]
    ring)

/-- In Case i, `η_κ → +∞` as `κ ↘ κ₁`. -/
theorem tendsto_etaKappa_nhdsGT_kappa1_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) :
    Tendsto (etaKappa d m) (𝓝[>] (kappa1 d m)) atTop :=
  tendsto_etaKappa_atTop_of_mono hd hm₀ hm₁ (A_neg_case_i hd hm_gt hm₁)
    (eventually_of_mem self_mem_nhdsWithin fun _ hκ ↦ one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ)
    (eventually_of_mem self_mem_nhdsWithin fun _ hκ ↦ HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ)

/-- In Case i, `s_κ → 0` as `κ ↘ κ₁`. -/
theorem tendsto_sKappa_nhdsGT_kappa1_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) :
    Tendsto (sKappa d m) (𝓝[>] (kappa1 d m)) (𝓝 0) :=
  (tendsto_sFun_atTop hd hm₁).comp (tendsto_etaKappa_nhdsGT_kappa1_case_i hd hm₀ hm_gt hm₁)

/-- In Case i, `λ_κ → λ_uni` as `κ ↘ κ₁`. -/
theorem tendsto_lambdaKappa_nhdsGT_kappa1_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) :
    Tendsto (lambdaKappa d m) (𝓝[>] (kappa1 d m)) (𝓝 (lambdaUni d m)) :=
  tendsto_lambdaKappa_of_tendsto_etaKappa hd hm₀ hm₁
    (tendsto_etaKappa_nhdsGT_kappa1_case_i hd hm₀ hm_gt hm₁)
    (eventually_of_mem self_mem_nhdsWithin fun _ hκ ↦ HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ)

/-- In Case i, `η_κ ↘ 1` as `κ → +∞`. -/
theorem tendsto_etaKappa_atTop_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) : Tendsto (etaKappa d m) atTop (𝓝[>] 1) := by
  have hmono := HFun_strictMonoOn_Ioi hd hm₀ hm₁ (A_neg_case_i hd hm_gt hm₁)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    (eventually_gt_atTop (kappa1 d m)).mono fun _ hκ ↦
      one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ⟩
  have h1e : 1 < 1 + ε / 2 := by linarith
  filter_upwards [eventually_gt_atTop (max (kappa1 d m) (HFun d m (1 + ε / 2))⁻¹)] with κ hκ
  have hκ1 := (le_max_left _ _).trans_lt hκ; have hκe := (le_max_right _ _).trans_lt hκ
  have hη1 := one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ1
  have hH_lt : HFun d m (etaKappa d m κ) < HFun d m (1 + ε / 2) := by
    rw [HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ1]
    have := inv_strictAnti₀ (inv_pos.mpr (HFun_pos hd hm₀ hm₁ h1e)) hκe; rwa [inv_inv] at this
  have hη_lt : etaKappa d m κ < 1 + ε / 2 := by
    by_contra hle; push Not at hle; exact (hmono.monotoneOn h1e hη1 hle).not_gt hH_lt
  rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith

/-- In Case i, `s_κ → 1` as `κ → +∞`. -/
theorem tendsto_sKappa_atTop_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) : Tendsto (sKappa d m) atTop (𝓝 1) :=
  (tendsto_sFun_nhdsGT_one_one hd hm₁ hm_gt.le).comp
    (tendsto_etaKappa_atTop_case_i hd hm₀ hm_gt hm₁)

/-- In Case ii, `η_κ → +∞` as `κ ↘ κ₁`. -/
theorem tendsto_etaKappa_nhdsGT_kappa1_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    Tendsto (etaKappa d m) (𝓝[>] (kappa1 d m)) atTop := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ : 0 < m := lt_of_le_of_lt (sub_two_div_pred_nonneg hd) hm₁
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  have hmem := Ioo_mem_nhdsGT (kappa1_lt_kappa2 hd hm₁ hm₂)
  exact tendsto_etaKappa_atTop_of_mono hd1 hm₀ hm_lt1 (A_neg_of_gt (by omega) hm₁ hm_lt1)
    (eventually_of_mem hmem fun _ hκ ↦ one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2)
    (eventually_of_mem hmem fun _ hκ ↦ HFun_etaKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2)

/-- In Case ii, `s_κ → 0` as `κ ↘ κ₁`. -/
theorem tendsto_sKappa_nhdsGT_kappa1_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    Tendsto (sKappa d m) (𝓝[>] (kappa1 d m)) (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  exact (tendsto_sFun_atTop hd1 hm_lt1).comp (tendsto_etaKappa_nhdsGT_kappa1_case_ii hd hm₁ hm₂)

/-- In Case ii, `λ_κ → λ_uni` as `κ ↘ κ₁`. -/
theorem tendsto_lambdaKappa_nhdsGT_kappa1_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    Tendsto (lambdaKappa d m) (𝓝[>] (kappa1 d m)) (𝓝 (lambdaUni d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ : 0 < m := lt_of_le_of_lt (sub_two_div_pred_nonneg hd) hm₁
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  exact tendsto_lambdaKappa_of_tendsto_etaKappa hd1 hm₀ hm_lt1
    (tendsto_etaKappa_nhdsGT_kappa1_case_ii hd hm₁ hm₂)
    (eventually_of_mem (Ioo_mem_nhdsGT (kappa1_lt_kappa2 hd hm₁ hm₂)) fun _ hκ ↦
      HFun_etaKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2)

/-- In Case ii, `η_κ ↘ 1` as `κ ↗ κ₂`. -/
theorem tendsto_etaKappa_nhdsLT_kappa2_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    Tendsto (etaKappa d m) (𝓝[<] (kappa2 d m)) (𝓝[>] 1) := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ : 0 < m := lt_of_le_of_lt (sub_two_div_pred_nonneg hd) hm₁
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  have hmono := HFun_strictMonoOn_Ici hd hm₁ hm₂
  have hmem := Ioo_mem_nhdsLT (kappa1_lt_kappa2 hd hm₁ hm₂)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    eventually_of_mem hmem fun _ hκ ↦ one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2⟩
  have h1e : 1 < 1 + ε / 2 := by linarith
  have hHe_lt : (HFun d m (1 + ε / 2))⁻¹ < kappa2 d m := by
    rw [kappa2_def]
    exact inv_strictAnti₀ (HFun_one_pos hd1 hm₀ hm₂) (hmono (mem_Ici.mpr le_rfl) h1e.le h1e)
  filter_upwards [hmem, Ioo_mem_nhdsLT hHe_lt] with κ hκ hκe
  have hη1 := one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2
  have hH_lt : HFun d m (etaKappa d m κ) < HFun d m (1 + ε / 2) := by
    rw [HFun_etaKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2]
    have := inv_strictAnti₀ (inv_pos.mpr (HFun_pos hd1 hm₀ hm_lt1 h1e)) hκe.1; rwa [inv_inv] at this
  have hη_lt : etaKappa d m κ < 1 + ε / 2 := by
    by_contra hle; push Not at hle; exact (hmono.monotoneOn h1e.le hη1.le hle).not_gt hH_lt
  rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith

/-- In Case ii, `s_κ → s̄` as `κ ↗ κ₂`. -/
theorem tendsto_sKappa_nhdsLT_kappa2_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    Tendsto (sKappa d m) (𝓝[<] (kappa2 d m)) (𝓝 (sBar d m)) := by
  have hd1 : 1 ≤ d := by omega
  rw [← sFun_one_eq_sBar hd1 hm₂]
  exact (((continuousOn_sFun_Ici hd1 hm₂).continuousWithinAt (mem_Ici.mpr le_rfl)).mono_left
    (nhdsWithin_mono 1 Ioi_subset_Ici_self)).comp
    (tendsto_etaKappa_nhdsLT_kappa2_case_ii hd hm₁ hm₂)

/-- In Case iii, `η_κ → +∞` as `κ ↗ κ₁`. -/
theorem tendsto_etaKappa_nhdsLT_kappa1_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : Tendsto (etaKappa d m) (𝓝[<] (kappa1 d m)) atTop := by
  have hmem := Ioo_mem_nhdsLT (kappa2_lt_kappa1 hd hm₀ hm)
  exact tendsto_etaKappa_atTop_of_anti hd hm₀ hm
    (eventually_of_mem hmem fun _ hκ ↦ one_lt_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2)
    (eventually_of_mem hmem fun _ hκ ↦ HFun_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2)

/-- In Case iii, `s_κ → 0` as `κ ↗ κ₁`. -/
theorem tendsto_sKappa_nhdsLT_kappa1_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : Tendsto (sKappa d m) (𝓝[<] (kappa1 d m)) (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hm₁ : m < 1 := lt_trans (lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega)))
    (by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))])
  exact (tendsto_sFun_atTop hd1 hm₁).comp (tendsto_etaKappa_nhdsLT_kappa1_case_iii hd hm₀ hm)

/-- In Case iii, `λ_κ → λ_uni` as `κ ↗ κ₁`. -/
theorem tendsto_lambdaKappa_nhdsLT_kappa1_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    Tendsto (lambdaKappa d m) (𝓝[<] (kappa1 d m)) (𝓝 (lambdaUni d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₁ : m < 1 := lt_trans (lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega)))
    (by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))])
  exact tendsto_lambdaKappa_of_tendsto_etaKappa hd1 hm₀ hm₁
    (tendsto_etaKappa_nhdsLT_kappa1_case_iii hd hm₀ hm)
    (eventually_of_mem (Ioo_mem_nhdsLT (kappa2_lt_kappa1 hd hm₀ hm)) fun _ hκ ↦
      HFun_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2)

/-- In Case iii, `η_κ ↘ 1` as `κ ↘ κ₂`. -/
theorem tendsto_etaKappa_nhdsGT_kappa2_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    Tendsto (etaKappa d m) (𝓝[>] (kappa2 d m)) (𝓝[>] 1) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ : m < 1 - 2 / (d : ℝ) := lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega))
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  have hanti := HFun_strictAntiOn_Ici (by omega) hm₀ hm
  have hmem := Ioo_mem_nhdsGT (kappa2_lt_kappa1 hd hm₀ hm)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    eventually_of_mem hmem fun _ hκ ↦ one_lt_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2⟩
  have h1e : 1 < 1 + ε / 2 := by linarith
  have hκ2_lt : kappa2 d m < (HFun d m (1 + ε / 2))⁻¹ := by
    rw [kappa2_def]
    exact inv_strictAnti₀ (HFun_pos hd1 hm₀ hm_lt1 h1e) (hanti (mem_Ici.mpr le_rfl) h1e.le h1e)
  filter_upwards [hmem, Ioo_mem_nhdsGT hκ2_lt] with κ hκ hκe
  have hη1 := one_lt_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2
  have hHe_lt : HFun d m (1 + ε / 2) < HFun d m (etaKappa d m κ) := by
    rw [HFun_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2]
    have := inv_strictAnti₀ ((kappa2_pos hd1 hm₀ hm₂).trans hκ.1) hκe.2; rwa [inv_inv] at this
  have hη_lt : etaKappa d m κ < 1 + ε / 2 := by
    by_contra hle; push Not at hle; exact (hanti.antitoneOn h1e.le hη1.le hle).not_gt hHe_lt
  rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith

/-- In Case iii, `s_κ → s̄` as `κ ↘ κ₂`. -/
theorem tendsto_sKappa_nhdsGT_kappa2_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    Tendsto (sKappa d m) (𝓝[>] (kappa2 d m)) (𝓝 (sBar d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ : m < 1 - 2 / (d : ℝ) := lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega))
  rw [← sFun_one_eq_sBar hd1 hm₂]
  exact (((continuousOn_sFun_Ici hd1 hm₂).continuousWithinAt (mem_Ici.mpr le_rfl)).mono_left
    (nhdsWithin_mono 1 Ioi_subset_Ici_self)).comp
    (tendsto_etaKappa_nhdsGT_kappa2_case_iii hd hm₀ hm)

end Papers.arxiv_2512_18358

end
