module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.CompletelyMonotone.SectorialStieltjes
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Nontangential Sector Asymptotics and Multidimensional Stieltjes Moment Problems

Nontangential sector filters $z \widehat{\to} \infty$ in one and $n$ complex variables, an
inverse-power Laurent asymptotic expansion calculus along general filters with reciprocal
convolution inversion, the one-dimensional and multidimensional Stieltjes moment problems and
Stieltjes transforms with Hamburger–Nevanlinna asymptotic expansions, and the main-diagonal
($d_0$) and shifted-diagonal ($d_{j_1, \dots, j_n}$) sequence reductions (`arXiv:2501.05853v1`).

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `nontangentialSector`, `nontangentialFilter`, `multidimNontangentialSector`,
  `multidimNontangentialFilter`: 1D and $n$-D nontangential sectors
  $\varepsilon < \arg z_i < \pi - \varepsilon$ and filters $z \widehat{\to} \infty$.
* `invPowerPartialSum`, `HasInvPowerAsymptotic`, `HasInvPowerAsymptotic.unique_moments`,
  `HasInvPowerAsymptotic.inv_expansion_iff`: inverse-power asymptotic expansion calculus along
  general filters and reciprocal Laurent expansion equivalence via truncated Cauchy convolution.
* `HasMomentsUpTo1D`, `HasFullMoments1D`, `stieltjesTransform1D`, `SolvesTruncatedMP1D`,
  `SolvesFullMP1D`, `solvesTruncatedMP1D_stieltjesTransform1D`: 1D Stieltjes moment problem,
  bridge to `TauCeti.RepresentsKacKreinStieltjes`, and nontangential asymptotic expansion.
* `HasMultidimMomentsUpTo`, `HasFullMultidimMoments`, `multidimMomentFunctional`,
  `stieltjesTransformMultidimTilde`, `stieltjesTransformMultidim`, `multiIndicesOfDeg`,
  `multidimPartialSum`, `multidimNormScale`, `SolvesMultidimTruncatedMP`,
  `SolvesMultidimFullMP`, `solvesMultidimTruncatedMP_stieltjesTransformMultidim`:
  multidimensional moment functional $\mathfrak{S}$ and $n$-variate Stieltjes transforms.
* `IsMainDiagonalSeq`, `d0AssocSeq`, `SolvesD0TruncatedMP`, `SolvesD0FullMP`,
  `multidimPartialSum_eq_d0`, `IsValidDiagShift`, `IsShiftedDiagonalSeq`, `shiftedDiagAssocSeq`,
  `SolvesShiftedDiagTruncatedMP`, `solvesShiftedDiagTruncatedMP_iff_mul_prod_pow`,
  `SolvesShiftedDiagFullMP`: $d_0$- and $d_{j_1, \dots, j_n}$-diagonal reductions.

## Source correspondence

`Multdim_1.tex` (`arXiv:2501.05853v1`):
* Section 1 (`\eqref{int1}`, `\eqref{int3}`, `\eqref{14.int.th_1}`, problem $MP(\mathbf{s}, \ell)$).
* Section 1.1 (`\eqref{14.2.1}`, `\eqref{14.2.3S}`, `\eqref{20.int. st tr.1}`, `\eqref{20.2.2}`,
  `\eqref{20.2.3}`, `\eqref{20.2.3wq}`).
* Section 2 (`\eqref{20.3.1}`, `\eqref{20.3.2}`, `\eqref{20.3.3}`, `\eqref{20.3.4}`,
  `\eqref{20.3.eert_3}`).
* Section 3 (`\label{20p.def4.1}`, `\eqref{20p.4.1}`, `\eqref{20p.4.1Xqw}`, `\eqref{20p.4.2}`,
  `\eqref{20p.4.3}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Nontangential Sectors and Filters in 1D and $n$-D -/

/-- The open upper-half-plane sector of points $z \in \mathbb{C}$ satisfying
$\varepsilon < \arg z < \pi - \varepsilon$ for nontangential approach $z \widehat{\to} \infty$. -/
def nontangentialSector (ε : ℝ) : Set ℂ := {z : ℂ | ε < z.arg ∧ z.arg < Real.pi - ε}
theorem nontangentialSector_def (ε : ℝ) :
    nontangentialSector ε = {z : ℂ | ε < z.arg ∧ z.arg < Real.pi - ε} := by rfl
@[simp, grind =] theorem mem_nontangentialSector_iff {ε : ℝ} {z : ℂ} :
    z ∈ nontangentialSector ε ↔ ε < z.arg ∧ z.arg < Real.pi - ε := Iff.rfl

/-- For $\varepsilon \in (0, \pi / 2)$, membership in `nontangentialSector ε` is equivalent to the
cone inequality $\|z\| \sin \varepsilon < \mathrm{Im}\, z$. -/
theorem mem_nontangentialSector_iff_norm_mul_sin_lt_im {ε : ℝ}
    (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) {z : ℂ} :
    z ∈ nontangentialSector ε ↔ ‖z‖ * Real.sin ε < z.im := by
  constructor
  · rintro ⟨h1, h2⟩
    have hz0 : z ≠ 0 := by rintro rfl; rw [arg_zero] at h1; linarith
    rw [← norm_mul_sin_arg z]
    refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.mpr hz0)
    rcases le_or_gt z.arg (Real.pi / 2) with hle | hgt
    · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle h1
    · rw [← Real.sin_pi_sub z.arg]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · intro him
    have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
    have him_pos : 0 < z.im := lt_of_le_of_lt (mul_nonneg (norm_nonneg z) hsinε.le) him
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at him_pos
    rw [← norm_mul_sin_arg z] at him
    have hsin_lt : Real.sin ε < Real.sin z.arg := lt_of_mul_lt_mul_left him hnorm.le
    have harg_pos : 0 < z.arg := lt_of_not_ge fun hle ↦ hle.eq_or_lt.elim
      (fun h0 ↦ by rw [h0, Real.sin_zero] at hsin_lt; linarith)
      fun hlt ↦ by linarith [Real.sin_neg_of_neg_of_neg_pi_lt hlt (neg_pi_lt_arg z)]
    have harg_lt_pi : z.arg < Real.pi := (arg_le_pi z).eq_or_lt.elim
      (fun hpi ↦ by rw [hpi, Real.sin_pi] at hsin_lt; linarith) id
    refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
    · linarith [Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hεpi.le hle]
    · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hεpi.le
        (show Real.pi - z.arg ≤ ε by linarith)
      rw [Real.sin_pi_sub] at h1; linarith

/-- Every point of `nontangentialSector ε` ($\varepsilon > 0$) has positive imaginary part. -/
theorem im_pos_of_mem_nontangentialSector {ε : ℝ} (hε0 : 0 < ε) {z : ℂ}
    (hz : z ∈ nontangentialSector ε) : 0 < z.im := by
  have hεpi : ε < Real.pi / 2 := by linarith [hz.1, hz.2]
  have him := (mem_nontangentialSector_iff_norm_mul_sin_lt_im hε0 hεpi).mp hz
  exact lt_of_le_of_lt
    (mul_nonneg (norm_nonneg z) (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)).le) him

/-- Every point of `nontangentialSector ε` ($\varepsilon > 0$) is nonzero. -/
theorem ne_zero_of_mem_nontangentialSector {ε : ℝ} (hε0 : 0 < ε) {z : ℂ}
    (hz : z ∈ nontangentialSector ε) : z ≠ 0 :=
  fun h0 ↦ by simpa [h0] using im_pos_of_mem_nontangentialSector hε0 hz

/-- Every point of `nontangentialSector ε` ($\varepsilon > 0$) lies in
$\mathbb{C} \setminus [0, \infty)$. -/
theorem mem_extNonnegReals_of_mem_nontangentialSector {ε : ℝ} (hε0 : 0 < ε) {z : ℂ}
    (hz : z ∈ nontangentialSector ε) : z ∈ TauCeti.extNonnegReals :=
  TauCeti.mem_extNonnegReals_of_im_ne_zero (im_pos_of_mem_nontangentialSector hε0 hz).ne'

/-- The nontangential filter $z \widehat{\to} \infty$ at opening angle $\varepsilon$, defined as
$\|z\| \to \infty$ restricted to `nontangentialSector ε`. -/
def nontangentialFilter (ε : ℝ) : Filter ℂ :=
  Filter.atTop.comap norm ⊓ Filter.principal (nontangentialSector ε)
theorem nontangentialFilter_def (ε : ℝ) :
    nontangentialFilter ε =
      Filter.atTop.comap norm ⊓ Filter.principal (nontangentialSector ε) := by rfl

/-- `nontangentialFilter ε` is countably generated. -/
instance instIsCountablyGeneratedNontangentialFilter (ε : ℝ) :
    (nontangentialFilter ε).IsCountablyGenerated := by
  rw [nontangentialFilter_def]; infer_instance

/-- Membership in `nontangentialSector ε` holds eventually along `nontangentialFilter ε`. -/
theorem eventually_mem_nontangentialSector (ε : ℝ) :
    ∀ᶠ z in nontangentialFilter ε, z ∈ nontangentialSector ε :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

/-- For $\varepsilon \in (0, \pi / 2)$, `nontangentialFilter ε` is `NeBot`, witnessed along
$r \mapsto i r$ as $r \to +\infty$. -/
theorem nontangentialFilter_neBot {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    (nontangentialFilter ε).NeBot := by
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * I) atTop (nontangentialFilter ε) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_id.congr' ?_), tendsto_principal.mpr ?_⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; simp [abs_of_nonneg hr]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [mem_nontangentialSector_iff_norm_mul_sin_lt_im hε0 hεpi]
      have hsin1 : Real.sin ε < 1 := Real.sin_pi_div_two ▸
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hεpi
      simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_I, mul_one,
        mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero]
      nlinarith
  exact htend.neBot

/-- Along `nontangentialFilter ε`, the complex norm tends to $+\infty$. -/
theorem tendsto_norm_nontangentialFilter (ε : ℝ) : Tendsto norm (nontangentialFilter ε) atTop :=
  tendsto_comap.mono_left inf_le_left

/-- The $n$-dimensional product nontangential sector
$\{z \in \mathbb{C}^n \mid \forall i,\, \varepsilon < \arg z_i < \pi - \varepsilon\}$. -/
def multidimNontangentialSector (n : ℕ) (ε : ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ i, z i ∈ nontangentialSector ε}
theorem multidimNontangentialSector_def (n : ℕ) (ε : ℝ) :
    multidimNontangentialSector n ε = {z | ∀ i, z i ∈ nontangentialSector ε} := by rfl
@[simp, grind =] theorem mem_multidimNontangentialSector_iff {n : ℕ} {ε : ℝ} {z : Fin n → ℂ} :
    z ∈ multidimNontangentialSector n ε ↔ ∀ i, z i ∈ nontangentialSector ε := Iff.rfl

/-- The $n$-dimensional product nontangential filter $z_i \widehat{\to} \infty$ for all $i$. -/
def multidimNontangentialFilter (n : ℕ) (ε : ℝ) : Filter (Fin n → ℂ) :=
  Filter.pi fun _ : Fin n ↦ nontangentialFilter ε
theorem multidimNontangentialFilter_def (n : ℕ) (ε : ℝ) :
    multidimNontangentialFilter n ε = Filter.pi fun _ : Fin n ↦ nontangentialFilter ε := by rfl

/-- `multidimNontangentialFilter n ε` is countably generated. -/
instance instIsCountablyGeneratedMultidimNontangentialFilter (n : ℕ) (ε : ℝ) :
    (multidimNontangentialFilter n ε).IsCountablyGenerated := by
  rw [multidimNontangentialFilter_def]; infer_instance

/-- For $\varepsilon \in (0, \pi / 2)$, `multidimNontangentialFilter n ε` is `NeBot`. -/
theorem multidimNontangentialFilter_neBot {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hεpi : ε < Real.pi / 2) : (multidimNontangentialFilter n ε).NeBot :=
  Filter.pi_neBot.mpr fun _ ↦ nontangentialFilter_neBot hε0 hεpi

/-- Membership in `multidimNontangentialSector n ε` holds eventually along
`multidimNontangentialFilter n ε`. -/
theorem eventually_mem_multidimNontangentialSector (n : ℕ) (ε : ℝ) :
    ∀ᶠ z in multidimNontangentialFilter n ε, z ∈ multidimNontangentialSector n ε :=
  eventually_all.mpr fun i ↦
    (tendsto_eval_pi (fun _ : Fin n ↦ nontangentialFilter ε) i).eventually
      (eventually_mem_nontangentialSector ε)

/-- Each coordinate norm $\|z_i\|$ tends to $+\infty$ along `multidimNontangentialFilter n ε`. -/
theorem tendsto_norm_coord_multidimNontangentialFilter {n : ℕ} (ε : ℝ) (i : Fin n) :
    Tendsto (fun z : Fin n → ℂ ↦ ‖z i‖) (multidimNontangentialFilter n ε) atTop :=
  (tendsto_norm_nontangentialFilter ε).comp
    (tendsto_eval_pi (fun _ : Fin n ↦ nontangentialFilter ε) i)

/-- For $n \ge 1$, the product norm $\|\prod_{i=1}^n z_i\|$ tends to $+\infty$ along
`multidimNontangentialFilter n ε`. -/
theorem tendsto_norm_prod_multidimNontangentialFilter {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    Tendsto (fun z : Fin n → ℂ ↦ ‖∏ i, z i‖) (multidimNontangentialFilter n ε) atTop := by
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 : ∀ᶠ z : Fin n → ℂ in multidimNontangentialFilter n ε, ∀ i : Fin n, 1 ≤ ‖z i‖ :=
    eventually_all.mpr fun i ↦
      (tendsto_norm_coord_multidimNontangentialFilter ε i).eventually (eventually_ge_atTop 1)
  refine tendsto_atTop_mono' _ ?_ (tendsto_norm_coord_multidimNontangentialFilter ε i₀)
  filter_upwards [h1] with z hz
  rw [norm_prod, ← Finset.mul_prod_erase Finset.univ (fun i ↦ ‖z i‖) (Finset.mem_univ i₀)]
  have hprod : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, ‖z i‖ :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i _ ↦ hz i
  nlinarith [norm_nonneg (z i₀)]

/-! ### Section 2: General Filter Inverse-Power Asymptotic Calculus -/

/-- The truncated Stieltjes inverse-power partial sum $-\sum_{j=0}^\ell s_j / w^{j + 1}$. -/
def invPowerPartialSum (s : ℕ → ℝ) (ℓ : ℕ) (w : ℂ) : ℂ :=
  - ∑ j ∈ Finset.range (ℓ + 1), (s j : ℂ) / w ^ (j + 1)
theorem invPowerPartialSum_def (s : ℕ → ℝ) (ℓ : ℕ) (w : ℂ) :
    invPowerPartialSum s ℓ w = - ∑ j ∈ Finset.range (ℓ + 1), (s j : ℂ) / w ^ (j + 1) := by rfl
@[simp, grind =] theorem invPowerPartialSum_zero (s : ℕ → ℝ) (w : ℂ) :
    invPowerPartialSum s 0 w = -((s 0 : ℂ) / w) := by simp [invPowerPartialSum]
@[simp, grind =] theorem invPowerPartialSum_succ (s : ℕ → ℝ) (ℓ : ℕ) (w : ℂ) :
    invPowerPartialSum s (ℓ + 1) w = invPowerPartialSum s ℓ w - (s (ℓ + 1) : ℂ) / w ^ (ℓ + 2) := by
  rw [invPowerPartialSum_def, Finset.sum_range_succ, neg_add, ← invPowerPartialSum_def]; ring

theorem invPowerPartialSum_congr {s₁ s₂ : ℕ → ℝ} {ℓ : ℕ} (hs : ∀ j ≤ ℓ, s₁ j = s₂ j) (w : ℂ) :
    invPowerPartialSum s₁ ℓ w = invPowerPartialSum s₂ ℓ w := by
  rw [invPowerPartialSum_def, invPowerPartialSum_def]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j hj ↦ by
    rw [hs j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))])

/-- A function $F \colon \alpha \to \mathbb{C}$ has the inverse-power asymptotic expansion of order
$\ell$ with moment coefficients $s$ in variable $w$ along $\mathcal{F}$ if
$F(x) - \mathrm{invPowerPartialSum}(s, \ell, w(x)) = o(1 / w(x)^{\ell + 1})$ along $\mathcal{F}$. -/
def HasInvPowerAsymptotic {α : Type*} (ℱ : Filter α) (w : α → ℂ) (s : ℕ → ℝ) (ℓ : ℕ)
    (F : α → ℂ) : Prop :=
  (fun x ↦ F x - invPowerPartialSum s ℓ (w x)) =o[ℱ] (fun x ↦ 1 / w x ^ (ℓ + 1))
theorem hasInvPowerAsymptotic_def {α : Type*} (ℱ : Filter α) (w : α → ℂ) (s : ℕ → ℝ) (ℓ : ℕ)
    (F : α → ℂ) : HasInvPowerAsymptotic ℱ w s ℓ F =
      ((fun x ↦ F x - invPowerPartialSum s ℓ (w x)) =o[ℱ] (fun x ↦ 1 / w x ^ (ℓ + 1))) := by rfl
@[simp, grind =] theorem hasInvPowerAsymptotic_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {ℓ : ℕ} {F : α → ℂ} : HasInvPowerAsymptotic ℱ w s ℓ F ↔
      (fun x ↦ F x - invPowerPartialSum s ℓ (w x)) =o[ℱ] (fun x ↦ 1 / w x ^ (ℓ + 1)) := Iff.rfl

private lemma tendsto_inv_pow_nhds_zero {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun x ↦ (w x)⁻¹ ^ d) ℱ (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 : Tendsto (fun x ↦ ‖w x‖⁻¹ ^ d) ℱ (𝓝 (0 ^ d)) := (tendsto_inv_atTop_zero.comp hw).pow d
  rw [zero_pow (Nat.ne_of_gt hd)] at h2
  exact h2.congr fun _ ↦ by simp

private lemma eventually_norm_ge_one_and_ne_zero {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) : ∀ᶠ x in ℱ, 1 ≤ ‖w x‖ ∧ w x ≠ 0 := by
  filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
  exact ⟨hx, fun h0 ↦ by simp [h0] at hx; linarith⟩

namespace HasInvPowerAsymptotic

/-- Filter monotonicity for `HasInvPowerAsymptotic`. -/
theorem mono_filter {α : Type*} {ℱ₁ ℱ₂ : Filter α} {w : α → ℂ} {s : ℕ → ℝ} {ℓ : ℕ} {F : α → ℂ}
    (h : HasInvPowerAsymptotic ℱ₂ w s ℓ F) (hℱ : ℱ₁ ≤ ℱ₂) : HasInvPowerAsymptotic ℱ₁ w s ℓ F :=
  h.mono hℱ

/-- Order monotonicity for `HasInvPowerAsymptotic` under $\|w(x)\| \to \infty$. -/
theorem mono {α : Type*} {ℱ : Filter α} {w : α → ℂ} {s : ℕ → ℝ} {m ℓ : ℕ} {F : α → ℂ}
    (h : HasInvPowerAsymptotic ℱ w s ℓ F) (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop)
    (hmℓ : m ≤ ℓ) : HasInvPowerAsymptotic ℱ w s m F := by
  rw [hasInvPowerAsymptotic_iff] at h ⊢
  have h_bigO : (fun x ↦ 1 / w x ^ (ℓ + 1)) =O[ℱ] (fun x ↦ 1 / w x ^ (m + 1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_norm_ge_one_and_ne_zero hw] with x ⟨hx1, _⟩
    simp only [norm_div, norm_one, norm_pow, one_mul]
    exact one_div_le_one_div_of_le (pow_pos (by positivity) _)
      (pow_le_pow_right₀ hx1 (Nat.add_le_add_right hmℓ 1))
  have htail : (fun x ↦ invPowerPartialSum s ℓ (w x) - invPowerPartialSum s m (w x)) =o[ℱ]
      (fun x ↦ 1 / w x ^ (m + 1)) := by
    have hsplit : ∀ x, invPowerPartialSum s ℓ (w x) - invPowerPartialSum s m (w x) =
        ∑ j ∈ Finset.Ico (m + 1) (ℓ + 1), -((s j : ℂ) / w x ^ (j + 1)) := fun x ↦ by
      rw [invPowerPartialSum_def, invPowerPartialSum_def,
        ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hmℓ 1), Finset.sum_neg_distrib]
      ring
    simp_rw [hsplit]
    refine IsLittleO.fun_sum fun j hj ↦ ?_
    have hd : 1 ≤ j - m := by have := (Finset.mem_Ico.mp hj).1; omega
    have ht0 : (fun x ↦ -((s j : ℂ) * (w x)⁻¹ ^ (j - m))) =o[ℱ] (fun _ : α ↦ (1 : ℂ)) :=
      (isLittleO_one_iff ℂ).mpr
        (by simpa using ((tendsto_inv_pow_nhds_zero hw hd).const_mul (s j : ℂ)).neg)
    refine (ht0.mul_isBigO (isBigO_refl (fun x ↦ 1 / w x ^ (m + 1)) ℱ)).congr' ?_
      (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [eventually_norm_ge_one_and_ne_zero hw] with x ⟨_, hne⟩
    have hpow : w x ^ (j + 1) = w x ^ (j - m) * w x ^ (m + 1) := by
      rw [← pow_add]; congr 1; have := (Finset.mem_Ico.mp hj).1; omega
    rw [hpow, inv_pow]; field_simp [hne]
  exact ((h.trans_isBigO h_bigO).add htail).congr_left fun _ ↦ by ring

/-- Congruence of `HasInvPowerAsymptotic` in the moment coefficients up to order $\ell$. -/
theorem congr_moments {α : Type*} {ℱ : Filter α} {w : α → ℂ} {s₁ s₂ : ℕ → ℝ} {ℓ : ℕ} {F : α → ℂ}
    (h : HasInvPowerAsymptotic ℱ w s₁ ℓ F) (hs : ∀ j ≤ ℓ, s₁ j = s₂ j) :
    HasInvPowerAsymptotic ℱ w s₂ ℓ F :=
  (hasInvPowerAsymptotic_iff.mp h).congr_left fun x ↦ by rw [invPowerPartialSum_congr hs]

/-- Congruence of `HasInvPowerAsymptotic` under eventual equality along $\mathcal{F}$. -/
theorem eventuallyEq {α : Type*} {ℱ : Filter α} {w : α → ℂ} {s : ℕ → ℝ} {ℓ : ℕ} {F₁ F₂ : α → ℂ}
    (h : HasInvPowerAsymptotic ℱ w s ℓ F₁) (hF : F₁ =ᶠ[ℱ] F₂) :
    HasInvPowerAsymptotic ℱ w s ℓ F₂ :=
  (hasInvPowerAsymptotic_iff.mp h).congr' (hF.mono fun _ hx ↦ by dsimp only; rw [hx])
    EventuallyEq.rfl

/-- Uniqueness of moments: if `ℱ.NeBot` and $\|w(x)\| \to \infty$, a function $F$ admits at most
one moment sequence up to order $\ell$. -/
theorem unique_moments {α : Type*} {ℱ : Filter α} [ℱ.NeBot] {w : α → ℂ} {s₁ s₂ : ℕ → ℝ} {ℓ : ℕ}
    {F : α → ℂ} (h₁ : HasInvPowerAsymptotic ℱ w s₁ ℓ F) (h₂ : HasInvPowerAsymptotic ℱ w s₂ ℓ F)
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) : ∀ j ≤ ℓ, s₁ j = s₂ j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have h₁j := hasInvPowerAsymptotic_iff.mp (h₁.mono hw hj)
    have h₂j := hasInvPowerAsymptotic_iff.mp (h₂.mono hw hj)
    have hdiff : (fun x ↦ invPowerPartialSum s₂ j (w x) - invPowerPartialSum s₁ j (w x)) =o[ℱ]
        (fun x ↦ 1 / w x ^ (j + 1)) := (h₁j.sub h₂j).congr_left fun _ ↦ by ring
    have hsimp : ∀ x, invPowerPartialSum s₂ j (w x) - invPowerPartialSum s₁ j (w x) =
        ((s₁ j - s₂ j : ℝ) : ℂ) * (1 / w x ^ (j + 1)) := fun x ↦ by
      rw [invPowerPartialSum_def, invPowerPartialSum_def, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_congr rfl fun k hk ↦ by
          have hklt := Finset.mem_range.mp hk; rw [← ih k hklt (hklt.le.trans hj)], ofReal_sub]
      ring
    simp_rw [hsimp] at hdiff
    by_contra hne
    have hpos : 0 < |s₁ j - s₂ j| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    obtain ⟨x, hx1, _, hwx_ne⟩ :=
      ((hdiff.def hpos).and (eventually_norm_ge_one_and_ne_zero hw)).exists
    have hgnz : 0 < ‖1 / w x ^ (j + 1)‖ := norm_pos_iff.mpr (one_div_ne_zero (pow_ne_zero _ hwx_ne))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hx1; nlinarith

private lemma invPowerPartialSum_eq_leading_of_zero_lt {s : ℕ → ℝ} {ν : ℕ} (hν1 : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (u : ℂ) :
    invPowerPartialSum s (ν - 1) u = -((s (ν - 1) : ℂ) / u ^ ν) := by
  rw [invPowerPartialSum_def, Finset.sum_range_succ,
    Finset.sum_eq_zero fun j hj ↦ by simp [hzero j (Finset.mem_range.mp hj)], zero_add,
    show ν - 1 + 1 = ν by omega]

private lemma inv_isBigO_pow_of_leading {α : Type*} {ℱ : Filter α} {w : α → ℂ} {s : ℕ → ℝ}
    {ν ℓ : ℕ} {F : α → ℂ} (h : HasInvPowerAsymptotic ℱ w s ℓ F)
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (hν1 : 1 ≤ ν) (hνℓ : ν - 1 ≤ ℓ)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    (∀ᶠ x in ℱ, F x ≠ 0) ∧ (fun x ↦ (F x)⁻¹) =O[ℱ] (fun x ↦ w x ^ ν) := by
  have h' := hasInvPowerAsymptotic_iff.mp (h.mono hw hνℓ)
  have hpos : 0 < |s (ν - 1)| / 2 := half_pos (abs_pos.mpr hne)
  have hev : ∀ᶠ x in ℱ, (|s (ν - 1)| / 2) * ‖w x ^ ν‖⁻¹ ≤ ‖F x‖ ∧ w x ≠ 0 := by
    filter_upwards [h'.def hpos, eventually_norm_ge_one_and_ne_zero hw] with x hx ⟨_, hwx⟩
    rw [invPowerPartialSum_eq_leading_of_zero_lt hν1 hzero, show ν - 1 + 1 = ν by omega] at hx
    have htri : ‖-((s (ν - 1) : ℂ) / w x ^ ν)‖ ≤
        ‖F x - -((s (ν - 1) : ℂ) / w x ^ ν)‖ + ‖F x‖ := by
      have h1 := norm_add_le (F x - -((s (ν - 1) : ℂ) / w x ^ ν)) (-F x)
      rw [show F x - -((s (ν - 1) : ℂ) / w x ^ ν) + -F x = (s (ν - 1) : ℂ) / w x ^ ν by ring,
        norm_neg] at h1
      rwa [norm_neg]
    simp only [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, one_div, norm_inv]
      at htri hx
    rw [div_eq_mul_inv] at htri; exact ⟨by linarith, hwx⟩
  have hFne : ∀ᶠ x in ℱ, F x ≠ 0 := by
    filter_upwards [hev] with x ⟨hle, hwx⟩ hF0
    have hpow : 0 < ‖w x ^ ν‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (pow_ne_zero _ hwx))
    rw [hF0, norm_zero] at hle; nlinarith
  refine ⟨hFne, IsBigO.of_bound (2 / |s (ν - 1)|) ?_⟩
  filter_upwards [hev, hFne] with x ⟨hle, hwx⟩ hFx
  have hpow_pos : 0 < ‖w x ^ ν‖ := norm_pos_iff.mpr (pow_ne_zero _ hwx)
  have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx
  have hs_pos : 0 < |s (ν - 1)| := abs_pos.mpr hne
  rw [norm_inv, inv_le_iff_one_le_mul₀ hFx_pos]
  calc
    1 = (2 / |s (ν - 1)|) * ((|s (ν - 1)| / 2) * (‖w x ^ ν‖ * ‖w x ^ ν‖⁻¹)) := by
      rw [mul_inv_cancel₀ hpow_pos.ne']; field_simp [hs_pos.ne']
    _ = 2 / |s (ν - 1)| * ‖w x ^ ν‖ * (|s (ν - 1)| / 2 * ‖w x ^ ν‖⁻¹) := by ring
    _ ≤ 2 / |s (ν - 1)| * ‖w x ^ ν‖ * ‖F x‖ := by gcongr

/-- If $s_0 = \dots = s_{\nu - 2} = 0$ and $s_{\nu - 1} \ne 0$ with $1 \le \nu$ and
$\nu - 1 \le \ell$, any function admitting `HasInvPowerAsymptotic ℱ w s ℓ F` with
$\|w(x)\| \to \infty$ is eventually nonzero along $\mathcal{F}$. -/
theorem eventually_ne_zero {α : Type*} {ℱ : Filter α} {w : α → ℂ} {s : ℕ → ℝ} {ν ℓ : ℕ}
    {F : α → ℂ} (h : HasInvPowerAsymptotic ℱ w s ℓ F) (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop)
    (hν1 : 1 ≤ ν) (hνℓ : ν - 1 ≤ ℓ) (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    ∀ᶠ x in ℱ, F x ≠ 0 :=
  (inv_isBigO_pow_of_leading h hw hν1 hνℓ hzero hne).1

private lemma cauchy_conv_remainder_isLittleO {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s q : ℕ → ℝ} {ν M : ℕ}
    (hq : ∀ m ≤ M, ∑ k ∈ Finset.range (m + 1), q k * s (ν - 1 + (m - k)) =
      if m = 0 then 1 else 0) :
    (fun x ↦ (∑ k ∈ Finset.range (M + 1), (q k : ℂ) / w x ^ k) *
        (∑ r ∈ Finset.range (M + 1), (s (ν - 1 + r) : ℂ) / w x ^ r) - 1) =o[ℱ]
      (fun x ↦ 1 / w x ^ M) := by
  let S := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  let Slow := S.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ M)
  let Shigh := S.filter (fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 ≤ M)
  have hident : ∀ u : ℂ,
      (∑ k ∈ Finset.range (M + 1), (q k : ℂ) / u ^ k) *
          (∑ r ∈ Finset.range (M + 1), (s (ν - 1 + r) : ℂ) / u ^ r) - 1 =
        ∑ p ∈ Shigh, ((q p.1 * s (ν - 1 + p.2) : ℝ) : ℂ) / u ^ (p.1 + p.2) := fun u ↦ by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    simp_rw [show ∀ p : ℕ × ℕ, ((q p.1 : ℂ) / u ^ p.1) * ((s (ν - 1 + p.2) : ℂ) / u ^ p.2) =
      ((q p.1 * s (ν - 1 + p.2) : ℝ) : ℂ) / u ^ (p.1 + p.2) from fun p ↦ by
        rw [ofReal_mul, pow_add]; ring]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ M)]
    suffices hlow : (∑ p ∈ Slow, ((q p.1 * s (ν - 1 + p.2) : ℝ) : ℂ) / u ^ (p.1 + p.2)) = 1 by
      change (∑ p ∈ Slow, _) + (∑ p ∈ Shigh, _) - 1 = _; rw [hlow]; ring
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (M + 1))
      (g := fun p : ℕ × ℕ ↦ p.1 + p.2) (fun p hp ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2))]
    have hfib : ∀ m ∈ Finset.range (M + 1),
        (∑ p ∈ Slow with p.1 + p.2 = m,
          ((q p.1 * s (ν - 1 + p.2) : ℝ) : ℂ) / u ^ (p.1 + p.2)) =
          if m = 0 then (1 : ℂ) else 0 := fun m hm ↦ by
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hbij : (∑ p ∈ Slow with p.1 + p.2 = m,
            ((q p.1 * s (ν - 1 + p.2) : ℝ) : ℂ) / u ^ (p.1 + p.2)) =
          (∑ k ∈ Finset.range (m + 1), ((q k * s (ν - 1 + (m - k)) : ℝ) : ℂ)) / u ^ m := by
        rw [Finset.sum_div]
        refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
        · intro p hp; have := (Finset.mem_filter.mp hp).2; exact Finset.mem_range.mpr (by omega)
        · intro p₁ hp₁ p₂ hp₂ heq
          have h₁ := (Finset.mem_filter.mp hp₁).2; have h₂ := (Finset.mem_filter.mp hp₂).2
          ext <;> omega
        · intro k hk
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact ⟨(k, m - k), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩, by omega⟩, by omega⟩, rfl⟩
        · intro p hp
          have hsum := (Finset.mem_filter.mp hp).2
          rw [hsum, show p.2 = m - p.1 by omega]
      rw [hbij, ← ofReal_sum, hq m hmM]; split_ifs with hm0 <;> simp [hm0]
    rw [Finset.sum_congr rfl hfib, Finset.sum_ite_eq' (Finset.range (M + 1)) 0]; simp
  simp_rw [hident]
  refine IsLittleO.fun_sum fun p hp ↦ ?_
  have hd : 1 ≤ p.1 + p.2 - M := by have := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2; omega
  have ht0 : (fun x ↦ ((q p.1 * s (ν - 1 + p.2) : ℝ) : ℂ) * (w x)⁻¹ ^ (p.1 + p.2 - M)) =o[ℱ]
      (fun _ : α ↦ (1 : ℂ)) :=
    (isLittleO_one_iff ℂ).mpr
      (by simpa using (tendsto_inv_pow_nhds_zero hw hd).const_mul _)
  refine (ht0.mul_isBigO (isBigO_refl (fun x ↦ 1 / w x ^ M) ℱ)).congr' ?_
    (Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [eventually_norm_ge_one_and_ne_zero hw] with x ⟨_, hwx⟩
  have hpow : w x ^ (p.1 + p.2) = w x ^ (p.1 + p.2 - M) * w x ^ M := by
    rw [← pow_add]; congr 1; have := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2; omega
  rw [hpow, inv_pow]; field_simp [hwx]

private lemma invPowerPartialSum_shifted_eq {s : ℕ → ℝ} {ν M : ℕ} (hν1 : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (u : ℂ) :
    invPowerPartialSum s (ν - 1 + M) u =
      -(1 / u ^ ν) * ∑ r ∈ Finset.range (M + 1), (s (ν - 1 + r) : ℂ) / u ^ r := by
  rw [invPowerPartialSum_def, show ν - 1 + M + 1 = (ν - 1) + (M + 1) by omega,
    Finset.sum_range_add, Finset.sum_eq_zero fun j hj ↦ by simp [hzero j (Finset.mem_range.mp hj)],
    zero_add, neg_mul, one_div, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [show ν - 1 + r + 1 = ν + r by omega, pow_add]; ring

private lemma poly_inv_sum_isBigO_one {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (c : ℕ → ℝ) (M : ℕ) :
    (fun x ↦ ∑ k ∈ Finset.range (M + 1), (c k : ℂ) / w x ^ k) =O[ℱ] (fun _ : α ↦ (1 : ℂ)) := by
  refine IsBigO.of_bound (∑ k ∈ Finset.range (M + 1), |c k|) ?_
  filter_upwards [eventually_norm_ge_one_and_ne_zero hw] with x ⟨hx1, _⟩
  rw [norm_one, mul_one]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ hx1)

/-- Forward reciprocal Laurent expansion: if $F$ admits the inverse-power expansion of order
$\nu - 1 + M$ with leading index $\nu - 1$ ($s_{\nu - 1} \ne 0$) and $q$ satisfies the truncated
Cauchy convolution identity against $s$, then $F$ is eventually nonzero and $F(x)^{-1}$ admits the
Laurent expansion $-\sum_{k=0}^M q_k w(x)^{\nu - k} + o(w(x)^{\nu - M})$. -/
theorem inv_expansion {α : Type*} {ℱ : Filter α} {w : α → ℂ} {s q : ℕ → ℝ} {ν M : ℕ} {F : α → ℂ}
    (h : HasInvPowerAsymptotic ℱ w s (ν - 1 + M) F)
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (hν1 : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hq : ∀ m ≤ M, ∑ k ∈ Finset.range (m + 1), q k * s (ν - 1 + (m - k)) =
      if m = 0 then 1 else 0) :
    (∀ᶠ x in ℱ, F x ≠ 0) ∧
      (fun x ↦ (F x)⁻¹ + ∑ k ∈ Finset.range (M + 1), (q k : ℂ) * w x ^ ν / w x ^ k) =o[ℱ]
        (fun x ↦ w x ^ ν / w x ^ M) := by
  obtain ⟨hFne, hFinv_O⟩ := inv_isBigO_pow_of_leading h hw hν1 (Nat.le_add_right _ _) hzero hne
  refine ⟨hFne, ?_⟩
  let B : α → ℂ := fun x ↦ ∑ k ∈ Finset.range (M + 1), (q k : ℂ) / w x ^ k
  let A : α → ℂ := fun x ↦ ∑ r ∈ Finset.range (M + 1), (s (ν - 1 + r) : ℂ) / w x ^ r
  have hR := cauchy_conv_remainder_isLittleO hw hq
  have hB_O : B =O[ℱ] (fun _ : α ↦ (1 : ℂ)) := poly_inv_sum_isBigO_one hw q M
  have hΔ : (fun x ↦ F x - invPowerPartialSum s (ν - 1 + M) (w x)) =o[ℱ]
      (fun x ↦ 1 / w x ^ (ν + M)) := by
    simpa [hasInvPowerAsymptotic_iff, show ν - 1 + M + 1 = ν + M by omega] using h
  have ht1 : (fun x ↦ -(F x)⁻¹ * (B x * A x - 1)) =o[ℱ] (fun x ↦ w x ^ ν / w x ^ M) :=
    (hFinv_O.neg_left.mul_isLittleO hR).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by
      ring)
  have ht2 : (fun x ↦ (F x)⁻¹ * ((F x - invPowerPartialSum s (ν - 1 + M) (w x)) *
      w x ^ ν * B x)) =o[ℱ] (fun x ↦ w x ^ ν / w x ^ M) := by
    have hmid : (fun x ↦ (F x - invPowerPartialSum s (ν - 1 + M) (w x)) * w x ^ ν * B x) =o[ℱ]
        (fun x ↦ 1 / w x ^ M) := by
      refine ((hΔ.mul_isBigO (isBigO_refl (fun x ↦ w x ^ ν) ℱ)).mul_isBigO hB_O).congr'
        EventuallyEq.rfl ?_
      filter_upwards [eventually_norm_ge_one_and_ne_zero hw] with x ⟨_, hwx⟩
      rw [pow_add]; field_simp [hwx]
    exact (hFinv_O.mul_isLittleO hmid).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by
      ring)
  refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hFne, eventually_norm_ge_one_and_ne_zero hw] with x hFx ⟨_, hwx⟩
  have hB_eq : (∑ k ∈ Finset.range (M + 1), (q k : ℂ) * w x ^ ν / w x ^ k) = w x ^ ν * B x := by
    dsimp only [B]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hB_eq, invPowerPartialSum_shifted_eq hν1 hzero (w x)]
  have h1 : (1 / w x ^ ν) * w x ^ ν = 1 := one_div_mul_cancel (pow_ne_zero _ hwx)
  calc
    -(F x)⁻¹ * (B x * A x - 1) + (F x)⁻¹ * ((F x - -(1 / w x ^ ν) * A x) * w x ^ ν * B x)
      = (F x)⁻¹ * (1 - B x * A x + F x * w x ^ ν * B x + ((1 / w x ^ ν) * w x ^ ν) * A x * B x) :=
        by ring
    _ = (F x)⁻¹ + (F x)⁻¹ * F x * (w x ^ ν * B x) := by rw [h1]; ring
    _ = (F x)⁻¹ + w x ^ ν * B x := by rw [inv_mul_cancel₀ hFx, one_mul]

/-- Converse reciprocal Laurent expansion: if $F$ is eventually nonzero and $F(x)^{-1}$ admits
the Laurent expansion $-\sum_{k=0}^M q_k w(x)^{\nu - k} + o(w(x)^{\nu - M})$ where $q$ satisfies
the truncated Cauchy convolution identity against $s$, then $F$ satisfies
`HasInvPowerAsymptotic ℱ w s (ν - 1 + M) F`. -/
theorem of_inv_expansion {α : Type*} {ℱ : Filter α} {w : α → ℂ} {s q : ℕ → ℝ} {ν M : ℕ}
    {F : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (hν1 : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0)
    (hq : ∀ m ≤ M, ∑ k ∈ Finset.range (m + 1), q k * s (ν - 1 + (m - k)) =
      if m = 0 then 1 else 0)
    (hFne : ∀ᶠ x in ℱ, F x ≠ 0)
    (hinv : (fun x ↦ (F x)⁻¹ + ∑ k ∈ Finset.range (M + 1), (q k : ℂ) * w x ^ ν / w x ^ k) =o[ℱ]
      (fun x ↦ w x ^ ν / w x ^ M)) :
    HasInvPowerAsymptotic ℱ w s (ν - 1 + M) F := by
  have hq0_mul : q 0 * s (ν - 1) = 1 := by simpa using hq 0 (Nat.zero_le M)
  have hq0_ne : q 0 ≠ 0 := fun h0 ↦ by simp [h0] at hq0_mul
  let B : α → ℂ := fun x ↦ ∑ k ∈ Finset.range (M + 1), (q k : ℂ) / w x ^ k
  let A : α → ℂ := fun x ↦ ∑ r ∈ Finset.range (M + 1), (s (ν - 1 + r) : ℂ) / w x ^ r
  let E : α → ℂ := fun x ↦ (F x)⁻¹ + ∑ k ∈ Finset.range (M + 1), (q k : ℂ) * w x ^ ν / w x ^ k
  have hB_eq : ∀ x, (∑ k ∈ Finset.range (M + 1), (q k : ℂ) * w x ^ ν / w x ^ k) =
      w x ^ ν * B x := fun x ↦ by
    dsimp only [B]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB_tend : Tendsto B ℱ (𝓝 (q 0 : ℂ)) := by
    have hsplit : B = fun x ↦ (q 0 : ℂ) + ∑ k ∈ Finset.Ico 1 (M + 1), (q k : ℂ) / w x ^ k := by
      ext x; dsimp only [B]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (Nat.zero_le M)),
        Finset.sum_range_one, pow_zero, div_one]
    rw [hsplit]
    have hsum0 : Tendsto (fun x ↦ ∑ k ∈ Finset.Ico 1 (M + 1), (q k : ℂ) / w x ^ k) ℱ (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _ ∈ Finset.Ico 1 (M + 1), (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      simpa [div_eq_mul_inv] using
        (tendsto_inv_pow_nhds_zero hw (Finset.mem_Ico.mp hk).1).const_mul (q k : ℂ)
    simpa using tendsto_const_nhds.add hsum0
  have hF_O : F =O[ℱ] (fun x ↦ 1 / w x ^ ν) := by
    have hpos4 : 0 < |q 0| / 4 := by positivity
    have hB_near := (tendsto_iff_norm_sub_tendsto_zero.mp hB_tend).eventually (gt_mem_nhds hpos4)
    refine IsBigO.of_bound (2 / |q 0|) ?_
    filter_upwards [hFne, eventually_norm_ge_one_and_ne_zero hw, hB_near,
      hinv.def hpos4] with x hFx ⟨hx1, hwx⟩ hBx hEx
    have hB_lb : 3 * |q 0| / 4 ≤ ‖B x‖ := by
      have htri := norm_sub_norm_le (q 0 : ℂ) (B x)
      rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at htri; linarith
    have hE_ub : ‖E x‖ ≤ (|q 0| / 4) * ‖w x ^ ν‖ :=
      hEx.trans (mul_le_mul_of_nonneg_left
        (by simp only [norm_div, norm_pow]; exact div_le_self (by positivity) (one_le_pow₀ hx1))
        (by positivity))
    have hFinv_lb : (|q 0| / 2) * ‖w x ^ ν‖ ≤ ‖F x‖⁻¹ := by
      rw [← norm_inv, show (F x)⁻¹ = E x - w x ^ ν * B x by dsimp only [E]; rw [hB_eq]; ring]
      have htri := norm_sub_norm_le (w x ^ ν * B x) (E x)
      rw [norm_sub_rev, norm_mul] at htri; nlinarith [norm_nonneg (w x ^ ν)]
    have hw_pos : 0 < ‖w x ^ ν‖ := norm_pos_iff.mpr (pow_ne_zero _ hwx)
    have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx
    have hq0_pos : 0 < |q 0| := abs_pos.mpr hq0_ne
    rw [one_div, norm_inv]
    have hmul : 1 ≤ (2 / |q 0|) * (‖F x‖⁻¹ * ‖w x ^ ν‖⁻¹) := by
      calc
        1 = (2 / |q 0|) * (|q 0| / 2) := by field_simp [hq0_pos.ne']
        _ ≤ (2 / |q 0|) * (‖F x‖⁻¹ * ‖w x ^ ν‖⁻¹) :=
          mul_le_mul_of_nonneg_left ((le_mul_inv_iff₀ hw_pos).mpr hFinv_lb) (by positivity)
    calc
      ‖F x‖ = ‖F x‖ * 1 := (mul_one _).symm
      _ ≤ ‖F x‖ * ((2 / |q 0|) * (‖F x‖⁻¹ * ‖w x ^ ν‖⁻¹)) :=
        mul_le_mul_of_nonneg_left hmul hFx_pos.le
      _ = 2 / |q 0| * ‖w x ^ ν‖⁻¹ * (‖F x‖ * ‖F x‖⁻¹) := by ring
      _ = 2 / |q 0| * ‖w x ^ ν‖⁻¹ := by rw [mul_inv_cancel₀ hFx_pos.ne', mul_one]
  have hR := cauchy_conv_remainder_isLittleO hw hq
  have hA_O : A =O[ℱ] (fun _ : α ↦ (1 : ℂ)) := poly_inv_sum_isBigO_one hw (fun r ↦ s (ν - 1 + r)) M
  rw [hasInvPowerAsymptotic_iff, show ν - 1 + M + 1 = ν + M by omega]
  have hpow_inv : ∀ x : α, (1 / w x ^ ν) * (1 / w x ^ M) = 1 / w x ^ (ν + M) := fun x ↦ by
    rw [pow_add]; ring
  have ht1 : (fun x ↦ -F x * (B x * A x - 1)) =o[ℱ] (fun x ↦ 1 / w x ^ (ν + M)) :=
    (hF_O.neg_left.mul_isLittleO hR).congr' EventuallyEq.rfl (Eventually.of_forall hpow_inv)
  have ht2 : (fun x ↦ F x * (E x * (1 / w x ^ ν) * A x)) =o[ℱ] (fun x ↦ 1 / w x ^ (ν + M)) := by
    have hmid : (fun x ↦ E x * (1 / w x ^ ν) * A x) =o[ℱ] (fun x ↦ 1 / w x ^ M) := by
      refine ((hinv.mul_isBigO (isBigO_refl (fun x ↦ 1 / w x ^ ν) ℱ)).mul_isBigO hA_O).congr'
        EventuallyEq.rfl ?_
      filter_upwards [eventually_norm_ge_one_and_ne_zero hw] with x ⟨_, hwx⟩
      field_simp [hwx]
    exact (hF_O.mul_isLittleO hmid).congr' EventuallyEq.rfl (Eventually.of_forall hpow_inv)
  refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hFne, eventually_norm_ge_one_and_ne_zero hw] with x hFx ⟨_, hwx⟩
  rw [invPowerPartialSum_shifted_eq hν1 hzero (w x)]
  have h1 : w x ^ ν * (1 / w x ^ ν) = 1 := mul_one_div_cancel (pow_ne_zero _ hwx)
  have hEx : E x = (F x)⁻¹ + w x ^ ν * B x := by dsimp only [E]; rw [hB_eq]
  calc
    -F x * (B x * A x - 1) + F x * (E x * (1 / w x ^ ν) * A x)
      = F x * (1 - B x * A x + (F x)⁻¹ * (1 / w x ^ ν) * A x +
          (w x ^ ν * (1 / w x ^ ν)) * B x * A x) := by rw [hEx]; ring
    _ = F x + F x * (F x)⁻¹ * ((1 / w x ^ ν) * A x) := by rw [h1]; ring
    _ = F x - -(1 / w x ^ ν) * A x := by rw [mul_inv_cancel₀ hFx]; ring

/-- Reciprocal Laurent expansion equivalence: under $\|w(x)\| \to \infty$, $1 \le \nu$,
$s_0 = \dots = s_{\nu - 2} = 0$, $s_{\nu - 1} \ne 0$, and the truncated Cauchy convolution
identity on $q$, `HasInvPowerAsymptotic ℱ w s (ν - 1 + M) F` holds if and only if $F$ is
eventually nonzero and $F(x)^{-1} + \sum_{k=0}^M q_k w(x)^\nu / w(x)^k = o(w(x)^\nu / w(x)^M)$. -/
theorem inv_expansion_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ} {s q : ℕ → ℝ} {ν M : ℕ}
    {F : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (hν1 : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hq : ∀ m ≤ M, ∑ k ∈ Finset.range (m + 1), q k * s (ν - 1 + (m - k)) =
      if m = 0 then 1 else 0) :
    HasInvPowerAsymptotic ℱ w s (ν - 1 + M) F ↔
      (∀ᶠ x in ℱ, F x ≠ 0) ∧
        (fun x ↦ (F x)⁻¹ + ∑ k ∈ Finset.range (M + 1), (q k : ℂ) * w x ^ ν / w x ^ k) =o[ℱ]
          (fun x ↦ w x ^ ν / w x ^ M) :=
  ⟨fun h ↦ h.inv_expansion hw hν1 hzero hne hq,
    fun ⟨hFne, hinv⟩ ↦ of_inv_expansion hw hν1 hzero hq hFne hinv⟩

end HasInvPowerAsymptotic

/-! ### Section 3: 1D Moment Problem and Stieltjes Transform -/

/-- A positive Borel measure $\sigma$ on $\mathbb{R}_+$ has moments $s_0, \dots, s_\ell$ up to
order $\ell$ if $t \mapsto t^j$ is $\sigma$-integrable with integral $s_j$ for all $j \le \ell$. -/
def HasMomentsUpTo1D (σ : Measure ℝ≥0) (s : ℕ → ℝ) (ℓ : ℕ) : Prop :=
  ∀ j ≤ ℓ, Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ j) σ ∧ ∫ t : ℝ≥0, (t : ℝ) ^ j ∂σ = s j
theorem hasMomentsUpTo1D_def (σ : Measure ℝ≥0) (s : ℕ → ℝ) (ℓ : ℕ) :
    HasMomentsUpTo1D σ s ℓ =
      (∀ j ≤ ℓ, Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ j) σ ∧
        ∫ t : ℝ≥0, (t : ℝ) ^ j ∂σ = s j) := by rfl
@[simp, grind =] theorem hasMomentsUpTo1D_iff {σ : Measure ℝ≥0} {s : ℕ → ℝ} {ℓ : ℕ} :
    HasMomentsUpTo1D σ s ℓ ↔
      ∀ j ≤ ℓ, Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ j) σ ∧
        ∫ t : ℝ≥0, (t : ℝ) ^ j ∂σ = s j := Iff.rfl

/-- Order monotonicity for `HasMomentsUpTo1D`. -/
theorem HasMomentsUpTo1D.mono {σ : Measure ℝ≥0} {s : ℕ → ℝ} {m ℓ : ℕ}
    (h : HasMomentsUpTo1D σ s ℓ) (hmℓ : m ≤ ℓ) : HasMomentsUpTo1D σ s m :=
  fun j hj ↦ h j (hj.trans hmℓ)

/-- A positive Borel measure $\sigma$ on $\mathbb{R}_+$ solves the full Stieltjes moment problem
for $s$ if $\int_{\mathbb{R}_+} t^j \, \mathrm{d}\sigma(t) = s_j$ for all $j \in \mathbb{N}$. -/
def HasFullMoments1D (σ : Measure ℝ≥0) (s : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ j) σ ∧ ∫ t : ℝ≥0, (t : ℝ) ^ j ∂σ = s j
theorem hasFullMoments1D_def (σ : Measure ℝ≥0) (s : ℕ → ℝ) :
    HasFullMoments1D σ s =
      (∀ j : ℕ, Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ j) σ ∧
        ∫ t : ℝ≥0, (t : ℝ) ^ j ∂σ = s j) := by rfl
@[simp, grind =] theorem hasFullMoments1D_iff {σ : Measure ℝ≥0} {s : ℕ → ℝ} :
    HasFullMoments1D σ s ↔
      ∀ j : ℕ, Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ j) σ ∧
        ∫ t : ℝ≥0, (t : ℝ) ^ j ∂σ = s j := Iff.rfl

/-- Full 1D moments hold if and only if truncated 1D moments hold at every order $\ell$. -/
theorem hasFullMoments1D_iff_forall_hasMomentsUpTo1D {σ : Measure ℝ≥0} {s : ℕ → ℝ} :
    HasFullMoments1D σ s ↔ ∀ ℓ : ℕ, HasMomentsUpTo1D σ s ℓ :=
  ⟨fun h _ j _ ↦ h j, fun h j ↦ h j j le_rfl⟩

/-- The 1D Stieltjes transform $f(z) = \int_{\mathbb{R}_+} (t - z)^{-1} \, \mathrm{d}\sigma(t)$. -/
def stieltjesTransform1D (σ : Measure ℝ≥0) (z : ℂ) : ℂ :=
  ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂σ
theorem stieltjesTransform1D_def (σ : Measure ℝ≥0) (z : ℂ) :
    stieltjesTransform1D σ z = ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂σ := by rfl
@[simp, grind =] theorem stieltjesTransform1D_apply (σ : Measure ℝ≥0) (z : ℂ) :
    stieltjesTransform1D σ z = ∫ t : ℝ≥0, (((t : ℝ) : ℂ) - z)⁻¹ ∂σ := by rfl

/-- When `TauCeti.stieltjesWeight` is $\sigma$-integrable, `stieltjesTransform1D σ` has a
Kac–Krein representation on $\mathbb{C} \setminus [0, \infty)$ with constant term $\gamma = 0$. -/
theorem representsKacKreinStieltjes_stieltjesTransform1D {σ : Measure ℝ≥0}
    (hσ : Integrable TauCeti.stieltjesWeight σ) :
    TauCeti.RepresentsKacKreinStieltjes 0 σ (stieltjesTransform1D σ) :=
  TauCeti.representsKacKreinStieltjes_iff.mpr
    ⟨le_rfl, hσ, fun _ _ ↦ by simp [stieltjesTransform1D_apply]⟩

/-- A function $f \colon \mathbb{C} \to \mathbb{C}$ solves the truncated asymptotic moment problem
$MP(s, \ell)$ if $f(z) = -\sum_{j=0}^\ell s_j / z^{j+1} + o(1 / z^{\ell+1})$ along every
nontangential sector $\varepsilon \in (0, \pi / 2)$. -/
def SolvesTruncatedMP1D (s : ℕ → ℝ) (ℓ : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ ε ∈ Ioo 0 (Real.pi / 2), HasInvPowerAsymptotic (nontangentialFilter ε) id s ℓ f
theorem solvesTruncatedMP1D_def (s : ℕ → ℝ) (ℓ : ℕ) (f : ℂ → ℂ) :
    SolvesTruncatedMP1D s ℓ f =
      (∀ ε ∈ Ioo 0 (Real.pi / 2), HasInvPowerAsymptotic (nontangentialFilter ε) id s ℓ f) := by rfl
@[simp, grind =] theorem solvesTruncatedMP1D_iff {s : ℕ → ℝ} {ℓ : ℕ} {f : ℂ → ℂ} :
    SolvesTruncatedMP1D s ℓ f ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2), HasInvPowerAsymptotic (nontangentialFilter ε) id s ℓ f := Iff.rfl

/-- Order monotonicity for `SolvesTruncatedMP1D`. -/
theorem SolvesTruncatedMP1D.mono {s : ℕ → ℝ} {m ℓ : ℕ} {f : ℂ → ℂ}
    (hf : SolvesTruncatedMP1D s ℓ f) (hmℓ : m ≤ ℓ) : SolvesTruncatedMP1D s m f :=
  fun ε hε ↦ (hf ε hε).mono (tendsto_norm_nontangentialFilter ε) hmℓ

/-- A function $f \colon \mathbb{C} \to \mathbb{C}$ solves the full asymptotic moment problem
$MP(s)$ if it solves $MP(s, \ell)$ for every $\ell \in \mathbb{N}$. -/
def SolvesFullMP1D (s : ℕ → ℝ) (f : ℂ → ℂ) : Prop := ∀ ℓ : ℕ, SolvesTruncatedMP1D s ℓ f
theorem solvesFullMP1D_def (s : ℕ → ℝ) (f : ℂ → ℂ) :
    SolvesFullMP1D s f = (∀ ℓ : ℕ, SolvesTruncatedMP1D s ℓ f) := by rfl
@[simp, grind =] theorem solvesFullMP1D_iff {s : ℕ → ℝ} {f : ℂ → ℂ} :
    SolvesFullMP1D s f ↔ ∀ ℓ : ℕ, SolvesTruncatedMP1D s ℓ f := Iff.rfl

private lemma sin_le_norm_one_sub_and_neg_im_le {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2)
    {w : ℂ} (hw : ‖w‖ * Real.sin ε ≤ -w.im) :
    Real.sin ε ≤ ‖1 - w‖ ∧ -w.im ≤ ‖1 - w‖ := by
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεpi⟩
  have hy_nn : 0 ≤ -w.im := le_trans (mul_nonneg (norm_nonneg w) hsin_pos.le) hw
  refine ⟨?_, by simpa [abs_of_nonneg hy_nn] using abs_im_le_norm (1 - w)⟩
  have hsq_w : (w.re ^ 2 + (-w.im) ^ 2) * Real.sin ε ^ 2 ≤ (-w.im) ^ 2 := by
    have hnw : w.re ^ 2 + (-w.im) ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnw, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg w) hsin_pos.le) hw 2
  have htrig := Real.sin_sq_add_cos_sq ε
  have hcos_sq : 0 < Real.cos ε ^ 2 := sq_pos_of_pos hcos_pos
  have hprod : 0 ≤ ((1 - w.re) * (1 - w.re) + -w.im * -w.im - Real.sin ε ^ 2) *
      Real.cos ε ^ 2 := by nlinarith [sq_nonneg (w.re - Real.cos ε ^ 2)]
  have hdiff := nonneg_of_mul_nonneg_left hprod hcos_sq
  have hsq_1w : Real.sin ε ^ 2 ≤ ‖1 - w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, zero_sub]
    linarith
  exact le_of_sq_le_sq hsq_1w (norm_nonneg _)

private lemma neg_im_div_ge_of_mem_nontangentialSector {ε : ℝ} (hε0 : 0 < ε)
    (hεpi : ε < Real.pi / 2) {z : ℂ} (hz : z ∈ nontangentialSector ε) (t : ℝ≥0) :
    ((t : ℝ) / ‖z‖) * Real.sin ε ≤ -(((t : ℝ) : ℂ) / z).im := by
  have him := (mem_nontangentialSector_iff_norm_mul_sin_lt_im hε0 hεpi).mp hz
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_mem_nontangentialSector hε0 hz)
  rw [div_im, ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub, neg_neg,
    Complex.normSq_eq_norm_sq]
  have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
  calc
    (t : ℝ) / ‖z‖ * Real.sin ε = (t : ℝ) * (‖z‖ * Real.sin ε) / ‖z‖ ^ 2 := by
      field_simp [hnorm.ne']
    _ ≤ (t : ℝ) * z.im / ‖z‖ ^ 2 := by gcongr

/-- **Hamburger–Nevanlinna asymptotic expansion (forward direction).** If $\sigma$ is a finite
positive Borel measure on $\mathbb{R}_+$ with moments $s_0, \dots, s_\ell$, then its Stieltjes
transform $f(z) = \int_{\mathbb{R}_+} (t - z)^{-1} \, \mathrm{d}\sigma(t)$ solves the truncated
asymptotic moment problem $MP(s, \ell)$. -/
theorem solvesTruncatedMP1D_stieltjesTransform1D {σ : Measure ℝ≥0} [IsFiniteMeasure σ]
    {s : ℕ → ℝ} {ℓ : ℕ} (hmom : HasMomentsUpTo1D σ s ℓ) :
    SolvesTruncatedMP1D s ℓ (stieltjesTransform1D σ) := by
  intro ε ⟨hε0, hεpi⟩
  rw [hasInvPowerAsymptotic_iff]
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  let R : ℂ → ℝ≥0 → ℂ := fun z t ↦
    -((t : ℝ) : ℂ) ^ ℓ * ((((t : ℝ) : ℂ) / z) / (1 - ((t : ℝ) : ℂ) / z))
  have h1w_sin_im : ∀ {z : ℂ}, z ∈ nontangentialSector ε → ∀ t : ℝ≥0,
      Real.sin ε ≤ ‖1 - ((t : ℝ) : ℂ) / z‖ ∧
        ‖((t : ℝ) : ℂ) / z‖ * Real.sin ε ≤ ‖1 - ((t : ℝ) : ℂ) / z‖ := by
    intro z hz t
    have hw_im := neg_im_div_ge_of_mem_nontangentialSector hε0 hεpi hz t
    rw [← show ‖((t : ℝ) : ℂ) / z‖ = (t : ℝ) / ‖z‖ by simp [abs_of_nonneg t.coe_nonneg]] at hw_im
    obtain ⟨h1, h2⟩ := sin_le_norm_one_sub_and_neg_im_le hε0 hεpi hw_im
    exact ⟨h1, hw_im.trans h2⟩
  have hR_bound : ∀ {z : ℂ}, z ∈ nontangentialSector ε → ∀ t : ℝ≥0,
      ‖R z t‖ ≤ (t : ℝ) ^ ℓ * (Real.sin ε)⁻¹ := by
    intro z hz t
    obtain ⟨h1w_sin, h1w_im⟩ := h1w_sin_im hz t
    have hdiv_le : ‖(((t : ℝ) : ℂ) / z) / (1 - ((t : ℝ) : ℂ) / z)‖ ≤ (Real.sin ε)⁻¹ := by
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le hsin_pos h1w_sin), le_inv_mul_iff₀ hsin_pos]
      rwa [mul_comm]
    dsimp only [R]
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg t.coe_nonneg ℓ)
  have hint_tend : Tendsto (fun z : ℂ ↦ ∫ t : ℝ≥0, R z t ∂σ) (nontangentialFilter ε) (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _ : ℝ≥0, (0 : ℂ) ∂σ by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ≥0 ↦ (t : ℝ) ^ ℓ * (Real.sin ε)⁻¹) ?_ ?_ ((hmom ℓ le_rfl).1.mul_const _) ?_
    · filter_upwards [eventually_mem_nontangentialSector ε] with z hz
      refine (Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
        fun t h0 ↦ ?_)).aestronglyMeasurable
      have hle := (h1w_sin_im hz t).1; rw [h0, norm_zero] at hle; linarith
    · filter_upwards [eventually_mem_nontangentialSector ε] with z hz
      exact Eventually.of_forall (hR_bound hz)
    · refine Eventually.of_forall fun t ↦ ?_
      have hw0 : Tendsto (fun z : ℂ ↦ ((t : ℝ) : ℂ) / z) (nontangentialFilter ε) (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_pow_nhds_zero (tendsto_norm_nontangentialFilter ε) le_rfl).const_mul
            ((t : ℝ) : ℂ)
      have h1w : Tendsto (fun z : ℂ ↦ 1 - ((t : ℝ) : ℂ) / z) (nontangentialFilter ε) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hw0
      have hdiv0 : Tendsto (fun z : ℂ ↦ (((t : ℝ) : ℂ) / z) / (1 - ((t : ℝ) : ℂ) / z))
          (nontangentialFilter ε) (𝓝 0) := by
        simpa only [Pi.div_def, zero_div] using hw0.div h1w one_ne_zero
      simpa [R] using hdiv0.const_mul (-((t : ℝ) : ℂ) ^ ℓ)
  refine ((isBigO_refl (fun z : ℂ ↦ 1 / z ^ (ℓ + 1)) (nontangentialFilter ε)).mul_isLittleO
    ((isLittleO_one_iff ℂ).mpr hint_tend)).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [eventually_mem_nontangentialSector ε] with z hz
  have hz0 : z ≠ 0 := ne_zero_of_mem_nontangentialSector hε0 hz
  have hint_ker : Integrable (fun t : ℝ≥0 ↦ (((t : ℝ) : ℂ) - z)⁻¹) σ :=
    TauCeti.integrable_sub_inv_of_mem_extNonnegReals (TauCeti.integrable_stieltjesWeight σ)
      (mem_extNonnegReals_of_mem_nontangentialSector hε0 hz)
  have hint_poly : ∀ j ∈ Finset.range (ℓ + 1),
      Integrable (fun t : ℝ≥0 ↦ -((((t : ℝ) ^ j : ℝ) : ℂ) / z ^ (j + 1))) σ := fun j hj ↦
    (((hmom j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1.ofReal).div_const _).neg
  have hsum_eq : invPowerPartialSum s ℓ z =
      ∫ t : ℝ≥0, (∑ j ∈ Finset.range (ℓ + 1), -((((t : ℝ) ^ j : ℝ) : ℂ) / z ^ (j + 1))) ∂σ := by
    rw [integral_finsetSum _ hint_poly, invPowerPartialSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_neg, integral_div, integral_complex_ofReal,
      (hmom j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2]
  dsimp only [id_eq]
  rw [stieltjesTransform1D_apply, hsum_eq,
    ← integral_sub hint_ker (integrable_finsetSum _ hint_poly), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  set w : ℂ := ((t : ℝ) : ℂ) / z
  have h1w_ne : 1 - w ≠ 0 := fun h0 ↦ by
    have hle := (h1w_sin_im hz t).1; dsimp only [w] at h0; rw [h0, norm_zero] at hle; linarith
  have hgeom : (1 - w)⁻¹ - ∑ j ∈ Finset.range (ℓ + 1), w ^ j = w ^ (ℓ + 1) / (1 - w) := by
    rw [eq_div_iff h1w_ne, sub_mul, inv_mul_cancel₀ h1w_ne, geom_sum_mul_neg w (ℓ + 1)]; ring
  have hker_eq : (((t : ℝ) : ℂ) - z)⁻¹ = -(1 / z) * (1 - w)⁻¹ := by
    rw [show ((t : ℝ) : ℂ) - z = -z * (1 - w) by dsimp only [w]; field_simp [hz0]; ring, mul_inv]
    field_simp [hz0]
  have hsum_w : (∑ j ∈ Finset.range (ℓ + 1), -((((t : ℝ) ^ j : ℝ) : ℂ) / z ^ (j + 1))) =
      -(1 / z) * ∑ j ∈ Finset.range (ℓ + 1), w ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]; rw [ofReal_pow, div_pow, pow_succ]; ring
  symm; rw [hker_eq, hsum_w, ← mul_sub, hgeom]
  dsimp only [R, w]; rw [div_pow, pow_succ, pow_succ]; field_simp [hz0, h1w_ne]

/-! ### Section 4: Multidimensional Moment Problem and $n$-Variate Stieltjes Transform -/

/-- A positive Borel measure $\mu$ on $\mathbb{R}_+^n$ has multidimensional moments $s_\alpha$ up to
total degree $\ell$ if every monomial $\prod_{i=1}^n t_i^{\alpha_i}$ of total degree
$\sum_i \alpha_i \le \ell$ is $\mu$-integrable with integral $s_\alpha$. -/
def HasMultidimMomentsUpTo {n : ℕ} (μ : Measure (Fin n → ℝ≥0)) (s : (Fin n → ℕ) → ℝ)
    (ℓ : ℕ) : Prop :=
  ∀ α : Fin n → ℕ, ∑ i, α i ≤ ℓ →
    Integrable (fun t : Fin n → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i) μ ∧
      ∫ t : Fin n → ℝ≥0, (∏ i, (t i : ℝ) ^ α i) ∂μ = s α
theorem hasMultidimMomentsUpTo_def {n : ℕ} (μ : Measure (Fin n → ℝ≥0)) (s : (Fin n → ℕ) → ℝ)
    (ℓ : ℕ) : HasMultidimMomentsUpTo μ s ℓ =
      (∀ α : Fin n → ℕ, ∑ i, α i ≤ ℓ →
        Integrable (fun t : Fin n → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i) μ ∧
          ∫ t : Fin n → ℝ≥0, (∏ i, (t i : ℝ) ^ α i) ∂μ = s α) := by rfl
@[simp, grind =] theorem hasMultidimMomentsUpTo_iff {n : ℕ} {μ : Measure (Fin n → ℝ≥0)}
    {s : (Fin n → ℕ) → ℝ} {ℓ : ℕ} : HasMultidimMomentsUpTo μ s ℓ ↔
      ∀ α : Fin n → ℕ, ∑ i, α i ≤ ℓ →
        Integrable (fun t : Fin n → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i) μ ∧
          ∫ t : Fin n → ℝ≥0, (∏ i, (t i : ℝ) ^ α i) ∂μ = s α := Iff.rfl

/-- Order monotonicity for `HasMultidimMomentsUpTo`. -/
theorem HasMultidimMomentsUpTo.mono {n : ℕ} {μ : Measure (Fin n → ℝ≥0)} {s : (Fin n → ℕ) → ℝ}
    {m ℓ : ℕ} (h : HasMultidimMomentsUpTo μ s ℓ) (hmℓ : m ≤ ℓ) : HasMultidimMomentsUpTo μ s m :=
  fun α hα ↦ h α (hα.trans hmℓ)

/-- A positive Borel measure $\mu$ on $\mathbb{R}_+^n$ has full multidimensional moments $s$ if
every monomial $\prod_{i=1}^n t_i^{\alpha_i}$ is $\mu$-integrable with integral $s_\alpha$. -/
def HasFullMultidimMoments {n : ℕ} (μ : Measure (Fin n → ℝ≥0)) (s : (Fin n → ℕ) → ℝ) : Prop :=
  ∀ α : Fin n → ℕ,
    Integrable (fun t : Fin n → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i) μ ∧
      ∫ t : Fin n → ℝ≥0, (∏ i, (t i : ℝ) ^ α i) ∂μ = s α
theorem hasFullMultidimMoments_def {n : ℕ} (μ : Measure (Fin n → ℝ≥0)) (s : (Fin n → ℕ) → ℝ) :
    HasFullMultidimMoments μ s =
      (∀ α : Fin n → ℕ, Integrable (fun t : Fin n → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i) μ ∧
        ∫ t : Fin n → ℝ≥0, (∏ i, (t i : ℝ) ^ α i) ∂μ = s α) := by rfl
@[simp, grind =] theorem hasFullMultidimMoments_iff {n : ℕ} {μ : Measure (Fin n → ℝ≥0)}
    {s : (Fin n → ℕ) → ℝ} : HasFullMultidimMoments μ s ↔
      ∀ α : Fin n → ℕ, Integrable (fun t : Fin n → ℝ≥0 ↦ ∏ i, (t i : ℝ) ^ α i) μ ∧
        ∫ t : Fin n → ℝ≥0, (∏ i, (t i : ℝ) ^ α i) ∂μ = s α := Iff.rfl

/-- Full multidimensional moments hold iff truncated moments hold at every total degree $\ell$. -/
theorem hasFullMultidimMoments_iff_forall_hasMultidimMomentsUpTo {n : ℕ}
    {μ : Measure (Fin n → ℝ≥0)} {s : (Fin n → ℕ) → ℝ} :
    HasFullMultidimMoments μ s ↔ ∀ ℓ : ℕ, HasMultidimMomentsUpTo μ s ℓ :=
  ⟨fun h _ α _ ↦ h α, fun h α ↦ h (∑ i, α i) α le_rfl⟩

/-- The formal Riesz–moment linear functional $\mathfrak{S}$ on $\mathbb{R}[X_1, \dots, X_n]$
sending each monomial $\prod_{i=1}^n X_i^{\alpha_i}$ to $s_\alpha$. -/
def multidimMomentFunctional {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p := p.coeff.sum fun α c ↦ c * s α
  map_add' p q := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' r p := by
    simp only [RingHom.id_apply, smul_eq_mul, AddMonoidAlgebra.coeff_smul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem multidimMomentFunctional_def {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    multidimMomentFunctional s p = ∑ α ∈ p.support, p.coeff α * s α := by
  change p.coeff.sum (fun α c ↦ c * s α) = ∑ α ∈ p.support, p.coeff α * s α
  exact MvPolynomial.sum_def

@[simp, grind =] theorem multidimMomentFunctional_monomial {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (α : Fin n →₀ ℕ) (c : ℝ) :
    multidimMomentFunctional s (MvPolynomial.monomial α c) = c * s α := by
  change (MvPolynomial.monomial α c).coeff.sum (fun β r ↦ r * s β) = c * s α
  exact MvPolynomial.sum_monomial_eq (b := fun β r ↦ r * s β) (zero_mul (s α))

/-- Evaluating `multidimMomentFunctional s` on $\prod_i X_i^{\alpha_i}$ recovers $s_\alpha$. -/
@[simp] theorem multidimMomentFunctional_prod_X_pow {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (α : Fin n → ℕ) :
    multidimMomentFunctional s (∏ i : Fin n, MvPolynomial.X i ^ α i) = s α := by
  rw [MvPolynomial.prod_X_pow α Finset.univ, multidimMomentFunctional_monomial, one_mul]
  congr 1; ext i; simp [Finsupp.indicator]

/-- The $n$-variate Stieltjes transform in variables $\tilde{z}_1, \dots, \tilde{z}_n$:
$\int_{\mathbb{R}_+^n} (1 + \sum_{i=1}^n t_i \tilde{z}_i)^{-1} \, \mathrm{d}\mu(t)$. -/
def stieltjesTransformMultidimTilde {n : ℕ} (μ : Measure (Fin n → ℝ≥0))
    (zTilde : Fin n → ℂ) : ℂ :=
  ∫ t : Fin n → ℝ≥0, (1 + ∑ i : Fin n, ((t i : ℝ) : ℂ) * zTilde i)⁻¹ ∂μ
theorem stieltjesTransformMultidimTilde_def {n : ℕ} (μ : Measure (Fin n → ℝ≥0))
    (zTilde : Fin n → ℂ) : stieltjesTransformMultidimTilde μ zTilde =
      ∫ t : Fin n → ℝ≥0, (1 + ∑ i : Fin n, ((t i : ℝ) : ℂ) * zTilde i)⁻¹ ∂μ := by rfl
@[simp, grind =] theorem stieltjesTransformMultidimTilde_apply {n : ℕ}
    (μ : Measure (Fin n → ℝ≥0)) (zTilde : Fin n → ℂ) : stieltjesTransformMultidimTilde μ zTilde =
      ∫ t : Fin n → ℝ≥0, (1 + ∑ i : Fin n, ((t i : ℝ) : ℂ) * zTilde i)⁻¹ ∂μ := by rfl

/-- The associated $n$-variate Stieltjes transform
$-(\prod_i z_i)^{-1} \int_{\mathbb{R}_+^n} (1 - \sum_i t_i / z_i)^{-1} \, \mathrm{d}\mu(t)$. -/
def stieltjesTransformMultidim {n : ℕ} (μ : Measure (Fin n → ℝ≥0)) (z : Fin n → ℂ) : ℂ :=
  -(1 / ∏ i : Fin n, z i) *
    ∫ t : Fin n → ℝ≥0, (1 - ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i)⁻¹ ∂μ
theorem stieltjesTransformMultidim_def {n : ℕ} (μ : Measure (Fin n → ℝ≥0)) (z : Fin n → ℂ) :
    stieltjesTransformMultidim μ z = -(1 / ∏ i : Fin n, z i) *
      ∫ t : Fin n → ℝ≥0, (1 - ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i)⁻¹ ∂μ := by rfl
@[simp, grind =] theorem stieltjesTransformMultidim_apply {n : ℕ} (μ : Measure (Fin n → ℝ≥0))
    (z : Fin n → ℂ) : stieltjesTransformMultidim μ z = -(1 / ∏ i : Fin n, z i) *
      ∫ t : Fin n → ℝ≥0, (1 - ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i)⁻¹ ∂μ := by rfl

/-- Substituting $\tilde{z}_i = -1 / z_i$ relates `stieltjesTransformMultidim` and
`stieltjesTransformMultidimTilde`. -/
theorem stieltjesTransformMultidim_eq_tilde {n : ℕ} (μ : Measure (Fin n → ℝ≥0))
    (z : Fin n → ℂ) : stieltjesTransformMultidim μ z =
      -(1 / ∏ i : Fin n, z i) * stieltjesTransformMultidimTilde μ (fun i ↦ -1 / z i) := by
  rw [stieltjesTransformMultidim_apply, stieltjesTransformMultidimTilde_apply]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; congr 1
  have hsum : (∑ i : Fin n, ((t i : ℝ) : ℂ) * (-1 / z i)) =
      -(∑ i : Fin n, ((t i : ℝ) : ℂ) / z i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, sub_eq_add_neg]

/-- The finite set of multi-indices $\alpha \in \mathbb{N}^n$ with $\sum_i \alpha_i = k$. -/
def multiIndicesOfDeg (n k : ℕ) : Finset (Fin n → ℕ) := Finset.piAntidiag Finset.univ k
theorem multiIndicesOfDeg_def (n k : ℕ) :
    multiIndicesOfDeg n k = Finset.piAntidiag Finset.univ k := by rfl
@[simp, grind =] theorem mem_multiIndicesOfDeg_iff {n k : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndicesOfDeg n k ↔ ∑ i, α i = k := by simp [multiIndicesOfDeg]

/-- The multidimensional asymptotic partial sum up to total degree $\ell$:
$-\sum_{k=0}^\ell \sum_{|\alpha| = k} \binom{k}{\alpha} s_\alpha / \prod_i z_i^{\alpha_i + 1}$. -/
def multidimPartialSum {n : ℕ} (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ) (z : Fin n → ℂ) : ℂ :=
  - ∑ k ∈ Finset.range (ℓ + 1), ∑ α ∈ multiIndicesOfDeg n k,
    (Nat.multinomial Finset.univ α : ℂ) * (s α : ℂ) / ∏ i : Fin n, z i ^ (α i + 1)
theorem multidimPartialSum_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ) (z : Fin n → ℂ) :
    multidimPartialSum s ℓ z =
      - ∑ k ∈ Finset.range (ℓ + 1), ∑ α ∈ multiIndicesOfDeg n k,
        (Nat.multinomial Finset.univ α : ℂ) * (s α : ℂ) / ∏ i : Fin n, z i ^ (α i + 1) := by rfl

/-- The positive homogeneous remainder scale at total degree $\ell$:
$\sum_{|\alpha| = \ell} 1 / \prod_{i=1}^n \|z_i\|^{\alpha_i + 1}$. -/
def multidimNormScale {n : ℕ} (ℓ : ℕ) (z : Fin n → ℂ) : ℝ :=
  ∑ α ∈ multiIndicesOfDeg n ℓ, 1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1)
theorem multidimNormScale_def {n : ℕ} (ℓ : ℕ) (z : Fin n → ℂ) :
    multidimNormScale ℓ z = ∑ α ∈ multiIndicesOfDeg n ℓ, 1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1) := by
  rfl
theorem multidimNormScale_nonneg {n : ℕ} (ℓ : ℕ) (z : Fin n → ℂ) : 0 ≤ multidimNormScale ℓ z :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- A function $F \colon \mathbb{C}^n \to \mathbb{C}$ solves the multidimensional truncated moment
problem $\mathbf{MP}(s, \ell)$ if `F z - multidimPartialSum s ℓ z` is little-$o$ of
`multidimNormScale ℓ z` along every nontangential product sector $\varepsilon \in (0, \pi / 2)$. -/
def SolvesMultidimTruncatedMP {n : ℕ} (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ)
    (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ ε ∈ Ioo 0 (Real.pi / 2),
    (fun z ↦ F z - multidimPartialSum s ℓ z) =o[multidimNontangentialFilter n ε]
      (multidimNormScale ℓ)
theorem solvesMultidimTruncatedMP_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ)
    (F : (Fin n → ℂ) → ℂ) : SolvesMultidimTruncatedMP s ℓ F =
      (∀ ε ∈ Ioo 0 (Real.pi / 2),
        (fun z ↦ F z - multidimPartialSum s ℓ z) =o[multidimNontangentialFilter n ε]
          (multidimNormScale ℓ)) := by rfl
@[simp, grind =] theorem solvesMultidimTruncatedMP_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ} {ℓ : ℕ}
    {F : (Fin n → ℂ) → ℂ} : SolvesMultidimTruncatedMP s ℓ F ↔
      ∀ ε ∈ Ioo 0 (Real.pi / 2),
        (fun z ↦ F z - multidimPartialSum s ℓ z) =o[multidimNontangentialFilter n ε]
          (multidimNormScale ℓ) := Iff.rfl

/-- A function $F \colon \mathbb{C}^n \to \mathbb{C}$ solves the multidimensional full moment
problem $\mathbf{MP}(s)$ if it solves $\mathbf{MP}(s, \ell)$ for every $\ell \in \mathbb{N}$. -/
def SolvesMultidimFullMP {n : ℕ} (s : (Fin n → ℕ) → ℝ) (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ ℓ : ℕ, SolvesMultidimTruncatedMP s ℓ F
theorem solvesMultidimFullMP_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) (F : (Fin n → ℂ) → ℂ) :
    SolvesMultidimFullMP s F = (∀ ℓ : ℕ, SolvesMultidimTruncatedMP s ℓ F) := by rfl
@[simp, grind =] theorem solvesMultidimFullMP_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {F : (Fin n → ℂ) → ℂ} :
    SolvesMultidimFullMP s F ↔ ∀ ℓ : ℕ, SolvesMultidimTruncatedMP s ℓ F := Iff.rfl

private lemma multidim_kernel_bounds {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2)
    {z : Fin n → ℂ} (hz : z ∈ multidimNontangentialSector n ε) (t : Fin n → ℝ≥0) :
    Real.sin ε ≤ ‖1 - ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i‖ ∧
      (∑ i : Fin n, (t i : ℝ) / ‖z i‖) * Real.sin ε ≤
        ‖1 - ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i‖ := by
  let w : ℂ := ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hw_sum_im : (∑ i : Fin n, (t i : ℝ) / ‖z i‖) * Real.sin ε ≤ -w.im := by
    dsimp only [w]; rw [im_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      neg_im_div_ge_of_mem_nontangentialSector hε0 hεpi (hz i) (t i)
  have hnorm_w_le : ‖w‖ ≤ ∑ i : Fin n, (t i : ℝ) / ‖z i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by simp [abs_of_nonneg (t i).coe_nonneg])
  obtain ⟨hsin_le, him_le⟩ := sin_le_norm_one_sub_and_neg_im_le hε0 hεpi
    ((mul_le_mul_of_nonneg_right hnorm_w_le hsin_pos.le).trans hw_sum_im)
  exact ⟨hsin_le, hw_sum_im.trans him_le⟩

/-- For any finite Borel measure $\mu$ on $\mathbb{R}_+^n$ and $z$ in
`multidimNontangentialSector n ε` ($\varepsilon > 0$), the $n$-variate Stieltjes kernel
$t \mapsto (1 - \sum_{i=1}^n t_i / z_i)^{-1}$ is $\mu$-integrable. -/
theorem integrable_multidimStieltjesKernel {n : ℕ} (μ : Measure (Fin n → ℝ≥0))
    [IsFiniteMeasure μ] {ε : ℝ} (hε0 : 0 < ε) {z : Fin n → ℂ}
    (hz : z ∈ multidimNontangentialSector n ε) :
    Integrable (fun t : Fin n → ℝ≥0 ↦ (1 - ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i)⁻¹) μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hεpi : ε < Real.pi / 2 := by have hz0 := hz ⟨0, hn⟩; linarith [hz0.1, hz0.2]
    have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
    have hcont : Continuous (fun t : Fin n → ℝ≥0 ↦
        (1 - ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun t h0 ↦ ?_
      have hle := (multidim_kernel_bounds hε0 hεpi hz t).1; rw [h0, norm_zero] at hle; linarith
    refine (integrable_const ((Real.sin ε)⁻¹)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_inv]; exact inv_anti₀ hsin_pos (multidim_kernel_bounds hε0 hεpi hz t).1

private lemma inv_prod_mul_sum_inv_pow_le_normScale {n : ℕ} (ℓ : ℕ) (z : Fin n → ℂ) :
    (1 / ∏ i : Fin n, ‖z i‖) * (∑ i : Fin n, 1 / ‖z i‖) ^ ℓ ≤
      (Nat.factorial ℓ : ℝ) * multidimNormScale ℓ z := by
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin n ↦ 1 / ‖z i‖) ℓ,
    Finset.mul_sum, multidimNormScale_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hdeg : ∑ i, α i = ℓ := mem_multiIndicesOfDeg_iff.mp hα
  have hmult_le : (Nat.multinomial Finset.univ α : ℝ) ≤ (Nat.factorial ℓ : ℝ) := by
    rw [Nat.multinomial, hdeg]
    exact_mod_cast Nat.div_le_self (Nat.factorial ℓ) (∏ i, Nat.factorial (α i))
  have hprod_eq : (1 / ∏ i : Fin n, ‖z i‖) * ∏ i : Fin n, (1 / ‖z i‖) ^ α i =
      1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1) := by
    simp only [one_div, inv_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← mul_inv, pow_succ']
  calc
    (1 / ∏ i : Fin n, ‖z i‖) * ((Nat.multinomial Finset.univ α : ℝ) *
        ∏ i : Fin n, (1 / ‖z i‖) ^ α i)
      = (Nat.multinomial Finset.univ α : ℝ) * (1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1)) := by
        rw [← hprod_eq]; ring
    _ ≤ (Nat.factorial ℓ : ℝ) * (1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1)) :=
      mul_le_mul_of_nonneg_right hmult_le (by positivity)

private lemma stieltjesTransformMultidim_sub_partialSum_eq {n : ℕ}
    {μ : Measure (Fin n → ℝ≥0)} [IsFiniteMeasure μ] {s : (Fin n → ℕ) → ℝ} {ℓ : ℕ}
    (hmom : HasMultidimMomentsUpTo μ s ℓ) {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2)
    {z : Fin n → ℂ} (hz : z ∈ multidimNontangentialSector n ε) :
    stieltjesTransformMultidim μ z - multidimPartialSum s ℓ z =
      -(1 / ∏ i : Fin n, z i) * ∫ t : Fin n → ℝ≥0,
        (∑ i : Fin n, ((t i : ℝ) : ℂ) / z i) ^ (ℓ + 1) /
          (1 - ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i) ∂μ ∧
      Integrable (fun t : Fin n → ℝ≥0 ↦
        (∑ i : Fin n, ((t i : ℝ) : ℂ) / z i) ^ (ℓ + 1) /
          (1 - ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i)) μ := by
  let W : (Fin n → ℝ≥0) → ℂ := fun t ↦ ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i
  have hint_ker := integrable_multidimStieltjesKernel μ hε0 hz
  have hexp_W : ∀ k : ℕ, (fun t : Fin n → ℝ≥0 ↦ W t ^ k) = fun t ↦
      ∑ α ∈ multiIndicesOfDeg n k, ((Nat.multinomial Finset.univ α : ℂ) / ∏ i : Fin n, z i ^ α i) *
        ((∏ i : Fin n, (t i : ℝ) ^ α i : ℝ) : ℂ) := fun k ↦ by
    ext t; dsimp only [W]
    rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ ((t i : ℝ) : ℂ) / z i) k]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [div_pow, Finset.prod_div_distrib, ofReal_prod, ofReal_pow]; ring
  have hint_Wpow : ∀ k ∈ Finset.range (ℓ + 1), Integrable (fun t ↦ W t ^ k) μ := fun k hk ↦ by
    have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hexp_W k]
    exact integrable_finsetSum _ fun α hα ↦
      ((hmom α ((mem_multiIndicesOfDeg_iff.mp hα).le.trans hkℓ)).1.ofReal.const_mul _)
  have hpart_eq : multidimPartialSum s ℓ z = -(1 / ∏ i : Fin n, z i) *
      ∫ t : Fin n → ℝ≥0, (∑ k ∈ Finset.range (ℓ + 1), W t ^ k) ∂μ := by
    rw [integral_finsetSum _ hint_Wpow, multidimPartialSum_def, neg_mul, one_div, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hexp_W k, integral_finsetSum _ fun α hα ↦
      ((hmom α ((mem_multiIndicesOfDeg_iff.mp hα).le.trans hkℓ)).1.ofReal.const_mul _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal,
      (hmom α ((mem_multiIndicesOfDeg_iff.mp hα).le.trans hkℓ)).2]
    have hprod_z : (∏ i : Fin n, z i ^ (α i + 1)) =
        (∏ i : Fin n, z i) * ∏ i : Fin n, z i ^ α i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ pow_succ' (z i) (α i)
    rw [hprod_z, div_eq_mul_inv, mul_inv]; ring
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hgeom : ∀ t : Fin n → ℝ≥0, (1 - W t)⁻¹ - ∑ k ∈ Finset.range (ℓ + 1), W t ^ k =
      W t ^ (ℓ + 1) / (1 - W t) := fun t ↦ by
    have h1W_ne : 1 - W t ≠ 0 := fun h0 ↦ by
      have hle := (multidim_kernel_bounds hε0 hεpi hz t).1
      dsimp only [W] at h0; rw [h0, norm_zero] at hle; linarith
    rw [eq_div_iff h1W_ne, sub_mul, inv_mul_cancel₀ h1W_ne, geom_sum_mul_neg (W t) (ℓ + 1)]; ring
  refine ⟨?_, (hint_ker.sub (integrable_finsetSum _ hint_Wpow)).congr
    (Eventually.of_forall hgeom)⟩
  rw [stieltjesTransformMultidim_apply, hpart_eq, ← mul_sub,
    ← integral_sub hint_ker (integrable_finsetSum _ hint_Wpow)]
  congr 1; exact integral_congr_ae (Eventually.of_forall hgeom)

/-- **Multidimensional Stieltjes transform asymptotic expansion.** If $n \ge 1$ and $\mu$ is a
finite positive Borel measure on $\mathbb{R}_+^n$ having multidimensional moments $s$ up to total
degree $\ell$, then `stieltjesTransformMultidim μ` solves $\mathbf{MP}(s, \ell)$. -/
theorem solvesMultidimTruncatedMP_stieltjesTransformMultidim {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (Fin n → ℝ≥0)} [IsFiniteMeasure μ] {s : (Fin n → ℕ) → ℝ} {ℓ : ℕ}
    (hmom : HasMultidimMomentsUpTo μ s ℓ) :
    SolvesMultidimTruncatedMP s ℓ (stieltjesTransformMultidim μ) := by
  intro ε ⟨hε0, hεpi⟩
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  let S_t : (Fin n → ℝ≥0) → (Fin n → ℂ) → ℝ := fun t z ↦ ∑ i : Fin n, (t i : ℝ) / ‖z i‖
  let W : (Fin n → ℝ≥0) → (Fin n → ℂ) → ℂ := fun t z ↦ ∑ i : Fin n, ((t i : ℝ) : ℂ) / z i
  let g_dom : (Fin n → ℝ≥0) → ℝ := fun t ↦ (∑ i : Fin n, (t i : ℝ)) ^ ℓ * (Real.sin ε)⁻¹
  let G : (Fin n → ℂ) → (Fin n → ℝ≥0) → ℝ := fun z t ↦
    (∑ i : Fin n, (t i : ℝ)) ^ ℓ * (S_t t z / ‖1 - W t z‖)
  have hg_int : Integrable g_dom μ := by
    have hexp : (fun t : Fin n → ℝ≥0 ↦ (∑ i : Fin n, (t i : ℝ)) ^ ℓ) = fun t ↦
        ∑ α ∈ multiIndicesOfDeg n ℓ,
          (Nat.multinomial Finset.univ α : ℝ) * ∏ i : Fin n, (t i : ℝ) ^ α i := by
      ext t; exact Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ (t i : ℝ)) ℓ
    refine (?_ : Integrable (fun t : Fin n → ℝ≥0 ↦ (∑ i, (t i : ℝ)) ^ ℓ) μ).mul_const _
    rw [hexp]; exact integrable_finsetSum _ fun α hα ↦
      (hmom α (mem_multiIndicesOfDeg_iff.mp hα).le).1.const_mul _
  have hG_cont_le : ∀ {z : Fin n → ℂ}, z ∈ multidimNontangentialSector n ε →
      Continuous (G z) ∧ ∀ t, ‖G z t‖ ≤ g_dom t := fun {z} hz ↦
    ⟨Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun t h0 ↦ by
      have hle := (multidim_kernel_bounds hε0 hεpi hz t).1
      dsimp only [W] at h0; rw [h0] at hle; linarith), fun t ↦ by
      rw [Real.norm_of_nonneg (by dsimp only [G, S_t]; positivity)]
      obtain ⟨hsin_le, hSt_le⟩ := multidim_kernel_bounds hε0 hεpi hz t
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ (lt_of_lt_of_le hsin_pos hsin_le), le_inv_mul_iff₀ hsin_pos, mul_comm]
      exact hSt_le⟩
  have hG_tend : Tendsto (fun z : Fin n → ℂ ↦ ∫ t : Fin n → ℝ≥0, G z t ∂μ)
      (multidimNontangentialFilter n ε) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Fin n → ℝ≥0, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_filter_of_dominated_convergence g_dom ?_ ?_ hg_int ?_
    · filter_upwards [eventually_mem_multidimNontangentialSector n ε] with z hz
      exact (hG_cont_le hz).1.aestronglyMeasurable
    · filter_upwards [eventually_mem_multidimNontangentialSector n ε] with z hz
      exact Eventually.of_forall (hG_cont_le hz).2
    · refine Eventually.of_forall fun t ↦ ?_
      have hSt0 : Tendsto (fun z ↦ S_t t z) (multidimNontangentialFilter n ε) (𝓝 0) := by
        dsimp only [S_t]; rw [show (0 : ℝ) = ∑ _ : Fin n, (0 : ℝ) by simp]
        refine tendsto_finsetSum _ fun i _ ↦ ?_
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
          (tendsto_norm_coord_multidimNontangentialFilter ε i)).const_mul (t i : ℝ)
      have hW0 : Tendsto (fun z ↦ W t z) (multidimNontangentialFilter n ε) (𝓝 0) := by
        dsimp only [W]; rw [show (0 : ℂ) = ∑ _ : Fin n, (0 : ℂ) by simp]
        refine tendsto_finsetSum _ fun i _ ↦ ?_
        simpa [div_eq_mul_inv] using (tendsto_inv_pow_nhds_zero
          (tendsto_norm_coord_multidimNontangentialFilter ε i) le_rfl).const_mul ((t i : ℝ) : ℂ)
      have h1W : Tendsto (fun z ↦ ‖1 - W t z‖) (multidimNontangentialFilter n ε) (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hW0).norm
      have hdiv0 : Tendsto (fun z ↦ S_t t z / ‖1 - W t z‖)
          (multidimNontangentialFilter n ε) (𝓝 0) := by
        simpa only [Pi.div_def, zero_div] using hSt0.div h1W one_ne_zero
      simpa [G] using hdiv0.const_mul ((∑ i : Fin n, (t i : ℝ)) ^ ℓ)
  rw [isLittleO_iff]; intro c hc
  have hc_fac : 0 < c / (Nat.factorial ℓ : ℝ) :=
    div_pos hc (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))
  have hG_small := ((tendsto_iff_norm_sub_tendsto_zero.mp hG_tend).eventually
    (gt_mem_nhds hc_fac)).mono fun _ hz ↦ (by simpa using hz : |∫ t, G _ t ∂μ| < _)
  have hnorm_pos := (tendsto_norm_prod_multidimNontangentialFilter hn ε).eventually
    (eventually_gt_atTop (0 : ℝ))
  filter_upwards [eventually_mem_multidimNontangentialSector n ε, hG_small, hnorm_pos]
    with z hz hzG _
  obtain ⟨hdiff_eq, hrem_int⟩ :=
    stieltjesTransformMultidim_sub_partialSum_eq hmom hε0 hεpi hz
  have hG_int : Integrable (G z) μ :=
    hg_int.mono' (hG_cont_le hz).1.aestronglyMeasurable (Eventually.of_forall (hG_cont_le hz).2)
  have hpnt_le : ∀ t : Fin n → ℝ≥0,
      ‖W t z ^ (ℓ + 1) / (1 - W t z)‖ ≤ (∑ i : Fin n, 1 / ‖z i‖) ^ ℓ * G z t := fun t ↦ by
    have hW_le : ‖W t z‖ ≤ S_t t z :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by simp [abs_of_nonneg (t i).coe_nonneg])
    have hSt_le_U : S_t t z ≤ (∑ i : Fin n, (t i : ℝ)) * (∑ i : Fin n, 1 / ‖z i‖) := by
      dsimp only [S_t]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [div_eq_mul_one_div]; refine mul_le_mul_of_nonneg_left ?_ (t i).coe_nonneg
      exact Finset.single_le_sum (f := fun j : Fin n ↦ 1 / ‖z j‖)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    have hSt_nn : 0 ≤ S_t t z := Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [norm_div, norm_pow, pow_succ]
    calc
      ‖W t z‖ ^ ℓ * ‖W t z‖ / ‖1 - W t z‖ ≤ S_t t z ^ ℓ * S_t t z / ‖1 - W t z‖ := by gcongr
      _ ≤ ((∑ i : Fin n, (t i : ℝ)) * (∑ i : Fin n, 1 / ‖z i‖)) ^ ℓ *
            (S_t t z / ‖1 - W t z‖) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hSt_nn hSt_le_U ℓ) (by positivity)
      _ = (∑ i : Fin n, 1 / ‖z i‖) ^ ℓ * G z t := by dsimp only [G]; rw [mul_pow]; ring
  have hint_norm_le : ‖∫ t : Fin n → ℝ≥0, W t z ^ (ℓ + 1) / (1 - W t z) ∂μ‖ ≤
      (∑ i : Fin n, 1 / ‖z i‖) ^ ℓ * ∫ t : Fin n → ℝ≥0, G z t ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono hrem_int.norm (hG_int.const_mul _) hpnt_le
  have hG_int_nn : 0 ≤ ∫ t : Fin n → ℝ≥0, G z t ∂μ :=
    integral_nonneg fun t ↦ by dsimp only [G, S_t]; positivity
  rw [hdiff_eq, norm_mul, norm_neg, norm_div, norm_one, norm_prod,
    Real.norm_of_nonneg (multidimNormScale_nonneg ℓ z)]
  calc
    (1 / ∏ i : Fin n, ‖z i‖) * ‖∫ t : Fin n → ℝ≥0, W t z ^ (ℓ + 1) / (1 - W t z) ∂μ‖
      ≤ ((1 / ∏ i : Fin n, ‖z i‖) * (∑ i : Fin n, 1 / ‖z i‖) ^ ℓ) *
          ∫ t : Fin n → ℝ≥0, G z t ∂μ := by
        have := mul_le_mul_of_nonneg_left hint_norm_le (by positivity : 0 ≤ 1 / ∏ i : Fin n, ‖z i‖)
        linarith
    _ ≤ ((Nat.factorial ℓ : ℝ) * multidimNormScale ℓ z) * (c / (Nat.factorial ℓ : ℝ)) :=
        mul_le_mul (inv_prod_mul_sum_inv_pow_le_normScale ℓ z) ((le_abs_self _).trans hzG.le)
          hG_int_nn (mul_nonneg (Nat.cast_nonneg _) (multidimNormScale_nonneg ℓ z))
    _ = c * multidimNormScale ℓ z := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)]

/-! ### Section 5: Diagonal ($d_0$) and Shifted-Diagonal ($d_{j_1, \dots, j_n}$) Reductions -/

/-- A multidimensional sequence $s \colon \mathbb{N}^n \to \mathbb{R}$ is a *main-diagonal*
($d_0$-diagonal) sequence if $s_\alpha = 0$ whenever $\alpha_j \ne \alpha_k$ for some $j, k$. -/
def IsMainDiagonalSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ) : Prop :=
  ∀ (α : Fin n → ℕ) (j k : Fin n), α j ≠ α k → s α = 0
theorem isMainDiagonalSeq_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    IsMainDiagonalSeq s = (∀ (α : Fin n → ℕ) (j k : Fin n), α j ≠ α k → s α = 0) := by rfl
@[simp, grind =] theorem isMainDiagonalSeq_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ} :
    IsMainDiagonalSeq s ↔ ∀ (α : Fin n → ℕ) (j k : Fin n), α j ≠ α k → s α = 0 := Iff.rfl

/-- The $d_0$-associated 1D sequence
$\mathfrak{s}_j^{(d_0)} = \binom{n \cdot j}{j, \dots, j} s_{j, \dots, j}$. -/
def d0AssocSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ) (j : ℕ) : ℝ :=
  (Nat.multinomial Finset.univ (fun _ : Fin n ↦ j) : ℝ) * s (fun _ ↦ j)
theorem d0AssocSeq_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) (j : ℕ) :
    d0AssocSeq s j = (Nat.multinomial Finset.univ (fun _ : Fin n ↦ j) : ℝ) * s (fun _ ↦ j) := by rfl
@[simp, grind =] theorem d0AssocSeq_apply {n : ℕ} (s : (Fin n → ℕ) → ℝ) (j : ℕ) :
    d0AssocSeq s j = (Nat.multinomial Finset.univ (fun _ : Fin n ↦ j) : ℝ) * s (fun _ ↦ j) := by rfl

/-- A function $F \colon \mathbb{C}^n \to \mathbb{C}$ solves the $d_0$-diagonal truncated moment
problem of order $\ell$ if $F(z)$ admits the inverse-power expansion with moments `d0AssocSeq s`
in $\prod_{i=1}^n z_i$ along every nontangential sector $\varepsilon \in (0, \pi / 2)$. -/
def SolvesD0TruncatedMP {n : ℕ} (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ) (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ ε ∈ Ioo 0 (Real.pi / 2), HasInvPowerAsymptotic (multidimNontangentialFilter n ε)
    (fun z ↦ ∏ i : Fin n, z i) (d0AssocSeq s) ℓ F
theorem solvesD0TruncatedMP_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ) (F : (Fin n → ℂ) → ℂ) :
    SolvesD0TruncatedMP s ℓ F = ∀ ε ∈ Ioo 0 (Real.pi / 2), HasInvPowerAsymptotic
      (multidimNontangentialFilter n ε) (fun z ↦ ∏ i : Fin n, z i) (d0AssocSeq s) ℓ F := by rfl
@[simp, grind =] theorem solvesD0TruncatedMP_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ} {ℓ : ℕ}
    {F : (Fin n → ℂ) → ℂ} : SolvesD0TruncatedMP s ℓ F ↔ ∀ ε ∈ Ioo 0 (Real.pi / 2),
      HasInvPowerAsymptotic (multidimNontangentialFilter n ε) (fun z ↦ ∏ i : Fin n, z i)
        (d0AssocSeq s) ℓ F := Iff.rfl

/-- A function $F \colon \mathbb{C}^n \to \mathbb{C}$ solves the $d_0$-diagonal full moment
problem if it solves `SolvesD0TruncatedMP s ℓ F` for all $\ell \in \mathbb{N}$. -/
def SolvesD0FullMP {n : ℕ} (s : (Fin n → ℕ) → ℝ) (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ ℓ : ℕ, SolvesD0TruncatedMP s ℓ F
theorem solvesD0FullMP_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) (F : (Fin n → ℂ) → ℂ) :
    SolvesD0FullMP s F = (∀ ℓ : ℕ, SolvesD0TruncatedMP s ℓ F) := by rfl
@[simp, grind =] theorem solvesD0FullMP_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {F : (Fin n → ℂ) → ℂ} : SolvesD0FullMP s F ↔ ∀ ℓ : ℕ, SolvesD0TruncatedMP s ℓ F := Iff.rfl

/-- For $n \ge 1$ and a main-diagonal sequence $s$, the multidimensional partial sum up to total
degree $n \ell$ collapses to the 1D inverse-power partial sum of `d0AssocSeq s` in
$\prod_{i=1}^n z_i$. -/
theorem multidimPartialSum_eq_d0 {n : ℕ} (hn : 1 ≤ n) {s : (Fin n → ℕ) → ℝ}
    (hs : IsMainDiagonalSeq s) (ℓ : ℕ) (z : Fin n → ℂ) :
    multidimPartialSum s (n * ℓ) z =
      invPowerPartialSum (d0AssocSeq s) ℓ (∏ i : Fin n, z i) := by
  rw [multidimPartialSum_def, invPowerPartialSum_def]; congr 1
  let i₀ : Fin n := ⟨0, hn⟩
  have hinner : ∀ k : ℕ, (∑ α ∈ multiIndicesOfDeg n k,
      (Nat.multinomial Finset.univ α : ℂ) * (s α : ℂ) / ∏ i : Fin n, z i ^ (α i + 1)) =
      if n ∣ k then (d0AssocSeq s (k / n) : ℂ) / (∏ i : Fin n, z i) ^ (k / n + 1) else 0 := by
    intro k; split_ifs with hdvd
    · obtain ⟨j, rfl⟩ := hdvd; rw [Nat.mul_div_cancel_left j hn]
      have hmem : (fun _ : Fin n ↦ j) ∈ multiIndicesOfDeg n (n * j) := by
        rw [mem_multiIndicesOfDeg_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      rw [Finset.sum_eq_single (fun _ : Fin n ↦ j)]
      · rw [d0AssocSeq_apply, ofReal_mul, ofReal_natCast, Finset.prod_pow]
      · intro α hα hne
        have hex : ∃ i, α i ≠ α i₀ := by
          by_contra! hall; have hconst : α = fun _ ↦ α i₀ := funext hall
          have hdeg := mem_multiIndicesOfDeg_iff.mp hα
          rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdeg
          exact hne (hconst.trans (by simp [Nat.mul_left_cancel hn hdeg]))
        obtain ⟨i, hi⟩ := hex; simp [hs α i i₀ hi]
      · exact fun hnot ↦ absurd hmem hnot
    · refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hex : ∃ i, α i ≠ α i₀ := by
        by_contra! hall; have hdeg := mem_multiIndicesOfDeg_iff.mp hα
        rw [funext hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdeg
        exact hdvd ⟨α i₀, hdeg.symm⟩
      obtain ⟨i, hi⟩ := hex; simp [hs α i i₀ hi]
  simp_rw [hinner]; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ k / n) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkr, j, rfl⟩
    rw [Nat.mul_div_cancel_left j hn, Finset.mem_range]
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left_iff hn).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)))
  · intro k₁ hk₁ k₂ hk₂ heq
    rcases (Finset.mem_filter.mp hk₁).2 with ⟨j₁, rfl⟩
    rcases (Finset.mem_filter.mp hk₂).2 with ⟨j₂, rfl⟩
    rw [Nat.mul_div_cancel_left j₁ hn, Nat.mul_div_cancel_left j₂ hn] at heq; rw [heq]
  · intro j hj
    exact ⟨n * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.mul_le_mul_left n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))),
      ⟨j, rfl⟩⟩, Nat.mul_div_cancel_left j hn⟩

/-- Every solution of `SolvesD0TruncatedMP s ℓ F` for a main-diagonal sequence $s$ ($n \ge 1$)
solves `SolvesMultidimTruncatedMP s (n * ℓ) F`. -/
theorem SolvesD0TruncatedMP.solvesMultidimTruncatedMP {n : ℕ} (hn : 1 ≤ n)
    {s : (Fin n → ℕ) → ℝ} (hs : IsMainDiagonalSeq s) {ℓ : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : SolvesD0TruncatedMP s ℓ F) : SolvesMultidimTruncatedMP s (n * ℓ) F := fun ε hε ↦ by
  have hbound : (fun z : Fin n → ℂ ↦ 1 / (∏ i : Fin n, z i) ^ (ℓ + 1)) =O[
      multidimNontangentialFilter n ε] (multidimNormScale (n * ℓ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
      rw [one_mul, norm_div, norm_one, norm_pow, norm_prod, ← Finset.prod_pow,
        Real.norm_of_nonneg (multidimNormScale_nonneg (n * ℓ) z), multidimNormScale_def]
      exact Finset.single_le_sum (f := fun α : Fin n → ℕ ↦ 1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1))
        (fun _ _ ↦ by positivity) (by
          rw [mem_multiIndicesOfDeg_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]))
  exact ((hasInvPowerAsymptotic_iff.mp (hF ε hε)).trans_isBigO hbound).congr_left
    fun z ↦ by rw [multidimPartialSum_eq_d0 hn hs]

/-- A shift tuple $j \in \mathbb{N}^n$ indexes a shifted diagonal if $\exists k,\, j_k = 0$. -/
def IsValidDiagShift {n : ℕ} (jShift : Fin n → ℕ) : Prop := ∃ k : Fin n, jShift k = 0
theorem isValidDiagShift_def {n : ℕ} (jShift : Fin n → ℕ) :
    IsValidDiagShift jShift = (∃ k : Fin n, jShift k = 0) := by rfl
@[simp, grind =] theorem isValidDiagShift_iff {n : ℕ} {jShift : Fin n → ℕ} :
    IsValidDiagShift jShift ↔ ∃ k : Fin n, jShift k = 0 := Iff.rfl

/-- For $n \ge 1$, the zero shift tuple $(0, \dots, 0)$ satisfies `IsValidDiagShift`. -/
theorem isValidDiagShift_zero {n : ℕ} (hn : 1 ≤ n) : IsValidDiagShift (0 : Fin n → ℕ) :=
  ⟨⟨0, hn⟩, rfl⟩

/-- A multidimensional sequence $s \colon \mathbb{N}^n \to \mathbb{R}$ is supported on the
$j$-shifted diagonal if $s_\alpha = 0$ unless $\alpha_k = j_k + m$ for some $m \in \mathbb{N}$. -/
def IsShiftedDiagonalSeq {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) : Prop :=
  ∀ α : Fin n → ℕ, (¬ ∃ m : ℕ, ∀ k : Fin n, α k = jShift k + m) → s α = 0
theorem isShiftedDiagonalSeq_def {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) :
    IsShiftedDiagonalSeq jShift s =
      (∀ α : Fin n → ℕ, (¬ ∃ m : ℕ, ∀ k : Fin n, α k = jShift k + m) → s α = 0) := by rfl
@[simp, grind =] theorem isShiftedDiagonalSeq_iff {n : ℕ} {jShift : Fin n → ℕ}
    {s : (Fin n → ℕ) → ℝ} : IsShiftedDiagonalSeq jShift s ↔
      ∀ α : Fin n → ℕ, (¬ ∃ m : ℕ, ∀ k : Fin n, α k = jShift k + m) → s α = 0 := Iff.rfl

/-- A sequence is $d_{0,\dots,0}$-diagonal iff it is main-diagonal (`IsMainDiagonalSeq`). -/
theorem isShiftedDiagonalSeq_zero_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ} :
    IsShiftedDiagonalSeq 0 s ↔ IsMainDiagonalSeq s := by
  refine ⟨fun hs α j k hjk ↦ hs α fun ⟨m, hm⟩ ↦ hjk (by simp [hm j, hm k]), fun hs α hnot ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd ⟨0, fun k ↦ Fin.elim0 k⟩ hnot
  · let i₀ : Fin n := ⟨0, hn⟩
    have hex : ∃ k : Fin n, α k ≠ α i₀ := by
      by_contra! hall; exact hnot ⟨α i₀, fun k ↦ by simp [hall k]⟩
    obtain ⟨k, hk⟩ := hex; exact hs α k i₀ hk

/-- The $d_{j_1, \dots, j_n}$-associated 1D sequence
$\mathfrak{s}_m^{(d_j)} = \binom{m n + \sum_k j_k}{j_1 + m, \dots, j_n + m} s_{j + m}$. -/
def shiftedDiagAssocSeq {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (m : ℕ) : ℝ :=
  (Nat.multinomial Finset.univ (fun k : Fin n ↦ jShift k + m) : ℝ) * s (fun k ↦ jShift k + m)
theorem shiftedDiagAssocSeq_def {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (m : ℕ) :
    shiftedDiagAssocSeq jShift s m =
      (Nat.multinomial Finset.univ (fun k : Fin n ↦ jShift k + m) : ℝ) *
        s (fun k ↦ jShift k + m) := by rfl
@[simp] theorem shiftedDiagAssocSeq_zero_eq_d0AssocSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    shiftedDiagAssocSeq 0 s = d0AssocSeq s := by ext m; simp [shiftedDiagAssocSeq_def]

/-- The $d_{j_1, \dots, j_n}$-shifted-diagonal partial sum
$-\sum_{m=0}^\ell \mathfrak{s}_m^{(d_j)} / \prod_{i=1}^n z_i^{j_i + m + 1}$. -/
def shiftedDiagPartialSum {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ)
    (z : Fin n → ℂ) : ℂ :=
  - ∑ m ∈ Finset.range (ℓ + 1),
    (shiftedDiagAssocSeq jShift s m : ℂ) / ∏ i : Fin n, z i ^ (jShift i + m + 1)
theorem shiftedDiagPartialSum_def {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ)
    (z : Fin n → ℂ) : shiftedDiagPartialSum jShift s ℓ z = - ∑ m ∈ Finset.range (ℓ + 1),
      (shiftedDiagAssocSeq jShift s m : ℂ) / ∏ i : Fin n, z i ^ (jShift i + m + 1) := by rfl

/-- A function $F \colon \mathbb{C}^n \to \mathbb{C}$ solves the $d_{j_1, \dots, j_n}$-diagonal
truncated moment problem of order $\ell$ if `F z - shiftedDiagPartialSum jShift s ℓ z` is
$o(1 / \prod_i z_i^{j_i + \ell + 1})$ for every $\varepsilon \in (0, \pi / 2)$. -/
def SolvesShiftedDiagTruncatedMP {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ)
    (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ ε ∈ Ioo 0 (Real.pi / 2), (fun z ↦ F z - shiftedDiagPartialSum jShift s ℓ z) =o[
    multidimNontangentialFilter n ε] (fun z ↦ 1 / ∏ i : Fin n, z i ^ (jShift i + ℓ + 1))
theorem solvesShiftedDiagTruncatedMP_def {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ)
    (ℓ : ℕ) (F : (Fin n → ℂ) → ℂ) : SolvesShiftedDiagTruncatedMP jShift s ℓ F =
      (∀ ε ∈ Ioo 0 (Real.pi / 2), (fun z ↦ F z - shiftedDiagPartialSum jShift s ℓ z) =o[
        multidimNontangentialFilter n ε] (fun z ↦ 1 / ∏ i : Fin n, z i ^ (jShift i + ℓ + 1))) := by
  rfl
@[simp, grind =] theorem solvesShiftedDiagTruncatedMP_iff {n : ℕ} {jShift : Fin n → ℕ}
    {s : (Fin n → ℕ) → ℝ} {ℓ : ℕ} {F : (Fin n → ℂ) → ℂ} :
    SolvesShiftedDiagTruncatedMP jShift s ℓ F ↔ ∀ ε ∈ Ioo 0 (Real.pi / 2),
      (fun z ↦ F z - shiftedDiagPartialSum jShift s ℓ z) =o[multidimNontangentialFilter n ε]
        (fun z ↦ 1 / ∏ i : Fin n, z i ^ (jShift i + ℓ + 1)) := Iff.rfl

private lemma prod_pow_shift_add {n : ℕ} (jShift : Fin n → ℕ) (m : ℕ) (z : Fin n → ℂ) :
    (∏ i : Fin n, z i ^ (jShift i + m + 1)) =
      (∏ i : Fin n, z i ^ jShift i) * (∏ i : Fin n, z i) ^ (m + 1) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [add_assoc, pow_add]

/-- **Shifted-diagonal asymptotic reduction.** $F$ solves the $d_{j_1, \dots, j_n}$-diagonal
truncated moment problem of order $\ell$ iff $z \mapsto F(z) \prod_{i=1}^n z_i^{j_i}$ admits the
inverse-power expansion with moments `shiftedDiagAssocSeq jShift s` in $\prod_{i=1}^n z_i$ along
every nontangential sector $\varepsilon \in (0, \pi / 2)$. -/
theorem solvesShiftedDiagTruncatedMP_iff_mul_prod_pow {n : ℕ} (jShift : Fin n → ℕ)
    (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ) (F : (Fin n → ℂ) → ℂ) :
    SolvesShiftedDiagTruncatedMP jShift s ℓ F ↔ ∀ ε ∈ Ioo 0 (Real.pi / 2),
      HasInvPowerAsymptotic (multidimNontangentialFilter n ε) (fun z ↦ ∏ i : Fin n, z i)
        (shiftedDiagAssocSeq jShift s) ℓ (fun z ↦ F z * ∏ i : Fin n, z i ^ jShift i) := by
  refine forall₂_congr fun ε ⟨hε0, _⟩ ↦ ?_
  rw [hasInvPowerAsymptotic_iff]
  have hP_ne : ∀ᶠ z : Fin n → ℂ in multidimNontangentialFilter n ε,
      (∏ i : Fin n, z i ^ jShift i) ≠ 0 := by
    filter_upwards [eventually_mem_multidimNontangentialSector n ε] with z hz
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (ne_zero_of_mem_nontangentialSector hε0 (hz i))
  have hmul_lhs : ∀ z : Fin n → ℂ, (∏ i : Fin n, z i ^ jShift i) ≠ 0 →
      (F z - shiftedDiagPartialSum jShift s ℓ z) * (∏ i : Fin n, z i ^ jShift i) =
        F z * (∏ i : Fin n, z i ^ jShift i) -
          invPowerPartialSum (shiftedDiagAssocSeq jShift s) ℓ (∏ i : Fin n, z i) := fun z hP ↦ by
    rw [sub_mul, shiftedDiagPartialSum_def, invPowerPartialSum_def, neg_mul, Finset.sum_mul]
    congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [prod_pow_shift_add]; field_simp [hP]
  have hmul_rhs : ∀ z : Fin n → ℂ, (∏ i : Fin n, z i ^ jShift i) ≠ 0 →
      (1 / ∏ i : Fin n, z i ^ (jShift i + ℓ + 1)) * (∏ i : Fin n, z i ^ jShift i) =
        1 / (∏ i : Fin n, z i) ^ (ℓ + 1) := fun z hP ↦ by rw [prod_pow_shift_add]; field_simp [hP]
  refine ⟨fun h ↦ isLittleO_iff.mpr fun c hc ↦ ?_, fun h ↦ isLittleO_iff.mpr fun c hc ↦ ?_⟩
  · filter_upwards [h.def hc, hP_ne] with z hz hP
    have h1 := mul_le_mul_of_nonneg_right hz (norm_nonneg (∏ i : Fin n, z i ^ jShift i))
    rwa [← norm_mul, mul_assoc, ← norm_mul, hmul_lhs z hP, hmul_rhs z hP] at h1
  · filter_upwards [h.def hc, hP_ne] with z hz hP
    rw [← hmul_lhs z hP, ← hmul_rhs z hP, norm_mul, norm_mul, ← mul_assoc] at hz
    exact le_of_mul_le_mul_right hz (norm_pos_iff.mpr hP)

/-- At shift $0$, `SolvesShiftedDiagTruncatedMP` coincides with `SolvesD0TruncatedMP`. -/
theorem solvesShiftedDiagTruncatedMP_zero_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ} {ℓ : ℕ}
    {F : (Fin n → ℂ) → ℂ} :
    SolvesShiftedDiagTruncatedMP 0 s ℓ F ↔ SolvesD0TruncatedMP s ℓ F := by
  rw [solvesShiftedDiagTruncatedMP_iff_mul_prod_pow, solvesD0TruncatedMP_iff]; simp

/-- A function $F \colon \mathbb{C}^n \to \mathbb{C}$ solves the $d_{j_1, \dots, j_n}$-diagonal
full moment problem if it solves `SolvesShiftedDiagTruncatedMP jShift s ℓ F` for all $\ell$. -/
def SolvesShiftedDiagFullMP {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ)
    (F : (Fin n → ℂ) → ℂ) : Prop := ∀ ℓ : ℕ, SolvesShiftedDiagTruncatedMP jShift s ℓ F
theorem solvesShiftedDiagFullMP_def {n : ℕ} (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ)
    (F : (Fin n → ℂ) → ℂ) : SolvesShiftedDiagFullMP jShift s F =
      (∀ ℓ : ℕ, SolvesShiftedDiagTruncatedMP jShift s ℓ F) := by rfl
@[simp, grind =] theorem solvesShiftedDiagFullMP_iff {n : ℕ} {jShift : Fin n → ℕ}
    {s : (Fin n → ℕ) → ℝ} {F : (Fin n → ℂ) → ℂ} : SolvesShiftedDiagFullMP jShift s F ↔
      ∀ ℓ : ℕ, SolvesShiftedDiagTruncatedMP jShift s ℓ F := Iff.rfl

/-- At shift $0$, `SolvesShiftedDiagFullMP` coincides with `SolvesD0FullMP`. -/
theorem solvesShiftedDiagFullMP_zero_iff {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {F : (Fin n → ℂ) → ℂ} : SolvesShiftedDiagFullMP 0 s F ↔ SolvesD0FullMP s F := by
  simp only [solvesShiftedDiagFullMP_iff, solvesD0FullMP_iff, solvesShiftedDiagTruncatedMP_zero_iff]

end Papers.arxiv_2501_05853

end
end
