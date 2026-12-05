module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudianor O. Alves, Rui Ding, Chao Ji,
   "Existence and multiplicity of normalized solutions for the generalized
   Kadomtsev-Petviashvili equation in $\mathbb{R}^2$", arXiv:2506.04967,
   https://arxiv.org/abs/2506.04967. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04967.SupercriticalGroundState

import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.ProfileSplitting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Genuine-Carrier Counterexamples for Audited Source Discrepancies (`arXiv:2506.04967v1`)

Self-contained genuine-carrier counterexamples on `TauCeti.PlanarKPEnergy` under standard Lean
axioms for the three source discrepancies documented in `README.md#formalization-notes`:

1. **Lemma 4.8 (`\label{profile}`, lines 872--893)**: `erratum_lemma_4_8_missing_neg_multiplier`
   shows that for every `10 / 3 < q < 6` and `a > 0`, without a negative upper bound on the
   Lagrange multipliers (`\limsup_{n \to \infty} \lambda_n < 0`), there exists a bounded
   constrained Palais--Smale sequence `(u_n) \subset S(a)` for `(powerEnergy q)|_{S(a)}` at energy
   level `0` whose multipliers satisfy `sphereMultiplier (powerEnergy q) (u_n) → 0` and for which
   no subsequence admits a finite decomposition into nonzero profiles modulo diverging spatial
   translations.
2. **Lemma 4.9 proof step (line 917)**: `erratum_lemma_4_9_scale_time_nonzero` shows that for
   every `10 / 3 < q < 6`, `a > 0`, `θ > 1`, and every Jeanjean sequence `(u_n) ⊂ S(a)` with
   `J(u_n) → γ(a)` and `P(u_n) → 0`, the unique fiber scaling time `t(n, θ)` satisfying
   `kpScale (θ • u_n) (t(n, θ)) ∈ pohozaevSet q (θ * a)` converges to
   `-((q - 2) / (q - 10 / 3)) * Real.log θ < 0` rather than `0`.
3. **Lemma 5.1 (`\label{lem5-g}`, `\eqref{eq-a0}`, lines 1009--1036 & 1082--1086)**:
   `errataEnvelope`, `errataK`, `errataRho`, `errataEnvelope_unique_max_on_Ioi`, and
   `erratum_lemma_5_1_a0_exponent` show that for every `2 < q < 10 / 3 < p < 6` and `μ > 0`, the
   unique global maximum of `ρ ↦ g_a(ρ)` on `(0, \infty)` equals `1 / 2 - K * a ^ (4 / 3)` rather
   than `1 / 2 - K * a ^ 2`; consequently, at the printed formula `a_0 = (1 / (2 * K)) ^ (1 / 2)`
   (`\eqref{eq-a0}`), `\max_{\rho > 0} g_{a_0}(\rho) = (1 / 2) * (1 - (2 * K) ^ (1 / 3)) \ne 0`
   whenever `2 * K \ne 1` (and such `μ > 0` exists for every `2 < q < 10 / 3 < p < 6`), whereas
   the repaired threshold `a_{0,\mathrm{true}} = (1 / (2 * K)) ^ (3 / 4)` satisfies
   `\max_{\rho > 0} g_{a_{0,\mathrm{true}}}(\rho) = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04967

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Erratum 1: Lemma 4.8 missing negative-multiplier hypothesis -/

/-- **Counterexample to unamended Lemma 4.8 (`\label{profile}`, lines 872--893)**:
for any `10 / 3 < q < 6` and `0 < a`, there exists a sequence `u : ℕ → PlanarKPEnergy` bounded in
`PlanarKPEnergy` that is a constrained `(PS)` sequence for `(powerEnergy q)|_{S(a)}` at level `0`
with Lagrange multipliers `sphereMultiplier (powerEnergy q) (u n) → 0`, yet no strictly increasing
subsequence admits a finite decomposition into nonzero profiles with pairwise-diverging translation
centers, proved under standard Lean axioms. -/
theorem erratum_lemma_4_8_missing_neg_multiplier {q a : ℝ} (hq : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) :
    ∃ u : ℕ → PlanarKPEnergy,
      (∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) ∧
      IsSpherePSSeq (powerEnergy q) a 0 u ∧
      Tendsto (fun n ↦ sphereMultiplier (powerEnergy q) (u n)) atTop (𝓝 0) ∧
      ¬ ∃ (N : ℕ) (w : Fin N → PlanarKPEnergy) (z : Fin N → ℕ → E₂) (φ : ℕ → ℕ),
        StrictMono φ ∧
        (∀ i : Fin N, w i ≠ 0) ∧
        (∀ i j : Fin N, i ≠ j → Tendsto (fun n ↦ ‖z i n - z j n‖) atTop atTop) ∧
        Tendsto (fun n ↦ ‖u (φ n) - ∑ i : Fin N, translate (z i n) (w i)‖) atTop (𝓝 0) := by
  have hq2 : 2 < q := by linarith
  obtain ⟨u, hu_norm, hu_bdd, hJ_lim, -, htan_lim, hmult_lim, hno_prof⟩ :=
    PaperLib.PlanarKP.exists_bounded_ps_without_neg_multiplier_failing_profile 1 0
      hq2 le_rfl hq6 ha
  have hu_sphere : ∀ n, u n ∈ sphere a := fun n ↦
    (mem_sphere_iff_norm_val ha.le).mpr (hu_norm n)
  have hpow_eq : powerEnergy q = kpCombinedFunctional 1 0 q q :=
    powerEnergy_eq_kpCombinedFunctional hq2 hq6
  refine ⟨u, hu_bdd, (isSpherePSSeq_iff _ _ _ _).mpr ⟨hu_sphere, ?_, ?_⟩, ?_, hno_prof⟩
  · simpa only [hpow_eq] using hJ_lim
  · refine htan_lim.congr fun n ↦ ?_
    have hne := kpValDual_ne_zero_of_mem_sphere ha (hu_sphere n)
    rw [← Variational.norm_sub_lagrangeMultiplier_smul_eq hne,
      ← sphereMultiplier_def, norm_fderiv_sub_sphereMultiplier_eq ha (hu_sphere n), hpow_eq]
  · simpa only [hpow_eq, sphereMultiplier_def] using hmult_lim

/-! ### Erratum 2: Lemma 5.1 (`\label{lem5-g}`, `\eqref{eq-a0}`) mass-threshold exponent -/

/-- The Section 5 Gagliardo--Nirenberg energy envelope `h(a, ρ) = g_a(ρ)` (lines 1002--1004):
`errataEnvelope μ q p a ρ = 1 / 2 - (μ / q) C_q ρ^(q β_q - 2) a^((1 - β_q) q) -
(1 / p) C_p ρ^(p β_p - 2) a^((1 - β_p) p)`. -/
def errataEnvelope (μ q p a ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (μ / q) * gnConst q * ρ ^ (q * gnBeta q - 2) * a ^ ((1 - gnBeta q) * q) -
    (1 / p) * gnConst p * ρ ^ (p * gnBeta p - 2) * a ^ ((1 - gnBeta p) * p)

/-- Definitional unfolding lemma for `errataEnvelope`. -/
theorem errataEnvelope_def (μ q p a ρ : ℝ) :
    errataEnvelope μ q p a ρ =
      (1 / 2 : ℝ) - (μ / q) * gnConst q * ρ ^ (q * gnBeta q - 2) * a ^ ((1 - gnBeta q) * q) -
        (1 / p) * gnConst p * ρ ^ (p * gnBeta p - 2) * a ^ ((1 - gnBeta p) * p) := by rfl

/-- Genuine-carrier lower bound `\eqref{Eq-Phi>f}` (line 1007) on `sphere a`:
for `0 ≤ μ`, `2 < q < 10 / 3 < p < 6`, `0 < a`, and `u ∈ sphere a`,
`errataEnvelope μ q p a (homoNorm u) * homoNorm u ^ 2 ≤ combinedEnergy μ q p u` under standard
Lean axioms. -/
theorem errataEnvelope_mul_homoNorm_sq_le_combinedEnergy {μ q p a : ℝ} (hμ : 0 ≤ μ)
    (hq2 : 2 < q) (hq10 : q < 10 / 3) (hp10 : 10 / 3 < p) (hp6 : p < 6) (ha : 0 < a)
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    errataEnvelope μ q p a (homoNorm u) * homoNorm u ^ 2 ≤ combinedEnergy μ q p u := by
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere ha hu
  have hhomo_pos : 0 < homoNorm u := homoNorm_pos_of_ne_zero hu_ne
  have hgn_q := gagliardo_nirenberg_of_mem_sphere ⟨hq2.le, by linarith⟩ ha.le hu
  have hgn_p := gagliardo_nirenberg_of_mem_sphere ⟨by linarith, hp6.le⟩ ha.le hu
  have hrpow_split : ∀ r : ℝ, homoNorm u ^ (r * gnBeta r - 2) * homoNorm u ^ 2 =
      homoNorm u ^ (r * gnBeta r) := fun r ↦ by
    rw [← Real.rpow_two, ← Real.rpow_add hhomo_pos, sub_add_cancel]
  have h1 : (μ / q) * (∫ z : E₂, |u.val z| ^ q) ≤
      (μ / q) * gnConst q * homoNorm u ^ (q * gnBeta q - 2) *
        a ^ ((1 - gnBeta q) * q) * homoNorm u ^ 2 := by
    calc (μ / q) * (∫ z : E₂, |u.val z| ^ q)
        ≤ (μ / q) * (gnConst q * a ^ ((1 - gnBeta q) * q) * homoNorm u ^ (q * gnBeta q)) :=
          mul_le_mul_of_nonneg_left hgn_q (div_nonneg hμ (by linarith))
      _ = (μ / q) * gnConst q * a ^ ((1 - gnBeta q) * q) *
            (homoNorm u ^ (q * gnBeta q - 2) * homoNorm u ^ 2) := by rw [hrpow_split q]; ring
      _ = (μ / q) * gnConst q * homoNorm u ^ (q * gnBeta q - 2) *
            a ^ ((1 - gnBeta q) * q) * homoNorm u ^ 2 := by ring
  have h2 : (1 / p) * (∫ z : E₂, |u.val z| ^ p) ≤
      (1 / p) * gnConst p * homoNorm u ^ (p * gnBeta p - 2) *
        a ^ ((1 - gnBeta p) * p) * homoNorm u ^ 2 := by
    calc (1 / p) * (∫ z : E₂, |u.val z| ^ p)
        ≤ (1 / p) * (gnConst p * a ^ ((1 - gnBeta p) * p) * homoNorm u ^ (p * gnBeta p)) :=
          mul_le_mul_of_nonneg_left hgn_p (one_div_nonneg.mpr (by linarith))
      _ = (1 / p) * gnConst p * a ^ ((1 - gnBeta p) * p) *
            (homoNorm u ^ (p * gnBeta p - 2) * homoNorm u ^ 2) := by rw [hrpow_split p]; ring
      _ = (1 / p) * gnConst p * homoNorm u ^ (p * gnBeta p - 2) *
            a ^ ((1 - gnBeta p) * p) * homoNorm u ^ 2 := by ring
  rw [errataEnvelope_def, combinedEnergy_def, ← sq_homoNorm]
  linarith

/-- The constant `K > 0` in **Lemma 5.1** (`\label{lem5-g}`, lines 1024--1034). -/
def errataK (μ q p : ℝ) : ℝ :=
  let ratio := -((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) * (gnConst q / gnConst p)
  (μ / q) * gnConst q * ratio ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) +
    (1 / p) * gnConst p * ratio ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q))

/-- Definitional unfolding lemma for `errataK`. -/
theorem errataK_def (μ q p : ℝ) :
    errataK μ q p =
      let ratio :=
        -((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) * (gnConst q / gnConst p)
      (μ / q) * gnConst q * ratio ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) +
        (1 / p) * gnConst p * ratio ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) := by
  rfl

/-- The critical point `ρ_a` (`\eqref{eq-rho0}`, lines 1044--1048) maximizing `g_a(ρ)` on `(0, ∞)`.
-/
def errataRho (μ q p a : ℝ) : ℝ :=
  let ratio := -((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) * (gnConst q / gnConst p)
  ratio ^ (1 / (p * gnBeta p - q * gnBeta q)) *
    a ^ (((1 - gnBeta q) * q - (1 - gnBeta p) * p) / (p * gnBeta p - q * gnBeta q))

/-- Definitional unfolding lemma for `errataRho`. -/
theorem errataRho_def (μ q p a : ℝ) :
    errataRho μ q p a =
      let ratio :=
        -((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) * (gnConst q / gnConst p)
      ratio ^ (1 / (p * gnBeta p - q * gnBeta q)) *
        a ^ (((1 - gnBeta q) * q - (1 - gnBeta p) * p) / (p * gnBeta p - q * gnBeta q)) := by rfl

/-- Strict positivity `0 < errataK μ q p` for `0 < μ` and `2 < q < 10 / 3 < p < 6`. -/
theorem errataK_pos {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (hp10 : 10 / 3 < p) :
    0 < errataK μ q p := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hqb : q * gnBeta q - 2 < 0 := by linarith [mul_gnBeta_lt_two_of_lt_ten_thirds hq0 hq10]
  have hpb : 0 < p * gnBeta p - 2 := by linarith [two_lt_mul_gnBeta_of_ten_thirds_lt hp10]
  have hrat_pos : 0 <
      -((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) * (gnConst q / gnConst p) :=
    mul_pos (mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos hqb hpb)) (by positivity))
      (div_pos (gnConst_pos q) (gnConst_pos p))
  rw [errataK_def]
  exact add_pos
    (mul_pos (mul_pos (div_pos hμ hq0) (gnConst_pos q)) (Real.rpow_pos_of_pos hrat_pos _))
    (mul_pos (mul_pos (one_div_pos.mpr hp0) (gnConst_pos p)) (Real.rpow_pos_of_pos hrat_pos _))

private lemma rpow_dip_pos {α γ t : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ht0 : 0 < t) (ht1 : t ≠ 1) :
    0 < (t ^ (-α) - 1) / α + (t ^ γ - 1) / γ := by
  let s : ℝ := Real.log t
  have hs_ne : s ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht0 ht1
  have h1 : -s < (t ^ (-α) - 1) / α := by
    have hne1 : -α * s ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hα.ne') hs_ne
    have he1 : -α * s + 1 < t ^ (-α) := by
      rw [Real.rpow_def_of_pos ht0, mul_comm (Real.log t) (-α)]
      exact Real.add_one_lt_exp hne1
    rw [lt_div_iff₀ hα]
    linarith
  have h2 : s < (t ^ γ - 1) / γ := by
    have hne2 : γ * s ≠ 0 := mul_ne_zero hγ.ne' hs_ne
    have he2 : γ * s + 1 < t ^ γ := by
      rw [Real.rpow_def_of_pos ht0, mul_comm (Real.log t) γ]
      exact Real.add_one_lt_exp hne2
    rw [lt_div_iff₀ hγ]
    linarith
  linarith

private lemma gn_a_exponents {q p : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3) (hp10 : 10 / 3 < p) :
    (((1 - gnBeta q) * q - (1 - gnBeta p) * p) / (p * gnBeta p - q * gnBeta q) = 1 / 3) ∧
    ((1 / 3 : ℝ) * (q * gnBeta q - 2) + (1 - gnBeta q) * q = 4 / 3) ∧
    ((1 / 3 : ℝ) * (p * gnBeta p - 2) + (1 - gnBeta p) * p = 4 / 3) := by
  have hq0 : q ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hpq : p - q ≠ 0 := by linarith
  rw [one_sub_gnBeta_mul hq0, one_sub_gnBeta_mul hp0, mul_gnBeta hq0, mul_gnBeta hp0]
  refine ⟨?_, by ring, by ring⟩
  have hnum : (6 - q) / 2 - (6 - p) / 2 = (p - q) / 2 := by ring
  have hden : (3 * p - 6) / 2 - (3 * q - 6) / 2 = 3 * ((p - q) / 2) := by ring
  rw [hnum, hden]
  field_simp [hpq]

/-- Exact evaluation and strict global maximization of `ρ ↦ errataEnvelope μ q p a ρ` on `(0, ∞)`
at `errataRho μ q p a`: for `0 < μ`, `2 < q < 10 / 3 < p < 6`, and `0 < a`, the unique global
maximum on `Ioi 0` equals `(1 / 2) - errataK μ q p * a ^ (4 / 3)` (not `1 / 2 - K * a ^ 2`),
proved under standard Lean axioms. -/
theorem errataEnvelope_unique_max_on_Ioi {μ q p a : ℝ} (hμ : 0 < μ) (hq2 : 2 < q)
    (hq10 : q < 10 / 3) (hp10 : 10 / 3 < p) (ha : 0 < a) :
    0 < errataRho μ q p a ∧
    errataEnvelope μ q p a (errataRho μ q p a) =
      (1 / 2 : ℝ) - errataK μ q p * a ^ (4 / 3 : ℝ) ∧
    (∀ ρ ∈ Ioi (0 : ℝ), ρ ≠ errataRho μ q p a →
      errataEnvelope μ q p a ρ < errataEnvelope μ q p a (errataRho μ q p a)) ∧
    (∃! ρ₀ : ℝ, ρ₀ ∈ Ioi (0 : ℝ) ∧ IsMaxOn (errataEnvelope μ q p a) (Ioi 0) ρ₀) ∧
    IsGreatest (errataEnvelope μ q p a '' Ioi (0 : ℝ))
      ((1 / 2 : ℝ) - errataK μ q p * a ^ (4 / 3 : ℝ)) ∧
    sSup (errataEnvelope μ q p a '' Ioi (0 : ℝ)) =
      (1 / 2 : ℝ) - errataK μ q p * a ^ (4 / 3 : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  let α : ℝ := 2 - q * gnBeta q
  let γ : ℝ := p * gnBeta p - 2
  have hα : 0 < α := by dsimp [α]; linarith [mul_gnBeta_lt_two_of_lt_ten_thirds hq0 hq10]
  have hγ : 0 < γ := by dsimp [γ]; linarith [two_lt_mul_gnBeta_of_ten_thirds_lt hp10]
  have hsum_pos : 0 < p * gnBeta p - q * gnBeta q := by
    have heq : p * gnBeta p - q * gnBeta q = α + γ := by dsimp [α, γ]; ring
    linarith
  let ratio : ℝ :=
    -((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) * (gnConst q / gnConst p)
  have hrat_pos : 0 < ratio := by
    dsimp [ratio]
    exact mul_pos (mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (by dsimp [α] at hα; linarith) hγ))
      (by positivity)) (div_pos (gnConst_pos q) (gnConst_pos p))
  obtain ⟨hexp_rho, hexp_q, hexp_p⟩ := gn_a_exponents hq2 hq10 hp10
  let ρ₀ : ℝ := errataRho μ q p a
  have hρ₀_eq : ρ₀ = ratio ^ (1 / (p * gnBeta p - q * gnBeta q)) * a ^ (1 / 3 : ℝ) := by
    simp only [ρ₀, errataRho_def, ratio, hexp_rho]
  have hρ₀_pos : 0 < ρ₀ := by
    rw [hρ₀_eq]
    exact mul_pos (Real.rpow_pos_of_pos hrat_pos _) (Real.rpow_pos_of_pos ha _)
  -- Evaluate `errataEnvelope μ q p a ρ₀ = 1 / 2 - errataK μ q p * a ^ (4 / 3)`
  have heval : errataEnvelope μ q p a ρ₀ =
      (1 / 2 : ℝ) - errataK μ q p * a ^ (4 / 3 : ℝ) := by
    rw [errataEnvelope_def, hρ₀_eq, errataK_def]
    dsimp only
    change (1 / 2 : ℝ) -
          (μ / q) * gnConst q *
            (ratio ^ (1 / (p * gnBeta p - q * gnBeta q)) * a ^ (1 / 3 : ℝ)) ^
              (q * gnBeta q - 2) * a ^ ((1 - gnBeta q) * q) -
          (1 / p) * gnConst p *
            (ratio ^ (1 / (p * gnBeta p - q * gnBeta q)) * a ^ (1 / 3 : ℝ)) ^
              (p * gnBeta p - 2) * a ^ ((1 - gnBeta p) * p) =
        (1 / 2 : ℝ) -
          ((μ / q) * gnConst q *
              ratio ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) +
            (1 / p) * gnConst p *
              ratio ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q))) *
            a ^ (4 / 3 : ℝ)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hrat_pos _).le (Real.rpow_pos_of_pos ha _).le,
      Real.mul_rpow (Real.rpow_pos_of_pos hrat_pos _).le (Real.rpow_pos_of_pos ha _).le,
      ← Real.rpow_mul hrat_pos.le, ← Real.rpow_mul hrat_pos.le,
      ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le,
      one_div_mul_eq_div (p * gnBeta p - q * gnBeta q) (q * gnBeta q - 2),
      one_div_mul_eq_div (p * gnBeta p - q * gnBeta q) (p * gnBeta p - 2)]
    have haq : a ^ ((1 / 3 : ℝ) * (q * gnBeta q - 2)) * a ^ ((1 - gnBeta q) * q) =
        a ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add ha, hexp_q]
    have hap : a ^ ((1 / 3 : ℝ) * (p * gnBeta p - 2)) * a ^ ((1 - gnBeta p) * p) =
        a ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add ha, hexp_p]
    calc (1 / 2 : ℝ) -
          (μ / q) * gnConst q *
            (ratio ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) *
              a ^ ((1 / 3 : ℝ) * (q * gnBeta q - 2))) * a ^ ((1 - gnBeta q) * q) -
          (1 / p) * gnConst p *
            (ratio ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) *
              a ^ ((1 / 3 : ℝ) * (p * gnBeta p - 2))) * a ^ ((1 - gnBeta p) * p)
        = (1 / 2 : ℝ) -
            (μ / q) * gnConst q *
              ratio ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) *
              (a ^ ((1 / 3 : ℝ) * (q * gnBeta q - 2)) * a ^ ((1 - gnBeta q) * q)) -
            (1 / p) * gnConst p *
              ratio ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) *
              (a ^ ((1 / 3 : ℝ) * (p * gnBeta p - 2)) * a ^ ((1 - gnBeta p) * p)) := by ring
      _ = (1 / 2 : ℝ) -
            ((μ / q) * gnConst q *
                ratio ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) +
              (1 / p) * gnConst p *
                ratio ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q))) *
              a ^ (4 / 3 : ℝ) := by rw [haq, hap]; ring
  -- Strict inequality for `ρ > 0` with `ρ ≠ ρ₀`
  let A : ℝ := (μ / q) * gnConst q * a ^ ((1 - gnBeta q) * q)
  let B : ℝ := (1 / p) * gnConst p * a ^ ((1 - gnBeta p) * p)
  have hA_pos : 0 < A := mul_pos (mul_pos (div_pos hμ hq0) (gnConst_pos q))
    (Real.rpow_pos_of_pos ha _)
  have hB_pos : 0 < B := mul_pos (mul_pos (one_div_pos.mpr hp0) (gnConst_pos p))
    (Real.rpow_pos_of_pos ha _)
  have hbalance : α * (A * ρ₀ ^ (-α)) = γ * (B * ρ₀ ^ γ) := by
    have hρ_pow : ρ₀ ^ (p * gnBeta p - q * gnBeta q) =
        ratio * a ^ ((1 - gnBeta q) * q - (1 - gnBeta p) * p) := by
      dsimp only [ρ₀]
      rw [errataRho_def]
      dsimp only
      change (ratio ^ (1 / (p * gnBeta p - q * gnBeta q)) *
          a ^ (((1 - gnBeta q) * q - (1 - gnBeta p) * p) / (p * gnBeta p - q * gnBeta q))) ^
          (p * gnBeta p - q * gnBeta q) = _
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hrat_pos _).le (Real.rpow_pos_of_pos ha _).le,
        ← Real.rpow_mul hrat_pos.le, ← Real.rpow_mul ha.le,
        one_div_mul_cancel hsum_pos.ne', div_mul_cancel₀ _ hsum_pos.ne', Real.rpow_one]
    have hρ_split : ρ₀ ^ γ = ρ₀ ^ (-α) * ρ₀ ^ (p * gnBeta p - q * gnBeta q) := by
      rw [← Real.rpow_add hρ₀_pos]
      congr 1; dsimp [α, γ]; ring
    have ha_split : a ^ ((1 - gnBeta p) * p) * a ^ ((1 - gnBeta q) * q - (1 - gnBeta p) * p) =
        a ^ ((1 - gnBeta q) * q) := by
      rw [← Real.rpow_add ha, add_sub_cancel]
    have hgnp_ne : (gnConst p : ℝ) ≠ 0 := (gnConst_pos p).ne'
    have hpb_ne : p * gnBeta p - 2 ≠ 0 := by dsimp [γ] at hγ; exact hγ.ne'
    rw [hρ_split, hρ_pow]
    dsimp [A, B, ratio, α, γ]
    calc (2 - q * gnBeta q) * ((μ / q) * gnConst q * a ^ ((1 - gnBeta q) * q) *
            ρ₀ ^ (-(2 - q * gnBeta q)))
        = (p * gnBeta p - 2) * ((1 / p) * gnConst p *
            (-((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) *
              (gnConst q / gnConst p)) *
            (a ^ ((1 - gnBeta p) * p) * a ^ ((1 - gnBeta q) * q - (1 - gnBeta p) * p)) *
            ρ₀ ^ (-(2 - q * gnBeta q))) := by
          rw [ha_split]
          field_simp [hq0.ne', hp0.ne', hpb_ne, hgnp_ne]
          ring
      _ = (p * gnBeta p - 2) * ((1 / p) * gnConst p * a ^ ((1 - gnBeta p) * p) *
            (ρ₀ ^ (-(2 - q * gnBeta q)) *
              (-((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) *
                (gnConst q / gnConst p) *
                a ^ ((1 - gnBeta q) * q - (1 - gnBeta p) * p)))) := by ring
  have hstrict : ∀ ρ ∈ Ioi (0 : ℝ), ρ ≠ ρ₀ →
      errataEnvelope μ q p a ρ < errataEnvelope μ q p a ρ₀ := by
    intro ρ hρ hne
    have hρ_pos : 0 < ρ := hρ
    let t : ℝ := ρ / ρ₀
    have ht_pos : 0 < t := div_pos hρ_pos hρ₀_pos
    have ht_ne : t ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hρ₀_pos.ne').mp h1)
    have hρ_eq : ρ = ρ₀ * t := (mul_div_cancel₀ ρ hρ₀_pos.ne').symm
    let M : ℝ := α * (A * ρ₀ ^ (-α))
    have hM_pos : 0 < M := mul_pos hα (mul_pos hA_pos (Real.rpow_pos_of_pos hρ₀_pos _))
    have hA_M : A * ρ₀ ^ (-α) = M / α := by dsimp [M]; field_simp [hα.ne']
    have hB_M : B * ρ₀ ^ γ = M / γ := by
      have hb : M = γ * (B * ρ₀ ^ γ) := hbalance
      rw [hb]; field_simp [hγ.ne']
    have henv_eq : ∀ r : ℝ, 0 < r →
        errataEnvelope μ q p a r = (1 / 2 : ℝ) - (A * r ^ (-α) + B * r ^ γ) := fun r _ ↦ by
      rw [errataEnvelope_def]
      have hq_exp : q * gnBeta q - 2 = -α := by dsimp [α]; ring
      have hp_exp : p * gnBeta p - 2 = γ := rfl
      rw [hq_exp, hp_exp]
      dsimp [A, B]; ring
    rw [henv_eq ρ hρ_pos, henv_eq ρ₀ hρ₀_pos]
    have hdiff : (A * ρ ^ (-α) + B * ρ ^ γ) - (A * ρ₀ ^ (-α) + B * ρ₀ ^ γ) =
        M * ((t ^ (-α) - 1) / α + (t ^ γ - 1) / γ) := by
      rw [hρ_eq, Real.mul_rpow hρ₀_pos.le ht_pos.le, Real.mul_rpow hρ₀_pos.le ht_pos.le]
      calc (A * (ρ₀ ^ (-α) * t ^ (-α)) + B * (ρ₀ ^ γ * t ^ γ)) -
              (A * ρ₀ ^ (-α) + B * ρ₀ ^ γ)
          = (A * ρ₀ ^ (-α)) * (t ^ (-α) - 1) + (B * ρ₀ ^ γ) * (t ^ γ - 1) := by ring
        _ = (M / α) * (t ^ (-α) - 1) + (M / γ) * (t ^ γ - 1) := by rw [hA_M, hB_M]
        _ = M * ((t ^ (-α) - 1) / α + (t ^ γ - 1) / γ) := by ring
    have hpos_diff : 0 < (A * ρ ^ (-α) + B * ρ ^ γ) - (A * ρ₀ ^ (-α) + B * ρ₀ ^ γ) := by
      rw [hdiff]
      exact mul_pos hM_pos (rpow_dip_pos hα hγ ht_pos ht_ne)
    linarith
  have hmax_on : IsMaxOn (errataEnvelope μ q p a) (Ioi 0) ρ₀ := fun ρ hρ ↦ by
    rcases eq_or_ne ρ ρ₀ with rfl | hne
    · exact le_rfl
    · exact (hstrict ρ hρ hne).le
  have hexists_unique : ∃! ρ : ℝ, ρ ∈ Ioi (0 : ℝ) ∧ IsMaxOn (errataEnvelope μ q p a) (Ioi 0) ρ := by
    refine ⟨ρ₀, ⟨hρ₀_pos, hmax_on⟩, ?_⟩
    rintro ρ ⟨hρ_mem, hρ_max⟩
    by_contra hne
    exact not_lt_of_ge (hρ_max hρ₀_pos) (hstrict ρ hρ_mem hne)
  have hgreatest : IsGreatest (errataEnvelope μ q p a '' Ioi (0 : ℝ))
      ((1 / 2 : ℝ) - errataK μ q p * a ^ (4 / 3 : ℝ)) := by
    rw [← heval]
    refine ⟨⟨ρ₀, hρ₀_pos, rfl⟩, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hmax_on hρ
  exact ⟨hρ₀_pos, heval, hstrict, hexists_unique, hgreatest, hgreatest.csSup_eq⟩

private lemma errataK_mul_scaling {μ q p : ℝ} (hμ : 0 < μ) (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (hp10 : 10 / 3 < p) :
    errataK μ q p =
      μ ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) * errataK 1 q p := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hqb : q * gnBeta q - 2 < 0 := by linarith [mul_gnBeta_lt_two_of_lt_ten_thirds hq0 hq10]
  have hpb : 0 < p * gnBeta p - 2 := by linarith [two_lt_mul_gnBeta_of_ten_thirds_lt hp10]
  have hden : p * gnBeta p - q * gnBeta q ≠ 0 := by linarith
  let R₁ : ℝ := -((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * 1 / q) * (gnConst q / gnConst p)
  have hR₁_pos : 0 < R₁ := by
    dsimp [R₁]
    exact mul_pos (mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos hqb hpb)) (by positivity))
      (div_pos (gnConst_pos q) (gnConst_pos p))
  have hrat_eq : -((q * gnBeta q - 2) / (p * gnBeta p - 2)) * (p * μ / q) *
      (gnConst q / gnConst p) = μ * R₁ := by
    dsimp [R₁]; ring
  have hexp_add : 1 + (q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q) =
      (p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q) := by
    field_simp [hden]; ring
  have hμ_pow : μ * μ ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) =
      μ ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) := by
    conv_lhs => lhs; rw [← Real.rpow_one μ]
    rw [← Real.rpow_add hμ, hexp_add]
  rw [errataK_def, errataK_def]
  dsimp only
  rw [hrat_eq, Real.mul_rpow hμ.le hR₁_pos.le, Real.mul_rpow hμ.le hR₁_pos.le]
  calc (μ / q) * gnConst q *
        (μ ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) *
          R₁ ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q))) +
      (1 / p) * gnConst p *
        (μ ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) *
          R₁ ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)))
      = (μ * μ ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q))) *
          ((1 / q) * gnConst q * R₁ ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q))) +
        μ ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) *
          ((1 / p) * gnConst p *
            R₁ ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q))) := by ring
    _ = μ ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) *
          ((1 / q) * gnConst q * R₁ ^ ((q * gnBeta q - 2) / (p * gnBeta p - q * gnBeta q)) +
            (1 / p) * gnConst p *
              R₁ ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q))) := by
          rw [hμ_pow]; ring

/-- Existence of `μ > 0` with `2 * errataK μ q p ≠ 1` for any `2 < q < 10 / 3 < p < 6`. -/
theorem exists_mu_two_mul_errataK_ne_one {q p : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (hp10 : 10 / 3 < p) :
    ∃ μ : ℝ, 0 < μ ∧ 2 * errataK μ q p ≠ 1 := by
  by_cases h1 : 2 * errataK 1 q p ≠ 1
  · exact ⟨1, one_pos, h1⟩
  · push Not at h1
    refine ⟨2, zero_lt_two, ?_⟩
    rw [errataK_mul_scaling zero_lt_two hq2 hq10 hp10]
    have hq0 : 0 < q := by linarith
    have hqb : q * gnBeta q - 2 < 0 := by linarith [mul_gnBeta_lt_two_of_lt_ten_thirds hq0 hq10]
    have hpb : 0 < p * gnBeta p - 2 := by linarith [two_lt_mul_gnBeta_of_ten_thirds_lt hp10]
    have hexp_pos : 0 < (p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q) :=
      div_pos hpb (by linarith)
    have hgt1 : 1 < (2 : ℝ) ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) :=
      Real.one_lt_rpow one_lt_two hexp_pos
    have hprod : 2 * ((2 : ℝ) ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) *
        errataK 1 q p) =
        (2 : ℝ) ^ ((p * gnBeta p - 2) / (p * gnBeta p - q * gnBeta q)) * (2 * errataK 1 q p) := by
      ring
    rw [hprod, h1, mul_one]
    exact hgt1.ne'

/-- **Disproof of `\eqref{eq-a0}` in Lemma 5.1 (`\label{lem5-g}`, lines 1009--1036 & 1082--1086)**:
for any `2 < q < 10 / 3 < p < 6`:
1. There exists `μ > 0` with `2 * errataK μ q p ≠ 1`;
2. For every `μ > 0` with `2 * errataK μ q p ≠ 1`, at the paper's printed threshold
   `a₀_printed = (1 / (2 * errataK μ q p)) ^ (1 / 2)` (`\eqref{eq-a0}`), the unique global maximum
   of `ρ ↦ errataEnvelope μ q p a₀_printed ρ` on `Ioi 0` equals
   `(1 / 2) * (1 - (2 * errataK μ q p) ^ (1 / 3)) ≠ 0`, whereas at the repaired threshold
   `a₀_true = (1 / (2 * errataK μ q p)) ^ (3 / 4)` the unique global maximum on `Ioi 0` equals `0`,
proved under standard Lean axioms. -/
theorem erratum_lemma_5_1_a0_exponent {q p : ℝ} (hq2 : 2 < q) (hq10 : q < 10 / 3)
    (hp10 : 10 / 3 < p) (hp6 : p < 6) :
    (∃ μ : ℝ, 0 < μ ∧ 2 * errataK μ q p ≠ 1) ∧
    ∀ μ : ℝ, 0 < μ → 2 * errataK μ q p ≠ 1 →
      let a₀_printed := (1 / (2 * errataK μ q p)) ^ (1 / 2 : ℝ)
      let a₀_true := (1 / (2 * errataK μ q p)) ^ (3 / 4 : ℝ)
      let maxVal := (1 / 2 : ℝ) * (1 - (2 * errataK μ q p) ^ (1 / 3 : ℝ))
      0 < a₀_printed ∧
      0 < a₀_true ∧
      (∀ u ∈ sphere a₀_printed,
        errataEnvelope μ q p a₀_printed (homoNorm u) * homoNorm u ^ 2 ≤
          combinedEnergy μ q p u) ∧
      (∀ u ∈ sphere a₀_true,
        errataEnvelope μ q p a₀_true (homoNorm u) * homoNorm u ^ 2 ≤
          combinedEnergy μ q p u) ∧
      (∃! ρ₀ : ℝ, ρ₀ ∈ Ioi (0 : ℝ) ∧
        IsMaxOn (errataEnvelope μ q p a₀_printed) (Ioi 0) ρ₀) ∧
      IsGreatest (errataEnvelope μ q p a₀_printed '' Ioi (0 : ℝ)) maxVal ∧
      sSup (errataEnvelope μ q p a₀_printed '' Ioi (0 : ℝ)) = maxVal ∧
      maxVal ≠ 0 ∧
      IsGreatest (errataEnvelope μ q p a₀_true '' Ioi (0 : ℝ)) 0 := by
  refine ⟨exists_mu_two_mul_errataK_ne_one hq2 hq10 hp10, ?_⟩
  intro μ hμ hne a₀_printed a₀_true maxVal
  have hK_pos : 0 < errataK μ q p := errataK_pos hμ hq2 hq10 hp10
  have h2K_pos : 0 < 2 * errataK μ q p := by positivity
  have hinv_pos : 0 < 1 / (2 * errataK μ q p) := one_div_pos.mpr h2K_pos
  have ha_pr_pos : 0 < a₀_printed := Real.rpow_pos_of_pos hinv_pos _
  have ha_tr_pos : 0 < a₀_true := Real.rpow_pos_of_pos hinv_pos _
  have hlow_pr : ∀ u ∈ sphere a₀_printed,
      errataEnvelope μ q p a₀_printed (homoNorm u) * homoNorm u ^ 2 ≤
        combinedEnergy μ q p u :=
    fun _ hu ↦ errataEnvelope_mul_homoNorm_sq_le_combinedEnergy hμ.le hq2 hq10 hp10 hp6
      ha_pr_pos hu
  have hlow_tr : ∀ u ∈ sphere a₀_true,
      errataEnvelope μ q p a₀_true (homoNorm u) * homoNorm u ^ 2 ≤
        combinedEnergy μ q p u :=
    fun _ hu ↦ errataEnvelope_mul_homoNorm_sq_le_combinedEnergy hμ.le hq2 hq10 hp10 hp6
      ha_tr_pos hu
  obtain ⟨-, -, -, huniq_pr, hgreat_pr, hsup_pr⟩ :=
    errataEnvelope_unique_max_on_Ioi hμ hq2 hq10 hp10 ha_pr_pos
  obtain ⟨-, -, -, -, hgreat_tr, -⟩ :=
    errataEnvelope_unique_max_on_Ioi hμ hq2 hq10 hp10 ha_tr_pos
  have hpr_eval : (1 / 2 : ℝ) - errataK μ q p * a₀_printed ^ (4 / 3 : ℝ) = maxVal := by
    have ha_pow : a₀_printed ^ (4 / 3 : ℝ) = (2 * errataK μ q p) ^ (-(2 / 3 : ℝ)) := by
      dsimp [a₀_printed]
      rw [← Real.rpow_mul hinv_pos.le, one_div, Real.inv_rpow h2K_pos.le,
        ← Real.rpow_neg h2K_pos.le]
      congr 1; ring
    have hmul_2K : (2 * errataK μ q p) * (2 * errataK μ q p) ^ (-(2 / 3 : ℝ)) =
        (2 * errataK μ q p) ^ (1 / 3 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2 * errataK μ q p)]
      rw [← Real.rpow_add h2K_pos]
      congr 1; ring
    rw [ha_pow]
    dsimp [maxVal]
    calc (1 / 2 : ℝ) - errataK μ q p * (2 * errataK μ q p) ^ (-(2 / 3 : ℝ))
        = (1 / 2 : ℝ) * (1 - (2 * errataK μ q p) * (2 * errataK μ q p) ^ (-(2 / 3 : ℝ))) := by ring
      _ = (1 / 2 : ℝ) * (1 - (2 * errataK μ q p) ^ (1 / 3 : ℝ)) := by rw [hmul_2K]
  have htr_eval : (1 / 2 : ℝ) - errataK μ q p * a₀_true ^ (4 / 3 : ℝ) = 0 := by
    have ha_pow : a₀_true ^ (4 / 3 : ℝ) = (2 * errataK μ q p)⁻¹ := by
      dsimp [a₀_true]
      rw [← Real.rpow_mul hinv_pos.le,
        show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num, Real.rpow_one, one_div]
    rw [ha_pow]
    field_simp [hK_pos.ne']
    ring
  have hmaxVal_ne : maxVal ≠ 0 := by
    dsimp [maxVal]
    intro h0
    have hsub0 : 1 - (2 * errataK μ q p) ^ (1 / 3 : ℝ) = 0 := by linarith
    have heq1 : (2 * errataK μ q p) ^ (1 / 3 : ℝ) = 1 := by linarith
    have hcube := congrArg (fun x : ℝ ↦ x ^ (3 : ℝ)) heq1
    rw [← Real.rpow_mul h2K_pos.le, show (1 / 3 : ℝ) * 3 = 1 by norm_num,
      Real.rpow_one, Real.one_rpow] at hcube
    exact hne hcube
  rw [hpr_eval] at hgreat_pr hsup_pr
  rw [htr_eval] at hgreat_tr
  exact ⟨ha_pr_pos, ha_tr_pos, hlow_pr, hlow_tr, huniq_pr, hgreat_pr, hsup_pr, hmaxVal_ne,
    hgreat_tr⟩

/-! ### Erratum 3: Lemma 4.9 proof step (`t(n, θ) → 0` at line 917) -/

private lemma integral_abs_rpow_smul_errata {q c : ℝ} (hc : 0 ≤ c) (u : PlanarKPEnergy) :
    (∫ z : E₂, |(c • u).val z| ^ q) = c ^ q * ∫ z : E₂, |u.val z| ^ q := by
  have hae : (fun z : E₂ ↦ |(c • u).val z| ^ q) =ᵐ[volume] fun z ↦ c ^ q * |u.val z| ^ q :=
    (Lp.coeFn_smul c u.val).mono fun z hz ↦ by
      dsimp only
      rw [val_smul, hz, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
        Real.mul_rpow hc (abs_nonneg _)]
  rw [integral_congr_ae hae, integral_const_mul]

/-- **Disproof of the scaling-time claim `t(n, θ) → 0` in Lemma 4.9 (line 917)**:
for any `10 / 3 < q < 6`, `0 < a`, and `1 < θ`, there exists a Jeanjean Palais--Smale--Pohozaev
sequence for `(powerEnergy q)|_{S(a)}` at level `gammaLevel q a`, and for **every** such sequence
`(u_n)` satisfying `IsSpherePSSeq (powerEnergy q) a (gammaLevel q a) u` and `P(u_n) → 0`, the
unique fiber scaling times `t(n, θ)` with `kpScale (θ • u_n) (t(n, θ)) ∈ pohozaevSet q (θ * a)`
converge to `-((q - 2) / (q - 10 / 3)) * Real.log θ < 0` and therefore do not converge to `0`,
proved under standard Lean axioms. -/
theorem erratum_lemma_4_9_scale_time_nonzero {q a θ : ℝ} (hq10 : 10 / 3 < q) (hq6 : q < 6)
    (ha : 0 < a) (hθ : 1 < θ) :
    (∃ u : ℕ → PlanarKPEnergy,
      IsSpherePSSeq (powerEnergy q) a (gammaLevel q a) u ∧
      Tendsto (fun n ↦ powerPohozaev q (u n)) atTop (𝓝 0)) ∧
    ∀ u : ℕ → PlanarKPEnergy,
      IsSpherePSSeq (powerEnergy q) a (gammaLevel q a) u →
      Tendsto (fun n ↦ powerPohozaev q (u n)) atTop (𝓝 0) →
      let lim := -((q - 2) / (q - 10 / 3)) * Real.log θ
      ∃ t : ℕ → ℝ,
        (∀ n, kpScale (θ • u n) (t n) ∈ pohozaevSet q (θ * a)) ∧
        (∀ n s, kpScale (θ • u n) s ∈ pohozaevSet q (θ * a) → s = t n) ∧
        lim < 0 ∧
        Tendsto t atTop (𝓝 lim) ∧
        ¬ Tendsto t atTop (𝓝 0) := by
  refine ⟨exists_jeanjean_ps_seq hq10 hq6 ha, ?_⟩
  intro u hPS hP lim
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hq0 : 0 < q := by linarith
  have hq2 : 2 < q := by linarith
  have hq10_pos : 0 < 3 * q - 10 := by linarith
  have hq10_sub : 0 < q - 10 / 3 := by linarith
  obtain ⟨_, hH_lim, _, _, _, _, _, _⟩ := ps_seq_bounded_and_weak_limit hq10 hq6 ha hPS hP
  rcases (isSpherePSSeq_iff _ _ _ _).mp hPS with ⟨hu_sph, hJ_lim, _⟩
  let L_H : ℝ := (6 * (q - 2) / (3 * q - 10)) * gammaLevel q a
  let L_q : ℝ := (4 * q / (3 * q - 10)) * gammaLevel q a
  have hI_eq : ∀ n : ℕ, (∫ z : E₂, |(u n).val z| ^ q) =
      q * ((1 / 2 : ℝ) * homoNormSq (u n) - powerEnergy q (u n)) := fun n ↦ by
    rw [powerEnergy_def]
    field_simp [hq0.ne']
    ring
  have hI_lim : Tendsto (fun n ↦ ∫ z : E₂, |(u n).val z| ^ q) atTop (𝓝 L_q) := by
    have h1 := ((hH_lim.const_mul (1 / 2 : ℝ)).sub hJ_lim).const_mul q
    have hval : q * ((1 / 2 : ℝ) * L_H - gammaLevel q a) = L_q := by
      refine mul_left_cancel₀ hq10_pos.ne' ?_
      dsimp only [L_H, L_q]
      calc (3 * q - 10) * (q * ((1 / 2 : ℝ) * ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a) -
              gammaLevel q a))
          = q * ((1 / 2 : ℝ) * ((3 * q - 10) * (6 * (q - 2) / (3 * q - 10))) * gammaLevel q a -
              (3 * q - 10) * gammaLevel q a) := by ring
        _ = q * ((1 / 2 : ℝ) * (6 * (q - 2)) * gammaLevel q a -
              (3 * q - 10) * gammaLevel q a) := by rw [mul_div_cancel₀ _ hq10_pos.ne']
        _ = 4 * q * gammaLevel q a := by ring
        _ = (3 * q - 10) * ((4 * q / (3 * q - 10)) * gammaLevel q a) := by
            rw [← mul_assoc, mul_div_cancel₀ _ hq10_pos.ne']
    rw [hval] at h1
    exact h1.congr fun n ↦ (hI_eq n).symm
  let ratio : ℕ → ℝ := fun n ↦
    ((2 / 3 : ℝ) * homoNormSq (u n)) / (((q - 2) / q) * ∫ z : E₂, |(u n).val z| ^ q)
  have hL_q_pos : 0 < L_q := by
    have hγ := gammaLevel_pos hq10 hq6 ha
    dsimp only [L_q]
    positivity
  have hden_pos : 0 < ((q - 2) / q) * L_q := by positivity
  have hratio_lim : Tendsto ratio atTop (𝓝 1) := by
    have hnum := hH_lim.const_mul (2 / 3 : ℝ)
    have hden := hI_lim.const_mul ((q - 2) / q)
    have hdiv := hnum.div hden hden_pos.ne'
    have heq : ((2 / 3 : ℝ) * L_H) / (((q - 2) / q) * L_q) = 1 := by
      rw [div_eq_one_iff_eq hden_pos.ne']
      refine mul_left_cancel₀ hq10_pos.ne' (mul_left_cancel₀ hq0.ne' ?_)
      dsimp only [L_H, L_q]
      calc q * ((3 * q - 10) * ((2 / 3 : ℝ) * ((6 * (q - 2) / (3 * q - 10)) * gammaLevel q a)))
          = q * ((2 / 3 : ℝ) * ((3 * q - 10) * (6 * (q - 2) / (3 * q - 10))) *
              gammaLevel q a) := by ring
        _ = q * ((2 / 3 : ℝ) * (6 * (q - 2)) * gammaLevel q a) := by
            rw [mul_div_cancel₀ _ hq10_pos.ne']
        _ = (q - 2) * ((3 * q - 10) * (4 * q / (3 * q - 10))) * gammaLevel q a := by
            rw [mul_div_cancel₀ _ hq10_pos.ne']; ring
        _ = q * ((3 * q - 10) * (((q - 2) / q) * ((4 * q / (3 * q - 10)) *
              gammaLevel q a))) := by
            field_simp [hq0.ne']
    rwa [heq] at hdiv
  let t : ℕ → ℝ := fun n ↦ powerScaleMaxTime q (θ • u n)
  have ht_eq (n : ℕ) : t n = Real.log (θ ^ (2 - q) * ratio n) / (q - 10 / 3) := by
    have hu_ne : u n ≠ 0 := ne_zero_of_mem_sphere ha (hu_sph n)
    have hI_pos : 0 < ∫ z : E₂, |(u n).val z| ^ q :=
      integral_abs_rpow_val_pos hu_ne hq2.le hq6.le
    rw [show t n = powerScaleMaxTime q (θ • u n) from rfl, powerScaleMaxTime_def,
      homoNormSq_smul, integral_abs_rpow_smul_errata hθ_pos.le]
    congr 2
    have hpow : θ ^ (2 : ℝ) / θ ^ q = θ ^ (2 - q) := by rw [← Real.rpow_sub hθ_pos]
    rw [← hpow, Real.rpow_two]
    dsimp only [ratio]
    field_simp [hθ_pos.ne', hq0.ne', (by linarith : q - 2 ≠ 0), hI_pos.ne']
  have hlim_eq : Real.log (θ ^ (2 - q)) / (q - 10 / 3) = lim := by
    rw [Real.log_rpow hθ_pos]
    dsimp only [lim]
    ring
  have ht_lim : Tendsto t atTop (𝓝 lim) := by
    have hmul : Tendsto (fun n ↦ θ ^ (2 - q) * ratio n) atTop (𝓝 (θ ^ (2 - q))) := by
      simpa using hratio_lim.const_mul (θ ^ (2 - q))
    have hlog := (Real.continuousAt_log (Real.rpow_pos_of_pos hθ_pos _).ne').tendsto.comp hmul
    rw [← hlim_eq]
    exact (hlog.div_const (q - 10 / 3)).congr fun n ↦ (ht_eq n).symm
  have hlim_neg : lim < 0 := by
    dsimp only [lim]
    exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (div_pos (by linarith) hq10_sub))
      (Real.log_pos hθ)
  have hθu_sph (n : ℕ) : θ • u n ∈ sphere (θ * a) := by
    rw [mem_sphere_iff_norm_val (mul_pos hθ_pos ha).le, val_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hθ_pos, norm_val_of_mem_sphere ha.le (hu_sph n)]
  refine ⟨t, fun n ↦ ?_, fun n s hs ↦ ?_, hlim_neg, ht_lim, fun h0 ↦ ?_⟩
  · exact kpScale_powerScaleMaxTime_mem_pohozaevSet hq10 hq6 (mul_pos hθ_pos ha) (hθu_sph n)
  · exact (kpScale_mem_pohozaevSet_iff hq10 hq6 (mul_pos hθ_pos ha) (hθu_sph n) s).mp hs
  · exact hlim_neg.ne (tendsto_nhds_unique ht_lim h0)

end Papers.arxiv_2506_04967
