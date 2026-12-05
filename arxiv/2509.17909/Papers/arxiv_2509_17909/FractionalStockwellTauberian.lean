module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalStockwellLizorkinAsymptotics

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tauberian Theorems and Infinity Asymptotics for the Distributional Fractional Stockwell Transform

This module formalizes the Lizorkin-space chirp-invariance lemma, Repaired Theorem 3.2, and the
`+∞` Abelian/Tauberian remark (lines 326–328) of Snježana Maksimović,
*Asymptotic results for the distributional fractional Stockwell and fractional wavelet transforms*
(`arXiv:2509.17909v1`) under standard Lean axioms:

1. **Lizorkin-space Lemma 2.1**: for any tempered distribution `f : 𝓢'(ℝ, ℂ)` and
   measurable slowly varying function `L` at `0⁺`, `TemperedDistribution.toLizorkin f` has Lizorkin
   quasiasymptotics `u` of degree `m` with respect to `L` at `0⁺` if and only if
   `TemperedDistribution.toLizorkin (smulLeftCLM ℂ (chirpFun c) f)` does
   (`lemma_2_1_toLizorkin_forward`, `lemma_2_1_toLizorkin_iff`).
2. **Repaired Theorem 3.2 (`\label{te1}`, lines 274–324)**: repairing `|x|^r` to `(1 + |x|)^r`
   and using the non-degenerate `(ε x, ξ / ε)` frequency-time scaling matching `\eqref{rez1}`
   (yielding fixed synthesis scale `ε * ε⁻¹ = 1`), any `f : 𝓢'(ℝ, ℂ)` satisfying the
   pointwise convergence and polynomial `(1 + |x|)^r (|ξ| + |ξ|⁻¹)^{-s}` (`s > 1`) bounds
   for `(ε^m L(ε))⁻¹ e^{-i c₁ (ξ/ε)² / 2} S_g^α f(ε x, ξ / ε)` near `0⁺` has Lizorkin
   quasiasymptotic behavior at `0⁺` (`frst_tauberian_lizorkin_chirp`,
   `frst_tauberian_lizorkin`, `frst_tauberian_tempered`,
   `frst_tauberian_lizorkin_pi_div_two`).
3. **Asymptotics at `+∞` (Remark, lines 326–328)**:
   * **Abelian theorem at `+∞`** (`frst_abelian_atTop`, `frst_abelian_atTop_pi_div_two`): under
     `HasQuasiasymptoticAtTop (smulLeftCLM ℂ (chirpFun (frftCot α)) f) u m L` (the sharp chirp
     hypothesis required by Counterexample 10),
     `(λ^m L(λ))⁻¹ e^{-i c₁ (ξ/λ)² / 2} S_g^α f(λ x, ξ / λ)` converges in the four-part
     `HasYKernelConvergence` sense at `atTop`.
   * **Tauberian theorem at `+∞`** (`frst_tauberian_atTop`, `frst_tauberian_atTop_pi_div_two`,
     `frst_tauberian_atTop_tempered_pi_div_two`): under `(i)` and `(ii)` at `(λ x, ξ / λ)` as
     `λ → +∞`, `TemperedDistribution.toLizorkin (smulLeftCLM ℂ (chirpFun (frftCot α)) f)` (and
     `TemperedDistribution.toLizorkin f` when `α = π / 2`) has Lizorkin quasiasymptotic behavior
     at `+∞`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 3.2 (Theorem 3.2 `\label{te1}`, lines 274–324; Remark, lines 326–328).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Lizorkin-space Lemma 2.1 -/

/-- Forward Lizorkin-space **Lemma 2.1**: if `TemperedDistribution.toLizorkin f`
has Lizorkin quasiasymptotic `u` of degree `m` with respect to `L` at `0⁺` and `L` is measurable,
then `TemperedDistribution.toLizorkin (smulLeftCLM ℂ (chirpFun c) f)` has the same Lizorkin
quasiasymptotic `u` at `0⁺` for every `c : ℝ`. -/
theorem lemma_2_1_toLizorkin_forward {f : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L) (c : ℝ) :
    HasLizorkinQuasiasymptoticAtZero
      (TemperedDistribution.toLizorkin (TemperedDistribution.smulLeftCLM ℂ (chirpFun c) f))
      u 0 m L := by
  have hshift0 (ψ : 𝓢(ℝ, ℂ)) : SchwartzMap.compSubConstCLM ℂ (0 : ℝ) ψ = ψ := by
    ext t; simp
  rw [hasLizorkinQuasiasymptoticAtZero_iff] at hf ⊢
  obtain ⟨hL_sv, hf_lim⟩ := hf
  refine ⟨hL_sv, fun φ ↦ ?_⟩
  obtain ⟨I, C_f, hIC_f⟩ := exists_finset_seminorm_bound f
  let N_max : ℕ := I.sup fun p ↦ max p.1 p.2
  let M : ℕ := 2 * N_max + Nat.ceil |m| + 4
  have hM_ge : ∀ p ∈ I, p.2 ≤ M := fun p hp ↦ by
    have hle : max p.1 p.2 ≤ N_max := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
    have : p.2 ≤ N_max := (le_max_right _ _).trans hle
    omega
  obtain ⟨ε_L, hε_L_pos, C_L, hC_L0, hL_bd⟩ := potter_inv_bound_atZero hL_sv hL_meas
  let ε₁ : ℝ := min (min ε_L 1) ((|c| + 1)⁻¹)
  have hε₁_pos : 0 < ε₁ := by positivity
  have h0_lim : Tendsto (fun ε : ℝ ↦
      if hε : ε = 0 then (0 : ℂ)
      else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
        f (dilateCLM ε⁻¹ (inv_ne_zero hε) (mulEvenPowSchwartz 0 φ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (u φ)) := by
    have h0_eq : mulEvenPowSchwartz 0 φ = (φ : 𝓢(ℝ, ℂ)) := by
      ext t; simp [mulEvenPowSchwartz_apply]
    refine (hf_lim φ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [hε.ne', ↓reduceDIte, hshift0, h0_eq, TemperedDistribution.toLizorkin_apply]
  have hk_lim : ∀ k ∈ Finset.Ico 1 M, Tendsto (fun ε : ℝ ↦
      if hε : ε = 0 then (0 : ℂ)
      else (((Complex.I * ((c * ε ^ 2 : ℝ) : ℂ) / 2) ^ k / (Nat.factorial k : ℂ)) *
        ((((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
          f (dilateCLM ε⁻¹ (inv_ne_zero hε) (mulEvenPowSchwartz k φ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro k hk
    have hk_pos : 0 < k := (Finset.mem_Ico.mp hk).1
    let φ_k : SchwartzMap.lizorkinSubmodule ℝ :=
      ⟨mulEvenPowSchwartz k φ, mulEvenPowSchwartz_mem_lizorkinSubmodule k φ.2⟩
    have hc_pow : Tendsto (fun ε : ℝ ↦
        (Complex.I * ((c * ε ^ 2 : ℝ) : ℂ) / 2) ^ k / (Nat.factorial k : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous fun ε : ℝ ↦
          (Complex.I * ((c * ε ^ 2 : ℝ) : ℂ) / 2) ^ k / (Nat.factorial k : ℂ) := by
        fun_prop
      have hc0 := hcont.tendsto 0
      rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Complex.ofReal_zero, mul_zero, zero_div,
        zero_pow hk_pos.ne', zero_div] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    have hf_k : Tendsto (fun ε : ℝ ↦
        if hε : ε = 0 then (0 : ℂ)
        else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
          TemperedDistribution.toLizorkin f
            ⟨SchwartzMap.compSubConstCLM ℂ 0 (dilateCLM ε⁻¹ (inv_ne_zero hε) (φ_k : 𝓢(ℝ, ℂ))),
              compSubConstCLM_mem_lizorkinSubmodule 0
                (dilateCLM_mem_lizorkinSubmodule (inv_ne_zero hε) φ_k.2)⟩)
        (𝓝[>] (0 : ℝ)) (𝓝 (u φ_k)) := hf_lim φ_k
    have hmul := hc_pow.mul hf_k
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [hε.ne', ↓reduceDIte, hshift0, TemperedDistribution.toLizorkin_apply, φ_k]
  have hsum_lim : Tendsto (fun ε : ℝ ↦
      ∑ k ∈ Finset.Ico 1 M,
        if hε : ε = 0 then (0 : ℂ)
        else (((Complex.I * ((c * ε ^ 2 : ℝ) : ℂ) / 2) ^ k / (Nat.factorial k : ℂ)) *
          ((((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
            f (dilateCLM ε⁻¹ (inv_ne_zero hε) (mulEvenPowSchwartz k φ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsum_tend : ∀ s : Finset ℕ, (∀ k ∈ s, Tendsto (fun ε : ℝ ↦
        if hε : ε = 0 then (0 : ℂ)
        else (((Complex.I * ((c * ε ^ 2 : ℝ) : ℂ) / 2) ^ k / (Nat.factorial k : ℂ)) *
          ((((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
            f (dilateCLM ε⁻¹ (inv_ne_zero hε) (mulEvenPowSchwartz k φ)))))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) →
        Tendsto (fun ε : ℝ ↦ ∑ k ∈ s,
          if hε : ε = 0 then (0 : ℂ)
          else (((Complex.I * ((c * ε ^ 2 : ℝ) : ℂ) / 2) ^ k / (Nat.factorial k : ℂ)) *
            ((((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
              f (dilateCLM ε⁻¹ (inv_ne_zero hε) (mulEvenPowSchwartz k φ)))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert k s hk ih =>
        intro hs
        simp_rw [Finset.sum_insert hk]
        simpa using (hs k (Finset.mem_insert_self k s)).add
          (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    exact hsum_tend (Finset.Ico 1 M) hk_lim
  have hex_rem : ∀ p : ℕ × ℕ, ∃ C ≥ 0, ∀ hp : p ∈ I, ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ {c : ℝ}, |c * ε ^ 2| ≤ 1 →
        SchwartzMap.seminorm ℂ p.1 p.2
          (dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
            (SchwartzMap.smulLeftCLM ℂ (remFun M (c * ε ^ 2)) (φ : 𝓢(ℝ, ℂ)))) ≤
          C * |c * ε ^ 2| ^ (M - p.2) * ε⁻¹ ^ p.2 := fun p ↦
    if hp : p ∈ I then
      let ⟨C, hC0, hC⟩ := seminorm_dilateCLM_inv_smul_remFun_le M p.1 p.2 (hM_ge p hp)
      let Sφ : ℝ :=
        (Finset.Iic (p.1 + 2 * M, p.2)).sup (schwartzSeminormFamily ℂ ℝ ℂ) (φ : 𝓢(ℝ, ℂ))
      ⟨C * Sφ, mul_nonneg hC0 (apply_nonneg _ _), fun _ {ε} hε hε1 {c} ha ↦
        hC (φ : 𝓢(ℝ, ℂ)) hε hε1 ha⟩
    else ⟨0, le_rfl, fun hp' ↦ absurd hp' hp⟩
  choose C_rem hC_rem0 hC_rem using hex_rem
  let C_sum : ℝ := ∑ p ∈ I, C_rem p
  have hC_sum0 : 0 ≤ C_sum := Finset.sum_nonneg fun p _ ↦ hC_rem0 p
  let C_tot : ℝ := (C_f : ℝ) * C_sum * (|c| + 1) ^ M * C_L
  have hrem_lim : Tendsto (fun ε : ℝ ↦
      if hε : ε = 0 then (0 : ℂ)
      else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
        f (dilateCLM ε⁻¹ (inv_ne_zero hε)
          (SchwartzMap.smulLeftCLM ℂ (remFun M (c * ε ^ 2)) (φ : 𝓢(ℝ, ℂ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖if hε : ε = 0 then (0 : ℂ)
         else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
           f (dilateCLM ε⁻¹ (inv_ne_zero hε)
             (SchwartzMap.smulLeftCLM ℂ (remFun M (c * ε ^ 2)) (φ : 𝓢(ℝ, ℂ))))‖ ≤
          C_tot * ε := by
      filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_le_L : ε < ε_L := lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_left _ _))
      have hε_le1 : ε ≤ 1 := le_trans hε.2.le (le_trans (min_le_left _ _) (min_le_right _ _))
      have hε_le_c : ε ≤ (|c| + 1)⁻¹ := le_trans hε.2.le (min_le_right _ _)
      have ha_le1 : |c * ε ^ 2| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_of_pos hε_pos]
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        calc |c| * ε ^ 2 ≤ (|c| + 1) * ε := by nlinarith [abs_nonneg c]
          _ ≤ (|c| + 1) * (|c| + 1)⁻¹ := mul_le_mul_of_nonneg_left hε_le_c (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      obtain ⟨hL_pos, hL_inv⟩ := hL_bd ε ⟨hε_pos, hε_le_L⟩
      have hsup_le : (I.sup (schwartzSeminormFamily ℂ ℝ ℂ))
            (dilateCLM ε⁻¹ (inv_ne_zero hε_pos.ne')
              (SchwartzMap.smulLeftCLM ℂ (remFun M (c * ε ^ 2)) (φ : 𝓢(ℝ, ℂ)))) ≤
          C_sum * (|c| + 1) ^ M * ε ^ (Nat.ceil |m| + 3) := by
        refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
        rw [SchwartzMap.schwartzSeminormFamily_apply]
        have hp_bd := hC_rem p hp hε_pos hε_le1 ha_le1
        have hp_le_N : p.2 ≤ N_max :=
          (le_max_right _ _).trans (Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp)
        have hCp_le : C_rem p ≤ C_sum := Finset.single_le_sum (fun q _ ↦ hC_rem0 q) hp
        have ha_pow : |c * ε ^ 2| ^ (M - p.2) ≤ (|c| + 1) ^ M * ε ^ (2 * (M - p.2)) := by
          rw [abs_mul, abs_pow, abs_of_pos hε_pos, mul_pow, ← pow_mul]
          have hc_pow : |c| ^ (M - p.2) ≤ (|c| + 1) ^ M := by
            calc |c| ^ (M - p.2) ≤ (|c| + 1) ^ (M - p.2) :=
                  pow_le_pow_left₀ (abs_nonneg c) (by linarith) _
              _ ≤ (|c| + 1) ^ M := pow_le_pow_right₀ (by linarith [abs_nonneg c]) (Nat.sub_le M p.2)
          exact mul_le_mul_of_nonneg_right hc_pow (by positivity)
        have hε_exp : ε ^ (2 * (M - p.2)) * ε⁻¹ ^ p.2 ≤ ε ^ (Nat.ceil |m| + 3) := by
          have hexp_ge : Nat.ceil |m| + 3 + p.2 ≤ 2 * (M - p.2) := by
            dsimp [M]; omega
          have h1 : ε ^ (2 * (M - p.2)) ≤ ε ^ (Nat.ceil |m| + 3 + p.2) :=
            pow_le_pow_of_le_one hε_pos.le hε_le1 hexp_ge
          calc ε ^ (2 * (M - p.2)) * ε⁻¹ ^ p.2
              ≤ ε ^ (Nat.ceil |m| + 3 + p.2) * ε⁻¹ ^ p.2 :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ε ^ (Nat.ceil |m| + 3) * (ε * ε⁻¹) ^ p.2 := by rw [pow_add, mul_pow]; ring
            _ = ε ^ (Nat.ceil |m| + 3) := by rw [mul_inv_cancel₀ hε_pos.ne', one_pow, mul_one]
        calc SchwartzMap.seminorm ℂ p.1 p.2 _
            ≤ C_rem p * |c * ε ^ 2| ^ (M - p.2) * ε⁻¹ ^ p.2 := hp_bd
          _ ≤ C_sum * ((|c| + 1) ^ M * ε ^ (2 * (M - p.2))) * ε⁻¹ ^ p.2 := by gcongr
          _ = C_sum * (|c| + 1) ^ M * (ε ^ (2 * (M - p.2)) * ε⁻¹ ^ p.2) := by ring
          _ ≤ C_sum * (|c| + 1) ^ M * ε ^ (Nat.ceil |m| + 3) := by gcongr
      have hm_inv : (ε ^ m)⁻¹ ≤ ε⁻¹ ^ Nat.ceil |m| := by
        rw [← Real.inv_rpow hε_pos.le]
        have h1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε_pos |>.mpr hε_le1
        have hm_le : m ≤ (Nat.ceil |m| : ℝ) := (le_abs_self m).trans (Nat.le_ceil |m|)
        exact (Real.rpow_le_rpow_of_exponent_le h1 hm_le).trans_eq (Real.rpow_natCast _ _)
      simp only [hε_pos.ne', ↓reduceDIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos hε_pos, abs_of_pos (Real.rpow_pos_of_pos hε_pos m),
        abs_of_pos hL_pos, mul_inv_rev]
      have hpow1 : ε⁻¹ * (C_L * ε⁻¹ * ε⁻¹ ^ Nat.ceil |m|) = C_L * ε⁻¹ ^ (Nat.ceil |m| + 2) := by
        rw [pow_add, pow_two]; ring
      have hpow2 : ε ^ (Nat.ceil |m| + 3) = ε * ε ^ (Nat.ceil |m| + 2) := by rw [pow_succ']
      calc ε⁻¹ * ((L ε)⁻¹ * (ε ^ m)⁻¹) *
            ‖f (dilateCLM ε⁻¹ (inv_ne_zero hε_pos.ne')
              (SchwartzMap.smulLeftCLM ℂ (remFun M (c * ε ^ 2)) (φ : 𝓢(ℝ, ℂ))))‖
          ≤ ε⁻¹ * ((C_L * ε⁻¹) * ε⁻¹ ^ Nat.ceil |m|) *
              ((C_f : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ))
                (dilateCLM ε⁻¹ (inv_ne_zero hε_pos.ne')
                  (SchwartzMap.smulLeftCLM ℂ (remFun M (c * ε ^ 2)) (φ : 𝓢(ℝ, ℂ))))) := by
            gcongr
            exact hIC_f _
        _ ≤ ε⁻¹ * ((C_L * ε⁻¹) * ε⁻¹ ^ Nat.ceil |m|) *
              ((C_f : ℝ) * (C_sum * (|c| + 1) ^ M * ε ^ (Nat.ceil |m| + 3))) := by
            gcongr
        _ = (C_L * ε⁻¹ ^ (Nat.ceil |m| + 2)) *
              ((C_f : ℝ) * C_sum * (|c| + 1) ^ M * (ε * ε ^ (Nat.ceil |m| + 2))) := by
            rw [hpow1, hpow2]; ring
        _ = C_tot * ε * ((ε⁻¹ * ε) ^ (Nat.ceil |m| + 2)) := by
            dsimp [C_tot]; rw [mul_pow]; ring
        _ = C_tot * ε := by rw [inv_mul_cancel₀ hε_pos.ne', one_pow, mul_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (.of_forall fun _ ↦ norm_nonneg _) hbound
    have hlin : Tendsto (fun ε : ℝ ↦ C_tot * ε) (𝓝 (0 : ℝ)) (𝓝 (C_tot * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using hlin.mono_left nhdsWithin_le_nhds
  have htot := (h0_lim.add hsum_lim).add hrem_lim
  rw [add_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hε_ne : ε ≠ 0 := hε.ne'
  simp only [hε_ne, ↓reduceDIte, hshift0, TemperedDistribution.toLizorkin_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, ← chirpCLM_def]
  rw [chirpCLM_dilateCLM_inv_sq c hε_ne (φ : 𝓢(ℝ, ℂ)),
    chirpCLM_eq_sum_add_rem M (c * ε ^ 2) (φ : 𝓢(ℝ, ℂ)), map_add, map_add, mul_add]
  congr 1
  have hrange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; dsimp [M]; omega
  have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 M := by simp
  rw [hrange, Finset.sum_insert hnot0, map_add, map_add, map_sum, map_sum, mul_add, Finset.mul_sum]
  congr 1
  · simp [mul_assoc]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_smul, smul_eq_mul]
    push_cast
    ring

/-- **Lizorkin-space Lemma 2.1**: for any `f : 𝓢'(ℝ, ℂ)`,
`u : TemperedDistribution.LizorkinDistribution ℝ ℂ`, `m : ℝ`, measurable `L : ℝ → ℝ`, and `c : ℝ`,
`TemperedDistribution.toLizorkin f` has Lizorkin quasiasymptotic `u` of degree `m` with respect to
`L` at `0⁺` if and only if `TemperedDistribution.toLizorkin (smulLeftCLM ℂ (chirpFun c) f)`
does. -/
theorem lemma_2_1_toLizorkin_iff {f : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ} {m : ℝ} {L : ℝ → ℝ}
    (hL_meas : Measurable L) (c : ℝ) :
    HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L ↔
      HasLizorkinQuasiasymptoticAtZero
        (TemperedDistribution.toLizorkin (TemperedDistribution.smulLeftCLM ℂ (chirpFun c) f))
        u 0 m L := by
  refine ⟨fun hf ↦ lemma_2_1_toLizorkin_forward hf hL_meas c, fun hg ↦ ?_⟩
  have hback := lemma_2_1_toLizorkin_forward hg hL_meas (-c)
  have hcancel : TemperedDistribution.smulLeftCLM ℂ (chirpFun (-c))
      (TemperedDistribution.smulLeftCLM ℂ (chirpFun c) f) = f := by
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_chirpFun c)
      (hasTemperateGrowth_chirpFun (-c))]
    have hmul1 : chirpFun c * chirpFun (-c) = fun _ : ℝ ↦ (1 : ℂ) := by
      ext t; exact chirpFun_mul_chirpFun_neg c t
    rw [hmul1, TemperedDistribution.smulLeftCLM_const, one_smul]
  rwa [hcancel] at hback

/-! ### 2. Shared scaling & synthesis-pairing helpers for Tauberian theorems -/

/-- Synthesis pairing `∫ s, φ(s) * ψ(η (s - x)) * exp(i c₂ η s)` used in Tauberian inversion. -/
def synthPairing (ψ : 𝓢(ℝ, ℂ)) (c₂ : ℝ) (φ : 𝓢(ℝ, ℂ)) (η x : ℝ) : ℂ :=
  ∫ s : ℝ, φ s * ψ (η * (s - x)) *
    Complex.exp (Complex.I * (c₂ : ℂ) * (η : ℂ) * (s : ℂ))

theorem synthPairing_def (ψ : 𝓢(ℝ, ℂ)) (c₂ : ℝ) (φ : 𝓢(ℝ, ℂ)) (η x : ℝ) :
    synthPairing ψ c₂ φ η x =
      ∫ s : ℝ, φ s * ψ (η * (s - x)) *
        Complex.exp (Complex.I * (c₂ : ℂ) * (η : ℂ) * (s : ℂ)) := by
  rfl

theorem continuous_synthPairing {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (ψ : 𝓢(ℝ, ℂ)) (c₂ : ℝ) (φ : 𝓢(ℝ, ℂ)) {η x : X → ℝ}
    (hη : Continuous η) (hx : Continuous x) :
    Continuous (fun p : X ↦ synthPairing ψ c₂ φ (η p) (x p)) := by
  rw [continuous_iff_continuousAt]; intro p₀
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun s : ℝ ↦ ‖φ s‖ * SchwartzMap.seminorm ℂ 0 0 ψ)
    (.of_forall fun p ↦ (by fun_prop : Continuous fun s : ℝ ↦
      φ s * ψ (η p * (s - x p)) *
        Complex.exp (Complex.I * (c₂ : ℂ) * (η p : ℂ) * (s : ℂ))).aestronglyMeasurable)
    (.of_forall fun p ↦ .of_forall fun s ↦ ?_)
    ((φ.integrable (μ := volume)).norm.mul_const _)
    (.of_forall fun s ↦ (by fun_prop : Continuous fun p : X ↦
      φ s * ψ (η p * (s - x p)) *
        Complex.exp (Complex.I * (c₂ : ℂ) * (η p : ℂ) * (s : ℂ))).continuousAt)
  rw [norm_mul, norm_mul,
    show Complex.I * (c₂ : ℂ) * (η p : ℂ) * (s : ℂ) =
      Complex.I * ((c₂ * η p * s : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one]
  exact mul_le_mul_of_nonneg_left (ψ.norm_le_seminorm ℂ _) (norm_nonneg _)

private lemma rpow_add_inv_neg_le_two_pow_mul {ξ s : ℝ} (hξ : ξ ≠ 0) (hs : 0 < s) :
    (|ξ| + |ξ|⁻¹) ^ (-s) ≤ (2 ^ s) * (1 + |ξ|) ^ (-s) := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hsum_ge2 : (2 : ℝ) ≤ |ξ| + |ξ|⁻¹ := by
    have hsq : 0 ≤ (|ξ| - 1) ^ 2 := sq_nonneg _
    have hmul : 2 * |ξ| ≤ |ξ| ^ 2 + 1 := by linarith
    rw [← le_div_iff₀ hξ_pos] at hmul
    calc (2 : ℝ) ≤ (|ξ| ^ 2 + 1) / |ξ| := hmul
      _ = |ξ| + |ξ|⁻¹ := by field_simp [hξ_pos.ne']
  have hhalf : (1 + |ξ|) / 2 ≤ |ξ| + |ξ|⁻¹ := by
    rcases le_total 1 |ξ| with h1 | h1 <;> linarith [inv_nonneg.mpr hξ_pos.le]
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (neg_nonpos.mpr hs.le)
  have h2pow : ((2 : ℝ)⁻¹) ^ (-s) = 2 ^ s := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), h2pow, mul_comm] at hrpow
  exact hrpow

private lemma inv_one_add_pow_add_two_le {x : ℝ} {r : ℕ} :
    (1 + |x|) ^ r * ((1 + |x|) ^ (r + 2))⁻¹ ≤ (1 + x ^ 2)⁻¹ := by
  have hx_sq : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
  have hne : (1 + |x|) ^ r ≠ 0 := (pow_pos (by positivity) r).ne'
  rw [pow_add _ r 2, mul_inv_rev]
  calc (1 + |x|) ^ r * (((1 + |x|) ^ 2)⁻¹ * ((1 + |x|) ^ r)⁻¹)
      = ((1 + |x|) ^ r * ((1 + |x|) ^ r)⁻¹) * ((1 + |x|) ^ 2)⁻¹ := by ring
    _ = ((1 + |x|) ^ 2)⁻¹ := by rw [mul_inv_cancel₀ hne, one_mul]
    _ ≤ (1 + x ^ 2)⁻¹ := inv_anti₀ (by positivity) hx_sq

theorem integrable_inv_one_add_sq_mul_one_add_abs_rpow {s : ℝ} (hs : 1 < s) :
    Integrable (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ * (1 + |p.2|) ^ (-s)) volume := by
  have hs1 : (Module.finrank ℝ ℝ : ℝ) < s := by simpa using hs
  have h2 : Integrable (fun ξ : ℝ ↦ (1 + |ξ|) ^ (-s)) volume := by
    simpa [Real.norm_eq_abs] using integrable_one_add_norm (E := ℝ) hs1
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  exact integrable_inv_one_add_sq.mul_prod h2

theorem integrable_tauberian_prod {α : ℝ} {ψ : 𝓢(ℝ, ℂ)}
    (φ : SchwartzMap.lizorkinSubmodule ℝ) {F : ℝ × ℝ → ℂ}
    (hF_meas : AEStronglyMeasurable F volume)
    {r : ℕ} {s C : ℝ} (hs : 1 < s) (hC : 0 ≤ C)
    {I : Finset (ℕ × ℕ)} {C_ψ : ℝ≥0}
    (hbd_ψ : ∀ φ₀ : 𝓢(ℝ, ℂ), φ₀ ∈ SchwartzMap.lizorkinSubmodule ℝ →
      ∀ x η : ℝ, η ≠ 0 →
        (1 + |x|) ^ (r + 2) * ‖synthPairing ψ (frftCsc α) φ₀ η x‖ ≤
          C_ψ * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ₀ * (|η| + |η|⁻¹) ^ (-(0 : ℕ) : ℝ))
    (hF_bd : ∀ x ξ : ℝ, ξ ≠ 0 → ‖F (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s))
    (κ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ F p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (κ * p.2) p.1)
      volume ∧
    ∀ x ξ : ℝ, ξ ≠ 0 →
      ‖F (x, ξ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (κ * ξ) x‖ ≤
        (C * ((C_ψ : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ))) * (2 ^ s)) *
          ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s)) := by
  let C_φ : ℝ := (C_ψ : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ))
  have hC_φ0 : 0 ≤ C_φ := mul_nonneg C_ψ.coe_nonneg (apply_nonneg _ _)
  let M : ℝ := C * C_φ * (2 ^ s)
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ x ξ : ℝ, ξ ≠ 0 →
      ‖F (x, ξ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (κ * ξ) x‖ ≤
        M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s)) := by
    intro x ξ hξ
    have hK_bd : ‖synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (κ * ξ) x‖ ≤
        C_φ * ((1 + |x|) ^ (r + 2))⁻¹ := by
      by_cases hκ : κ = 0
      · subst hκ
        simp only [zero_mul, synthPairing, mul_zero, Complex.ofReal_zero]
        have h0 : ∫ t : ℝ, (φ : 𝓢(ℝ, ℂ)) t * ψ 0 * Complex.exp 0 = 0 := by
          have hpull : (fun t : ℝ ↦ (φ : 𝓢(ℝ, ℂ)) t * ψ 0 * Complex.exp 0) =
              fun t : ℝ ↦ (ψ 0) * ((∏ i : Fin 0, (⟪t, Fin.elim0 i⟫ : ℂ)) * (φ : 𝓢(ℝ, ℂ)) t) := by
            ext t; simp [mul_comm]
          rw [hpull, integral_const_mul,
            (SchwartzMap.mem_lizorkinSubmodule_iff.mp φ.2) 0 Fin.elim0, mul_zero]
        rw [h0, norm_zero]; positivity
      · have hb := hbd_ψ (φ : 𝓢(ℝ, ℂ)) φ.2 x (κ * ξ) (mul_ne_zero hκ hξ)
        simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hb
        rw [← le_div_iff₀' (pow_pos (by positivity : 0 < 1 + |x|) (r + 2))] at hb
        exact hb.trans_eq (div_eq_mul_inv _ _)
    rw [norm_mul]
    have h1 := hF_bd x ξ hξ
    have h2 := rpow_add_inv_neg_le_two_pow_mul hξ (zero_lt_one.trans hs)
    have h3 : (1 + |x|) ^ r * ((1 + |x|) ^ (r + 2))⁻¹ ≤ (1 + x ^ 2)⁻¹ :=
      inv_one_add_pow_add_two_le
    calc ‖F (x, ξ)‖ * ‖synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (κ * ξ) x‖
        ≤ (C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) *
            (C_φ * ((1 + |x|) ^ (r + 2))⁻¹) := by gcongr
      _ ≤ (C * (1 + |x|) ^ r * (2 ^ s * (1 + |ξ|) ^ (-s))) *
            (C_φ * ((1 + |x|) ^ (r + 2))⁻¹) := by gcongr
      _ = M * (((1 + |x|) ^ r * ((1 + |x|) ^ (r + 2))⁻¹) * (1 + |ξ|) ^ (-s)) := by
            dsimp [M]; ring
      _ ≤ M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s)) := by gcongr
  have hK_cont : Continuous
      (fun p : ℝ × ℝ ↦ synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (κ * p.2) p.1) :=
    continuous_synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ))
      (continuous_snd.const_mul κ) continuous_fst
  refine ⟨?_, hpt⟩
  refine ((integrable_inv_one_add_sq_mul_one_add_abs_rpow hs).const_mul M).mono'
    (hF_meas.mul hK_cont.aestronglyMeasurable) ?_
  filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
  exact hpt x ξ hξ

private lemma integral_comp_mul_pos (h : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ y : ℝ, h y) = (a : ℂ) * ∫ x : ℝ, h (a * x) := by
  have hc := Measure.integral_comp_mul_left h a
  rw [abs_inv, abs_of_pos ha, Complex.real_smul, Complex.ofReal_inv] at hc
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), one_mul]

private theorem frst_reconstruction_scaled_integral {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g ψ : 𝓢(ℝ, ℂ)) (hψ : modulateCLM (frftCsc α) ψ ∈ SchwartzMap.lizorkinSubmodule ℝ)
    (hadm : frstAdmissibilityConst g ψ (frftCsc α) ≠ 0)
    (f : 𝓢'(ℝ, ℂ)) (φ : SchwartzMap.lizorkinSubmodule ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hG_int : Integrable (fun p : ℝ × ℝ ↦
      (Complex.exp (-Complex.I * ((frftCot α * (b * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (a * p.1) (b * p.2)) *
      synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (a * b * p.2) p.1) volume) :
    f (chirpCLM (frftCot α) (dilateCLM a⁻¹ (inv_ne_zero ha.ne') (φ : 𝓢(ℝ, ℂ)))) =
      (((|Real.sin α| : ℝ) : ℂ) / frstAdmissibilityConst g ψ (frftCsc α)) *
        frftConst (-α) * ((a ^ 2 * b : ℝ) : ℂ) *
        ∫ p : ℝ × ℝ,
          (Complex.exp (-Complex.I * ((frftCot α * (b * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
            frstDist α g f (a * p.1) (b * p.2)) *
          synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (a * b * p.2) p.1 := by
  let Φ : 𝓢(ℝ, ℂ) := chirpCLM (frftCot α) (dilateCLM a⁻¹ (inv_ne_zero ha.ne') (φ : 𝓢(ℝ, ℂ)))
  have hΦ : Φ ∈ chirpLizorkinSubmodule (-α) := by
    rw [mem_chirpLizorkinSubmodule_iff]
    have hcancel : chirpCLM (frftCot (-α)) Φ =
        dilateCLM a⁻¹ (inv_ne_zero ha.ne') (φ : 𝓢(ℝ, ℂ)) := by
      ext t
      simp only [Φ, chirpCLM_apply, frftCot_neg, ← mul_assoc]
      rw [mul_comm (chirpFun (-frftCot α) t) (chirpFun (frftCot α) t),
        chirpFun_mul_chirpFun_neg, one_mul]
    rw [hcancel]
    exact dilateCLM_mem_lizorkinSubmodule (inv_ne_zero ha.ne') φ.2
  obtain ⟨hH_int, hrec⟩ := frst_dist_reconstruction hsin g hψ f hΦ
  let H : ℝ × ℝ → ℂ := fun p' ↦
    frstDist α g f p'.1 p'.2 * (∫ t : ℝ, Φ t * ψ (p'.2 * (t - p'.1)) * frftKernel (-α) t p'.2)
  have hinner (x ξ : ℝ) : H (a * x, b * ξ) =
      (a : ℂ) * frftConst (-α) *
        ((Complex.exp (-Complex.I * ((frftCot α * (b * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (a * x) (b * ξ)) *
        synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (a * b * ξ) x) := by
    dsimp only [H]
    rw [integral_comp_mul_pos
      (fun t : ℝ ↦ Φ t * ψ ((b * ξ) * (t - a * x)) * frftKernel (-α) t (b * ξ)) ha]
    have hs_eq : (∫ s : ℝ, Φ (a * s) * ψ ((b * ξ) * (a * s - a * x)) *
          frftKernel (-α) (a * s) (b * ξ)) =
        (frftConst (-α) * Complex.exp (-Complex.I * ((frftCot α * (b * ξ) ^ 2 / 2 : ℝ) : ℂ))) *
          synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (a * b * ξ) x := by
      dsimp only [synthPairing]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      simp only [Φ, chirpCLM_apply, dilateCLM_apply, dilateFun_apply, inv_mul_cancel_left₀ ha.ne',
        frftKernel_def, frftCot_neg, frftCsc_neg, chirpFun_apply]
      have harg : (b * ξ) * (a * s - a * x) = (a * b * ξ) * (s - x) := by ring
      have hexp : Complex.exp (Complex.I * (frftCot α : ℂ) * (a * s : ℝ) ^ 2 / 2) *
          Complex.exp (Complex.I *
            (((a * s) ^ 2 + (b * ξ) ^ 2 : ℝ) / 2 * -frftCot α -
              (a * s) * (b * ξ) * -frftCsc α : ℝ)) =
          Complex.exp (-Complex.I * ((frftCot α * (b * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (frftCsc α : ℂ) * ((a * b * ξ : ℝ) : ℂ) * (s : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [harg]
      linear_combination
        (frftConst (-α) * (φ : 𝓢(ℝ, ℂ)) s * ψ ((a * b * ξ) * (s - x))) * hexp
    rw [hs_eq]; ring
  have h2d : ∫ p' : ℝ × ℝ, H p' =
      (b : ℂ) * ((a : ℂ) * ∫ p : ℝ × ℝ, H (a * p.1, b * p.2)) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at hH_int ⊢
    rw [MeasureTheory.integral_prod H hH_int]
    have hξ (x' : ℝ) : ∫ ξ' : ℝ, H (x', ξ') = (b : ℂ) * ∫ ξ : ℝ, H (x', b * ξ) :=
      integral_comp_mul_pos (fun ξ' : ℝ ↦ H (x', ξ')) hb
    simp_rw [hξ, integral_const_mul]
    rw [integral_comp_mul_pos (fun x' : ℝ ↦ ∫ ξ : ℝ, H (x', b * ξ)) ha]
    refine congrArg (fun z : ℂ ↦ (b : ℂ) * ((a : ℂ) * z)) ?_
    have hH_ab_int : Integrable (fun p : ℝ × ℝ ↦ H (a * p.1, b * p.2)) (volume.prod volume) :=
      (hG_int.const_mul ((a : ℂ) * frftConst (-α))).congr (.of_forall fun p ↦ (hinner p.1 p.2).symm)
    exact (MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ H (a * p.1, b * p.2)) hH_ab_int).symm
  have hH_rew : (fun p : ℝ × ℝ ↦ H (a * p.1, b * p.2)) = fun p : ℝ × ℝ ↦
      ((a : ℂ) * frftConst (-α)) *
        ((Complex.exp (-Complex.I * ((frftCot α * (b * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (a * p.1) (b * p.2)) *
        synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (a * b * p.2) p.1) :=
    funext fun p ↦ hinner p.1 p.2
  rw [h2d, hH_rew, integral_const_mul] at hrec
  apply mul_left_cancel₀ hadm
  rw [← hrec]
  have hab : ((a ^ 2 * b : ℝ) : ℂ) = (b : ℂ) * ((a : ℂ) * (a : ℂ)) := by push_cast; ring
  rw [hab, ← mul_assoc (frstAdmissibilityConst g ψ (frftCsc α)),
    ← mul_assoc (frstAdmissibilityConst g ψ (frftCsc α)),
    ← mul_assoc (frstAdmissibilityConst g ψ (frftCsc α)), mul_div_cancel₀ _ hadm]
  ring

/-- Scaled chirp-modulated Lizorkin distribution `(r^m L(r) |r|)⁻¹ D_{r⁻¹}^* (e^{i c₁ t² / 2} f)`
used in the Tauberian synthesis proofs. -/
def scaledChirpLizorkin (α : ℝ) (f : 𝓢'(ℝ, ℂ)) (m : ℝ)
    (L : ℝ → ℝ) (r : ℝ) : TemperedDistribution.LizorkinDistribution ℝ ℂ :=
  if hr : r = 0 then 0
  else (((r ^ m * L r * |r|)⁻¹ : ℝ) : ℂ) •
    ((TemperedDistribution.toLizorkin
        (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f)).comp
      (dilateLizorkinCLM r⁻¹ (inv_ne_zero hr)))

theorem scaledChirpLizorkin_apply {α : ℝ} (f : 𝓢'(ℝ, ℂ)) (m : ℝ)
    (L : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    scaledChirpLizorkin α f m L r φ =
      (((r ^ m * L r * |r|)⁻¹ : ℝ) : ℂ) *
        (TemperedDistribution.toLizorkin
          (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f))
          (dilateLizorkinCLM r⁻¹ (inv_ne_zero hr) φ) := by
  simp only [scaledChirpLizorkin, hr, ↓reduceDIte, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply]

theorem scaledChirpLizorkin_eq_c_adm_mul_integral {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g ψ : 𝓢(ℝ, ℂ)) (hψ : modulateCLM (frftCsc α) ψ ∈ SchwartzMap.lizorkinSubmodule ℝ)
    (hadm : frstAdmissibilityConst g ψ (frftCsc α) ≠ 0)
    (f : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) (φ : SchwartzMap.lizorkinSubmodule ℝ)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hLr : 0 < L r)
    (hG_int : Integrable (fun p : ℝ × ℝ ↦
      (Complex.exp (-Complex.I * ((frftCot α * (b * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (r * p.1) (b * p.2)) *
      synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (r * b * p.2) p.1) volume) :
    scaledChirpLizorkin α f m L r φ =
      ((((|Real.sin α| : ℝ) : ℂ) / frstAdmissibilityConst g ψ (frftCsc α)) * frftConst (-α)) *
        ∫ p : ℝ × ℝ,
          (((r ^ m * L r)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((frftCot α * (b * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
            frstDist α g f (r * p.1) (b * p.2) *
          (((r * b : ℝ) : ℂ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (r * b * p.2) p.1) := by
  have hrec := frst_reconstruction_scaled_integral hsin g ψ hψ hadm f φ hr hb hG_int
  simp only [scaledChirpLizorkin, hr.ne', ↓reduceDIte, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, TemperedDistribution.toLizorkin_apply,
    dilateLizorkinCLM_apply_coe, TemperedDistribution.smulLeftCLM_apply_apply, ← chirpCLM_def]
  rw [hrec]
  have hpow_cancel : (((r ^ m * L r * |r|)⁻¹ : ℝ) : ℂ) * ((r ^ 2 * b : ℝ) : ℂ) =
      (((r ^ m * L r)⁻¹ : ℝ) : ℂ) * ((r * b : ℝ) : ℂ) := by
    rw [abs_of_pos hr, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hr_ne : r ≠ 0 := hr.ne'
    have hL_ne : L r ≠ 0 := hLr.ne'
    have hm_ne : r ^ m ≠ 0 := (Real.rpow_pos_of_pos hr m).ne'
    field_simp [hr_ne, hL_ne, hm_ne]
  have hpull : ((((r ^ m * L r)⁻¹ : ℝ) : ℂ) * ((r * b : ℝ) : ℂ)) *
        (∫ p : ℝ × ℝ,
          (Complex.exp (-Complex.I * ((frftCot α * (b * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
            frstDist α g f (r * p.1) (b * p.2)) *
          synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (r * b * p.2) p.1) =
      ∫ p : ℝ × ℝ,
        (((r ^ m * L r)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (b * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (r * p.1) (b * p.2) *
        (((r * b : ℝ) : ℂ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (r * b * p.2) p.1) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun p ↦ by ring)
  calc (((r ^ m * L r * |r|)⁻¹ : ℝ) : ℂ) *
        ((((|Real.sin α| : ℝ) : ℂ) / frstAdmissibilityConst g ψ (frftCsc α)) *
          frftConst (-α) * ((r ^ 2 * b : ℝ) : ℂ) * ∫ p : ℝ × ℝ, _)
      = ((((|Real.sin α| : ℝ) : ℂ) / frstAdmissibilityConst g ψ (frftCsc α)) *
          frftConst (-α)) *
          ((((r ^ m * L r * |r|)⁻¹ : ℝ) : ℂ) * ((r ^ 2 * b : ℝ) : ℂ) * ∫ p : ℝ × ℝ, _) := by ring
    _ = ((((|Real.sin α| : ℝ) : ℂ) / frstAdmissibilityConst g ψ (frftCsc α)) *
          frftConst (-α)) *
          (((((r ^ m * L r)⁻¹ : ℝ) : ℂ) * ((r * b : ℝ) : ℂ)) * ∫ p : ℝ × ℝ, _) := by
        rw [hpow_cancel]
    _ = _ := by rw [hpull]

private lemma frftCot_pi_div_two : frftCot (Real.pi / 2) = 0 := by
  simp [frftCot_def, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma smulLeftCLM_chirp_pi_div_two (f : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot (Real.pi / 2))) f = f := by
  have hc0 : chirpFun (frftCot (Real.pi / 2)) = fun _ : ℝ ↦ (1 : ℂ) := by
    ext t; simp [frftCot_pi_div_two]
  rw [hc0, TemperedDistribution.smulLeftCLM_const, one_smul]

/-! ### 3. Repaired Theorem 3.2 (`\label{te1}`, lines 274–324) -/

/-- **Repaired Theorem 3.2 (`\label{te1}`, chirp-Lizorkin form)**: for `sin α ≠ 0`, `g ≠ 0`,
`L` slowly varying at `0⁺`, and `f : 𝓢'(ℝ, ℂ)` satisfying `(i)` pointwise convergence and `(ii)`
the repaired polynomial bound `(1 + |x|)^r (|ξ| + |ξ|⁻¹)^{-s}` (`s > 1`) for
`(ε^m L(ε))⁻¹ e^{-i c₁ (ξ / ε)² / 2} S_g^α f(ε x, ξ / ε)` near `0⁺` (matching `\eqref{rez1}`),
the chirp-modulated distribution `e^{i c₁ x² / 2} f` has Lizorkin quasiasymptotic behavior at
`0⁺` of degree `m` with respect to `L`. -/
theorem frst_tauberian_lizorkin_chirp {α : ℝ} (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) {f : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hL_sv : Asymptotics.IsSlowlyVaryingAtZero L)
    (h_pt : ∀ x ξ : ℝ, ξ ≠ 0 → ∃ z : ℂ,
      Tendsto (fun ε : ℝ ↦
        if _hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * x) (ξ / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 z))
    (h_bd : ∃ (r : ℕ) (s : ℝ), 1 < s ∧ ∃ ε₀ > 0, ∃ C ≥ 0,
      ∀ x ξ ε : ℝ, ξ ≠ 0 → 0 < ε → ε ≤ ε₀ →
        ‖(((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * x) (ξ / ε)‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) :
    ∃ u : TemperedDistribution.LizorkinDistribution ℝ ℂ,
      HasLizorkinQuasiasymptoticAtZero
        (TemperedDistribution.toLizorkin
          (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f))
        u 0 m L := by
  obtain ⟨ψ, hψ, hadm⟩ := exists_synthesisWindow_of_ne_zero hsin hg
  obtain ⟨r, s, hs, ε₀, hε₀_pos, C, hC0, hbd⟩ := h_bd
  obtain ⟨ε₁, hε₁_pos, hL_pos_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hL_sv.eventually_pos
  let ε_min : ℝ := min ε₀ ε₁
  have hε_min_pos : 0 < ε_min := lt_min hε₀_pos hε₁_pos
  let F_lim : ℝ × ℝ → ℂ := fun p ↦ if hp : p.2 ≠ 0 then Classical.choose (h_pt p.1 p.2 hp) else 0
  let T_liz : ℝ → TemperedDistribution.LizorkinDistribution ℝ ℂ := scaledChirpLizorkin α f m L
  let c_adm : ℂ := (((|Real.sin α| : ℝ) : ℂ) / frstAdmissibilityConst g ψ (frftCsc α)) *
    frftConst (-α)
  have hT_tend : ∀ φ : SchwartzMap.lizorkinSubmodule ℝ,
      Tendsto (fun ε : ℝ ↦ T_liz ε φ) (𝓝[>] (0 : ℝ))
        (𝓝 (c_adm * ∫ p : ℝ × ℝ,
          F_lim p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1)) := by
    intro φ
    let F_ε : ℝ → ℝ × ℝ → ℂ := fun ε p ↦
      if _hε : ε = 0 then 0
      else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (ε * p.1) (p.2 / ε)
    have hF_meas (ε : ℝ) (hε : 0 < ε) : AEStronglyMeasurable (F_ε ε) volume :=
      (aestronglyMeasurable_frstDist_scaled hsin (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) g f ε
        (inv_ne_zero hε.ne')).congr (.of_forall fun p ↦ by
          simp [F_ε, hε.ne', div_eq_mul_inv, mul_comm])
    obtain ⟨I, C_ψ, hbd_ψ⟩ := norm_lizorkin_synth_pairing_le (c₂ := frftCsc α) hψ (r + 2) 0
    let M : ℝ :=
      C * ((C_ψ : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ))) * (2 ^ s)
    have hdom : ∀ ε ∈ Ioo (0 : ℝ) ε_min,
        Integrable (fun p : ℝ × ℝ ↦
          F_ε ε p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1) volume ∧
        ∀ x ξ : ℝ, ξ ≠ 0 →
          ‖F_ε ε (x, ξ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * ξ) x‖ ≤
            M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s)) := by
      intro ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_le0 : ε ≤ ε₀ := le_trans hε.2.le (min_le_left _ _)
      exact integrable_tauberian_prod φ (hF_meas ε hε_pos) hs hC0 hbd_ψ
        (fun x ξ hξ ↦ by simpa [F_ε, hε_pos.ne'] using hbd x ξ ε hξ hε_pos hε_le0) 1
    have hK_cont : Continuous (fun p : ℝ × ℝ ↦
        synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1) :=
      continuous_synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ))
        (continuous_snd.const_mul (1 : ℝ)) continuous_fst
    have hint_lim : Tendsto (fun ε : ℝ ↦
        ∫ p : ℝ × ℝ, F_ε ε p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ p : ℝ × ℝ, F_lim p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p : ℝ × ℝ ↦ M * ((1 + p.1 ^ 2)⁻¹ * (1 + |p.2|) ^ (-s))) ?_ ?_
        ((integrable_inv_one_add_sq_mul_one_add_abs_rpow hs).const_mul M) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (hF_meas ε hε).mul hK_cont.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT hε_min_pos] with ε hε
        filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
        exact (hdom ε hε).2 x ξ hξ
      · filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
        have hF_pt : Tendsto (fun ε : ℝ ↦ F_ε ε (x, ξ)) (𝓝[>] (0 : ℝ)) (𝓝 (F_lim (x, ξ))) := by
          simpa [F_lim, hξ, F_ε] using Classical.choose_spec (h_pt x ξ hξ)
        exact hF_pt.mul_const _
    refine (tendsto_const_nhds (x := c_adm).mul hint_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε_min_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt1 : ε < ε₁ := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hL_pos : 0 < L ε := hL_pos_sub ⟨hε_pos, hε_lt1⟩
    have hG_int : Integrable (fun p : ℝ × ℝ ↦
        (Complex.exp (-Complex.I * ((frftCot α * (ε⁻¹ * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * p.1) (ε⁻¹ * p.2)) *
        synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε * ε⁻¹ * p.2) p.1) volume := by
      have hscale_ne : (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (inv_ne_zero (mul_pos (Real.rpow_pos_of_pos hε_pos m) hL_pos).ne')
      refine ((hdom ε hε).1.const_mul ((((ε ^ m * L ε)⁻¹ : ℝ) : ℂ)⁻¹)).congr
        (.of_forall fun p ↦ ?_)
      dsimp only [F_ε]
      simp only [hε_pos.ne', ↓reduceDIte, mul_inv_cancel₀ hε_pos.ne', div_eq_mul_inv,
        mul_comm p.2 ε⁻¹, ← mul_assoc, inv_mul_cancel₀ hscale_ne, one_mul]
    rw [show T_liz ε φ = _ from scaledChirpLizorkin_eq_c_adm_mul_integral hsin g ψ hψ hadm f m L φ
      hε_pos (inv_pos.mpr hε_pos) hL_pos hG_int]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [F_ε]
    simp only [hε_pos.ne', ↓reduceDIte, mul_inv_cancel₀ hε_pos.ne', Complex.ofReal_one,
      one_mul, div_eq_mul_inv, mul_comm p.2 ε⁻¹]
  obtain ⟨u, hu⟩ := lizorkinDistributionOfTendsto T_liz hT_tend
  refine ⟨u, ?_⟩
  rw [hasLizorkinQuasiasymptoticAtZero_iff]
  refine ⟨hL_sv, fun φ ↦ ?_⟩
  rw [hu φ]
  refine (hT_tend φ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [T_liz, scaledChirpLizorkin, hε.ne', ↓reduceDIte, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply]
  congr 2
  apply Subtype.ext
  rw [dilateLizorkinCLM_apply_coe]
  ext t
  simp

/-- **Repaired Theorem 3.2 (`\label{te1}`, lines 274–324)**: under the hypotheses of
`frst_tauberian_lizorkin_chirp` and measurability of `L`, `TemperedDistribution.toLizorkin f`
itself has Lizorkin quasiasymptotic behavior at `0⁺` of degree `m` with respect to `L`. -/
theorem frst_tauberian_lizorkin {α : ℝ} (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) {f : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hL_sv : Asymptotics.IsSlowlyVaryingAtZero L) (hL_meas : Measurable L)
    (h_pt : ∀ x ξ : ℝ, ξ ≠ 0 → ∃ z : ℂ,
      Tendsto (fun ε : ℝ ↦
        if _hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * x) (ξ / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 z))
    (h_bd : ∃ (r : ℕ) (s : ℝ), 1 < s ∧ ∃ ε₀ > 0, ∃ C ≥ 0,
      ∀ x ξ ε : ℝ, ξ ≠ 0 → 0 < ε → ε ≤ ε₀ →
        ‖(((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * x) (ξ / ε)‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) :
    ∃ u : TemperedDistribution.LizorkinDistribution ℝ ℂ,
      HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L := by
  obtain ⟨u, hu⟩ := frst_tauberian_lizorkin_chirp hsin hg hL_sv h_pt h_bd
  exact ⟨u, (lemma_2_1_toLizorkin_iff hL_meas (frftCot α)).mpr hu⟩

/-- **Tempered-extension form of Repaired Theorem 3.2**: there exists
`U : 𝓢'(ℝ, ℂ)` whose Lizorkin restriction `TemperedDistribution.toLizorkin U` is the Lizorkin
quasiasymptotic of `TemperedDistribution.toLizorkin f` at `0⁺`. -/
theorem frst_tauberian_tempered {α : ℝ} (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) {f : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hL_sv : Asymptotics.IsSlowlyVaryingAtZero L) (hL_meas : Measurable L)
    (h_pt : ∀ x ξ : ℝ, ξ ≠ 0 → ∃ z : ℂ,
      Tendsto (fun ε : ℝ ↦
        if _hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * x) (ξ / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 z))
    (h_bd : ∃ (r : ℕ) (s : ℝ), 1 < s ∧ ∃ ε₀ > 0, ∃ C ≥ 0,
      ∀ x ξ ε : ℝ, ξ ≠ 0 → 0 < ε → ε ≤ ε₀ →
        ‖(((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * x) (ξ / ε)‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) :
    ∃ U : 𝓢'(ℝ, ℂ),
      HasLizorkinQuasiasymptoticAtZero
        (TemperedDistribution.toLizorkin f) (TemperedDistribution.toLizorkin U) 0 m L := by
  obtain ⟨u, hu⟩ := frst_tauberian_lizorkin hsin hg hL_sv hL_meas h_pt h_bd
  obtain ⟨U, hU⟩ := exists_tempered_extension_of_lizorkin u
  exact ⟨U, hU ▸ hu⟩

/-- Classical Stockwell special case (`α = π / 2`) of Repaired Theorem 3.2,
requiring no measurability assumption on `L`. -/
theorem frst_tauberian_lizorkin_pi_div_two
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) {f : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hL_sv : Asymptotics.IsSlowlyVaryingAtZero L)
    (h_pt : ∀ x ξ : ℝ, ξ ≠ 0 → ∃ z : ℂ,
      Tendsto (fun ε : ℝ ↦
        if _hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * stockwellDist g f (ε * x) (ξ / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 z))
    (h_bd : ∃ (r : ℕ) (s : ℝ), 1 < s ∧ ∃ ε₀ > 0, ∃ C ≥ 0,
      ∀ x ξ ε : ℝ, ξ ≠ 0 → 0 < ε → ε ≤ ε₀ →
        ‖(((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * stockwellDist g f (ε * x) (ξ / ε)‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) :
    ∃ u : TemperedDistribution.LizorkinDistribution ℝ ℂ,
      HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L := by
  obtain ⟨u, hu⟩ := frst_tauberian_lizorkin_chirp (α := Real.pi / 2) (by simp) hg hL_sv
    (fun x ξ hξ ↦ by simpa [frftCot_pi_div_two, frstDist_pi_div_two] using h_pt x ξ hξ)
    (by simpa [frftCot_pi_div_two, frstDist_pi_div_two] using h_bd)
  exact ⟨u, smulLeftCLM_chirp_pi_div_two f ▸ hu⟩

/-! ### 4. Asymptotics at `+∞` (Remark, lines 326–328) -/

/-- **Abelian theorem at `+∞` (Remark, lines 326–328, `0 < sin α`)**: under the sharp chirp
hypothesis `HasQuasiasymptoticAtTop (smulLeftCLM ℂ (chirpFun (frftCot α)) f) u m L` (Counterexample
10), `(λ^m L(λ))⁻¹ e^{-i c₁ (ξ/λ)² / 2} S_g^α f(λ x, ξ / λ)` converges as `λ → +∞` to
`(1 - i c₁)^{1/2} / c₂^m * S_g(M_{ξ (c₂⁻¹ - 1)} u)(x c₂, ξ / c₂)` in the four-part
`HasYKernelConvergence` sense at `atTop`. -/
theorem frst_abelian_atTop {α : ℝ} (hsin : 0 < Real.sin α) (g : 𝓢(ℝ, ℂ))
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtTop
      (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f) u m L) :
    HasYKernelConvergence
      (fun lam p ↦
        if _hlam : lam = 0 then 0
        else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (p.2 / lam) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (lam * p.1) (p.2 / lam))
      (fun p ↦
        ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) / (((frftCsc α) ^ m : ℝ) : ℂ)) *
          stockwellDist g (distModulate (p.2 * ((frftCsc α)⁻¹ - 1)) u)
            (p.1 * frftCsc α) (p.2 / frftCsc α))
      atTop := by
  have hc₂ : frftCsc α ≠ 0 := frftCsc_ne_zero hsin.ne'
  have hc₂_pos : 0 < frftCsc α := by rw [frftCsc_def]; exact inv_pos.mpr hsin
  let T : ℝ → 𝓢'(ℝ, ℂ) := fun lam ↦
    if hlam : lam = 0 then 0
    else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) •
      distDilate (lam / frftCsc α) (div_ne_zero hlam hc₂)
        (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f)
  let u₀ : 𝓢'(ℝ, ℂ) := ((((frftCsc α ^ m)⁻¹ : ℝ) : ℂ)) • u
  have hT_lim : ∀ ψ : 𝓢(ℝ, ℂ), Tendsto (fun lam ↦ T lam ψ) atTop (𝓝 (u₀ ψ)) := fun ψ ↦
    (hasQuasiasymptoticAtTop_div_const hf hc₂_pos ψ).congr fun lam ↦ by
      by_cases hlam : lam = 0 <;> simp [T, hlam]
  have hT_equi : ∃ S ∈ atTop, ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ t ∈ S, ∀ ψ : 𝓢(ℝ, ℂ),
      ‖T t ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
    obtain ⟨R₀, _, I, C, hIC⟩ :=
      exists_atTop_finset_seminorm_bound_of_tendsto (fun ψ ↦ ⟨u₀ ψ, hT_lim ψ⟩)
    exact ⟨Ici R₀, Filter.mem_atTop R₀, I, C, hIC⟩
  have hF_meas : ∀ᶠ lam : ℝ in atTop, AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      if _hlam : lam = 0 then (0 : ℂ)
      else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((frftCot α * (p.2 / lam) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (lam * p.1) (p.2 / lam)) volume := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    refine (aestronglyMeasurable_frstDist_scaled hsin.ne'
      (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) g f lam
      (inv_ne_zero hlam.ne')).congr (.of_forall fun p ↦ ?_)
    simp [hlam.ne', div_eq_mul_inv, mul_comm]
  refine abelian_stockwell_kernel_convergence hc₂ g hT_lim hT_equi
    (a := fun _ ↦ (frftCsc α)⁻¹ - 1) tendsto_const_nhds
    ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ)) hF_meas ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam x ξ _hξ
    simp only [hlam.ne', ↓reduceDIte, T, smul_apply, smul_eq_mul]
    rw [mul_assoc, frstDist_dilate_div_csc_eq_stockwellDist hsin.ne' g f x ξ hlam,
      stockwellDist_def, distModulate_apply]
    ring
  · intro p _hp
    simp only [u₀, smul_apply, smul_eq_mul, stockwellDist_def, distModulate_apply,
      div_eq_mul_inv, Complex.ofReal_inv]
    ring

/-- Classical Stockwell special case (`α = π / 2`) of `frst_abelian_atTop`. -/
theorem frst_abelian_atTop_pi_div_two (g : 𝓢(ℝ, ℂ)) {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtTop f u m L) :
    HasYKernelConvergence
      (fun lam p ↦
        if _hlam : lam = 0 then 0
        else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) * stockwellDist g f (lam * p.1) (p.2 / lam))
      (fun p ↦ stockwellDist g u p.1 p.2)
      atTop := by
  have hsin : 0 < Real.sin (Real.pi / 2) := by simp [Real.sin_pi_div_two]
  have hcsc : frftCsc (Real.pi / 2) = 1 := by simp [frftCsc_def, Real.sin_pi_div_two]
  have hmod0 : distModulate (0 : ℝ) u = u := by
    ext ψ
    have hm0 : modulateCLM (0 : ℝ) ψ = ψ := by
      ext t; simp [modulateCLM_apply, modulateFun_apply]
    simp [distModulate_apply, hm0]
  have hraw := frst_abelian_atTop hsin g ((smulLeftCLM_chirp_pi_div_two f).symm ▸ hf)
  simpa [frftCot_pi_div_two, hcsc, frstDist_pi_div_two, hmod0] using hraw

/-- **Tauberian theorem at `+∞` (Remark, lines 326–328)**: for `sin α ≠ 0`, `g ≠ 0`, `L` slowly
varying at `+∞`, and `f : 𝓢'(ℝ, ℂ)` satisfying pointwise convergence and the polynomial
`(1 + |x|)^r (|ξ| + |ξ|⁻¹)^{-s}` (`s > 1`) bound for
`(λ^m L(λ))⁻¹ e^{-i c₁ (ξ/λ)² / 2} S_g^α f(λ x, ξ / λ)` as `λ → +∞`, the chirp-modulated
distribution `e^{i c₁ x² / 2} f` has Lizorkin quasiasymptotic behavior at `+∞` of degree `m`
with respect to `L`. -/
theorem frst_tauberian_atTop {α : ℝ} (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) {f : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hL_sv : Asymptotics.IsSlowlyVarying L)
    (h_pt : ∀ x ξ : ℝ, ξ ≠ 0 → ∃ z : ℂ,
      Tendsto (fun lam : ℝ ↦
        if _hlam : lam = 0 then 0
        else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ξ / lam) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (lam * x) (ξ / lam))
        atTop (𝓝 z))
    (h_bd : ∃ (r : ℕ) (s : ℝ), 1 < s ∧ ∃ R₀ > 0, ∃ C ≥ 0,
      ∀ x ξ lam : ℝ, ξ ≠ 0 → R₀ ≤ lam →
        ‖(((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ξ / lam) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (lam * x) (ξ / lam)‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) :
    ∃ u : TemperedDistribution.LizorkinDistribution ℝ ℂ,
      HasLizorkinQuasiasymptoticAtTop
        (TemperedDistribution.toLizorkin
          (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f))
        u m L := by
  obtain ⟨ψ, hψ, hadm⟩ := exists_synthesisWindow_of_ne_zero hsin hg
  obtain ⟨r, s, hs, R₀, hR₀_pos, C, hC0, hbd⟩ := h_bd
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hL_sv.eventually_pos
  let R_min : ℝ := max (max R₀ R₁) 1
  have hR_min_pos : 0 < R_min := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let F_lim : ℝ × ℝ → ℂ := fun p ↦ if hp : p.2 ≠ 0 then Classical.choose (h_pt p.1 p.2 hp) else 0
  let T_liz : ℝ → TemperedDistribution.LizorkinDistribution ℝ ℂ := scaledChirpLizorkin α f m L
  let c_adm : ℂ := (((|Real.sin α| : ℝ) : ℂ) / frstAdmissibilityConst g ψ (frftCsc α)) *
    frftConst (-α)
  have hT_tend : ∀ φ : SchwartzMap.lizorkinSubmodule ℝ,
      Tendsto (fun lam : ℝ ↦ T_liz lam φ) atTop
        (𝓝 (c_adm * ∫ p : ℝ × ℝ,
          F_lim p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1)) := by
    intro φ
    let F_lam : ℝ → ℝ × ℝ → ℂ := fun lam p ↦
      if _hlam : lam = 0 then 0
      else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((frftCot α * (p.2 / lam) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (lam * p.1) (p.2 / lam)
    have hF_meas (lam : ℝ) (hlam : 0 < lam) : AEStronglyMeasurable (F_lam lam) volume :=
      (aestronglyMeasurable_frstDist_scaled hsin (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) g f lam
        (inv_ne_zero hlam.ne')).congr (.of_forall fun p ↦ by
          simp [F_lam, hlam.ne', div_eq_mul_inv, mul_comm])
    obtain ⟨I, C_ψ, hbd_ψ⟩ := norm_lizorkin_synth_pairing_le (c₂ := frftCsc α) hψ (r + 2) 0
    let M : ℝ :=
      C * ((C_ψ : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ))) * (2 ^ s)
    have hdom : ∀ lam : ℝ, R_min ≤ lam →
        Integrable (fun p : ℝ × ℝ ↦
          F_lam lam p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1) volume ∧
        ∀ x ξ : ℝ, ξ ≠ 0 →
          ‖F_lam lam (x, ξ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * ξ) x‖ ≤
            M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s)) := by
      intro lam hlam
      have hlam_pos : 0 < lam := lt_of_lt_of_le hR_min_pos hlam
      have hlam_ge0 : R₀ ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlam
      exact integrable_tauberian_prod φ (hF_meas lam hlam_pos) hs hC0 hbd_ψ
        (fun x ξ hξ ↦ by simpa [F_lam, hlam_pos.ne'] using hbd x ξ lam hξ hlam_ge0) 1
    have hK_cont : Continuous (fun p : ℝ × ℝ ↦
        synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1) :=
      continuous_synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ))
        (continuous_snd.const_mul (1 : ℝ)) continuous_fst
    have hint_lim : Tendsto (fun lam : ℝ ↦
        ∫ p : ℝ × ℝ, F_lam lam p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1)
        atTop
        (𝓝 (∫ p : ℝ × ℝ, F_lim p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (1 * p.2) p.1)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p : ℝ × ℝ ↦ M * ((1 + p.1 ^ 2)⁻¹ * (1 + |p.2|) ^ (-s))) ?_ ?_
        ((integrable_inv_one_add_sq_mul_one_add_abs_rpow hs).const_mul M) ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
        exact (hF_meas lam hlam).mul hK_cont.aestronglyMeasurable
      · filter_upwards [Filter.eventually_ge_atTop R_min] with lam hlam
        filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
        exact (hdom lam hlam).2 x ξ hξ
      · filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
        have hF_pt : Tendsto (fun lam : ℝ ↦ F_lam lam (x, ξ)) atTop (𝓝 (F_lim (x, ξ))) := by
          simpa [F_lim, hξ, F_lam] using Classical.choose_spec (h_pt x ξ hξ)
        exact hF_pt.mul_const _
    refine (tendsto_const_nhds (x := c_adm).mul hint_lim).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop R_min] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le hR_min_pos hlam
    have hlam_ge1 : R₁ ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlam
    have hL_pos : 0 < L lam := hR₁ lam hlam_ge1
    have hG_int : Integrable (fun p : ℝ × ℝ ↦
        (Complex.exp (-Complex.I * ((frftCot α * (lam⁻¹ * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (lam * p.1) (lam⁻¹ * p.2)) *
        synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (lam * lam⁻¹ * p.2) p.1) volume := by
      have hscale_ne : (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (inv_ne_zero (mul_pos (Real.rpow_pos_of_pos hlam_pos m) hL_pos).ne')
      refine ((hdom lam hlam).1.const_mul ((((lam ^ m * L lam)⁻¹ : ℝ) : ℂ)⁻¹)).congr
        (.of_forall fun p ↦ ?_)
      dsimp only [F_lam]
      simp only [hlam_pos.ne', ↓reduceDIte, mul_inv_cancel₀ hlam_pos.ne', div_eq_mul_inv,
        mul_comm p.2 lam⁻¹, ← mul_assoc, inv_mul_cancel₀ hscale_ne, one_mul]
    rw [show T_liz lam φ = _ from scaledChirpLizorkin_eq_c_adm_mul_integral hsin g ψ hψ hadm f m L φ
      hlam_pos (inv_pos.mpr hlam_pos) hL_pos hG_int]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [F_lam]
    simp only [hlam_pos.ne', ↓reduceDIte, mul_inv_cancel₀ hlam_pos.ne', Complex.ofReal_one,
      one_mul, div_eq_mul_inv, mul_comm p.2 lam⁻¹]
  obtain ⟨u, hu⟩ := lizorkinDistributionOfTendsto T_liz hT_tend
  refine ⟨u, ?_⟩
  rw [hasLizorkinQuasiasymptoticAtTop_iff]
  refine ⟨hL_sv, fun φ ↦ ?_⟩
  rw [hu φ]
  refine (hT_tend φ).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
  simp only [T_liz, scaledChirpLizorkin, hlam.ne', ↓reduceDIte, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply]
  congr 2; apply Subtype.ext; exact dilateLizorkinCLM_apply_coe _ _ φ

/-- Classical Stockwell special case (`α = π / 2`) of `frst_tauberian_atTop`, yielding Lizorkin
quasiasymptotic behavior of `TemperedDistribution.toLizorkin f` at `+∞`. -/
theorem frst_tauberian_atTop_pi_div_two
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) {f : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hL_sv : Asymptotics.IsSlowlyVarying L)
    (h_pt : ∀ x ξ : ℝ, ξ ≠ 0 → ∃ z : ℂ,
      Tendsto (fun lam : ℝ ↦
        if _hlam : lam = 0 then 0
        else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) * stockwellDist g f (lam * x) (ξ / lam))
        atTop (𝓝 z))
    (h_bd : ∃ (r : ℕ) (s : ℝ), 1 < s ∧ ∃ R₀ > 0, ∃ C ≥ 0,
      ∀ x ξ lam : ℝ, ξ ≠ 0 → R₀ ≤ lam →
        ‖(((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) * stockwellDist g f (lam * x) (ξ / lam)‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) :
    ∃ u : TemperedDistribution.LizorkinDistribution ℝ ℂ,
      HasLizorkinQuasiasymptoticAtTop (TemperedDistribution.toLizorkin f) u m L := by
  obtain ⟨u, hu⟩ := frst_tauberian_atTop (α := Real.pi / 2) (by simp) hg hL_sv
    (fun x ξ hξ ↦ by simpa [frftCot_pi_div_two, frstDist_pi_div_two] using h_pt x ξ hξ)
    (by simpa [frftCot_pi_div_two, frstDist_pi_div_two] using h_bd)
  exact ⟨u, smulLeftCLM_chirp_pi_div_two f ▸ hu⟩

/-- Tempered-extension form of `frst_tauberian_atTop_pi_div_two`. -/
theorem frst_tauberian_atTop_tempered_pi_div_two
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) {f : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hL_sv : Asymptotics.IsSlowlyVarying L)
    (h_pt : ∀ x ξ : ℝ, ξ ≠ 0 → ∃ z : ℂ,
      Tendsto (fun lam : ℝ ↦
        if _hlam : lam = 0 then 0
        else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) * stockwellDist g f (lam * x) (ξ / lam))
        atTop (𝓝 z))
    (h_bd : ∃ (r : ℕ) (s : ℝ), 1 < s ∧ ∃ R₀ > 0, ∃ C ≥ 0,
      ∀ x ξ lam : ℝ, ξ ≠ 0 → R₀ ≤ lam →
        ‖(((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) * stockwellDist g f (lam * x) (ξ / lam)‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) :
    ∃ U : 𝓢'(ℝ, ℂ),
      HasLizorkinQuasiasymptoticAtTop
        (TemperedDistribution.toLizorkin f) (TemperedDistribution.toLizorkin U) m L := by
  obtain ⟨u, hu⟩ := frst_tauberian_atTop_pi_div_two hg hL_sv h_pt h_bd
  obtain ⟨U, hU⟩ := exists_tempered_extension_of_lizorkin u
  exact ⟨U, hU ▸ hu⟩

end Papers.arxiv_2509_17909
