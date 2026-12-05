module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216 (v2), https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.HolomorphicLinearization
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Joint Non-Vacuity Witnesses for Holomorphic Linearization and Bounds

This module constructs the explicit non-degenerate 2-dimensional system `(aEx, qEx, lamEx, b = 1)`
and proves `joint_nonvacuity_witness`, instantiating the standing hypotheses and conclusions of
`thm_holomorphic_diff`, `thm_holomorphic_vf`, `thm_bounds_diff`, and `thm_bounds_vf`
simultaneously (`arXiv:2507.13216v2`, §4.1–§4.2).

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2026_08_04.tex`
(§4.1 `\label{thm:holomorphic}`, §4.2 `\label{thm:bounds}`, `L4210–4245`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

private lemma seriesOfFun_monomial {ν : ℕ} (c : ℂ) (d : Fin ν →₀ ℕ) :
    seriesOfFun (fun z : Fin ν → ℂ ↦ c * ∏ i : Fin ν, z i ^ d i) =
      MvPowerSeries.monomial d c := by
  classical
  rw [show (fun z : Fin ν → ℂ ↦ c * ∏ i : Fin ν, z i ^ d i) =
      evalSeries (MvPowerSeries.monomial d c) from
    funext fun z ↦ (evalSeries_monomial d c z).symm]
  exact seriesOfFun_evalSeries_of_bound (C := ‖c‖) one_pos fun m ↦ by
    rw [MvPowerSeries.coeff_monomial, one_pow, mul_one]; split_ifs <;> simp

/-- Non-degenerate quadratic nonlinearity `a(z_0, z_1) = (z_0 z_1, z_0^2)` in dimension `2`. -/
noncomputable def aEx : NonlinPart 2 where
  toFun i := if i = 0 then MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1
    else MvPowerSeries.monomial (Finsupp.single 0 2) 1
  order_ge_two i := MvPowerSeries.nat_le_order fun d hd ↦ by
    classical
    split_ifs <;> rw [MvPowerSeries.coeff_monomial]
    · exact ite_eq_right_iff.mpr fun h ↦ by
        subst h; simp [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    · exact ite_eq_right_iff.mpr fun h ↦ by subst h; simp at hd

/-- Holomorphic realization `aExFun(z) = (z_0 z_1, z_0^2)` of `aEx`. -/
def aExFun : Fin 2 → (Fin 2 → ℂ) → ℂ := fun i z ↦ if i = 0 then z 0 * z 1 else z 0 ^ 2

theorem aEx_ne_zero : aEx 0 ≠ 0 := fun h ↦ by
  classical
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)) h
  change MvPowerSeries.coeff _ (MvPowerSeries.monomial _ 1) = MvPowerSeries.coeff _ 0 at hc
  rw [MvPowerSeries.coeff_monomial_same, map_zero] at hc; exact one_ne_zero hc

private lemma differentiable_aExFun (i : Fin 2) : Differentiable ℂ (aExFun i) := by
  by_cases hi : i = 0
  · subst hi; exact (differentiable_apply 0).mul (differentiable_apply 1)
  · rw [show aExFun i = fun z : Fin 2 → ℂ ↦ z 0 ^ 2 from funext fun z ↦ by simp [aExFun, hi]]
    exact (differentiable_apply 0).pow 2

theorem seriesOfFun_aExFun : ∀ i : Fin 2, seriesOfFun (aExFun i) = aEx i
  | 0 => by
    rw [show aExFun 0 = fun z : Fin 2 → ℂ ↦
        (1 : ℂ) * ∏ j : Fin 2, z j ^ ((Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) j)
      from funext fun z ↦ by simp [aExFun, Fin.prod_univ_two]]
    exact seriesOfFun_monomial 1 _
  | 1 => by
    rw [show aExFun 1 = fun z : Fin 2 → ℂ ↦
        (1 : ℂ) * ∏ j : Fin 2, z j ^ ((Finsupp.single 0 2 : Fin 2 →₀ ℕ) j)
      from funext fun z ↦ by simp [aExFun, Fin.prod_univ_two]]
    exact seriesOfFun_monomial 1 _

/-- Witness vector-field spectrum `λ = (1, 1)` in dimension `2`. -/
def lamEx : Fin 2 → ℂ := fun _ ↦ 1

theorem isBrunoVF_lamEx : IsBrunoVF lamEx := by
  rw [isBrunoVF_def, isNonResonantVF_def]; refine ⟨fun i m hm heq ↦ ?_, ?_⟩
  · rw [show (∑ j : Fin 2, (m j : ℂ) * lamEx j) = (m.degree : ℂ) by
      simp [lamEx, Finsupp.degree_eq_sum], show lamEx i = (1 : ℂ) from rfl] at heq
    have : (1 : ℕ) = m.degree := by exact_mod_cast heq
    omega
  · have hω : ∀ k : ℕ, omegaVF lamEx k = 1 := fun k ↦ by
      rw [omegaVF_def]; split_ifs with hne
      · refine min_eq_left ((Finset.le_inf'_iff hne _).mpr fun p hp ↦ ?_)
        have h2 : 2 ≤ p.2.degree := (mem_smallDivisorFinset_iff.mp hp).1
        rw [show (∑ r : Fin 2, (p.2 r : ℂ) * lamEx r) = (p.2.degree : ℂ) by
              simp [lamEx, Finsupp.degree_eq_sum], show lamEx p.1 = (1 : ℂ) from rfl,
          show (p.2.degree : ℂ) - 1 = ((p.2.degree - 1 : ℕ) : ℂ) by
            rw [Nat.cast_sub (by omega : 1 ≤ p.2.degree), Nat.cast_one], Complex.norm_natCast]
        exact_mod_cast (by omega : 1 ≤ p.2.degree - 1)
      · rfl
    simp only [hω, div_one, Real.log_one, mul_zero]; exact summable_zero

/-- Witness diffeomorphism multiplier tuple `q = (2, 2)` in dimension `2`. -/
def qEx : Fin 2 → ℂ := fun _ ↦ 2

theorem isBrunoDiff_qEx : IsBrunoDiff qEx := by
  rw [isBrunoDiff_def, isNonResonantDiff_iff]
  refine ⟨⟨fun _ ↦ by simp [qEx], fun i m hm heq ↦ ?_⟩, ?_⟩
  · rw [show (∏ j : Fin 2, qEx j ^ m j) = (2 : ℂ) ^ m.degree by
      simp [qEx, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum],
      show qEx i = (2 : ℂ) from rfl] at heq
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heq
    simp only [norm_pow, Complex.norm_ofNat] at hnorm
    linarith [(show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num) ▸
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm]
  · let δ : ℝ := min 1 (Real.log 2 / (2 * Real.pi))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hlog2 (by positivity))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hlift : ∀ j : Fin 2,
        logLift qEx j = -(((Real.log 2 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := fun j ↦ by
      rw [logLift_def, show qEx j = ((2 : ℝ) : ℂ) from by simp [qEx],
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have hω_ge : ∀ k : ℕ, δ ≤ omegaDiff qEx (k + 1) := fun k ↦ by
      rw [omegaDiff_def, omegaDiffViaLam_def]; split_ifs with hne
      · refine le_min hδ1 ((Finset.le_inf'_iff hne _).mpr fun p hp ↦ ?_)
        have h2 : 2 ≤ p.2.degree := (mem_smallDivisorFinset_iff.mp hp).1
        have hz : (∑ r : Fin 2, (p.2 r : ℂ) * logLift qEx r) - logLift qEx p.1 =
            -((((p.2.degree - 1 : ℕ) * (Real.log 2 / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) := by
          simp_rw [hlift, ← Finset.sum_mul]
          rw [show (∑ r : Fin 2, (p.2 r : ℂ)) = (p.2.degree : ℂ) by
            rw [Finsupp.degree_eq_sum, Nat.cast_sum]]
          push_cast [Nat.cast_sub (by omega : 1 ≤ p.2.degree)]; ring
        rw [hz, distInt_eq_norm_of_abs_re_le_half (by
              simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_zero]; norm_num),
          norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact (min_le_right _ _).trans (by
          simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ((p.2.degree - 1 : ℕ) : ℝ) by
            exact_mod_cast (by omega : 1 ≤ p.2.degree - 1)) (div_nonneg hlog2.le (by positivity)))
      · exact hδ1
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sub_nonneg.mpr (by gcongr; linarith))
        (Real.log_nonneg ((one_le_div (hδ0.trans_le (hω_ge k))).mpr (omegaDiff_le_one qEx _))))
      (fun k ↦ ?_) (brunoGamma_summable.mul_left (Real.log (1 / δ) / Real.log 3))
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hstep : Real.log (1 / omegaDiff qEx (k + 1)) ≤
        (Real.log (1 / δ) / Real.log 3) * Real.log (k + 3 : ℝ) :=
      (Real.log_le_log (one_div_pos.mpr (hδ0.trans_le (hω_ge k)))
        (one_div_le_one_div_of_le hδ0 (hω_ge k))).trans (by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          (Real.log_nonneg ((one_le_div hδ0).mpr hδ1)))
    exact (mul_le_mul_of_nonneg_left hstep
      (sub_nonneg.mpr (by gcongr; linarith))).trans_eq (by ring)

/-- Joint non-vacuity witness instantiating the standing hypotheses and conclusions of
`thm_holomorphic_diff`, `thm_holomorphic_vf`, `thm_bounds_diff`, and `thm_bounds_vf` simultaneously
on the non-degenerate `ν = 2` system `(aEx, qEx, lamEx, b = 1)`. -/
theorem joint_nonvacuity_witness :
    aEx 0 ≠ 0 ∧ IsBrunoDiff qEx ∧ IsBrunoVF lamEx ∧ (∀ i : Fin 2, IsConvergentOn (aEx i) 1) ∧
      (∃ r > 0, (∀ i : Fin 2, IsConvergentOn (formalLinearDiff aEx qEx i) r) ∧
        ∃ b > 0, (∀ i : Fin 2, IsConvergentOn (aEx i) b) ∧
          ∃ r' > 0, r' ≤ r ∧
            (∀ z ∈ polydisc 2 r',
              (fun i ↦ evalSeries (formalLinearDiff aEx qEx i) z) ∈ polydisc 2 b) ∧
            ∀ z ∈ polydisc 2 r', ∀ i : Fin 2,
              qEx i * (evalSeries (formalLinearDiff aEx qEx i) z +
                evalSeries (aEx i) (fun j ↦ evalSeries (formalLinearDiff aEx qEx j) z)) =
              evalSeries (formalLinearDiff aEx qEx i) (fun j ↦ qEx j * z j)) ∧
      (∃ r > 0, (∀ i : Fin 2, IsConvergentOn (formalLinearVF aEx lamEx i) r) ∧
        ∃ r' > 0, r' ≤ r ∧ ∀ z ∈ polydisc 2 r', ∀ i : Fin 2,
          (∑ j : Fin 2, lamEx j * z j *
            fderiv ℂ (fun w ↦ evalSeries (formalLinearVF aEx lamEx i) w) z (Pi.single j 1)) =
          lamEx i * evalSeries (formalLinearVF aEx lamEx i) z +
            evalSeries (aEx i) (fun j ↦ evalSeries (formalLinearVF aEx lamEx j) z)) ∧
      (∃ b' > 0, (∀ i : Fin 2, IsConvergentOn (formalLinearDiff aEx qEx i) b') ∧
        ∀ i : Fin 2,
          DifferentiableOn ℂ (evalSeries (formalLinearDiff aEx qEx i)) (polydisc 2 b')) ∧
      (∃ b' > 0, (∀ i : Fin 2, IsConvergentOn (formalLinearVF aEx lamEx i) b') ∧
        ∀ i : Fin 2,
          DifferentiableOn ℂ (evalSeries (formalLinearVF aEx lamEx i)) (polydisc 2 b')) := by
  have hdiff : ∀ i : Fin 2, DifferentiableOn ℂ (aExFun i) (polydisc 2 1) :=
    fun i ↦ (differentiable_aExFun i).differentiableOn
  have hconv : ∀ i : Fin 2, IsConvergentOn (aEx i) 1 :=
    fun i ↦ seriesOfFun_aExFun i ▸ isConvergentOn_seriesOfFun (hdiff i)
  have hbdd : BddAbove (⋃ i : Fin 2, (fun z ↦ ‖aExFun i z‖) '' polydisc 2 1) := by
    refine ⟨1, fun x hx ↦ ?_⟩
    rcases Set.mem_iUnion.mp hx with ⟨i, z, hz, rfl⟩
    rw [mem_polydisc_iff] at hz
    change ‖if i = 0 then z 0 * z 1 else z 0 ^ 2‖ ≤ 1
    split_ifs
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg (z 1)) (hz 0).le).trans (hz 1).le
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz 0).le
  have hb₁ := thm_bounds_diff (by decide) aEx aExFun one_pos hdiff hbdd
    seriesOfFun_aExFun isBrunoDiff_qEx
  have hb₂ := thm_bounds_vf (by decide) aEx aExFun one_pos hdiff hbdd
    seriesOfFun_aExFun isBrunoVF_lamEx
  dsimp only at hb₁ hb₂
  exact ⟨aEx_ne_zero, isBrunoDiff_qEx, isBrunoVF_lamEx, hconv,
    thm_holomorphic_diff aEx isBrunoDiff_qEx ⟨1, one_pos, hconv⟩,
    thm_holomorphic_vf aEx isBrunoVF_lamEx ⟨1, one_pos, hconv⟩,
    ⟨_, hb₁.1, hb₁.2.1, hb₁.2.2⟩, ⟨_, hb₂.1, hb₂.2.1, hb₂.2.2⟩⟩

end

end Papers.arxiv_2507_13216
