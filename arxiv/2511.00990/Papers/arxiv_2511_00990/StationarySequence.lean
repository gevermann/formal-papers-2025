module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Filtering of periodically correlated processes", arXiv:2511.00990,
   https://arxiv.org/abs/2511.00990. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00990.Defs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stationary Sequence Representation of Periodically Correlated Processes

Formalization of Section 2 and the continuous-to-discrete interval reduction in Section 3 of
Iryna Dubovets'ka and Mykhailo Moklyachuk, *Filtering of periodically correlated processes*
(`arXiv:2511.00990`):

- **Correlation stationarity** (`sliceCorr_stationary`): shift invariance
  `B_ζ(l + m, j + m) = B_ζ(l, j) = B_ζ(l - j, 0)` of the slice correlation function.
- **Fourier basis & component properties** (`freqEnum_bijective`, `periodBasis_orthonormal`,
  `pcComponent_integral_zero`): bijectivity of the signed frequency enumeration `freqEnum`,
  orthonormality of `periodBasis` on `[0, T)`, and vanishing expectation `E[ζ_{kj}] = 0`.
- **Spectral density trace identity** (`spectralDensity_trace_eq`): equality between the trace of
  `R(0)` and the integrated trace of the spectral density `f(λ)` on `[-π, π]`.
- **Continuous-to-discrete interval reduction & index-shift analysis**
  (`continuous_to_discrete_interval`, `continuous_interval_fourier_shift`,
  `continuous_index_shift_counterexample`): change of variables on `[jT, (j + 1)T]`,
  time-reversal Fourier pairing `periodBasis T k (T - u) = starRingEnd ℂ (periodBasis T k u)`
  yielding slice index `-j - 1` rather than `-j`, and an explicit counterexample to the
  unshifted pairing.
- **Regularity, singularity & non-vacuity producers** (`pastSubspace_mono`,
  `mem_pastSubspace_of_isSingularSeq`, `isPeriodicallyCorrelated_harmonic`,
  `hasSpectralDensity_diagWhiteNoise`, `isRegularSeq_fourierBasis_witness`): basic subspace
  properties for Definition 2 and canonical harmonic, white-noise, and Fourier
  basis producers.

## Source correspondence

- Section 2, lines 115–123: `sliceCorr_add`, `sliceCorr_sub_zero`, `sliceCorr_stationary`
- Section 2, line 127: `freqEnumInv`, `freqEnum_bijective`, `periodBasis_orthonormal`
- Section 2, line 139: `pcComponent_integral_zero`
- Section 2, line 158: `spectralDensity_trace_eq`
- Section 3, lines 169–177: `continuous_to_discrete_interval`, `periodBasis_reflection`,
  `continuous_interval_fourier_shift`, `continuous_index_shift_counterexample`
- Section 3, lines 183–188: `pastSubspace_mono`,
  `mem_pastSubspace_of_isSingularSeq`

## Formalization notes

- Section 3 (`New-Dubov-Appl_Stat-ArXiv-2025.tex`, lines 169–177): on `u ∈ (0, T)`,
  `-u - jT = (T - u) + (-j - 1)T` pairs `a_j(u)` with `ζ_{-j-1}(T - u)` rather than
  `ζ_{-j}(T - u)` (`continuous_interval_fourier_shift` and
  `continuous_index_shift_counterexample`; see `Papers/arxiv_2511_00990/README.md`).
-/

@[expose] public section

open scoped ComplexConjugate
open MeasureTheory

namespace Papers.arxiv_2511_00990

/-! ### 1. Correlation Stationarity of Period Slices (Section 2) -/

private lemma periodic_corr_int_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℝ → MeasureTheory.Lp ℂ 2 P} {T : ℝ}
    (hPC : IsPeriodicallyCorrelated P ζ T) (t v : ℝ) (m : ℤ) :
    inner ℂ (ζ v) (ζ (t + v)) =
      inner ℂ (ζ (v + (m : ℝ) * T)) (ζ (t + v + (m : ℝ) * T)) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hstep := hPC.periodic_corr t (v + ((m : ℤ) : ℝ) * T)
    have h0 : t + v + ((m : ℤ) : ℝ) * T = t + (v + ((m : ℤ) : ℝ) * T) := by ring
    have h1 : v + ((m : ℤ) : ℝ) * T + T = v + (((m : ℤ) + 1 : ℤ) : ℝ) * T := by
      push_cast
      ring
    have h2 : t + (v + ((m : ℤ) : ℝ) * T) + T =
        t + v + (((m : ℤ) + 1 : ℤ) : ℝ) * T := by
      push_cast
      ring
    rw [ih, h0, hstep, h1, h2]
  | pred m ih =>
    have hstep := hPC.periodic_corr t (v + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T)
    have h0 : t + v + ((-(m : ℤ) : ℤ) : ℝ) * T =
        t + (v + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T) + T := by
      push_cast
      ring
    have h1 : v + ((-(m : ℤ) : ℤ) : ℝ) * T =
        v + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T + T := by
      push_cast
      ring
    have h2 : t + (v + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T) =
        t + v + ((-(m : ℤ) - 1 : ℤ) : ℝ) * T := by ring
    rw [ih, h0, h1, ← hstep, h2]

private lemma inner_periodSlice_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℝ → MeasureTheory.Lp ℂ 2 P} {T : ℝ}
    (hPC : IsPeriodicallyCorrelated P ζ T) (l j m : ℤ) (u : ℝ) :
    inner ℂ (periodSlice ζ T (j + m) u) (periodSlice ζ T (l + m) u) =
      inner ℂ (periodSlice ζ T j u) (periodSlice ζ T l u) := by
  simp only [periodSlice_apply]
  have h := periodic_corr_int_shift hPC (((l - j : ℤ) : ℝ) * T) (u + (j : ℝ) * T) m
  have h1 : u + (j : ℝ) * T + (m : ℝ) * T = u + ((j + m : ℤ) : ℝ) * T := by
    push_cast
    ring
  have h2 : ((l - j : ℤ) : ℝ) * T + (u + (j : ℝ) * T) = u + (l : ℝ) * T := by
    push_cast
    ring
  have h3 : ((l - j : ℤ) : ℝ) * T + (u + (j : ℝ) * T) + (m : ℝ) * T =
      u + ((l + m : ℤ) : ℝ) * T := by
    push_cast
    ring
  rw [h1, h3, h2] at h
  exact h.symm

/-- Shift invariance `B_ζ(l + m, j + m) = B_ζ(l, j)` of the slice correlation function. -/
theorem sliceCorr_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℝ → MeasureTheory.Lp ℂ 2 P} {T : ℝ}
    (hPC : IsPeriodicallyCorrelated P ζ T) (l j m : ℤ) :
    sliceCorr ζ T (l + m) (j + m) = sliceCorr ζ T l j := by
  simp only [sliceCorr_def, inner_periodSlice_shift hPC l j m]

/-- Reduction `B_ζ(l, j) = B_ζ(l - j, 0)` of the slice correlation function to a single lag. -/
theorem sliceCorr_sub_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℝ → MeasureTheory.Lp ℂ 2 P} {T : ℝ}
    (hPC : IsPeriodicallyCorrelated P ζ T) (l j : ℤ) :
    sliceCorr ζ T l j = sliceCorr ζ T (l - j) 0 := by
  simpa using sliceCorr_add hPC (l - j) 0 j

/-- Stationarity of the `L₂([0, T); H)`-valued slice sequence:
`B_ζ(l + m, j + m) = B_ζ(l, j) = B_ζ(l - j, 0)` (Section 2, lines 115–123). -/
theorem sliceCorr_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℝ → MeasureTheory.Lp ℂ 2 P} {T : ℝ}
    (hPC : IsPeriodicallyCorrelated P ζ T) (l j m : ℤ) :
    sliceCorr ζ T (l + m) (j + m) = sliceCorr ζ T l j ∧
      sliceCorr ζ T l j = sliceCorr ζ T (l - j) 0 :=
  ⟨sliceCorr_add hPC l j m, sliceCorr_sub_zero hPC l j⟩

/-! ### 2. Signed Frequency Enumeration and Orthonormal Fourier Basis (Section 2) -/

/-- Explicit inverse `ℤ → ℕ` of the signed frequency enumeration `freqEnum`, mapping
`0, 1, -1, 2, -2, ...` back to `0, 1, 2, 3, 4, ...`. -/
def freqEnumInv (z : ℤ) : ℕ :=
  if 0 < z then 2 * z.natAbs - 1 else 2 * z.natAbs

lemma freqEnumInv_def (z : ℤ) :
    freqEnumInv z = if 0 < z then 2 * z.natAbs - 1 else 2 * z.natAbs := rfl

private lemma freqEnum_two_mul (m : ℕ) : freqEnum (2 * m) = -(m : ℤ) := by
  rw [freqEnum_def]
  have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hpow, hdiv]
  ring

private lemma freqEnum_two_mul_add_one (m : ℕ) : freqEnum (2 * m + 1) = (m + 1 : ℤ) := by
  rw [freqEnum_def]
  have hpow : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
    have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [this, pow_mul]
    norm_num
  have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hpow, hdiv]
  push_cast
  ring

/-- Left inverse identity `freqEnumInv (freqEnum k) = k`. -/
@[simp]
theorem freqEnumInv_freqEnum (k : ℕ) : freqEnumInv (freqEnum k) = k := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have h2 : m + m = 2 * m := by omega
    rw [h2, freqEnum_two_mul, freqEnumInv_def]
    have hneg : ¬ (0 < -(m : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h)), Int.natAbs_neg, Int.natAbs_natCast]
  · subst hm
    rw [freqEnum_two_mul_add_one, freqEnumInv_def]
    have hpos : (0 : ℤ) < (m + 1 : ℤ) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos))]
    have habs : ((m + 1 : ℤ)).natAbs = m + 1 := by omega
    rw [habs]
    omega

/-- Right inverse identity `freqEnum (freqEnumInv z) = z`. -/
@[simp]
theorem freqEnum_freqEnumInv (z : ℤ) : freqEnum (freqEnumInv z) = z := by
  rw [freqEnumInv_def]
  split_ifs with hz
  · have hpos : 1 ≤ z.natAbs := by omega
    have hsub : 2 * z.natAbs - 1 = 2 * (z.natAbs - 1) + 1 := by omega
    rw [hsub, freqEnum_two_mul_add_one]
    omega
  · rw [freqEnum_two_mul]
    omega

/-- Bijectivity of `freqEnum : ℕ → ℤ` (Section 2, line 127). -/
theorem freqEnum_bijective : Function.Bijective freqEnum :=
  Function.bijective_iff_has_inverse.mpr ⟨freqEnumInv, freqEnumInv_freqEnum, freqEnum_freqEnumInv⟩

private lemma periodBasis_mul_conj {T : ℝ} (hT : 0 < T) (k j : ℕ) (u : ℝ) :
    periodBasis T k u * starRingEnd ℂ (periodBasis T j u) =
      (T : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((freqEnum k - freqEnum j : ℤ) : ℂ) *
          (u : ℂ) / (T : ℂ)) := by
  simp only [periodBasis_apply, map_mul, ← Complex.exp_conj]
  have hsqrt : starRingEnd ℂ (Real.sqrt T : ℂ)⁻¹ = (Real.sqrt T : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hsqrt_mul : (Real.sqrt T : ℂ)⁻¹ * (Real.sqrt T : ℂ)⁻¹ = (T : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hT.le]
  have hexp_conj :
      starRingEnd ℂ (2 * Real.pi * Complex.I * (freqEnum j : ℂ) * (u : ℂ) / (T : ℂ)) =
        -(2 * Real.pi * Complex.I * (freqEnum j : ℂ) * (u : ℂ) / (T : ℂ)) := by
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_intCast, map_ofNat]
    ring
  rw [hsqrt, hexp_conj]
  calc
    (Real.sqrt T : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (freqEnum k : ℂ) * (u : ℂ) / (T : ℂ)) *
        ((Real.sqrt T : ℂ)⁻¹ *
          Complex.exp (-(2 * Real.pi * Complex.I * (freqEnum j : ℂ) * (u : ℂ) / (T : ℂ))))
      = ((Real.sqrt T : ℂ)⁻¹ * (Real.sqrt T : ℂ)⁻¹) *
          (Complex.exp (2 * Real.pi * Complex.I * (freqEnum k : ℂ) * (u : ℂ) / (T : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (freqEnum j : ℂ) * (u : ℂ) / (T : ℂ)))) := by
        ring
    _ = (T : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((freqEnum k - freqEnum j : ℤ) : ℂ) *
            (u : ℂ) / (T : ℂ)) := by
        rw [hsqrt_mul, ← Complex.exp_add]
        congr 2
        push_cast
        ring

/-- Orthonormality of the Fourier basis `{ẽ_k}_{k ≥ 0}` in `L₂([0, T); ℂ)` for `0 < T`
(Section 2, line 127). -/
theorem periodBasis_orthonormal {T : ℝ} (hT : 0 < T) (k j : ℕ) :
    ∫ u in (0 : ℝ)..T, periodBasis T k u * starRingEnd ℂ (periodBasis T j u) =
      if k = j then 1 else 0 := by
  simp_rw [periodBasis_mul_conj hT k j]
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  by_cases hkj : k = j
  · subst hkj
    simp [hT_ne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkj h))]
    have hdiff_ne : freqEnum k - freqEnum j ≠ 0 :=
      sub_ne_zero.mpr (freqEnum_bijective.injective.ne hkj)
    set c : ℂ :=
      2 * Real.pi * Complex.I * ((freqEnum k - freqEnum j : ℤ) : ℂ) / (T : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      refine div_ne_zero ?_ hT_ne
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hdiff_ne
    have hrew : ∀ u : ℝ,
        (T : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * ((freqEnum k - freqEnum j : ℤ) : ℂ) *
              (u : ℂ) / (T : ℂ)) =
          (T : ℂ)⁻¹ * Complex.exp (c * (u : ℂ)) := by
      intro u
      dsimp [c]
      ring_nf
    simp_rw [hrew]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ ↦ (T : ℂ)⁻¹ * c⁻¹ * Complex.exp (c * (x : ℂ)))
          ((T : ℂ)⁻¹ * Complex.exp (c * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      have h2 := (Complex.hasDerivAt_exp (c * (u : ℂ))).comp u h1
      have h3 := h2.const_mul ((T : ℂ)⁻¹ * c⁻¹)
      have hval : ((T : ℂ)⁻¹ * c⁻¹) * (Complex.exp (c * (u : ℂ)) * c) =
          (T : ℂ)⁻¹ * Complex.exp (c * (u : ℂ)) := by
        field_simp [hc_ne]
      simpa [Function.comp_def, hval] using h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 T)]
    have hcT : c * (T : ℂ) =
        ((freqEnum k - freqEnum j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]
      field_simp [hT_ne]
    rw [hcT, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-! ### 3. Zero Mean of Fourier Slice Components & Spectral Density Trace (Section 2) -/

/-- Every Fourier component `ζ_{kj}` of a zero-mean periodically correlated process has zero
expectation `E[ζ_{kj}] = 0` (Section 2, line 139). -/
theorem pcComponent_integral_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ζ : ℝ → MeasureTheory.Lp ℂ 2 P} {T : ℝ}
    (hPC : IsPeriodicallyCorrelated P ζ T) (k : ℕ) (j : ℤ)
    (h_int : Integrable
      (Function.uncurry fun v ω ↦ (periodSlice ζ T j v ω) * starRingEnd ℂ (periodBasis T k v))
      ((volume.restrict (Set.uIoc 0 T)).prod P)) :
    ∫ ω, pcComponent ζ T k j ω ∂P = 0 := by
  simp_rw [pcComponent_apply]
  rw [← MeasureTheory.intervalIntegral_integral_swap h_int]
  have h_inner : ∀ v : ℝ,
      ∫ ω, (periodSlice ζ T j v ω) * starRingEnd ℂ (periodBasis T k v) ∂P = 0 := by
    intro v
    rw [integral_mul_const]
    simp only [periodSlice_apply, hPC.zero_mean (v + (j : ℝ) * T), zero_mul]
  simp_rw [h_inner]
  exact intervalIntegral.integral_zero

/-- Trace identity `(2π)^{-1} ∑_{k=0}^∞ ∫_{-π}^{π} ⟨f(λ) e_k, e_k⟩ dλ = P_ζ` relating the
spectral density `f` to `∑_{k=0}^∞ ⟨R(0) e_k, e_k⟩ = P_ζ` (Section 2, line 158). -/
theorem spectralDensity_trace_eq {R : ℤ → (SeqL2 →L[ℂ] SeqL2)}
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} (hf : HasSpectralDensity R f) {P_ζ : ℝ}
    (hR0 : ∑' k : ℕ, (inner ℂ (seqBasis k) (R 0 (seqBasis k))).re = P_ζ) :
    ∑' k : ℕ, ((2 * Real.pi)⁻¹) *
      ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (f lam (seqBasis k))).re = P_ζ := by
  rw [← hR0]
  refine tsum_congr fun k ↦ ?_
  have h0 := hf.fourier_repr 0 k k
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h0
  have hre : (inner ℂ (seqBasis k) (R 0 (seqBasis k))).re =
      ((2 * Real.pi)⁻¹) *
        (∫ lam in (-Real.pi)..Real.pi, inner ℂ (seqBasis k) (f lam (seqBasis k))).re := by
    rw [h0]
    have hcast : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.re_ofReal_mul]
  rw [hre]
  congr 1
  change ∫ lam in (-Real.pi)..Real.pi,
      Complex.reCLM (inner ℂ (seqBasis k) (f lam (seqBasis k))) =
    Complex.reCLM (∫ lam in (-Real.pi)..Real.pi, inner ℂ (seqBasis k) (f lam (seqBasis k)))
  exact ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (hf.integrable_entry k k)

/-! ### 4. Continuous-to-Discrete Interval Reduction & Index-Shift Analysis (Section 3) -/

/-- Change of variables `t = u + jT` reducing an integral over `[jT, (j + 1)T]` to `[0, T]`
(Section 3, lines 169–170). -/
theorem continuous_to_discrete_interval (a x : ℝ → ℂ) (T : ℝ) (j : ℤ) :
    ∫ t in ((j : ℝ) * T)..(((j : ℝ) + 1) * T), a t * x (-t) =
      ∫ u in (0 : ℝ)..T, a (u + (j : ℝ) * T) * x (-u - (j : ℝ) * T) := by
  have h := intervalIntegral.integral_comp_add_right
    (fun t : ℝ ↦ a t * x (-t)) ((j : ℝ) * T) (a := 0) (b := T)
  have hb1 : (0 : ℝ) + (j : ℝ) * T = (j : ℝ) * T := zero_add _
  have hb2 : T + (j : ℝ) * T = ((j : ℝ) + 1) * T := by ring
  rw [hb1, hb2] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  ring_nf

/-- Reflection identity `ẽ_k(T - u) = conj(ẽ_k(u))` for the Fourier basis on `[0, T)`. -/
theorem periodBasis_reflection {T : ℝ} (hT : T ≠ 0) (k : ℕ) (u : ℝ) :
    periodBasis T k (T - u) = starRingEnd ℂ (periodBasis T k u) := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  simp only [periodBasis_apply, map_mul, ← Complex.exp_conj]
  have hsqrt : starRingEnd ℂ (Real.sqrt T : ℂ)⁻¹ = (Real.sqrt T : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hexp_conj :
      starRingEnd ℂ (2 * Real.pi * Complex.I * (freqEnum k : ℂ) * (u : ℂ) / (T : ℂ)) =
        -(2 * Real.pi * Complex.I * (freqEnum k : ℂ) * (u : ℂ) / (T : ℂ)) := by
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_intCast, map_ofNat]
    ring
  rw [hsqrt, hexp_conj]
  congr 1
  have hsplit :
      2 * Real.pi * Complex.I * (freqEnum k : ℂ) * ((T - u : ℝ) : ℂ) / (T : ℂ) =
        ((freqEnum k : ℂ) * (2 * Real.pi * Complex.I)) +
          (-(2 * Real.pi * Complex.I * (freqEnum k : ℂ) * (u : ℂ) / (T : ℂ))) := by
    push_cast
    field_simp [hTc]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Algebraic decomposition `-u - jT = (T - u) + (-j - 1)T` mapping `u ∈ (0, T)` into the
`(-j - 1)`-th period slice `[(-j - 1)T, -jT)`. -/
theorem neg_sub_mul_period (u T : ℝ) (j : ℤ) :
    -u - (j : ℝ) * T = (T - u) + ((-j - 1 : ℤ) : ℝ) * T := by
  push_cast
  ring

/-- Slice-level reflection identity `ζ(-u - jT) = ζ_{-j-1}(T - u)`. -/
theorem periodSlice_neg_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℝ → MeasureTheory.Lp ℂ 2 P) (T : ℝ) (j : ℤ) (u : ℝ) :
    ζ (-u - (j : ℝ) * T) = periodSlice ζ T (-j - 1) (T - u) := by
  rw [periodSlice_apply, neg_sub_mul_period]

/-- On `[0, T)`, the Fourier coefficient of `u ↦ periodBasis T k (T - u)` against
`periodBasis T n u` is `if k = n then 1 else 0` (because
`periodBasis T k (T - u) = starRingEnd ℂ (periodBasis T k u)`), pairing `a_j(u)` with
`ζ_{-j-1}(T - u)` at slice index `-j - 1` rather than `-j` (Section 3, lines 169–177). -/
theorem continuous_interval_fourier_shift {T : ℝ} (hT : 0 < T) (k n : ℕ) :
    ∫ u in (0 : ℝ)..T, periodBasis T k (T - u) * periodBasis T n u =
      if k = n then 1 else 0 := by
  have hrew : ∀ u : ℝ,
      periodBasis T k (T - u) * periodBasis T n u =
        periodBasis T n u * starRingEnd ℂ (periodBasis T k u) := by
    intro u
    rw [periodBasis_reflection hT.ne' k u, mul_comm]
  simp_rw [hrew]
  rw [periodBasis_orthonormal hT n k]
  by_cases hkn : k = n
  · simp [hkn]
  · simp [hkn, Ne.symm hkn]

private lemma ae_eq_iff_eq_bool {α : Type*} {f g : Bool → α} :
    f =ᵐ[(2 : ENNReal)⁻¹ • (Measure.count : Measure Bool)] g ↔ f = g := by
  constructor
  · intro h
    funext b
    by_contra hne
    have hsub : ({b} : Set Bool) ⊆ {x : Bool | ¬ f x = g x} := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hne
    have hzero : ((2 : ENNReal)⁻¹ • (Measure.count : Measure Bool)) {b} = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (le_of_eq (ae_iff.mp h)))
    have hpos : ((2 : ENNReal)⁻¹ • (Measure.count : Measure Bool)) {b} ≠ 0 := by
      simp [smul_apply]
    exact hpos hzero
  · rintro rfl
    rfl

private lemma isProbabilityMeasure_boolUniform :
    IsProbabilityMeasure ((2 : ENNReal)⁻¹ • (Measure.count : Measure Bool)) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.count_univ]
  simp [ENat.card_eq_coe_fintype_card, ENNReal.inv_mul_cancel]

private lemma integral_exp_pi_I :
    ∫ v in (0 : ℝ)..1, Complex.exp (Real.pi * Complex.I * (v : ℂ)) =
      2 * Complex.I / (Real.pi : ℂ) := by
  set c : ℂ := (Real.pi : ℂ) * Complex.I
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : c ≠ 0 := mul_ne_zero hpi Complex.I_ne_zero
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ c⁻¹ * Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (v : ℂ))) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul c
    have h2 := ((Complex.hasDerivAt_exp (c * (v : ℂ))).comp v h1).const_mul c⁻¹
    have hval : c⁻¹ * (Complex.exp (c * (v : ℂ)) * c) = Complex.exp (c * (v : ℂ)) := by
      field_simp [hc]
    exact h2.congr_deriv hval
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, c,
    Complex.exp_pi_mul_I]
  field_simp [hpi, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma integral_exp_neg_pi_I :
    ∫ t in (0 : ℝ)..1, Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) =
      -(2 * Complex.I / (Real.pi : ℂ)) := by
  set c : ℂ := -((Real.pi : ℂ) * Complex.I)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hpi Complex.I_ne_zero)
  have hrew : ∀ t : ℝ,
      Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) = Complex.exp (c * (t : ℂ)) := by
    intro t
    dsimp [c]
    ring_nf
  simp_rw [hrew]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ c⁻¹ * Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 := ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1).const_mul c⁻¹
    have hval : c⁻¹ * (Complex.exp (c * (t : ℂ)) * c) = Complex.exp (c * (t : ℂ)) := by
      field_simp [hc]
    exact h2.congr_deriv hval
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, c,
    Complex.exp_neg_pi_mul_I]
  field_simp [hpi, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Counterexample satisfying all hypotheses of Definition 1 (`IsPeriodicallyCorrelated P ζ 1`) on
the uniform probability space `Bool`: for `ξ(true) = 1`, `ξ(false) = -1`, `ζ(t) = exp(iπt) • ξ`,
and `a = 𝟙_{[0, 1)}`, every `k ≠ 0` Fourier coefficient of `a` vanishes, yet
`∫_0^1 a(t) ζ(-t) dt = -(2i/π) • ξ ≠ (2i/π) • ξ = ⟨a, ẽ_0⟩ ζ_{0,0}`, while the shifted
slice gives `⟨a, ẽ_0⟩ ζ_{0,-1} = ∫_0^1 a(t) ζ(-t) dt` (Section 3, lines 169–177). -/
theorem continuous_index_shift_counterexample :
    let P : Measure Bool := (2 : ENNReal)⁻¹ • Measure.count
    let a : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
    IsProbabilityMeasure P ∧
    ∃ (ξ : MeasureTheory.Lp ℂ 2 P),
      let ζ : ℝ → MeasureTheory.Lp ℂ 2 P :=
        fun t ↦ Complex.exp (Real.pi * Complex.I * (t : ℂ)) • ξ
      (∫ ω, ξ ω ∂P = 0) ∧
      ‖ξ‖ = 1 ∧
      ξ ≠ 0 ∧
      IsPeriodicallyCorrelated P ζ 1 ∧
      (∀ k : ℕ, k ≠ 0 →
        ∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 k v) = 0) ∧
      (∫ t in (0 : ℝ)..1, a t • ζ (-t)) = (-(2 * Complex.I / (Real.pi : ℂ))) • ξ ∧
      (∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 0 v)) • pcComponent ζ 1 0 0 =
        (2 * Complex.I / (Real.pi : ℂ)) • (ξ : Bool → ℂ) ∧
      ((∫ t in (0 : ℝ)..1, a t • ζ (-t) : MeasureTheory.Lp ℂ 2 P) : Bool → ℂ) ≠
        (∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 0 v)) • pcComponent ζ 1 0 0 ∧
      (∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 0 v)) • pcComponent ζ 1 0 (-1) =
        ((∫ t in (0 : ℝ)..1, a t • ζ (-t) : MeasureTheory.Lp ℂ 2 P) : Bool → ℂ) := by
  intro P a
  have hProb : IsProbabilityMeasure P := isProbabilityMeasure_boolUniform
  let f : Bool → ℂ := fun b ↦ if b then (1 : ℂ) else (-1 : ℂ)
  have hf_lp : MemLp f 2 P := MemLp.of_discrete
  let ξ : MeasureTheory.Lp ℂ 2 P := hf_lp.toLp f
  have hξ_coe : (ξ : Bool → ℂ) = f := ae_eq_iff_eq_bool.mp (MemLp.coeFn_toLp hf_lp)
  have hξ_mean : ∫ ω, ξ ω ∂P = 0 := by
    rw [hξ_coe, integral_smul_measure, integral_count]
    simp [f]
  have hξ_norm : ‖ξ‖ = 1 := by
    have hinner : inner ℂ ξ ξ = (1 : ℂ) := by
      rw [MeasureTheory.L2.inner_def, hξ_coe, integral_smul_measure, integral_count]
      simp [f, ENNReal.toReal_inv]
      norm_num
    have hsq_re : ‖ξ‖ ^ 2 = 1 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ
      rw [hinner] at h
      have h1 : (1 : ℂ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        simpa [RCLike.ofReal_eq_complex_ofReal] using h
      exact (Complex.ofReal_inj.mp h1).symm
    nlinarith [norm_nonneg ξ]
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    simp [h0] at hξ_norm
  let ζ : ℝ → MeasureTheory.Lp ℂ 2 P :=
    fun t ↦ Complex.exp (Real.pi * Complex.I * (t : ℂ)) • ξ
  have hζ_shift : ∀ s : ℝ, ζ (s + 1) = -(ζ s) := by
    intro s
    dsimp [ζ]
    have hexp : Complex.exp (Real.pi * Complex.I * ((s + 1 : ℝ) : ℂ)) =
        -Complex.exp (Real.pi * Complex.I * (s : ℂ)) := by
      have hsplit : Real.pi * Complex.I * ((s + 1 : ℝ) : ℂ) =
          Real.pi * Complex.I * (s : ℂ) + Real.pi * Complex.I := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hexp, neg_smul]
  have hPC : IsPeriodicallyCorrelated P ζ 1 :=
    { period_pos := by norm_num
      mean_square_continuous := by
        have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Real.pi * Complex.I * (t : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        exact hcont.smul continuous_const
      zero_mean := fun t ↦ by
        have h_ae : (fun ω ↦ (ζ t) ω) =ᵐ[P]
            fun ω ↦ Complex.exp (Real.pi * Complex.I * (t : ℂ)) * ξ ω := by
          filter_upwards [MeasureTheory.Lp.coeFn_smul
            (Complex.exp (Real.pi * Complex.I * (t : ℂ))) ξ] with ω hω
          simpa [smul_eq_mul] using hω
        rw [integral_congr_ae h_ae, integral_const_mul, hξ_mean, mul_zero]
      periodic_corr := fun t u ↦ by
        rw [hζ_shift u, hζ_shift (t + u), inner_neg_left, inner_neg_right, neg_neg] }
  have hpb0 : ∀ v : ℝ, periodBasis 1 0 v = 1 := by
    intro v
    have hf0 : freqEnum 0 = 0 := by
      rw [freqEnum_def]
      norm_num
    simp [periodBasis_apply, hf0]
  have ha_ae : a =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun _ ↦ (1 : ℂ) := by
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    simp [a, Set.indicator_of_mem hv]
  have ha_basis : ∀ k : ℕ,
      ∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 k v) =
        if 0 = k then 1 else 0 := by
    intro k
    have h_eq : ∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 k v) =
        ∫ v in (0 : ℝ)..1, periodBasis 1 0 v * starRingEnd ℂ (periodBasis 1 k v) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine integral_congr_ae ?_
      filter_upwards [ha_ae] with v hv
      rw [hv, hpb0 v]
    rw [h_eq, periodBasis_orthonormal (by norm_num : (0 : ℝ) < 1) 0 k]
  have ha_zero : ∀ k : ℕ, k ≠ 0 →
      ∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 k v) = 0 := by
    intro k hk
    rw [ha_basis k]
    simp [Ne.symm hk]
  have ha_0 : ∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 0 v) = 1 := by
    simpa using ha_basis 0
  have h_lhs : (∫ t in (0 : ℝ)..1, a t • ζ (-t)) = (-(2 * Complex.I / (Real.pi : ℂ))) • ξ := by
    have h_eq : ∫ t in (0 : ℝ)..1, a t • ζ (-t) =
        ∫ t in (0 : ℝ)..1, Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) • ξ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine integral_congr_ae ?_
      filter_upwards [ha_ae] with t ht
      rw [ht, one_smul]
      dsimp [ζ]
      push_cast
      ring_nf
    rw [h_eq, intervalIntegral.integral_smul_const, integral_exp_neg_pi_I]
  have h_smul_coe :
      ∀ (c : ℂ), ((c • ξ : MeasureTheory.Lp ℂ 2 P) : Bool → ℂ) = c • (ξ : Bool → ℂ) :=
    fun c ↦ ae_eq_iff_eq_bool.mp (MeasureTheory.Lp.coeFn_smul c ξ)
  have h_unshifted :
      (∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 0 v)) • pcComponent ζ 1 0 0 =
        (2 * Complex.I / (Real.pi : ℂ)) • (ξ : Bool → ℂ) := by
    rw [ha_0, one_smul]
    funext b
    rw [pcComponent_apply]
    have hfn : ∀ v : ℝ,
        (periodSlice ζ 1 0 v) b * starRingEnd ℂ (periodBasis 1 0 v) =
          Complex.exp (Real.pi * Complex.I * (v : ℂ)) * ξ b := by
      intro v
      simp only [periodSlice_apply, Int.cast_zero, add_zero, hpb0 v, map_one, mul_one]
      have hcoe := congrFun (h_smul_coe (Complex.exp (Real.pi * Complex.I * (v : ℂ)))) b
      simpa [ζ, Pi.smul_apply, smul_eq_mul] using hcoe
    simp_rw [hfn]
    rw [intervalIntegral.integral_mul_const, integral_exp_pi_I]
    rfl
  have h_ne :
      ((∫ t in (0 : ℝ)..1, a t • ζ (-t) : MeasureTheory.Lp ℂ 2 P) : Bool → ℂ) ≠
        (∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 0 v)) • pcComponent ζ 1 0 0 := by
    rw [h_lhs, h_unshifted, h_smul_coe]
    intro heq
    have htrue := congrFun heq true
    simp only [Pi.smul_apply, smul_eq_mul, hξ_coe, f, ↓reduceIte, mul_one] at htrue
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnz : (2 * Complex.I / (Real.pi : ℂ)) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hpi
    have h2z : 2 * (2 * Complex.I / (Real.pi : ℂ)) = 0 := by
      linear_combination -htrue
    exact (mul_ne_zero two_ne_zero hnz) h2z
  have h_shifted :
      (∫ v in (0 : ℝ)..1, a v * starRingEnd ℂ (periodBasis 1 0 v)) • pcComponent ζ 1 0 (-1) =
        ((∫ t in (0 : ℝ)..1, a t • ζ (-t) : MeasureTheory.Lp ℂ 2 P) : Bool → ℂ) := by
    rw [ha_0, one_smul, h_lhs, h_smul_coe]
    funext b
    rw [pcComponent_apply]
    have hfn : ∀ v : ℝ,
        (periodSlice ζ 1 (-1) v) b * starRingEnd ℂ (periodBasis 1 0 v) =
          -(Complex.exp (Real.pi * Complex.I * (v : ℂ)) * ξ b) := by
      intro v
      simp only [periodSlice_apply, Int.cast_neg, Int.cast_one, hpb0 v, map_one, mul_one]
      have harg : v + -1 = v - 1 := sub_eq_add_neg v 1
      have hper : ζ (v + -1) = -(ζ v) := by
        have h := hζ_shift (v - 1)
        have h1 : v - 1 + 1 = v := sub_add_cancel v 1
        rw [h1] at h
        rw [harg]
        exact (neg_eq_iff_eq_neg.mpr h).symm
      rw [hper]
      have hneg_coe : ((-(ζ v) : MeasureTheory.Lp ℂ 2 P) : Bool → ℂ) =
          (-Complex.exp (Real.pi * Complex.I * (v : ℂ))) • (ξ : Bool → ℂ) := by
        simpa [ζ, neg_smul] using h_smul_coe (-Complex.exp (Real.pi * Complex.I * (v : ℂ)))
      have hb := congrFun hneg_coe b
      simpa [Pi.smul_apply, smul_eq_mul] using hb
    simp_rw [hfn]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, integral_exp_pi_I]
    simp [Pi.smul_apply, smul_eq_mul]
  exact ⟨hProb, ξ, hξ_mean, hξ_norm, hξ_ne, hPC, ha_zero, h_lhs, h_unshifted, h_ne, h_shifted⟩

/-! ### 5. Regularity, Singularity, and Canonical Process Producers (`\label{def2}`, Section 2) -/

/-- Monotonicity `H_ζ(m) ≤ H_ζ(n)` for `m ≤ n`. -/
theorem pastSubspace_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) {m n : ℤ} (hmn : m ≤ n) :
    pastSubspace X m ≤ pastSubspace X n := by
  rw [pastSubspace_def, pastSubspace_def]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro x ⟨k, j, hjm, rfl⟩
  exact ⟨k, j, hjm.trans hmn, rfl⟩

/-- Every component `X k j` with `j ≤ n` lies in `pastSubspace X n`. -/
theorem mem_pastSubspace_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) (k : ℕ) {j n : ℤ} (hjn : j ≤ n) :
    X k j ∈ pastSubspace X n := by
  rw [pastSubspace_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, j, hjn, rfl⟩)

/-- For a singular sequence, every unknown component `X k m` already belongs to
every past observation subspace `pastSubspace X n` without error (Section 3, line 188). -/
theorem mem_pastSubspace_of_isSingularSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P} (hsing : IsSingularSeq X) (k : ℕ) (m n : ℤ) :
    X k m ∈ pastSubspace X n := by
  have htop : (⊤ : Submodule ℂ (MeasureTheory.Lp ℂ 2 P)) ≤ pastSubspace X n := by
    rw [← hsing]
    exact iInf_le (pastSubspace X) n
  exact htop Submodule.mem_top

/-- Any zero-mean `L₂(P)` random variable `ξ` modulated by `exp(2π i t / T)` defines a
periodically correlated stochastic process of period `T > 0`. -/
theorem isPeriodicallyCorrelated_harmonic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : MeasureTheory.Lp ℂ 2 P) (hξ : ∫ ω, ξ ω ∂P = 0) {T : ℝ} (hT : 0 < T) :
    IsPeriodicallyCorrelated P
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (T : ℂ)) • ξ) T where
  period_pos := hT
  mean_square_continuous := by
    have hcont :
        Continuous (fun t : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (T : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).div_const (T : ℂ))
    exact hcont.smul continuous_const
  zero_mean := fun t ↦ by
    have h_ae :
        (fun ω ↦ (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (T : ℂ)) • ξ) ω) =ᵐ[P]
          fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (T : ℂ)) * ξ ω := by
      filter_upwards [MeasureTheory.Lp.coeFn_smul
        (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (T : ℂ))) ξ] with ω hω
      simpa [smul_eq_mul] using hω
    rw [integral_congr_ae h_ae, integral_const_mul, hξ, mul_zero]
  periodic_corr := fun t u ↦ by
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hper : ∀ s : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * ((s + T : ℝ) : ℂ) / (T : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) / (T : ℂ)) := by
      intro s
      have hsplit :
          2 * Real.pi * Complex.I * ((s + T : ℝ) : ℂ) / (T : ℂ) =
            (2 * Real.pi * Complex.I * (s : ℂ) / (T : ℂ)) + (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hTc]
      rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hper u, hper (t + u)]

/-- Boundedness above of `(σ k)^2` when `∑ (σ k)^2` converges. -/
lemma bddAbove_range_sq_of_summable {σ : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ (σ k) ^ 2)) :
    BddAbove (Set.range fun k : ℕ ↦ (σ k) ^ 2) := by
  refine ⟨∑' k : ℕ, (σ k) ^ 2, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hsum.le_tsum k fun _ _ ↦ sq_nonneg _

/-- Any summable sequence of variances `σ k ^ 2` generates a valid constant (white-noise)
trace-class spectral density `diagSqOp σ hσ` (`Section 2`, lines 149–160). -/
theorem hasSpectralDensity_diagWhiteNoise (σ : ℕ → ℝ)
    (hsum : Summable (fun k : ℕ ↦ (σ k) ^ 2)) :
    HasSpectralDensity
      (fun j : ℤ ↦ if j = 0 then diagSqOp σ (bddAbove_range_sq_of_summable hsum) else 0)
      (fun _ : ℝ ↦ diagSqOp σ (bddAbove_range_sq_of_summable hsum)) := by
  set hbdd := bddAbove_range_sq_of_summable hsum
  refine
    { periodic := fun _ ↦ rfl
      integrable_entry := fun k n ↦ intervalIntegrable_const
      positive_semidefinite := fun lam x ↦ ?_
      fourier_repr := fun j k n ↦ ?_
      trace_summable := ?_ }
  · rw [lp.inner_eq_tsum]
    have hterm : (fun i : ℕ ↦ inner ℂ (x i) (diagSqOp σ hbdd x i)) =
        fun i : ℕ ↦ (((σ i) ^ 2 * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      ext i
      rw [diagSqOp_apply, RCLike.inner_apply]
      calc (((σ i) ^ 2 : ℝ) : ℂ) * x i * starRingEnd ℂ (x i)
          = (((σ i) ^ 2 : ℝ) : ℂ) * (x i * starRingEnd ℂ (x i)) := by ring
        _ = (((σ i) ^ 2 : ℝ) : ℂ) * ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = (((σ i) ^ 2 * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
            push_cast
            ring
    rw [hterm, ← Complex.ofReal_tsum]
    refine ⟨?_, Complex.ofReal_im _⟩
    simp only [Complex.ofReal_re]
    exact tsum_nonneg fun i ↦ by positivity
  · simp_rw [inner_seqBasis_diagSqOp]
    by_cases hkn : n = k
    · subst hkn
      simp only [↓reduceIte]
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, inner_seqBasis_diagSqOp, Int.cast_zero, mul_zero, zero_mul,
          Complex.exp_zero, one_mul, intervalIntegral.integral_const, Complex.real_smul]
        have hlen : ((Real.pi - -Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
          push_cast
          ring
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        rw [hlen, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
      · simp only [hj, ↓reduceIte, zero_apply, inner_zero_right]
        have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
            HasDerivAt
              (fun u : ℝ ↦ (Complex.I * (j : ℂ))⁻¹ *
                Complex.exp (Complex.I * (j : ℂ) * (u : ℂ)) * (((σ n) ^ 2 : ℝ) : ℂ))
              (Complex.exp (Complex.I * (j : ℂ) * (x : ℂ)) * (((σ n) ^ 2 : ℝ) : ℂ)) x := by
          intro x _
          have hc : Complex.I * (j : ℂ) ≠ 0 :=
            mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hj)
          have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (j : ℂ) * (u : ℂ))
              (Complex.I * (j : ℂ)) x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (j : ℂ))
          have h2 := ((Complex.hasDerivAt_exp _).comp x h1).const_mul (Complex.I * (j : ℂ))⁻¹
          have h3 := h2.mul_const (((σ n) ^ 2 : ℝ) : ℂ)
          have hval :
              (Complex.I * (j : ℂ))⁻¹ *
                  (Complex.exp (Complex.I * (j : ℂ) * (x : ℂ)) * (Complex.I * (j : ℂ))) *
                (((σ n) ^ 2 : ℝ) : ℂ) =
              Complex.exp (Complex.I * (j : ℂ) * (x : ℂ)) * (((σ n) ^ 2 : ℝ) : ℂ) := by
            field_simp [hc]
          exact h3.congr_deriv hval
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi)]
        have hper :
            Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ)) =
              Complex.exp (Complex.I * (j : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
          have hdiff :
              Complex.I * (j : ℂ) * (Real.pi : ℂ) =
                Complex.I * (j : ℂ) * ((-Real.pi : ℝ) : ℂ) +
                  (j : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            ring
          rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hper, sub_self, mul_zero]
    · by_cases hj : j = 0
      · simp [hj, hkn, seqBasis_apply]
      · simp [hj, hkn]
  · refine hsum.congr fun k ↦ ?_
    simp_rw [inner_seqBasis_diagSqOp]
    simp only [↓reduceIte, Complex.ofReal_re, intervalIntegral.integral_const, smul_eq_mul]
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hlen, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- The identically zero sequence is regular in `L₂(P)`. -/
theorem isRegularSeq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    IsRegularSeq (fun (_ : ℕ) (_ : ℤ) ↦ (0 : MeasureTheory.Lp ℂ 2 P)) := by
  rw [isRegularSeq_iff]
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (0 : ℤ)).trans ?_
  rw [pastSubspace_def]
  have hsub :
      {x : MeasureTheory.Lp ℂ 2 P | ∃ (k : ℕ) (j : ℤ), j ≤ (0 : ℤ) ∧ x = 0} ⊆ {0} := by
    rintro x ⟨_, _, _, rfl⟩
    exact Set.mem_singleton 0
  calc Submodule.topologicalClosure
        (Submodule.span ℂ
          {x : MeasureTheory.Lp ℂ 2 P | ∃ (k : ℕ) (j : ℤ), j ≤ (0 : ℤ) ∧ x = 0})
      ≤ Submodule.topologicalClosure (Submodule.span ℂ ({0} : Set (MeasureTheory.Lp ℂ 2 P))) :=
        Submodule.topologicalClosure_mono (Submodule.span_mono hsub)
    _ = ⊥ := by simp

/-- Non-degenerate (nonzero) witness for `IsRegularSeq` on the probability space
`(AddCircle (2 * π), haarAddCircle)`: the sequence placing the orthonormal Fourier basis
`fourierBasis j` in coordinate `k = 0` (and `0` for `k ≠ 0`) is regular with `X 0 0 ≠ 0`. -/
theorem isRegularSeq_fourierBasis_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P),
      IsRegularSeq X ∧ X 0 0 ≠ 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let P : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let X : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P :=
    fun k j ↦ if k = 0 then fourierBasis j else 0
  refine ⟨AddCircle (2 * Real.pi), inferInstance, P, inferInstance, X, ?_, ?_⟩
  · rw [isRegularSeq_iff]
    refine le_antisymm ?_ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    apply fourierBasis.repr.injective
    rw [map_zero]
    ext m
    rw [HilbertBasis.repr_apply_apply]
    simp only [lp.coeFn_zero, Pi.zero_apply]
    have hfm : f ∈ pastSubspace X (m - 1) := (Submodule.mem_iInf _).mp hf (m - 1)
    let L : MeasureTheory.Lp ℂ 2 P →L[ℂ] ℂ := innerSL ℂ (fourierBasis m)
    have hle : pastSubspace X (m - 1) ≤ LinearMap.ker L.toLinearMap := by
      rw [pastSubspace_def]
      refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
      rw [Submodule.span_le]
      rintro x ⟨k, j, hjm, rfl⟩
      change inner ℂ (fourierBasis m) (X k j) = 0
      dsimp [X]
      split_ifs with hk
      · exact fourierBasis.orthonormal.inner_eq_zero (by omega)
      · exact inner_zero_right _
    exact hle hfm
  · change (if (0 : ℕ) = 0 then fourierBasis (0 : ℤ) else 0) ≠ 0
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    exact fourierBasis.orthonormal.ne_zero (0 : ℤ)

/-- Any time-invariant sequence `X k j = ξ k` whose components span a dense subspace of `L₂(P)` is
singular. -/
theorem isSingularSeq_of_timeInvariant_span {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → MeasureTheory.Lp ℂ 2 P}
    (hspan : Submodule.topologicalClosure (Submodule.span ℂ (Set.range ξ)) = ⊤) :
    IsSingularSeq (fun k (_ : ℤ) ↦ ξ k) := by
  rw [isSingularSeq_iff, eq_top_iff]
  refine le_iInf fun n ↦ ?_
  rw [pastSubspace_def, ← hspan]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro x ⟨k, rfl⟩
  exact ⟨k, n, le_rfl, rfl⟩

end Papers.arxiv_2511_00990
