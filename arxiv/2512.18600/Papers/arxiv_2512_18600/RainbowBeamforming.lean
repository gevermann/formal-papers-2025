module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Seokho Kim, Wonjae Shin, H.
   Vincent Poor, "Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D
   Rainbow Beamforming Approach", arXiv:2512.18600 (v1), https://arxiv.org/abs/2512.18600.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_18600/README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2512_18600.SystemModel

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Section III: 3D Rainbow Beamforming Design and Alternating Optimization

This module formalizes Section III and Appendix A of Juha Park, Seokho Kim, Wonjae Shin, and H.
Vincent Poor, *Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D
Rainbow Beamforming Approach* (`arXiv:2512.18600v1`), covering:

1. **Full Beamforming Gain Feasibility and Impossibility**: Unit-modulus colinearity condition
   `HasFullBeamGain`, equivalence with maximal beamforming gain across all subcarriers
   `hasFullBeamGain_iff_beamGain_eq`, general infeasibility of arbitrary frequency-direction
   mappings when `3 ≤ M` and `2 ≤ Nx ∨ 2 ≤ Ny` (`exists_infeasible_desiredMapping`), sharpness
   for `M ≤ 2` (`exists_hasFullBeamGain_of_le_two`), and single-direction TTD feasibility
   (`exists_hasFullBeamGain_const`).
2. **Least-Squares Formulation and Objective Equivalence**: Equivalence between the unit-modulus
   least-squares error `rainbowLeastSquaresError` and the real inner-product objective
   `rainbowObjectiveF` (`rainbowLeastSquaresError_eq`), together with tight two-sided bounds
   `rainbowObjectiveF_bounds`.
3. **Closed-Form Subcarrier Phase Rotation Optimization**: Optimal unit-modulus phase vector
   `optimalAlpha`, unit-modulus verification `norm_optimalAlpha`, exact objective evaluation
   `rainbowObjectiveF_optimalAlpha`, and global optimality `rainbowObjectiveF_le_optimalAlpha`.
4. **Element-Wise Subcarrier Decomposition and Optimal Phase Shifts**: Repaired phase residual
   `deltaPhase`, element-wise subcarrier sum `elemSubcarrierSum`, trigonometric and complex
   decompositions `rainbowObjectiveF_eq_sum_elemSubcarrierSum` and `rainbowObjectiveF_eq_sum_cos`,
   principal-range wrapping `wrapToTwoPi`, closed-form optimal phase shift matrix `optimalPhi` in
   `[0, 2π)`, and optimality `rainbowObjectiveF_le_optimalPhi`.
5. **Compact 1D TTD Maximization and Alternating Convergence**: Continuity and compact attainment
   of `elemSubcarrierSum` on `[0, τMax]` (`optimalTTD`), joint optimality
   `rainbowObjectiveF_le_optimalTTD_optimalPhi`, and monotonic objective and error convergence of
   the alternating iteration `algorithm1Iter`.

## Main declarations

- `Papers.arxiv_2512_18600.HasFullBeamGain`,
  `Papers.arxiv_2512_18600.hasFullBeamGain_iff_beamGain_eq`: full-gain rainbow beamforming
  condition across subcarriers.
- `Papers.arxiv_2512_18600.exists_infeasible_desiredMapping`,
  `Papers.arxiv_2512_18600.exists_hasFullBeamGain_of_le_two`,
  `Papers.arxiv_2512_18600.exists_hasFullBeamGain_const`: infeasibility for `3 ≤ M` on
  multi-element arrays, sharpness for `M ≤ 2`, and constant-direction TTD realization.
- `Papers.arxiv_2512_18600.rainbowLeastSquaresError`,
  `Papers.arxiv_2512_18600.rainbowObjectiveF`,
  `Papers.arxiv_2512_18600.rainbowLeastSquaresError_eq`,
  `Papers.arxiv_2512_18600.rainbowObjectiveF_bounds`: least-squares error and equivalent real
  inner-product objective with tight bounds.
- `Papers.arxiv_2512_18600.optimalAlpha`,
  `Papers.arxiv_2512_18600.rainbowObjectiveF_le_optimalAlpha`: closed-form optimal phase
  rotations.
- `Papers.arxiv_2512_18600.deltaPhase`, `Papers.arxiv_2512_18600.elemSubcarrierSum`,
  `Papers.arxiv_2512_18600.optimalPhi`,
  `Papers.arxiv_2512_18600.rainbowObjectiveF_le_optimalPhi`: repaired phase decomposition and
  closed-form optimal phase shifter matrix.
- `Papers.arxiv_2512_18600.optimalTTD`,
  `Papers.arxiv_2512_18600.rainbowObjectiveF_le_optimalTTD_optimalPhi`,
  `Papers.arxiv_2512_18600.algorithm1Step`, `Papers.arxiv_2512_18600.algorithm1Iter`,
  `Papers.arxiv_2512_18600.algorithm1Iter_converges`,
  `Papers.arxiv_2512_18600.algorithm1Iter_error_converges`: 1D TTD maximization and alternating
  optimization convergence.

## Source correspondence

- Full-gain feasibility, least-squares formulation, alternating optimization, convergence
  properties, and the proof of infeasibility correspond to Section III and Appendix A of
  `arXiv:2512.18600v1`.

## Formalization Notes

- In Section III-B, the phase residual formula omits the factor `\pi` present in the URA
  steering vector exponent; `deltaPhase` includes the required factor `Real.pi` so that
  `rainbowObjectiveF_eq_sum_elemSubcarrierSum` and `rainbowObjectiveF_eq_sum_cos` hold
  identically.
- In Remark 1, the objective `F(α, T, Φ)` is stated to be bounded below by `M * N_rx`, whereas
  `0 ≤ rainbowLeastSquaresError = 2 * M * N_rx - 2 * F` implies `F` is bounded above by
  `M * N_rx` and below by `-M * N_rx` (`rainbowObjectiveF_bounds`).
-/

@[expose] public section

namespace Papers.arxiv_2512_18600

open scoped ComplexConjugate InnerProductSpace

/-! ### 1. Full Beamforming Gain Feasibility and Impossibility -/

/-- Full beamforming gain condition across all `M` subcarriers: each `α m` has unit modulus and
the JPTA beamformer matches `α m • uraSteering ... (uDes m) (vDes m) m`. -/
def HasFullBeamGain (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) : Prop :=
  (∀ m, ‖α m‖ = 1) ∧
    ∀ m, jptaBeamformer Nx Ny fc df M T Phi m =
      α m • uraSteering Nx Ny fc df M (uDes m) (vDes m) m

/-- Definitional unfolding of `HasFullBeamGain`. -/
lemma hasFullBeamGain_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) :
    HasFullBeamGain Nx Ny fc df M T Phi uDes vDes α =
      ((∀ m, ‖α m‖ = 1) ∧
        ∀ m, jptaBeamformer Nx Ny fc df M T Phi m =
          α m • uraSteering Nx Ny fc df M (uDes m) (vDes m) m) :=
  rfl

@[simp, grind =]
lemma hasFullBeamGain_iff (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) :
    HasFullBeamGain Nx Ny fc df M T Phi uDes vDes α ↔
      (∀ m, ‖α m‖ = 1) ∧
        ∀ m, jptaBeamformer Nx Ny fc df M T Phi m =
          α m • uraSteering Nx Ny fc df M (uDes m) (vDes m) m :=
  Iff.rfl

/-- For a nonempty URA (`0 < Nx` and `0 < Ny`), existence of unit-modulus phase rotations
achieving `HasFullBeamGain` is equivalent to attaining maximal beamforming gain `(Nx * Ny) ^ 2`
at every subcarrier `m`. -/
theorem hasFullBeamGain_iff_beamGain_eq {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (fc df : ℝ) (M : ℕ) (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) :
    (∃ α : Fin M → ℂ, HasFullBeamGain Nx Ny fc df M T Phi uDes vDes α) ↔
      ∀ m, beamGain Nx Ny fc df M T Phi (uDes m) (vDes m) m = ((Nx * Ny : ℕ) : ℝ) ^ 2 := by
  simp_rw [hasFullBeamGain_iff, beamGain_eq_max_iff hNx hNy]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, hfull⟩ m
    exact ⟨α m, hα m, hfull m⟩
  · intro h
    exact ⟨fun m ↦ (h m).choose, fun m ↦ (h m).choose_spec.1, fun m ↦ (h m).choose_spec.2⟩

private lemma exists_int_of_fullBeamGain {Nx Ny : ℕ} {fc : ℝ} (hfc : 0 < fc) (df : ℝ)
    {M : ℕ} (hM : 3 ≤ M) (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ)
    (α : Fin M → ℂ) (hfull : HasFullBeamGain Nx Ny fc df M T Phi uDes vDes α)
    (i₀ i₁ : Fin Nx × Fin Ny) :
    ∃ k : ℤ,
      subcarrierFreq fc df M ⟨0, by omega⟩ *
          (((i₁.1 : ℝ) - (i₀.1 : ℝ)) * uDes ⟨0, by omega⟩ +
            ((i₁.2 : ℝ) - (i₀.2 : ℝ)) * vDes ⟨0, by omega⟩) -
        2 * subcarrierFreq fc df M ⟨1, by omega⟩ *
          (((i₁.1 : ℝ) - (i₀.1 : ℝ)) * uDes ⟨1, by omega⟩ +
            ((i₁.2 : ℝ) - (i₀.2 : ℝ)) * vDes ⟨1, by omega⟩) +
        subcarrierFreq fc df M ⟨2, by omega⟩ *
          (((i₁.1 : ℝ) - (i₀.1 : ℝ)) * uDes ⟨2, by omega⟩ +
            ((i₁.2 : ℝ) - (i₀.2 : ℝ)) * vDes ⟨2, by omega⟩) =
        2 * fc * (k : ℝ) := by
  have hvec := (hasFullBeamGain_iff Nx Ny fc df M T Phi uDes vDes α).mp hfull |>.2
  have hrel : ∀ m : Fin M, ∃ km : ℤ,
      (Phi i₁.1 i₁.2 - Phi i₀.1 i₀.2) -
        2 * Real.pi * subcarrierFreq fc df M m * (T i₁.1 i₁.2 - T i₀.1 i₀.2) +
        Real.pi * (subcarrierFreq fc df M m / fc) *
          (((i₁.1 : ℝ) - (i₀.1 : ℝ)) * uDes m + ((i₁.2 : ℝ) - (i₀.2 : ℝ)) * vDes m) =
        2 * Real.pi * (km : ℝ) := by
    intro m
    have hi₀ := congrArg (fun v ↦ v i₀) (hvec m)
    have hi₁ := congrArg (fun v ↦ v i₁) (hvec m)
    have hcross :
        jptaBeamformer Nx Ny fc df M T Phi m i₁ *
          uraSteering Nx Ny fc df M (uDes m) (vDes m) m i₀ =
        jptaBeamformer Nx Ny fc df M T Phi m i₀ *
          uraSteering Nx Ny fc df M (uDes m) (vDes m) m i₁ := by
      rw [hi₁, hi₀, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [jptaBeamformer_apply, jptaBeamformer_apply, uraSteering_apply, uraSteering_apply,
      ← Complex.exp_add, ← Complex.exp_add] at hcross
    have hexp_eq :
        Complex.exp (Complex.I * (((Phi i₁.1 i₁.2 -
          2 * Real.pi * subcarrierFreq fc df M m * T i₁.1 i₁.2 -
          Real.pi * (subcarrierFreq fc df M m / fc) *
            ((i₀.1 : ℝ) * uDes m + (i₀.2 : ℝ) * vDes m) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (((Phi i₀.1 i₀.2 -
          2 * Real.pi * subcarrierFreq fc df M m * T i₀.1 i₀.2 -
          Real.pi * (subcarrierFreq fc df M m / fc) *
            ((i₁.1 : ℝ) * uDes m + (i₁.2 : ℝ) * vDes m) : ℝ) : ℂ))) := by
      convert hcross using 2 <;> (push_cast; ring)
    obtain ⟨km, hkm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him := congrArg Complex.im hkm
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, one_mul, mul_zero, add_zero, zero_add] at him
    have hre2 : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    rw [hre2, mul_one] at him
    exact ⟨km, by linear_combination him⟩
  obtain ⟨k₀, hk₀⟩ := hrel ⟨0, by omega⟩
  obtain ⟨k₁, hk₁⟩ := hrel ⟨1, by omega⟩
  obtain ⟨k₂, hk₂⟩ := hrel ⟨2, by omega⟩
  have hf₀₁ : subcarrierFreq fc df M ⟨1, by omega⟩ -
      subcarrierFreq fc df M ⟨0, by omega⟩ = df := by
    rw [subcarrierFreq_sub_subcarrierFreq]; norm_num
  have hf₁₂ : subcarrierFreq fc df M ⟨2, by omega⟩ -
      subcarrierFreq fc df M ⟨1, by omega⟩ = df := by
    rw [subcarrierFreq_sub_subcarrierFreq]; norm_num
  have hf₀₁₂ : subcarrierFreq fc df M ⟨0, by omega⟩ -
      2 * subcarrierFreq fc df M ⟨1, by omega⟩ + subcarrierFreq fc df M ⟨2, by omega⟩ = 0 := by
    linarith
  set c : Fin M → ℝ := fun m ↦
    ((i₁.1 : ℝ) - (i₀.1 : ℝ)) * uDes m + ((i₁.2 : ℝ) - (i₀.2 : ℝ)) * vDes m
  set D : ℝ := subcarrierFreq fc df M ⟨0, by omega⟩ * c ⟨0, by omega⟩ -
    2 * subcarrierFreq fc df M ⟨1, by omega⟩ * c ⟨1, by omega⟩ +
    subcarrierFreq fc df M ⟨2, by omega⟩ * c ⟨2, by omega⟩
  have hcomb : (Real.pi / fc) * D = 2 * Real.pi * ((k₀ - 2 * k₁ + k₂ : ℤ) : ℝ) := by
    dsimp only [D, c]
    push_cast
    linear_combination hk₀ - 2 * hk₁ + hk₂ +
      2 * Real.pi * (T i₁.1 i₁.2 - T i₀.1 i₀.2) * hf₀₁₂
  refine ⟨k₀ - 2 * k₁ + k₂, ?_⟩
  have hmul := congrArg (fun x : ℝ ↦ (fc / Real.pi) * x) hcomb
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfc_ne : fc ≠ 0 := hfc.ne'
  calc
    D = (fc / Real.pi) * ((Real.pi / fc) * D) := by field_simp
    _ = (fc / Real.pi) * (2 * Real.pi * ((k₀ - 2 * k₁ + k₂ : ℤ) : ℝ)) := hmul
    _ = 2 * fc * ((k₀ - 2 * k₁ + k₂ : ℤ) : ℝ) := by field_simp

private lemma not_exists_int_mul_two_fc {r fc : ℝ} (hr : r ≠ 0) (hfc : 0 < fc) :
    ¬ ∃ k : ℤ, r * min 1 (fc / |r|) = 2 * fc * (k : ℝ) := by
  rintro ⟨k, hk⟩
  set t : ℝ := min 1 (fc / |r|)
  have ht_nonneg : 0 ≤ t := le_min zero_le_one (div_nonneg hfc.le (abs_nonneg r))
  have habs_eq : |r| * t = 2 * fc * |(k : ℝ)| := by
    calc
      |r| * t = |r| * |t| := by rw [abs_of_nonneg ht_nonneg]
      _ = |r * t| := (abs_mul r t).symm
      _ = |2 * fc * (k : ℝ)| := by rw [hk]
      _ = |2 * fc| * |(k : ℝ)| := abs_mul (2 * fc) (k : ℝ)
      _ = 2 * fc * |(k : ℝ)| := by rw [abs_of_pos (by linarith)]
  have hmin_eq : |r| * t = min |r| fc := by
    calc
      |r| * min 1 (fc / |r|) = min (|r| * 1) (|r| * (fc / |r|)) :=
        mul_min_of_nonneg 1 (fc / |r|) (abs_nonneg r)
      _ = min |r| fc := by rw [mul_one, mul_div_cancel₀ fc (abs_ne_zero.mpr hr)]
  have hmin_pos : 0 < min |r| fc := lt_min (abs_pos.mpr hr) hfc
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, abs_zero, mul_zero] at habs_eq
    linarith
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast Int.one_le_abs hk0
    have h2fc : 2 * fc ≤ 2 * fc * |(k : ℝ)| := by nlinarith
    have hmin_le : min |r| fc ≤ fc := min_le_right |r| fc
    linarith

/-- For a nonempty multi-element URA (`0 < Nx`, `0 < Ny`, and `2 ≤ Nx ∨ 2 ≤ Ny`) with `3 ≤ M`
subcarriers, `0 < fc`, and `0 < df`, there exists a valid UV-disk frequency-direction mapping
that cannot be realized with full beamforming gain by any JPTA configuration `(T, Phi, α)`. -/
theorem exists_infeasible_desiredMapping {M Nx Ny : ℕ} (hM : 3 ≤ M)
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hN : 2 ≤ Nx ∨ 2 ≤ Ny)
    {fc df : ℝ} (hfc : 0 < fc) (hdf : 0 < df) :
    ∃ uDes vDes : Fin M → ℝ, (∀ m, InUVDisk (uDes m) (vDes m)) ∧
      ¬ ∃ (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (α : Fin M → ℂ),
        HasFullBeamGain Nx Ny fc df M T Phi uDes vDes α := by
  set f₀ : ℝ := subcarrierFreq fc df M ⟨0, by omega⟩
  set f₂ : ℝ := subcarrierFreq fc df M ⟨2, by omega⟩
  have hf_diff : f₂ - f₀ = 2 * df := by
    dsimp only [f₂, f₀]
    rw [subcarrierFreq_sub_subcarrierFreq]
    norm_num
  have hr_ne : (if f₂ ≠ 0 then f₂ else f₀) ≠ 0 := by
    split_ifs with h2
    · exact h2
    · push Not at h2
      linarith
  set r : ℝ := if f₂ ≠ 0 then f₂ else f₀
  set t : ℝ := min 1 (fc / |r|)
  have ht_nonneg : 0 ≤ t := le_min zero_le_one (div_nonneg hfc.le (abs_nonneg r))
  have ht_le : t ≤ 1 := min_le_left 1 (fc / |r|)
  set s : Fin M → ℝ := fun m ↦
    if f₂ ≠ 0 then (if (m : ℕ) = 2 then t else 0) else (if (m : ℕ) = 0 then t else 0)
  have hs_sq : ∀ m, s m ^ 2 ≤ 1 := by
    intro m
    dsimp only [s]
    split_ifs <;> nlinarith
  rcases hN with hNx2 | hNy2
  · refine ⟨s, fun _ ↦ 0, fun m ↦ ?_, ?_⟩
    · rw [inUVDisk_iff, sq (0 : ℝ), mul_zero, add_zero]
      exact hs_sq m
    · rintro ⟨T, Phi, α, hfull⟩
      obtain ⟨k, hk⟩ := exists_int_of_fullBeamGain hfc df hM T Phi s (fun _ ↦ 0) α hfull
        (⟨0, hNx⟩, ⟨0, hNy⟩) (⟨1, by omega⟩, ⟨0, hNy⟩)
      simp only [CharP.cast_eq_zero, Nat.cast_one, sub_zero, one_mul, zero_mul, add_zero] at hk
      have hval : f₀ * s ⟨0, by omega⟩ -
          2 * subcarrierFreq fc df M ⟨1, by omega⟩ * s ⟨1, by omega⟩ +
          f₂ * s ⟨2, by omega⟩ = r * t := by
        dsimp only [s, r, f₀, f₂]
        split_ifs <;> simp_all
      exact not_exists_int_mul_two_fc hr_ne hfc ⟨k, hval.symm.trans hk⟩
  · refine ⟨fun _ ↦ 0, s, fun m ↦ ?_, ?_⟩
    · rw [inUVDisk_iff, sq (0 : ℝ), mul_zero, zero_add]
      exact hs_sq m
    · rintro ⟨T, Phi, α, hfull⟩
      obtain ⟨k, hk⟩ := exists_int_of_fullBeamGain hfc df hM T Phi (fun _ ↦ 0) s α hfull
        (⟨0, hNx⟩, ⟨0, hNy⟩) (⟨0, hNx⟩, ⟨1, by omega⟩)
      simp only [CharP.cast_eq_zero, Nat.cast_one, sub_zero, one_mul, zero_mul, zero_add] at hk
      have hval : f₀ * s ⟨0, by omega⟩ -
          2 * subcarrierFreq fc df M ⟨1, by omega⟩ * s ⟨1, by omega⟩ +
          f₂ * s ⟨2, by omega⟩ = r * t := by
        dsimp only [s, r, f₀, f₂]
        split_ifs <;> simp_all
      exact not_exists_int_mul_two_fc hr_ne hfc ⟨k, hval.symm.trans hk⟩

private lemma jptaBeamformer_eq_uraSteering_of_phase {Nx Ny : ℕ} {fc df : ℝ} {M : ℕ}
    {T Phi : Matrix (Fin Nx) (Fin Ny) ℝ} {u v : ℝ} {m : Fin M}
    (hphase : ∀ nx ny,
      Phi nx ny - 2 * Real.pi * subcarrierFreq fc df M m * T nx ny =
        -Real.pi * (subcarrierFreq fc df M m / fc) * ((nx : ℝ) * u + (ny : ℝ) * v)) :
    jptaBeamformer Nx Ny fc df M T Phi m =
      (1 : ℂ) • uraSteering Nx Ny fc df M u v m := by
  ext ⟨nx, ny⟩
  rw [jptaBeamformer_apply, PiLp.smul_apply, smul_eq_mul, one_mul, uraSteering_apply,
    neg_mul_comm]
  simp only [← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat]
  congr 2
  rw [hphase nx ny]
  ring_nf

/-- Sharpness for `M ≤ 2`: when the number of subcarriers is at most two and `0 < df`, every
desired frequency-direction mapping admits an exact full-gain JPTA realization `(T, Phi, α)`. -/
theorem exists_hasFullBeamGain_of_le_two (Nx Ny : ℕ) (fc : ℝ) {df : ℝ} (hdf : 0 < df)
    {M : ℕ} (hM : M ≤ 2) (uDes vDes : Fin M → ℝ) :
    ∃ (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (α : Fin M → ℂ),
      HasFullBeamGain Nx Ny fc df M T Phi uDes vDes α := by
  by_cases hM2 : M = 2
  · set m₀ : Fin M := ⟨0, by omega⟩
    set m₁ : Fin M := ⟨1, by omega⟩
    let theta : Fin Nx → Fin Ny → Fin M → ℝ := fun nx ny m ↦
      -Real.pi * (subcarrierFreq fc df M m / fc) * ((nx : ℝ) * uDes m + (ny : ℝ) * vDes m)
    let T : Matrix (Fin Nx) (Fin Ny) ℝ := Matrix.of fun nx ny ↦
      (theta nx ny m₀ - theta nx ny m₁) / (2 * Real.pi * df)
    let Phi : Matrix (Fin Nx) (Fin Ny) ℝ := Matrix.of fun nx ny ↦
      theta nx ny m₀ + 2 * Real.pi * subcarrierFreq fc df M m₀ * T nx ny
    refine ⟨T, Phi, fun _ ↦ 1, ?_⟩
    rw [hasFullBeamGain_iff]
    refine ⟨fun _ ↦ norm_one, fun m ↦ jptaBeamformer_eq_uraSteering_of_phase fun nx ny ↦ ?_⟩
    have hf₀₁ : subcarrierFreq fc df M m₁ - subcarrierFreq fc df M m₀ = df := by
      rw [subcarrierFreq_sub_subcarrierFreq]
      simp [m₀, m₁]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdf_ne : df ≠ 0 := hdf.ne'
    rcases (by omega : m.1 = 0 ∨ m.1 = 1) with hm0 | hm1
    · have hm_eq : m = m₀ := Fin.ext hm0
      subst hm_eq
      dsimp only [Phi, T, theta, Matrix.of_apply]
      ring
    · have hm_eq : m = m₁ := Fin.ext hm1
      subst hm_eq
      calc
        Phi nx ny - 2 * Real.pi * subcarrierFreq fc df M m₁ * T nx ny
          = theta nx ny m₀ -
              2 * Real.pi * (subcarrierFreq fc df M m₁ - subcarrierFreq fc df M m₀) *
                T nx ny := by
            dsimp only [Phi, Matrix.of_apply]
            ring
        _ = theta nx ny m₀ -
              2 * Real.pi * df * ((theta nx ny m₀ - theta nx ny m₁) / (2 * Real.pi * df)) := by
            rw [hf₀₁]
            rfl
        _ = theta nx ny m₁ := by
            field_simp
            ring
  · have hM1 : M ≤ 1 := by omega
    let Phi : Matrix (Fin Nx) (Fin Ny) ℝ := Matrix.of fun nx ny ↦
      if hm : 0 < M then
        -Real.pi * (subcarrierFreq fc df M ⟨0, hm⟩ / fc) *
          ((nx : ℝ) * uDes ⟨0, hm⟩ + (ny : ℝ) * vDes ⟨0, hm⟩)
      else 0
    refine ⟨0, Phi, fun _ ↦ 1, ?_⟩
    rw [hasFullBeamGain_iff]
    refine ⟨fun _ ↦ norm_one, fun m ↦ jptaBeamformer_eq_uraSteering_of_phase fun nx ny ↦ ?_⟩
    have hm0 : 0 < M := Nat.zero_lt_of_lt m.isLt
    have hm_eq : m = ⟨0, hm0⟩ := Fin.ext (by omega)
    dsimp only [Phi, Matrix.of_apply, Matrix.zero_apply]
    split_ifs
    rw [hm_eq]
    ring

/-- Explicit single-direction TTD realization: a constant target direction `(u₀, v₀)` across all
subcarriers is achieved with zero phase shifts (`Phi = 0`), unit phase rotations `α = 1`, and
linearly varying true time delays `T nx ny = ((nx : ℝ) * u₀ + (ny : ℝ) * v₀) / (2 * fc)`. -/
theorem hasFullBeamGain_const (Nx Ny : ℕ) {fc : ℝ} (hfc : 0 < fc) (df : ℝ) (M : ℕ)
    (u₀ v₀ : ℝ) :
    HasFullBeamGain Nx Ny fc df M
      (Matrix.of fun nx ny ↦ ((nx : ℝ) * u₀ + (ny : ℝ) * v₀) / (2 * fc)) 0
      (fun _ ↦ u₀) (fun _ ↦ v₀) (fun _ ↦ 1) := by
  rw [hasFullBeamGain_iff]
  refine ⟨fun _ ↦ norm_one, fun m ↦ jptaBeamformer_eq_uraSteering_of_phase fun nx ny ↦ ?_⟩
  dsimp only [Matrix.of_apply, Matrix.zero_apply]
  have hfc_ne : fc ≠ 0 := hfc.ne'
  field_simp
  ring

/-- Single-direction TTD feasibility: for any number of subcarriers `M` and `0 < fc`, a constant
desired direction `(u₀, v₀)` admits a full-gain JPTA realization with `Phi = 0`. -/
theorem exists_hasFullBeamGain_const (Nx Ny : ℕ) {fc : ℝ} (hfc : 0 < fc) (df : ℝ) (M : ℕ)
    (u₀ v₀ : ℝ) :
    ∃ (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (α : Fin M → ℂ),
      HasFullBeamGain Nx Ny fc df M T Phi (fun _ ↦ u₀) (fun _ ↦ v₀) α :=
  ⟨Matrix.of fun nx ny ↦ ((nx : ℝ) * u₀ + (ny : ℝ) * v₀) / (2 * fc), 0, fun _ ↦ 1,
    hasFullBeamGain_const Nx Ny hfc df M u₀ v₀⟩

/-! ### 2. Least-Squares Problem and Objective Equivalence -/

/-- Least-squares error norm squared between the JPTA beamformer and the phase-rotated desired
rainbow beamformer across all `M` subcarriers. -/
noncomputable def rainbowLeastSquaresError (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) : ℝ :=
  ∑ m : Fin M,
    ‖jptaBeamformer Nx Ny fc df M T Phi m -
      α m • uraSteering Nx Ny fc df M (uDes m) (vDes m) m‖ ^ 2

/-- Definitional unfolding of `rainbowLeastSquaresError`. -/
lemma rainbowLeastSquaresError_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) :
    rainbowLeastSquaresError Nx Ny fc df M T Phi uDes vDes α =
      ∑ m : Fin M,
        ‖jptaBeamformer Nx Ny fc df M T Phi m -
          α m • uraSteering Nx Ny fc df M (uDes m) (vDes m) m‖ ^ 2 :=
  rfl

/-- Real inner-product objective `F(α, T, Φ)` maximized in the alternating rainbow beamforming
algorithm. -/
noncomputable def rainbowObjectiveF (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) : ℝ :=
  ∑ m : Fin M,
    Complex.re (starRingEnd ℂ (α m) *
      ⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
        jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ)

/-- Definitional unfolding of `rainbowObjectiveF`. -/
lemma rainbowObjectiveF_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) :
    rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α =
      ∑ m : Fin M,
        Complex.re (starRingEnd ℂ (α m) *
          ⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
            jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ) :=
  rfl

/-- Under unit-modulus phase rotations `∀ m, ‖α m‖ = 1`, the least-squares error satisfies
`rainbowLeastSquaresError = 2 * M * Nx * Ny - 2 * rainbowObjectiveF`. -/
theorem rainbowLeastSquaresError_eq (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (hα : ∀ m, ‖α m‖ = 1) :
    rainbowLeastSquaresError Nx Ny fc df M T Phi uDes vDes α =
      2 * ((M * (Nx * Ny) : ℕ) : ℝ) -
        2 * rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α := by
  rw [rainbowLeastSquaresError_def, rainbowObjectiveF_def]
  have hterm : ∀ m : Fin M,
      ‖jptaBeamformer Nx Ny fc df M T Phi m -
        α m • uraSteering Nx Ny fc df M (uDes m) (vDes m) m‖ ^ 2 =
        2 * ((Nx * Ny : ℕ) : ℝ) -
          2 * Complex.re (starRingEnd ℂ (α m) *
            ⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
              jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ) := by
    intro m
    set w := jptaBeamformer Nx Ny fc df M T Phi m
    set a := uraSteering Nx Ny fc df M (uDes m) (vDes m) m
    rw [norm_sub_sq (𝕜 := ℂ) w (α m • a)]
    have hw : ‖w‖ ^ 2 = ((Nx * Ny : ℕ) : ℝ) := norm_sq_jptaBeamformer Nx Ny fc df M T Phi m
    have ha : ‖α m • a‖ ^ 2 = ((Nx * Ny : ℕ) : ℝ) := by
      rw [norm_smul, hα m, one_mul, norm_sq_uraSteering]
    have hre : RCLike.re ⟪w, α m • a⟫_ℂ = Complex.re (starRingEnd ℂ (α m) * ⟪a, w⟫_ℂ) := by
      change Complex.re ⟪w, α m • a⟫_ℂ = _
      rw [← inner_conj_symm w (α m • a), Complex.conj_re, inner_smul_left]
    rw [hw, ha, hre]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  ring

/-- Two-sided tight bounds on `rainbowObjectiveF` for unit-modulus phase rotations:
`-M * Nx * Ny ≤ rainbowObjectiveF ≤ M * Nx * Ny`. -/
theorem rainbowObjectiveF_bounds (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (hα : ∀ m, ‖α m‖ = 1) :
    -((M * (Nx * Ny) : ℕ) : ℝ) ≤ rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α ∧
      rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α ≤ ((M * (Nx * Ny) : ℕ) : ℝ) := by
  have hupper : ∀ β : Fin M → ℂ, (∀ m, ‖β m‖ = 1) →
      rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes β ≤ ((M * (Nx * Ny) : ℕ) : ℝ) := by
    intro β hβ
    have herr_nonneg : 0 ≤ rainbowLeastSquaresError Nx Ny fc df M T Phi uDes vDes β :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [rainbowLeastSquaresError_eq Nx Ny fc df M T Phi uDes vDes β hβ] at herr_nonneg
    linarith
  have hneg : rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes (-α) =
      -rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α := by
    simp only [rainbowObjectiveF_def, Pi.neg_apply, map_neg, neg_mul, Complex.neg_re,
      Finset.sum_neg_distrib]
  have hneg_norm : ∀ m, ‖(-α) m‖ = 1 := fun m ↦ by
    rw [Pi.neg_apply, norm_neg, hα m]
  exact ⟨by linarith [hupper (-α) hneg_norm, hneg], hupper α hα⟩

/-! ### 3. Closed-Form Subcarrier Phase Rotation Optimization -/

/-- Closed-form optimal unit-modulus phase rotation `α⋆ m = exp(I * arg ⟪a m, w m⟫_ℂ)` for fixed
time delays `T` and phase shifts `Phi`. -/
noncomputable def optimalAlpha (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I *
    ((Complex.arg ⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
      jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ : ℝ) : ℂ))

/-- Definitional unfolding of `optimalAlpha`. -/
lemma optimalAlpha_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) :
    optimalAlpha Nx Ny fc df M T Phi uDes vDes =
      fun m ↦ Complex.exp (Complex.I *
        ((Complex.arg ⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
          jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ : ℝ) : ℂ)) :=
  rfl

@[simp, grind =]
lemma optimalAlpha_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (m : Fin M) :
    optimalAlpha Nx Ny fc df M T Phi uDes vDes m =
      Complex.exp (Complex.I *
        ((Complex.arg ⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
          jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ : ℝ) : ℂ)) :=
  rfl

/-- Every entry of `optimalAlpha` has unit modulus. -/
theorem norm_optimalAlpha (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (m : Fin M) :
    ‖optimalAlpha Nx Ny fc df M T Phi uDes vDes m‖ = 1 := by
  rw [optimalAlpha_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma re_exp_neg_I_arg_mul (z : ℂ) :
    Complex.re (Complex.exp (-Complex.I * (z.arg : ℂ)) * z) = ‖z‖ := by
  have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := by
    rw [mul_comm (Complex.I : ℂ), Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => arg 1; arg 2; rw [hz]
  have hexp : Complex.exp (-Complex.I * (z.arg : ℂ)) *
      ((‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ))) = (‖z‖ : ℂ) := by
    rw [mul_left_comm, ← Complex.exp_add]
    have hzero : -Complex.I * (z.arg : ℂ) + Complex.I * (z.arg : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero, mul_one]
  rw [hexp, Complex.ofReal_re]

private lemma re_conj_exp_I_arg_mul (z : ℂ) :
    Complex.re (starRingEnd ℂ (Complex.exp (Complex.I * (z.arg : ℂ))) * z) = ‖z‖ := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  exact re_exp_neg_I_arg_mul z

/-- Evaluating `rainbowObjectiveF` at `optimalAlpha` yields the sum of inner-product magnitudes
`∑ m, ‖⟪a m, w m⟫_ℂ‖`. -/
theorem rainbowObjectiveF_optimalAlpha (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) :
    rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes
      (optimalAlpha Nx Ny fc df M T Phi uDes vDes) =
      ∑ m : Fin M,
        ‖⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
          jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ‖ := by
  rw [rainbowObjectiveF_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [optimalAlpha_apply, re_conj_exp_I_arg_mul]

/-- Global optimality of `optimalAlpha`: for fixed `(T, Phi)` and any unit-modulus `α`,
`rainbowObjectiveF` at `α` is at most `rainbowObjectiveF` at `optimalAlpha`. -/
theorem rainbowObjectiveF_le_optimalAlpha (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (hα : ∀ m, ‖α m‖ = 1) :
    rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α ≤
      rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes
        (optimalAlpha Nx Ny fc df M T Phi uDes vDes) := by
  rw [rainbowObjectiveF_optimalAlpha, rainbowObjectiveF_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  calc
    Complex.re (starRingEnd ℂ (α m) *
        ⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
          jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ)
      ≤ ‖starRingEnd ℂ (α m) *
          ⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
            jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖α m‖ *
          ‖⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
            jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ‖ := by
        rw [norm_mul, RCLike.norm_conj]
    _ = ‖⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
          jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ‖ := by
        rw [hα m, one_mul]

/-! ### 4. Element-Wise Subcarrier Decomposition and Optimal Phase Shifts -/

/-- Phase residual `δ_m^{(nx, ny)}` at antenna element `(nx, ny)` and subcarrier `m` for given
phase rotations `α` and desired directions `(uDes, vDes)`. -/
noncomputable def deltaPhase (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) (m : Fin M) : ℝ :=
  -(α m).arg +
    Real.pi * (subcarrierFreq fc df M m / fc) * ((nx : ℝ) * uDes m + (ny : ℝ) * vDes m)

/-- Definitional unfolding of `deltaPhase`. -/
lemma deltaPhase_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) (m : Fin M) :
    deltaPhase Nx Ny fc df M uDes vDes α nx ny m =
      -(α m).arg +
        Real.pi * (subcarrierFreq fc df M m / fc) * ((nx : ℝ) * uDes m + (ny : ℝ) * vDes m) :=
  rfl

/-- Element-wise subcarrier sum `S(α, τ)` at antenna element `(nx, ny)` as a function of scalar
time delay `τ`. -/
noncomputable def elemSubcarrierSum (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) (τ : ℝ) : ℂ :=
  ∑ m : Fin M,
    Complex.exp (Complex.I *
      ((deltaPhase Nx Ny fc df M uDes vDes α nx ny m -
        2 * Real.pi * subcarrierFreq fc df M m * τ : ℝ) : ℂ))

/-- Definitional unfolding of `elemSubcarrierSum`. -/
lemma elemSubcarrierSum_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) (τ : ℝ) :
    elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ =
      ∑ m : Fin M,
        Complex.exp (Complex.I *
          ((deltaPhase Nx Ny fc df M uDes vDes α nx ny m -
            2 * Real.pi * subcarrierFreq fc df M m * τ : ℝ) : ℂ)) :=
  rfl

private lemma conj_alpha_mul_conj_steering_mul_beamformer (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (hα : ∀ m, ‖α m‖ = 1) (m : Fin M) (ij : Fin Nx × Fin Ny) :
    starRingEnd ℂ (α m) *
      (starRingEnd ℂ (uraSteering Nx Ny fc df M (uDes m) (vDes m) m ij) *
        jptaBeamformer Nx Ny fc df M T Phi m ij) =
      Complex.exp (Complex.I * (Phi ij.1 ij.2 : ℂ)) *
        Complex.exp (Complex.I *
          ((deltaPhase Nx Ny fc df M uDes vDes α ij.1 ij.2 m -
            2 * Real.pi * subcarrierFreq fc df M m * T ij.1 ij.2 : ℝ) : ℂ)) := by
  have hα_exp : α m = Complex.exp (Complex.I * ((α m).arg : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (α m)
    rw [hα m, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  have hconj_α : starRingEnd ℂ (α m) = Complex.exp (-Complex.I * ((α m).arg : ℂ)) := by
    conv_lhs => rw [hα_exp]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hconj_a : starRingEnd ℂ (uraSteering Nx Ny fc df M (uDes m) (vDes m) m ij) =
      Complex.exp (Complex.I * ((Real.pi * (subcarrierFreq fc df M m / fc) *
        ((ij.1 : ℝ) * uDes m + (ij.2 : ℝ) * vDes m) : ℝ) : ℂ)) := by
    rw [uraSteering_apply]
    simp only [← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [hconj_α, hconj_a, jptaBeamformer_apply, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  rw [deltaPhase_def]
  push_cast
  ring

/-- Antenna-element decomposition of `rainbowObjectiveF` in terms of `elemSubcarrierSum`. -/
theorem rainbowObjectiveF_eq_sum_elemSubcarrierSum (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (hα : ∀ m, ‖α m‖ = 1) :
    rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α =
      ∑ nx : Fin Nx, ∑ ny : Fin Ny,
        Complex.re (Complex.exp (Complex.I * (Phi nx ny : ℂ)) *
          elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)) := by
  rw [rainbowObjectiveF_def]
  have hinner : ∀ x y : ℂ, ⟪x, y⟫_ℂ = starRingEnd ℂ x * y := fun x y ↦ mul_comm y (starRingEnd ℂ x)
  have hsub : ∀ m : Fin M,
      Complex.re (starRingEnd ℂ (α m) *
        ⟪uraSteering Nx Ny fc df M (uDes m) (vDes m) m,
          jptaBeamformer Nx Ny fc df M T Phi m⟫_ℂ) =
        ∑ ij : Fin Nx × Fin Ny,
          Complex.re (Complex.exp (Complex.I * (Phi ij.1 ij.2 : ℂ)) *
            Complex.exp (Complex.I *
              ((deltaPhase Nx Ny fc df M uDes vDes α ij.1 ij.2 m -
                2 * Real.pi * subcarrierFreq fc df M m * T ij.1 ij.2 : ℝ) : ℂ))) := by
    intro m
    rw [PiLp.inner_apply]
    simp_rw [hinner, Finset.mul_sum,
      conj_alpha_mul_conj_steering_mul_beamformer Nx Ny fc df M T Phi uDes vDes α hα m]
    exact map_sum Complex.reAddGroupHom _ _
  simp_rw [hsub]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun nx _ ↦ Finset.sum_congr rfl fun ny _ ↦ ?_
  rw [elemSubcarrierSum_def, Finset.mul_sum]
  exact (map_sum Complex.reAddGroupHom _ _).symm

private lemma re_exp_I_mul_eq_norm_mul_cos (φ : ℝ) (z : ℂ) :
    Complex.re (Complex.exp (Complex.I * (φ : ℂ)) * z) = ‖z‖ * Real.cos (φ + z.arg) := by
  have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := by
    rw [mul_comm (Complex.I : ℂ), Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => arg 1; arg 2; rw [hz]
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) *
      ((‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ))) =
      (‖z‖ : ℂ) * Complex.exp (((φ + z.arg : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Trigonometric form of `rainbowObjectiveF` across antenna elements `(nx, ny)`. -/
theorem rainbowObjectiveF_eq_sum_cos (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (hα : ∀ m, ‖α m‖ = 1) :
    rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α =
      ∑ nx : Fin Nx, ∑ ny : Fin Ny,
        ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)‖ *
          Real.cos (Phi nx ny +
            (elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)).arg) := by
  rw [rainbowObjectiveF_eq_sum_elemSubcarrierSum Nx Ny fc df M T Phi uDes vDes α hα]
  refine Finset.sum_congr rfl fun nx _ ↦ Finset.sum_congr rfl fun ny _ ↦ ?_
  exact re_exp_I_mul_eq_norm_mul_cos (Phi nx ny)
    (elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny))

/-- Wraps any real angle `x` into the principal half-open interval `[0, 2π)`. -/
noncomputable def wrapToTwoPi (x : ℝ) : ℝ :=
  x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋

/-- Definitional unfolding of `wrapToTwoPi`. -/
lemma wrapToTwoPi_def (x : ℝ) :
    wrapToTwoPi x = x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ :=
  rfl

/-- `wrapToTwoPi x` always lies in `Set.Ico 0 (2 * Real.pi)`. -/
theorem wrapToTwoPi_mem_Ico (x : ℝ) :
    wrapToTwoPi x ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [wrapToTwoPi_def, Set.mem_Ico]
  set p : ℝ := 2 * Real.pi
  have hp : 0 < p := by positivity
  have hle : (⌊x / p⌋ : ℝ) * p ≤ x := (le_div_iff₀ hp).mp (Int.floor_le (x / p))
  have hlt : x < ((⌊x / p⌋ : ℝ) + 1) * p := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))
  exact ⟨by linarith, by linarith⟩

/-- Complex exponential invariance under `wrapToTwoPi`: `exp(I * wrapToTwoPi x) = exp(I * x)`. -/
theorem exp_I_wrapToTwoPi (x : ℝ) :
    Complex.exp (Complex.I * (wrapToTwoPi x : ℂ)) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-⌊x / (2 * Real.pi)⌋, ?_⟩
  rw [wrapToTwoPi_def]
  push_cast
  ring

/-- Closed-form optimal phase shift matrix `Φ⋆` in `[0, 2π)` for fixed `(T, α)`. -/
noncomputable def optimalPhi (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) :
    Matrix (Fin Nx) (Fin Ny) ℝ :=
  Matrix.of fun nx ny ↦
    wrapToTwoPi (-(elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)).arg)

/-- Definitional unfolding of `optimalPhi`. -/
lemma optimalPhi_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) :
    optimalPhi Nx Ny fc df M T uDes vDes α =
      Matrix.of fun nx ny ↦
        wrapToTwoPi (-(elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)).arg) :=
  rfl

@[simp, grind =]
lemma optimalPhi_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (nx : Fin Nx) (ny : Fin Ny) :
    optimalPhi Nx Ny fc df M T uDes vDes α nx ny =
      wrapToTwoPi (-(elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)).arg) :=
  rfl

/-- Every entry of `optimalPhi` lies in the feasible phase shifter interval `[0, 2π)`. -/
theorem optimalPhi_mem_Ico (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (nx : Fin Nx) (ny : Fin Ny) :
    optimalPhi Nx Ny fc df M T uDes vDes α nx ny ∈ Set.Ico 0 (2 * Real.pi) :=
  wrapToTwoPi_mem_Ico _

/-- Evaluating `rainbowObjectiveF` at `optimalPhi` yields `∑ nx, ∑ ny, ‖elemSubcarrierSum ...‖`. -/
theorem rainbowObjectiveF_optimalPhi (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (hα : ∀ m, ‖α m‖ = 1) :
    rainbowObjectiveF Nx Ny fc df M T
      (optimalPhi Nx Ny fc df M T uDes vDes α) uDes vDes α =
      ∑ nx : Fin Nx, ∑ ny : Fin Ny,
        ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)‖ := by
  rw [rainbowObjectiveF_eq_sum_elemSubcarrierSum Nx Ny fc df M T
    (optimalPhi Nx Ny fc df M T uDes vDes α) uDes vDes α hα]
  refine Finset.sum_congr rfl fun nx _ ↦ Finset.sum_congr rfl fun ny _ ↦ ?_
  rw [optimalPhi_apply, exp_I_wrapToTwoPi, Complex.ofReal_neg, mul_neg, ← neg_mul]
  exact re_exp_neg_I_arg_mul _

/-- Global optimality of `optimalPhi`: for fixed `(T, α)` with `∀ m, ‖α m‖ = 1`,
`rainbowObjectiveF` at any `Phi` is at most `rainbowObjectiveF` at `optimalPhi`. -/
theorem rainbowObjectiveF_le_optimalPhi (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (hα : ∀ m, ‖α m‖ = 1) :
    rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α ≤
      rainbowObjectiveF Nx Ny fc df M T
        (optimalPhi Nx Ny fc df M T uDes vDes α) uDes vDes α := by
  rw [rainbowObjectiveF_optimalPhi Nx Ny fc df M T uDes vDes α hα,
    rainbowObjectiveF_eq_sum_elemSubcarrierSum Nx Ny fc df M T Phi uDes vDes α hα]
  refine Finset.sum_le_sum fun nx _ ↦ Finset.sum_le_sum fun ny _ ↦ ?_
  calc
    Complex.re (Complex.exp (Complex.I * (Phi nx ny : ℂ)) *
        elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny))
      ≤ ‖Complex.exp (Complex.I * (Phi nx ny : ℂ)) *
          elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)‖ :=
        Complex.re_le_norm _
    _ = ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)‖ := by
        rw [norm_mul, mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### 5. Compact 1D TTD Maximization and Alternating Convergence -/

/-- Continuity of the element-wise subcarrier sum magnitude `τ ↦ ‖elemSubcarrierSum ... τ‖`. -/
theorem continuous_norm_elemSubcarrierSum (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) :
    Continuous (fun τ : ℝ ↦
      ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ‖) := by
  have hfun : (fun τ : ℝ ↦ ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ‖) =
      fun τ : ℝ ↦ ‖∑ m : Fin M, Complex.exp (Complex.I *
        ((deltaPhase Nx Ny fc df M uDes vDes α nx ny m -
          2 * Real.pi * subcarrierFreq fc df M m * τ : ℝ) : ℂ))‖ := by
    ext τ
    rw [elemSubcarrierSum_def]
  rw [hfun]
  fun_prop

/-- Existence of a global maximizer of `τ ↦ ‖elemSubcarrierSum ... τ‖` on the compact interval
`[0, τMax]` whenever `0 ≤ τMax`. -/
theorem exists_isMaxOn_elemSubcarrierSum (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny)
    {τMax : ℝ} (hτ : 0 ≤ τMax) :
    ∃ τStar ∈ Set.Icc 0 τMax,
      IsMaxOn (fun τ : ℝ ↦ ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ‖)
        (Set.Icc 0 τMax) τStar :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hτ)
    (continuous_norm_elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny).continuousOn

/-- Element-wise 1D optimal TTD matrix `T⋆` maximizing `‖elemSubcarrierSum ... τ‖` over
`[0, τMax]` at each antenna element `(nx, ny)`. -/
noncomputable def optimalTTD (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (τMax : ℝ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) : Matrix (Fin Nx) (Fin Ny) ℝ :=
  Matrix.of fun nx ny ↦
    if hτ : 0 ≤ τMax then
      (exists_isMaxOn_elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny hτ).choose
    else 0

/-- Definitional unfolding of `optimalTTD`. -/
lemma optimalTTD_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (τMax : ℝ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) :
    optimalTTD Nx Ny fc df M τMax uDes vDes α =
      Matrix.of fun nx ny ↦
        if hτ : 0 ≤ τMax then
          (exists_isMaxOn_elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny hτ).choose
        else 0 :=
  rfl

@[simp, grind =]
lemma optimalTTD_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (τMax : ℝ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) :
    optimalTTD Nx Ny fc df M τMax uDes vDes α nx ny =
      if hτ : 0 ≤ τMax then
        (exists_isMaxOn_elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny hτ).choose
      else 0 :=
  rfl

/-- Every entry of `optimalTTD` lies in the feasible delay interval `[0, τMax]` when
`0 ≤ τMax`. -/
theorem optimalTTD_mem_Icc (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) {τMax : ℝ} (hτ : 0 ≤ τMax)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) :
    optimalTTD Nx Ny fc df M τMax uDes vDes α nx ny ∈ Set.Icc 0 τMax := by
  rw [optimalTTD_apply]
  split_ifs
  exact (exists_isMaxOn_elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny hτ).choose_spec.1

/-- Each entry of `optimalTTD` attains the global maximum of `‖elemSubcarrierSum ... τ‖` on
`[0, τMax]` when `0 ≤ τMax`. -/
theorem optimalTTD_isMaxOn (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) {τMax : ℝ} (hτ : 0 ≤ τMax)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) :
    IsMaxOn (fun τ : ℝ ↦ ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ‖)
      (Set.Icc 0 τMax) (optimalTTD Nx Ny fc df M τMax uDes vDes α nx ny) := by
  rw [optimalTTD_apply]
  split_ifs
  exact (exists_isMaxOn_elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny hτ).choose_spec.2

/-- Joint optimality of `(optimalTTD, optimalPhi)` over all `T` with entries in `[0, τMax]` and
all `Phi` when `∀ m, ‖α m‖ = 1` and `0 ≤ τMax`. -/
theorem rainbowObjectiveF_le_optimalTTD_optimalPhi (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    {τMax : ℝ} (hτ : 0 ≤ τMax) (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (hT : ∀ nx ny, T nx ny ∈ Set.Icc 0 τMax) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ)
    (hα : ∀ m, ‖α m‖ = 1) :
    rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α ≤
      rainbowObjectiveF Nx Ny fc df M
        (optimalTTD Nx Ny fc df M τMax uDes vDes α)
        (optimalPhi Nx Ny fc df M (optimalTTD Nx Ny fc df M τMax uDes vDes α) uDes vDes α)
        uDes vDes α := by
  set TStar := optimalTTD Nx Ny fc df M τMax uDes vDes α
  calc
    rainbowObjectiveF Nx Ny fc df M T Phi uDes vDes α
      ≤ rainbowObjectiveF Nx Ny fc df M T (optimalPhi Nx Ny fc df M T uDes vDes α)
          uDes vDes α := rainbowObjectiveF_le_optimalPhi Nx Ny fc df M T Phi uDes vDes α hα
    _ = ∑ nx : Fin Nx, ∑ ny : Fin Ny,
          ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (T nx ny)‖ :=
        rainbowObjectiveF_optimalPhi Nx Ny fc df M T uDes vDes α hα
    _ ≤ ∑ nx : Fin Nx, ∑ ny : Fin Ny,
          ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (TStar nx ny)‖ := by
        refine Finset.sum_le_sum fun nx _ ↦ Finset.sum_le_sum fun ny _ ↦ ?_
        exact optimalTTD_isMaxOn Nx Ny fc df M hτ uDes vDes α nx ny (hT nx ny)
    _ = rainbowObjectiveF Nx Ny fc df M TStar
          (optimalPhi Nx Ny fc df M TStar uDes vDes α) uDes vDes α :=
        (rainbowObjectiveF_optimalPhi Nx Ny fc df M TStar uDes vDes α hα).symm

/-- Single iteration of the alternating optimization algorithm updating `(T, Phi)` via
`optimalTTD` and `optimalPhi`, followed by updating `α` via `optimalAlpha`. -/
noncomputable def algorithm1Step (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (τMax : ℝ)
    (uDes vDes : Fin M → ℝ)
    (state : (Fin M → ℂ) × Matrix (Fin Nx) (Fin Ny) ℝ × Matrix (Fin Nx) (Fin Ny) ℝ) :
    (Fin M → ℂ) × Matrix (Fin Nx) (Fin Ny) ℝ × Matrix (Fin Nx) (Fin Ny) ℝ :=
  let TNext := optimalTTD Nx Ny fc df M τMax uDes vDes state.1
  let PhiNext := optimalPhi Nx Ny fc df M TNext uDes vDes state.1
  let alphaNext := optimalAlpha Nx Ny fc df M TNext PhiNext uDes vDes
  (alphaNext, TNext, PhiNext)

/-- Definitional unfolding of `algorithm1Step`. -/
lemma algorithm1Step_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (τMax : ℝ)
    (uDes vDes : Fin M → ℝ)
    (state : (Fin M → ℂ) × Matrix (Fin Nx) (Fin Ny) ℝ × Matrix (Fin Nx) (Fin Ny) ℝ) :
    algorithm1Step Nx Ny fc df M τMax uDes vDes state =
      let TNext := optimalTTD Nx Ny fc df M τMax uDes vDes state.1
      let PhiNext := optimalPhi Nx Ny fc df M TNext uDes vDes state.1
      let alphaNext := optimalAlpha Nx Ny fc df M TNext PhiNext uDes vDes
      (alphaNext, TNext, PhiNext) :=
  rfl

/-- `t`-th iterate `(α^(t), T^(t), Φ^(t))` of the alternating optimization algorithm starting
from initial phase vector `α₀`. -/
noncomputable def algorithm1Iter (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (τMax : ℝ)
    (uDes vDes : Fin M → ℝ) (α₀ : Fin M → ℂ) :
    ℕ → (Fin M → ℂ) × Matrix (Fin Nx) (Fin Ny) ℝ × Matrix (Fin Nx) (Fin Ny) ℝ
  | 0 => (α₀, 0, 0)
  | t + 1 =>
    algorithm1Step Nx Ny fc df M τMax uDes vDes
      (algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t)

/-- Base case `t = 0` of `algorithm1Iter`. -/
@[simp, grind =]
lemma algorithm1Iter_zero (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (τMax : ℝ)
    (uDes vDes : Fin M → ℝ) (α₀ : Fin M → ℂ) :
    algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ 0 = (α₀, 0, 0) :=
  rfl

/-- Inductive step `t + 1` of `algorithm1Iter`. -/
@[simp, grind =]
lemma algorithm1Iter_succ (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (τMax : ℝ)
    (uDes vDes : Fin M → ℝ) (α₀ : Fin M → ℂ) (t : ℕ) :
    algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ (t + 1) =
      algorithm1Step Nx Ny fc df M τMax uDes vDes
        (algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t) :=
  rfl

/-- For every iteration `t ≥ 1` and `0 ≤ τMax`, the iterate `(α^(t), T^(t), Φ^(t))` satisfies
all problem constraints: `‖α m‖ = 1`, `T nx ny ∈ [0, τMax]`, and `Phi nx ny ∈ [0, 2π)`. -/
theorem algorithm1Iter_feasible (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) {τMax : ℝ} (hτ : 0 ≤ τMax)
    (uDes vDes : Fin M → ℝ) (α₀ : Fin M → ℂ) {t : ℕ} (ht : 1 ≤ t) :
    let s := algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t
    (∀ m, ‖s.1 m‖ = 1) ∧
      (∀ nx ny, s.2.1 nx ny ∈ Set.Icc 0 τMax) ∧
      (∀ nx ny, s.2.2 nx ny ∈ Set.Ico 0 (2 * Real.pi)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [algorithm1Iter_succ, algorithm1Step_def]
  exact ⟨norm_optimalAlpha Nx Ny fc df M _ _ uDes vDes,
    optimalTTD_mem_Icc Nx Ny fc df M hτ uDes vDes _,
    optimalPhi_mem_Ico Nx Ny fc df M _ uDes vDes _⟩

private lemma algorithm1Step_objective_le (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    {τMax : ℝ} (hτ : 0 ≤ τMax) (uDes vDes : Fin M → ℝ)
    (s : (Fin M → ℂ) × Matrix (Fin Nx) (Fin Ny) ℝ × Matrix (Fin Nx) (Fin Ny) ℝ)
    (hsα : ∀ m, ‖s.1 m‖ = 1) (hsT : ∀ nx ny, s.2.1 nx ny ∈ Set.Icc 0 τMax) :
    rainbowObjectiveF Nx Ny fc df M s.2.1 s.2.2 uDes vDes s.1 ≤
      let sNext := algorithm1Step Nx Ny fc df M τMax uDes vDes s
      rainbowObjectiveF Nx Ny fc df M sNext.2.1 sNext.2.2 uDes vDes sNext.1 := by
  rw [algorithm1Step_def]
  set TNext := optimalTTD Nx Ny fc df M τMax uDes vDes s.1
  set PhiNext := optimalPhi Nx Ny fc df M TNext uDes vDes s.1
  calc
    rainbowObjectiveF Nx Ny fc df M s.2.1 s.2.2 uDes vDes s.1
      ≤ rainbowObjectiveF Nx Ny fc df M TNext PhiNext uDes vDes s.1 :=
        rainbowObjectiveF_le_optimalTTD_optimalPhi Nx Ny fc df M hτ s.2.1 s.2.2 hsT
          uDes vDes s.1 hsα
    _ ≤ rainbowObjectiveF Nx Ny fc df M TNext PhiNext uDes vDes
          (optimalAlpha Nx Ny fc df M TNext PhiNext uDes vDes) :=
        rainbowObjectiveF_le_optimalAlpha Nx Ny fc df M TNext PhiNext uDes vDes s.1 hsα

/-- Monotonicity of `rainbowObjectiveF` along `algorithm1Iter` for `0 ≤ τMax` and unit-modulus
initialization `∀ m, ‖α₀ m‖ = 1`. -/
theorem algorithm1Iter_monotone (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) {τMax : ℝ} (hτ : 0 ≤ τMax)
    (uDes vDes : Fin M → ℝ) (α₀ : Fin M → ℂ) (hα₀ : ∀ m, ‖α₀ m‖ = 1) :
    Monotone (fun t ↦
      let s := algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t
      rainbowObjectiveF Nx Ny fc df M s.2.1 s.2.2 uDes vDes s.1) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [algorithm1Iter_succ]
  refine algorithm1Step_objective_le Nx Ny fc df M hτ uDes vDes _ ?_ ?_
  · cases t with
    | zero => exact hα₀
    | succ k => exact (algorithm1Iter_feasible Nx Ny fc df M hτ uDes vDes α₀ (by omega)).1
  · cases t with
    | zero =>
      intro nx ny
      rw [algorithm1Iter_zero]
      dsimp only
      rw [Matrix.zero_apply]
      exact ⟨le_rfl, hτ⟩
    | succ k => exact (algorithm1Iter_feasible Nx Ny fc df M hτ uDes vDes α₀ (by omega)).2.1

/-- Convergence of the objective sequence `rainbowObjectiveF` along `algorithm1Iter` to a limit
`L ≤ M * Nx * Ny` whenever `0 ≤ τMax`. -/
theorem algorithm1Iter_converges (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) {τMax : ℝ} (hτ : 0 ≤ τMax)
    (uDes vDes : Fin M → ℝ) (α₀ : Fin M → ℂ) :
    ∃ L ≤ ((M * (Nx * Ny) : ℕ) : ℝ),
      Filter.Tendsto
        (fun t ↦
          let s := algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t
          rainbowObjectiveF Nx Ny fc df M s.2.1 s.2.2 uDes vDes s.1)
        Filter.atTop (nhds L) := by
  let g : ℕ → ℝ := fun t ↦
    let s := algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ (t + 1)
    rainbowObjectiveF Nx Ny fc df M s.2.1 s.2.2 uDes vDes s.1
  have hg_mono : Monotone g := by
    refine monotone_nat_of_le_succ fun t ↦ ?_
    dsimp only [g]
    rw [algorithm1Iter_succ]
    have hfeas := algorithm1Iter_feasible Nx Ny fc df M hτ uDes vDes α₀ (by omega : 1 ≤ t + 1)
    exact algorithm1Step_objective_le Nx Ny fc df M hτ uDes vDes _ hfeas.1 hfeas.2.1
  have hg_bdd : ∀ t, g t ≤ ((M * (Nx * Ny) : ℕ) : ℝ) := by
    intro t
    have hfeas := algorithm1Iter_feasible Nx Ny fc df M hτ uDes vDes α₀ (by omega : 1 ≤ t + 1)
    exact (rainbowObjectiveF_bounds Nx Ny fc df M _ _ uDes vDes _ hfeas.1).2
  have hbdd_above : BddAbove (Set.range g) :=
    ⟨((M * (Nx * Ny) : ℕ) : ℝ), by rintro _ ⟨t, rfl⟩; exact hg_bdd t⟩
  refine ⟨⨆ t, g t, ciSup_le hg_bdd, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact tendsto_atTop_ciSup hg_mono hbdd_above

/-- Monotonic non-increase (`Antitone`) of `rainbowLeastSquaresError` along `algorithm1Iter`
for `0 ≤ τMax` and unit-modulus initialization `∀ m, ‖α₀ m‖ = 1`. -/
theorem algorithm1Iter_error_antitone (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    {τMax : ℝ} (hτ : 0 ≤ τMax) (uDes vDes : Fin M → ℝ) (α₀ : Fin M → ℂ)
    (hα₀ : ∀ m, ‖α₀ m‖ = 1) :
    Antitone (fun t ↦
      let s := algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t
      rainbowLeastSquaresError Nx Ny fc df M s.2.1 s.2.2 uDes vDes s.1) := by
  intro t₁ t₂ ht
  have hα₁ : ∀ m, ‖(algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t₁).1 m‖ = 1 := by
    cases t₁ with
    | zero => exact hα₀
    | succ k => exact (algorithm1Iter_feasible Nx Ny fc df M hτ uDes vDes α₀ (by omega)).1
  have hα₂ : ∀ m, ‖(algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t₂).1 m‖ = 1 := by
    cases t₂ with
    | zero => exact hα₀
    | succ k => exact (algorithm1Iter_feasible Nx Ny fc df M hτ uDes vDes α₀ (by omega)).1
  dsimp only
  rw [rainbowLeastSquaresError_eq Nx Ny fc df M _ _ uDes vDes _ hα₁,
    rainbowLeastSquaresError_eq Nx Ny fc df M _ _ uDes vDes _ hα₂]
  have hmono := algorithm1Iter_monotone Nx Ny fc df M hτ uDes vDes α₀ hα₀ ht
  dsimp only at hmono
  linarith

/-- Convergence of the least-squares error `rainbowLeastSquaresError` along `algorithm1Iter` to
a nonnegative limit `0 ≤ L` whenever `0 ≤ τMax`. -/
theorem algorithm1Iter_error_converges (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    {τMax : ℝ} (hτ : 0 ≤ τMax) (uDes vDes : Fin M → ℝ) (α₀ : Fin M → ℂ) :
    ∃ L ≥ (0 : ℝ),
      Filter.Tendsto
        (fun t ↦
          let s := algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t
          rainbowLeastSquaresError Nx Ny fc df M s.2.1 s.2.2 uDes vDes s.1)
        Filter.atTop (nhds L) := by
  obtain ⟨LF, hLF_le, hLF_tend⟩ := algorithm1Iter_converges Nx Ny fc df M hτ uDes vDes α₀
  refine ⟨2 * ((M * (Nx * Ny) : ℕ) : ℝ) - 2 * LF, by linarith, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hshift : Filter.Tendsto
      (fun t ↦
        let s := algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ (t + 1)
        rainbowObjectiveF Nx Ny fc df M s.2.1 s.2.2 uDes vDes s.1)
      Filter.atTop (nhds LF) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hLF_tend
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ 2 * ((M * (Nx * Ny) : ℕ) : ℝ))
      Filter.atTop (nhds (2 * ((M * (Nx * Ny) : ℕ) : ℝ))) :=
    tendsto_const_nhds
  have hlim := hconst.sub (hshift.const_mul 2)
  refine hlim.congr fun t ↦ ?_
  have hfeas := algorithm1Iter_feasible Nx Ny fc df M hτ uDes vDes α₀ (by omega : 1 ≤ t + 1)
  exact (rainbowLeastSquaresError_eq Nx Ny fc df M _ _ uDes vDes _ hfeas.1).symm

end Papers.arxiv_2512_18600

end
